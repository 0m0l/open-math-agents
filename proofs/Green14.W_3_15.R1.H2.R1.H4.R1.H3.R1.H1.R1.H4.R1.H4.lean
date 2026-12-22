import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H4.R1.H3.R1.H1.R1.H4.R1.H4`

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

def rootR117 : Nat := 0x200000000000000000000000000000
def rootB117 : Nat := 0x20000000000000000000000001fff44000000000000000000000000

lemma r_bits117 : ∀ x : Fin 218, Bit rootR117 x.val → x.val = 117 ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits117 : ∀ x : Fin 218, Bit rootB117 x.val → (108 ≤ x.val ∧ x.val < 117) ∨ x.val = 217 ∨ x.val ∈ ([104, 106, 102, 107, 105, 98] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed117 : ClosedState 218 (rootR117, rootB117) :=
(br 100
(br 122
(br 99
(br 86
(br 77
(k 8 13 0x5d2bc4bd058b9258090b45caf8a93f20aaf9ca141864a8b90efd1332667326647d06619787320c9ca4a88cce0b090428c2831432e9ce5e0e71716788a2efb4a88ba14929da8b9f67322e4adf6832723eced399393b50a10a3330cce0ac10ef4052f8588ec2ca5a568fc466647dda2568fc45f60c2769f252ea2c1222fd8b9050813e66647d072f849e4808929117dce50a2a317222fb02a9cc971e6a21e6024fca49e4c3417e8f93ec8e95e618a897a67110a199a4b3924e9c8e62f48323c8130d45016082347d2a9827312f1ccaa971391032fa8a027909aa5d2f23e664549bce52f5792f419861313)
(br 65
(br 71
(k 8 13 0x105445092662224ce3261454f644676f72221823dcc3338ca2afb0f2609153b48abe6b2464fd16b110795abe6963b509111425df4197c7c18d62469099a83dcc2b5162c18c92f3dc9dac5fb170fd0c2b59f87d45cb59691122efd3c8611f2b54bc8bac43e6670560c9c0eaa8c5c8496a2c47510261a0bbc96182855b44e4da5a92e2c50a2a31730d051531c4c235114656a44454683137e92d8a8588b13f91b2b44e12f3)
(k 8 12 0x1112a88fad5de951134bc7bc54da2828ea5e6d3e5823ec7d4294346442a355ea123e20b271fafb0fdacc7cf61014563f593dd13a18aac0ca19432869f130c19a89ccd515aa90342515af8612151a185158c88510a3c95c8c9c5fb1f97a7c8ea2e88a2625f112567cc4ea244e2a1e62d50f2f2e25ea6b137e8299fb171fa7d202b59687e984ed08ba27417e9f4f21571ecf395c144ad1f30ac44de6a8c9fa284588f31f77cbca09f25891f9793579c4e1297))
(br 85
(k 6 11 0x1032067920695079284505112a8f284a5c953bc4c3c87f509054f839a07312a311223150793896f394abec608a10f2973e92f44cb18483e91344a5d6aef)
(k 8 12 0x1172827d7e87755d415a8a0bf4b5968f226ea39e6ab8571b55f979ae129712d1e499a260c2809f65f094bbbc338a64747bc5686fb21693a2e42d3377a6e2d50921297899f64cc99a17371f24063a888c12d52585d0c7e91afbab896d0c45cea3e51a7926e7da1c84a2e3f5099b9f6b1202b2a664cc6da882c667094b846d45f713a0896a132f45cf725e4bc4c42cb12d65a44e127bcdc7ca2efb8aa3c15482c252e27c8492a1fb514b4792a24965a3c8afcbe130335a5e3e1019692f4ad1f125414c258cce129777882ae52527288a325ba55f60b582c9c8abec3092f3dcda3c92e182b131d0c54511304da12e9394cf20f7859254e60b3725c92972fb30ccc49c929830b99925424425833377915444f724a1e56b0ba191512b194943e62b377d9cc7e91912a3cc456a4b62a25d3784bcd1e7b))))
(br 77
(br 96
(k 8 14 0x2168baacb721c1ae168bcf44996e1cc7955cbc9c9021cd562448e9cd6f1314376897bb63e1f2798b88fa667dc7445a2e7dcf6220fb2f05b9ccfa29cf61613985c953345c45e7a99beced8284e63b2523e14d565096f171113e67a1475bce63afb0ab1651d449359e89ac76728093d5149ece5f27d89a148b9f6951f657c82a26fb488fb4a91f1112ecbc7d91740c148490222696204891f6731357839c2ca1a6f2745c9f9174266e1848e8e67da59f7135b8175072f1064e49c98667052731350af47d94b1f73d8892547c779e429a56162562e10ba19cc88a128ba4e5e4dc85c950945c1747317b392989baf4c33327a46666fb829274e41865e4a82bc2d2f474fa479cc92a3a9993d406ea96850ccc8ec94fb9ca1626a5)
(k 8 12 0x2ea44f11da469093c4bab90fb55972528790fb3d9134f9f21f6af22e7a5d0fb5591357c750a2127da457b110e2409e24bd13578872871310a3c5493caad4a2048bbc43ca2e849f63c45d47a942030b44e4a2271111547e5ef18b9137da15723ec23e8b45ce250cbb2f22e7dc4d7afd12745c979cea64244de4a415db270fd4244890b052566f1749915444fb24a26ef13592b0ba1896a44fd10a489153f4c32509196842c4481185fb171153090a4e522fb097409223e89795caf46c2626b7))
(br 80
(k 8 13 0x235068510b2e92a46aec48915424bb3682bcf7a1c5444d76558fb3bdee5790b3bd173942c44a1884bbe062448522e7d9b484a5e262068542440d2afb0da0da8e9f27d488968fa7742c4d5644c1f5de9112f17a36cadde1f41dd220fa6b4baf44b87714c6b9c9b6270949adc1f60a88a1611a5ec947d8990b44d0a0919bc2c5d8fa42c4e5a1628b1172f046abd062f48d2c5172b08d2f64b138a8830a52c6322bcbd2c51a5bcac2bcb73689b92eb75ec4e12f30ea4a82ddf2852563a1de8520c4a8ef42a2cba42cb71f6778fb89aac20a8b20a939ba0224e938988b77a9495368fb20c4be3289bcc5760218cb77da271d22645c2c47cfb9e89389be4fa49d1f06d5bc4c85a4e7da2c4bd0544e4e77a0d7ac1)
(br 92
(k 8 14 0x1746d036a173d23285a563e27c957dad47d95ebd16225c9322d4a20c9357a148987b1033c845a14d72f8f8ef20c45a1450c46cbcd652626b54b8389e28d0f240ad45a8f65885e95d5a9c65e8302d6ab2f41c4c39a86338f6fb4f8971266b11615f16af197a4c8b35c7c47d2644516ef0674f8b145bed4afd15e12f5516257d0d06212930fd5a81f29a9c51a6b84a5c49abe26f30488fd4291a93899de255f6b711a4585d11a6b8487d9ac7925ef11da7da541ec631cc832e8789ad1a071a69746d888399acf11e441a26817ead53e4b4fd12d429e2951fa8d5888511ab53c44e4b59e8632267336c444bd0b2356a22e2a1b612f32124dd1f45c499e72f3591589850e5e8bdc55d10945cfb399b5ee3ec50de28b58bf54a8f)
(k 6 13 0xf12c5171124a9c8ab22d03489e2b7037c2d1e3d90642d1622d62c12160bb81c748ea070b11d8cc4d6e6084bd1d2f4c198834a163e8324d131064b9574304ecba8358a3e22b5)))))
(br 119
(br 96
(br 85
(k 7 13 0x11782a264151244c8bc149b2d084cf62e5d3f41252ccb53d428f2a51233983b9ce2645c899dcf249cf1589f4202852e905246f720a89d344251782a272d368f73ea844886d4c90b24f1124b13096a0c534c917234282ba5993877166271108b5b9ef0b08b4891144c7bc2d03a0c8cfabf01f4ee851067f50842c244050ab54f909163171627d4d9271174250ab116a8b9e436a4689bdd1ead)
(br 120
(k 7 11 0x48d7a5fa7c88a9427e0a177372de1616f2d2f62e2dc9f1627d13ebd2569193f3d88a5449e228583ca94bd0fa5ea5425f114d4fab18b89ba4aa484157a61bcaca80a944048bc44fab125a9e89fa2d2a5eade469b)
(k 8 12 0x21489a467d5ba6c4a95a9f16e3f4b523ead4f8bd11730ab42c6462dce67d4d8b71962b4bf39a7c4391993a2e2156e16f25424d6216852f6622dc45d135b9ccfa9ba9a0408391afd4a2dc8baed2a48cb72ed4242d1723e45ec6830cb8ba17331013e97a294bd7ec8d362b4b70fd9187e9f5621f51f56a6d0217ea52b42de1691a6ce73712a4254a2556a48c9f2848b9325ba544fad445d96254e645d0b9b89b9ac9526a965a2d45aa7c5da8412f8ca130544596a536844596a51134064e429764251144c4dbe69a266446469b22295aeac4fa02bd0646b12d42c64608358c5c465632365a95fa0c28307926879309cc58885a0a7cccd173ca6d5a8f)))
(br 90
(br 101
(k 8 11 0x5ca94990f14a880880bc51723048d171d78c0c734cadc16f2a24f8bcdce641444a7aa8c5d0248c96a124f6ab170d7115c92f4450978a4c0e230d568a41517424fd4081646b49c5ca1c445050135c8d72117032ca2ee3b0504a97b5193c444f62297c25e29705450136c660a266f72c499a4e3c6570524e54cf197c063a296589260da4aa0c63a1c9d2b88852d453d2c49524c1bea242519254c654527530a8bde320ba979792a12a8358cce2e4644aa7a1e29558c44528f158c149696e4b897975051e4b193c06468f)
(br 86
(k 7 11 0x7d47d3725c40897808c28f2a22ca1214597d040f34382d5d3e2122ca5d6e444a992d12b254261691c043c90f41479cca095110521a127b9f51f409415548986797c7d720f99399c80c147c90136902872029511d80a22f747a4c23e939e6223deca0f27bc44968f341448a091fabce42d8f3270814993c44d2650d2a730e250d1344a5ea225e23d4382cb50923e4788f939e43ebde02ab)
(br 92
(k 7 11 0x29b09122a0a032d09f2ae5e7b84fa5491bdd1e11e4da68459269723eab156319391cc794f92a2ac39a7c558e6952e8a524644e5eab25691a7cda8f9ec4444e72808f78c823d02224912042ea3ea3194f62e12e691ee898f29f14922d564f835d754949cbe22fd)
(k 8 15 0x899ca045589e89b05b091d8c9f2914c4474f989a0a244bb1cc9785d44b10a8c74979360a85bc47ca0a2af2d8589fd752d3c455d463b0110b9891d42de22b2aec742ac8fb0cb427f1d78c9602990ab94c8f9453ecbc93d0c93a72995589e9f44f551419271f1514b9574323a99789012c45cd063c6868992751202a89b49fa723c6a31d04f9c6a222c93a575158d348b9ee0db51b086523e3990757a289708333d5de33d47c444b4f724c91a2d1e20b2345c91c44459239f88b81c75e211d98c0d450fa47ce424e2e89d4411e3ece64681a2c91a5e48e62f722613d021bc7d4887d80cb556b7))))
(br 93
(k 8 14 0x245572d4245fbc442889a15424b442c899071796a448bbc52a8f07d2640f27baacfa095285eeab2e532859c85c9422c895a3eb99ea145591e7d2f61250d1d12f2b12aa5c7c47c5de3112164b5093c62e11a3e9295ec262644c3697af72061ee8f2ae2685089a15565ec2542133011333910344c44d572d3ea44858938bbc52ab7105446721333991f1d123179684ac144f96303445e21324f9631722e3592d2ca9482a222a6a527cb18b9f4264918baf612cb1627ba128f8998ab3c4fab114a46932544b13c4fabf19647a26f78e83e91e26686f747c1f556479095cc4e222949111e19c8f5cc4c2528523572f70639a84690ab923c8a2e48f2cac62efd)
(br 72
(br 126
(k 7 9 0x1747909f3c9f435af489adc22e8f2dcfab116e24611431cd62e8f2328ba0562cb24650c7d94822e8711789430f73991648d1d369f556bf22627a458b8f645c94a6489c265e42529213355888b44d194249a919aaa7b174684c92f8b91f84a7c8b92f8fa6d7ab9)
(k 8 12 0x37916950f11060a8988ca632d544f14a9f45e878a94ab5f92d23447e12bd5ca645e89392e7b9f55617a995c8bf0faab09b2ac6d9eae44d94244c995caf6120fa45a541f48b4aac4a1afcb90bf4caf5e311084bc57a17b11425721273ec443ec2562cb1424450b09555c0c47543133789b23d3223d164dc858f789a072923a459137baacfa42d1349489a644d8f747943171365c9428d09b2ae2e45a5444d174d8f74791742e6e4150b40cf712f135591309589d3d17949f65a25445c1496c5c4c52a414e70b08b918958e845a564b037888f2845f9724d855c4d1f3d1426d0934d9428d13622649cbd2950af44982a29797ca4ab89865ca4ab819f612b7))
(br 120
(k 7 12 0x44488bf44c8992227d42596bd09188b1ee87114aaac14a46c2e5a47e1248d962a22165b177e8fd09ca468b4267a852544caf622b912a4f51d4291a4cc8ea228b17247c5dfab123a3992550c6591d4492b2f81a2e2646711a5152a8b11a22d174acb646b7)
(br 126
(k 7 12 0x44481a46a1ca4659094044d9972952af44d91eb71092150242484a348547ac4a8901968f2445177b844cc258c5e1248c58c5e6e19d0902c9cc83a08f6790f6f72c51ead071529625450912344e82227418ba1279212f7212b156aac8fa122648b2f6462124697a8125e3884f1e55a4a57b5104a50a8b99ac62e1e4994244588b368f2a509348c997b91625f1384a144c9123caf622b9)
(k 8 14 0x2850222d1eb72b4117114a95aab21689a0a13d91a2e22b9196143858ab2e62741283015682850247adc80ab485a262dd024a54222c9980ae492a822e5022832f15b4349602ab42cb42f44cd0344e52bf0733690a4691f2857ab94c8b1162ab036cf49342ae45caf6222562f57293173031620a1a7a5f4d948b99e88f10258ae51a284fa07d40a6cb92857b135b8949f494a9452917408819f652bd12d1b54a1ad7ab965850489c44c2809f4a147c4bd0530a0258cdc8ba660633ca26612c9132c63eb923e47e2280962ab0b13dd731012e9ee6d418829ee612c66614275097d14f6a0984b189a3d5b09)))))))
(br 94
(br 120
(br 101
(k 7 9 0x8b49d0f27e45c8c2563b0322a88a0a2124c516b79194316f2387a6c46a4e10f2f10394a2a955b8fd11b2b11684c0d2eb50bf51c7dcbe0657c406cf353f6461f4fb40c4f66b2387838a2c98a6444666918bf8191140d227d93a7c4b96725c84cde464ad374d41c66b311325a9174387881415310f2405829912a416a64587160ad64ea3)
(k 8 14 0x9723e7d91aaf07da7c418d69710b35abe5e9901166b20e3e97024cd6998f9f6af97bf4b704ac7cfb4885c880a6f231755f2f4c84c9f64b916246991f64c9755f2f7e85d95e992a68b42439c5c4ca12459090aa8b98c8c2ec35abd3224e97a7f230c70f45d0c1171d9ba468b89197bed6e4241ad6f0b45c98a870523a88a020ca6113498c065e9921288a3a11f43d748090b9b9ae5e50e0aa50e60d67dadd16956091f12354d2b9b96754c80cad829921e05fa0d0e4e2168ad0485d766e111a2a2b410ca43d763e8b123ab9234c66e4be3f090ba23847a9a46424c12a2a993184cbc22e2aaabf66e51509305113f5238fc5d469b085a0d0325c25c8b9988ba1c453220699099cbdf6116838fa1647e06917e87126ca1a06975b90324e8f881c7cf2991310fd81c7e4e1c5311ad6e8b25e8fc2546bf))
(br 92
(br 72
(k 8 13 0x1366597f0f0bf3dd325bc2c5ba4a4cc4c117434d88b508a15bc1432cb745897ca533111f644c9ca832f25f114c8bf226af12a5fa269b7995149c1548e9b6589b0ed45d364717e4da844d97e24dee22d2afb5bc5425e164d8fe27f2f44c859371f136fb4c82e8ce44d33670978997e25d36a17999626c09f133b8bf0ef133d8ed4bd36a15bc243dd1304bc2d7e7bca497c46861ee92c2c21281a7d7e7bc8c2662a92a2284cbd1322665c5cd644c4dafc948499366126e8ba891788cbe3e2671117e7bca5031039484993c7388cbdf6fd)
(k 8 12 0x45afc9c8cea88b7459ac23596f72a2265518984c9548b5457e2b4b7132cb7b9846588ba3f4156865c5e2279102308832fccb3683d906ad32cf21965bd9c8596e990b7898da8d15a4d52b889e4d608385a644d91a3cab63e4ac2fd132aa6495936f30f6b750c2489a3e2071f9487984884c7d02495291232fd1617f232971384cd60245d0922c9922422e6a32e2e7988bf416e6b4c835adc24c97899eead09b89a02993084bab4f216f1326c24c9b569321272b103135b9ac25c8d25e9b5689b4cc7c4d84de5291a5e815bbee122033706b4c91620e2e4048381c7c81a22fb22af71239ca021129788c4dfaaf))
(br 148
(br 101
(k 7 12 0x992944c8f70e35146a8c1c54a4449b9ee8b9c52711738d454679025e7d4badd321f4a340c24529ee4b8792068ba348151bf48186b3edfa28cb726c38d448ba92f78a86b4c47d8484bcfa51c25029113722af75187bc551340d17468471f42548e3ed845445f988973ed2c1c4812a2835192e599394b3dc7ba5c49d03a1a8dfa3dd0924c93a2a81a2c899cc226849f6568b89581a5d6eb5)
(k 8 14 0x89c2d4612f135bc2449c973b5175190b415135b844d5e9908157876c4d22b711644d37a9a564de2ea38a89122644c9197a644bdf624d231ce6e0fb4091a3eabc50a5c9189adc2862e2866e4ad178fa8e12424972868f82ea45f72f127a193f12e20697178fa8dfa9b10322681c256e2654940dfa2929f264418733581c6867d9cd3efd13639add220f7a9c4c4c9170b24a45c0c205ee49c40bdea681c547b92e2dd373dcd649c978fbf45b91f2867248ce64c66a4bc46d5cb781c2546bf))
(br 64
(br 169
(k 7 11 0x1f6931f61acfb49abca328489a2e5a8b55b849e0b1310e33c8c849fa98c5d46cb0285312a9231551afca891644d5e22697ab4f312f51626b71135b90fb3a2e45450a62559ba8e1244c93a468ba8dfa4bcfd3cc45c8ea3131859fa525318a93184add2245c4dd470b1453f69693c4c49d378592524a76d0e0b391278ba173111313da5966ce2465190f2b057a5a7313bc85bc8df61969bc8d1798c25829b)
(k 8 13 0xa12bc8f942a3136fd20ab521632c9b82b0489889a2e85a6d820c12bd371322efb7e94f47d138ad042fccb5190f16f175a84bd2713ca34dc3c45d370542d833106551822f133ea5ca365820c5b91b1349abc41a8d5a0f32dc30b0626af0a5c5e3ea31f4309821071751ab53609795626a350c243f42a8fa8fa63094d85bc254226284a6d22414424e71345c1ace61ad170b0fe42d1345c8b9da7f4dab5822dc899fa975a820323849138aadc89bf485a5e4e60a0c3094e626c1246769061ec8aa2e454fd27cbd26ad579014543491546c24808bf2629b28612f3098b064a5a8a184c145090627e99065609fa8aa2d094d91527f095fc2c7e8fd8a94230497c24fd455364253165c5d4737))
(br 155
(k 8 13 0xcb2dc5ba84af12529499308615f9962025525e4be9a9298542a31012fd4a4d95e10930d044cc048ba12cb0c28486b1171f80afd46fd28284ad420d461fd7629484a8d9610b48cf35d905939fc28297a1723a2a562630593a2c7990f4252343844cd545899458298484a2e4592545d2a2135f5096540532a34db048488d212b70fd84a5d6a0c18ea2a7122e3dcc18ebf54a43c5aa8313455091fb175189124a234914c612a35f89f916fd0d69890545a440c2cb529325188297e51cc5230912a898d6425018292744d1daf92542480a65175184d1f48291335a2445e5e40626995bb05360b2793dc49517a8a02fd151b3967809171e66309151061a8c562e1ad010f33184a8c1f5312f8d62391345d967d90945d461f68b9c4952267d4db055a73)
(k 7 12 0x2a228e8222efd2cf092d6226b4c451cf72dcd6c11825dbec3b4f33f498c255a4c4fd11b0951afc609313ccfd22e44e5e98c24898fd8bb055a235272dc888c2975a8951c43f5358b9ac2d4c19388d26a718bcc546cb0ad2247115a44c45fa2b47d848fb22285c945bc8c254891f68e0ca891f56f1320a1f627270fa2b4957dc5d829b))))))
(br 124
(br 92
(k 8 13 0x42d012b487a2eb722ecb057a34952b4da11a96a849512ab10c22c51a3386b2c4cb96a5c4688da79968b0fbaf86b85abd0b15042d5e85368cb0fb1ad966f16e65a2d1a12ab712acb768951da5d0a111a4a8bb434d97e2551eb721e1ac9529ab18bb2e5a9113620625c9189adc928979589125e95a5e26f34692d2345d4143cca0cbe2a4d48aade9b130d632ec2197614086b488ab0d62ea6e223cc889e70b226b750cf442de66589698c8b5bac50a06b4087108e814da142274154489bb495d551f3888558a5d5b090ba536220a8c669a9779896aa2aa88123a5d964048920225b43446a29513e4991e127a8a4c8f31a055a196ed4548a9e644d975111365a44929e611e43d972d4546588fcb51556d465e89c051ab5)
(br 85
(k 8 14 0x5b9466d08351896a551e44c47a556e910fb44c7745e22518912bd2d1f6161168f938fb0ee47c4d6e850fb8285ba4f3d474ed1f626c108f087a2f2d4aadd221171f52284c14790fa768ed45e5a954288b89ca1f3d7d9348b93745c4fc9e26ed0ee1cd627d60a6c255463ec889f47d9162a3033eadd2206322e4e39819e4e5ba46067d60afc40dda2c47916337968b11e4ed8a882963370e258c4e1222b1722aed23e27258c2c47a73514566f095192d22240d444dd0647c2c3caa219c79418671e51f271514a91e424970cea8a548f89add6a2a2fb47c498ed4dc3c418a1a84ee47d5c24c8fa0c8f8ca164dc5c23ea68b8851367321687a273955cc62fc793b88ca4c398f242a6c9f3706d498930c6a116a9f4197e44cb11e5360da89d4d1727c5f9466347c9d82ad)
(br 71
(br 90
(k 7 11 0x12e51cdc58c5c44ca39b88ea2b5328e2e63097898b1163518ba34399e6899134badc9fa2e45cc64051a5b901544793064e0a38b8a393cac2dc4c5bbeea618c42cf651146810a3ae882d0d2f3ce5a1cc5955da192d799b6a23cc04858a331b066ead)
(k 8 13 0x913b52a1db1523e11fa898431c566f0946a8c3b517424929969f4693f24b2d4254245c9f10a48a852abb0a1848a1428a8c151542c84c4c84bcc8997e5092b5348adc1f454e2e22f4d3ea448ba165a32c850cb8ba362a18c7d1378596e65a1612b125a3b4f24ccf344e122a72d26e4de2b1722aed2a642d5110236c566f0951ab422727508ae92d1169ba035d93893a2f5d39ac4fa404ed21c43a0a9f10ea12c50a196b128c2ddf66b049e3b394b64a49d162ddf68bc152a44d1f232a88e7171013ea2f2710bab8738b8496e6470d23e9dabf93d4c4d909519273f8634e527369272029b428319ec2c8f34139cdd5ac1))
(br 155
(br 86
(k 7 11 0x809632d1da7dc54454e258c24454b184a8c2887980ad444cfb499412be7b4db044562e47d0b2c551456121db0921276a147dc555e25a3cea257a4e469015ba4c545962bd1a10665d45011071523a8d6a1093b66a3fa4c35a868fa8c278ed426be95a6d8281)
(k 8 13 0x84a2a92a728d21212e3ec25e6b1030a36121f71522e459da7da541ce5a849f5221da80cb49695e4bd17151221c62a76c250ab71135b8811338ca2e1ee3a7358892c9d390fb589cd2a4e489cbc3b4e60fb3d226ed32add0ac11461094948e855783688ac2445626af42a056e26c8b28d82a10b184909285220fb0907d4d9161f4e6915b84aac4458daa1608a122a9288f98450c56128d51afc6088517e4a90989a456e43c418c651c5c60c4d5e1172128b9f536c11093e92a43d1345d094090932a4422a8d8ba8d6225c3b50248cc45196243d1744d028d226498899f52e4aadd6acb))
(br 64
(k 8 15 0x28c212852d626214b57dadcc10f24288ba34ed5195e424509012131346a156e1f6953b41cd627d60a6c12549e2a4951384a35460fa7da5582bf15e254579174d9f58228c9744d1715745d464bc641f52e4aadd6acb02161ad6f094e50b135782dcb3b05260b735a4d5e51c4c544b73052609ca2ab735a4d5efb568f314779abc76a2e3ed5e3b50945c899da8b9f6af42ab422709469155791722c28627093ed0a09a89a349512a899f522b70425175ba1429ab489bb6ce15f0f45c57c4cfa44d0fa18770a7171393e887a2e89cf50ab77db05362dc16eb5818c17dc64305362d4ad5195e24a9cad56f130475195e122b1304af4d8b512a58a456f17659270a193c541e689a6d6e51a443e962568ed4952751b057f53)
(k 6 10 0x4aa8cb710a3eac4b5089bb4714292a3eb044551a6096e0c244d0f80a34b70fa234b744a5d6a26c9558b2c16e9713184a8d1a28c7db052abf))))))
(br 129
(br 101
(br 120
(k 7 12 0x7d87c1425e6a2c49892eb5939fa3ec4692b315bc8c5796e58843adc50d673ed0eaf28cb1468828b3cbd0eaf13eb13e8fd13238912b71465b9b56a3ec93a8c4a51a93ad40febba1ac40f645ad6869892f7dadd2b1d)
(br 92
(k 7 12 0x5b9ec8317e8b1229f17e8286d79a5c2d4eda182dd43979b4814b8970914d5da8d4f92a4712e459294050a1168b9da8d076d1e53438a9fa282975a8b78496443d2f3b92d48c5a8952d5db29a384cabc489fa9f8b87f11510997d455a769c4fd0f2a89294586d4892322b2f80a352e6b048a7e8e1fa9f8b8911324aa2d6efb)
(k 8 13 0x30897c24da4aab4b11011843892f80a2d094bad41c56a45d5a5892aa31fa56962424fd0478ba12ad1318bac5461da8ba3456a1415a7f9796e2de2f090fb2c62efd579190571da47939318ba8c76a26971134151280962b75a848adc0fd2dab5829f2268c87e9ac639186b18e2eaf246979311dabf1da479388488f672a3318ba8ea6811225b8792455e424fd1fa915892713ebb25e3f481a3a2eaf10225a814cadc4fac50a2ecb70778babcb10bf5191757a051a1fa6522e58a2c97a2ea391341576771220d691ab92e93afd4a1765b962851625ba452a14349c97388a37e96f4912e829465896452898add324b9dc2dd320fb1311a5bcbd2e49c38a4a4751a044c5464b48b4b89125c8b5ba556b29)))
(br 95
(br 91
(k 6 8 0x774c8379b49548aac4bd56194b94c8ab23af14aa2c428849c48b28692a12814688150896bc4c11293c6628b14222d226091d78c9442bb52aa3)
(k 8 13 0x26582ab1e2294997e8a57980cf1f78bf440bcd2214af160a1c789e623441bcd220ad98a3e1e31d3b686712124a523190358c309a290922a9194a354649455c741db1f1da7755821d4a4ac75e2710831dd5719608990fa42a7c4cb04558f13b85cc7c6b1f53e9106755a2dfb57109ab92a58884d5d5a3cc424e24a942a340848a8ca2aa296bccfd1321c47f2123592a8d5192522dfb2f9488d11b2f1da46bcc969413b62a24a6b47e12ad2a227e4a4c88d45bf5724750b11f8489592a8c494991f48b8fbf5e2970ab968559732d488ab78896ae55a1da812ac50ca44a8286724f505020ed23a15572d15622e524a65a9114a265254abc5462ecad122ab28c1f4be1f64a9f1e2559625ca2dfa1daa31221da9f4287d3b5024183290638a147d45aac4f9465291d4abc58327))
(br 92
(k 8 13 0x3b5e64bd4356a5c2365e4bd5a212972bde65b9dc7691a3b427cd63b92f0b0973585719c9141a365e4bc4a8b145822d2f2f5aa342552e57bb5e62a3154b47910b9796309083109389ae5eaf1014a9010f34197ad55a1160854c96aab2e86110a8b2d44f95e2d52e5d4185aa7c4c9395aabc5453e264da97246404f14ba2cd72f0a8c5d0621426a97429ad16b17ec7c4265e2365a16a84cbdda1dc20cee20e2eaf24a1c435a365ea1a5d5a424ed2456e1adfb1322e4e5da2bd5a253471355893516248aa32997c5dfa12a7b24c498f6af22d6efb)
(k 8 14 0x79aecaf22612abb7dadcc10519e66d1e651a155e3ed6e810ed5198215110b2d3b64ea30ee36b043b4da2bc36b0445e5a94a5e4bc8ed1e72853bade2620a674bc4e60a8cb04948428db2f829292a32f25f398992ab77daac24b4f358be3b92a3686b17c309dc809b61245d09519414c5012dd6a7d85f3ec7b25e89a0c3b92f8f9f645e26932267dadc5b9f60d7130d6fb4987ea5f1741abc55c5ac9d1741a8c425265b8b3a4d821ec6b579461ec932dc4fb042dcf6af7dd4d0228c7ea5e6099c6092f3c92a770a1304ce45c939095bad45062e45ced93b04be21271079a0a02b50932266a8c9fac13bc4c424ee5b84bc814199c829414e6267760bed56ad))))
(br 139
(br 74
(k 8 13 0x2dc44d6ea12c42c59623ccb5bcc417731659e49288f26d6e658b7495f613655a8c55a6e1e53751ab44d9f6b709b569625bb2e62197270ad3ca6cb788c545d97288847892c2d06ab5188f11f13246fb0ab96a3a3e9f69b5b89f13625a54ea26347ac45893eb90b191a26b765a4408da8c951e15624ca31f67340d448588fa88498e647d075197cc55a2ac8f5b823e9a23d5b192de2222b310b154e624444686358cc51f270769245d88fab963512466224c8f7dc640c69147add96b50bb23ca392851a4a9b3ed6e2dc7d88bc42c69a9ea6226c4de62cb1368cbece632c42d4642d6e1f6659cd629b13e2ce8fa8c9692344e9ab14d8931f6732ae95a6d5b19408ae9518ec15110474b139c652765cc449d5149895c9d4639ab51e2ae95cb495c75e2c1)
(br 64
(br 101
(k 8 11 0xaf4695a2ce47d04568b15bcc50a2dcb908f4294d584fab148cb428e4a9489798858cc64e2a313153a8cc5292c56e2c458a3c3b6ba2b6a258bee32b5125938585627d2b66a4d441a1f27988a32c4ad8cb045c87d5889f28d5a08f76ad46093e5784751ab632131578571753d5ca147d16244c7957946ad4d89ed4c69093a9a272f15eb15bc24426267b89bc2529588b528c4886121546b147889abc4bad44dab45455a0d73d5aa8c9aac44dea225c9f28e7a4cd2d13651d2d234dd6309b38ad2bc58a7df6fd)
(br 86
(k 8 12 0x22a7e98c8a9094556e7e87e96e6b26e5e932127e8618aa0c989f65587e86123f1597a7c8f41882c65511ee54626b72827bbf4a8a12505fa42427d451a44d6f2f49ad42be6e8993744d1e23eb508fa6e4730c249bc550626e41c253642d1523e8a91f23ea2b59288acdd132964551e2a23089e8acdd376704fa2a331f7ea8c3ed061fa1fe5e4f4988310679113a0906b14791f041d06167ea4e8f51830d5c89a5e4f25e54682790c220c9591ea276a8c23c89cbd4da08a34be5620d49abac536c1)
(k 8 13 0x9908f48bf4a3084c4e5e44c469133ed0b2f7e891a3e9b9fa85057b386f15e3e8d51abc48a2a1c61278889a3c7d7eac442d2f2690b2272f2e9fa58858a44fa44c91262a30fd426261bd46af1467dbc51ab70fd3b4f22e91355c2ecbd5e3f47ec4c7d9756e51962112b716e2de5e5d25a505fa20d1348c73a69139aac4fac1089cbd5e11b0915e85519090c62ad294262613735a6d46855ba8426d0a42d6a2442ea14083a89748d47ad64a42491023c6ba0c4e5a1acfb8a91384a156e1631f3ec8fa7a23d63091f647c8f4b833c7c4de2afb57a341265c5072f8f92f4a5f62ac7ba5e8324d1347ad5fab9)))
(br 79
(k 8 14 0xbb2c4ab0f12ed1a529624bd1342bf43c444d0aab97a6420a89c95768f089cbd56414b17891e3c54ac1044e5e8510689b055624abb10544cdac147a84282971f6267d83c889bf4c32308fa27414656130a0c8a895a267d96141986a2b5085143278982c6826141b051e1517da26b511f4188a9e48547a8c4d87dcbd06ab87dac417c8f93c4e82c155ab4235115a85ac4c8492278846a0d6b2f4c83c96a8892215e4b89778a0e5e58c7c979321acce47c4c7b8ce276f747839d4d1397bedfa0d71308a9fa4650b84cbd071f083849117ea2aaf2828881c48f985072f0d64bd0647c4ea2b556ae4454fd46931428fd3ed3532838a34899f4655d8fd214a89fa7d58898a129a9fa8509a9fa7d236467daec1c483938b142b051e2bc8d1092bd5a6129215b099a888a5dfa7925e12f51899b489a4572cb)
(k 8 14 0x304b74ac266ab9796251c7c5a9113f5625ba3c609fa5bbec978a9cbdfa47c84a2a7ecdc8f1fa529311651af1518f10fb110f15183ecdd1efd5884dce62229ad25e2b12141628f9b9e2a560858a3cf1115479e2fb065b18fd2143e90b5d454f1a987d23451962fd91cdd6e9b1da3ed1a1e305928f74152f2c6220da851f68d5b91f23cfb1365a94a469ac24e3e20cd61e3537dcbc2656a5289146bdc9b88348e3e7d842a3d4a26c41a471f22afb46ac5fab925247852a3d462347d13222afd5291a655787ba456e28c5ba662dc8d304714ce8a1f699a99cc48d5335a5e54dee51ca4938a57e882d4ca33196e8f5a89b08d3f4b2a307d4d9cc3f50a060966ba82c9d3526c454d6166bafd528fd2469b3ea3d62132529b44896aed0a57bbf47b8d68d2c572cb))))
(br 79
(br 154
(br 86
(k 7 9 0x3b44790e4ac47c4def090ed1e672309093b4fb4283cce48498572af2123b94135889bf491a27095f913558fd24665a5607bb39ae27095ca5c2265fc950220d1324f254782ac8f4283991502b1113408f747986124242732591c143987baac8f42a4f132868fa2647d4355c3ddac1)
(k 8 13 0x93aac4c83c4ef2f4151342abc7890a1e28759d134c8fb44c43a271f2272747aec21d138e8f15292a21f050abb3a8e93c4ddac11e2113939f5223c5094bc849e2bb4c8f12948ea14949294885d92f138484897733789f6221ccf110a529014692344d32bb13342e9224e7baae26917e83b6730f424f112a9491f78a5c4b4fd3c53220b3976c9c0d69921eed9ca1250d137ebdd464746d13b494c224a8f985e2a525424e9b22650e1e5555bb582bf0913c4954c82565e9ea266d889091f72f21280afc48c4c226674ba95fab910a7ea1249cca1134691342abc7e90942ac4429dac1408852c442b047da26bb0fd58913415763b58327478ed0ed89a45093f5724443e87d8287d84c8c4be22fb0994685da366217658c8cfa7dc3de2cb))
(k 8 14 0x4293260a6cad32c2ecb54c946609966509320e5e4d9625a9460b5a9c14ed6090f424c10fab16588324d1321ea31368c8b593c14428f25a982519197bc8c49cf74987b32e2651d4d5a8127e4fece20c415765a888a029b4658226d1984c8eae232c12a260946ad7b856c4d1d1222ee725a88ca03531db5f20d83054464e8f24a2bcb588836c451d4149990655e468749d825183ea6c87a341f5632765bc4469da5a91348ced2261da46ad5072f4c89ead48992faea7a6d8887749c234b29765841612773dc3b62a07f2365e6b84a5c455094051a23e973de3223e8393ad55ab9))
(k 8 13 0x196bb2d4444f626cb7978bb58a3ac10a13de2a588769f691116929da1369122cf77dc556e44488d0d315aca44b9463b4fb1e55a2a3253ec3e9f6915b8b728c5ba3289a1ecb5a8b728cf343c3ec4c8c9332d4fb9cc158281065bdd762b4f22c43edee45add0a08b3ee2ab12dd2222b314448c91a5bc04988b1546262c60a49e22cb5a856c0492c4c28727496031d16e939272dd139c9258081bea7272ec56ce5458cc151160a3c2dd4258a0288976444f216e94a84b1082cb64b0108b4ba7311428cb2c4458cb769f69b08b7dadd221e697c05111543cc569e71f23c2b63e4798d2f192a22b4f380a356ab911d609115c8972148f32c22cfb4db056220a2361ecb5a8c12d546f1))))))))
(br 119
(br 126
(br 86
(br 90
(k 8 12 0x44c3a9f24051a7911ba0823ceb1182a5c4ea36478819f4a5a474325e60a3c88becf29f0ee25c8e7d8c14451e871023dc874bb2c309028f887266221e50a21c31cd2453e52e3051110221c7947d853e832224088115d06204889e4ee18e830f27b9dd3228e8b91fab883939e4f74f87ba147d20a7b9dd2e204408eef713e409e51eab0f988833a3c47d56822a27daacb92782a63b011521cc9749d3a47c4447df281438a891e46509545f68109f3e91f1182813e328108f1f63b011f63e8a947c45ee93)
(br 96
(k 8 11 0x32d09103659f40c69d3ea0c26a7d0775fc94554e70907781bed3aab0e614a82c6420eaa8fc5d25308399651f8488b98c3faac829ec830f7418f25f9cdf69f2869985b898414414d31163985061e4368f3272264d4f2588a4a6b117b98556444828ea7921ce68f14989a6624a7f21e4626f330d32321287aa8398c23ccb489a47114791322f3324b238f94f03bc4626732232309d4384ecd562cb3e882af41f4ae514c741c45f69b)
(br 99
(k 8 14 0x89a6c48d032c6321a458a1636526274120647c4d9067d1361f51f4b91f479062625d1d48ca9a468f10a404b6419f50e12e48d365923ca89f60b252424944bc278cb65a8c6496a072112f8fc04969558197b41918f750481c84909ef018e84111e3ad553503cc8d3655a962299047cbce611f3b2731f418bd12f47c449cc7e2709106404b18fa06227415e8a8d047bc049dc8423d0ab18e8bd40e0a2824d4694e8733dd214caac91a76419433da3c5944d4c23ad051d8991d10e908f34191a6e22fb)
(br 84
(k 8 13 0x1051218ea0a274f9414a73312e2dd0247d114789ea8a3ed6e4bc453b1307dc444bc853b030829e4bf4f83e8a63da752ecb2127d846933551f56e2267dc24f70fb9093b5253d1f74588a743ec809f50b1b4f9432967d0ff4860a92964446aa44e4a82c252e4947ba4b3b12380a14428f24390982c451e730753ca0a4744750a504ea871968fc8490c166617b5352c1d4ee4450efb13a46cea97899211e42ba3a85223052c2a091f80c9414d0e3c9d6469b1ee8493d595133dc878d843c6c5cc8e9b8c2f71ee89a42889133dcc309398f721c47469104ca3dc853a2364f13a4ca1e3e24284c14872124250a4260af74785bc6c5bc4c4dcb78489bc853b051251d6364ea1c4451d4288ec848ec46aa5553d82bddf693)
(br 78
(k 8 15 0x4d5491254cd17a4c649a9e420e0abf0fa1f4878c84ec92b2ece7d9cc416c28584a042148eb2c52c97a2c7e1224e48c834bc7c30b2c82a8b038cac43ee463ee3a45c9927622f552649dbed26475967304f956318ddf629a145593e3dd2727d1d499844f9264ca4a21df7033283aa3d0520b2526447a3f09206207552a3438ebecf616e7326c9ea9292a3c92c7c9182ca147747e6612e5bcce07557fc8496a7a4f4b2369f249e920f649cbca4c9e6a14f90d544fa9e2e693354c89327d2f2c444e5e58d145164e20c9397c144195625d2620d134f88358cd62e082830412365949a5c4bc827328b1f09ea7f21aa825cab3dd566b138489fa769e8572fe8b7113d4feab210592e53d1434ee3b614296155c899ece616eb902de274755e3b6181cd5f711)
(br 132
(k 6 11 0x27a58c5d1b1558b8878da4c7baa20db1746e7a4148bbdcc211ef78096353039ceccb1f41ce7621cf749996593891d2ab2124282c6525309633326649c7c23cc25e85ca375508258a5e8f88a3f13)
(k 8 15 0x121404b10e23a8da1651f2ad443fe4280cb48f8a89c5112ca265f889c7d43909631b3dc7925aa89518285463e4f1123a9064248441c44399648f7b8f226c6320d624442091f44c8427d442c90af711e546aa2963e7908388a3eb129c5c3fe420ab1944d1d416a21ff219692111f197b844eab1d14b1923e11e851fe75aac8636196b903fe67219683ac86367b87926e8da8a75a8d54588f2465497ba3c3a8b1a885594c6320cf31f8b8552422872182cb48997f1b92984055439117b9cc932c92d1fe5595489c6c798fa6436859154829b63209389cd525415f21ef1d4d5053082ad452d17e89c6c7917e46e2661a08899e4f71ee3cae4154f72293d1e49d96ef7544db453fc7b8e6918a7bdd265041d4f74f89c6e220da9a9e488a3a429119abde027d)))))))
(br 92
(br 90
(k 8 16 0x2150120af12747ba644684467a8cb2d4a464f744d328f0f7809e220b494f4466a29ea932f888bb49cf120a7bb2c78a3d3a0be478a7a3267232f735888a328fc8cef2f4ca4c4660a49d038886b919174649da7244e6a48c35c6e7a45a993920b491e33d1648134880bdd13468398d6451e2808f19e9642991a1518ba2357244e647c2ca6526770555494f4d69350e221273d788594d6028b2a280a065e2e2912375125f3544488c4c30833a4d220bb5140c65f29712782a462327891482a2349204d250c5346c91a2e45ca4c148a8fa9891a865323c24e3223e7a810fa13d578f86155d1e779786522477077449028f7caac3586b8f917089a466735a44545334f62e4bd3d8fd5cee105ab9c43b90239974408813e52254d03ab9ae320e2408ba35cbc91cf41e26735cd424cce4cc44ca9f)
(br 82
(k 8 16 0x7747a7c3e87d185093ec7347b2c44d050fe338a63bcbcf78891f10332bee423ed0578a4c8f9090df17478bd7da6c214692c4cb4788f0852f53629951a4a33171264057b091a92146449a647893e24e5e58c5eda2421272f889631723e44d0a65927099e9192928c9841dd56659271129e8297ef10cb24e9f013ea5c8ba264244850a65c5ecea18499bc33a249e93685266849de3e45c8ba228cd5c4a52142db419d12499033f995f63dcf120278d9c3c511979627bcec45d2f338f13b9261631765d44fabb2124251e424fb212975d847c8d0925291bed3611f1f65e9913d97c2526c72128c9197b89748c48d3f0528619646f712681951196472f8892324681cbcf780901444a4c15e223c6b13cff09e7fcf41dc91a147da4d039793f6d0ce65996422433d2ba99c6491c450305853d91a5ca68510a81b2d628b)
(br 66
(k 8 14 0x35a2c97a4c84881a466b099cf51eaa91b1e2aec46865345ac4a797e9e8b722c2fd3c7f8f6772feaa1557b97e8b0ca931f67b308849f67b24c8b116771738ba9e195f612645d3eaa9e8c424f494bd16bf8889e97e6317e15c47ccca68b5885bc843da5f554f48ba5e1ee6a792c499849d262f05093a5f1145afde29d0bf8891e8f9321dd3d077a48f92c4919e9f497c7c3b8a689848d4d139ea3e2e0a73d23c8ba375547c2dcf9aa87d47c8f9ec4e121226516e7b916892fdf6ab24288a2612e9ac5c2d92f13a493348e7a424f11232dc85012262664711aa84bc6c253494f6a71712e4cc4c4cc8cd629278c5d090f931a463cccd1e31c97c8c978f94be43330f98ba124cc4e3e20a8b95c49a6691a26b724689b1df69b)
(br 78
(k 8 12 0x2fc3d8fab122e848897d8bf2c4fb1101cdee5f9f4979234be06fb8883dd23193c432d0391a2e24d1f40e5f2124e45c459264dbee5e1ec4ccbd7a24c89a86819ec9f1164d9272f90c46aa650ee2dce625c7dadcf6126f144497a06911037d9ec3d8939e32f4987b206cb4f994f226c89c450307b2987d9e936cb5889f20688aec88a068b10345a644d91140d16b71f68d8fb88a12cb5fcd4658f61ec499963d9dc498f65f0f6b7aa8cb078a42795ba4c7f0ff908f19e865c9d0309333bc4ca8b2c9191963fe925263321266246270926eaa92f4dcaacce322666324e92247119ec5d1e213353e549206b10912b82bd566a25f17a4c4493a468bbc4fa133a4c64918bb07b2dc8baac0e5f110e62667b658612ed2681c85f705)
(k 7 13 0x1012c44d9761168da126d0abc5ec29093d78a02794b893226772fc44e3e9b488b117e44d361969b58d844bc04ab3508b99c8fc24f726a94a453e1f694a4536650bf2867dc153e2fc7dc4c7dc15361f69b6385f9373510244c152ebd)))))
(br 128
(k 8 12 0xbd24c8487da14bd8dd4c2ee5a8f92625e7747c5d98e93528bb2dc7dac649aa5214288488daa5f72f5ec743ea3652e3e16f2f7dc444b5115b95212d4465e3ee42b70fa8eaa50a23e47b1c4d63e88b0453cfb88a3ea9528aaa3e928a97dcbd7b2324623442582bd4f96224a7d0fa84a151110a58893215ef1d0ea42a4a2c4fb23548a9a0648cae0fb4f916c132ca45492f1b11148d828f5284f54a58c6c4491b7b88f58c742a51e4992f235ab2c4294a7891b14f1532597c0c46c654c8bd29481aa64b2335892933534bd1b09fc752f549570313217a22d0a73136459955255c8eaa4bc1cc8b2ae5f0314a23a8510ea554c8df6bf)
(br 140
(br 101
(k 7 11 0x2dc2473d359557b97ea92c48290520afb5b839a3c9b2668b84398491aa887245f6b7133479f645deebb32a747d91e2ec9130449aa46a0dabb07da3cdac11f69113b47aa67a23cbf2743984fbed3abb4487b90e35a3c45cf77daeccaa50f74990e236973891b081439631f13afb4495314b231028714a8e8e30512629493a9a66f72c51eb5)
(k 8 12 0x2ac499133e8ea828cab72c4a9182478ba4388f8291123e4985d8886f0ee7b60995521268f5d849a22439f47522644ce65d9268899491923888abaed27055b89192354c45629d0596088bc8d5218cab153236383faa49731c58a3cd21849d2ec3891ea9226919577da3e38913226576472f3eb04ee2ec4951e424e2a949a94818888b781bed3a206b396491a062ae732aceefb5293313b1314a54d2260cb4558a2d3d3a2a454a7647110c12764e2949d2987fa944f9629d3389d13a8b27eab5bc0cfabf))
(br 146
(br 95
(k 7 12 0x2ac78a42a52f4274c131818d0aa5a489d8197a47286918738da066b11355d0a274a5658ab29490a76062757afb1f62ac3ee66a92262a6374942845aa494929359f6a5818832369f11b94aa57a711820ffb8a44c184a8232d03788f125278c0c27d22cb9a810d1b4fa4478982a51e29da4878a75f24251b1161c420b2e3741206c129246d9681bc5527d)
(k 8 11 0x11b24494c750954a144a5094288daa48da14c1a48c1246a98fa94308ea416522ec91a89138d86120b2960af447d3a1f69d5588f3ec9d24c3591e245f6855b8bb528972ec852448f92f7da7489a0ac15ea2478878a132f41431c8fa0c4d76425132a248de305558a4a7441513a49035111330d0413e26915b9231528d91291a1c7cc4d827d0425415aa04913c45254a54b067a294a92d43e56e1a4f95aa04f1828a51224e89d5b9821e27cc6d035aa1c2069d5b94b2112e52903484f14e9512468193af15a89f60c1512cb))
(k 7 13 0x1354149aa0ab72c4ab1761f7112fc45d76cb9a88baecc13c4cb22e7dc460a9d022d17136318f6fb889e29d5b87d9a4789f47ba45562228b32d62850c742877242852863e9f7115f92124490ac48889d8baed96a509178897a09fe0d2f182824d1f418b88fbc4ff1e24bc6e22b5))))))
(br 130
(br 86
(br 90
(k 8 12 0x3e911a1a5ca18a8a02889f543aba7c60842d5c858ff91cb60288a3c88a862151e2875727442a228f4fa0c06d3ec44b91cd2ecb2060a49dd03573987d418444e6fb2021a623434a818cfa49527a1d5d3e2267d25b434b84b8b72d18280a141b65e4fc451eab0ab1cc3bcfc662793924a0b319b29a489a7e8c8b984cbc5451e9f119a8be5021f6730c234aacb928a5c92b4fa3e223eca295293a3c91888a4b3f7d9ce0293)
(br 132
(br 96
(k 7 10 0xcb4ea7c4393d42a6c2ad3a55d03266cb4f89e8cb99a15375512f5585e997334ac818bd399072f4f92b4bcbd26615e7a854dbec26e6613a9b2ad0a43906a113996831a849ecb6664f52d0f73989885185061d51121ce68f)
(k 8 13 0x1648f4f47515647d440b3033ac8423e262e48f9588f97c447fa8450a2281ac45c91e20d0311f13bb889cd52b1732f12737173332c8496a3532428ca4b3325a8897b13399840f3394d83d90739222734792122695c44509624bd2b889b45ea224ad2f12139cce06614bb1c23d4223e2618e9781897658bd26e63a8440b2c4458f134d8bd22ecb444979f6a9a7c90a229723ce6544aa8717d9552ab37309cc2a7257da04286ae88a3d26a9266898899ee062c28cd5c475217dc0e5e40c4cd51819843eeae5356154606810ab26693a797ea1929194952f4dc554b224b2f4ddf7210fa4dc5baaf2f7da045566681ac4958639b9039781ed522cd5666a16589687b27e4b1306d89889913399b4a99e8546265720e4b2f2c2aa8a99ecae229d))
(br 125
(k 8 11 0x48d1d49488a062471140d0b2113e4799627c8f39850ce5110eea2a6e475394458f511e53625f454dc4966e48511a2cfc4866e54d1ef749aa45084fc8c3deaa9ecbe2213f308a95099655d3f81c649297d9796f3e9232c32fa2c46a24942a47397a4a930735568a5cc4427c93348935c8e6cb12f4ad45438b95b93363c0e429d09f23c8223c5ea7e8a1214eaac9ea4a90a7248511a2a7c516228f348ab20c516228f52854c65212469092fa2c4418e2ba14d2444a1a2ce536c1)
(br 139
(k 7 10 0x2e4478fa790fa2ac935cbdc0f27d0da8f889432d0cb4b4c2554a1266b9279ff211114d921444e624deea90a165a5a32c24d426511e49d3350899963193ed5ea21cc8324c49b2c65bfe42242b924644d23478b14bd43452fa96849d2f32c4d23a29f6229d0c6418e62943f93aa14d957285560c639907572732d14a4653da2c451ec1)
(k 8 13 0x405191565c9ff1112ec70ce7b83c98f011ff1196a14202889cd2e4d9eea91518c844c7997a57494d44f8f6a910397a464664f514b6229d063c4e922a49d0c789b06aa50c978d2274b94985ca76062e45ca7597551727f9521a4a6a86b94e84d9072f11e50d358f4990847a7e7baa42cb1d97a7452b06322752d1422853b1907918ef754ce4fb33029a964231c808ff31e42a5222809f65a1374d91e7d031d37a8a6cfb3f5483ec4434899a7e618e854a85113ed449688f4cd4329c853a274a520cab26c3494a55964528d28f2b22848f3488f529858325)))))
(br 101
(br 90
(k 8 14 0x1e2951314a93d25731103253ea747f8e625498a4a7d4ea1c2069cc8dfe7889526e919f5523c4731e2951494c6067d4ea2c2e53a48c73548831e2631cd2a4bd1d27b1722e91bfcee2944e98d122a41b65e5886d8ea9488982309629d8c84aa0c2c54a24a6149cf14e98e568f10123cb952834a4e39cc4f1444889093c64a7d2e53a93091c4491bc4409e23c622899e8257093e4fa814444a93d1dcf93ebc64a0e63c49a1a4734ea5445c26af69e17b2f4748ba47533c67a23cf10d22ca76567d0f123e562757a89988389022553b310e68f8c878caca9c9c78c8e0222224e2f7d29e9e9124f503670693e93a8b3e57297)
(br 78
(br 146
(k 7 11 0x151267212dc8488323c8752b0427d7a25c9f5d897cc51d5b8b747840d6e5dd445b94b217da24256bb78829b044cca721ac8931a47b25e3dadc5f9634cca6bb25abd9885d9035bbc63a95133848592dca92fc81a8881a67091092fd02bb2a66222e93aec96a12b7292a98889f2ae4b9fe0f69781aede27d121979311f4f6243492433334897aa7338485497a21c635fd449bc263aa1)
(br 140
(k 7 11 0xc10a1137aec852791858cc493a860617497b06668b0bbb09212dcba247458888122c831628f246319069f60c5c4ad331532d73360a3cca2af2b2a7374bc60ccd43092a62ec84d4e5e25f21516460ba60d5e66fb)
(br 92
(k 7 12 0x9597a96cc406396a15162634d99bc4a9a4696a671713199c2417efb29245cfb0f62ba2eab2f4283bcbca4994ff10aae89399cac3ee667ba68652872b1eca10f695d7497c251709f24cca3dbeec32109f25caea4a5a49c977884bc0d2748c1669f2d2aaa4c84959214b53d91a4ef14597315d58c8e2e2072f48c1ec7397c85f627b2f0934bcae1311)
(k 8 13 0x23e2e7d825f4588bed1225aa29e2544f144c44fb3d286a9a065152d88a3a2c646214c12434d998a6ccc5e983238b8552f45bd3c609515ecf4aba662de46bf7d85d9235bc5c8189f5d9212ec3dc0d6efb448bb2a4589e2851025b95222f514256278d3484881c256e4256254c44fb3123a1f44bd168bd1622474691ec215628b45e4255d1110631cde121f51d17642c84544fa0ca5ecbe8b11a484286781ac49192631907171121fc81a1d7efb1268188b41a670925aa8a12549f662a1))))
(k 8 12 0x12378adc2625364333969e2b91f645d213c8a9c5c285318bcb47da4b214283ec95e2bb1453a931a887d9ef19368588de78cc478c94fa4943de663ddf65464b2907d1bd364792946516b18e88885758a2cf70ff3887f23c8b588ff88d440fb238888b92bc67aa9039cc46d08b974e73d548ff4f562c1101908a184897c8495a7b095c85ca2e3ddf63fe4b210613e8851f57220c8550c2576123a2c444991e45c644852a3ec9492c055240420c99a1c8b13e97a3e32809b44a87fc96032d08b4a92f54ce6067ae8da832128722cca0e64293454e32809b51f3d60a942e445d7279968814c4a11338bae6122467d246b9788850a530a6250c24f15d850a6c849f678a7d82081848426529712999a469b989f41f64f010f63f9294992940a8552bd)))
(br 96
(br 80
(k 8 13 0x3fcc718e8b07b405f6459b445cb4429062072f4591148497ca423d3e97c6447903978634fd34da4065aa510b5da9aab89b2ec838b85da07211363daa6120feab0de9b20c44d527b7d885246a940d1610699be49986f19d070b0ea439072f0773dc81a66b77d916849ee324646f0f648d0397a2c97c5ca988b3dc26aa1ec6f0874d95640d1649d1340cf6410bf4597621c6f1ed37330f61bd768392a740651864a9d5b8928ca7b1fd7649421d3a63c4c4b53992c8c9ca621ec7f06132a1e4b334d83d8debb31d06bd)
(k 8 14 0x80d353d4b41173d0e631c9445cc412142976631ce224953181bed129d10188a5a4c491a3c44d234cceefb26207f9664b319685bbee22894e825f4588bec214735bcc49ca624c4fb9486b0732156f3116efb44c9435a6248df7015ea6c98a4a1f33d107318b9172d525404911335b96b310b52951e2d45d9e2a5a1899adcb522e9f989de5a3ed01494552449691348d4d5155f20d3b310a516a9f2e89f368550e65da449f91348e8a41cc53a7716e5293e3fcf18b84bce6a5272b73fc58b1c98a75f627d6a4d888c73ec1edfe63d341654a98cb4aa84f965432464a5444fd5155523197d87d9ecbb1f65aa0c5ba2e629d818fb0a63fa94262fb3dadc4cc6f929318b82de632f445257da6c4053129691cf4835a88bcc52922245e63457da7d7a95))
(br 91
(br 94
(k 7 10 0x1ec204ff2624264a733ea5c9d03c90a444f13bcbd2644c194897dc44f6b90c635888a4a9324a445f67b4ea543e90225a912a45862684a2292a74f60eec710263aa488a4a9d0779c92b978c72764b0949a84988fa59d312027d968a12627d292508639fe7d98cb52245de22453112242ae44b922a18490921331212a122691bec398f7111f6545099892f50c953a9b)
(br 78
(br 80
(k 7 10 0xca8ca0643266631f6848632a831b1c5b3e87ca3b1340cdeab11d465253187710a4b98e261849791a6c4262681897a148ea434d99890a4a8cccc3ec2490a7da2a5b131f6224fb03ba9ec1f63a0fb314665e21c771f47da127b8883b8faf91ec4fd3348ea284c764a93)
(k 8 12 0x92a4d1126223ca2cc4fb88a2442931a6896cc49692751928a2c4ca2c8e227d098a1511088a074339c940c72142a06fb44898d342c6628510a969094c49ad4607250ab2c9522ae5e22d63113eafc989e2484f107b1e28ba1933abcc50a214988fb90d34a8a5a909e325498850de3ed34b0a9ab525e4869afb2569fc644c43ba3291476a24acb7cce420f7311519fa871d78c960640c92c4c488fa245161dd372303bc8d0345855cee5755855494f149cbc45a4631ac412689d3cfa50c98c0c96c4e4a44c4c6ca44c0df67b88a54498424fb3dd86060c248de2770fb3dc0cba2461dc6590a2c989e240e427b073117030ca939087b5893348d1778cbd0a4b40df499092378a144acfb909e293a684262691a6ca18638186520678cbc3e8eab191a2c45a2e849f678a4c40d160ef1384913121b2913037d9ee22b9))
(k 8 13 0x1e31d05fac5319c9e33311d0fa2fe3b394281ec639cc743ec875d488a2a53130da1ee3a4354a848b922788aea44157232baa4fa0ab9c8fb45e8b130ae45c8cdb1108b7887d91642a9a9ca4b1d54a4c7898e2a449ce4fa48455a44f11518e831cef513eaa64a24285156910c7a8863d463aa97d86d092ca5522ad22789631d057549627d45c0c495e248879244fa44431e2285244f1b389124699a1662405430da78d3c78c5c488449549178c95562525dccc6d13199a2e92a45432d156584156bba1cc421647019682bc8c630da3ea5eab8883baac58a2e060daab3c478be48085978c7526b5)))
(br 136
(br 61
(k 8 14 0x5d10344d565dcb46d152530559746da18ab81a2c5c97628681d74559732d489513dca8c4c55c0d524f440d5640d5325789f42075d18e55cf52212f559266d54bec589524c519226818ceb11035893140d568b02264f430773ec0d1355841869789f577250c7819624c552fb4a90344cf720689c9c3b8952a64e84aec45a12b15089703ba5e8625e068b06392f2b818478af3589c244f8ae63bed729d0fa7da1278894c4c4a6269b548954e8fb4249b25c31df69d5c87d42484ae4989f684a7542bd)
(br 71
(k 7 11 0x24d3ebb10a3c8f14b88bcf522ab15649aa4256853eac43c572194911e2b91099eaa65e4f962a51261076b11358e5e0c734d942fa7e56935d91348c8b9217d9a489a462aefb49cbc499169f5c8631174aa3283213131174d9194f52b245172358a7495a46488488912baac9397849cf14ecac9e93a914f9622ad2314a14d564ad272f28627489a473d4892795a7d72b5)
(br 151
(k 7 14 0x6393abb0fa1653aab129274c7898c74989d91af408352dae527896b11723152a293d78ad6919f53a15c7755afc5a8bb2a445ac6524c40937daecb12f663454e898ad58e2d5257883e92c398fb4c47d3b97478906691252993d5a834cf5164053d3e95d56950874e98e2067f13a3e9dc3ba0d56a104b0cc534b87dc4d234d87d2063c43295e469d4582d4ae9516a770fa8b5589d2f45ed249ebc526b9)
(k 8 11 0xa92d44592e4dae4898532e49b938b90ca7d2454391aac1f5761f5565a87d20689a4622c6344a757e31cb50a649c97a1aac499763c5569d4a93d16b2d149559f44b93649890d251678a7572690952862e9583ec953128606246bd28422e46bf338bf20c8b1949187d5f9cc5ea463ec969f43ec8d7e9d24e17469a3aae869f12a27ab53ec1574334a2ca1368bf0837f972bb08b29aacfa07d45ae43c67a45e629511641a853ab1))))
(k 7 11 0x9692d78a54852744850a24de28483ea12851844fa465a0fa932264650649a84484f12465a50921284f149a553abb0fa429265088b11d21a84934a87d0f149a543d86949a853aa903c5018ea135742951113314065a2752d13a96be42cc7526b5))))))
(br 120
(br 94
(k 8 13 0x10946cc1236bf0bf81a125496acb13d5b83ed0b3d608c12464263a2aa7d96a644ba467d88e99532474fb4250ab79789f246970bb2153e4b95223a9ea4c8ea5d6b2f12e474975aa1d96214a5106991091970342aa57f0121642c2469b5bc5e5a26417f6781b2c2d49db089d5f837c5cfb4dade3a2dc5ac2c48c9d27df60e31d5ac467a4b51d0935ac6c2d63ab716a2d61696b06029513627a9b2867b8884f9264dd54bf255322129d10391a22976582fd3a7512345d368522e955b90b4242fd2f012131b32c91a2eb709525ea29e81ec9f7da54bf4ec466ab9)
(k 8 13 0x2ec96a3e9b0fb81afc4d97f1b444133011c5522ac33aec55a3d2a4445493b032024486b1c4399f552855fc944e9119e9010fb114265e10a65a3eff25f032a247d3b17040d6e65a453a2447d1a67b114a89fa244e4ce9fcf424c49d5e7b1b13f2ed120ee819274fd272f1271b80a64406c224a8dc065646c9190639c467a2471124b01274ee4444ae4a55e370149a3c49889818ff4444593b039288da4c3baae22ccb03808692141a647110b234a22939eadc1f281a264a4d4a99e84d51a25d354c891a3c3ea5c9354cbc224da065979b532872c6022373d13a448899886348cbb06391ade7aff2625893b034ab2e3ab5))
(br 124
(br 94
(k 8 12 0x4eae4a10a165982569d42029b3e91225e9b5c9013055a850e68da66222850e69116e9d073aab062e950b74052ab502267b4d926a9274ca16e44e373140480b2c80ab50a22e7da142de2e7da448b8a2c45f69d4a9012dc8092acb5ac744443ec065a4f9395684aadc26e265fc6c4f8bf3e8b74a8c750cb522127110b7a2c4c5fa271b5491b404b712e4ab2d6a21448adc4bd2254b2c54afcad0ca2dd8ea18488da7c10999a150e89a6c0ca854d9761457da7ce69560844d6e30449a26b743a8439afc286d24889160a553b25)
(br 90
(k 8 12 0x236f72251923e7f8f78dc042aa938da5e5585d10a88bdd1e08544526f765ae4888cb46cb18f752e871198893122b732c49c44c18c8a79fe3de36852dc39b060295047a17494650227cab608b91271988897c7c550734b926126953dd1eb90559e65e46dee7d80ab4558892c6363fc558e63dd271b80895c0480a4c8c9133b97349c451e22711143809dc5894380a1488a02935b9011ee7d11246e02972c47f8b18ca559620c930e65589d225272f126f727ea8a731314355879418a19f72f3989fa3c7dc6c9fa369508547bdd270156c744991e23cba4392f225014b8479cc8328640511479117d88f419964448dc052687282888ab60c4d5a2b49d12d196899ccc425a4d2751e4b56e65a444ea8a16e479fe9196c445693f8e8498891450b1da28479265b0107d9cd3e65b052b25)
(k 8 12 0x2149d2a424d52126a92752a4b4a1484b142c5c404671e480c6d394284466b2126a2267a854e8274c799a267b2369ca6ca893a4a9214050a7313a4dd558da4d52fb0889633d4287325c3989bbdd26a91211ff119e86358a16ab092428894280843a26976391331c46ca123ac789ce5210754f50f094291117e0e6872c9022fd43090fb2a84bcccd21647da3e8128613214e849c842a8d28e87344cfb3f0a65fa2614e431b142476221a6429d24250829c7d362059647d1113a7b898cb20521444e623d372261d50efb49c25521069b13e5593b130734f8fb4da5432e6e32c8f2989b32cfa87226659560ee7d3ece641afd8325)))
(br 90
(br 142
(k 8 14 0x9f25cff0de48d0e49b1c1ce5e4b686ab12e4f8735589f21c6717d271b093a8849a86c72ae220874988b3b87954506c725aab978938da6420d2321c7332828b2532cec929f7579ea3220e5628691c44399239fc94ee1cd2d15db08a9216571b27e93a36574fb9da565752bb195d91c4433c95268f17a256968ee5ed0cc62f4ab91a0623c1ad5f95a0691b1cab1531b49adc4b83cd0cfb4f8549e48710a954789f0f23090a8f4183ccbc4bbdc3ece6955589525e8fa373f127369521b4a97b8671cd2a8f49ab4438a52aa9712ea9978a9127438aa995ee930fa14eaa978d9fe0e6970e6a91524b88da5ca99e9ac0c64e3b87349c9936a1c58ca949863a9bdc54ac51ecb)
(k 8 14 0xc1444cb0571fe8d43945978831528f11e47d1140d066592f49a1d5a5742f61688cf43fd1a3057b31039c6d7a81d6421456c0e162164f97623454ac949184bcbcf70da979ee851ee998d89a8da9727c990ba1e66a2164f957432572336a3e221732f172f7036a1d2f3dd1ea511b2e68223c36ae65e0fa97c6c97ae6469765893a7c418e68f0938cf434f88347d2c23e227fa1c41873438ab1069f3c8369cc9306d31c821b4fa84a0d1f2f08f49a46f75691f46c2e65e2f63723039ab6862b545978458e6858d8732cf3108f304ae305067d92c2c18cab46d2b3fe8681a4610e499574507355926b9979311567d1671bd2eb985841a468f2ac2567d42c6ca1a56b94fc452b2d))
(br 94
(k 8 13 0x2e4952b4249725d8b7638f71ef1ba79f42e65e2e5ee2e57e136b72ed2a9914a4dcff5d8ad136a563c9432e522b4cb09b1f4ad2ba163a9a92f2fc948834d97e3fd5a85928f71372f13650adc9aa4aad6384dcbc50adc16f29979eecb5dc24296364fd1b08db2d0af7ae824dee2950f1b7d8cb1965fa161215a4da1c26c56a1c875111d4d9971b25e15a739b873a5c2439aa226c8ea627d9ce3684afe4aa912a294529ac8da569e15a8508397a961214b3de522469b63a65099a8a12469b032c251b4f88dc8d36870ff5d9272ecfe13f314288da6c9f39a564ac1)
(k 8 11 0x2fc7ba3665c8426c81afd32478732ed97091255f890a6c81afd3244448e5e5152b254789722c931cc8f65aa418c8f15647a14478e690a9423e5f3584881bec418e681c258e1261275f4dd0b0913784a425452a40c9d9cc93a2bed521cc9097e0ff90a851f2aa5c4aa4215cab23e122552163a141f50e5f88f1364450339bed2ac109547a0625d9618e1f50f3f4d9091f73f11b305099d92388a3ce62431f23621e7efb042c752a8f49aa64aad)))))))
(br 101
(br 128
(br 94
(br 120
(k 8 12 0x11a7d0ee1c50e0e32f23a651dcbf5ba644293250c8d21497aed6e9b0fb4551a247152464b86560cd5321f426b2340d0e3b60ac142a7c1f64626c7d22a4d47dcf47d9de3a6b9788b116fb26e4207738a2c4d854e9f1b4b84d69f27459f60a1e69925c4751546d27a993581a2d7ea9132408ea4288525626a348fa4efd419051d48290a3a9653616a670a3a5eb58ea2a11e36455358fa1caaa6a8aa0a4c905236857693d4748fa6a415ac9ce212146c2668f1da191d3f460cd63e8726a7e932265da5a8b53b4823b4d222c8d906b58ec9ccaa3)
(br 92
(k 6 12 0x11f46d5315397c8d031032665ea0c4c4c8b29f247e52850db354169e26ca592c8422cda24f2522d0a1dc6d0bf3dcfe5b985331513625e855b83686b42cbe6b09090c8d29a7a127692192845c7e6afd)
(br 127
(k 7 11 0x84906a110ea5082adc91a1d0a84a6c24aa191d496468711da18870857691727a9c1536c1046a1d32b507ba34995b892c9cbf0fb054d82466b5bcf4f70d28eaa70509398ea691afd16a90a150c92a2a5aa34ce23ec14242129b2c91538909455435112352d8223a715a87f8ad0d0e22a8d2a487d0dee14220cc32524a2fe3a9923a41ad434bb64ea3)
(br 141
(k 8 13 0x14a9b224ad0b789943249f42dcad42c845092310b534dc5454d3644d6f091364495afd15a3b48526e42284a0a9e710ff4312e42a6c2fd33278a891a6e121da92a6cad47c42d55faa30854252504911e8f5d47d0e20b5d3ecfd28dee1da4720b2393b044387d4988aa3b4323afd06791c9d46131a99cc1ee82a274f4bd6e469f52eb51252d44d946572fe4e474b52647da4c508fa5fa2dee264bf1f62fce23ea2c278d639a4d6e47c40a6c4d8e63aab440a849295d2a74f829f52ea9)
(k 8 16 0x146b52a4fd0fb9aa4a28c9b49c7baa60b2126a828ed4156a3eced909357e88512f3ead65b13135898b7918a92ae9b2de5f0914a44826cc254d2e573e85b9ee519964213228c32a7d0b350aa1f43ea6d0ab784842a7c4082bc7cf742a8c226062b8caa57e88910e2e8aa414e28508fa2c42bb4fb13699ac8fb264aa266126506592892a6a654ca8c42503439ee93a849793e1c4e62647d1c4aea56083b9212fd6f3f24e9ea0a2fdfa47cfb286428b0fb1955743cee5754f93b04828459f7352a8fa0ae851f48b52895d74fb8ebdc1fb254d52e4bc5512f3ea156e0fb357bc25520ca9320a7ba2c3ba4e7b871439095ba6422471438772249799526a50ee1cd124f50520b5b1099592d12d5bc26a72f2264252d97c0cfa9711d3f4ca25e550aea51fa1964f1d38a8d6b29)))))
(br 84
(br 86
(k 7 13 0xf74244be13254142bcee5b92747dfa3ee0a0f27d8b72829789cbd0f1133ec9c8ea4a849f72116e1e5094bc0c5f87da4cee2648997f1d5bcfce7451252d45195e4e24dee0c6469327f14242662485f6935b8b54952122649cad2f1b073469322349957921415362d546ff)
(br 90
(k 8 14 0xfd0df1d42a8c7b8958e71d5ba2c295fa40d2b22e3a9707345881212734b88125ef121e474fd899cd26772267b84adff67246a492b46d232bd3c97a0a77458aac0c81c95353f4849fb133dc48c7ec4e6a3c4fd81d3c3c51d4265e899ee7712f91a273d24a1e68b46e0a7b88189cad2e7d03ea2c424d63c9de5e104651e64e23b1949d2f7b84147489a367b9f5f228c4bc833d0ca4d52548c823b8a58cbf444cb6918413e85bc6cca1ee6b8cc767e23b2711da5bdc194711b67a25e3aa524648d138e91b49cf7829f6568f)
(k 8 13 0xbf3dc5f2bcca24a459f6652086522a92c8cd21357d935251f6899467b8f724e8fa2c1ce4b3f5f9963a4943dccb1d24b0314589cd4fa23b47077458fa12345afc91a3c7d9fadc2067996d23091a3e3abf45c9c8ea528dbdd0afd24e4b8459dcca24e9b25cfa07dd1cf73b92523e8b2b9034ed2522ce71d045c9d1f2b9273dc928f745d1ccafd94857256f7256978d88d17e46a8c3ea6c474ee8b7f88d1f484c750509784a367b8f77e9272827dbde3b3b0651ee7d8e8f77ea2c48d05aba4e4bc951ea5)))
(br 124
(k 7 12 0x85304fa305f6ad11f146ff46d0a19535494578a15ba143fd0aad90889a3c4d91f51bfc50d5f43c6d82ed0a5c4d0f3dd2623cad51840a4c4091e97a3e10f31a2447caa81ab8892b5eea3043d0d1f4488f40a5e321eead11e0c3254488156a8c8d9134091e4b496a4a6b44cf75ca5d1a102930fa4787d40a5d6eb5)
(br 129
(k 8 14 0x849832912546ae48a9098e90936946409472dc1b53292a5d72ad1212fd169294153d25468f119447d0e89abc45a52b92fc58a153e24e8b053104bf24e654592792a3546204b95684585fc7e4b291254bae54afd15a2ecaf3042bca37e84f86551cd5828d049cca9f5d8bf518a2d1d5e5ba16520979aa4ea311a51942bb1fa28d1aaf28e4390951ab5020ca3badc2dd321dc3ba1d1aaf182428104659ab04af46a8de227c3f626af2269783ccbc7ec4c8d0f2ad9aa4a975cbb411729438771163687140a1c9691d2251644c408b2103457dcbceeb74c85724ef121242443a4f1d789b44b4ae4b41c63eed23efd43a05464246d0712265e8b089978ef291fa116969ad1346ae436946212ed4765ef111a44c584fb29968448e313769137ea052eb5)
(k 8 14 0xf34bd5eb92c4518975796eed16226d5e17ea33294225d722bc2bd0a2fe4ea176a3496a4e3193630492ae51a1b44dcb60a304fb8e9231f7291ee4b8cb1b246b97ea9449515078994bf8fa2644cfa2edf73515e5f8849f63ecd562857e88b53cc14548a983254248a92782a4a3f6127dc8496a1260860995fa3051e1e46d1fa975ccd54a115305098e92582a431b1214d62a425210fd3ea13354bae55a2b4bb1275da1442c24495055c976f108f4283c48f31a150e1e31d4164ec115e5d878abc93aecca1e3479281951a195fb67089a466557d1c28d7e23ca120a655dc9d0a2144bc6d5b21044d0b290b3aae8d91bc55e49c909fa78a35762ec48e3ef10ca479e285608a2a12855680f29789bf50907941646f15ccd5da9f)))))
(br 118
(br 140
(br 124
(k 7 11 0x1769512a2e45c9854256c5413ebb28caf468a326e8da3e9756bf47b851c5c51bddfe236955b95e0af3a9ac8ac4cf712e5d8e65462a955ca443084aa5c1432ad452a0ab5132a8c52c3eea2734984751ab44b946fd4087bae43dd135cabc20e9a54d1bbaa5522b5)
(k 8 14 0x1254ea849b88a995eeaf07fc94fb414654eadc4e88d20a9d5b84ebdd055c8414e620a734b898bfc8f519c4979ee915a8972a628d1a4eaec4e8fb4d51aaf14608ea34eab428c585ee4e60b312ba7ea72fba991308f7fa8cf746828ce223a3e47c24a891f05093a8a72fb97ad50317050a5d3a204915a84ecc4a11765ca462a27440a62b5828ad13c50a62a8a72bb0f35b8475da4427976b57f8bb2dc489fe2dcff176fba8a74a88a9d460a23e47a8dfe1265d91f511fea9ce5f6b58b87fa8cb70ff34aec3fc8dbed6e910ff408d21fe7bcc51f1eefb56898942488d3150d2975b91749d2513f54d4324bdca6a4aff24afb5da76429505ca444a8bb90a762e454a892745e429d828bf26a4162eb91460e2b94b93aad8489d24ead13a5d97256c5dfa9f))
(br 146
(br 126
(k 7 13 0x78a429d13e27d218b8551028d1d606c11161f7211f7034eadc8b939244c1484f14f8913c5f23c4c11fe911e23ee429d81abc505214e92128a34b04914faf4818a0c0cf95b882c0cf9578913c48baecbf4f9f427c82a5caf4083ec4d2224e49d3b0540c5fbe5e2b9051af6821f29c88781abc23a3ea34089f25c7f902a31021a53e9d9085f94643a4f031274fa072126e45e9681be582ad)
(br 129
(k 8 12 0x45c28e2e810ad8bc849504e9e23c5772f4fece7f1535f8bb22690abcee1e290abcbf2b50e2fc5d90f673fd0c2e52245c52e2f214e85191f45d3f2922e9d6093f47c1054eae4bf4f947570b98fa5de33509d5e85cdfea10fa4aa75763c43c53e3c52e9d5c890a7441b055a20451942ff08114230cb6824d6a218c50d06429d2a67fb04318694a972f15fc9c1ff210caa1428ff12ab9488890ee99255e21132fe82610958aa44164913b8bf5e82c94b348eb314ad449797e224911a4414abc422631942bf9394b0ef538b8bb97c853ab7)
(k 8 15 0x26e5bc844e9828a85f95b155baf460976579213045c8775795a4ad451a21489a445452a90a269d5bc5c30415d3648d1a815185d95e51d4c2355e17e9d5ba2e42139938bba896f173c42755a49d7626e9d244f35bc852a069519fc45d21348a346c244a32fe6315486a69b05fcc5214e92148add7aff1319c91704acc57a49e2f514e8a12f4ad2dc50aecaf1f67fa2e5b89522c2266250af64e16e57cdd1704120e62a186950c9cc612ab747893904691023da85769d90893a849d26a93c5c4e92156a7c20e4e10aad24ea13f842ab419642a11274e87fab50b314daf5822dc2569d5d89d5c92f5ba541f4b99a8b993a7de305057c5522172913c4aa28b136089b09b8aae489aec2862a2fde2a317e518ad26e26c1a189115ac19a82be4250a14909218b8958a88d9731589a444abc56ef9)))
(br 125
(k 8 13 0x122af27c2ecbf9a8a2c0d6e9d16a27278a069ea3410b174fbf55e22c81abc9097a45e069d5ba244e8a3a2f2922af10bf98a75760719a91b315a829a429a6424851722f032434d0ee5fa16629d5ba5445d6a8a9150b745a067ca455e2553122e45d6f030f17e88b1ed6ebd4e91b1fb134144d4ca5fc544566a4e5fb174fae451505609031ef210f7a797f153f84aca5033e41773d2fd0a4ac8445cf75c9315fc551a129476069d1f2274915e97f150da10e9d2457a274914ac856ea10b78188193f35206b79884aa4c8ba7c3d903439313bade422045bcc4a891b5bbe56a17a7ca4c2628ec0cf9a3a2e9f6089d1fa81121b38fd8ba7d5ead)
(br 137
(br 124
(k 7 10 0x85908af7e96a890bf519765ba2a4c56a95048a545ba16422de120975ba3e2a60a843057e4d531a584d96ca0aaa98a5e362aa499cc2b926851315bad442a2aaf1264853139a5e6ead1765781f4812aa5e124d4af1512066a977e93515138c549abf5222bc98a349abf56ab9)
(br 129
(k 7 11 0xb50974eadc608a339871234a3112af12ab540893d9c4cac2b724e2fd6e7d0bf9394d12e33d856e954ecc45798228a84a1502234b9ac2438a6ac2534badd3aa10aaa62bd4b828caf46c8509146fd4084f8ee5850e8b89f21e4e632be1dc9fa1c9749e82fd0bf3badd3aad29648846a4e7eaec96a128a9fa914f85b9ec2369677578a8ca48a915a8cc5092522de5a1ee13613f52eb9)
(k 8 12 0x9acbd370915149ea61c498a6e5f0509b28d5a5cbf4194858b91722e4bae44bece8b91b4bab66a49c4249d5c86321271568a3a4ead60cd44e9824d613178284083ea12819a8a1a3e9d90ab41c4812462eb97ea7c8d94346e2a2a2b522ab725aa8c5e521515a893c5e5a25f2b8acc60a11aa32ec46ab44b84ba76beb790a542dcb913a60a2aa1948a196e952b42756ea190951284c11515a8a32b4b73c8854e87128e9ba669b1432760cc60a13e51ab42ce8528c975684ec5c97508975ca6c5689d5084d4fa4acf6975cade12102a325c48ae5fabd)))
(k 8 12 0x4e52d4545abc49f22a9ac5c1e3494c62abd0f34da4f210ad908b9204569729f8b8ad2e421d1725e8a5adb57b09155519172aa42c245c95b154d848ae66a304b54b45097256c5686f90c113b5550a623fd5a5c89487d4e8bf0c1519c5e3311214eab425e5e5fae66a13abf3042556a2255e5fcc42be422bdfead0795797e1e46b254bf4bae51a284b92b42e4b578a54a3484182a19482b50e9d05533a8dfe12aa37889d5cafe4f0318224699c5d5e5a89b0f14f8af3296b3d17a7c9e240d3abf5c8bd3e42729ad85461f2a39ea04515354f9357cb0425e36455fe2f4f99bc855afd)))))
(br 126
(br 140
(br 124
(k 7 12 0x45d0c998a32a62e8f47c5513e2ed4647c30a7a8f549948b88f46c57946ff3a89f22e60a8c8b9eea932d549ba660ca35cdc7f8ca25d731f45c545b889a3c6b549174dd461851212f212457325051973558bab44989fa44f74794608f47e2e7b84f1cc439ee619ba8c47d02971fe47a45123048156830aa2810af9b9337ba4572b5)
(br 129
(k 8 13 0x8124b2908bc7d46ff15e1ad5245d46652528b95e58ae422652244870b145a25fe22f5108794b048babcca25c8fa2d72a51127d85f22c40a245288151996522a447c5f9390ea37f972b5226439468288ba8d211f70541879c94b517e8b12149e829f917475059985fa2c4bad686590a38b8bf4596b1f2ae4162e22d6efb4493345c5a917431214b8672c5171f22efb5ca744f96e2752e23b27146ff9285192e4f90646d54515471f8b88725ca35a828a818ba7c8b96e43a75f6ad)
(br 139
(k 8 12 0x1c4b91d460946578af5cc942ed3e3dd5e2bc47a3ec1518fb23d450c147d5552651765b91328e4a495722e4b708351a7ca93286520c5909f5c839aa4ca8f3ee0a9d0453ed6214682b04ca484b15c86094665274389628f12e45ae53e2768f11a4991627a94a8d1e6554a941654a4e92e25dee1c60a23e891c5461147124e595888d28cb11460d257a8d631f162fb4088b13d4a4b1459c44091328cf714a84d4c572531d3888ea668b58a3d52b508920d5e1ad2e5188920d3a109a0a3a730fb82a7460a355228c51ad40d24f4993e57bed02ad)
(k 7 12 0x24e3b9eea50a3276b13dd1e5bad4898b5939133b88ea23135b8a512945ad5ee651f64ecb7aa923444ea13b1d9288ea229328d6aad0a327ca93281ad728b7988fa2dfe454173274dd1f45bcc2a51545bfc9385c8ca8b06545c9e6606547a2e6f054e87d8fb3492526f0584aa55a24e7ba3c9b9dc9f24e579272bcca3dd27115a1a3e975ca2d4b21))))
(br 146
(br 86
(k 8 13 0x9f17e8293745d46bd09f25cbf28e0617f1b27552236bf236a35ed045493e26c9f1095493b4b13f5489d2be2f2313e274af8bbee2622e9322e9b3e454a7e0a2d49d439274dc27435abca299e2e3fe13671fe849f31f51a045e91d54a06106224812ca8e2e0939baa428ceabd8491717f1b3fc3f94628ce624c7d54cddf2c120a8b9fe28cb921243a769645c30ae52e146f911a34a12a99b9370b94b95f1713751952ff3585922429a128530445d3e9d0a35e9174f9842fd3a84aa6aa24e9f09d4bbce864dc4266ef909d4194681bfc28d0a27d0627caf28d03178f8498c12a49d4fc5df721)
(br 92
(k 7 12 0x27cf91f31309d5e9234fafc94a2616b179ea044f84544d7a8182bd0a206975ac142d51217a9b27cc31340d848b8bd17b178984fc0c4e89f48af57f5120a81825d0b057cbc44089f48809ef334a2d1708b4bbe4af4288abe4ff2271728e8ba7c7fa2e20abd1a27c4684da2c7727cc2975282096e45d054d8414b88d1f7535faf420897479f651d2708337b28692357e8b24e8ba7d3b21)
(br 68
(k 8 13 0x1053ed6e9d29482946909822bc57a8c209f6579215057651a748986951ad503171e23f98249e421474509d34881a2aecc18ba7c409e2242ff0b5409e2975784ba3415c9740ad5461fe9117f414854a20a3ed7eb71355fa0a45e4277226828ff5050e5054347d46814e8489822bc7d171468122e22ea32fe8224e8ba8d056091790a742fe3e93bc53f03047de28d5d8855b89111af15791312278a5c52e3ea091f78a8d6af9252409138d93620ac118248c6d3e0ce61282b517e10ebf7fa454a2071f3ec7dc147dafc8188725e2628efb5fd043fd178f9177dc853abd)
(k 7 13 0x41513089a377156c7f2dd2260afc4f9028285a95e8189c5c4f881898813c49f2949d828a49169d27d7f0315e0a63ba5d6af92127cae2424f95256148857c5c488c22dc8f20c6e82608977887c8f940d844ea3645e7a2bc8d93a41a3d0445d1ec1899493e44de529e93af18288dd248e9168491d4a541524f98da448e91da0903949f24a692c12068dbc57ea9))))
(br 125
(k 8 11 0x9d23688a0aa515e29415d4ab145c5cb3a8e10aaf13abb20ac18ba7c1ef1b0659bc153a2bc4690514b21a989d58a2e2e05bd1e2251e6a2fd0545a76061213c4ca2f88b1ed6e5fa757a4142071182994bf14a828338be45c0e6a4ed354a481c84cb174fae407b90abd520f61fd6ea90a2d86669a917a0a43034e8a099c4f11d484e6bd27a9f832d86422a6f72424de3a7745ce6a94991f0b988a3f6723a9c840e6a9d88d1c13d409ac835795551452cf5822769aa7b21163414ec5d3ead)
(br 137
(k 8 14 0x535145ab042bcc18ba7c8b945428faf908fa5e2240e3a28c971414e89b152af25e6e590970f257982a99b91123b414ed544d9264085725d3b1f8b89d12e6b065498711852e1464bd444993e9d2cd547c842a744fa062f1f84869103030c19b93747d02f907347d2646d2ea95a89309e9b12e49d3a14b31a762e9f0e246c9d889821378bd0425c9f38c467a5051127a4ec5c4ecd6c20ea9b27c4e8ea97a4aa4409174cd2d12f2711db0935476ab414ec0c2a497058cd53649b066e214a923a9aa82978dbe4faad02ec9788d14fa8484bc257a0979396b118183491a970b5a991a58a04578819953a27a4d6a26b4b83ecd5229f0774e8b0aa26b47c88aa3554baf62e12e489454d53d42c242167a9bc5c46842a6d5e5c5034888aa34424e24d4faad1024891740e42854bccc446669aad5f2b9)
(k 8 13 0xa52d5112229f3e415d62274b12d5021a4c14a488d153e7cc5c40cf927c4f9969e1454f9f3171174f92f0344936274a508b579174f994274a5459038ba2425d16849338ba6e4223caf22c9f14a891238b93a52a6d62274a514a46a5c4851a454a513a854cd6228a58a14b540c5c4452345a120834bccc8a89752c8e2e9f045a6cb142be67a25c4a5353ea129f09784af4f90454c691a06674e83491b034ba2d7eb9152818977c93f2f427be4889f2484c29f13a1f290a5d730399820546f95a9211260ae304cb37518b94b8a35abe61224c4ea7c971231834b4f852d85114b9e47c87c93e839989781c844fac491a062125719d35515022969f2053a15c677fa8e2ead)))))
(br 130
(br 140
(br 78
(k 8 14 0x4547b2a63dab44792f4592f889626506584a2a9f0ad5488ea8423aa927e4ec192832c9c5898224ec1479435d0c1478a950d1450c5516204b123d313056a1ee929315555aa984cac27d5a257373fc1a47b295524fc9e4a23c3da849ba5ead27e121dc2a47797a66f77d8b90b997adc99a862ebdc328652e8a96083da3ca192cdc609615343db052a304ca1433750c5091e52cce4b2745c8416a45d5e6216a92a12b7958a128aad14225c83a1c942c52a2fd4f17cb217e871ecb150a2c98ad64f0304ba4c8344d53979219a8ad306662e4950c14a9dc588c2832384a9dc831fe8124299909ab856d5cffa8966622a52f2244a9628309719c8a811628b5084593f510ca7fc849ad15f62a6632c4b70c12c4e6950b931a7c13ec1254ee23aa99626539aa51f17)
(k 8 13 0xa12c43ed763ed632129a45c8d9eefb3688b9ee4e516b18eaa48b9f645e7a2a48b0ab171623fcaafb36881cccaec94fb0b17f8b147c5e3ac109f22e120f75d95e20d632111e4b8712855f09137509628b3683888ba3cda9f22ca884debaa2c5e7a45c8b13d8bbecda1fe1b51f178ea558223a9323a4aa2c368c12c63a8f54a944496211e9711ea32c50222c4591d44a8c4097297819f21b53d4748ea2c4f4b14ae3a8f54911304b114558a2a45ea34d01fefb34d44c18bcf4544e22dc8b0b28f5888f60c752ab514657831abe2e295f68a830a7c40d024fa8c2e53e97848af3dd1b49517126fb0734b8909cd2626c9f40c255240c8e94b2507ba4d5281c24fb09b24ce67f8b127c453ed03176089310e4bc0c40be40ee2fa0526a91027b839c5ea224c8760a556aad))
(br 125
(br 84
(k 7 11 0x21213a772fc81a88ff23ca3a2e9d8893d102bd27c58a3c3dcf6aba068ba76627d129b997e988bf92a7a24c7ba2d7aa12929288ba3cb7a78889f48aa421c6a260c7490a2260a74ee2421bea260c749d1fe46cfa4eadc8dbdd7e4443066ef90304da732752624c4598c17482329cd1f179ea547c8f61033f9313ba755e45d3e3dd2145c4bd1d3e498a427c931a8a4b533b9cd26ad)
(k 8 12 0xb53e4bd0c11b56210b2f116f7173374e89f5680eeaf2c4ada8a745453b47818c113760ab5f27f06d4a94745cbd4f84fac54a45ca557846df2ad1c56a1ecb122d030b12e515a3a7ca8a62908f622b174f84555798a549ba2eb91174fab562634ecd42c52a2055e2b4a8a62475314f562955a850d259b98c770aa448999ed728b0c6498f61213dae5163baf445a260c24297d1347527171612c51d948b1476628b8aba1c47545329fc94a2c475454c5124c55a0fa56a046d1127722ec27b97c0d3ab7))
(br 146
(br 84
(k 8 13 0x242a8a4e9b3f916650ca810694090945c9724cea42432c74693f881a5cb704190c9cf69d2a23c67a30494bc41ea2f518e83dc84789a4398ea1dcd21dc9b3dcc4989e31d4ea5425e4fcd6124e50950884ca49d9890915e848ff53c84aba7b2132f5ba8f29127aea762228f2914745e92ff09f1acbfbc8bd98845af49da4a044da2e276062f4479371da49842fc8ba6d5d5e93aa1a893d20751095cdd2747895ca484cf52eb5081978f618d3e5dd4349e5625d2781a75e27d22645d5e8493914230a7b09484424afa9a428bd466e212a32bc6095784a6dfe4241f50a84a8484b05212123ed463622f311531ee622fcfb510bf1066b090a150cd23fe624bd3784c853aad)
(br 91
(k 7 11 0xa12b4f12424a9215684767290a55428508da524a51b30af43d881ca65e7ca043c5f24bd51445315ea252e2055a3fd110aaa8a0440e3af14aad4246a1bfd161e721959214c57a0fb5150ca1bfd278182248f45c8449e6250af4a5a8650dfe484f15464f033d89891e8b2132b26289c5c90a1248572bd0f15c84597b519895184c0e5e0778197a612565ea842c8594abc63a9d)
(br 77
(k 7 12 0x8b9f213156a047ca86728492d0c2ad90a148e8fa5c92d15576f10a1a632d22f1d4a8952047caca9ea146156b0449e22608b97894359c7f8f695c9c5f94a4bd275ca2e42305211022b4bb4ad462e9d14226e7d286a2425314850a242b90b394c61a896490a12a8cc49083d90699c864e0f665a8a853a1846926e93a6aa8964224de224c34310a408bb49d3b310697f899d74ca0d2318f7274ea8582bd)
(k 8 15 0x5a9f44faf49084993e856089328d6aad26e43d033d94745c146a2789f53e9d1e228d823055a172f12222e5e3034853a4c5212741a53e4dd46c15e857a74ad0bf4e897a755b03059195822853abda885cbc4c1182bd21290982ad1219b88b40e5e2b421ef14aae4f606590ae57a424789f53e9d9a9fc6090328cad5a9513c51715a50c853a12150afc2847f18c8f11e7b90ae490982a51123e8c6b545850ce5210b9889532b41f57656c0ea218cbf2ec0e7652d65d91f333dae6429d12d275179884eda55188ad42b49d208a998e620f7312a94a8eb044ad2647893319464ad6af14a856ce5213c456b04958b93d87b988bf0fe3187b18e6a81ae5e20fe239947b90a753e1429d142c10a8a84614e8a114261608895a98d7b27))))
(br 139
(k 8 12 0x12d2b44f91e4da75633516a4eadc98aa49c8bd3049d98c9c4d8b15b9521f4a14e84ea84c1aa96d49c9d989094b49d4d44ec9d7333145549315a8b52a55e153114e83c93a9b2de5a1c44097a9b0857ca5eb70aaaa7315688f27542a9848a14d52760cf44e89b5e813cbd98ad49d4482a502bd0a9328815ea7542136bb0e61f51ea90449627398ad41a47d88a7498b052a16a54a5c2a5422d4a998a046095e4b93154cdc2a6622847d32a755b51)
(br 90
(k 7 12 0xb3a3d3111e8889d23e63271025887d8892d27662b7013b319ad1d0e2bd094b898a5e4e2542b47da492f49e629d5bc0c5b95316f494a8204895ba5c5b9129d98af44c55a16298a5440ab56ef92564b895cc48dcf52a07398a4c8da5d5aa9)
(k 8 13 0x2f43e5032f6728545488a5a24f11a8a2a49cb7256565ea069d304a892b3e539207295094546d3726e8dce42dd4329a49534d52b3e67a98aa40bd30a862a26a952f5762b55e2f450c0c4d53e8197b3913950be49ba4f314292b2f44c56f034e8bd40cf96088e93b310f637a8428b2f4de92ad1295085e93a972dc94d1d37a48f99e8734a49d257274de627d54ccc54854cbd6e9b89baa57a2a5033e40f69b4b89d43897a049d5baf54227426a8129eb74baf57224ca325c9f0a32f66e630544c2975e842cddf29b13146c4be629d4b898a6c4c5364c52677262979baa497897cf65625d7a54606284a92a2977cadd5b09))))))
(br 120
(k 8 14 0x11a4dc7c5bbec8f9f69f2a44294924eb98890f16eff1315b8b75c94c87cae4a2a49494788a3ab72625c94928f3d88cd5f6950244b9889f32b4a844be49eaa47ca0655e564fd2b9ea563a4f4f905b887a2cee959e9f2226071d7d87fa228ec9c4a61e8d035a5c8728c4a52e954684ea54a39382cc742263a1a47b25e8e8d2774ea556f0309528d1a474955bbe44790f425034b88f25e7a0949dc94cae1e8aa34959034ae531d0ee5b88b16f3f8788f16f3f7fcf52aa992ad440e6a4d55225d6a2529e9329f0ce234aea6cae4ca8c4ae3a5252b8a91d3fd119ead52a4d49b0bf2229b8a9112666a9d26a8a9034551a12a6f4da5d7226a9f2a41764ecd53e17f1522aa797f31031a46233d5ba542766a07b88a2a9d5bae5f6bd)
(br 90
(k 8 12 0x11b11f133ec10e47ac63a8a9f6b70972c51a5b91d5489592b58c748dcb52a11d9ca348eadd13312367f8399524bd448d9fe898e9118aab44551ab90f340c8dc4d2e2b4408c2895181397dc4d2651ab42444ba04c189a366a11b89a5c899375192ead22a9554830cbc5488f2052f130a2c4d2e8915240ab4289528890245522955bc94184913051a095588952e5234d8a87fc441748d2052e11a40a5deeb92224085d4898217639a3d6295968910910e6c1a88bb1524dc32c5ce68f58a5423c4a9467bbfe22898e8892a45465a8114649b055b19)
(k 8 12 0x3fc609524f4b742c5c549ff0908d254af27c4c439d55518da4d5224c39a5582fb1fe5c92f2aa50cdc5192e4dd531f84842526731435bbfd1b2e45cabdf7151372054648440c243ed0390a133550d0a1f73f1133e9f6af16f0922e8a89ea06133712a57890cdd3642546ff0851f6811f6ca45c973aa2b1b5491f3ed1710e8bc6c5fbfc84a6aa19178ccdd83251097f85498337182429531b0a93066f1789860a84ad2dc3283055b3d42aa5f61464dbfc4b90ab99691f3eca12127dab44288d2162608b4fd0c89adc89a6d22b98a89711726f095ca444ddfec11099b88b7faa44b9214291b1f450bfc3d8fe3e85d18536b94882fd168d9f44599552b71422e5311125cc850a2728ac6c51bfc81a4227c30a6e2ab9488b74dc4ddfe8b22b1b5491b3fd3760d0e4abd)))))))
(br 95
(br 128
(br 94
(br 84
(k 8 12 0xb309213310e24256e0a7093b4fb56a1c8d95a4691b42a7c5b81866b0956a5c494769f673a98ed2a284cbd113f421df684c6e2615492c25e67b07dc6d0a4947dc6c42c25fa2051b11b43c8d320aa4966284cdc84a5de69b1e6889fa454fd8d81c50b55285ee4fd1b14c4de7e1be371d928b714b1b26e8e91b8a954294d6f74c89f9a455768990ca7f0659b91b3fe2a92a342862a0659bdd64a811375689acdc7ebdcca8584a8c979fa8d9ee0d3231cd6e44439c951b15da9a069186b39ade6240ca38f8fd46c773dc24a694be46b77d84963ea31dc8d92346dfaf70aa4752534827a149a95492a6b5d989037dadcca1117ba8d428b)
(br 81
(k 8 14 0x7695cff26498a044918430ab47fa36590ca5295a508a54c9da3dc32adc2f8ca9924e5bbb42963e46e632542c842aa624966e2949b0c2b72a6458494c8a130c9e3654c8d16e8b495ff1524a165322dcf745a3e13265214a547e52494528aa2a290954f732a642790a8fa2e6efd02ca04659b8509864a4bd1b3fe2a0da835289acdcf7092bf5359bab485a6a59dfa26a6b5b9650b0909b4bcb745a1216e8b26b09429095292f23eed4a91d5546b10b312124c64e22d6e9b29532f1)
(k 8 14 0xed4d95c81136309164cae41ad6e79a9e01acaab9979e7354c8b70ad2abcdda10669294819e6b992c842e4c22dd1646cff1031fd2f919e63d906b94cc5420d322656e79bc4338aa7b91615b3739879c7e360832aa64a5789214a52d57459cb706b85a4689a3f512acd4428552166a25f2340e3e8b08b8fbb442d2346cd60ba4c90a838fc9572fd0b746841ae53212b4dadc0c7350b23ccd72b4dae50a3cc3f53526d728523e995288986d21506b92ce988d2469cd5a16f154954309)))
(br 118
(br 84
(k 7 11 0x60946799d4a29f647ab423d4679a542a8ea4a88eb0646798459d479a56927712587884cde46475233cc798ff919aece1a5132764ad23abc7448e77094785521c91d5c89addf6851fe43c97c4e8a4bc4a90b258e94d4bcf384a84849fa1ed2f3f62614592c9c2aa129751860c8494a6e78cfc3490a23ca356d15e71f085358a3494f3409294944ad54979fa21eaefb3988b11628ce221cd6850aa957895703)
(k 8 12 0x1d48581bf479a8440d16484f14aadc206f33c9037e90384ab444d3e11a9f81890a164a40de621446c0dfabb16e0795bbfc4790a3cc85509278fc841a6564d63ef14a834c7c1e325939fa854f92d285f24d4f1102788849ccf19a91f7ea5c7884c52af19291f7ec9c3c52ab781a8c4694226cab2dd0a116a32ae06206a328423e6aad7c94523e81c9481cd447d039a8a2a851f93ab439aae4853624767207579a90324689a072f063a9a072593a153ec1))
(br 126
(k 8 14 0x11f0f751a14569253ed4a42d1f54d2344cfb4291f0677da9447d7247d4660ab492a12459f6859aa7c3ed4a296220ca6924a43ab43a93f92a963e22cfb42479c7c4c9f623e6507348ccb1d4588b17ca57b92384cd44788ec7e4a164529ad32222919a43591f0e67ba466b32847a8d231ccb31d45855c4c34c8df648c91c7e133f42aa42e51a1729908ebc4b942a2cb211654c94788990854ca5c8b5cd3c518a345cfcd62ac9728c41a7ca914a1121dccaa578956106975ca642a5e2559728b8f8abcfc1dc4694a875d9562e48545cbdf703)
(k 8 14 0x9ea3a8515260a85110da789214ad0a285832d02a546a11215189ba7f1d54a1636285827985ccae235d182788a18e8f196c9410b1b23ab7227115491128a2a8da8ea8582fb1f69284ae3afb0a395c95822144853584a8c237238491d7db053e3cc4c92551957494fb60c7606174a321488a3697a644ca1292a3c4951b42a233d11e5192579a34305f7050998d8555828dc8c42a3ea325f0384847c4460cbd1b7d9514249188523d472b0d648d1e28e3f3f0877d88725cd70392c7552a51038a881a164a246b946c1b65e4957303849533e5031848ca169aa070951847be447a3e81a549f23a9aa070913e24a737ca06fb608214e651a064ec79cad038ac2423e26222f71152a31d88a368739bec4c9e6475464c48ea3c23e3a40d0efb39c9552ad))))
(br 125
(br 126
(k 8 14 0x16e890857bae41ee9d5689d5c82e68e7bc4e6a4944e97713227218f820a890c67d5d8e65ca741c52219d7660a944bd3f2c68dd1e4a85a4a7c07738a9488c167e504f127e14789cfc8ea272f3bd24609e225291cfce31f9288f2227356aa41cd3a14a732360e74794aa4e21cd5a26c4da44111a39cd153c53a2233348dee4cd235ba2d72bd11647c2748592cbd561254284ec95127713a0fa274ef2555888a75728bab852ca482a74488bb52894cfc97bc55225f054ec944eab50e13a569dc8282a8969d44820a6748d5419d23255ca2d6f03)
(br 118
(k 8 12 0x1134167ea913a22d3f12a42a7e255164153a7754d5c818b9206bb4e91954842a7c43c0c4fa065ea744297a3c6062547d3baa64a9923208540e6290a54509033e5213bc95562ae7ba3cff04ec9490d14ff439ee7354ab40854ac851622aa17c892c3d1544c485314aa4a5ca2d7a0ef2512997a2e060f27ba3c43d2af1078c94e229281c84f14aa2c42a0649542ab54adc82842c750521e44e7e5bc95521534928725152f7142b790889c95f22ac55d5c45ade06c1)
(br 130
(k 8 14 0xabc952aa9054cfcff1535792a74255223dd522ec21e4aa94ea84ab84fcd5212f4a4942ab823a8b4ad25eea98da144f89b3dcaba6a8aa4281a452a0851ee7e7ba544788f3fd0e48c2527b4accdee7d5489f26c4393e3dcf6a95e8952f44a97a9b095589474bd3f351421fe58a5e870d2f74aaa43181a4eea9ab93512328692a97ba3d3b110ab99e061ef213e421eaf033988f274f712544e7e7f8a2a5ea39ff112f44ad5ce68754ab4495520f9486868c8a1a5e21325aba75527712af75089f06399a42950349eea12553a10a9f56aa62211928654c95575781b045c88b0854e582631421ee3dcc7331172342c852a285f223a8b274929259c92b98931484b12423ea769285156254ab4e95b111f24acad3da855209e4ea6c10a952e53a2527154a2d7a2ae9d13a7f0672e5294a844c9494a54b94ea2e06b7)
(k 7 11 0x182950e21cceea914355cee1529943c0c275720a3cd50b1b0ab98d0ab705ca1499add3b114ac54137114a97226c8b2e56ebd15747d4792895284b94956e07f81c95152068992a2e5198a903929cc23c9d9a9511cd2a2551320688a36738a826288c750e7392aa440ce613a3faacaba8e7392b055a24aa92b44d9524e813b2b4ac552545add7af9))))
(br 140
(br 118
(k 8 11 0x13e7cae484ab490a12a108d2653e4a8f350aec2b49534820a6936c850950a8c2dcad44df23f4ad4f89f3e440828d02f9a88ad2dca31e6ff90a54d22b4459772b089bf4b730be45b8b74a8691f33b1071f56c84ee28c28e4a1e72f16e519a52b2122a50ca344e4af950a743e86913a409f4ea0868f11f214a89d3e450ce6519e6ff246518714dde7099d8ad3f4a33ce3e2127b92f82adc479fe51ab49fa427c92328dff251214ea1225482cac7d7bbcd42a9)
(br 126
(k 8 12 0x4148e86b2b6471f099529133e87d1327556c442b666899e67fa5a8fc848f850d1f5ca2c286613b973254e95a11393c44771165595a4bd1f549d50518296c94faf91259489914671495fe0d69923e58a2d72244a30b235a3e710ee47d2eb95283ba943fc97a1c9492867304b799c144949922e86264454ce8b8fae53a2e441a744eaac29a8635c9455a655a0a52c4a94a64e732225d91648ae419eae304679396eab1115052e1f27518325568b116e9104fa44ce5bcfe0a9d083a0a9e2963e1b460aa44953a8b93bfcfb03)
(k 8 14 0xb73cc5b88dae51e8b0b9478a33cc48d254325050c848eaa481a4e40d2d3eb064aad05448b5b9e695548a89eea95692112192adc1527d408c2ad4e8156519bc8b4895d5341f51daec95521466f22d82951824950954ab451925125519828b908f32b422e56abb0448656a4923abc95521828b18290c95f29d508589f49d3044ccfa6093a9f15d4a92b4fd2513fa2ccc8d9fe918f72966679d74fa4ac3b88f34a54899135b9f53a03dcfe8a4eccd5aa9888b71533f06d5ba2c5765223a8b7fb04848a942546122ab3fd82a51062842864b2751845cac4466623b4392c9c474ba8887daea4a84cfd6e4948b08328cde45a54378ee4388745a85829d0835453a17216f3f3ea74c1998c10fa9d928518b710e41d5d3b3f84ab60705)))
(br 118
(br 129
(k 8 12 0x2a4ad28c4683ec9552c1172fd04c5468d146a99783e95a9d2e5fa9725e28aa92624c49894325a8931284a0d0e429d5693114298cbc55a8a155521cc34942674ec95462ac9d13a55ab4b915b217e898a8c27cce2b53143a7529092a2485398851f27d33aad83270a09424be633f43c98c9d3a1fb27151506aa989432f4b8892542752a224959f8852f65f3106f4ea854613a60a249502850b41928c198cfc24a98a168213a897cc9d56b7)
(k 8 11 0x143151e72d0a15ba4a1dc8547ca179c8490850c9d82849ee15ac124a26b1f56c85fa9f12a0f7430f67d2127ba3d5a1f43e91ead2a290a54ee4a5213f5098f9211829fc14f716e79a5e274f395a430950aa42dd3a275fa1faad60818d3a54ab4a315213aad90bf492b063e28c6d16e56a4aa91454556e5694329327292b792a74a292792b0542f90a12129b798424f6b91cd6e2e5fa0974dbcc5cbf4989422e55510b3128536b74e87d0e6ad2855221494892c8493cc53a952b440a8546bd))
(br 126
(k 8 14 0x274c12de227d0faf9282908e23e9032063ba75f210b4940ca48ab81d0c8f2431f23e819c41dd1f40e6a7c9f53e40d1f12747e3684a147c89fa374130692274c1819f55212e2a4a338c6ca1a3e9d5ec944444eaa4f92f6122a53225a88a929f40d251524195699a18a313f1b13e27d469d09949d3eab8f8484c192c9cf70424e7115b91f92aa484be51e061a08732ae229d1413069216e3a9cc5bcfe22a90a0a5cb7398b755c0c1cd1e548819cd2e41484cd5414953af93eab496a3e0fa972449d888aaa3f09496422dc3ec460607b3ea5c910919a9034192f47e121de4a9d7c842a6c51cee8313e5551f4da44aa87b4ca12484a8a43430f71f92a5d7ab9)
(br 130
(br 132
(k 7 10 0x5687b3ed1e233508725c5ba3c9d5689d07721d3b3f50aa425698d7d3af90a99787d284ad0a8a847d4ecfd6f030ad2e52e214a32442dd454dcfaa910a5ba766213ab71521852e7b04bcad3f3da8d42bd)
(k 8 13 0x4b44893a60c444464e4466a9f11ba493f2374988aa44ebe42a55b0311b429460f7113cca3146b7488aaa7b1b5493abd04d956912756e2449d8898249c88cd4445224e9f53e2dcc11f43e8e6ad04ed25313e87d56c444453a27b119fa85524c4a107d4f85c94291142a93dc4412f1b54ab44e84b57291142a93d93f39add7a49c4e952ad304568b94c53a0e72f55ade07332224f9f28191b5e85ba4e951025bc0c98af65a1038e881adcfa9512a2de072d16e49cb78d893a6cb796af52242cb717a989f327222508ad25e8eade0628cb75ed453a2a73f17a49d431b274888ad23a23cca9d509290fa50c6c9d5e8a32de07515485693af913e54c452d1422764e5bc0d8325))
(k 6 10 0x42932b9212a1103525432529440c54c7e12236a928e93b04478fa508a949e3e9d92ab44f9360b9218e69b5b848c949917250c252e2b52524a9b24a7354842439c9536b72653a42449e364ec9546bd)))))))
(br 125
(br 86
(br 126
(br 99
(k 8 12 0x4dc90a322be3624280cde3a88d0c47490cd63f03206496760f791c043dcb1919212c62f3b1512e6465055189c451e7313a40d1f4f844c44852988ea42790f29d2421cdee993baac242182bd4063b3745ea62433708ac8443c066f1d446864042064a47ce2888854f602870772f66f2127e15f395c8bd928af2f66f059193f45c91a3b1f0875488b95ca898284a34e623b0142af48e8a9438a3c750b1189a6c17b059093b8e91d13d2c6bb118f890a146722242a3e2e0af2f60290c76862431d17b170428eaa0d564250e6b118994119c4862a243159d91322b215e92188d0c7ba0a58d5c2431124258a16828f9189d2429927e0683)
(br 84
(k 8 13 0x27c3b93e5ba041de4281829abcb789881d0497c84af27e4a9d2268f1254067e2136d44d014968e24ab3cfd47438772228f8b93b7b9cc4f62e1de424451d4393927b412c3219b96130443d0420b539ba2e4dd1734a13219288d8a6f70a6872327710e2bc8f8bc9423c6e2789d26e8b9ad5eb789857c5c7726ef713f8da1ce2484476127715eb708f25f53849538d8a2cbc8f9fa1c9e91d9abde029324224d5e8f97a414978c182a432515397c043da5e2049da3c4c8491517b13a0897c8c32c76024245ec7643373b85ed0501484465254065e8124a8f28247e4288a750e46d37272a0a432525e47c4e2e9b)
(k 8 13 0x1414eaac22a9d8fa6c19d064e84f60a4c0ce5b9ad2650446ce51541abc88a021071143889c468e405ee1731f3dd0923e7bc0480973115a9151068722289a02f75789d07320d3a8709d2e62224ca1a0d5e58676f79082e4af9c8b990c7c23ce6484712e5264bc8f41cec1cc935c88f58d062ab2f23c338b6dbe5e47d4627118ba7c55887154794f893093338eeab60882a5f4516eb95785c8b10ef13b0cd49f90e2dd63191062050e588671354bcf27789d04439355062e4bd6f214ec0c90a2221602038a026b42a6c42892938d8854950140844e6b010f61e4f74fc44818798a9173dc9b42c8572125399069f102202929dce693089c5c44e822a2b2d864337404485059ba2f2539a6d82bd)))
(br 118
(br 84
(k 8 14 0x2bc2267757a0423e779291950411d61819423bc856e121a1c4c4850f251438985d929dd5e9d15e202afa189527290c9457c66664852524b1f81b1c3ea3e5086334a268f0f730676147a1a5e770eebd4f9cc0f3450c71b1013c91b31bfc2032baba3c8f9429d438918c62434589a044d6ae731828f2263e52192a74ee2ae4fc8d138b9154148aa0a712544868615f3d8dc048093348d5e515215ea3f2563a6c4065eaba2e4bc474ef579b897a4a6924a2be03454084654189cbc828f94848ed050e4ac953a4dc43cfc4a9410d32192a74c1232f74792327e9593755d3fa093f4acd214238d65f218cabcae3a87027cac57d4c8e47adc90c5c44d3d909138cbde3693)
(br 96
(k 7 9 0x27cc710122f254f9f2638f920440abca5a7cc746d4423d8e2bc39af48e98f034fd0c90a2e214a1c95f224a8120a9092145e4a7320244e4a4c60a0632bcde42855e89ec05250855ea3f21121578855ec158e9b)
(k 8 13 0x1029b1021068d2dc4dc9f329254048dc4cae45d029b90a1426d7a2e53e1fc41a349ba2e9b40c54a8827c8d57c9642465ee134832549c8e73140ca1a3e81c04f2029d0c837bcc4438f726b05b088124af911b4d96e9598ce427c8f9a903a196e0c71b14329a46af2671f4dc850ac724a20ac716f039891910389d044aa261ef2b31d03a1a4b318a89327c4092b1722ac71194d4e68abe43f913494955bc0ea22147340c8313640d6f13049a5440e86833f87745cc74d9035bcc445626276734ac6421d2618eaf24c8234a6246463ade762969b8f91718c899173190f3bade072590a7427ce2415024d5f22bcc71c446d2622e7ba4caf5ca063208d4995f170afa8a7c21e87030e21ef154693b8cb1c97913a8a72f922e44df2214af6392f81ade622144be6a9f0858ea6af931c8e8b797c0e02b5)))
(br 130
(br 84
(br 73
(k 7 12 0x39cc43bc4c8491da8c9444e724f498d45010ef13978af9292f28e8b877abc953a3dc466020d28745e4b5747d4c60a2e4fd1788901ab84f488aae5ed44e67122eaa8b798c4c9fc065f45117484328e6bd9793f44d31117a8a3cab9ce7213584aa357069a8d964b371ee5b827d4c7c98d2b4fc8e9f337439254dd112029baf492a028b891d966f3f2389544caba2f254051f1b)
(k 8 13 0x11e4e98e3e89d2548f99a2624a9d81adc31e4a54e0221e2631e069f0ca408c74f8a194c4dca7250ef134eabc13a979dc8f4f9cca384253b25406ae25e73255132af01a28954044e68e4feaf257f8a1a5e406af53101aba3c89a4a9d1514067e44480af68e2a325406af1b027d5e464950131bfd0e26b314040659fc06ea4f539404406473faba84139899eceeaf06308135c8c9e308e6bd9b85edd51d2be2e263234651d22a8c83dabe6e4aa273913d3892a4662622b375148caa33d80c6c4749f5087f2049f27e7b578c10fb515ec9491a2609ecfcf6712132599c458e9b))
(br 96
(k 7 10 0x1032bc5ea069f2427c8c718f1124c31e22732bea27f2064bd573dcabc5d2613e9320649a554a27c63a0c11d029357c642152a909474ddf21532b943545453b9cc3fcee1dc7ca42579ba157a11e445579cd462e2471109e49533308bd39d2c92a22809f25950190a14579424ddf225632a8ce58e9b)
(br 90
(k 6 10 0x18f111ee8ba4c1ee7f0311e11b103197cd5d2622e51d179aa7c9ab1e2224ca1a7e066320620c31e562ac5c8e67b9ac4431cc28ac0d3e710c7888c75784e9ee061254ec0c21caf40be526b7)
(k 8 13 0x102a127c5e902205423dd172e53e8309f2f4ca04bcd6855baf5722147f10a470479786b7cadd02930bd8a8813c8899264562e8127c184698aaf50a9b2228189b3088f0da0c29b5786d88ce44d51e4d97a7316f03849374d48dc6447adc46c40abd36479862a27c444c68f12188891c8539579392c32124301243358da6c484909e4af4dadd0ac70932bd3e6396e0c78898c44ceeb720c3f8f95ba4c4a9f2145bbc458e9ba591726b1112588831addf3090b92be6a494b95b931555654dc850a0f7212a27cd5c496424fc44e61f23e52b4d6331b1f34305bcc52b118a83e9dc8722e63a7c97a4a4868631c9518e8bc96a27f0ee4383da06121ed57a8890a4d518bc642a325498b9113a29250613bc4ea32f3dade069d))))
(br 124
(br 138
(k 8 12 0x24c9b126b723c2aa12398bd4d927370c639936ff0534393747cb789c6c909624467a2e6321036d424951365d92a74274a62e6061e536266ff09d29cdd0646d37274b94989d2e4b72728dcde26af11e2983dabc57a14929069d9090126725266ff24a819071f2be4e4b6c96a6a1cdd0e1b48517241a75620a1205524e91b42a6c28f1b4dc7c8d93a57cde26c723223a95494b988857cd444d7351085a1d6602b5)
(br 146
(k 8 14 0x1cc21cce8d85bc4d5e1365950143cc44496ea19544dae431cb99aabe42204b784a144f8e62dcba23cb724c84a6aa1a149d943889cc8b96f0390a749890380909889014693f4be32404812036942428903395bad4a59659c8bd444e614763a7c18e855e8c788a6e862ba4f242889267312a8bc0e32c113623cc146d09498bd40ce61fe4eadc8f1cc44eca9b1174788d63906ea3051b0931ce7b091314450e4aa269d8e84e98e9f13ab71574451e7311344484c866a2dc9fa1e329304e974953b88f23e88aca9d439114d51963a6e6631c9d0c789a6c1135b9ad024ea4d5ea9)
(k 8 16 0x89a3c9ba6c8da4d5231c1b48d6388f2229b24cca2349b1378da4caaa911381903329033c85bc0d629d9a85546c730ee9b15140636930734987f2a49b9cd36c118226c39a4d5207711d265596f5181a752a13b2f40450d3b25f35ad91bb295b26a892c444e1e9bd96c215e892c6aa1337fc467a4bc8dcde03210c74496226ca1224b1b08bab1c63abe7b39083889424f4e258c243991e6382bcdc9ea6e80b1ebe163650c758d545598f3d40686c14288992a892748ca5e5452a5462711113b091325632c11474bd378dc056b1d)))
(br 142
(k 8 14 0xc28aaf50326e1847317a8540e5f21126039d165ea39ef354f8b716eab81ad4214734a8f72769590839a4c485fe1ce6e9b5e8979de06c12268195e4f83b90f2318c9ac4d214d92f485133dd2644d2f4dcf70c626e4721cf749cac7b85ea6caf24e6f218d82f6a690a6dfe1573ba6c9b9215454597a36933991f4dc318ef572dc29957319272b48439926f747aa45752b8d85892b15919354862616f1310639c8dee0bd4dd4d211072b22a4f643237f8a91829b2dc9092354a843d89b91abc45457a372142452b0536242851ed6ebd9b92344e3e4452550c4a8f6b747e06c7)
(k 8 12 0xb926f0931c1094993657cbe6e63aa430a0640c731858e254c74850a1514266a9f12a9189588b1c4aa5f035a8bd48449891a7d8e18e851cd36956084dbfc4798e26dff7527e27e47cbea210e5b91f2f84a429904bcd73f91abd532520646c4dae57a27d035a93711f251ee95c6d522bcf717a4dcbda88837b83493e8357d0c8495e9ba3f2546d8e2a4bd027a854dd4e3615f3d10f4191b1dfe4acbd40c5b95e7b91e8d9fea9246a8a369e82a8d3514a9627bb1e2315))))))
(br 92
(br 126
(br 99
(k 8 12 0x2351e41c4c1948545906f726e2425894d16234415169d9a42726921516b147a9410a8b20c7b8887b46c459064dcf7059081ee529a94c9dc65629d0e22047322cbe13b5aa048d359064ec8fc551e3d9351064f1ec92af5120c239888a472178cfc08d3999c7b90cec8d9321ccce485053dcd4ca9f23e4dd1f4442bcbda9c5c8897b2390873184a50f69d129486a644646858289d20288a1424751424e64051142af6269b)
(br 94
(k 7 12 0x1ce2e7ba7c5b90576845a12572de5e9b0be4bc484ca4bc914869f053384297dee3dc90a06894f844a6e6340c0f1239e4ca9322d6e15c414af1722682add369d12641883788831ee0622e830d63da6446846a5f1720238bdd0a93299032068b20c82a6e4be2e2272f5b9ee9332820cce4bd6f0305bd54f7908aacbe2224e02854488293c829113c4a9a4689a165eb70699091397c5d36af)
(k 8 16 0x2949d1368519c9784dcbd0a4eadc5793a528af13b612aa8911a9793a6542bdc4984ca9278a4c852bc57939a4c14275264295f21a98913c44551b57c851a10b112ba4da44f110b53978692bc8558823c9949ad45b9565885752536850d64da261ac5f19c6910b2f0be8d4986741abd03171138f8b52c244a762209333995ee25e4791333c7c4e889a449792f9a9956b110b512132bc4ce47a4c20ce224cceaf8ba7c4e95627c5293ebb05f459112245f4fa768e25e244ceab12f4ca4c4186729f2f40abc5895553e5e8b106544899781ae6a1ae4a8294a891762f8a535994ce9f8b89312f49abca3a744bcb14ea2d6f03)))
(br 118
(k 7 10 0x226f912f44df3371224153a8dc5c50a2ef731c494c77896a2066713b17899157b88ca7480849c5e32b517a19e06206958bbc65e9917a638bd31de22bc9312b2269b8aaf44e64a8ac0d2226c94a3244e4a8298494a0a5464b0317a2f6268288b7b90314f3da85314ac5497822607254abc53ab7)
(br 130
(k 8 12 0xb51194fa744e95e4daf426d7a40d3ac71565793a5e895162c72f458840d33a7962c788a766a03dc458e9d0931ed5e88af5368516a26a27c938cad4fa18e9b4d47b98f19063a8633251198b9354658f114ea3c4882428490b2f49abc4bd0245921455222547cd152f42a6d7a22242a54298c695af48890ac724aba8ae2f89531c8e484226c2bd97c0c4a97a222429ed8e9b26288a421e44a4be819ed7a255f29317a0cb118a88f42888d1d2f81a2d3ab7)
(k 8 13 0x9f11a9509546c0431c49a3e3223d1af9222242855b88bc6c5793e31d371104aa75261ac95459654bc88a5536b77882153605d90a269d5bbe44d8912749322c9b5bc264abd10aa6847b1c4a9eeb58896e18e7cc6cb74688896eb1024edb3526e222228ba6d6e9511e2148f466364649b22d6e4451b29e4587b215364ccf149add2af94e83e6267bc6c4f8e31107cc4e3631c31cf69588a6c31d2a0a695459269588ba6691a8688d55250857cc4c3e5223e53a954dadd7b15))))
(br 118
(br 96
(k 7 10 0x2267b881a2f29476ea2a48ba6c89a06b790a147c8bd45c45e5f49949172f66246d3152454a3f13908b727c226855bbe490a26226855baa603452a28d96e0aba39dd172de2604dc4d03329dc54adcd7252368ba4a2a44d96ebd40e5228a4eaf6622dc549364cd6f6512f5bc0e4305)
(k 8 12 0x9b90a2aaf04dc5cf790a2abb2a4136af429224e88b275512bc4aa7e4593a579dc8754c943e62a4e97a11a4da155e4f51923c4850a8cbdd531b22a4147ba5495a9a8cc55763e455c0c1570357c850a25f0517b2520655976950774a8958c8952f64b154884bcba82d24415313bc4c4164325085494c6514a4c544857644c99c84c7252ebe48aa0a4566226c3ba4c89a2a81a1e4abd14d8a94d216422434d0ee859886f534bb8c8a4c845da075192a553a12aab08555abc90a0a8ca744ae322ae4241652f71057b9054653b2f2564ad172cb219e9534ae331b11e25556237191dc319265dcad3a2368f23657aac514f634a3a9d2ec9552b7))
(br 130
(br 91
(k 8 14 0xf65d1263d8918c8b11ec95a5f19a692b45cf99e9b46389b1ecf9488f91ed52849f4319363dc91206c13d8c745d035583dce29ca4a8daa447b05271d02fa5e8525f11a4a4a24cbb4a94913197c94a49234cd2f8c8939591d4bcee95909132c449c762e464aec951324b232c58e4549b98c9b853232774aa9292ccc51e4a932124f62b137c913111a8a2a8ed248ec5c3d961224be113492a3253bcbe069d0c12443ba7536102a93042ec673ba7526244c12ea81a74f6bd)
(k 8 12 0xda3ea3aa929421cf754af48197a2264ad3c5d21cf754a741dd565d8ab388bb2ac8db1d3607d474eeab31c928ab26e929e8f73da747b89b63c6d52851224289126d763dcc7069889b4639ee8dc755226c63aec31e4aa94ea3c45d3e7c952638ba485033e4a931e3a0ff3b93d8b88f2a5ee63c64da08f54a4c7f91ebb31d2a18e819173dc4a9dd77191163b98e9b2265152a26e89994498f6959891326ca18f749a265f9e95131c474ef2392aa53a24cbb13a45aa43293a1949ea4a9d3b88363a6d7ac1))
(k 8 13 0x81abc88aec177094c90ac72a42a503484ee8b8a97b87baac1ae4289a6d8ec12dcf90549564db1e3626ca98896e4e84dc4c3d87b4d8b12acbba1c44a188cac63622ebb2ae4a8f29e53e6629f115365680a32444646ae5d9ea7250d390ee3fd473d9365d92addf31511522abb4c8a926c5d98e31e865483293a7731d372560895182489524ec943d89d49937155b88aa74c72a492b04274ca4a863a44a93043d92a2366340d1343a764a12a9e87b26e4a9d8aaddf2bd)))))
(br 128
(br 86
(br 71
(br 99
(k 8 13 0x13747c18d2d0f31f9b83c96b2d4bd0c9b8849b4b5968b549454cae22f30859b8ed042a2b2f9b92e53a191522aa921c549830520a25a7541485299e6461fa96d041fa96c8cf29922b0989a6c9389bc7460c96160c11e63b43918609ee3bcdcf323a474ed9385ac76174313216d6aa0c4ca0a0a5a9da3de2b23a4849eaf373cc7991d938994943cad6174324a2dd6a55d414569f231325aa122d62a16e83139684542de3ab549647431fa0f3415ac4e22730f64b5e6424c19185aa131316a42c7c2d65a2146160c9cc60c743115a18b11a656f329288a5b233f8918b5506268516a2d54189c44889258ea5e91c7dfa83)
(br 84
(k 8 13 0x1e72712179c7c282879f8a0cfe4f1323e1115ac4e7e2852b12a82a4c82a3e27f0595bcc4c8935a91b76c4e4e46d2b44d6f5f1133fc8aa4a5ac7d0e22a9925688a3f251fa8296a5864b3f0e616d325a9e4c1939ef4b0e647cff2827fcfd0e4245d1e49511d9f9ff0511d9f9353fe3e23a92c2492d865687ab839947432c31393855e132b27e899cd6e2d45aa13131472b7bc8c46c3e8d2f7a1911898f71a45091192a6ca3958f344c9b28e3e97063a1834c7c76a862624a6979892d4c22a32c85323de3a08ecfcf2b7a49dcaba92853984d5259fc7c7691d92a841533ce4b6524b2343a15364c4428c2691428f90b1d23e475422773508d1a4a71d42c2415d4526b0910f1d42ad5464742373f8ead447d1b44e8a1863aed08a79841266625d4d21848546c91cfe3b2514d8aa4a798b5215da0da8728cf78ec252737)
(k 8 11 0x256c126442bb4429464bad44864e7b87ebdd1f848fd215da07bcd4c242d3542c2421d0a20a42a3f214d64eed608abc8cf7042cfd0e4b4fd0c7119388d7bc4c21d0a55e2a28c88c4e4f1f1237b8308da4aa4ca393cad6a9f23613731a8e5a1b4fa26e85768428a32564e3ec94938c62166eed6087d2242e62a8120a20a7d097a1ae65b0b0a323f699288dced1f8e84a9eeb98a849d4d433cca396a343c8854089b9cceeb711f28c92a3b699f88ea8c8eda4a0885a1a6f158d88da4d1123b1fa888525c731724dcff43d2c20a3aa30b4d0e4e8dc165a12d3990b3711d1f52621d0b276098d6af9)))
(br 77
(br 99
(k 8 12 0x76a13531064dc4166e979cea64252d10997a0b370f282d3e46899f488ac646d3713792a5e73a9884cbc549823060a3cd3c84a433791899426273126e929058d90620b5724a84cbc8a8549828792a0b3720b4f9189942626a123a21cc11e65a4d43aa6b417e8a93f5154c854853428a91f6468715242a54185827e92b8a8c18888596cbc96c864a3f51917a2473d42c6c5ec85db43076b06963e642214c1978851e41f2ed3c98c12a853064a305db591da7e8970a68596854a662b2f06113e8526a7976c86864b4fd4552524b591517ea5a4d62b2f9189ad3c3f4f248d5299426271f)
(br 84
(k 8 13 0xed34d0ca11333127e7e9f4abc2487913a38a1c3eae2864e494f3226578f2ed8f92721313087d5cef4339d141f51f20a414fa27abd47dda479390928650bb4990ea4292392a0a7d24a49541515db1f438630989d47d5ed4c84a4a76cad2f1b0978da7e9184bc6d231daa31da494ed82bce5648c495e7218f8609f29590f48e7f25264aea8aeda1bfc3f4a6a28fd8e91d4c945475da14792af47fa174b26b2f8482163abd0d6af0ee990ae5797a0aa90d14ee0c6af2f48eeda18631e629a2a2f4af92c243ba66623b47cd2c8491d5153576c4c92c8491a3a8492192cfe3e4c53f2bc32a7f1d12b8a8499963b090c67994542502ed508a2a3a2f66a929fb2f11947525a98bd27eaf27ea191cf44ae8a21491abca8a12bd9ac4c9f9da2f489a46afa8c14fb37)
(k 8 12 0x42484a0476a542965a7e84726e8f95cc23f5da23e870ae98a3e50cde12bd1da0c71b0c72d1e5f21db1b0c224852c95fe185732d0c31511f8dbf447e4a9a88acbd1d3fcb995830cdc52a267d4c4a1a9c257a9728e0fa2367fbb64285455f247c8fa6a8ac249bbf42be53e466b5b94f0c6494b86b097c8cd7095c91f27e76d0dfe27e7e9ac7d02b9033190bb49191f8989fa564751c266e855eabc8d9578488f8a147e4f21157357692b4a8214c6296633ec943fd0e3b8731433ba166e46c4298e4eed7c84c51f50d0a8724b27131768a1c3d2392bfc9a83295350cae8514682984358fa739283e8c250a948fa17250fb35848939fc611cc21ed61ce268576cdd7ac1)))
(br 143
(br 65
(k 8 12 0x17a15d3e610fd3fd7b091faed17a455f22172590892cb5154241e66a4857a265253b606fd5ca5c1db030c28acdd023e4bd1f23f57a9707ec952e9f5c892c85feaf14627d56c11464b8ab25e44e6ab94f92f12f4bae4ab81857a043eaac2be2a1564bd0e5aff22a96a5e89ae5f2b512593816b6b93c96ba4645a9da92c9d824844954576b0515125889f215479a0a3a0c71d456b24762622a7197ad6860f63b525a181c56ac150e5e9f24250e5e494b5968f284a5dfac7)
(k 8 14 0xa940a7c8d848dda5aaa66e930b59ba8c5aaacc709bc4c5cc0d5e0f98aa43192ba4fa06fd3048d8f95c9195466eb50ed2d63614557a1248e7e811966ea94991b3fca5a2a5727e2ba1215ef95acdd4624a76c844be2a76cac7696af90b57c9153b65649121455f22357a4552154bfc485354f892c853526afd5e889ad5f250c5acd5153b52525a929255466afd81ae52e05ad2e069f1faae82a85597ab2b52429692d7ec968697639ac22737579134b815686976389712132aa5263f476c84769e5090f24aad481b0425cba12e4cbf5433c87696b434ab1d5677))
(br 137
(br 53
(k 8 14 0xc11354bd2ba2c143057b2d18e15e1ed2e9f31e6afd22a3f51513e286555ecd52e515150aa578972be873554a642dd7a6384baf50312ec77e84dd1b54caabd40caf8a8fd26e8dc548188e9e6734995f4512f3ce6a1ce8a2bdfa7d54d0446c438ee8a92e1dc4bd435ca5e9f354f88dc4440a369354935474a1a5f157c88717297818a7a7c8d92f96a5d8eb518e0c79abf55e4bcc796a062dd0b25afd0b7978b779c5428dfa24ca30739ba5de6046d9d2eb90974696e54a5b3712ec797cd57b0917a28ca1abe9628c7eabcb7428a3d14b925efd818bd1e62f612b92427c97b1b26a8197afd4b8a38e74515e39cdc4396e2be6e4bc6d52ed)
(k 8 14 0xa32ac5ea0663a0c9b98e559dc8192f50431c74f9638852bc8ea5ac723a96c0cbe08325e5f454dc7caac968955063ac73bad4519274f95e5e9452ae062f443c0d062a4b72bcab3bbb447479c55521377988597cd45e98f158489f22297c0cf931c1ef354f8b7819f227ca324d5224e9f6397c46a161cd1540d6e24d525162212ec73e439aa686775a89babca3a4e9b96e8512f8197b090a2d1c215352fc9d3e5eb040bf274f9f281ad5db3115e1ee49d6a639cd3e559093f45eb04415f2b5498a92dc9f212548c29711a5492e7312f2dcfd5a982931037e89abf58e304c65baacee12e57cd44bc0c5abe460af425b2f4f896bcd2e1e69714f97a7dfac7419f44155215e63c55320c779c561211a5ba128528a55b0440aa5daa1))
(k 8 12 0xa92dc4c44cd0d729726e1ad727fabc4b479c24794bb1c4c5521254167e7ba12a94084cad5729307d50c97a869f5a88716b273dd465792e27caf0ed3c879cc54331a5d723dd272bc7c97a9096a84a5dfe0f6978429ed23a1a7c2d65a84a5c5a8c22869f42cfc1db0397a22799113ce6a1daf3938eda19e58e264ed2d4969823e9da5745c8fb2d0a325e5b0b25ea1c74a1c556af913f3082b986120c72d0aafd26a859fb094b9153f48588518647095787360af450cab97b23212f34b9574bc8ea4a2662b43212f350b1e6e83)))))
(br 90
(k 8 14 0xb3674c44bd0c632351f09749c4b98c8d95a0c0779aa7c49c8d4bc0cc7969db130c725af98884b62635a5c959a89525e1646a144bc97c4c4aa270b9689acbdda0ee9f09715e7797c0d1a9903e5038fa5cd63e44bc0c232933e9032bddac741bcc0f3359072f8f95159d1f1ac3d9de260ef2f26b138184f8831ac24cd73597c7c4c93e24c9727d0215197a4c9727e6b1363bf42267bc44c612b254683b9ac7944cf77e896a229711193a7c4953e8d9582ac95a1cb4ed25a2047725c9f12e5d09396a5632471da2165a79a4a09752c4bbde872d8898c25c49a564a8d7c91f0938da4b2d07b48d2b44e5b111119e8298e74344e5b0b0ba429e69285d27a6d8898c3d93e4b6a64451fb8885cb51f408f7ae8429ac799abf58e8f)
(br 126
(k 8 12 0x11f44c9b57a3447d2e22a8f558448ef1f44d5e50c4bc7d36851430d236a3d1f4ba9412e57c4d1f4691f23d4a1764b916529db1f0af8493225c4babddb139aa7c3b84c9db475792512fa7a94ed13276a4a2349916297a15166b052d3e5e22c52a6642774b8972642bc338773da5cb79abb6270309acbe3e24aaf03bc7d16972645b92123f2f9286b217214bd169b42821516264ef1f090c7e4a2431f4ca6c4f5213dcb145a1210a6b92a3d4ac715e4842bc84a5e428313e214995789921479c84909dc894b9ae3e10a9327c90a5a1566a76835cd612971da0aa6b4c86b0979ae6b0942abe2650d1f0896388d2252e26aaea2d0915f25429ac10a859ae9e29e929ae862bc8525cf38fc844b90942c4d36bd)
(k 8 14 0x9527c79c0c79aec7984865a9b4c885236888f3445166d47b1c24b2d7894a3c413647c9cb7959f214d2b26d8f2d11e959368b42841a54579f263a1463bc4fb05026e2a7882ea6e12970f14dabde6494929139ac245292a47cf39abc4958ef152162551525e833fb1c42cd689abc25e618a9e20c3152628fbc58e9b4c82655e9b0468fa1f66a978992f15e2352f134dc2422d32f15b8a5109898ee117154b50941a5c24e2621697419351330b11542626b735abc7994353e0a3cd1b237057883592b430a79ad5f1b093119689523679a466b8a847e5e8dbc40d71b90a2647e5f2d2424ac553225457cbc57c14829844ac544b88e9ba6212e6b11e863ce3f219285bc4c5b9254b9ac92c7e129b42af47984db1d6e26b032f4c718f1b136f31039781f52ebd89ade1218e4ac9425463a6e5e990bd4dbcc63adde2ed))))
(br 126
(br 94
(k 8 13 0x88a86aaa3e9713e123375790918488a752e7b1da444b222233544f94963e9313a4bd4745d274f897a7d8e1218a90a7731d17578350f31ecc2769354b54329d84184768c3618fab445e2245e423b499a89f35512214390a74c3254ba0c45cf74f8930c29f6382ac44aac84568a6485515bc5ced06156c2448a361326184c952e0f944aa25bc5c42c24ed08548c955e6b12e579114292548830d855113b1124aa4932428ed25f25489094b89724a8aa155e6bb3848896d252e63984993b491aa290c9686127454f69d24484a144286156a5c4893a42d244e917489214ba9631c9791c963e23499132552bc97222850b72087b214ba88a74ad835a665e1145576a46aa9b)
(br 124
(k 8 14 0x8120655a4448abc2aa92a2a9b489095d84d955254552e2a2978184d8773d87748cd43d8ed48c9426c489474de4277aaa3f1557a344793624a9aa0c76c555e4548d1f48a9b4928ed2227d9a9552ead11f90935106658884d91e5d4887b23c82a2a8358a7423d624890315e4b98c9b088ac4c68f155579563e921309de6611f2106b57a425562244457c15233d8b9334dd450e23089b1dd2258d5445d2f88a3f3d848279036112e5595e40e972192a14a6861928279866a24c8f88f93d15a48932be3281a88448ee26e778ad24aac64554ee0d6af8cd452213f35135a587748d24a8a9b1912297d5622b5)
(br 99
(k 7 13 0x20b19485112642948510a492dcd62945ba151f1715a9aa0a52c2420c8f88ad52509f5d92627cb7222b5424a3a5f253589f040ad6a2126b5266232f418aaa3f09494aaa3ead132a50b78ba4a854d93c8486140c9194997c66a2136852ca9310635abd0347e4210a9b05a93285aa8858fa4c2d4999793e83889941032526aa4ad6a24964315)
(k 8 14 0xbb25c9e3d8b51629ea15232d1764e85d9dc935a826d23714850b491564d855962675d95124b214252f1f4445d8bb25c85455062b4854d8b5214d6af1512a34f3e9322464a2b4979dd6a76a3225cf74b41dc6ba39eeaf47e1207b4b9dc939760d67b4bd3d09264568ca3b92755ad6224b448d245aa6a92a8b1f13641c44444d65589d162972bc4baab1141cbc48a22524af123113599c5a83bad5228f8b8a548d112aa8ca643294b0906b3391f1712e23e2f2590a7c24a9f938992d5254b9da25c9f09f58d3c992d62212faaa441f51f92a048fa5e33a7e2e5b8af1da92a7c5793f171499791115b519aa4222f514864a1ec7d25f173b4da97358b0a4a8116a91465213b4409518ca424d50513e5451b2525f552dd23170fa2749916e7d25eb5488979f4b53dc44ef03))))
(br 118
(k 8 12 0x4f97b054250312222a954e8f749c93c7d6af91224ec940eeb512e3bc544ec96062f44d53e8197b2f84a647c838cbd43818c22f6120c29b09b5ea067cc555e2067c98c9b4e90511f40c2425d2798a8703031cd423d2657c65022bd0998be56aad12e5784dc542b52e2749126a974dc257af31030d6a0a6250af62a40c3ea6250af61209326d7b0917b155784995f3145ca10954995e4951550be4496821ed421cc7998931284eebd0739795192c0d3a4b50945c455424555ef92c25464b0311529b093d87cc55094daf522b7)
(br 130
(br 94
(k 7 9 0x56b1c9d27c93a164450a13785c25e656a5c7995a454e249471a1884a2e6b20cf385abc223171850a0f7113cd224453a12e4e922f32b4b3879a049198a16129b1154e5093e52622292a744ec24f62728a8408c28584abc8b8a184a5cd60c2850c23786f8aa5a9111137a2e92a74409221ad3142c2536b7)
(k 8 13 0x3e48aa4ac710b2dcaf9cc5d0942cf431c9fa365ba54214c61dcaa5ba4672849f42849b26a8f6389110b48a3c9292593a164da148b98e2ac9b48add2b2d26227b492172d47863abde631c49e5a9525a4d67a45c95a6b2747a7e22b5084a85f2638c71dc9b1479aa4e081c964f2d4a91949d3e7b8889b12e57936244a13bbe40df2746506c779893be4c71f263bcc50a1296c944f89f13f274662e49d1963c451e45d254b51542450a228f22e8192645d369522a848571e536c711563892a127b81830a125362aa17c9dd6e9d05798f3326288c5cf240cf909b57c5c11eb149d0620492cc51115e614db1d0a16e92a2f3107d96c453a40c47a7c889f218d192de06971f20f998a6d021c49b4fabc18d1941840abc4ec4536c78487c8814947ca07439889aa7e226318e1ac30a2a834f9c56aad))
(k 8 17 0x1272350b2dc9b2ec41936c72165b936af90a5a8542422230a7caf2dc932ec7b3b9064da74910994e91f4469a9e95a4f4ad3584e9ec992a2ad3b8631c48d15a465261c4ef4913a9e95b1f0c7858e22750931c451e96ad415ef323e8f4f52d063abde647a356a0b57986f4256f4d11b99a128526423cb74ac953a2bc9d15581a3f0905463e9323ca8a3502b556c544e8c74f88524af3264ad4b90b4d4931ac4555a25cc779a0d5e12e4e9ec8aa4c4249e95aa7c552e6b5b88aa5a1551b4b58e4555e24b6747d31111358c29784a1446d0a425e624a6112a6f5b9329110a799255ba7536bd))))))))))
(br 118
(br 92
(br 137
(br 84
(br 136
(br 90
(k 7 9 0x9f0f34b8f34f9c42053e29c7749ab4938933b849e929305ba4a254e1f686d44aa9278695595c6c8f9424aeab094b9ec14f3f49cb65043ca4c2da7c9fa2e93a127b5089305d3b9272da7c97a4e8b9eea21ec9396c95d35f28f)
(k 8 12 0x256f328a92ab48f0a8cad1e3f4f94aeab1925e27f25255e6478f311b3d87b4ad7632a104abe6320ee7529682ab1415294911e4ec652a16f291515b92f2faa811e53cfe324d95b51928bb0794fa02890758ba6c998b714e753cab68afb28e8f8972dcbd979015564e13abb09f9fbcca8976ad9284bbcc4db0495a3cb75289d1568926cea1e65b93d2b4a9270ad5167e608ad2ac94a29367516e54450cfe9a953dafca093e494f61ed4e1561e4ab49d043797e1226f2feee7b5b895d049f2dd433f68e0a12d97e7702c9223aa4d425fadc7ea8a2574984a5e5e4952b1677ea322bb1947ccc5152f2f8b9413f4aaa1b4515d5161b3314e4795615b453c87b1768f26d3a6095e4f05))
(br 96
(k 7 10 0x1291364989b28a52a4e030f4148093e7c8f6206a50ee75a0aac3a89f1dc8f0f99a8ad928ea7b8f89f24e8f81afc298f620a7b21b410f7373b88f4ac1de6a7d8774260a7b24e9792792d06061dc5f91e24cd621e932acef41087cd525568772fcea7b8fa34282771493bd16122ec9f09f52e4ef992941095a067b94a829d1034ae523cc799a68284a360aa1)
(br 91
(k 8 14 0xf9425190bd2bc3ba4c9292f38c0e1e79849c3cbf236122b5f215a79a4c79abe3351087a947584858525398f70f1095f8f6ad8184247b5fa24358ad30a5d7a43cad0eaab57827475a4c3c4b91af3084a24d646ab5274107daf4af3d8fb4995691105424849d65620a25f4938915b090525475a690d929ec53525a4a4e1e0ef290ef0929e41509b29561dd27194893f4ac7779a844aca8961a29fb374684a8eb750eb4d509052fcaaa0a972857a17f2f3f6061dd194d5290ad4b91a0ea6b49cbd5f01)
(br 86
(k 8 11 0x3f44fbdcfb26e5a92e102b5a48a8a048d479f69307b3e897358a745df6af16aa8919414b52352243cbf21ea8a34478ee819618fad50211a5a97e7721e4997a5785b43e36a720627c5e9ec93308b3a4ce297a0c24879f69ba3e1dd5e46d2523e71135456aa92a32914b9272f423e82504f71f5f9412829ac6ca0c0cb084bc6e831f5abe453846cd6a71dd6a46d2e4be062fd055e8b525e57d27a0d141fb3f4696a43cf3358f84dd047b29c4dcee53a349ba469787b9aa5d5f01)
(k 8 13 0x21249c97cde03510b580be416a9116b017cc7c255f224e7bad53e0f91f3655a9094660aa725cf79583ba543bad602a123e8b8a8a85ee1ee284f75dafcfb7c83dd769309f7ba86332511916af9409093e57615f19489670494696b3580bf42fcb5a885ad443bc3d2609f2e9633dc3e3e07d151a3c361e7b578a714938c54454ee7b05aa6f517bcad42294750b51d6929320a3dabc828a0afd053daf44ae2a2521c6832baa8752d61a141bacad2fa4a86122a28f4d4849ee2127b9ac8f49d2487abc939094b9414dc9b7ba863213593a7e4917f1f29aa117e5054523e5e95f352489512f194145eafe9a7e9eca88416569fd35424d63e5e97602f3)))))
(br 124
(br 90
(k 8 13 0x57a069b94b4dcee2248195e49a449ba3f1b4bab40ee9157b2c27cafa39499bb0423d1f8d931568f56088127c4c506358f52fc6b3d901a2d2e2212e5fd2c88a568f095a4e6a28696c106b4b8972757e25e6e50e96ad31c9c11557881245eb2f5688112240ab49907b206ca4ca8456abe360c73f2372f1773349c99a5e46e4e910774894d4086b4c92f49cf64cd2b12b37c9d1f518893726ef722e7ba3c48abc206ba24447a06a22048e9765c649b8915063e1dc9399dea106af3d4819094563e7aa665e1ec1dd3225c8f29c9a9dd5b1f8d847ab4bf26a7740c3babd8219c5da3c244eeaf1022571b8087748a5d968d056cde920c63b902ad112568ee578ad65a447b9355688317e7b32e8e1dccb5dd2e622442358217684aa27748cd5111321ecbb28899308ad2247ba6e7748cc6aa4dd3126697a62bb048bde6297d5632fd)
(br 96
(k 8 11 0x575271d5453d4948eaa288fa44ad0ea47d5a4f9a92750cad7a93514f1f12247d5b3715b2724ef7a0aac50a3e818ea50c6125ebb14327a291f25e932bc38c0c4faac11c7781a366a13f27284979354349f93a0deb0f09f444ca52d612226526e8a267117a94792bec49d5a23c814f9361fc754c87d50824ebba0a568f1fc1ee631dcea3dd274fa0d3a125a5a4e1dc93a7ce71f09d9a96f030a5c95ee9bb2d1abf)
(br 78
(k 7 11 0x8ac3c50ca18ac6421a50d1535879112dc3d51a32d45f6093a0c9788bd4fd8c97415a32d45f616e7e9849108325ea3118c848add4295176959278a8464ee5ecbcbb4c820d3e715687a97b0f26d6e455254648fa065ecc5fa2834726c32951a0893d4632832ee22bf)
(k 8 15 0x7ba36a1124133033d65e8d84f9c597511322dcfa2dd2a6114214267544f74bd3256850d1cf765aec5b8a14c91926ccb2dcc2af0659946596ef53691b32d1121eb70cb9aa22ad2a8ab16e30c3d5e222ad235770923e27c47ce2ad22227d513889f30d557e0e2ad196256229f8c88ac655e09794461aaa548d097a4f4d4ac6576fd26a7a84deab1b4455625ef587840d6e659c44bea29921e9582f477a19968dd066e97ab4a0aa24a493a574d5b9376584dc3e5ef505bd1df72506b568f746d422b450d2f56d45ea26497ab55e2aa974dc95a6ef765c662a455552544be22658af32e4a8a8772bccb4ac65fa91))))
(br 94
(br 72
(k 7 12 0x1fa770eead2847d9e67e9963cccb50a7c3d87b2b506445310f6fb7eabc798712b47b0fd3d9be0a15a7e95cf745df63cc7bb2d429b1965055a3cc0c74141612ad32e6a05596b2e4e32cad11196a127b4d9114043b9362a35356cc5fa970579bca192b45e629b8283995520b313da6d2e15337a6c8b8f226d2e7b7d8aea2a770fecb26c105962124f4d84249f5d21f153b9ed42b7)
(br 78
(k 8 10 0x25e837dd44a11421c5514fb2c434611f686d443da861eb70cb2de823ccb0add430917e17e1dd2f2b27d9614d4bd7f2b5b84b8ee5fd549394e49c97449053b83c8eecb5fa7dfa3f44b906a116e84a2a9381dd2f534fdfb050fd3b94e5b8b72a6fd4bafde7310f60a8d55332f14e2ab05938fd4b9ed0612f5120a5f8794badc658f7279583992e93d05e617f4320a5f947414bf819495552efd07f1e47b658b39e4a70f679a0e0a264cb5fc9d3f11)
(k 8 13 0x4d44453ecb22287adc5449b97a360f2a1658a15b8f32dc99236ad12f3cea25092f5b9e663151125092b25644bcd9656850a64ad13ecb07b4095a07abccc27b50a6ea21744493ecb2641f4650f6319e50530ab66a2844adea569ec1845d9589b9855a3ccad3587b5f9f4829ea892228792b7995a795bc243cd0228f5126481109265e654d1b4255a2653e61051569e6624bc24931524f29f8893126eaaa133504ccd4ca5292b2d80bf42dc4c8f35b85bc144b96e7956cc62a1fc7993221e82bccc29b0f24bade124443ccc43c83cab49f88841c0e02fb08115a799884494d3ca7e220aa32a5b3580a5dfaaf)))
(br 129
(br 126
(k 7 11 0x2349f16e8fa4f3554c93ace5b9672dc5b9660a2b4b77dcbc0caa8a7c2b6a2971063d902a72ddf615e41a34a495e41a7cb782d1c5260a51e6226305938950aaa54f69104bd3e2ebb0952743d91f638ba7e5a20a7d9552ed7e5997c444d44b96f2f5f8a3cc453aa25bcd5f62dd2712e93aa25bcd4b18972dcbe5b01)
(br 91
(k 7 10 0x12b1121e56c55092022b62a84abc41425596972fe563eca0a4e1ce5ebf5687724c9292a3b9ee1e9d0a3d2e0a24b2987892aac929ec2ac7b96c4455c24da3ec4b911509ec47aad2a9108f3d828e8da5c1480aac97afc3d90d49c3ceec1)
(br 96
(k 7 11 0x27c559dca74c44995643c3b907052d5174f8b52fd0543d4e2ac55c5cc73511e43d4e5f88323c7a9ed562d50f0f53daac47afd0211ca107b23ad45a93582a0c24a829c54e47aad0f071398c6bf4fc9ca89294c68621e9f2ae6a24b1f4d64e4a50925f352a29ac962e4944ed0c3890543caba3cd4ee8d)
(k 8 14 0x47d2724e3ec9d2d68f311514b95e0595fd453a2856a454f50eeb5488fb988468ab2d2d60226a972fe1211a938e2b52740cf054192e5fc550117e2633582c255b2f04bcbea221f2948825e1e8bd443ec2ccb4ba1428f4a8a71514b53f275fcc53b250bb2764e4244a9424c51aaf13e9d8293525351244bb123177d8262634fa757e101469dc8b92b4064e8f5a90125a8493a4a68e25a4e9651b5114708d80cbea292cd4284b29892d80a4b274bb2c848752552213e56a5c27cad8b823a7e8efb2fd3a28e53a7453ad6862ec414752da440b29f828544b231a7d7e9d2d64f11))))
(br 79
(br 139
(k 8 12 0x12f190978cc245aa13052524b632fb2324782bcf57dd4411efba8c653b25119a691911a3ee32f5488973ed3112e82848cb5f7194e81c632a12329784b2c84a5a274917d8bb245362449689720e0a9d2d64e3ec21a9623c47bd497beea2b514b7d81eccba5bed3b2d8cc4444646969ea26c2bccb329254dca5113d5f61561cd6b091964be13059a865c14f50cb23c8326e0b1193b048fa461034932e0a1377116a82b0481968670419853a5d9228f8c8a5cb52f149a594b7d9e48295e4ea0c32a0a2ec914aaac8c95a124ca49c829c4f641465a55229723223e7a256aa4bd27a4ad622fd)
(br 134
(k 7 11 0x2343ed9643de6791e6658ad4b95f411e64b95ea10ad51df73121e43d2e658f7246bb25de70924e1e48d3ed0f3887999671a0857997473dd27105659c66249c7d97e93d46229d0af98a3647ca73dde688ad491a1e5d9434d49b1cc3d6a2a1d7446aee8e13673539115048dd7c2d4f5a0d0dee4447b1ea53c8d0f0cb98a521649b88c164ec1)
(br 154
(k 8 14 0x13a6095f052ac809fab50b55698279c3c2bde687c54a5a4616d4b48d1a5a9560c13cbce1ebb0f5425019791f8d8fb3d51f42501569017e91f6588aa62808f584835c241ec8396c05332f23e8492d47e02fd292579ea454a49eb0987a3ef30829c6123f602cbb3a5c3cd6a47d8247e2a4b4f547d0f39a9c84840c15fa4250f608b5454fd10f60c063e2027ead460a030f2124c62a4c5fa1dd8305578a0c244260a8797ec17a905122fb2ec454fd988fd80a5d97471e660860c16622d447d6af325e6584197f2f7ab046585b96bf60327)
(k 7 13 0x9e8aa9c973dc8d9e665a3414e5d8f560a84b525d0fb391132c50a23093d68e3051b1825abcdef5122a3cd114e96a5d94e1eb15293092370f4b85da3d1b3cdef1910565a4a05b5ac0430603058d83d4524b68f282a15ac644e96a60c15e608f82a4482a7414f4b20e0a5fb04b50836084b9ac8f5abce2327))))
(br 134
(k 8 13 0xcb2b491bcd411965b9e6a1077799960daf350aec3ccad408992dd42af1e63cd762b55f3116e1473aa844566e8d43e36798a0ab4b707787c6c468a51ea8d21f353bbcd2e102bf284468879429b0af91a6a8d3bbcd7709043cf6b7508fb1155bafd05286621ee2228411550c3de7510e22b446e1e71a08b750c245f8f3508cb2dcf382cc4a8c44ee9d1e665865cc50112e7b5055a32c4794e2aca72ecef433891b262808f6cb1053dc464e47c283018fc6ca0a02f30f3a8a6280b2d1ab51362fc7941443e4eb5a98fb43c794144ad0f93ad4f60b5a8d744daee8215a3ccbb4db2caf4689321e9b20a4d56a7b1051eaa7a991a3de82731565f91a7a96a26337415231ef41a1846c14ab2fd6f5d24a98a5614293286ab286a5a08f61e6af141a1a4a296a2cb46aeceec1)
(br 74
(k 8 13 0x1ee22bb0a13eea22ec3d87b7dd46229d16e658fb889190f7110f6cb136558f6b796a4498a324655a285514c45455a5857719658912a2ad25e3daed2788ad424aa8aed022bc3db2d220b3c1666938b0aee5a7b0bb1368325eab2f88bf4809764c596406362ee221eb5116e2dccb3ce32a14c450a5e65aee2a4442227b3cd365b91ef50f6cb127464f61ea8a9ed6ea1488a15442451e3cc3f92ecb196b750c648ca5a4bc5bcb60b310691ee4ea8c453a049bce023cc33898a5aa89552e7b88c9c5d8b399c32def31196a149888a623cd427b4b88127ea8a2b2f17693888924a15452e7b47c647a8978d9e665a356b2b)
(k 7 11 0x4659688aec4648f9295a3d5963ed053d622910a15d8bb2bd5a888970a18caed9709212142bb8c9194255a54493cc495c245095a5857719658959767b1eb2788ad44be128887dcbcea92832e6305938b53d48888d929eafba8b045692d4f45ad25768885aaee3248d2d11eb53ec3ed6b1117719a8a4afd))))))))
(br 95
(br 134
(br 96
(k 8 14 0x9f19681a742055a4e877529fc2ecf34ad0f10243cf27ba8e9f52a6c1f49d2a89f2249d8283fa6c3ba7c3dd3e8f52aa432d03339ee47c569ee799968f9cc3dd964acabc8ceebb0ab27c77abc0c8a27c8b51c65bdc55e0651d1f3cce648c31cad0f5d9dd3a13931b2c5092b65bdc4d51f569434e506213235d8a5799de6e8d103468879e67740d4a4050f21f03928f320b0395adc32ea632c4fc46460a5229a49f8184c9544fab4196834fa947c93eb5a69332664185aa2c809cc839d9a41172380976a117656b2e6e234459a4398c641be43182c9a4e632d069f4e87b26691a7c458ad3d8692045a9ec5298d3f3908387be5eb27)
(br 78
(k 8 12 0xc3411274fcc40da8d5da848f89f93bc41fde2990a90ee752869fa0877105506870398ab492a6250845c9c9390392c3de2b70991a4c327e3215a4d986822132b2ed4210727133151063bab4bb2a256932266aea6cac9f9889ac0d2b1324fc7c3492b618832a6634fc9de2cb0771e65626e52132778c83bc6446ca542206a92f5250ee3aa4aa10833b856c64c65493661a08264ee4fb2c8aaf425e668aa844696f03989191962e9332b09927e6aa0c7c8fa0623d524d89fc0d6f2578bcc93879c8c4fc9c3ccad348eb33548548a9a3c8c54c7c6193f27a2879d5441d05291f7331e61de072b0de798f3a3c8c4f95561841a57437cc9ea23cca39e73308f32cf39fcac7994199c7c959f2618994fc9de311)
(br 90
(k 8 12 0x81cac7a8f540c6481c9c2bf09a090311ec380c7c7a9f2a8951a090398d0c99a463c461ce63e2b5ee2549727c7c93e990816192b3c5f28f13e3c4c60df055541d5164a93ef12a9ee4e27c9713e8f1338f855939ed531107ba3ca70aa95a5c4b9ee9523e4adee9f8c81aca77a95a814051a25c8f12e508a725e3e889ed52f30692052e1328f22c529324e55140a5c40878a0cd2255860f14a902973dc9caa24ea5116a126a93a54c60774bab47a8819bce51acb)
(br 84
(k 8 10 0x47c1d49f78c9c47d03788a13c57648c93c0e022574d254a588a3c1e45510309a0903207270e661c7d258091f3dc0aa8f9996e22ad045af6027894213587bc4a114243de337a19111e2889d41ee22ad9984596e06b71373986b46839a9cf70ee7b87ba04e6ad4f83bcdc95b0d2e1a49f4d8972dc4fe3e50cdc9d94288bdd1e08f2d9dc948f2a710f9da660f347958889e2509e63e970630f32b4b87953821cfd093bcdcf6f3)
(k 8 12 0x1844dc9450adc4e4f2989191e5424649b30b2c1eb514087bc654224695d44f7308a3caca115b414c4f2f305ed04c25b8f747d9609d9de33372333313e46c8c5d4ad2288d5283cc0446a3281504ab2b79c24529320b23393e254f7272671f8884aa6c1e64e9f6593340d6e4dc256324dcac1ec9f8c8794dc7de6f115132c7b8f78cbcd424c48110340a6250bcc9894d50b2cf21ea8d14acb08127e324d84bc0ca13d51af384899444cb3cde2bb)))))
(br 129
(br 122
(k 6 10 0x47e529d0f38f91fa18ad32e4eb525e799254a497a52a09de86a896f151e65b88f22d6729eb3a5cb7978ad8fc244e64a13a8b2468fa3ca79a96e0b7459070f47e4ec1)
(k 8 13 0xf11e2bb1353ba4ec11412862a55cb749c97c5662789431e697adc5e8c618d6b21c9e229d078cd478bf53e4196a11a3e5fa9f6084ecd4fd458f113ec10ce0c74124a9f78a529d938f9424f149c388b57ca628d038a7e620f24ea7de2fd4bc7c22a88a748fb051e2627ca751622a9295b0f15aa9078cbd32568389e31f65cd42544922e2224a45cc44fbc63efd4b85a87354ab454b0433916918678fbf54e2728b12d1e33511a97ce5170f5bbec4bc4bc7dfa24a569831f54854ab4788815ab2c5293e34bf44794a20d3ec19387922d6e12e5bcbc6096f0f14e2a52f1fb18971e6849314953560a34399163cd2ea913128b2f29622e8b294d63efd15a659fa4d48b60c9c398f145adc8a1fa495522dcfd978a92d64f1118222d6f0f0b5938a5132b57e84bab494a6a2b6828f54c7cb701))
(br 124
(k 8 13 0x16e65a025d95a2edfa4645dbd4fb15a65cae2a1eab787d4c4adf62b456a74bb7a8f50672de56fb13a5498278c7e223f51123e939eab51118fa742056a07b9fc7d52ad15a32cad5a9112dcad4ecac4ae4ebb8c82b55222d3a22d6b1913a117276096af51523d56e13e9d569ce1f4304d91b1f60a227e860c7c23e23277a92b658608aacbdeb0f09797909454b565935609fb1fb187b8a713256d35375a92524a7e871569dd3b1909d8aa4e15a88a7488ad493b061ef5a1a0c3c5154e8478a123e4eb512795a7480aa6223d48aa4f11044c44818ca4eb51271031f4faa55a095a5e32b5658ad13e56c7dfac3)
(br 94
(k 7 12 0x99addf67ac542dc2acd60226cb70ad26647357ac24445f632cf38fbc444479bc63e4c4f11124cd233cc45f609984c8c30e5a8489945c7e02fd2122dcf388911115989e222e22fd11543d16b77d8a14c4f10fb4fa56106ff3ec4fbf66213efd3ede3154243d64e8f8830eb2f30e8e0f17ec7c7aa3f274f9e695c45969d1e22869f2b499a5eb70b73c686999ee224951f224ad2dc9fa127b22e02a9)
(br 84
(k 8 12 0x7ba7c7baed0f1337b9863d83c5867b95c4478893d0d3348e225dbf426a39d0e1eb709d544c248cc350ce223d029d861c263e4bd3313f2314ec31872b88ab408f84cecee88942444fd1363dc3c87a763e2721dca1a8bfc9c93aa8c445567612eb550c242ebde56f323212b7b9825bc95422b461a9e3e22c9f23c7b0ad61a46a70f66194e117335bcae22fb21e91845bf427d86b1ab430c7bb1bcc3a91ac18f82de1f531574689f56845d9d271433747c8c23e468fbce7e22256983230538ef1f56b0c479095093f889453053f8fbce5701)
(k 8 13 0x43d013ec809f72d2327d88ca035723280a5e4693b2c4e90f0569323890297b3c8e1215b39424b3a870f60bd44e8ad3cd6a789823c62a0b627596f17e8ad1414ebcc79bc4c1878fd123569237e85b79ad47995791b06031f0c1828ad8a8c326e222d4c11e660a349b18230e23278085d8834e8835aa642131f5a93aad1e20e2c3273235a9053c53b110a1848a147cf75a9114ebce321e249d83011e2465274e98305026a718ca76ae23f194bc25964443b8f350a223dd96444cb5dc54889967991132d76f10cb444c64c501468cb444799963ce221f679d5d273dcc74d143378cad4788544d319568f17996e4b5513c51526278c15962b4f332cb788a752b2b))))))
(br 125
(br 123
(br 140
(k 8 13 0x284f5236931362d50699126ad11e5b818d6a93a685ba4ca14e8a1244992a2ad122b77aa54a99ea54c95099a9bd436856c150232d2b3948865d4c24d1e9f2a6954e84ca4c2972f49a471110615a8149b2d6a27ca9aec22c952049149cbc4891124d3f3f022a562213d021269f38840c149548ce5fb172564c52b4e9334ac95a66435ac341272b4cd6e504a14451e2844793f7ec453a1bc928eb4916ea125ea094348d334f9871138aa44e8b60c74315156a733315a9c97623d394fc8c4fb0e2215b2320d5e266ad2ddeac7)
(br 136
(k 7 10 0xb726c5253efd0f54f86927d2f4d81e57b2f5b8aa9a42f6ab2f246a4a7dfb171365a84da7d830d26626e460e6ad2ec4c9368334847a949d2469ba0831ccc20e86224657e8328f34323d37234f986c717612f47aeec24e5234952f30c9f4492f13ac123d362aa30e1b394955aa9)
(k 8 13 0xa913e32d1b170af638af54c14414cb8d93b137419293b13ef595c342f5fa60882a445797ac717b2b8d87e96f5327c14cf5a9a92c724a1fc9b235325bcae2a2f41272554b04b7878f51451535192a8411b152d6a29932c2364a27cca5a952c102f4ce3d4b23d5235349adc659265e8bd9281c4c132a7e92fd8b95111550a3c549438a9419cadc8aa72cb28244887d04a1a7d364ee56c186ca460a362b449ade2a3f51b16e2dcad9d95f1563899304ad1326598256a3424532569829b126b78b8b74ac9b0af3cab4638ad15a9b8aa7456996b519609f2ed1a9b11aad9289d2728d8288d5ab061b31)))
(br 130
(br 96
(k 7 10 0x29c7ec5c45d1a14f317e9395bc0c5293a9b84593f393891a2535d2ec4088b27d4a46ce53627281a356f0d139274a523536136af13b035b9317eb1c92903948b711b1722e63c0c224ea45d5aaf9c89b0b73ccac24e561bd127528a3aab44aeaa92a7622a9)
(br 126
(k 7 10 0x17a4f8832eca3a7d03610972dd7a81a44639234bd398bc6415f5322c45a5c9bc557a17b236392381cc44f98e22c7b27e0629e2dd5b039787b27c63a0ca398e4918e40d4e8b9f88b2ab391232d2aaa495581cbe2f11)
(k 8 14 0x263154e62e91274b528e2754f4322e45c8b98eb59cc6495a5e9f88ccfd4e639198baa4202b5202a949825e5719153015092d27481aa64a43453c0c5ab1c48820d23398cc5c2754e63a2ea988a3c9892f46c63cce32286b50a98dc046396a4bc86ccd5311a290326a4091ac71034368648e6a22e9f14e8ba0457b1e32b523681933888308ba299ec4b9ac5b57aa67220731075958a98bc462aad1019a898cd5198a827d7b43263354653a25298a728d4d51940c5688b8cc5d6acb09d95916123155e895a8445af48aa5eaf54850cac8b0ad8a93a26d22bd17a5083dcae22a92724897a1ee22c7999152449d13a9510196a2abd22ea093923701469414051197aa5262c29cc54459154b44893b333dc449cc5c15a9d272a988cbe06b7)))
(br 74
(br 151
(k 8 12 0x81adc948b780aa44053156a22b527292a22207114956ef1262789034d6028d8f18b95588bf428632808ad26c5095a25d971925ab74882b4cb4ba2f195a91b45d197ed348d849adc4d602ad8784d95b510912ede32d8bcdc96a4a4ac9b1fa5ba4424aaecad6ea1948569375116f033f6624b5311358bbf44ae2e87c95e21e29326232de250a5c4d8a14c4f149c5c32cc63c526b78c8933f5471523f4ad81c5c2b5522b5fa30e329722e56a6c2b666498aecacad81ade229d2a294a722dc7c8815aab45ba8426e2e4e5514b96e918c89b2dc972bab54e622f5)
(br 179
(k 8 13 0x13516f2d2a229a915b89154597150918ac941ea57ce42ac999edea57a44579eb5156847e46c725b177e85493aa1266915bc644652524a91a3246433a34a98fce55a25b195b840cce30d033dc7dfb0109b9b845d3737232677e8a3c5519049a3673175b8264fda7c550d65bc47ea7231e2a4e52d3f52e2d4c70f6970f29b0973daa46189f9187b27e66fd03c9ec8b99adc8a10649ab427dfacb103339036392d09b3f68f334b9ec45e5a0f27b18e66284971367995add3a1ec99d441e5365bc543c8c75ace5eb11)
(k 8 14 0x14721e20cc340e3e97136548b54c9194793116a54c455a659113c5fb1707b88857c650122a5a95311569171871f7eb1c0f988d1e6649a06b710f2456e6592d7c89121a8dad662236b58088ba3f3932c45d3695c6de22031b15378c5dfb3716a32c87a56b78a8b75085ba85191367927e99ad622f512b3d6a208395a2e9714d2753ec78c9522569709d8fb1c9693b174d833aec78b1c49906b54c84d906c708bc652e54cc745d362071f1038fb1d174f9ec31e2240d638b89d44827527178c99dfa4943f63e92c042749acde2b310932bd1fa6893106af4e83da448bd45eb192862a24ea5c274794b95cf614d5a93b1913afd33c455a3f449531a3a3e3e66f150fda3c451911a5444993f117e84ea4c838cc5d9622e87c0c54cf94895a4e6568c881cae228b98c3c9377890f4ad3a2851154a4d6f4b)))
(br 151
(br 60
(k 7 12 0x445350ad32e6a970af8088ca03354b8465113aa4c46527355baa498a1e15afd2a47ea5cb788af43f6322047eaf4a4aa6225247ed55197887ebc531060a95367aca4548f5408a53d53719a9c5c16e54c46aa5550f446964066a3c5314063e09778a02fd027eaaf17ec5c5491725e961d4a52cc469e12f1116588ade564042f4a9aaa8b11569eb03)
(br 46
(k 8 12 0x7e9820f549c656b5303f9fb110f62de57294e9ea304f540c0c608972356a3c4b515e4b93755181585e3250973990625cb781bd4da13a932ec9b1034eadc23cad5a881cacbb2b53a9731be43d522609034453a4d4fd5a9032b52b222f516a4e8aaccdf3191060e2b55688da32f165cd4fd4b8c13c478a327ca74f50f1928f130536274b58c8937e9eb530ca9a9fa494fd1e335389eb038ba7c9a8897e95e4b44ac4b96e9b9abc52208ba0ea2488b750ca4819fb3109baaa6223620e2f554ad0f9abc4107557e8974dc453abd2368787116a2be4b5340e2e23cad16a9ac6caf26a4ad0f929114655a9d4b849542630f138c0c464719aa4a3aa4d6ea9)
(k 8 13 0x7896b35222246a9ad4f18c8b3c8e6a971225a88b7887ac6422c6d20632b5122fd0af5b857a7dfaf1a9c5c18ea62de86a290f4444b96f191965bd4d437890f444b760815f538b84cd4d2e15b5d52c977ac643d5324651b23351569828d5abe409188a02977e85bc6d1712e48c45e2bd15e1c47895f538b8ad1197e95b5315b234b88b50c4d51a464ea935baa40bb5295afd338a915a2b622fd4b856aa45562253de2fd8b8489256099c5496b170b53f5164d525234ada8a5ce2252b5305eb03)))
(k 8 13 0x1ed53012530f455171174f861a9d175486716a7a9ed8f1926e8ca1f431298b8a92f62a24cc78cadc5498e50cb781929878f14a62ec109f25cb75e91f819292724b441ce503198bb2c5e98e4c52981856af498c0e2a8c8a896f2910649c644890614b2d293354fbc62efd11f2aa7acfd7a186464fd3dc7d8e50cad0fe6728e5e89b63915549ec49ade561073114f3f16f0f53c2de5a892b43f85b54e4b9ed5224d6f2b8190324c41926368ad408ad2dd526904a52daaa56bd499554b606112a715a972b9ec6095a24cce20c9340cf625b1965a7e2f11)))))
(br 101
(br 130
(br 134
(k 8 12 0x3dd1b1ef2b45c2b53e20d7b2724627cbd93c444ad391dd1e2b5391c66a45c1c445bcebaf746c4cd5754e2f398c89325c9ca549ca02a3a2e4e0f34b9c415e4bd5e62a2ab44591b0b279a028b4b95f3946ad45084e5272727940a6c07b41c9cf29f56820d3f270ee4e527459274fa6d4a22ca124e834e8a3c0d2717681a4e2ee8b3124f011165795a46d2745d3e26e7724e8ba7c20e4e8b4dce51ac104b9de369189aa7c46a5e5617a9b1dc3bc6c2766a1168d274bd255372b9b89f16a4f8bd2545927d2e0864fd34536b3354ecac608256a72b4ea6e4ef1)
(k 8 13 0x1190795d9e28a8f11e6ae20240d9d2f2346c789ea11ac180c9c3049dab9672ce98cd5194b89d454c126af1a39153c4889e29d0a13c69641b064e45488a2a9d13112733a8632b50554b94349d3af14acac7e8833f42367335608c126a811333c96e93c45ea0bb508af9cad44e62220cbb27d1efd09d989424c4a14f8b515a5acc4a140c26331726224e9725eaf788a51029aa35824b498bf44b935ab96e93bc53a424c17ac0c8487d789317e8a1a4f1109f988837ec953abd))
(br 123
(k 8 12 0x45cf93d45e8c1287157ca2e1413e53715424c186a8449e2e23c8b0c194a62a0a352786ad4478b52766250848a3c41cc4a99e63ce5ea18a8910af23cc620526b513a488935da84569221cea6205269704ad6a69236e609d4aa4e66838b87512b4ba94938bb9ba5715256799334ae129d26620c1be9a9325e56102935688d54d76117332824792f2b79ad61a2ed2b1762ec98a5d5afd0ea4a840ab4957e9432a72f4dc50cae2a9114220d334889325e5610252d22930ee975688312f4ae9a935dad5f319)
(br 74
(br 120
(k 7 11 0x7cc549396e7cc44938f35bc0c4ae6a4d85a95ef97f84b93b278889aa7c4b9224fbe5fa13f2704f68e7b27a9f7e835d8d1a9781c7c15525d3b271254ea6eff959377cc6495a3e9391f04bdd657271474ac9f93c453a26d192369c9e72b9b81dd6a1fd3a4bcac4d45dc8e6e9bb39631e73715e58d2e5d24f394467b0d)
(k 8 12 0x45430d171fb1f7c84ec5d1109d7ec7cf58192925216e9d88c0c2dd22f950cb47aa2a0c29747dfa4e9222754240d0d09781bf66224e4d9fa9788c8c1274795e2352f2981911263037e88d12256bf5f2297117a84acad98a232713798a361ab524e7a89126eb52a2988b750a74276a224c832ee5a2d673177f9312848a92e50a74555394195a5d9e6b5868a125c47d2315055697172569741888aea97488af25d5a25b175dad5f252c27d2248e23551065693e27d231f176488aac5c4bc7e9a9bbe5fb19))
(br 151
(k 8 12 0x4643bbc480a12235e23c51542632971e24652e46447e5a84a5c8ca3ef180cd42d63212e418834f85da0c9727295976b540c6613172122de0248c7ac244d61296c052e16e9a9354bc05e2bd24a809272dd1f0fe5ba128fc0480bd52e0f53f8e22451a424ba3d4f29791894a6280a3425e033549d6a12e9396f251354bc7de30323e809ea25c80add375088d25c5d95b158c85782366b034bc7de247c8b8af25cad8fa349b88f22caf2ee2e4cc406a66b4bc656af9)
(k 8 14 0x91081a027aa329f4890d60a343e445d097c9952226ef924f0360a844653e5e8a536888c5c5291a96c0cf97e87a8f581a6a9f0f58b88d81be47aaf5229710347df25e846c0c8ca3ef92f542464a3c8d1b0fd40e8e3f52f1f26a80a0686c9d3ef11098c9ea8084e633093f4f54050225c3aa4c3a8e28b08f389398ca4e8112e56a361a4a52347c7ac5c479172724e3d88b46a5e06b520284880bf50946480a12f19a92d023d03398cad4272818cc245a92e294b58cbf4f58b8f51fa5088f2bd6a1fa9aa7de23f446bc52f1f8184fbc4975e829632bb25c234f52954191b0426c9aa7caa2bceaf111a4587b2351e1dd26b58684bbf47e943193d425a973c5fa49c509fb178c94512e60a953580a7c7e92e7aaf47a93a5087b468469fb1f4f96e131405fb1f4bc0e9679)))))
(br 122
(br 96
(k 8 12 0x8191f48d27869277ca8493ad413ef9a185bc0c4193635be54249d6b2f10f868c740c87cd60221f2b11787a6ca5c9e2279222848a0cae1af70ee539062953643c8393827e4f118b823c599396f3981824c830de41cae2327639172732b06b20c8f9584d9066b23e732720743408ab27c35895c0d1ea718e50d3ead0b247a766a4ac408ada2c9c55906206a9a9d6a29d4a0e20c63da6cf227c9b13e4dc3d06ad1365b89baf906a595ce61b05)
(br 91
(k 6 9 0x87a06799b49528695bdc4152f3ce6e0da47a5e570914284a321429b878a14a89b7b84794279c2493a131182a742130550888c1482a57550f75ea847ba0a3e61f434d94e156953dca19e681c151e91)
(br 121
(k 8 13 0x43c87c248f9032a30d46a4eb50b580897274b5454c78c831e328f232a111a2f54240d6a09b236468ccad2e0b52351f19639ae132f21244440e3e86a3488c9d6a09bcbe6b09084cd6070144646879394550908f84cd449e0223e12c7436327911a8784bcacc743632405110ce1ac8f4b88f63888ce50f86c656a48c95937114662a950a717a9b3589597a9ba1942136379d4954793a26e47d0c0959ccae232724e4a847ce51624e99a3d8e4e61b195a92b4d42729125e569b0979584e51f2b63c661305)
(br 86
(k 8 14 0xaf1ee97176a09174ae227911f3de3288a1e829111363c9070f1064dc157a0f7114bcf711a1e49fa0e4f0563846c8c97c3d05818bd1194b8a0aa2f9468bd3ccbc8ca5431e32f78aa441e49512a97d4632232953dc7b9194aa5c2550d8ca1e7928649e1b0588a7426d025e9374adee1032318f19257118288d0d69720c1e497b3a6c18e4892f2b828a9a66c78ca3c45caeb1e331f97c2447e82436a2040c06462561f2b20281c7d0d9c88fce420c93958958fc464e04fa049544461d5c4f92f2f959ac1514a8f32b88c343e49531c979ee819b863cbca88f31125e7ba06568f04fe23394a84ba5517186c73e65f1f8c89f03caae3e770ce8fa6e14b4aaec9f939ee24f111ef1963a0c49e324444558f199790349e0a107197ba3e86b5)
(k 8 12 0x2751522a6b22a91827d43274065a12e63a5a93c0632950a19598e0815092f2b8cbdc4aa5a4ec1450d0f22f197b89d1ee832128f8f98ca5ca1a32b51f2848b525d17136f98ca443e6325a895c6612a121e8c8973e503968832f503206978484b9f247e068d1f3195ac065e9914221248a6c7cd0e1e8c88fc9c9589543673195a82d52699c9c4e89d87d0c2ec86a5d3a10691136792761e26d098282ee1f1912a20e0b275acac6384e61e959393627e9516a2d50d136c74ace6331f3d8b524e79286f716a979ee4ac8c4e835be4a1b1d6a244808bb1869795d448f98f394a9437bc644e686465271275ace50995c151f11)))))
(br 128
(br 130
(br 149
(k 8 13 0x13647c44b713e5b95a2b43792e41a562215a835e83a8a14aa3c49ade5a910bac9d265088f11f2713e6311e86a34a17991b2ae63569390833d89316d1e3cc8f31c9e22b50ad2dcd62aef32de1a4fc58d5f2d8df1b247574782345d5392f1b3cca2add423cc5b88b46d2f395e9655d563246878de4bd342ce8f919e65b0573d96e1749547d7622a92468da5a26ca9152a10c64d94154af5e6f111a2b4a5234ee2869a9dca7098a849cc448a41c9d3e0baad4f252a4c7f2dc4354a9b6386f21a3a9e48d0afce4f31107746a8552c1)
(k 8 12 0xaba22a924e88c344b4c19191b5e8306a71b0f147983236392711e25d5a3d8af789831b86843d825babcbd127548ff43d2760c36869b15a2a58231de6a98c7222a92b42bde2f309b4f814cea9326d8e1267554b064624d231265b2f416e4e4d8479bc971e43a96d52c724e608772f5e20f24bd34499869196d530d8d85a9830d27e27f23a6aa4bda1a9c5b95a6095e59491abca1246b2846c8d1950a3e7e2dcf32ca57e831b28446d2356abc2bd5ab508b1de36798933cd6ef111a23516126ad2947f8afaba34eec186893bc51b0b5938b58c952f315278adc2a4ea49ca94354ac1246af4b58e2dc7985b9be72a923649d1b5bbc57b37))
(br 74
(br 155
(k 7 11 0xaf2f447c639f31b478795bcb48f88f558ad4e4f215b1f2328da3e8f4689f9dcb724a9f891cf6368f50aa49792f4c8436728da4caf0234c3acc36731f5689f98e93232a179ad48fa769786924ca191a362ecaf25ec74c863c642a67f1f1371b7991b4346392786a6d6ef11236393f8d897cd44baf497b1e3efd)
(k 8 12 0x8dbc4938ee4458f23096aeca931e9b192463c4c73e6368685ea1a63c8c54c3cf1a1a6c878a6c463226c990a14898e46d114ba3c3cade5a0f30f11a23d2f191e625d234796ea1548ad0a59164f112968cbcc88a3225c49b1e468f08f106ad229dd6a2ec4db1c92a368f08323c8af378cac4d861ab61e0833b92f4d106c78c8c725c9996825ebb193cc2352ead15a11b4bd36328f5488d9e656c9ca92aaae90620de6237194788da7e57ce457a7f35569142b44bce51a1ecad23d53635a83bc945789b63a643b9359388c937392c7354bbcde22a40a93bd9cb3aae979196378cd41ed2e11f2d5a86711e979189f25c8912f1ed2e8323c1167ba3a467778c0c48d2e26b2f0f6c35a87b26b2f78b1dfb1f))
(br 151
(k 8 13 0x8348c48de225aa10972de36a1bc57a18f23465439a8a19832d7ca6c30440d1b35848a98c8488ad548792344d952a1609dc84952970a93bade1e4653531c6091ea9092bcd2f3b08f54c0c2666abd7888ca5cc70a9639031752e8f11a549dd6b2b2324b96a78878a95452d47896a3c68a975488112e2f5e25abf415ab50f656a5cd6a98182349b4c9832d11996ad5f240ca946448cee182569ac58cb691a3c9ca0d8eb508b2a86b1e6465a9faa28584d69996a5c4b98e54936f19ac7c5785ad163e1e25a9ac8f16b6508f79cec9282ea3d6aa1958f10a947ad48dd94af4b4304b19ec9978c7d8e11f4d84d6127ec8cd6972122dd52a104cc7e6af15e89aa4a9728aa923e87b04a28465329796ad5f337)
(br 60
(k 8 12 0xc72470d40c49d0f9a92386a6c16b234d55246c96a2323639271e656a222a58323868799fb238193543503054cfe463c6364d61f4da1a9c8da2246c2dc465a3ccad27ec1918f3305e20a953b0426d52ad20654ade1f2b252a9a46304fd9a91b95879c645492f1b639232a6b72b446d575288d5ab043c4b549942f386cdc91a1e106b52b41deae294b58889b2363ec1222f39587b3cc77126a70ad3cd4f350a2c7d5a21ea5126a760888a9de72b548ad25657bcc91854ad657110b52a55a26ca9609fb1f638fd50c60a232b15214e4b8f6a2aa55a19c7b25a98c8d297ec7e074b)
(k 8 11 0x23691a1f6324687d3443636878789830d9190f21e31de34da1a6c8d90d2a646234a93f60646d0f20623d5323b18789fa1547554c8e9a28454a065ebc4b51522f5e34da1a9c44522609522a52e3064612223552ad0a154adc5091a434a952b061e09b2352ef311a27ca93ab05e215aa91529396d6b2b0a55484951aa92d55a48dfa4ec7c8a530d530f48d823f487b045ebc4939538ca1ea95b8930b52b4c186c8e360a522d2e5aa4c5aa845ab1c78af5e737)))))
(br 130
(br 96
(k 8 15 0xa71e73750c41cad2911749d0f4da56f14e44ad1e539361373349d0f2672b9493743c45d36959bcab2b493ad49991e57d334da367204fa6cf23ba949d2568d78d5c13f272ec5953a46bc66249d5d09f2ed375794a8426c1e5373956939046d0f9c916864e4bb9ba6d1aaf0ee5ba52939434a52326215aab0ad38a0e73275384d6aeae9dca720d31143a0bc42dc8d29e1eaf8ad2948d41ce6570315a4e9432dc4e91256c9d4e514a29e449d174f90245d2734a943ccd29d4d8811e41bc8316cd21064f954f2a5083a6ad426d273487b1fc832ea765711)
(br 120
(k 7 10 0x25d5249d072b1522264e95a9c4d62e2a47922c9d93a1e9b1358b92b2864e4d5278189f2863648c4dcad1708926e7212f391833d9874d95c9e228f24618e50a3c9a952779b838c8ca7a6f1b5388b274af0ef1b1378dc3d36152792068b1114bc6c99888a5e369d046a4c4ea6eae5d5395ecdc468ac85ba09dd533f95bcc8191746d039c8892349d26e1e13a4dd4f46c6de6b7)
(k 8 13 0x17a81d0d5a4ad6e256972ec20e570379cc4819ee938f22dc20d5b275392724e794da57114e425781798f34e6322dc26f1b8cbccad5148ca1e99a369597a8195f39a08b73dd2724693d1455ce44ccf64f893a4745568f77982bc9e869b23627cad9384d92ea1ab646a72462debe3c8571e67b30cde11f334b893abe3d96c1e6553d9866f18679a2e979ccae22a90e29c8932bd0315e81d045794e95893c0cafa1cc55a504a1139a095e50c65e63dd2724f392324e68620c9f2b64ea71398c8419ec3dce64e12e7b0f6a713e8f54cae22b5)))
(br 123
(k 7 10 0x830bb379071913313a54a66f322a4ed0e3287a6c378f34b8a1b04f34189d2d49713a830a925de6a18c860932931828387cac4189b8d8932771b04da74a992a851e4642a4b57cd448a91b5acc55a176a12329d28250aa41c652504a18cad5e62842bd1a20c9b13677558832ed432508d9dd562ed42a510693ad58337)
(br 74
(k 8 13 0x43c4c5112869b192623cd43372322ec87adcf350825de74d48e22a9222878f312f118c8958a8c966e8ca3c1ed113b9158cbcc95add429d1312851e123958772bd679bcc55a0974de32a179812f1b12f3979c6622b512b3b9190c72b4dd06275364ac579762ed0737143579769b4c91f56450a063bd3d194f48b89f91cac22e939589d4fc6c27c276329e9ee3e1272718c7f2a4a8897aca7657114788ba6ca1c3d6e28e5498e4b8974ecaca388c9599aa74ee13a772a44f8f7192352f1f12e0f7192342eaa4ee0f7192350611b9a9ec9dcad1e5bcdc1ed3a1ed2e5ba1e132779ba6de6f1)
(br 53
(k 8 11 0x5ba22509b4750f32dd1136a949888315a52a5ce28895443c95a856e11a755692388aa4236460bb40e6a8d878bb2232317654a06234832a8469531f2850336c3d4ac111a13527de67d1e69c89f60a34aa136548f7111365398ef323693adceaf10e223e9f7888fc64a911f78a327b888a1cc415f1b40c25115686393f034d4618f14fc9c24d5a246a09e31f4fa358248c7892f2b47c3898278cd447de25689f60a342866e4e51b8fc65e6b5)
(k 8 12 0xad3cc608f378cd479c64459574317648d0f18279cdd261e2f34b8819270f5bcac3c62244543568294a13893a9bd0d8225c46a32c712f1f18e4bcdde68323e5a888ad6463fd2b15a889e71f8c90349c63a4e8bcac4188ca4f1124f1b4f9e71f7892b2ecad1e2f39ba3c1c5e20f6f18892b40ca09424ec3c87bc56e5042bd035acc5115685516ea524eb53c5824dd232124de728ac641543da34a9409422348b24c832867b389392a5830f08d24c831ee568792b46e6e2363ef179a9c2b4c13cc92982425e6a19ba460f3849d456a95158c8849f2a0ab4b70504ef3784bcc2aa4a23f3952b061e0c72eeae4dd5e13ec11824bbce3e4e97a552225b9e675295e29b)))))))))))
(br 96
(br 101
(br 134
(br 147
(k 8 12 0x272b509f4d95a0874da944ca52855093d5ac8c4d8653d452a6d3e29452a7d0628c9b23498a7d5a26cad14a26d5a5153d42a7e022ec55e8ea1a7d3d0632857622d0620c29d4a794fa6e5213e8509f38936a5136518a35cd3ead0a728ce229cb256ad45293e27d364dc9f56a344f8959a4791654a0d261af434a7d5a839cc1423906329360429e54e2148d4dce60a1e44690a5ace67af1202a4a7223aa1063509ec4da64519428d4587b4ad392ec5d8a59c964a488d9cab502264509a47a9114a4ca792029c964a4936264799a86718d0b23085348ad14a599cc144ebc53ebf)
(br 77
(k 8 12 0x2ed2913e5da64a3a2e3ccad3dc52d747ca14bb9ba842136755e4613f571392c8854fa9e3e13e8514b5d4e491aeca7a3890a127ca725914ef30aebb9b82ed03374cc2ed1a1762cd05032b7bafc56891a374745d0a48d175d879cdc5d8f3142bb9bccc95bde52294428f327c835291a3dd174dc8ba0d5a691024f91a13e715288d11798a049f569e4428815692b46d1752966730511b3c97e828afa7ca11e4a31024fafe3ef1)
(br 70
(k 8 12 0x1f45053ead0bf458b53b877242fb3c49fa8ebf4fa645195e28cbf3dd062bde6294bf5d93d48505020b5781a84cebf458b52bcb4881a0c81bcc3caeea2a53b93f17f571330cb03828657d8294cabb5fd1d174fca410245cf482cad4a3c41ee8b9c65705518829c53e20a9f0f77d88da2f5182a94ee28c9f5f83cd0d351465fa047da7d5b390ad5a9452145693e515255d94542c4df628de21ee4d67f131769ccad1f4dd7ef9)
(k 8 12 0xf590c8c3294a28e9f7abec899eeb53c4528a57d89d21420ea2a58292b1dc7bd456b2915a21c9f528a53784fab4a5418a72b44fa95f628de229495a7aa728d6b390854f9e2514a2a1542f902cc14bf4f8f104fc24b2bf4e939126b51461e53ebf5689d10a56ce42123c9f2855393a51bc42047b21d4e2f42b6128151ad4e3350f27897e10b67142f1142bf439057f88515a5093a2b5294e53f052725dbec46d46f1087215423c53abfa38799065da84102bf4e942ad9b8ad3ecbf285ee7f))))
(br 124
(k 7 11 0x3f546f1081a36869a9fa53afc5794e1468d5f96b011f65abd49b93747dfa47d014688ea268fa357e28e24e6e7f1264fa35f6ad0aac0e3e808908bba299626048cdebb13203452268526e78c953640d131f71b4dc18d0e539ee9ba3c818f78d8a3206bf8ebfc4451d8f88710e8d26cbf92bc686a1)
(br 94
(k 8 12 0x19c9b3f512a709b7aa02a515a14e8113953cddea7924e11e2e0a593c065226ca59b9313d53a8309f29e5229c9f9084a54b0120204f349953e891123cab5fafb0fd53851623277a8a307b3f512a780ad413e415368512b438fe10f1f4da6602f120a515059084050395ad495c14aaa0aa2901439965211b80a0a7f9e2874dcf73f9031297b9e6275314a60b1308982a6f2516a8288f932878d86930dfe4f44592d43995e3019387b90e1a64aff1fe4de1248c91c9e02651e680bc42ee4244a1294849e4a697f8f3107252ed3a78c1536a1)
(br 129
(br 70
(k 7 11 0x11f135949e29f15594a42a1272ad0a30f13aa7d12415423fd5b31045e4278a7c5193f59448773c5214c849d3551a248ba4e7fab6724d4519423f4814d57f571471794c949a95717f27368a53b94749d212fcab92755cae24f2132a7caba8e779488728447d0e9f0329b53543a8de301)
(k 8 11 0x29240ca4788f180c7c509295f9294e56a214b578c7482c84275ea568ad28c47eae9f23a8f9fea75f8a71033110940ab429d1f015a8a3262a705fc7d4f0178851bc4b51254e9464953ebf0b589d1c4e95a4f96b1731cd47a9294183fd294298d423d5011ea812467a90138a2d6a28491a9c8fa8de21b4416627aa044e8a5949e29f0ff9c9e23c6021eb394093154cf14f95421d4252898a74f14f8ad1129d1e2225294ea7e6a635fc9c5fa6a3c47897f2992848ad422ca3bec4391ebf94a96020875fd255a12932a9c16c755395a0691564a9d4fafc1bc5b1e44f91d4d4eabf5388e9d50124f2551bc49885f907314e87fcc55b05226808d23c48f3a9313ed014593140ad512fd))
(k 8 14 0x5294f011ea8090153afc14b474dc52c9dea2344d82ca0e4ea580c14528fd53bec26d0a40480c164ea112750a127e9ea7d83f5129cc9438936f5828fd13151909569eab524a22446ab662425eb050ad7ebed031715a1133598929929394d52146c49e43298090925210b218d890ca51b91c054251c47c9d1109d89bf47e92344e6b090a3a4f214d4ca0634d6af232264d6472747c057e10294c8d1b21210b29a3c4c2fe6256a4a10b29808409e5eb271ea24b1ba388917f531534294394c043cbd64f21109ab850c25394a50e46c40637592869894329a393120290844c95314e95f8dd644187920cbf47ce64f2b14284927989314847ea253992847a0deb178283f91b2f47c7ea3ea715a2b5fb177d9254250510593882c9d0a4950546c044164a49c4c50a46933231462fde628e471f80cd5e29f)))))
(br 95
(br 134
(br 84
(br 82
(k 6 10 0x428d2f124ea3a6e8d12544e3a11b137989b8963190f1d15c8d5d9f421e9b27d0a4749f26e2de27414395523a3de269bd0480c151e59)
(br 66
(k 8 15 0x16e26f3314f0348eaf1d0f1269422c91b0111aad10e203578e92710f5746aec7ba4e29292ccd03073268b323ab9573dd271a51e9f08d4750e4f9368982ca1c4f9cc9b80827a064f9cd4ef313e43ca9c049f4588e9f5561a41656e1650f1d08756a344394e7ba7ce77f1fe5382ca1c5697657a084951e5b86348e8679a1c508a2ab8e8ad26cd207392ab4a1468ab28679a6c9398d3e4724e908572ecf327ca1c7450e3a50e4e5fa487326c23a63879e6f19b927484f192834a3a4fa2c1a55a4f9cc48d1f484e6f353891a5693c44919e69915a6980d942c95a5d85dc945f998568fb2525615cf19b8a4bc64e3dc78c9e6615cf1a197c4d8aa34c04c629cbb27c53ab49ba4f0139895a1c9bc04a7798a6c3cb4a834913f49e0b11286267b)
(k 7 11 0x7891a235767d26e53a0289853bc489be5018f9134044f946a781823602ad1763988d799dc4f91329de644c3da9d5a1e68d80c7c3ccfa1129f21d5b11a2847d1a890961e2a0c0d115d9f434843c0c909463dc7d1aad92954a28d21e6a1469111a55b05)))
(br 91
(k 7 13 0x16aa10fe3ea7487a269591311387c9dea0a74fcff8ea1eab08299d12a3819b43c4855090f0909eb393c61f4323b3310f42c4c1414ec75019f94387c0d560594dc7ad1e267fc7429d0a4691352c042354a44d3af3399dc9288553888a8d03958990f27d10a5aa247a881a9d0a10334a9d6a598e83c4d2429eb4328c448fa82c0e1e07fcdce681a16028b)
(br 70
(k 8 12 0x1315dcdc94a7325212ad098a6b234fc041275194a83408b5458ad1568b428ab156ad2ec559375da0240537569cc13af7a1a0c52bccef3b0a31f23bc4cce418831dde644d2524a894f9254dc9f2264e66e7756851a2c9090e9f1de031f05dabb3148427cab98a153214abb24a494ce8b20a9294a42a7e522155f84893d145da4f257ca843ce864e820b434ae529cc950105f94a1277ab882d0c82ce494a764e4e45464a8f10680bcc92a261dd07430bb1772915b39928ad23c8fd7d2b80d5d0f03)
(br 77
(k 7 11 0xb29d04f8796779a563cd4a0f995a742ca96223ccbb12b7990914b49879650a10a939539cc3c51d5344d2347d4ef37aa042032350d0e50c879068153a2c287470a192a0357439230ca3cca1d5e8278c7c79a870f539431e72b14292ccc51d5fa095f51d43137b8791ea651293187b89a84a495780c8c55d1255cd3050a7a9bc64e0da870d2830ca810b250a143d61e509e54a9f)
(k 8 14 0xf6890f69913220d3af908328cd20ce99112a31539ca56a73d89d28df2810ad2187b1cc832ca6a0e6419644c9129ccd6061e47ca72b5554f18f853a0c810a741ab49d1394c56a997a889aac732267b07b53a0d0a9f09f568a1a26732ecf14e892a1eabaac849453c50910f0f476929d043c3e8e225ee50c2c91292a032baba7d0a28c44a129d1129f8189f28c89a6ead08344e127ca75ea1494fa946f1465691d1a53a528894fc0c13e591a6929c89bab42b66e9d7cbd443916474a9be4dea113a5291d1ed4220c9ccac41a729490fa4d0c2d6a3da55f88a52a4c4d3e859398c4294624ef510a24b0f7887cbd64eab4e8479dc0e7414e9253d546815686521250692ad13251d3743e9210cf3a89dd4a12587bc4097132828e98d567724a7aa8a87be4559175102ee8a65226f57cc9d427f)))))
(br 122
(k 8 13 0x14e558c64d8ab1cd6e8521e50e463990f93a744e6822ed39878854e60a29c23e86f72953610b2313623c6542d4c9d26689a864e949a996491a0289a1e790ca195369993887a26ab2b49d05f2b6262061e7920243d369916791a27099aa7c90a9254c47eaeab9c84e509559094e8ab274c75729e6a06931d244c91618c80a269f4790f069518714f94f3940d4c262554f95750ca1aae59a493250e72ab938a3097cc63a8b0738ea3c4e50a458994e64eab5bc0c558fe4d96e23c49cfaab5082aa3c81132b75a8810fe4de4e8f56839a3e0b283063a5d0e4f1110630820e866393831a0d770f10e41935494c226f1d0c64f96f473997621e6327e4f1324a29c639a9254b51d286a48c70f9393f1170f5bc0d3af9)
(br 128
(br 124
(k 6 10 0x142a90694765a0e6ab28e3e19447eaa1566a8f24aab818abd148ec95428d1279289f23c8fa068d9aab45688723c9910ea1938a12656e1038eab51ab5)
(br 84
(k 8 11 0x11e6924a1ccab1f24a4d4ab0307f9e70534a8426f1f4688d142877f8790e628b1f40caa8d11a92a0a6947ab4508738f88f9ce22234ff3c4aa2848fa06f12ac819f621d378f9ce3a1acfb11b1f4dc43916ff23a5263ef1349d4919e6475033cde259d1f2b93b2dc9b1252ee46870c669479275590320a91a0689a3ca2a7648d1626ead46892c0de31f14efb39a143c50a1fe6b468829ccab21cb21e28523e81a1ce22dc40ce65195451927a989dbc606919ac88c151ea5)
(k 8 12 0x28c9928451a5a8f9428d1369389b5395613639d4d6e8515729d369396709b91d5d27478f310651c9de251c95cb51f1e6a3879a154e9b0a59694b8fbf45252344d424a63f27908469130ad31c3e9277091d5e6209babc8d1347a1491a8a43c7355889a3439ad65228c3abcde31f9aa7c1333526a8dab96e55cb70e22949aa4a6590c9ea61b52513e51cd4aba4e5094e5ba1493829e4e9f398a711e3f4ca9f2850eb51257e8a111e6d9396ea5948aba7ca323ea716a5284cad4a59f8b52963efd1465093221d4a256871c53f27032a6516b7788569faa72625690a4694b270a59fadd5703)))
(br 125
(k 8 14 0x9b1ee631423f54e2256e177433f426e2639a9c13685a48494a5a1a6e22f74fc84444ea2431342a0a21f212931d2423c4aba4c4488945909d5055087b87b53c855a4448890c524f187a22632262827d0d2a12b53a44ce244d117b9131cd4f3f28a4451f2a93b47ce241469508f729d5b2192aa4879433a96a4451d56825aa29e2399f4ad88d0e4a28e5aa84a3a7f2589be4153257891f52487a3f255582ab1d388f992aaca48e22a4fd929161fb492867ec955677ab87322d0f2a478a529fbf54e4941c5252666287a2d6f03)
(k 8 14 0x11f4443a96a4150a96a3e888fb31242a488fc841f663497e85050a8f445ef250fd90a128890918cfda4ab49392747826dee8f1eeab90a8423d55414891f64a1f48f56909212ad4963e0ea92a248292baa892cfd49a2ab622222f74255507b5d95a3ad14a395b251454fe230550aa48f91127f1f3e87d1fa8f2ab110fd234e623c7b5484fd4baa9cc3dad66f1f568ae99428e9399c7527cbb32d145bad4a28b73de96514319574b93c9542f90549f3254c456d853aa98632a42851a54cbd0f9495627e732a6a30ad1f4ce2aa73a19faab53813a7d3987d224a155c740da9d51cbc55c3d6e24a166ab113e531131339024788123d76554aaab4e75311aa09f20ab2520b314f95a87935446aaab13e27cbb5089f98ca64f03)))))
(br 122
(br 77
(br 85
(k 8 11 0x8f10fa4a123c9ec41479569274e61e51c3cab43c9331d43c23b337b92124343878798fce4ef0d10f45df64863e4d52728e9a9535264e7b23e2620a89d1d0f20a0638291e4327a18879ee48d2782ce44d6270926a908a1c3d1f9c8a4c4c2fa9e4e7956a7c8ba3e3195a0e6595292d22efb2e91749e0a11249673332428ecddee2428891d9bbec23b3786a2243687271f688c5c446cf1f3cb1c15b377da3e2032747c31c3c289424dd2731ab68645d3721e80c9c1ce6e2864ead8991314f0f2723b94b63c7d1711d43d012b689a869f4291318f4356c9cf2f9)
(br 80
(k 7 12 0x48487893d4d5d486027987f5daf44252189922f91273dc7bc2489c5c5da4f214f89bab5f28f0bb10598a428926e083aed06265dc257a43c56a1f1304787a8c4de422ee8a96975f29d17a4f8479dc4454189a7cf24c442c853222723113a691379cde122570f15d2154389cdc5153d87c9df30d)
(br 125
(k 8 12 0xa8bdc20c657bc35051ee4bd17a293311d99bde1a4cc8363c445b93a5288521ea52ec4f98e23cc75295b593492f18e5ed0c32add121448793e5d995332110590882a9482a8e7ba0e1a3dd0563ce429c44cad7ba7e428b9053dc99a2e7bc441dc5dbde872108f3b94e4ac99a569f7bce61a143419eca1a7c409398693926f4390ab490a72a1a958e7910a0a2c72055a18cca50d2d1952f2e897a1a87994d62049d2670d1224f9255d996261768510245d2163ab4f2f9)
(k 8 11 0x10e51a42bd3e4485358fa8642490ce4f99ba044487b4be122edf29d10a50cb2449321ec9bbce12053d364f137c8a09e72128cf79cc343ce424f9f245c2b64e5250a54e732115af940827d0a5289f4c9948107b899462b686f91467983bab6862b50339869e426e594e8a58b89b9648986881176529a49bc24aa8c6895e85e9271032b98849d7a89a1d14294894e5095ecdc4e66e95917aab1c87a56938b224f4305f29e4f1126e53ce5130d418909cc4fa3c908a795a6e8112724693d0c93c4ed243c4fc9c27e4e43e56a714b379cc34579015281ee4e8bcdc9c9072b56b1cf305))))
(br 83
(k 8 12 0x246795542431f81a2741113a0865276aa1f313558f94e4f30f2468ba62909213c90f48d2b9c8f355c6b117ab9e7312728f84c141e5565aa1e828869e486ad45190255c3c4c5025589f4798e28c5596b41c0c3395a2ad3f5386c167244c89aac2f4f2899470f7c9212230d16a82b1c88a62bd10f3cd021ec832ad3e222ab63a249092155a6427c813c90d0f30355851c356a23d0d21a8108f1070d3c96a1e5569f102bd82ce4ab2710f868937d9564dc89ad4ab226fb08535c3df254cf3156878a12d4ab7cc4c2430f8691355c0cee43c829e73726e82aac81bed1621a1ed3aa1086cad27438730e70544d12b512181bed7ab7)
(br 80
(k 8 11 0x2f447957034342ae065e9162ad3e40cbb34c848193789a1e43e1a10e9bc76ba44d0fa290f4de42f909bc357627c9baf6b213f2113abd0859082ee433728210b214fc4ed30d0ab8987751e1e9bbe6867f11347889c855615647a7cbdb49132ac8f4c889a6f0d10e518a2a82a389a7418c9f2965f89aac4065a29b139ba3df3271217da56799214262621a434a3aacef130979de42fb20a8f818f3424bb1094ea1b1311344926fb5e843a7418cbb908d6fb12b21f278687da6e5f1dd3a4dd2755c4c438b535a3df2b7)
(k 8 14 0x86c4c20461b1cfe8f1024f881358ef0f0a1a7c8ba6ef931cfefb0f24d66e27ca1be53a4e49b8f989cd49b9217bd0c9c9137cc9e1a31c9b98ef90f99b89f7b92163d0df618f39097a874544a7223cc711f3784cd41464fa0430e1f0d31e72849c461834c353e0d30d5e88f27d8e7f82a0c3dd1e8f9213e5f60ef0d40c9f3e62607989d1d372261de423c89bc4e9243c4f9471f9cc34414793bc0c3ba6ef911f0f2fb90b1e86204c73e49ba3c3cc7c4789d23cee425414f9f3139a84993ef90a08f3214158e47d3e44c89cddf2830794f9f28f93aac23e81ce5025248790d8fce53e7c98e1073121a47d2539088c4e9247e729f11ec710d898c74dd0d4193747be64eb5))))
(br 125
(br 86
(br 84
(k 7 11 0x4149eaaa4068a7510214f030d6c3638e69f089a02af8288143c204c79ebe50a9b0f69d89f1edf28f1134de3a928829ef2508f23b6549a3e10d619dd5f379c94507723d261ec415867757cdd130429cc820d68f2a88f348691dd5f25908af47c47a6e9095e7780a344d9250f31d4792509b3f86947c85ee2748510134c14478f74ec94eea1)
(k 8 11 0x10d27c30b1c40e6220e424844858f0347bf44c501638a126f0111399c461a2942953e5590a6c9098e20a88a072129642a424452163da686103031eec72f492a0b217ea2498a0245d112c91f52c8523e739087ea0a496225908311ac3a59113994342c858e20a92c044fc8418e830c7a1a16429b0c74191213f313cbf57b5912155815e8546d0c20cd23ca6e1a0f27f085868f792a3492a6d021e453a8e20def4315e45e068fa3429c41a4af7909473de1a29d258ba6d3e41441921294f24ed0338d0c8287ba0a834961a1cc6b20c8f50e428d0f23dc7952841c44af5460a2be4a9b63ce4207214e64a2aca727c539561e53f75428444cb55214484ca27d43253f831e871d15663cf50d1518ed544bc9bc4e3ab5139564ab27d0a63c951a4444751f9ea5e59642898bd0f365a1a1427cbb1ce429c921a1c9536f9))
(br 80
(br 84
(k 8 13 0x498ab44c842372155cf45b9863c52655c041f67a4a47d8693d80855d5647cf63a07b94f639ec4497a7b0113723cf19ea931d2b213b2f46c9b94ec38ec86ca18628c85290c3879764fc4453a224789bc752104f8ec4d573d1f24762230e422ec9f89c3426c7714e861dc8f89c068a8528661853c6c5d9562753747898a708547adcd64452121a2375990d0c1f55647d45ef25156a28a72ee5213f29047aec9fa89a64a10a9f09bc868abb868a724286d160305)
(br 91
(k 7 13 0x44c243534ccc648511525294043dc3e26853c42963a4691da4899a428d94aecaea8e4a60a47498cbd0f0b53d9574711251e53053bc0c8097628f0d929030ca4d93d4344069e86d15253bc4c194d64787d244ee0dd012447fa1abb13d36634291323c910f2935abe4206672baa590d81e244953a913d889c3d012ec914d8491f29d3c526bd)
(k 8 13 0x92af50d2072110390a1a792c230ca51a4ee29cf795d2415661a14bb868a7818429dc40e7ea73dd3e1ee9f29d7b2921a3b94e928619dca7a2be47885d8bb52894aac99429de1a2962ecaba19dd3e1ddf27f20a7b83de4b298b878d643ba2f298188514b8b9ee9f22f03908a2a143ba0a7b882a427713e54576f7a1ca61a434898bba1d15257ca348da0a47a4226482a269bca482a757a214a50852ee6f210bd9b9255168f132ba4dd770586889c948510a51e4b437c85ec4c27e27254162e10a5920ca189347aec8ba9215647a16424cc8f46c52d0e1a9f13e5d8bb4eaf5ee9b)))
(br 77
(k 8 13 0x18e5e9f3014342a8ca2466520d0a52895a2e87a0243df24ad4346c4193f451270f86a145142cce61aa53ccf4328ff22e8ea1f3d1061e63a7fa1f0d10f47d5650e5a3292350cf3014296b54d433f64a0ff43cf30d09f31cf30152c847c850d1b27a257a1f28327ca9a28bd2369f4c427e8a4a54587c345e94543e1a515f3014290d5290f07b40c5cbd28ef90e619487d0d0a9f2a64b1325254a7227c4f906bd4484e68e9f11290a72838689caaf0d246c72944291254af491bfc8698e54885224a95ecde0305)
(br 84
(k 6 10 0x1f50d0fb0122486a0244842c350123a899090d28a8911e30d1301829bc27d1d42a0a3a844a5623a590f6498e69f9ea141b53f0586855e92416721cc93a28931ce7a8525618f5511745449d60279)
(k 8 14 0x30e5701434103215063289f2595820c733293ca29e51321080a4b032f492be6c2434ee434bd16a92c0d1313042af602404ee207290852961b399582435980a62bd28b0d2630344c141f2754890d5a9035288b27c4167e59101828d62f4c72088b27cca6917a793e50a0ca5aa264f1744297a7917a81c15133d25227e9227b033e832a642967ac723e3294789845923479ec0c1e54a0e681a94cb218082790139c4d0531d17082a0c93a58bd474e72124a1d67a2acb54962647e422534782c0d12fd10f55d0a12d55c6621a1556215f25e9164840d2895a90b0d10af910a78af526122449dc7b21a8087d245019ea561e5129320a8b1264587b1e2932ac3c788898684c91277559293c51d4350545d1e06b7)))))
(br 83
(br 130
(k 8 14 0x710b25694a9b0f6b704852b3c913655b8a54da2c4890a50a52222930ca852b4a13c90d3490d4851249c50e1a3c657573894321e89cd4949e32b09ca4f113c8ad08393a1e85349130d4da7c95893214569a45295a1a50a71938a9c9d2b46c52c8d36c7061a94e25084190ea522652a14b222c41a1420d0a50c9c18e8342a6cd24c441986458e74308330cce458e7270ffa1a622161a9b2dd12bd1378d869918939592924c3d986af093d167e95c444291e693c82a90e42af45e9641d68a893787b30c7891e5e9a542a9)
(br 120
(k 8 14 0x5a96ea10b21ec722f4d2850fa428a13aaa423691a3aa93a90343493a4655d4387a36a94289b3f51f43d351fb030e24d8fd26e3ec72528f8a1a14758eaa6967903acf479a4643e868fcd55243d2327b1b0ee50cfd329361ee6b1f5e91b48c3b97b43869272a4fd52c47de620d4b13da3c3cf652c1deb293952f38ed0e0610a9f2f4106618f66d8193e5e842a84b5459c41e69f428855e94a9b0851d63a4f8a3c0cf61e5861867b3ce96a995a1c5a8b54589ea6a959d5520e2b5094a1d424c9957aa3)
(k 8 14 0x1f2711f29b14a3e84f9f29b32ca4328aaaf44fab4aa117275284d9950b0d1437f86924c2ba16a661893a94a98ee858684294b0d818752b45b936857c89b50d1b14a15446e269b42c353e1867d1fe7508b2ba1450dfe28c2bd12c32bd1552790caa5a0622c9f3e50a11f3d11e3e66f2b13e459964e40c43d46bd5b86d051d1512499d48554a8493831d4a71918718788d9fa77236c73e66e1fb0323ec7a588199440d6e2b5fa7512d43d6e25b4347d368521a50a3e30e862850d47c61d0cf2a59091d1fa878db0303b94527a166ef91274d444922fd3a89b42a7e26ab1120f2934f844a4d8e5e8a1c0cc72f46397a5718e2257a43e067b0ee81c74284bd40e7a89903878ab31c3ce4e47e8729a5a7ce252d27112bd01dd0649d2cf2c707955879638a5c7e53037e9371dc4ad1387c0c51a26f910e44d0a44af56eb5)))
(br 130
(k 7 11 0x8925615e794dce426c3c90a34c9e429a885224448d32712743c8334ce61a9f048e1a794db1c31c4d885939399b98e6941af450821e92a161a9b234a10c791913af89cd5e6e8f34913034a161a9b23c0699bd5d1e57a3457a868aa9)
(k 8 14 0x44c8326e8e438f993a7cbd2a489a3e770619129f0fd4fa0c8f26e3ec708926a4dd250951d578689aa3c44a130d1353caac55a362152786a8486a723f4abcd612b54f87f49c9b5e855e1a7f8ae3fd5e7710e9292721e6a8f08f4288792a855208fa7d06085a1a1d1eb563c8c49976579f20eebb0ee932bc9b24a55d0a8f5497a63913292790f24749a9e4eef90798fb1d560f3511123cd0d2709098d0af91764daf47f91ea9508ab112931354751a4751331be45786347b1d6b370a324cab146499ae2625ea1cdd0611c9b95c874d88713521b272fc4c2434344e1a9b06b0e2839386524657468651e5368d9571f4f8b2a4a9a92144c7ca8e1a835e9130877f8ae9b14589a3444c9ba2a855215ca1a0c4191b26b0d89abc2268d86aec41a4c2b83cc34f932a6c8fa123e94a4daacef0f)))))))
(br 94
(br 101
(br 120
(br 128
(k 7 12 0x2623ece5291a50926c7e8713f56aa71311f65215193c14d210a9b84a8c3b8974f838a154612ea32dd36910d247d1b3a88d88325c8b939a42eb4391a4e25e37298289396f294256aa113e90a5e5f85b97651cd4ca1fc9b2dd0a0ae3b92f439c497add6a99)
(k 8 15 0x28d351f29b206245f20e3039a89e97eff17e1c49f9ec0e4e3fcf94d8a49a448be49f7ea5411551be4ce4f4bf438f9274b55392e2931140e4e244aaa74848f988a5d36a109f1764f9c45397e4f869a4bf448add2a2ec88888a373d488935dadd42fb1325085da849d27ca706f8da46a3133353889a9e41e6461c636a324648caccaea28da844c8f21dcbf34a74fe17f330d31b5b935284b512a4d50e4d4ee5fa7491a56a71398dade7e48c830fe275372b09b3485fa647995bcc91aee6e1397ca8c13e9ca8cf228c9f38cd41a53a2852e9b8f84fafc4f4bfa388a8baa6a74b5959a44f499a86a9afe8e29ca39593d2fc2548357e5640d535f91121471b9d653e791365f8acddc599584b90651cac9b1032aafd3e9914e2556a1c54613e799e8a34d8b528c4fa645193e795fce64f0d))
(br 124
(k 7 9 0x7ea24245fb250918dc0420c9f4882b4f2bb2456efb1137e8b74c89b51afc8a84dcb44daec8485bc965a15a4dc962a917f836c850932a8412e89cc5122ec5fc044ae6209743c6e02891124aa447f90132a856eb5)
(br 128
(k 7 11 0x1050b7296372d05bc6d0b2116f09109949218dbf40aa91c85095f9f62fc2a884cbd6e9796a6446c8dc14d2528b784a848f8ee4d8b23ea362aa8fca444c6e5a25aff5084f95afd1feb77da444192e17f291c43d90943add4217e43943271274fd1b2628fa3739539c414abf94a36fd10397a12899fe1ac878dadd124bd4f4acf52fc3d95146cae71032cb51b97add32b5)
(k 8 13 0x7d9e427cbb3c92249cb75aca47dc6c4b89f5d85ba4e49cf6795ac345b85b907471594c64f2b438894d9554952249cb726c86a9e416567916e893d89b1368326282cacbb1f691978913cc8fa1a79a572761a745f8712dd6a7d85696e2de4b0317e49cb72456af50ad2ed6efb978f324e50c8c4eafcfb4fa64869ea4d96e9690d26c86add7e3d56a4c4ad16af5489371d5151e65690e9bc143a9fe7ba6f0d04b9375dc4cca48c5dcde1a13779a5cda4884ba6e8b905afadb134353a9b16a454b5489765b53a15a799773786add4309))))
(br 95
(br 84
(br 128
(k 7 10 0x14a7f25e789fe870f14948514705348853cc35912b728d4b3f0819796e7e8b73f4854950534a2c829e22a290881166730d0c39c9e6ff11f79bc6da26c8516e87529542b63e1e685869424bcf378895adc224e6789032f10d95a46f33f56b09)
(k 8 13 0x425111028289daaa3e514f71e69d448fb252228491123f09a2882c450940ab4799111e7093d909518f34ea848881d68a3ebc4b7508a2c44266230f0714ea7e4a0f28725c5392f21204ff56bec1642c8fa78a7c990573c41f68f33141a3aab133a83e9cc2accc3e8ab134f9ee2224b41444f11214ad253aa85462220f727789d4508a19085978c3d6e2843a8793dd0a41475216b2214429e68a44c4f90e4b933452ac843e8790864287b8994f3fa29452ac4450a8309568619424e4ad14e9ba16832b0ad216832313e3daa29f9ee4acb614ec34ec444f932226794b841514a5425121d5432123e4ad4e1361e53f3dc7d2b9bbc5e70d))
(br 120
(k 7 12 0x137111034fbf425e9ea861eb72568f84da64799391f0593d851be54213ea30832a9467b3c8f927d3327888519e44e92e9b9fc4252e4ea6de613250c3c43cd27c90f4c86b09551d0cf3275bc3487a3e1a64e43d1f4265e137094844dc7de60d32716a51adc90a3e84bcd422d52f0b597893cbcb745c0c90a3e5abcc5ba4e8792b49e1a069b3916fd8f8b784a8d3301)
(k 8 14 0x1462dca394a1a792528687aca50d9390d5bad44acf34da5e61a745196a3d6522d61a4e84dbec3c96af50b57d87927eb57aca492893a0dea9d978fb3d4fd26c4dc347a9fa38a753e990fd26cb7988b77a83dbcc9b2de1a2b486a26a321a4ebcc51895a5c7aa75e69b10f3ce26282f386add430903ed3196a6c99428ad1369abcc1368544942b7848a9a46670d28b26b091232133732a65fa1a509026e9691994a1908ff9689b2de121ad2d48c48ccb1f7ea6546444f310eb70f679852c7c3dc248494b297e884889cc54e529cd6e8925e4bc4a65f273887b22d0923e84917297e96e995ac045b9fa2dd3a1398687380add6a2b4869fe1ee7f4e86d275364343fa5687a764ea3206898ff4354621a7b226875a90f4eadd422dcfd22a84a02425ea7fa1aa321a7e901116a35bad4448f5389464344464ef541a7532f9)))
(br 122
(k 8 13 0x26a5b9070904d507099b8833ed8e9121a44c7f848fb7c9e416b013e64e1f69d2023cc7388ad56ea70b77c9093ed32274212ad2de6e63a5c16e9d14390b1df2fb2524a45bcdcc79c96726f3184c15229b1462de523cca340827cbb948972ee1b113ccf21e4490fb94a062a488f314b2ed159489fca50d93c443e61a1768099652b75a8ad28c898972ee6ef3040cbd461773779a6cb78484194f2726c9390653888c24f94da8c3d9861478985d9ba6e12f3031ca65e3ed13224f629d3712f88c4e1209b90bec9b9217dcacbb13713743908a2d0e230f7cadd3aa1)
(br 125
(br 86
(k 8 12 0x7bc944566e5389192da486a374141414e7331e869789729e3627ca70c74fd0e1a7904dc36863de4a0868f937258da844892113f1511b10e4ab1eaafd4c813e539c4f2730f6618e71b20a92a422667b27cc3a2c3428a2a9e54e92b1d53110b7495054893512eb74493246c46d2e8908dc9497c84ca997e857d050520a9292541636a154c044285ba144d8c75bc95221e450e6e8991b4a94392a462a43442cf52105061a79a189bc4e371549552f9)
(br 80
(k 7 12 0xa713a9b09b43c4da7e8a21a4d93f054544fd148abc4fa3c522a913e5d8f74da64544da3c85326de2404828eb0d10d4f4eaf111b4961e80a4d523e47cc3c96a370110d8892d46e0243d01789ed6a26cf103ccc6227ccac4a4f6a2913435253492544d370f4e8771f29d1294f56af109d3c4ee9313a78a6d221f47c8d23e94c9b0793de821254c6229d262f1978797ca4d76b7)
(k 8 12 0xb73f47e8f23f53a9f0992dc1329b8d96f2142849916b75a8972d49b0734858e651598fa36194972d52a89841a46c725c9f99642897ec041e53a2368510a994d881a2445926b55bbe44c8e20f32b2544ca6e220773ca7c255214cc05fa5bbc45b81ecc38793f458883ec444f85bc3d13219281c42ccf5e290c6c9088dcf5e2b70788b27b30e560fa4acaa792d53f11869112dc89a431b0d2fd1327ea5c485fa15754cb68548636f12365bc142aad602a9)))
(k 8 14 0x3f44c9f29c9fa8483e8d73747ed22133746cc7a0a44a9063c7dfa06535a3efd4c92b2129b44c4d9fb1f48889d055211b8fa4447d0d4daa61e97063912831361cc34986ff26e95b1d073948886c4d53051fe2649b8d89b2de122a30554a8442a0a079a15129b1139b92144d12fd4b9420931f284a1d6ea11e63cd1b9c83da1c3dc4dfa0ce9322c42626735ba256a26c4a6364a536a31392d4a338869424a54dbccb702ce9734a54a38fbf44a54628d6ea115e428d6438799544dabd2a254a7965a19944dcad469978851a27410a391d548d890a7ea89c4aa348a32bc28e56a9c6c8b088c4d37513e84acfaf328cad4bc14428b73f50e4d6421f54605b3e9414a45b38c6e0af123684a4a3cc369e27d82a8445a36046e82a343916712a88723679c4ca384ad552a7)))))
(br 101
(br 124
(br 91
(k 8 15 0xf13d4ee24d2a08b4a91e3b87795cc48cbc4b23d41ad0e955d889a36889dd5a464bf0fb97a267780a6421d2b12b1d09bbf63b139882527fa1d37309e31d8c881a2f31445ea08526e7325e37314455a23abf17f2b08f446072f46c3ec63a2c4e028906343a5e7b91b0e73718e2612f2f3dd130774c92e658c831c6c1de372f2371380847cbc47c4dea3ec39c4c43a2644cfb31c6c07398a874b8c8637dbfd5a14331a0689cc447bd450cc623e27194aa440f6499a63244d0d1263dc663a1ec8f24e5606743c743d91ebb1193da452a2565da5432a14569e2910f29304769642d0dfe4043cab49132833d0c9178a1c1bc8548a3cc6a1)
(br 126
(k 7 12 0xa70bf318bb40a8c0c31d20d11106234878ebc5122ec5dcc50253d2295043bfd1b98a22087a5bfd374889ca6aa4a634b40ab4478c640937204914a9312831b025ce7319ba440934394f319ba055b1303094b4fcff78c751210f4b1eebb408ff47d4b44cf71135399447d0e3dd761e26f1ec8d9fe8fa1eaa950978d8877f86b18d1d9bab52319)
(br 70
(k 7 12 0x45c29a565fc7d13043c0e3e8da2e89a24b0843bc4914c878cac670c24093778a0cbb4ac6420cbb2267b97e594084acc4f14cc34208774893223739448578894bcbc2252e53c4cb618c244833ba6431a250f010bb405324882972ba8c5c86a8b1340bd41fe8dce55110e4b8ee99988a8a646380849a2631c6c1154649a63439eeff48845cafc4ebb312bb19282a88a39cc349ba624651348cd502ad)
(br 140
(br 49
(k 7 9 0x569e2890f10bf4aaed01518af24ca356a049b88aa546523dee3fd1b11357cdd5a91146a1a568d95d2965dcb62e1064796dee4bd1b4ac57cff2e95b43083a19133fe96f743861c54f12d2ae9e31d2968aab66ea1)
(k 8 14 0x88901ae84fe3b1178a247b92e539112267ba5cee2529b9fe789ecbaa9a88a1d2a46c43bfd5a9128446cf147cff2965d89378cfc52d2651d5d0e2a695cbc4065e8b4b824dff4b44e6e1772d4cc419274b1eaa344e2e12250cac7fa1a47c740ae8321d2abb7ba6455c89bdc44e9b175d94b093147537baec23d0d4a8f72ca5c5192e3fd772d3c65623e971fe9fa1cf580a041e28323c87126418f130cf61066143a55425351105d9a4937b9373fd0ead0e64194d378973c44b9e3753d87330c771ef2b17639cfc39d6d0e95488519ef3f26f4b0a3a5852d2a2fd2f44cf72cd452e4fde32b12e2375d1eaa79fc050247))
(k 6 11 0x44c7d8f198a54a114b7f9154266e46c40cde264dcff0874994e4bc6df6ad095146ad4093250c345fa2622851d1c9729ec644cb63fd114342b47fa267296a971f12fa2c4d1b43c04f5)))))
(br 134
(br 120
(k 8 12 0x1467104146a3a9512b4a89cc9d7e5912b47e72ac92b4696e2733d1464aab32b0b2bf939a45f8a33896f0914e1c559438799a553475594a9462744763e93a557f1908da3e28e9ba2e575934a12045d64e2699384a9a56e256889e67b0a32fe56799a49ba4ec3067938acc467e4443495f5650e7145c7632a10799952b4651620cee235460ee93c7443a3223c83939548ca563ba3449d37087328ef678eadd2a12aa9a3a20cf72724e27f038eadd7e99)
(k 8 14 0x44e6e13f5465699bde32710f744d3738adc1e75d40d392ed2a4ae4e388959dc5da556e1275f9ef191ee7d9c4f61ee9512b2724e465ee7111651cee22d2ab78ec4422ce24696e2dcee0ee8d12e9fc4df6116b71168d5fc040c269266ba4b97681861a049e9059597e8b80a12102458bf10a3ca1cc7019385d8f65a63a955b8bb20a7bcacf30cc22d4c2ec7bcae62849ec5555a414aebde56799a44b9ee93b0d1d057515339072b3ccd24ac8abcd86177331773f49e3a9512725d15959278e9e610e20cd249d872b2123de2af31ee25699a6ef74ba4f1d38a2e32a1))
(br 129
(k 8 13 0xfb49c5692a255f6b71f69387b11e6d5ba8424481569427a9312b4a1122f55bc24424da25d161dc8b2dd3223f091424516189964244999a91f7e84ba232f5b89117e9993a2ca1a6a224990aa619e64e6d4793f15eb725e9f8fd2dd5e9111a5ba644d4fdab935112fda38bf4bd6e224f54f4bf93a2e5244d1f04bcbcbf8f82aa127189cd49ca524a6268d2268fbf489891458f291945065a2a1cf596c9d030127a4444c8899ec752a49cb7509273f421d462054e1548d116fd4bcf48ea4ea111a49d0611a69155e6488f3245fa27a50ca4509a43d88b34a52892663a958f84b946812844b9468924e5b9023ba64539425fcfc3f502af14228c91284922c8a34488d49cb74ca2c16e8b44857cd49a92f5ba4e8b11621e7e6d4cc743892f5bc2602f1)
(k 8 16 0x8e81ed6e38d74d29d46c8d93a47c5493aa20d29d8a8a58dc14fb027d2c24cc32c84fa59e7270d2bba88c313c3d9024c987272ee5a8abfc3ce4e252f33ed6e24ef38c9271e67b9c4b74cc45094049396e4742263b3d4c5fe82a127e9f6808a72dd27404fd3ec98a3aac8d24891b30d420a1229f74b4088d2dd32ff42632f10b0a9a692b4bb408bb475f615a5da060a1068e8695da5428c9e9395a0de695da05fe3d4255f611f5d7ac6497adc5b8488695da541a576818ca862216138c648e9eab726a9128454c7b256569772f1767a95a91031d94979583398d76a18ca061317))))
(br 95
(br 124
(br 126
(k 5 8 0x4448fa22ad08f4a86309d31c444ec0c4793a7744cc496a3e224c22762247c2871f8ea25e319)
(br 91
(k 7 10 0x5687344602a92264c4ad3d5018187aa5546990569ce2646501969134060643d0d13a6320286a8c1ce030321a4068a4c6131388a24a690f0678ea1e1e49d5698e868188712e651ee84a3c9d89919435010f14a9ec86a2680a2546a1)
(k 8 13 0x9528440c9598943134341dd03468a2c0d5301081a2639c051af50771a4a13d68689987192020813c52b19434d22a501226808bf195090f10129d031f2322852f2f23a8084363e819cc9deaa310d4652f425394490d5491f40d0923e93ce446a66621518eaa40ff43a6e632643fcaaa98fce60242449e1a4ee326922703093ce66243519348a984c7c8f8166a31521b399391f49c938e620ca31ceba28e2b2f8cbd5021e5094bc205862747931c641a63284a3aa950ab410301102f5a29e228cc344e1a1ea3d52a56a044795a43546891464ea1a4790d78a84c6112408952a8f749cc74330c539ee4ae4f131134c861224993dd1e4c4f540d844acaeaa34393c344c9468f91d978a330e560c62ad344ac764ef18c88e889255e319089cbd27a2c0420253cfe3e404a6a564e89c355311)))
(br 84
(br 128
(k 8 15 0x21a73ab845a14a147c8d1310d43b0c29ca621a8f9cc8bab91f49d1f030e68992724e7381adc9392349ce249c849c60615d6314a429c63ea311684a761e26b23cfbab8c348d133b942154a2a2d098f8a31468108b91a2651913a291328e128f146f1958813c491a268f08f9188f899dca19f86b0e25696e731465150956a045068a2de260f245d5d3f5163a16f4184a3c45a3e0d69e8e52b8ea12f181cbc48d1384a5644c2dd1f1d9f84388784c8d2b8693f0a8cad3f43c254225616e1a5517b57cf34507343cfe3e12f091674a52b868a159e3a5bcfc9c87921c97a2a7f1f81bcc08f9fc7491c250a22c78a533f8f89ea8294a945254b9788f292a0a2e4e0d6f14a67f1d81bf48e93f94845cbd270a33cd0224f411ed1e55497bed1f39cfe8a14a8ecfd271458f879a7c7b05391c767e30c7b93a1e1b11)
(br 140
(k 7 12 0x2b42951e7110956a04f116e4fcff0c340c255a14679bfd093c47dcfc7995b0d34cec7f8f3869094dd290a33ce56ff388f30a784ab5023cde31f051c3c84a2651cad6e4248f3fc9bc355a1a48729a56cdc1029712e2da1e127bcade6a114a8e92330d053ce562ec254d252cae5222c2563a2ed1d9984f9c5873f788439a45f22421c3d34ab4799343ccad348892aa9c3cc8734a561b11)
(k 8 13 0x2b4798f347a845694240d4939a522545bab484a851f1111e7f92a5248f5093f1ccb0a3d5a22a8eadcfd12b12a53cfe7a4fc4f8d28ba4c45e2fb0b711e42853a1512f32b68214944ca4a9cd2ad408438d2f350881c752b13242c9d1f53427e954de3a4de5612a7b137254f73f8fbcde20d22ad343da1c9397c8e9e68913f91a3e939eead1864f934349273dca14f8898e9514fcf749c11d21cfd0ea1224f71313e7991254444cfd5aa70aa1558630c3d9868710ead348511e45513f3dde6698ea56230d)))
(br 120
(k 8 11 0x1423ce3f010a33ce0228c42542f31e63cd431106320e2215d87a2269518a1275e6958ccac4d63a22e22225fa2530f5b91f10922d332f0558fbcc458aa2665f2724e12b2f8eadc9388b2667e22c45a663efd80c0c81a3e8c855938419435386920c4c9071d27d2b1f0459ec9fa494e1ec2aa7c44c752b278884fd1250cac19c9d449331f0a187850c749f2763f197990f49d0309dc761e12b119388b1173f49e06890958e88ec3d273da856f0d)
(br 128
(k 8 13 0xc328d2f2dcf33f45bc4449caa4bcf3469fa5ba643ce321ed6ea10b3aaea9a3d298c911939fa214a292344d2747cb43ce8b1f9a8f350a7c8f93250a4e46893c7d4628442a35e6224991325588893c44992856f0d025d1e40a665e889e608f43672ad12e53bcc11757438554ba666a25a45a3ca3226509022055a102554ccbc1bd02284719485586c464e1161f7494c51f22e52997e82967e2965e7323a1274bd2b8ea3d0d4ca2d6f03)
(k 8 13 0x4c440c64f51ea5bc0c4696f0d2327a82edf65bca52a49cb71fa5bbee060f74aa267b0874ac743dd0651cf74aa269f07ac752a4fc9c20679946958eade1b11206069206267b4749f30cf386894a55272dc22cb77dc0c3084fd24f21768ea5513b4aa211d3da556f0d888524aea12939c53761a3c889e6813fc8896e25a7ba5c204ff96a8c1ee7b1852ec32ede695091d74bb11d0f69f2ed2b3323af712b27888438f69527c47d234ce924cd2a9b98de650d333cca35bc3632a1)))))
(br 122
(br 80
(k 8 16 0x23c81253031024a52a8b945253515a61b11424f912f11f94bce0611394c5cb4c362244c89cbc227454ec45f327051a048f97a2214e8124e8f4dde618c7111e9925311115a689b91e5af34a824caf40ab44e902a324e4b9768f25e3d93e4bc9f2eec2177614789f94c462e1034b28d1308344d3a4091e630419264ba755a20441a754607956c551f2f04394689d753b117c87111f3724e51a0a7ba0c48c5190e4192a53caeba5d8a8c16660638eccdee11e9520ca793c4410f1512a978f90f12a1c62b3b53a6ef386c6488879c56521ed371113da742ec973da3e3222649cdc3da748f11e1ee53118b88f4260644d2b49c4390f2871d3d8a1c3cef1922709868fb15e84c4c29e7e3eca74de5a6512a51887255f6538ad0ad2f9453bcbc5164f1189a7429b2d4a8954065e455275153f25f0989a3df2b7)
(br 83
(k 6 9 0x11118e86bccb7222205e65b84a902a308f44902f3112b78191914b93c44464891e64ef363c042544ad02a344e222455944c1a502a34689511195a8c49e23132456ef9)
(br 124
(k 8 12 0x15903caae874b28d2f44c4be624e60223d133ee2223e7da874b4bc88c4d222867dd2ca34bc28e8688c4d026308115679a5855a9691127a88fba5a052a10647a054640494a6e9120626266fb0488f2c7a5c7c28d1f2726693c4e22226949139b91e23ca1a0d8e9105f4063e4051e4dcc741841d752d7d84de1f5d0b223c56268197c644cd034385791ea5a052a23d1f51a264ac20d8e8cc7c9ba3c8cbec4794151503139784794461296979468124487a3f010918aa8a206a313a1a347da26254a320643a3c97a22fb10988c4d122548f26e9790f11d454ef5340d2afb0ee4253f47c4d22b7)
(k 7 11 0x10d22e86c9c13f8f91f5d8b89cababaa54a33de1b1921ab721a23ec710341a2681488869c4810f363a463208f48cac86c4d6f090b747912234b74c93e47cab16e8f24e81819032324494347c9c938895ba332b14b9391150d2f8cc7d8f01))))
(br 125
(br 86
(br 124
(k 8 13 0x26a98c6c48903392331111baeaa29ca2b370a9888a949a06a711a15d9fa67118ca0c8ca3a889111224091a54c7e724c45491131ce6370127288848c551d4c66e234638ffa1c650626f434e602061c7e73010c78ca0cf34b119a891b4745bc548dc652223e5bce54b9889a8af86a3f3946e022a410b434c5394cd6e54d64a6a634b88a5488a06a993a446369b848c648ca3681cc4aac452a284814dd0680cbca88a8cbe3a40480a466a102af2863218c81a868da348dadc2dd5f519893357499d448b90e4b922630a725e36a926697ade2313)
(br 128
(k 8 14 0x8524caf1e5192367e8932151147d1b2be72890ee4995e992329a857cd5329f042d0c498af3b8c6b74d512227510932bd2a8dce5330d27e578552bd125144350e5bce5325156911e5592a40a1b393cc0c5b88fcd4b79c9234449ca6b1f8c91b4753515e8da7f1911b3d89521e3afd0c681add1226a81a1c1ceb22be72a8a5532c711b9c92f2729ec6caa4455125e3dcfc9ca7b1b48888c7c2a8879fcbca3a2655e0a4fe5e88c6e8a047cbe8a7954423e5663c6e3aa9)
(k 7 13 0x3fd0e5398e47cfcf746c810a712f9da3e7e7b89321f1f8da44639764bd1b3998621c9f25ca731cd214e8149d4446d3e4744fdfc838689f23c86a1d2f12e4fd0f1b54a84408b713f3dd07198687144c7ba270d10d0e2c78c8aaa3ac77e90d31d6e954c88729c9f9cc8ba7eb0a3c1c49544d0e53a2e95c6c99a32aa8870f6619c52a4754ec70639553e27c9544ca73498621ca72542a27799c4cf78ec355311)))
(br 80
(br 91
(k 8 13 0x912eca4a7af14048091d4988f5dc644a5011762cc64c62965dd3501445272b1e21e32f8c88f3dc49c6e56a912b3484ca22938e899cac34c3c54a3642c7457a1e476370110e1a52af126695a02227478ec44f70d10f97a3a1dc8f5d812b1d43e929d0f287c34f625a579ec86c7447cbe0221f294752f78c0c0654298e864de664060652448d34a1a669b9034ce9b594a8788ca4e98c87a6303a588dc750f4052d25b434cc87a3a98a030397937267114bd1b2862765e9bc3c26e98d7636a2c0447a462623d76236a6a5498a669bc4c0f22cc75012ed1e4e91978cbc4665a2545f4ed2d26f9)
(k 8 13 0x1e27cc6ca48f14aa2e2748f3c6067c88e93e5d8bb7bd8478976430a54f9f261a3a8586c444aa2e7ca1a31821d4d4a94e7bcac9923e47cc34aa1a718d92946c8ec34538914abc49909fa1d173deba30c914b91d789768f2ba788478c38dd748ebc52a244245075d3c62e2ed1d17643869c6231928a4f9228e89123a8780829c86a1e7af14050a29c9f09161a1c4fe3225ca79e89ed150210f49232950c34392e53cf5e21a5450f27bc761a7b087a283ca36873de3a4644f8f73d48a3e22a9))
(k 8 13 0x48c64468912250a38c04224851c50e112a1a152af109578848a4e3220a9e9124aa4e0208ecf52af1093448914767b0142aa43c8d231d1211295789f21f263a24204914abc4226f948889255e28f18e789c63244c225198d9cc931264653e8f2568689f4051d1e28ed0e7a44e321dd194a94516c3cc748e955127b54c444751224689cfc488e3178c881a1c8ea2e27f194f64647526476069578889a32912248da7ea909591b1c8ea260f72944e7e23c47a54711943891e254873da263f0380bf4224917c952404255e21e6027b1f2255177893b1e216e3b4780a2e0611248be44e61a7ca063e5224dcabc6d53012369bbc526b7)))
(br 83
(br 84
(br 81
(k 6 10 0x57174a2a3a8497c5523691a3a8f8a2a130f24c8da22a19592b11d9fa57112ad8c409c48c90d958554495a11e43d2386cac4acae2fab50a474f94985f1f28e9754287)
(k 8 12 0x1033cc3f6463f60648d3779a2c731fa476228da4c91a062569340d6e48dfa48c91a1f2b8887326e9fa1a26e8f95a4e3646d0f48d0311140e1e3f51191a2c43ce248c3cc3c9fc6d0a73a1cf44985b63e8ec0cf61ce861038e903a29ee220730f649b1e3a79425fa21c40caa7b1cc49d5a4de321e6566b79d2c918ada1891a5693285e6435432845098e8690da78a9d1656938d92321a49e8b434ae23052224fd6547c95a7f118d91123679a22a14791f1fb03127a2c44a14081564e9fa3c84a0447bf447d27a2a1a5144767e5547c44a9a1a4754528a2048fa0d951195843d051126f1d03a926827ca225b9fc6d2623cf31f31b2125b9fa79d24505298d9fa79c7c7ec0c4fa06282afd149110d44c74719fc44e713))
(br 80
(k 6 10 0x28c8511d2e90a174f12153e86a06f313e7cc4417cf64fa1a818819e519889513c50943503799c4498a38191328df21ecf91f3312444ad0a4ae4e819e29bc752ab7)
(k 8 15 0x7995a10a3bce48d8ee8fa07291e7093891b212f3468c78c8c740dfa14689a35f28111f44dfa465e65b95a15a5ba4c959584795b19222716388f0799ca12ad24e5663ef323e898b23c8a5c7e52fd0b24aa26b7818ad226b77ca448c8e2468518e68511b43e72932363995647c456e7e91b3cd1110a1494767e8dd0cee4e527889c424d1f28689abd5a519094e4af79a34475261273745839d0c39a23133bade1a23ef314621a5588843cb48b79c9c7995a2b4a3468ba9e487a2ce34311d9fa4e9591189845a5696d0e1eb7129a18a322c958e8f1297298f8ab89bf60622256c643ce96444f671246a1a6e8f90348d1fa5bf4444fd46d564991d1cc9b954f6956391328c5195a8d26e4390f518a29dd0346d1189addf289)))
(br 137
(k 8 13 0x2dd268895e8fa64a11278ca129a92715f354ca7c57881524f216f4943d322de130324e5b8468f7272dc4392e4464e5ba542be864dd0f5b9dd1211b9bc754529288d45322dcf384c3487a4e1e4af5a5519ba5e27eb749e224dc4b88515e775b831c7e4f4114248c6636f907725e3e47e6e23e5150935a1c50d2fa2a1277408a147e361112aa5c958f68e89fa371d426828712742481d0c8ea831b439375b97c2aa1248d37a191d8d9de1a23e040d05275f9fa1cb714143c9c9f82dcfcee93c8c970554750949850e7f1d0f709a4884a7f418fcdd1ea9)
(br 143
(k 8 14 0x28c438f2770a5d150e50cfd3bc0c25e5190f3946857a1c79122552868d3b88d91b11e559ca1c23d0e21d468114343a8450cff23297c6d0e9115e559467931be423727465421c48dcbc5153f42506874ca7c26f3126e7f9571d2567f95649c3bcd61a18c774fe6f594488d9dc1cceeab1fa932bd3246461ce5031359cbe5229511b9383e522631c68650d1b4e6327e9191224cd0cfd0f9a19fa79a587113548ab28ec641ec998ebf52a079319239ccd49aace7cc649a8a5a0d32fd97b1c25cd6478c324ca28c3639ae9642439d151b084a8b412da463e66e4ba3c3591ec79784091ca5a465725c8708791a3d46a9)
(k 8 13 0x15e88b1c8ebe5031f25491c48d1b4458e819f33108cc3d1b7c91b63a066b11d46df2a12461e5394464e8dc34245094090363903446ce222c746e6212254b1d032168610254a4d110f284c0e1a2128121a8da7ca95093905da1e869c9e449a3240d6e2ec87adcc7a1cfc9ba1a639370ab0d87d442067b187572dd0e15281a04c797c2450a86618972a5271b3bcac938c73e63612786c6e0a1f31b18f278c893a130d40c0913b9433f43aa4255032a88931952c791888a3640e128727a2a65e5b24e8325c8dc14418a14b850a0d0e54cf32dc6415443a341e50ea99fa1223286cfd39426ae63c8e564651b424a111b3bc3493a5e8dbe442b1c97a9248c234f31d4251b428f35089f92f95c6c9f93d8dc750949aa66e8f)))))))))))
(br 120
(br 92
(br 130
(br 119
(br 101
(k 7 12 0xbb48427d2e5b89fa3ccca396e51cb725e232f0974687f9268b30d3a4d46f24c9acdc54d5749a5c4596a99927478a84f91649d1e232b0574592e11a4e9628b24c49a5cce2752b4450d3a88b2d454b0e0240c93127331824d5114eb0d3f2714725e564e4469622d527473a853516a9116971164992eb58087e9269d0594b83298d3a7d0b14ea2c2f49d93b0d3f23)
(br 96
(k 7 9 0x1eb352953e50cc380c9c4e84a93b3d978751869f9383dc0c9e86f4eb0e57111424f85d9bd363d55626286cb486bd4e64b44ea6286a84969354ea1af59989ca844ed55312230d21a4d53af561c5c4c5165594e0eaa79c89b29cc39593927af505ba369e618a553cb6022d4a711ac314a8b0c39ea6295cbc13a3acf54e95a3d3f23)
(br 91
(k 7 10 0x952345351aa9058c8d162132f498f69d1174a91a5e93348d8f3904ea2e5e25e7ecce2a2727eccc2349da1c0e4218c31a6c5e9cc508a1a4a62aa89d3e48dada4e2e24c30a6d1709346a9c8893150e5a2c5fa254b14e94346a2e46910f508da7cb44e51a5ea9e4701)
(k 8 13 0x12f49d1716261c8c24e97a76aa4bc53c8e7a14353c9c58d271748e1a752921872f14e61c8e7a49d2faa89fa5aab30e869104ecbc25d6343458b529d551f541498a124c33a2d872b05592f3d978275874b8b89cd0e4e16a539873d27a9f0c70faa79ece64605d2752e6316a53a2f232824fa4c4f56a48c6f4eb0e568f050af49d9589d0a14ecad864349eaf497a4e9d0fa5e4a125d7a1e45b25c8f2853b2b81825d16952f43a9225da76867b0b14b8bd31cb516246a2d4e16a619172f14999c5424e666188b81c8424c7ca9e8e1273320649a2eab270bd308fa24d6a6189b2f858a3c5899d172307c8f7554988b214bd18649a769317489334849ec9c5a8591f48f4ec5c2757a2ce4599c53a3e7b234f92f2924b481a76433303e91e9da4c5d76fd))))
(br 122
(br 101
(k 7 11 0x4d4b716a16e8b90d1c50d1a4ea0622c5bc0c47cad2a2353e4cc5ad1e1a2347926aa1a757b2313a2428d2751616a50e4a9d24a8d4a89d1868d4f89d5e845987432825a9872b48e1b0f13e27d8224a614e8bd26aa0893959554ad1e86a751625686a556b27)
(k 8 12 0xa524e950c727e6a40e86939748096a4d5764f91725cb54a93563a344fa56a1a4e9d0bd2762e1749d2af0d21a7b0ba4cd3a8f9585eab70f09d434868f647cce57174d8276569543461916bda184cd8e294588f6854596b0d162bd08f435165e93e9d93c44638c74d4a5969430a54db1c9f2e84ad6a5d25685a2f2d4a8a191f3512b2c92b26cbf0ea8f9aa2c2c8a72fc959275fa3e6a9f24e92a2e50c8f9a828a3c9b95a553a14e89136216a71169b34a143789ac462e0c29f28a544d53e49d41a192788a744e4c255ca19dca1a2d3aa586b0410d8788d8bcdd2612a435164057b3710d4597aa79188b24a4964e2728b97afe062072510b878914051e21a9516285a74bd5fa2e86b7))
(br 128
(br 94
(k 7 10 0x17e8b14324d16a70bf2492726ea7c6e7215e53a3453c9cce0bf4bb0cba1264dd0415f4f95886cdd368b15e8d9274ad4f24e8dcdd16a742bcc4884891a42cdc468f348d0a86d3d165f91b2873f53adc48e9e6191a49cfa42861a831b11548d1b49c8da4f4142a2d52cb)
(br 101
(k 7 11 0x8d87787a4e136358f29790a2c908af5366a458930f33508a869279ab05869f24659ca19de1e93891c3ca0c6d278683bc9492d3e4215cab892c8c3fd4757aaef32d9dc23e9a9795aa4236879dd1a9383bc8c4bcac93a2c9e88fa0c6d52b5)
(k 8 15 0x23cf32dc4dd365954e286af7989b5ba341e72b3e85d07795b04246c195a3d1a9f05ba4b2d908938a12bd1b250af79857845c8d428d60d74929832d95a544994a6196a23c55caf95bccfa27eab95ef3186c10a1c967e2473fab92395a3c49829e50e7b3f91926858d8935b9210afa6cade6a746aa423e466196a2d44790a50c94ba24e85bccfa10b4ab0422d36b796b1c2a4c79fa4e126950a749aa4b51169588b4d97e11a8b091a8f4346c94b511a55d4b413b9432865952da7c8c93123469dca953a1636144b50699c885936a7496ae27c6930d0b96a9420c779b88b4d867135929355a9867795a35821363b92d4594f4326ea791626ea7a2d3653c8d6e26e23c9b9fc8c2dca7a78a0aa48b085859de6f1b27e51d5e29c2151ab5abcade70d)))
(br 134
(br 101
(k 8 14 0x13e13e973b97f1b1433bc8c4a93a3889f2766a13e498be631e4a6a4abb469522549f11a9aa742bcea2fd3aa93b89d1c43caa42c9413c9768d4bcac1de8e0c645a6c5e9de4625c9b1594e8eaa924a46e833595cdca196e46d254d89395849a6ab530c499871b187239e82dd164fafc46e825a89d929de8f0f04351d166094712688caca6a229f4e8446564f89fa984fafe8e9d9284f9532b152bd17e535594d51195a758627b0f0ea889272b2564ad2e1167b5fd1d6b27)
(br 95
(k 7 14 0x9ac9c9381d553470a3a2ca93aa1e5303aaa68e7317a54b0d0b1b1524d4a9428a71521ee87478d84ccc6b130c9c89d536564fa3c2c52a5484f9d56a7b93c444e88da5c8da145ea75362149bc6e1628f21111215133f0953a9131b11e29d0a9d54bcc5093e1751127d2a0ef3549d3a0ee6113e4d4ee9d52b0449d0b4cd033a88b40e1e22440c9b53a15e6b7)
(br 149
(k 8 12 0x13545d2314318d2e6184ba665330c4697a54a4d4e0c699cd4a522e53a4d3614c4b98cc324e8ba4d1f1b13650d0629ca1a0c9b0a91fe2e93a0845d2e6329d6225c836195f06324d2b271065054d99c5d1e13aa6c9c24e9da6c5c389035494e4d45a93b2741d1cf7111f20de9b3d84d9853e13e631424f9c56a2826189b4f9854a26c339353ba244b6825055d4589f6189f5acf51a06f4d907170abcd5274199ca0a8645c7cd5d0f9a9dc4d5113d94aa74eb0448cee638a717a9b17aa94d66e24caf0f95066a0ba9d5490346a5c274f99a83babcc746a0c0e242d5d034689d13a7954a9e8ef3)
(k 8 17 0x45d2350c91c9d0b216f30f35b891aec91bccee4f4894e64e2167731c60a0c48cee0ee8d60aec2a4c74987b4f5424d52342ceef39ba3c0714953aadc3c4e89d38cdde6275822756e46d113050b1c4b72226096e772a460a7c2a55b87a6ef344879c8c24cf3a3a1e0eb4743e86116f39bc6c22d0a9c93e5b86927c9d60c9e7a42c2928b31ca9298e6818a91ee225b83dc9cc141d1c818c72f64e8591b4696f3922260a7c4de362c440d168d91bce9ea712a4cd8e49d171ec2943dd564e13ca755c7b8bb050615752b053e4dd1726e8bb057614a29d2624d825bd6e1e48c2bc4aa74de2474f45adc29d25adc3c0de53a75524952a1e49d182529574e9844ea9cee15242c6c90a757a284596464cd3d59636bd45cdde69b))))
(br 78
(k 8 12 0x43d370c74705d3fd1b433f41ecc324e560f74324cc38791128eff28ea5a4c9aa227f8cc5d79c9c79adc348ea5b92743cf60ea3dcd43daa72795a545b8ee5f9235d92352d3312f27798731ec5768e8b1de1e24e49ce63d8533fceef30ef0f9088f50d470593a8d24688da19dc498f33da5c3f9264788f2b85d4bc9e56a905d145570ba9743d479a83ec44195262ec84328ea1d5863e87f1ecbb3593a7c7fa6a7e89f11ea19fa77ab87b27c8d50cfd43d2e0bf4591eff0f71112e479742ea229f939274bcaac3d6f03)
(k 7 13 0x3e4a927c319fa7c89e9a49e97451d27459d552b528628647d8d214de6a938f95b89396e7513e50d5e5d9765a15e549d44d49f938579d5533d3e8693e4a3a7dfa9509ea2c56cc15d9de1e49d0f4f85d8b2a191f3526e2bca1a4ec13a912950ea2eca123e7aa0aa65611b2bd52899093548c54bfc54916b781903075a3c6df28d))))))
(br 94
(br 122
(br 136
(k 8 13 0x2c41b4f6a10bf8a9629911725654506fb2a916952723ed3e20d623ec3f89377a844194320c7f87a56b13d996790b108b8f9f69533841a5c20cfb3ca7c459f6953d8a12867da556ec704ba0cf21f6b74a92b246b14cabc5888b29c97becf6243171323dc7c45861bf62f2f13253c9c45d860bafd1fd6230c9922e5f474187dcbc4592f22df6670aacbd069923e7d9ec91a4ecb4f861aaacb25efb0834c9862c517430f71f87841cbc41ac43f82ea4d430cec39791722c4dbed2a7b1161e52e61b2e569d1de5b883126ef8b84cd2a7b11f418953d996b13785f99c7b2dc49cd6cb458cb2dc5b8b7a4818e8e7b2de6a951557e94724d339a96f2f7d91f3ec6b10b47d06bf05d4186b5544192f433fac4398974989cbf42a8bb5541cbd3291)
(k 8 13 0x10b45c85a2e2bc8b8fcd487a021f7358bc843bd2b8b89acacfb919458fc242b32b3be47151068f94a2648b29c539331f9a84be6a9d09ac7d3e48a724dd4316297a731f80a647da8651e1a2bc58a03354e63e679184ed2c5661a1766ab105899c7b8fc842c4498bb2f4ed541ee2a3ee6a17523106174f3355889ac7cfb9782ab2f1ed071f26a97bee429f2922c5499a858835a66cb1f3ee42918bbf41de7d8fb87cbe2e3ec48a6c809aca19de7da5646b721e0d68b2662a455f626cb78490950c5bbec4c9357ec353a2746b21a8a89f7ea543f62a848fd4e9e52ecb))
(br 134
(br 95
(k 7 10 0x30c25d0629a8352880a1420d2e999abf4b70992543e8eaa96589d255fa5bbe44a83d954fa4ac8326681a7cb13c86720d0a0f69f0cb2dc7b459d55214f0b47d271064aa7c459274189f99987474ad3b1110a0e629d3685099bf4ee538fd33a0d3a2872146c90a3695d1c8da573726a3e8851ed4e295355147b0a295506fd4cc7d2ef3)
(br 158
(k 8 13 0x26c22cd63c962a713630d2e48d4f0b04aa2c84a1602879de2026b2467953adc097a1a16822c44ba15867cb2c20c7d0cb4f9e4aa1f46596e8b07920cf6a73a89325cef037c6d03163233aa9c9b13657d4e4bcac9a8a785a0d0a20c7b2dc4bccd2b1110622c8d0aa795383ca0c4aa6c588933ca9d5e0fa4688332ca73c95426e22954b81c54e7921261974954e841abc58a5c42d064d4b765a745ba16216973596251d2350c46cd4b742cf2a712e1ad4e84a6d0af3)
(k 8 13 0x11f32d1709f0ce8b20dfa22de6202fb5bd3c235e625d972b1328896e658972644ba2de69b0fd2de2e246fd4448fa56f3bc85ba36fb0cb3f49946c8c2dc9b45bcc2dc9b8d9fb179b8fd1fa9abcd1110a888837ec5d3b5914e4c853c049f14a837e96e09720c3ba9e028512e10a6b5393e454298cf6541bf429e02b79187d9472175541a74419f60f28b20d4e7588849c954e87d9eceb1111a0d74130c3ca9d52f39588da94b71438090143e3653d0f5b997230b71eceb1116e5066e539414bbcd37210a73bca60d6971dea720d0a13a4a9ec539068588822d2a0d697246a742c049f16725b5942845986674e833a5d2a42cacc5c4b8aca8a852568f2329a0dfa20ca77986b29c5792e214ff113cc4fb2e5611b91a64f31e69719679a7536b1)))
(br 128
(br 126
(k 7 12 0x2fc4d8a7afe5f150bf98c6c5fa628a89929e4226c954bc53afe6b1f13626c96a2a9ad3cd610afb14e16534cddf64dd361364d26a266ca65a79ae4226d15041bed2e22c4569a96a6b4f53a156220c9b2bc1ad4f133434d85899e3e8b03396e8b0ce83a784bcb19acdd214dbed2b2304b9acbf9a96e47c50d1f91aa69085b9aa6c5b8b725c8b9aafd3214b2129e215625fcd54e2fd870b)
(k 8 13 0x779364a89b1de9752c8c4a8bf52831926ff14e7d8a777c8d0b1b1622149791b2c90842921529ac26df6959193f484ef29cbf85adc25df68fa5625dde5f8c74d89b2fc4d9035f96c25c8b5fb0e1624f0b2862657e539f72124242d2a13242d3d433bc4590afb97c8d6e43d1f1094b85baa49735963231f62a5864cc85964c4a7a5625e6e6b2fc53c2c122bf61c844c94e29c994da5e22c994a8a75fc7de73523e3b88d95897778c74d97e28677c8c7d97e95858c8dde858d884a147d97e8b12a9312b4325e9e8fb4ac8d6e2c47f0d2a92429e963236587fa4e958698fc844dac4bf26a1526b95849aa4976588512f092653610a4ccd57f2f063234b726d16136af4ca55e715))
(br 119
(k 8 13 0x9f2dccb262276565897e9ec6c4a96223e933a89e9632b12a5887d9ea7d2e24c848937d94e7b0f61f72f4985961cac819869f4e8730fa7dc0c3ee5e9313ec348c445290baa8bf2449d27a5fa16361ec3c92ac70fb29cf67516d3c97e4a8990f23ed2a7baaa744893a2563aa9d0b3d8881f69d3dc448492f390f25f89b4aa456e4249ec441e5554f622972124243dbec1e53ec388a75972d09b2fd2230d235553e24c9f244aa8f995a16361239ea4c2aa9ecbd26912aa3da7c618c3978934acae22037a6d2a915b89d4ac2c4bf3f8f94452a24c4b96f0997a44a39524b8c388a469f65c542fd4e2c52e25c4a9dcbf2629aa224bc97d8e2a2562e9b4889b136329ac5562e26a88a74ca792c44b8fb4ea5488afd3efd)
(br 125
(k 8 14 0x22e21636546229b222444ca5f84dd544da5522b712e84a1e8b89729c9b2fca392f95a1e858d95b51d0f5b891c250f658bf4bc9509f5fa5e4845f9ec9f0af3896f2faa9d4a7a569089320c9712e9b256b08c325cb7aa9e65e2dc4ba6c4b96e06341a5d372f27d2a40c4b9172f27c42b0d7e9d05313e652fd2b2152e0954b9ed36b188cd44a97e2565894c58a6c4590a14cf6bf0991ed36958885313e4bafd96484489369512287afd6f1513e16396a434f28f31818b18a87b22c4da449aa0c4d52a12b2d0a73558d1c275214d4ca30c9b488532429a9214d60661d3c48535b1a6d07558b84eb0c08b4b937554ecbc4a885b092f14c9baaac42dd3a2aa97588954bd364bc61d1d7e9115548430eab2f2553a2c5364cd475fa7e22fd)
(k 7 9 0x10933a744f48e2baa44d4fd338fd11699c464e9f1092653a54867274a94f89389d9a89d7e99d16bf2124588b2b8ff13512b1145bce4e9b0266424ec0c4ec466a132f325e4abe41e6bf54937118a844642a79365fa2dfa97))))))
(br 122
(br 136
(br 74
(br 134
(k 7 12 0x19ccba3a0c2c62ebb1329f07308519d32838fa4e27c33aec5593e5512e4f8bf5d98c378bb2989f2ed329b99858d16475722e13343083b18b5a199e3e5cd43938990a8c9d7e7d99ccb9993c0ef5da644fad499a5c5ab1c31d1e3e515354ce2e0eb39266a1d1e4e7b0974d84b98c7f1f68b92e9b3d8b50f647bec994f8af22c9726a9e93fae8fba89fc4ba6d632b)
(k 8 14 0x12377a568f32c5da64b71963bd1e5b9a48a899c5c418995dc7eca2ecc73048b3a9ec174a54b96a6389b20d822dc9922aa516e559d5172f07523ccb305f64cc77937234ca7c87a5643cc74ac63cccde42cef2dc09177c8d6e7528e87a56b145848d1f2ebbd6b3d13349d96478f628e879bc2c61e8b26a5bbee422324dc7c464b7ae92fa888324e6afb8b9171f69f117478b58f91751c977d9ec938c64d9a4164658f67f26eba7509745a2e11e977dac65624448eba752a29ac5cb577a7413f4f91947938488994fc8dde232ef8b89710a478f62c4ce8b1264f82ea7ddeb509f2edde990f648826506b11067b5d826507631064bccd234fc5e3e2cf1f12f210b141b1c9094591a5e163639ac5df6fd))
(br 78
(k 7 11 0x1438fc842ee3e99afc618d242cea1d61a136972aaa392f27246b71272de8f0d1f64d9071758a2c8fa56106993ec4adf6c39a9270e641a64c3908cb25efb29c7d91e4d596c33c8938f28f24ecb05d0fe594ca0d6242d274cc43c1953220c8f2ecbe6ac35fa7c4b93e4985927d860bb298e649a64c39087b25e5325f0929c2c97623d3ec33c8164911d517230b25db0d6249d7eef)
(k 8 13 0x5fa645d1d4b127a0aac8562837e8bf11f42e7a69147a1a167528e95ac61a8b1322e96214f3d95853cf50d3a8a7264b12125d13258bf522ef08353877a173d14e95877a9cfb90c34ea11f49abc9b3ecc32e92b0e6911f6868a77ea0d62c71fa4ac9f8684fbbc77bf53204893e49c7d8e13e9177cf4ba10b0d5fad449d2b7798e0ea3bc61b1c478fe48d36779235ba2cd690d74da053a4c8b8fb1c8318ebb1233394f978bf479334bdf627699a735d27645c8460cd63e9f7e8bb0fb6399c790ea8b0f231c41a2d0ab111f3b8c14fafe1aa5)))
(br 88
(k 8 13 0x4acb44a82b92e33c8d168d090c8c7d9064ad1f35458834fa743be0643d4d8b8ef101779f64350143e8621a77a369a8b91adc21a594e819d228d1473396e9d4584cc9d3e2648b43c8cbec51df619c9d2bc85abc352acb1220cf0d10328f2146a4419e3e7786b50e425290b014584bc3503404435034c9f6bb11f80cd52a3eca511e659f69d4f814f1facc349b94e09d22e9e9f9389712e9918e4fa9e3f358588d2949d28e4b91ac71351ee3e4b5357da5418e6a1479aa9a8d458a3d852a9109723ea7cd4ba23c2ea0d3a23d4a9f25a9a9357794a4e823e7dcb4ba8312d2ea3c7b0ce1cc91478f7354aaee2efd)
(br 82
(k 8 11 0x3041dcef22c3391e9f7ec844049f11f33aedfa5b95927c86d95829509d13a8f9096e25a86a55824848d30c6091e23e429f13a3ec6b339514544fcd52abb7ec5c608479012eeb2fd2ceacb052a434ef0bb869279abf4b75fc2c958c78089722c405df4d2068b86d4d5df2d0933b9de5fa7532246ef1de7dc0c80b1c9d5b90945c9a9de6392b3bc77c2c61c5cdb4d26a9d0b7819358089f30cef8587da7e2f2d6088ba06831de53d1e45df64b539485150c12748322e9f358fa7c4869e2fece4dd4f478ef31e861325ac4bd3d17358fc05fb2f)
(k 8 14 0x40c90c5c77a0640e423be1a1de9f35b2c35adc4e897a753e6385da7cd631c974a8fb2ae53c7d0d0a78fc0447d161ad4e29d870b1221866713a8f4f8ada74955dc5dfa3bcfb28643df7211de639ac8b9f6955b90324a25d870f1419ec3597351de5a88a90aef7e8819df2305977add1a51c8194d77c8cb73688b3bc9f0b72d92e6d22efd1de8193e48a366a202ef12e478959069d3b8ab2349110980a5c479269d77891206af08f6188f3ece63ec8f2175541a753f352e84893aef0cb4ea7c50c48b2d2f469fa6b24e5b861a349d9a887a347d9069d9788d275fb17908ef16f0d21a10f458c34fcbd3b355f91f23c8b82fc838fa7cb723e172d044c7d3e42e02fd17f0d23e8b91f858379551a50c91d5e1a27c0de6b1de3f017eabc4066e85925112fd8baed2a99))))
(br 126
(br 124
(br 119
(k 7 11 0x22a8bb0cb709939986a727a930b18b8a1927212c63645c4d997334a8bf5ad544d95622e9b2acc6618aaa147d25e5d0b59b9ad27630cb2c432d2a5a976666188d2d45aa55269f04d51a4accc1cc774aad63e22a8d2d447e6649a562ebb)
(k 8 15 0x23ebb3cc27622a991f2ee0647de695186819034193e5d93779ad44a97e9ba0624ca9adc4bd1c9f13ebf8d84ecd7251fe9ba54b58c81f53e6b2c51514727cd72515e4b9628526e13e9299e8e2349f4ba5420cf39b92e5fad63ecb11f8a90a15f574dc9715e47d2f0b45c45d5f4705a93a4bccc3d8d257a0c41a4e3e65a7c03099c7b3baac3ba2e8307b99a5e3ebb11b9b94916a469333516b5912e379173d8fbcd2a15e65c5447e2a9d04bc7d7620d5e65a5412e63d3e3e8b9592b72729e5c4a79ec7e8e47de6855891b49d1f45449e8e51e3f25031d1d2742d0626e9ac6d1f23f2579a548da4e4444cd1c2652b358fad57f0d))
(br 136
(br 119
(k 8 12 0xbf34a9c4bac4950c34cad416ac335845b0d7e0b55589d2d5272f09d7d9ec9e88f4eb0cba2c230eab351566189731a144b9391173d918fb22e069558a4426497b0cba1172f30d7e5892f8a8a79f7030f25fb0e6a32c49c5c0939ad1d3a4bbec994a8919cc4b9477d94e931628b0fb3c97ec35284ec653d2321f67a6b13d4549d3ba5493afd6a9f121818fb09f4aad63e09590a4cc38b8b12fc974544ca2e275f69523e7d8bf464faa52864f6c658cce1dc954ead65ebb)
(br 125
(k 8 12 0x12a5a934528d2978953da244e94a588a513252cbc08931a5d0ab14589d2424ecbc555474bac52a25422e8e47d5551d2ab163a0c276062752a40c8ba32aaa55629112151d2f4a8a8a5c58a5f4781897aa423d6240e5e958b89563aec8aa6a25e909211fd2f9a994ba58897c0c4d65ec35f935464818539ee66bf5a82e97e19d126508b9f92324e3ea3a9c19cca5fc554a46481afc488f6891128ac84aaaa24b935224bfa3a752a9f)
(k 8 14 0x8b09722cf64f82fd172158a54b5093c0d4a12781afd6a224b10f3556068ba752b190a71866b1750a27d6a29e8b30c3b8834da646191f53eca1ad32a709e27c4fa254ea59088fbcc658bb20ca38ee4bbce3e7b04515e4b96b3d132892763e65a7c1ee9e12e7b1e641ad4998fc2d2a08b5384ba9de613d8f897a794e8b0998f93d28f4f53b1d06851064793631d4ea509712e6b0996392e4593a45d5e838f9171e6974d86f65a556213b2d4844f9e70b28e6193f79c6c3b8632ee859dca3a2e8622c55d3a5aa7c3baee6612e25c9d4f9f42753e274ee990f61a53eb5085294ee2d49d4fa9de71f0a3a74b5216954190330c6092a5a93551d3b334fc9d7f0d)))
(br 88
(br 119
(k 6 10 0x11f46408b9ec85198191961a448ca3ebb048a3c44a32678f8a5116952c227e7a2448b80cd60624459535454a745c050a13e12a8b3384aa2d6e9165c8c5d848e324d98e3e2450b17)
(br 134
(k 8 13 0x2065795911663a9d0a530a55399c4ab2c4e8b65789d65a7c4a881a551e0fb1f338a3a5596bb0cb8a8ac9a5035284b95f354552a0974191545d3c22e9a22eb2fb14f4598ea742c0408b4bcdd064d88515993c0d7e15981a9453e0620696a2d06855385f9373508b4bd3c20d0a52a9e3f0b0835289f12e834a89f12abb14a838f8832744d64641a555e045d669e8342c5c909378d89ba3c9b32c106c722d0aa79189d1168511653a942544da951653d663ef3)
(k 8 13 0x8b4d47fa469ac0c3cc9f31e2a528f345d2b1908f8cb47e2a1234bd3c79a46a74291f52a2c578f38fa56424644a94b210bf90a3f0b1166586d2954f230bf29e1617e9929c9383dd3d2e2254e5fa2e3f3581881a3c858a1a9e8591a9c29f3591c7d8f0122a2944ba1602455014a93e4d44066b4f12b198189ac7c4792a4853542c0480c544fd4a4ac658e11690a0c4f976a525a90a32950bb5366f1509d819472450a20cc3aacd62efb)))
(br 82
(k 8 13 0x26d3e5dcd40a73ba7e3ef31762ec9f8b8bb8592313e53c7de7590c34193e5d88fa7cbb858a74fd3712e4654f1f79c844552a18e9f2ee4222c95224830ce978d64aaecb2a2a20e3e23359818674bd212335949a7e2efb22a9792a1f69d22c97908486e2730f2c308f8ca1a485194363e1746b296c3a49a490a4e2e25a9a8499866790c5c9aa332f5dbbc54a6a40c27de71f42c8f93791a17594a86b23cb2a641174f31ecaa72869da7e9bbec4ee9ea1b0c4de7681a3ef329e264a78fc2e4222a9511f264fb32c843be9e3bdf74d2168187719c92a6c20d233b98e13242c2d2f4f8fcd65f0108faec8f83591f2747e070185897c6446d0b0d40c81a4214f0b869031dc53c2c55cee4b94e9f9ac7de6bf)
(br 76
(k 8 14 0x2d6068f20e9e4d8224778fc0c8fa7cd7351194d62e2ab1781bec8ba2a126b58c9314066aef03ba3e14e5d92e45d3e0657c066a3ecef4e840caf3b89b1ad1626d8f0105b9ad1663becaaa02a6bbd0b211153b841c7d1213e79c7c79cdc57a3eb3c2d3624681a7c8baedde2c69bd45151065d88aabd3f177d9371124d8af3bc7c0ef599b87726e3e47cca24caf1de8f8afa79de2b2309bb5a9f0b80a547f849e1b2d03bc2d062543ba7de71f29ea18852764249e1a0fa9f05b4ea5cab25e85a0c25e168b8fc0e6abf)
(k 8 13 0xd6f313f1b2064f8117633cec3152252a12f0327e7b1f23e9094727cbb9885395629c9b1ae476314eb8a7c8aa3ebb9ebbc486068a84fd8d3951c2252a90c962efb21679a2ea7936448acd8cf38a8919598fa8eb8a7c91aec28ae2f39ec345493e24c5493ecb40c8fcbcd622cfb30ca73c8fb3bc1decf1f05bc5557564ee4995f374a93753c5ba6efb30ca790891c3429e072125e29e431f7980f6978fa2c478ee25e778fad43cca7c0cf223e81d3cd6a730e1701))))))
(br 134
(br 74
(br 136
(br 149
(k 7 10 0x24e6312ea924e6391b8b87b3cd2e9b09f2fd129e91725c4bc9c5a9067d97e4f4b14bcd4c6451365484ba6c3aaa4f64f92758c843181be8f2528efb147aaaa2acc5cba55d2745c3f953473a82c83ee8e9328be43f8bf0f69731a7c4bac66a9d)
(k 8 13 0x9b5442ea742663e8906d2763245d274dac425e3e27e4e50cf34ce8ebf2c61329b0f354937638f8b70c7275f96316b03778891065dafd3d0e64292e631764f526ef2dc8a1a45d9e6f91064dac423d0618d7e77a7d3a14f4ca6c3b89b4c8771ac835ac7c4c89f5abbe175727a3ccee4d90649d9640c32e3e8da2f637791b4cc318eb275f87d9de8912e41c643cccb8fcf44967e51e668d8638fa4ebf2285bb2cef23e93a6c49e067994749e66bf3ee4224eb517f338593c8591926d3a3bd1f127a7c2c9394f96a76b246d0b236859374f32c85a36ef0671dc549de973e8f34590b5ac7e7a32c549124dc7c4cbbc2a63e7793626d074f3ee4224f0b0bb1d4b190a174313e5d921a3ccca391b4bbcd7e7b))
(br 124
(k 7 14 0x2fcde9a8770773dafe8e5b81dd073526a106678c8ee932dc99cf4509353b96ebfabb0447d2b5a84bc7e66465f6cb0cba38af10a979a96e28e735f85d13595a16b31b24e49d2647d279a94332e8e5b91751d359592754cb723e65cd41dd822a5965bd1d7f250ce5b88ccdd2b1378ca565fcd56a46c4d6ae4d62b1f26aa3a6f2ba784ae6e26a9d256c14192f6712e60cf6664552b26a5bafe4af3)
(k 8 13 0x42c9924685adc26d0b4cbcc87936116b726477a1636264fb28e3ec995dd959625c4e516b785848c57a6d2bacc6e2e16e8b2464d96e990b745d65e6b116e1dd82494b70ba92b2cb1a0295b051a136bb2025d8cb95d4c24a65d9ec62ee6e8d24a8d9969f4c91b21e95b2d6209f1128dabb044f9512bc4aea29346c9411a4fa6c46cae37592c62e4e42fd32c10af4fc6e162fc304ee9f14f3bc2c60a9e4592b9296a2d45ab067a8d10b418cb15e77469370de41c2eb226cb75fa65e735)))
(br 82
(k 8 13 0x25ca7429331b24a9ca9ab294fa09014dadc20d0a2ecc74c9015bc2c9ba3e44a324d93f40d1f9592ba6bcc29cea4e822d8e752746393aa7a785d95641c7cfb176ef07963a9d122ec8fbcc9f4d8639fc9b18e4baa52795c444f84b94e8b4289729c831164f89f4ad8e8f888c7085a6a724e6228b5b8a712e9f12b26d2e26d4e5ba2c4ae6e53b1de6b113e1dd324289f20d825b8618ea5951f42d065d9dc5daa455d2747a7e22216972dc1f52ea90399f4834ba7c23c83348a9097274ba47983354f8a96181e49d8ca37371873f859dde6bf)
(br 90
(k 7 12 0x32c286a6d059660c8ca38a727e6af3216618a91f53e2a495a46a70f647a7c53c2ceb1103b9e75923e49e063bcd61627d251428f9de9913e41b04a38a39ed421326f183358fbcc5092e3bd32cb7c83da241dd129911625c9d319de7986341842cf73d0fa9d4f9a44f89ac0c31c7cef42cee2a49fa390b152859ecf35385493e7b939d622bf)
(br 88
(k 7 11 0xbf23c1df57b2b2c2349b91a8ef308b79adc798b7a384da0eae104f6958b71071749c8b96e8b0f6efaac442fd325b96343d2b6588b17695a3c9393249d968303fcae8632e662fe0645c23d1d067588cd451de613749d471ac8d9643c45bcd6e2568f2fcf32dc1fe465bb2d331508332e7a11e41a5e565f9de4acbf1decb09acacbf319df113cc08234a2b3d79add1685)
(k 8 14 0x32cc142d3505b9dd0a8a909206a79abccf905d428819e691906a73ac4485885455257991542cf34c895877d1ca1a1677cf52b1dc79a6d4e751f6618fb30d0a25c1ed2e61d0c9593f279297623211765654713e3bcd4b77989aa644fb04b7060c7e6a8abcc9391f2e927304f3a391f9a96f257c820d3e45a64690ee4583b9065d1a53e450a219c9f1dd321dc93a7cba27cf334c9421699418691dde68506342cbb4ad352175523e8da4f65a18775050b27c8593f3517618e8f65998ab96e53d552b3bc264cb4fc9e0651cb710677136a7799d622bf)))))
(br 90
(k 8 14 0xef07cb2ddf4d2221decb7c9f4265de3bcf965a34779e63bd96085a9c9f3abbe233d1e66583b95e65a353246cf3119515515851acb7c8a93ec9ebbe22951e608b61bbd323ed2b21661bbe223cc77c443ea9acb265f2bf10379881b2e6a09730c9f2eaa622444a53e42a488a7cea465323ed4a6d0a940e46404a949847aa54a4dc81bec81b2e6a4d48ca4df28d1197d95740d1f12b15e994f952fb10143d52cb9a8546568ca7c54b2c23c9754cf44b91e3b92b4653e9d8888c9d427e329d7c9765e10f256fb12657c066e8d093b2c1ed965d4ec4465a2a469194ebe52a40ca507d276060971dd3b034ccd413d534ba4ecd53e2333d26a30c9f8ca4e9d818459d449d1e4252e5d54c440ba3ab2d529387d4dc20dfe3e8bb4d2565d9e69d8cbe57f25)
(k 8 14 0x79ac4859e68b9354fa65110c34c96e14e4cc7de6f908cbfc9aa7d320ff8fc8484cad6224f2109990c7c49c9712e8b1273ac952b2b88b2c27e22909f24445bc5c13687a567f8890f5bbe4889969f5885493f111163f92b4796ef95f8f91354acbfa384dbe52b4d52e2a53526e2e45d4743d6f114abec5b996196ff0cb61cd53210b1b14248adc9593e51cbb7fb2d622fc5897f1b2ddf22fd552473d17e187473f93d55449986792fe5e48c734aa449aa5e588fb4a97e48cc39ea7c8ba3e30d4397aec499865f92330d6297849bed2b2b88bbc5493e07d4b93a9f0eea97992515263a149918eb726a25f3548423d532ba6bce0245c8ba3c8bc6c8b90191adc2dc9d9092a4f887add5263c45f642c2565b0108580c6ca492d80adc4f8bf5d89348cc395c45dea5)))))))
(br 94
(br 122
(br 101
(br 145
(br 132
(k 5 7 0x12f27cb113e58db49c9864f9011329f978874dca758cd4808594c922b7)
(br 60
(k 7 12 0x9910d469de25e9e1313bd0e7122a9aa4e455de7da090f61a8c35a1a49cef3e90d095a3a72fd2929cc9c8aa1aefb08b3bf459e2aef1153ec9cb21870543461c3e6a9f0ce434fb438a19de93ca49a9de938ef4fd24fab113e8690d8790f9a8988fb399393927dfaa7)
(k 8 12 0xb109f244955899c2c61a8aa0a3ec77b0e229d04ccfe4dac61a13e58d1c99c9e22c116a519330ceb522d2228c9f60ce42748b828a3808a728d8627445a8c458fa7da7d2228c9d2233b136539256329022e0b29202fd4b92924e7ea2d46434fd2930f4e89890fa19297ea2c1ad2eb53ed221374314394c9c4ebbca1a6e8694394bf5621fa8729c9f0fa9b10343e62436929d609a48e8ef959273be622dcef1df2b17694d0e220ef431214d6cb31878949794a5221dd3b431434ebbe2a25c5d96b3f16e5196243d350e3279892727f4335a2c98b06025e4458c12753f6b0b15a8b14ecfc4d50e5baee1a99)))
(k 8 12 0x1f6b7097a1d1c2c687271634882edfa5bcddf7154247792f90850d17291163c8b560ce64e0a331d250916a18c93dad47392c484a4ec10fa8489761849ed6619c54e7987c145aa667d89d608950b59f9162de06919c84a93a4b07da55fb471272d602819f69194886c9c40dde0ee4bd0e1f5920621c97a185f21abf29e4e10e58cfc5897e9d77d1c304819556249c29d272fc0c51a5ea1c3d3a1170349e03352868689350e1e7d88713a3f916bf0fe45a5606b74cc742c8a33e8a3a18790f315545094b89350c4f93ac3a39470792c68efd09f388915bcbdf61e5091f5490799e96efb0a330ece146619f54f2b09d2668e4b8995bd0e1e2440fb3353d232913e28cfa590594f8b1458a32c4fa24ca3539e42c54b418304b32b1070d5190d9984b9cca312145a569f9de83a1a664f11))
(br 95
(br 91
(k 7 10 0x1170f24e50e1e63143879cc29d1703216939098088b4261ea31094e843cfc94d4d6a24e978cf394a497c2546a1085c750f4583ee3a71255018190f13a849fc87a028b51a6426d1622e1e848256628b25f095189492f7d9294aa2e0691)
(br 81
(k 8 11 0x2525389cc766f0b09f3bd2e204a54851d81cbc26a798e90b4d65e10bb3cbd4388c3c2030b81880a666a4d41e6069b93553c2e720f284a5c4d8ada2e16a7888539e4b3916997ec7c4d516202815a90f13545c05322528b1e44d6aa80a3a997e842e9ea8cd43c850a6240c2c248d305458348928b116431e6a36b9c84899c9d0a110ea245ce52913e3be82458ef539e42b69f3c9452555b4593a23a9c9e49d77a662327)
(k 8 13 0x8794c4066a77a0c77b0c22c979aa4e475df030c320d6a45481ca4ba52858a2c9d9ac2c879290fb095888b4ccc34254214e419deb12669f284f212a81284715a89b2849f136779cc5aa0d2224e436168b26c9f9360e2670e29145d0c13b3342e1a16a4e8ab2726d0b8f89722c42cef1c67eb50e2859de9da1a0c14f3f12f2f8589d77b0d33110b50d27da2c9d9489f1062cac441986a50a73ed3e8e90640d0b61a74f22d4fb1070b117392623793f42d1f40d6a1cd037d84f99d1729488831e429506910679793f3d85f41ad41650e3f840cb25f41a7497a064bd3785880c0c436d68393933097996024a8e3031473392e838fa2d32fd)))
(br 83
(br 96
(k 8 11 0x808fd2c62e828b710643bf63a2dc869631721b23a490321e80c8c4396b51c2c5288b20d43059c9a488a2e1a49f2c4a39187d28451c7d1777834c8d6e1019bc8c9194b1f85c2480906286b219c399849a9314e6468ec052a43d1d23b0113187a0265216a10ca43c9a8351891a226512a444ca7b10139923339f487a0d629908ea22254a127a7182ce64e45c20d239cc1420e3e9383da0c50b0e5630cb127e471177858a3e8311f88c3d1d09a9ccb0a6a8326aa3938ef91a3f3985911222aaa0c8b9274ce2291a7c4dc8ba6efb1378ba671facc75fa79)
(br 126
(k 7 12 0xa39190b29651c7e530122291a1610b48cce9528e3f392668ba463ec2048d338d31f94ac42460e2551963f0118681a4667578834e88fc750120d46990a8916833893330d0312a9314588902831269f3d90b10b98c0c5cd4b8ba166b20625e670d0a592747998a5cd62efb20614b81a7481a5ce641890a96c723a9cabd271f15e59d4b4ec8cce444939678fce48fc754679)
(k 8 12 0x11fb5c8c579170b216117018fca49187d47e53092528590bba95e4a61299246949234a64e2132948dde2132385a8448e3e4748fc8e1e0e31f9a90d40c38c164e49c8ec7d237792715f52ddf1f4d440e3e77c8e167912a508952c4a19483e8eab12861242cef11f859df450e6953c8551864d8a7b0e16af1de1de5343a753215b45c9c2523cc2c9b45c7c9aa1f172b61e52a2564e2c4994dcac8fa4e49e3a425630fa418ea7949c59cf3239c82548e299e4b88794a90e56ef51c4410987a1c94a47110674a836a4d43395a88490194a8433a65112469493219d0950ce546b7)))
(br 77
(br 76
(k 8 11 0x48cd62ecbc9784d4bd112bac450cfb90adc2c4fd8b943438950a1c8e7e875baec4a90156c4ad9e5e48e6e246fd4be2e203231232f286404bb91a556eaf23e9b9de4190b4744f93120e168e9852a2dca1095398ef91a7c284c28397842c9f43c8d1d26a26a21e572347e132f8085dccc8ea027322e1bc6543c8c8890e25e8b8ba0d62c108b858832444350680b064e10b9b9064e5de263234e602c112942e6e4addf0943845c3c879154064685cdca5a46ef5b84be1260cac07ea8b1f2bd5582830509fc8360aec426b62128397a462ea3)
(br 96
(k 7 10 0x282999f71d0a18e90528e631721e4ce164cc97bee220f64ad02a326a88a5440891bbe22b18b880a1b23091c3cbb518b186c5cd349137919018f87da0877a6f0b444247373bd430599ce427cbb20d013292f28c5889a28cb30f10e45d4645d62834085912f55d062cc3c43aed3a2ec5190e8340443a2e5da02b13e90b45c34c8c9b9de3bd0680cbc9ec454309)
(k 8 13 0x77c5cfb13f4887dcbcb1579644bd224ad1f23f17588ef2571750c2427491998589231f8b8b1245f64cc8b10da4a531725e348912ee52fb38bf42cf39879398f8fd20a8ea17399b888848ce55e6f21e8f9494e64e4a5233f448ce66e8ba089bbf4459fa0978feb188a74af2cd240f691caca2c7e23298b88305d9bc3c8f85d9b92f0111f41a02b12029188343c4bc04baa122e48d2e911de21691a5e3e142a9c2c809224a50b50c8e6f390a18b8974ac95c5dde1392452eef28b178fc4612a304ed0e4e43434d0cef9190f06b9bc04948699190b2bb2343e8691458694a45d92948bbe2e22248d2448a5e2462f297d89bc3c3be5f010175df2f989f6911174bdde4a4414a39cc8c87851d4e032f9ba8612b7)))
(br 80
(br 91
(k 6 9 0x16542d0191ce416b2f499232972f305469913294c5c40e5224c9ca02a31ae5f090c684881ad4919489bc2440d2f5a9232949976fb)
(br 96
(k 7 11 0x21f4324e28e171f0519a5110d32f8b88eaecc331e8629e9992f63ce44bcaa999392713e8745c8b90e21e4652cde168323afb2121464152f565071725e61880a6547239890b24e20a876181a4c380cdd2751c8e7249d2f48c3da56bb12721e72a328a9c83ca0c879588397b0e22ef)
(k 8 15 0x24e85a0c21283858bb2748b1e4e31f3ec07f95a4e1225697a7586ef0fe12e839389785833a4c58a5c20e3e51e564ba2ebb7792742c4390642480a126749bbc286833f82aa0e160f2848aa9305d278a523a9ca5288a2a7914a88c248a404aac54baca5092aa0dde9797a643392e4750d4050942e7249d0b88846a1623481c2d0e40d2f1f257272133721240ab249e231741880a3a8aa648b9864c8c345d26265172eca41742ed66564a54d80c24948999388b9175dca68a0ce43b0c9913248861d4657292570997c4447d2323e8590b4be235712f5a899072b5bac9cce2174f10ec33c88f96d5d66f2917795a3f1184ce5dea3)))
(k 7 13 0x790f31707b4b9764f8970671ecf247e529f252bb8b9395abf40924899e72223393c96a091889fb29222798ba8c9ca528badc48d1112b9aa6317ac8794cc9f123444b751ad672c1106091cc4a3c7ccf2f4988e99d6e12980a3b4325280d2c4c62aa5d8c5aaeb3913e8ea72795188f9298bbf4a5858c7d0b15d1741c44b75d841a7c20e2ebb40445d46097234f96f311234f9465bce58299))))))
(br 128
(br 95
(br 121
(k 8 12 0x436363f63eb523e91085a054e618fd14240b0d2e2849aab225caa815a8858977e96eb530d225910b3f47ea5d4e1fa971fa91619a412f4da8c86a5d021352211540a5c9122a7f50c241c44d9a94a5b884cd4fd12b4da1651dfaa72164acfe672369badd463f44bc41c7dfa8599c8eadd6a23aa525f35055aa89a529427f07f35adc4d63e8d91b2689ac7c2a94b2f32bf52e9923e26b1f4be2a26c7b26ec329e4247d1d25697c56a22667e26c8ea2a86a645b92b4bad44dc52cad2ec308598a9e3613595c341950b1d25697c5612a9)
(br 81
(k 8 13 0x832a48f95393a5699186254d21a4618d252ce461a0b29408859fa38b0d222168fa1b3923b2f059254711964e8fbf5326712225281538a16191f3fc9793e65c742967259d1f4ddfa244a597c2d332d1323484c8d2fd948fd25e254719c9290ca997ec9cce2a493a727e9a54e1d4b52144ca54a6a5e6510b349ac42cd30d5ba2cac90b4bcc39890d255053494a9483892a5ba2c3f6aac34886930d424a50510242ad40ae37d54a1488594bb0c2826942a9c349314356e8b548349949529494bf5150b7a99de2de6250c7452a3b0d4cc6c30e2a9484cad432a94a396e4ad2f2574716f3777a163a535374be6a2931f2951d4d61709)
(br 126
(k 7 11 0x850b234a542945525e3e8582d64e5ba2e0625e8d9944bcaa8d96446c8b9387b20c98a2e5eb561a647d91f9485a9171f16b0b4189f9cc2d6168309aa7cb52564e5ba2e064744d4a58ecbc38c6c4d4ce4d4a597c2d869116e398872de062d4a72dd2925ec38d8750de10b294be8e42d2747c2ecbe6a7126a4c51f9492f187470e6b78e99516a9)
(k 8 14 0x4743da173554c12e8b9ac0c2aab52963a3be2a05ac76aa59043c756a4b916651164d9ab0c5a96214aef4887fc75055485a94b1d45485c35871b0a15a88b5485aa449782cc753143636a9398972442564e3ee5e8b81adc9487f106ef4d4b74c94225c30d164a53943a8430e6a20c1950e41bbc22d0e15506712de3a995a858a0c93b0c4fe1216e712065bcfc4d4cc749a8b75aca52227e1154744d1965f27458a722d31434fb8d85ba2cc75309714e8b25e22e7eb78ec0c1fd32489470cb354b89aa5c328e32745b0d52cb))))
(br 101
(br 130
(k 8 11 0x5a986a117624693dacbb509f44d9311f5465396215495ad45a89761a9e495084915353a149395721ca7959dea160ca451894a5d6a2372953939589310b538ca41875995ce54256485609641f4c34f81964e8b12b439f4c3518851c4c1538c329cbb29e61a5c25e864a64e49e728b2569395d94843b0ca79cb05426922a1c6461f64e16a61cbc710c3499364bd8caa2872312bb6a630f0e21f47179c9c53c772dce225d4243d273ecbd161f43e97451cb7a0955a7a1453893239c6361dd2730c3691649d0f42a9d82a9)
(br 90
(k 7 10 0x424508e32924e46e5210b1b58646a9049aa4ee1c43ba64a15b877c249196e4267b1d212264a90fb09b1cd52f2f12745854a2c3ea354eb112f8a9fa49d2f58441cae3a19c971fa46a9c7db193508d3394f2311a619fb29053a2d524cc74e2a30fd0b7508a728ce31d94850adc2863aef8491f11684c54acc3414ce246d435845b88ba1ac3031097796f2f32c753287)
(br 138
(k 7 13 0x122b10c30a338a2d224ac978c329e574d5091f1172724e779361c52210e1d99c4dc6c93a2d432309b4889b22d42ffa49a47796e3bd6226c97adcef50c24285de3889591aa312e53cd44bbbcb7298a72dcee084caeae53a4ea312f5baed369924e7fa462dca725c1bce225c79c9d428b90927246a7212975183ea9d621f426c779196e5b16ea1212aaa5e5ea9)
(br 154
(k 8 12 0x28c91304136c13e922b10a72c4aa09a8b30d2228cb13ece45394622c81becc3489821f4a758ca453897a8d0210e9f28d2227a1f6564da1ca758c244250e518873bc9b3e8a71632b16247c7d2ed0e9b2a853cab214bc9792e5baec29d62123acc7d0943b043bc7161a8cca99246938c33ed1f2470923e247672dc6525e126b9781d54e6f25c534fa22e3a849954649ca681ce066512b6087522e067d2da9d6216e5392e0a6a79f9541c4aa47cfb32a2e42a9)
(k 8 12 0x24709146162154699edd55279c342a646fd0fd459f614648bbcb726c5bcf61228cb11833d54c747fa3a28e5bc755208b30652a1129968ef2dc7796e971de4da8e3a9925225c8b2c445a8c1172751a4297a4c35ade3aa932d542dcee4d94e21a9b438a74254612154bf45055256532504d279c34818b727aa97dc7427aa7548ff77c24ca146590fa992470924e3eca37784bc7d361956f290a728cd22a49fa653e1f4a7588a7425e70d2529f8a928e5bca53fa08ef2dca5a42a97d87fa3e9b2dca0a7aef84c76ea21ca313e5386b5488b519c48689b2a63a7d0d24345bc75320b128e8e1ad6f1d54996aa85)))))
(br 83
(br 96
(k 8 14 0x46c9fc8c215524fe131d26a4d67f0b0ca5a86942d0b290a5858779949b949234a5fa1ec85d0e6a15294d0e3a032b0e4627c7b8fcd4428e22d5431dac89f152c3029a14b5918a94266b0b13f84c742876b4250a2d4fa50ca67a8711d5088f8997fa53551164ac3d90ec34ccd4ca2571d26a8e93d949f56aa313221cea554b508295937353e8a6c8d2d13729152136549f69247eb247d0f9492321b5784cd4cab111f3f6b23e92b1fb373ed438e87edc53547447e6a8ed64b248d0b2470d06594bf44de3e87a468591f4acdf3504acc29b37c75329512a428952166210e419c455d4f85aa622e8685286525656b10645a94458ef42d06a13489aa7a988d2850de46d43949c42a8d236a84459955305)
(br 126
(k 7 11 0x264a91322658e53c3a9bd5229e990a7d964679a06a932c84234b54592346dde53e06034c8dde81d3c48dde9b2c8690694752354a2c2a46991bbc53d3254c0ccaa30ea46823647671d4a61d536b103d87b19d6329aca3a07bacca494c2c25cf6b12c95942d2347451a962bc8b28c97baca4d223a731bc4dabc378ca1371d1ea8d3295)
(br 121
(k 7 11 0x991c47d16a82a844c8b14151a22d434f132388693e90550cdc20e165b93628cb12567221693b1c524ca4da8cd226c5892ac7136a34c92145490cd44dd170554dac5890b26c4b87145a84d20ab272424ac2cb715e9b4c890a6b1f11d20a90cd4ca4dc9c41432c851624282a2e373754d5410d9ca54428e3053486b25532a5)
(k 8 14 0x12b0b4d44b52b4a8d30511f7fa17552065aa0a26b2b4f49b4b4691367d4aca443a421a48b828aca3a949252a14c73588399267522c3992642d2948ca687484918cab12aaa18a19cc9387c155210a8aac449a5532424990e277a845493624e54a2e9e7f93708b9bc36162a60a27a86c8ddf6b0a9bfd36858a7a6f0554834bfddf5511643d0a5a92a21e50cae0b2951c6c43a0a263391652a272935093727f2346c45d0c4992329923349ac48e7e53e3622e8721032a2e8705548234459a6474f2b24e48510a992a66242c2161a8ac8cd36b1320cb1b54d545a840cb33d26d0a53c37a6d2a43d0346c42d2390a3696a074332ca546b7))))
(br 80
(k 8 15 0x2ec970935a98e5d92d4252e2f23a9699449986456127712d52a2a82a6c11584ad72f49c6c22ac32d49933a5a9c8992d6362d61223a674b5092522d5098ea5b1b3288ac6c9922b094da8c4756a84897ad4ee1464565f094dadc8d9099489b858a330c9b91923868247394a5064ad0ec382b044392e25c528ef5ac765e24c8dcb42429b348bb46c8d2926e9091b4a9152548dad67b1d1769e936425035a89b2ec9196cbd6e2d426cb75284dade3b2f2528694331c4c9dcb78ea5582fb)
(k 8 14 0x28cb7304305473904b8ce5ba168130529519646914646d6e608b73048e982a324ad425d1d7e96e6084f962fd3044b96f1b94bec14c4b6472f46ce64198e2163f477919cc836081565e4bd1b8ead52623ab55b84999460895a771d42cce4bd8e835d8c1179918ca4551d9599c918deb751a6410ea97d8872c61226a52ac6418c7498a931e472f4c8948a09f6724ccb448cde1bc994390b4bd290de9194b414bc6c97aae47c8ac6c9a94b2f4bc25461531b05951953230639563e8d8549473731e46991378e8b1918296a71d48e5efb7e8a512d52c2cff10b4c83ec2d2f4ae13354143f50d4c9f621a999398f23608435471b183230b28693d8590d8d86b1665f0914685a3628e464c46516c98c8e5e9923a244938d897244c19191d1832397bed6e9b)))))
(br 134
(br 95
(br 121
(k 8 13 0xa742465a648d85894a7f95d1c3f459e929b9987b26c1a4a53cbf54e20ccb106fd4cc7c6194e2961220495215095889ccccc3425423f4b7106a5256554c8fd07f32ac4a110b41a94b73ccdc0c3424ff2ba384d9f499136a78f861cb45b8fea111b30a645293d42c244acfe29dfa5b9e66ea321220c950aa52a9c8dcde160954dcf641a65fa2056eb50a7429fa0735ba9cf21fc83255f226cb712ba3a6e7f0c63c9365ba16122047f28ccb262528aa206554c5fa257474dcfe834ca7490a368f826a8c4c8fa9b0fd348791f68a97186848c3265092c942264853e9fe6e2647d2129b2dc4752187a562d47d8fa5d961cc3c9ec3c942811621cd3a1ac7b1cd0316e692ca148f91f4ae8a819f54ea9)
(br 136
(k 8 13 0xa30b528e16952c49998610ecb0c67b5a946a107b588c35090b30ca15193a5907dd0d2a1f43d906955a93a0f6b530c4e8eaa350be40f71d18c4a9cc53a0e8616e7312a6313e5894a83998b732cef818852dccb0a553a0d3a0fe49dde49e167d2568e8fa85a9d46792663be0649d861947d2a2552950612761bbc3d91695127779512aa0d6a4ed2b28a5298546116519871d216830ef41c0c4185f428fe30c9a92b47d27aaa0caa594ea641f4f651a661f4c328b3340d3e14e65c0e5622c9987981a7c539967d07b3287d5a9333aa84658f65551b4fc79274ca40d333ecea29cef429663aa9)
(br 91
(k 6 9 0x1f249e16254a13ace45095249df30f0ea1035394659428651f621c7b5a9a475508a914e7322c54d4e84a8cf242cfb4cc2750e3f9170304d3ca8d331d)
(k 8 13 0x1870b26c2c93ea907330d520c3878b2a9828a50a6c385a9c4f8a92963aef0e6588f29509a94aa3c74a642ca91fc8586554a9d869904ad1d270c395cdcfe42ca123a994d81fe562bcdc87a3a95a9d5224e9bbe49a9274dd4b1d778692a2592d65acd261a8425535294f31d0b51d54223e9ecdd2af90165034f9383ca04a59bc2e72a30ca4192a0b24aa7d399a94a2624a937a3c6c9c8991948310651a568f2709929ca3132832568f1f7cbf42a90a5a8755485aa849d09d4fcca99132952583e84f8c69d2caa458855268654ea666a272a113a7789d3fa6424822e7e654c86314f3f42aa68e127b5a84284b19c9645090f4d9de1036b0855ad664e6921e22c9d9389d958858daa60a2a4a116a951f6b59748da561faa32a63e6f099519de7e895a3e9707d4c4ea8b54d1df2cb))))
(br 101
(br 77
(k 8 12 0xb14142c646829a44a96249e0b3912a304ef82962f909b9f5621e65dcdd2782aa4828591a5461f2a3415821a48fa46183055666e59589051053e93d2c521414df370ea9754d0428e5648e1e13a9579840965620d30f3cc2cce482be5821e6939235ae1f0506f16cfab10eaa354a9c2ee4227cbb4a88fe0d5321f6b177230bb91c55461525d945609949558a6446d1f8e8a1918b5cdc3aa6b1d23e9bc8d461767d09d509d48da3a7991b919956309)
(br 158
(k 8 14 0x1114743bd515dccc8da2279a3ab5050ad6b2274b55b8a314653a142154e9d11b388b1a6883b0ad4939de879273bd3f49918c310ab523749266b5ce60a27c9724646a9cb7799a44d5622dd4279c241f65baed4250c49a3428e3eef60be428c9d3887ca8c77a7cfa4d5272dcef20a88ce47796ef999858aec51dde9f08dbbd3f1116ef97d83ea34b72227526a9f0714696ef3538ef2dc9a96ef3849e4539464b8c349851a15f225c3ba9e460fa9724c51926858e82a8b13e8d34d0a730c9351e56f914228ce31d11f4fe3a4fd45a3c44ea3ecc31118198643d454987921646a7042c9d860d72330c3ca4d4e7118615448ebe6553891a9cc393a8425e22187474d51110b23a68e27d4f8fb48c24df65a9c45ba844f9f576a9)
(br 149
(k 8 13 0xf92644a8f95194758d444989528cb188a0b27146a910e3e5463c899222792a857cf3231623cbcd1a23aa30fab141552a70ca1354e96b594381e4a94bc7c3f8a953888d44fa48551514e34715248ea29acdd4626a591527d12354a9d622a5370f27c9534782d040fe938ea227c9159088729c7f13753aa5622bef92a49c89354cdc20d832782ccc0594c943594389d0e2a9828a7132549f3470f9a891b54a6b370fa3886750c9d461f24c9527d06793a840de8554a9d62c30a32c66a12f5722b3707d53ac55309)
(br 59
(k 6 10 0x4fc6c4f81bc749f1a53a5dc8c8789aaa2999188da46b5246fbaca542dc992a646264a913254c8e8f2113e54a6e1a479137a893aa99189d1e61c68691a9c91ad61f05)
(br 50
(k 8 12 0x77ac63a51e433307d3e505a39332675713e31d1e3b1b1760d2b729c9779a3a475de1f42c6b2690b79f8b75da6458aa4349334f84cdde8729d625168279a3c8c2c43c9f284a8cce3e499c748e93e1326b5dc8d0e47437bcd235384e846c8d0f670a143d65214bc7c82a462650548d0625d0548c1553291a0a83a3829d62a908b2745b25c83aaa663b272060952c66b0f2b284cdc51d1158a0b338e8ef43c28dde9f8aca4e6f1d8d843d9c4b96f0f133b39674fe3aef1352c5095d9e73723a30d41518a4a1d6282821d32bb3f427cb17d9e6b347919591625a98616a61ac559a3c44b39622a3674c8930874cb0eb31d08e93ea961c164f73)
(k 7 11 0x1352dca98ec0c22ccf1b0b20693ca9cb3a5c3e8694aa2de60f2fd41c8c2c60690a36254b10955bbce473f051d1e4628ce2246b5247334abbc27450a4c2d68e91a8cce10691a8d0e0fd4d52af3538508faa30f2954852f1f))))))
(br 119
(br 77
(k 7 11 0x2ed2a58a64859ed232461175da652a58bf4264858e93d4fc6c7c96b9c87326a52ccc414b18b90593a0d234f80fe37ccd6255e0b175db0420a9d8e9335dadc264693e62e8587ca1654c37d8e2e759c89d22f1b13529637098e91f097b1896a726fa9c5d76a3)
(br 74
(k 7 13 0x2dcfd07da2f1d5b87b88851d3c830e25194e7da7dfa79146304a34f846d26b5236a38e8419fb1747496c45769904f907173ee5a4463a3b91d23b2723731045d06c12decf33b089f12e83266bba788fc44c19ebe451a663047ca168ea8d4e475115a81473d8f8de4ba9c8fa36b50b79eccc8dd3c5396242cb1aa7610d28e8eb7351c5ca647d4f20b330e6498c141c5cef39)
(k 8 13 0x13927c60a0c348fab107d9191746e7242d2341a8c10e34a0c428f31d5188d588790f2c18282163a45d1f49d2341a8c476470538d8416a712de462dc91b060a77042cf988a0c444b748cf31d5188b94793a47113060a28c8e90e3ec44b0aaa4fb05626523a476462068d9f491d144e4f93cc74a2854d161681a367b888918e27528a1e5060f93e9e63b11088a0a812c90b3882ca14753cce5460d3234e41c526246a3274f31d5b84ea0c4288720d2338893d1d1121c3ca0d2332a7d833d0c31ee224756e2656223a5dadc4b5f29cb060a20c8891f4b5764c48da13378e99546a1)))
(k 8 15 0x2c43c9f2711623b81e68e87c767a95aa458a6c20d1a1631d5484aa34a93ba564da649592b1624f52b47a188ba3699a469099446e8e3dcf40ea71194593dcad5222f45132954dc449e86523a6b09f32ac552246652947ca544aac536c128e91a2e45d233b91727d36fd1239e9362546526c0e2871ad520c12aa4cf33d8e93d26c46e7a9387adc1629926c9096aa98883e4792a96a4acf582444f926e4aa4229cb52548dcde7b1d0ee9086340cf99e877484a6a367ccf5264dc3c24cf2908f924c774aaed6ea1))))
(br 119
(br 80
(br 130
(k 8 13 0x30e4f43103538938b8912758684cac33aa222f75213652e895c5d23a48931868b976aa3e509b088b8a8a171784a6c84afe7229e9ccac9183cac44890ec34265619c915144e90f0997d2622a31430b5388792d673318e92f4e4ada5f4925e9c8a324e2f55488772669b5dadc4ce2a424b14a49d06a444fb159592b27e462129b23abf06f16a0ee2a4e99eae93cae622229723a9cccc9b90e548834eb0eaacb24e30e560b29a507398b84ac37a6d466196b51d5941c5cac89b9cc8c84ca662c1)
(br 138
(k 8 11 0xff4b95a1c95ac4bf05abe6560bb3eca43ea12424ff2b88a8c4d97e28c51afd224a5335dadc7f9f24ae222132b1a89f25c51df21fe232b24649e229b1fe4ae22bf3eb2c85a568e84a4bb09979173fd0b4742ee132f5b9291365fbfd961fecb46c85cbd3331069266a1c756e14661afd963fc9909b2fc9951ade162d49928697adc28d7e0fe4ccb57595b2c2d4c64989bcad471b7c92d49c186772fe872f14e0ce4ba0cc3a789330c3e922a38bcae2355)
(k 8 12 0x425fe273093e62e85a8cbf1f34522e8584ec6df2950a38ba12858b732c43b04ca10b41b054b4920609cd94d261a8c5b84aa0d821d49b2ca6551be62e28c28e2e53932b78592f42d2b0559c93ea71514c9f294d3c1ed060eaf951c5c2654a3e49f32b0e235523616b033fc7fc6d4628d4309b2fe66ff1470b17f035b89b2fcb530c5a92e5ba640cea3959365f8a361bfd9623ecb13ea712e5b91b5189328d5224c7707730a0d32b50871ed7e28cb12fd2f95b0e224bc9525eb50ff4a936cb103978954bcee4bd36b71394d92a46cff42d033296aa316a30c5aa8dfe146b781afe631d)))
(br 74
(br 152
(k 8 12 0x117b2bfd0b3f45bc7445d020a641937176084dc8d175bc1465837a451d5b89b2fdfb29040c5d1b2168e95182ce54645505659171fe2ee531516a3ed7f1d5b82ee2a2dc6f22afb2d523591767d94f297e9a40f6fb5b91b304cb1967d12360c5c7ea368bbed3e3fc9ac2d052364767285829ce60b1751841672a313e1d63afd13e85b048eadd4e790a77e996474bb5b897905b092b9cc5d4632ca311b31946b70de1bd3646d6afd48be481a1648d1b0f9518b75dc5cb29770b96851c6dfa2dcbb2069597eb51232fd4e1e56e4e51b8ba8e3a126b52ec8da3a54c5fc75fe85a8c518795dade2a99)
(k 7 12 0x1830542d11038c450b9490525e8d8e285c46727d04148fc2cf3395189c9e56e4e4216979c9625909f3d946216a33e90b13e8ede4e679889051624fc449cc2d82a720a444b10cea8a7e60c1672b523a1231b94848d034f9c413e91438594e8e32988bec60a222de660f3113054e1971513a3c9824889138c45f6f9))
(k 7 11 0x428f31d9e8753e6564f5059ca8c4d546c121684a2a82854cbe3642482ce44884ba44a93ac6d4620cbb4d5829b22a1ce361038ea2a456132f1358591d7f8b57cc6d46bf0a316abf8e8549465fc7606849090874dcbf51bfe2a12b3ca8c93a469f12b2c93e5daa60acb)))
(br 125
(br 80
(k 8 11 0xc132c9b0954892f484955dadc6096e32c95b043b97eb74a8a90774a929253034397eb75ac7417e29aa491ae2a2a6e2217ea917f43659534a5170a65f92b1d17e1dc9b2fc3da552226cbf878955dd256f1513e5a93629e4fc541d50eb529d5216a8723aa72527ca341ee228e90f27c1d4d71d53aa59626c3c8793a96a3e52b1d6083e4c7152223e4468d3238ad1c889110d3233e62abb43c1e4959196713a8da135309d4ac0d96237290f7035ac756f3d)
(k 8 13 0x1ac8740d533d1299eb042a54e22aa94cafc4d53e2fd4e1dc8ecbc27d4e4bcf48a8ff51e3abf54b2c949f21e440e5e8dca4f95b8851628d0f948adc13f1b949f2716580b7819c6522ddf31d608539c49b2dc27ce2165365bca429d36196792456ef9888948799a9f24d9331b136c116a1371d6088da5e8b18c4765f035fadc538c12651a1e4999a9291e4f9176995bb2c40eb22fc9bc551b9491f1dc9b28e5bafe3afd9884f962cb25665929444f95f81ed7f1114e4fb2e6a7122260a6c43c13a7997c466a32c87afe2ab70bb9b94727e360bf3c93348a7c28e7348cbe228bbf69295))
(k 8 14 0xff4a4f90ff4d885548819fea95ac751511d518f35fa5e7f8a94a6073523a1e45f8a34da666a13695a351d7f92712b2fd33358184c9372d7c848d35539e52912e3cd234a54e4fd3c9b23a94afc5396af97e8164794a49d2c623350b11e66a3fd350794fc44f9389371529e5f93648929348a74f9311a45aa45f2fda4903162ff4445a94e878a781ca48ea0629cb5475fe6913e99879bfd11539e4998793054ef99ea544f494d15552d60624694d14b52a6128892b0a926c93aad7533152b51521e7272a454936f9aac4424f2b5abfc9e88d49d2a2a4539274cd1cffaa8972a47fc9d6b03153098e8ff13db0be49ec44446c64f49b919e612f1195d444469218c3394e4bcac2fcce5392e8b7cd0c3cd210f34988c9e2aa1))))))
(br 90
(br 101
(br 134
(br 130
(k 7 12 0x5451b26e93a8caf24e95a845091d4aac40b7a1c761e235359593751cb78d83191a3da0433916b1102c193858c8d1ba496491a569b96b879592b30f12bafaa3474684998c60dacc390fb5d664e48c4b92727779a49b83b98e362c451d628d95be43b91e23d2e28a4a9dc1de4b0f49ea251ca3c8ca3caca387595a032715156e4a56e9a5352b2fcc6496d70f458b74ac7713d2c63a80a3e36a9)
(br 88
(br 124
(k 6 11 0x1478ec6c28cce539333cd0f1f08f54823699d863a877791b5b9942548316e8b8784aa1c8f1525ba2e3612afd116a98fafc4d63e999599bc642af192350e2054e5666e514a94ce8f2b)
(k 8 13 0x12b3a863429fb5910618d763396e43d4e430c64688d4650e2354e9381a5170f5b9de29c49cfa8f22d53611de5b8957a93229d520953499c508bb2352a870d2469527ea9eb3471378c88d2a43f6b2818f8aca0454d1e5626447aa4848a723d534d0a7255fa5488b28e875bd6646f31fa4ae325391b1e7235b91b48dde3f479c64ef0ea2a5e6a78f848dde48d6e6926445aa68e08b3d94f470955fce440986319532b93c444388d538a75b853cfc424fa4653a46542630a72cadd164e42c8f54ca341b4599c87b34adc2deba47d273ecd7194a848cce830ce2556e8b109329ea24eab97e328f1093e8a3264ca2fd195092a87778a311a46d2aa714e14ea3d35113e9374aa2c2c8ca535113ea3d531d))
(br 95
(k 8 12 0x25c9d2545b8549ec959aa6425c328fa8b5489d1de549bc7793d1164b9d5534712a1ed42b7348a892780d644b8ee1551e545013292b35095549df470759989fc060679add331d12718719408475167554851a0445aa49508fc9cef338ea4fde6a108ea2c818f9e69d348b73bc43c7c7796f471863dc9d3311132308a111b4ad3145aa4ea1524c93b4de330f1524c90f408a93ac6c1f49554caea21f4459d492a845ba662a1424c8f340c64fd07d205e60fa8b3aaa63ef9)
(br 81
(k 7 10 0x1012569ed043f602c323226f41535528d0c3ac89710f01b59769923e264a9a394749d8711093a6eef8c91a49cef1df552ae93a6ea398cd251d3712b2724eef2ed3240446cf412645d554e4b9d5531d2ae9ba8e1851523b198f845aa46326f19878a3a6e631028d22a2847d3aaa656f9)
(k 8 14 0xc33cc404bb54a345491f34c444694210a1c686b0a9a88a2c9323c2dd164b92669235531d0d24688c96e6911f524b73491f8cc4542232f311f3cc79a3ebbce4d23ccc38cc45024644eb0c692568cbcc618f334c4495be43b841a02ef23ab7328bb4441de031d26a4ac9bc64daf338a6447d274ac7b1e6c38881553a4ca2e3a7ca86b2870bb3cd522750226221cf3acc553213b192649ea564193d799a62227aa91594ea7a549a438a4e7786f46812c8314e56871dece998e91d4553743d1f083228993050e4d49387d8424c81469532b22a5086140d65f295)))))
(br 124
(br 140
(k 8 14 0xbf4bc43aecf327e9b92b3cd7e97d343cd0e5192a8d1325089911691159246364bd16a1a691b1512f308a313f22cd2bf16e5d9488f24c9729d373a88322d621744a4ba3498d0e264af26ea3043bfc36add3221e22b12a247ca1c3d3745881adc47c8b119fafc154af266978896f2f44826ea93ba4c97116b713250a1c4dd16a314e438ef338b729c874be7eb132845982266b79f9144cc4c5fe49d2e3e11660cce5e40d1f9fa1c4967e578551ad83374ac744894647c21d118f9ff5523ef323e4dd3f52dff1d4482dc8748974bb2669bbcc7f899c4445296938fc752afd)
(br 146
(k 8 14 0x25421cfa4dc878ea248290529ca3a18409fe8a9dd354a9031478dc15128d0a71e6971023aafe9a23689468bf22a88a12828a3a2d7e25d467514e20a8b4252ef33e8a32fc5f9d40bb2b2fe523aa847fa54a394e4b94729c973a8bf2d90527eff9ba263aa9105448bb3ccbfa688946834afc4c9843297ea128e9785fcfc7d97f2f4385fbfd059ba263ab70751a51b415121766512f21e2b2b12e4590ebfa69152251a0875368f114250512f9597e548bf48c54fa2a44ca549597ea10ff4a8874dd464dd3f51d7e82a263aef146828911161d636a95f9293fc1a57f1f1231b123154a8b1c7c2fe7e102a5a1e3f0311d82869254a35fc6d12fd)
(k 7 12 0x5d204fa224d2225290bb1548bf40758892b2ea5ca70ba88afe3a4756e0fa4bc45cae9b1523e3fe6eb991506743ac65612e8b21d7f1d77a8412a1f57e087a3c0d131f7e85ba642dd7f292566117e4a49588b5f9d5527d0d23a96e2fddea10855485192a82a4cff46881bfc932fdfa11b5fbfdde3fc9797efb5ba263b31)))
(br 119
(br 130
(k 8 12 0x11d0fa7ea5c4752ab123aa12623e9ea8e830d425893a3ec8e925912508b40cf5493e89b8c193a8c971769d7a92a2fd2b47492ce495d2542691fe938f527a7d958fd0fa7e93d7fce419e8f2b0c1469393ec06461259ca84b08692ca5c3d4b248d274acda671422c51e7ea2cb09252ca742c8b73585d9a662958ea240939ec7449cad1e12f91c04bb27a92c76a22247d11f2b11e7ea7a54493d1e4b1d2465ac8f1f47193c0516a924a9989ea4abb97899c963a09d475127aa3c4966e4b88f25c93ab9f44953a8ea865709)
(br 142
(br 74
(k 7 10 0xff9faed528d22a28dfe3fc8313a914387721c5099d263f4aaa7a4ce32fb246ff117035b9a4338692456e1533d3d5194786926f19418fd1ff391fe889ea8913f889fb1943ac43b90e28c733ee360e68f103aa8a3c0e7e8720caa16f3f1eab14551699)
(br 84
(k 7 12 0x4b9d41d646b720244a4c44a34478992352e48d6e498b71dc4dd013b96e8b0e2508fa971324f5195b90149a3cbb2f16e3e87d47ac45b8770ea88a5c9dadc4dceec345afc24c91a2e4e3f41f6aa47c252ea3)
(k 8 13 0x1195bcbc870b2bf2122ca5c425193a91b469351b67a3f50e206a1c447eadd7e16ebf4e8594d484a5c9a8daa3859468d267091cd4ce36a1d4689051a24bf0b2aec64ea087b09098ccbca310ebf34a844066a404da16184a62892c295a843b8a39b445cd4d64d4584ca449b50f0126a8093584c64458259ac8f3688b2b2a396f032cbd65e10e26f094bd54bb5181435510337cfd175d2323ee024fc7198cd44dd27458971464cd27819868b1ea80a0eaa206809dcb79f964518554ec3bb0d16439b57e991122251640432c666a2124cc0489106a136857142670f544adc5fa0c7a93f22c9d19e328f047938f533a8cb2b1)))
(k 8 12 0x11958c545b9eb0307aa3291468893d51958bf42254654932102a311a999a88f1f4478672328751bf44ca32f558c04495015182857f4d17e4669b154c91928c23689465468d08d809465f88aa352a999a89aa7b0126e9ac643491225632fd58bfc549324ad420a34492a690bf106c350d3458d4b448911a52b3d1124be12097519d5527d052e56b1c265e1328310e916187524451aec9534a764a273230d31f08321d629527230c2dd2ab148c65fa1f4b107da3a0c2765e58a4412a409334b2c506274b148c9c0d261a750e49d461f48f4a833d1d2758cadeb11)))
(br 129
(br 122
(k 7 11 0x119a6a648cac47e95e4e8fd5367e4be132916e9388d112b72732787c14448a3a249fa86992863f68e8b13244adeba26497a5d2712f4720a12f54d16995f962b72c84696e89071aca8e9384eafd6e99368594bd0f27e4b10e53a1e6f23293c8c4c8a746a4e7ed1c3494311234cf56222c8f4cadd2b1d)
(br 146
(br 91
(k 7 12 0x23aa10993289aa3b3f23b2f2124f63a6d2051250a1c4595e23662848a98e90f4251d4e91d1ed43050a9264ca0d33d3f43185545c7479a3a9d4492910236cbc36c7542bf09d4093211a4ec3e522c65793b0f828594d33d16534a76221528d2529e8912ed0e4e9a44784b43a663a95)
(k 8 14 0x44a742748940a1c208265294abfcee21eff4483e92b291644aa6421d2a20a5b2867da5e7fa1c9d3ba266a8d17e11b291231126a36c750e1a43da0434c7494a3a8d53846ca453c449f8a7a5c761e17ea721dff1908dab8469331d9f85fa0b57849164d43dd0c9796387a2c97c252e41488a460ff45c757e51a0a751639e8518d67da6a04256c62567e8d53aa42366a47e522fc14ea91a57f3f0a95f92aff8e89ca543ba260afd12a2650e4f54e0999ac757e4d4a6bfc549322553d0eabf7fc741d5523fc8144c1456e3b114594d23a476c287608990d34913d164958ec653b27))
(br 126
(k 7 10 0x12b3f08958c8d3117f1d12a2c66a2fc2545da251a22c45a25633d948a3a24bf8ec7c918812c66a2c4bf9485f94658a245f85bafe7ea98ec042dc5649147c9e46255397f850e4e8fbcc4088b9388d9fc065212279c9e2209d5fcfc9384eafcb19fa2c938b19faa44593f5ba563b19)
(k 8 15 0xb1235319a8da892844ca6a264949764e0d244cf51a9524e2fc1d4e33d163615382ea2d094baa4113352a40ef4787a549a84ecbd6ebf9886d4d4349291a489468b11628910a695ba545391e4ba1229c972dd16a99ebec4bc899a96e2251a27f3523497add3250c4ccd42666b2724e2665eb74581c66a4fc8f2fe4e99368a723c1765e5fa5c4b8b797c242de5e1947b93a2c478ee2fca1ac54e27ab10992aa62bf5bcfd530114b878594f44cafc2767a274995f9167e097a1c7ca1c3c1355f9d4b12354e5bcfc2cc9d1628427e4ed2d1216f4b4ca1c4baae93a8c508d225c872dd32bf1769fac4da4cc4bc7c25e3e8793d93a2c4794e2dc488d2a75f9633f548a72dc5bc3d272ea94a7a116876088729c9eade7e1a53a4505dab9112de1efb4ac6505))))
(br 84
(br 159
(k 8 11 0x46cd4404ee43d6e53ca45b94f1110943c174fb113b83bc3d6f2f03b96e53a361e08b1cd1b0f94a229505b9765208b1ecc3509273ed3622bf0952fcb123f1116319489e62fc3e9e629e46b180bf44467a5f9115385ba24a14248488b2de1f2f05b94f0fb18ff9ba541e6b787a1288afe4a12a930b147c9c4792343c9ecdd267721e918b1b9a6243d2335adc2352a1d57e58a9e3249d231233b96f2f0489127358cf35b932bf11e22432a3d6e50d232476353ac6031d)
(br 149
(k 7 12 0x2fe36ff2820a34bd027d9a85d94c3c9ea53090914267a1467516cfaa6c449488b80a1225ea125461a5e589f6231504f0c61551b47c9dfe236a305923d32bf11e53ac60255c2fca39294337162a714628e3e1f5291468f97a5e131d28625e55478694a8691294b9754218c8f2ec5d91a8912e459d4a1ca4fa21e9721e23e4e8b0a725cfa1dcc647c6e0305)
(k 8 14 0x13d475110b11171d4ac3c1f4913cd1d45bf4489768791b21e9ba5f0922258a2e3a4bcbf988bb2230f17e1c5119ec752afb21222e1e0b1cf5170f10f9ec265e42445c3d461773d21e77828798ff8ea1f51075a9c6c3cd024cc242234747498c3cea8b5f8889099e9fa4248b2132f28c8d8fd45afe3a7509bc3cf32ecfa7ea04828a38da35122645d9e622e1e8d03dca4ba4c8bb4742ac3d1b634ac94878b14f44c91238c761221299c74f32764753da1846a3b439bc3d17191232d92347d0fb18993885b20a712468f882a4c82a5e9787d8caa1632343c12f5b59e3b2f8488cc8c2fd4e4bc7c1dd1a1c41f52f638ecbc41492cf52fb18e30f1fa48cf32d8fd38c9d1701)))
(k 7 9 0x8c8f546ca5354744c9194a51a58844a3498a642353294c942866e1265593c663aff0719ea3249d19264939a64a465277a87149c890f51c64e9927e47d331275193c663b1111234a4a224b19a8891a64e224948b19eb4344c951b05))))))
(br 95
(br 134
(br 136
(br 147
(k 7 12 0xa1a9cef16234a544ad1229c53cad023e41464d3dd244490234a9d1651dde07ba198c588a1d1cd2730898ea16a34a99c548ef28ea745853a92a93d91d5349d42d46751333d8610aa349423e9ee4a28dde40d4e162349cca34aa7c4f9163e4694a8a30aa7b40919102f913ea49a5821fa7799426a55321a48113a630c68e8aa34a551283)
(k 8 15 0x1250f53d91685a548301548a9520e327e8a496d52859dc998b3c2d2b4187b46c8da171d1532b4a83cea2a992a1c4a83da563a4949579adc8ea5620e161ec42d1254c7666214b781a9c4f8638e879aa6560d2b71167993ea9116299433994679a9c798a38ea56374718216f1d9f82de7e272692a4992ba89a1c76164749ca3aa38dbbc5288b3a97619c9f2ee6651850a0450a7c43aa5e60a8bcd0ea99288908931c644fd0e4e52f0b2ceaba8efd41821cf651879ac4813991c25c54687475890b3e49d4098ca90f94087b20d32550e64ad1d4ccc6518fd28d3e3f50646ca93f44bc2c8c9fa45275e6694a89f0a93a93e7b13a858eb431fa85a0c3aa8c42c553f52a54885216229a4a14fbcd4f1f))
(br 124
(k 7 10 0x3f4b73041dec34c8ef608a31dec13cd0b1de3cd534734cec7993249e4a5b8a33bc87a36b70a9458c66186351c9e8e26f1b0a39cc9e16a103a90343928834c93920c2a8fa34d1c2a883254fb357e88b1cc9aa0d821522a463409a5462a4549824ccd4a3a6e538a91525098d0e6f0823e8aa34a05e71f)
(br 130
(k 7 10 0x3d4b108f28e4e7796ea10817a88112a40b06061d4815083bade925909f294a1608a4c6c28e73278592724ec1779a47796e0eeb73beae46e9228cf30b490b9cc9d02c11434fe3ab781a248094340e3a21440a846940e4a14281c952b79814c692d2aca550b5710127caccfca542d2636a9)
(br 142
(k 8 12 0xa3142f324eaba067aa6429d521e6a98f8a3265de2a477952692664e284799a4b113779a66b26f10a215520fa429124ab056230caba142ac7c329121dc874ac0d33352ae9f89512aa93bd32264319a5461ea6360d1c77a326093240d5240d1242c81a36ef09923cf328e7681aa6fe24a8f3cca33048ea50a93989550d3331946798a31dc195164a9253bce679895519a6764cc632c44ce7e4cd43319a43a8d2a3508349624cd4c3bc9534933437a8a90c12293a8928c202654c865224ea112ef216a9a9c9534a2e06b7)
(k 7 11 0x11b47c7a93720727ac96f4d11949d1ba691f1871bac86940d015bac430c82304fd3e8c129e938a38fce5024c4871dc418832ac7c4064f034ccd44e6320899abf63e3f460ce64e27ca38da945496e47eb24ac47d534723e20650d36325355281206b758883215032842c49f10653c2e3e95d654a10142aa449453b04b78188aa030942a045b92bab90b27ca9294269563e25cb781a666af3)))))
(br 119
(br 142
(k 8 12 0x1352549f93f55516a927e2a49f294e71b099a2c892749fc06062c5ea224618c345aa50afd1313d47ad0d162865950197a2e0621416e5e284ce871fa12b9fa862244488a84f5a19033d51197a2d864bcf540c40eaa40dfa5925e4bd5781cc41f31140e4a19d2a255eb4341a644d4f92a43496522444851a48493b0344858932254d239cecf51324484e91269264759881d6ab3b7d831ccd3b13d9ca9aa1cfc48cbcb30345adc26602406122327d07cd0e4a9ea262220299224a72dcaba5f0924e9d819374bd277a86f10a5b9746910a44a64429d542a3)
(k 8 15 0x81942518d261c24519358c841d3612a529aa098699083848b150c5413e5d90699a684c84ea65eb2f1471b8ac2c8d851a861204ae9a7d51a862af90a12de2a2662ec9197c0c3e9432b92c144ad4213e71146a192840c9dea28681987253d4a4a324ae4a7aa8c4f9066084f9527cc9c545527ccad474d3e895a2b4946493bd4149459766926441976f9a18898187c93f270fa3486931cad46102a322c9120c9f61c953a0852a491269ac236959c9524e5134309f81986fb12e4a93e54883254a7608a923695a05467d9ec4422d0a7aa323e6360690b15da7248a267a10ec38c9eb2f061d55398c8a4a73437ac9e22fd))
(br 124
(k 8 15 0x4c983250994463a0ea7d474992868f92aa48e850c7450c3cc643e06b706194679c6d422845d9e627c913ccbb4d165448a32ecf350a7444493c0d1e49d1b275461d58246de67d92881c94f3206ff27eb70ce4ec4194e2f88b434588329e7e4ec4481a3e608c17f8892745197c31a0ca1a9e227d1824c84ec44b734a541d58250cc17f84acec575161dc8b18d3b4312a53a0661cfe222863053fa99ed6ea18e9110d215d3e92b1da1831cdde71f2624764e1325323c44922b79fc0dfb19)
(br 129
(br 122
(k 7 10 0xa52044e841d3441a76162751942d278ea648c8a7858992049d93a8c53a4e49e0a217590daa58eb04264a5938b11069912a5d91f4fa742b7274ca2e521335d1324b9644c89925eb1aca563afd2521032921682c9d2f4587eca60222d0587812a91348955889524e97964914ca2e3ab7)
(br 128
(k 7 10 0x23f3527e52a6a8c96f290b79f9351624954b298f8948759a93552c7c608378d6b1262505352a9229945c9e16fd135929fa79823e6b2512a4c96747bf49a952f39f8438a59fbf45293242498a650e22d094bcd65e2652f02aa3e7efd3064e22c459f72f131549311644c4554cc952f45cfd6f1d)
(k 8 14 0x133352a4b713a2649789d619c66a4fd5243d6f110954f9760912ed2b2f88bf46094a888891c425e4a999a82666b25117115484a84ccd64b2f7e9310892a4eb25034cf5314a95392c3d6f1d1e6186ff9a8619f44fcf422d65349861f6711f53e9d88828cc1a5c3c4796f3f94879ca44e49f93c45fa20c36c94f313253b045894a8f28c4e94614e6945adc5b85b9b43aaa64a53a842a483479462c5827d13a09d23e22772de7e44495a86ff2dd163fc52d3aa53684b93a22d4e7513aa5262999a8439fa4796f3f1fe889334fdfa5ba2d52710f328c3ed16b7349573fcb71462dd16894c8fb58a563b19)))
(k 8 13 0x5d9e6519c49aa3a8286947622630ff3cd25948779a8a33ccb1276223ec79bfc1e651a249d348799a563118ec64535291e63ce3e2854b1d1e68ec4632071849332523efd09961c4421479c7cda0a30aaf38fa663a42c2c855caa43bcd331f7ec041c5e630cc1264ee474999e69d1329510b999e67d88c666a9f0b72644c96f299284fe8661c944acbb438e20c72b07b43cfe8621d873d888a4c6c99a364ccc39fc45fa2233d4c41d4693d8a621245cccc61ec8f2368539897a1d872524a4962231842c95872b8e8b746cf3087a7efb3fe522564d61e8b25e4f66661cfe232521e8f87d254879c622848ff1e709127a8c465626450adc29ee285a6661c467f1d08fc748eccc38b0e22fd8c892a525891b82cf44bcf3428f38f85287550a8c50bce5646c5bbce7f1d23e1294d443c763ef39fbf602a9)))))
(br 119
(br 74
(br 124
(k 8 12 0x4642de2f050a38a8930ee44c7d1a16e51a0448974519a53b2525e1628acae224de36112b710a28d4245d374ac8949c6e621325199d3f46c498932ed3211a34a4d6e51a24ab9465ba764a264a307da4e66b70991519fa1c9d49947118cc74bc93a44848975618a926274899d8772248e8d3618f89dc6d1f98821eaa6917610e5daa8698ec7c8ec445644cd463a266aa938cbf42728f2dd265190b45506182831068ea142762e19c9d93a6e8da4eae46c42926fd306763046f27281232449324e53751a4c4e5460ee811a5fb598f925113390832ed121f5633509919c8f9f9432764e2c4898dc76230d)
(br 136
(k 8 13 0x2e93234c948c9123492f42c8f2ec9f4c8faf52329282ecd32544a7458a322047aac5122c42ea4552237390cea308b4887dc9576b734cf458891548914491f0fb4fa5e8fd6422ce28f8a724647393493d23f397a89da5f5509f349233d1ea48ce42c6725453d4f97632fd0a3ab94e588991330b069aa819cd3579cac5062644cc7c18e3eb15d8b146419e7a42946692653f0d0a18c95211e4386741c648caa45b90a895886750c9da7f192725853d54a1445976319264f48b2748ca7b3f818a724c45a4646b70f5a88bb4ea7a3f4bb44a8cd224c8cce444962466a33b24a868fd256bb7ad1c23e4a566aa20d7620c8aa2deb432062c64639979095c8d7343d4492a328f8672de1a894995623d763d40ce4398f193086731d125541cfd331d)
(br 130
(k 7 9 0x13d3d4819ea1a64a1631d11abcc956e3d58247498a3b037ea2427b2f103a1c756e23428e0649944699293d7eaa42acb79f90d16e51a2526126b728d422dc9e925479255bcfc14669449628b8189f8b3230b5c9ea245a8c8e8a724646b77a84fbd47aa258339)
(br 142
(br 76
(k 8 12 0x3f58e830fd438532032b2258e930e641883508c72dc4065e7ea1d27510773d5fa3d51e5d834aed062849cbd54610e7ad9c7dcbc47ce4bc88fa7701b993b8c898d4d477abf5266708f5d825a3d265587aa4c499ea8f7e83d50615441a1d2691c047aa5703978ab07719cd219d0e935bcfc226062b33f7a90b40cff23e724fc24cff9fc064a0f58a8f59fc04589127aa5703979634ed0307780dcc49a7681c64f57ea2c434d22aca3428a3509572aafb3f50d1599fc05271b)
(k 7 12 0x28cb72028d9fa2ed6e77101b193d8d9465b9fa933d45196e890a99e87ad0c532324499c8ccbc8c9eb597e85dce4275fe81c951b12544a327abf5461fe81d84f527e7e88b4fe728913a4dd334ed1648d039fc643f50d40ec28c9eb5908b276c23ee3240deb2f1fe55d1b868857d83baec3790b3f1228b276073d5b9a44e50a22481c641a6b2f57e81fa53244d27a86981a2d6eb1))
(k 7 10 0x126519fa60a247ea1a3f50d8088d10b9cc34fd448c1183032729296e5193a938ca0446e1a434fd9888310b26c0c932aa645090a13315465ea26491adc42cd61a23234c7c0ba34c8e7a8cc0c8bbd44490a81cd5fab1)))))
(br 80
(br 130
(k 7 12 0xc32730d1234f9f2618f54ae5e27c3693ac30a92ec76064bd2b21325256f524f0d88a3c8e87d476c6455014591d849114c5254e8690b13e8b18e99d0910988a751242436891a4e959769a8e92786ce5eaa308f23a778188921d463d43bbe4b99127ac7526b71ea0d33940434c94da20c3e64a98cad3a08334ce61ac1)
(br 88
(k 7 11 0x5bd352f222a6901979947ca5e88cac97923083abcbe9b19119979091465bc669a29a8188bd45ce2e2032328e3627299c5d235b85168f230671731137533a8e8f271128cce6230d21a8d881a2c978ce43b0c19eaa86825d565e834c91b1ea8cd7420c6330e5627661c4632f90851d46588c351e23d6e4347cd0c7ca372b1598dcdcaaaba4ad197ccbc16f0d8cce5471d)
(br 81
(k 7 11 0x10342484c5436bd49193985c3497a5625709928aea9b2b24e9586daece430e56bb7a8c386c441193ad34da0c6753e8bb2132b4e91908b46e9a4943ed353b2b8a9472ec49d1b47eeb3986be4498de438a910eb991510e9d95a32f92e88909d137aac6df284cac3393a56613193a85908520c8b2f90f552ed322332f1370d76756e327a887b098c4ea12bb2629ba562072b464f597d54d31d)
(k 8 13 0x274a6a730b7a84cc2e1b590c3928c31f49d0c39593a817a8c327e1b1123219cfa4e89919c4ea3d1b2de2a2de1af910d286998eaf92a51e15293264698d961464f55bc7440d094c82e9b49d8894d16e9d1092dd3a5d7c909041c6509a6a651113a46c2ea2eaa2de32f98a84262a5d020e2b09a6a940ba833693b117a82127ccac91c64ea1b54a8f0691d526b72ba7c89f94a9330cda9913a7a9112947dadc99ae8b723d5210711132932ddf28709320eae4ea2a1264ebe4ca1f28f24a98a0299958aaa7e9327e8315d618fb9991191a3c80a12b78c89cc44b722a997a9763b2f))))
(br 81
(k 8 15 0x444224ea4091b0308ec048da2f0d84a1486a024090d474a3a3afd44a4cf504050d426828ec7c84c0c8ec44e2204b13e4ca4244d24d12205ea8710b4748ea22a93a87ac147a9fa95a8f1140844a4c51e130306741502f546845a141ad170308986a331122240bd5624648524df27d24a989119e905444414f97ecc48fa4e3f6470d0449527588889829f325a392527b0d2231913182891c15119e9054461a22dfa8912788a1691bd67244525113053d65612320d162ca2492a321f67aa912b46488cf5535513144a327abf63a69)
(br 88
(k 8 12 0x8911d29c6646fd1017e93348e1ac12023f47ea932344a148691d23b1913e2263b0d91c447ea2221a3ec444f5128cbf646f5086c8c2c91232c756e435822470d23b013d414c8f91a3b197ec0c4588b7ea3622d822327ac8c3a8df0347aac14a898687d2470d7a90d12b7a88b8c9f51e0d28b0888b73f8c9ea8f11248d118c933233237a99dfa232fd13d1559ac64fa52882a24d30d1fa3e882ccd2386bd58283)
(k 8 15 0xa934c74a53e42449f549131108d474f9928a9226228f1033d5173fd354694a205411a4549238ca7e228e9f2fd2728087aa4c898e922b706927e22529f2c123a889f2b5855274732467da7a8ba18889cc938d845bf4222a945d0c298a991901398693e5271b429113e48324d1e13a7ea4452c041133f819eb1d11d38a0248dea8b2227c8a92263a935b8832943d53e3d4891a507113e58287083958a64487ca3a95a2526126897a90911d27c719eaa424e3a89818a1cf49e9f444c344ad128f8894940c3b8428ce699e9f49193106945a149192667a3849a07258ea25fa47424d032cc34166470120691bd48188ec8d1645d23474e623b3323b2349a256e2730d4041d60688931434d28909f4090d3490d44bd58305)))))
(br 83
(br 122
(k 8 12 0x40d1d4aa3493c1445d022348290523f298190586a0672a323a1b4950e30d20686a260a2c51d8c93d434a527a86c142258e4ac7487a3b4d0c71030d82886c154b3985b04254a34e98e20a58a0c9328e561473910528cb1339052c506898687b43486a3a9523a959164ad02a3051d36568ea1ab18c899a4612745ac50622d470d85c44589022352a2c495488a32c4958e882c3c349631d21f23869052c445a4487bee06b71164fa1a12a894688693e8721aa31038ea54d22072921691823e3f2942e068722e8189127e22952068ba8d022228ea249ba6719044a04958b8a3bed1f81ca562fd)
(br 128
(br 126
(k 7 11 0x224a90919273f54a1a02c9ae7ea90959f95e8981a348191f153231039389528e3f0b9a82a50e4acfc42d2ac727e859f68fc0e528121a1031922606a510b46c44c8e7e246c75792923a94b1d0d0a64e52944cd63e1592c8ab0b29f234a51d059299354a5131f23a94c6606b1)
(k 8 13 0xa940d46528c1152f31e69510342d02a39a9627d040e3284c949aaae426ca4fe0729409633d2520a394c94f39583890e4a8a951c944abce6a254a32dcf31469eca6068d1e61c48d95e8d95879c2d8e11b253cc4292610af328c9395c6d53051622bd1a46c123aba0c9395b04f34f849c9ec2eae2c686c124e24c58a866ef3638a120a4ad4612b47a4ca346c945192628482a4e7f1b12b499424ae3ef354887254a30589573fa1adc21ca32942a96eb1ab88cac48ca9686c10a9505438fbce071d10e225462245243ed0f035b90942d462b31f79a066a5288daa446d5287254469124f48d54a8e3a206b71531b157285035bc8c47e726094947e370b091a3695d5ca19b90b2a63ef35893f3040e27d8dd24498ee2de7e24c9ea163646e92a90939f8a53b8a315293958f314b1ba4a260b0d))
(k 8 14 0x8d23a7caa42a52612934aa50b1b0e213f3a9ed531123a7c91d3e632c108ec34f949a06b714a8b91740c8fa069f9481a491328fa9f88a3afd044cd519819527c849c34869f31925215742aa63b3d8d8a1c0cf928f0d23a868f719038913254663a4748f1ee7a0f74786aa6222251925288a3aa909f88c348e8478f7119f90d2268f037e893044a4e3b0d232f911628e8b87c0d6e871528d9824356e27dfa2dcfd468b70fa4e91940e7b250939296e8d11f24ca5a7ea3c0d3e46bf6521cc5bc0c8d9fa60a4c4f5528c9037e9035b9a63a19c911fa8ca7d1d10d474f65491d38845a44a4a329ea7d1d7e90d40d6e69888c111e3daa492a3481834c7526b77ca540735261aa942850d16479033dc3495ab28e91f198882dc75822228b21a2329ec74f7035b90d10388841c461a8911d819239f94b123478f73f8bc65fab1)))
(br 125
(br 91
(k 7 11 0x102b117c1f35331a466b1dc4a9f20bb03978c718d0358a3c871628e91127a4a9534cd631d869374cc175232521f0d0959994309517e335331c75f243c75444f92c4f543492a024950143834a752a58c76067b0819487aa7a958883d51934a563a1eb29444808a94384f4d29d4ac76064444392b1d8681764b1d23a86a1c2ee4a868219dd198ea55f293)
(k 8 15 0x18f111ea8ecbc4451d8198e474a3c461a7ca1c88840d175798e4991e5dc75327ca54b112f1f22ca3e952c52e255033e487c350e254b18b98e08330d3e86861c458e4948dd65f2872228e91d7ca548e8c3186f54762e0632ea4499c75f32f0f512b1d88ac51e2068b8daf525e4ac9481a2e6392f7c8f521c5d9c52b1d1114a9630d4c91d3e4978994a9dc43449c752b1731d831904398e5d9e8ea8e8877c93d434f910e47c76360bb2509792c750d18e23c424f69731cd73d1269503a8bb259e92523e3a86a1e22a9))
(k 8 12 0x97c5c415830d20a295824ca22264ee1331d4144cc464e255592c441a472f14ac12528ea46a325e2750d4752a4bca309daea3a9508eb131d07118ccac4663a8588ec0d1942e5e0ce42d06812c48ba1a2be071d51820d234f9464989328d2742d324bd4b1d60893a0c49ca334858c7632475329505196283aec5c4988cc7506c709927cbb4a92708755eb30b146565631941c36231f0446335d2e9053688cc44812c48ea652a4450542c88a165d0958896e2228324e4e256171d6392b095c662282a9a6d1629d4762e294b1286a68978aa5d294da4eca4a1c1497a4e294998f8b1264a50b13dade871d81858c7449e7305058c6499418994ac461a8f))))))
(br 122
(br 74
(br 76
(k 8 14 0x41c8c45c77c2e5a40d0b0b28cc5dfb5921e0fa2c63f5d80827e9facc05fa59444a7cb186858c344193ea3ab2fd8b8bf0bf8fa470116229e027d17e50d1f2fca1bbd769c8b391e8fd7447bbe032d0832fd769cc345d97114e91d6602fd85cd42331717623ebb9f91f14f239cbbc20e5e4f9632bae87509f8fcd5fa2e3454e61b110a35f8bf26c553ec17f3f85a3f5d8685f9274794e550a35397eb7818a749c4dd47aea667d9fcaea1a7d95d80a6e562569b1264d96e7ea9e2f1d)
(br 88
(k 7 10 0x10d2668bcd493a2e22e9b95c444d94e445f64b50d4451d22280a3afd3787e9515261b1718e8b136475fafb41a248b8969fb17ac87d45d2b14e3ec050f9a91743c86899a466f18e8ba0ebb2b88845cfb379546b2668f91f21acb9f93348e6e4de8655cc718f3745d06206595fd763b19)
(k 8 13 0x54d4f0f07e9e54e9f0a33d886d5cfd4fa5f17232b8a1e15e7d21aa79cc2c43d018c8b293ea742ca4c5cf242c14f018fa2e8cbf41f69f8b8509e6172daca9415e539463231c2bcb77d94f039c9173ec7ea9c538fb206cb2fcb35dac85f90629cfb358512fc53190fb9cab27952c744f52d4764a4ad1653885a469689f43e1a8ea9c22c859dea791a3a13eef4762f593c91729c6f136418b7378539be728144c14268fd21e4d4086397687c2c29656879fb2f21a9f474c2544752a228caf3a8f72b43c50d8e95a7e106c70fb41caea31d2490f09d4fcac3ac743ed3e3ed17256814d92727d7f4918e5b8b71f69e998c72ddf7392c8538a78687da7a9f7ea0411747ea29f7ea3aa514e77a3a3eca745d49474bcd1dfa753c91711f8b9744756795b2c2dd1751bbc26cfd5796efb09ebbca3bf47e96efb3aa9d1311)))
(br 82
(k 8 14 0x9f31c96bbcac9de45d0313735b1c8ca22ef97a0b5d10163841987117785bc0cc729a8e94d576332b2128cab288bbe5e4dd2b25a84bbe0a6d041ce6a30d015cfab128d05418959f70f40845a0a83869096392312b49e2297d544d52d8490592c048583e9bc8294658a0e2ebb7790908f30a130511eb123e5091f404a14595d0714990191cac91bbcc245df72f4fa6c3f6067798e26c83ab8499b4810fd49b1c4c8e641bbcce0859ad1e5b9b4813bc2167ec7e0642d1177d650e25a86d2441a1f1931c3986541a7c1de8ca0c9a26cfa1e4435de83888797ea2d623bc49d8f3906b284da2a271869e42166b23ca13693b0982a9c0f31f5390b8485399cbb14e9f24e85a0e1a1b47d26a4f87d94f194e4da712ba23cdab715b99a4a7d98c20eba3593e43c9396e53ce5030b27284c16064244193f11036a5b018cc2ddebf)
(br 78
(k 8 13 0x1df112dccb222a119609f4ca9e6a29c464995391965c0d0d8e895a9d0d1231872b53bbe22870b73f62e8699622f0f29ccb2666a32c22f59349328b27e3a1032708153c5c9f0999793e45d761023490c939365097656ef88a8c50d0f1de878834fa666a26659099a7e4f0d09f93bbe2229c9910b49c51add330d1412dd165392555ca78c9350b3592dd33038eafc7da1256c95cdc95d262e21e959644bc2ca57498ba0d1610d8b89ad563284a0c3eaedde17c8fa0c9a8525072788a3b0d292418838ec0c09941c9e22ef5f820e4f1126e93a8f2308ca0e46811168ec0c2af2349d1e13284a1d069f09a966928c81f68f2b1354cc9e22ef65ac432ca742e068b9177791740d0d1115dbbc435de6597451a051214f3512b4d94f1714e65a165bc0c98a6a11e50cae222ed2b92bbe1305)
(br 66
(k 8 13 0x9b2fc3ca9c42d179691717f0b404809f66a1df0117e202a7819df0b45e9a86a64878639deab4182ecf53e45c2eb1d0d21aef50827e164ac0ce3aa04f32377cf54e10624f334fc3450e4eef5fc44449031f661b1cea4c85b9a44bd3e994d9961328721a79538994345094e4c869284a72656f035fc740d3033bd5643d273bcbf4f884a048baac2ca02b74d8ef186c7224618ba849126d18699c35424d443c85c249a8110242cea40c77cae7a3bcd22dcef2aa69449b4389022d33d3484fa6d0b3bd130d53c144c9273bd3e23a49c91bbe1a9f6588111647d1d6391d4fa1b0b10343516b72222474d4d5113e834a2c9f86bbd4eb1)
(k 8 12 0x21e809769b10e51a9ca114e28cd2053ce60663939869a5431d142156a3408a329c29c8334a861a0ea9c9763c88e55a8c29697ce6a24485dc34ba3aa85df11089405362fe1a29cbf818ab09ac04f2a70ea80cbc85afc4d62e2bb2b24e8fce6221d4bb8593580a8dde990fd49c99659113f50b1554e54429e470f4d8cb23a474aaa7818fd15428d2387a6e2e0fecb29c9394932d014391148d4e43cb5a5e838ba6d163f48cc748ec2d8e08151e9b1720323053c063214f01918832a2bb1faa78bcd414b9aa5f174d94ea3893a8c43a6ca7959175dc45deb1)))))
(br 134
(br 95
(br 82
(k 7 11 0x2c52b12abb11f2b8d21f4a758a0c26e667d94e9f085849321dca93e901508809dca11199b9352b1d23a4f9375da022831f099b3cdc2053327418a1a0d4f0b12a41a6e1364d0ef3713627cc258a540812da1cfa839984de173526e20e671d4c94d4d480a6f1d8491f2168313e4aa6d4ef31011bd5305)
(br 74
(k 8 14 0x47e8b4708c8f2a74cea64f879a9e165949f2622aa25011393cd0142c2d3221563351335d89979879914873d87d94e40cf34c9553e28f333ec43a4f4513b51d554d4b24c9527d5880673dd3e4e5b94f392ec9fbce1711027e222573181a044468ab14491114488ac55305176419e61f4558f8bb18c7320c53bccee21c7b2ec2dea6633cc3ea8d422564d4faa70558fc94a3bed96f908c9125b843c4553333ecba3edf228f61445394644dd9614f1f4de3251cb7226735d28efb5892708dac6673510e85c4421cfe28d534713651add331d)
(k 8 13 0x152b1264799a62220c58bcc44933504aa3e8ef34c4453853996a9a3845cdc22cd2a75bc750a2644f9a4a39095b854d1cb74cc744763e2847da3be64a29277a248b09f8485513f0944822bcc79c2cfa8123a445192a4fa84ac432e1232c22c834297c898e88923c81a1c44aaccb13e832a92b3bc85cc4fd3ea643bc831dcaa0f33bc24ca3cc29d067996c559e6773ebe66a49449e22bca9c40cc51d0ef494de20665cc5161a54ea9095a9cb21279294f1d50be60a9d)))
(br 101
(k 8 12 0x54946589e67c82bce250ce487be48092750aa60a8d06923a3bd2726e2325212195333551854a14a3a468884c9527d4266a655887711e4fc9c3ce6e878a11964e8b24ec30d240a9e0a9d27a4944e9199ea9d024c91926ea90871dc91a6ece998e9470998e8994fd9c4394f3d888538ca4d91d879f649430aa33395d9c2054e0939bc75f73d7c8a71e446aa412b8ed1e3687be60a41482984a39bcfb0f3445234c937135958ca879990f48c6f53d144ac4ca0e2221e9b13599cadf27d2a2b084da1d373edf226d333ee7211f48d0e9bd74fb8cc756295)
(k 8 12 0x13191a168e8499e4892a60a1f51d58a5495a9a4d64685a3a212655889b53d2b15346d23a7a567982a9423244536a55884f9624ec449c93211aa9266568ca7a4645b936992c54f1d1192deca2dd3a2de7a23a7323a9353be52afb1035196253820df2a72221f5039aa8c5dac53a4441951941841c4536b15284e5132d40c9ca84102bb98a74a5829171622465ba64b1428ef350a78596242ca5272b141885962835d858bec552953f1114628d3e3ed7622242ac4a341be47ca4626e37907574288bbe5421071748e22176892a53981c152aef)))
(br 126
(br 101
(k 8 13 0x40cef3ec5193e26a82a25533113e23b05548a91de81a24f951c94949fe79892c0e3a13e51995f3190a32c5de4a492c755223ea99ac0426a92afd055491f2528ea0b2524b198189f2ed352c51124b0577a74267194963a4749f1764fa3b259a82a489469633517e22e7a116f38c8bb92ca5051477dc4429c5894f338c837a9d477d8a91ff2992c760611aa308ca365282a22bb1f69f0fb94a2255632b17789991d53c644d51d998754754f1f13e5da8e40d1f17eff8ec95f295)
(k 8 13 0x14b0348c819271714b114f8a5a86a3c0e3a950a1c0e3a3488eb1c859598fcd49fa864d63ea7c0d322328fc0d621631f26a588859e52ac70f312b738f93f50e3248d0ba7c0d4b010a58f919233110e679a6b1f54823ef33ba55f212b110a5929314ac74444f90a72de663fe8629cb79fc752a1f6998fa4ac7499bcd4b1926a9493f0b74cc94fb29e3a12f92a3cfb2529a9353292b1f52c0606bf1f28291a17e4f8bf5dca54a20c5297ebb8c911263352630511f5da3512232832228b8ff4457ebb3e92548d3513f4ee0617e778d8a78f8a5aa29ac7c9aa9e46a5809230a32c60329176f90b14193d5dc4427e6208980ca63e177298c8549624fcf6222ab112630526c0c82a22444f67c90640c33c8ca54f84094a7cc651108e7d907175d8a516e565323ed1b2ae53c7d4b29809dd2aef))
(br 130
(k 8 13 0x878a19dc4795aa449d465494f033e4548a949e067ca844266a49e0640c81a85529d094db51d95821e528d8181561e5da3494a071d548a3a871d7ca5422cc3044c3d87356589b4d54e12d47656a74a8a112b8ea9c87a4e1de56cb5484da5b2347442e5a2563aa563c044e895a754e5f84ae129d2fe062132540c928a998b2c2ed472968f84847c267a2565dc0c4ae46cb98a75120574d293a8c93aa5968d8088489f55501949b4256c391a2e25a9cc8c4b53991b0e024a5092124f976a93e64a8d2124265212330e5645d76a99882acc33a976a9177293e47f8319065755551d1e570992a754240503202a10cb4c4529430145898ce5032854f2309d9592f2c49583ca7e46a79ec4427cf9234aa2748d98846aa54b2513a9281372358e732d98c5d2aef)
(k 8 14 0x26a36c0cc721281a2e3fd0f9ba4aa926a1fe84cfd2b45d5227c4d54e4a64abf8c28b9b447aa6067120663a84859fe2660642cff08742c71ae8a72aa8f039984bd1fae8ab0392a2e9509512a254e3035f8bf25695508589b4a910336962a72fc53a5663a2e22f2938a5632fb1198186d254a927c4aa3c61b1e560fb3518e81903439626d0f24aca1c0df695539350d647a3e929f6a923e509f69514247a4e8f92b9792a0e65524e6b9292f7dc0d7f01))))))))
(br 122
(br 96
(br 95
(br 124
(br 78
(k 8 11 0x3cc5aa0c5aa8c8988397a3e47c19d0713a392d26a8ccbc9a89b96c7de62328fa0c28c8b9a8a322e5f6f87984a389fc763e16f1d0ce3ee5ea196f478983ecdc848fb2f27f1f799cca39251f70f47cee42d0f28679c7d0ebb24292875174813b91f23f258592d47c92cfe3250c18e3a8c9198fd5c5863ea79a83eedf1d1258ecfc1f54625a90d0d170f5bc0c1d45d9070508396976d65ba2211641ad45d8b0a0627410a3338c640c634583199d076b879114348786386d4c418830e25ba2c9a27d7620d0d43c37a4b0531d0c21c838287320d3e1f4c713a39112dc8193731a5e51cb7a197350e235d26a5b8b751e0a2871988c963b27)
(br 86
(k 7 10 0x254538fa49ca143839a9cfb4ac343ec7b4a87307153a0d3eb912747d4e3e87d29d22ab23e85881a26589f5099a90b44c5ac9e228f08325485a3c9ba8e9618c47ea31326e47e1a8326e53a8e7208729e8f1347ce62329a9dc8727e42d358fa9e0626a8fa9c8fa22b520b6508328d4e0e56b0f13e53d1e4e81)
(br 62
(k 8 11 0x49d0b0919ac4c29e6a5bc3c538915b84d96e8b25562730838c8839693221e79cb479add3640c9ba0c8990344e72732328fbcd4e47d132824de5b391378ca3ef323e516320c751968a79ec3d46812268f8b51413aa8e722d489a06b78ea3c79a1e2a30f9690f8e851954418f353a6e3e27b392bb1d0812dd6a28c9b22c83b5c3e4f0d122246721df1312531c7422d030f93891399270aa3190f9394f3512d87a049388187ade06ab)
(k 8 13 0x11f24223e326d4f51d08f286a623ca11371f9bcb48992d879398f8418e6b12845896e4d93c3416f1936a7a47e5a47c5d9072786886ac4b745d3c9b87325a818f93911651c9c799053be267386a9c9b97228c9f4788f2e5421b51d08139a17378fc943ba8e53896c3ca9a2681cbd6efb05bc665e4663e2e4b7445399391f21682c9440c645ba3e4bd378c840a7e4a4e4b751e4f4d36885a1e43d0193d14809278588187d4c459064890e409de254a1319013cd0f5bcde5a162952dc9386d5ba3e3a43c256a31d4b43cd3985c7c8783d90695a3828e594fa045b90295a88a39029f264418e69558c9e1ab5))))
(br 119
(br 136
(k 8 11 0x518bb4e6870b0a5d25553ea1a13e9d1323eaac59501a2d2d4621b5521b390b29296a51e8349116b909d2acb9aaa6687271439289929e422c49f9384cd0c49d325928420459939f55613e97a745ad0ca4a327d2868a2745907b4cd0c4ea857209f132b11327baac9e1b132428c898a7caa965323dc4e95b2115d8c89f4c8ad1f6932727a3e95b39558692c43cd1c4a9413ece44a85d4293a9f0fa50ab68a09d3f90a990e642a9c7e87527d3a8b5c8b10d20a7dd64e0ce59aed25634714e22c9942a8a51e4e9f2821cca353ab61b23)
(k 8 15 0x11907d89ce42e4ab172559d49d8985553993ace4e56f6581941067b3a8e4d64e9f868b980a6481a1a3dc86d5632132ab2e602a52268089f4845768e4f95b49868f70b39852786d55018cac4b18ad25a7d2330d9c81f5575d26aa9a6f2d14e7b87d4dcab2e672233375d8559732380d34465769d176535359cc3532203232025dc656226f251065dc649aa3296a4b0152c2c406462468194e9d908ad1bc86a2c27d02b508b29d5613e815a8ab0b549686814355a699c8254f6349033316e29ceb1316a4594f2308b91c0481a4627c7b4be67215c8b5156409b4408bb52899ce52b0d0b2509034dd2748c4e52a40cce1aad2664957648c4f963334beaa9d8c840ab49d48525099cde4b0b0b99992597c0c50c4e1305))
(br 129
(br 91
(k 7 11 0xf340a444761a40492951a0c751ea512f829e624f198ea744e84cc65094892a0fa869330f27ef340a8c8e8991f64cc750597a1e132850fa4ccbcee0fb97ce50f40aac9ca1e43c4ea44754041fa659890147a1b0b4c90113a86c3d6227e9d272869b60a0504b3194e9d41f6aea7632b11564c44fd2f98d253a6915b4e92a47a663a8b)
(br 147
(k 7 14 0x4e48ca02a523298a0209d98a1b65404aa9921e2ae02b1097d256213a9f43d321325ccd6024b50d28296a9a86a644797286a96730b13e5290227e321427527cad295611a4568b3a9f4d4b45a94e99ab6a6810569a54eab053a04a59e95ab926a34a170d9cc1450cde9a87118d4a1a4a48958cac40de952aa66c21bca72644a94a29c9591c653a22d1f0719cdcc52d0d5615d52ce452c661b1d)
(k 8 13 0x82932ab0a5828ab2963b191562ad3220247e3a8f52bf497a3e5249942487a3f194e91d4650f1398588379c7e1a105569624cc8ca520492a924ca12265fa23b3f23b0f8ca742c499296922653929b194a9970db3a1c436723c9255c882c96122b229452aae731d1418ea3e3c8ad5c92584cd4e22824f90e99202404c6a511f33a02b10b14193e27cee2829aa750d43bcc2b68256d3e58c1427c3a88f529dd3a3ed1f558ab27c47a544f8bb23d2a870ab13faea74ea772a8fb4945453a4ce1b3f31c763207921a9998898a8299262b18cc8c29632b08b515a98a3f194e91955c75fb570f25c84c96286c7c408b126b0d8fbcc569724ea1b051353a94a4c9562cf3f47e1b1d8c855c749fc8dfa172869028b08ca1b3940a8c408fa50a622468b26281b3c3c2653a4088322d721173986c7e16a7)))
(br 134
(br 136
(k 8 14 0x146a78cc2c4a996214f33b89f474b126cfdab90b3f49b5387729c9512af35bc8ca0939538f34756f131367e87dce41e5fa4cc86261dc8b11613c9f22d4e9b08b9095d9fadc1067722c9f2ed3227d72fd91d1c4e45aa7e864e53f27e4fd3321898ad2331d0c739039c655a59e72810a129672569354663a770613990a186729f99bdc429763f44d9fa610f39f84fd354fde5368512abb4c84f9164a94e9b9c85aa7c8b099aa9dc3b9164090aa75c84fa1c77102b914513e3bccde659d579ca549fa6647413f334092af33985d13427de65698672a78cc7c5ca0a8c9195687b42e722a285ce429cb516299b3c752a14e85853d5562830588d22553323466ba2a31999c751620b39034d24b94ea2c8c8cb9183cd24b989a9c349728c90a46562b50ce3c9132c56a48d0a0ca6717c834ea653f27)
(br 130
(k 8 13 0x1169d2149520422ca727c5b9450a3ecb91474d4b73d8269ed72514a87d94e9f1275a9f66d25485a4e615294116a569ec0c33393a7c4cc8b93c2c4cd0b27e4eb940893a0422d4e4fa1413f2730ab44da1693a94d3390ee45827ca29d0fe4395141a94da15a5d9338e9e6391393ce6e91a4e0e44190e3b8df57116a70de9a9ee665127e2ee66938f330ac52a48c39ccca99f615a7b27e6650c56cde17393cd0319)
(k 8 13 0x2130f15784a7c27e620fd4ea7e6a184bbb284e984852ee829911917709b289ac249ac653e0fd419795d9dc8c9fa464fdaba8e9fa0a942ec8b27e6226ea39fca3a1e5da6cabc9cb7a4820c9faba6cb70d245bf6120d69f26e2554e93ab419d2abb8cac427cbb58824f234aaed322944a8954c8f752aee321165bd3423ea75047bc65033523e47e329a8f7a0a96730b2322749f84853a56721f4855949d0a727c8ca54c221443aed3b354c885ce44e63e9bc64859138489d8ccd54a4c426cb79194190d244fc2415729ce72311faed352a2d49b274aed35031958bcc5042dd6ab11627905aadce62dd0a939a692214bb1365b94393c853224e99d449fa4e20c7f998fa4ad742675d938bb4ea642ba7d4593154450e4e296664fe475d4aac6322b4b52dc9906d1e68223351998b77da96731d)))
(br 144
(k 8 13 0x1535ca227509d82a044bd72a52c48884ec64b9829bc41632508b14463ea717617719589452e6222ed3914e50d397bc8d2f82a3afb1624050f79a22968b92a6bb7e880a673754e3a9910207340ae54a4e935428a19fa730fd8e9434ce2213b1926c3abf646f77d86d1371d091cd572fd0875d82f906fd93a75324e4f31e71911f39879ae54a43d1f42a6c7994791bf482905a989d898cb91c9d4e9f22223e3a23cb98291110136c1449cb7478630b2b755c750a424a3c44a396e7dc14349f71d0639a93623b235ba142aa5926434ae62282c9d3a8b)
(k 8 15 0x15a4e9452750eab8a2c8def1922289a1697a3e87880c8d0f47eaea39054464eb920a888414ee33d9d5713a2c96747bde333324e2ca325c91924eb94ea2c3cd025591f4e93147c39a748faac7208cc7de6810ad8faacf21e63ce466b1114650220d4b1f5ca9c40913559722c458a055a216919ac8f528811033112344ede591573de4689a3d3b0904daacb92e9190775c91f01368ab07780ae5fa215270bebb0be47898c9d06551065d88393bf53a99))))))
(br 80
(br 124
(br 78
(br 46
(k 7 13 0x2dd1949c7d9de21e7b22d4e215365152d0c73794f2741dac8c96e7d8a37790310ec320688a8d4e2153621c8ca3b054bc618c34b1de4da150316a53c9d073f11949cc318e93cdd06106614d88310a93c84ac96e45e8f2d7789326c474f6b77d98c5aa665389bd76424ac9790b0f26695a5e184b529e4e42a0e8a16efb29e7b1324e50e424261e26c41a86ef9689b2ddf6bb)
(k 8 13 0x1e6a72ec5d93629cbb3dd1c20d4e49d3620d766f12f93a4c3f8913d86d49adc49d033d88f29d861d488a3c7b5d849d032eca27b5b9030558baec4dcfb5eadc9984beb64bd6ba5a8e471e697905a3d3d064f565584959551f2749a541fcda0b593c4c5bcdc5bbbcc624f1d4588b9de6f29cea20c2dca79fa5e8b8931de6f20e4f051139396e49d4f0f1de08f054364e4996f375ea8c1bc61d2ca224b2716b13349474bc89c46be30c930efac92649e232b10d7789389d1c53bce6630cc70b23ac9d030f343eb243e22a39850623231a0c2d64e5ba3c92a6ca71199991916f37aec4e3a87))
(br 128
(k 7 11 0x21c242ef4ca8c5ea6c85a4ea70a34cadc5b85530c8524e5bad63a30c9528d1113793a4cda4dd5a8f0b52226b29a95368b72ed6b30c4d8ef20d4e8514e24e5ab52eae49b94e5b9de898f224e6f2de0a1dea33e9271f4c356aac4b4a5a4b374be16818933cd6b12622283a1a3c92911a1a6cef16b41926a79382596b2ea0d0308fa5a42c312f8ca4e3e232a723228b2749ad626c7)
(br 158
(k 8 12 0x51c4da17111bcb724e5ad11558209b57228f2742d8e750b79b8af30ca726c53add7242c7da6cb7639745b8bb21ec33ec5dc2c538bb7dadc3791653c9e1a49cbb2dc539f649e0a619d51e06f8bc2c1fc8b49c9c37add729516e50d0b07dce6568eadc96a1f278690349cb755849e8e499d493974b7639f414e45bce4e16f3743c879f68596ebb11653a1e9bc9e1a44d1f0b736cdc4f906a591321644d6f379c93d0314e2dcf39bc9d8ebd)
(k 8 13 0x4b5e613949e2249a8c254de32c1513868872dc368ef8691156482c9cb78ead447d0b969658e92d4e61a95478479134145d41926b5037d161a96a55724351d0ef4391949d2649c273059397506b51194996e7d13624f054589badd274988294389a5e9b25eef20b2741af58e6105d518889b51d08e7d9279bab51e3bd450da3e9bc5691329e4e930fa44d5a20d1328ddf115582ecc3a5a5e89a12ae9b45649351c8e4f8bb2d5c851df655c4c5395644d272711e89c2c42d864151341bbd8e75))))
(br 94
(br 99
(k 8 15 0x11742d2109318683a5c444de3a217373ee6216efb9084da4c4dade8249c498c74b16efb88a248e8ef16efb8887dc444be6e7dc4c89a0a69ae80f31141513959e74116e4dc7444d054050669043c45dec3a5877a0e07591f644c97a4e6e4190b3cc4993641cbc5bbec438fe4590705308ef2de070908397877a0e261df1142e96434a090713061999867996e26cb789c744583fa6d4a5bc2e6e216a711d5bc4c4bd0eef061998871fe1245a6c4d834bcd2f9392f77a0e0b39)
(k 8 12 0x24f0f24ef30b74487b4caec49de613689265772107b30c69ac9330107b22cf353946778610c30f404f34d89b14648d21799fd77092420c2a324629cfb818895dcf47b97693c442262226ebb79c86d226e2256ef38491316b93828d4f27afc1449e0a8e8a0c151d5bc3c1fde622e168e85d90705474de529411413fbcd0b4756f379cc345da062ee420a72de069388326d770521e858ef618ef81a1c49c3ccdebb4d91340c9b0694daed6f2109b21edea58a70c245a6e4e1de9398c318de9b106899de7b5dc451226ca0a4ab7106798f3858879e73710e3dcaca2a4b135b9de6107b5bc0c1ec775b9de1dd363bd0b41aee129d))
(br 136
(br 134
(k 7 10 0x919f6611364c5de7d8611df2734a242268544a648f93f9583da750a4f5510f69d5d81ee0a9d93ae495829cba899f88e9e6950f399c14f73089f9338bc14f75d85452b2b20a7ba7c267514a8a353c764f192262651257c3bca72ea8c9389b99bde324ad13151117333d94f0f653ccc894fc9e0a06331c319369f7bccca39474d9475bc4df739)
(br 99
(k 8 12 0x8e8da5ba4c4788720ddec30274299d55713ae89d1de1d626ad9089ca4e791def71061093a87544d75571336d0413a1b4ad9cc9e5613997a6c97adc2ba6d2b673278992f0d220e5f13256c377c1456852c8ec9ea244c8995b2b9caba6d528a595193a726d0ee097d2e5677499163bd170c38ecfd069522630c4f9873f958f350e4e274890ee27c6344d0661998459ac61926559dc618c28397d74bb191564789f2aca5a18a5083aea729f8c889c74899a456a7ca54d96e25586fb)
(k 8 12 0xa72dd278ca540ba8989f5d2ed273684ec640db5d276327713f272dd2ab9095d763229e4e24e6d2264652756aac49cdab94f89d24e22727466ba4650f2ba5dbeea2b94ac5c56814e758e89ea6cba26d2756a7d5616efb0ea2ecf5721ecc322d3b210d23a8af914349b55a18630e42ad0c350d13909211326188553ce6465064e4042ea243794e75a29b55625429a75899860eb5d919b5721ec97a56c32162e5193d884a32832ed865d2122ed72750bb57e4249cbb369a53aef)))
(br 130
(br 134
(k 7 12 0x1ecba3ccd29d08e906798c29d1c8952464991d93849d4543504b0cfe0612a7b5da74a20ef819773349c79cdd4b1916a3692a42a7a3094718e9309b49d26ad3484dbecb5b0c5ca54b596e51d6b5c512852e8b742c7dc752b1165a94f2711ea7885c65279ba261a4859e54f512164dc4dc4c45a9c9ba268fa89854b39)
(br 78
(k 7 12 0x819df592542edde3bc3d8ee3be0669ac89394e5b9de7b30c254ef3d9865d08b81976695cc84565278b94518759959e645cc35d8859874f2bb23819254bc91b0dde11d4a92b3ceba612aa554f39991da19599fc0cba1170307b30e565dbbcc70c381977210f661a3a798c324c831ed769528c6481841c0d8e174b77785bb1c5bbbc7787b5056f033685bc0c61a8e97bbe4309)
(k 8 15 0x9508b529b4207194a8ef2ae4e64f03233170d242cc33ad644f8ea34c8c930eab72428189f3bc6140e321853d848ef40cd2a536917184852472723285c0c48433b0e4630d4aef56a3c84a3215a2ea7e4224b272325bbec8ca13131212e8b7464daa78185c480d3672851419ca12212754054a6d0564ba898487bcbd3710b1748d86ad77aac12795ce501203194853e215de2561eddf390a5cae8a93a73194852ab912a44d1d4850915d5a8832024bea31d4ac642d65e8c93320e4e42c5a88b85c9e7a15e4bd0620d2b1396899cdc99c4c5bbee3b392e840e268e89b3bd1d0ea26d4b132c9374744d96b1334ce41d6262947527a0630c244996e1e64fa3a614054b193687530c41c5c61bbc4f9564dd1c43893ce519485065d04e4da614d88c9de8f61a955ac7)))
(br 142
(k 8 14 0x2262ba619d4fb4ac642ba61c6493a652b0109922e6e7d84ca5627211ee4aa420c33aa5633170b749cde14b192de262ddf6b0c0c166064a844ca7819a64230c5dbec52cbb61c5c2c9515652b038ca748596e8c9272867d8a3d0e269f9092751cb747c9ca324856efb23245d2f0a79cd1d6f1381aac3cc5bc0d21348f714344c85320b755c4d0f26644cc251c89add133714a51cf73f847bdd360d33d226895bbee7212aa33de330d0b7ab93744de63cca53c8b7405213490b2dc90a9481a0240e4269ac85296f3740ca1a3e1d4b72966f0b0a51d68226d0b282b79bc4c44e8e528a54d8a3c4d6efb9c835a544a8accdca744c4598695ae98461c0632c7)
(k 8 13 0x119485651d422753448ab3acb42adde7d1ee90acb0d0958c8173398c96e9580a060b99cc4c2e52b017780db23539012ed6eef859090bb43d2b198b88ca561b4d089c2d8e4f493a270b86877c8c779394b58f0b808c711334a5eb7044e733763c2cef848919e69f42cc31e62558640c80bbcc785d2c8b8f345d3e3be17132a29caba30e2e30d5d49dde2023963cbe3217263c4d03137186aecb58f0b20642d8e4ac81c8e7a40cef1de81c2e4b01103859de15d9ca5b0b63c244dcc7ae818d8643e1679cb52a45c8ba3c79b1c31cef30824cc32b18ef3aecbc3bea256a5a31cf3aec2cdb1917227c81cbc63bce5a45cab31d5b21ac8465473dcdab916f033bc5386d7781acf744cda10f1f44ebb3963c2c859de576321b4f246485cf5ef172ca9e93d2b4968c71e55b2f8bc840f79cc2ea29ec3682a5))))))
(br 85
(br 83
(br 88
(k 8 11 0x49c730cf031f23e64e26a8cd5cfd81891c0dde8b0ce49d1619d22c70d24d85f488fd55c911f20bf578ba6ce624e81a3cce04d15622732458e20d0319c26c71409cd3ead1065ad57445221f29108386a2434bbc4769248e1a7145847c9c914f8fd0f93e9fa9123232a7c81c3d02b52263e6d6478793e509ab843eaf493e490889a7c89b1e22559387926463c0423d3e45c2437ab247d0f9abe427d1e47d0d21e717cd5c7ca1a63c46161358586930c63c4e23412423e64f05112a488b29c8dde85)
(br 130
(k 8 11 0x11749ca7c0c48bbc42933223273da7c9b82149db59a64ec715a49d033bd122249d1123cab66a47431c8e4dab49d908ad20627d0b419274650b99974569e503311279091310a3cc9df215785a141b6aa56a3b278b96f1f254e7327272408814f9552c339368338b70b56d3e0645d5752c3e46936939404f32777a3c44d37639f28ba323e5035bbec529021a487a05f216a56a044467a855c888cf4879114fad424e81d4506a509b23ea2ad3c9331de5bc0c81c6489a46998ad2269f93c451224c8110b28eb5c9e7a8510223cf2ad09b42cda12647d44e242c9aa513e5b9164d4b78790f5a92742cef56a26730d)
(k 8 13 0xa510d9cc749a8fd8b885a15398689cc8ddf1121a7d8e247d367789b3bcfaf906d23e818190b475116390145d0b13985cd423f4142d062048f91827a0d871177d2c9a8fb3bc9bbf54a1325954130d4afd8b90d3ec9b9377dbf63a134fb55410249c7ed6ad1e5f248c77a3c13dde93c345689e26e1f1f1177e96efb88c84869fa448fa3a93a45c754069a1dca0bbca9a9a10d5b93e83171de63c2d4a282ef0e63391e9f125a08991ec8f4fc5c7798e4fa0227cc73be730b9a82df198ba3ca3adc51d0d5b9dca391e9f31e3a1dc50503171398592713e82ef23e3d91f51c9e3bd0a10a671ec8f93a7c24e49cf341b5b1e2226a8596e850e25b9f4ef09f389dead085ccd0a81a4e215278881ed5a3ea6c9bc2cef9c9e41de5a9b49ca4f0d27293a6eadb5849d379ea02855b93df313)))
(br 77
(br 124
(k 6 9 0x912744056e8511d89a0a16ea1bee7a16e99809090a697c5c4e6ca4dc40cbea2fb5693c398fb1f50142888c5c88bed5a7909e1f497a5a88ab62e0c6409f64eb1)
(k 8 12 0xb12949d2143e9094653a910fa7dc3c0f67f2e8f21f7651f7512788f2267f58ab49396e9c8b149cf72a22c5272fc5d5a45e1e44c87c8c3ed5b1104f528d24e4f24cc748c97226efb9cc14ef0d1058487ba1a8bc448bc15f622f133dc7b87b89a2447e1f014c8b1163091624bdee51e1a4bc58d062efb56a7c7b92f04294c9f17b190b14a588912b60b17a98536331722e8ccd43e90d1f5325894b4125e93a724f50d294ad0f2589f683111198ba1305898532827d26456a02490ad1f67226539404a52b49f251323dcfa1f602b791bbc8989f2b616272fb24c10b137dade3a09d2b682531218f88ed1e261e44297666fb88892a14a09f4b2aa2ad4054a2331713b0928e55d47998ad425399bbee0ac7))
(br 92
(k 8 13 0x88a0a1f7114153f2109f8980f3515693f13478569771942c8884d49e815694afd8f8b715a5dc644852f88bf5f7170798f88f898fd4c8232fd8f9dc8f528b50b7465433b91f132325bbee0b0305051313282f74c93d2ae55e831711f0b5291f1f72109f99bdc59c5a94b512de831388881112ad11e8508f20d16a582c3440a0a3ec9ea1b131067d91f054291f2869bbec4ddf647c140ce831dd264887547c4d5af9105378f71dd323dc7927a80c151e2644c83940a7c176222865d829f2915a8b53e5050fe399ee30cf2810f65aa4410a75828b5222c33c88496b117ba3d5a21a809dc8288f9de028b0f7368428daf780a3d4aef)
(br 119
(k 8 13 0x939ee2c5114148e45d0524f112fa8c8c9090ff1958816587194260a1251032fa5a4eb50d243512424c32cc144ed7693c662249d2d2044b6c7357ca749687b50e0a28cb1a08591627cc351f848f920a850be815a888cbca30858bc1486bdd869f18e238899ec7328c830899ec7328cb3550e641c7e2e4142fbe482902205f2835a82ec4484a2252509a0941207358cac45192758be4fa910a31868490252c2c9cc8e6e2836f55c18d62852829a94b4ee22bb8b9113e501111519014e60b2529252519aa81a5477344ea317102b5938368eb19139918a5c44a58ca0b2520b092d5ee8f)
(br 125
(k 7 10 0x7ea332f4dc273058c9faf713b5048fc45fa244732ee33171059c9054448895182ce6862c5117e91711199bde330d11e475053388cc748cc14ef032324e519107592963a4e499c660a47d3323325266a1c4e22c722e20717979399b823cff37a188f24499c4427a044ed2f27a4e32f9)
(k 8 12 0x16a61cc5431f4414ef0d0ee40926f924e50c7c9f522c70b58190309e3f51933c5d0209f1749cc34f89a9f32f1f288c84274918c9fab1639190f92949f211e4ef1f0c78f8a89f31786850d3ec73e50d5a9171f3030f948b1cfa0f72720b031269bbe49f111244506a2937c8499651f0f993c35021ec93d053f171021f2395053a47c7d16b4348b1cbe2065461a545f2930fea191f436125aa7c349ee4d45ac44ba9d3bc4c47c7ba0a58cdc939ee42562a8c4e1a4dc2edfa85a4e2962268311a8a33138b82c63f572265ac9c928fd1631989c5e060b1abc7c42c97d46271705ac468616b0189c9c8590b9c9012c50a4d4811626393cddf28f))))))
(br 90
(br 92
(br 124
(k 7 12 0x2544f92627c7d92d5363e934a89f0c663a4d225d0f64191e49a643592ab294b15e498fb4f86b47cbcae92b4de9b13a8a0443492a5aa6c7c568ad274a6c35071349823c4c0da4e91e26834f89541419d272b09356c051e2054f271134f8af24e9f418ad4051e0d6810f615193bcd031353c2c2051e53844d2f2d9cd3eef)
(k 8 14 0x42c3dd1e4fbbc45dfa85891a7ddf4d2162173d80896aba6d1e6818c93d42cef12b3cea31923263a1a11ec785ce69a49c81a1b193bc4363277c5c878979ac8b21a830d68f4fc2e82a513e254633b94e23e4793e959389d296ad1ee4a92b2ed7444d1f271134792352e3e2ab2f7dbf62e08389c9c24c81538a547889a3e1647dfb4b13a4a87b4884ac7d2623d4a15b5115a8940c64398f6528ad409fafb638fb48c3f6473d12385c4cf749e1a12b5292315a95d2d868f06b91a26a702dc7ce62cf3991a7ddf111234f95d4344f841a7ca723e0620cb2a7a8f638a998e45a9c4198e9f86ce44f98f0193831e7280a3c1ad3940a1aa7858b39f69504fd0cfb0c730a3d5a8108940c3632294a714a8b11e0b3233992345a7ddf05))
(br 101
(k 8 13 0x12320695c144e60a91c34a4852c36731d2222c4a5963118b858a744e50191a3e0627482a1e88a0254d3723a91d8672a3292102f39ca9d7a41491ac424c388b2a582ce51186c9c4090547553276624451e23b0524e1c6bab11f64753223d629525a4e91e27496bee1e1466315efb56a062e3cc2c4a58ea3c3cd4a43cf358a3a49e0a9d8184b61e56a04808958ea3c8e90fa1cddf23e424f1195a1e79a3ab115d546669b91d204b193c145292b49e9a82a228ebde1b1915d5892a4091714a2553b1d818b10fb4666691a4f1186884c8d174444ec757afd10d4c882c354a4e848e1a99232829234ae229d43840cac95cdd274349bbe4958b12034b93c444e84ed56562055b1710d3390d43c8d46272812229922248882c251195a02a50a58ba2244522425119585754993c8e02b111945d1195be51eef)
(br 83
(br 124
(k 8 13 0x43c446f0f23ea4c639744892ab108fa23278789d2b54d4465607da8c9d3747de6811278985b43ece232f34066e3cd13226c78f86f20d374789f2b489a0c9bbce1a26f2d49c93bcc40a6f251053792d4652511f39906f34e5036b2729294d4948f9b879cde3f5924e8698f1123c2c0df2720b3311f13398b121b050a0c9c40ce6d627c9ca051f134192b1111be5680c9c435033951bbc45c9cc4cfb928869f70f0b148c5e5a3ec7d27449a3d0d9584ac3423e0a6f1133e92b44e1b0f9394d4e44790a44cfb01226911023e88149881358b3c9d133995545bce6eb7)
(br 94
(k 8 11 0x22c42e928110f475469d12331dfa24695a0dde31c63a1b499391113eef09f918c78ebf422d06445234fa1f27989e47796e49cb7ab90b475fa24e2c5fa73216c7808831cc3cce63dc4c10727638f386bf4ef1263cce6b788a2420c9328cf34093a27d013cce63be0709095225de44d052dc9194a5bc2e6e3cc4ade6b73bc20ddea98f39bc2d020b751a0a6920a77937859e44750b9ea261bcf382a261a4144a91245c2c41bbd8f39)
(br 88
(k 8 12 0x938b7818466baa4c8dde8f11942488d251e9f0e623a799ce329510f45d0b4448196e77c244465647de7192e877c4440d6e77c24a6a2245d03879e7193e841cddfa81232828a6a7d0185855d2b198e9172331d7e88ca4e5d089c652b1d106fd8891d3f5192221aca5206332779b1c828fd3bd2788887d351d16e77a4f11a48fd13e5bc8c5bbce1214a8b2221c6469f123a6a232b43c0f4e2254c31d08129523aea1e1175d9bbce330d)
(br 130
(k 7 12 0x1192dc8f07b27e328126242e1228afb23c4e8fb23d5a818cc5c4c6168c8b715b0b0ad40c651e103194ec0c2269bce440c2616244fb116a50da4e8fb1cc8356a0632c70da4a9026384ea066229456a051eef22224f114487114b0b3bc8588b77951389a47786f3cd02899c8419c44cea22f81bea72740d3342e721be565450b79a06330d)
(k 8 12 0xc716f0d021f4540c64fd2de2e1a484a7c48d3e2b49f3489f13a52e7a831134192747d2351ab50345778692043be922b5027923e24cf34087b1fa93a58fd7da54419193f526107192174b3ed03136390b3bd2728279a247dce499a467992b3cd47192724cd0b49cef0919cd12b78993948c8b3bd466986c44819de13a40c0c41bbcc7a5818f01a4a1a79206638b742e1b3916e7788191f639ae17099e85bc745850947a7cef1e642d06811de5ba4e848b742e730d1227991e1f4fd49b1e26a5)))))
(br 86
(k 8 15 0x24c9f2b2c709f04195e957da05270419763293a748ca3e2e0d2a313e246a5b0d1e1a411e9691a0547457787da3e79a243cc23c7cfb4a9de7bc644993e519a61a12a8124e24e7ea0e3e899de87113359130f24ad1340c650620df69f061418fb0f34b61a3d8f110819c886a0c8f1464f91e20c8f63ce64e13986a0c40a3e1618e9511e8b8fb8188f3ee1a59c4fc944993e5f95a063210d43a8c4e6864653986a7c28d028f77c143589d205462024ec4d264dd0d31d062969ba4c81478638874e9742e8b248a4c4dc9593c7349ea221ca34e89b92b4dc9e39879a4e4f5110e51a74c6818c8af28c40a7c9385195e819ba0c31e224dd028f85847b0c4348f3990d41a7c4383924e9d40a8ddef9)
(k 7 12 0x10d45d0b047adcc785ce491a571940445c459132398a32b10a30e6564f29f91839c8e021868590128c9f39c8e72bd0b728d1280847aba9d435018c88110263a1abd24640a7e73050834048ca7e8a09991a329f868c311958a0d8f111274e97a86a9a13b4b20337928a320c8ca7d01a2840a8cb724e86a7c5bc065a10b96a0496a3c96c3672f9)))))
(br 125
(br 77
(br 124
(k 7 11 0x2e44dce6b12dc9c8a739a442c53abb14e5885dc352a434266a74f9773d428639ec8994e86aca8114eb1569e45b84a88589adcb9878b92c4b70ba5ba14588b1a39cd221cc266733da14bd4f9172d6a1d1c8b842d0e1e89add766514344e1a5c9412870d0959f8c6b904fb595c25f51569de6e25f6b2274b25f518b8854e49fa6e89dad4e1022f6229ba8f43111428f24dcafa8f33829ed8e83)
(br 130
(k 8 11 0xb9116a51724363a951094e8e6bd073274b94a97a9109126e895eaec40972515518b91d13e40962a8ab642254444f6125024e6a2ad2958e21427d2a27d4a4cc4f9035156ce45694a4aaee1a790b74a89d5c8b1488952f49797a2c48ca126152d7444a12854f89f14a5ba541ef43494b744af576651374093a13ef75c93728e4aeae9bc257a2beb2aa3370f697858ab4aea7686f79093715a2b57255d4b4ec662e2b4a52aea1a24958f790ae453a2e50def191ee9b91da3ce61a272494c2b6937a89212049fc4547999ed8e83)
(br 136
(k 8 12 0x163170a2329122c458a5f178ca549787b9bd620cab18486f19512bd05d4f8bb4a93a568a727cbb0818cab62e274990a741976895ed142dc2b53ef79084ad7497bf44bd2a3cab44bd2a9d8bae42261e52a9f2b6ce48d13538794f491a66b1099a73431ecee5bc4e8e27a3f563234ae2e07920d3f90c4c1dd061dd5a1ec8f4fccdef0d12a2dd2210a631ed3e11d4f53e851023d9134cea2ad25699a7aa53c88109f18d12bd13a2665d428f22e4bd4a846666ad7b9ed06c7)
(k 8 12 0x294b112a588a5162957bc644f5653dd4a1ee732ed63210b75d89e8f34152884cdd47176b758c342ecca177218685baec90a5e58a0c4f9766584af40ca955e841d45622c4278e6504655da5ebd15a26ebd26eb10895e94b41ae8830f2ada589baf576fd908a59769512a4e8a5cac1e6a72fb2a9456841d953a8694d26365a9ac6331722e5e9174787baf44a97b494653a2c45bbdc7b9e52121e4cdef1928e4f54a5bce61a2b2ad2f4b72aea1a958f1d))))
(br 91
(k 5 8 0x47440be61e4347c9968f0307c9630f21b4781a2c9309541646206951113e52a40e4282a2ccab9)
(br 126
(k 8 12 0x56867539ccbb17651c612ed4a2ed4715a4fa9d630d12152886a9d630321a4dcf729e4226ecb28232a9e12bd09f2b4bb5289d29c95029ce75941ab5624dc63a7ccb0733cab57a1065da9416540a0d5a5dac6331714a5794745d3e1cc830f24a9130e6795ed14232b141c34618e62249d41b1d4e2448fa5e2a295274e69f5c9210958c94b5cc5c58c3490a62c721a6391e28697a7c3aa3ce60c347b1e9679569214349ec5d771115a538f71494654b1714f034789514ebd177212928cc0d3a14a8f28e88a0c448b14643da25061874b28f033ca9d8f1d)
(br 140
(br 83
(k 7 11 0xa6c5c4ae9a43646b113a86c741024aab4126ada8c34399063d9869d9fc14498e616333ae849ab4474de9511eb127606f908ea0b03369112c488a753e13b112c58e2c49d409232c49cc1430e5630e1e9cc4423cdf1d4a954475113e63e2c44096248d0627d26273513dc1499a2691c44398f649ad61cc93a9be67e2c4a527452e2252b1ca493f16f95d2d06811033d92639a543d87ccfd4b4191d399b62e47)
(k 8 14 0x1ee266f786abc2ee1a1770d7bac43dd1d47896c5c99bde1aa522e7b881a7cf7589053dc4f9265051d2c507175da748288324e5e22e837c91f222c74f84352b7b95d8bd954a186638e65dc44127174abe43dcc7958c71ee63a0d3e09341a549f5dc153ab9040a44528c340a555e32c515868122eb91cc3d83da77113e686c74f89f2c44f92a7518681479034343bbe4256ba8189327c4f89d49be4a52ba81b0893294478b949be45ca8a95206964bd2128a958f8206c28f11f0d58c5cae8a52c52a4083d9865893f0590858d74a59629529658a062e2570547427e671186bdc4a89f7c8f9588912545d0ba9f2c6225348ba5626725aec442451f0511e13d3ef940b1d06ad))
(k 8 12 0x6f86be52aaf09ba1af94452a4eac44e89d7cae42730d31e3a21b398290d11ec788882d8497a1ab0c5c49cdc47b1df247463c14f9113416728121a4788f63c44f2ad13982a220b92b60b3709f8889f82bde4214a9193982cdc32cb94f8a52657609f3cc45059cd1c9c89f88bde1a08f9bac4b90bb3cab5f215af914a4e941095309e55b1163921434819398695a378f31d2463de4227cadac83dd3ead9c81069f7bc85730513a2e53e20c4858e9f56be4e343)))))
(br 130
(br 65
(br 134
(br 83
(k 7 12 0x6921ef34851121e40c88c9ea2ad2944f97a3bef243de64ad1304fc4ea245c9ca392789bbe2289045c9e22b910a1e54a09b3d8814d56b8592742d0329e49ed71318f3334d455a2f487ab513391022e8da4cc2c49f93d6c2066693d3d37a8849e2245974814e88b1173bd4f99a4e9bd454b191390b133951389513c8bcd44db2756889d1c7318f274e879a6c55d3999bbc4fc2d0af9)
(k 8 16 0x9b13677b2c56936892e44d9de3bc77a6d125cc444a93a1ec9d06d3dab52640881274a8a556226e99d454b191622bc9d2d69ba38a34092749be48889f2549d112bd0a8c453e448d2adb48a2aa2b11629d0be24c81a8ab63217a9f13e24c1a4da9fa8ab6721264f903195c84d93e851475da7211e9f93a544d89314749ed25d5ca75f22542a29f88ab426cef1375188a24b913e5885f22240927514e9452669bd455b190934293a12d77d5c409634d4abe62e610579627ca54a88b18ca95962ec589764a94b1912a52ce44ebe53606145cf94da54a523288a827ca75726f13e18e7ca7419cc723e3249c857ca55621129b5e83cce5192824eae54a8b21e6393332dee28b193bc466b6cb8b83e5629529aa8a7247926ad1195c9f29d1518c9519ca966ec3))
(br 71
(k 8 13 0x2e4f9938f926e8b1f29f8586d10b9a893a2739b5be5dea70815184593761a2ef958a548b91911345e7b097788ba2c4f612ef9b90142d72a50c3588b11ecc35d9030a24f9631716252a2cc36588b31d4e27d1942c4f916cb0a536853904659c66a2cbbe122ec43a9df21353ab1c1cd21208b229c8b388c29f3e44ae3227df222e61aed2b3aa55729d127819377c840c64f91a509778466569512b93a049baaeef8b87f18c84bbd8e1724fcac2e64f031721030b8484f9629520633171138890218e6ac71339c8219d4b1206321633520612ef3088127cc73e4a58818193e4ddf30b09cc2cda1d4813c95558525349617cbbd4e27d1726ac726e8bbe4968a5c5d23b09357cbbd86ad)
(br 152
(k 8 13 0xef999860e65da5a894662e9522e4f84dc5c232cb26e2e6108cdbe2ea740ab429cce3091629e7226cef848ef24e8ba6c3bcf244a9ce6bd14e77877a2ea32c52a30c184a740c5d5a1cd4b2ec5391642e7e77ce48589b2456226c85a9d13095ecdc475355392a26c9c8ef3ca9d7a26c425194f8814d9844fb0c206324da9d5ac70bb4a93e28cb7a9d0218623aec9388ea75e84762e952b4a715a1248b986bb4a921539d40e642256119852ab1162798615694e818c863ac4979863193e458ea1172f58c844d8615687b27d0b53a0426e95d2cbb4d92577af61228cbb1025d9095e9629b0ea4f96f4dd622c5765eb2cb29d)
(k 8 13 0xcb3bc5e90277a9c5294e29d5ab90c3568ab9e72744d4ec704da257a5685295aef1239caf456be411784a95de7c8893e57a659b8bd1df090cb30ca7778a74fc644bdde9b822e5f1917a4d6121626122e336f4dd96594e8bd242348ef7c97a4ea9c5388bad65d2128ccd495c448ead63853a2e29d177ca6c4fa94232a73aa6a7cab44d53e63890c9c32d3f352ca757355081568de49d1627d861626f30c4a89b52a2c908819caf430d5a0c261ab672ef14630d5af99b89f2f44f91661bbc3791661c846197630c8b909274f92781c642c9370a3ad7273791d3630d5af94e89b1869f0de4f89f61916a513626a9f3089f61ab48182e8debb7c8f9618a5458c34fa757343))))
(br 55
(br 83
(k 8 14 0x63a947c8c73ca54bd1724e89d368930b94e64e77a149d63879274895ed544e58e18f1d073a287313677d4c8bcde5a8ea246395327279c2d02794a8c7232951363991951a053a2728104d40c24338e624ef34ea2412a44bce4e779e57b3127265a562030b2ddf24091d20680a3a959e4a993985a2e8184e9c4b795be52a45c80c9c938c385cdc24e4e8ccad8e1393e50ac71f295274575194f67248e021f2c3959b5de8f256ad893ce47c96f2b338892e461aa6f918656e06214bca5467a9ce61e16e7ccad0f11d4adf20c3450c35d274a58c88529485a54899ccdde70d)
(k 8 15 0x80b0c3e50161ac440d16b72721cc9d1f28f434daa304ad0143516ef18e868c73be0295a3d4a50cb71165dbbc30e568f4eae45790f3cc9a3ce8a204b72bcb13e496a3b319b899d0d7222e2debb2b43c2e666f3868809633712b2b45c58a025dbbcae92b4de7251d3726f33799770d5289543450e3a1f258984319464c543496a649c9e56591254de2e13f95c652a28dde50df217572912ba3e64e28e4666f5d86bcc0ef437c88f77aed3a5149d11716f2398bbc2730f12523c9ea6a2d0c9c8275762ed13214e4f9a1939162ad8ef99c2663370b27995b4dcef5d8f37c8894ce730d5ea6c1e644a6d7a43c87c344ac4e5870f9b8f911f1d8ba8c4097222ef986abc4763243c4751f177cac52a1de466873709b45ae42ae1666f2b7788cc762e8f1215c95143e723dd172c47ba2e3ce6f518cc354acb))
(br 83
(k 8 12 0xb91b41ed364f51d49b1c44af42b6424dd2a4d49526aad6383be17390f627cef27279c2e5a95119238f343d36ad40885a4ef310263ce57b310779d52a56849c9d235e890a541d66a49be479af66e22249d267b10b6192b49e075723285935444a50aa5ea4e4ef36397215af94e456ae444d0348cf356c6442e7224ef348e333112d89a5615f9c9e6479390b3be4642e1f79409ac20501859de40440bbe5a8e88cd351109bc2e5a42cef9ece449c0449d271d4a91740d2310291cdc61cac9a89ca8d030b0f6399194ac8e2d87591bbd5a8f226474ad51e0612b4cdf31313e2f5262f48992665a7c6727af9192a3392329cbce6e5a52d27b114845a6ce908a5256321de4da7e223319679a2e464e44994a5e94627d21102498931eed7392ac9c7c8f993840de56b9ca6e1f0d)
(k 8 13 0x9f1193bae44a90d11986ab42b672b94fbbc21aaf4a9262b4b91455453993c353ecb0932553e31c44d0d2590291840a6a7b1ce32ef56a3c2b502172ad9a92a08147ab5de226206328888198ab58e0852b4a5b4c442055a52c642e4afb392a1792faa2815694b39869f29b10d8988c9dd72073569729f036c355aa3778a312a5697206330a548586a7c2e53e9365856b1c464f99b9722958e5912a31d5b310f94291148d0f9389f2c4a55dc353619677a7c919469526a77a228c8ef4dea248cb12049b9eca6ad47c5c255de2545193ebd26e77a959621a2055e8513731cb20772ccce1aa54da2c294ad5c85293e951372c91127323a1ab5de2b45194a56cdc55d174fae5962e424e6ea32c44665648e6e45c9ccac9b963354452377ab51ec3))))
(br 135
(br 65
(br 92
(k 7 11 0xa18a730e3ead12aa6889cd53a9913e8b90b13e85c954108ec3a18f32070b8fa94555961ae5613a8b27e86137218fc446589b29cba30d2a24c950bb4ab0c89a9d5a186226a730e3e5d4ebe427d4e6192a2549d4c853a7cc35054a49c4eaec93c4df30d)
(br 134
(k 7 11 0xf33e42c69a9bc5c9ac2447d37909eec322e8e9f25051d9083e502a32749ca12a59e87ca333749c9389d254a58cc5d62233177bb2c919f23e49188579c847c9474cc4cf7a083e4b19bbcd23848b12473d13553656f78ba6c4267a4e6262f4b148539226f99387cd8c51c93dadf3131472326e4dc27d1eb613e26f34d8f948445879a055a52ac632a7)
(k 8 14 0x4c54347c3e4c2af25ab129c28c8b9f2b14d8f9539f422698a3f414d91327e3cc7ca08f33153af427e95d04795e893cc62e03ec5cc331cad1350c539871f9aab452885a2e61a948bac52a0fa9b28c3ea9df21868b83d2ee125d224a18f93eb2c49e623ea9d7a26a506428493942616bd2322c4a398c5c618a3136b129cfa4b461a4f3556be503370fa27cbb618409f44f90258a6e3ec5c5db0e32214bb27e121762ee3ec31467d7c849d172102ba8d025296f4dd631724a8ba6e44861146bb84af445e4e42976f94d92524e4dc5cc310230d7a890bd3fa64214bb9ac240992054658c5cc2111204a551c5e4e5d91781c65963cca5a4e81a1c8e9e67cc4c26317408812660640df25ea8d4e9d)))
(k 8 12 0xf92f47cb2c2952a0ba857c8f342c79c9d7aa718614a56d0496a6e246ad98c5d36254bd0a327d86ad015e9523b0df28bcdd96485113e50b10b9693556c644d55b7924e9aa164b52a09ba2cd55a5ecc444642136ad9a89cc2d7a48535272f99bc7d4e811468b858bccf9162568814294b410f649cbb51899466af174d889a7a2b4b17995751e47411190de2baed2751a4717658f94e48ba3a28df3270b1205468195b2731f4dde7191468e913146ad7c858b2d2191919242206827ca145053540ce5e69b53c3430d3e4d91f4354e485354341c59627d4ec31968ca1b17065b0c9b56a5a9ea1b4152917196c327a56a9e22b9))
(br 82
(k 7 11 0x6d539169f0952c4e71706daa893c8e02ef12745888a5f557791708ba2c88bbeab6f6592113f1353a7450c61bce424bcad0e68f23b1f8b85352d23e170177cdc818751b6722066d808f795845c84226a74f9b6aa49cf7a188bcbc459868ba548bc863eb922e25a22ebb17399175d822ebb1d93849d37b2c8e422733303bb2e671d0ef9994d95c5c4dea29cc2def0d)
(br 86
(br 88
(k 7 10 0x2748f13639917308731ee6161a54212f745d1e86847de68691e7353a7c45d460bf174d87b85f8ba7c2fa6cc245cef3e49b3e88f6182e8733a827c7e77450e6279f33707a308734fc792ec354e8108997c25a3cc218c813e830935444f9a5a3d8652c3890220512731f42ea454ec7)
(k 8 12 0x9f26a4ac5c53a27031868bcdc1f5de29cc304747d3e614e8c35c84fcccc3868a8a769f1134fc5ca70614e91f4ab0d8e11347c5c184a747bbc3dd173094e9d14eb93ac4429d3e6188498489d754b40e2e859573dc77aae538ef7bc2e7230c89a9d3731de63dc53a4f2b1723dd13a2c5c23c61c7e8aef1333da1661c344d91e2991353823e3f4b2dab2abb2f3dd86c788a0428d0221d1e2545d12a931d451a062e21c9313a6325e4dd17518a8cde268113a40b1cfa5748baed21040c5ec223e9523e6e1028f63d2d860ea40a8c79c84aac4d4ef9))
(br 78
(k 8 12 0x444f91f240a6c4c95505993a7e222663acb1133dd3e1869513313186f78891f43489bcdf2b910d2aa79cd486c75113e50e1d4f922c7c9e68151888a3a8f0c788d5626a711712aef8893222e61a55f2bb18630c61c45764ac446568ba5488859aa9355dbbc9ba4e8bbe4554aba5f5d8b8f34764e8b4d8ef21a77a075721b372468e90d3be23271def702ca2c9faa830c4488b0d1e26c409cc9a9025f86c5d96b1)
(k 8 12 0x3e49907b42cf940a8c23dde24ea58e7377c85dbbc2ba2e1a434f34098eb113231e96204c78993723c45d2748eaa8e9e70d1037caae888f979a041df579a9e6c758a9c434f922e7ca6e750f99284f9f30d8ba0435a3e3e87ca2e579b9274dc4749b17216f786a654643449b1c434c23e9861ef0d889f2815781ee63d74fd889f3430c31875d8892d7c932445fb1f2223dd327cc35723f5012068bc742bcf3308f745ce62ed1f451862055e22e9b3991e42d1748d77370f92bb119f87f4795145cc30cbbe91647d763a7982c8fa49d173dcc31148d770d31d6295)))))))))))
(br 92
(br 136
(br 90
(br 119
(k 8 13 0x49986a189127cd73d2721cc4e51ec3a5a545d93e12e33a66731313e25c24d2e55a1458d3982a3e7a45439926914e889c6461d2dfa1327727c39a5c39831d2d868f06725e3e19c851cd1e9356cbc459564ecab3989f1ef4141455d2cc623cbb27c5693e5451eab899134bc40d045693a86c15272709731a26264ad32c638f937a3d2641463d2d872b11e127473dc42a9e7e4049f2464e08f9ec049f25e2067a917e93d274ada284092297a2cbf13a9513a7e95a79099459424f4911fa9f358ad27b0147bde2a1221429327ccf4749c9709f228da2b4fd40a9e7323)
(br 126
(k 7 10 0x65c8c9199689a5f5512f27e268f1224bc97a275d4f89ec8c4895b4b408c313f2329b194ac7c4a8959d8f72a2a5a56525565efb24e2972715a4f85d41cbe864641748141cbe261c4855742a8ce3c92f8ca04aea9a1067b106c324e96958f84fa729507b4aca5f6c708b3489f9384ccd293afc99bde322725f9ec4fccdf649cad2ecc31273ca7e470d)
(br 133
(k 6 10 0xa592f3dca513da5976928f06f52e7f1308f1ee971f0a8c9e265f8879743bafd3a23e97c241cd15978bf29b1393d455af917e29e4610a4b9774508b29d7f398f9ee48e4f0d)
(br 147
(k 8 14 0x35a5c798ba8f29df26383d9073f0d62ed453f1304f98f012ea54f71514a8a72568f13347b2ca8c4e2e52c23d3f1311352ea25d6384a8bb517cd344992e5951e11e49d2ea21e44a91f518b95147d3e44d4b2fc2e8952a825cd64651f1311f418973591f4b2fcc7517c83da3ca71069f25e0833da5479a5841a7e275163ab447d3e2a223e7b0ba8faecad2a4bc52d06954144990713638545071325445906bf7ca74459262fd0628a22e73053d9f22fd1331d3f0d)
(k 8 13 0x973dc1dc8fa7e260f695ce60a7bc34979ee13940a0e2647c2750656cbe963ddf6c718e2e88f14e97be444aa3170811751ec7898991752a23ccb31dee4e444e2e8fa57512265462e95ca69a31cf905d4a85d2562e25e5d7c85d63d753a25c23e77ae92e950f28f891ae895174a5a06a31725e13a5d9985d1064b9a422e632786339a06a2f904ce2e9792f8f9ecba4e44a92f44d2f513495d0e7511f64be3f3940b1d5a29cc748c82c5ca2951aea72272692057f1f3de1b19)))))
(br 78
(br 125
(br 99
(k 7 13 0x7b18c15a634d8635d88506356a5cf7330ea2b4913197713051d5d89935829ef413e4ea23d3e12f21414f61c48c9bc94a6a4d62651e661fe565358a0c829ee948fd9084fa5c41aee6a0f24aa32569ec8c8799aa3e3e464479fe56c3)
(br 79
(k 7 12 0x3f444e6a90883a89fb170aeac6428c945555faf70793da322fdfaa71ee3dcfe1ef211219dc5dfb152ec9785d658cb1627b22a176a21cc631ee4271a185fa64b1126511063997490823946a21768a7b05d6594f264f67f18e6a4d51f0d25892f30cbb518c9094848b03dc4c9a97b2f28d45fa97)
(k 8 14 0x4bcbd131354ad2e5b89797850a5cb7909195897e630e625cf6618908979aab4bb51cc651cf79f89b0f2930eab71ec5ba6b21454a2a6afd014d2ead2ee261bd0643cad2ed27510651e66a43cbb8c8bb7eb0e2e5943da6c49adc4d87b24d6f2117d8a86723d760ad299067b11ec34b84b9eca398c935bd46569504a9ec5892a838a8931173da6c3da9ce60f72b13625f557ea0d2ebd17e41943879433f68e26ca3a1eb73f50a45cb716eb12fc48d3b8ba1ef717e4a895add622fdf3478a8952c45293258a0c5f96252c3d2e8b)))
(br 95
(k 8 12 0x50441a9c9910661853a0c993bbe43a85bbccde21af70f331a5d869512213261d1c4c9870f3f8b729c97b2cee264c3127379864cd0c539864cc7c93c3506bd2529793253986ef07992786a0d4e1fa938554ba0d3212e7914e7b91f32c991c52e8361a7c938aea4f438c8f725c2cc9e4649c93c14063aed0e42285de0d23ac861a7ec8e8e24f0b0998f8974561693d0c3de161a4631c63ec30b248a1a5e82c825a0ce2b10ca991a451cf7a19de939d64323aa849d5d45686751150cb21a1a661e8b)
(br 130
(k 8 13 0x31c93af41ed4e61bbc2f4ef61d0c44e2e77a3c20d7aa108cc5e661bca19de8b30c4593e77a9e461bc8b1164fa9e4f0d0c7538f348c22d2f2b5b94f9a81e68323cde23c79a0d172b14f29e8345b2c3d8f3639164fa9e4e20cbd1625e887d04ee6f0b1378f749d06294b11ed2e8b1eec3a18971424bc8c91c5ca724695b0ddf21256638c72f56e17a32d3e5912f27e2627c6f26697116838ba3e6a187354bc2852e1bca161cac4788f1ee569489797c4ddf09)
(br 135
(k 7 11 0x9aa7d86cb1063c8849ee22e4230cf72c50755135619e5965911612ac322d963b8951326185945ac4f708baa88b13ef7a08973dd872141813523a2acb4fb0cf34317a4594e17656a10a17c93e618a72f4f227c4da2d6212e8b30d2b1f)
(k 8 12 0x5d2544fbbc2ec344f9e6bd08b778ef2f5624ac5477a1afd22e5ec246191650d27286f713689ac68222d550834c9174332c840fd65b0d3e1bca7869de1faf30ef29986cb5e9e48b8b130c26d628b90879187218688b30dde2c497a16b75ea842ab173dce63ce4e1bc9912ac35d86f22ca72265894ead29625576c3a88478958fc5c7bc35fa15553a7d2f07b0f66f22ca261a545462e2549f22e4e2447163ac44793386bdeba21a44c952c65679c9c2c4de106c725586bb50865a7c5894e4cab44caec1630d8fbcc779558b92a48d274ce1afd10d18e4fc4c1693e5d8b294cc395a54d25290d3e5173bd2b588c714ead27cf30953e4b1998de539872b2ed452f19)))))
(br 126
(br 125
(k 8 11 0xad25c2bc7956c5c2aab1419392c54a8b0973c8a3a5cbb8684d4f2ad2c697962912a29aaee2e950794d49096220dee3cced2e1069ca2aaf2ec7b97116319a8a5d2a1e4bb22d4a9f0831e53e8a858d543687b3cab43691251d5522cf29f4b93527d2f1e49d849d2c7b9cc418e697117418993992e5bdbe5f5548af412a909ec9f2aa8cac5061194aa0c90a5c5693e796189092a58a0c106794b87b4a842a0c7947b0e3e14e5293f390794f87958cd626c7)
(k 8 11 0x50d1f0792c457a563f171763cc343caaaef28644ca3d3c61d0cf22f45ea2eaa11f4f44c329473cc7c5ed562e2bc8b0b15e8ad539e61a132f714e791398093e8b77a5c44dde264619e43ca457a242489942f4ef4b84faf51679918792444bd237789945a1412f91a2d22bdaaafc2bc914192e3c8b18689114e4ca5dde29cc30f297638ef1434cdef0d2ec2b5013ccf2c752827e838fb0c45986ef11e2b49115a972ee3f1712e1e53e1ee899c9761869779c352b19))
(br 72
(k 8 12 0xbf2ac55a9c2fc47aad16951f229dde63850a0a9c87b2c6ba6f3ed2a5d1f6174b8ab6979d5423e4ef5583da851922caebed2a6d1554161224cb1163094b8ef5f8419565fa32f91ee8c9093dd561dd7eef4c8bf2730508344d8f191f224c8f1cddeab53841ac51522a9796295151a0844d06128abe4408a5a4351454f6242a89e431a0d62c77dab43c91f1ad2f1327fa0857a66aa22c4dadd422aa50a0c506860df43aa9429b0f21e4952c5064dc7ca08f70ba58a0eaa11cf2cb878508589be869b16e3d9173912950c260a20c7323e509ec508919e73f4d9bc226550aab125e44cfe4d45682097c06733faaa6416e734e4aac568647d05998b791a2d7e12f2f03da5e5e9b12344e5eb70f70f4e20f69507b4bcbd361263d25244a5d6f210b74ac55f6bd)
(br 66
(k 8 13 0x213052fc8b91777aac22e779e50252a723dc45afc6196323136a1c3e4245cf912644e0aef84a5c246977798e3e494bbe1231c53bbc7798614e9b87c84879f277c267a5d116256562dcc38b89ca028b7788f86b3de822424ae12f9aaa5e1e5542bd09898ef7bd0556555411f26389712e6b3de8232d75f6294639def716e44cc3639df39176459ee578f72bcea3e4c322e45a6c7cade7b210b78b93d7c9df09509b425c8498df65f8bf779390f92c47541c858e31c639562c4674ba7e57c8425cab7c8bf77c268231cef2567d9de9f9173ecc37b95f211df09828618528d25318d2eef14e6184dc85f6c73cab45057e4adf61df1307f3d9872b14e22cf7278294344c7791661c8c639eefb24e26c939ee663ec8b2dc4594f273bd623dcef61c14a38419fdee51ca1bdd3618ef75b85fc4d2377d06430d)
(br 132
(k 7 10 0xef5d98f3d27a1870f8b93e7798e6d17e1d58e0f6b109f2e94158a24899de994b8a09eec723e9091395a46264a5a0a5cda1f63eca52c52e9f11e4bbbc89a562a32b4d5f6c73cab424cf2828ad1e4b77d8a11de791365bbed8e2529912b7d849adcf350a0447c44ea29abee822466b0f67f509b47d87b32cfe2b47b8592b32cad779e52ebd)
(br 138
(k 8 13 0x45cef2568b9de9706327df612afb95895c3c4dbee2e14e9777ab48fa561ec3fd257e0d637c8c7f6581bd9723779f614f0f3ed5ebd0ef3c9ee142952bc65845a9686197272de2e1e45ba56561e4202a545a54ad77897a6431a8477bdc568ef659e57a979184f91661c8445be45282f68699294954b84dc5cf2cb0712862548b79a6e431f0951e64645ca7419872b8781e55a25d7b2128e8b98e4d96e95061d0e4230e2e45c26d3ebd91bddf66d)
(k 8 14 0x32c7b29452c347d90f3ed5e28261bcc7998c619967f4baf423c955d8a52f491ac52e26c77936c717a77a5d4e3bc4a91ebb6189f26c9722ebb0a65d8e214cc33f8754db1df6ad0ad29c4dbdc56addf61867923e478f777aaca08f27bbec49cef4aa8576112ad2f4286ca2e9654a422d3645c8b5b9df3d116504a73cc354a264a756835add2f27cc35ec8c0f36714a5ea7a61d559630e562949528499494459ef4130e861e6619c422de69b8fc3c8689aa242e8d35115f4114a795689b25218d12b75ebed2e6d))))))))
(br 126
(br 148
(br 125
(k 8 13 0x7bc3452d2fa3c0cc72425390d7b881a058e12e19c7b30ea295186f72072f11702ea76a3034b8531ed8eb1a3a0c5fa5e7b91709d22e8e4bafc5ebdce215f170f69710320cf6c712e40d538bcbc45e2af74087b88aa35869d0f246b1ca492fa1a9e9790825e8e7912e9512ea51434b8cb1ee8e9d58a7c27c4dd1b15908a9cbc4ac557a54ca98a4d4def4708d3190620e9620def638b852e3ea72dc52ec71706d19e5f4781a442c49b9ef2128f032422c6a3174a858d1cf71627b94f90c5d3e4844690a47ac58ebb)
(br 95
(k 7 11 0x42d030bd929de2dc489328ba7c8c2dc22b4f91a2e4281a3ca9891b0c8b9085f5448b77a3212e48af61625d2781d0ca19e661a462469112f355e8f330c8b908c350c4892e23d87512ae122bda5c942666a55e468b81c7c1fc4fa3d4a1763ca943caf44568e4b89bd45768d9089709791a2c4a87320c8b4ea7c51d374bbcc0fe953089542aed630d)
(br 90
(k 7 10 0x13e8109f3594b4084fa0447a452b1f079a051510280c2e8614a6b2542be6b4f8a5c5d0680a063ec7040a3d961198094a52d028fa184c9226b2963c91948c53d2cd6810833d9e64792227f5912f4b80a563f03091a9cd611fa8a052a4dc5db2def0d)
(br 140
(k 6 9 0x18ef34054a3dcf34043bd177baed1a176ef207434aa3c2451a2356240d17295022069912e9fb0c52d77174ac7c5d9e62edee184254c2bb2a29bbcd630d)
(k 8 13 0x4596f171170322e81a3c5894a379164c98640e17432428b8186a245c5d0648490a66861764fc5c5d88b8093f21618c329c3d94e61d44a3a8619eb68b81c7c7b8953dd0206161aec9f908c713c429eca8d5ca70d69f0f6428c2bb58c347b94f26ea7c3543909152f4f358890c55030a7c54a79091514ef358c344a90358c7d5e2070122ab129e30e87215d8cb1965bbbc4c91743103a591740d631f488912063be027922e618abc0cef80922953dc52dde2b28d9b8b714f0d23e9e30e872121a45c79c366e2428ba190114e22eaf0d45c45c0e3e405deb14bc8c908bb8ba0640c912edde485033be863bc77c8c58884c84b15dcde1a40c9aa1a7929622d0a5da86286998189f2ed8721091408a720d1622d0ab124a2ec9b847d8e9691a462e10abb61a563eab)))))
(br 128
(k 8 13 0x44d1f40c89889a4281a5cb597903122bd26f358fafc8f8116a54bd665e4bd8e81c6447d255a8bf819255e90930c93a3eab155938a725c8b8f84ba4f554f84ca448b5eafe6b0b04bb0ca74f88f14f4b9ad1630c9f0974690a8b58829ece6b23c9ca7f1f1961034f53a3eb1818f721429a90c55164f54e5aa948c853e2a8b4bac5de1de56a5c22d0abf17e55ca232a54255223c8954ba043c92d4a92d1e50ab125a3292d21230994618c3426ae539e52ea509baec90a12973288fa54bf42461a127940eae4242426b2fd3e77a6447e068b4881ac8fa7a3f0353a366a47c4cd54536122c5164ca344aa2a81abc40e7225f4f50c7b96e1ad17559086b061aba731f0b15391f45abc2c44e5575fcbecf099aa5d7b23)
(br 144
(br 154
(k 8 13 0x9127c5baf6cb1309708d47a9e9f0313e979134686511f81a3481a644c93a13a8d24484984794baf57ef3091469024c9132668f2e25dc7d620bd58d541ac8fa7ac610641244c317a45ac6aa8d9189113eb1226264b196c7c1b5762c47948a3d5627f1f1022c5075b18e579514fa34418b13c8af16285468b14893f630836391640c974f84b9ec41a349f4bcc35e8bd27c8b4c8ad27c2f91683106c358d5427d324b56253d4b0e2589235146aedf717)
(br 94
(k 7 12 0x554aaa74910975296f2f27e9da5e4bd3e1e4af276975692f25e9f15e4bab6b2fb143436b21365b94e61a748aa06af21a35a2eaa4344188321a8ba3853a0d87550d6915f8accdd4f26f0d11661d0c50d374e92f579ee5b8610ceb145d552e2e2972442c458a7d2f5916509729ac66e97d55f723)
(k 8 12 0x5da744f9852f2d07b9852e25d3e1871f5dc644ec974f9375dbec3294e51c30e8e7922c30e86f78a8c34bd432869f4e832d434ba74618ca3ee2e673dd772313e97841994795f84f986974dc6389745cbe32f313316ead27cbb2a27b91a4e94a838c88327cbb7d847aec2e94a830bb9baac4b93e555065dc64418a54f84acdd76fbac82451620d3e9d0974f902ad10220635a45168d1154a8972148d1438a94f47458831154aa5d5a1069d08b8aa5d3e25a46c5c9f5dd664622653a6f5926e8d25e9b9371164aa6e30c52a2e5e97acc644aafde6b1)))
(k 8 13 0x45c97c7d6b3d408fb2fcc2a507793f135f9f613e63c4d17468bf1133ed3e77a35224b5233ed033513523e8d4891f2268f93908db3cd646915f89aa45f6bd25e8f8811224288156cd444c9b89f89a5e6b2d8b8971231708551cf386a2c868b8d3d559aa7c4352e12f719aaf646b109ca041968fa5c8fa0ea254461b1d5a21a8fd45771704b95147cbd8e86bcd4a2b44ea7c30aed0309756922ef1062b283047d450691a54a54f9232dc81083638954bd655a294955dc5c9388397a0608b4bcec29aa8a5d173786bcd6319))))
(br 121
(br 90
(br 124
(k 8 11 0x174ce534ad2a8949753b1315a24c94a8a5d4ec144589113e832e8a11375747b50976b2274a88910c6a14e9752622c8fabc2fe9a56889d34bb5140c644bd253d8731274fa0ca8a4a7b2e8910baa120a4a97e9d0a1429330d3786b2fc29729a8974456a2ad22aa8c35030b14e1ad2614e6b0d6931bc94849cbe2b4d1065fa2621689ca519454d7514895529725283150de49a8f452269795a2ed4602041abe265fc544a489c56830915a297292e8af29c398d629c9ead1762629c975fd45028d)
(k 8 13 0x12324652c6497c248ca4f1311a8ca4f050275431982856c1482a3602952322b440afc2fe460b26b498792133d2fd028da08952162964f3d0a712e539ae7a32d1f979014a97e8d9494342d270954ec660b03113a6885a27432e820c6b40c4c27a6b5392f2548147a272946823e030b4242126b97c649488157633135284be270b2032714a409425648d29480a051f1982b1c4ac91afca8a4713a09052068aa724e50213738c4ea28d17e82845ce5519bc2e5214a213155452940afc28ac74e93945c16330d))
(br 132
(br 95
(k 7 14 0x11b3508f56be429cb75691b031365b90b2dcb5a7e9bb3942bd11a59c2648123430a96cf2f9a89acbc9ba5e8d7c8298d68d81848ecf472323188d3bcde1a06191852cbc3cc8cd76716ea113751e421e48d91c357a97050a34a53b84ba353ebb16723e6a49452a6b2f8183ba849296e1dc739b8992365e8f7c9232857a2648510a2ec834ca361a9d)
(br 130
(k 8 11 0x42be49f15a4dd1ac709d4b96e42c4eade262169d4189d2dd9610af94844e9763c83093af913a30af52f674d96442840a14ba24258954409628507944d4e914681e54e9106141b1c27d12504c24bc63cdd2b58a5d5a23442cf2224c2972264da457a6b26a8589d5b98e48c45823481b3cd5f29709720e26c79780c65d4e85d2b48d0ba9d4bbe45148cccd5a53d3ac79ba3c42822e065d95481a151a1622ec84a788995f9ba5f612ebe53a42c308959752e9b2dd7aa1)
(k 8 13 0xf92c42c5f286ca44d9632b0974d96f21081a084b9de522ba9d2144ea5df2256975e90b63c4c25d7a0ba977c98f2f0bd978a08bd4bc845084ba857b2f04acbabd4bac536504b11135e962a15b84d435af6572f25e4d66f2121a535025eac49a94114ca096345868b725d7b1346c8c4794214a5353546c4c56a9ab1638b186846a5c485422852e9f1621ac455028f11f3546836a5ca123d4ac797c643e5419090d0ad214993b8b74589b2dd7a13a4baa29b142b77c8591ae6b219b89ac84bd09b4b96ef905bd06430d658236cf350974696e91a6b0d1354b942514a996ea3cf5354689706b4ba34a197be41dd1a25e1a2dc9750af6270f)))
(br 144
(br 130
(k 8 13 0x46543999434588d53c3461927959964dd352572753af427cbd4b98e61893b1caf53ab450d165384fcc280a84998af26cde26cb745d0d7a4ccaf29d5a910ce9f95e29d8e4dc4bd0d162fc4d986539e4a1abd5a31c9998625d174314e51d169b14345ade1a851279b9279592724f2b08b31e324964e94822cc7acc64639164ac9e6737479372dc11a3a96f2548c5d9bc642ea4a22c5e9169b12e83116a79bc9d422dca0a67198683d9dc3da54bd10617f474dc5765e9711e4fc9e66611f2434bda09bc3782cb2c2948d999dc588f68f4b8b0abb2725d068b10f4bb0e869d)
(br 135
(br 124
(k 6 10 0x14e619b45691a236ea85065d8d3261954bb1154d55d4c86753a4426b1f4c8a147d4eaf0da2857a10b1f32d1a8b04b986832fe862fc1865d418835f9c4539169b14e8d8f853975429d)
(k 8 13 0x5752507116e994ed545792228e990dec34953a8d0a730d254ea8425d8653841a75162325b8f29722c3b93e4d96e9d52841abc8b12522d2e29c50c953a9b142b75ed645ba1a25d5a16ebf4e88b08345a74ad589232dc919265b86f15e4ea661a770794b8a757a046189d53a7cb589a1bcb7aa8f24e50d9b90d2c46b6587916b37927558fa2d1a22c3cabc2bea73c849d1d2214e6f24d3a102bf116a713a2b6a2774ba3425d0611d961547922c9d53c9c4595e4ea6c32d2e274af25e2625d7eb75ed045e93e2d68b9b8812f4539867917abf1324594e29d868db38ad12e5787545a34468f22252e1e55ebd132a08f66190346a742749727c274a68d9291661cf68627456a0445a344e8f24ba8a2fc9729e06bd11625d322754e9f14e29c834bb0e3f35))
(br 95
(k 7 10 0x6d14e29d3e81a341ad4ead13e4d96ebd26ea3aec14b192363e1c5192f48d978851b50d132ad0a74096e8d08d61932bd2a881a9c46b0cbd3ca5c51cb7a186f51e3e05ed068f2517a4fa64a78986196eb1294a0a344baf491a8e5ba329986829686970c30b625a652e53c7e069d)
(k 8 12 0xb74baf44697a4e89d2f420e4ec7539331318e4597a15fa0a151a25c2f52f3310a8b265362156f0d0a0a6a5ba4ebd898b74ae061629b282b701ad3343a09432dd6347868899b49d137a08b1504994d8995bc3426ca74e9132dc9b4b92745af54227e50e1b4114710b3786a2c2f62607722d2f37143a0d1e1a9910d22e6ea746c8c25c8b5291f86858a4453abc2655e9714a9a923295355054e619e55a2a29722c4d63eaf0ad26f0da09e42a343a0a5e9b8f94d4458df418fa451a13213f13a0850d064ba3ca17cc9c4a9416394186cdc58a824d6067cc7d3b19))))
(br 138
(k 8 11 0x8d2dd630d40c2352a11aaf5ea07011165384ea64a78988132c156825091b1397827e4f13206b12563f0f08d27495868b74a6062dc6124a552ec8fa5e9111e418de20c9b2368e4956e9d7cafc2662658852962972bc9d4a94105f95a81a0c7e060da4ea94b12358e2dc2fd025b8539174d14f5148a3449d2b4bd226195ead0b75886f2dd7e9d7c84c8529031f4b8994eafc31c294ad8fa5cc222ca73cac61b19)
(k 8 11 0x10f0a72360629d8e29e1b0521b411136386194f3d20a5fa36061169b20b0b2de1aa120a11abf81845c2d0563c04505194093214e5d8291941497a333520a8cb1c8293247d4f03469132272343c3784dc7d32bf0de28517055ea4463a168288fd460686886c3c207358f889d165211f0b92afc584e258a1b057c8f91f240e3e0c23c9c4bf86d0420c81c7d2a18e93a3df20978f88b9bd6445c8cb786ac463852a52bf2c60618e45ac61a12e20d8645ac453986bf7cd46329d)))))
(br 101
(br 124
(k 8 12 0x21f4711b171f63ecbb46abc5e87da2501469172649a96efb56a5c4a84c92a46d1c4a9bc56adcdb151625b8bb0b744951454e29756c2424d3622d1746887cb50945c3791aaf828af7d877d0446c04568ce458b74147da355f211035b9de40c2426494a364240e0227b0f405032d4ba14266062dc8d8b91715a9728645cd68d8c9351328d17a568ba58d548c917469ac16f2d4c8b745d0e1e2aa8311743084c967e12d4ca12979793f1172f5bc0c379154ca13135f8af2a31715e5699c2b6324551a9704cc85262132f8192925f090639bc5626b77da44499328083197522434a8c3d01093a8ab5020ad25ea2812a2359035fa269108acbd2d879294be270146847c544792f4984ce0a934bc5ddeb5)
(br 130
(k 8 16 0x504b108b30e6a77c044354a11661cad0f4049f206af1f6bb4697a45cfb11a18502af05d282a5308bd59df69756c8477941868af20cbb96a0220477a9461c3422e5280a343be82468d2ad14a3bd1a1f69558aec2b5025888b46abe42850814d9291853d1debb5289f09377aec1ed41778614fa5d5a1e47da057b091622c65a50456ac6321648c895c0d6e22c38a7e6a5ed0420d164f97ab18485e9168327c34ab430e1e5b9161844bb0c42a2ece591064fa3c4f95afb05ea0e2e618652c87b4788ba7c41af5f76117a3d93e27df60b30f27c5891a52a0d1621f37116f761d0c5291a4cd53938632945f9066130e861072b4792f45d377dc96429d09d236067790d4244365656c6502059528ad40c0c45a330d12b2ed2e24d5aefa0896a724bc8e02b5)
(br 148
(br 90
(k 5 7 0xaa846d45f71725a5292d40845964812551b030c244c236a2f70997ba2ce22a32b4e5030d)
(k 8 14 0x4342c6063de1a9d1175d93a4d54348886abc21b17579e445d258988b588459874390a7422f2181a46468d13914b219e881a2e811869512f45d3610b035b90127ddea5968ef40d1745480a568aa5b2122e48480cb606851de8b89981a451a40c8b2269f1ee27e26592543b9234f9164791340e87214e921455095e90913a84d44899ef4118630e472186a5c4a97a23484986a52f44354a46aecf243448e070110377aed0a40c58a5477896a66068d15189a121df23132b78aaf5222f44f97a77c2449d3e5ec4c49d3e49d7616f2f55c4593327aac0c504b142817c6918642774cc353abf040d175ba044c87b94d5ba44bb58a54a5968a5176858684553e5d9e490890a7e2e45c972de06914682dd6240d1746a445da542a30d4568e515514844bcbe2e9f4e8a392e45d3e9d1518b8937b92e2347b5ba457afb))
(br 139
(k 8 13 0x2c416efb58a44236c244cf747a1a4d5f623c3dd5941c34fb58a74436a2184915053250486d448152ad42ed5517623e0723468aaa26496828d25a2451a4b55a5048f4ea64b0a4aa52f52e2829a861c951a5904bab53258897a5d4a4bd61469ae1e0f32f1875b0b15d98c2c29f08b27d2e992c53a14a27d628325d5b191038787b56adc40e1e40d3e488972bd5a13b352f457976b1b089d24461c3c9aaee4a8d7dc849a93626c2ec9d4c838a754a2756319418276325b890a5e9377a644f54d4be6a29a6113e9d8c89377a9487af52e21aa5204a6a5e52bbd6b09)
(br 128
(k 7 11 0x1328d09aa5d5a1139acb461c851546a7c22a96afc794688d2dd4a264a52b490a366a214ad23563031412651a22aa508b90a2a4565a994b896a5c4597e992956aef1214551a1ac45d557e1172117e49cef35c5435c252ebd)
(k 8 14 0x10da0820c79b2c35629d10da0903b2ad44890da08ef0832bcc222cf30d58c5420686c64b7a08bf09d5f8f2a513e9112e819a84884dd052f35035cbd2e5fadd7a4644597b372dd630913d4295a30c276cafb1161c44b9e47da453e56840e6a4563222e86795782ca8e8b232a1b0d3b41468ad1135951548a348ca4e10f45afe869d091b28ef22c50d2e9f21e81897479dd3b354c8773bc8b127b0a7c424ee49d474faec3693a328ef22c20871359b445a5a6113dbaa7213e779855a792869da0861594778b0b0d3e45a743b92a30d3e2dc9b459df15aca5d4a50c1069d2ecaf4a9de45cdc13e9d4c88d45c9c1f68118c6f48848a3516b75888ad0c6b3ec4349930e867da749a88d3388d2dc9b458991f7614e88aa834349c87cd4f284a5d7b21))))))
(br 91
(br 72
(br 125
(k 7 10 0x455172140c24c8b18e5e4be42bd162a894120631cbe4317097af5038489318c2f68691bde430525a45d2f8198e4e45d1634d4a92152d151051765f034e9391171731c8b88b97c0d1a24c8b21224e432f2128aa067b5eca48ba128a92f2a319456862568bc1496827d4e420bb5384cbd2621f432122b6a32f81887c844a62b4d494a8cbe26f9)
(k 8 14 0x41425e1225690c8e0a9b031cb62e91bbc4844d9170991afc4b49b4b89955c4c5f9de8988d5361226d1321296a274d8b889d354e414425219190f42445d0991c16569b11755858c86462473982bbc4bd2e11a4cce556265362124ca34ef1308d3bcbd9192f3e49caf62622e06bf2cd54414ee1ec2760a8b13245aadde1ee0c72182af44157a7c891a0abd3e4df250b19195d4e60a8b1215e9f255a653626c4157a779f26f1de8193699087a0b219188ad953981a2d7f43090d0d3a1f21ec630c70958932ad2552e25a8105d77c14f9132829f2ad0de415169555845c8d13226f90e627517035fa3c5397e638bf44c9cc85de948952429d18e31d0390a360a1b49d0a74990989a34379263d975f23bc4253982909899dc5f82193a6f89897bbcbf0ee5fc4e127b091a266d92a2e07b1dd264152331a272f84a6d7aa1))
(br 78
(k 8 11 0x1425f9f72f1425f8994168692c84918b21652e0ba1650b0950890a4c2f61323045c14b2aa29790c0df621b2346431891c85170522a7c8f78c897ca4f908b7bc1642fba192311e9714390c14a8818e870590bec40e524a5235e9218289513649975f2a192cac8b90d142bd8484d858afd174317e7dcbc4d97e9285fa2e8705909132065155d89bec10d4cafd161ec8b7dd0df30f12182850d8e3ed2a7b588424fba8a0a7111e4bdf63ec99a1c847da86b17c847be57ead)
(br 66
(k 8 13 0x20a1f6a0c4e1a22686d05de3ee07390fb339162c49340e5af925a7b92340d1609335bec41672ef2fcce1372b45d0317e8b87877c5c36bed5b21206778819332d13635a3517010bf458b13e4c677897a56ef49858d2595be44555a95bbe263ec82bbcbf81c241f282a84378a18489cc3532ab0f9435426b8994122eab12986a844261a227094862e8d22e45c14958ab234a189be5362829aa0b2122af904851a9395ca5f6af14224d0344e0a1eea3c4df6c7)
(k 8 15 0xfb45a542555e5f8812644c9ac45a552e25d42bd0952f52ead18ea68ada08af91848dde818bd5798f3994819e2657c3c4bab5f212344d0394a3445a94bd3e44bdf65f9123585f90d2f6827dca67267116a0a2e0bf1ad3245d0df30f2825297a113437cab41393a95b234d9412f456c5d293e62615a5ec8c89be481833a3673297dabe426d0fb5e89b10d55886ce5154dc4c3e62691a06fb46840df68d0da49a858e404359647799c48d032c8891acce6d25a14191a5f2b1170f36a944bdf6165014d92b089236470135844cda7b50af42c51a0d6f9448b1388731ec82962c707da2682bd30890a643994a5ed04a0a42f936ab52f09))))
(br 86
(br 124
(br 151
(k 8 13 0xc72bc4d6aa4d6329695f2109a9de3bcce9712e46abe4225e5a26a2355f217da144b88f4195647d2615c49a5c4dabc677d88d46440c73809632d127154ca4447932174932c4994b8995f88ba32b126a49c8425c4ba4e3243c4bc4e6b517da748284d926914686723d560d623d6335047a3eb19697435aa244d1f77a4d2e1cd031069d10344e6a2c4ba975f9352a289cdc17e9133d1c44d339a82aa36a2977dc2449aa21ec468f7470fb418426a2972bcd63b8731ddde9348849cb42368e11f2d2e91944d1547d27518085f91e244ce1ad5f1508ad0616455df0923e398a5a4e6399caf8c8630c6739691f50c8f44c8991f0b8ad4502b5)
(k 8 13 0x9d90a125ac1482a325ac4cbf1224188aa132b4dd134b893aec915f91313f44d272742d6a6b10196a1242d015a81752220d3b199089ac84912d5092760a12225d3b19216b58991325b0b26b275fa3c424bb26a4aa26915590144c4065b0b5a8a3a449d1012e902b54d45354196c2d7f1f1154893713b179084ec85151224e96b3f8c88fa6f219abec6392e3ecab2fc2e9414b66a9790858becab162971f68d0fb4bc847d8c34195614731ac52f2d4289731d4719c20c41afcab0ce979084bc04bf2c65a9948863a8efb264908c758a0ac31f64c8a3a6afb58a5c51df620d3220d86bf4e827c73471193daa220b2d8097420319454ce50482c065a1cc55a966707318e3e51e4ebf11f13a8a056b43))
(br 130
(br 132
(k 7 10 0x17b410c22476723cbe878c73aa042f5224d5479084896b194d43591f0b40c9424e2624c4ea5dde0c2972757e31c30a5d3616a2c52f130b14bafc3c92e9b12e4697e4dde4d62045aa7c5a85d294b14bbbc44e161629799906c74787b9354ba7c4daf5f72f)
(k 8 13 0xd647a9c40bec58a743892215e44ce502b50a718e77a1672254c718e77a9c63b0e5a12d469274651e9508f40b1c2063291896c8e86ef5ac044dd061ed365f8f74783d9650d23dde102914fc87a6681a467926691a06af5389b9de793dc3bcf2c7618c718f371228cbddf6096d9d2eef1364cc4ba4ddf170832fcef4eb0c3c885578bd204b13dd224d49f4ebee5e26c3d91a53857cd47bc9d0a6b24e7b830a0522175274d53a8f09d8c9330ba9d9abee4a404f72bc970f69d11e4d8bb5f87b2f48127d060eebb063479361edde972fc2e90283999845e8b6ab29515ebd9b8a548c81136bd13a9f7bbec779ee4eb0e8721))
(br 145
(k 8 12 0xbb2bc5d8f257d0420d7e9d041afc8d0f281a0ad43bd321ef390efa0c5502912560834ea7c812562ab10a397e9f11f858af14a9712e529853f2fa09350b540e5e5fd05021e48d25c4688d22b4197a457a1354ba7c174634baf5630914e102a715d5f8bf3ddde99132bd488c327c479358fc0c4bbbe5a1869540ca092eef17e1df412352e57af62a1579aa5c25e5e4bcbf9ac0c5f88fd052e1551abd8485fc0cef5ac04202ef44e6a4dcef226591ae822bc6b5e8ef4fcf7478f77d88aa133707bc6506469094bcac27d62206b12f49948909264bd4bafc454b14b847a5d3261bbc81858bde32fb9791917657d045dafcab2345e89f2f56215f15a0a5c2f5eefb1625db0e8721)
(k 8 12 0x48aa2fb13a5ac4c8991e205f6f7141545357d82766a52bee324d496a94bd4b8a52ec915591f23cfb26a9146c848f9de55a1e54c20d625ed444b98652c3aaa34f81cd5f61222749158cb42b29d58d44244af25df7218c82f52652d348f91e26cef234bd4989752d044b88d2564b55189a5cd647cd6132f0434c3594c891079a0ad50207bc352e63c554a13253ce417e9948cb66a24412b2fac90f1064b93e63cb66a9d12a8690315588a085fa048c89929d7f354888ccd49ac7cc33cce431d0231d4a27c89a9cc39acb41e4bf23eef31d02b5808b12f444cbf2061ac798b8b563cbe822bcb531e9a810bd4b98e31c8b9de8189763cbe82a51195fa262fe4a282971134b97e6b226558978c97e8f97cd6130b))))
(br 76
(br 151
(br 78
(k 8 11 0x21e4fc65090b216484cd53e4257a2568f22e4257afb7bd04899237790328f097d9134a4f95a90691091a7dde48cc34784fc650f09f43e86f741843e868347c8f13eef4b849bdc4fb0c2f4ba977dc84479f6246ef23d2e22ec32f4485f6878fb3fa1625d5d8ca7d06b128e9a887c850991877a132321225e433581845c3c81a2a4ba7d862169a9234d5170326a49e429f10b43e6a50e8ef90678f893a1f21aaaf506bf)
(k 8 12 0xf7908ef84880bbe5a6d07f9692b22a84a5b0177a14174b12c86b0d66d4fa343f91a23491906509562a47cfb28444cfb9aa3448e3e50c2cef84af41b5421f640536ab21617536a142820721a1d1c42c4c8188529bec48e2a4050a9b468971034fa12fb5eabc26cda17f033e455bbe5a1cc831de3ee067cd1c40e423ee122c4832c2aac0c8bc4e5b3522a819de12ebf2ca6b90c8d1a1f69b1de97123a0915486aabf2128a87dc266a0d71591a357a9111340489be64e57496a13172baf98c915424f9041c7d138b9f32d8588a89f84d344546122a814f92280cb5de2072924741123a0881d1e527ca4425494cb60648dde7cc051ab5))
(k 8 16 0x957ccb43e6323e64e53616b50a58c96a12a8b9f3154248c884a7cbb3e616b5a689b45ca0a022fe070b2d626e8ef9969b41228abde3280a16202426e2f794880c266a46424652f78b93526abf8185dca4b54052a1230152c8492221681c056abf21248c4df249d43075405223690b350bb404de4066aa3be6428d08c91751df7295053e3ed411f6917c87dca427df7177b894c0c4593e27d7647d13a3be57e464fb2fc8c8977d8bb103b1a7ca1d1d7ef990a7442e124851a43c84a42fb578973ec4dafc4061290a2a8d4891343c908f746beca187f61846a171f41afd3abd))
(br 78
(k 7 12 0x2522fe6a4d5760ba1f65d5dca45dcd58e2327d974bf505354853e8d08cd44ba7b8fb909354857e42420c978cc4cf748656a504a9764fd763210bb8cd6124dd2b4cc27e66f74d41069f7bd0c5da572790c141d48d1bc934d656284509d48d5d9052d48ca0b21244a110b96943829177daec82ae22968192f19127275091949e432b2e86f4d481a164d50b8f89a9b49f93aed7ef9)
(k 8 14 0x4098e4fc144060a3597ef920a245f29510142880a158ea52d425b0525af9489014a4f910b9492742df2a11f242e72848a1a6a93cce42216f931e03054288c884c0e17292129e90b9489531e030525280be56a5d04267a4aa844049f2e9172a32ba6ad6522acbf46490a12a112a4acbb2d7012ecb425b012e85fc0502b57c921425414652d2027d89f2030b30d42c724e25280a7e32232a0a7c81c0616b5529b48093e6397626b033e52b27c4252d819f3010f77d9f28c9293e53584b1c1ef5948d428093590aecda1f32b4044a54280a424d4da2ac3ecbaa17caec7c8f94164242d059cb1d0a4140d67ba0b71639714f92b29089b1d0336d04253394548ac5c849272dc0d3e42489a0a7bd047ba2620c978bd4656813e48ca1694a0a4152a06d5fd042563f2981881aa72d7cc056a8d)))))))))
(br 124
(br 78
(k 8 13 0x9bd0d1f41889a3e8330e8e055b5a0e5ebf17e2564c559879754207148afc45d3f49e0a106bb136419df2b476961df2b4766ea192a8c898838594e142a377851a6ca78784888725d429b7d8859454364e831de388fec323a87a8d7f1109758837c9c37a12594360a24238a22868939e6630f24e86c154e28cc7176859dc868ee4b98e31c979ba0c8591aa726e174ee20a28f219b9752e9b508c326e8328e5466e7f1064dd1f40cde8d24a47e230b12e53a6d7ef30f350d1112579c14494c218d76fb06f829f6914d9050f398c3cfb538f322c22d46495111647139a457e49ca0cac2d6971322644e5efb22a9092b43e5e25715485e61fc872267b88d7c8492b1232f8a8bb94a221464dbcc82aec8aa464a43c4d92651a445fa1e49c979bbcc7daee426d0f650d3f4dd0eb490f3ed378a888a86fb90c7542b7)
(br 99
(k 6 10 0x3ec107271c62649c2356b3753bcc50d1325cfb488779367da443bd26b5094a5f05899f624cf39bc2542b70919f861c84f222a9b2de121e44c61212eb73ea460a0da48a6c1e6434313748addf6ad)
(br 134
(k 7 10 0x284af32c5897e50a8c42cef508a8ac5591625d95f47568a72fde62c5513bd9679077a8d422fd0f798ef0f2b16584dd46a15bc245394247d2727251bbe22162a742de622a2630f37ac458bbd9625445afc4e51153a2442489ce6528aa856eb5)
(k 8 11 0x9b7d97e5adac3796a5396b1033789b23612915fa8c8496b3c96acb12b2ee127d97e2fd322256a2267da6c51afd22b714616ebf4c89ea022de52a35091114ef332c6597e53a8cf22645890b50bcccb2ec50879a866ea3848cb13219d3f50adc7784054325519e66584c9544ca2d6f375a994459321e66594645ac62a32c90ab443d9656aec6594e5f8a72fe2aa33c87996ea71265bab4449f6990a78591a4bd1121e9bbcd36b18485ba6ccb3ec5187d4256ebf1e66585f9e4234ef5fc254607d8a9e426e8e2352709568cb20a9b11644e12bf5bcdd222229910544d6ea71e65196ebf04bc4d0f45cde4989177879c24a724497a26995bb2d6a73))))
(br 132
(br 80
(br 91
(k 8 12 0x12948c89bcc44d3779a8c44d0307f89d34fb94913919e6bb03e9ec9c9a65279ad44d85fc04798eb130cea720218e56ef1de3a875959134de1e4dde66d51833cad0f3cd0106b858d2a305199e5687a027b5aa043bd264ba065d9373bd1326e89bcec24ac3da9c97bbc3da161d49797c4e221f677a564154b43e267b2065f89b799b64a9d1de0d69789881bbc3cc8d9586b97c4e0a25e8ba4cf3069488fe3cc8226ca6a72799acdb139b8888bb94c4df6c7)
(br 121
(k 7 12 0x1132fc2c4a39592b0924355b2189cdc29cbb868a74e830a8c9d2ee6e63a34246879753a4ad0d4b8a313a610eebb1511122e8f658d65419084083293b592ecbc9eaa2b114656d0656979ba6c44d254453a638a9c966f0b)
(k 8 13 0x9b3bc4d9df290fe20ca592f134d8bb77a743dd362ec818593713797ad4bb77a6405389c2c8998641cbc4fbec5883e8fe9b13677a0cc30563ab49b9174bd11899294bd115f90f08197a733726f1725e8b94e45e6e4bd1789c14948a74de4644d3797d7d1a05d206733715392c144dc9726ef740cbc40c5c23e8acbe6e54d390974093b2fb6c8c9492b2ed3b114d92344491a4a88a744d97e4e66e2b6262071f1d4889539cc3d4e40d534de02272a74dd1740d06818588145d112032908197a2341256257114953a2ec9c9579293955e232b94c1410681949291030b92893031c052e9ca2a8197cdddea3)))
(br 76
(k 8 14 0x42c2c61a436268fbf443682b7216a70b6d056ecb23e2ecaf0ee970d6b79b85dc4e1a47c5dcdc2026b9b8a398a3e730b75dc353626c9720279a1aa310679a754e8d1964d84496345217373e8cb1969d1e61e69b29e1737988a2c2e3e2dccb09b9085bc8626f386c3cb68ee419374a4d66255f98a1a45ddeb505d9cd5a13caf25c9f0f212e7346ab5fa234a70a25ab2d6e1850f27cad25e9116ebb4dbec194795196a42c419e65192e3be2b4122a8f9e477ad487849616a31353bd2f2f808a303bc05fa9aa5de6659b8ef28c5ba442dd2251a347d89f208913e9e47ea165b90b2de06b509740d3e40c7ea5cb580996523f4b7272a32d4083a3a5dfb231232ce89d1d374b96af38688b28c22cca3ba7c4961632d1330d2f0f121868cb98bcc859de25d0332897ced0f2c8fd22a81bce1a42cfd8fa0d3abf)
(br 88
(k 8 12 0x1319bc3c9bc8c1e52e48877d154e2449717e47e1f454d88310248a5c3ca52a751c4429a8148d1a2468d24498a6e86a5c9d5f887a9c95a1a9729a2ecdd36f321a9890d1ed12469f620279a5c4fbec45cf64fa0279ad54e1e6971e68d0e61ee6e9108f99d069d5fbf44191a5f97617e53cc44194f1f23f134b846a8c89a469705328e46fd0fd91bce6e091a0e5e79cdc41afc4dd0622b3746a8d0204928e794bc8c5d846831d1dfb234bbce1a23448a0c1e5063cd1135a5c12efd88bed8ead0795192220d3a0f74dd464ec14bf3f9171764ec14bf4d9112ec9d2fc51ad5de262b513e5dbedfacb)
(k 8 15 0x2b494abcc716e569962345115b41204657e8cb9498e9726e53897569970f16e1034bd6f2965ad44bdf64a44b9f6c7829fa4dde61ef695047ba268d26e3e92f98c14484f791a2648cd254d2344c9797bed6e1239ba5c9b835cde468d13725e6305518fb0f225e9087d899df414b90122a40c8d1a0ef4b9cc6b1f422f5141cc60a22a8d504b74143088d26ce72f7dcdc44cef4b90625c83a885bc45f6c7568799311f4e6b70799fc8d3bc2c8fab739ab45b8614b8ef246f70fab73993147caea31134f88313e3d9cdfa24689a6d6e25e8fc845b85b9f47b9ae733f3bc469de3beae5bc0d472909b798730e69b5b88351a757e2d45b8b75f96af32827d9172dd6b290ad3c90f252bf0ad5bbee8225e975aa0413f315f87e96f315a89797eb77da759691))))
(br 128
(br 90
(k 7 12 0x659fa890952fe2a9922687a161465ba84459275196ebf32c85a9e4628ccb82ce425e8590b5b88b79a867221691a26a7116f314eb7449393dc929e68a88b9ca849c9ee3f50b45afd333713f88893a06a72fd6e1ee4467f2727f036591342ca19135bcac29c50afe168fcfc519965bc0e724fd1f40c52e06cb132266621233f8fafdfb29047d0b40d137e9e68953893a17390ef44d1d49add42c7)
(k 8 16 0x10f2fc3ccd632e8705035c8d1a0caa35fa640a734c8d46799323cc41672a308b79a666e14e6189930e5ea394a844c88d1414cafc1ef3991a6ea14098f152464e60a11739282995f83e8b72fd17491234152f3e848d53929170521622cd297d05465043e8bf45c2c3e8de45c156e2fc5520a50a2de73911a235365057e999b825d465ba6ccb1254dc14a10a13793245afc4cc86522dcf309b21626d135ba84ad9cc158e910929169b2b4a70bbac88b3dce6999b8264a34d94f1f9487b916892644c4589471f53997294b845a443dd4645a64468c33dc8b23e23e6530a8d324c51f13f22e074148ca57efd))
(br 88
(br 136
(k 8 14 0xfd053c3d4629d2e508a32269732c8790b3f52ea7292bf399e429ce6292a78583cd4e65a249921e22de65f845c3cf32ed9749939deb51764b8fe9385d92efb2fc3ccad0e6bf4b9e5fa49c9f2fc7ea4ea72841faf353a2485a4e7ea656b0d1053ed365f882a0c93a2abf658fb186830875a986ef02f8a71730c86ad4fb41b2c25de627c8365afcf22d43fa4e77a0c30d0e3f9163f4ef1df1525c4fa7e77c9d06bf4ca7410679a254e44c93a9c3cbbe0a0533cab44b94e4abf5f6c70793f54e10677a75420c365a745389d2ed9721828790f2fd1864caaa2653e9d0f282aaa915f8cb04ea7cbb38825cf6914dc844dc545d91232cf2fd7d85fa7c3dd96bb4ac1c57e28d4e11741d5431aed97270995fc2c38a1a27d4e22ebb65bf56b29)
(br 148
(k 8 11 0x5a8ba8e89d102b541a845aa422fe2a9904f9c60a414fb5d8791f6bb8a88aafcfb4890321a77a871511648d87050998984cc9e06174a1c8e2abf11a27ce2fb4e86728e9fa1c5dbdc455034fc5dbde864351317717a8a348e886a2ca7a382fc8d77275ab2c1768d4d89f5384da44bb6589bc351f4749f22e2ee1acb5a8912ec4aa5c9ba8e48e2e831064887b9c5768d1061e51d27cf6a713e45cf75db2df623e9d12e48d3b0d0f220c8b4e85d0e3235aa7c4e8963bd533ee8f1d2a67d8ef3ee46858830ce8b81a457efd)
(k 8 12 0x9731c4ca4491825e1b234c9056189ba5cc77d9e44d89117e7d9e41e5468120ac756848cdc20e469d4ccbc43c568d7053ec82c344364682aecf2205223ec30ce2791f622f0f3ed0620d7e994eb2c48863a845097e9dac912106a132cbf1968b1965fb0c31ebe31e4ea73c820d3abf0bb19d4725e8693c3c9b93a25c792761b234cbcc18ea73c89d14f0d4c90d31d120f28326c4c9122b30d3ca9d2e2ec8b15a9711d3d99626a4364697569e42b61a9917640a1a2b51d63a25f62470d0e21c4f24ca757efd)))
(br 80
(k 8 13 0x3be7315030d472377a42792442256e265deb516e51976187233ee2a4885f94e89c9ca5c2cb745c978a5cbd6f2b5aca49c91d9391d42cc3505051292ac8cfb4b8fb5d8ef2dd3311294d444fd14a2889a8a5c99889a287916e89a8aecb489f94c9c44d278291f22689a0ce56b0d16e1173948a2a2ddf642d2703bc4cef49add6ac70ef43cb797877a8cb78e87f2dcef26cf61238a976ef6192726ca32dc3bd465bc7453c2c8594b48ddec31f67bb482ee8a7b0874d8631ed76b74492b2ec498b548976b71065dc2c8aa965db0c5d92229cef3c8912ec9225c8994e77c9c77aee0a26c8ba56b77d9ee529d)
(k 8 13 0x1128a9cc309127ec34328a73cca4328f24c459435969d0cb3c8418f22cb2d3b0f07950c5d92e2ec97a1b2cb74e9292744b95b431229b13ab7908a72549b13ab78a84ed145dc3529089a0d3a22e554ba9c5da6dfafb22a18430a5c4b849e7e7ba8c8b30bf61a155418a34f9e428cf2919491d12ef310e9f2168e93e8b087a3b2732a8c7ea4e778ae1df55978cb4363a49c978594557477c54971fa388f3274fa0c27e868b28fa0dfa20dde388fec34eafc49d3986859e7e8725d17176f72624a4d6868f338c9c899ee4a90d8e89d4a65eb721aef658ef127339ee4593e52d274e67f2916e388fd7d8772167ea0c41c9e7e30ca320dde9d16e9984192b3f4cdfaa285bd152e9c91d27c8393c357eb5))))))))
(br 96
(br 126
(br 95
(br 129
(br 147
(k 8 12 0x2745593a9f24a7d0b52953f0d065cd429d2582a744366a8fad441a953eb920a1530598913a09314d5491d6227cab42e642a09192428ca82ff4c8ef0b97793389cc45590e274de2b682175234f84e9bd1b19828b91722a5498c8569a61b6588d5448c2547158848d6cdf53165112b298e86ff13338aac1f56a529434aca4458bb8ffac8891f4449becb4392a8250e669d8cc742e45c8ca999a89ac764a4d55a2c4992230d14f2911a4cae52a53caba9ea74954a4748e8a31cc8b9ad4c4c94988c344a91d4c48fa45172908b85ae56b01)
(br 91
(k 6 10 0x8b24248e2217255cbdf614177c8c829f33f8c8ab1ce27551564c65e252555314e9573f8c8a4a2df71d051cfe1af308b4d6be494b50b945bee5e4348f0654591d92a3423d0d2e5169512986ad67f01)
(br 83
(k 7 11 0x4452910d2e4ce1462e4ce6914b410ceb1b3c8c589f2294f95c90b48c52cd61a08b58932951f24f962b52321069f2d64aa594c7c4f9f24947cc648cc7451c8ede27d1d058a2d2a52c0652264b1222690872468380a961a414f926441a95722948ca1a568419b54a6755cfc46429499a08992c6634f9190d9988b1163709136916232b1232754a99e3eff)
(br 67
(k 7 12 0x80a273f3bc488cb1f07d56a4a554ad1f632495de464ad8fa744a5358f892c0488a52a0bce7f0d20227f1911991a22ef4e8262992d69b2312352d04404f39fc461a13265cc424a5ac74b198c7d437fd9c7f8294e223d2a3eca5553fe3280888a6698a83231ff438684e96323202589f33512a52923928f922d6b2926a296530d24a7ca32234b198bfe3f57)
(k 8 13 0x44572992ac88919406468e9e6a50a54751180cbc8e9f252c7c265418ca1a4c63eff105928a9c65018e852c6505949114741be0a1be3a8894b1999880bec1f6929884cae6aa7d8fb80c465e3ec9fc644a51a4c9295054b0d21a22d1e97c0646203351194e9571d11d8cbfc2553252891a364a27d6b292b29a9fef98f843516435011fe48e9e99c651e95025c8d762c51d458b9264b141a742327da4a6347ab46588d1969d928754c83e511415729d45a7c4951a5c8fa41525568832b4919257fa361a47505445f6ab21a434829df2594894a1a833ec5ca532580865c75010eeab0fa4ca0c9f8ca94cf57)))))
(br 101
(br 124
(k 7 10 0x11d14643ab43dc92d1d3751851e4a914744690ead39c6c4f92a5485393c53a8e4963a8b15a5aa0e8627d3729d4612aa72d5e71f24a8f88da1b3f5384692a56cd5ee474910a77988756cd66e2d4ad135474e67d0612aa734a8733ec9492c344fae68f13)
(br 119
(k 7 10 0x86a32952661773386a368d1018d95399a9420c52a8efb9991993c1427d4610773282458b15ad0e4f110ad2ee6e21c45d0c464ea46a8e4eff21a5c95213a5ca1a612a68e2b456984a99b85a9724345cc66675513a5c9332d61b4708b20c875ac064f23)
(k 8 13 0x47e52a72270908097327468a751d274f8415295c9fe8d14e929f6a50e63fd298f9f6414ff8cac52b21101529e6495013ce5225480a949984aa9e3622d3a758890113aad0588eaa78ca5480a945068e2764652c963a2c4ad11d58a5423ebb3ccde19646495fe8d09f4690147a96422aaa723a8b15a2753107398a9ceb1311b0103eaec9f4051a4045d9f54a15a3e9131d404eb259aaa42a42a9729f4a832a74b5348a91530115341172809e6255763ccbb5485cd1d274fca51a2d488a320c3311f6529558879884a66f339a1c91a3c832ec88892aee529511a1f53647aa448d29309521768729e3e3ec54c8d29a38a793a7d4b0d)))
(br 136
(br 119
(k 8 12 0x1292acaaa747fa528c89d98a034b9390124f558da8c7b8734f89a9ed5a1de5e4344fae42d692ad25a82d1c5a92a075a49a55a22c995cd564f431722e52a13a7d1eefb4355a4d43ec9d762e44f9622e65e9d058a0d3a4887349d0ead24e97886973774bcee95aa8a49052d67a5564e98a742566345155979f21dc674f8953dae498a4f0da3c4c4a8771e48b5c92913a8912b3113eb916219d3f0da390d1527d0999793eb90b94f88358a56aa1330d1724f89158a54ae92a22d7286ad6021d49f16a870eaa30eeab0fa86a0d5b23)
(k 8 13 0xca5acc44ca542d4a73c91284ab482820d6a5d13a99aaae442ee6798b92d49989c04294aaa9d5a295722652a2e45cab446cb92788fa9cf739976957dc842563a14e755685ca7c3aab45c92a2e55b217d83aab4952e429cea2dc4e956753bcd44a9e60b729ce74516e539463dc6cab3acfe261d48e972950ca7da9602a91553b9352d429c878dd555a16a4a92f3ed55720a7569d47995a24479a6572b515a44cf38d91b44cf33ba5632f91e65d87712741a7caa069aaa7c29d52f33284e93e5496345163355692713a4c9dc80a2c266625c91f3ccad12741ae4d29f5a8f340448e025d883348bba09dc2d4164e6a743834c9c328d2b541a7d4a1725d2ec51532799770b1e6f91473988da8f553eac47b95593873a38aa9f08c972529ccbb4f92d7c9dd2b0d))
(br 143
(k 8 13 0x2e5e61d62655e47011012e51a4d4949f64a54ea54f83ceb27fac529132948799ccbb529dd2b21119406467988b2948093328d238c9d491c963a2029511b25948f33fd291fe79a96424c429e62774942351648e4b019aaa423280c8cff1194aac43cece4a93e48cf33ba969a2945c9524c923529de6a574bb0bb51d1b2505c8d2b54f88d48e028b94c342e68e11b9aa9c4fce61dc9f5cd1eaa0ef35254b59b937554ff0aaa364a5a8b9172774ad1c3ccfa2d47d176799dd7335868ff1fe77474a30774a84bd729f5abce32f9)
(k 8 13 0x106899fe12954c35e699080a267daa4ea5a85a9331325efb4ac748d8ff8c8a0aa4f38991d7d94344cfb3fdde44cf31e6ff86a948ca5e3cc27d6a4a9ce3614e952328ead44a96b2f155a396f2505d398ad1567da59773589be448d138092915aff86879c6d0d7c89ba8e7f96e8d2325ca122ca943a96c94a0a46df269778a7262993ec29e46a39473eca752891a1689c066a9f1fef923289bbe9609f9485ad1df30d20a436520b5a3c35f280bbe4e3ec52a8e4066a9f129294ef0d3e40eea597a26939337fbbd772d)))))
(br 125
(br 86
(br 136
(k 8 13 0x5e96295172910c758a2431e6248c9fcc477cbeaa6925aa0844b1cab20a9daa88912a9da28a5095528833485aa242aa54f6a710d3497a5890d31cb952a6c0b9a59e5061e4b94a9129f136488c72c5124e8819e4b922642ab19d9c16d794bd2152c4ac0cf22550518eb5448b120a818c9552d4815cd442f44793a65a28b14a8c74343de1a9ea056a21ab128b012128ccf54b3b212548a911f8cc5c4f91e4251941bbe8a27c9308f4f8ef4854e7312a5ad741cd4e4f926a98d858d748111e4493aef163031033ca1244c855612a479e41cd1e27c8f41c24399318196a8913e57aa58e75)
(br 130
(k 8 12 0x14715f370a991b1c54cfc918a731ca92e4449525cc8c639531da3c0c5c64a579234b531494928cb535e91328f232ae96cdc54cfd8e2669ecb49baa655d53978bda3c95df090a75798e7786d47451552af32e2e0ee53ccc558ee53cfc9fa7b1781c6420d1d2e49fbdca71533749891b1d1b136419273711a4092644d957a2e4c7172812949ba4c52e2e564a524e6ebb968f745c3f95e5383fa3527376592f0a5a0c5e0721)
(k 8 12 0x43557213470af54cdc3cb1c8c84a9cd8e9090d40c31e0679a0a94639194a8639d6aa4b431ca752c8452c66cab121a4c4594f321b49531558dc8431e4b01ac8979ef250a731e267bd1612bd155ac96206512675aa849a264b595e89e9e4b952848c841d6467904fb2cf24aa82a508f20495ac93b52ac63317077a39ee24ce64266e0732a676f712a11a954994b379082a527550f7255262554b198b89505ea560284d1c469364a87b9624ad74c25744491abd2549b92b213987511a9554c8c8c919404e6a5638ab28ec7046a558ea913b8bc66071d)))
(br 92
(k 8 13 0x4a9cc4aaec4a84aaee33172428c9198b881c845dd3602a507b994245ef254692f13ef75a88c9372f196f70ef16ea940e023dd763dd3e650c722c9f90a9d4a30c5d9013da4c548f745d76af0bb7b8a5a7e2ecb1254662e5b89f20d8f034aca45d84fa4248606175535532832832a7d034d0f2329146180ce7b819173dcc739a7cca0894f9872113e61a75065d4a85388b274ca9f2ec4d881ca4ca1533f40e3252cbb40e5b0152895435030f661b1ca4aaa7785729e069112a1ed8f0109e5249539a062923c92a40d2c3c902c78ca7d6b11081232958b98e25498d1e0615588c5c27622ef25251c8ca43554ec0d2231c90a33170aacbd435789b13a6522622f725a40e5232d0398854a744aa6c8988d1d3e4cc32d2b37083a3c0c4e92a0cb9bc8499c651aef12f19657cde428cc5d7705)
(br 101
(k 8 12 0xaf147113175da7c8e87d22e8ea24ea0ee57aec9f8288ba7c4660a94aeccaa904fc451d89824e2ebb7b81953ea909f44aee0a1071958a742ec9f868911528d808a708d80a7cca274828f246a4ca3a2e9f0733ca0a9286580a9d12bd0b14451e40d5e4352610d589030312612958c04899631d44af54eb514745d053de520ee4449eca54732a7c426468b8f794aee1a3dc8bc76320e647c745353d8691f231039f8a59dca713e459968e7bca602a511226e8958903828a9a06898e93714b171124de63051131d90852d3e791768eaa44749f8d93a89888154914ec450520a7b89f23441ac62ebb22f1d8c83d837a9d8658a448fa2e52c33c0e8e9f262a4a6e8b9030df255251245e331d14a3dd175891a15e52a349f32aee5295)
(br 83
(br 142
(k 7 11 0x5aa0b2503cc0d21529032f56a242a54dc0440e0a0e64452363d552524b055e90331c16f033d90648d1139926bd5aa2481896a534b047a95633b8bc644c952485174d89322e81a42734489d927178c87331c399273724649c844ed298cc5c8fa2e1ed8f033c9291033d926894656a95)
(br 128
(k 7 12 0x10d484e64653d81a9441912484954f986bd14a26d194a90317a735aac4112b15a877a1a58a427352c2c67ea3c0d4a0e627ea3ab26581af4918b55e9262f4a581a7c3291f5297ac325a8c87340d6ab14aca4262893284b4b21e513329cc27a58cfe524fd4796c0d4a2444f88a869e48921a20c2dc0c7344ac56a207191e44f8bd619948c9192256a2964d9269f30cf214a732627b2cec3329152b11)
(k 8 12 0x61a54ef24b172222d461a56530301f49539c45de30cb12562e18655c45058192322eb10b131d0d5ac4481c14868a0963234450544af507552528892944d05928bd17a4c5552d623131de4c6065ec14222c740c5ea07315aac512098994e71125298ac43c9292371132b0d2a40c40d4b3d1034492952ac61b471191e54a2c56a294bd45c5aca481c1519389051115a888a0d215e90352c342442ea76231932881c144843dc4cca4242768f3182af5121dcbd136932222f4c324e534b18e94c0c2071f94a32b50558186b618bd4149ea3f1111b88881c7e5347399952a9f)))
(k 8 14 0x494992c427d0132c4488c145896e16f25415224f923808b749529415768d1193ba221c40cc631ac57948c2654f897aae5b9dd115d8a99dd1f25b2306591c4602a50b78290513f29044ccabb5ba264a23483252bb86832cbc589ef2380af48ca0252a2ea6a0a1625296f012ee522dc7b16a31d06b114a5492280b0c9f12958aee2217667129459013dadc47906c7819194051723223e81d6602a509f2ed1254a428cc145b90651d3e206b716e61a768fa0648a9602294c320c8d40c61c7d772904da45015b9763d986244a52ed3f113b89f26d251125b8772253e444994dcc413e734c91b25a98b1c8988c04405362344696261a0d76194399069b4fca57a95)))))
(br 101
(br 90
(br 129
(k 7 10 0x4e8f34a95c772528695a4a47d1e7192b53a870b14884ac663a1de028f10d44e8e172838b8a38958fca49491952c348c9478fbfd0eaf1250958ec64ad8b85691c4051f2311e17b55404ae839382f61aaaa0c8c9131d1165ec04436467c8f940ab50ea308e9ed2a2b525465021d4a523280a2c80af4b64948e9e7194050d379195848cbfc79a0329a5894c04405628ec6646a7)
(br 147
(k 6 8 0x44c16295aac64aa9195884ec455a2949eac6030d08cac45690711aa88710d88a92a3a38b118658c4602ef202404ca24a9892980a9d12bd)
(br 165
(k 6 9 0x2531f9ea4b471729489123e2c51f1d8ca544788ec65462328989b93e3e930579ba8d5af911d8f853a26624a453a264a47e02bd13a163554051e1ff1f1114051933c8c5550613a6756c5d46ef)
(k 8 15 0x125464465e6568b14a881294ef0d10679a02bd3e44051e4c48bcdc2251943c8d46ef28e9b9434d4589464652a56be4ef8fa2616289a451d1862753751a0e2e4dc8ca6e4ddf230ddf1f26f131554895541a3b17a891f3bc5ca7a869558c90717999192328ecdc7c9df1f20b17ab879c643bd2226ef956a031b0569e7377cc4c4dc2c51e53d552224c7cc94aacd43e527375688f41c5ede7313d2c61a51d1789925828f32ae53be48fa66ef1112c6aa2563b178c95526a7cab45e9f28cc744a61a8cbce6e15a9322e7c843a257a1295ec752aa72328b97a524892629bc65de195197ca8cc227f1347c569294663a41c5c1630dab8ad8bc8c465223e55a44d0d1f31979919112bd15af98ecdc9f5d))))
(br 130
(k 8 12 0x27e6281a9d093e41f2b9aa83cae51f17054976f922f114a893a7c99aec13f2399986959888ba3430e4e19646213338ba7d7208d20e2e93a475512361d0d5aef11d9491d7c89490326e5398aec49a7d121dc6513729aed721525c9ac23a6ef90bd2a66e2f4a940dfe5ccc55a3e451d377c91740d131d0f945ca55caecde12384a7451e47290a3294ad77a2e7ccdc49e427ca0630c46be62eb941c947b845a3445a0cf39388b0debb14e54d5159516f39b8549534a95b330a77995b377c8a715a14f5ca7ca779848d1f1d116f34684e9845c8f352a2d072781849e66bb2462468d20e4f557788d12aff11ab913e2545941a7499a464688d2c4b94182a959209728d5d8ad9072714a4accd378ea3e2f19)
(br 140
(k 8 13 0x811d4b1186102c37c962184c340c102b14de3f173e4eaad08bb0e224452913779a2c7b8f393b0c48c5d622ed034dcafbdc185765150d2e6ab177c9272673740c4dc9d8f8b147c5e3a95116247017788b11d3cd1727819373dc7bbce1a27cc312a2551f1d8ba944948fa55de86a0640c7baa6022aa8fc0d0d037c3577370915882426552a2e032791861ab477a0640e4abb7f89ba3ea550422e3e22e6e0ef337bc3447eae1624a94a8b93c0de624a89254ad2ae294959392524a957fc0e3a1ee9b90e951e655c2a666f7aa8f34a9bc4752a8b10e9b89fc75ef257c8acc7c3bc82254aa25572294294cea308e33a563e14aa33dc52ac61abb09f2a512294b14a8a928c3991e9b9377fa563f1d0a9a089b27c837c8950ca7fbe4aa0caff488f74f5721c49d146588b14aa3c5892aff8ed562e8d)
(k 7 13 0xad4942b5530d206569228fa2686a4aaca6ab90ef3a886d5cff474bd4a90322461ae4a99a877a06892e428e6ea3aa64b311173be7a98847d762ed2b17928f32ec32a8c52c84528bb32cf61b2914a9a9292a490ae51643455e6ab908794a6a6561894a1e4b01))))
(br 119
(br 90
(br 86
(k 7 10 0x10d40c7fc2404f409de133508f50e969393d4ce070526a4088ba4ec312a439cc86a0e7607fd562f4b49e5a10228dfe7328f2707330cab28d021cca37fd2e3ef911e52d23438950d2874f88f2961a646876187527c4354934a1c52e9281518772926924427ca3a4a042da3d5627cf911ec723286a04a498e869a50711)
(k 8 14 0x8b2927c9f49e855ac662a4a24224c716f34a070d17b55a0844cc50d46562465f28308946682224d22628946562465f2911113e4b116248d4b3d868f92c6329f1594f97a15663a1b032f5622969f2c427e923ec644d50d2f48196d628988c04204993b85889f4cc8e0640e0a2469f264895e827cb198a6448a262240cb116218e8327cbb118c92524abd1067710620cef197c827a644d606b12b244af42c6461ce3620c41ac41dc98a0d32c363c46029511e5391340d0525e61c44f955840d16a526a9914e5589961c46021e482a2c35a049a92d7c835a048b1ce22650b681847cba911e48188c6498a7a30a064c4abc0c61558446aa47c5c33d1c55a0a47e9757399dd3eb9))
(br 130
(k 8 12 0xa7129418834daf424491a0ca581c64819064f976468a71764194f315ea24949f298861a0d7630c9f0c34f9dc619bc4662e2c586838891117692ca429c9f3c8de28cb141cc4274de4f9064cd7719818833e427c92aed1214e61a7cf3315ea545589b4687340d3a44c53a268bd2d2712a4ec442548d61835a3517034f8999f281a3576b907330d3e21c5e9cc5c9ed4e444bd4d82463303172245564251941c46aa0a781c843da46418892e5562a4b961c468617669266b93e416e27092468b98648d2155869227091868bc650711186909234fd4114b338cc0d1ead)
(br 85
(k 8 12 0x889f258a0c93a069127cbb25a8c84fcd48cc44f989a9c92aaa1f5224353e48e024d5552449f4044893ef9227258f8f91193e577452061dc448ef034f88b9dd77355ca3426c4b481d054f0da397624b2324630cf2a78094330d030a71ee7761c8c22c8f61c443baed72a511e3b8772331f918aac85091fe91a0719589233fc81ac41e4ee81a968240c892e45cc0413cef099a9191214b4638ef1f7fd544784d9224f28d0228dff2504f1e4ef357c8b12aa146811a6ca6508132cd40a71f23c519f62e8488923d4e75122506c60d28f90a9622ad)
(k 8 13 0xbb0b11652ba86974ca3ac44f9aaa9c9489f30c4c98701889f24a4f913b115d91711f012ecc70672b91e638bb4ec450358a5440e46594b11d4817c9452541f458a9e8a7588ab48890d3b9231867740e02a50ff5d8ffaaa023fd3b1fe2a4ad27c837cd544198701113106958baecee3e45dc5c295762eeb22b3557cccc7c9fe8ba8c2e6b252dfe25652c38f8aca7aa5a550109da557656bfe060c78cc7cbd2329127c8ca5227cee14751a0c2a94a9f818418c32653f315ea5447d360ca4da64464cac30ca8b4fae4328a93b8a32de0630c518531dc9f39a657a2068b0ca0ca734ca7c27ccac35c92547c8690d92af537012768190d61847eb325172c3808c747c31e83038cab6468d))))
(br 92
(br 137
(k 8 12 0x12f29497852a9d3f1113a2bc934abe48b8107558bc0df20c74c9234d22e2031f2bcca27d233591a344d6227c88f89998a1242603352064d63ef946886a06ad0eebb2070152aac233171e641b1e9a07724ce70909f1dd1a27cc71dd33019a8aacbc47aaa7b0f70d0773da5f0312f4989927506c70d627434cf50652cee274a5a9f01be852e6b0109539a76ce07b35879205064f0ee4d54e8b883639cea29f8889315a489dc2b5263b95f3526a2764b4b12faa93779c65f2b518e8b86b8489294ea998863c265a4cc63a8eb529c2348392a6249e7a55667198182ac83aa88347c5c1653aa7147818836389d4f53eb58893d041a764a2c29d9a88313aa79ec0df305)
(k 8 12 0x1f292bdcad0d63ccff44529909eea526e8fa6a53532528c3889172ed277ca5484a527ca7a909ee14a29b1f4aaec7cd5412a7ba4e6e29494a563ef38ca342b4bb528818775d95aa5908a52ecad7baac48cee9b89f232f3222ad8f94e47ca723e8d14e9b91b3513e7989f23e53bccd6a50738f8a540c409ad4f119e842d293e507377bad44c89f40d4a21a26c8f54828f293bc7e06a555894a6b1f1533720719242869211dcafa190d2a66e4bc176549de6a81a563f234690308f47d3212b1f818f786ca49383bcdca791a1629e0642c8d2072f8fcd463a0613e7918e4f9754e03b9065d4aa96c78fc456b01))
(k 8 15 0x2a4ac9532523ec311f4f847cd55226b374357a63c2431d0358892c0cc78ea231918630c778190923ec34f9112949b63aac4f98e11f031358f92a47b1e3a40d0d12a0f6894651ec788ad4147a1a9e8fa1a63c0d4a5e90d31d030eb210c727e23130c70d29f3aac48682b68689cb48fc660624c8b63a955623f292ad1b4dd0d13d2554b47e5286957030934ab1c818448a4a252713085c4d1311639d42872922e0624d8e525031233b90652d19819c4a5881d6626594fa940e3292261a11e458899cd125b2bd8e4f42cd648692363a248fca448d8e94c6606b11293888ecdcaca97294a94b23a859cc1ce3e2b273a1ace871263d90b26f1d39c4c31d064592d4d5290b238cc4e6b144af56aa7))))))
(br 134
(br 95
(br 74
(k 8 11 0x127145a69694b53a85d0c3dd47aac4c4e6369594796bcc5d9522a66e19c9b2a68e29e20d6a92d0c4fc4e4e26c8e9cd4f1f09e3385513d5221ea945840ad5063bc5aa4a870ba7fa348da3e9c9e6813991f3ed76770ce3f93d4a5532c28fc4e4e3eca73cd5210ea923424f254398d162032713949e8a264aa3edac2763a15603255188d3ec3d8fe995da844e66e3b9297b84ae8a9c8a2bcce69b1e68e8faa95392b2268fa36732528fce56a28ebb0995daa48da5a20a40ce6534327335236ef9283bd5ca707f898a739d1df6cb)
(k 8 13 0x652e427c95aec8da569baa4ca26ea95cb2c5d9e6378bb2e68e1bcfb5ba844457211abb50851d772d1525dcaca3a1f27328b9194959e67d0aa5c8fa1527d424ca5b0f339865549095d9de6a47428c7332a7c50d1339a4e830ee5c8518ee8d50aee4a0b2692e4548439174793837a3576a182a742a4fa2a4ef84847ac454a744ea9c3b997099a8799728132c96bee0a0ff4d51b0110e28c7f9ccd2425029d92ab427d024188118cb745834cb451c7d1a16489a7c50bcc5091e53b2c658d25088d3ea8c21de64f9075d308ad1f4072691f54e1f4692866f0b21692a268dbbc4c87d5188723d42b70cb3e8cb4055a8d9c846d6ea728c778ef40a7c8e937799114b68e8fa749699627cad8fa34e628d1313e39916445064d16e4c8834f9291854615a3ea8c21d5a734e9a445847ca49d51a864eb5))
(br 86
(k 8 13 0x2e49a9f45da4e9a893b0d2a8307d4267a1ff374284e8ff24def3792a842e446a04ff24d0a20c41ae4a72a28ca4ec34a88e972a71ee40962c309d5d90a46c266b0f096c0480963392ec49c9e6a26e80a8c4d91e3b94249bde4a26a8893a80c4c3bd391f4c34266ef71deb142aac4e849a9cc38091729c61a2e938e91710aab0c35d8319a50a2ae9393a0c539865591b2d5cc1477a3a11124e4f1324ef75c8408d2ef142498d3274e88507fcdd1e0a39a9f493c750e43c1b4639bc9d26510578ee65d466a28dfe4745b0c63bcdd268d80ad41199fd355110a46cb572545398e9474448e92b11b1d35a1487a72959e8a8ccc8ba6e54539a3c75258984ea04a8a4d4724a8da663be5ab926e5a5514e68f1d828969ccbb425052542731da187d77a1562fb)
(br 92
(br 74
(k 7 12 0x16e3b9264ac9b658933cd5f050f349877578ce4f90f25a95936fb5da34968f71e7139b9f643d3711382a6e87c9e7a234879eea911f271f649ade560fb499870f2ec65bce324b46f43c8088b79cdceea11194989f3b89f398ef4289f2564066e87a4e4eb513665882a1f3542c82a6d0a1868bc3c95a4a8b987052ae7b8818bc64a39198bbed76264a3919888dea10ce2caa6c650f4153a9ba4e4e83)
(k 8 13 0x3ec43d0aa124a2ee322161ef714e278821268d3bcee23527959374646121677a1495c9deeb51064989327c4993f294087989380d3d2b4293349c2ee8b2b13e5dcb4ae933256f35783bd1cf743d962ee5a26693c64419e74f2672babca496aae1e6af2568bb2c5d94232d2b57d5d2d3786727c93a0c95bcd173d083ab91b4ad964951b0fba2cad5e20ca3abe5b014689b24c8307b538ee1e66f4d88d4192d9a879a356e13e5dccc83498cc1e73d1dd2b539363f8bb26d1a137333ed262ec939e6930ef2d22e7d94f57419753b05))
(br 101
(k 8 14 0x9b09f579414ac4ae8a8ec5d467113e1ccbb51952651ee9ba2e22ebb379262ee8ea126e2a8ca23495a2ea10991172aa3576515526509b2b89f29c9b32a161e2a48523442a7c54a4c5d865548a714732a7d0b3d09f0caa742ac5f608b24ce2a914e1de654f936850a31769b379268d1364dc4dcced6514caa182af49e854cad3d9b8a92ec799768d1175da0e3224a4ad1d99d1c8d98651c579375f28a57e3a6f15e8399bdc418b12a4c329de73708ca0e8a151a3a3483139a89be3b17828f71dc414811bd36a7024e724753654dcea21265195633170b14192b284e220cfe8c92b0de49a8552c387861a7c0ba71549dc43c9ca0cfa1c49ca3438aa63b3d21e43d338e977197da542567d518b11632b4a883045d47393e84190e8b8cf394acaca8a027746880a3c41a02a377899204439378292b3cd1d7b9842563a799ce32b5)
(br 119
(k 8 12 0x464fb414107132673d428c32666921c4293a34a0e0abd10a40a124050e194d2464fab517628d05099addf6bb4e846d0a5d907130b7468bb3794713a6f41c157a9b0ee28d362a9012ecca1ee51aed3a27451c056a26693d153902f653394190b49e024cd1729a4ec9d766f24e2e641c9e8b47146898bb99ade0aa10c328ee618651dcd422ee322eca330c89d7c14d7a49e026f82851ad4a19b853e5ab528a3b94222e6f51d7b0508144577194184de5a8dc04444bd39888d150a9f08b5b8859e88093e41a14419bcee445373924a5162e99aedf695)
(k 8 13 0x2ac42c3c5151d429430513d4743ce7a89d166e26c6b46cc31f61e2bea11e6a9a86959bc93c760a950474aa3a3e89516251a26650b31d15f95a267d5bad42ed255e96a176670ca4e9dc47539999335d93349adc45d195d8c311e9354933266bb26e2ed3a935bcf52a28e88d0ca389d8889d25526a917a4450a92a6c1dc9b27442cf63a808429de1e28f294cd4549576b78991726e26e725ddac4e8ce9ba2e930a94f9762f45da753626d8f471454ce3a808952367244d3345d76b78284d96e850654d81ee2665549432dcb103d99552222654d8655bc4d0abd03bc4d6eb50935b92b28e69089a156f1d4e8b710a9b256508caa95ec14618e61ccc33b8935b837c74619272b5489321ea923a738c837c749f4da554efb))))))
(br 130
(br 125
(br 86
(k 8 14 0x54a9c54b1c55d1e11f3363bbc4e5de8caa31709b9b841bbc8d5a96532d03237394b42e5064dcbc9690190cded65d2729e96d4e52d8d903207619092f4dc97a6f430a998ca99cc834ce5a65bbe4a20ccb173038c84b5dea89a48ca4490a5ab98ba042e47f5d86320c96a3a9298e1de367325ab94f9034e44192d39bbc3d8d6214e6a9538c723663af4b6a3a4962e214a19ce372d4dd1c4dd473997645d21474aac6c4266f6d5487729d3726f21122acc5c26ce654c6c13b3d8ba8f1da885ca9c1deaf2f2ae819728ec5e3293)
(br 92
(k 6 11 0x242950404839ba2e9b3bcb74acb490a5a24d3e45d762329324a27e5b473a92d32c8331c26d8e33d1c22d22b794896cdc49a5ab780a345d90a49921819472de4a2dcbb40c41a4e329d)
(k 8 13 0x20623a77a149d5ea9c51cef4eafc32d1a23a5fc0d3b1923a2de5a2457e6585bafc24e5ea3b2d1a09f24e36cb0a1cdc32c6d0aa75ec0455ccb40ce24bd5740d3a9b89bb2c5396f0389881adc54b2c968bd32c4ea0e8aef8b853cfd474dc428b729e064757a273471073765d0c429965ebbe4a26e5396f2d2f450e6f1d44c214af24c39af54f1b808a2d5c29a4ecfd4f03236af28a5d8a2c5e3acb8ca543693d2e8bb46845c057a23b170da8e9bc47632931deb513d8b8674dd1749a351e45d562874745ca3a131d28e1bddf2528a4997628b178ec653a3bcbd2029ead65d12577a326f137476388f27424d3a9c99c4e6864be32175399ec744e6528c85d4e67a9111e558774eaec479568da3a4993989c056ea1)))
(br 128
(k 8 15 0x1471733709365a6f1b17e2fd432719649d434f126578b950a5435942bd0bf36a3a2e65a15caf216499274590b37a0c96942ef0a350afc1ee8f2e65651e36cb46828636cb5e9430c75089ba1d1c65cd423cb92ae4e9356c94508a12bc933690b1272709b2de871b0e624c36a864f45969278e9791061e65a65d0c969268f568216375512b430c742a0c63a857aa7093a9d265788ec9cef1de4b51d93a3cb95084992aa732c9498ea15e92b08323d4327174579973524d5ac3044ce6932454e4a97215a53cdc56b1c9a91a96ae4538bd3bd2a18d5a13e49d268d5cde4d62b4a72e44752d539722ad5a8509553af4cba18ad23a5c8b910b1d56a4c5688d2de3685cb47791acb4782a9b4ad0ad26f5924e4e5bc7453a26465dec71de85ae542b5)
(br 119
(k 8 12 0x1459ea544ce2e95ae423e2e2ac8323e4aad1863b842a3e2e54e4a4953710940851a064a8f09ea152251cd34356847a5f3d50d732d14e10717252164914ec952a28cc331d5abd054a3c9b136ad999215150950c810f7a1ae40de5aa668d8c88d5c899c65254aa3e560e6952e44a95a5c9648c97227b452322eca99ed64b94aa3e2ecb156638da5a88baac61b1d5a5e89491363d544f9333dae495a6e99ad7192e8319872b08d2f62f55106998da1768f31d1a5e848933accac8b933939eebb4ec949984194699a3431aa649ca961a765645d3327e99a7577193784697a176bd89ca44cc488aa830bb3194626d066f92a7489b1c99a26b9a38b914631a745c946672665193329e524ea44479561434ccdf254eaed6ea1)
(br 101
(k 8 12 0x14550c6b23c9ca8a5157ea7252478a723e7aa11478d93d5466ead12945d1a45e7ab915a5c88dbdd375091b11a4a89356bdd361049bd64a3c7451ccaa128e9b902ad09f4ad471ee6f4695ab9a18237474dd728d2124253726f1b26eb93aab66b251724ae8a14e99a2f45369035448bd167a266f706f47c5d378e850bcc50c756a23a2a4a179cdc8e9337997611e509843aaa4bb95bdc5c82eed7452565dd6449c74b947837a3cb950c5d1a2d51d22ea1ae55b19)
(k 8 11 0x13d0933aa524a6ba4267a8d2b427c9624e834996e24cb74a93514f1921253cf4ba9d109468b53589e9745ba3542af1194a42d88f84cf51a22e53d548494f3d569430f6a723c9aa32574a7a1a0d3b0315a4e8c2236122b54e4956a2b4a1095a1952a712a569425a84e66a8f2864b2712a50972b7819371e69bc6c4e89d51837d4caed0e3b270de15d8ec9e862452b24f1d519e75712250972474b92853a2e56a2d5254a8b512b40a6aa75684e96a285433796f1d93c0e32bf)))))
(br 94
(br 125
(k 8 12 0x206b717688a36ef0955b89b12ab79ea844f94e2d5420b732a15360ff8fa36ef4ac04499fe202850e6954d87909b7fa369577ab42a4b726d0a5a8b512f3bc6cff6588d0de5aadc9b4a8950931ed6e9d1063a96ac7508aac6c2350ac7039a6c9346bfd5b1d0c74f893568468fa329dd961272144d4e31d2f4dd1b126399ac95063a7c329ce8f134d840d2ab55b8ad25e406426b0b797a8f131474f873538ff0e637a9d362d56e95a189b03da0d4e2369f4d89f56c4c19c9da58b527d0a13a9f20d76145a3a7ca3a025a8dea739a55df25)
(k 8 13 0x2b6d661a528d9fea709531c65968ff31c93a163290b63cde4aa124a8e89bc9444e6f1d5bad48796a2b53746c5095aff1429b236235fe5ac065a1ff372d49b8ff5ad0e4acb1fe5b9066189b2b456a026525641a754631d012368b91163d542ca3ab1c9d43965404752b49b1369d51c943b8bb4ea5449cbb31885a22876189595a5dc94297654a5378bd5501519965a13a31c51bfeaaa11425392a1f547010959f54653895833b0c80a8cca8718e83508a31cc519bc8307320d3b4b16e20d47374ac956aef))
(br 90
(br 146
(br 95
(k 7 12 0x139474ad2724663a8b1fe938ad8ca1644423b2745a8456b2e866316e8892742cb7509278f830a1ca765c4c44e6a8c913778ef29d37111a5bde164445c9a64e830813e8d2101468753ecd51926eef6584a9ec991d542a31f628a7fc45097791b2351d8c8812dc5ba4ea3c44cb12746c7e2608f569d48d809cc43880a1cab98e6a2346f17256cd48115aff8ca162c27f8ff0c69d8ec645cc064e0e6914056f03)
(br 119
(k 7 10 0x4047d09d222753ec4ca311e2021d4a5a6e61959f546cb06d1f602106f70faa3b2899a68c318e8311ea33a84ad8641a1c1373ac9d4b95a8d3aa1026d944cc065a106cb46826f271474b95a84774ea544195622647aac5598e9ba0dee10639a7d2a2864713a3aa3c63a0ccb1351c93911f09408c788b0d0e1d4832042050ecb0833aa8420cea4e9a546ad)
(k 8 13 0x8e57d1e97352564acada593b2709f23e9656c2c4a69a4e89d56c64254f73e8959690b4dc950938cbdd1a2350b1062ac83a1c649388781a16126888b68f9588d42e3f4b0f728e6a23c873dca37f8a5c6447d39368c72749cdd5a4dc4a9464b451cdd5b0b2dd4f011134055a0d6a111340eda955b8932dc2863a56c4c81894c5cb7a593a958cbec5ca02518ff56881a2695d2d370b9a5a6ead12b5192a44d7256a028d9a852e5b2b09921cdb010a13ac742e52640ab41846795a3a5ca0224c7dbfc8156a3632cb)))
(br 142
(k 8 15 0x5fbec0954ea4df6a1075274a8a3626093b0d45f6ad0a6a4d034a8b7049a5696ff226c712a9d508479fe750934aa269d5680c6734e8735696c44eba274e677146899fe22d3aa1127a9856cfd2747cfb16f9fa4f5d4e92b50dfe2de53035f8612a69b9d4308ea81bfc4386b9b8126558b9ee8f0aa39ca428d1e39cdc518a8a52554987761bfe9655d174a4ff81a5410e757fab597190935b84acdc428fa3b8a3a6efb4aadd4e234539ee7f8873dcff50c659622c9916e911fe9aa6e9396e8f0a3938a340d272dd1ea10e67d8b71472750a557e2fc49a3c23d273725e93a7e24f533fd0e3fc5d24e6e49d0324e9fbfc43b1c24ebb372ac6443a5e7f8ff10a31e068f9a88f2fe4e3fc96cd450927279b98c49ea29689698c779b88f44d1f11f432ae50cef37ae9377da355b01)
(br 128
(k 8 13 0x28c8d96e851dc4bd6e20c31c8fa5b0c3ea8ddea112642ce60a193d147796e7d518f349d0308e1f5038cc2c22cfab758a9c28cc61dd1a7791f46c81a3e8da5e52dff1943b2c479264387fa1d1a28c21d461463aa3c939791c4792623d46630ee8d3e839cdcff1eca990b9b893216637f847a3e8763d2c479561ecab63cbd22ad2c69ba161df1111f0ba590358c49cdc2068f56c2e5eb90a37f8874450b1432723673a28f32530323646d1f438f39b9cd2212a8311e419d4990e681a3572bf)
(k 8 12 0xb917243c8ba1ea15bbec13b1742c8b9114798e28e3630c13cea2fcc2a37fd55424447fc5c39c6c2051b85823cea4ea8e2f495689f2b44783b9cd3e950e6bf5cbbca598e43d6e40c81ac54e45c8b93a955c85c8957fd2d5a14628d2f3991754cffa5d5461946033a3eaec328e972b7792f3cc5c95a79d7454cff4893715e43bfcb9959373fc49ae55a79d2c5c8952454e4a4ff43c0d9620d5d0835c98487c9c2b5fe7310f2b4c639d4c3ea8c18cfa47d37278e6f315a879e6948a1c3c3b90ead7fc0d7f19))))
(br 146
(br 125
(k 8 11 0x24c4f9263fc93469ac29cc78f89f32e8f132ae5384fc4e8ebf0ca23eff46a54409fe888454987324cd64452a47c6393b4789a6c25e65c4d0246d13a385593b2f51cc78888d2fdff432a69d8a7498ab2e4c78891127ccb1cc1275339d5e5e4fc408b949c844e9655ca562e25632e7e9dc84bf7fc644448141a862458610210639b1e8f1f143275564fc46261cc39a7ccb20c3b9968d4a8a998d1308153913a39cd7eef)
(k 8 13 0xaf0af4d89340d1f0125aef13735b2c31cef2e51e2e4811d54e4dcc71c46525449a6e75205864dcef2e4c71de813ea0c639fe1ee8f31c4dbfe3206d93a4c4d9266193951bfe6e4dc4e490aa66eff65888a3c96a7421d86c73fc8b8a37fcdddea10539cc9f3dcea50c9bc7c9ba8c2848f9bbde02142c350c8fc4c4b449e22473488bce48891d42a30939f622508852066ef777aac1de653491a408ea0a14ea8c8723c8a10e9d222434d43fd1b550a3469ac4a9373fd1b1f051bfd1a43a84939034b6022071d0da40ceab922221e06558ca3ca623c31aac87234a49062ba045088151831c0d1e751064387718d56077a4aaca320d029d3e90b3bd19233791192387320d13779527d25a476321a48640ccb9ad0c4d481bfe320e6875496577d54a1a4e85843d055554c7d4ebf))
(k 7 11 0x444952068fcd4888ab2744ec0e6a7fc650917e50a3628484afdfecb25a2aca19b8ab4288f91ebf2ae6a4dc2a66ea11fe9aaad870115246ac24ed2f4dc4791b2d80852e5aff8c863d1d111434dd1e46936ff04f55a4eaa4f5010c72ae7a58d54b2a7a444ff80888cf4b1aad7c226c7a3955888b17fd0d0a2329d11751eab1b1273723250d7e4650146bfd2afb)))))))
(br 125
(br 91
(br 73
(k 8 12 0x5aa54415158dab425a854544aad6370110a5a888ad5123c8712154554c34485421e4428f3215d90132c96aa23e90e890f225e3623b4b96a856a12f659431d2025095a55549940f32d4242a949496126710e4d8433bc3c154eebb20a92a4492851576909dd2a3c90f1d50a74125414d72b2b612415155788095a7b15a71548879ed3a485132271509b978fa20721454e305488ad43c96a13310cb112448a897abe5b010ce3591a48480cb4cb7b20a89bbd0ab9)
(br 129
(k 6 9 0x4bc22d5225e8b5f87b22ea3a2d4e4843caeca90f6b550994879161132f5f91d43c44a44bb50a741ed5ac70b62550525ebf45856cbc43d3a952571525f25059979222149156c14f6b9)
(br 137
(k 7 11 0x872a491090a2b012448aab6a645d6b0ada88f284d4ca6971155695e15b1515b094b92115b094290f4e90508dc152b1548a6c4e90d2744ea25522a4b527542284a8c3515878852d42e6a24be36a9808243155ca5c5461a22a975caa55a20a9289ba562b1b1424aa7492a2ab9489ec11353298a1224d63b8ad438a7a5e33050c9612234912862a13aa1a2d4d36bb)
(k 8 14 0xb98aa5cb52748095a87aa44ea6c2a45fc55728b0795095a4daec31d425c916658a14d87798ea12e4cb26d2212242a6c5c98e7b5684ea84b913613a7b50850ad4a965c741b52e454f21ed52ad1120da2553a894d8eebb29ccc25c4ba455a2fcb94e81218099516cb21ebf116b954833a748a9729114b4556a5493a63a1c3c848ae49d3da5d420ad5ca1487a74bb25e0b915d2f2d4a8b94dd1b82a45364dd2d0a1b29125aa6eff15a8e8892b4b925ea192c249685097e4ad5e570d142568b54a945908569425ac765f1b12a5a90d12b2d56880ad4a95fc3c568ad29e569965aa552220248a55722443ca5c6393a8716a4e8cb489769550c56a60914e976a12e41e52e2a4913bab42553a428972155a2257612e9548a6e6663))))
(br 101
(br 84
(k 8 12 0x514a12a9225c90f474be475161730330c32972934fc5c61909869478d9162031b0e30d0f25a9cc2b66e9090d389294751b4bd21809952677101929054f461afcad8688524dfe08534843a2c4ca3c0ca2a4a42912c31092fa4cca0e23e926425131d125449d449a3619516194b59fc044490949ab4e6a715a28f294be022233d2aa82ab441513486362231d84c9440d164be37013288ecc44264a894048484165e938dab4e611334c5456d449bc24b0a6288899d8d3750d161a20244d218da13250d6505215686d5fc5444a0256c157297)
(k 7 10 0x50c542b62a9113e5697228e49ca50d3fd7615b2d494379fe2e4ada8c552211253c04931314a97e20d62ff5aa34849125c9010f31156884972935089921a889e458850cccf31512f4bc25761432512f4291b3fe4a3fd2b2d17e25c87568ad3485fc9420dff3d4ac552228446c735fa1c21d42930a104b39a46b21ce224bd0549a5d6aef))
(br 86
(k 8 12 0xbf27ca708592b1cbb0c75dc54489438aa122450622b437f88da45268d050972970a192c24142c725e8715369151114b91196a434342846e0a5d3fc1ce5a95085226416a2978d9732f48a6c88972285113c9012e482b1cff18f110bf399271b489051422b2894f52325848a10638dac449a22b921a418e67fa227913d4cdfebb0831629721cda42b1c31cff12f37a1895928938da462aef1318d88d1e50a22265222c706549a225468f1baa91d4451b868485732f24225f01a8c6e0a31c5fae44852b4dea22b30d3fcf343079093a0c4ca392755998a8a4c49941aaaa3059bc6e2a2234318e2354e31cff4390c63c84af1de22b473fe871b0739ba7e1ce8e31c731967a25ea177c264aa9)
(br 76
(k 8 11 0x17e9d92c8429cbf4ed14419422754e5fc54968bf86873123132fe2a29cbf9285f8e71b7fa3480824ccb13065a2c461a203219285aa2b01151516230d0ca4593f28f1b2758622e87255faa4429524049124cbf18e48c4e2a1225d8bb80dac939789522641977452025c92b15888bb1766d2442ee8aa922a909764886554d0e4a9b0b58d9114be1216b1b8685f94b2ed2b1110149a232f968952fc254bf5a9224e8955dcb4123134bd3625cbb508c35fc264a1cd1324c2e657110a126e264a9135fc962aef)
(k 8 13 0x24248963431134864a225311c4b18686580aa4538a7a18af31c80a0a90a9d5220248a3431a5d36b91261269f13691898a758bbc1123cd154e177614c50121a3c9c431eaa9288dc4e1a8921e1630d25f3d4fa026514eb954832d0d2f12295226122974a92d97ae53625b5b0659e91344d152f06546e262765e9b12eb90b99691b2e62a20c9f25ebb2e68a95778a129cc709553a7411542ae52e0958b9154bae52222e4bae492a2a4ba853a2e58e9b24a8d82268a8786847512c72269e9134f4fa13f25434e217e3cc750f44d154e24a9d09f4768b0d5083ad1480c945097f155caa44354245572254b94898e4945cc5489892c4d3e13671224a18ed155229c4b64a27e8a8925ab910e44e8a8aa844768a172851cc9796a2a954ebbcf711)))))
(br 95
(br 134
(br 84
(k 8 15 0x88a131d21325203290898ed44928cb28d6a87a0b3111a2d4f20fd5d55198bccad11a45c74ca4c51d3a91522a4dea216b314967f1323a809e6569fa848ad3cd018ac7c10137d066e5050192a631b29a569014c5330fc394c22c991bc95a4ab7a08a0c94b5416624245ace54241482d4602690f32b64a46c3ece41f672f32b60a0fa4b2b62a0fa26f2b61a4a571871d3a9fc58a2222711147899478da5626cb12866ecb0fa26d42a33a8cb28c28e3628c9989d1c92a0a5d23693a27114f8a11fe2eb2c84adc58a62998789bc6d251519b85d44d6492841162a0a665612e539331398d1c4488998adc3cc45e745)
(k 8 12 0xcb18c7310b88a0ca0bcc17347799322b4b716f413cc541e6798a8ca22a9916ea12ac243c8890aa992886713e99041a7d2ab93087914e619d4459869558bf4254c2848514ca4c52a617e82347f308f3091f62a25c24e9594a654124a3cc543087f8ac2542a3186173431ccc3a38b14184491a7316283136212b120ab941975e611d92c9c92c554608332a5c28c8332c9c93c945cc55325050f12539bcc79c441fd46a15ba744b84b9a4957e8fd1fb113d898a2280931445014b93a735b90b12a2555533bf42350612f113dbcc1f51a20c6722c7e9cd2acb5890b3cccb13a0eb11859dea3113439461e433ce51525cf6b7508f327c8fa6e93a0c9ca623fe160f6c3202a30c288a028393954519394553b2230b44c96c9d06ef0a320cc258a020dea30c28a8fd93a0dfe8d11622a7951add32b5))
(br 128
(br 90
(k 7 10 0x1eec31cd2f13250a8c8ebcc9288939adc2a54623aa9658910a1264cb1d5bca47988ea64a15183bc2c44942474caa961837a34ef24a4463a8fa62a9112b739c6c45925418449cd6e16e8b21c83658155069928546ff)
(k 8 12 0x24b473fc24aff50a8c15532508a1518b716e9928e2b5fe6d5cc54618ff1875512961a565a1471b22c79a36c38288fa2cc30a32dd1628d034c987550aac6d33138a8f72367f91b2e67f2722228dff0b11b264256366f518ff61bbc1bd463cd5d2367f9732d98942b792a448d8cb7f8619325b95d88996aa1ccff14298aab1b13f2dd478da969bc8413bb594f4fd6e28cc33ce8f1baa8f718679c6c45a363fdef1d9bd764a1424ed2f476ab1b3fc8f85ba46aa2dd42116cb2dd1ab98a89b22c8d9964dde66f11b44d9624a654dc1c492a84df1b51890a4ab9125aac6de7471132e51b2191b273133782acdd1b79ade0aa9))
(br 119
(k 8 12 0x1f522b74444e911222c348a5422b431fa2a4911ce2b558d8aac752d152106c348c55fead2124263a28e5a30c23685d565a4de2aa37f83fa8d3aa1256569fa25713848c34e888a7c8aab55212f8a9fa7b115444fa849cc88b0d22b9073216a38d895bfd1b28a5ad0c48844bfd6a4eb0e222bb550c37fcb488850e5b3746dfeb58e85a9871d49c16b53399471b2aa398b54e973137e873274cb1094e626b70b916e9d89bf60b312122dd3a20ccb0e6b75a8830c2a326220d12b50c398a753206f8dd04449fe4ec44474ea2753f315488d8a384aa451ad46192d42546ff03aa3a7f51a754227e2aa147558ac4dee20a7d28613291554d9461bcb739c6c5b9065185b946951c6620dea350a748a88330ca384a5a22a28e172d1471baabfd2325)
(br 137
(br 78
(k 7 10 0x16a9508353932b923a798711e6b9a0a0b2512a133155c8a328e79d064b1f04fd1e4a40c9f5393725c39a9de616afd28e93c95322554624448a6c414b523a4fde72544884c15255c9cd6f311255b846925489bc848f7929fd46a1)
(br 92
(k 7 10 0xb728e284309f56f1520aa3a22112611f4a15bc244ca4a265258d9ee4c612fd08493347196799bc424f639ade2a16e37c6cfd1fa1ec735bc260a20afd10584a5c8dc9c27ce628536f71093d8734dade4a911214c6aa1e656837d0597470fa488ad46ade2a514a7236ba95b414c42beb751e6309828a114298c148d9ef410b79f9ef550b75083f68e5bc6cb094390bdeaa46cf7122b7a09b64aa9)
(k 8 14 0x152cb0914aa8c2554620a7d5489549522b724a49612113312b5fa13750c2546494fd5a87bc943de4aa312e7b925a3b2c25c96b71423f6623f50556cdd526516a7e884a5d522a428eada9a5ca62b48492ab128414f55568fd988a38de5bd04a3d564aa90a94492a50ad47e96e988b7aa8f749d472de4a913d8b12843f6625ad4792aa4414572de4a914d8b516a950fa48ab43e87d4c8378ae7148c9492875a296a90a12a151c6c5696e5894632c165099892eb711b4aac56a2dc515e6414f327ce2444fb25082bcc5ac74a3a7cfa1c4cb0f638bcc79a3ab744cc424a9bc7c44cc54e20b31849472dd113eab5522a4a305bce55d82a2a7d0b7056d466f3182c245b9ee3dd270de3ea0a0defdaad1c9893faa8fab78dc94798a9a12976587d5bad52273)))
(k 8 13 0x245092aaa903ecc552b52365c9fe12e914d898bfd6b2d1522a5492b3558d89115aa97f89b25c223554baa573152061ff035a8a72c4a307358ad46188725d6a914a90930d37122ff5688b186975cbf42e4a33096a22a81ae4ff4891f3dc8fca415a650caf384cdc8f9ee424dab928f1b09184bfd520917fd4c1729197848ae67f032569bbcd6e284b928c5085098573151113cd6e4c8ff50ad481a6e16e738d83f9365ba53155c9153dd374b4b71ee9b7fa448fa067f8b74467e444ff7b937414ff8daa68646d1f25498a064c636206a94863e8915a23662112f327d3154ae40e6952a6898d8ad4b45692a41947377f851eab1b12f1f107375ca45fb25)))))
(br 101
(br 90
(br 134
(k 7 10 0x99bdc8f8a72dc97a3a7f13237050a12c5de2856e4cca8a530f16250cdd5217680aa6c2651135b90f21e5dbdd0521e82a2701549dc9885dbfea217c7d21e0228c2f8faa75884990e1f4874ba856e0ee651464592e7d0f729d16514694ba85532b)
(k 8 12 0x912c49ba371f22248adc236aaac31d4556e4b44de3a6577a841fa77ac52a1de6f444b7448ef2c448aa47e92d4449177a54549037e8a923ab73f62625a82c5d1b77a24e629e44bf48e8a30c244a565aef7fcc44c56e26e9712e753cd522dcef16e4baa48da55222a4b729c830ef8da5c7f89729dfa25dde5b1fe7e91b3fd6e25dde871fa45d0946cff988f71de7ea5cb748cdd120f39b9940ce7d26e7b21ccab71374389ba4c9712b84a1ccaef50c9482a3a414a39ef1d5490f44d6e29c4494e519bc931465552eef05b3e8f792a3a1f60aa91ee2860a898891f4a197ade362571d277150b129cb5ff01))
(br 130
(k 8 12 0x12142492a62fd1094d91b263137ea9c24dfa215093f636ad0c29087398a02b721239aec2354e8b9175d90d20225a8586a8cdeb109ba032112e4de4a77c24caa10b73be124c43dde656c8496a4301428613bd13227317eae438a427787d1c66228489a1f31109989432508b8792f43def0194812ce6224973ecc4a107ba128979c949ea627b844cc4a184ab66e2844489f2b5432524a1f6724bd261f43ed0431d0d6e16ca125caea9e95a72929be8f018d830a7a84c4d2511230c84898f392a84458569fa2e8fa97286133111643d217b9418dc05724047d0fa2aa843c825a14550f4de711315689311b43d17459366f38d444593389a2e544b18d8baa84b195d161aa9)
(br 135
(k 8 11 0x224ad254a1142214aa942a953c4c9ba365c8654a44890a4bc6cb9255362e47fa448f96e2de3650dfe8580cb48f83cc4cff5694212a97152282f74bc4d722349b2dc50cc37ba269712b7baa44ee5a28e86ff80c54a194750d3626d2e264b11764b96ea18483f8e35122aa0d0c50adcf21469b2dc80ae4a1ac50a1e4a104cd44ab55212851311c43aa7aa151895d0531212a1899634508d1e4ae2a32b4cc55530d)
(k 8 13 0x1de5bc94951318dab4196aa5d91b47e530111f45d464a911405ef0d2028f88fc8416ead90c5e6e4065247c7ecc4aa90b018da242dcfa4492a40d013bd1f45c7d2655a94851a6c7d24a5ba24518fd61a54254e6ad8da4423e914050a47c8fa2247e032f40cd621440e867ec942b5037ec7e422aa50cfd92a1aad405ee44447dfb2108fbf53e610de61a452ab924a0f77fc95222dcef14648897368915b8910c294a8ddf25848569943a826e2675a2c3428e128691b27a95c24f71d4f35c88b46cf715a1ee51bfe3a79c24cb25548519529b4ac51952ad1863dd46ff1523bc89d352548ae62a186971845d9de79286185154d88bd2d15778b75c47f2545bc0d2226c8bbbc3fadd76ff05da6e4a808612ec519e6970c24b976ef848b712e5dbbcf2651de3dd364956e26c80adcef4bae65aa1))))
(br 119
(br 130
(k 8 14 0x9d14d2b19480a1a4349d92a9c4c501436721ef0112e4ea464a9b08487f4dc953a4244a49d84c94caa12aa50a1a1430992915a1816e26c72ec63a0c84a8c8498c5d9375190d31d064ba390121a21c8363a843e8a120d86912e9091950d12eb949ab4227314489105a94e9d89cc52a28c9331d5a4c44252e61889cc4de915cbf44ae021cc9721a9356826d2e5dca44296a2ec9354c34425762d50153886aa497569cc1cc4daee629d4493125c6f12f1bc9794897639f4495314ea541e4fa2267d63ab52225cad25a8ac044ce2e25aad3e899a26a19cc399267d4b8fd37a4572177454544ac9415a4dc4d8f39084d245aa13614953a2a449a457244c9363cbd42b7)
(br 90
(k 8 13 0x11b4496f132c480962a32220ffb39849d988b3bfe022230d1fe8d8bb4c8ff46d0a5bcc48d96f01448852dd220b798a7428e02ffa5825f3125e8dc0526992dc2dc6f80a8e6e95186296ff16289a5ec741844d0f1b26f2f2261565ec7499255847923a809f45863a80a1c425259b84b8c2186aa80cb4439069bc95fe4b443907254ecad4620213a8795a8c06b80c6c8ac4d8e25ec796892a1a8ed6480a2b2f9ba4d6ea1)
(k 8 13 0x17680adca31123e9469129c1fefd28c30ade628088328e221ccff1172c8fab7088cf4e626dfe46cff92a8d22950a1bfcc7436228088ac45014c8ff31c8fc249911b31cffaa9f522ad22a42826eaa912b44cc065e26480adcad1012235549a15ee037a6d23334aae451a72a2a1228aa32744e54656c261a032bdd46a912e549223dd5a5b8754a5470912f3dd266190647483425469d92849cbc6188330d8ead04ecbd26b71ee24a9b4ea8e2a2e498a4a86a744bd2645479638ff0f2c75da644b9763284ce5e9b25e8330d8ead0914d88ad050913a488da256572550c95976455254dcccc62748ab1cb9aec4acd69749adc308f2568c345d09213252121b49192a6c84986ad7f861a2f4d44484c94889118b83f9649120c37906bb92a6d3a24a61222949e48e898a23174252595909495769d32a8e5aa1)))
(br 128
(br 83
(k 8 12 0x4bcb432d549bc9444943051424d8b93fd1a2e463a84c3151035ca162e5361364487fa0c8d589432dcb15ccb44d91a5b973158792123618f27a3ac450e5a3cd4390ae60a8508ea2b138d85cc561e2b450e7e45adc89a4e4851d9bbcc1f69e2e4379f66e1be860e31d0d6b91e91d10ab92981bca1a79414e66f6b0858994679d1cd31b82aa45194f5884aa271144879ac51a2547d0ca8720643d374991644c8739a256e1e65ba371325632a8c1cd6e1f5e64747d8dc1552b5)
(k 8 12 0x912a47d0a99291f44e2a9930c54a5a18e911eea99285198737099a18c38fa262366344c8330e6ec78aa848a85ba1a7fc5532245870f0972c50a4889b44d5231c8525a8a8c68983bc4c4ba6e3620c41c4d8e9104bd1cb753e2617536a93e88361c149091b2de2a04ca6e22264c35689b5bc561e10a9b15a831325ba844c95a2644cd0d0b3b8ad4450614322e22851211b686ad2a621686b74da5e5a25c89abc51d2e9b048a0d153e986ad12f4ae2a1872b0a1a164a9b90bcc8a88b5482bcfb1589845a14458de914dade0ab9))
(k 8 13 0x492a50b1105b9e69d288fd3ccc22149d88a544dbdc136957e849d0b8894f2b5fa79a0d0ab10f32de1212ab73cd3a3cd52a11620934dbde365b9092a51547de70f09b8d9e626c8321eb70854da4a95bcd3a2dcad13128656f354c142de2a7e8b726454a9c7996e42c2449de614e8d136a15bc561e1369127c830a72593e41d143794f154244893184ab492898a4ea7262a9a29278a89d244850de8d16514f4798aa50b84bcc244f3378913cd422a498952f3a287118437a4479922a18a8b09848795a0d69779cc4911e648a8612b72c22469220c308de91928a924479a8e6f09d419844d830d1cee2b4a73324e9f8af2768ea70f39b949978832348524441ac2a4a268f0998bf60b13)))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1.H4 :=
  fun r h108 hp hmid e1 e2 e3 e4 e5 e6 h3 h15 =>
    OMA.W315FirstRed.closed_to 117 (by decide) [] [104, 106, 102, 107, 105, 98] (by decide) OMA.W315FirstRed.r_bits117 OMA.W315FirstRed.b_bits117
      OMA.W315FirstRed.closed117 r h108 hp hmid
      (fun q hq => by cases hq)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
        · exact e1
        · exact e2
        · exact e3
        · exact e4
        · exact e5
        · exact e6) h3 h15
