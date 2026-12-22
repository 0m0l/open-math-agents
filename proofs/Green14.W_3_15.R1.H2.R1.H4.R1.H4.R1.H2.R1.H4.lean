import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H4_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H4.R1.H4.R1.H2.R1.H4`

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

def rootR121 : Nat := 0x2000000000000000000000000000000
def rootB121 : Nat := 0x2000000000000000000000001fff440000000000000000000000000

lemma r_bits121 : ∀ x : Fin 218, Bit rootR121 x.val → x.val = 121 ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits121 : ∀ x : Fin 218, Bit rootB121 x.val → (108 ≤ x.val ∧ x.val < 121) ∨ x.val = 217 ∨ x.val ∈ ([106, 102] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed121 : ClosedState 218 (rootR121, rootB121) :=
(br 104
(br 126
(br 103
(br 90
(br 81
(k 8 13 0x314ba6546c1acca8dadc2767b9b909474548f69f8d896cec9fa5b1347d331279d92745cdc18a9ea7e764dd164749ed0445cdd6f1b34c440f72d1a6964789f23e42a06889ec214f65d2b2a3a22698dc148191f40e0a44d0947e6a1ec818b69da3c9d2131b2e90d14e25aa49a503a0c6d6e8d08c9a676466067a90947e6a21234c6c49e331f0ac9a64a2373d8cc0e0a2330d27649d173709bcf4d284c6e228107ac365e8f82d8d32d3d503a58388ca16e5e870d6435ea8d1412d9ea811194088cd348d27b41869a676137328e28725e8110386a340ec839b903869a5162049d0d29d9eb0d08725e7e4b696102699dc4c4bc7c4349d9d89d8fc0cf612da6a229da9c4b6269bd0415d023d88b25c9ea24d35942636c9)
(br 69
(br 75
(k 7 11 0x46cd6419d47b91f82a044351b978f6c909a9926b5ca345c84f8f7113a9092e4ff46934449093a8b9408b94691b3fc3dae592850a24083a8df1d44af45c9fe8d88cae50d3fc1ad922568282a3b1bcb886a37472b28121a8d9215cb265e10540cdc82a3a88ae4234539130529947444c935c6e9241482d1c811728d84392b339bc45f669)
(k 8 13 0x7aa0648493bdd7a9d11b4dc7fc74ea29292a6e75405924688f22434a556ea924e21b2f20b03105b0c9d060694764f613fd1ba584093c46a3a4761757296429531b03cc151d2e85d5e92110b053a8214f30b408a0cf49517305468954148cd743267a4ad24b2c84d3279ba9c23669ac82bb378c93340637595e8939ee2151f3726e62a7b1b8285b10584a1484af66a414829a4f52929c8c5aca0284a150215f20cfb99c344cd2734ae427a8199a4e828a917b277bcdc54972172f79b93d7dc6e229f))
(br 89
(k 6 10 0x20485a74204a90652e90288a7c9d3fc6c40887548b95382ea0c0bf1d3c89e7b2423fc818c9fd3b031922a440a7d0a424b98884291b48a7d7af7)
(k 8 13 0x47c4f692858287f5e821693052f66a40855d4f5fabe18a9e9245f1d66e7388a7c4d4812768d91b212859bc453ef7125476962dc0c89a5e8f9134edee9f8bd4449f8da064ec9da273f2024264a8c8c92f52d89d2c3592b03af89ad2c81a3c4951f4aa0488a3e226c94467e81ae45c9022b2889a52a277112053e4256d0eb5931c6e9217a348eb590ea5ecd48dc449f91f81bfe3a9711d4851981820296c2c9f035385d21b112224e882d645ccd48112d2f66a4093788c2ce72726a409374cd2712d434d25ccee22f74f86926e7f9d48127c21cea23286cbd0240cd2202814f88e9d46925cec888ea23d7a4bd926b096993139d92d4444b5933b7b91d464ff25a5ec4e963fc4063b3f819ec8289ac25190e43d8eb591a57a17b194092d23a5653f3388bed2e83))))
(br 81
(br 100
(k 8 13 0x89a3eb32fc8f10188a4a1ce268fd144d97e1ec8159cdc54c80d056e1a42ba64929ed7f1b14b7a859bd64e2063e40c651268f86581d163210b3725a4093b32d162607b89cb53b47c47e8a9dc0c5fbd61a14192cb49385b599525fc7c4650d4068a14f5fd064b0305f935254892517f3da0a1242484d34a2d0602858da348fa069d23e8990386834cde3607b8dc4c32c7d7e11932cdc8f141348f71b4893723e398f51567281c348190b1b4c903126bf4e8195173725e2833b34c3442c6d52c522697a3e27e4bc4c4bc7c8fc0cf649c4ec7d3642503207190e61cc9db282f9ec3491a7396c4e963dc8f2047ba3281a742348121cb627ec53492181c36761a481d041a66e4e82fc4d374950a4b9eca8a4a25b5197a769a854cec34cb503a0a3636ad)
(k 8 12 0xca993e47a92a265113e4cac1040983034e82ce4a5d0b33060640c81b05f28124c40c81cec9bd2d1b32add1a22281a658b190f2449f22051b5b88d23e42a06a8a044786923636c35690347c8923ef91028fa22818f91952ead11346e5a464475279bbe51b8f91b81a358240c0e6933c94b32cdc3496f1b62c1497a3e4dcf64444365a4d5eb2f05d2de7e1ed014961a4ec7d3623c9d40c9689fbe4e64ec4e962dc1475664a694a90b0520a2e91f9a882c7d035ba342de3a8f94911f35cd50a53d4181a6427d124c82fa650a1ec9926e5f14f8e8d2b74ac4636bf))
(br 84
(k 8 12 0x3fe961ff4b45c7446d86599033ddfe5b9133dd274108b468950438d6933ac65822347f9d43293a4acb5869708586a32898c331442ade3644d1b469130991d5871b9a8c30655ca4c2556e314952e5273304ab0cb73165b1b8e9134842b4b990873194b94accc62895458c561c6e22fb2268f83ad243face361ef0b40c1fd671ba084b3fc8f8758dcd4818754d636b30857ba6d32065254c52de5b1b1fe59c0e3a2164dbdc0e69b3ac6c1cd36952364384cc739bbdc4c8429cd3e3ac6d36c588afc3e93a0bf80a349d9287ba348b13a3dd1a93329132fc45a067b8918dacc9d10e23e7921d364349d424f749ab4ea3fd1b24a495fe17e9b8d9d422e6e2fe4a89a74a288b9b89b8dc050a4bd270755fc6c89a5e81a4c4dd0d46e5e7ba2d8ac9)
(br 96
(k 8 14 0x194750651d42cb2145a764e29c9d81af48192740d6ec517227c9b24d5a22c9b5ba340e7378d823426912bd9b9ce4e1cc8b1268d11347c3e52b37398898daf53e0f27ca5440912bd17a419721265957a799ba2c1a4bd45c6c3da9637907035389f1272713649bdc49d4e4f81bd673e64f374d927499cc538b949c0d5b0516e4fcb92dd16105254e69b1055e81e52a7388a7c8e97a25536b78dbec7ba0640d2a4e846a6d6ebf1264e912275064452a222819d4811ea81a7420c6b1ec8b3283998c7b4a84c902651d6320f6733e4811168982af54e4d505135469f29d20a955c89d9f2651f29517a328394448ebfc35a4ceb1913744c955e8938e87588beca5a363dd65206499d5fe1264d23e752620ea69aca127c9040d6933ac74e640c52df2935cc155a97)
(k 6 14 0x3e422df2b949c649692616685a14934c9f2bf03bc4d2e4191644d2624d72c92260c385c9492a17131254de431b5f992137494c59ca4e8b26e9b46c59d2cc9236bf014cca8b5ca5e32bd)))))
(br 123
(br 100
(br 89
(k 8 12 0x6123f0d0918fa04b911b23f0d9a9540c3458f9950502dd146546902ad0f60fe7b8d880c7c809fd024bcf95ca14196722649e24cc20ff4b08d509855a1331b0b29865e18637190935f9ff130bf28493a487b21c934ccad0ac709312284a34ca25e958a19b9f48488da84fb5511147e1a63a37353a87fd95011fe7542aa44444251abd5389110a8d11687549111731f172855188f9d48897aff08546ae48f92f5ea052eb5)
(br 124
(k 7 9 0x4ad8a63a9c8cab429e1a1873f2fe2617f353163e14e91172852669594f4514ec58ca7444e6a24d11a290d44d192268fcd53a4d48fc155a26e9d0918f90911fa8c6656b94288f27486895a149590a7b9bab495afd8aa3)
(k 8 12 0x1264792b63ab45697e47d869d12b1ad2661aa488a1a89a3e1728545869c7d139d884a14c515b0595a8c31d5a5a9131a71f4ac42ad44ad1a42afd4611a1a4914296aa313a5aa9e9a7b0854e96a5f89d2f441869458f6b55384450542ae426a5512745468328e67b6292b46c8d9ed0abf0b634a7e9390ab551a2448a12539524e88fb4c4e9ec3dcfd5a2f46989f9ce6aad17a1693daf4ad9aa74aa2f45ea9c61aa44444de4288c351969ab4ea0479b65608b5cc7c264931a5732b69ab60a11969ab42033b46c4851934a5f2b5192f234c34eae50a0d28b0812a881349ec5c889a1a80ced1f40a8d6a97)))
(br 94
(br 105
(k 7 11 0x182ad1fea10f94e884884be5272b04dd27257cc2c7b50afc1772b2578fcfcf647d0d449194045663e6123e959cd82465117ca6c8fa220f234d769a3fd11415120611cd371f13719149424e72b60849c2c2a8c392c342765e24e6f190858ca6f117ca7c869fe3d8ff092cd61288cdd424251921a8cde456d1f465fe4961b210930eb59848564eb698c89aa8a7588cdd5a4653a1ac9306f868998ca757297)
(br 90
(k 7 12 0x1272153f27c4489f848d2972b230a2229b095648515f52d37ac9854e1113a8c29f5f91911e40d240ca4e9034b8994995c252e7b2925253f10925a227fa149bc9d12292612369bc9d8225e6f2130d202424ea405128f2129d13784a32ff4ba6c1027fc64aa1027fc649a9034948886a364e903410c640cbc225365713a489ec3c8ff46d229fac89793e9743425e6a9d0fe4b89797a0442bfe12b3)
(k 8 14 0x1ec8906b4994e4d986f908b9b93949c852d85f1fc9fa5acc13649ce461c9430e4b2d283197c9551fe84c9484cd566a123686a421699aacaacc961222690a02992825061a80da5390aaf90418689930c7b27e275915f379263d93f099692f2b222745a9bfca285c944a2a66ca204991324f8f66507b209d6b3690a744e120f66d14e41a288b215734d2b21644992479a2be6329710b4ac8ca3e9b23e8c86b51e4a937c88dbfc4b26c95a4d2e52d392149709b8fa375910a4ad2e932569b92b9cbfc8d91213c9721532216133559afc556221a4914266a13c539cc29d3a4adfe970972ad5426c934f927598b31aca08f640a9c9d1662054e2cc7b4e9945692b4dd664cd2b539d52f458c88dd044b8e644c8449c26e6e7390a8a099226b3214bc7c27ce212eb326c4da56939b8318f639a648153c660ac1)))
(br 76
(br 130
(k 7 11 0x39b14329022050ab3236bf024cbe97256bf42ae43fd8a5f89592b22c5153fad9ae3e972428fa2572d30ee49972539662cc9e0a124e630b4ace606d42c7b53cc48cbe43fcf6499313aacd0ac72361363e418445664d0e6a19b888cf5315c893cc42e67aa2a631f4a8508738f92788a9c4451f39a8d8ac1)
(k 8 12 0xa79aa74444932568586a3610a3b92b2571f25cd4934eacc5998a16713085989671b13598913495f259c2d8e4d451a5449e22c560a846289793e7fa156624c62a858225c1de02c10b3609d425d011d5668509f28582c5888c12b452c973b9269d1d428a9d5989d5ca1431d42c57cc6454854c2c495531b3b897508974988d92b49a8c4991b7facd0a12ea31268f942c111f3aaa42630d46d462cc8d9ed8e8523617e5a8f9269d9a89d1270d13a3dc4c9ac7c498c750849a765b0b7c83289b4a98aa30f68da5c2ccea1064dcdd3162aa48d87b46d460f659c6d8e8588afc5f9825c862b044ac97ae50af98c82fc42926b97cc96161825cc7c3a8da3992ead13742d7e465728514e29ce64dd0b29d0a60b1622d3))
(br 97
(k 8 13 0x4ec24a94b8494a184a748d91b59aa57e4251f6990d2931b17f13096a764ea5cb38daa42cd0a0a97faccc150c66828d04aaa52e182548c226693b068a8d1664ba14c58c81a6365ca548da342cd1a62aa57e1731f0e64d4c2ad11f0be2694f31568a75ca144291640942c569c444e8c75094b4944fccc2853b2712f1f8c89689b8fa757e13b0d4451909d2e64b0b69be42b63e25c8cb06362322563ec17f84c54e95119308f942a842b27ca164a8cab58e2b48893d60a7c4a90aa30974694b25cb33e50aa709521662304978f9857305)
(br 124
(k 7 10 0x464a5a33051422848ca151169b1444d0b0aca0e97194eacc49e222b4959a92b6982366b1f828550934468a8d27450b1632c113a195254692a4ed1f12a46a4e0ab924a3d92d52c495224ecde1627460a84608a34a96555d3a9395862c34b92763ebf)
(br 130
(k 7 13 0x11910aa5cc4698d314669cc55ac51464bafc4448d44911222952352eb92b25648144469a4a120757f902858c9724ac5cc7e7e1bd110309ec8ba490681106ff2e52eb507956972565110be5088dd263e88a044b90aff222b95aacc93a222849331656282ff256931378dc46320ae4a98a8912e3c8695a8814c48962d644ad1b538a6c6e6f1904c51a939dae63ec1)
(k 8 16 0xa9448934bafcb5049c653a5aacc8da268681ce56938cb0469846d2e5991360d242cd0b095a82a5124bafc84ad489a362fd124c55224ca184b0496a923051210a50cdc5ad2d2d84acd1b350c50ad2a662c707b3a91a4a8349cca962b05422e45cacc0eb4526d1ac1182c58c825421512c58da8c4daa41a5522a5124a82247598a8b1b46b057e262852624bab456834a166221512c51351d55a1cd8ac16985244b5378dc650a54a4e69424b9137434d2849733f1273ca125cacc8fa7626e693091b2e64ec11163d9fe1067f8f6698d959424ca26719425025ca5d6b11)))))))
(br 98
(br 96
(br 76
(k 8 14 0x81a9c1fc9f938e681adc4f8ee81a8c51a7487093399fe20e3620c49c7337a4d8e1194466e6f3fe0610b37c0cff0ee4450341c6d6e222819948191141c6c2233741b1d47050e6638399ad3e26e1067f8dc9d6e2dc43676a49dc43682f524c2a4cb1151bec4c5462334123247d0b98c140fea32a893d060a98c449385060b275b82a9fd1f51c74e62828ea8c3f90525b4139adc3f8e640c8f8fe7351c463620b031cdfe1cc8e9e47f20ca363a8447ce68187f23e732591f46e7a23e738887a8658fa224f51b4c47d4634c868a18d9f28ea8e9602ba6e367f31c3b83bc46cea3548639224ea4c869532671d7fa6c4de227c89d8ea8e06bf)
(k 8 12 0x126c706f508bf499cc255a6ff2b2285598d850974935658e2d4bf142d37f9a46988fa4f495a91f8ca045092a44841916b534d0234cbf10e5fa845a9423aa544f5335aa04e6226a112a40ad64e23663a6651bec22cbaa107541afd531123693885c9e6223e8188819622a34492d4c431d260b79d58f2b07539aa71b88cf61247c9328491222498d38fa06330520a23e955f9a622c1a526889ccc750be417e7350839afc4d91b51ad428e3684a84d213eb540851bec1cc655192abf0398ca3ea8cd227c9540ad428cbf1d4e640dfe0fea38da862227ea31164ac50c2ce7272168cc0c8e936ff050cad3fa0848c65094fc6e0a40cbf10b06949cac9b39a85f2b7))
(br 124
(br 105
(k 7 10 0x133112969793995a4c97a2e1fc7328e88a3c9d9589d31e16a112a9788f2757e4144accc49a230b4faf49b8c721a4ed3c49cde1659c426df3d416562150342c1433d9c90b2b8b83ca4c64a72a110d0d3194593631e164650b4ca165ea716f959114f9119f8954fc9f8b8894348ba3b3910242592a113a276b64989d64af65eab)
(k 8 12 0x2dc264ca47c146191f1956ea1086cfd1f5b88499484a3d4223289d2cb291e42449cfce7372970d5691f1ec934eb244d913ad87b8f8a12222647b50927392223254227526739584c96e3da84868e64ea4e964fd1f2561e5264ccdc49a7606bf16e6496f56d332dead90999b254245c0be33d26972f11744e7244ce73f13f2f96547c9d2611d958c29ccfc4fc9e220c99c99c8ba564fdbc25489889924f2220cab70c29cc466e64849c755d82cfc325192893f278faac24c4593ead8293710e9f08b4fa9d4227d7e42c93893c2d02a10869379c912791b49ca765e1e5391cd7e9326e93c4556c7))
(br 68
(br 81
(k 8 13 0x52d3fada668f861424ba49aac2d4fb26ebf8d889cfd1f55adc4cc959f73f0ca8f85b2ce69b7c6d7e236236731966eb516f8dbec2669fa6e6e4dd4d8dafd6e47d3f26e96a6644d1d9fdbc4fa7e27e3f2711b5490922cd39ca4e49ca0a3b392a67e5d55c448893f40c2e93f1b5b9374bc89cfc89a3a88a3f6f0be47d11a6c9d57051f61948ec6d42444f52849d55831c5788a3b0303da373788a1481a757e991139c90d44e8244c2b8f74516ef5888ab0e27dce40da693d6931b0c0cdcd27ac448892f9ca070d1498d89ccdcca4e84f49d571f0f6348b79a49e2ae5e2ae3e2ac7b1a54b0f634c6d7f13a691f13f55c4c53505a9a5f1b13f8987ad2e1b4112f8fa273913f46d2d0ab34ea661b788f2acd30e65596f1bc085fcae0627e69cad1f9cc46b6c9)
(k 7 13 0xba8b88aac93ab61ec879fa06207050bf34881afc95888836490382a6d6e23f2720a2063a888d33f11f4fcb634a2d56b50731027f9268993185854a725d266b71d11627cff2fe620bb3912a8997f479fc4556c7098a7e2221d055a898a222fafc8f9118d823685a0c5f42afc9598a0a9f5e9054444163e730a13d4bd1de364fe2f4b13f8b8acaf4c98f93d88ce556d3))
(br 61
(br 99
(k 6 8 0x5195a4fd6a690b53fcd249c14568694fd395a85acf4bf42c44409fe2552d82834a729588aac82911558934457e0731ff0382a9c3ba22ab2fe6299)
(br 105
(k 8 11 0x1054448ca7282937236854e622b530c8c8f24dc82a7b1f398819caac5fa320ab8cd1d593489cafcab3caf48c88513e5e26cab28e3609eb5272ab27242a8e3ec91267fa368f8995248bce48da3f595e92547e0a52428cf230d65398e85091f4f9566908dafd0a9908ea84995f94655ce6224944d956284f524a8551c6c5654628cab82c7d933f111508792228528d324744fc14474f23fe0a9956885a3e8123f05236859398fa65115592f27e2fe3646e5f5b51c4f97f0b2a64aa0a5fc7d7b31)
(k 8 13 0x4b51f39c1442c45031021478dd247fc260a2de819a48dc26233f2221a48fc144ac4636ab14e4d87f42a0611133984851cc8b40cab9fb245589323e1a4a1a3aae0a2fc0651ccd33f5aa7c284699faae2241488aac8ea36bf2725f90d49855ce6233f4c91944d2f23f0313a488bf42c6c24cbfa084266f2b88850afc2867242cbc29a5f4e95639cb62640c5f8a155c4c4bd0596c264a0d640c852b97c569fc42542bf8d9370ae32afcaea72ab8fcfd92a3)))
(k 8 13 0x69ab45faa4b71554b4ad284d226e969a58e698c31d446e6e969a552ab0d3569465b8409267fa226942434a220d29528612c723e88b4d570529288af41cc8b55887618ad222ab6983ec48cad26439562aea65721a2730d49854a4ca155cbc22d563ec2a6232b47c7d9571343b0c44d1146ce64451b47884a8496aa5562461a6951b241426931cd318e51d3347d46a955834b0c3c88fc9cd2ab0ff5689555b4c53c7334a16c7829051e4bf08f24d7ea102ed2cf2ab5e85093aab0ab348ab50c4427e6e0d34b1432755c142231b50a0a4dc9ba5f1b5f8771267323a49e827955a645f913414a72fd3212a50c144ac4433a048591d42d4251d0b9690b88a6556c720a3490210b114153e1e51112b052228f905444c247ce647d119ca055624c4bd165fa8485a7c4a93a3fcada172f47cf2ab5eb4cbf31)))))
(br 128
(br 96
(k 8 13 0x1f669add2a4e96a750b95a84aaa4b927cde49889d5cd35b8652d428cd249afc8ba3ed39aa340b94fbecbf4a88d93b4ceba9392a3aa7d6a46c4f86551d143984f95c73a29e4690ca26ce64fa247d88c9f7458991d237455faa430cbf5492e4991b1f69722d3eb946c44234ea34c3998e0f71b5f8c71cda67717e69a4d2a25a4eafc4eb4dea1453284fc4c9bafcea8d18e818a928c549fe361cdf6958889d14e6509d52d4642d8e2752ebf12d9b8938b84ea5c738fb4e6a990ca556320ca3986b4ba7df61324488927a7da64249121226b4b466b29d14e4d92e25e9b25cd6895a84fc248d90925d3efb11dac92d4749bcd612b513e1264ca7ce65653a0de1cd1daca7cb78db4d2abd)
(br 89
(k 8 12 0x5f956750f522d5626a9d4b91b12e9d5fa643d65e25f1b8c91f11135a5d562370325d7e8d0226979f5093ac351a42b2425c4eafd32282b74442153288c34811417a9029aa751a23e22f45819549791f40bd43f87b5ca1592a309d55893232852064983d9270b42afd3206b0d693978f606f9797e9985a1592c72362e66a274b98e88526a8e96d021025ccfc3c9731b8888ec7c8ebd49395912d35c4e7f115593512215d135913f4592f130ba1bc814586f2052f2f11127c978d8acc0c974eafd7a2b30349c4d8f551c5c458a5aa4fe4bd7c15cb92ac9790a2651c7c56cea8f89b57cd631c813f890a6c3d90246a8caf3f0754d89b0d6a917aa74598e46cb92054619c6f47c42a3e7529c639566b4bcbd92b5)
(br 75
(k 8 14 0x1eb1d24e24e690d71d9fc452a4caac3d51147c969a6a74a94725b354455247ca711a4caa53ac30a9888a946935234c72a49aa7532bf23e42a3a1ac85889350fb23ed39aa15324d44fe265fc448ea3ed346ae49a8853d5021733f46e222b73513f8ec7c8ebd4ad913564448eb1d9fc4556b508dcbd522ca4d434d965e27e8fa5e6b3dae50a11e86a9c47aa4b946869ae4ab0bf819cc1572f3b92f498bf81a3f0d4e8af9ec28ea38da268d242ac8f71f23e4250b2f113af87b8f84b6f64f06b3db1e5f5b1024bd0e1ad414bcea4bc84a8d1a1fcafa926b3dcfd6ac91922ad128989a89dac964a08abaca44379568923e1ee7e112ab97b24d62047aa3a89103094a8fb46c319034fcea9b1099fa367b5f8890f68e93e9d23e1eb774767e6b09f8d85cd663e950f67da363ed1b4fafda6bd)
(br 68
(br 90
(k 7 11 0xbf39911476069b23640a8c1ea40cbd1f5191f6998eab16e17f1b34c4a9594757f034d88fb4d56bd09ea5f1b23ed340d3653c889eb1722e3d49f2f47ca094f47e5b0351b244763e49d132e559476221eb11156849ea8d14617f1b4dd3655c756e0965ba5e4a9095fa6c6985f4a884a3a8b34c9eab5e8444f59e90e9b0e6a5a4eab0559727b0f58895eca0f6b99a91146a8d933f)
(k 8 12 0x4fd413a9f644d1ab71033a8222a0adce71b23b0346afc1e43ccfe2224c9fc45f6282951114752b1f09f4a90afb5b846cb72ad2b110aa4e8b92751b4fd0a9926e4e9114750932884aaca091d5b945476231b4aa357e0c281afca2881d157e553d4969278fa069d0992b8d23d96e3ec4fd1b9e9a52f11b9e9ed728564a8c8895212d46d0b11045df68da1546995f89d13f24e3a9691d7a92d46d3f88a55564fd2f1f68d91b3dafca72ac45a5a81a7592c71328884e91142a657e15b8f85197e8588a657211a47ca0c6d0a991038b8adcd63e8da556e29c46d1f42a8c5188fa36a342adcab64847a3e47c9e4d67eab09d27a7c2e5098b8b91564fd663e2dc48a7e36951362153e4eafd7ad3))
(k 8 13 0x69ae40971d51926bf0a291b445ea8d10ab95189310e468eabf54b24bd22228d7e47511639925eaac275565f88d215725e82071b7a8f28d2740ff1b5f91b5ca159211a8ea54c92fc4252a5f88512a5fa453ebd0855193ab96983a8fe5393e850bf4f89cc4556951564090364a758e1ea4a88698e934450a99042c24f546b242457e4aaf45f99215542a64fb2064851b47c7da6f1142b25461114291f23e8564a8da6b90c92f5a64458e324bd4eaac3d47ac75021ea8e9e4b98888e9731155859103095e83f92169a069b1252b97213d06a364ad67e7b)))))
(br 133
(br 105
(br 124
(k 7 11 0x2162f0d09f9e8b91924faf65e82847a849ca7c9d5fcac4f56e5c81fd1ebf0819851eb72acb94a8868b7cdd1eb714eb9429050a13f86148afc5597e755e88540c64aac27e624aa5ebd043b0e96b902e89649af6969c93781afd3b25)
(br 96
(k 7 10 0x13ac314256a4c1d47aa052a1cc7f1bd3731c7aa7532a72361fce60ff1b17f37126b94c886ad4449164ac7d4eb7126458f2254a723e564bf9b9d42249d5ed2c9e4f5091ea6389540d245f9ea4aa0b313084f21c7a9373a9e505102ac9314992b23b37848754ca54e69f)
(k 8 13 0x9526a889d49d5a9091a43ca12934457a9f0795e91f5a9724eaac2548fa22b504f8fae5561ea8fa545aa344296f47cbf5ac441569110ab98fc156e4844ad1f2f91e1eb2f47c9eab1ea8da7c2750d5dd2284972bf5e84cafc25a478ceb564a9c8da4220a731ae561cc6b8fadc16a4f478611eac71ea4f9789c93e3eabada24978a7619055b83fa857e29d722fc5f8894cadc4450553ae50a11f1b54ec32fcb929e8f94f4dcfeb70c75591f5ba252a20a6d23e5ca4c9ba3ea785f619fc4c87faf93e97b1d5a2b2c32fcb91725fa653a1424cadc9f0f210a5f26e399566da88bf434ab2e4c29309fa592f2fe724c88f2fd729d097a3e4f5589093c7941455a553e10a48a7ca126a9d5fa257b31)))
(br 99
(br 95
(k 6 10 0x10a7f5083b9d49d4cacc5491125a88a551226af93242649abe4c99c8c954cb41533546bd53aab0791b4c1468559b4c14a84c6a2b3428c110392be53a93)
(k 8 14 0xc91054c88b64acc415861668d22592a70b33060a20ab364a4c3d4b511d4c64a7ad2cf21929d2d64222331089348449ce234d4aaac1f2ad829420dead3ed863e450855105959f4f5afacd927f1f62b60a4145cbec82d7c82be58614b49d5af964a3c4d56629d865a842a9c2156625a3da154e9910a938285a93ab32244de125496625a4f448b30f527a26828d16698827cc66a990da24d67050a14b53af9558a724c7aaac215321dd422354e2147a90a55132509f5120da458f28d21526b314e5595a4953af964cbc444f24293a5c9051ea814456a3ec444f24e952ab4493724efb1427a844a541cd2b3788aac969420f6a74292705988f52547a92afb25a5085ca5527051021d6220a71acd32745ad5822b41e55a4eaac1268d15a85928a124c8589c15f29f))
(br 96
(k 8 13 0x3d5f61cd6a9f0959b8b77d89f2dd6a5f9fc3ecb54e823527055c882af4931265f1bc82a3eb716a2d4f22247524e0a9f9b882acc59adc8290645a7c1a4932f60a5aa0424df65aa74fe0a727e2627d2b370508935ea54f54fbec4dd6e17a9d12a2b2753ccdcb94fad4126a71425057ab7159268f9308a13a87ca55269f9b846a4d730539c9c47c4fcdd2a17a5b8954fcddea1fc22cfe22e3eb713d27a8b93a9652c88911ac9594452b3739a7d6a1eaa9152995f87382c6c4de3e505ea2dd6a1bc2b256533319b93d5cc7e0a13a8326c4d906b724d7f03)
(k 8 13 0x7db0c5ba3613ac381afcc90559f6751f655a356e40d7e890a59fc8b4693208d9789bc6e3e8b5589916e29e9b93753e82b7469fc4c90d46d1a4ec0d7e0bf86c0c1745057e8d3f8eb1b64acc1fd7e19c7f5381d60b594d43993d3f8733ac453e17a9d1598fa227555a0619d0320c9ba368b11e3f93793a064446f8da6c8da06bf0fe5fa062fc9ba36730e7034d882a6f1f45adc17b2f47d16ab1114d97e26d9220c735b95644488a9cbf0fe53b241fd06b781d6d122ac4ea6e649bc649094093a7f0a9324de47c9787b5faf4157498f8a737b24ce1ea889e4a4a12bd09b2467a90a0ac93fc6c444fe5f821489459bc525418da1a7f64c0d66b5))))
(br 143
(br 78
(k 8 14 0xc39cb4c5f88dafd525c85cb4c4b9a6bf9ca342a55625ca340d7e2e5a614659aac2d92728d3f55ad455afc619725fb4e721a72f0b540a8cbf8cc74474c3305194b8972268ea2cc355859927031671b2ac92a064e66aa35f85394626aac9ad2eb917253b0481a568dafda69908992aaccb52e16626cab2067b44d6489897ac92f11640cf7594766f395a84b8975ac863246c4b9129b5f88ece4156892b67b9c91912a1ad73394bcbc2ac9f4487a94455cb9afd64993d89b818f52655906b4cae52f21035a652ebf69af430c972ae5a25ca38c82ae6ea340d7ef90b9515462a55630e7205cce67ea30adae53f9cb4c51a43033d8d3113559135f92f21c819a67b5ca8c10e3dae546154d349d5626c819ec43956a35ac85122aa5664a8cc341e45c9ada73912f565362672f558f6b54b8afa67352be99c95f2c9)
(br 68
(br 105
(k 8 12 0x5ba5455ad45bc97a48b912a5cafe728d13d428855f98223432a15729926227e7213e852624d957392365597297978acc6cacce5312e57e2ac7ac34b91729709b5a8955b9730390af42d5721566b13c5c8bd2d55739978851598da72b5518ab2e41353653946b590b24608855c8a72ad6a1eabd1925396e13d56b59084e56e25d828d09ea643db257285172116572056e55ad54628b5b0bd27d368dcdc5a9c45bae57f1118225c4dbfd7a28c9f2556e324a35a8c116f1b5385e9cc4fd7a3089f4925d5614f114c495a7e28ca709eaba4dbc4c89955a5c98c0d7305)
(br 90
(k 8 12 0x20a6b0399473788a3a40e0a9b085828d21a63a8b272819661ea49e3a34a9d164b834c85591fe889115652b370ff34a2215eb28ea930512e819598dafd36bd2364fd1b4b893af434c449fc751616e45c45462dc5bc745664e4baf65a52427a8c08b34d66928ea5c11657a6a432782aac40d1620a21e6e574d88b1168111ba4916b94b92725e975595f05b8da6e5709e9a692810d209e69ac9eaab09711b3dcdc5967e93aae922ad37998abafae546c9)
(k 8 12 0xa108d25d33052ac26a88c6e6e46c4a94240d1b378284167e8d2de1dc5f93a5556b71328e879889f240c3e64eab25c8582ae4284aa226a13291b40e0a5c882adc8d8b75ca650a46c9927eab1054463655adc4e556f94aafc155024dcca1955f0cb375b882c6c819957e55972122bf1375b97e65222a2a6a828da24c7b2feaa24e8b2573f17f1b9eae50ac908dcdd6e11d4ac445ba35561d41ac88c6d6e28d568d5faa428d1a2232144d7a26432a3408bac994954baf65a44499012d2e39c6e6a1ccb98e8aac6e228d5f8a32fc4ba7c1be4e81adc26e4e81927097b4d144bae6228d08da6c1966e8b1ce4e137371fe9bcc60626c408cab34baf60ac1)))
(br 83
(br 105
(k 7 9 0x82a549ca3482a7a6d0794a91b42882ab30336b0c4990a4f505468dab906b4f505468ab2e45ca1a8527295618b90468f2b9b292f5661aad64a5c4f92a2225bad4d24149513eb54093709facc6cea40c9e9cd32c1)
(k 8 12 0x7c986952b48c9f2619668d18611b46cdd66a1086a372d61a5c434b97c88dcdd664b8b925d5ac9046e6e8d59896b0d2e4dd1b10d46cea9764aa413d2e6929f13e858da06102414d32b12134a2c8e8d21563d91669acaf4205560aba49a51640cf6c94b88d9374592ebd1274588ea048d4baac4588b3d84bc6e5e28d1b46b2566b50bd8d888c6c1f29545af66e1162b2652565a1d632bd4b89b9422647337c6c27d5a46c7328a5966e8b5e91b5087337c9c4d8f64585e9cd652866e3fd3737c0c399320f6652044de06459cd7a9782839c6c23a8286988cdd172713e34a3ab7136034cdeb30305727e6f274587b4baf56ac1))
(k 8 14 0x649568b1928297f0325a829925e8c9415725fa5c0f67ccde0a4b84c97d2711a8ea0b3f25c8295a4e4614abe556137434ab9f9f2ad649374341397ca567eab5f87caacbf12e7ca060f67ccf44b9867f0502fcaeb2aef3f3d88ca7b517c8a8be41ed0b3f56b2572a31ea27d2a1f30d968ff435372e6320ea8d206955f92725d0315a4a9cc26e4e818464f9266069b39cdc2857a5692aff13f4b84bcac4fa2e4e81846a5d5a28c37c9c5fc0d2ab982b0428d0525531105b2a1a97568952145088ec155a4a9b56e1fe995f8ab0e686a6e9d8bf254c91e53ba6881a86b67b081c14284dabf1e6a230cc41ed2f5095a2b60a21b5b2acd65fa5d7a28c254c2ab1467b11a1849a891b2c853d28c474e6b2c155a41495a8d0a975c899079a4a3426ef550af482ab4185fe39a544aae582d3))))
(br 83
(br 158
(br 90
(k 7 10 0x3d423d1246d66266ff4bc443d682408d2156693d50346840d04889a582b710a3f8a7d24e610b052568dc458e46d66414959a699869083ab9ce371160a7c1664ba341ec9a895c82792725f1b51a246392d22ebe46d2d979fe97348469029711b4892f45d2746cf245d02b32228d94b49d1b8ba25eac9)
(br 105
(k 7 10 0x23505444979b4236952368d5b8852228d5c88d3d5928911a5c88d6490346d8608582ae48da1ac31eac997a5c444f54081ac7f1bc738da5532213174451904cbd5863d53f1b3ab048c88510b0d0b942c46562149bc66061422dd569540ca29865ca162ef9)
(k 8 14 0x97881468a14eacc508409fd1ab71f24687b2751b50896d1c40cbd2ec308f46e4a45c8bc344bd664bc6dea3e55a4eb247c8258de46e5e854c8f94453711a889f2c3508f92b492a349892d13f1b888446369dcc48dacd320f230d3a45cedf2858c87b3e43c90a569094a86d25cf910ab350b0c4ed13a887f8ff1bd0ab38da660a1e49d2229513a9881a66ead275f29f135414f950909235eb2f0a144445e96f5a094b46e0aff559251d44b497a8c52e2e5d59bd4414753484ba4e697cab49d64b1c2652e1114d636993e48ca754249c126f993a073713284b1c6193e4cc6c2366f4fab60ac1)))
(k 8 14 0x4694264a8cb534c30cbd50956648a7c7511699b426c8b9b9465c97a5582f6b70d3d59222e8d444c910ab9698ff11b0d13745af48da224852f8691146deac91164bc9eab14608dbd592a3258ff4d9575b5aa24444a6b252751d1e17a649218883d546c92f4c33fcaebe242c921264956b57f832636f51864c97a24284d6c7a97b6722d930d4665e971422dcbd8c83ac65254349da5645a3d2f649562dc4ab0c4bd0ab969be413e7fc852f2557a1fe97af52e23645cdc9d2627a91b8c91b1ea4aa2e6ebd5087f4bc254c29f698206227f3fc3d63a05d21c959b9ce229f1173f9fe2364d9fc93a2d3e24e8b97af56ac1))
(k 8 14 0x1a6c32f461903519035fb242a4ff8e9721ea81a647a8998192640dff1d5f85f4e48ca36855ecc44f9563d503027c75ea81a056a146ab40c42a06995f8bf2ac8da2ed35e8bf2ac81c5c3990b1b1035a9730d64a242a5862d5022e4bf46849a6ab92fd3213f212544fafc9c8b9566362e61a4be32d35e85ac242972f4b613250bfa092d8481deb65ccbcc316b41536430d46592970bf549728c8d3619194085fa62a92e421b2d9ac2449a8319468d32e4498d37aa06a309381afd322128c9ac3ec7d96b2725d3f210b53ee12955eb04495924658230c9f24cd309351b25721259792ad35e8c92f556f9))))))))
(br 105
(br 122
(br 98
(br 132
(k 7 12 0x246854a42fd1a3067b1111a429465fbe4449226096b0525e2227ccdd42234f953952c30a91235aa36522633d8888d0e2898283cc34389b488a844ce4648d1136a35f2ab08510a47c1d460da1c61b2f23d522345091a49ebe42c8da7854c365e6d11e13e5e25e6d46c8c368869e49e9b51af9538519b4b5080a3e0e21c38a3cdaa955b24247375f9051fc914f90508f9b9272f9e556bd)
(br 150
(k 8 12 0x99216c921a85a94638c72ae0e0c79ca9445b261b2f054aae0e5bc9f4be16272a5ca42a6b24e4a994a942356a4bd52c986a1c305326494112691ca40b3392b68faa6b213c97aa652a50924a4e254897a948d9cb261a252a532429499ac8ab64a527106b5290d648fe0c39ca94c92fd6d0183a8c46854943071358db053247463c1caca9231e730b4344350b4893742e962460642c8706b4ce1a85a0d532952afc2374952894a94368e2c92654e253230d244aac1f4f65394655b256a2658305)
(k 8 13 0x16a60c7440557070b54e5564fc2d110f9538ab2527ca9cd73d04fce47cb1d2985cbc23a8f1565f4060e23aa92d44fb0622a3029d16a563844aac4f556c95ac144091a4c992192a711a4c9925e8a728cbf52ce5224048090d528a59a85fa04519eca58ece446932a88a540673294e9230be89272445292233991a7c4fcf65388f5584050a7b21a80a3546c95a8ab26423cdac911e1070d5187d23caa90db4a0d7ea554854afc2fc7f88a8c3fa9c1ac8320a7f5385f20a7f5189b2727b1fc9c89e835fa949c844c454653485a1b3510640c74265064093d42c457e2648982a7d831b21a29cb58e84e982a52d4528c14c9f2a79e87ca9453ad60a272bd152991292468faaa1fd1b394e842e528ea0d5224c8360a957f03)))
(br 128
(br 94
(k 7 10 0x952fc2455612f1b49d234fc24828654153ec10a09f3394a97e9d08f4fd365589f0ab44c9e0a3250927246e7a894a826c7b27e47394257eb50ab2469f848d203791e7b4dad42ea729392e3fc9eab1825653a9f4488db040e67f60a7c22eaa25d23bea753321)
(br 90
(k 7 11 0x1e4ab027b1b49cba794f8a71e5570523a11d2249d93c1d235589ca13234fa048393d415114491b15b8d97d3e13e4151b4e6cf231170755a348da5a07b23636a311b3da6e7e13f5193f4d9566b28240d1b46a9e4621c44aac96a8e0ec9)
(k 8 14 0x8b54cdb090fa36aa4236859b592192a9044c6eb61ff1ba680da5d939bcff83a541d50794a3a49df29d55b1c1e5324844a61225e426d19246909a69f2a74a84863e53a5d0710b81be53a2347fa3e971464d46f3fe430754b0c49921236854c883a64f94e83ab0c4b8da8d2ba90836a34d641c52e3b234ea6552bf12a212829924b5f29511a51482c6e5a9942855c1c2ae0a8909bcb44ac9e16f9488c94747d234236a346a2552b72368f9465493a52c4e8ff8ec844eafc8f9054763646c1be9f1d4851f4ea9c8d9354753aa34c8416365d099829f2264f98ea548e9f29d4f8266373d0998dc14133050ff1d8d9fe9512d46d321331b519f56ec1)))
(br 133
(br 95
(k 7 13 0x10aa528442a7c4a54b032522d260a7e36a91822f4b7508c14e44f28ec710a1a4f930a520d27cd1c9e23d0d4a4c63e52963cb447c995667229b294e5224a56b03529fc2454a60886a94c121a85094a446d2154ac79689ba44851119b93763a52a184a4c5e9322660e6084393341aa41062fc6c99c96b24966a206a9ad4c78ece44793e54e5a12643cde07295284dc248e32552cb5f29d)
(br 90
(k 7 11 0x13940e521928f63a944154a565094b5829f021e3aaca967211ea594a7425a84cbd1e649052556e23e4f12a20b2d389bc9690593a3d568925288896d360a11fa6c156e4e49ccb5922732911f9488f47d2d6493925b29979ac4a65a8714f4be364bd2d40d2794c154a4151120ab729582a7)
(br 96
(k 7 11 0x3f92797a4c13b2d5286f5490ec32362563e1534ac6cfeb712f9b89ea5a998d9053e61a63896a3b3707f6186f1fd331b31d2a3e443a5e994e89910a3f8d35923a8fc0c4f5f32723e97ce43f9398f89d46d0d31e5f2d52a9c5e92d43896c6c96a670d2628da663e65a9d14ac7978a54249ec6c63c9e0a18f2d2d22f6124f67296c6c4e92263c9d2a9f)
(k 8 13 0x13d4a9b479212113051ac7d27a44a565a9112aa925e112224df2f27e5a23444a56121f32d2527cc9c7c93e09ea53e65f394e88ea548389552a3c9f049c1d9246c35ce4224d72d52cbd52c709e91b1b31d0d538993e4416363e61a1ac8963a965a444f91b4448da8d1377c8c936a542e93d3691aab84896cc4969079caac2ae5af925a06b63ce65ea54e8214c737a544d51a4c9921bc9f52cbd52c30be4792f4f85593e4bd27394e844a3c3692f19288be4ea26a2ea225f44aac444f2489113d8791fc7ca4448a24ba9f84af41128f368951927ccf486c14fe4f45b12a53d1f9e9fe725bc7d21c112c90fef94a8a51128f13264a531f27e0b2d4881b6b32d11b4b63e47a555228e9b8c92f505a79b41fd1a5e9274dc94a0b4fa6a245e8912527f4abe612b7))))
(br 83
(br 143
(k 7 9 0x2d43691b1b07960cf436c84619824a54a1172f4f592294c9147118d84ba96430d0b730cda5a847532c123645adc4e8f260b0e7a182990b530e52a590c0c448854c92161855cb59240c4459255a246492794956a55a91b236619e496a3686a248da658305)
(k 8 14 0x1862956a8f27d4f4bc88896b04c37c8b5648ab2d488b0c7c92ec946c2432546296423249aa3b4ba78c3246b5304a5182f90f925e129c94a2256ac997c341b61211a2ea0a86a444be126d25e9d11a4365e4faa58e2744ac254f052c861a12e8d0c9469b6132f6192721a5484abe6136f12d8288d11b4ad1a6d84d3d6e53d2f21288a1b4d08d84927829054fc8c06b97c861a46ca792d97d2d2782a06a55aca49187c98ec12d64e1924c90b2d112b530636052ad4c1b793f1b888892472916e0a28529582f908d5ab242254b2108ea956e10ac13c94f4bd1225eb564c6e1a30cf916e8b23630c94ad54a609f36f23a092993e58246d874f8184a91a16f57d2b2b7cadc97929414f94ab0c61855c9df21b495be49746b245351146ad47c840cad1b4bd8649c10a4aabe732e8ea2d50540cac8885a9760b1b4fb06133d))
(br 78
(k 8 13 0x9990cd5412721e48926642bd3e417f2130532242993055217e5ea5d2311a5aa9450b06727cc742f461be64a2d4572b2a0b0c5f84f61a642b986bd90c1c2a6429ca6a18298ab622e6f398e939a0852b05f30d04acc57e2f499908ab25461a8cbf17e1ec44b0d4a24e4baad7b218381465ad64bf529355657b391520e3595ec861a294b512152b0c9c85aa56b212f591274190af42f4a54dafe071f04f9c54a4bc12a6f97c1c4aa42ff5584c94b2114a13397a965b0d13228d4a264aaa5aa590c1c23f2152c0d8648c7fa0eab14b12f41ce61a2ac4b672a383843a429b81a956a2944bd064e66f0d1322665a133217dc1c25d3231d4a20c7316d3f1b1370caa8c941ae725d083a992d12263d451a7152847d23ad9ad1b4cc0d7f29)
(k 8 16 0x2126d244c914221a4364227e6b81a454abf0a32541333f8ec84da48adc11a8ea556e28c388d6a520e4b63a9563aa44165a90851ce482a4440d2aa94856e06d4c8ff4349f1278392eab3cc857a081ca6b72d12a0f6792657a40d0d1b54b215f8416b64a9cc90a073717a4593e4152181bfc214bd2967254c358212d86a8c6096a26cab5ec842f6422d4ab156b7968b781c145a86b5b879244b555896ad51b07744672ab182294c95ac35465f21a0c996c365e16b2d828558b552c3404f2bad53649d3e55af6427110d444f229452ad45049786846cab4f9e44f93d2725e2223613d375950606bd9085296b211929089f8dc354737025d57210e616e6f16a5f55cb60e2d445ade060bd93a07451825a96e2dcb555cb45b956514b52ad7b2182a55131f))))))
(br 130
(br 132
(br 98
(k 7 12 0x81c6c888e32b1495692d2acc74a6560b163a4c2c58f2d2f4499464a51b4f8a32d5574b14e49c0e4b230ab1279e9b503156bd9582c431d634739a4e93163030a7a5e6d55af64af92560979b5567fa4c53d572d13e3fd56bda58a71fead818a728c4686d5697b534a43c92d5184b69f5336aac56b1e4f3126a98a7a475194c446ce73dab93d8889eb1e5ac1)
(br 123
(k 7 10 0x2153d1626d1632d1825c885445628d09327c7fac6469392d85ab44fa061b436c0c97a47495682b6925cc8cc15ec644b55a5a8b90f6ad619032e497b1c5691a4dbfd622b4b5246ff12eb95ec9425d5a2b456b04b54f84a89346c940be8d498c7969c45ca140be933692ead5885fac460a7c4ba0444a3c245214bae57b2b)
(k 8 13 0x9f5bb04b91560fef95b8ab2dcda27d82950be9192e3692b60ab44b4da2dcc18e96a16a7140d114684453ec15692f44503928ad9884f8c72e4c12b65e324c73048d2b6569324e21e5630c9f8da1461a9f039ea9c969253696a4ad3125e81c95114693125a971437fa5ea79b55a2a69753d2b0934fc9c3fd7a18463a4a6d2b52620464c6c8dbfd0b2f9e88531c31eca9716a428ad4957a4f1124b9f28d9fc4ba62ff0e61cd2a3f8955a863cb491a3695a34bd4b85cc8d1b1232e5262e52f2b42afe8eb10755a97255855d1c63a4d6227d2b4485ea7c40e7a968b72e4b14690a5ecac2acda968ab0fe63ac51a09397aad7b257c8a7232958932f67a9f6090312658893559b493cb4538a7a4d5631d628d1262acc749e5aad13e0db2f0db4f55af6630b)))
(br 144
(br 90
(k 8 14 0x52ca4c9192b12248388f7ba7e611cc639562ae964352524aab308b139825ea72fd4a2953f0b14a93bdc8698e1c5257fac6766903f97f2b49486ca56214b2548d0749def110ea3496e4f96241c1a4754fb041867626dfe29d565ca96ba13e732e42c489a695aab93c7c4f89f1fe9b23dee3260226d6229447a6c80a4eab44af45888f2fe16112bd10d246ff4dac4639fe5f91ea57b845adc5b96252a9c5887b52a6e3f03)
(br 94
(k 8 13 0xc2ad2949f13eff1230d0c9488f2ab04d488c2b911b49d3e5292755927245728920e2dd5a4348f5293e1e452c343caac3c8c2b9498a518293a7c8386d93aad130b11e3053624c7f9341a5fe614b84d89b22d2eff125369128f528991e4488f24d184894f972f7049c978f9fe15c7b11e7f9a67eab12744a7c8392e994889f9cd270ff4c92744a7d8301147262ff4d8ff49839bfc894b81731f338ab28e8fae6869713f56ce698a3a3e8975ca4cf2b1)
(br 86
(k 8 12 0xb910d649b45cb049796e0e24aa7ca5a06b69a4b96091d4bcc92dcdb290c11b65e1929714a9101a52eab649866d13e49b063ea707f9889923e0e2dc3fa945ca4d22116a730c93a7c949729360929116538fe2532747b0c5594ec91031de3eb71329499260a4cdb0b1223087307953b24c113261926b99387b4453b27c932e43d88f1ccdac94b8c72e4990691ed2ec9056dfe9b8fa76c381bdc3da461ed3651d1f173434b8b72549b095d2d0319294a06653fa4c8d8e60d31f55a5cdab1)
(k 8 12 0xab2e4b71722656e85c74172c3192ab2de3e81864bdd013e8c318eab2dc4951f53b265a91073498b98fa0612f7da3e83ca439a665a13e39a4d0b0ee49d27018eb041cc8f91ec35384c94f1d1ff1f23647c2d6e42c26444976b27fc7c85adc3fd3f80a16089a6c9c978fb2556252b711ba6b24919fe23655d359297589b4498b72fe3e2fe0640c3499261206893dd1f09783855a5d038fca65a13b7ba3e9740e1a23ea705b85adc86a524350385929264690ff8f8d297217037bafc8f90d2ac8f8589da5d0323eff7bb0c25d238d89b24ca31111c652978689b24c8fa224c52581926977fac4da2e4539730d23e24e9340d8e40c93869730b2326397286bdc27d261271d9588ea4e0e4b63e24d3f14f4b86ca582a5))))
(br 150
(br 90
(k 8 13 0x63a1a4fd1f55b1448d8a588c52c58e3150b07b3087b22ce71f55d245b962528a72f481ac4ae2942dcb1428a78195e1a0de809629b162a739849e02bd2951e14a1cd6e37c7c83c4434d2c9fa0e88a032755a240c14691158d1455a4493a22a52687108f5293e2ac44a94b19f98418a44cfd564f9627313e589122248352c9cb6124c7222b10a7918a57d87f1cc53a2e3e9f27e0bf3f8388911253a2e3eab348adcfc5288b5bc7e07290b18da1631e0e2c50b92845891224c2ab8f82acfac53dc8389b9fac62253c819633f4bc4894a56c7c3d8b15589163c1e522241ed367d1464da1602c9)
(br 96
(k 7 11 0x568c752b140af014691b6294e11b51a356e20242d598da7d7a8914e12b1f42d018d9010d252b148087f95a16a763a6486a1609f46c34c780be44484d4c8c513f0105b15ce29313eb74684fc7c9329e8fa9ca292224add2a29c4a851a4c7f29cd29f5691f0925f91f435461253e20e712558ec516d2f9032063b38903418712558e9325e8fa9d4b29)
(br 72
(k 8 14 0x9f2649306924ac93e52aa70494df1f0df0b4a98e47ca764aac5388d956891f2a74aadc18629c8964aae3e21af930cc77b85393f0d10a81a3c86adca49f246d0d42849c7e06bf12f24f1f53912ab29210aa77c892a1aa72fea2c78590b14985c1c4bd3f53ce30d0653889242d6e42d7e0de8929d571f94a945458629c1ccfe53c2d3216f1f186f704d1a58f0ba48f729c29d4ac312653ade52ad19221a710e2ab4484f8e74932427e1a55be446d274f85f27d568985883a4a8f038a7df30d7b91b1124c9f29f24ea49277caae02bd0f64491b9194621ac91924cc8d4e0de69292bd11e116c783a655a2a72740c81c344cb1c8582dd3c498d90363d2441d1f9391f81ca54ac5)
(k 8 12 0x5ebdc29d32449931f42d01111406d2545694c85bc7c348bf24c8e927c992b10bd325ee85a028f17a5696e14a898591f23eb753888a2447e8a294b7246529269f4932562264bd2c4b7162c980c6c7b94e8097e5b8a72dd5a5e96217c7120ca740441a02bf2dc3890680af51207f295ee80af44996e52ac5f30d0f7528c9192f756846e7a808f985a654e09f2fe475126249a2217f314055191a6492925a4a0217c28da44998931a8b244c5264954a91be562c7))))
(br 96
(br 129
(k 7 11 0xff9193b0db3f86a945b886a9452ae5271f16e5f863a94ad49c2c5a89356820e7b191fe638835ccc41c4b90da9549936216bf41ca54af70671262173141afcc752b14a0a1a216434b931e7aa58c86d31e620a524e173d434ad2862949924e7a9890b949b4a091652ad63ea7)
(br 123
(k 8 13 0x53be498c8c0f995a16a726d4a42d2b4fc64519728691a28a5cc655a14b97a1656c644da97230e62529529d8e29e1a214995ccaeae93093a5aba93a564c44f9fe5cc064614af915a5a88324c539075152ca61b3b09f4fe4626e4f1114a4c95d2b2ad434f615a949fe86d45361ed452baff0a7aeca50d0b6b99d8b9232948a324d72a50569ce8a94a1a9f95c7c4b9192570d232ff4d91f4ac8cbfc26e3e95c353ebd)
(k 8 12 0x2e431d72a523a951454fab46384fb1d260ad8ca4d1194a9c498a329c7da7e5213f1114a4fa4d8ec527a24e3a28cb946888a3449c753e5ec0453a0254d0213f0129e525c8a74041bd4f5305f1dd465a87153ca4234ad489465aae676314a2a245b9264c89f23b4540a9c2b54e2351d49ae6571f13e27d6a16e4f94f1f14e2453e93948b52dc5aa9c935c8a510aa710142a7c528a72553e9363c2c25e4fc650a8884fc458a13e5ec66160e24aa7c5a97a4a9728914a0f6a5518ac95a73232acd753ec506d5296e4f53226c34922a293d2b6b2734fa9e3e11d4aadc5a91f4a93d42a7c3b98a42a644453e28c995ba344faf6031b)))
(br 90
(br 129
(k 7 11 0x106b72b447d121254a4f6c5649291b447d0da2a244a5253fa3e465257f9ed629b29a869455363e10a359371f91a9c7b853ae67a0f6f742cb1047907698596242d4f3d8c83fcaca7a3a58cf423e4a95c2c8d9731fa491d0b15b91e4d91f53823c9b9da929f9857f5d07fa7f25435062fc47cf69b12785a3ca736da652a5)
(br 147
(k 7 12 0xa314aa727c838b13de3213f2341e028516e44819294a548937aae0e27c9b29cab2e54b1f20e11e4fbdc2954e29c89559731fa680c99faae02538a326d626d157070b927dee58a96bb111ee58847a6c8f88f80aad12bd)
(br 123
(k 7 11 0x13f1f0f69dc44bd17a0df3b29c9f8fd449283d92952a6c5290d204f69f8f84f9371f1364fc8c295360f6794fcfe2223d7a09f295371f2f45e89f0ae9b8f89da8c9f2529b88cfcc35d17b4b14e48ca6a47194f888b2495a3f591234f973499f88ccac232a55194e4d8a54fc7c6493e58a221364f9d63323a290749427ca58689b7fc7c2329b7f87b63c8ea285)
(k 8 14 0x43485c951f444808ab44962bd05596e4fcfca4a963e888ab27d7a2f6964344353d21a9ea7d4a28c9f9fc7c4d93ebda8848972acc7d11202bd0d2649b44fe232303f8ec9f4d838c7d4e0e29f23e16a5ae9841a53e2acaca7cb79f8b744858a6ca70923c8d29f8889fc04b12257a730575184fa940d26b52c7d4e2dc4aafca7119a289f3e9193254b3d0a7a294952c7c1f546538a51f53f51588aca7c8923e9aa7627e5e0754fcbc4fc7c4f69f25a4a96164fc9d8b115e7e15d494fc8e0285))))
(k 7 11 0x2b4bd4648ca9d0109717d72294bd448569c4c94c4296325c9934d53a031f17a2da9a2f4e22f59214a2e69a64c7d4e47c2e52e8d216031b14a48d194355a2dc5682fab572938f91b46456c9c619934f08d5b8a56190d64c7d4f0317e5c91f21b0323e4286b16e06bf52929264b92322963ec3568f941c1c5f30d097a4c7c1c53e41d2356c657af7))))))
(br 134
(br 98
(br 129
(k 7 10 0x2f441a94a71e45489b5e9924948f10b2728d95a3ea72326086f54a6d4af71520fe92a6c548548ee6e8f139489521228ec6442e6f2960a0d4abf14e0bf919e4ac8899ca12851fea9498516467914a36912a92d536b1)
(br 150
(k 8 13 0x5aa24518bf27ef74fa1423c9f519ee5faa4306822d6229c923306122449e97e978c148e970994a3444888a7e0d33148c41a6e895fa7d0a3dc4fcf67ba7d224649aab3394eaf41b54e2d4a922e5e2ac4495653ad48393b36aa50e2a4a77b8890c29d24452c9e424c29ca341c60e2776536aa546c91230e6933684e49b29d9288a356a24c25ea343965499b44189338a2552054ab234cfd462248d9123dcc53f110a9153594254653844d64a9157adc253f23119a28d24e4a9988a8a246923e4faa6b256d1748e129342ac4388d2a58a5ca58222260c64c20c33509238ca41eca3308a338d645e856cd72f4f453bdd922fe521865b1ee5faf6b291222c19c9370979ad0e1b51f250bf4be5228e729298288a0c0b45bac8b111e4fa8c87948f7889c552a5)
(br 132
(k 7 11 0x123246f91fe29c4c6b69f91ac44896247492ac4c954895a5e1ad3199ac50a2a441cc154c744287394a3a8d0ab468a342be49ba5610af9978732a44ad3e17d1a8591ac49188b2a65ec9aba4c469122c4ad3f823e6e24e4aab3c92216d372b49b2364de62918f77ca7d0abd)
(k 8 13 0x2b227c4faa646b1294c914654846a8c48e6630616bf4f94a123519364fad42953ea95888f1fd933b0893066a5344293944d65625642a53e53c654a1fca70f69b27254a8d931f1622b2ad8b12ad13395a939112214891671cea7395fa7d822aca50d252a7c8f93eb10c12253e52afd531117e2fc5fd453a2749113e4e922890bf4ea9672bd02fb06327c89ba04ff1032b58858a14295527c87ca3442ac4a59cc96761194e91942d142fc91528a526aac8aa8514a914fce57a26652b04a926f39888c914b39085ac992294c99ca8c4fd0a6495229c3da7e733b0a5389123254653cac6197a29ca9649392a54a8b1393d912445820f660ce4a952a6e3ef7))))
(br 90
(br 129
(k 7 10 0x23512a929c9cab213d358895fc0460959444f6f74daf447d014d91f539eec911a8e89b29c35afe520f7212fe3e29d2107fac959a7a1c4dd0e0c73747888a533741afe1610b9bd34ac93ba6c849692d9f87b42e6f1108360896a3441c2d1e3dca5eea514a4183f87f41a956e14b1f5388907f21e5aa50712033b06da694b253f9ed36b1)
(br 94
(k 7 10 0x2029f26c9d2244493e4e9e423e168089d11f0b04f44a7f0155890a4b1f0c99fa43014d9ac4e4429129ca96161ecaca128927e020d74b20e52ce53abf05f2255622422622919ed3646c9ccfd234fac44654a10b193047b4f88921536f7)
(br 136
(k 8 13 0x26c6496ea3242ab16e4848752809e8990c7c8f558a53053e23e4b66ea55fc2c5593e5f89f324a2a354627ea32fe5b011461128d0d6a59e860c7c9f1aca38d852a7c2946944c7e42a714a5667e0f28523ea9a289b0fa9f17e8fa2427cbf9ba3ea52b28ecfe7214654cfc3d8a952a7c56d1f3d899a3ea952a6c39952899089ea662b31b9ba945197f0705fad8fe56499a96ba5155935cfe5ab10bfacea5998a53067627c9b9f93314a60cec5293b518ad9ed3e15934a7d373f3085c9624fc7c99c648c9132d4288941c5366622e6e1ae7e083588c35d9da9552f7)
(br 143
(k 8 12 0x13527d3d16ea32fd5917e948bf2729290a6baca9453a7a11644cbc44d6546c90d29496e1123da6d924fd23ac897ce49c90b594a54ab11594f8a39c8b74d51a4bca3172bf08536d654a14f2f152a36482269ab7272c909fa686d9fd64a69339ca95631b06b5b9621ec892b35d139ac9845886f44aa54a12245937252b44da4a5c8a326ce445aa593211296082d8f681589292761ad4e16d3e4a536610d645936a929a85528a90d645a9d92f7)
(k 8 12 0xf71ee9f202a0a340de4fcad2f565357ba940f6f797a6642656918a727c9fadc5393f2328aaca9636b1162858538b74947199ac45354b0b90852e7e52ca560ca41175d52993217b885a028d216a514a1fd46539230a7a8a72a54fac4f742cec4bcbf859ee8085ba26823dc7b9a49ea965fade523dc7b8358bf41ce4690fe538d644a161759071152830c2c125e13e3597f0b41ce4b729528a32b72f04f97ccd010a535c2c4bd46f704f97889858a77b9a59207d64871accfc519364fc8c4d925ac883949594a55256c4beb685a0e72a5125529a444a464fd2318ea5aca15632d)))))
(br 82
(br 123
(br 96
(k 7 11 0x133a6a6a4ee3f394843287b26d3b8fc4406d9da346595be449a069daaa40ce21ec49ab4499c419d1a9b9b89312624ce235a1d7224c24e96819b54e444aacec1b49d9da7f0341ca420c979ae964dd2f4cd3610aa721c215069f17e4f8215069f9b89f97a4e162e44297a8fccc85a5e7c9b65719)
(br 84
(k 7 9 0x20c3586b4589799c369bd3625a8544506c31464d90b4acc623c42a6c6b9293352c42c2d3b41afc3890a4391e10f2b5188f4984bd1e711294450b4bd1f2535b1c4e5194852624c6b22e3e1745125f19ac8439061ad1f030de8591a939493948622b9)
(k 8 12 0x5688b53986c92e44d93c324b98f9262b61ec8f9db24b988a5c9488f5f97214d2495a9764c0c9c853b0c9ca4abf9688f20c5e9ad2e2f453b0c253253590b41afe06911257c8bd12f1f8c8a6c64c91265ea5e423244194f290c3948c37c9c4308bd4bc965a091a6c652d1193269b218189da56bf2d69db0c358b9459921635b3dc7c25c615f871216615ca4c6197e17e8341e5218f5518663cb6b222c831ed93030de3f91e26c933889b41cf6bd9ca7411af90927c8f948c668a23e891125e863d6573551727ca3420c58ae69a107374ce2241c8329e6b199c9111865f8bfa8962639135910b1133b88911222896197a5889dc458f3909ba5f59444a5cd4be2f4c3459111073524c645395f27d070834fc2d864dc4d9c5255ebe65a85)))
(br 144
(k 8 15 0xb920c25c9ba4d925c9b488a3aa70b164892aa410692ac4a797b265a172612a41b41ae4a56d965ec90c94b8b154d351d498892e4974e4c95e83fc97649b4aea5aa988ccc27e6d29e2241c3f854ac6b73f0832b5621b54f2f9682c47f9b87f9dbfe062746d0da65041a5ca99f856a5ca997cb45889c984a91b4ad97b25272905e92739af93922249ccd7e2a45489f22e972d0b94e8c92746d308c72e5529313abd97c2c0e234a5d262fd1932522464b91125ca334d4a45f97225d03af871494b983d64538de1ec9e8187d172929ad2ec94e89b92e7d13a5ca2c26972891729354864a4c7f1728b1364f136458c949c0ca90e25397e2b422c6b2ad5aa76487b5ca5cdb1f)
(br 150
(k 8 12 0x2dc63c2c30d3a30e3ea304194f358c8438d6c17c8639829329e5231cc185d2c3e5294ea161829307d9c9829d0c342a266e036ca5829d42d062dcc10fe42885a78c12163e6b53cf42f4c7429821865ea149ab053a186853054e1920b6c331eb30b2b683c7e7217a1ac438d6a760ccc5e8a71ad830b7c8712b45386b22552c709d2a4d6c30a925d0626c5493b4ba0d2620d4ec194cbc8c93720c9f92e8189125d034187b4443d936c19ba4e524e51b4963e4cca5c1d2f0d254821cc29d7cc94439124449cca4f913a428db593f81648942d653149cdc489115650a21512304aca14fe4a442d64f94ea0e16bf0c7226b29c8b72b35131e321065392427d121ad4ec77c91924ac913b1250638ca442e4a1065b9c88342be53a07194cbc5bc7c9f24abf024ca65e4f9335fa0d52b1)
(k 8 11 0x979395faf51108c9926b9ea7688a9c27e224e488ccd0ab104fac4298f646506bf13f57428c109f9789d5fce57a88c2c12e9d2a4a2a16325652f9c86b2fcb113e8ccbe66097b054e5653a58c64db1f17253922464bd0ff57e72b94e8b923e9329d823042355229d8329152608c1a7c2d0e1064dcdac1125a88836088d9ca74175254dc7c2bab4a0e622e5259ca3e0da8f0a896cda8715f9c982930a9306d224a9cca51948a0e6f0b5f9190428e319a88bf31c649fe729d131bd98e31e72a2aa56303))))
(br 94
(br 78
(k 7 13 0xbf4bccc325594bc7c5c842afd12465590deb94bd4426a9f97962565355f92f10b3d2c4f647d334bce4c106b4b8934e5455f89c9fc0d71f4bd156303157245331ae5e25c41a24f95f91956492838d150af958cb43e65a24a919c959224c92b695a4b3918283c64496b249992f9a292512e3e435a5d27455cbdc1c6325c9924754532840ce3192e4c93a83deb2790de3d97e498614bae44bb264b21)
(k 8 13 0x96855972899ccbc5cafc4884ba7c48aacb944c849098224c90a729155889304245122457f2d11260c853f0b0267094fa141f32d4fa457e2464301060a6c184750be939b890d6446a5f09928935ca5d5a224b2a12928ad1ee8a79112495f24ba444255a4052e4cc912234515b2f8e280cb5094483fd65394246f122a2a1293445f2851355151a4891213638a4c84984894050ac14fbdc09799a364a514a2830ccd2192a4c1d5259087b2b68a9f0ff928569d465a294515a752b2849732590a5cf2514f74cc449f32d13da292b3f816cbf653e54d99c244f6121726317c8f9ae8a4c43fc9635ae47ccb4a6a5b09998409ff093fa5c4c4e646cfa4c519263390693fd644468a4cc7f98be65a4ad1b1fe91d143ed267fa473384a7d0ab1))
(br 86
(k 8 13 0x19223ceb21075496425c982152b7152c9242b9358b9152c951a4c40d8630d0240c9ba4b2d0ee25e3e8192647c939b87524d7242c13d033d8454bc7e4b2164a7449a0642a2eaf88597911324da55c90adc55b1c53d1e24e5e8fb26460939792d0d3218fb252e204850f290a7d82a70a9948a98891914f29266a2c458226a2a483cb51a274a93aca41a50a234856088b2355311619090989373d927655353b450619692d4e8a754cd44867e4794e4982f94f214252e7564bdc24a931593ca5e4224b2d1364992f038489724c4b8b925e3e819d4648c925a774b8b949c953a1334de8b1912eb918e5baa24c6332d04996f57a6c250ab1)
(br 100
(k 7 10 0x42c7fa6685ae4a9242f71525c94d59475216b2c96429305c94f397b83dd142e9d42e4f62e52f2590c7c518ab272a39a82eaa43d8eeab1063bac64b2d15247d3923f21175721724dd2347e8a750908fe7b4d8754bc956303)
(k 8 13 0x25a7ba34f910a205464b5f2bf26a17e7baa51a7cb044a438be65aab2b22a4c19a89ccd5f23fd592529c9525c95130539408eb358f8b91525c903351464b5eef94289fae4379ff292042e529b59292a5fe8d81b0c3da464e4ee2727d4752647d230e2ff0f638a4e8a2a4971731f1723fd231c68b033a84fcbf39565232463da624bbfc7fa471f1237c82e9deb32d13648c2b7593dbfd2f031034b6b24ec5fc0c7ccb66213fa5ce63a4e4a0c85035ca4e4a1f5311244c6d74d1033dd659887bd3565a2c6449a46a9083a887bb1cf254d649692da292d3ebe4639468da6614625d8f599c84bc7c4bc8c4acbe93a2ae50ab1)))))))
(br 124
(br 98
(k 8 14 0x63c94124c785cf42347d6383fc0cc79eac44faf41654e5465f1bca155931514a153899c94a8a671d24a83a33455e82f44f98ebf92c2d197b87ba9430ca59ea9c499191323888d9cc7446c954abf81a746391d53927518274eea313d5149d8cbdd3e27b19444464a19e8a331c0d69d49c64a18ec9c5f85fc653a638bf31e3b0352b04368fe638a11376191abf5191d40c8506d27c36b267a4ae3aa108ecdcca1ad0b4798e8d5391140c8509381947290da49d254a67a1fe3a4dd2310b2ba29cc539464453e4f51d12faea7a6d49b1d62126950f263946a10939c53d49a227d1424948f49a228d16248d11468a124e92a4d119e9b55624c9b0fe4743cc951ea1091a168a1fc4464a859ba7c9284925e5156919291ccd1f253caad7b09)
(br 94
(k 8 14 0x4048084c9831999a744cd4717e3fc0d62172528958d69709795afe0e9d7b90113eb109f2ae027ba4480a668588e9fd0142e065149129452c2dee9d9c8bf26e9f25e53d374bceaab0659b83c9227547848a664f4db3750972f705c956973689f12624d4241cdcab3c820e6e9f42ac6132504453e855881cd2a9f2fc5fc041847f9294a42c92c2442c453ef70ca4a86d92888a5c398999047d1cd261ce229f42ac66e0a55f85094b379e9fc8914a14a911c912f7123014784ac04b15584b93eb1085195627bd1485842d17419ae7a20c9b8e27f5f838c65eea5048a629f8587f0ff4712298c2c9ea63338b838cce3a951ee51e2e4042ad6297ccca292252bde0e0954f97e9117ea585c953b2d)
(k 6 10 0x4a9472717f0324e81a9cb120e54451b0632272a5c5c5fc1c4e57e2b635cbcbf6096c25f1960cce5a2c498a4a53e32bf2726094f544c18ccf6069d)))
(br 128
(br 94
(br 150
(k 7 11 0x2d42d5364992eb122249895608fb4ba7c24d624252e4647bc44b5304534c19ac253e650852453e2249f5aa3c609212fd6a16a9b10a975882c69293c8c9710a893053f1b0594d5191234fa64aa1ec5aa2499488bf485198e9929d1225a89d19284912b51122268234a452a2749f93eb55884f4dc30c1d1f4fc224ca192a3a3e494a8c992a5e42ab)
(k 8 13 0x5a982112b53052a3fc9127426e3e8cb04465364653eb57b8c141d2710a83983171564dcab4fc8e122548920e9104492aff4fb04448654c99230d729d0ab4483da6c9f60ad643350b15c8a0a54bf3dd2208da5d72bf26609735846a5cef335c92341d23394e84ba0f1909741e3241d32648975ca744652258932122ab13a58a5d726d9088d07fa5d626d07b25d3e2546b55a4448c8da5d3e24c971fe46e469f58a16120f65893f5907b918ab83a44234d658a0f095ac945c97e032d55329d908839fc1568d3597e4a92558a5e120731253e4ca55824648389560c256b1d))
(br 98
(k 8 12 0x152b10b1889932d16a2c448a349d92881ad63a51d353251d4465a24496aac222499932d42ac69a7b23e8889f8d8aea72b18188d40e120b52a63f5d05f46ce41fe8546c266a40ca916b5112681c263a10ab10f65592927eab358bf27e374b18ef796c8c10ebf32445b0d5212d5fa641ad1e4e94b96b25464b44292d63a4c9698ea35885ac4451c7d09192588379dcc74fe972d55c1c1a5094689d2548d8e8a323e8cbdc23f354454610b45244695fcb453888a0c775f835d2d272231b51c7532c1)
(k 8 14 0x27488a068d103054d753711589b458a3e8885387b4dac60723192589034e90346c1c2746b46e46839824496e558ab15244d0441e7260ca43dd522ad131146842d1c46d0a81adc40d7e4fc448f84d89495d4655a26233f13a445465b91155c1c23463a2485b691f1565f27cfa84c8d622150347c4251b31d1e8fc8c63c1c28b2517d620da2fa347b5187b6386b5b836d14889f5573f64cb4838952748d27a5fa42756090711ac15b92341d5648d0758830a4ea3274a913a9186125a7360a7c9682a67e6b88aac3c911548889ccf628c9f2549b91ac4b61114d9ec5fc1d2330460ade071d)))
(br 98
(br 94
(k 7 12 0x125253c84ace7373fd0a930794788ea6a88a0648c3dcdce68f5fa841e50747ab44bcbf0e67fac662216469b2360f6911118d849c2c5fc4485ab7359b9fe85989253dc4952b7b9fe8d8f79ba16469f12a4dd074f41b65e4ce0e12a4f91c94f2ab)
(br 100
(k 6 10 0x207254f52d2ac3cab44bd462354e5583dd46851e55a5f14647956a588f7b853e3647a8c4aaac1cd2649c7350a9e7a6d0ad92895a3e5b2302b64a96a3d4610e4792b45d2f4acb55707)
(k 8 13 0x5692222e45d1b4f97d0b311464896a17f1b2365142c8c518a32d55707032cdc5f56a36284931a662c127a304494da4f582a120f2d17f0346ca45496a24a959a54624ca125e31ecb254ad5609518f5b50851aa526ab8384397ea102aabaa14392a7517e5189e9ce568d60c745494610a8d08d42a84a95f8852a4519255f9ef23042a357e2b442e5a17d0a8d7b88d9fe852367b3114626e8d5f9ee1431b214752369ba367ac14f90708d98cf4475529395b4fa8d5711081ca6364ae224465a25eab12f92b1c92a0624a6d49ca48190a5950392bfc1fe851b51a3fd5f9e842a7c9b98ebf96c46624a4c715663cac95c74a3a6e2fe5227e3616a54a7d565744292654d2449c0dfe0f68d2225094f4be5a870f236a4d8f259187fa54a130ca3256949fe12d38cad8e931532faae0eb1)))
(br 94
(k 8 12 0x17ea108f3aaac888fe12b3749a7ca7a5e4dd3e5f8bf13526f255fa849f3fcc417f372553e5585a90abf1225aaac48898cdd1b42a7e6a891425b9212364d4e6954fb0417d564993e3f875255334b8ab26c9f5a824c998929f4296a266654bcdc17d6aab9685a9ec5a92aab07b2157e0f7373fa4c2467b5aa6c267373fd0a918f69f07f156939ba5e4ddfe092852466d0ff39c868e4b4a29e4919b48da16669792ac417c954794d9b856a5c9f20e1829f95d1426e46ff04bb054225d5a0923da5c309120ec953ab053f379a88f15a5753e27d63371620eab2a3c574daff4d8850b75d4fc8d0707b4f8446b67b588b127c48d3e58d14e625e509d51e22c3a9629b7f8b15ca5e4af7)
(k 8 12 0x2dcc12461d582a7096a55830b0da918a31fe0e286752562a9113ad1496a552eb112e858c77ba3a2365227aa742c3d986f788888a06a742d9218e519ec2fa34931262f91124d033d8a324e0e7f0ff5094e3fd2646cb95193e8522281855bfd0313f11a186d1fe854987311a3db1e5a9758c94205114f850a229f3a8284958ea7a3aa7d822ad1213e9791a96a3b2323a07550c753ec15392d1831111e63b25ee2064284d93f1140cba2844dc450336d342fe2220ebf3fe068d04b8d9028190342e2291a0f1d21631c7f0734d942bfa394717f112dd1218f471ee31e8f259192931cab83cb562b5))))))))
(br 123
(br 130
(br 90
(br 94
(k 8 12 0x8cc6c3ea024252a81149318e23f87d86a7c52a464b8671fc612150326e64a5d02a70fe27a06325194ba3c34912938818c881469012847123d3e23c811121a592a553a2c4488917d1622444a04fe19e8b1027f9fd420fe8f927af88b97a04ff5388d2967f0fe854f8891123fbfc53912814bacc406320de97a48b48bf81accc12b90914b192330112eb112780a251e0a74292f190de479032ba261a05790a2425c8592c241fcb18192e42c65fe9b)
(br 100
(k 7 12 0x11121442a2ca588c90d389a51646d2b435193da5c4ec4bc6e224360629a4b9a51608f529844ed02970694590263c0cf6a711f4449ea5e222ff31cf685a141fe170352893c7d11216444f7035388110e40cbc8d9fe4f5025c9a52eb312b2d8d2444710b68fae83d8d240cd48da57194b91147c8b14f3b0cf34cae4e21ac510e4590319818959c495927546367f03f9ee3695c650aa3)
(br 103
(k 8 11 0x13e235466113e47c9c45a4a49c929712725e3618497869a4434a596827caf2dac9724b458c961222d0b24681216b92171ba4a144dcf612f43283274583da7cb324e4ba2e3711094ab288a7cf64ad1b518426568d9fc9ba370b4283f906b328c1753e40a2e4e1ec8b46ca4cac568ff2694b41c652ea11254a6168da5650c1f656a1c640d319236928b14b8ca0d2e2be7f9ec3f8818590b1fe94c64f6a11294689ec652985a956642447b148dc950d071159348fb494963649447902204fb4995c654703)
(br 88
(k 8 13 0x10d0f23890a29501434b73b13e2fd124652e28aa69035f93f1952c6c4644fca54b0b2228184a9435d11a855f88da07113fc40e5250d5151442d3632a50ff63c8d4e48c8ca9442a1aff0fa62a33114f8a1ca5090ff4ae128d1424190d4091f194b9ec54519408a48b68d1f48fa4a93a0493ca494c367624e4b98c1f4fe1547d2951f0314a48cfa9f8d92329440c9c91b1656a311988869284a316e461fe692791113f27c8c34a229fbfcda435252222d8d24f223195289195c529428f93847cbf9195c0f6449fcbf8889fca54b0d10e2b87f3dbfc1f489294b68f818bf2530d11a40e1aff23d2e9b)
(br 82
(k 8 17 0x12d4ed1fa8c848108b86b1c8691e2160210a819ec8d88a2424a0240e4a06f1fc979d9a4a10f646c0c1366125e3f5112d4ba9614e7b81d0c4d96653c9c4da5a50847afe070b3689fa96889432970b81c9425e76a5a162aea9a970b81c35060519851a276693fd749da5d2725b0b83ca44194d4bc8fa229f93860ca45392735917114696940c86a9b2185ae4b391630a023aaa20d6539064dcbe7a0a7a9a4e26cc35d18220eae3d94e306a33d50895a8c2154e8b13e0c253d75fe29e1a9b03894ea6a7a6d7f92b869374f6367b8f82492330a7c8b137249ed271371d69a106a3ca535ae8b929c30d167b1b8894750d450be63d3475147ae97f1f48da2ca41671b166a59ac9b22d1a48cc15144d91e53da55f1fe47a0cf617ec114e418de5f91f6985cf60719)
(br 136
(k 6 11 0x11f48d5b23e91a6c3dced1b0c1418d68d8434d2c14d8551f41fc9bae9a4f66108b2093626eb23e95934891c6e3248e1285041a6f198da1242494a127107d8dc64925ca5c4da362cd4f27)
(k 8 15 0x839826f26a18527ac9749384d9e51930a366394b1072794973233fc810de0f260d65232b86f48c924a445c640fec14d984977f90228c6b22d724642492748ca42bd64468c262bfc4b8c22ce4e8108b8c95993ae4b71f0c262907948c125d25436b220f299a92130441a5dfe49493aa21468d49c9baeca52191860a34b912326c408fa7bae98441e6aacc9c5c902485517fa5e3e1746389786cd48d98f23969a49e86f48c5d2064e05d479197f9ec9b30a843a861174869d6421fc8d21a9b8093d1ff25434d20bb594d44693723204638b348e3669a482da04ff1fe40b04174ff268bf2055913641bfceb4d41c59a563d94902fa347d41d5e3646d37238c83aa7a81232469199ebfe1285)))))))
(br 96
(br 94
(k 8 13 0xf91f284a34a51fea112a808a161a5c4bd274ed4b35a162250120359464998d8611fc4cc6c80c34309ccf625c8cd2c90a128cbfc8c850cdc712565621337859cd269f093cad261e49723695a1673908891fe933691b0ca25d027b0a14fa56733fa9c2175b4dd3e2b32124f45538892454227c498ff4f96d1a1018dc9c853f85b2a290a8a4d52b7f9ac4c87f5388980c6d2eb309e679fe2365b1192dbfc24d227c9cd3e0fe09a9f39cdd421ff1f0ff374047fa8a8d9841fd018dc9c869ff030c22694e4a95180937515f2733791f434234812268a1fc912264337254a74052e9b)
(br 86
(k 8 13 0x25c1f26f8190a3f92e9b07f938af97e061fd2ea3136137273f88da57275188d26c8d93711284e6075a2c7c8d2867f4b8f94241a4feb32423f8b69b42a7c889114b91123625e6ea14d89712ea110f0351b3c8c84dc7eb2465fe26e2221c9b5088190a9110a9f2168713ea19fc81a6cde13794a325cdd48cd7c94a330746b0c24e95be59e07ca1434d2e6e4a9fd3e07f36cdd425d54510348a1a7f9674ac5fa28a39bc6439a6e5461af912b073aba7c579bc242dae51a2423f91a8cbfc959cc514e22565b46ae52e93)
(br 70
(k 8 13 0x39a4c9ba6c888859cc28b3b4b9230ea2fc66965b49ae424c9bab883a891f24e8a63863a4c36a6c81a0cd240c93103419265f09326e3e20c9b1fe9381d44a107128526c78c841ca545137515368116923f5151536215270d1190e33749b1df204f96d066b0856385f3e53b2da4d72a50da1517fc0d221ad2e4444bbfc7f92b52d2646e229f2d85fa64936387f92688a7ca13facc94a328d89ec7c3193f1ba888fcee8a2daa8ca48fbe5092362865719ae84fc8c9f93f1f13e50c6c50cace60b3a89f31f444404d6959033b4b8cf26f2b26e1fc9f94cec349019d9431b93886a3e5f0ae26f193e54abf21a8db3e06a3)
(k 8 13 0x424a32e4519861fc511363fa053e12351c9d0b4c863a9c8daba93a8c85ae44fc24bb3d021729424f937b0d4e24e99519b440c8751852d0386a9c63a3640e1aa34c8399473d11248c353ec518e1fc9120c63a1632215721fc83146b90a114e49a1632c7136136f94642154b8cb1cb9af8bf12e1ed0b5fa0451ae48c89385b1d322fc0f7039b8b685a05064d9e898a56c70bf31d0a18e9bc2e071917e0bf9ba6ca70f95a606834089328442d26bf63cf48f832a66427c829e3e9b137272570b948a31039b9032157e50a6c42d8e932968592f2fe36838cd74da2e442a9cc3101368c281a6c26cda818b942a4c5187f42d260767f0c28140c854dafc8fa6a2366b20649cae3257cf94da5c4ee22485294452e2e50a232949ec48aa29893b90a530b81a0e1aa5))))
(br 99
(k 8 15 0x11a2b6334b23246a4c91901546364ad1b8ca144684686b5fa94ad8cc0c326164698a4a40d68d56d4452c2cc52792b18b2342ce617eafa345689ea526f528935fc2c4cb160640c1cd03569662067f17d621254c64649ac48da46ada8a3424d624c4989cd0356c2c4594e2473158b14f20b191d2491962f9222649f248e033502c6924c5f28d91899246b1294c98dd4417eb34c4f99e83c93264cc4f9268f9325630b42cb48588c8bf85c0d4a40c3fa841621ed33038c903859e55a4ec52c6c9d95a40532405933516629b57528c92c458a9657190c92965e2b4a52d864ab453972a5378b35fc2d0b2112a162c505764a93445628d2b4c20a104b235632d9bc2c2e4b14695a2c58b2b399194dc1ec932ce6f0b0ad0da3d9668d0f6c558cae0709)
(br 132
(k 7 10 0x8885fa34c591d6c619625c89b9fd2718667a6d5a30cbf206b5936b14a51a40c88891ac6073762c9442a4654cb99385fcde07191354657e5882bb2950afc9290ab14689392ecf13d93a32c915740e3293ac55a0e61cd27508b181cdd8b2b)
(k 8 13 0xbf3248698623e81c657ea52b45290a33e06499862150324d7e8d16612688ac51a324b126288a34237234694748cd264d446492b58c9d5a1a47d21b311864cd648dc8c3490d98b258a24ea510352acc4ba06529363e49946afc61ab40e693cd5233493249c9bc0d4a46d0d64b15223e43e5119ba1a33ca496c4ca92978db0c88a3656495be61ab315152861226b223669a482bc6d32bf2564d527479018db250b2d1661923ea1a851b57e5c96221a47a143291e86b249719249c9b0cb190ee1fd06c936ac426d2ec304d1f48f12b8cc350a26c42a5a5dd538f89b9d9ec4a536c336afc4acb18cae54a0c2c911f95ac43c90a2c656cf0875893e678b14b9c4588f24b93749c8da56971e48d91b0d32b9ba15927f18614a970967958a6d5b21)))))
(br 134
(br 90
(br 94
(k 7 11 0x42884cd6969f29613e8552ebea7040a349690795cd61264a3297232a588d4b8a5d7ca52321a51a9753a2c858544fe893d8854594b22c849378c9ed3a06b4292d4be975f5388da14465099ad2d3e2144f8d27f19284a3410a759b94f194bacc57c574482b8d3590e253c64a3c250a2b22bf2d8894707fafc46828928f090f660c660602d1a54e80a243d9474d65b094652e9b)
(br 100
(k 8 11 0xa725c54a8d21116599461c4ad2ccc21c48d4b8b09245492e7112ead34cb457c45aa5661c4ad10e45aa5460d6458f75f0a0924e256cd4569215169b194bc7c14a7b538419ec8d5193b1671f23699c644794f0bae8b30a59da8c8b5493514151cec319671b22c8c8e23e91e7b4bc441ed2e42c8b26ea0843cdd2ba6a16629ed4e1227b282a923295a5a5b6528d19f0b5992d08b43867d051aa907f13a5fa687120d9f1908cd34f65154d46b154703)
(br 88
(k 8 13 0x12e7128e1c52952cb425eb20a990cedfe1535925b1952a144a676296362b2a0b3e17030a525d524663625aaea94a719e52a7e1711222565294657e4a462c7d2d1194258a8512d4dcd29498a4de33114f91111940e234d25221632a55391f4b48d25a88c652e7b033d5262a33594288512e67a7f5996854d051911ea6a7e495414659f598190910942d448fa0719409292424eea24a65aa911f40e9b195286792d5054d26ecf8daa51988a8c51e7e47e9a4a51f24a94cb54a47cac9254a54b2d4b93f11e9727e0ff37a688f4bd1c9f8714bbfc496b2a6a96062062bb4d349ec4dd2d81a2430a068c841d7552a52822a6be8ca5e229b)
(br 82
(k 8 12 0x13752d212b24be520e292d6499a5e9aca4d32d2321c48ca8caf8c18c9ecac95194a6cc208b1ec9ba8ca426c7ba692960c652e24b595345184f9fd36459a5531f1729091f1361072f5492d85c86b24b40ff37a8a7a3a895d44758fd3442e6e95a5e968599373729cb98fd66328512b14e1ed0b4e87b3acde322a4534d24ac85534f71925a90c2eb20713051a3da6c3d95d4b4e260c644dd4b5351e106c15f89da0d9f0b94c0cb48899684d90a81a24b9af93b4dcab9664d98f2d5488320654cdc4ed59349555a559449532d8591f26a29e5b1b0758da5a0c2124f675a2cdc9e875a2cce3311)
(k 8 11 0x41cb30f6970c25492f1f25a8f90a15b2d9493b0695690942cb48c9531f9a93b1294658216d671f7fa345451942e52505290c13092f198f8538e262c650942a046090a549194b860c2c60c6c8da16b30754ba2efe0d2c128c8da16b327e9b9829b308464f255216236758c9f44dd2d8591b8c98a693dc4425c8540d020b92a682146a9546533b0de2166b2d25a1eca925ca3a0c0d1a102464693da8c349193da5c186166291b4ce322a4b926e99c64ea2661ec839d92d9bc2d1925ac534a7e22cf)))))
(br 100
(br 84
(k 8 15 0x41ccf19e932123b926751273511a45909499099a8870fe4392eb310944cee8b212858d2933aab406d9b8e27f1dd6623695a767f1dd4644458a1703418774588d256b142d261169dc044986f45c4c1fc875992645cdc1fcff2169dafe068892683908909a422e6f1f1064ad0b9ba4c46d332bf3b3891924d0711ae8831dc589865990b4992f46d0b419241dd4644c8f498a341cec4187761a2e5aa520610b9c86d1a65aa55f8968da8321d864b423d4a67c6c4790f2b2829c88321c1a4da8f96ced461a4c333d16c5)
(k 8 13 0x42c849d5454d4127450f635cb4969273904a51a619ac7b8c9214e6170348a94426329a83f98495a5c0ec83194ff0327212eafce66a17f038ca454a2c4ad13998a341ce5a0bf458184693b3dafe72911625691a4ae070962a8c24e629ca5a13345117398f8bf2f52d424990a35f97a53ce40932fab6960f684af4ad4b841afcbd23ea79c9fe6a14e65122849327507724d6722e72a50ad17aa73285ea9cea1243d9869928e46d2ba691739529fc5f95a539073e63e3fcb9146bf41c5cb3c9ca960629d7a558c84994e5ece4679d43e4cf56a7335093308539854b2665a564575332181881a0cc32065ea2c23d7e939ca961640c2d90ead09cc0d06bf13b1de5a4e63e23230c7b9cd353b81a8c2121fe720c22ace457e7249a29ed7a4e47fcc49b91947e734d81a9d8a9d))
(br 95
(br 98
(k 8 10 0x830892724465a7b42a7ca504091a3fcdd364450309181c6506c10e60bd40e3296a6c9691981a0d4a9d10a4489aa64bea3296a95060fecf0da1fd9eb123296a940e69f9b94d0ce39cde6627f373fc4536a91392a53e0d29f4284ecba9d7c939214f92de9c90b3507b9c98311468a9272853e41dd520d32d0f73942cd49b846cf7379c9520f73760c453244488ce43fc0c41aa441c644e559444c28193754cb54aa3)
(br 82
(br 84
(k 7 10 0xda4b1ac1b64a18c4b61635974618c6853facc495214b4d61fc4693e6b8d86927e56a31118da1626e8d24a94d567625a90cec40c468a285a6a6b1b2062450b0bbea0c42903445065a5479b83f93485206838c81345d3f90b0120c1b6b288c965a9b)
(br 96
(k 7 10 0x12b169348f64adf27f094c0d0649c2c2730b9ba6c1b5334d50b041d2c4dcdcdb5194827a0d722aaa5cec49cac3697226e6f1f7ca3407b88c6d2b5194b0d70b1323690b3e66e2147d5ccad262ca444f64d3e5362169307f8dc448d84293a36db49185c0d0719)
(k 8 11 0x4a496a6d1927225c49ce5038ca4446939aa89b4d43f93759968618490ecf64fc6c59436d469b2b8ca142329314b3dcb40d72946a17034892d4d4aa888ce43ba7b5996c2c2e6728d12b5191b4ad660beb39b8935cc650ac709ccb5f23e49da5a10a831f293a593bafce51a12961ce45eda44a55f4d6727ca349ca52929f32d4d88d18f552aabd26e31eab03266a3c8422490a66b22ef3b94841ce41868e0da48a0e97257ccb61642c96c6c215461fd272b12b42d26103214fe5f598753e53737126b904d9218dd5d0a46c4cc2c493e65a46c9c933909230b81a0e329d)))
(k 8 12 0x7cc9424c6b28e827ccec609327c8594d69912b2fac50a47c2c50659c0c933ac642972518f4146820c6ba0c9449497654c8b320c33e36730ea20e4a4b58aa424df208d50606498f996c95629b1f26787c81fcbb5958c965a16641b3c24b5959a6459ac6062e459906991064b566b142842a640f92f75996cc64a17d0ab1182b949c2c4ec7f26d024c895a4c9ca128546884a964aeae930f930c7c4c85d265f32d598989873b1d43f8b363a6553351662d2991222ace41668d95c266a4ad372e6320feb317293858753e47cc04848617cc9536bd)))
(br 140
(br 65
(k 8 13 0x19460987351d45896c2c4b3328ea931826196513959983354c92f51d593fca6c6c59c2d6251442d6658cb5f285067ae4b33053207f599367558c0c8d9725889caccc312e931218589f8d8493e586236498df575ca148d8cf859724e563034e84466f0b09cd3511a7c6c8d91627cbcff22249ae43fa22c35489f03fa7e9627e169306793f338584f97e371114e2f99f0360a944c88511e4fc6d623e4a54e8223315894b1b51903444a327c17ccf81a958221511222c10694c95926e9cd360688a9552c5)
(br 75
(k 7 10 0x26d4ec311a408a5be53e23f4559532b31664dac40b68d42ae43e5821b4991f2c1111a2ac66e53972ad1361f47129c2166e2da710cea799a6d861dc8fa06710b63d8afc0cf94dcdc4d926a760851c6c8b2366b2064291f51933265272b5ca9442932132264beb326e6e12f3e54b3328a52a654e5c8b34ac5685b599334dcdca58a523695d153226c9399a9d82bd)
(k 8 14 0x4289152b0c294c28182f8fe58cdca742acc9899e7ca2252842cd51153b142465a1632d4283d9f2ad1163d9f2a76287ca52a6d44612562c6069a91b88ce4515513e50a819032165a9152b1c25f4b21499598cf2f446d2b2d89a9265f27e96b3136618f959a94e210a81a6c6794a4dac47c99ebd09f10a7f3289f3889696ca2af484871a2a7293214beb39b85298659a146196652c0c599f2bd538a3d140de8b839f259a149ca94a58e2528c742a4d729d08f0d649ae54a2e59e52ca70a546c3b3f87f45cdd66a91464dabe378a32ccb624c1fd7a49ace9628abd17b350934fa144f9464d894d45267ca94e205b56a7c40e3695a8c5289f10a52a8b2b56a4c17a5f4e8bd3f82d97d26b318a294c5a89457ca6e6e14a9f2cc10a5b52a4d72c1)))
(k 7 10 0x4ca748d2944a51a26df288842a228d14e999a82584945936a903fa666a549292a4f94da754ac310a469365489312525aa49b4e8850f94da74418419248f1c536a952ac40f94264a88d7d1a1228d1329ca127f9a852c048fa5eafa9d36bd)))))
(br 124
(br 98
(k 7 13 0x11148cc911192a6a23c9f9186193f372357e214ad24e8890b3d64c249192313ebf84b1c2964a40ca12f6464d59242d13095a8e3f350812f4a52d8fe6391f40d47255f85ec4c4ac5fa9437a9e064957b19a29254d426d7b231425eafc5e8bd89a6ac984a742229f84851c4c5193f099a85198ea51014689cc467a9f9188331d4b13e274c752cf446d163247c0f64dcdd4b1901851ac711a735191f4ecd57ec1)
(k 8 14 0x4da4ea310385b1c5198f234640aa7913709588b30dec3166974e91916252c2c3c90a488731e448cf68558a358f2d046a4f0712249d4b1f42c32853d150a17e9952c6451d2214e4d9bd47a2857cb6b315f84a6e4628e61a443f86f11e498dea3cdd234dc254212c3684b99a47092e44b612529fc8c899cb499c8e129b4b913424899c48d28a4b6571907f598711fd270b119529032173948a8a11b5f1b6129b5fc953abd))
(br 128
(br 98
(k 8 13 0x27423e5ec65094e9828d04250a8d51851a35825485ec8c4dc7d3abf08fd15094eb24214c146a2267992b5109518a693a46c0cbd8c8206914251aa30daa913240d4a5ea757e10946ac56b2519e11ea92754a48ca50914257a4654a9d468214699aa228d137429354e89bb3d52992f4368919ed8eb118e4e88da8c9b11e4ea368354a957e5051110a91a22b15a88f22cb50819ed4e132a561a7422d3b47899294919ed3a48c46b3ca58da8d932d)
(br 94
(k 8 14 0x4ca325c83d937a5d34598f63fd372384c9448c919c9071372384cd446892c253652c9091b3f9094dc96322320f7354c9541fd32a507f0de9b9287f4ce6b0996a5c2e509928598d68dc96322942ce3284c9536119424b62aa7c8d12ec311342696b323284a6e6abf01eea67f528a79ab2409b84bfd3e2cc9b8c846bfc46a744e9fe4dc652ec11194f88c992a5539094652e27ccf458572829d5989d2928cc6d114d91b20e6794e8b0815295948acc4894a9b102459233d89fd1d2312eff4dc264a23284a7c91a9c1263264896cdc4ed2e129720e23284a5d9e8b113a8a12297192963dc253a7facc919194253a425197fa6e6ab5)
(k 8 13 0x8d294b10a52c53a4d4a92bb292e51b1f1024246f205235051a4a446543949ed4a274a0a349da82a313a14b294251a7b14a4fe469b58c0c3d93e1fe9b5894a27ca59e8a509f3c8b1184599e6334514e2cebab946c444a48389167c650919ea94f885123214f254d052914142b3c26c7b47c451a2a40f68f3091231d53111032a4ba13f3b3886120693a24a988ca54a4a452aa4919299d96c9199e52c6c23d528da8c21453c0c84a5e868c9ec9392e49c972d92529492c8e0640d1b0b68f88a6d6231c53e06a711124e9d9d88d29636a3236b311a12f2f5048d2d8cf42a2c28cc20fa8f2752e15c9d31e06429ed932d)))
(br 94
(br 90
(k 7 11 0x2969f13a4090a81a9c4793a1628123c9d92853a043aa3c2aa766a9726ea594b3594e49c3fcd229d03191028d4ba2c4ba46214979b8970751fd2e53a0460a769625c9f0f69d9684ba044fbfc52cf69d92acc91a5a29a972744bbfe3248c9193a6b0258b2752c51e1bc7b4ea5e4a9b)
(k 8 13 0xc946442d192349b0c92f9fc4d94d8cd150a1fd0b26d2a0926f27c7b09b30cde4f8c93dce464a158b2d19e316462fcc948e0e24c7b07f96a5ca110abf326260e6236964bd342ea262cd2353ce444d0759899c8c9753a16333514e4fa0e4dd4b5992b19c7b0f61ed1f4b6786b256cf1ecb30379ec9e33a6e4648d371fcc529c1bd16c32cc6795f1be5a11e3f8decf9ba469b5084591e3d9b4b8a4652d2b8c86b1ec8bafd15211173326a958d63d9fc3da6a16c289b45891b33919234ad2f4cc99d1e321be5a9b4b8629672b1334d696959663f98a6b42c4b90b0e7334ad9e598b191a6d7f250ca7f89b9b9373fc89a74754682d8feb326c3a8ca1aca29f0819e83da9c9b4e859a565f29cea978c89744ca748c26e32ff07fa58610ca4ea5cb630c308ea9f39cdd42c1))
(br 98
(k 8 12 0x1465a8ff1ff23aba14639821369d28cc75fa84569862d451ab59f2d0c148d5a96851cf52d5f92d5a8ff1473714654afc4fad59e147372fd8617ea320eb5304c346c4408d88cdd465a88d20c48e067b6385f622bf08da2a6ea314748d1147ad40818b72546c8d113db1e5ab111622c8f969035a87b40cbf2260f73550a061b5071ee5ac34e81ec9bcad0abf26ead27489a4e9593742a233d13133d162469d3d88f0da3dafc4d66ecf95cb546c9)
(k 7 11 0x7fb0d4329054c8e528d0a3216c75092f111034b58e252a3216c75091912b9b87b26d3b2d4bac42164b90b3dcdc4dc8e22217031163da17116788d42ca308d88851a74b7a868d819ec88a064ba6d621ec9498e41c94a6ecf1ecba9f13a948c78889d4a59e8d0a329d1e638971464650b3dc0d3ac909d4ba1619e2151f475185391f0312332511a194732632973d83dc941c53a974dac65ab5)))))))
(br 99
(br 132
(br 98
(br 88
(k 8 12 0x4ae2273223390f24457e0b7113d5035aa3c9196a4a92346a9c5f9114e56a9f25a3d5033d8f52b288cdd194142fe0688c8e361ea5d25b117da0c23c838294744481c8d1a2252305b0ed1f2b5084b68e2e8a3cb67288cfc44a7df6a3105a38ba2fd05153259181e51b5d2a5fe51d2316c4a93f48c79468b725968469c45d7a8bf15b23106449742b4e6ff508a10da8706d9fa5a48d078ea542a63a96a249f84f4733f3fcda1054f5fe6d30a3622ab01757f3944835afc2fe7292aae0e2fcab20a5fc2df224682c0c5f9ccf625a82a4eab1fc9192b48e0aff0ba49492cb4e2216770ae25a3442cf73d9c8414e32b42e06bf3681fe6d92aad5293)
(br 85
(k 8 13 0x41ca127289144690d2b50a2448f6610da5696a549ea2b54220e448f73949cb517e7f9b51b290ba9c92d9f856a84930c25fa342e95a69919252545fa4d2d83c74a39279892d15a2ea867e0d32d3d4f64b4a124d2724f3125a0e693974ff5088d49d273f36c140c2891b67e1526996899cdd2341e3a0ea8b5689ecfc82bfc49c82a26739fad48993f9e96f828999319e9cd7e6146c4424d115185fa4c1867a5fc451a4455a2fd3727293bd53a21c929e4fb414bf2224e65e24d7ea32b542f9)
(k 8 13 0x3915a6916a51224518d249942c11422d45090b3ec51a2638a2e5ac146ca4304d22fd262fc45974ad07f1ce567d90645b05431d17e22d42f90de2e9fe49a462b4b53d822cbaa12b5f24a5314d56504aede5f91b4aeb3572ecf41767a4689bcad0b93a4c24e4ef5046a4d2339846a2e4f2d60c14415825f912116c15084cd46bf0930c23ece73351b051a3ec4153d28d828d24ea15681d48d45b044a9ed6a44ca32fd5311)))
(br 122
(br 88
(k 8 10 0x1752d2a44492e224975594311f0b11f030e2973dad4839073e4e21069bc9cb52a69a7d07ccdc2054794bed2d3887c8f65d12e7c90b3d8bb3792a74938c95487b5a895a374504b3256b291f32d38883ca496a7a26f0b94a4ef924e17d6b4d2e90b0f74712b4b9033d839c2df33707ba3927052568592b42c7b9b92f42d2b2067bafb264a17d3f1122acbf6f0fba1a5c2acb5a6c9c5191ea91f699a168dafe228d)
(k 8 12 0x1f48d85c147daa442d263e53abf0fb4090b828a788ad453a5a7da0a12996a0aa74688d13546cb494bed3ac30bf4695217f0712e9392f27d524bcbf46ca44cce228e4ef94e838c9c1f32d97a0a8d539352a602254f91127c8449767a49e0a9f1f21394ebe65a49e0b2f0f94eafe16ab1565092a548a32ccbf46849aacb385838aac3eaa44f4d6b5808859b47b15293a5c5990b3dad43dabe29f29518b32bf3949c979e90b0f68da173706bada172d97a354ec9))
(br 90
(k 7 9 0x10142c692849e83acdc96b06171115b46a02858d209f939134f51a85a9e22ab0978089742d3a5383d91a85a7aa78889d0f6a742e06c92225088f8191949d111fe5f91f038d88ec452d7d85b12d93a16495523fd1b115589712e4ae8e28e4bc9686496171112e29dfe50d1929b0b47c0cf6b1)
(br 130
(k 8 13 0x3fd568d27a4f64e4444a4de64c0d5a1266125d2740c26f033d9f224d2e59cf51aa707b2a87136903207190fa51e5b2756849a22612226d1f727142818672b5fe24e6d07b36c95264ae233d095c95462232b40cf62067bbd8a324e819e46120624ce2519b69e1e492cb4bf11e93918126713692f2b3ec1267136856a84beab20625725499ece74746ac43e4b35087351c308da23ce6935889f608b14c424d3ec14a8938478ff271ccdaa12de588c92ac9f2c64f2d0fe26ec347c0d5b0b)
(k 8 13 0xb12fc999635faaa4a8d0758e96264aa5190ea7c89eaacfb2fd1a2a5933502c556a905fca55627ea3c95628d919f62a5928cd9492a32495523e4c99acb411b232371924abf5891916249986a964c0c6192d55828e4b03186558f72d6488d1294f622ab1232ae2249606c9539193ec60a7c59aac5092d5592d2067b25a81be4b364c961611a4ba17110979ba8425e5a859944b52346a334510b5590725d231851a950c981c3428646246575932b11a51e4eab26f0b8887fc64af9fec948e0612e6d0f28d2562349755ccc9387b4b88d49d574708f8188f27ce70b96c9562ad)))))
(br 129
(br 130
(k 8 13 0x17e9108d7fb041fea55a8a560859ad48db067a304529871b237299380df4f618d6304f6a51321bd8664ab44dd4728291d3e5a8da8a9ca39234447cd1cf20ada39fc3fa16a2234ad1927ca164e21a9383fcf2ad8cd1e4225c23e327b5aac43052612149ac4ad21a4890d90a94938a52366e2944690d52cb6beb315f32566b53f8ad21aa50c35690d5287958cb452ad51e14a5a9fc868218a6a548886a9582935fc2c9185fc2c7b528a7a8e9195a7b13191891a3cf6b13c87b5a8a30ff539469908ca3a7cd3d4a23a4651aa57f848cec38cac42d43375fa4d82c5)
(br 122
(k 8 12 0x4368eb114a24d4709529a7ca14964354a7f58d7c5488f858c1216c314e8598b2d5292118a3e616274853fcb562a109d29e4207f9ca745490b405293fcb5662be7fa5c29494d3507479fe7b58ad408d4eca52623aa98091d46c3e53a60a4d8a0ff2d1394e982938587fa5c2353af907ccb4f22a285ca4f94ea4c46a164b552b358afc1ad295393117f2943494ad42347d5496a45d1b4297f2d5888dcb60212a2bf2d589fc49afe16c9)
(br 134
(k 8 13 0x266851fe1079d9fcff42ac4518ff58b1415a54965476329d4c8afcb44668e232464967faf859677197fa75622c461847cb562a907b30d3a1ad4e274a9071af9fc2a6a2ff58c654a972163c8b92b496a32a731413a53497539ae32a59e823e329d31546083428a7628a752c642754a8395f04ba8aa6464c52341ca596a3c20d3a54656092a4ea29d91bfd628d0af9be1610e53c6423ebf0b3d897294ff06b46e8e8394741d0b3144ed7cf68f58ad44e56209758ad494841cee669d8c840696274b52964226e2572dafa95627f09d58bfd5207959d7e16c918224c24a8d649ac549373fc3fe766b1272b46ca53a2a60226e932945296b19052c6435ccd294e96a24cb3096598d642a96a28d2021d4852d506a95882b94aa3046a74c15287958a4d8a2945454a87048cb54a1bc3f8dea50a6324cb314e8a560a4e16bf)
(k 7 11 0x11b232a22347fa5c643588cced1794afc5fb044f4619929d29c324a59283c87985c951eb196ab428d3a608a324cc15fb142a52753e5a27449b04a95f821e5b0b1831d2168d93a3063a1c4592265a7b13a968bf8d84e90748e3a42c52c965a8f3dac41fcf614a43accafa9e7b96b256a0f947ac4b51465894a26660c752d49afd8b01))))
(br 144
(br 122
(k 8 10 0x14e80b0488ad494a22a90952854e4e8fb54b0c2d49d38821a713aca51154aac2fcb546e0225cb5538a740444901ac8b52ac7dc1e529d3888916a82a9c2fcd30117e2fd3a1c480d0c45c9d6b293f8ab0ab9693717e559c53b2908dcb51d5f96a4752d55c0552a510a1c4853e825a5c4bca53a295010bf3d9567dc1c8ec46863ec3e9e49f956b52529d938a521a4f9feab28e52a22215febf11146d2e8389755ad40caa352a2227486ccc857fbed52b1)
(br 130
(k 8 12 0x11d86b053549d4a930fa568a124c8da1446d0ab58c824b3b4acab56d1e4eb124e12760a4c236693f9832d5296a18c7f069528fe22d2617d627d4341931b3fcb50b0112d988a1156794b60e0e6a124e5ca4d820fb41c9fa5cb42fe7649c34458a79694211d37c9d26c15282854a7f0c239a4e79142529274fb055a2943991630429d16a514ab39d9a459a856a16a56947589ec2e9864c926c106faf8c91be5e5facc465494f8459f464cb56a2e4990af9a4b914e993797f4786a944f9322cd9227c3a8feb30ea8b528c95892752d5749c1d0b0b)
(k 8 15 0x2fcfb17e246c14ba4c3052e2acfb545532d08925ca921492ac485a5e42d3542b265ab5024d7e7da75622b27fac56a2641eeb69da572912996afc16285448d2b552823a599567724d321f68524d2d5887724d929d19225a88a5cab58ad44b55630d924b44b55664a4e5211b38cb496becbf2d424e664cebec958864a4c64a532d80a9552214b2a4ca53244ed0a6494aa713a4cd474b47fa4683a563fdf765038d94b94eced0a1c43f89738a748d8b95fa154a03dd1e9a52ced6ab18c8bf163470755fa4c22cab3b85964a5cc1d26c92222c5115589d22c54a0e8f64ab4328a90a996cbd564cc9d90a96cbc195199d92596a23475f92d24c22cab3b9269d0ee3f91e23d26a964a94588c14b44b547aca154a6485595f2fd4b4788ad6170d)))
(br 122
(br 133
(k 7 11 0xb12d4292a55a983051521ecc352966c92ac5a95615695156b19b84296aa53060a9f26e29ab12724e6b24e4a92934b94a956a4e454a733705d588389526f52cb5560b33c90b490b3a4ad4c18282ac8b378b52a51ea54c425a91234f623480a14deb364cbc2d4a90c59bce54a0a596a0b2f0f242a7254cdd3e2449d1224ece41dd4aa9558529929127429254a94b13265a326734708da481dd4a9180cbd66bf)
(k 8 11 0xa554c753517e9687f235272a5f7292521532f64a227f85ab24969275aca60aa713a296429ec975a88510a4bad4aca529d3f9314a5054464e4a464a8f0d2528ebfc9b88da3a531154ac48294a20ab564882ad44146b5aa945aac4ab13f4bcb15ab264e0eaab17e5aa5ab114d4757e5a92f2d4ab2a2bf96a94a692f96b2553010a911160a8df611141b047b5f8c1828fb1830509f9c9524e49cb04f6bf528850f6b52a5622349892925e5fce54a9d2d444aa556c5))
(br 130
(k 8 14 0x13b8ca1442c04295294890a42c858fea5808c92165450ba59019392e6912742d5a5451a790a5266a280a154e42d27097d26468d2a212ba3a032742ed22952342e922032742d92855887913e2c4ab3cc8ca5a4ea562cb446452ac501316222c54242c59ad2a88c2a74b45891659a86962ac53c8c27d4e29d56a50a14bd4eb39384a4c996cbcff0444f7195f92796ac488c052e0b38ca94a499229c3dd254a2fd670b07b4b83f9eca4c2d4a07b52a9c7f4fc04369194b84f94f1942cf6b142ad49aa4e14242a7c992963214319142899f696c9e522fd1985820d0a9f2642667a266a242d1649e2229c4c9fe5aa580846a8c53cfe8b1064584f49d46992ba14a69968a7888888ba8350a7d8ac1)
(br 134
(br 136
(k 7 11 0x5a8b542d3e333d0bf23c9f17e972956a2941fc8f52d1d52b109cd9d4b0116a5883da14a92d42b2a90f68552d1d7f0b132234bf5296a28c5fa6453a022fe6685a7d0a14abf1621a53e8309f41aad52c5)
(k 8 13 0x4d44c94a64c644665e13252993199ea9c51e3216a5fa96a2b114b010b15ac2c23323469560c141c64fb2ac51d4655afd3209f23d53235894ac509ca34a95f8992963264828d3d4c92f52c64c916a695388510a3dad414b514e50a14a855ac644654a14b19a3aa5624e4a90855389912354ac5071908f27d62b51322a5625283ba954654458d1cf6bf6292f14a58ad4c913e5283dcdd66bf85cec5494e80a1648d8a17e97a744497f0b272c59a842e4a2468d216bf42a7442d3b351565f8a32fe4628cbf9ab153244c628c59ca032f216bf232548b507f9bafe162acbf62d654a2b74718a315532329452af68caa24c454c8ca5628b52fe17595885a94b0114e58c65351522965e5fc2d932d))
(k 7 10 0x4b52e4697e50b048885597f5196aa4ad058c9c5594aa988891ac4a7a5ec912e9395222d1142a965ab514e518304963da8d7e1332d28460953114f88510ab52a45a90a7b25a54a8d621392a546bf2854a4444be4652cb556c5)))))))
(br 129
(br 90
(br 130
(br 103
(k 8 13 0x4a50992cfd2727e939ac49494cf64f0b1294aeae0ff95c2425260bfcb995860bfcb98fd0c30656525598dc652e7b14a43435ae54e0f69149c8d2d892a52812949487b7fa84feb32524a67e4949fb148cd2cd64352547cf642493a7e49cf28c88d516128f07f3167f2928e53d475065a23489608b73167f0d9594747c95a4b2708f5888f97cac99288a54f624b0946b143e8b14792546c6636a325250e4a4f5251454a4b9b2c664e2528d1bc8c91a978f83161294c969649c11aa32db141f4a2a36525cc9752e7b198d8ff434b908123e925c93d524b9af96c7f85d2951e5c894c944091f492e4b74b12a6f094c645ca369297958a5252a129e168b)
(br 88
(k 8 13 0xa70fe5397e891190b63fca496c2d7e46c3fe525b5ba945fa5ca39094b69e0f25163284d1d4f4787f232978f9437f9ec4963e1fe524a5194951e28a47d243148fa4aa19b6d3299f824d2486b242fc86cfd1f24a2329968918b6ff0b68f1fc4a51e2dc978fcb425c7e2b8a527e8f9cd6ebf8d85bc7c7f07f9fbfc51e468f3c8325113d9fc5bafc9b8f656d479192e8f2524967aff84a6c94a4e15d6e6290d0a5b78fb1b0e63261a94cb44bc2488862c6e9225a3ecad25849110da84c96533f3f862d252924b0913d4de4e1c6be62a2496a5ca492794a32a5479234fca0992a492794cb48c8b64bc6e3ea3)
(k 8 14 0x14952acc0bea593a8c458576494a9b03797e734d84ad051d45adc4250246509478c14245998319a7909237197f829a59a34b49ee3660c654a22c45a3c8ca3684bfd6e102a507b22d4a8f0a53063226ca5a2d6e424c1a1bfe520c12de8230653270973053625cf64dc9745d0c25d162cc37a94978d84d916b760c663ea71661748123d4e29c1fd3653acd9210d4dd345fb056e17eb914e9b9373a82fe376914ec19ec645993d8f91e25b375fca42367f2dc45a9cbf4097246c8b4b51f4952c2c476528c88d8485b03ca127346a8c468a29b918b4a129b11aa344846e7b09106204ff53c64858758e88b1cc5b28d1b29608a7112212969fcf69b08dc7c46e925a6533f4242f9093fa3f2d3da8d92c5)))
(br 122
(br 88
(k 8 14 0xb708d9fd6e890329fe5a485490a92d8ff295f885cb4a5c6c949214a5494f636525291965a5b5ba946294e5b82867eb72d8d64a52d49e16cf0c24090a46e4e3887154a5c3fcc9a18cf2969b9fc3fb154e7b06b266714787d1c4479e49e09eb716e8d23ce611f3711f2303cd366e4fcff47e464f1fcf626e91a5a7116e2de3e3f91f4d4483fc6c2487f0fa358e25b47cb496a754a0c9426be57e3e4a5217f9ec2fc924793a46c9d7f9c52e9b1254ed365ba4e1ac408a71ae46892be97093abf2d35a951e1026491b5ba244dd8a05d496b33daf9ec40992971298d93a4052996a94fe11b5ba2416d6ea518a7b24eafa5e3e4a50d23a869e49d05bd1647092124ed2b5b94d4a58a93cb59ea3)
(br 100
(k 7 9 0x1ed8a33e16a70ff4a51f53a0267a1c809120ae895b84ba6c859ed4e67a549495f8f88d2972d80896a2486a524a51f969ec8491b969398681acbf3f94a358a28b094b42358a93ca44a4895b88d62c359ea3)
(k 8 15 0x44a8c44817e5aa4a8d8a3054e22c47d4e80a8d031d0106389b48d97e52a3628a35389b11b8fa8d128d2b24b496ade52485fe1548b2750b2823da173924e85c250203dd2c8b7fce41e51e27b0d3fed20f296a25011465fa7673410972174b4392a5f835c8c9dc9c52cb652d16b751ca51acf21a21acf17f0b9c92110b8dd242fe165390d3fd9e3fc51b3cbf24e5f4ece63a16ea71369d23acf090a753d3da3b0110e46d2d2757f0bac88d1ed0b22c5187f5fc6c1369d10ba5a2d0e33d4642d7f3911d8d8a19ed3b210a3a9a3a468f622c4ea6cba38a7248467afe862a6a39391f1ac4191b3f8d6bf85cb652a50a73c90d4493d808b733c7908b4d88f9fe9b2dd82899090b48c2759e7f880a6cd72114e678aca467fa6c45add129510b4e94e7913646e02234b7678a585afe722344de7aa708d92a7b0133c496965fc2e12bd)))
(br 134
(br 88
(br 77
(k 7 12 0x9b9fc1ee729d222496b32d11ba0862d65090ff1b9b9114ecb79688dcdc279253f95f47cb72d528ff12184838a3d1f96d7d2f5b1928f94747e32426be0b79cc6c51d111a48cabe62d64f67928f099bd34928368f6c59b8712363ca72892be7ba082f43c9ee22a0ab35f071acdb65b3f1fe5f8730d65b4792d4fd192129fb149685bd15593ca1347278406be8f2fcff47d2f23)
(k 8 13 0x119529196788da950a29a42a9616bf0cf968cf8488f8d8cf85a9c3691233d4e4b51b17e5665a4e67e5b52adc14a9b9fc97539ec5b94f18b37088a965a84d7c9b9373d93a8d8b784d3441947afc1cbe93b496be3258a1418da0d6f3f3f892d052b4248886b27e579194aa914a83c649ba0e1e4acc2646c54795f464c52de3e1931b15951edb2d11e1ad4f2327e8d91b9196d224a72da8396adc848c910b5996b14276832429cd6cf24e86291a3da0d259687b4ae135f16e2732d1e4a3a5a34a9c719dc659ea3))
(br 100
(k 7 10 0x10b2dc62a16a71195396e33c67c649b2327b2deb2872164dd5f3fc2bc7d362169d09753a6d5a29c67a2c13d129b5bc8411a529fd3a9494f4fe020892f94b5654d3f9ec1ec893f880a533f2fa358a12e4048927683598f8c50ae4ecc53d93b4b4d35328a276da34ab34127294a1254929496024b50946529baa359ea3)
(br 94
(k 6 9 0x29cb71fe8fa6c20e8f0b10b598164429a67b1953837c7c53891d7e033d4d9ac8588b26667867a2c8e9ee7b190cf34a3b0b539e433d0b4193a4b852c2c4448f0e6b744c0536bf)
(k 8 12 0x23512a908730516a70da17ec56088d21c4693c1ce02bf44a6c628894088d93626e3e8929c948691c63ac546a8c53845c652e2325bd054611988a462256ea325e3a5053f15b3d2472112ebf1215488b5392f113a820d235392f3d12ebf1298ca8d0229c972324f652a09414082dca5415ba8c252812dd46bf46b3c5f96e46546565194a53629c22e4220d7e46445ca546cf3489ec64186320d6bf80c444389d3057e4645f99f6d51ca51a24251ca4aca035f2b24b65253c64f62024ce43232034b05fce53a4cd294f583198e88890a7f26c8f29c29cfe4788f278a7273598fc845666e5669e5663e67a1c2b32d4d8c10c12769a276b33741afe16a5))))
(br 128
(br 142
(k 8 12 0x26ca3136bf25c2ea223d9464dcfc358f651c1c1ac7b26c4d96d1e15cbf8dc8c43962518a31c69657d7e909192e5821c5112742a5466596a941fd2a5390b46c8d96d4a27f1b5189dc1c438b73f4591b48c38cfca530536b714a3d9664585299435a3c5ba4f1b5186506b12c7b9fa3cb94b839a34950e68f25c91a96486763d9278da8c7e08724e8f5882b8bf1b2dd1aa323623d1b5891a97276a5a364fc8b29f1b4784bb0572a52db3c90a5a17e9d4b4c18c85bcf4275835908da5d8612bd)
(br 150
(k 8 15 0x7b08f3791b918cf2fd6e02da8e4623cdf392124897451b04679825fade52224bf88a34538893d8bf3289b17ea5a34a194b28e327b23e5fc2e52a52169c90b849118c9094a947233379084b93a88c650b13ab3109b8a8288a6d7ebd2ca5285da08c5464f62ca5714a37a3e67c2c25c9b3989b4e9ee4229ea7119469193da8c24a8d29c9739b3e96c900c71b52d3ccf5392312f1109db6888aa4caa55f88d14a67a9cf625cc948ca2c443f97e44523222a547cec4ba4652c953611e5d18a41d4fb6df41ee2232683250529949d3f923224970d6a54785b3252167ced4633ca50cf8da8c09e1f9cd1252a6d6eb1)
(k 8 14 0x8888da5c9fa8c4fe469b588cf12e4d92a25c8ca8c9b368a32469b2eac446e3242cda42d0217f0b5ca967a1747b0fea3159426469b07b4d8872c44d98a7b51b24648a309e3d9929b5881fc4f4d9665fd6616a54e89b212a317d07246a5a3e48e7e246b910e5fa4682cf0a32fc4ea6e28a839fcf652a509d2d211e599c9536d2a8b727f11a293f46c9d5281ee6f2984ac45292e5159e0bf3f28a9fa12cfb385cd745999f4542696c94688d93a9129490a6e5653a17f598dc6446c9d90b242349b91c257b25)))
(br 146
(k 8 14 0xd285a3ac517e839fe296c59fca44d92753cff03dd366ea79ff3d538bf26e5face16bd08d1ed3a3fca1a76520f69b0f6a36289493a7f85b242350b4e92a5b94e4ac6b27b1b4a5464448d91eb7324ff4d8bf1334a51ea311e7f84f23cff9993f94a6e4608f35a52a38387f27e56d0b1fe6e91a6c7fa9cf64fc93a7eafa3cbf0b657cd64dccd290f64dbfd2eb112e13a4baf44b93ac99094b2dc9592b8ec650b43846acd7e2751b1a481103112ca1ed3ac9246a594b9fca54625c1fd4242d3a4ba0c48eb6a5a56a9862d2e524a454cfd278da8d62cf)
(k 8 12 0xc11831133c0f7379f99eb10d28590b1ec6967894add1a23285a7aa7093cf54ecf11a33cf685a757a21694a9ca588d0fe7b51b1494b3c5388d1ed4614f2b67a75922fc95b3c4797e678a383924444aa28ca6a227f33e8e26ca6c652ea1091a0e7395add632d21648c51b058a29d0b5e89752c7fa6723588ff18a23cc5ac88b7f83894e8b5bd2c8896f2d48d9e2c4c5028a8d51d6e4616f450ad47d2656cf8390b0ff538c162adc5f96e7f92e91a0eb11594782e8e3594e9727fb3e331d))))))
(br 96
(br 130
(br 103
(k 8 12 0x954b9171b1264587b18a46a4eb64abfc22c7120e3220d23126459070d948236629e96d215ca949f8949725b4989510d49a86710a09c48d49ae52ead0891ec9333842d7a89254e6458ad4b493c752e4193d1165720c4a65ac52b5221299592b4a6334b48c858953d9bc94a1a8336a9c9393f49d190c5adc7c46a322358b2b9484a46944b144ae624c49fdb6524ae328d868952128ca340b759444f64251946b1636a3)
(br 98
(k 7 11 0x7b8f9fea726e22249cdcbe13141bd5375fa8c20cce4dc22eae4dd2936c34de11a677f8ff25285a454e26e2da0442cda48a0c935f886a0c2f9948da1abf51a94859264d86f4588fa2c39906a112a26e4ac7c848f2ff46a6cb629c949fe53a4c8b21a9f86f8f88ca53375f89ba35fe9b36824c835fc2c3fe5226c838c89b84a352221a5725249899224f918346cae49a366ebf0719491b9bc7d46b7)
(k 8 16 0x5c9468d06f28536bd146234bd0ce954d916b7051a356e378b726e51a34a55f8b7294ad05d2556e2a30d48937254a536a35fe26c5052114a5ed450d14b294d92946816e528d5bd6c2fd1d5b929485fe952423988dadcdc3896e46ae63e9313646e4e2f48697248a96320de6d7f89b92e46cdf2714a2649b9379e9b57b1909ba526d3792e9b08b2f4f226cdeb78fa9c294b314a295865991b2b50d18652881434ce264e66d53d3cde26e264deb30bd50a6c4586f2af3744adc8683791a919b97293116564919b81ccba8695a910a5338ad399b4dea78f89b20c4dd36b7091a7a9452a4d7f0b)))
(br 122
(k 7 10 0x2370113746e033f0a54d91d54c7c54bfccf0a333df25e8859bd1f8d9217f890a941be162169d8fbe44a91f90af66ea118a6783166eb77c8b72029b133236a38eb1427c2d3228c98a4246e5a869a498a1a5665b0b18a31636868937f8c54e455d06a94ec749b8246172d4ebe54abf)
(br 134
(k 8 11 0x2f44854ea516e51b1428d8a42d4acf1665b94a6289d33cc5172172cf8ca967a041c659ea509b20d6e8cb15468d11a5e83c8a726e42bd4293d19ea31fe67c844d9532d1218f93d4859f1952a5c4c84044c89899c4f46cdd36b7069449264c51d4c888c048302ba6d3b5bcdd1aa36289d314cf11a46499a353a1ad33629192359e4649489162cde168311925b294e88116d4c4ce85a0d8a9b18a0db198e897468874ac9185a4d4abf)
(k 8 13 0x52cf48f99f2109d8489780a5424c976784e9ff195e97e19e80c8cbf4a88c97eb9026eeb3d28e322328fa8d7e9d0a34692e4cc46d5c9328c9d9f29b5f88325c90c8c35a42999262dd1951afd730152c749685b8a529cb79189badca78cbe67a202cf19e7ca8413a9bbe63e0b68346c9d67c65462528d09b9b53650883528934e96d4dc8ca7546f9032ca51b52a12264a526c931373491aa388cb433d3a0b69d499364066623e9da56a5a335d4b40e68d80c6c4c8f9529269d51c757ec5))))
(br 122
(br 100
(k 7 10 0x2367f885a3f31496fa2c48fa8c8da16bf94a3428cbf9488fb0c28e528d539252872906b0ff1b46afe02252a32fd8a237310e691ca494a362357f0958d34aca465f91f0b3295461674f589fcbf8d814f1b42cda7f162bf39cb491a3e968b11465fb150b988a694ac59c8bf1624ed7f6d1375fc2e530d)
(k 8 13 0x51adc2dc7f1bcff94a3a52b0cb1051add1a4c89d528a5126528fcb713aa39264354a5b9fc8f58cb44063a5298a04a5265b4a9468d5b82dadcb325c4a51a90bfd632323a4347fa7425e9690c758616620cb385add1a26f0d18b2d216599869d07f4e89d9089d3165b1d4c88d4752d07f6184e69a7f8d9393599411e65a88869379c9fe36159329fe5b0b23a8691d9c89b0ca832448ba3a85a3e5ac50fe203210967f4ccb325a9b8e87f8589711a90a72969fd869d52832acc23566b712532a42a5133908b39490d98bfc435fe495214354b3726611a6b13a9ba29294ce432312e2dd660d7211fc359864dccd4a246972465bacc19d064792e2dcfea532cb562bf))
(br 134
(br 95
(k 8 13 0x419942e483aa8b710699a891f33d01a29d4679014c90120d6288a144b966546524ac58986649ac64a6e661929b8f89ba9eb38592b2cca367c94a8a5a2a2969ac4acd72124a9b9fd3a1064dd452d13661a76662c51b137252e63e28cb2cb51b25b2b2e59e474919294767e6b27e16c9baaa7f4eaa21ae5b3b29a5163b1b2528889d64a6e0224a23359a8d3c41969244ce123512b32d3fcde16a50c926444a9546112b132430c6f3fa9536264c92fa85a9506c5)
(k 8 12 0xb12b423cff58b148598a2364ed5c6523cff58a94598b72ccc3438c32cc91b3d46085494feb333c67c8c19ca3a88832374516641d463296a95628d1324689928d863fccf19e7fa467519e7fa47255892128c67b0c33e3233e5ab152a5c47d4e809626783fd4e679564a28cb132841cfe25e3e1a4c32c5fe67c84ea09792ac443a0e4bb0ccf4e867a160de8b25c4e9fd87211263f99ea32365353a0ce8d9b44d9069d9c91b28ca58ff4da3667a295933c1c4ff2b96ac54a26cc314a49ac43694a1b4a2a5aa53f88b67a8d8ac9))
(k 8 12 0x216b7142c3061c454246b3cb10b142d293fa3e2c5fe1feb307394a36a367b24bf40416259946cf91a325fa022a291a5a8d18648d72972a2a29455c8176ab574e89da675113bafd14ca2743f90753d06519965abf52c744748eb0d422c4a314e678cfa59620da529fccf51cb592274649325894b2d1062953651c757e23aa533cb125ac90a53693a19e992c4c913a46c6b594b142d1ea59684e91ea58eafe02c5)))))
(br 96
(br 141
(br 130
(br 98
(k 8 11 0xb5284c29f14e4748d1856e2351117469232a54fa0c4f9324654a2945a9429f93a6c5294e0d252d6a50a9d9e0a58e91a7f11b1f25acf5b94b12252cb63d1018f9097a85d50d744c8a5ab2a534cb42049aab26993ad53e8b0fe9689b0d2a7678aea8488cb48fa5a889114b48fa5a6994a324f4f527b1184ad53e1024b51a9b1224251a9f23e969ea991322e95d4b50946a856e7312d4c96e67894cb53e1948d3d45b92a47d19528f54c91b5d278892dc44a7c84a348ca94c2106a50571965a8ea642f92d6796e1a5112ba340d3114692d132f525b1141a7e4e4b5112342ea229f1ea50a64284f54c92d47d1146adce6a3)
(br 103
(k 7 11 0x12246a7c4690142a6c508ad2a28d8f909203195ea5c5a8b59ea1a2a280c7ca14689bcf453d45015ea2c4f93627c5e91a9b3984051a9b2845aa9c7da6e95458a12ba4b64eb5142ad26a5ba5a2326150a3546571122548d9492949c93a5d4222d270e3512dc44c257b1d153538bf2322157ea50a59ba845696e734d894a349b92aa51199ba84a74588d136469a44696e236324de4f1f4444ae528ca85466d)
(br 128
(k 8 14 0x85974938ea24f3d2e84f4e65d489594650ab50b92ea5a8e85d85a545ca16c31592453e0ba9f4282e4bb3d1072d14f3fd3f30a4f1d4aadc5996e11daea5a48deaa325aaec2c9fa420f29fc9d460bb5d214feb74aa645184bacc34a8d32032c668ab69731106b15c9d9fe32a8bfd3e49c8509f264828e9726b1849f9124f93273055474d6a3112475464a8771cc854c9fd6e8d05b8b73594e8b11a869fc761b52d09f85946464ff4b25b2725a973288e88d10ab73594e8b16ea35ca944d89114e4b9a424e57476a226cb790d651216f210b7909ac5b94e7325c4fd5d8ea4247521ac9fd322cc9ea5e39a6c9f14a4f5229710a4ca9c90a7a9b9fe32bd)
(k 8 14 0x30c9697e46adc2565aac92ebd1865b9b41bc4acb64e2f4599465ca352e990c3938b74744c9ecc39b9191028c919869fe9e2444de324669693ad43d52202ea6cb741d5d6a73085379199ba4e475021bc3aa0ce67f4f92726c5ec245097b19978b516a3695b1114a27cb75aa8497cb65228c4f8ae8b05b9cd3e2f4b70909e6b25ca329f45cdc599861ed3230cbd264b7399bc3d9865e83faf532978fa9c9e8bd8c8a78687a9be9e10b1921a7ad3c214ea488755acdd3e1bd372e436a9e3e2dc7aa3ea713d429355e85acf5ea96a3e2648326f1f3d4ea9f3985fa34a7a6e8526ebd08917e994284dea3195ec345e89f2fe7af513615b594f859adcc31378ca52a5368952848d14e4a9bcbf4cc7cff0b))))
(br 122
(k 8 13 0xff27c7fa9c8e88ea754a25e9b5e93f0113252cb49b8bd4e84d66f091462de7a91c454e1e44ca8d8a294264bd5396e3f8c34585e9e4954fcde16a12163484ac2cc5888a30a362a1680c756e29c7f216809aca352884a748885ba4f3d84a9c4dd364749f1172f938955bc043f839a553e1fe970b5ead44f81fd4aa303fc7546b716a2965e47432c45469f62bec4753a05d42903116280d29b28d8b1118b1d5b89b106a909d4d96e4b51d54c04a98a98bc2c445062ba692a4fec552825b1d5496f012d254d1796c2c9aa222dc9b8e8f64d454c751151b1532bf)
(br 134
(br 98
(k 7 10 0x52cbca725e4651a227117d86b1a48127289c456a9f14e27c7f4188329c79a589f3ee26b701a6832d47d1a20d233ed323ed4a0a95289f4cbecb52de09f7da24999ca3622a313220c7b5296e23a23622b725a8f8a988a7ce614d34a344de32548d2a5141349413ba640d29f4493216e7346c4546bf)
(k 8 12 0x4b89b25c9aa8d1acf13347e8a2a4b9428bf1dc358ba5fa15328e8991134ca5c5c88525e5e899468d13e2cca34cafe6a9d041a741e4fe97a9e324044653e4d96ecf7d8a2d44242cf47d2f53c6453a27354baf412d444d6a98099e1fc97b3ca303fcf45ecbd4e42c2f52d97cd53a838c85b946264a93fc040ef2f48516cf7d91923296cbd1f2664d490c663e9d1525cc044b5199792d8992d46642cf4b88ba0c4d9525b88d4b8a9194ff01042e6b199da5a519194da7480919204349fd46cf5fa9485a3a2725cc7c851a66a404418d69097f0b88888c0444a6c80a8c88a9d6e10a810bf4b91f1a5468d13e4b91906944add47116791f44429ccf45946b911f2166a29ca32fe23195288ca961bc9f33d4b9c848a7ce64e5134f54b3f89cd445399f354652e6b19e1cc8e8d28b539e57ab5))
(k 8 14 0xfb0a14454e8596e28d9eb50b74684f96e0e6b728d7e2dc67a8c39afd428d9a85fa4628d9e28d6e1fe9f2ddf6a18e8fb2fc75234284bf3ee7a17ea18e8951379fa8c518e6bf46adc2fd1a2fc99bee3a12a4291a730b52845fa34e73708d2789216a752de5fa34e6fb9ea7e22c5053b3d6a2321fc4fa5f190d206b25696734fa5eb59ea9c14f2f8cc2c12f1953850c866e25e26cf9aaf42d85b528a5888951f64ba94b55e84f8a32fd325b85187f5fd4d4b2917f116284ea5c7d92e9505c93afb12e3fafeaa13aa92e51a2fe5aa50694454625a46a7c45adc2de5a1328d88a8df62a44b49e54a8c5b89badd1a735fb142de925289f2b2b749c892e62212f4d92e2dd2a8912b095ead63b01))))
(br 81
(k 8 13 0x1115bad4275f2f515a46c14222b75a9ea16a8d1f2f54eccc17f358696a16e9395a2dc7dc9d1a9382ca416eb546c0412b3ee7f295084ace6b53ee227c83ee4f2982825673af9fd2f10d349260e7295084de567388cfd1a14b2a652869a494a1a4a93af913f12651eae99cace612b39a4ca1a5a357e2d427ab52e95b1117ef9126329575754bad896d2c24df72794c141cd6e2526b56c2dce7332d86b49c9185f16e96959f6734989ba4e6504acde567d9ce228d4fb14444a19a82533596a34a156888afc4e86949ca994a848ea3213b1d919352571d4a5420e46913b1d27293913a5ca65a8d6292920449e526928449e5249e6f115a888a044b52250b144b52e24f2950ab49392924ea38659a96f37968899cd268d8281f66f1124ef924e62c15eacf)
(br 75
(k 8 13 0x1358696a1721d55a9382ca44e96a4b442a4e1a7accc2d51b01082a554e284f54eb0c1fe9613645cdc1acfe5aa764e24e8ca6a9f11997a9c409fe2049aa7d3a95998b516a4fa5429e6a65035d7d6a0932344e6b0d11d5a9237a92311a1d4ff4b26e6a9d0b58e85ad2e6aff80af43d5054d86b16abf17a44d1b05af88e8b94365e4b6275b9a8b51233fd6b1d0b995a27053d4a925625aad828852856a7a861c4d7b350a1828ff4dc1966b131fe6b11a594ca40c157b19a5895cd45ec645aafe6609d4de6abd0b935ad44ebd4136ad2d65240846a4d115cc164ecf)
(br 69
(k 8 13 0x2dd8a8d22627c40a9c1d43ac9d2fb2a6a9d41af47a889ca4469332ecdc26a9ea3b372eb3d8a24ef514e955ea84475525687ca3a88b14f54f8c55b8b72029f33d7afb2024a511629294741eb0b3166e7dc46663d450cd51d23a96c464e0d2c51026f1fcff0c54048135a7c7fa9d6e2223d5029f1379391da5a9d9e27c9b2dccf12a2969f35ccc2066e4dc9b29c6f33c9f4ec9d7ab5089a7d1a4d96e16b29252b7629372e49b2859e09f5acdcb90912d4654fb145393e16e2f493102ad4fd5c2053eb59b9730b1110539756aa14f856a844dd3e8d49ca453a5227ca728453ad66e5cb3e4f05)
(k 8 13 0x26c9d5e8d64aa0c7a97a10b9baf52aa11391434b4f96e142bd4dad423a2b623212553e5bbec5096ebf085c44cf2dd6a5e84d96649c2e0a314b5093859367dc1652167052d5020b326d7ab523a61bed3a17a62a345e8c5898c326e13f3785af52aa10f51264eaf53efb17a4d8a126d6e44c5e902952227a97a6b4fad442d6e2dd36122fb16e20c5aa84f53a8b94dd270b1293f9224a4509eb3d5ab153e216b515ac325685af41bd225aa524b450a4e169f5385ea7c0bd9a902834fc2c948ad2f45ba366e9b67c14e727)))))
(br 75
(br 103
(k 8 14 0x469533f49c3d67e4f892cb4bd3d4d74b4ad1b0f5a88bd8c8889d4bd2366afb10d91a662a48d9fa4e27c8110211b379f93e5ba589f524a144636222693248e88f9688586ac48d21a1f50d234b68195a8c25b13a583248192d2e568d882a84f50d2166b23791b4ad0264af43257a4bd2b7aa36a21114b62641a3b3f3ec475f6978a14b440af6274b25a5e87128eaf2b17e50a222fd7a2f63a2049f20a63a4c6e6a11d4b42748192af6574b0daa4925103495ec6e327b2321a5524685ed2cc99388d2f42346997b24d6464a92e4a11c50e1027fa342f6371923220cb99ea6e95c9e0a8b)
(br 88
(k 8 15 0x3ed1b97a8c8d9ec3265ea39fe9b2ac978fb99894bee4e24e31ebda3a3c5089b5e92324640d35eb2f8d98c46d0723a9697b2747885136a12f482a1a56e5a5ed1c3d9565097a813265e7fd4c3d92741d4747893a6711194812750d28e83855d1e964b496da4ab99a3ebe0f655d2c465022a68e64c6e5e28e8d9ed7e2f45ea231b157337fcac1fd2f41d230feffa59192a6361c488902a32ae66204a32ae4e9f0888fb4465a714f84f52da3c9c869ea4965aa9056cfb96db442cad1e8d51896d6c23a36ca5423fe4a23c34a8471a89fc2057e8d3d88d2a499a8e711a4939255492517c1c64a5b46c440d63aa3d1abd5590d4942474792af4468d292899a1ac938bd4248492867226723324e20bd1eeb72f48c95d1e4b2d0aac752d958bd235ea17aab92c45373f)
(k 8 13 0x3d488840cbc9f7aaac2b72f2146996a227ab24bd1ea9aa3a888f5445566489b1ac4fa544dafd7b3311e49d33af896ca47a91b9ec165e20b117f93307fcf4d244d3d46c4423d1a11a93ca53d97bd5922567f28eafa2691a5e22dfe8d11e4d424a6c35c665e255ff1b11e2ad1b97c9c4adfe1ac9b2ae5f335ea9c0e292cd51a429ea0ea853d53e0ab978f61c497c951a42cb40d68f4686b978469ae7ef5648a710a10b358993c3265a29c3d9fe4a8e87b12485246a5c966a95102235121027b3fafc8e88512d4951e8d1ee8e24f2d43446c951d919392149794b93c96b24944927489a470d13f4d92546aae6a1353d91b3f1252153623d1b2f649ad7b01)))
(br 81
(br 103
(k 8 14 0x1571ec8b4ad1b2b695a364092b46d6256d2b46d920fb351374ad1b5891b44b162248c5ba051111a40b25ea2c5433927ea9a6e8693f3d9374593544413d62c45059ba1b3f10286d5e564453541636851254367e436ae45886d7c9692d476233723a16264a3e5a86cfc86d5e562c4c955ca144636a9040a0c47326a694a6e20289ca41ea8d2c59337b58c94750508f5309acf5024b53d64cde56444c98dc9c2c64a2060a8e81ed93354742065705ab8b741482a0492a0a8eac5421ecb72325496e5d1352d89fa6a5b3993a94a34438f62747346b2454c93cdd0a4dd292dac4a6a3a829922dce6949a65a48cb708d93a0494ab25b92991894c9d02b1046c9ce627b2740c144793724f53429274f50249d2324f2946b25eb4b)
(br 88
(br 159
(k 8 14 0xa108d92a9af54446296e3162250ce44d89cc8cc91758a1b4895b8d224a2d89a8d2dc3d86d4686916d12c5888629ec88a24358ff4b7a88126c2eb14b7509cc9ea02a99118da5244480d4c88ca4d654c7aa231b223293f92544494cb68f270c9388bab3aa25b86d92841c94d22dc99c7426cdb258892553488a25eaa914d49462cf52d4166e18a54d6c6282f9ad6e54cae8a24a3d6674d11a1b56e5643dc458b3d8d8b718a46d2b5bd661a85)
(k 8 11 0x1fe2f5f2568b91b2972b45cff4f27c325ea50a725490525a86d64813250b2f49c89a5e1eb174be962a63629654bd4fb9986345d1b54c54d177aca49f9392f13f1b08bd7cff4b3dd3423686a152b10d4294b49d014cdea4f97892aa52744429e4e16e66f52843e8514692796a1a854786b09c9f48562d6c969ea1ea869aeaf334fc8c3f9234f92b152ab1ea4b4f586bee664cc59df72993851e5a86a148ea849196e4b592a6bd69707))
(k 8 14 0x1054443d64f2929c4d485246f546c04919291123490b354681ea4f9fd2c284f59fc9e0a48d07054c74ba4f454c74d209e8946cfe22c5059a3505969057aa222ccfe3d53a41c1a4f5214514692782c8c49cd25495b23a7aa4b33918939ad3323a96a72429535b83c458a9f0bf27e46838fe235124148e9a41a41ace6514f827eae959cd7e8d10a52d2b28452cd6f594a3a2ad1b23b2b156348a24f4da4ad128d8882b95727111469ce0b3f21a5592794a3a1ccab88c1d8a53adc0bf3f4bc46a3e5a4bc5f11a8f7a83d8d32d4443da0e59bd4fe2cc57e7b11080cbe462a52759bd54e4e5274e83d45f46a3c4f52d4288d215eb2f1ea428d2468f511a852f839a346925a9ec440e66b46bd44ae5a1a47da56579ea14da3d5390be444fe7326e8da14f73f08f235258888d7a92b2ac5582da351f4b96c1d8ac9)))
(br 69
(br 103
(k 8 12 0x157324549025b1193c8752f4c921642831020a70b23a215932b43a43371522053efb1375ad2b222fb4f95f4dc86bed533f12fb985ecbc8e9e66e10a5e8c588a7c2863aa97d8a113e53a160b1b09d5e82757b2f96a6e26e9f26ea78284ddea2a6830f3375ea9d932720a8e84fc151da48c919285252699688720505508a72342054f0513714d2eca64ec97a813d8dcd4ba9f2361a48113e5d938649026746d37858ff4684f19c6b26e695ba9d7b4b)
(k 8 16 0x2f672429522a6ae17b3952c5ba167aa720a5ea4a1fdeb0b404c54cd271113490221727828889d4811fe695b8b714b99a9d010fe47c2d7a8922282853bd5922157a25a1ea42a9e0b2f25e80a1642af43f8bd53b264eb313e5b8ab62896cd51d0b78e94b9aaf6023fc5ecbcb725a7d8bda58f52f53a62a7e670713e5b89f2dc852a6660f6c90a926d92f5214429561753623a895b93ebd80834cd45d11a34c44348f6475052e87b88a7c4689f34adc558853db258b3f))
(br 141
(br 57
(k 8 13 0x163491055889ec14fb62c448299258bd4558b14d94ebd08f3fd622c43791ebd539565f88cac412b35aba9c54562809fc4466f0b3153e17b010f5444fb4dac43d42e9ea4de22b14d9563d43fc453ec59f9ec22337222479fefb4d84fd8b115f895bfc5887e34cfcf5558f511a8ea0a26d633f5b90523cab29642e0aa72dc80888a6d62bf5ea248e97a4fd563156e3fd4e2f57e3fc1ed365ba3c2de7e8bafd6227499ac4415ea88b144951d5e88d2f5eb014fc8c27e9227e2226a88a7d7acf)
(k 8 15 0x2cccf444446166288929d6e25ea7648b72ac5f9ec9b58bd41ed4e4fd564d85fc2d662cd9ebd1234fccf588564748eac6920ab1ee7e67b162227eb714f4bd4ec97a8891662fc954da747f89b97a9c4dac42aca7a6a46599fe2cd7e2b166cf5ece44bd235386d085a557a58a253617b3f5596667c9c6785899f1d88855a3459b24b17aaa41feb133d6e33c979fe5e99e7b538414bd53b3d664450518ac910d8094ebd4da1449c58a14a95b93e2dd1210abd152b109f95d62894d880af4a726c7aa229f050b1622325ea14e4f97f4d4fd7b39192538b14fa14f617a88a7d9e20aa13d485c442069210b055089f88b3c14f3d415eac9125444f652c792fe724164e42af5667f))
(k 8 12 0x2dc5ba2425ab15b97f071112053ecf1395884b50da39fe88ac5129b27e8389485d4e9029f6788f2753629664b3c67993290cf27e968107ad2d9e5ea756614e95a16b70d6958bd7da1628a0e9f17a649371f729588c92f48090594a7c94ac6464143590b82af45b8fe2f51eb144a6c91a0e3d4bd2f9112f48885bc057a5f9f8f52f4889052c5ea5e97c80895628f558c1d3eab14e0ba88c148117a889ad3e54d672dc2f6969f85b3ce727)))))))))))
(br 100
(br 126
(br 124
(br 98
(br 105
(k 7 11 0x378a33f95f171122bd032f14621465d3dee103539fc8f9b8429845594e57a041b54e458c2a197c641bc7f111285868f5292f1091c65e6f28261a128f558932ac455422850a4ea3c9790947a8d7208f459113fa949d1728107badf15478f73fa854e1032f21253a8d0557cac579462bcbd5289da088ba5e8725e8aa2e84a8d4325)
(br 87
(k 8 11 0x849052e63e868bf11647c164a22c455571f0b98acaea245d091572511e2f4a955c4c4489322d530da09c48ca3e1c4a72e4ab958852a455c9d1f7b856c9c379572b898848fb2b5fc44424da5484d9bc849ed3a45c5fa0b2510b092126d17ea90da45caa8b55895a326d13a464da831093d8de850da0f6a342a2d72a102b61b41116af9065d9791f08b4ae830d25e22e4e20c47aac54b2e6622c5c9f4a795c65ee1728b1278cc5d2509e9ec9ea2c9eaae5e0def795a4f418992b172aea2c4e972a727a1eca74ad3a50c960a81)
(br 81
(k 8 13 0xa4a7681c942a64a2ac55aa4a59cc7c97915426561868aaacb98f91710b132764de0719099a25562673d4653a2247bc65731f30d444fe564264e1869215a54c4d1908754c3677410a722d09368b9154558ab999844791f559515ca2d120c31709ca2a95c5ebe8b11ec352845cdc4251e8faac47e2e2ad8684ae50a44d1f0e32b13f8b94e45a133728b1954c44266619b4a922d56276f74791f44d254e9152929c93b1f08b8aa731313a2ae6623d860aaab4589d53c67020a92e8da673dc55a2c44d179ca4a9d12547d566188faad1655b6847d0a2ad1ec308720e3e2f8ab47984494939ef192f8f747a2d724e53d054a3d2f2fe821333dd52539268f1fc7bafe732b12b9f88f93c9612a1)
(k 7 11 0x892fd56bd47c511565851f53a0422d4e06f17d171f61a1223eab05395a9cbf9c895916a72acbfa0a8445e96049c96c2791571393838c7c495866599f4b13b2f49bb3e8226e5d50cbc464ad378a747a3e47c8f11f2b2b67f134592526e41afe064444ad1fb0899a3c53ce28b889551876d42543392264250d142ab10947b2e574111326ea74593322741283375588b2668f65c65eea9))))
(br 134
(br 138
(k 8 12 0x11f51845c7dee28c5fae57157a964acae94f2f4ce329114e5193b32d5222499973979c48ba2697a669da455e24c26c8940abd3a44cbf4cc31cd3448a734c3cabc45936a9388f712644abd232f5e86394657d642b2791171357a055b410774889b28d1f32c24d4622c7ba4d5e71468999dc4f6331f106539653a15f2b2be53cbcafa3e6588b52cb33d23e99d2429c8b97c654a292a09a452d199e933a4a955ac1)
(br 82
(k 7 11 0x18e579a70b47c8f93329e56f714e858617b91f3dcd33293329d12910afc5da6898d312f2d85899a8c448979eabe3e4f539065a5ca999c649da8e61a672d7bc445387f29c18e7d49899a2c97b1d4e979e84b9373d2fc9797e8f83b99a4c618cb99bdc7b98e4f5a631d334ba9cc252ca913d9692621c9b44c7724cc227b61349f4438bf20e9620d334b9653ac1)
(k 8 17 0xa92bd4b15f132fd270b0caa733c53c579832b2fe6a32bdc47cca5f95233c32bdd661954e610914252ea583099e49a8c69a9ccb3d0a7698a751845e225557a244454623e7ba8d661f5112455222632dee972a47b9c4ae92e574e291579d431c8b12645bdcca14e6146892c2cf7488d3448af25c9107ba44e2a93aaf44994e7b8c1183359e9120a7889cc458f72fc95c4c79204e6af1ee85b1c42485a668f9eea0924e288a5c4cc99a97254d4e22bc2bd9e71a0a22a93aab40fb2b47cc246465488559dc2fa2641a66930f732af4af07d4987b9f55e8115e464ca2bcbd4487ba674b5ca444997a3e84ccf753af4cac1a28af1a657a662acbf29caf7bcac8994e4889760c7e6a4ecbd2bccf1729115e8fa064a9d)))
(br 146
(br 78
(k 8 14 0xab19e9b29cd2528b72ac5e95669a6c83154a3212768198481a448f8bf8191f10f0340896a06b7698146c25fc2d8e24482a055e7d07d20673116638c6422bd1f2821cec30340ab48195e40c73594ee2fd7a40c4f58e34cee5d0d63b8de22cd249d4b26ea5c0d2247cbf216c727ed330d945797a4de067390ae42ad8e1a4912e62a18e4bd2e57974638ab57afe162fcaf8775ca8c5f9462060aaf8f84dabd2f165849a687296596328196584a8e66a1)
(k 8 14 0xab2e4568ad55842a2c615ca8c9e8fa56972af038aa4a317eafa08a09c4a12b55622c4bd4ad310aaf5c8a511a5297e712e452a858e17e7108b5693b2fd42c73fc54b097e5681fd1f214be662cc9b2ac3895a9715a3ca4c56ac250a427f938bf8193d414bf20a2ac7d3c97e931021423ca0c45a5cbf4785f9c4a1559d55e1f4b917aab0b990a94a16982bd4b61020c854a23d524f55e7d15eb90934854a15e7146afca083e882979084b90471204fead15e1860a2e8935fa858f0b24247ca10734bab44592ebd93856c86061949ba8447d3340e6ead518974cd3d27a454e3452e55e2e44795622d72a569857c848aa7a8d0e2bd0e28188b57ab45288b2ae7a44c45c153d85a858ea717a116bd389132fcfa4255a0e28d212ad518504fa26ca356a0427a8590ae55ecf))
(br 140
(br 123
(k 8 14 0x8b29c5fb0c31cde5148f4594f371464b93a085a8aba8b5c8aed4d562ae5a295052ba8b9bc7c30cf6204b5ae4569fc8f33c9baa44f502204b9b5abc538b920d869d458af29aa713a8fb0c4293a4787511226916851f55f4155c9c4558e0af28506185735da99411669b9722958e8ba587518430d2ca717aa5d05572f1860ea2bd0a52a3c5294e9d14b3714e1c55f4515e328186ca9d28caf428a123e6152ae5162e445cdca9282a9a3c52cbc54aaa12f535550a5453d52c7c418e220cb91c4de214a63eabd5653c559822952e244815786112e7554d4c6795e2bca9a79dc294855789b9d5528b65ccc5693a32d52204b95789d2a4b3292515515cabcfa23d1f0cb378cb2e68eaf998284a90fa9db29d45e8751f55f45156112a29bc7d57a16821834f097a2abc5169e57d04a7cbd4f2b)
(br 103
(k 6 8 0x8b11656a8c14665468fa4dca71f55ac10fa2b47d408469231541572af0b94189314ea39d941206a73d827a9c43947334d85ecdc83206a72e5169d)
(k 8 13 0xd643946578512846142d9460a94439474514a595455e8a928586559461f55e8301850a8f2becaa2ae46993b6396f8b8d30a13054ac797882a8449942a3063a854ac120a31d4aaf938b910e51d143291e5587d2453aaa8a3a29d49789d6089d57a9666a711622d036091729c52a2d4640845c8b44a8c8b9163e822c9e8544abd564148b9170be8b49a1430aa227b3344a9428d121f48929e0aaf5c93720c9092b40d46a71422e4c390a1451857a25220c329ca332d9582a515e27695916a79392b4de07054ec7c4e9561469d5c92709d24d8f2f156a297333379330c182a2699889d04c193d144866615d97a8caf498a353d3ab909d1fc939389d15d5ca4e5ec7458c70c718eb953e7622c93b1d4281a3e9d6184ba0657a6ca334cab050cbda64ed2b57ae420aaf958af93d1417aab97828e832729f2f9db1d4f15)))
(br 92
(k 8 12 0x458a19789fb0e2a45d092132f2fe16c724e4ea2e4852767905539218aabc9e8bf024d5f3d42c2642f72229092169845d46d322eaf8a90925e8294f8ab4c5f94f828ad234858aabd2605d22d4ad322628e2a82abd4e217351222150550cf427a61a8c5469a0684824eca8f1bcaf99c853a48457849942d32bd4f1528a41490aa257a167b097bcac1173d82a2a2045454e891264489313d99a24c2a513d26e5f4588b13f5467aaac5d1210e2fa2c2ae7ac37ba1482a2a9a91530d174ce7a9d5193d1ee22643550ad458fa13ca353cd4156898b9164f52b2b54e23422d174492b539b47b94685aac54488932251653c155f1f)
(br 86
(k 8 12 0x212908a32bc97212425056095f279ea9c0e66f13a9713d829fcbf6083ac24a5213052fd5f0b149486164f612f716d29d3b1508b7b89b1968b6088b29d46116519d53541440cf76091729d47374088b30d5610353cd445497539173de6f3d4ec7c29d8229c9d454a945849e164fd2767a2b4119e1d67a65c252e454cf29d46224cf23ca0a6a45d099ea755e444af2422be4e4265f0b116618af53c558e454afcd44fd5663842cf4b0cd53ac309b9d6aa25d2b142859e88895e752233d9ac25ef13)
(k 8 17 0xb32bc8b966ab1466388157a345596e5393b89899adcab8f885242a0c542054f0557a7447890abd3a28caf2cc82a2d5645d8ea501821fc6d6995f6f88a2e848a315f0593cf54e2bd2f414bf85810b4993c2c26a82a7457a167b097b861d6ca72ae2a0ab97b1c49d8eaf10908baa8c14267b2f10949afd8e4145290a4260b3d10b5557c2c559554f4c324e4f65ea763c542147d9aa2a27425d27a098623caf849d4504914ec543e8b7abe12852967a1a47d154c34245798684a149ca7e5388584caeaaf7898f722c4d8a745b04a315e81042a255e4f48951aac49c979a90a8a87d2de9182a763ea1)))))))
(br 99
(br 128
(br 151
(br 133
(k 7 10 0x9322cc110d4e97a5994929725529dc2156a0ba35a15666094b3d15649942579494d57a2d45e90a15f595ad6e82891424492d4d52511e4991635c5d4a214429ac429164b975664251760bd492847a4aa5309524241ed4a5ec952e2cc15e89499671714a4b4af59c950abf)
(br 141
(k 7 11 0x549d4b514f3594ea50f711e25cdea752a845389d8a88354abc5051214f4f424f6282a7a127522ea0c54304824b89784ad5061832725ca0a32a7c5516bd08322c5f9ee9e0a120e2a4495c5297a6b8b949a0a144254fa388525eb60a3adc5d1212e45a9422d464b91cd614b8ad5422582a6d254ef5)
(k 8 13 0x5e9666094a29d6b2714d8ca1486a26970df1512e25e4a0ee978685293b2530c7aad62a2d4a305faf4569d07b5a9861eb518b88abd64aa50933287d3b9095f917455eaa935d6c92a421267ba14b50a792a95665069a2f54f6084e92552a4c3489aa75724954f52a84a0a4a1ae9ebd16af58a8b50892da94a3035d3d25529dc0d74f17f2552a4ca787b17e970f6a592892a9ea545af61a2a4a72d4a51465f84595ca72ea843586b45af451926458a3174d6f58bd2c9289d8491521a8ad0456ceb090f64854a16aaf2862a65b989d0fab529445d4aa19e81f50ab3454498929f4d622d4ea58c89fc9d1926a5ec545ac341ad7a27827d6d5f174488545413a4494abd35c5c5e94725a6b52c95095f844d4d0910a1ad4a1e442d4513170afadc55eaab)))
(br 133
(k 7 10 0x12713d3d64a13b3d939e496a7b2116a4354a9e8b31121dc89a18b524ea59ed7e427f16a3d492a4e90d7d2e45d5f25b1314b8b83bb0c6bafc854a8f28e938afc9c5a84f529834790890d1c529832789abc2252614a42a24112854c94a7b25a90a4a93a384c9ec86a4ca09038ba266ebf)
(br 141
(k 8 13 0x4296a7aa5d15294451ea44a2a529a48a94749d4ac30a10d6a5458832244e9ed4e2a4a10a145a9434986274f6a73f85a90a89283150d23dcf661a951f4f14a4e8b342942284ca28485448b5295ea0d2a114b1107b4e9122a4d6bd3d51e2944493a1ed4a4bad4a91427aaccff3f10a2aca34493f4548545815651a250b3d29f2d3492721440c85a3c84538a7a3a8cae92da7bdcf61ee7b10ab30a31e64e89a0abc349294b45994a5ec96a625ca91124baf42a68a34a16821462e532851f61eb4792a94f6bf)
(k 8 12 0x121069a592129f4b3dc0c424c304e96f448d6690894288b5e95e7efb9093716a226833f96c4c55844aae7e14a6b2ae6e146529ac295ea3d4a5508b5294b3429215ea2c112bd9f88924a855faaea64f4bf3d4285eb250f594851957514fc274a3acc566a8910a1eb4b5aace8213a52d4a7f14a8f61c5c3ed5e22a8f186599f67f1f73f2e88b454a3a82af12615e574589315d5615647d1df73f89857a2c7b0a75a93a0fec352da4594ca296b32ae82444f73f3c87b24c2ac57bee7e5715e6087dabe2a9d1f63ecf661a954727))))
(br 123
(br 140
(k 8 13 0x30d41a593755c4c14b515750a8a853a945090ab316d4269b535588b22b4122a5256614e6d1854b51126c122a52a86972f2962250a54853cb45095f2914f2f2422bc852a4e34d52850d2c50984a925a9b890a246197a15662946108350d2c52aa5820bd2bc41a86bb2f8ac6c94a4229c8b1166150850bfc5296b2903e90b65908b5216a229d432f1425796a5950b415988d214a52e440d3c328a4a250b4113a1951a52a9c42952b5a682950e46a843d91aaf0a752a4d822e43885f65e0de61b2d45734f15e46a9a53e5ea729222cab57ad62b2b)
(k 8 14 0x48421637410c12cc599f4a58d88290a4854b6d858a7d241bedea78731566f97a9e2a30612a12168a8ff14b5d90850accc184ab4286368495d4264229c46ca45969e5396b510af5ac862ab90b588ad62d45a95e8524315a0895a4215341424eb55166609099fcd42ae8230e7e30d6685186a518617f554f6831550884cac84987215c89fcb445987212569a8b396c255b131099584995ea5948891dc8aa4c29d12bd0932bd6614e895e8b34543495e895a9c6822a49d17a8915a59912750c35682c93b44d053b150c2548349729d276a0a262ab507b9d93b13b49cdeba4b586a590853a2429cf6449668d2b430952b521689a36184a99ba96222371106944af49593245512af22a1f54a930a52d6424de520ca44a34449069d15e7d14e2bcfab5a0ced830d))
(br 133
(br 95
(k 7 10 0x11299115479414243d4c3254bab47aa5e305119b9f60c35125f2192a944854a444a14c93a15e4850a50c5ca3bed12ab11a1dc7b4c90d4947d4bd2e18250a3442943373f840e6f4145d12b3085a08613062e26ea52828a9d61a295ea4844562f515c89930509082ce4da8a8994bc4c9bbd5420c2f5121529f428ea590ae42128d598611474de7351529c45b5635293a4ba864a93)
(br 151
(k 8 14 0x14124284ab490a72848296728adb5092ea848b89784ae426f515c865214a545d42142b33061215e81305152929aaaa8aa844b9828aab6831314e5c84115a7116a4ec75276b5ada2416a7157acc56912898b5234ad38c568207d2b54b290fa5688b25ca724caf44d05830d1429085cc84a14e9210a5a895e849c4579f457926b911e378e6274baa15ee560b325d728116652a867a142411ac90a9457acc35c555b251660bab327315538a7224a48e2a50c2b314e29cc2294e26ba89294e54224ca1166569423884f53a5c3894e890e222d5d4354f15a088b24c1c52e4993d49d1553d0582f5)
(br 87
(k 7 10 0xc1142569722245c9494f62b277d8b5305152961a2b493cf4a12cc5be8e93c564b211492842862ab995871284b392c144548949848515a0a25562ccc116f90a72898b829d42a522445926c1093a0c564f13)
(k 8 13 0x2da84cac40942848b3a0c9527256282b392859c95272051109796a4ec19e9e41433995969294b392c141565994e5d5094929d5a425175c85ca2ca77d853942a51431524eb3928ad1827d16ab917253a961b211255692624ca13d56615b0d16656c96422cc59a8442493c952ead828102f54693aa724a96a22ad2945843d567419294b4e495a4a9749e7a7915a29df62b4b52943e94aa78685095a9708524cfa1e55a50a942a893284fa52ace4b21121568a12b450a42a52ce4b05af9fc21572569215a9511e49d1725095a7ac245c9eac334c49d253c850c960a24b2790d7d2e1b489a0b5113982a8489c448690dae94b57e4a4f5259382f6be96c945097afb8bc854a444a0c4d05149276de69c844853b272431714b112274d3509764282d7e2a8f))))
(br 138
(br 83
(k 8 13 0x504c124cf515f2b48d95c44445413a8ff2bcf6282f52bd0240caf0ea40a853a49d4f23651e761565627a8c9b64eaf2968d9259dbfc958a946dfe4aca0d2e2e0daaf93bd51aa324e3fd4f15a50a073b143278c8479036f08b34986a124e570508b3ed41579257fc4c8c8d30f60eca161d7e568994b296fb8b85ad7c7da56224a13fb041ee32232895e834d04c350a7457e829295f959494ec1a55b411721955a449edf6af9394b119494f61a6833b7fc8410741869418c8d35440e319a8982a54992524a8c8c186cec45893234de69caca0951306331b5792528290c3460a42469215cc657a2732b4f42a91b5e91b19090974ab6d11ab90af37919494ce45a954228495d44a8943390a898250d2eba28c50a3657191174095a49c35916615e90d46d05eb2f)
(br 73
(k 7 12 0x2068325e714344365ef521a50c4c4ac57cbce229e57caca888cd4521aecbd722be268b142445725061a2352f296ad957417ac5c4682cd1a52bd49793ab91ea235728117a528a32fd1a71a8894cbc5fa3542059529727b0414e94a508428774ed95732f908468414e9944697e7128428d1a50bd68325)
(br 63
(k 7 11 0x18244a94a0a22ad03d696a525d662826f24aa0a5c60d2cfb5688b11ab30ad2cd1aa0cf54287057a7492a94ca1f69d295124acfb5085a9873b06930e770d16a61cacfb13bac94b2556c845285a9872b3ed5a14f34cac56bed43051ea0afa3caca3a831b929253d4929ea8d8b86091238a95f6bf)
(br 78
(k 8 11 0x3dabc57a068305e95e5941857a3c830af479032bd0659908a090332a0d830d057a76fb9093b11390abe821f72122e10457955062f4af89d061a0b5819413ee42830afa0c4e3289045e830dad890bec90b0c57d0626484618f7032436592ab4283131f644e821bc8361c6425f6590c94aa1f75b13f27ea3a8df650d16485194e5871334a845e846ca434a5e4686d61ce54222c870a510f6592cbc22c877d9a42be5613b51eca61929277d9ec21c6b428971ec8f2568b25e8734b0e42b9)
(k 8 11 0x233812267a92b8cd44c1445210e2418ad8692f7a8a32ae262f45ec3421a8397bd45e94356c4d174105f20d424467a23541a48a35c8c186851a352f146358a345957417ac5c22d4a4b95620ca0a2cab8983da94972ad0e4acf544c47916a511321e7e97a5c95a7e97aacd6b517e89a2260a8249e4221cbf1134595e693d54215e909ec90a2d4a4fc89abc52afd56242b905fd94ae2e4f62bcd2ad06990a948b8ce0da57578a15f94960a3546fb)))))
(br 148
(br 78
(k 6 10 0x2da53cad370af15f17448970c125e130550cf4508b5414fb90ae42960650c942069a45d03206812a583190fa4b9129296a0829715e1727b81ad47d986a5908619f43ea06b50f661a95830d)
(k 8 15 0x86a9227695c650d3883ccad722864a434869c4b91823061a20b2b88d3d253da94579721830d45e961eb094650d978a5465174f454cbcd623c7a912af519031418bd2c929eca294a5ca4a496132b5fa344495a2b4c32349a11240cf5ea508892b4b511b4ac30cdb4ba6bd461a951e43429692868a58bbd48b8f58dcf4a308f50c169e12e54c6d3b4ac92a320869e4f635d2d0528e570314aa114b3c93b52d46f57f8fb204c11f7210fb6086d15493bd51aa312b3dc155e495052324364243582a508b8c93b46c2ea0b2b3795b46d0669abc9290552a8486aa252889546b60da8d2a425c6d46d6ca53892b46d0945d020da5d50bd65ea7))
(k 8 13 0x52a4caf3d4449265791721ab57ad044988ca2493acd5e11a44c5dea810972cd6a57cff5282950d3fdbc2961b5f14a308b54bbfe764985ac9c4e96a892cc3da955f2112e568895a88da35661b47911a4493c1e48b34e568da5c95a366152c444e861a752e08b2e9468d5992f0cec318630c144b92f459754aa10a52b489349265092746d177a88691269284f510d0d3111430995a2e4164f5f3f83d4a137c6d27a787da26959cc908d2464f60eaad2d68327578f546c9ac4c5a94a2d5eb0d1427ac245a88b52c665ec1))))))
(br 84
(br 103
(br 128
(k 8 13 0x49d0316a52c8432d6a62bdc2bd168188b7b88aa368b0af45cbc46d16f714e0d73f40d8aa320d3c1c51622c45bdd1e15e7d598196f747af6a623e424843154ea381c6490884d2c9fa1aaf898970528eb0d45abe5e25a9ac254121aa7a132f7b9dc3dd5e1ccf74781f70d57cbc9794a32caf84c8457bdd16137349e4819ac65916f749834a9c9fa069d89b9a516c5519940d33762a4e1d44de12651f6851f6a59088496c10e27a2e373725c314bd8695e11627af4af8dbee5e9b11a23509265462127dcfc9f9255287f5e92542c6d36bf)
(br 98
(k 7 11 0x47d1b24b092172923e8990bb092f948f71164dd4c45cbe3281216899130bf5867f25848bf4bc5fc0e525952f13635d4c5fc0e329120646c84a6e7e459133ec4d94645cdc5fc0c4790e499170d348f72fe171108b9b87ba2e361ef1944ea6454a49171b0699d9967d97e28cbf8dc9449843a8d5a5fc4e7e0999bdee8f04cafe3657a6c89a4c4c85b4ed0e49a8c51838bed37979377ba2e1b41)
(br 86
(k 8 12 0x1f7292a71911a1a6ca1f6752d525a9925848fb196b50fa84c9653611f611aa9d147d8c9294d49fa6a7584b048aa362374917f038c91b2061a636a326ebf12e1d55e0ea6951cbe1a21cbf0819a636a39294b1671b0b38da161267325d972719616aa31ceb60cb4b986ca3ecb58acfe274109b3e84dd478d91b9fa4f13a08bf3de161d52d524d311119434cba091f4dccb998cb5a8af7d9413ec9994e7dc54b513b2520889a6e32e66538af7d96a19649a764b650875a94e3ed364dc7dc3526753491917a65cdc5a90a65d9c65adc7da1a23686d05358987da4c9b9b9d465c961321)
(k 8 13 0x2fc7da048997f6113f24e9fabe2616d132fe362fe0741109af9f65f90b42529b092722caf17e2f4af2fe273f0bf4295e5ec6c5191b5fc0e827113613675388a0c54495fe752367bad4a50b296caf8d9ee7da484792645d944891e32d16b523689a6e65a94459374d8458ee692959626e53a2e369d9089724b4b11ba59c453c848d91b3888b2354ea32fc4eb2e07191418a888a43191dcbf26cea11a8f5a8bf23c459969b528f70813a8cb5ad0455e165ac4465b04fa1167511622ca3a78a30b38dcbc65bde32b512647a1697a94e24652912f8c85191665a9652c10a55161634c442d47d906b24fd372cb2f8481174792a74d21f6a3a7f2513345b2c34cdd4b2111e445031eecb4588f26c8b24d3a23c5fa6c9328e9b8571a65e7ba2d7a206a33dc8dc4cbf46d04cb0d))))
(br 96
(br 122
(k 6 9 0xa32228cd94c32332f0c328cbf0a353cbe331f0869fc3aa0d7f0b17e4ccc34be331511742e5e22ca31ce6e2fca2a5a17a73a4cbe3701)
(br 128
(k 7 11 0xf7a79367d13b150fa2cc41916af0fb192fe3653c13cfb19142bf398772fc5fa843dd4f619967d4e9d44d9094582fd36619fc4d97e61a0c4d4d28981a4de9b30e5e8b4e85197e5553557c243b96e6595e47d462bd7f454699426cbf3f92628cbf3588b6188325e9b106bf04f9784f619967d4e8992bca307dc84fe9b0d63f86b9794647c6f1fd8657a2ccaa5)
(k 8 15 0x7d4548d913113348fb2117e7bc253b550f747cc223f49948a732d1f12e45927134e89d4d529212276428f9ef553290b42447cfb1f737b2c847ba6e5399729212257217b853c863f550af53cff4a54e7ba1689843916572063f493a9451fea2d262aad12f47d454e89d7b9450af6530d2f0fe9797e9d0bf818a728cbfa2ca4276ca30cbfa2c7c2aa7d8d9965947d95bdcea083619969d10661996f75283fd2f5693b5908d95d1420ccaa58ac644852922c45af54e235ee0bf3fa6c4d9865fa0c5386f47e4289a2d3a1864688d2b46595e65a0d14a09a62a32c659866b0837b88a8c394a0cca3dce27f0fb26e5e8592938a4c41996196c3a688332cfb13641b0e420bf32a0ccb94a754b0d)))
(br 89
(br 128
(k 7 13 0x1650b4527e5f95e7ba3640a1a2ad0a4bc8532d6b091ee57875214ee17416d2eb510af78c8b523657cbd367d1365f88b186f755a943f92946e7e094ad67e575191b0578dcfd7e1ac812ac8b9172d4d60fb4953c6e5ef5)
(br 123
(k 7 10 0x1152928501966b3788a5244caea133790890d649492126f113a9f692ad0cb5a94a22cc32d6524bc29ccb948911f6832b0ca2bcfb4d3a88d30c53a432f293418ac6425646b2cca45465ad4438fe49a94924d484a34a795b152d4888c2137aec851132a95164245aa4461a948589a44cee5792b659f490921444fa32e12ad1294d6c242e2208b7fa56cba09c4eb0d)
(k 8 13 0x86a3486cbc50a221d632123212348dcbd6a4bdeaa711a25caf97832c6428d4b32c348d92f212a1a5c9452e1a40ccb8cad414953e3696a3546149489431b978a130c93a374f0a4a1a4f489432fa5bd54f2914e2456a0ff29237191ea8117e7fa364a5eaa111b7ac451a272f508d53c6429deaa124b2197840a22909fd86028e374f236bf48c9497a4e3fe064bd5e091a7c0e371912265889a2d1b2bc4bd1345a3657a451a1d48d24d5b0da0c541fd7e2431f0ff3708d3f92ebf15f13568ad2fc8ac9caf0fe909295fc0c9091f4dc40cafa0d3d7f1b928932424dd4f5fc0c5fa422fe231b113328575694aaf868489432f1298194f8dafdeb0b)))
(br 82
(br 128
(k 8 13 0x2bc6194628d074f1465788b619dc97a6c519061d536bf12f42d0625caf65832d2e7d20d86045b14bb2f4d8264c32ca0c1fd0362a6d7e9d11b358439d44bcbf8d9ee2fe7e6b24ce212e45c7caf3e88710e41a8c30e9af72bc348fa4bc8fb0cee8b62aac4d9963f89faa733629334fc7a92f5ec6cf7358a590b9089b4665e585ef3314628e364551b7bd3c57bee7625e2accba5a4e9fa5c3ecd2a32bc3d54606ba7bd57e90c6e4a32c1758a358c32f42c3f94d4553f46d8a359a5168f093c4c6b296f74786f1168f1fc1848d899ab9ad172f4d87acbc4bc9e3791e8b04f4192647916f7558459a48d5184c91e65c844790642cc54592713116f757881cdc41d9c265067514513a35d3d061f6633fc957e1ee8328c0ef2f278de8b1355f9357b9fd8665)
(k 8 16 0x8a88d95f0b24e52710c22173915330e3e2be16cb4ec84186f7948f72747b8c338ca6c20cb34c7cfb15641997332068f996c32ae44ccb2be570b0ee5f95e1dd8618596f71ee2748f9ef613489b2fcaf44c2be768332e166509b22d3a49841bdc9397841afcaf858f71964d91641a75865990865a26136419d57f0b196388b24dcca20d7ef788c3494861ccd3a1f486929959c44591ecb1161067532d6a61d35ee1fc65a06651964187f1ee8f2bc3dcaf41cbccb218ac6411794afe164550b4882370b3aafe22f50f78598642cc3948af28c61afc65117518f7658cb85a3c0caa32be5e858bf0e2a361ca45f88319445a3d463dd961966b28c5f9ee8361c652223c9b0fe47a8c7ba2c7d91622e2622e7dcfc479073329a96c6d7e7b9a420d7f0b0fe3dd063dd1345b0e22c5))
(br 75
(br 122
(k 6 9 0x12f07fca51f5191f2572997a9c9798632ca72051a5093f2fe231525e1d57f0b27e518735f9352128dcfe5f01)
(k 8 13 0x5fa745fcfc85a268f9ee5053a9fab49097e4981acfb2b46450af490ab54e2fc2fe12bd8094110947e7f212b490a069f96d5fc04908468ba772fe020bb095089fa1cfa354ec945f90ba0a42388711f4388fa7726c3eafe1a29c61c7c388faf78c90b2fc1cd96f71969d50844d969d2aca28fa84c642f65e9b2fe0248428682494a790a74b28a7398a786997291fe1a61a4ec7c5093390a2255612f72425053a2bd2f39c2d5a7508f0cb47d16021ef0111b48a857a5045f897a6cd3010d2a14e88592534c8434c441fe75308e21c51915f134968a3fc308e30d34d055b1512b40d4e3e8f722a32dee1eecb53cac538a33aa6e1a4a41249a2567120ccb3abdc207412463632def158c91b0d70b11a1471b34a9c65bdd5a09e8192f9f9f426d7a65c2602b5))
(br 138
(br 33
(k 8 14 0x415258a56a3212f32c6421c9321a8b20ab6421c549226a4ab45797e2047156c347b87b95eabb3857a047145a071923223c935e88724c81628579968b24d5a15a5fc3481c653a41a0d6411357c2cc36295a316220bf62c4c2be5e5f9330af8994f2f56c352520719a08b9a5e61a746187797b144bca34291f2bd0330d3abf80d143898a21d4229ca10c332e421fcaf4fd03a0ab53a0a356d0428cfe97a83194063619457a5e9fab44192f8c89356d04274ef01868c5146ad00a3a5a9cca8b9088b276a3a0c65fe691f6a097e17e8daf54208f29ccb504cab58688dccc95cbc81d04fb30c978f7a0942bd23632deeb58c85fd7cfb0bf7dca51117161c648986586832c3632194875fd058a9114b28cfb9ca9214f2f8c8979868716aa34093b4bd391465fca5421a4c327e3ee66bf8886930c534216e3458bcbe02f5)
(k 8 13 0x1871908b2be5e5fbd48c8bf7a85f94657bec61c658a9109798719489392529cafdeaa10d2276b24889d86861a45421467b89d24d5e434ff45d655b2108d97efb62861cfc1d55e45a37497ac4447d2b3ed2918648d258a4fcaf18614667539f7297a8a72352f1f6194c553a46323d43dcd246d1a97c6428deb295081873f62bec3ee363ee7ef53de221f719122a12928687dc34d2ad9090d099afd1a45e5e2349d61d144698697897c5d562fca330c5562f2f8dbd6026d))
(k 8 11 0x568a32fcc37aca412665908869861fc9365c855a555429d21215695c26aa44509568c315a7586bdc5252259553122c3b094225efb45c488ab50b0e7214655c5c48943090a197bec5590e4eca11f69151b0e52106499f6af2acf70ab348911a62e4ad13849f6a31462ac95a52fb43b0e22c518a2aca29568508fc34d24265ec53b8931097baaca325eaf32884932a37a8a2a131b1ea849acfb0d22168a84aad7f01)))))))
(br 89
(br 87
(br 92
(k 8 12 0x4bc7b0f637c2c3786f4cb3c8592b1ec318df0b3ca4c4595f1bd322023da654e22a910e242bdc496a20e229cae2a794990510142a64908daa72171744af419d3220aafa448095f8fa8cf625e85a5cde055176327b2659e22d0b1bc28c79449ed4eb510224501b992e20501446be54501129237195399e5d97880b3c49d153d916a724c53926970a74b89ec9d151e6035f2028a99f198984f6261c4cb46e33492524065f0d122a88932dcadee8d)
(br 134
(k 8 14 0x47d2f42c4cbdc4693b2332f41a9c469321072f38b3c5a849cbd0b3dd2208d294ca3ec4442ca7af90bb9a44819e8a0a6411a93b9a44979ee712065214e8b21629d134590b9d994899ee8144ce44ed3f67a028fa4224b1f4050b5fc0c56982808ad29422dee2b62652a34e230460846c5e021d480a2e82574488b1127aa9c22ca0a32a7a288ba8dea8d11345ab410432bd546b54091b4ad3b16a53cbc29c935ccbf9793d28cbf8bd0425f219588d4bc97d067640cf72fe175f48c544c8f74a53d4051a2b456c2c899ee8d4981f5330114e8fa167ba447b9c4ea485130f2096a72ecbca9abe5050997bdd0297)
(br 141
(k 8 14 0x67ab453c644be161172f53bd44291a3dd2f4092f4fcaf011ee679418a84494211793cf4f722b2f4695ca0a2a818096c40480a6e16485053f9493d47144c40c05125752549d4f6783b29e939ec1e4f68910297a268d539bc404a17b8f7232653f93d4046525f1911597bd54e3d490c6445d418aa068144a0c234ae0ae997b92f24b4f8584051a6f0bd489154695cfe4051527a6544afc3d5011218fc96164ad534bd417b90b1ee8d4bd4e1eb0b11631a9c174f7a0a250297)
(k 8 12 0x10b3dc4ba06465ef510f78ca2485a2e84a0a8ccf47a89da36323d4165ea56c9519a0c5442853a4e4b90b130fe53912a33dd1b010939d493a261644d1f24a850f585913276789ec249747c4bc4c459964192f197bd4c929ea24f3d27e81c960a4543de575d40e322fc4da562249b2327aa4445a66e626c82a64deb513d3de023dd2f8c82dcbca33dee63d50120224b2b8cd757e8d13f8a96b42d4932e4ead2b8ad16b012072505d97946f512e49d035184bad5154adef190973e9124550356c150329))))
(br 81
(br 103
(k 7 11 0x2b45ac6cff08d30c348095a46d015a8a5102ad20252a2c4091ab52dc7c56c4425a8dc644fe830d27f015a88dafc8f92d938650b6819dc645fc3493c051a10eb556c0c3295a1c481242849964a26e0285282103254b5fe103292830d25a92bfe7e129adc0e3e52c456968115b30c365e194ad2323385b20d4b80a064ef5)
(br 123
(k 7 11 0x1154365e2e50d29c4be1a5cad63f5b1fe4dcff04696caf1fb5a2c5a89aa6480972b50975a96e3e29c992d486d3cff2fe22244ad508b52028ca64265412a9225cd250b1b0b625eb9429422d5092885a90b41142a08a18495a5a95e5a28432a1442c257f2b)
(k 8 12 0x2948d194812e45726e3fd064b86515d7e9910a81c5c1025c9ecce4b8b91733d2b88325d0eb525e4697ea088dbfc7fa1a2bafe2e10d205eb2f21a5cc7c4bbfd6a2945fa343fdeb41236a58a1434f5a0c5c235428b0a58d9257f9038691b184c1205eab53fc54449022e6222043da2447cf6b981886a243fe821565e817a886c444888abfd1f8c91f86c0caa9158c8ff0cb1b48a12a123e93a5eaf92721b2fa58546372f25f1f206ff1230d9691540c8dc9c3fd2e2ef546a9c1fd365f932528bf4687aad452dea8d11b1f08f9eab51fcbd0216b1f14a5acbd7247d2f2fc2fe07451430924e2051b9fa3e2131b23640d2e5ef524e5666e7a90305994902f59f835a968d902f59785b2b3378fad4af01)))
(br 96
(k 8 14 0x47c86abb0125223449ab61a7fc544863e85849ab6522331f3d50242c4155b291058c95a7aa04ff2704d9bc4c943018f8a5bd4a185840ad4a11febd538435493d616808bf4162a9b22210ba7d2dea5ea9ca5a2a4260a4557ea13fc6c5f9054847b23494a1a938f8869eb41234938a85fc34f58584163e7fc649ba970d296f5538a5a7eb52b25667f1b434bf80c0c538bd808f52e897a9c5ec056a2d424ce2ad14e4a50b499f48a8bf49a361a0f58da9c3d4ea61a5e46c55fe2522d63e2f4b58ac645e8fa5ac344be2a8f92f85bd502970653b8ff1fd423fc1f632810493ea130d4b8a114210512a72028691932a657a2f501434444cb2f4ca32d02891065ea6411a7d8688897b197f8bd232cb40a5d6a22a849fc3f87f84a4c468468eaff84a5d5af7)
(br 123
(k 8 11 0xb94650d2791f43497c64ceab24244443c857206165c851186838922bd0e245522444cb30c3450d8697c86322e421c7fb5cf455a2602a517220e1a2acb9a486117280c55278890121a8d14a20a257a233372ac2363f0d22aff65a9c6789e0678da0c7b2ac8b8f90d0cf0121a8094b44a2d7a0cb1910255c042332f3394b43ae50a991018f8cb2f5110e25ecbc6191b1f86871282891194050a5ecbc338d65455d9787161c7d5603ecf4b71f12f80912bd21a3f8c38fb2d022252b4bc9794e3583ed26561f4a711a6b9e92f235131f5c83a8fb21141958a9c64ad90a1b2d21b112f5fe97)
(br 75
(k 7 11 0x4844905d2d88d30d96812a297aac8289a65a5e46986b91fe8f87acfd1b9791b3fc547fa3e23f13468559731b2f440bd65ea71271febe44ca88b948c144495a55837a2573218f8f51eb4b1eb1b97c2c0ff27af91b1565c9872144e3e44c3d50f4108989a367e17b0d17a849ea8111f3ea127aaac42ae65f01)
(br 129
(k 7 11 0x1324dc0445b3c4054a7f29e67a9c8f99e809060ff019b85069e9fc55012528ca36cfa5a1c19e264ad40923299292945448b3e320f645a9d730522a26c998087faf88cc55fe22c9b26457d164d4c2938a75c9ec41880a1a56a2cdf0b14a4d932c38f88ca4489294202b2a2e32992b59f21)
(k 8 12 0x121414828af2920432d5d52c9e4285694b7aa1a7f9fe2a1ac47c9e8a95c7f8087aa1b2f1ea2e50a9967837c2c8086f85882a426f242578fa24408ad32cf5949fc45501203375e996a70f59484f5019ba9d0232d72cf93a2c21421d0a8ac063e202858587fc54bd53852d4ebd1014ca159e43420d4197a1620ca4a6c998fa24439124fc7ac7d3224e42a2b2f24297c7d370105742e3e2f440922f597a9ca490e2254e2154b4cb3cce5253720c8f90a14b0129ee62166e1742e90aa541cf4538a541d2c23e9b112a519e16d5d8fa44c242c849289b29e3256c14ff1b)))))))
(br 94
(br 96
(br 128
(k 7 12 0x14a8b1064852f45a9c25e67a2c7f90a6c42c6b5b85d509214d8b52b234d549a96590a06653d54e73113419422255e2252e264890891964213d1797a0c0ae32a24a5908cf2b25095e5e8b538892d4a5067a2cba14a8b35cbd371b1364c8194f7539a51224c8b26c6552c345387f4d85ad4d0b4b87f47c4bcfcd629c20cca9b0d2892789789844a5ca77b827a0c8b2364b5355564e4cd094ba6e5e9d)
(br 122
(k 6 8 0x12b86a9c2853610da0a255e4989b21a972324561aaf6787322a4561a8dabc9711586a123eccf8ca2d4f2f)
(k 8 14 0x11312e3fd4ef711f82a26256a77bd5489889d1612165538734b9267506953a264244cf71333eeb32124267a2a12ecf89d06aa4bc2954e8ac84f7115909ef1f115458199cc9322a8b0e69753c4e92ad14e25c6b3f95e12e53a765e29454d12b51332b93a4cccb6511b4bcbc46d2e4ad53938a9cde07058f81128b8dcbc26c895788d9ad2e16a56a5e2649e0b5314a4e8834c81ce4e9d4d8975685ad645aa4513210a55395a2d51282c0d9e4ac5064e99a0629d1395a7433e271b3fc53cbe2a133569424ac37d4d96970f6af25697831c9ca0cacf6a77bc6422b452954e29ccf45425caf85897117335399e126af29e2b4114e67c265e12b539155694144a5c21673505128aabe2613339a069d0538cf4b9a44ba456a8909144c56422b4af15a9312e0d28925cf62252b49a9def0d)))
(br 105
(br 123
(k 7 10 0x8aa8462a1a4ad338ca9450886c555a52a4c3d88f1bc478df3308ca451eb54486f4ac9cc342e5165ac654a4bd1f4ae2aab080ccd124551f4056d3fd09508992428886b8cccc8c92f95c25724648ca648690d88a33334255a97)
(k 8 12 0x4352512b49556c524b0b12b156f5a89253d68315232214970b9358a14e913398f85ca945050995a5e162944cd179ca120c289a0aaca88fb1f689a0abd8a314f528495ae51904d9c44d9861a7ad062b2f0612324f448892e54a4352e24b0d25e1e6cab920625d4225d729d26a2e54a4b935206a58b8559ac5bc0d6a898f8fb0b92b64a970fb569175ca4a4be1aa585855cfc8b93f2bdf61056a892121729d92a5e022028928424d5a4ccacad4fb44c3445d5a4cd1744bfc0da2b4c29745cfb449264ad19203173ed254eae62b211655c93a44909242b915a2754b25858b91034867695a5f198a90947d1915e97bec52c958b05))
(br 87
(br 128
(k 8 11 0x8f1dc29506479944c93ab90856787d9ed3a9b1562153625e85d562e42c7b15593aad6a4fc2e50b2f27f277da24a694a67890bed099f91b16b610da89236cf938b516b094b8a72d424e7efb23690a2e2a08aa761a7713a5292f6125e8a99f1916a2ae2e19f3f2332f7da828927c4c29c891dd5f11e3ba5cf62e48ac342932f11341b98a7282894bc6d1612f4ce328f10a4e9dc14e66456828955bdc47c52c6d039688aa07171331f9a903214a511b1513697998b7a36850ee26d1b8bc5497979555044b91a42c248da6423d12429364bd1b3d95d49bee7ebf)
(br 144
(k 8 12 0x7340c81b3ca50a75289322c8313a9b67c640ab5abde9a1f69d08b3ed4e89c6d9e26d2b3ec999f6ab8a8489d481a945387b2b26915df71509ba694a4fd3b19e7bd04fbac90396899a168f93cceb586a2424c348f2a74b87d913459d445a9c935289710a9b24d9e0e66d214a5448691562aad1650bf0b4b8975388f9ed3a16f554648fa169ac5cfb44845d550520b1906524c834ec943990a9fbed9e15a9317e4bcb1c2eaa1a52f8cccc8c8811bc7995a9d170453c89d34c94276ca53549555128b89d33c939fbee2ab9)
(br 136
(k 7 11 0x750f655abe8942c2b4569d4893db3c1cd264790a52922157173ed12c51122259e09329e567dae62a2247da455362c14498ea2e4ab1f70b4481edf649ae41d666f58a8a52148912646cf69162afc628ab116b98f91b2accf097459412d557538c867cb5334e444a5e1af7)
(br 160
(k 7 10 0x8ac948b8ab8abd4629124b88d1de2a20c7167c345393a46453c3453bd62a21b154483ecf6812258a5d056cfc9f86f3eeb68962824e1a8946486ab62a4bd274fca3a7f1b67c4c236911f689628ab46c7a8ab42d1b8691b929257da462abf0cfa9889958a9a2cab2a71b2a2315232b8c92b22438b3c970892367145c561af7)
(k 8 13 0xcf14a4148f628529e4b52268cc15133923211655c65ee14e67c660a3d489a4a4beaab93c87aa4aab2e47ba2b195fd444cd17869ea4ac895862645453b1499c35ee455134960a454494993ed3646d16cf19e8ac4c95a5e08b9caa3532a32f67c140de4bcacf65595133c95a5f1545bde323dc4e9251ef19a8b3e12811123dcbf628c518a44c34f51ea5d08986bdc629ea20cb98691542e4abfaf889b1525828cf1ee4959eb91164bc5cc14f644d9ec58485fb14f718a0ab44ad48b7bd34959334acfb5f8b92d495bee0a1728b7b88b24a5ccae5f152365ca2649c8dcbe0a22d1b7bb3e3291)))))
(br 90
(br 68
(k 8 14 0x14144425ccfa0cbc679154592f13089a2c834e94a23e8aa2d5646c6b236834d881a944f538cf1233342c6926434a16674bc8424288a2d4e2831525d56f7040d27a6c85058f91312b8dd447da4e9113349d034e8678693b7fc862a13b2746d03196970a725c8d9ae425b60a8b6785052744516a712b538814bb2c24e8b25a97a4e4fa6a2aab7bc642ae8222a25e33510cf45d065ef527e45516558f54b88da4e8f4bc4795623cab35a9456d3f0a65708b46d3655cbeb2419091b25e2acb79fa2c45a5e2629c4e94acb0824bd5352aadef01)
(k 7 12 0x26ca733c0e2a55386594ea525dee29cab8a88f040c8516a7097a2d4e7167c645387f1369d0fe45a06a75292e50453936718a88f116a725d9e14a4ba2a8f14a8a8814ba9def0d033e3297418cf0418ca5c658ca38a951e4544b92f4591acf11e328e2a5538651849922a22d4a1652f2f4dc0454467d054e294ab25c455162052ea71164bb3e5ef5))
(k 7 12 0x4551f44c12ebf33e274125699c850911f116455432b9ca42b90ab0f6a79583dcae12196899092aca73dcae82c50bf2ad2284845a2ab9426422244499e8ab14a7a5644a9e830d062aac55c248b242a7a688b0a195a42a78a8cb121659215ca2d9f1904292f4d4fc97a6aa0c55165f88f22c9aa9c84a829765837a24bf25ea742444a2b4129aa0b155701)))))
(br 129
(br 81
(br 69
(br 103
(k 6 10 0x404f5053ca5013290d35b1435a2492890959a099489868812249da964a682658082aa74910aa4895f5313b410815a9a43893b19cca206028d8c93b29f5927e7fd2dea83)
(k 8 14 0x16aa723eb984ea9e56c513a0aeaf62857ca5332431f5aa2421aad21a9d94822573058f90d0f61ed721ec3d8ae5f1b5221ed43291721226d86c458a106af112b526a1b6ca3dae6033f1215c87fae493948b92441950d4495a5cc863e232b924486973116281ee7eb930caf80a9421a7aa9dfe1ff192da579ff0d9488d94a6153a82c6426f192670d4e95b218f8328570ae6b27cfc2d4a53d6371f21a8dabe02c10afa3935a7895ae5019f8a7a7e572027aa328d1fea7d05060ff9dc645c8832b5ff2527ea09410ff219dc34909732baf895a3649435926f5949414061b3f21a1eb294367e202a0c6d0da79fc29cad11a619aca0a0e1a142419fca77abfe9715))
(br 54
(k 7 11 0x8fd6d1533c9da573f17e568875ca029d0d27a94ac10d617f018d8b94641ae52f522c5c14ac117ecf8ca1a4a5ea0a590a7572304b92fc3297e7aa345ca9e7b80a642749bab4d212ead05353b8ca029d41d3cf60ca44c348ac641011f9ed06af23657bd51aa709d56890a75722e63e29c5697e9d86847e52a77a888a14252969de7e95a3e47d7e916294b53cb992f1f09d3f86b46afe02c3)
(k 8 13 0x153529ac9b17212680ae54a22486972935685f81dd25257f972a51ed8a22f1f2942034f27c54295359293580a1b3f30424cd650656bf4e9845ca02434b94054a4343dae4c10f7014e8a513a7b62a642e602214911363fd0d48a947fa3e7b62b0c44921435196090d3d44492e7f0a73dabc2b5824953aff94856d449d2849716a890b58c95a7ab063e182569726121a8c94b5688325d4b46a9c22519ac84ec64a0ab30d494d25c8a0b05eab5142538ad3fb0e2a12ec313b2762a2267eb50b53dabe0211a56432c9415676acc6444a2a4ed4b94bd44edeb015aa0c869598c9ea1ee024e90d404f52771952d1aa70f55a85b52e4a53ab59e81)))
(br 95
(k 5 9 0x4545ca262e224a5a7880c5cdb0b04e9731722b4f85a4c9b09d436562169d0d69590d85a4cdac1)
(br 130
(k 8 13 0x16a1bd5e7b30c6194f1a4c3568b516a53abd73151295684babd730b22a4fcff2be5234ca48daaf88b1462932102cf34cc1538b919e5ca44c11122258a56a056a17252b4c973058611661ab416d44a2d6a61ae6431f15a5b94f47d4e1ec8b14e29d3a2448b29d8b4d17253c5432c7b5389129516cf5789924e9b89399e9d294f6a760862d3494b045cc5430471246529cb3c8a99e4b867a9c3ea5cf6196458f632d2ecfa9a056a4a51528b1f61c645a95e3fc5452156c7c2d4b957c2d2e274579872915ec52a290c2d4a25c53a9e8ca2c4885c9c441a451625c45841a7597530912769f0b40abd9f25)
(br 144
(br 87
(k 7 11 0x2ab1f2be4ceaa22a9795ae45c93a52a2b2522a1ec831125662a67a2d6a13a49965492254a51c0a63dad68f598fc344d8f64eeca274b529617011011538cb3e4e2e42e62a67c6429cde26c7b4b9070d11241916275363dc068e2b4a51065c95acf2a251c5de675345a24205064d8f69d1062034754cad4589d3d9d63e4f050c2cea464b9232a553852c64b9678a54492b2e432e66a0c650d0973bc953a5d)
(k 8 14 0x1fe112ff8aadc30e2a187157fae41fe754952e26b1f276ff8aab44b94e24c85a9d72434b93fc569364e94e5cc7d86a521a22c9b9b88fa2e024350149c8cb3d4e14e8a89730c22dfea73adb55a13a5399e61c6422d3626ccb0103fd369d24ccf9987f99e8b53826d169d29d870d52b0411267a64568cf65a756e34c53596891fec11ec41b3d4e29cb914e4e9f465a252e42d154047f14e448d28589b29c538a54dc04ad1022ba26d229a9d9384dc0460a9a9d12e5a59689a98226d29713a4b94f155cc7c6597217d2520c54e3ecb2e53a434a3c7c2e4d33353899c35250a79dc662aff13a29e022949d19432a9e3225c9d4657250c3593365c641a52f0d14e858af0144b3d16b5))
(k 8 13 0x4b99e52ae41ea92a1b414bab44e95ab710229515a79fe67a9c1accb0fe7b33d4e454cf07ac55fe67a9c252cf53c0516b51ea0a594a9e1a12967a9e02c104fe029d5b89fa74a54549fc057219ea72029d0cf8ca958221a5ca745ca9c1ea8c9c52ecf22a4d5155a63e2d29b9f89767c044486088b8a99f41538cb4b88fa5d86815a8c105a8b5295830d9f90d182a77fca44096a2e45c95a8b30c2e502b59f85a98220682a713a5094ec3a788cadc60a9dff1513f5c982186815ac044a4815aa0253c81928a714ead294a484e9a502b58cb3e9687)))))
(br 134
(br 69
(br 138
(br 128
(k 7 12 0x1410b9379593c8b940820d64eb2f57996b51725b897a9cd225eb9499334fd9629e4db0c538c14dabf2f8fa741826906967a6d465392f28c1e676f714f135788fa5eb4a7449a9caf5ca3453d5e1958247c57d3cf626c53abc57994b94694f26647def5f618b514e3bb043cabca7d2e5ea5)
(br 96
(k 6 11 0xa3126af14111744d24d233ca745d5e26ccf29d9622e97d05eab50ee29d413492665a74127212c93d57465ca465c64caa5232505ea24d4aad)
(br 144
(k 7 13 0x112b70d219e3e658cf1bc99a5d26b90a78f9264491f4bccf1334fd3b349739799c8fa5e67a4d721849d1ee47ccb4e965864649319e53926592255ea51364482c9ec675c8b9146891fe9b0ff4beb257ccea714ea693f2333bacc7cd24fc48d1c9d91f1372fb187baba7f595785913a4894a6565ad43a8a32bc44d5e752262dac8af24d720a27732c932bd4aad)
(k 8 12 0x82b52b44e84ba0c564accee32a75a9a429d6a18546f50d356a4c2c6a33de722a8f210b4eeb2f75a95aaf2be1a4cb5a8c35188d2d4fb578b528c57bee5221c33cbc6194e658cb5abdca79fe97a3e4bd1f3391f7b926a312f127330ea2b94f1b518acc6deeaf8ca44126915191a159629a4b724ccb4e9593d49fb2c93568679c49114f590d245d3f3fd22cb22e2cf179988329e5ef55a849a34564f2ad09d8ec51a0c53913130453c9ee519c6b2b512f46d8a2262e49a455f41))))
(br 75
(k 8 15 0x2acad2e45594e405726915a5ca027724c5c95acb1563dca724ccb1267bc454a11f80a746592688a957247cf732c9f8a59ae5e444aea4b218fa4d5ad31122b48d2054e0e2794992f4859e1d4ad295ee1372f0cf9dbdc3a94f130f2a580abc20c9b1c6d24452111357c2d1213390c7c999218f9a44863ecb4e857a3e97a054e172389968717244c859e144811c51109da3f21444fa5c8cf444e248512690ea485121f5025a50938abc84a422a71f4aed2cb7b91f4fccf0a72262633deeaf22626e3ecb80ad489844ab5ea0d265a74a710ecf19623e9d349ad6a03d8d297a9e7a2967d949244ce4226e021ff4b34d333ea754ac1)
(br 96
(k 7 9 0x2b4af15af515eb50610c301518a75684bcc2ad7a8538af3eca5015a89ea9ccf1299789326669a9e7a6152d74348ee4fcff658529a4f585827a94348eea38087aab456a9526276b52949332c85a5e7fbd54f4b)
(br 103
(k 7 10 0x9c98aa308197a361ee8d0711ef014694a4fae8389727aa7a8d112a51265289340b1672af05799721998af0a728d020fb3388a0229c53994b99093eba038a42a73499733106999332da8c2264251abe72b5)
(br 82
(k 8 12 0x18a53b4ca33dc2e53a4494e3b92630d97210c5518ff698ff53c7fb4def111267b94e44521448891e4899469162abc619965a94647ccb6995e1867f29c1a56a4b55e8915e24b16222743dca35595e891465cd5ec548812632f70cb2bdee2bd4f2114e62a46ba42cf729c55a2451b1430ccb9992f53a17210a33482aa8cee65c06964f14e29d566194b20288bdc24e425762280cfd46314c3093569867bc44568935c869538b961c8485893978c38f937526236915d88cfda661)
(k 8 11 0x315729d11f23ecb4e94b3dd4eb50a715f3ebdd014696a2049ca458aaf1ee3dd5e1218fa744bc4f519115055ec50d38f853c84a399899aaca32d87d45d5eb59c8628a329d6a6924c5194153bd6968914162865ad5ee2d6022b423f1156bdc48b15013685c9dccb0ad51a4c948ad2d489a0b14569415586932d6af715632d6b01a5857a3434ad47ba3e5b91f5a8b55ca743daa61969d618a3ad448abc44e8e7ba26821ea1b5728914644d5e9188b16733f))))))
(br 59
(br 87
(k 8 13 0x8d0aa67899a5ecf40a7440b14528489eca53a8912958a08d3ca6c9967d7444840b3d1a33c89528a5494448898ab35494f652a4444a053a28288a24378f61ed4a9111713a48bee5e7ba058b3928269a668094115733425ee2ad1247c84cbc978cb89cfc65ccc97a66f7679252668493392a041be2644e129295725f5b57c46d54d350667014ea5c99ac629e9da5f4113a8097f3337851a44c112f28eb665c042aec6604cb0eaf599d062e1465fa03332c717282283338083d95481294ad90cfdf715)
(br 105
(k 7 11 0x48a8c2258aab22e45e2a17ca09fecb1179fa3f0127e3fd1f4bc9556224c111f80c556e13f25e4b2122e24a978fc05729d1339f8978f93f13f47e4315304973588f26c85a3e973c88f24c9a8ea84a5dee09330a973f126c11097ba3e972667da2e45e8261c5546ad)
(k 8 13 0x212cb067ccd96b910b49afca0a0225e8fc04eaab13a2fc0bfa59550945526f70cf3de1299a5d5a52cbf12661bdc32e669752b04449332033f3dcc227e93454f707ba59f7015f87ba02615c87f24c329858207fa5c04f76184bc7c4842ad06c64867e3ecc360c545ca1261bdd5a112155722fcb952ce49f9820613aa033f294c196880cfc7db06774b057e671f10199cecc253d3f27f3b7dc553a1ef3925f4b53407b4bd3261bde7224413e5f01a5a94a0830d23291134107b4cc0696113411327d8a524587119ccfc309f61733b525863ecc38088927491a0c558aa3)))
(br 87
(br 138
(k 7 12 0x4dcce5e3035b44d331ef3ba0d9c92cac53e160d3b183b99a6c519a63d9373b1a618248cbe331bb39212be28d21698ec69a4e56a7121858ab2666992f518f73b46ece1ecab23655cf67e4847b88f909463b95ad499a560b5a6ab3215067efb2822ac4e883136d3539765e404809f68d1567dd054717)
(k 8 13 0x11a5aa7a7b16acf1ea5aa244fcf660841a8c4951a5698a9b6782d4fb3db1444ca33dd1a106554e8fb6285bc842f96f3d5aa245188ca75061f49d31536cf9c93c4ea026283dcfa9d2d49589b97b141264dbed8b3f3d9414049492f2b71799957899330fa62d05ef812267bce44fc2dc9f575ac85122168325e65890ccd2f85d7c90a2615b4115a7a9e44d974495364f97bed9e4a428d6a7aa25827319e12653cbc44c4c44bdd1a243554644bd2ba289fc4e6b41137090fa4bd37254e880ded1f4ad0b1973327a2ad13131063d9214cc9e3187d95bdd6a97))
(br 81
(k 7 11 0x5b88960c55011154d84f4554e9d1ee679418aab460a7e2249d99844a5dee25e4f14eff27e959fe2a2b48967ad42dd1a22a2e4c33b56a4c4d9129c8c145ca730e2a2dca714ec3468929851556841154b930c27489a6ab29c91533e32695ac7c6081956b4d3067a25c56cfe522245aa5cc18f84bd175395a46cd35adc497b040b3b4d4e4f9785aa1e7e4fcc18bd062a13b97a3eb50a096c3b5a9824dccd9ef5)
(k 8 12 0x32c932ac8a895c558a8f89765a9c29c4062b1f22af58d8224f6a707b5383ac55571f11e67b2dee1eec31ec21e360e2ab1ee7e1724196def1f19ef5266485139f91f19f3327e5ccf5194adeecb4bad424d5a3d4cb45d4e26cb712f1fdeaa78d8cb2b4930b5a0a3e65926a77b89d11216e3e33dea4fc870e21852b3ebdd96b54bb043149d558ad23eab156569b67e29c29cb78fa742ac7ba9cd22aca77aad51216a9d2b44e8cb5a844cbca0cf5eaa760897a9c9b01acd29d2354e182a74dc7c5585c9855a53a4c558c147c11b4127cbd4ef58a91524c61c7ccb11af50cb4eaac80ae52ed3)))))
(br 139
(br 69
(br 96
(k 7 11 0x2962bccb93ad4aa86152a8432d3a14ecb2bd6a274c352c644984f538a522653cb453d2427b2e964cd2915f0b93ab4279a628caf328cb4e89b27430d3acb236af5a86588dabccb939954b0114115a9ba372f5387985829e97370af9ea5f1b80bd429d5e6593a274a5509452955a4bc52b0c295424bd5f1b8084be031b3fdeb15)
(br 138
(k 8 12 0x90bed010b9aaa7f1f27b1127e101a5b0d727fb2ca093f2031b9e85599653ca453bfe9650429d518dc065ef5292928a528288ab68a4bc90a5f1f558498cb27cfd2f25e32cad90c7d72485257fb4c5ca022027d97c94a367f042c6e824ad0161a3cffa482e67efb11ba7c06222ac46a574513d55666ff8f891284810e2489026b3ec9f9f7110b9a972f8d840cbd570114f3ee52559ff417aa8c80a825c9418d939545412370127214ef5a09765e2ad5f2374127e29e57b18578dbed464a449834a256a56ae642af)
(k 8 14 0xf511f32d5a47d729d085519562355f0110a9c92924f114e4ca48889a5f392155e52c80a15a6c50695b90a6294b49cf515647d015ca144cd2717255ce692c551852ca37a92765ca44bdeb3325e4be671f23610b1f444f532e663d69693cf56a23e49e7ab517240a72c511b44e22a0a422c690aae3e80a155e1eb2927a32caf94a22444812bc2ba8dea5051189b142e4ab9cc7c47c5ca1546579351ea65a5f3d5ac067e8910a29cc3659ea14e5ca7f1f10b44a1461b2e4254c8d30ca788830ca7a5bd461b2c1ad1e55a16022b4b927409eab4495a13d3f5cc7c5ca7e48869156c388b1447c939791a1eb4b61c0546089558935cd24979471f32c448cb62a443150ea108d30e7b11028489559731f3485c84f2b5571f97986156569731f85c85a624efb153348a797a168f18a539f71b27249a021d490a261662aad5ea5)))
(k 8 14 0x2b462aac2e602569eaa3106698c55589cb1596272c525f017dabc2adea658ad2d4a116a4d4c24e67f1f252a089fdbc1fc278fefb53d2ea280bd546274c50a765ad409ecb80a3f3f6985a941405ea4f47dca702a33025ac848ca525067a9f901b4880a7485ad643270fb51a269e9194f53a534a35a91362ce55e891568f840636ab7a85cbed011722251a5a95b49106af84493d571f1861fcc37d8b52ac5ad2e0203fd2d6a43a0bd54628c24ca1a59462e4a17d9452ae03490b9519360ee2fb0d2f55c7da6405411ea2ae0218b3909b2adeb412ecbc2e48955a162844ea24b92b5f7212568d92b494f54065e224f54051a404f5a092111280a3444d05f6a357c5432d4e5183ed46b5578a32bc29d96b58c851546931a626d471f0a713da6cb136498fb51abd5a2b425f27398fea709b24e5eaf27a8f8ff8aa8deac1))
(br 86
(k 8 12 0x57926a709d2e4f71f075ae897cae12f712f4988ca6f5d7b89332c8cbdc4f52c976992914f1b57a9432d2e52c65bee524dcb51865ac9c3da5e3e09b996559ee2632d2f097bcfc24c89abc4eb2c5399689a3e41ac847e273519657ad48994e753e865a743acf45386520597292270b84857a9d1b3fd4ac123e1271f3d91f6191f2cb259784bd3fb6cae522833b0d39d9972525e34e76556671f13f52d86a0c4dff15)
(br 90
(br 92
(k 7 10 0xa525c518f647cd21ec7f9a5969d09dbfd1f4b869c7cff8a87da2a4b9ed5ea707b4bd464b88f9fea70cea33484f28d0a25d9611b32927a187b3ed343d8ae80cfc228d21ed47204cb1557a242be444cea73486b2250a0f654cd2976595312e225227b21432a655ecf)
(k 8 13 0x1fe49e3e6595ea71339da3e2d9969d1968fcfc215ee23e539a4af32d4a32d8214f3b32e2a093ced4e692bc529274eb2d9e0a74bc7c1a4af4bbdc3dc3fccea73495ea515ec13ec642bd4e658cb15c7b222a991bb29a50b8fa2624eaf3fc3eabe578f77fc4e82214cb4fc4a64eaf33df64ccf712f1f4543fd1b5392ecf23e67a367f96c28cab34a1433ea68dabc7d99e2cacf9b8f71ee2949793b3ea63ddfecb8ca242ad1223d2e49d15156978f88f26c529ac3e91b2ad4a8914a44b3d0a5944eb0d291820f69d25e7e11240a5d9f536583e912ab0cf4bc6c3989e4bca55f01))
(br 82
(k 8 12 0x4650120244a8c5093308a9865ea78c8a192b4c3b9266588d9fea75093b47ccb196fb1f665a7602c120229cae9f73d22b25465014786794f1921453a5e361f50124c8ca02405f68955abc47c4ebde325088f9969d80b0c6586f197196193311999a3e9d23227a61ae93d61bdc9fa5e8fc04494afa6f658f89297e5e93518f742c858df5f22b3f1424948ac65272f1eeff24a61830a4ca7ae8a10f6932568cb2d2e28c449ec9e912678ac7da6b9)
(k 8 14 0x10128444c8340512ab02ba5e61c55ee27e8a97d26454fb4499eb911280884c6d424fc9711f2cb2b4beba929f71510b80abe8c9017da249ea4a809f6cf5cabc2241964e8ac044be020cb1940596a715582a2aa16088f90a80a7e7d0505ff3d4050a4563e890ca8290a23e5f9f92f0ab3f0c32ac7c89bfe2aa155823e9dbfe2a24c6932d9f190d24288a9a4858c996891828ac056e16e7d9a469a3e7b10a439262256e23ea33d9873f1868290513f9da3e65c95a6972564be328f91f32c1a47b34c93a392f65929f62872b0a132cc24292f47cff34c65871533d729d))))))))))))
(br 122
(br 105
(br 138
(br 81
(k 8 11 0x4a51b2ac979c45396a61a043f92953a848db04a7a3e42438b1446a9e5e4a446c04a69fe2d65e61b167ea901ae66c34a88f2bd261fe8b15afb1337fa56254aca5a5f9fb0d120bf5f2574f2572f53b1c48d0263829c896388d40abc1b54e5498e55a3e4e30445aac53b1e5ef914a4a88b569521168d2d422cbe53ab4c214f3b26645bfc2b4872354f2f08b4692a4bc790f646926615687f25e8fa2d6b4138893112b72a48f87cabe5ea7186950fe4bd4e254418e289116a7a0ad49da5e30e62186825051f15e22c9f2f53ab5021ec8b30c7c8f6619fc47d2f40a9ca09f229c8b97a4c4488929d02186811ed2ab50be254fe1032f539414bd26ad12a4589549a95830d)
(br 74
(k 8 12 0xda46aa44cd8eab25a5e8c79e91ab505696f4531d822ac36aa454b1e027508b55845ab43790a40516ab998ab368ad2ad8e21a7f98e7db045598f414056a891f62b4c112b2573338a02ab3790d21697a3eab4583894a42c8d404c1549bd8e93116116618ff434c77db054a3ed6e16e3fd1661cc484b04868c38198f4110b504c145886c2d417d88118ec161d655a505012d27dd6480a833d5a9fc2526d508a29247f2526d988ad46d822374f47c8fa36060da0ff3d60d15f20923690b3fcc45ad0422e665056a36cbc1e6831f27a5063e16b3d97b061a1830b4ac7d91a9e9fc3996a11b3136a3c80a820d27347c9c1b51a2026d30586a0d3c50a62a08a56093136cbd8ea7)
(k 8 14 0xb530455be43054a2ad6abd0610c289528a50c28d53b1c23d5a46a7e2045aa9a6d152534815794e8d0ff4b94f53ab6062a4ab7c8a508bacab45794e8d14e55853a2d6a11e53a0498a668b56d0453b061a2669716b5108d998fe1fe6daccc423c9357957415e8a52344696b4114ac108890280a355e52956f90832248f578c508b2d6228955af67a790a746a7e514b54fd7a07953a3411a7953ab48487915a6130666bd2a430c46a9e626d0c5568a7468a52b4da29cad14ac199a2c469413051211e46a054e182a745ad61a1b415e8da08a560c34558c15481b4e28d53d15f2284504c260a245a91a204b5236825088322d82a708d5494a569514f47ca354e6b63cbc5394a29ea75a88d29425ea740897a9d82b5868a50da1b65eab7c92f14a60c34628c54051e53d2f539b453a355211aa91f650912a50ab44ad58e87)))
(br 132
(br 98
(k 7 11 0x979561b55e4bcaf4892f56c344ad0d5190d97aa42bcf282857a44579525095a6d97af4568a709182abe0621b652bc1d61a95cbd5241447cbd7b230e2658a34be6a8183caad7a152578a951a4497956569461d5527186c1c29c4bd26a346836a8a8f21c86a8a0e28f36cbc86a8d520da8f21c24f3d47a8d42f9)
(br 128
(k 6 9 0x47a54a307f2d52abd16a12e9ba530b07ba7c6c29e6283983274ab1c2355e5a94f4385a94e6f16a5b9fd2b03)
(k 8 13 0x2072d1b497c34978a35b8a357a344a9461470d97ab44a90331d5a0dab7122af2ad7a548c723482ab423d2f358f2bd1569498e9549895aa457c0c4787557a5ebd0955595220a7f4bd5ac74b8a91053fa5ebd09a950fe25c939792ac760847a542551e25c8f31e5ea90bd4f69e9792f0bd488da8f3aaac0833acbc418933ecf4f20e23ea460aaf7cc2c6395a4bc9ed7d2a4a495aa42972f94c3439a4e54b1c94c0cda2ce15e7554c34256819b51b29918a34bc9794646c754f41b65f294acac94a7a1b53306d9ecac8b97c350310b4789ecac4f6570baf90b2629ea1b1b4ac5750d3c90d94d6e5ec74b84acac97b1c0de4d97c342364d4a8c797c2c2684acbe1a57d4f0fb2f63cf58218e436672f18e319433d10b31e5e4e49718f279ea3423e5a49d2d436663052506d2ad1f279ea55f2a7)))
(br 150
(k 8 12 0x9186b1483a1b29085639f30114e4358a2165a90b60a245a943294a89498b070c3949418fc3547590a09230d94830d522a5470d6282556b0315e6096ac70c13e6328daa602134a54a47f262405f283a3e174b08f1225a8912d63eab8585a9830141c5a98257c2d8e11e2155657c2df225229df242cc529ec212b0b3e6729116a29e8fa554e42c7ca9d4ac186cf48588b0b594aa44a5524e53f45a444588b4484f27a52a2d4ec1868c10ab45c2df24344f52260a9c27941ad8a0a54469ae0e7c86b0eaa706b53a95830b63cbc8fa161165a92947c9ca630b22d4e9123e22e16c1868c542c2bd0b48ca60612260a9c9896a2bcb514a98a9d222b43fa5ea760c2c428955ac058e3045795618eaf2ac4c64e31e4aa7489830b0ab42c05f305)
(br 129
(k 7 10 0x4349893792c2c2d64b0110d578c71b5522bca75aca411ab580a1c98847d834124af914e3fa3f3185853aa45051253ad65247c29e3663b0483a4694ad6029508f98a1f616af10b57a3ea7488c521b295a8a74c429e9e8fc2d8305)
(br 141
(k 8 12 0x16a60a9c8598a314950fa6292b3953844903394456a2544bc2c97a168fa7a10ba7a5e8fce52aa760c3499898a3c3e912af8598a10199a5c2027f4cadd8212b3914a44c2c4d93f2bc8f26e0a4f52b015aaf43052e2d51e2d55e25c82a5f390af53d2f52ad437a0a07e6b21a6f97b054e29c4aad602c715e60886a0c6b4b8c1444ae92e255830b0c1a7a5e25cc1858c18fc354e534594753686da6b1cbd8084c52f4788f51847c344456a539874d439b45195e4790d43a958aa9)
(k 8 12 0x638c14f5f2a731455926252a93e58b071263e54e15aa962c44304b547d2a29c8d304b551c042a4c17c83065e3055a4c498cbeba2d4c19eb1c8892f4f662bd15255925579259784058eaf2acc19ebe4f229c53ce4569010a736cc6baa920253ad40f937a9ce63e50263b052b0b12229d825a90b31424e1680b042ae1680ad57a1561f4a2cf54e9108153b05f2304b5404404fa5797a60a4c3e4fa5a90b60a9d8f05))))))
(br 99
(br 138
(br 70
(br 88
(k 8 13 0x23c35a8c0d75f52e4a38a4c4795a2f91b2bce225c93143479493e57e7b27e8dace4a6111e4a8e225c35ab65f5196624a568e2613dc2450c2ccb51e4b4a4a3d2ab50b323d4b25ca9929070ad30d249fa5633a5a42d2b84d7cbe0f6b52a52ac313f619252551b15309478bf5796f05f2a95f172a546fb0fe5487f598674ad1b3ed4619c714981c65a52e2f5f53ca8838d2e5a8dbfcaf92f2f35833ad4613da9c3096a618c31872d19e7616a42cb44fca8cbdf221e763e45fa599c518ba38c24d62bcc329c57ad49fa5f093d83da3c4467f092bdf62ab172e2a4d442461b192a63683)
(k 8 14 0x11b42acc889513095f48a9408f8bd3cffa89334b467afa9c2bd062cc8da0c7b08357a2d4e294ad08f92906a914b46d2b8c8adc6ca0d5d4b8592d426be4acf9a8a9cd72f16a14f4fd17286967f5995a0d6b354a1c53850a9c50a22b336822ce3410a7b3c456a24cad11ea11271154a54579f661888ccc546367d8d7173088f112af498af8fb52e2e8f256af8f9938afbed4b8babc999514b67613d36d44a98dbfc8da9657e564e4ad1c4afa461a15f5b7ccbd4ea324a3ecf6276a585268f2542517859178dacc84a9652c426bf3f838fb8d9ecfe061519425524a4e430c94186727185abc51883cfcf685c2526bf))
(br 84
(k 7 13 0x25e8728c1fce23aafc43ad44bcc3439465fa1430e62012c73accc4eac36092f80a5442cf90a549cbce24c5013e50a29cfb14ea38886190491284979f2714065a4047cc5d092d44bd2aa710250a02c3a69b41252a0de53a54e2294750ee7da556214e1fca31dd861bdf69560c3421c95182c33f89553ab43b847a0d7ebd)
(br 133
(k 8 12 0x2ac48a2260a9440922a709111ea19288b388c311671448892047b22c509414495423cf6459c54e2b45295b251c448a9cd72f14930d0a2952f1498da3c55abc488a1428852d51f2d2e8c12d61a25c0c28494f5f4b9fc84a3642a3d5ab12126090914ec12694a212ad061d7d82a53f93921a96ca65e3ec96a3645d2c30cb516e5a2d6135f0c322d5a5a909588e4212969ed6a7147a5458830a3c9756848982378c3474bcfb5289724437a556621421a6f3aa455612a42cb438af45282bce2615ece460c3526bf)
(br 140
(k 7 10 0x7f3e54a1fd5b4f16a5295aff099a2493528c33ed330d240a9d5aa311b14afb3f93b49afc24447ad43ee4e96a14ba53471182a58684b90229d12c111e610fba68f952a155ab1266498b52f506808a7c6c86ced2b5384497453af453ab4aa2825a8f999a24848c223d6ab110d4954a5ea4c418f9938ad3094695a9ce32f)
(k 8 13 0x952fc5695625aab4388b4aa245e8ab4a8a514a7b25a84aad7e93047ad4612e830a5cab56ac45094a444fb5694122c2d67a7b13d445663054a4455ac315afb4a8a0c1d171ecfb5f8255861f2a512b9ea54f629441a55f65d12b1ecc22948f255f6ad588a70d23e5221b4ca44a941b56a3e54a12cfb0f9259f75956a1c528a52857a3e47d9ed5abf22e92892a5cc27d9862575f5254eb1a89fc22cab38a021f22f6027153899a2457a4c4cd1223d26a51f61ec23a054ead519651124994f4120294a834b0ab22d124994f2f15a558599826f4994f4bd4e550fb1829fd2e8257d4120294a834b3d9fd2a2544aa9c3edf22be822bf01276f9504fe3050912afb12aa70974194e50c832ad2ab5a6917424a70e214e7b2ad2ab59697418cfe1854612f093d9f621556204969ecab53ab56327)))))
(br 132
(br 88
(k 8 13 0x1827323686a5c1ecba869fc2ae5a14d539ecab2ec9c609251c4c19693d304bb0b252608c14965aa914e20c714b90725ca94782569f9fcba38a5cc112e81a165349fcb64e7b4aad440c81c644ac9e9a1fc3d9f655c9c55aa60e5990b49c9389323e17257c89ec2d191072721693a5493a4d827d12742c7f4a90b0f67f4781e616f92550d4bab41ae567d9253ed0b49df21cd272f95f4bc5b46c1c48fafa5e49c2c499ad2e4bc2ea5b3f97e4bab56620e86a5685a36971264a854e5b0b7cc9c57c0cf68d)
(br 128
(k 6 9 0x156a9156a18b33f8ab938a72ac2fe5ab38591b26b274948dabf4d2172d54a549688105d3fa567ab516a25c8f284a9978a92857e42c60c9d2abd)
(k 8 13 0x2b6af2aca12a455a6a939529512b3692e3d95e5981b5463dd6d7e8d15f4b9f260ab22bead12e8d11aaf5191b4655b11655be48cb065e20b5106d4a8ad82cd453e367dc9c5452b46d524c64f2f9491746c7d8f67cc9c1ed2a46c2d4d717a88609a4f91ee4e7f07b2ccf99c85f1ec4b546b31f6f9938afcad1b4ba367aa71565796657446be47c92ebd538c12acb32d4d6284ad03fab52e49d7c2857a06d989cd5a5aa3c509354f5314892615a7529c93a3abe0a1d4989824d15a4b9662ce527f16a2bea72b4a998a3d2a2bca90e654ab45495a9711ef912ec11294aacc5e8a9358a92ccf23052a930bd2b48d11a9724eae95a9e9b66225a6d1f48d5984d0fb3d60899a3c5497a5686b469e5f2a79785694254d1d3708d2568eb306197859c94f94bc3e543379ca4d7f0b)))
(br 129
(k 8 14 0x28ca79fe6b152414a3578915f8b330c28e363dabc14b51a36a2ff53ca42be6b1ecff2be5a8da1a54454a972d304609514b54aff10629cb53dabe321513e65b174342bdf21532d528bf60c666650d2729a1765a9114e338b33ea5a4ee1aa90837f88357ad652b125a29496a9a5eaa4b503da966ec18c82fd526b8b85eaa49bc652729e93a8f2d8dc041632d7c8795448ba4f2d5984052ab312a5489560a4ca88f21ee5a49892d4458a0b2d599febe1ec8ba4c48860d1d27052c55e1fc214a19c9828ba4d7f0b)
(br 133
(k 7 13 0x7913d96a6e9516a60c144366ea3a2eb10ab94e6f598895587b116574f6b3a5947304b3828ab58abc5a8b52a54e29c5394c429525a9ad5623d8626f39405160859e912ab1869715d5a9eeb629d390a761aa662272954041245d9695223672a72d437c5c4e54f5d598972cc6b097538a7ae9ec2b4af3c94a8b60cbc45d4a4b98221491304f6244489ed2f45d66bf)
(k 8 11 0x57a9e7fa8c106c18ccbcbf911a78b57f91146a6a93cf42ba5e2cd394684665e46a465a25e6b464a492f2e94d2cd2b275a828dfe971feb354ca45a9823fd05444fe25b054464e0fa96a4486933ae896d1d51a6ad45294e2d52e1075d99b06321668d0b33069e5acb488860cec60d1e330d54ac425c30d2ea560882a5d6a2cc7b4284bad44bd539685fccd37aeb06322a67f2a6a703fc14953d8975884f4fe7b106bd9fad451897a383d962af4bd4e4f43eac49faa7053fb064e1374c6ca6d14e6188cd4cfb4d252a68bf3fea629e6194e7529f5397cb45faf55301)))))
(br 129
(br 90
(br 88
(k 7 13 0x8d21a306ba42529a69f41f58220d9e3d90d1974d448831ed1aa70890b6b78688945c224cfa2c051aa32021ed4e2865d41a5c92a5a304868737fcb4455251fc60a5a92db53625a979388720c455967f5bcfe822dd2712e9f96e7f8483fa6c3fa169387367a9c8691a3fc39b3cba41d0938a5c4390616cc30ba833fade52951464b440c952e4b428d0e1c52f297f8a5234424e30d12e1f47152cb4fea9)
(br 130
(k 6 9 0x1452242252210d57ce5830b12349d0d12740a1b0b9c844a0445a44c18cb3c459220cf53ce502c50575388b2559e31467d4c678cf4bc2d021614acb485c352329)
(br 81
(k 7 12 0xf657ca45654b94b3c19e8b2968d94b144659e1524e53b8ca2c9cabc53c262a2b42b54e5d19f6194a0422ce24092d4492d22c61117948af8aa054e2047f902ad08b8c96eacc352d67d0486a3e1197fc548cc7d4e4550d4b52708b225fe565031967b048c8af24694b3c62881b6d2d1a14e618f72950494d2e5b01)
(k 8 11 0xc519e33d013facc3f8afc051a24ab319e44a028b14a8385846a2c8162abc0f68d22d8a1bc9287322d258b925a7abccf85a9c56a822cc9bac90d1b4814491511b291418ad3c3695245bfc46582436835953836d7454cb4369528d80840a5c60902598a725d1719116b767a1c5982dd1b418a896b052908d8aa1a1ccff96d051224ec129f09089306168f88d8ad0493ca54e5847fa1ac125a2261a09722e86ff4362b41296585414b96e93a172967833e972516667d151515992d744dc9fc6e4abd141584b329d1a67cb60295))))
(br 96
(k 8 13 0xb133ca5a0a5fc2c98c5c1b49128d9e85851b3c58afe671926228c4dafe3214f3182c7c8c84dafd6249d174660206d829bc41926bf8585496ea31ec3e9055e951224b140a6c414b1ae9222fcdb0b8fcdc28d8682836947311471913736a5b055389125a56a8e2a2549a94f9ca5b052fe162f498a5a5b0872556623f314b54e5797e6d25aa3809191227d17ead0ae5f95f2d58c6c4c48da672d5899e25444ce42c5522f44594e6d5bcc63e146a725ab10a73d91651b3e324cc5ba32a30a99994a33d330b7a08b761a8d2b2d1419982a54f1951ab44aaf62aff1fe4163e186a92dc952fc459862b445a552610319246a0a554ea38a8a0a9caf23e9514f2be730529ea0afe1614f0516e85afc1eca58c88b5ba8d9e0cf47d46206671912f0b2946787325d862de129510b2de820afa4a83338c9f5630d)
(br 84
(br 88
(k 8 14 0x4d8b348ca41972959d14658f94d96709085a28858a94584852d5f5992f459282ccf92be8a216a3194244fc973e68aa8c94b0852cdd23928a71fcaf65ca6da0b265ca5310cb8b98653c644b925465290b62bc6d674520229e3232cc329e5230ca78dc5416e961fc978dc269a8d13665857c8c61966295474f8d8af08d4bafce6465290a35292f4b0855992f597fcb4948fa2bd1926238cb446c554e5348da7f4525225ce32d618af2528ad36130d)
(br 95
(k 7 13 0x11b1514a54b4ecd64ed4d4a509107178da34f90ad9292a2524da889da529598b0c51537b2a9e4c61a4949ccdd1717a619674f26e2ce9f0d3fc2c849861ce5a061d349729492a2eb33fc6d0b12e1ccda194fe454732fa8a99457519ad1a46c9726440a6d7b0105742c4b54a99418a530c9951851202a53e536c5)
(k 8 16 0x96b15152172910b94a2a810a3abe1642e520e2569fcaf3fe2a1fea72bd8b310811c4da3fcaf99896ce4ad1267132cff5125a1967f11aafa6c0430e3e294619b62a1f27f538a70b353861ab429292c6d0d5994253a362a809fc53bfe96872c28f88b1666f4992914b98a530b07fb0c4a51a61d2e63153f8732527f262a9c7c297318aa52ff539152be30e974d4b6029518615e5a4695a30e1a4251b22a84a36c311716652d3c5292ec38d81ad866d39cb4284a7c6e2a2624092950c5501a5a348d98a25d2357e2a206523148dc5529a5ab48fa52628b29871598c34fe11a6122ca589b4bb0c8faa21664ba36524ec9748c56d2e2aa714e618c352b15fea3)))
(br 81
(k 8 13 0x19e62a03094542e8da2566d22d1a56899a3e8ba1245e024fd4b1f32311653d344dc5e2a8d08d0c3418aab503450da1b65a4542c94b9ac2445e968b256a59b49c88b41d178a92b52e12814682975140c5429ccf40c255b29202a6a5a5292d0ae29cf66d6287b56845a122a27f8bc544b498c562e84b1445e2a2046d84c04a7a2e4194f91917a5a9d1a2128d4b5631b0a76288fa9c53916c5488a7a9c48a52a0a2e2a29eafc5441ac4a7256cf19e53ab44683dc1d2258b16130d)
(br 88
(k 7 10 0x1964d9dc8512529d1a234c24282864a53a350d3f82146146a040c28d40ca50d99c544292912f0d3b8934cca2a348540c241f419709a6c34ee26c4551a83196a708326c7b46c2424c31b2c7b849f50291)
(k 8 16 0x67a0262c25150264a59691a56a2c56a066622f15424da08b1ecda5729a8148ca46288d11b154b54ebd9153f8a70f6c517a96c2d231b049b1612424fe2173108d2b62b4199841996458f6c52730b48c340cf809f53231459c2d5a33cc5103155e89329c1256636984328e6314cf248930f6a7369c453a041b636399030146893224a733c3db145ea1a490da5ea363161a571944698a8148d149887b29ea228b0b4285697b0b15a50b3cc50c58d87ca6233d315ec2d02102ad949fc49d2b4094262898d152746e160f685ab6526d848f91163db3c8689b20e36424f6c50ae315253dca41f68a2ccbd4b636131a9c9e522634f86c2d230504b4681bd5f1d8968d5988d8098a498c511a4c9227f040b1522831313e5254569e94a1a9385884af48a8c584a668d102851266293f4357a15c6f40a4536bf))))))
(br 132
(br 87
(br 134
(k 8 12 0x11abf06146a8c11b6d5f8ad51a4c0c2bd204914d86d22d1a07b2a6960634dbe6675f3c894830c662aad2668d8b3a5891a5f191035f8aa3546a7029d1b2b4084c9029b08122cc28d08aa055a1ed1a799784dcbc4dccd2315b2b51b3c5484691e45ab4c224c49a3422d1a54cbc56867a2d1aa3388498f74b4e44fd1545a8cbf48b1425e5651d3f9189b998306671912fa696eb51194c6ea515152d69a28c731ec9738a350226c455224ba341748f3c91a48b14ee1f44d98a7114d99b0552b1)
(br 94
(k 7 11 0x26c26499a0536a70814db3cc519e52d2f8598a2be97a970b928ab1fc478fe49c2c40b3cc54194b45c95d14459f61273da0531a5d4c4f6c22a74b98c6d4e7924e306362972520c92a4c47953408c18da9e16041a449ba9a059e2458b051368d9178589fc552611e812368d2660223c8da348da458abf)
(br 124
(k 8 11 0x12b49493589f458a1420c821047d588c52c4e28d0cf29d1524638ac51a42c9194b95ac4fa414829d457e2e28d0593a9c414a393b3c26c913e94b49d2546ac6a6810a34695a15b4b3f8a5c14bf17e930ad3c891829d6161b5054f4a9a8c2365e3ecad51ccd4e32c20cfb998a59c68a8d12b3fa6648d2f1973329f0b0b72ba29f56252c97a669ea62830f25493107b29d433d36d841f5624ac4ad4f3352d1b4562a3c498549f56211e509b58aab)
(k 8 13 0xdac529c42eba52c5a91a56c54da790a708346c04da608ab2362aa311a2b47f1268d8a93d2fc4695b15306161f4b517e1b5468d8089b2347915a52c51529a5c551aa3538c10715ad3483a9a2669b609f424cbe8d58a04368a8a4e2fe6a4d616912d4fa2a293898d2e6aa34691549c85d2d5a0c63fa166d1368597e7d22a28d9e414bf85ab44069611785d2d7e296a7405468d408ad17e8d0ad235175f9053ac2c46c04409053e88ba8d1aa78dacc316a6858a722f01468c529d01046d36028bccc5b14e498ea6d9788d1662362f0b156c55f8750aba69827d23562a9))))
(br 96
(br 141
(k 7 10 0x15b17a830c35b93d93a5417b05254bf3fc2c4f64e548b72cc93a8c2567a7f8b84aadc972629e9fd7b0112a829359e8956187b42c5496e459273da167fa782a5464b9365ea717e5b8a326e2e2b50d5983f9f5525344d96f3d14d4345bcf4fe630b73f93d93cfd2ab1)
(k 8 12 0x136a9136bd19e53a2ca325e95a2e45d4629f2b2f41f56218d4ef902a6ab6f3f97f17998ad2f50133c26d2a54ac67e21649d622c50b8ba548587d5886d80aa433d0b3a8a79e8a349c3199f3358be49ea161d53d6792f80af66e7312e4acf9297173fa5e49e7a17f330fe3aa7b2785882c9c56946f967815a7f8bccc45e8298a9a9ec9d6222f3307f4acfc9f91799ab44fd2abd8aa0425ea39589e9fd2f9982dd469502063254a8e5ea716a1c55a0815bd2d3318cb6abe5bcfd2a7f8a857e7e952d456a8c8c9525f87d095afbe4ff335883eac48b038cbd5a5a9629711540899a2a8156a8d9f0d))
(br 134
(k 6 11 0x91266205474102365e9725e40a8e529e88ca04a6a44a088b46840a8c45a365e718aa9c12b8aa0546cf0cf22a679c516c515225f1912e952a69a03d8be67a362aa3254a929a5191a67a5ce2b1)
(k 8 13 0x25ea7314b12362ce4e7f040a9c4054e8b9392e51b3c368911c52a2b502204429027f8098a49c591b493a059e58840d64489034b4bc1666b46c0461946c516e4d9464bac5522cc48a6c4f5254a8b2a5f2535c0432e4e1ad2ecf5ecfc40a161468153851a059e223152529e8914462aa711541c7b1865f20eb73f92d25e1ce7e47cf52eb14a846c54919661468d8aa9c30cfe45946c50974689796ac55225c4ac5445502414398fe4bcf622a7093a9d160d68f4bb3d7b2b1564d9662dd273989ba973f4584f17c8f5193d22b2f0bd2564e7308f4bc1c51f4b8aa2c11e8d4a95208d8aa3d02a3538b6a5a9e91b23c808e2ab8aa2d8a1cc23e0e2fa8c17ce6950a3a6aa56217ca5a2c2c63645adc236958ab0c4597a9b22a2f840c550136a8c93a2221c954295a51accff17))))
(br 141
(br 128
(k 7 11 0x5348589a3e8a7a48a51f4b242cdb3d0a393a9a2c4278ff0b146454feb79ea54368519866da6a5aa915e5f8af9385acb65e4bd2d7f9272ba9903dc9e7ab59f898a5f4d06f9396e858fe2bd4f3d8bacc2cc9b3f90b4592e57915978aecf60a12eb527a7f0ff0b13faea2a49d153fadd2abd)
(br 133
(k 7 14 0x254bf07d4192a2554e2b497c6497cb692b317e458bf52d5e2c459afcff171324dd4b4147f2bd4e2bcad4d8632d52e2fcbe92e52ac55229e29cbf2de72889fc31a5d2a24489254415494d87d489394452a7f25e97598b52b49ba92a50a59ea2a950975a95a4a95e890a5978792963e4154b57a9d170d12f5389ea0b1f4b8794643cd2c53e73053f8418f34b15153c155ebd)
(k 8 14 0x8cbfc2f633051665497b1111715a52946c39a96e8cc3459a1a5ea4e434bd2544ab0d6e5490d0f661d26322cd0d2f4952ba2556a7d9ec0af49045cfcaea92555a8697b650a92cc9a27ab32b6924194b3ed2ac33fc548a93549e2223230d4b96bfd1115b155490525b1516e1f6233d5992f0feff08b5692a0fe6930e7b118b849e2a950b71fc9a9ee233d2329ca6a53c3dc467b052623ee332f5e897cc511012ac33fcf69e8fadc4e63f3511f51a0a16a613eca30e64b94645ccc308a6ab5471597c661aa705a97e26caf3ec661a444222b726e2f274a8544fb1124ea8d2453c6566232988519ce924fc570fe8ad24af4ce9b114b41fc9728e3221c7f5293328b114ac3552b1)))
(br 134
(k 8 14 0x2c55a42d2a9327aa70c26792b7d91957cee12b5f9ea6c568fb4aafc26d4a29f0b57d2af91f2a087c9fd52296955b8ad2968ca9c97a6c5694a3ed2aa999a2c2c4529fd865056a3e54116a52c643f97e97c2e96167a09f35f14a4a95f989f2a925e5f99f0b0895688b2056a52c6666970a93c8a71365894f571fc4d91733409192dc792c5124647dc2d2242c22c7953cbcbf56832a444665e8b529412174b2824da332f2c56aaf12a98a82295f22949514a9794e61a2f3114e5a85f4ed2b4114e61a2e102a75694af9af830d4b3908b30d4b31548fb1873f26222e4d1173fa0d2c20682b55b845a24919fe8fa5e8102ea9d021546314e4bd165d38ab42d4fb38a9632a3)
(k 7 13 0x12e45946598af24ea38b84fcfe14f5f27eb749d4695295f25d1669592725eaf25e8b2a293a8e2e7cab457a7a2be5e10b5a92753a5c8b4aaf42c4a707f2c4a74ac5c29d2af92e8c342c4acac5193642d2f4595228ca08b188c9d2b173e55a15e539e44fd368594193a542d4a94b93649d4e57cbd7a7312f4cc6196b2d286ad0c356aa67e0fea5a8c1fd3645cce2e266954bd7aff)))))))
(br 130
(br 99
(br 133
(br 151
(k 8 13 0xa515aa70fa56a5a850bd2b54f1513d1170d0934b67a951159ea4ebd116ad53b0486886abe5246e924e53d5447d8ca02b501bd26c194a92484908909d49d61c1d4230423c775889360bdc489821c49d9a4af52c6c3e8a53b8b5a48654ad4e14a774ac861a46c38885608b114a619085a9c62b6d8cd749681729725aa5b1a4f475245994b3b1f2091274a70d2d54a2d4ad5984b54a5e93a772b6b6126244ee13c6f1dc8fb6cb424d725dd236583d2e43250c10daa19e859c965a27aaf5a8af1f495126b923298a4a554e9570e6afaa2ababc92cb55a0f289a2c4c4da7c8ad4baac5393a7b27a8c850ce450a666251d51928a160a4d7b09)
(br 95
(k 7 10 0x932321832913a60c65ee2cc429ee361497bcac808a586d1e435d1664e66e2a2938185e94a2cd39428ab4ed1e4325055d1e2afb093b38614b4bd09d49c0e6e0da930b392cb43092ead08ca4b3949a745795612499233390c32549af68f09)
(br 87
(k 8 14 0x465311564c4c1378a717256c54c1abcac4845687b24d7250d5e564567707135808bd1f29d928bd09332a766222aa12e5319589d3ec992025cad47d0fa126b924a809f53a6f838b513aa10b59a89d215f2b9101ae9514e5097c9f67a4550714b2764a9ebe4908990f2a796cc55b2726280822d42388fb1924295c36ba139aec648a85d69cf481c354e48495cb64a2023e4fa7f212455723ea4ca75e824a5b47a4cab2025c81f5093bbe5314ae4a7b4e85ca3c809667d2728a98259a56715a92542492a741e50998a64426627c98214f138aa2c1d5164cacc4ae2a29c9d98b4d5b47)
(br 71
(k 8 12 0x4c5a72d2ba7d8ad2d5a7214243996a8dc5537131a39319bbdc90921989314f62a2b49d174d3142569b5f3270d34e89d588a3c851512761cb4f752834e928ca156a5dc294fe4053a3e51549d1d7a212f92aa8c8f730e93155682d49d379a73912d2f4a12e6732752e0f6f14e5696a3e5310459a73b7c89d10aad98c9507908f91f3378489da72a4cac98a0f4b8a890a72a527a34d3ab90fa4ea5ab10a14862a2a639cb6624550924a98cb5f2ad116849260f6b94053a1cd4ebd27a8a90183ad64f5f)
(k 8 13 0x3eb0c0a6c334d3ab912ab509da5b214c5a6ad09d5c94222a77182852855a8b0850b54b9171521a92c0ceab3083c95094e8793056612b271835d4954a9312e4896a4552a4e95a12ea52747d256952b65a24495274b318273508c11214650d60a9526a70839bc49d1d4a1823054a2149358cad074a8c11828b50892a0327598928c1454c27dd1c186133720e3e64b27568a89628089390a944b9622032d45461c8457526c152a545e9821154ab0516a110d4b54a4652d4e9422946322a939012552e7b5ea9c20f2d939159e84b64a286bb2140c9ec5490986855285292a8540d6ab3206939318a9272629ecac1cd7a81cde1224aa4cac50cee424942964b21079928791a54e49d87312629ea6f0996ab6be7f)))))
(br 105
(br 128
(k 7 10 0x8596c9455ad41f457a6447ad4f651c96bfd4f4fd572316a4e85795c4955e58a4ca7a5848d3aaf254a75584eabcbd7dc9c5aa4e13a5ad1d5e12a4e96b3d7f8fb2647d11eb513a4c9967e10ab50690fa7b4e87b42cb44e92a42c5453b069f1b)
(br 123
(k 7 10 0x2429d13a1873b8aa46950a7918a79dab422c53c0e764865f0d0a75583894eab1261c4b95ed2e5f19097c8523ad85a9ec93a583892a6f55c1c608ae4650914a8a90d60d3c5acfcd24fd620da484b1528a760d74529821b62b4f09322c8f5ec265f2b)
(k 8 12 0x1093065e951034955a2ac81ab4b5206c34a883a63271ff031f683c85729d15ea7852abe5e24c9894a7cabe7aa723224284c94fb5c829e6292cb52a4ac919f22154b1914a7c84eabcf63e50b253e884aaca712d92a1297568b92d4495729d0eea4886b04da4b60e950a74a9094bab65213a5a90aaf24a9316a272af3ec6c4ac2414e6718653b04854a8849b4855690912213a413dce4ad214fb2d9eac4538b10ba60a9d3a16a53a94bd3882bdf690939216629d5c8c1212b12e458d242c692fb0b5a4c1c4e9822c6122c5f64b5862746d53cc52a4644b587310fb34909276fb3d9867f12a215464bac44ac9dbecd258861a3caf9388ca6269a78af97a9d5b15)))
(br 140
(br 123
(k 8 13 0x4896a4291d012127110aaea422967284d4e5e29ca89fe57ad43eaab0991aac7f87b538ab1ed6a9b853b042f62a2f5834f14a4e96a285835d182454c1a79515a81f6a2b5126c1ae9c65f4b1823053a3045386145a941ee4629e2a2e4a72c54a60a76ba4f53910b2f6189487d9aabc81a7aff163aecbd6a4e4a88852f68a5465e9c939a6a944296ab3202389421fc6f5389d41b0494a5f15a7c6c528b94e85ca742fe6ec14c8b914a9113b390e25cc54c1a78c11b460ab4bd1162f4af3d8fe9d53847c54538995c8fe9d09a4ea2a24d82bd8487d29c8f0faab0feb310a8aa2d6b2b)
(br 138
(k 8 12 0x850937cb0430cfe22d4e5d0fe588b1ae87f15eb17d8499ec8b539b4588529c4fe0da7153ad422d4a29445a84fe425261749c96a7111640b054ebd08b24cfb30d4228602183091fe57becc32022fd834f418a695d5369e7b123ae850d7531a7a15725943dc8c3dd3c5d538b115e60942a711b52cfb93c04fe9d08f7da124e895c24c312e459c4294c25a987493f84acf6970da5e86357a3c4acf908f2f40897a04715ea2d4ead)
(k 8 12 0x5ece41ed5e50a742f4af4092288ad42bcbd3295a29542c11567d8c12f4a18dc242b4aeabd6a2b58248ca14e8c1182b5123304ae2e47f3d9869d81ca42569da764a15e7d5a8a5182a70fab51824e8c15aca60629c5297e294b33e9fc2467d5a9832908f2bd6a528af20cab91966494fb5fd1e361f4929829d0da81ab612b10a9d44fe4f4bd07f91e579f4b93d9675d5a85e93742d75820af5a9f44c96a14a6b24d0abd16a1ecfb9192346cfb3fa764301)))
(br 147
(k 8 12 0x305f61f63657e563edf30927a40c98abd5a2124bd82954983eec283ae5311422627b182c3569fd3b2920e275729885729c7f568ad24284cacfb055a74ad849f7311264255a484f93e92b96c968e2b45791e7d24c257094a95a498b3424f93e9fe7ab12562132b41c4853ab90fbb793a5392b242fb3fab6aa2b4609625092b569fc0fefb60840a9d5a5cbe67a1fca730c53d2b2d12a25460af54e2f49584a4e63150c19e9472c4931163c93d53cdaa7968a7a7b1530453c793054f2d4a94f4f4b115c4f55ea75a89ec54458f69ead4264953d916c10a52562a2949560a4d7a2bc9199491d843dc1c1ed5e29c2e9831537d3d3a186b504eabcbd5392a599ec4f4a5d3e2a8b09d2f4ca166af17b3f9e8619b44a9eca5116254bd41b069f1b1420f69d57becff01)
(k 8 13 0x539ee2949d24d627d1ee22d3a454f74957a24a7d9091f5069d58a8490a6e3e4fb16a29d7a4e9ee462f4528fa55e7a9b8529ee9e5314a2f4af4e9944eafe370124641e4249494cde0629eb13ee360f72346d077b8fb1f7078aab440ca796a2bd0356c254e4c4988989ec97a2d5aa78a8a890a30982a520eb50a797af602284ad1422151556c1c4555b310b5919230bda7cbe2b01094a9d822530311b4ad2fb49856b0d7b84551b9ea9e46d034555aa71f60a73dc8e2b0123629cf622df21bd865e9015abdcc612b48d5b0915b1514e5f93d41cbf4a915425214446156bdc3ee4701236819163d83dcad2140d1b539077b92180d4c809ee8a83ed5f0112645a853a3dd1556be48a90d7b8969830d2743d93288a554e809293dd1556b0cff35)))))
(br 105
(br 94
(br 90
(k 6 8 0x264a52551514a23c9555bdc18292c852a9d15642ca9c467a42cf78692720e60c2c55bdc38983158ca242756e5789523c4b4a9c9d1e15c7b9fa255624e0af274486f60d4c49ea611e7d9f9ed3701)
(k 8 15 0xab80a14225079c8f77ca44938f723e7c8b98ca768a232f70c555c2e7247e5a49c4ec0d0b405820e280aac97bfc5693a80ae44a8852757238836cc55a2b583458a88aae4c547c4892f7c8718a9831911548556484c14ec06ba8b0b949890ae53a2458a23c977b84ecb4c10da60c8602172971014e92290a3c26260d151b3f893cc50747adc908e25ca02af85a64404809fd0a4c49fc0445a7ea9a06809fd3a13196aa30b16e5ca740f685ce52d57b15221e461126545222e4c30b4044992a5c883a54b98f93109f9ed364a91e691fe8fae6029d90c946089285ccae630b1f3014ea3623c398b94e912af09957847c9d3f4ec064223c498952e53ab70892768a7fa6c0ae85d15124e856d1526af8abec4bd5a5c8fe24242a3c1e572af1313055a7f8589712a5c8918caadee0f3310b957a458b09))
(br 124
(k 8 13 0x2dca29226088aa3cdaa714e4ac42e572d61890c04fa40ac44283eac522b922a4247ba03213e858a02851077ba169196885a032d485151622c67b0936aac3dc61ac4a73065b0d22a4555e12596c2c429964c65af7233155597214ec11830b25a60bde1aa5101369722c612c527a86a324b6021829508f53e4f01242b945890ae498a328509598a1a49e032d17298a33036186d22a9cb14c10a7b061b2d13685851a0656af14f98a3303538a727a24e630b1824ecafa2c042e55e15f2780c8420345242b99d8b94055f157d9030955893f53d311f6032d276578a724e8f4bc3eabe164ecaf80c864a9d)
(br 129
(br 134
(k 7 12 0x7b86d2b4a58fc8453d1f538a723e5bb0d6214ec3528af29ea714e57ce58a9123e2465242c30e7e3de9f2d9887b8f761a162bcf74f3fc30e527bcfe7247e429d23e2b448a420879fca4da956186d47d4ec104396e57843a55373f948c18589fa2ca77b89194b4527f294863eb5)
(k 8 13 0x953142c44956a4c525589cc47d865b96a49562ff4a8b129caf0c35894e57a44b562cb429c5294eb58c84ad86b11622c5ff314a85aabc40a9d8a6d13f2bd72928a58c8a6ad45c9625356a2e54b218f85395f0914e1b495a055e9114e4dad58a7d085a06720af48ce5215c8b98f8b52bc579163156acb121244ba4c836c7d82a712145ae6320af4498a485729923e2e69ea714e2dcc54a848a2d72c3988951dc4aac45297210b4a55e7b3b9314aa444aad44c63f2192a7430e2a5a9822e62290860c2cc32c6124550918223715127233fd3c4862a22b4f3da16af0c194bfe321270949c455873f053ac50b0af49c568a1867f1bcaf29d3a5cd3c4ea1245986ff9892d0ff092d52192853987152d4c11822e56b2906d4e89d3052612a53cda9d96cc44588b5a8a6a629d92c863ead))
(br 134
(k 8 13 0x29e7285abd114044bc7c25e3e950589870123f194e895a9c295163bb0c14f2b9d9969d9c88fa545691f4aa9d82095cfce26093f88d744ad974b5abdc30ca7a9e62496020f742e6242c9f96e72c3136a74887f1b44fcb6c3608589827313f39c04314b19f8c52c50b83983395a90109780862ac523250b147cad60b0cee4ad0b47c8fc045594e52a44889114067eb512f94a02858cb12b018fb05172d1ee24c349272f85861172978f89f94b85bed255687fceca284f9dc7d3f0932be164fe02fb23e405f67727e809ee0b9348b949cbe1609ea53044fe4a978fa2d3a4bd1f23ec115f47e5647d36a727e41e162769fa5e3f251ee57d2f4fe5a4fcee1b4c10ee2ac493693a1dd82978fb0c24e7e4fe0207319d272f85bed2a19657cbd3f2769fc0414e47a548b97c2c95a76f7222a689560c7d6b21)
(br 74
(br 144
(k 8 12 0x569274ebdd1542c858ff58c2425d2785a2a0778ab0e7e24c7b926b90ad49c265f2b0cb5a8f742c85cb5870709356a92127270b149cfc9dbfe2a20e8f06d274ad49cbe16fb13a5a95f13a5292f2f1969692d4ec1e17250c329d3a162265566d1f692a74ee24a9d4988f4fc4fe4aff96c045c89d2ae4e0ad37aac2b54d304de9d0f72489d2e89d60a5c2b55649d3a2b57315618b50f25aaac1bd314fcf654d3f83a7429cb1488ad174cb4ea5e4a16349146539170109d5c974528da991723c94a2e465a752e2e4a3aa69d83c944edfe4eb06bb1f)
(k 7 11 0x2d52d0b558c5453a4e8da2a96ac29eb04274b540829e5ac53dc2dcab96c2d2242cc3608c316c2fa442fad44953a3e9fd633911f3de8a10b3d2169d9c89923ea723ec3968ab3052d2b42b4daa7162fb28ac38acc44c53d589311b4b115ac1498974543f95b312c45895ac10c19e9626d65898a3e5b09))
(k 7 10 0x12d1b47d25a4b5125c8f7053ae64f1f404fab5032b2e324653124c3ee5ecb1331f5c8c342d3f2aaff14d454c1ae87d2aa6961c7e0214b3b4b497b2d0b27e49d4a2e52f1f92a747da4a969153dc92c2cee4fc92cbd2614e49c977ba2b2f658b929ccb13f4e89d4bc963ead))))))
(br 123
(br 90
(br 134
(k 7 11 0x9120640d079690727f03619c4a5a06c10978fc0429ab1a8b1b4b8ad53c45a768981c442072d88b1433e06608adcad492bb4715a575833b90c2ca28c1132b322290a2eba22c48acc58b2cbd19657b069652c18e3e9b8cb95d142f4cb9ba57214b860cd41326092f5da3a9a2c68b2b1112c491a694d60cde0719)
(br 94
(k 7 10 0x4550b20f110ae5583fc452b3d11e20f2111655c7d1b1662251655c9ea6151559167197822507939f422a8f2ae9ea53dc0457838abd1e0e28f538970a5318a538a3d96264a529c448c6975987d111a8a24489155451e7155834d45150811feab59897679f45599e8a9c51719)
(k 8 11 0x2172b13a5c8fa44c04a693a1a4af214fb190fe8cab422d5a8087f42e0e50d0b22acb093d84b1968c165c2467865d864e19f4985c865695112485724855a628810f685ab485ae4c59589d07d41996971124ea9c2b476a30ad1f4f61f52e18b4d2b54e2b5468107d5aca5a68a32e62a14a6d2747d67a2e330320e2f8c142415cff111822ae22899e8a49c41c6524a9117f9027f5684a511484fa9ec9c5267b0b5c93549d072420f64bc1eba7d1324b8ab83851932572ad132d24e15c813fcf6022ba224529c6da6d08936cf4a8a4240caf539224f5510b64bd5f294b9f44c881b5844b04811c47d94ab632b3)))
(br 78
(br 98
(k 7 11 0x45c3456933032f50113581a628080a345c7e9b017cc545786d3e54e28c1467b958a37ca9cc350851d3c81a9c9d91981b0d2222c3da1a0f74f819f2a706d1bc51cfcbf81b0e63390aa9ec918183697a4ad8422d9e254f617a7c9a4fe1563dc8ccf3e6c2a1958bf07b519164a8419166f0ff538cb20d5e7b36c0c50be66309)
(br 63
(k 8 14 0x46501434951395f90157be45799632c65c2cee23228c8386afc98a42ad8197a990cb2bea6858959ed2a1427b20490ab60621a908a18ca027b5e93947c3dc9c4f0609434f3686f57cac56c0df2a70812c4953e55a4b4368bf4ad547c86d5ecf54224e85d841ed022b6539ed0b32cdaad10ab0937206a756be45f90342cf953a56620a19ed5a810cb56942589b4608539ec67b2d42bd8cc2424e4f8f84495b318193549d3f065c9cbf98c0d2ac31124192a1a602658a75e850cdca732d5a8b)
(k 8 13 0x3e49c860a5652304ad2e6132b25a0bf48c0c8b1232b9c8c194c3445a72608c184853ce509488b13068b190819b54e14296aad163e48b40d862fc2b4da2fd2b03122f984cc41dca722e1a182a78c85fa548b61823cbf4acc42697a45c6613210c3909f22f4f983921426564e5091968390995c86aa22c55837aad2a22ccb5cc24818ab4aa9e62186f912153af6024a5211394265641e43551167ca062ac55a5445926b912641afe133109122c4c94e33d172b9c891306525153998895a9cc390c361632c65a9c7710b41996538658a325c935cc24ee4dccb07b60a9cdb03186f919629d565741bcbe4b99e52c8448a630d10af95ca2c2e5265593219667a8467ae5161ec8b53af63255)))
(br 96
(k 8 13 0x418f67fa9cdb190da46586f90ee61821665819b54f0d10161865d7d4e26257602a714398a02c336851836c2d66992564ae1648d2747df2a711f3f9f2c39e8c30fe24ccb40cdaa71265998632c9353c2e1a950fe40d4628c7f4a893a9639caca5c34f914f4390b49c0cda296b30db0324ecb16681c2c5792936849b2c953e4fe0735397e9525c40a529385cac4093712e49b2d67198487ca06872cc9894394a163fa5586ad1265791b42d0d26e65c650159820526ad0fea115a50c661210239a4c39a24329123c90224f2b10244c64e72107b8ca02498931cd126d2a63fc73958953195307c9be9f2b3d889599fd4ebd)
(br 87
(k 8 14 0x5ea4c5e9f29c8a8af4f9a2a14869667c867d142cd7339544f95ea445697a404ad2f498a032d4290d0e24e572bd21a5cb15224d447be45c9f2c5145a49965cab438a0224572bd8a8659850d2da18596a10fa3888580846642855caf42e62ac5aea2c32e422332f0cb90c2e1a52521568245218595a4489b491227108b48a42b9243015ea6462890a2d5a204b95e890c3445ab43fa42bd146c53c90d18a42cf9569194044495b455ec54266324343291f1952c84da1170d116c548a9c2067cd2c93b2c204949b6067c9472a343151a1d4e430b5690b2cc2e44c6168156c0c4290b2e50221655916b948af63229c429212729ea44c6b91020a740d1440d5c94c8616102a71324a542cb3f8b910355cdb2938ab45c91e48b165709)
(k 8 13 0x2cd033e4508f92ce033527a5097280c9c2ccf92e8b32ba55a2ca7424db1907148822e72918cc348a91148501ae8558555f972854c83d9f2349b4915395b2fcab25a36cae124f50d14486a0f2d404bf21a7111b5f9fd862032d2035d2acb924296a6495c24afa9c3fb0e4e951492e62a22c939e44566225a7f349b54e11715214711314365a2157e7f6195b2b67f49c40cda1b4e20f99b9fc9bb3e4f2b16622d2b1b4bf81c6612ad20629cc3186bf868a730c458538bf61ce5230d21a29e6208d9b586bf48c0e5a2c4f92540eeab8f91b81b0c23d568b8a8ad44439cb495be49b8bf3fcb995c0e12c5)))))
(br 96
(br 129
(k 8 14 0x949b4bd1869d09d30e431f1158890b9096d94885ca48a93567d561227529137218fab44b48fa166d4a93714eff5e9293fc53a6d0b252af12658840c7cff53a166d568cb14e849869b1623fd1f61adc4863e5f99f0b4ecc430d4a5744dd29ae9fea714a44ad4da16b1f1325ac2c93022cca44903538f845d4dfea7112508810da8953b3d7a15e36a9cc306d53986a51628a9534d6170956833d465f9545fa3e9b14a576533705ab3d2e16b1f4db2c85820652a37f89128ca8aba6d8f8a31ec8b20c918a7c2d066d67a9d3b192324656a30ca52d46196ab7187352bb199488b4d458986b726e2249d4596f2102453a52cdebb198f95313a529354e56a29517192dd9e2772126f2926f394c422e724e56998d3e170d)
(br 141
(k 8 13 0x9d2b44189d2b456abd4f1914a2dc9b4ec048f92d045d763f0b80833cda2dd3a56d542fe12143099383fb0d6f3d95a5414ea11278fca511223099e90b49e022249ec65015a82ba2a85ad43fb0c85a2242d5f0956acc485398585a94a4ac2c85c84296170196829e770b16645a5c25c34a2e17010a5ae92f198f8892b4a519e404cf2c458ce56e9588844cb396a25012166794ead06553a02a557c342431f1f645b3eaa07f26cf7110a71fd2a29ccf1fd43099e888a9ccf2dca293716e225174f9cc2e1a117372ba4ba0c41c544b8834dcfe2255f0b1374d8a129516cf08b368fe1067325c4093a8494a8b14a849fca206d1fe7b09065274f6a5b78284894595c3f93d57a3e0e28b679eeb2a78c824e41a98f75915e53cfb4d9211fd4e6912e5784854e6545837a2c7f4da9602bd)
(br 132
(k 7 13 0x2654e4eaf4147271dc8b7c90b33cff12e4c45b8ff3d93a757aa113a49d291ff1512d93c2e6242c115afd5e56a31364ad6e22b2b3fcfc0f930cb11b6567fb78b10df0b1577c9fe6e24ccb94c9e7a951fe2532b3fa164b4909f357518cf1c4959fc4b8f967a528aa6e7e2269599e8a84d9275785a04486869aa17295790b13f3e67b370fe85a421361b52d3fcf5f29d15590ca64ead)
(k 8 12 0xf99ea542d4c359a427cab44b898a3280c9d3f4587d94e8908b53ab50157af41f33d4a84fdf72156822a2449d4e950af7d94ead5e9cc518619f75593824e4efb9f9554853195895285190ef017c8a72d44ad4e7f12b4fcfea29194056a975e9210ad285f33d4c44894b190a5908957c96f011f24495a12abd9887cc9e3209393a5ea7be6034545a74262954e87dc848587f6196ab356ca411944e968b518fb1873112d274bd45c067eff))))
(br 129
(br 90
(br 140
(k 8 13 0x14d11b4249d294ff196af36ac426e2c68f5d7f8444f75d2c52757ca42e4c51f55340891b14b948962184910fa36ac68a2cc52d36431f0b92752e3f86322c38a0d5e21ab959c2c94a162e5222e4ff9089d58c5429566538ad225464b83ea5c3e97a91848cb1eca3294205961c4409f4f6970812f4f691578cb2c448af4628fa9295a814e8890693e91311097318979488931529a9a16811461f52e7117a3ea4516cf)
(k 8 14 0x2231542c2de7eb1102cf2da2062a13a409ed9e204cf85ab4a1a2a25c8b12e7b678af85ae48a853a06e2237394a56233c33e5b090af9187b2c59f29b083fe5a9529a2e62a67a2e22c50915742465a246bac52e6c207d3da16a2a055a13329204b91024e94950d72ad90c7c8f89d678276122e62225562cf04ea2c9567b144e8b384c2e9e274518af3db144a9464e84ec9cc5348b91224ab149d27e4eca4f625562cf29e67c2e562744e8b1276431f2524ec2c589113db15361030919f1113a8599f2156c944456e2c47526f252de3e1ed110a395add9e0e258a6c9f99e47d3f61cd65229e2de7f5b23695b3c2bd534087b30d2258ca44ad29a384d9a67e9c89196c458a2bc4d8a5539662cd5f4f116cf23f29132568fe57844a64ad8fc86170d))
(br 78
(k 8 12 0x1294097b194c42063298a439126442cad10b36b16621b453e164d8cc244c8244f6c5131489194c6430b84885a4c7b2657ab9098c24fe426420ad98a330940822662992628c98a4653193c24dacb13626d223f92b2e64da571949d4f47d460653164f314857a42ca30e6cb21a5095a4ad1f49d31424206621154220d3d8a7b36a9c508247354358a7b1f29b488cf47d46294cf2871f90951216678949ed43090c541855314f63e47b4da44678a750a8c26c7d2b6163e53150e3f2140898b14232c541936914857b25)
(k 8 15 0x4a494c7d31053e16126a7589b4cb1910b0facf8da53252e48590b49495899a3a4b1f908a2a431f1394c68e9285cce69f0b48c3442e1a42ce60b9428db1f9084c617452e447d21204c228b3147ca2d3cdaa78a81b450cdb2946c812e4f67cc544b926cf05ccc68e4d5311b42fe6345a7c2e12ad0b922522112b9496423e4a521b3114f86898a4484c85729315a1848c9b6122871f13256d1e42a7079a28da48a42898582174556a9c53a4248ae62a0daa711f85884ae4f6970793da4c494fa388a74488516e42913215ca2c929194e41ee3295c248b495729167af4948a38a7a7cc61a28c46531a791f11942d174f53a526d8a8bd28c459266d8484e6ba92ca4526562f63214a9199ebd92c6c0e28b1259c87d849ed7ab928e14b4f858a7a9d2596c3522c5)))
(br 87
(k 8 12 0x49c6d17c97454cf85ab4c522a67a161f6524f63619e1c54e7d5c89308d9b4b59a92790c2c4d926cf56acc2af0b3e8cf2273d4545867b2728ea7aa6a5aaf0b50885add7224e4f6af0b24ecf45452e161e54e8f2e414efb4acb726d029d568a11f4ad1424ac50ab51e6d12b4954229651989253ba758af909d8584da754e1369d678f94647cc2c2449b8d844e36918cb3cfa262929270b136cf08b4087f22a8b3c885cad5324a9ec6cc2a75684293a24d23150932324ad1b9ea44c60fa8b24d6ecf22a67a6217c9d0f6465063e8eecf4889d90c2d72136611e492852d3f3da4a5198a744d90654d6f3d88b18c93961a5ade7b4789b20c8993f929ee3619e8b24c91a9e13c611e6727b5ca458abd)
(k 6 11 0x12d444cb0cb92a7a05898b3f9ec4427b1593b2c85a2a24a975891128c8ac9d8b2d95a54658cb1fe1644493b2d4e2328b2b4a367acc5399e12f0b1164e90b4bb3e4a42d1513a244814bb3e32bd)))))))
(br 124
(br 138
(br 99
(br 86
(k 7 12 0x524b94cc49cbe3886b275728b08f85a6693a9227572c32161627b13a6b15e8b28e76a708d889422c50a425522127f2a490962554ec944ea4a2ae122ad4e4fd8618ca5a833f2832f0deaf45c4c5594e27516222a71428b3f86d0c63fa2c444db091429d478c11569d5f889274469528f125619167f9f8bf13f89a2c8993a2354ea357bec549091dd620f6970d28722c425623fa35830d)
(br 94
(k 8 13 0x2ab132e52510b979ef0d22693c0408d35d7cd38688b1ae021a680cbdef4f069a74a580857a228d0912751e2155f0b06d2154a3dc4ce02309ad3ad35c860bdc69975433d0af4886b4e8931063f9273b25e2e6766b0d6ab37826697a9e6b4eae497a267ba851622623cd69d7d86d3045494a7153c643da16359561ae661ac97bdd165386998497a6685a461a22f2125e0e32fa7bdc34e666b808ab24e45abc55916a78989e85d2154780c9c4293a1fc84559adf6891194e871549191b4929c50b4987122486a4a8ca16910e27da94f62848911246525489c556bf)
(br 78
(k 8 13 0x1a640abc8329c3ed5f131465394730d2284884a3626a111a17f4f7dae434e9e34eca8196540c91a090b34e4211a3f9a73d08f438ab58d3c51956bf50c945c817d1329e1689216b94890916469ae56229c83165830d0ba44a9e2848bafc8330c6b1ec8b10a57becfe284772e681994bf5483ec7b5883da2546af24f2d04da7c0da7010af4194e2bc85448f728cbf509721ee4ecd6a72acaf2fc5c9562e586539f781268b914e809744f4b15ca14206615cc94c152891892cb65e15e5d28cb193d2c998af93bec97a6692c2c194a1418b12864a1ad4d2bc51a854e1463ed0ed3235733b478939ee831f6bf041d5e8292cbc428ba539f692abe2719)
(k 8 13 0x26651e4e9d8a5abd3b97c647d86f15e7ba9cfb1428b142c18c8a144457ac42bcd358d3c24e7e24ca157afe4a8d09a5383065e7ba9ce22c54f122bf1625fa864a4bc2694b61a4b270f6559864bd174f80cb428488a24fe0d31166750c9414e897dc451a15e80a22891666986f45a84ba4ec889112bcba8908d338859ee6f2cc8b2ea852211688a72a12e41f67f88c04da1f6268fb899333ee02891139ca8424c6b3388d458c37b8b1445a6b942853c043f92625d8617516a160cf4464e29ca4ac087ba5a7710b34e72930e2af588225255798429f2d2be4aa9808a79a4931dc49916af2fd830d))))
(br 134
(br 96
(k 8 14 0x12f49916711664d8e28d12f44cf757a441a63fa9c3f9a61073f4da8cb2133519dc22d231f32a743ed1a3eca71264bccc7b9fc4d54ea334899d041c5361c51644d1b5f15e65cd612ad0fe3ec3bb0d46146fbb6845986a91f661a8c4cc7f5b87f51d2422c51bec7d9551a9325e6793d4acfecb09b53af68a29c53a2c53a5cf728d2216e4cd369d27a7f08ba56999a65d1c4fe771a62fd462664d1f73f3fa4c5387f5b9a6bd09b34e5e3fb2e129513a498fb52cfe29cc34b8c37b92345c458cb53cbc959498b9fda615f8fb0c1fe46fb07faf9a7175187129cad578970ee6129c2be77519171f13a49a96404cb9784994f4f1172f6991f4bd2e6f0ee4aa9253e9623e652567a7f09aa173d4650622c9356abe66a5)
(k 8 13 0x9b40922589729d09b28ebe9a9331f645a575740ab422ca3234ad3884e47136a3562c50a08919dcb6160a359a9c56d1a28d8a32d53092ba8484695262dce8229ca523ca90b948a023895aafa7a2e5e15620ca325cc62a566a709d9967f5492218b3f0c59d9dd46c30539729d0c59da8e824bd3f17351ced4f808652248cd34359c5228b8f848a9c9ac2656f70bd23451a741a447aa4b99d89d57a045394653d521e4979eea95e828d56539e416e9ea94a9c6824f54f0a713a4ac969f2307f28d414f64652667178084da9461a544e89d26e9e28c952767e7713a17284a348b94ea59794f21252c5cfe9325e4fcfecb0f246895a674d3693a0b2831c48952abd62d3))
(br 92
(k 8 13 0x5f9228d2564467a6d1225faf495a4a9d17e51ab48c88ca566d244bf46849afd7a28c28e7f254e88fa4b210a78ca8d5b030cb29c9da5e9ea568b3689108ca2d227114548516855e836a428b56897c64c32a288a025391f61a12c525625e8b8cab5464ad01212a09168d42c47e8229ca330c8fa2e02c514e61897c052109242d0517194ebdc0b152a151a0a14051147aac50a22a710a4491a47abca69f623d2f8c94d95a8ca7a568c850962854467aa53684452145a944adee4a8f7185112670142aac35836a2d097ba5caf5e93d40c9eaf4a78a7cce0211f214be3228649c86574d2562c67a116a38c89dccc45a8e02852d209547a7e51ced038086128e82127b2a3d3f90c953ad3)
(br 162
(k 8 14 0x234579a73d20269aac22cc33b90a22c6d5488f20454912559114051e4052b3dd026d08ca033349606256718486322309478b12fc45bdd028d578a7102af256979024051147aa40956194eb1958a72c63229f33809b41967953880a3c959f68157a35a6c50a77b8bf2bc97b4e4a3dc53cf447956d34481fd4f3d156d34a838a223dd56116f747abc25ea9478959c556d362af444d820fb90b4d1227f03929035047ba0681628478a757a4e2c69ed31062bc8b30e2653bdc44ceec18c849d332ecec2e912d30c329cbf9dbdc45e9a9292f215eeaf04dabe664fd4f92c0e029d)
(br 85
(k 7 10 0x24aa12ba2157a44d254eb148ca7a224489c480aa57a14f194e8a35686d06d45abc4d542a0897d36029d28261a8d8a14a4ecf50117a2154d4ec643686d579414053a0778fb0d0951b16faf7099c64a6cacda2233d0a19e8718c9b54a294c54649093f50c944ccd3014e835c9493c0450a32809b4404d64052b3312a44c857ad3)
(k 8 15 0xf7304409165f20626d5e7da9d132128f9f60c1848c3adcac69becbe1832b34cfb538f789a847b85197c7da9da6890fb1f65707dcfcfe2852251d7c3795f154918f9f733609ee2c4c13eda6951a6a08d34082d946f714695b4c44d5e7bc2542c51422fc90d2c4586f1fd3626d5e51d7c48d06062c4478fe23d46a169c947d91629450b4e4a8992128c4894ac1256f726651b4d4f1914e295365f89b579460c581b0c1955228d8a8b7b82dd164fd034dc848b858a6c95939fc5092aa31161fd4e4a8871164392a6f1168b9f67f4dccd8249c6d04d91e5b93da4a325a2ce699dccda701))))))
(br 98
(br 132
(br 105
(k 7 11 0x851ef1115e888af1fd6240d1a26caf2aca15ec944790a3c87915e6358855af4af0af5ca143c8ab2bd0acb8b82f5567917a214176c26d50a3e4e23c23e566d146558b957850dbd1e8588cf456c611c55e144559c52a4cc65cbc999464792311f3338d0411f333dca33c85d36847b2caf38cc5521fccb0ea498632626d46abd630d)
(k 8 13 0x2ad7a6117e55a26918ad9aa8481a4e88a0e2b4bf898ad2fe561572710b119ea1aa30711ef113e810e73ab8328aef751cdd5a08b10aab7ba853a2b4bd19e3f97e9d9284593347b2e1aa9123838bf11e5ca349d2b65615a6d2745693af72fe6206d479728d2744eab6261b457d72850859899610b5f9992ba5c5c8892b1567dcfc45a5698d5d0a4fcfb9c85095b2b11654cdb31a5c4c53906584511ee51a26a14e88344c855583d97450962855cc9e7a09b589f4bd2228d12b147274cebe4ce462bb652f6968f099cc57aab0b128d0ab926681a4640e9607b34a8d429d9284d94b459e489ab6a58da8d2a423d3a4689d2367261079aba66a5a267b94622c935689322d527111a11a773c85d1c4755489336ac61aaf))
(k 8 12 0x16251d1429d4628abf28e4a9d0bf9b93a2965fa764a2334d2f45fa74398b12fc813e97a202bf4ec968aa908ba1695559625188ba02929e4808a19ca5423e32a34e813baea3c404de97a766608f85ced11a294725548af2a42034592a7606d309eaad5e22cc34f54642d1323e89cd430cab28c618aa52a2e3e988a714eaf40c344c6262832b86857a2681047a274157a06618c881c6603454e832d1ea730c858cb10e83aae3e8cd7423eab88ac2a89071171f466ba7d1464786f4dd16ad057cce322ac8b8f91f44e729d15e4cc8b659410b69c6828b8f828d5665c7c4c6664dc65b4d4f2b17353c9d997618f85b4aa714c6568b9cc3552f7))
(br 134
(br 123
(k 8 12 0x1d495222a514ea331c568ad25499a96222b4a563c2c14a5eb4e564cca58c838abc1869738a9469a565a0b169a549a9311c430a26164ada6a59ca4457d1a859a6282af2830b1265eb4e564dc5797b3326e2bd7212eaf53cae3213134cea4a97458ab65a0bf1031f3fcd44cc57d06570b17ad39ca744ad2d32c9d2b66a0e2ab25eb12f5a70915e5395a0ad49853ce63f354e8378b33e865cd4d353cac9cc7d2a4cc618c33512f0e25390665cce335d04ba9e561273715e65ccc3e89753cae334523e29d3395ce54ac10cb3e8e25684e484a4d1f4ecd4ca1f4bd12d8895d42662ad3a84992e439c496a3c808650e2ab418651267123d31659bc4ac41997339c8b332d0126711969f4888ca8b2ba9ca5ac35284ae67355044cca730d633906d28c7f9589aa832b65c24a096598a021870729f3388cb52aa9)
(k 8 12 0x61a4a0c254a4c7f8ba94618930e67f8ba5422e31e5ec152891196c14aa9c25ec1528c14a8c1152a584f97a95624c4b10b14a97498c9427a6f10653cbd4a1fc6f4ab053b331113054a1255e94a9114ac1978750fe24b2f45d5ea5588b108f98962a91074793d3fa4427a7f95a0ec14ac2c5d4a5c953a14f234ac045e826ca92de5a5ea55822a4b94d5255789ab1c89abc3051765b4c28c9b5782a4713aabd5a4bcc15e87f1264f596d34accd4e09596e8e25a659fe66950ad3a926c713392abc3f87f99b4d620ad51cac99851963250b14b952759583ba7428e6aad89abd9f09))
(br 94
(br 146
(k 8 15 0xcf0ea53a3cab2743aab4468612756e4cd4b85ae4123215c921202bf5488094321106bf2bd3b030b99089387f2a55a276332112784cf54e17e578f242824cfa790a13fa4485b288f2fc5cabc2be4e15a3e9fcaf2fe8f653a8a12e53b2128e8983c8d75f9ea5e4dd475fc26160b9428a51f5532180b1c1372112b2d8390911e11e913a8fe951222465a286133d25a286132f25e284fe09748a3c5cabceb211725089ca845ba452a12f2f2bc509728f90a761612b2d15e4782ecfc5c90b49d071ccd28f4ec8602d3)
(k 8 11 0x4e92a57cf4909422be628c8bf80852c04954ec0c262958ba3223c50913214bc5591711f314ea5616215212429580b4c8495a46501548955388cabe8a2bca9425070a54895232d0b1910a54c051e1c50107d80aa42560e23d4f8c83ea1602d3558952851912a52c053af7055ab5194f54e11e57cf45095a4494f214bc8ba12bf858a12b4558a7a14fa4594f197b825cfaa9089458ab3ea140d685304fa3054e45a9602c7))
(k 7 11 0xea23d373fc2ca733cb12168fa669d0b91e64233d0b2c6122430b33c8583294f0948667375482fca3509632d216284b199c2467a3e52d5e47c4d8f6af3cc853b030b109d3cc2e5a2153d2064b84f4295275093a2d5e54a9c4cc8f93a161fd0b1ed0ab121696a061fca90de619563dc2eca9d90888cf49d12e9389749c7988a06b108b23ce64b9524e8286973d97458a5e739693781c2e12c7)))))
(br 90
(br 138
(br 92
(k 5 10 0x294950c743495206c31eda69d14b81a3428c953d8c70f66334e7a2cd1a850f7468d32367b11)
(br 82
(k 6 10 0x1fe5591ea927a2253f4f556b30f6bd434328658689d5eb042a4ac98292a6c469833586845a6d3b030973d91659892a2241ce27b30d1e4343daf43d9628544512c7)
(k 8 13 0x2f50d44a324d88197b1926e4a13697a75821369aa5f0d27449c662b88b26e5ebd18e23ea7a760615d2f0714596e69936955ec941372f5e88b40cc72f53ac120d641ecb14281c5164792b4f889111664d92f4a996889767a1822327fb0482b309560911449119e8c12cd371711b8891992c0d1a1968b0c14d95e11ac165c5cc7283034e897cd4819034dc949da5e117332bf2f4692f1664aa366ac186d147f838a34ab59a6a2747120e9aa558e304714f4254b322e5e9b8689a9ff2d4288108da3502b313ac714f26ce30d5784d92f3f2cc4ec5c9e9370d6588d054cbc7b4b91a25f2512e55a151e45c4291b2f4d9641a620d667a18e6b1ecab8392518c358ff3f4da557a21b414cc4e99e43546434f746cd463a972d4960709)))
(br 134
(br 129
(k 8 14 0x57c589eeaf2464844bbde76cf0977ba42acc7c8f91f9193b67a7e42c91d05350c1458849833551cdc9a90994cfee6650c16190b5043dbdc4eac55e33ca524a9aa5a67a467b26ac1538cf24667b145291f6092d6787b91cd5474f088bde5a4ec0f64595e5aa3276990f7969c4c19a8af29da62c4529c42be429925a9ab06160bdacc6c255070b08351a428b5ba243d98647caf1119fdd5621fd3f2bc9fca457532b0c7c28cf658c8c14b458fa9f25ac84c89ba76c137d7c60abc5298292c7e429b)
(k 8 12 0xbd17a264c157a5f0b2225e95e17b2f0b3a5abe160afae897529112be8b0b60c6c9692d38a22146b12345ea2238a248fa42566367b9f94f5641867a31e972d4864617b2108d9ce8a0e69529c3997a45a6cfb2d60b4c978a3a5854cbd4ba78d39e92312e609672f4d9810c1459674b26a4da5d5e4f43ea6c33e823288d2de7b1325e34ca932a9e1cc979e81f48d4bcbd366b0f660a9624a9b4ba557a4cc4dcfc69d2c4daa42a49b97a5d97091a6089968a39fcd4c534c69d74c208d4c8613898335314d3a58969099e84095671444c144cd52e0fa52c444b99ebd12e678cf32b2d52f7))
(br 150
(br 129
(k 8 11 0x4287d3a8a92564a5b9fc32c7b36abc2254e4b92acf20e155124fcaf4d87b26ce619f2753e360fe629b4954ea8c26e69c6d1248d1ba794f33e3212aa331e0f4b13a63885264fe1347d224309469b5799e2cca52763d87b1fd375f9b885d14448c14dca426d4a2a76d60a763e4cd4750ca5a8e9d31e0f2111922516a58996594f19e59d14a78cf8c926364643a90e315461f48912e51912953dd84539074a97422d12994e8599ad1b0895791ba79ed8ef7)
(br 99
(k 8 13 0x2c64e4eabc4794abd0b65788b5e9c4a9a4e919f44bca949e1225e576472714aa98dd3c8d8919fd09938970319654a8f0a542acc84a544bab62bd827d8583ec8c3e88b4a94ec169cf40f6bd216a60a9929f6421c47d264855995122d83190ab418834e8928be84aad2a2cc950f6859f44d6b7094b8858d6d31ee52a127b47c1c4f5538ca16698bd12342e7a90a96d3398ab1f455916a54288b2ac1bebe97c2c85c6d2e246a9c6e4e89)
(k 8 13 0xb70b75189b42d2f0910af713f39b4c23c9d33cc14b8c12247d578991b49d2244bcff34d827d6586b3dcc133c7ba250a8b20e6789741ccf9085199628d57071251d65e9b9f89da36a320e4bb0c8b20e54d4a9faac7f9564651ecb7b88f4fc4787f956870fa35a3e7f0769aa415e7b29cff3e8a927f2727eab0a925e7eff84854b2d4b24f1b1162a636574852a596ff0897f852d444be324f3fce223f412324f3fd52ab7bacc53ea6a5a5e90a265293f097a989b9fcbc5793f13a5591f534bc4c15e8f22c979092722697a98972ac97a6e7e7d089cfd1654c3fcfd2e2747f93a5612183534fc85a12a5a5430536448734ac85a62cc32c97598a725d16ff15e1ed4e9d14b278a51f52e33d1669833c973e904a089788a2467c65968f0fa4591223da61167d548459f4a538aadeebd)))
(br 146
(k 8 12 0x11927485a4f3d07d216a59e93b214444a8970973ec1c458f6a590af44458e5e8bd9184a91ec715e658479f57b2183b4c11ab9598479333d6393f33c6792ea920e9eacd9651c9709bada0e8f20e329373f0f633e1609ba9a5cc70974dcfe5e5d19e9ba0e33c468cf85a5e7a25cc79783d91b35247651372f9f9ac1eeb29a89a9ac7f9f89749c4b8ff4b0c7af94b3fcfeca955ec24848a9588a5c1e422548c89f9ee0e9705759a6eba254678af3d92e81172a2839aa451a04958489519eb9aed9c33e9e5763219eb983d2d1a106504fb071468b10653d073db1c1ee7e26e464850983a553a14ecf2cd070f69b12e7d09d4da9453c9bac93f84a557b03)
(k 8 14 0x91a0e848cf2da849b5ee33d0726c4251a2127b4ea8c4090748d3af78190727e8389b608950d64aa143da16c163c849191fac95341ccf42c7b90c0c9f9824c88f082429829711e60a740fa9722c7b60a9c5788f4bb3e2613634c9747a649b8974789755a144fd364b93a25d8ec13586b09b41cfe990fe8504bc4e6e63b052b0916625c9d1414be7e8f658506c234c97a9a6e63cfd1629c9514e23d2e7d0714792363a944ba6e2651e2553a63c24f64bc571ec4fd072ba142b8f7112ba7155bdd7b35)))))
(br 94
(br 99
(br 138
(k 8 11 0x8925492a4c0baa7449424aa2c3091b538a97d86b3eda61124ab4ca91c55615647bec44956a711989a4e8bb29a4254bf5082ea247b97ea1308254e2255a6ab429270d6931272fa2c2c912499167f08b1bc8f4a9eed34e88f08f84bdc55afd53410a72a4d64641bd7ea98d917494549192a6966b4982ac64714588506d988d22154a7117e8494aa955cbc2157e55855182892554e2e4a7a547f1413ed124a86b0de955cb4d3a13a4a8954bd174f0c32526a93bed4a7b)
(k 8 14 0x14734d0924269b043ee423a94aa920607d55bdd520f6f76091708514ec135d2c60a2c5794e7b10aab26245c99839830b08f699521ac7b1565742d0afb90855c1c5591647a5e274953dd3445931858953da64275162169722cfa5090b4ab06133517e2fd521f4b90b95fabc358ba24c6b5ca940975c975a69d0fa236699f52e52aa64224c3ea5c992844c942bf20e9797ea90f62fc55cbd529d84c945086b152f73e91211353b0436982a1274418fa5faa4ea174751f41acfa97109104ea9d92855a24548929ad567d428850de42d264594ec11165390b848a722caa69a752a0a9929ac2657f0b12542952ab07520751a7a4a7b035a16894288cc6d2760a2d4b2d))
(br 96
(k 8 14 0xa70d34bbfc2ca7d459424b92124289a5f5553c6c9d2422cc9725e9b274ba26c5b9664dc6c4b92f4dbfc9d35a144d93aa511340d4e4253a26c90b4dfe116b70fea72429b19ea792f485367d29636951ee40d093deae2dca726c4594e34d36659081fe669f9ad132545290b4ac0c9092ad31094b83f9ed4ef74ecd481826e5e6f998b70d2379f69b9092145cfe2bc4909b4a9ee7f25f338d93f48422c892669b909a41fd2a7ba668d1162133f4dcbdff1504d89b4f6be8d8a9093de6a1f49ac252a4552d12f8aa368b0af8abec4f535468834e92b090f75292f25e8b4ada4b64251522a848b3a5a54f73f91508d08b52a6e2b2f22a26d0b5396e9519669bde6629c9b1064d916a90693ed13150fb859a62ab035ba54858971fc8aa2c45516fb4da96430d)
(br 105
(k 8 12 0x1f4b926cab09b2ad0b09099a1557151312e423573338aa7427b335586f4e89d11e8b0695591f23c6f116694eccc3787b459fe2a035d4d1e851fe12951274551e1fd0910d1024e91f3554ccd2e11545a126d034cd5528485490a7d1522552e4650a6996ccd56f70a12a4ba0a97dc36aa1fc575168b9f69d4a87da744b91ea908f4fd1fa9d3425d07424fba99078592432c9b839093ecf62bc8f85a666a4cc55c5c9f8b726dfefb8a89928423e0e0d66911f0b4baa4478699f89f9ec5c8134de9b464d2970ab2b298a6cba1fd9707a98b94c50785a764b21)
(br 123
(k 8 12 0x458a581c6c9a8b94cd0b212224786d3888b42c54479322ad0b0911593853b2c8b9a869294458692954f21117150cb20e93a467b9aa2b093f81ec8b84cd4116a711709a6c551a1564d54e29cab45c548494e658a745852a2d572d62a74508e2aa8973e8559f50a0849b51eab22d8a2428f24c0fb5399aac8b5290925a90b3c90a961a07f4859e8b20e23d4a23d9e1fc1bea686ccd214bb2c23e1220e4b9f432d2e6910b090d2a59988590aae6a2aca729e8b294659563fc262aa9)
(k 8 11 0x25c5292e6f092a2a9b4b94a7f11b4351649b3c1bc4ea9536679ac2762a3689d528994b8850de7f24a84a5d36bf13620c9bb08a5a772545636277252163dcd57226d4f8692108b9fd071b106485270b22a4e88ac36664ee429b5f84ecd44fd524bd3f4ec9423d728525a09eb99a91b18b0dab8a9102549324ecd45ca5a8590c4c23d3a1fd3211a9d13a6d8a84c91a6125e8587f2169fc0cca9d92892c6cb942892a7496a4a8d25a92a368562afe12af)))))
(br 98
(br 105
(k 8 12 0x10912a0ab4a942c329ab13685197c5395e519b51a2545d23e0fec34aa8ccb4ec540f29b589092469d14f969b44693a368b12349d3fc554e28a424a72132d36ac55f0308d07b40e9e4da541b51a26ca74ac8e120dab115e5394627645a9ca336a342ac61a8cee4da562a2bcf727f030531de967bcb4a688b4383d9dc9b4a91f7b88fa2c22c61a09dd47154ec3430cee8c83bc354655c2762a23c9d9a8f74fe5b3304ccfe5aa3838c31264786f29cc34a8c343d2c23ca734899a3e7721d86a314e51886abd26b114623f350fb3f55884aac1a666cb47bdcdaa9)
(br 123
(k 8 12 0x7b1963da348aa5a4248da8b1546a2c4684ed4e459866d2368d8a84c98629e6d5397f1b96a8c52a32848579ec11947c927ba6a46a79685351a3da9c98a6a9db0e2a9d1328485fa54619dca78d2294ee8b8a8538a6a3517154255e11681c7d0911a9a94b2d26a2e8a7206c329e8ba6c553b0d1034e91b0da30c8b52a74519166588394aa32126d55cfe5a20e28d9e52a3c5291529546ab15623cab5299e7d13330d4a9d0d60de8f65834ccc42c25562226b32c8fa0e5f91547ceeab619b66a1167f276a310e478a730e62849b4618991468b30e5aa513745b3e1aa9)
(k 8 13 0x85a7a46659b5150bf4e8cb2ac9d8393f6793f17f3536aa436846d9e8b2c26d4683da35254e8711b445b3d530d25a4e852a350b9989d125424f65299e8da28a107b84a3453d093da74da11a42c550914e09dd3cf665a9e2a28493849b56227485a4c9b5f88d0f69d23620cf614f419ed4e6d165968a7d2d1a2361a8b518a71867f2ca85abccf09b538a767a540daa74987f4dac430c32a94fe14e29e972d4359ea308693aa51b5062644552ac3518378ff0d0fe9d4dafd5303)))
(br 134
(br 78
(br 105
(k 8 12 0x9acb447d2e23f419fd144d65a2368fa5e8a0b74acb47525b35ba9245d52a0978f9dc8fa2ecb40e8a5d040c977bc7c9fa3e28cb157c6e8a4fd331f7452768189da66c38fa56434d23e0973ca7f4581881cdc5352f1f4fe420779fd2c26c8f9dd2f2196c94aca6a1039fd64ba2775915b9fa3f412768b9598fa7e9b15912b413dd3e4a4cd3f0a751c5c91a66cb27f0308b9f8b11b4a34ce9e1dc99a2cb77fcec22d464edee117334fe431fa6c549ea7631c25e3e8b9de8a45c2c4c32e8a3468a345cee2a22b3b1ff2d47d2a0aa959488ba3e7711f32e8a6518e4ccee47c3ecee1a4c345ceccb1510324d1f1456240d8695a6840e9e9fa1c859869511f8aa8c8fbde6ac1)
(k 8 14 0x2fe6a11552d57899ecee8d24a3b8999dd2e9b1234ccee1de2ab716e3aa4a136754b865af34d8aaa44a88b9a935968a94d5964d4b707dcfcfea91365f96e0b14dccd2e26cb7519dc30d5229457d4b2f4d91a2be7dccd6e8b8a88b12a16d16b742e36c10c18a857c84989822792f2d85841abc09955a16773acb552c71828fa2a4542952e8a9dc5ca2c24a2a2be124c983354688ad3484a2b35095454ee30d7e9712630c939d93565b0424cab32e664d532458bf32d86a554bdc518a3578a32657e116a32bc57982f714660afc22484ac4f7578831ad7f5f468a79625f94790abcc18592128c519dc4ed2a23ea345b053632c4a8cac3045b063e10645b069ea71061dd96af08fb04a590a6c294de84909608c12953245497618c31864864aa530536bf54826e4251abc22d3b90a3e22ca39f8775fb056f03))
(br 82
(k 8 14 0xbf9ac5492c84444712655e909358abdc4b8bf8193312657a06a3c9499908309c62ac70532fe5a42cfb12d3bb0c96c96421c5173ecc312f9695f258a8619474f092c7e429b14622a830fe9b28e4a61932bf29e5fb1c2fe4a4587f22d8615f4b186b124a4c986bfa28af26f2590996060459569d93b2c5975fb088b264ad8d634963619686b2ad7f3317e498995195645a2b4f29a4c97e2774d8a88b0ea9d91677132bf96b0deea914626ccb459ee2968b15e1fd365faa430d52f707f4693630cbf26d520fb5f936539fca34a8498c33ba549b45c54618a706d41abc9aa8c33d1a85a2e9e4d86b42c9b2657f031d89087f2be8aa90a354bdc5391690c0c16d331fd5e5190e30ca34a83f8c33ed4681ced3630c979f69b0ff3509b29cd28fa0657d7d1715328c32067b2a4484fe3d9270b12185a2d8ec1)
(br 96
(k 8 13 0x2764594b3ee2b3109b8d9ee819f452cfb8a88b12f4d97f3b8d9ef454244b8977ba2a819035988b0979d91715163034d86b3ec81a6c30dee81cec2349398a1281a2d535f051d2ca94991f1ec29d274b4edee1bc3b8a32cd268b29c3bb0e2a29c7d18653cc4a797f0981cd44b496cc42a4972fe23458d94f4c6070b11f619261268d23ec35184dc244ed367d0fe7fa3ec35886f24d4ed307f0fe5b8d877698514ca5fc6c2c4eed35484f6367f28c58b4c1dc9346a2c5194f4f4fec38a88ad9d2119e5fcc45fc2606b7)
(k 8 14 0x81c241c503848ab206b31672185b1c24aab29c22d56588b15393740cff0a78192f1f619b6422dc969262666f22cc38faacb129e8fa9c1268fa2cc35594f47d3f5885898634d3d4e6d8a84ba468b9dc99a2e9192353ce68aa4c4da9f0384b4c5fa422fe2a12e7724e121875f4fc36994af9669b1874f115afa9e6f28a90c7c22ccaa7b3c5164a4b45999f45a0a124c88fc54b323e972127f61afe0646cab4ec8b0c3424da679944549761a765589733d16771564c8ab4ed86bf7b8618ca30cee6d1865396247cff1bcd622cc3b987fa3eb14da5da6a9))))
(br 78
(br 99
(k 7 12 0x30d1b3ec8b266978a59ad5c5fcb45fc0c46cfb519253dabc51926458f653d2fab83dac65a28c929ed5f270afa08f612c8ba4c7b3ed62619fc3790e52d1b979032bcfb58858d3ca79ad26212534d2a10772c8d22e90b2d5589520d0310643a8586a91823d8ab2e6826188bbfd3f5884ce9aa08f6a324a91ac55e30cb15354148cf72833f29e7bcd65a1fcaf0af2e682619623dd3e06d3)
(k 8 14 0x12ad310a22ede3faaef717e97889a2d86c105fb04d39994d8d8659167dcc5514b541535fe5349da5e2febe7db04d3a2cfc277277d98629cfb30d52065a95372f0d250996c34588b13b284cb45b0dee2c4c30ff7d9869511f61a2da7211526590a07f45a8c4cd171f0a923516cb60851cfcff1fc51abc2c458b05360bb2155c7c5c8f21b53343a425884dac552cb69c5c468ee2fcda186504c35fcd6ae30c61ac4234c335936bf13665abc2a4953789b5fb06661ecb130e4215e812a2a088da6aa49517e6d1825b82fd1b4d54d5e362fcaf1122bc892fc6a29cc322c7716230d7ea9328774ad345063e9f94ba7858a6ebe20c9b5f84ab0c9fac5a62fc4d8533bac55f25a28af08b7ba34b7116248da49642d35c8c330453abcbf0f65f962459867f29a29cbf409168d2dc8f95e5fa6d4703))
(k 7 13 0x4691e7f9565c9b42cc9b2fd2d11661d348f8d9fe55aa42e6069095240d4e40ca69fe55aa586f712a30d2d058abcc328d065fa3552234999872111b177fb0446582494fb12ac35494f15645ccc58c5cfb11e4584ad3cfec336858a1445b042c50a889b42e87d9ecb14298216285444da630fb3d86d58911619fe7a40d494d453d160f645d3d4e1fd866d14e2558625516c124a1822e8fe9561aa65ac7))))))))))
(br 98
(br 126
(br 124
(br 105
(br 149
(k 8 13 0x2fcaf30c2e55ebd030d053144942255829f13e32c84a62715589d10aa713142aad3229c4bd3142aacaf5c9826f081b054e5f8a72de23c735fa840baa1478deb961842461c551e2128f5fa845cabd7b4713232c5594e99132b9988a8a8d692aab4ae4265465586f5cd2c2ad325cc14e217284cf43f93f4b1565c94f2f132bf508539cc9d206b960a4c6183de323de3a8540c9eb0c97a0a7b92f23af7414c24c47d9ea7d4e4fc9322aa12829889f2a32f3de3a852625051742b2d562549e9f4272958baad5e810995393750972264ab15e9fae54627c17b3784986a1024e72a39ba657f11206448f22e5691e4818f765c64a197f31308931fca32a2989e44e663053885fc66224444154f03296829ee29cf2cb0a73ca0aaf4093d4444fb2d4b22227d971517e4fc0d8217e7908abdd1e8b2bc539022fcf7479fd42a5)
(k 8 12 0x206bf2974f2972f1320c38297f3f81c751125252d15998791274128281126c1978ab10aa3065a9502651025e8c1529e42bcbd126ab448af0cb3c90a1e55eab40d062f0d0bf4997a8185f97b0942d039889da7f052168184c9275529681c169f315c89f084a168f26d7b4714fa59099e93d26e5e9322e42c532e48bb1e9e4bc2bccf0b18e55a6ea5c5e7a4da9424e1226d4b8ba0615e8f14a43926c71269d85afd4325296428abc7559157114f89b14acba78c353c274a72e69f0514a5393e2657f3781865ccc516de1976f2be6654440d16073d13e1573357a8c0fea5a793f4b206304a1a5afe2e2bc50af454d422857a8b2621bcc2172852bd022a6f724c22cc2a550aac20556204c12e52627cab14945a9542264b92857b4b141b794fa8892a4c5bd0252a9e2a99cee5f19))
(br 95
(br 99
(k 7 10 0xbd29498881c95175098293088c5d4a28eadaa57a305266b11245d4a1e4a31843092688c5d327b14a4c82864b4b04e8f2a192d1c455821e49d50cbc284f26093b3749c2c43a2212688cdd2f2230912688c5d1214a88a1c8ba129350826279276729344532ab)
(k 8 14 0x5053147c494de61956a1084cae8207755cc63e30c9baad42217311362650955cde222951110b5e933310acc957a529314ca6cc381aa42663e9588fa2f290b73e9061cd273781b04456b6959090821c656993052608acae8ec313293094c251595add4226250aac304a18b8a14ccdc4c987058f91326f1f0ab4c8a12a5861423098337156a984cae2213e9faaca11432b03ba95114c93954d3f61c7dee099308e260c5c52cbc1ce120f5324ad1760a4c425175b9370eeab4c8a3cad1761a869622ac3050c751161cac988b724d43251428cc5c1c4c3958a530d2b4ec7c2954b8b9333781a8c4ea0a45c4ace70903ad05114daa57a44509077978389ce574112aa114298a221bd11a0aa556af))
(br 130
(br 96
(k 8 12 0x2dc65a94638b724c63a4e81a966ea70a74de329901ccff2b5b8a520663a4d4e17249d8e22b4f57652a545845c6422e32c712ba5ca48c90307f17d265b9ce521cc5bc9e83374ca842be4e3289f2dc9393781a2aa505b94a8b27e4e1733d4a53781a9c9eaa294a663e27cb713a40e6ea51ee13e9d2e4a59393b4de06a72ae7b937a58930ee49a764e544a7cde06998ca0c538658a724e9ea59b863a84a5a4caf9784ea0c9ba6c4e98e5ca4c24e6e142655ca2e4e28284a7caf29f030a74e8a0a7cb727aa08e6939b88b27a935cc9e564a4b909b4cbdc1cd3e2e5294c89dca452ad73711db0a52196322bb735ee7ab945c9c4e89d9e8aecf652264a59bc0e3e6f)
(br 99
(k 7 10 0x17a4994b312062f49389855a4e824e4939dc4590644d2737af4478de41c0c29cde55a4e629914e1857232d5a0b929cf70324d322bc81a9d2522c1850337b2d4a24ccb2bd56810ad45865916814f837cdca3a0c33a2d7a0c28f21c22685984ce8b52830cdd3f0674088b52cbcb7c9d561bc85a648b14e459b49d24a4ece44f62642cab29e4e29e06790da2ac97c2d133989bc2cab93c2526a1)
(k 8 13 0x41a7cc329cab13e619560de41a9c4fe4aab40855c9e631f24aa0af42e902505253794e5588f91f459bd86a11321c45b985721dc93061a8a631f0e230e63033c92f15197a4c49aa2112a52dcc31f558b930cab08b0aa9955a4c4c87f9f8a6c9d3f8fadd42a3049cc6122f4b724e822750627c931cc44d2b849134ae829d378499c495a5e93d05564ed1f4ac1124ac9cde38cc57229c275362951626d4e832264592722ed620c9b8599614eb7ce65647d132dc95a7ce61539ec7c494f645937274ed2b819bc1172f119b7c9e824fd2792aad0212b0ba36c9e1232c93a9f0b4acdeb711622d1ea512bb79279291684aad42af)))
(br 85
(br 87
(k 8 12 0x89a168549c92a56899133dcde44d26712128aa4a4bc3792727899130b724e13279894495a631124a4bcf79592b24e263dc979ef0d42c49d2713988f788aa43de26be96e1533188a841f64e43499cae2e0f3279e91542c3cc365e4bc92c9d2b7b9271ef2b2ae93cf626812560815062651a4e4e141b1a4e5e28e3e284814bc5c942a39984bd0325037aa4429163ea064e2a4b78fa8195d04458813e87349c9d37ccdef19)
(br 99
(k 7 10 0x49c9b829d0a50cf64e793dc285028894b8b840c4ca30d651c664e42ca11526b17a50bdc42e2645e7a42dee8127a859ef119ba7c93893c4493899112225f9bcfc409592268ca06821bc8ca828129692212894648688989a7a8ca9341498852948ca8293212a0a257a1e48cbdc8b892bde32a0a044f66e275638ca4c7b8610c2f78ca95432f)
(k 8 13 0x2f51923f3104f94499378289bd7b412828c9198fa041659e8510a309a9cdc4c52597d2cb7d04dea10de4f92f4550944513a092f44e322169544c25485c4e4e8f10e9f2672f2233f222b091226e878cc7d1621292a3aa123e205421bd97310a69429b2c2659993155613112622865e23ec3a683791ecb1325363e65cc437a8421c6f23e67119bc6444d1912fbea8449e4a4266e89af4cb3784de3289d5c47b2d0224e5d57d9fcc413e47cdccb9994d4de4f1988d05eea901dd12b7a09270a9a0c5ca8a832f2624950d44c4cd26833f49830d453126e998959073329b2798c663e22c8fa648ba264cd172663eb75088b089309164c93c99a4e8f1325ad161844f8bc7c32972266655493d4ca7c7ba4e212b7c9c44e4ef74f84495b132628495b89cae7f410a98f9332671f7b830c995053ef793c6622a3)))
(br 80
(k 8 14 0x9f45cbc4fc4c196a53c90e4e81950e8b5cb045b94a2965e196b729626af126079304de4ca4e960f34b14a296972712652e8f2f24ea5c4d16087a5c5c1e4a5a3c4d96c718e23f635c82e6bf4747d8624f2b13a5cd2d6ea305eaa51e15ecb22d722968b14acb0a5a5cbd8e5041726f17d16c34ebdc4589ca4e6f4d92f44c4791644484a226f4dbdc424e64ad194bd1622d0e102889112ea6c194ae2b4bea3a811368c95b1126884a3b7d1192bdad112ea2dee9f54881a9c45853a2d72a5087254e63f85d458295113fa6c2e89b889cdee9f0f23f91339add821ee9f29627a6f85a4c9391742e9652cabc2e5e42c654f4a5c6485a2ead89832ae456a7c495192e91944cde88af492a3a8c88cd74c244e72a57ba2c8988f22dee22c45845985ee8f5291921d3ecb638c129c195165f0c1399fc29c3b95add4737)
(k 8 14 0x172a309d5e85194f474cb1c1bd3a5cabc43946294f231d034e916578a532dee40c30cf24595f4714643ccc51c7c65bde62a90a727d8e172b75189f10e7b9bd52610f74494e4c81f53eb9206939278f99e995187d0b689578a322caf09b9388799bdd5311088a3e65a2d0309b8888fb0d96f7548a713a7b89d539529f639133dc7b96c3da755e8113e29c9b0ba359ee43a7d020939b9d44dd47899ee43a055240c2063e28e069f24d3a1dc9304fae67a51c0c28e0649a7449a1d321528accc65bdc4f9163b9265793b272524e84fcf4a39bc0d4ac1))))))
(br 96
(br 82
(br 140
(k 8 13 0x8b26ca313622d96d3077519034dafc0935c9a657a2e2e136d329629e2a54a0c4192622a54a0d5e8b86843a8c35a4c4995e8b63cbc23e65d757234caf10ecb408ff09d5fcad521161f506b91529d1968181869996871172575d3c8fa930de25f5d3086f93a2d8f1d1a634caf408fb1ee5395e8122e1a1975d0de3f95efb126d31264cafd8e29c29e3e57cf4a304595e81a7840d3d4f05819ec7b97e102d3308cb2e4c713765c0c548a309d2cc1482a06068325e8f8a9c7e06d310e31cbaa14583f8591b516a1206830f7869054465681b4d4e17f2b4bc95c9df61163f82ad2d5d41974638a129699b2da687106a31a626e0663afe2e9f)
(br 130
(k 7 10 0x30a2d2ab9045a7d731119628e9fd762a24ccba582488b5cd753f2914d4f65645424d4e0bb154588aa2d975d19612b4f8a89f93bee521732745449a9c4990293a6662c709ec7d3710b4aa640f295205964f52b4fa9e524dcb90c73c840b2c9f9489f5ca9c40a666303)
(br 125
(k 7 11 0x1494fa3b1723a29e5fc765ac74344092b638a4b1cb98a91b17f2b194899465fcb5531104fb4ca313e8b8b89f13e8b6388b102791426595e950caa312d2bc793d8a121679458af51b1e4e1734f1429f13e4092a286931710250b1c3cc362a18e57a541951620d5f2f25e1953ea307551afd5329)
(k 8 11 0x1fe9545c4a6963fd2b030795393221d96525292272745b1c2e52a45830a2e2e252958181e54e4ca4c8892794a2d8f372068e8d2ac95231c5489d8189363c753243463a641fe664766f17808819a44de069911b418ca1d65aa98890d11727e3e86c0c5498e1272b0833493e9b126575070b81cdc3f90d13f17518a322a8ba4d8e1f445d8e1de1a4fa4c8693e8381d2e52bf2062d296a971b45422e3f03ac881274ff2e49f0d22853256d0b3dc7a9274b3cb1c4a97f038e9494545fc0e225a445b2c8da16958a132e2e22c45b2e1b4b1265092b65c544d9164f54e4f8995fc0e52d3))))
(br 76
(br 129
(k 8 13 0x9f4747911d8f99e4fa8c0ff88cdd46085cae6f294752aa109f4467a4b52925680c752a4dc4dcbe8f99e4aca47ac74444d6445069f51ad427e7a42c379fe4fca52ad30ff9586b20e3646c498b2a0c7d2ba6c224914f9ae6e23698a5b378591b1ac9320c54a6c359369f1319bc2e5246c989eaff31c41a763abf09bd763e2aab2cde224ecb911d419029d06f2fc4dd4c7f9ec48a7c458a13d93e5fddebb378c885adca723a3fc45dae3e53cbf85a566305)
(br 84
(k 7 12 0x3dc439ee9b10ea331c408f521e229f03d65e9b24c9f399133f837cbccf27d166383d5069f51bec1e5ee09288ccc2e8a9926231b3f84351788c6cf70871a65a88b1d0620c77034a0c77889eb670ff96a3e7a86b0ff1b889d546bf)
(br 99
(k 7 12 0x1465f9ec8b17e830b54590651c9c5197e414de28ca77f90d15d69cc676082cddf62e4a7959cc82c9e226911b3dc699277d97f47444ff519dc29c8310b4a90b466ba6f828736997e930ffa4a323fe623fe823fd5d0933fe3a85a56521fc875749ba0c46d2b3b9069b90ea328eaea2cc229c3fa8e85a2c931f625a8e4e51d0528f2f44c34d0e1bc9f9bcac9386f20a9f9bbec4f497cacde4fc2ce6a1)
(k 8 15 0x2e4a3088ae5162e4e644546fb2328895d1cd368987a89ea267349e226ba49115cad43fcfe1748739839974b945a840ca7b2226b1dd46bf1024466e1ea814454ed3142968770e6930e67fa863a34c5c9ff0598851bfc34d2646cff509ce8212650d2c49a3e26f1d47c69c2d4273948a309ba8d427305c8e7375096b2788a540f25a9425fc6c2d5023ed2b273f8b52fcfb09323aa19b8a111f27afdfe28572955189d3d43d4935187aa7cb993bec32972a10a13d6962844aa27113d64eb54585ca547fa7c22cd2888a33b93c1fe9f1dc7fa54818ea226169c5c8d8f51dd11519ee1fc3d53e73041c453ea316e24d4616e49a8e534b7d845946f50d32907aa7d47115a888bdc0d29f8887ad06ba3d4931dc4c4ef29a5a8d7f0d))))
(br 91
(k 8 12 0x57becbf2d4a10b54594628d7f030b55187316b035fa7c7da544f91f12aaf12b035a849d2aaf7da045f8bf4a895146ff0b55184ead5166916a52e32818b91912aa5ad416b494493a4aafe071d16a898b5518735f8814a89f0fb5188dad5166916a7da062e102b52fe1a1421a56aa314226e912253e4aafe07111129489d116125c8aba97298e85cabe16464489124092a53ca44e8a139c24518e645902b94f8b912a5cca42e6622544a9744fa065222c9f20632a7081948a74dc48a7c818cad60705)
(br 103
(k 7 10 0x11109b88afc2bd6a4f49f95f2f7d88b27c7da540e69f5a8899cdf6812a6230d13e4e8ea27d0214b40ca45192b115a8a32229f24d7e27c41a9c378418b76d4f5028b08194840a9c419728b93c645c8952168153cc60b03)
(br 130
(k 8 12 0x24e7b092b24dd3d408b7cde22fb1278486d3489340cc450aba40c6445465d2d5d948af4b493b2e124645093a2858f0914b21253d5ce7291124a942b9498b914f5759647ce63ecb0ae62b290b9578d36592719409190cba5ca4969967bc25fe24440a24a7aaf29036a841d6de9539a4f09116489122d4939bd2a1558abed02b988cacaca228c8815c89317319ae820495a7cc498ae49b973291424889340c654e2ba2565d4a92b4f503290a71162da0c6b40c656b03)
(br 136
(k 8 12 0x2065d2a481a26439ee810b2369522127308b9bc9c2eaa626024cba7395cdd2a31deea10ea09b9bd247548895c2495ae52a0832b4d34913d818e6b90b639a4e81c6502b50813f96f8d840ad67e2de81638b78a98dcdc969533f898af112c7167959cc57a362258f154a8489136f065448d3150999d506a951bec408adac90d7b820cd28945546d30694492a8a8952243aa46060871a692a121a136923aa44848fb3aa54e604ccc31b3aa0d52bf)
(k 8 12 0x45d0307fa8da628c7322f035f8870e6bf5096b4917e206bf488915a839afd435d039a9da65f8af1cdf6950875085d28df65faa43590e1039ea9da60832e55e659945799719119a490d659ac957d895c544f1cc69c7c4aabd035aa047f8499488324e12425295091224cff0933fcb2a11f65fa26920e6fb0e6d30e6bf4a8a13ecbf548bf17e5a839a1c89a0c8b50974698a95f96b591a6898d65189d1cd7e9307f256a5a6e7b26d6a2747328ca95f898a74a4a85a6ff348a74cc43c5d030a249d338cbec94a32d314b958f52267babd038cad5031d)))))))
(br 84
(br 82
(br 140
(k 8 14 0x9b27c80a267f12f6793e8b31caf10132a8c0ce65b0c9f4cd164bcc327e36819135788b26488996c37b8329ff114049151a0c8087ba0445c7caf1ee8fbb899bdc519ee8f1467bc7cafa98a331caf1166393195bde3a1eeff1ef1f618c72bc5ca4af723e47cf74583ba2c8361cc415f4d8b8bda4c065eab0a2308819ad3261a26435034183b91ea31867b8c38da0d222671b25a7b89f8dcdc55987131ee264c38da0e222069b20c41aac35b1c9991740d1b92a3e02bf)
(k 8 12 0x24a19517311177a88fccc9ca531732c04639ee99a2e45c448693314732a2d259f92522d7a1ef3345cc322e958c39fa2e232d25299a2e475296184cc748b8832ad3261ca4ea2530392834a3a5ea6432c5c9fa065ec966e17a99206c310361863a069fca5327510354e16b8c965a4fcf716b4ae7e7b8755ae37690fa3f9134350642cc73acb622bf1962265fcb415f458ba920eac796c749f83aafe5a2bcf252c6595f1714628caf9797f3f32ca60225217f3f9582fe932b19e0cb654fcde376921a31d0e226260c39f9941967e404c7a7a7d46146755fcb622fb))
(br 103
(k 8 11 0x8c90932e1b4147422ca340d3216c8b40ccb40ca440d1e4f886a1d862541a61af745845c6446e2680cfc464d30d0d2282329131b2368b9fcdd471108b8d95e46c4be02bd4a48dc461a424bd1264351b40ca422e364aa27119fbec0857ba6c3f93610142c6d0335a8d321013fc176027f8d919405ee9b5e8f70999cd3f1b10b7b839a7c691d6370d1f6264871864907d3ece60e546758dcfc0c398d3d3f8dc0e22bf)
(br 68
(k 8 15 0x1091173114228df65fca420e327da04899ee508a3099994b951a273f7d87d9d48326d7f1112b1ff3f84a621970915ea09c4a10579c4a332d3752e13319484591357949256cb7bc6529408af22c8d8fb579171323a8c96a4747da0bdc49d1b11b9ba4ef7a0a662bc5fa6f1b8b8f74cc8b256a9c266228c3ed2a5fabcf7ad843c7428e668f9ee9f282579f9d47d84fa7efb8d95b2273f8487dc6d09638bf22e498df135790d4fd0927f337b8713dc9515e9fc4d165d88aac89811b9bd06132f1414451965bdc1bc8f27e821fc8f27e131350898a2f19116579197bc4442d5e7b92f23657c4c8ebde334113744e828891112b7ba2741ad8978c72bd5b42e274198c2556057d6e8309445f626244c83a09bcfb01ef374d9566f9991b2be2e7dc44445314fd368986741c257ebd)
(k 8 13 0x10149bec5fcc4c3093808639bc47d7f25424c398aac8c94b4bd137da0453a129f9863dcc350913146c37d90b27c9690b27dee612570930c3ea5a8ba12618c32669f7dcfd571117e4bd133dcbf50884aacfb28ebf80884986ab3ee224bc859861ff1b31e5e31e26a111989a5eab232929478491b61afe62bd101145564042e88343c64fb2028c9297db0c4fe0215e7f9252e65f1994aad0230c1a4519f8254872858645cfe62ab23626341558951314290ea161afc27cab9f92b30d2a30c9f5190b27cc35fbee224444598649e8227cc350626116ab27cc30ab93d05ee0818da0c50a6280a82ab97c6437857c6626fb25e245865268250547808852829188afd7b15))))
(br 92
(br 105
(br 94
(k 7 13 0x1bc2fa843dc8ccbccea5052cad2f37b1c04f4550328b0e62808813fc8aa54456561ed158ccbc8abdd424bc4ec151106b97897a2def1952a3c3790b262acc752a2760a46492a133197a4c1868f24ea250a1219d2b22413e969c9598aa3c9398880a544664a849868f429334ac9b9ee8f20a295ef1f20288a573f1372863247d5951c9398cbd16ab202989194c65e4c60aaf)
(k 8 11 0xb540c7498c151112a456222548921480cfc88c55031711622ca7454f2255152256a2d6230d086a8e2211653c0e0a4451725481a9c10f158ba06a140b0c88a6223e064c58e20a63a07312064fd8f1144a645089328c23d428b0dec39884a89f97d16a10cb40c6445517118b8206a224ccb989e41968123e6144517198688b1311ad0545a3c23d16a781823e57050f3510f2810da24cf2a10cb4088b21d431914e21c8b5090d4750b117154988b6588f81cc427f1545c458ea5))
(br 90
(k 7 13 0x101444454891128acae22950af4461a22c4aabe2e81095c14959f7114a845c5d032ad02c323e358818e835a3e813fe0a25695204fb4146b47e220af94a048d895174819c8812564f11a690520a28482c0caf94a040a2585032b82c462a9f1027f8438d69f254c712aa32569ec1495bee220955198f1144a6432d167b95e4c89514e8b08c9cd029f88816d028ed2c444f64f88329c9ea329f40c1606cf)
(br 130
(k 8 13 0x232bd0c32dc932ae6250a224c511222ab4f85288f22c7fa5587311110f62f9ff314c94a117314453e8305f4c85f1ed86a181a8c22289558892444889537a4c1bc7328adc454de849f71124a455f61ed22814f89f33c22c98c953e1028b29f0b67a0e062049c82db3e32912929cc4429d262049345845d4c8aa4f2b378224e28b14781ced0b41957315eabc4594e12a6f2053e22d322744985f45a84538811469e445f69f8a8bd0f2814444992a408951e4379269d5e84e9bd33313d93128c24f11184de1244c5ee6150a2c409428c88b126a7989e54ac7)
(k 8 13 0x29511202216231713f88cacbd045c449951836c44992f44988899488cad16a563a8427c2253e5089f22d571120620688a0e1a992228690181847cc288c3556a5518112509753e45d5667c4433e228e90d15717a6a0446e264553129b2f112f755af55e2048b93140c44888f78ea648092f51e624be2abd17a8a8932264f83ca4ca79794f23b5d7ba2d4aa163c644fd324054a12b3f8888a88aa24369967f114f89f25445d3f27d4622b2b4ac444ac8927e4499f2f948894ad1388a044ae22466264648cc065ebd57894a049f8958ac449fa64143153794e22c44a555e224954faf40d6a79bd165189d22250a2ca34fa958efb))))
(br 128
(br 76
(k 7 12 0x222d318e475020eea312a7bb1e22ab13e237115e8954354624c8dc458ebf2528e9ea1431d3d50226cbf1365fa445fa071d3d622b504aafc3b95d207294457f0d5180a12fd049f93f11b9aac558ab222a33dafd8e2fd032f5a73105fc0c3b8777d84e9dd7f0d5188b3ec3ecee8caac24d562f479184f6bf63a9452d1b27d035f91117e8512a5191b5fc0d6acf)
(k 8 11 0x2fd269f33cb711533d0d7d9a6232cf5aa04434a37d886a7c952bd7e1465fa7da62051533d6b11206194444caa30f23292f4555f0d7d8a5a32a32bc9503b92d4fbed470d1860d6c351c0d7ea504ad2509465f6464498a09f70d46cf6af5f84de229fa62bf08d9ed7eaf69af4475112067e4e51d8a89508f61a8c61a3a30e22bf8191d20446dee5fc4436a3a254349b6222e67acc51540aad8e254bf40c53a1614e7955843c65961e4175eb3729efb0c28ac6516c752884cfc61a124451d455ee1ec3dc6c84a3c9d5fb4c4e5378c915116a59788f11d8a94a8b7b88b4e5094a87f23c9286d8ba12935fb1d7aa1))
(br 132
(br 76
(k 8 15 0x149285fe49a2221a934457ea31ea50871214a17f83de929f0a195a5622b51262fcb50bfb7bee22c7088ad42fe22a34a8d35e87724cbd2925ea858e049c343b8854fd255112b11558951270d545115f942a32224aad49b96a1ed7e1274126ea126e4ac4556285117db1e7e890bf519a613e7faacbf34d2a12d24cf54a556574f54a57ea3868a9cbd0b4dd1b3fd7a49c77284934a417d565f8a39270ba4c145f8bf3dc39aa64fa55562beab2fe171107b4ae8e1eeb634cbf85af58f311465a97acf)
(k 8 13 0x9f33c6199e8b8bf0d63f9ee67ad4d34fc44222b52be7e28caf9896e67888ad4579a73133d3f05089cc4cf2161bc8349d3a20e370527e67bec3792646cf6bf5792b2bc82a5e7f92b5f899a16bf4f90b4351b57cc5a6bd0f752d2782861c151d4467e1fea31113fd46ab3d90512b111052eabc888ab829a7314f844e233f8b8ad2226d0cb3fc9382a233109582851c933fcd23fe7f052a61a49f9fc44da1274c6234944aad8e2827fcfc7f905498f78895b51c459270b98824e8288c4c4451655bdc498fb39afd12c725698b4d7aa1))
(br 136
(br 76
(br 99
(k 7 10 0x16a8b25615c5f1ce26ab0ab28ede9cbec236694756a4dd5610a8eafe5616a5f9fdf67b0a35388b1ee0a216bd509a613f290ffa0d1cf71ee4a8f7afc2d56217031473dd563d8932ac7b85a157f3110346d7e7d8bf3d853ce5a651855a0b274583da8c8b2ac38a6e53b4cc2a5)
(k 8 14 0x27f0d40c4a89bc660686a0ca10854e67ea488da7e574a93f3d42369f9b9ea850f59f96b7bce61a12b2b2924f92b1b0ff959c4224ae4fcde06bf03090b3f4f89fce44e67e8b1399fa7e1a0c2a5096abf3349e573124e4289595672224a530cfd2aab11b3dd2a23a958185dcd27ac34811032ae3a950c32ae92073949561cc7f47e37494f87aa8cf710338a2e1a44d053dd0223e81c752a7b9f846eb2950d228dea9f2b29ca2c2fe330367ad4a493d292a323ebf102a58b8a714a5a94f052fe0630c8fa7c3fd86a509f9bbdc9ca068d847a952242afd7ad3))
(k 8 12 0x20a7ba044e60a7b97eaf0595f9eed328c3ec613488b3ed561a58627ca52ad2914a22cfb55ce55e4a493827ce73f9ca2a695aa54408694a82aca59ca54bf578a514b152fda61866d454488ab9ca5547170a730c4fad60a27c57964955f91d20a98a321b66e6917ec351c0c449379c89fa2af74588cbdc39a2a44a329cafd22bd0f72fcd23dcbf44822cd3053d48297efb8a88b0934aa9e6222e7da244c51d1f6698aa54504fb398498a90a810d24f5138b93f7d9b556273151ee5fa257a184499969f06d34d1e498fea71298a8d39cbec829134164e226829ee3ee163dd3e6d137a1a2e619ca2d4ac7))
(k 8 13 0x475052648120a4c8d32bcf7409ec34d03310694c4f52e91332ca782c54369024e515185a6a50d34084590230b4d4b1707f89f9eb4d4a30c9f2944f96b4b94a3a47499518a51325293e61ca452c757e187154c4a5186a3065a2ca75285d4fabe0b030ff0d2ab06d53a4d318293120b151419892f1f7055062aab409371027f97d3221c8e93e7f11ea70794ca4a53a4c4bcdaab25e829ee4749f4bc5fa48d34564a2bd2f27e26414f75947bc7447cbc9f53a2c47916438f78e90521d3ecb52b1c4bd05535418a8a3a3c9f47c61bfc9c93139a2a22cfb3ccbc8d9fe4e9159287b9bafc8abdda6132538a09e4bfa3cc45f8f232e061fc8b1172fa38cb2ac8b7ba943ec8b82a9a5353ea08408d23d4ba8b97c558ebd))))))))
(br 124
(br 105
(br 138
(br 99
(br 88
(k 7 10 0x3ec8c5094e524fb2729f331234bd3b32829d4b2f4cc53a7629d972346c349d90b998832047d2168553c645e919106a13682a8c251464fa1434f25e9d93b31c650a2124283f8d6a530cf41eccba38d74f21230afd1b2508107f2fd1b25143298b89f1033f51e6628c4fcba2354d2150252abc528a140a7e4efb)
(k 8 12 0x44482abca70aa439ee216f75386d5fa84116f529d3a5088897efb46b044961621df66589d1970d474a6a3a5528892cec92c2c43bec448facb2eaa422d0620b3b42d4e22e022e68b21cbf7a9052fdf681053cbdea2044bdea8712f7a9f552222a308d5565e293412361a7111acb4493f4bc4965ef715ea350aac23c45bdc479266b4e89f0d6ab0f5418f5389729d448cb06f4986f479ac25e359bd1ef71061ac92c2d1ebf5488322c4bd16f71094790949afd42bd1ea9c882becf5035d2e2e7ad44e249444bee2217e2fe22fb0a79790e5fbd50222c871ee7f1257b8fb11e498fb3fc957e6d50865a3432e0a5197efb1023ec6428c8799a4e1967d29c8b97bd582a5))
(br 81
(k 7 13 0x3d5110614eabc809ea88aa48692a4451a05fbed2b38a4c7da56690937d916f54eb045c886d05019d9ea8888f50b0c2bcf5388b98892b22e4e972934449793af560a9429d2552526474551b5421b55e4cd230c39fa5f3b1f64265e1e62eaf86827a143b90a509b44286d50cbc18d0a44abd72b12564648bdcc508e32b5792b2571715e4fc9c80cfe921f53d11d2367f0122e9fcae2222c9f11638cbdeaab)
(br 63
(k 7 11 0xf54ea042549d6090545cf7408811030557a7c1c53a1549d50af43ece28885fa3d425844ea1a7d8c34ccfb7ace4712567dc45022048c9ea9d0bf3de767ac3582a504291b259183e9873f51e5645d190af53cad021b48d0a736c642ea3a29d1b2b27ea3a2efb9488cabf2b0a7408d61e4619fc8c5292b3ec529e55e5ec5e1ab1)
(br 153
(k 8 13 0xb92222ad0a4ea04c106f5288153850af51e0715ea748157837d3caf846c069ef50a0bd502205433d559e4529118b832d82a510a7a996ab1562050136a3c54942608853046d16d029fa78fb2a461ae4428a11e59688aae7e8714229e9faacf221aab2e50a608c31829f9d838aac55ae45591e4ea857a12b27d4260d3c5c86155cfd961564994a5517b4710a184b68157a544654209b40c351957a761e45c9b45ec640d741549830d658308caa52f4579574108b1169f53956812524e956a108b4e845a049d4fb05eb2f21a558852f51113f43b2c9e32c499573f2f842c3488aac6083096d0a814f88887149aac2151a31926b9232446564ad0d464ba29c774283bbed2b38a055eb1)
(br 162
(k 8 16 0xab2bc2f55e274fb5288d2f446c34f5559c51111128288a02855590157838af53a4454ab90c39d97a21c24a86ceccba0974ab15e58492d065e23d7ebd22e86a4a7da94e249cc38093f11ebf88aa436826dee851ea9d538a74048722e7da16bf549394643c8e2af4454a22e8512b8babd1124e97bd5562a41e4952fe57030bf54c44f514e5ca1586810cb1c4ba22cfb4091a2054e0f25f924b9275111195c92f86b2d4ac12aa2aca3abd1a1e4aa8f28515657a364a26c9f049afcaf468de120388bb555796c93c0426eaa468ab3cc9415f4748e9f193e85f0794dafd8610a2149e9e48d65cbc1f5523689ed550a9f12f3c88cc2ccb0e69b126408e72b36abd4eb1)
(br 54
(k 8 12 0x10b45c13a5ccf62e43447ae676127619fc944f62e27aab7b8b09614dc967f231ee11aab0b153ae69e5bc82d3cf72753e2757e254bf0c25f92aa5d3cb08a529e81a8bdd1e2acc30e2bf0e22a2714ea7c408a14464a172b0a851161a3e7f2b151b6a4a29d258c9ea4642754325b795149458c65724245cc652503f92972bd24a2e632cb14229ea740bd6c211965ac61b2f084a3c142c3478b157ae6562fc42656af9482c5733b4a40de931ae4a1964f27d0353c8c5c95138861a544eafd4229cb952502172af58cae9e4942ac9da3e4b2324a8481c54a40a3e9f2b7b8409726f116528f72922867b4f55850cad0161a3ca5a767d8b13b8b195abc4e840bdc952c55694a7e4e32d3b434175428b10a95a1a2041751ea145d3c5854238a1b09049aacb95889315647916a508b4994a5550c965f69)
(k 7 12 0x284b19285fa76530b136558a94f92624d5f230715c9420e2af2e4ab2948b4089f2bd632b13a2951e13a84cad7e2132317a4693b2b57d1c11eb9308ab3c92b256bd13e61ced3af70a508b5293a4292aab37845af42550a54916ab478589dc4689d3c9024951f2b57855984852744293a812a494ac53f27)))))))
(br 132
(br 134
(k 8 12 0x9198498a82851c4a309398abc186721e4954292345c3cd6457a5e9338aac4a91a0b651d048d42ae44ccde5164652d234f98625e1ae674b4993913337926919c6a22674f5454b1864f97a499949188f24d7a79988934e461926439742ae9996ca328a144ccde9198648d3e53d2f499c682a9065197415490a46b048e8cb97879958631e432d362f4cb4fdacba13dabcbc42ccc9589f9786b8bd2c2fcf212b949b4793987927d524bd0b37498790e22bcf2a92661268dab94fb2a145f8fe6b0a4a6cf2126bf46d7646b1)
(br 94
(k 8 12 0x2647917e97aa423479928631e656b1088bdc4dac4fe073499e43fa8441aa57e445310a2a92c4889324953d2ea844467a654fcdc42892ac44bd96a91b849abc4a9bcf2ab0a949897c956b5589310a9557ae42bc0fb253683b97f253cac5260da894f81e64a32e5e935488b10654afc9290b98a7d320798ba4f3d1167da6f1d1163f9521165d3687f3c97f2550b1c7a8a9214b663a460f2f5414c715214531d7f0b3cc94548f2828a97ac8e6209bd1552bf152f78883c85d36c9c48cf25fbd449a231d09318e5d3c90b4dc93a7a4de96793dc85a96bf36c95428f)
(br 142
(k 8 13 0x2644cae4519722bc5593ecb25e11e4fd2d2f2ea4d522ac978857b946b91261bc9383823ca26f1472325e9395aa6a2711ee5f8f75c89f11e8726ebf3dd53110a92ac7e146ab428adcbca32fc97a4683a6ef7ae93328cc726e63afc978f791847bde22ab2a8a327cbf61a843f97e438a331c7f2fe6e17e7ba7b3705f92a7349ca4c74fb0497a0e958bf2bc9f11a3c8ca29efb287074ace2939492f2562d92b38abc88a7d5610aaf5c88d16c979f687638a31fca4a7c28c7f2fcc64f98ea10fe5753ecb18e2f8fe5f87d5753e9317e4fc466eb1)
(br 158
(k 8 12 0x11118eaf093b0a726590a4dd1788aac18e6125263cc54e5586391e42a9cab88a649886595e42aac993082aede8f2be22b909f2ae2213f113dca34292530c9f0cb5592c2acbf92a4d1136824a7963afc3697e5787320c419b45563a7c5f84dcda51c952747b0cbaa114e51863a9cde4a4fe31ca35f8234ca8b865b5cdcc71324689317543294fb044bc81cdcda9388518e819fcbf0f60c6b942abe8e20665cdc18d5eb908d1e64a15f6b93b1c5f95e20c7f4f8bf40c4d8b6afa3ca4ba112c71dcc12143c89f93a2e4958e7d09f9b92f2bd721e45793ea31fe521373cc958e5d156638c74de2e2d6c793873183272969bc0e526d4985ccac5c98f170da4fcdc4cd2baf96f27c46afe6e631570ff6f95d5622b1)
(k 8 12 0x609ea32e4aa90a32fc49d8e949865d9a897974bf11e4dd7ec31ee25aac5197e9392a8417263956a124c24d569b0e62858ebf92ac4889821565c9331115e28ac64a4ad258285c956146c17ac8c265eb27063c14639e56325ae9f45588517f114c8855c8bf17511262889b4439ee51a15422e49f60881c8c57c9cfb094ac4da60cae0a0fe63c0c5595eb91731110b4798e5c95e4bca3222f75586d5fa84638ab31e464bd26126c75f852e5e9348c9486d5c98f47578932b64de5323818af2fe22b19286d4149920aaf2fc2156da5a5e82aadea8d)))))
(br 96
(k 8 13 0x1bc444f537a945149e2fac442d179ea0a45d1909ef59787ac1482a3220a8ca75eb2f5289358a9c444a13d54a5886f116a52c54e07941482a0e8c9ad4a6f49b1c889ea5894a49849a94be41c17d271911931d4af597a8c94aae2748199a8a6391d4a90b4443698f190e663c7562465115183ed267a9b47d91994a8c498a7126a57ab1e0a9f1363e886a3acb538888659bd3733043b2e3210243b2e1aa75290b25665c149ec442847732e7b1909d378a72049d31cfe2757f1d4c84dca74ce031d44431c81276661371d4c8a2c2c42a6d4f190408d2136a98e94a619989b4ad4f0d4fbdc24d7e22d3e2748e89d9ea7d4e2fc9f2d86f24c58a7a4f4b18ca9c24e328bafc29d179ba529f368b129c2651749afc49ccb5383d9073d8ba7d8f03)
(br 84
(br 123
(k 7 15 0x10b2629bc448094288a0665c64285074e9462f447c1d8e49c4e9562ac50a628f36850c64bf63c2c9998e2ad9707aec942aca73797e4f84eccb2f4aba79bc8f26ebea7c6193e2ac9f4297a1bd97512331199885186a117e47c45461ac80a22ab09ba64a547b2d8f1d16b29666495419d92f1bc8b14a8f6585593e9d8a55e99688ccc5067688a8c4453e29d622248f5e94ac79c8a78cb44633330de53caea30d)
(k 8 13 0x9d2f51715e9c931a6aba5ec2c4ad374c69a5e96311464294b157a765e8b12022f4af58d763212f99af60e514579429d13b14aaf3c96250d744f9620d70797af61688c9417b018c9314e6168890b4665e4647d51bd428c24e03454cd362bc9f5589f7d91928a4a9472b3ec13eb18ca2333ac88cd44518559bc55abc9f9987a9bc5ea3cd618e6f2bc9f49c06963d5072661322e50a81a8c665f1d04cb1d1e4955e4951d26280d152a0e64fd14c71364998e102398b74531d3f1d589570d685b1c55cc78ed4445d254d8991018eb0d25b78991018eb0c52a4688c96b624b371071785d157f03))
(br 78
(k 8 13 0x10b12597946992e45797a5c8bd4c8f33107998892a62798b83cc9531859c442cf5558f553824a547957a045792a51c047aa0a45d0b4166245d0b1464c58f053891708d1e5ea2be7b0b05b31d5e0faf553c1502186aba542bd2a97cccc71868ba8d42143353d44ca8c57aae5189963c1603390998e82e57b179e84bec22bca78ca031d11753cf4f245c5c9331940546156812027d94e7114e4997a9982d44434e240a021c453a05014290b4345cc6492a1a715e91d42c205570d40498a4a85853a061a48e033b21a38a02bd0bd9285fc96162fcc38ea8672f70e280902508bf2d9010a78ea2e81284fe27ca720aaf24a42e2ebf6395731c5791d638af29e7a7911d4cafc5393291853a663305a88b913e990f2a8a62714040a591a9cf24683c8a527deea78ca068b03)
(k 7 11 0x85cbc42d033d2bcbd0812867a22e85cf4f245d0127b0b4aaac5597a14e812867ac71174451d23556a30a7216af27e8a2169f9b8af23a9f55883c947dc758eb102067b4f538c757892cdc29d5e4fd144953e2172557b1d6303058b1e4a1625598f2585a2244428cc755c1e3a4448128c4cd02ab29c27ca33094e61ac61af7))))))
(br 123
(br 96
(k 8 14 0x1452e43fa8c40546a29729f12b204fa80972af0f6c703ecad464345186f33c9f99cdc6592748d2b2573357d153626c235364eb3c3593685a7c52c85ccd3e1954a6f11f214af40d367d1458590d51536515969909f444af09f9bc0d3385a9d07190cb28d7232d8e2b44c94b5d04da7d5b090aea7cde28cc74c83da7c63a954e13f1384cf42954e15d3d9367f2125b4f98f1d9ba844f867a8c4e9729f8483fa7cc713e20d233b8778f89f81942a34c92b47c2049faecdc9ca570d23e50a744f893a7281cdc41a741be730d529b431962a308120e5e91b1d4f051364f91147c4dd3647d3741c65413e8206a395a34435374dac44ad1a9f8489da968191f40d3a85a0ca2a6c91a3e4ac778687b638774ea8d32bf)
(br 84
(br 95
(k 7 11 0x83137619328aaac8aa3221b1f4558643450cd61221a8311e86a6c9faac2ac9b408811c5062ac37af4a547da64a6d1255289d2770d4c9862ba9fc946199e9d2224461281cdc9f93795c35367f11d435321f5094949955b1c43483257091f53e4dd0d31d4a31c4eebb0d4c84dcdd861f44c8fa7723aa1186869153ec4556a3)
(br 85
(k 8 13 0x889114f91137cdca8c648ccd48cc545763e8c90747d014653a4ac57a3e9d21248c338d237c66babd928509973723e658a8c8cca10b235ec0426c659bc448f9961331f32aae5e887a8c663a17a65a3f7d0cb1115e8fa234106f1736b2949b90f11a8c661b33101585099a8bd17b4b256b0cfe4a222c3424445094d90995c948f996196230d9b9352024461b33097a6ecb26ebdaec96326d23a8688ec8d3e2471d50841d19ae94192834d062a7d07d2664621d4b1d14b0d8f83bc347d186232873e8fc5067e8f2821f69a8e8654654186a7e22a32269187d8c90144c404cb99c6488aba84cde3a19488a254106f2666f198688ccbc5053f89a33238a842a82af44450532cb2f64ac7)
(k 7 10 0x9f30d164d9971d136a599685c348589b8f858c2d5e21ac3264a565d742890232d865894b15084cdd362133726e8b568c71364255d45cde3a32c9b13a8b1094d9095191d45cdd9e274a3212518ad928459bc9f28e3b3761807392cdd1ecb123478fe06f47ccc7f9ba6c09d379a64a8a9110679be67259ba2d7aa1)))
(br 78
(br 80
(k 8 13 0xb7c95372fc828acc151d9188eb1d164752526f334daf4828a78e892c1d1305b40c7cbf24b059a8af2fd3329e4649417b254d51db496c85a033313192a268eb1cdeab20a899358f8bf17e5b4cc5fa8e4a1139b97e5b28e3ac3037b1d16495364948b6788b117572b26d28c8086f89a4ac75588ca2c6d2325597ea361c542fd86144bf5588b28d372fc9ea2a26e8b92af413643917376797ec32e892a6e9b22c44e7a8aa3a26e9b9c84ce6e9b92af44daa681889cdd16c309aa8369958da47525998418e2614558eab37892a6c31cde31d5e5faae4709)
(k 8 13 0x2bcbda2a12145734128a2be13314042be8a988c2494a740857d1602184814042949f53c0c30a0222693879819ed02af06194b015c8af40c550719027d03035381bd3e539c491c057a0a73d90681247015782963e7115e14b6131d4e810495cc062a1469292b579c4539729195f3184c144ce7284939216823e82be268fc545e93d4c50b092894113330d0520a86d06b3394545050557c24e2212510a291cc4249471f4c91922644e2b411019188696e8222c82919809b44aa4a4e53f808550ee38d647da096e2b1f119494a2a723887742d04de0e3413eabd02ab02acbd91a3f151231471f2f4c339a0827e731f23e38af44754598c0d862f5030bd95a466122695a0671848ab08fce4ee23255e466b4ae06a34c816d561412daae2b1f156af22a4d91961c0d02bf))
(br 99
(k 8 11 0x23aa1085c951d4466e0fb130e30717b0191aac0a180d3c32e9f199787b202ab9188d2acbf09fac9722ac8b52a864a2c458a468d162a113f898814665e0fb2529e46ab428b114a58c144654a4494f465628d12565892a0aa52f516a104fac4a192afc4d5412fd3f89837a84892048ca4aa59785091a42a9c40c9646ab30c540ad4f9255ea2c56962117255eb2d235084c96225e85a46a7116bd50c960a0bd919ec2664b0b5f850cd40f2cb4c85ec9499a6f1d455426f2822f45fa348e9546d9bc441c537468613e82fd1aaf264a1ae8894fd258ac8d5709)
(br 81
(k 8 11 0x44d114750d1632307d264c38890da0899132589f646ab1235897e4648303ec9563232fd1e868a5285722028896248d1130c9450838c7ca182a828b24e222529dc9f8fb0d571516210307d95abcc6b1a28589861959f37508b10cf9584fac607370ba3eae60a0b1494fb232820ee8f2622b6929f91a14a120a2346d2567d91abca0a2a578469078e95b2327a56cdd3f11558af226918619bc4427e6f0313788a06990992346d9b9374ad2355a857f09)
(k 8 12 0x1e68a1f5019990da0aac5e83c97f2b3f8da47c2c5072f4acbf868a121432e326d5c8958f27d091ac4184f681928b14292316d0b41c644d848d2b4dc956212540861479ed4abfa28929167928221a46a064a459843ea4a44d2b458469032511989a568b25645923a0d5c929254664e4948195a47453096c4bd233b93e1c65629a42c65165748c97e8111148d6240d164a6d55c543e89b58972508b112b2dae60a2564c44dc8c30cad1e86ac57e2548d22691d5c505554a891d55413e91b454cc284de2347d2f6467910b11a715068a4c666850236ba7191865cac58c9471829b55709))))))
(br 129
(br 95
(k 8 15 0x2526d28c4084da3c81a7885a3c49936818bd14a297a9d1365081b5261b5374558c243e8c28b89f2644ca0c5090b4ca4d3a0939bac42766f0b84b1c132bd3fa3e2942964a88af51f2d84953aa52ae63a7c18ea2a3e2e84884a3c9d92af4476ae275455ea64d65a54513b15111a2af6160fa24b4b08f38cad3784a7ca52654627f454244969a8eac45163a45d254ea949924a425254e9094966e20d3722242e6325a2af5361119b89d4096ca293a51537339192a246511a2a13373fa6c1f4ad296521747d2b66ea361aa4264d6257094984ea0c84a2e9493a932d91945c4153d94c24da26c06b4692b2b9488d24e6f0915d9b93a995184f93235a0c48e9e9b9158ba4d8ec1)
(br 130
(k 8 13 0x949b453a8c26c8353a4a29cfe51a74518a1368a3a56a313d4ad62509b6525c8a1136959427f26292a56a34ec249894f92848d4f3da9c1ee3299a894f8a832e632313124e172702c4f74f2b64a27c2c53e9385858a3c1951e2b4fe990da9f65cde12c716e08d4c9cd3e13ab709d2b66e5c884cdc8ca7a9aae51a1945cc65069f45867a4c2e49d959299ba7c2756e4dc5766e811199ba748f88126f5d8cae53e14b1f08fa353eb9b4a2cb626e4de7a94c7c049a7d4b5d9bc6420d3a2db1f9491907b22ccb8f8a532e335d9ba9c9389ea76564fc4fd5e53093691913a5cc7d371372763e9923e67a9c4fc9d2e65656c931269f9bc254624d1d04f9968124c8353c658ec1)
(br 140
(k 8 12 0xa1998b9a7d2c106b936891d3c83a28428da30a0c1851af599ac43d483589425ca8c518af0cb57a3457a0d62c708a9b4419373310280d145390649b1cf21844cc0453986a151a746188f2bd060a71f69b1529a31ccb29e3b5117a1b62aaf5885288b4fa0d46a91362e53e538a715924d7252a7d062bc998a79483eadc40a966f3d126c73c899a6c932bc65b1c3d66e1f42dc76523d42163a9f63a0d6233c63852a76029ba34a394e13a9bccd3e2e53714a9d8f89d67a0d46c1)
(k 8 16 0x4f49d27a0bd27d973d4ac9b2b64b091864a9462f612a911f519ea1bc9f1971f9eb04494f55892912a81024e9e8bc9453a2ef5a28f594ac4b98a8a32da8e8b94a64a0c65ed15eab18488ea4a4c68a9e9e4a34e829e7a7b32ca308f848389eccb57ac58e1328ba12a318f1d13e9994663a3e80c5431cfa8bcf5822524e94a32d2a2662e4db150da94c2562af0de578b729c9f2bd2ac119611d65abd1511e494ff0958b1c4e829d1757c5463c25624ca8d4323))))
(br 132
(br 99
(br 85
(k 8 14 0x8b2c493a5e999164bd0ea12620e29da09324dc89d5465aab311974154822c833693b0513357a5ea329e9fa5e8710ebf50cd44389d3887932cad0bf44d3a7144839a0a1f4f2cb4c91313a5e9e44e95a8715a2b512bf509bc38a26b29422248d2649fc5692658af284cb0892c55e508af2feaa284bd3c90eb61e4b12854e21c578ad50a8c9895ab199c8c508e217a792746d13a36a848697a2a8da890da5eaa66224f050713c8794c9375055226e6d275432f37889282829c43e90538ac55e4e5152844ea643687d399138a9c57e9317a2c499a2e9ba7f3d08985a7b13216bf468991f69ba24a1142bd13f9ea265f94645ab4aa1379ed5451a3451a8492a7ab1369372f55311)
(br 125
(k 7 11 0x1126120aa49c428d52f50ad44952cb093d655a27b274e91ac111d448895684ce7ac146c444150613785a664154e5d45a844f4ad88856a2c5fa8d42152ad0a72b66f0565a644e9524c844a7ca922627e0a5fa64c2224992a62213e831273792528eacc9e0a496268b50af41fc894f8919b47943891a7cf6142af082d3e4688a7d06285111ea9f27e99abd46b1)
(k 8 14 0xaea2abd20eafadac41753e4bd135e91315a438ba9f226bd12f7aa7a93858ad15b25474308bd18430c96ba1626d2f6733d6592517b392265eaa51591a8422a9358856af62624cbd3d4499315ec8cf64547a823c5d1bc9350af6d7271735095e2e6a15e8aca855b1345850cf4ad0619bc8c4f9620bd37dbd4256c3ca9c494df6f4c83ca64b10e63c8daa149cbd960b637c941e526af856a64df2f2627a89f458af1bd27270c10bd39a84b1ae850af4b19c85e9ea9f24e4f3785c147a897a2e9ba4d622a49bac57a3045ea6445d37498af2f646b13d89f264a3a5e4966e1b49d8aa4e16bf)))
(br 87
(br 130
(k 8 12 0x60da5231313d64628c8b8989d12651ae6574713ab494713acf24cf551cbc9584ace2b10b69b656a394895a34a35c82ba4c38ade4996c0ce2fa4ab14996f16293389b5563ed2b26313146b90772e89b5b956a14ecfc858c10dab1958bf2b53d898388959b5629325e2c6570b5596f1f44f52a2aa9aa7b2b46b057248c91bed310ab98c4c4c4e22ad432b4ed5c5189ec4d8244c58cf5313d4da28ca1146b14791317a4f94420d3e71146495134acf65ba853a1c438c2c5892b44cb6284b136dbd564c53d0fa585254e96c2e8fa4ea8d7327)
(br 95
(k 7 9 0x614348f126988c29d136a912b2da4624e964ac26e7f231274b398fb1274b14b49a47579481b526fb06d49d2e1ab10b11c6568b917ae8bd2344ea8c4bcae49a166d988ad87149caeae1c438c8d110bd3c8b136a4e7eab)
(br 125
(k 8 15 0x27eab13a369eca2a7e9b0956096215271304b19fa4c5b93f49a8c50846b061a1bd7221a8e9c5568b09328cb92ac739784a9623ca4ca31cc3892aab146b995858a34790f27307158895234bd3caae662e4ab938bd11a58a7b29049a358224d630d126b9071998851f4791b47149aae7e3f1722343caa4e244ca3126899468d6085b956791564ec4c5ba8d4217294c9c919272f2462e491c352949cfd635d05053b1338982226c1468f227542ad)
(k 8 12 0x4992b859e455e1713256939174ad273c939446265b13a10b3d434f33313324d1a3e8512853aa30a313149d2cb6274a33d89528d3644c955c913227292e4255270d608930ae2589518c869b5272b2525c8aba4e1a0c7454a5ea7b0e694a1a9b588b9106959362e596b711d5cac5421f54f49c8aa2692a1b3f14658a622c529abd6c549311c4f21c5114c52a518bd12b4fce26d58a4c54858af48b9530d98ccd5723))))
(k 8 15 0x13f051f733137508f57d9294f49484fcde7a933d60a6d1366589d2554224688a7cb70b786a545261a4689b27ccab17d84d92aa127a13f3d4ea52fb07b4f9364dc9d4989ea75eb05939fc1ad3e6796e1fe4e9989f2dc2de669386f13e6509f49a365e6b07f5ba5449cad4fc4df61ea9f05b5ca4cb70a726ead0de41a7446ae6ae19e4fd5d4214e9d7ac9e0a8b05149d2e50d95cfccf49a227a88d09d2e6af2b04ecf64ef5829112c4b724c4349d7aa229f222589114f9949793e4f54543692516228d7d83ecbf2f1fc4e84ecae7eb709d959392a445c9e6ecf508a127c27656b723a94832bd61a4ea644a5428d13a3ed2b3984ecacfb8aa4c2750d9189f9b9373d92f7d88d08d38ca424ce7374342551549a7657570990da8d508b7265ea11a3ec5495a26948451f67e7349d2d7ea3)))
(br 99
(br 125
(br 88
(k 7 10 0x50c9d3e550555584391a6115485518a9133659b4850ca8287318542554fcfc20441a153e46b0429a8ea850a2851241427cba814189f91199e055122f3923a4cdea85146c1071399274ec38c8cf6419851aaf)
(k 8 14 0x9d2fc45906af11622cda28d3aad2266595e5fa24448fa20465a34da1c451abd3a42ae456842d16af2e90e4e49d0af2e9860a5f946a10329433f51aa441942468509072789823a5d45a849d20491a360a5f888a3546c1082a0c8b4e889a2c51c8b8997e9d448835482753f82a0c3783895b2782a2d42bd0da338895784060a814e8bf2748d608af22487658b91ea5793d8895a811398288299c29d3e5d30a842e4cb4694227e262533b29e9ec9e0ac145888a7cbf2bc46b0546a52aea1a66042942889966143cce9e20b4f0f54ea7c22546af9395b4cc57a22548889a542a309eab26199a1c88952409ac4494240afe7eab))
(br 95
(k 7 12 0x2333b56c60a1a2c471305ea80d2c126c13d8934350155c8d1342c508bd5498240455c4c52e5ef54e8c118238cbd0b3d455c4cfb411625093b548a111a4094261222a99f8812845888146942612a55e276812853b25094bd6b68590113a88c94f5bd82864a80af4284aa4e4929855e60d24589424e8c228d52608a994bd69717)
(br 130
(k 7 11 0x1627d2a257a9c2bd0242d428b0a7409429d1565e972588a72168b509844990b037d3d7265a95162848353b042c4a1142613042bd265e9569da789d304a79194117a509561c55e285164e88b60d3e4f0110227261509625686595e8d13d4fa8582156812e45e984c1a08af1164e98257c9c578672bc419568b3088b2ad3a60cbd4f13)
(k 8 13 0x294ad29ca30c253ac4184cb1173694f30c95622b42db2e26af1263d9469d1621f5462c59689b04518589524e9829328cb6858870c2b116243c942b64a53c4d9645a841164e9ac45c4d0218442ccb30abd6210b579f4b944c1ad3e52b2d820c227602b91419d996a90f52754e5495e810f54e89d4091a3eb044e89d4485465e6b54af43393b13b9296cf5578499f582b1419251473b42c112a50a7368c2b15788760b2c274af184c197860a949f49c41cbe268b50c6417a7aa7682224935485693b414094227c892a497d4440a753f13f42844caabd1f55244c93112bd3d53b41359110a99289d91d3c18542548f50c2a14e8cb3d6a32f15245c615084ec050d11256c4e833f438714051122257984a8a7ea910144e7e0da8b23a6157a85464bc24e5f514fc92a66af27e17a469c42364a428e27d57c8d62ab))))
(br 81
(k 7 12 0x9d1f51729c8b0fa4362e45a34568614e8b9274fa5087d13a86a2d1b19089a3e8dae893284b0c7d3a5c89d53c149493a86894d6d631eb4b8bafc4349d2e6be5797e4449493a5d0fe939f89d1941a4933d61a1dd3a7f0938693abf11a8babd4a1ea9d2aebf2bd6e52d3313a174a51a51114a4ebd4ca2bc934451b3f12a2e95a4e8f53289346c9d3efb)
(br 153
(k 7 12 0x4f9967f0e6254b186972af22c5ca842c5362c46b4f92b1629f3f839902790772051ab157837cbd3d14a5bd2c97a026586b5ca344349d52886a94f227cd68345c642dc9fa7ccf458142a59fa4e9f2dcfe57839a4c810fe57a9440adcf22dc9f13b3d0fe2048b1cd5f2b09d5b881579dc9489eaceaf40a1a4ea6d2a2323c8ca4693b126f5869fc4a4e620c8d40abd62fb)
(k 8 12 0x11d4b11f3d53e8312b47d3e6796c47d2bb0a52869fd4505cb3c82a7e56fb14e7d889ca4b92522dc5294246a7d730513efb45813e8d45c643d56e1cd3efba285391345c6423e1bc83aba2c50a9d3b0508b5b93e948f51267aadc49a968afb3fc9c5fa0a7d8ae44d191134594f052fcfb409192fc2565691bee1a117469f6950932de8087149a2cfb46c15721167d8cb4acfb39d5c5f93f257577dc34fe4ad133d47f28245a2e5b0ba2c4fa4f44ad174b44d1b1913f49d0229481a59198987923453e5291879236565b4abec1cc814993f4d88152afe8aaf))))))))
(br 128
(br 129
(br 95
(br 77
(k 8 11 0x5ea744748d13abd91c2411b0991ad44697a232bd489022447958c54205522044690335618d30de4291e911254089f91892d4e6aa95e87f2bc849525a975626d040cd5110ba5452d889bd17111174fec3146434bd3fa643f8f240830cba7f4e91f2554a9426685244b5888489a56e22e835285aa0c79589292231b10b1ae371d0a39b90a21729474f30d4c837a449ba125a9cc475293c8e69529a94929465099a9b51ac1)
(br 53
(k 7 10 0x63982a5091137849b5262728ac5d0963982b1083c7532234b108327a6488a44814fad43998e31d021b44898e36af51e1626d132c10fe8b90d274bd4ca9506a90a51828d3084253e8d5a8916188d93732cb48dc750d048c8d354fa7532a3)
(k 8 14 0x67aa4c124cd3152a307f33d52609a651a642648d518c133d06b5054c74814f97a5285299ea930467ad56229546284b10a18e94a58b0526102a928d8614aa9304519521529f2c5a72519e1d469a053e20d62b51220ea2754a91518fec39d96c5893248d11042ac442b0491ac9028896d3e1522a49139a7c5aa3d862d4b723a2d6229f222c318230652306228d22e19ca961a942a4fe1fc770ff1d1da65462943694a29522b11625e94aa90a52f55214aa92c4ff1711a5e860d642a4ff2358c24222c14f84f9b44fb0562b518e2f4f54b51d1fc8ebde460fea95292d13b1d60a65071b02f4b1204da5b4f863608b5102a923d861626d122af0a59bb1c489a663b05261095894aaf1625e917123251229952aa4b50da1b52214a9d26e659989f09e995ab05070b)))
(br 105
(k 8 13 0x54c7429d1a2d4a98ea645396a60854c747726d0761846cd52d0ee838c12d6b31d4c84895f0914257c1c9b5ea5429e5a12311a4ec1d1eb529e6a182a723e3a2a49b29d861ec2d6c28ca2c2656a54888c35829b4f8a90cb1ed8e8f08f54a6c1ecca1ee324dd0d4da7d7af70619525d264c11826724c42ccb26cda26c9360a9e3e2466b246cb24c1e62a12e46254bd3d8b522a790ba92a530936a6cfe2132d0851e4fe32d8e5ac54469454dc1c28f092d49653e165352d2445ca35961248899d366d0859286d4d922244fa26d230da5ed1c36a4e122449b5a9ed5e2d421b4f98a6f091259c891cb52248e1244421b374dc8d6a7b28a2327d246a79691125b235a88ba529326294a6f23849b4236718e89fa766d0f64d93b2dad6b25a5394643293b8caa69a4fe2315084a4c98c465a16c254e6b50eac78e891424b586b053eb1)
(br 90
(br 88
(k 7 11 0x9ca2b231232544668a9ca064a8aa344a4da4659e0da9b464acd3e467a9251b62b5d09b252c19b90909b84d66470d19e6087f20e8f27c4f92b5913b8aa0e81a581ad5d27d1f4f15e46d3e2367bd25155751f3b04fbd692ac9594d89b2935d5661b3f91c7414647b3c961464d91e752333bb284f8f6f5594f711a20e9f5191b4a59f4b918c1255655b87b19e3d8a936d1420c8f54bde232d)
(k 8 12 0x1ed0b234c729caf0a746b3cc31871d0b62651623b4b83891a6536950549829f30c2a65b1109f33e971d3a91d12923294c753f4b468839ea8f97c2760e445233d9fc30516304acc8cd621b1113b233da7ca59297ab3d32a32128c9822a519408a92e44650626d1ac11163da042060ec31162e53e4789f2e51acf8e88eaa44550645ae48e8f64653ecf26ec3888a29232d0424f646a3cc79689b424cf3061a1170732d3b3504d51ecf13f3fa589d9689b91c7532f7))
(br 80
(k 8 10 0x63a965b290af31d4b4d116548a55798f1d26a31e2a1ec57c6cc78e8af31e5a18e3dc8e0e9506d8a91d129919b61206d84ca65a0bd92a3b0915953633150da52d262bc42a7c8ca3d972d63ac441d2a23b1b0f53491b29678cf61867b053215ec71b562a30bd919234de220c75897b238a89d31c30c99518bd30d52264cb63c465a28d19136465869d31c28cc14dcde6a1ed1b26c30667190a32a6364e91b63cb63af7)
(k 8 12 0x5ca746592a519ee3dd722529114e791223c9731522a92ce4368f64dc2562af0b7136af4a8b733c94abd6226dee2124ca544189935a7d46c11525799e1024eabd4a30460a7ccf09d6091d27d52a511f1ea4ea7d8267a654622aa9304cf13a6798299152608c110254d1e4faa69a2a4c18e94d1027b1829f28b1d4ea95ee0db1b0bd42847972bd489254242e69e96c2cdaaf08babd2284a4614d48a3e2ac7092d362a1fc9f2bc8aa3d4aa907da692952e5a16e3a2449327d8ec158840abc204f21ed4b48852e8aa7424da1b582b108d8af4d276965888b4dc4fa7582a306d8d8a59b9454d429cf248d355e25aa2c75350c352d353a133359369f60bdd1b19)))))
(br 99
(br 138
(br 88
(k 8 14 0x8125491084cb5397d96a6d048b2d2da392da7c3499a0a2a55649d336984ab4c48afe12534ab123a6b4d4e27f2349c8eccdf60b67aa7c65a22875a8d3156a706d438bf4a94d48bec4cd2386a3ab519d9c0cb4fb4d4e12d42a7c5fa54917d82dafc9122242a7c7a8f565a3d6a49133426324257e2143e90a9f14e956984cd179c9f443c25560a528cda87254349725fa32850ca5fa45f63d44ac251921b395a97c8885a9b47d9a65a9f5965750d9683690a48c644287d24d52ab14f4653e0da7d49b4c8486d11522bf5ec94214ba5e89308b9f6699c9728ca0c849c44289f419265b11711941902fb34881232835cd34daa1)
(br 94
(k 8 12 0x9f0af274f61c517051ea829051ae32830491f7191eb090b28ca129f232a53dafc15d45a760a13b0513b1941842a54458de499053da75a6b92267d88f69955294529741f633133dd562368f2ac379024891e4fa0d7ea91f6539274fd2f458cb2ac4fa3a26b41a191989a3697a2dee23c419262125f459092a51f410554188d9a5169f08365883205564251945cbcba1094eaac8ea5e8b0775592f06fa19a517074a89311d40aad7ea1)
(k 7 11 0x304d3284698d63d889c6516525f62d4bf17f493d63a810fb4087dd34da17ea117ea92ec44408910baa12c853a8429d3ac13488115e659f4499969d5cc14274d21a62213917d3a29cfb369a60a1749d2163a174852843691d2ec443ed3150941888f78ea0552ab07b32d4e4bd1612a7b1728b14630516657d88ca5b2f10243c755625a8c9ec1edf6c108755aa57e0cb22e5e6d08b34cb460c7542a5)))
(br 132
(br 94
(k 7 9 0x32c7b4dc5092d54aac92bec96891264f6bf0b155892ac5a60a9284db250613da657f310997d892a84a95583fc4c48952494dab1658bf2e45fa649686d92a4e9cac4f72312d458489ed7e1629323c8b69817516a12a55707)
(k 8 12 0x182d32d496a8483aa43d496c1d52ab16a17542548a9558bf17ea129e2d60e7560c745f9524351d558d32acbf4985fa471b17e839234dcbf60d75423fc859572f23283c4c48c8b2841e6467755bdc1dd563ed6524683983359c952bf968ab09fbde3a5512f8691396cc5969924634e0e0cb919235097e50ccb8c9b4f5ae8a48c15494f36df4ae8a920e5764699a09d4287732aea3afc494db4f91aa61267fa8449a4641ca97fc967f659685488d9969ba66bb2341c439264c85fa66ba2fd52126d32d4bf4ab063a28c9312346da648c932bd56246af7dd3c699f61d46d504651e436aa6467706d30523259232831b3b82ecfd237dafe1ab1))
(br 123
(k 8 14 0xf719172549332d5831d11b495225a983050b54591917f3916aa98dc4448c2fe3a82b050641d1625abf1829190aa705f90f1d42ad4f620ac116b0765a6448d6a17e17f2d0ff2fcdb5d9185aabc5ac4582838d8bf4649291b86ce44c94ec117e464d32fd2229cf32d15e888aec752d42ad4f607b97a9c8f65ac432d829687b22ccb9c896a2d422647b5fa949c91641d2322d2223c52892a273983a2d4213992a4491a369690a995f8549170704ca7cf72369af413f17b2341e4b39428855a83694b392723c90a52cb54248ca521a96a1442996b50919eca53b9969d4c8694c47d0fb252232d27f1d0bd103353e911989b44666a8ea4a0ee9996a9552ab)
(br 141
(br 82
(k 7 11 0xa8a7454d0d4ccb45f9f6518fb25aa145b043ecab4e84cd265a4b496bec96a858327053d3e5a29dea22ca75793f27c3dabdf61b4bd13e97cb54224a4b5f6910957d932c107b48932a35f89d55ce44f8995f89912a4b532772227a8ff96a1d56a9)
(br 96
(k 7 10 0x172548bf0ba5fa84d31d0a1ae87f0f641ad4a7919ff0505d1b50649d224a8952fd0a20d53110828831ed7f11869112846994277111418f6bf8e834c1488a7c41a472f0a73d8a951bfc4450628cf6bf96a642bc9f7d842a7caf3d56a10a9f2544291186a5a995f89929c7fa224b50a9f6985a932bf1ea4aabc2bc7da4f2d9194f2fd193d6229f418991321f6328325a4889f2bd06fb1fe888ff96b4d46b1)
(k 8 13 0x2c458b4c4eaac27556215622ac86a8d32bf05d27572548b52a4bf4c857a1a8ead4428bf2fcb56249d2d5e842952b10b52a53e5b698b92a496a649c952b151821479a4cb49393a2656a5f55c8c5490228451aa4b5888bf2860a20a88ce52d1ea4089527e22a95592513f2460a2457f391432d2264954d5faa57a142539194f9562147d51ce492aa47f85f929a7d7453d26472d085439564195d4367eb5589b4415115a97255891a745784aa7da62233927d7e915e8bf12529afb4883ca9d2542cb421afb17b250f2a7428a6c641eb4c792fd233912d1eb3f93848c4448abe724351d4fd0ab5588ab0539e4bf13a7791cb45ac4417f4159511868792fc436476517f119683f94f4f2fe3a8509d41830a229f698855faf5327b)))
(k 8 12 0xb526a82a74589b4bd444a596b1d1054e9055ecc42c5510f75d8e865a7488996b582c8c4153a5a952126559bc8f4c82460b395e8af58c1c414de589350cb4ec1420d624aa0b1d4fb043a888b05234c8c11829495275122bd2460ee438ff51c758242ca383a66963ec4a52260952751f63ed3e5086f3ed52bd10b608a308742ad4f6995f84c9ec9ba8f0b27efb083c95267f84dd835316a4c9f73f8884287d54aac9c87754b2e477523228483c9526305077f8a94350791d2d624e485a462f43dac52993a44938912d4a758b0416a24f4f4e9ee462d53511655cfe0e14faec8d271173f60a660b2d)))))
(br 105
(br 94
(br 138
(k 7 9 0x852745faa491c3445a125f89aa7cf7548ab5c8c3424aca63171533f589b422f1b5f87d30c9cc5c8ba1a8dc25627f2721869dac8672148f848ab07d4790aaf5c827d0a4089f47aa57e0fe6d07d4993e8527e3fcaf498851c47d4faa56333)
(k 8 13 0x2471b2468da648c932bf2365c883c956241c48c34c1e6af72fc82a6455e0a7bae53a2c4bf3dc5893f828b1414478999fafe3626a86c7d237b9ec4e8af5c92747c1d233917e27e9f13e7d3ed622fc91a7c91a75322c4bf2bc8b10d589ee5fa7c49891a7caf8289f7b98c83a0a27dee54c9f5fa3c8287b48d079c8ff27d333f48cb49697e2ac9294196a3a8f7b84967f2d1314fe4a0de8520c8f96afc0ff3ba7e9b27c444de8f9684fcfe4af736aa44d64e8da2e7f90d28e7fc956245d7e26c9f136215560da9b5f95e09239a44851225f1ee589b53f6b11b4f95e630913b8a12a57e4d5ee8f918b11629b15eb915358aac244a92d9eaa9a3e0f09))
(br 134
(k 8 12 0x424f7247051115188dce60aaf09b8290591ad434a521ee7284afc888f6c30955791f6191508d84836a362aab3bae414684ca44f9867bc44daa90f788888afcf70fb34a12a3468539a4f746c8dce60ac11867b8851e6724b429d0a3cce496aa44993745dff099880a67b48ce4245f72d25aa925254a727f9392a622b59f8a912229cb554cb496885a08a94d85d2157e0ef4b0ee94aa427ca635a169f099183ba231b4b4488d3291260ca42a7e23391063c8fb96aa4499174a5fe5264709608852a440884a345d114ee791395a89b06d4985d519dcf359065349725483ed36519a4b93cd362ab1)
(br 139
(k 8 11 0x1b436ae49d4c454891a349c952b157c6c9fa466086d4c45593f233049d51883a645f8bf91850afd8252e0e8d84cd49389b2fd075a9524d41ad334b848951fe8da8c54afc4e9fe4a8774654652d3310b1b5fa7c8d9262548caa5feb160c744a94f52d4628d3e284b91864f97ea9888b516a8ea549aa934b152bf40851ce509212c1296b9468509744095249541ae9f488a34284da4cd498da72514f211128cfaab2231b549734d095204be1031b3fcb950c756315)
(br 84
(k 8 12 0x9f1a47ba04349094b4ea40822ca3969d44ea046a52ca311ef708735936bf4c847d56f71fea310ebf61c1c4b49f25ac334885987073a8bf13ef7409b47b9464750b5f82863a5d2126d17e7ba753ec106d9480da697bcb62241cf78e8a32d42ec44810fb8aa523ec55bde226d1167db053e4444ed0423dee5fcb465c749a888a8c88afe5a17e794b63ac14c85a9b43e8889467da6c544cc3ec94fb889113ec7d60894c8c933fc929f71136cb428c55a1c938385f90e9960c75633f)
(k 7 12 0x4e49d13991ad48e87a97e6d4692349e630912747d562fcb57f93b1521293893ca417eb594c7e7e24f099892710249e53392ba46c26469112d429224e90b424f749d1f214a15aa62156a32149697e911569d142b591a647f8a12d4849097fc74ba0b53990b93ca5093687fa6485a4f291234dd0b5fc251a46449e0b2908b539a43da1665a653ac1)))))
(br 123
(br 94
(k 7 12 0x9b4d50d489728d099a130d26d22bf10a84972ab0a0a7c9b30e724249aa0a91ce51a5f88d2fd3220a91a35722fc559dc8c82fb0cab83a2c45d4c5f83dce43dc25361163bc25573f50a746589bcd49bcfc9bb3d362a7071728d86f1c45d9bb3d160d69127e27e7f5288527e7327e7f67a6d7e0a68b23c45869478d447916a527e4089f42896ccc9fc9509479b556a9)
(br 134
(k 8 12 0x9b5050921227ca54ccb458c548a8889b5152965aaf13596a7408751cb54a1945894b2d36aa4264b1519864455608d58c5454b3c4c8cf54cb411ab18a9834b298b122a23c8b67aa433d0a2a48b65a64ca4446d454444854fb0536b508894b3913952abd2226415ea58dce53a2ac9b33d6a2d44451f4f89ca8cee9960c145195e1eca34f87b0a39cb0d4a4243d936679598aad5624e49f1dc4dc7727e6227d9e852222050a2368567ad452a75321094dac4a513b8f89b4289ca8cee9903493a8316a519ec77136854c8a5c76129f608589b41e532c10a0c6d374db3c4c9861331d3c861cd51196a9552bf)
(k 8 13 0x61a12bf2ac4890a55a64af057c14ab0d2bf9ca1222cab8c87b2fc48d0796aad329d10733d158c88ec6509508cf41caec7ca1102854cad48e91a464aea64b5143099b85f96a7b1425a82dad51a9b7f80eea34cced3ac109f264b12965a1fe9ba6c9ba8e3a44458c544dcff4c8cb58cb46588b32d9f1d5a852cb51d25a8e93a495114766e9b5f8659b4a5444a694a504b588c542467f9b56222a3fcda698886d08b34a8d4b2d1fe25aa352c75563049ca5a8aa944dd36136752059e41c40b3d86a113e618da11d4ee6ea31194766e8b32d9eb50995188ed251114a4c8eb2d1874b14a6192d475473b358a523acf2669b93ac313339a7d36bf0d2408815a8cb47d112232d132888752665aa323e88996b583865a3f554644ca232d23211e439849922c45b0e5aa3528969a48ca628124a4b6664b586a536aae6aa9)))
(br 132
(br 87
(k 8 12 0xc119ea91521b6ba1829f4fe5a2e4a9868a928c60a563a750fb519425c8a5ca4b96084aa8420e8b8992ab914b2fcb99aa3ac18b891895a7ae47d89b919352462bb4f7dca52a8997ec186a3446df65587ad7460c762e24d471b4b507b3068e49afc8da5e4967efb085ab8c10ee859f877a583cc943291ac12292511ac12d8469dca588d8d9f655d3ce32386ac4429575c84ea37194887dae52a26c850da8f2361bd364991b23cf6915f87d97e3d6471b07b5f9f70d26636aad62bd)
(k 8 13 0x284429ea5ca347a996992c465a2a10745a64b17a841d2a45a844cb2e3b1716219e991feb1968285470714653cbf22ccb9fb3e3aa90b94693228d6233c8d0bf9aa3a35a361fc4fa8e462368b67a6427cb72fc4fd5e3619546b14288b65c342fd6224ca32fe3a050a8e32284cb5a8a35fc762e11aa316a8b0bf4caa4255425a8b51434b44cfe284b5226a5a351627427532bf2d45f894a6e7fd2cb649a35469f9a89b27c8dadc53d3e4da8c1268d51851a363a26c7f0ee3291aa358bec1328b4750a65ad45b8935882dd0b1d8d849a34498ee9951afe1ac1))
(br 141
(k 8 12 0x4b44cca35096a7d97f1d414236464456a0ee2bd36950af5288d88a8ca6ac5f6444a9222a32bd7e264b1445ea2d4518994a8a354afc2be4e97a6efb8ec5c28d325391626c5329c8ba68998ea2226410a8b10a9f4cc456a4b4af0795793958d341472f3b852cbd5f1d14a1dd32468469dd2a2da2be9f395888b89c45f60af8b87f1edf6a511a7d96a9c8fb54ac427c8d348a5234950e69f9c8fb54c44348ee1de3a2a6221dd1151a657e15d45ae44cd441112951669296774ccb44c96e348991fc8b528a3069a79fc5a96e7633c7dcfcbf14e234993d92245d3e22117471113494b4f57ce60b0d)
(k 7 11 0x49d3346c642d546249053ecd228e329d146ff051a760a1138c9572d60a7da2d1ab90fb2fe2213abf3ed4a3ed62a914a588fb8e93946854a953a146fb5cc5c28e465f9f628c8b09b99afc51a5a99bed4a2fc4e47999bed630d)))))))
(br 132
(br 99
(k 8 13 0xd32844d42fe6a6d389428d1462867a2b48d5fc441c4de4986d8889591124e7e6d508276731b49c939bc9324f110459066d5095a1a53b3560c1425b2f2fce28886d2b417f079aa345197f110da25a499b64f0550aac46449b4e628888f5f8418ad15a7969cbc9c95a8888327cad98c14419261118dce488a7cad3dafd2234c8ca0d3726ea09375065e79222419262226724e63051319bafd42bd15a8398221a7110d468915f956ad3068e0bf4794221b4146c55070f289304ba17aa11422266e4557e82924c1498ad24e266fb8aa34a9142468bf488fb44af622b1)
(br 84
(k 7 11 0xa3146712b42d55a698ad51869986ad5fc448693a44434cbf94a227125ecb838fb34c69a8c698fe51afd8299122143593c9371fc4ca0c91851bea448ad44488cb1111e3fa857ebd0fb26ebf609232469913f4197ec11d65a11283a5e9185456a7194df460d942be4675869234457ab1)
(br 94
(k 7 10 0x7d95679246a993a55a370508d9ee921ed061ecab2fafc45d274988f9182ad1e499e4ba11b1b23cab24622b10fe4f86d1374785f559e49bafd42141579e50510327e6e889118da0e1cc27e668f91afd22d3)
(br 129
(k 7 11 0x50a8c46d42bf1465a9a61b438a7d7e19ea30dabf50ca45a89f2844f99e50ad54621a4eb0448942869a7295fa6448d6a9889f14694b3c2465bcb4dab55081b51a85adc23469389234ca7c3d91642d2b9496acf48885a7a28cca9f1325b93f33d1649c93216b73684d5072748d3e9d045c2d6e4d420d6e142449b49d9acf53f1b60c1482a8a415238da522fe1a60885414a10915fb042de9286ad53eb1)
(k 8 15 0x132a1088c9c8541d32b50b54cb04469822154b2442dd239f92399865c1d23a5d0420cbf518fb2d516c14c89346c55a8c23cf22ad12305222451a3ecbf2ac55a350aaf58c34889278281b4e693c15421468d9cd270fe5190a4164e28d053996448e4f1719f4913328e830d4c8518ab93a374910b0d58846a8c5a8da2751b48c142ae9246cabae842becab2d61ab15793544488a8cbf0e24466b050851749bafe6aa107f28c61215121fca3262852466a9969882d7493cd42c49ec4493c166e1a620b3d93cde6a730bf0db3d88836cf60a2fcd302fd4244cf60a6d1a62157ead9ac6c236bf9a92746c20e4e2aa9bab6838dcd60a9d1232dd469a8fb2fc2d55e3ed474158c35829f)))))
(br 96
(br 129
(br 140
(k 8 14 0x53886abd1631d26a523a9908d93b5952827d073509d41c7532a3099a7c2d53f1d4089313340a6c49937370fa8ba0d4a12227547351071d4cafc5299e4f8cf6589f53e6e2fcb713a9126ea34c8b727c4fa042fe72995a88b0cf45adc21a46d37aec2cda63a940a30d3698e9309128a7c992165b9264f9221ec9f6396a20c794e52b21691272b567a054f050c75392d4cc2047d4dcdd7e2043d9029f5a825a9fae92d54c6c244b5a6a3a81091538a3245325ac3449893a397e4fb1d06b1)
(k 8 12 0x4dcc752932791374ca8cb1047d4e79528914cb4c0c7499a4818e89320d4a20d6204fcb616831029b8a941a6e2e21a9ba6ca323a2a53a4de1a834cafc3c8ff4351231c36902795385f89f488bf51c35330516a1a663a94f22644cad54613eb523a5aa048e89ac351d99a948d90d9a8a3106b58ea657e32c27e9f3728e1026f31e9e18e31d274f4f8814359ea71022059e20c4de466927e814fad448e6e17c9f2fe362fca30be5f93eb54e85197c6f27cbf86a660b39))
(br 141
(br 136
(k 8 13 0x2dc5aa7c27cc72a5421374ca2cc71394c85266e69266b29f5a8a71325a94e9f69a1c86854becd35290d2a53221a548a941bec2de892a5f64cb4cb54fa8c434a91156391986952837d856517a495186a7c1029f41b1d6ab126a13f396389aaa36f09916a539069fb7ce61b0514a4c89b2949913317408fb2643d89941ad44e532a31f65a9cd3e10ea527c2153e836387d22e4cdf69f2948e8833f87d51a6552bf)
(k 8 13 0x1374bca354c74b72b254a94b126453886a9d4a2a532d30b1638a5548a51064dac4106c7ae9a441aa62e1469f23aa91470d4cafc7d97e5096a17eb540852cbf5ac345fa056e0bf5aa6b0d4c8d31a65fb1cfb25e8e8fb29da623afb5fc354a22cb7916a72dc5a85f5187920cfe5fa6453d0628d3216e52c35f6106ada056a4d43fa949953a7c28535348bf408a13ec1ecf269a9d4ac782ce46997e17f0b435324bc97a8caf2fc34d4e7da7c9b94e14f4d7db1c2be9607921d4ed314e2bc9f45a0e5e3ec3ba657f0d528992baa74ac40836959aea9d4ac70ae8614598ea7528539f65a97e811f6514f9394cc360a2a45a897a6d7e2d66e2d4fb538bf1f64c9dc3294aa6aa4536d652a7d070d1f6539461230d41b1d6319))
(k 8 11 0x7fa1a436726909d9cc1442d059a87fc650b266519337fc7552991194d53a7f85fa74ff54845ce4a94161a2a4538fa2167d8ece42fe167dc658ea525e51a0a2754a41c4c65f0b44411649a9e728cc158e099b1e22a316a4d53a1a4811031963c153f271f6445a6a28ff17e818b8ff4446997e34dfea50ff3eac5521f7392165f94622e5f19026663a0abc17506a38cac61a34cfb1a67d97e810a37d8a95fc444e4a37d8539172f28c46666876987dce51923a85d257ea509f4196a2a57e102a72fc4f94eb521a838cac58f15)))
(br 105
(k 8 12 0x31cbd40c9a8a56397a1865aafe07370a5638a581a9c21cbf4085398681196bd2666240e461469f14ec317e9792f2fd0665af62a2fc45a668f122a326411e6b9788f5f891518ec518a3458bf4366619d865752d4ccdc438995f94655c8accd022fd22830de18e6b97b2d4aa918e4c863a1a2fd7b394896a1465fb1cbd8a85296b0d0b58da668f3fc3ea1a8e90d61cfc0c39fd44da4ad3f8a87da7cea4c826519999f661c6d1552a8c7d97a474bd4c9865d54a0fb4f9873f8aafd5311)
(br 129
(k 8 12 0x10522e53cb453a0a5fa4445ca79688bafd22c724629cc32665aa91494347faa42bcf667857a0c67a9e2a81a5a6e2c2a6c5569122b4a7ca99192321aff29286adcc71127f84b49ca391aa65ab517e8298e17f1d4156a20ab59b8679b4c72f46389cb3d6b0518e20acf36a8d4e27256af49929452a8c419026193211540932835e89126cc31224d88161cdc55d33409228352afd524cc48c5c8a899c550a29a8148a0c40a2ecb0798a9224297aa708322e539ec2b4a732cf2a59688313b41a9e2ac70296a31729e9a29d0a4c8991071522e61a957ea916e2dd0665857d1c284f2813d88332c7b9190d4b5290a7ced06539974d8a832c7b1755e8167ad56319)
(k 8 13 0x53aac41af4a50a52f4a353c54414fb214bf9c96a106fb28c38afe2b111154088317f155e8a34dccb52855c6c559f6a305ebee2abf88aa48c8894355d49c94a44859682468ea89ed292929f91293c456a3ed191f65ac447da9552524a92fc54ad432ca917a5a8af46d26660af46d24a795bec558a95f88d25a3eaa5f61f4579027fa34868fa46d84235034d4441f6814f91e535425d5aca47d93b7f8b515651becbe2d45190a2ebed062ac4f95efb15eb56584195a911028691e8515a5348f429a4a953c662ab1))))))))
(br 96
(br 122
(br 105
(br 128
(br 94
(k 8 13 0x990a29d0b74c9534fd36b50ff4c96a2371f1261164ba2586ff5084d96f533e422dfec34e8f94247ca74a10fe99212272ff61a253e0fa9909b5aa24349322256a20d869d2787fa369918e46e3e7fa7ea90b74491f4fd362dd32b535c841fcca3e53a31c9d0c246d8649d2384932654f8c313af911b3f91b4fc241ccfe995088f9fec30fe22c7fcecde9b2168eadc27f1b4848da473d3fa7d6a9527e8f98e30cb515d9da7e997f89f13e9913eb516ac79393913eb507f9d96e16e7f16e4fad6724e53f90a663705)
(k 8 12 0x9d284b70bf8c831ed226f1baca54f29f0c7a58c390aa45393a242a911654a756e6913f3fc9f2fd5229c3cad4c363c4427495619270795a91f4fc65c9d3b214f853c6c1e54e5ac9c4ab0d8f0501767a9092aa79b820b2785a9d8e22ca74e8a72545ad0b9b9f48588aa4f4f2428ecfd169d5b84b53739a542694f27ed69d61be4369fa254e67f9273f53a0f296c74254da3fcfa4ecd55247cbf27c9f88b8f93e7312a4fe3b1b0fa112b58294b46cadcdd3f4ce3aff0c34163e32dfe1ec8ec6ccb4f8c34fd1d54a76423f49f2fc4387ea7e425fa74a7a7e27e87484464ee5aafd3b1d8192127cbf1459390b52c954165a4fe427316e5190642d4e1ad0b5fa75f299))
(br 133
(br 95
(k 7 11 0x102819377ca74a909bcb5f246c41c7c49cde069913a2329d4549ca54a9869f22333708ca750f4f26e9cad606096d268efb0d6444715aa1c9363a9456830ccd4a4098e46cfd40cf931cea2a4991021bd262d50739093388b541c649b91597be53a9f)
(br 79
(k 8 12 0x29c89102102a75a8c7529157cd644e66e31d124350631d4e930b5ac9332d47ca9d4a0a532a3629c894088ca6a7ca0c894ed669e870ad18cfd9a8449067ecd57a14f1b49c4e93525ac74354f39266309f7195282953a832846393a434c752a9df32f1123c831eb279528935e92d4c88ea64bd21a4089363a967226a9918e39af6121849788127667150e64093b277ca5413b194ac26b538cc7e064be1229c86a0d354bc29d512de9f3929f098d94531c29d225a89529d8f3913d8d87563c2428aa72553a63be64f05)
(k 8 13 0x18e4ea9427a52c9df28689c9277ca958ea721a41493a558e9304eaa43e4a53f53a8b618a91394653a2629ca9637030794e51952c348ca2a93be54e29c8b3e4a90f92694a7ea556f4f0a72548292ab712a465169e91b82a961a08aa54c6c32dc8aa95f23f47915f8aa373d237055e8a712a82af43e65a8a9314b515afa958e7f11620453a6443672a58184b9e57a1fa99236a50bd3c90d52ce52a2f42b4830a524cdaa78cc0e0b1f096a644d53aa5548a70fd53a044563229c8b9ca961a02693e8a4ea9c454a78684589ea74ea95f214a4e97c2764e9314a4266a40912435264ccfd4ea5d7a0e635a9d050814b926bd093378a49f26b2728c8b9cf515465f26f53a958f2f)))
(br 138
(br 94
(k 8 13 0xad18ea12d44f88ca7ca163a24aca7221a838c8837ca7447d2f3fe3231df20ff8cab44dad4fe284cb20d391366591f4bd071913f41be53a1f69d2830d1594fb1c619f6ff448ad13f27eff4d9f43887d96a714d89dc7d2f3e47daa5069d18e4e9364f8ff7d87fa6d6a8927c8432ca9458892a4a54b857d3f3f9ff494d8ad2a4a0a5f0d1128ea5eff14ac7498c33ed412d4449528c9f28311649b2d3a6b10d46cff236409fe7f4b83ee66ff1fe7f4f87327c20d3f0d196ff499e49090d31e8209f7f9e41f6ff3cc86b230c9f18f412d69230c9f1fe4e98ea15042dc9f9ead67225f0d31ca10feb58483fc34a093f908fe1fc619f69f99a75f295)
(k 8 13 0x3fc4e90353a041ff2134adc12153a04f234881ce53a0fbadc85fe9f099a7eff90aa49c8acab4a1348fb29d524e47f8a740aa586c716a569fe30d5215b210899fc6c266ad90bfd3e15a8929c29d6a484bf56a7d8f1113d4bd4e14f3d4a853adcfa14e2dcfe851464bd4e28c9f246b73fa561a2158e1f6a32fc3d8de7da547d92f53d16a70fe4ad33a7828656a39fb0ca7a5628e4e47495b0c8b9fadd3af92064bd1d27e42548a75249ca54a916a13f3d53c0e362667d83fced3388c85fe13e4bcfb52d173314eb507f9da5697c661a1423ece26594f210a334d2449aa428eb65f9963f91d4cd2653ce4a48a4cec5fd1d2facc658e12f8cc8441a8cbea5a27e3333146998a707f9fcce460764e8196c33d53cce5f0d06b28e6629e4e2667132c6591656cd6a797b1df2a5))
(br 143
(br 83
(k 7 11 0x1198dc14fd1328c91b88899119a293a9f4b48cc6e0b2b09f8d856aa49f88893a7c9782c84529fa46d399e91b274458992953630c990d6a58dcd44cd06422649b22c449328ca740db358cc6e0b030a92ab39147194091d2330524246e0b114f91d1471111b8cc156e2423c92b392564f9169086d40d2182c654b0d)
(br 78
(k 7 12 0x45a7c9ca42c321a81d0490a0719152435039c9038cc74548fd9088dafe06990bf548ff0b55fc0d0d9c84d9070d21aa321a81afe3217c4653e61a0c83845d4e075990a94232fd9789fce52a25c9f09b412725652e5487fc66ba41e828b1069914a7f93e5056e40eb2b5107a190740eb21ad52c390af430c99818939165e96e5a986890aecec8b41a6642485031364fad4c309aa7e361175d908a581a0e3305)
(k 8 12 0xbd2228292b2b1164cc8503056d06420fb2188a0a7ea068104f91721888b4a434181cdc459fa0ea9927c9da2e420fd4852a9915a4aa434181bfc9c9518c8bda08c2204bd29452c64fa255170d2824a8a315b4188815d5b41828b51464ad056e254142205467d25ca990c444f92a90a5a2d60705618fd27d0320a4153f969fa954c91116b0d4bc40e629514546cb5939412d6070510d3fd2e54888c344d952ff4f8b74dd4516f0da086f3fcb75a8a127c4d93f03142970d6a961c8490bf57a89)))
(br 83
(k 8 12 0x31d0d2228ca1af92427c98e31e2286d7c848a5a961a435f34f21246e42275f26389aa048c8617ca961b2f24e1f30d4a87cc247cc6422ccb309f68e94a185f30d9792f2a4475022b58e4ec9e429f0c38690d8da3a187090c34094b0d093c754ac7af90521a0da994e6071da790920a84b1c425024e54b0d97863c9c4345be57099b9fc93d3c2964e86a132f7c93523a90c0c9c94b0d24e12f8dcac8db1d0d9cc142df1b3ca731112124e8dcd5321762249c2049a1455936c6e0b0904a9444e92a529861a90886cae12243378189b424a298f0593be53f3d)
(k 7 13 0x11b0992a463ce5ff1d0a59cc34449322f50d0bdaabfc22dfe0beff1ea967211663cbc9f93844af4639164f85fb1c9f22c599ca94994b8a525e6f2fc9f1558ec3431c9f1deb69bbfd53211325292f5e897af44d65ea58690d2f490a1a5ea5dfb19026c9727ccaa590827d06a58c8bd29697a961af9))))))
(br 141
(br 88
(br 140
(br 65
(k 8 13 0x1f63ecb3276ca82c842e8accb56a1474d3e96528f054eb1c5396a26f4d3e8a54e9470b5a3c7c538b75ad365b030ba5549bd460a29cfba68a8c144f84f934595fd356a48c2fdac9b947aac153a17e5796663d1c9d9672323e9badd1125f4d3e89740c97c54619dc5392d5aa7c7d87f61aa54b0d12e25cc72785393c54a5e3e25c4463ea7d542669e633f853cc425eb3330f62b2b5318973acbd5e26e97a775925e4be0229f5999c8ca8933acc453ebd)
(k 7 12 0x29c9928e999335389b0fa5793e29537492662f4c7a3a9cf2fb0a696e7d5187d5783ec354e12d86a6d3e2bc9f0fb44a9d8e29c3f95e9b5ead429d7a29d662bd4913363ab44ca744d8329fc9798d4ebdac9492065998e26533908ff31e93599687f8814d86353af49d5492d2744bcc626499a26aabd80a5c1fe1a3ec38ad47d6383eaa41cd2f13f3726c35034d90926566bf))
(br 95
(k 8 13 0x41b1c8bacc5a84847f4abecb5a49320f651d33399591f69bd35059fa561216b5907f8b96a3ed26a29b16b2d2a6a949689b3cd662e4c852cf51d18eb512a59a660288863cdd0584c2c4d8a4ad49bc250605d84a5427612b33f89b0b584a7ce6b721a42d214053a294952a29d13a618b89d84898a42970754e9fd32424aac44fa13b0912a7d265664752d22e7da941fe2e849f69d2aa4dcaa9fe224ec7fa1b51909f536a9)
(br 90
(k 7 11 0x41453bfd0327e5e93e3fc9fa8831a24954ba069b09520d0a27ce62bd1f81adc3e8812f51209f7da6ebd4d8135064ca7c4c95e955ba1645cb4a92bd93c445392e578af93857a0d6e24e790b741936994f93725b49097a483fda54941c9d8e524a4a7b232930b13db484fc8e93275ec045783d92339abc7f5e9234f9378589b9374be934d1474a97a40cf64e1474920caf0fe57a540bb3d41a7d6f09)
(k 8 12 0x4c92f26f3f84d642f6130105ea645ec26032721a4e893a7c9b5e8bd4c84bcc6bd5383fa743faf612a915e8f84ae66a97f87f986c740e0209561a6c29dfea990cb44845ec0512445016185bc853242c1452a5ecf6130510225d8e564ff4453e1594ba7b2117a2f6b30921a4f84bd245652e895ed45360a73296b41c5c5e98f0993896d248e91741cc426d5e3f92f136ff1ff111f8652b30944421288a0ceb7b4fccc17a9788d1cac89b29dfe13eff909494fc4fccd3788d45522bc57cc521085212909158ba5496aa4fe1214350a8a9fd3e4c53d57a0d6efb))))
(br 128
(br 94
(k 8 11 0x859114764e7ea549992f84a4e083226db2154839add2711d3f87f93a554323106425334b899a5cd61cc8b14a1b4fd2e87e974e65cd8e83a987326e97a0c4ce5e4cd3e25e8f975869713247d374bd060bb0930c32a652f6590c647e84e8ff598c9321366f15941a7c9712e41916a79793f47c4ca7c16f4f4fcfe24491a653f3d03f6929712ec737893c8d3f2f3596b4fc4ca93270fe4bcdefd216939fb3709f13e972bc9e9fe4f234aad45093627f51187214485bc85324bc4bd3761c855d8c89fa7ab515e458c741d3c3fa42c314220cc32c8a13488b25caf106889867f4cd767305)
(k 8 12 0x10e564ba4aa844a93a54afcb51521fea94dd425ab0c91a6e5f8a32fcd2b72468c9175f8fd4656a284b52fd6e61c441749d0f227506c75393f46463a4231d212e9e56a23b215b88c96e9d10b4653ac761c1415eb32a49f9197e8c81cca98bcdd197e84eaa4549ff2d12a26eb742eb2a116e3f8fd27e8b9fd2a3f4b72a53abf24649e969b9039689bd6457d25fa24673137acbf439ade42b58e84ec9cb710a4dc3fa76324fc9d5bc860a991365ba322fe2e5494d3f43f5169c84593efd4bc842d67a36937465faa6c0c4b94d5faa4ca0b51b6b30311d459864f8bf414d24cc842657ea94e854b0c54c7453a67191218c9213f986a1045a9cf256632b516a6188c94f9c9b52153c147ea163f90b3f62e51afd8ea5))
(br 83
(br 130
(k 8 13 0x4f8578fea7d657a8926415963d3cfe18ea52f491a7e4e27d4f5bce42f440a7e4e15e97af4c30ba18cde31c7f18d069f9a8a7a7d6f091122dd323c822c9b34a94c32652e21a5ea4e7916e93886de66a9905ed44b7b7a4e4ba262226e992dc5155d4c96e1ee068104752a2c4e9865bacc45890a1a799b84d9cc4c9fcde2752f21a7941a7c9b83c9127313e619fcde276794bd06132c34baf6331f1352c2aec365e2a25b9170d0db030f25ad669e17a4354a792043fa6454d7a4e52f868619a94414b1f9ad663212a4089f2bcdb3d4e461b1ca396ebd26e4b8ad142bd31cd6130b)
(br 125
(k 7 11 0x544fd0c790aa51513693cf49ca7ac32727fadc5192a7f81e52b3d3fd864853d4fc443f52a4f91d548950fe9f9ea644bcff909217ea3222c958a91722f1d12ac324e45a7caf4be7aa51271ce7a4cc93cf55e243337f8acbf43183f35aa4a49527ec241742bd64e71912784cf65ebd)
(br 90
(k 7 11 0x919a43cce4908f29390d85861242a4ab2737ea468cc443fe7227c8b25440a8e22b726e1e5239e8819fb1f10263d24799084367a90a7c40d0b243119b90ba5a2c42e5e25f0b3cb1e7220463cbd1109f2be0611635cbd8f598ca9440cfdac8f22dcfd44889888ff2dd2f29e8fa5e6b254a5a4e52e16799c8b748c4be46633f6121fea38fa4ceb3212b293cbe32bd)
(k 8 13 0x18ec312f8f93e994444be1a0a793caf8593f5981a42a515e42e9e8f818747564f31f9092797af4979fe3fe3a8883d98685c648cacc464ea4853aa94c90d1ff0325e26cfd909594e52a13d9ccbd8f2d12f4598f19529272a4ff06384cbc23ec390a5f195ea5c90a6e9192a25e7faa47fc853927337619211fea35b89530c42d192e92a9f8889087f9ea7c3792e51acc7ea6a1117e9cc47e6a5ba8e6e91a553227c9c92e61a54ac8fd909039c885d6521445399b897cd5218ca2caca424f6720f29f9b92f27e321e51961b1d4a09f52c2cfd4e521444459113f4e6951099aa4e4253931e16485117e974398ff2325e52c7fc854d2a68ad65113cc657aa1))))
(br 133
(k 8 12 0x2dc9918ea512a97af53905d5ec242553f111374f93d23e1fe2f5913a61ce54a4c454966974ccb427cc79b9374c89d23b0d31d4a4bc53cfe57d2d7a0fe9baf6121130d31e22b514a2bd7a20d1113a9905aa7cc7aca950e0b33a93a9921a63a9441af65f192328ea2226c831667f5b88ca5e9bb1c9b90a578ff170fe9b1033e88cc0d6a2a49d1fe2e835284ba0c7b0b34ba7413e1a26c7b8b9fd32bf1474be7aad84fa2d03186c79b88b2dcbf40c2ccb73f95e1fd06bda78c312f5a9867106d14a9d8189d2961a47d4f4bd7a8304fc350314a61b1cc3378c820e7a9b8c69f26e27caf29ebf9ec0c4f5374fb1c4aa6e0ff3541af61305)
(br 78
(k 8 15 0x9f41c644cd3ebf16e51a6620c8cacd2e0bea30a99793e835fa649c88fa0e32233335f84fbf427d0341c641038fbf64231c8fc0e32b518e20d3e47e06bfaca942fd522d4fb9c959264fd2a44cafc528fd4c848dfe973ec52932bf54c84295f69bce6671d16a7d8fb1425ace426e4626df69bc244da6e0fb3f4de52d4c45c34426a7594d507199787f2a4c70fe1bce654a6c3ec9bc647daa5069f12f2329f418c34749f9ba5c2d4b30f69727c7eb0d0625ca12caacad66f1f909591272dd6b391f6918fd99c252abd0b76189a96ec3448b74c85e9354f92f4d5868318614aa3458a54fcde3305)
(k 8 12 0x618b75aa331112125e5a8c8fd4b56a99222152c39088b2dd214456a16a61a0c418834bcbe32bd17a097acaf56a5152d465214c84192f3526cb70bda89365bc445ec6587050a97d82a4fefb618a12fcb55b8b530c3f96ab79c8548bf2d5175bc8c255fa16b3d254fe0fd4a9fd86102204fa3aa8cbf256955bbee222fc153177dd640f2fb2fe922fd53110fb2fd52638fb86ce4acc654a16e49e127f10993c8c27c833c8b54abec30cfe97c657b15))))))
(br 99
(br 88
(br 140
(k 8 13 0x49c7cc5c20d4e6196b3b0a75acac538a75ab2cfb0a3ad64e978f98b8b565c047ca769589d2d59650559295f7331065a865a0d5e2d4a4a5dfe1273b07d49c2d7f030bf2768e51cfb25e5fc2ece216811224e90b4ad2f472fc2427493a38b51f7479593b5054d9392b32c99cec20e66f99793b7f85387d4196a5fcec4b8711f57f0b24e13e8399becc60ff4bcf6a7266bf12b4bc97985273d996b50e21f6925388565bed4b15)
(k 8 13 0x10917e4cc84a07475a9f72107b5f9091856a12e7b13e837dc5441c44c456a0f99ec45f62fd0513f2c8f225d12b52227fbeea225abf07b8ba5644551a4ad44b8b5545121747d0fb51a4bec96841ccdf6f98a895ad4a38959f3472062a254ad88bee127f04b3fd86849154cd174257e17b113fc4b68f09083288f91f441a74ca565090e23ebe65b157daa40f6af5a97e14ef915e4f89f4bbecb51527cafe2a25e9707b5789797ad4978f649afe130b03dc2df21270b84921216f9147958938590709828a720c809020c6bd88a24294a765a0214ecb20e234914712e4f95f0b3d840a9d97095a8328a793e654b506f90f98aa0a1fe2e2bc7f2669f52c8420e9a9ea160ca41d04a18833ed35020fe83a3c25f727))
(br 94
(br 130
(k 5 6 0x24e13270c39aa3293c0449893204458fe49c9e130b)
(k 8 14 0x22c42516a712a255170112a4f53e97c2c2046f24ea2449fe7ea1632c2a49765c050b296fd14e29d2e1124eaba2849d29df25d41c565e52d2b0fe97a5ca5a0c1ad2e27c65d55069d0fa449274ed2b53996508af02ea26827cc9c1bcc34e92653cbd071507d5391256457be5060ae8b29c935092f1274bd334fa0d970190c6484845906710cb4b9fe428c841c643592a8907d20ca109735a2493c66421fb4b4a9fe2a27caf23284cbe161ec8b13f0b2721fa6f44d2ca39fe4ceb297c66020f32122a8490997c2c90a56475219b88b1865efd1212431144844c46924067227b2b27b3784c9c51cff2669da575928f419083d8d665c9e5f1953ad427cff9082a5061fe972bc2e8d699a7d132124e15e5aa25fa958a824f094aa7e1610993cf44c549455fa49e12951528b9413e47b2828ea048ba964e7fc854efb))
(br 82
(k 8 13 0xcb464fb07190a32b52fc8c845a8465ad4fb21a7c9f7199083fc84829053edf3270fb88bf67aa714e415264f45096b37464274938c8f993c153e1ec935797e29ca124efb2fc152957d97f117ec2c5a97e2fe2e2fe3a0d62bd274b28cbf8c8bf4147b1f51730cb50bf22e662fe2e22c7f6191d0a78b9ecc35ad2c29e32828a75ab2e4230c45a84b507b8bafc1ec3dc5e6e938538d74b97c65fb012b229e720754ab0d5249c2173d53cbdf212642d0ef95083f94f490fe21aa4d2e17395a885cb5392a41ed0b8bbe57e29c22e427f07f0fe6b28cd349217390969fd2a5f946a90fe293273594642d7ef97d849a8cbf12653cbc4994e99a56126bf8589332c99c04a797d6453cfb9d88725cfb99a4e4cd0132ca797be63315)
(k 8 13 0x1191165090b2a57e2b27fc85f628485afcac9fefb0ad4e92153ad4d229d0b2fc4ce4252539146892a62afb19685c65031d054bee423ec4ad6afd9e8fd8590b2d60220c950d2a72fc2b6421752a858690654aa25fa54bee2b11101419425f849e42fb5390b13f28df65fc555a4644fe4251bec359f685afd3af9095c264e808b50939c8a77cc9c13b352049393c26170510b22485aa4455015489f85a843fd527e8ff90bec1fe2a85844a7254c55f68ca063a4648089f85ad42b45a952953f89f85895c5454c844abf54efb8888594e4853a9713f4e94e21e16a122afb7c90113e84c2e0ac3))))
(br 129
(br 127
(k 8 14 0x8fa671d099c7552b126654c8c2763a6782a4ea4a9325ed663e2962aa119e2a29b132b78fc145491514b334999e2dca90a5256669b5882c5371f4cafc2d44dafe3a0bf50ce25bc759e09951a845bad44dafe3e284bf2d45096a26626d6b1d5fa945aaf62b390fd3591648d3628c5ea2d4226d6a25c16abd4dd542d53654a944c9422656a2657efd4e8a12fc5097ea50a14daf44cd045b83ca9c9d151268f2894dc163e4cd2324699a945aaf62a0734dafca495297152a50ee4b47da883eafd5279588a518c5392b5a916b713b5a97efd67c842d96a2d4a74b88b24c82a241865ac1512294a32fd054e962711054493a58cdc4ae425889b09b3699c8b8292e4dc9751a9e3e30c4ee42bd14e14f3b5aac62a30c8b0fa1ed6a6185ea8497459c45295a4ed7f492762046314267102979583c96b2b25d16a712353b2d9f19)
(br 134
(k 8 14 0x13a99294bd0a5a78a557d2c8f89d23e67af683212669ba8e0cb90d1d5e678b78fac43789d498fd2ea6a5288f95e52a6ca95884257a58a6c8e9214f92142562a9918a0c84af27c5e94acf1321334190c7c2955e67a3eb18ca5c8593a27a832559e19f195290b21667a3f198e8a72729516e84cf45063e26cb725c9f47d3a51d1f538b767c857a2dc5793e918a3a6d2b5356f09053cad9e27e76282831c47318d6f1958ad48ea164756e4753547c41c2d322168326d4a424276831d1364e51985a9485a6526132b742d9e29a9bc2484a66a91370fa5aa0e771905aa0e330b232a48a52128c9f4b59b8a9265094aa6d62bf29e588b767a1628f1f11f44ade4233c95c2e721264194e2be8e55c5fad66f0b045cac93a3b3c576829a8c32a30b9bc7e3305)
(br 78
(br 95
(k 7 13 0x67a0c232cf41a8c93117589177c88c9f49ca32b58e8f9272b72a42c66620d9e0571bce36f49a6f199d96c3e4b1061102b58ca7ce2424994cd521018ea3e997e9ac08c9f25d5893216d024d3f4122811b6327c91554a950627c8cdbc9749c2c42e0a4e519425024fdf2126832ae3389e7d232811527ca125acfd62464810c2a945c8cad54a9b)
(br 90
(k 8 12 0x23a991238ed646791f4d8cf47d375b9377e84d96e23e9bd65fabd448b332c33c9f41966fd116b74cc848596e2dca0a049f5884d96f415e885cb43799e9fcf60b091054f848d2a40642bd475059385663ebd23ea54d9274de1620b3f2428ed4c8fa17375bce48f9461fb3732d1d4c8b733c9f2660a13e67d94fd28e4ceb2a0d546789ba2c7b20ebb055e96220c7b2c4b7c74aec1499a8e9d9330a3369172da98619bc9f13e5f9bd654b19)
(k 8 13 0xfd098a6f5719f335288113ea92f5fb5919e4f816d3ebd268cf2ca6793e33e82bd7e8cf136f91169f52c8422c994f899204f96789f33d4aa30a34f8a36787d52ac426b1948e4209b99c8e7e17b197e90946432c9b91a33330a94c8a95e8a923e9b52c8450632fd9ba5c37919619394659e28c5196e67cfdf24dd1f33cfd16e909fa91a557aa109128c5bc75239e82694f529bc379372d92252a7e161869b26e892644d86f29cc3448b74cc84154a89c445adeae50437d452230c4da0d460c338a9642f908b419535395d2baa59bc663e0daa7085a0ccb849861eccb42d19539549095d296327c841947539c853d07274fe12712dd9f05)))
(br 155
(k 8 13 0x17e8287d2654615a5ed045fa0af930d6c5ea0a0b590af42dd8705ada243e6323f67a2d5191022f4e7211168285ec85095acf53e2a4b73f47e9ec5a8c382a6e3ea706552a9614a7ea7b1f4b81e5f2529bc52852be67b1f052be67a9f509192f4895a89ca94b71f284a7c52c7ca98c31916e14b1f538a54fa4422632b58288124d7f0b07b30d0b27d425f96aa689714e5b89561885cf5212553ea12fdf225c4f9fa3f52aa110b9e86b22642b55e8a128cbf3f45197e4f91f465865bbe448569968bf27dfa13e972d485afcd642d1f106485169f53a944d94e2768b4f84fa5c4fad4d62d52abd32c0445d234d96e13330d2e5aa6c2460a2052e5ac2e3e294bd13284c1485a324c90b84a5c294819090b206321cd6eb54f8931526b0f22d50249c2c21290cf52d4a9094845b9cd6a24709465213ea6d7eb1)
(k 7 12 0x27ceb0b0bd579218fa9c278a34f92114f859973357ac4578b74c93e4854e21c6b5292a245621f546cf12714690c7d4e2c445b3ca3a4e8f86d5ea9d0626c2453f0b33c8fa4e48a42a737c148ea0a08358c9e1228282b3c8f99e8924e5bac64215e4154e51a249dac632b5099c2c90a2e99a6d624648fc2d9ebf)))))
(br 126
(br 95
(k 6 9 0xcf19eff27426f1f3ee7e27e671122e405527f8a94e88ad248593aa929699c661aa515223e43666612a480d2d4657842d669d266ff13a85c352e99)
(br 125
(k 8 12 0x4251717a67c8409f67c852e54c444cd3e6789f0952b53ecf88890a2e9512a8bc2ccf4c9272165662a954bc4be162232167cdd7a7311909f99c46565051d44488cf6428b897c645ea3225e23216792f1094acad178584592e5792abd8aa044aa2e12e8124cb7909218e9092332f0de1cc974f893a7d3f8a89ba5d9f215ea745792e27666858af25d9e5289f92f4b04ed06672f0972a65e4e84bd05265062a4549d88997a5d9f215e83f95e1cd3f3342c06927d2f3390b3e230d)
(br 90
(k 8 14 0x2dc4ea7c8692a6184b9fe8b4359e2546514eff1a53f11101112cf90890c04cf4f888a8c292acc063a889cd2a12e41c84566429f242b34e91f33dfe1064ab3c2559f1186a644e8a733c4c8d29d3fe424461a242aca93371fe869594ec653ea519e8aab2275158e829ccf9bd245b99e25c67a8e6e898889d33c85a2419f3744c461227c8ea748ba22a6ab31f14b4ceb286b3c95ab3158ca0449e9247515ac821289276561cc9d8bccc4ea17274568224f4109b9989d93c665e24e9d09799a2b0d25605d3fa74810cb26eb27325e660b7a0a764f1905393f333991f33d019383493a44ccc328e7010991a5064a88b44b3d2f37908a7040ace4e7f24e3fa7e13ac329e5e455fe25f194747fc859e8b12733e4242c22e42cf9b90b4be1a117217fa5e96bd)
(k 8 12 0x1533329d0910d23eff54b0c90a1acf09d4f9a47f94186890acc27d1d90aa53a990a94853a2a499c85fe86a947f890a940e6a727a8fa02a34ca5414e7325e424c91184a7c90a0227e22a911126449e1680c252a29c45c7d0190af66ea114b8b952908a71172f2664de83215e9112648a99e8124228e1a4cca38ea7430ca74089f4e8811469d8ba1aa502b91f33d864fccc13acf456832790840a1a93a2caf97af5061fe4ecac2754b2111f33c99a753252d2f52c347f845bfd9e4ad33266c34ec4ea2a32d3767d04ff9089b4ad3709b99c34ff97af52f19))))
(br 132
(br 134
(k 8 13 0xfb12e5f81dc9f22d3b19054a752e5fcd532274fb7c84da745792e54bec48d2ab50c62ca44bec9d97c657b331f65f96e0b74abec4a96eb5107195ec544b97e09d2d6671927eb712e5fcd5324d52f3ecbf7c84b96a12f338ccbc4652f215eb3ca591551a664644d854c8d3e651523e89f1f4a932a8c978814ce461528148e7e464a948ccaaf7d857d1c40a9b191234ae2a48d2b57add6a10254899a46954dabd7e4ad334bc7d97d266f9968955fd1ca38af2fe66678af33cbfafc8c3ee8e534f991aa409b4ba38652743ed3e2df2b3ecc74199c652eb1)
(br 78
(br 159
(k 7 11 0x81246bd8aad43e4a958bec58afc16ebd5a8bd7da0a8b19e205620f967a84bf9a91528467a028aad56ea30bd2c45897a5d2053640547548cf297079a859a6ca91f6bd266f98a9430bd406876115280cde469716a828832d497a38a117a589fca30256c3415ead62a14335809371f226b375ea0c5ab2d9f27)
(k 8 13 0x12f33c7c9c50b17e2fd0190aa45990726a8cd1d5f33e567f256406468a88099f1922ab7a5a8c8b84f91719908a32842a532679234653e9713ebf9a88ba04951f627d2b4b97ea9588b50419365f1923290bec5a9427f2329096f4de56975e86793e27cb13f946fb24291a5df3331172cc5a906a308b3f96e14665ccd3e22d9f2112154cd53204fd945553efb90a0c4fad45a848d3f5590a5d622467d96b2f2c44a8832d49758dac2f91622df6247214b84d8fe5bd041bcb7a0a6f3d5a9357a19f3716e28d9ea10a75e897588a31bd6e24251d053d4fbedf207f26eafa7e56135f33d07f598b7083a79fdf217c959fd7a1bcb520c7c9353f0b2aa42d2b32c834f845a7b3726e837c89ea6c4d916a732ca993e19d16835eb3e0b27))
(br 64
(k 8 13 0x11533d0b12f45e7a45d2b8aa8c26d2b4f5624ad23679231f65aa332b8a9058589eac4cf4548bc2c7c96355a5abc9a84baf63225ebd3e5f645d7e4ac2f4a358c5d6b330ca4bd1748d335f96a8292b1365bc8d9e4acadafcb507d7c97afb8acfc4cd6224e99b3d0b13357ac57a2c493b3c93c2e0a19e85abc5393e678af5e841abd63337d85eb3c4164f0b2173d097a66959cd4b579461495354ebd93ac56b5324e17a4853efb2d5199980fab593cf44fc9f2f52e27d6a5fccd6225ca317b6d2dc2f52f3526719146588a6ad67b276788ca2f3320a5ac9e1737)
(br 57
(k 8 13 0x91a568bdac7cd541f315958a919ef9a5a8c5f8bd588b12f49a48c5e96291ad4829624aa5cbf318f9aa854ac4bd1f355a5abc8b8972d5320b58ba543eaa5620954f99efb7c91925efb091a54b131ad57b3316a126fb2fdf22d57a8089f1f6f9246bd67856a0a91a5c25a91a6d2a26d7ab50954d952bf58cfc2567a368a32dca93e89713e27c8b80a16a19a90b13ecf8892713ecf42e0a49d3d26693c2c4164ecf7c83f99e972fc4194916f215a8999c4bf56a7c9f863222406473f4b84fa0c9713eb593a543ecbf3eaa56209f1fd0b4a84fa569758ccc29ab55884fa0a5aac61680844c14a12d67b270b5999276782ea84b580cfd7b37)
(k 7 10 0x51c04a712a7c952c3022e6b279ea1628e029f105243114d53e49ca37cb3c4b83e5069728d3e49c4f8c69593d4ce7e974a8519f552b104f99f2745867c9c2c657334b848e669713701127458afac527143354bb3e7ebd)))))
(br 127
(k 8 11 0x26c2f536b50a529254ac536153214fbec1114dccd191865b99f4b5a89509f5489f2944faa667217da2c3ec45d2d7a296bd232b1868619dc8b0895e8ee295160774dc8c5893efb54cce421fc6194a3ed7a4047dd25629b0b1968bd2c5f6a99fa5c295365b8a529d522a4a52c65a4454252c91a96b714a58a6d6a14a9b2a57e2830d16ab18c89f2c45254a58a6c9192390a2eb70b186a471914a589338eaa5f6a3)
(br 134
(k 8 13 0x85d2d6a4cd7e30c22e670b7dce485a5e408815192b42c5388b5acbd5e99c65410b5266bf26657bed364ce16194b52bd6e2fc5794648e42fb5494d504bf4bc506468f88397a8c528fb4acfa4ac9f5aabc1f4813187d9c47d97c4ea0c57a5ecb3b81c4834bced3e12e5f9f64198c7d906659dc5a9f68fa7e83338cac43ca8226d0b2dc91d248596e42cb7a5ce56a524a91125b953217d8959fd2f2425069622ca72d65eaf141908970f3419784fa0c53a5d63338caf413f232956225f33458cf17a529e495266b15785892652cbd1751897a669b25ea90af9ea5f0b23e19e49d0424e8220ccbaacce5f190a913641997199993353c8d2e256153239fa5c2565627eb191abc42ca94a8a942d49246a3c6563330932dca53f854ac49314a919fe7ea37d88fa46859f44d9224a94a51c5c294498fe9591bed7ef9)
(br 78
(k 8 12 0x45c2a6ab212723ed533f24230c8bafcfb54827df7554ae32b107dce44fc66422664cd239fa4297083464fe47642fb266bf54a944e4a94b84ae669fce56a09f4fe42a97d89984fbec26d064f218caf44ccfe295334fd162954616f3f16ea35085b1867f4854523e95ccc14a2c63e9b998a553c8c29e4e14b274184dcbc6b21cb12cab093ea599c652e23e2954b8ba8d7e12e15c52962833fcfc5396e25d61514914f8a527e5b91952c8495106b13fc9c6793e5389f358cf0fe9f4a83fa6c9f25d633308352841c9d3e5f89b1427f9fa8df6f9)
(k 8 13 0x54a32b115a4fd174cd7e27e8ba6cb749ca99188ba56af4cc4a87d2b4fe54cfdf71147426d2742ca94b885abd3349d2316e2569fce4ff4b5a8af49e324fc9fa5c4a8448f3414764258abdf6bd14629cc35052d4652e5087d14b51c5d7e0fea322eaf041abe9f330cf4d95212a529747d2b4ff3f2422bc4f96e7f4a96227d47277dbe45f92a5a85fa7c4fad4952e851b0cb72a4fa0fb54a329f56826d52bf0fab52571958829ca37d97e13efb5052a5d045a0e3228caf33df62c5234bd7e7d7c8549447912753be458849df2b14850719054c84a220e3229c99a4e9f0932dabcf2fb111a4891c451242e72484b18cad57a73))))))))))
(br 126
(br 90
(br 128
(br 94
(k 8 12 0x35a444ad3c9b873979377ba6c49d6d12790a6f594184f98e832b28ea569e11b3d9161214fbec0cb594fcdce66b1ee7f4da64264ca8e94f0737da6e9ba489b25497965a39965a4349504ac9e6e9b12ea5937939966b090654c9ee04b9ad331b31c25c8b8d98ea5978718e93726ef78889113a9b1324e91b274979ad225906793a33e6e834c99427697c6d222669bc752f4e9c6b319109213472de4213a485138dade3a524a4c266a11da4c4ca4a3af7888b713549c967b23a97aa66f1165994e444b71ee819bd3618c6f4752f371333f8953dcae29caf3d837cde3a032a5cd67b9be5f1b24e22c889ed1d9b9279a8af1166f97b1eb289)
(br 82
(k 7 11 0x132971974b94c849ea5a5666e2bca5b3e5303196166069d13214b81996530d1960decb358a153819479a5c0d9eb90819653a1039bd64207372be431924e4ba0649c97127564f3034183ca0d5f293283cc4414e79419350f3590ba1fcf4d70311630a85729f07f4b91129f032bcf665857c9c50996971728cc5516c7)
(k 8 13 0x951664a97263b0c5092a08cd7666574af291372b835cdce7494889113d35a55729f2065791b0fa44c459e23e81997296189d59881a5ca16388d8bf63a8426a5bcf54220c48afc9a1032beb22456f212133532ca42cd222454232c453e750b9818b95986f2e53e5b857a071b2e4b74a867c0d0d2cc4d8af40d9e950b68185b2bd0337a7c1f61a2fd3e40d2ab79490d2e4b31125ca542fc9b4891d4a8bf2673d5ca7e221ee679f457c2415d6e59a242bd9e296cf051176066b4fae66a8d0b74f8912e527172974586f5983dae4a396e9110622c833588b3784b1bcf7598188b254419365c8912e5162e52b03172b31365997e5cc343f8fb41895236bf3d916c78885cc849544424e4bca44f9ccc784973351662fd8e46c8b2ccc7aa92b1d5087b0e68192e25e1a2451d8d88b1ed8f2d243190b790a1a63bed5e99)))
(br 140
(br 94
(k 8 12 0x4dca093f212372f0972b2a0974fe4f813753ac9cca9953aca5e5e9d112266ca274650ae3da26b214e46eb27313346eb297978812b29d2a626f032769bd4eb28982c7c81a36869fe52863c9d2f26646cc793a5e89acc5425e8b1372a72fa5879998486cb372764e2b32181a0cca564af14a296b29f11d45a9ce209bc9d1647606a7093c850545abc7d9594151610353658a3a22accdcd69744b3c958af13b5944449d374e8ff509fd661c4650fea14f9270f681159444f6895389b93b27089acc55361026509d3da844dcb6258d625e8e9bd362748165a252ef7)
(br 64
(k 8 14 0x9745c34b345c5ccac6193e59a2f5923686a2e95ca4569664fa57050f728cb995c74538a75b9174f8a327d9e13e4bbdc8d89f99b3cb71116e5053313e999c456667370a35293e834e8b70b945894a7a8b8ba7d4e20c489723ea2c20cfaa313e4b9461ec275467d418fc8d8a4c6d4b948839d9114a441973599996d9f03159598b328cb74484bc6c4f92f2b7b88b1ed4e20c99a4e8d9728b0a38d8a39dc34485164ed3d3dc0d9eaf13a1951d538ad09759bdd86274a51ef0d0979381c5875999c0d9ecb)
(k 8 15 0x47533034344156e4690d52c544c881a645c996a5908a586a743fe064850d21a7fb2c4863686abd4aa715e659724c8b95289912e57996a58684c94a650ea52a9c8e89d1d6b2711228e932890ea5290d469f4aca224c85b52ae606cf2925c93a08b82a8450c454e1425d294ff7b85094a1173349e22a78b8aca7a1953d889590b33d5285982a9c2e6b2116b952a22cf818f74549d26e5b8a17f9d45ca640b6508e4af3297226e1ee678818e53a832d95e65206b9aca96421feb95042e65299252a519e26d374cd1b7bc461a9f1725093a2932956481bfcea1eeb9206ff468b924ef7888ff2525663e9d0ff508ff6588d25d2788bdd861065c9594ec7c889fe57bdd32b30f7274a11427bc453e3dd1a14257bdd3220665a7457996f712e27ccb22aaf45a9d4ac7)))
(br 134
(br 148
(k 8 14 0x539861f48967a2c569729f06940d4e2925b2bd2a4255a40caf14e693894b3ec7ba06a75c8cb23e1c6063ed4b65a742e5a6a5996f761881a9c28d4e7d25469a06578fb51a256e3dc85abc7b92ecb089b3a7a3ec0c518a3276977b87ba5d97371169993f4bd5efb67a04206b94e848d2484922712e5ee2543ec81d2d729d1a632e96f76185fa544aa256e2bc9740c40cbc3e8fb5ca545b9fea315e65bdc81afd9e8d0d28195e4a909206a588b639a51217f1f276639166940c8895efb1fe27cff2fe074b5ca6432caf5393b2968ad3d062067b947371974b2067d86925c53c0e6e083524d27f0d2a732e968b14e57b1cfa29c439ee9728caf0a792d9da0cb652e0657a7cc738845cdd4b1039e94c22d3a40d4f2b13e41afd72a5)
(k 7 10 0x3fc2256e7f91444a2b7d5341729740d3a1645fae62aa50f24c87d8ce2de826924512bd0af19e7ba3682274cf19eaf19ecb9a88914d297354a92f4852e9d0ca44b3c90a5644814e4ba266b2ba5bdd7b09025c67a2cfa69a489bbdccf4c8469229713ea717e0694bcde7acf5c8bd17a146812f48b679cc5e834a16812f48b67a5c2bcbf8587d2fd2d67c0d1311))
(br 92
(k 8 14 0x2be57050f7526571d14e67cd42fcad2753e47c3fe562b4bf8fa7c8fb3e0a0478aa7a4f606a730c9b88982b3d020733dd5e555058fa240f6971ccb324e8b8f8aac7e069d33d320bf8fa7c6393e2850325e7fcad1f4f516a704ed2e2da06834f916cf12e2569ea5cf64386521c81a0d3e40ccb11fb096d95a7a6945a754b2112a40d1627cb345c42d17039b84ed3f50eda56a2c19e53cf66a9f112b313222d5a5f86597c288d28b9ec0e0a1171d30c5190345a644591d63a06217034c90b285034fcdcae850a9c8909f9da87618e95e2746b225330513a53a0630d963dca7a4d2e561064592b40ac29f31c4fa8467b2caf0bf67d25f729093cdd3e23e5fcdcfb1039bcf44ba0755448c727a8b2561cd039b91b4cdf69f538af102971f69ea2c828458e7359b9f69f40d9f11)
(br 86
(k 8 13 0x810ff2a28aa063a7901f71540c4c9da0b1fac9a48e84de167ba2b1da48898739b98e40d24d3110d25644a9ff1d20657a044087bcac82c7ce24d4813de6e4853521c81539a6c211d468d26f44423a5b1a66e81a4ca49993d4454e23511204408eb4985893c45ef0910231c4ea04d21a62220431cd311a485258f0b3de121fc1bd4265a7437838a7c958289f11a40a55a71f13efb94b0c408692b284a04524af84cd53e13e40ca606cf)
(br 80
(k 8 13 0x7b9a512bd264264898f8bd7bc4427def09135295320f763a66222dc9aa7c4ad1b4f87ba7d2f1126a8d84ba4e7f639ee9984815e6553a944d5094cacc9b9067b98629d4ac7090a06754188326b377b8439165720d4e9f0414e6a72dcba3dd329594cf44453e42d324451347c2ea230b5e89f2dc99294858a716e89909eebd1212fd153f8bd4488faf426e7d9767a89a7d4e132b32f49f7bc463629447532952cc9e97e254fe05d2966939cad4e4adee9f948529fc2fd0e1a6a524eb7cacbf3f8bf1bcbd44c2c34a224457a113348f28b52a9c8889f95bdd8f49)
(k 8 15 0x75135027cdcfb94c84d2b713744cd25785188993c3d5ba4e4b9a4af9082de6e6981a648195eb3121949032be6a44cf788b1c5783ed466940c51abd6e3ed0940d9e8103dd325babccb848cb40caf1035b9744f986448cf2260665844c14fb57a046791281a2e33cfa84a3444a06224fb57a665220a244b733e6e7dca47b94f0919e992121cd034c90946a2622112bd14e678bd44c44296f726a40e23379e91123e7b91f3de6f1d02fcdd7a15f0b5bc2512811024c884a25155e899184264cf9b9f73d1f71517a40a2e2657e8988c6c184bf1333d15e2bd7a8985847512bd8a8af27cbf17b2b7bb1c3ed3e19e7d4751a0af7b8b753cac8ea250240c7dabd1d4cca69295)))))))
(br 130
(br 140
(br 94
(k 8 12 0x1035744849bd4e4e1ff314de068927420d3a24281a0d3744a6412ecb93b0c25e364dc39a376511b95a24959f29d9387fcc44ec9d3781a9c9792f14f37a587322c9706522517378d89ba3429c8b9ba376510913e8ba9a248498620c9753871195169d9391b08353a747f85ad16834ecc606cf14e1f34546c9a448a74e8a7978912648909737b2c4b86f5064ea7958a113a2cc9f25d130916649c734da64888731363da75f2a79bbdc93a0663a360e72740cc746d06658286bb1318e7fb2d162448d284836192b7d87c9fc8b14a8315a7912115b27a08cf97a0495a4e7da242aa854f15)
(br 124
(k 7 10 0xcf0a7ae5264dccb15eb967a2c32972990a13298e132b9498a12e48fb0dee2bccb276c70e24f4c2b9137a789ea2d424a537659954ea5137678934590332c819966f196cf15e40cc725d96a50e64ba4d4e29448972639bd86ad29e1728b06fa7a6526127a79eec350861bdc9e9062e53204d45ae4836188325ca153c9e3e0cfa7a2c4f5729923ec326e5656b8f99e276959bc83a7a9e069d)
(k 8 12 0x14b05ba764f1f45440bdc0db4b2bb5749849b4d4e49cc35742764e445a6a78f95f2bc57a062a12640c249914249a9dee9f0cb7b8a7093539b42bd031512652932f79582e516930c332dee22d26284af116cb1163da4d4ea5aeb1c425ee3ee2a6187da36af32d9e186a119e48a127da4c1172767b2c24e4bacc9f61c7d3a22c1968b8a9ee7b22a2854e4edf69f1968fb0d4b2102b4a59b84f49bca6ba8d5ca2c9949832dfea7a2c448b5c7d065ca645653d8fb0d3a09d419962dc932529ea049d29ea55ca2c5cb0d9e34c6f0dec312e36b3c1212ed65069f2644489a33d2e27d0681102ad06d3fcaf65881a791f197298e9862851d23e948a19e9b45c93a834fa954f03)))
(br 92
(br 78
(k 8 14 0x40c8e9332b4f45398622c4c986b315a9ea7e3f3512b619f6951436189347c85a3f5f1467b92f1d2648f9464b91f08345b2e4f354f8c312e8fa656642c970ce27cc3acc54a1132931f6cb63841c7d0b27ccf0835299e4fa9c858b5a2e3e9924e8a867cfe3a8fb0e073112a9a96e2553518e55d3e4acad264ac63841a7ccf93cd5970920614a8b8f89f266122b51f12e4ed1f37cad8632c33d1625d3e937dc8453c30c81d3e2b5f1ef1d9586f20c24e81a2ccaa7049d039a995161952e41b0e3e2650925e93c4c4189720d4e06f9392f694c86f1163da5c8361c7e7af9)
(k 8 14 0x27c265663ed354fa248aa224ad3514f8ea3e9ed76524a5f626a4a53d95a7e1293093458c34c606cf0a7c549ec7c49e7b094984fa2d9ef908d49840cac49c2c49bde12538a725290a4df640c53be59e22c9119e8d61ab43089ebe4c7146fb1f28a8348f29f1f34f9489f13246be67a8b4984bc0c4c6061f66590a2d9e25cd329f0325681a7c25cf649b1c4852629e4f9954227c419a74f34a2d4ea51f615efb5b8af12b4864e1a65fcc6071f4c80e7299592b4241ae3ef94467a1ae6299276a19210def98fb0dee11b114a48aa220ff1be3a57cae522bdf34f25640d114849ebe63e16d7ca071f1a65f8611ccdf2b94837a2c7385a649388b184699ce560731863b2b7b88b1847385c244462a94893c2c9fc5642fb498af1276593181b0c4999657bed9e95))
(br 86
(br 132
(k 7 13 0x63a366f34c1966f34d4e52cfb2960e6d325cafabcad272906f204ff1558ea4c4babe56f715e65869284af32cde409212beabcacf949c2c639f232c34996a79487312d39b1c284df27859277bb0c308499cc81449eebd10b32d139a896c4c485262252f370e65792f315e9f2cf)
(k 8 13 0x4c53d13161bdc819313ee42cf0c33ee7e1ff1514e61c7cb319e25cd38aaf452d278588725e2ac798893a160f29f22e3ea724e7f8798fb0c8582f49f4bcdd9efb90d645e90367a562b269a041bcd38f93185af51640c69a7c889fe1ec81b2c959ccde2621a6f24ae82734baf54e15320662bd21625d9f217da24474af9584ad26ff26e4ad3565d3c85a6e65a951615e32d172b40c22d96c7040c7e06cf0a58192131c659272b40cde069b0cada69f5381a53f3506f93c849f86d9ec0c0d352d3ea5206398951b69e6f3fec32b0a732e6a4fd034a837c9d0336cc58627ea58a74dec29f0a732d3e9f84094a49a7e6f2118649d4f4dca74fb1df72909314b94c550b22a49c4c4a9971f4582964e81cdc7b92b25673939378198e6f196679275e8e64e98e975391347c49d3a22d031ccaca7a9d8f9bd86f9))
(br 80
(k 8 14 0x2f490a644851d7b98ef913f091ee818998d92b639352cc27e1649b1c4488b49c0c618da9d0a78189332c45a9d8ea50fb29c28b0c40c7353926992a8a727c3ab0d220494bcad0318649b1d4a9594893acc7b8f746c4453e49894a9d32734a81bd86954ecac3a93e42d324e8f746926c784853a4f0913e5b9267ba34a50af398952963f2914ac712784848c7d869d7ccf43fc4ec9c7fc0d7a1cd031359392781c2c59bdc22453d4606255eeff045a9496de5512fc9592b9797e9385b1d3231c2f6962f45ea764e58c969272763c2c93bde12196c32cc42cc35291ac71865393732d1a9f0c7398b3126c7938c3819b44ac5fb1eae31c1cd264fcae962649f31e4e3ec9d13261bdc7d932930c37b9269f9f89d16b58d32932aea781a565331)
(br 74
(br 152
(k 8 13 0x22cfb30ca71f653a042bc9f859eec72168a9214fd039b881a7f157f85793f0b63d641ff1517a57c9e6a95915474af8184e9feb70e64e95eabaf51649c5ea5cd31ff210e67fcac7fc0d4e4dc57d4df68918627e8b29c93a7ec3598af0f7529dc4594e932fd8e52c1a74fa58a7abc74ababe562bccf16e679bca5aaea711f4feb2c381ca4638932be5244488b0dee32c2a68393af454e4eaf85c247b87ba169318ebda591f256f742c859ef532168fcdc2bc9385b1c2bd6663ca64e47494a9c14e49da41aed75994a6e55dff1f12794a6e27cbf63c2e0699)
(k 7 15 0x6794f1b47d2b2068909fb1e568d9ee46c738fa06990af458af539111a65f95e81c2d3261881a9442c9f1bc4f598bf34e5624c8981a6434c97958abc2c9f81a9c59a562dca50f24cd6606c38f8af0af85b1df72916646c57c9c25d4f136385b93e9306f25d4f1132c12f5749e16af95c2424caf93a2a49e1224caf32e262642d665c0cde2952ea710325d4a4eb0e3ef9))
(k 8 12 0x425310af84a049893d84cd42169998c0c26e7fcc5323de12b30a76796e4b453c7ccb4f92d14e1bc974cc7ccb5985ba2c5ae3e85a644f88367a9e062dc65cd49689892e998f996b314e26494a9e63039ea7442e4e15385c9c67d2d2e81845a6c93a064bacc20d164dd2e81a9c19e85a5ea6af4089b11f4550ba2abc4852b939214ae9647e06a73984686793e8b418df2734c9b93753c0c8590ba08cf11695c9d03538cf7d82d72d93c2e12974e853a5cd305f4c89753c0dfebd))))))
(br 82
(br 140
(br 123
(k 7 11 0x2845098450a9c49996a918629c50b0d3f210af32d4e4f4cb6183b9334fa4caf266cb94865cf453a631b13f371964b9533388c341435d498a18d8a10fa539429395996c71014d9964c87b25697538a114e4dcbc26c3bb2d2f3361af41ecbd13e63a4e964bd3313a8329c4fcdd36172932bd3326e8983ba4d72991455452e285a6a79584b9d49312e6111f4bb0c4ba9d96f9)
(br 103
(k 7 12 0x833295b53061d4d2f1309b4ea372f17a0ca8b658a705cc052e20ecafb09bd94ca8b9788b1dc45b2cbd6184199499ae4a71721c4b94bb0c173015952e57bed3f210fb9792f25f2913f11998459493b97a57d35118dc34a589911a7d51827e9f3b418a30b69761894a028d29ca586b16c774bae494a1a4ea42834590d194909112367ab929c49d2ec31293c89743ccd9703)
(br 83
(k 8 13 0xcb274fa5e8b17a65b1c19516af12625e8b1171b5e8bd484f911b8ac355e3e47cc7caf242a586b26e7a45a7e06830f927cfe578ff2be0613e7ccdc8fa5e4fae4a5bfc90a5e174874853f1b4583c897d1cba8b63a8440cc31039ebe69e1361959650a1c8ac8446e0628456942328a141c0e6e09ead196652862f3d4f84a60632e1a9f4863e454b931c1071b4f9f263a865ed30a12be5e30d2f22e1a1031f3fe060a1a5a5665d7cff21a52eba50cbd8e44c8f98721236639014349d7dcbd7a1425e9975f102af11690c7c274b931cba86cbdf297)
(br 78
(k 8 14 0xf9184972a5011f24f83e5069f4b897a6c832fd533309f13ec390841b0d298684192f337c8a98bc7c53d173f82fdf6c745d0d29ef9a389b11541a8c97152bf9984f946832fc5642ebe666978f9dc5489f908a98b87dc55298688ab4c99a5c8bafdf29313d5c8c34b88f9f4b969845d3651c7c7c9474f1334588b8ba7d0612641c7c7c8fb4f45c8e9594dccd7f030d325e5e08bc7d3397a6c97a2a999218fb0c1ac4f3886b3ecb29f41af427b0331d1a27c45c0d0622c4f1fe871069f69843ccc486b261c7d2ecb)
(k 8 13 0x810caa94847faf47d889ab586c7041ced2ba6a530d14b2fe5227b1f8692763be43583fbee4230c549fe2e22e25e669f30c4d996619334f9ae0617e22cc34fc0d7230c8713e97a2c285167f63c042fe227c84fd2c41cbcbf9489f4a4f94be2a09f699f2610ada595281ca499a3e97c547623b0314b86865d2e2e15a3e96527e2f4b81ca432d1345c55fe4bcbf12e264819f2bf519dc51aa43086128cfa43486a2aff0c240d21434d71f3ca2c196959e493bed2e266610e2fb5184ad214353d359e5169f5c84aebb492567d1c41e46145a9e8ba7629e4fd2c8b96daecbcbf95ae41c62ecb07cd3cfb150a18bc058e93)))))
(br 125
(br 128
(k 8 14 0x13d1dcbf2534b4549497ea921a4349ba5e2226f212f6b24850d262acaf53213e9749ca584a93eaf32e4f1709d8cf45cfc4ecee45d2d2f0d948419ad134c46789b20cd72125a2273f98c449f83f99e4fc867628cbf8889fa5d96254bf57ca5526506593f2112f27c97a7e8b4bc36520fb1d0cb32ca4bf54a7413f6797ea90ca5fa7d2e27d1124d464846793e6599467d3d16b90bf3d85793ea329c6b4a87b27c3dafd2e25449e5ac33f8509fc85a2aaf216254fe49d4f359bc50a7d16c7)
(br 148
(k 8 12 0x638cf8d8a78b94b1972785846c544fe2257cac8895e65b1e6216c53abc4b95e33cee65a042fe1653b1e92950954dca74f84dec29f19ecb9089329ccb15e4988b34caf53cf62e15e8a9fc4f99657a9d8ead14e25ea790853a927912653c84bf4f8a70fe4ad17539952a115699fc27e7aa763a846589f5384fd9697242485968b678a924251a7c27e561e62e1e6428b49ae424e7e4be6627465a9c93a593309d296934f99f3713e4e85fdb59f3f13a22cd2266cf3b856a2c77498cf29d5f2f4b8959e52d0cb4e8af679955228d2115ebf0a49fcee658339168d49d2e2b0d)
(k 7 11 0x1330bd9fa365361acf21a2b29f2bcbf51c6595eacc9d8f0b2b231e3b1521a4ea7a31ca921a4ea5c4c53d63973278585caa446d5a5361a5ca5d9e142c729b0d19649942b98ac843090d27c50b1c979e90d31c409522fca9639d434e1a4acbf639861613d4bcdc9fa4245c6cb90c30d6791712b4a95998a7b1b142c712b4852667ae62b11)))
(br 105
(br 134
(k 8 11 0x44488a9c308d22233d222614984f622795394d2362b4913a5397e4552690845a4ca788ae424d161275d45c7b97f333084ba06795388329d03172254833c89f45c4aa2d1a9308ba35261e54ecba586594f49a2c8f91f24cc2819b44ba0683b4820d3e32d1631ce29d1034a86145c24a2d5a9306d1967a27d4fa586997a9e5b2913a7b94e4bc53cac96ccd2e297334bc9acac2fd4b32e529ec5c0e3334e94e4f52f2fe172d30846a4ccb57e2af9)
(k 8 12 0x3dc7b9fd424994b484f765ca488881996951ee498fe27d4ea194865a04a17ccf44bc1fc8750a7d4e15b0b1961967956a9d0222ea11431525e5fc2c90a5ea763d2410ef9308871968b4e91110e45a854e22c37a5481a164ce3b2117f1107d5087d1bcbf46be526b91594ba2a14e9f22c65c5e521429944422f3729cda42d1740d2a22c9f40d43299e8254fe2554e9f0bf116ad10394a5526ff1694d87f29c53cdd6956a069211545c5c1968b4b8b2a2e2b210a79e845a9e43035cc7c17a954dcf73f91132c45c7d4e3dd1b14227e4224d8e5ec2e962f461bdc63a4c4a52a63a9c9d4b85f9ee56c4453c6c50a562557a57d2f2fd8f0b3091f4a49d11da79594a44fcde3ea78192917a7910332cbd3cab430ca714e9f22c3fb1e52a109332d1624ccb638acd3e06b918e142c75cd7e2b31))
(br 95
(k 8 12 0x25b0d0b95491d4558e4b449d2e1b2910d96a6ef92564acc2222614f8989721861a1960311549014ac4ea6c20c9394c2e0622b2b4843f846ca5270d09bca662252938685b1ae0303a586112e9f12930c3409326dff0d94c0c9884db3c9d8689d0c26580aa65b3312a1370d4055263885a569512ac7498f931d421f2931270b81863a8424e069504199552216a79960663c040d64ea0d5224c95a17334b835d4d0b81c365a4050d146c70c780a1a7719e42d07032848ea167ca0612b293e61a1318e89586ca50142d8e93a5a646391b31c8ac34fe4353a22a434b9a5a8caf05ca1b29a58b94362ac740d2646c4da370302353a8381903142c749d2e0317)
(br 150
(k 8 12 0x13d3298e2526531d860ca2066561cc461cf59e4ad0331c8da5263d24485033e4ca63cf54e950ca638659172140c1a642a4af49bbe494a7a45996c753ab44852f44d9e07d2b49293032a0c9590b3c90a527ca76662551f083949f29d1063e832ca52acf6192127b112066393d4bd4b45ca499a5ef953c3422e425497a81a1a136486c2a921a4fca66619e8da3f0327a90a268fa5f0d6189f17a1de1a991964bd361949b61aa53a1dd3d2168987522e4e27a7529e5ec363c045393212ea77c903099a5e4230ca5a9e0701948972bca793345d3e7f061a4a529e84b9ec81a4294a2ccaa78d92907f2528ba588b4b92181a9dfe10b4bb0c7f25698a7a9494f80a4c52d2798a5253e0229e29ca4f99ea9d8ea1)
(k 8 12 0x31c22d174f89f53d8e7f08b3294f63937011169392e2429f81895a7a8b0794b9169f5c91744c89830d2e2f2b12f9589f9ec2c52e9f0163a4c5e9f26384bca4f931cfa26d3224c7ca6cc2f704fb1e1613f1b4184fc6c4a53e5e9f2f712b4a8655ea5c4fa9f033d90325c949f24fb1d9622e95a6a61222444c34922290ae489a42f90b932c04a7a5613f0349c8bd2ccb2920213f038892f2069f948c77ccf516a7))))))
(br 74
(br 125
(br 94
(k 8 11 0x9f9bc244f95f1b13e4265e44c3484a7444a421a62252e63a7ca7a4eaf988af4ac4f95e9b13e25d5e89a4c2c4fcaf89a422242b52f3788844d2f57911999cc44a5e1a2250d4c422c45a5c7344d2636cf22248463cc6b20e686a367922286a36116af63a2693150ac9cd36474988738ed5445a366386539d65322b265236869dc4596e46eb29b8484996f1d08da4c4429caf8d98e27e6393f8daa73132d651301)
(br 136
(k 7 11 0x27c3dcfc2848eadcc33f95e4f53331d3ea70a93f90d2fd2e5789f30d8f0b0a92369f2642e68a8d8684fcfc618a74f89f9bc6e2e42c3092e39a7cc363c042298626222e6f3f0971cd3f3326e5f85d9ec6e1a136a90f64fa5c555733f90b3c4cd1711a50a633f9492b2568ba357223a6193f2b13e95c5e360be2aa24b90a93fb0d8f15)
(k 8 13 0xcf2166796e892164351b67aa509242869374867a43521678af85a648489d9099e0c744d25318584fb1cb94c62a2b29f24cb709339a6449829e5f1b57c5c4f8774cb1e031d1425799649849cae62284af808a71bc93a48cb1964b25ea79bd8614649afc8bd3c34ca348a7c93abd6e5244345bd24f22929f69a4c12eb94fb2c26c831ce164991527a90c9d6e27f0d67abd0240465a042bca185a026f07732cfec322a4ccaf86b3c456561ccb95762e2971586a4c5bd26578891029ea027f24e2e0938acccd32be1ab7468a9242b7152cf116518e61cda6930bf53c9fa594f93895a9c9339a848693f98865459260caac9152142ce631c85c5d2193abd3329)))
(br 105
(br 94
(k 6 10 0x45485a2a4ebe42b44d4c7a4a7def091165662e619331f05bc2cf70959bcb7a2c55f226a4fcae130d103274898f8499849d22616126792262b31159448b722e8da7e121cd1b31d3301)
(br 76
(k 7 11 0x426827ccf44267a45d1d49ca4f707350c2c8e93d4a6362522fe6aa185cc413e5fa86160e721286361dc8ea6aa18bc0445e524d52117301142b4ca6ba12b53a84e71f04fcf54e17f3185819d6e24d428ecc424d6e5c93d53ca63e31cb923e5f9315653f291365fc760303)
(k 8 13 0x1090ee1bd7f01073308de8487324d4e244a78f8a7426022070129e8fc2c8ea1248a7d6e20650cf43cd249e8ad4f65b1f14281a3e4d69f0161ca4a4853d263a32c6f27a8691d28e93171361e5261bd96a794830a4ccb8485cd24f71494a54f032b290a531f61894a931522a8b88aa7e5685a4c8ea531f23a30ca794c0d6e8122a8e941449722e60224ca123af726b01848499ff31474127494068a127494063b1705f988aa8e9bc4ad2696c243f9ee47d465cb0c185268f84acc34f5085f1bcc34fade528d13a539720aa61a8c81a2a1ef1d3088ad15099ea9d3e14e4ec5d0b13a53c0c05b4fa9e81a4c556e1ee53ced2d14e9f22ab70e68aa4e1af9)))
(br 95
(k 8 13 0x3fc5c6f1f454a1261266cf129446928087f28d6e2826793f1b23663c2c53e1647c85a57314fca4c2166b733c8e84a6627395a169337854c45293e9d449a167b8f73791547c8bc0d6e21689a074167be41454c4c2849cd2628c738d8938593613667111142b38d9fc3f9034d87f8da8d6e2066f09b8689b7c9f59e8d23e3de5631e161fc88a8e3633cf747c77136af2228f8f7958f731e162cc508eea38d986ba28c59946a1166958fe4ad464a50142d8e93a583ea3ea3216830fe9b1ee519dc40536af5491b23a9b252556b24b63a4dc044393616e6741c2ccf094c765685a4e0699)
(br 80
(k 8 12 0x27b290c79ec2c8d903485fe8983a97a4cbfe562f48da64f98fa522964bca47ca525d9ea9c30e6284a5223ec37c97a9d07b84a221223dca45eb1c4c97b1b3b89126a27e530932c049492f858b32f5ee20685a36b7172b696e8f90b3dc84a22949f2a720a667a1847ca9c4a4f953946b7212bd1ee07328e1240e627b53a64ca0ba9f28227e229924ef90ff27e228e9f23e53b331f24f62240c4f53f279ac2c4257a4ca6a0ff3a93b098e84f9273d4853513e5c93b1d7cbdc2e4c231c7353849c0ca35b8459850329229caea4eda734cca65737)
(k 8 13 0x13d3a9f30b4044051a8889d7cccc2227ccdc73274c785a030929c252a94690d7c83298e7facc95aa4ea4d49a9d511808a93e53a32c7b27a86a3ef90f99e8f99593d2df2b2531f659d54ec318640461c8440e62809039ec44ea404379ff4121b294685167a732749ec35f2cf21a26645986cf2f2a72766211b67a1675a484c6828e91d8f91118e16a72221ccffa4822cde4fc7eb3334491f2750d7c94944d3143486a7444830a7ce613e756393b0b84821aa9abe8b9ac2602bd)))))
(br 94
(br 140
(br 138
(k 7 13 0x33ca7939cc29e670d05993f59a489f4195953c6cff23e09f44a5c832864e141999f6918692b0fb5051240c9d8e4edff2118e22d5e30c45be45389f7d9874d0b724d3e3ed5e67d064e7fc4c13aa16194e95bdc99a0231d1b418892b44e904436833121a7fa451621a8361841942c746c41b3d4f2f)
(k 8 14 0x4dd5acf14e6789715e9bc0448891acc7c224654bb3e361953a25cd333dff211a60734f86b1952e57c04cf09722e8e1067322c97aca9e3628433e12654e8d37fcbc25d962cccb09795bfe120918da7c8d96665a5d8624c958ca8d93a4adfe9753bdc4bc4bd6415f475665f0113e4bb3c25d86f7116508a3c852f4191f33cac9032f4ba9e3624e54a068334cf72267ba853a25c4b9a72f33c95bddfe0de9d20435a64459014c84ce5e3da5c33d2f4ca0d3b5923e4cca3a675340d9f3132d54594ca448ea224ad12e7c9959e49e2626c4ad5a730ca3786561c9c4ad3ed314e424a756899a570929c4cd2b8494ead3a8c329cf90997ccdc4d997330de4c94f2b32a5def45))
(br 105
(k 7 10 0x1f30d2629089aa24a11354bab65f0b112284ad22e8990c7c12f1e53f314487950856513210ff4f8ff243594b9e55b1513a5093222ab70fb4b90927a2a9f44c0484861c463e445095688918684ab61a2644bcce02f7)
(k 8 12 0x15e539ccc73aa24242a70c75389a98f0b84c4ceaad2169090b89889b3c8987b3ca9d5a444f951489cc467c261a1a53113749cadc4e6b09809948fa024065e555311fe8dc7d019088d98e80d56264c484a5f01213133289d26ab2c7cb2c044d6372f24247eaa7920209922e4e8dc7d019ac4c90a020de3e54f1daa83491d44a9c994266af79ba8415b55909214be1a10daac853a48449caf89a5f45858227552ab53549cc44ea6909948893f27eaf899551d636126448654bd5642ad09728f2f484cb0d6791b14219513211522bc5795c13d4e579cc5393e4bb1d122429924289cc454e62909335932d560243431d0d0a9a38c7accfe63130a144a1a2b2a09428963c862afb)))
(br 70
(br 138
(k 8 13 0x4048bc444ae2ef92021265bd2431d26b94c42e5270d949f34b0b331d0315b4910341aa66240d130af24cb73ed261b4121a10263a8c50adc7b888ab4f24454144a7e9208b5089f56cc428c49ab69265c36521031ad169d094b1d3ac35c85bc35f2d30b35b8ff13e49d3ccf28e20e9ea319f2f45865a7c2e52657a9265c35039994f3fccf28d2f292f76185bc6c7bbfc4987da4b1ca492f49820d273b19e5bc6d5e65c3448a6653d0665c0e8210665972999bc2852224d728b0ad2e4de2bc4d9bc4d89b57946810ee933e851a445790d519f443ae516cf08b8f8a5906899728b93a562e666b77cc642fe5246e225c89f2925ca062e11349404cb2e44990188942a344cbf548226af40a229f63844ca3499525fcc42bc93518935fca61afb)
(br 154
(k 8 12 0x11f40427e3627e0663a1c5b9664f98f131268f8a919602a318e17c7f598568cb094fbdc9791f51a2625f1f21667c4d5a2254b4bd13868b310932a8c2a4ca86cbc196131380cb498a1a2629d5ca02225011174eae45696e6b9e8b9978639174495a2261b290894fc7c8f8894fc05464451f12f0d4043b98e187492569bc253ead7bb4c4ad1b7b8ad284b985a661272947c69c2e2e1360c2a195bdc5c95a50c2e120b3499f48490b7c90b54a8434d3e598a3549294c6068907349ae56e03ba069d32c344b98e2cc973b95e2168fcc6068906531e1631c650f74b7ba8440d3ab94c89f0f68d9dc5ca1a26663036789f0d24497254c5c42d3f0913a1561a25d035c8a9172b1a630332a6602bf)
(br 58
(k 8 15 0x166638a37dc9c425279eaaaa10f7848b331e52223094a55a2fe620caa32bc2de5288a7c28c7394afc4a57f032ce0232d1f3dc5785ba23014fc5c7bacc4f5375560267c0e335d14656850c75414a456a4c44adc4487356c4456a3e2b5eeff4f85b8ff51c64a7a3a28cad7fafc19f1b3fd4620267c6c67bfd7f55818992331117eb717e1ef1916555532bf888a1146bf5bc6c8f9192fc46e32977bbfd660b3444934487d2857e4455b0b1a62657ef763d242fcfba491b23e678959f5eeff0cf568cf3ecdc8f9ee8332e320bf399347d21265809092fc85a5288bec89865c2d29446622fe92ad23e67c648b8abafc9a4a5113e913222a30fb88afccb01a2844d1967909465ef4119e465ee24c5fade031d06544c8d9f6bf809ef11aaaa431dee3dccf31d5a12624d9e2bccb7bd1632f9)
(k 8 13 0x253490af8ca03174487dca5115c8933fc88c5c499fe88d255a9f26280849c0451c7c4a692f78cacc17eb9222ad858bf15d8da57197bb1c23220d12932be823dc4c9730109bc6546611328c8935c912730b91f6ad1f6894fa5e230d19e33e3233c9999695bdcd3256bf5cbe44c48599e7bc3421aaf7bc668232c5f8cb8cacc28e3232caf80c5c8c8a32fe02a99488b95286a244fa1a464fb13f7da8c859f6bf54c046389b9971986bde220cb859ee67c34999ee1dccb67c65f2152435036784355e65c65ef411328b9034348c9f63ed463ed7ea98090930def1123e8c8869731f065ccd731967be6aa65))))
(br 86
(br 103
(k 6 9 0x4253e29d1332c88c65527504cecb150e66593a758cbe41d62222b111d48aa064286bec2a5033a852d1523f03499f49ac25f2bf)
(k 8 16 0x14e49913111418e893243117dc545088924d7e69cd44a68a0f31d8a8425ee51cd45266a283491e63b1569a047b8a113a49afe6a2fe2af91313e6164a51111721525353e4cb99843c2e1232c81996a91267fd24499ee4e90347cf77fc747bc4445be63224c889fe87088a6b3784bdd42111232858732326195ca5273323e858a5a56a349c5d7e2049311da4c4428479a49154d6c3291ef09065c5ca79491717ccb29e231f0f745e8a24caa1562213aa32fc1cd2624d02f78ec65a615224e429d42d1519632d0228cbf22b2149ca44851753a2b117d9d44e93542c3e5ef193a87514e3a9118aa05f626c9f25214e659a8484fe9b09abde929f2421e53ea72069d8aa041ee4663e81a053e21749459d5a6c3))
(br 124
(k 7 12 0x11f24c8a90332b4c9e8ca26a8a8b34147c4acfa31c9732cb57e30ca0a4c1666b2d69c34113a59a67349c93c0e7a34e2a44d1f61a844192e5f88361851a0cbf678ca2fc6f05b37b0c5fb3cfa508832fca11465f9f52633d331a64b97e4cd3e5b99e770c71ef272a5064b9170997bcad7e93a292720d1317227d074f067a0e0650a9c8187bd3d1f50b0c28d0612f032854e5ccce2b19)
(k 8 13 0x5cb4cbf2842e5a650c5434cbf8095510e5f986a95082667bcad03286aa30cfaa98c84d65a2dc34cbf9aa7c7d97ea932c0430c5b986651f553190c76184650ec354a86527521a4a5a619644ca33dd3f1d1333deaa47c9340cfa75207158ca04809722aab91123bc05a60b34b9dc98a0303172935f8d32331f1a631d7e12eb38ca4ca09015fc0caa2529a97f010a940cfb193a840480b4cbf9a9a459a2e9095286854c64aac36821065cc66ca2fcd39a9dc4652e11f27e0298cd5a65545c86942e0246d1f42e63355fc0cca99)))))))))
(br 134
(br 123
(br 105
(k 7 10 0x5ac41587359d8b91bc7d49a742c49f99a5629cc314e9f428a765895a667d29c2365697c2423a619992b8494e9f49a543e90926695a5e7d2a5261059f9fc6f4d90930d3311d999862132b37a553ebd1364bd2b257194984fc6426e761b5972f08536cad4e4ed8609f4e67a27d371d10726d2665ca429e9f2b1265e8de9793e65c6666a5)
(k 8 13 0x22b0b0ca42ccc4c9874b10a8aa8a2671f4e9150ca3e8991f4a795d141947da2ccd7a9728a1972f47d2b8a94525e8f8af95c54fa4c81555b3517a65994419964da16668d13752d26519366585ca4c9b12630b2e6626f5152c27e6e95d1435a564d92b1dd97334b89ba5f0b0632bc9f859961f52e19553330fa4c9874b41a9427d722e4bd126955784a9fc418a2cad72295971923e579962e501258de8d16633895a544186331cdeb949c2c24d019c901126a5aea6d324dd294bc5e89a9c47f26d4b1f0b79266f15e97a2cad4e4dc37935216a594cec10a4ba96a31f61c1424d3a0b950656931554aac41732b499374d906a53e8af47c519358f91942d269d28a548859fca39c893a5a548889b8f92624e964749ccaca8c7e0a1273726e5ccae32a54c8548ad254af9acae12bf))
(br 132
(k 8 12 0x52d4652d5e952669d0953f8959369557ac45b9361a4935198e15795936950ad4ad2a7f09b4a8e2b157c544bcca45458d1d2a13a518651c56207f58d1d2b2baf94b4be6a13a4aca44984aa6d7b151522bd36b191a5c2f53e5188aac4cf578a74bca31338aac4589269992324d5e954d8651628512389c5425caf588af49a55521294552aaf1460ee839fc40abd2b335bbec14695498c70773f8a3a6d5e955887f23413a7d5b8c758cb4af16e938a8ad15795a8d9ebf01fc732053f294989b30cb724c40b2d4e4ac4994b3fc5d2f22e5264697c541fe5a6592f48eaf2915f10a96926633f84bd544bcb53f335892f13e3fa541fe5627e66454954994512f4991ac57ad3)
(br 138
(br 105
(k 8 12 0x359263ecff2b1264e8fe518b0a947d589499eccc17a6b24ca79184acac13a4aadcfa4f54f233f98e1065ca945c5494e54b3d0c71029f52ac43388130d3e5145b9f44e67aa53fa56674f24617f2d09b2fd4b493f89b99852d1b491064a936bd32c4d9972317a65cae8a0bf4994ec7292254a59697a7fa7c5c4e94e29c4ccc7499967d5894f1369eaaa8cccc8ca9c6395b53e672d09b46666cb5284994a8328a52a54499f448c378c2a599a6d7b2f)
(br 95
(k 6 8 0x13a28d9e2169529424e46c7a79f442c498fe85a955e24d0b63c5c5b94a04e9fd4aa33b855d6ea349848a4c49a955efb)
(br 125
(k 7 12 0x1132562c45893e6b24ccf14a56913549fe7e970569fe961fd2a0f291588418f2a52c69112b458b889c8c26d269115a57d2a7f9f858885a4d2b2b16323ababc4aeae4f827d1a9d0eeb11624094a2b4afa94d27f24e7e16e8ca955ea30b14694a968a315e9fac646c70a5af852963589fccfa389f2943fadc5694a7919e0ee49adcfe42d5e95136465266382c92a8157ac69f33)
(k 8 13 0x4f53f14bb6cac295469ec7c529225198ea08c75395599cbc549360febd3e85b1accb13a5e9629b998631fca92669b5383fabcc715e3f8a5d1497a97571fca2aaeb109358b1e9e7d03fa544a8e2b1a28af13763518a31063895eb132d8f17126518af14f4a95a9328cb627c3fa3e4fa8cd627d962c4a30959a962af4dccd1b2318e4acfe678518a51f5633357891a56b1296c71362b457a6e925cccc85a960fab1638a513e529e4870af52ac66683a781ac9b32d3e234489729d2951733266b113a22d1a2773352a8e3e50453d4a22c792c4a748abc20d1653a8c3e91629572658bd4194ec718e519164d84f9ad726585c94e6b26c5e94acb4b8b92f43e94e2bab0a7516a541cce5f19))))
(k 8 14 0x10129cb10d682a022144f936650c7499f562bd05ba14b229f053886197a6f4d453c8cb7329350e305488a34bcbf14f0534821563654d4fa9d03fa7e168084cc8ab72f44e56e910455b9f53a29eb70e61fc734da7d4e13d538b761d14538b761a442fe462fc7f498279fcbf5b9f562951392a4974a832a0e95a5a0a0fa30ccc20e964d997171064a8fa27d534d89f1d8cafb978fb5f8711f4bf1f68ba0c20d0e184d628ca79ac4ba0e9656e5f334e8bf1fcc7256c313e27e5e13f3b3fbec3d90617f4f498ff171064a92f389861fe2f2912ea5a9e063309f4953f89b1f6834f863a1c9712e5f27e5f33588328b2af8654fa2ea7cf44d8858c84b8da9b19652164214b29b10a3ec6443906659ecbd4e4148389752d05af9fc25d2a20e9682a2e9f09e9bcc7499330c6fb4b9190b1419953e1951953cbc5265e9b95d8bafe16a5))))
(br 130
(br 92
(br 78
(k 8 13 0x80c9d192330b0a713efb27e8fb0d2e33c24d3e7113e8d026a7a6f8fadd160fb4fc9c4fc648fadd4627cfb1f70113e52d2f48c52cee9f1963c54a18cf938c78596e42d26256b742c50927279ec249ea0218e6f294c39d91942d010df3d498fb465011327da4e424ee2ad323e958994251a093236568f9ae4e264c31332b8c8934eda62569324f3d1271985bdc909294567e2165b91b099e85ba8d2114690ca53d8f8c70f69f093a6f5d48a428b1865d68252ebb2908baea963303)
(br 86
(k 7 9 0x10b24e2bd4e2be1612665a5c49d26af67c2447c85c25265389329cc367c0c2361221586f711622cf74f87b9bd861bc45a5d4e11a73244af1f6538cb37a5d9e25caf05b468af89c244ba9c4f92e243272bcde8b27e93bed2715)
(k 8 16 0xf71ef09061c2d1f81851a648fb0dee30e2a13257cacf72262bcb651a4e133d12667903103155b8f711549a8da71d08b4994e47ca7c2ca781869a4c49b1ca323ec318ea77b863a9c404a731ebe8b8a91511f4594635c9c0c68b28cc79387dc55a6931161169dc9d8e455a681a9c539865194532d4b8c92b69bde3aa518e5793e09f3592349df715808fb0a79bd1f14b2b889a3f5d2092b29f618ea7c4669e4aabd162fc9fa4e9f27e93922ababdf7150aeca4aecf4abc553f0317e25c8b23b034f85fc4c8aa532b05b55e573d57c252615efb0a5a4d3e47cfb4ac53e57452455e8b016e7b131165b45f49cad5f0905b4994f4aca7c64488b73d45c0d9e2bc9f12657c2435a65ee8d)))
(br 128
(k 8 14 0x143270af47eba47ed6a58a19d99661bdc07f22ca329ed67dc9e3a9507d986919694a122459f72d46853986a50a3aea35ee2948d1864daf66e651457ba2a4567a3dc9ba432734e3a1f6a794ed39685bcb51515e65bdd1a27a8ca3b57245215e9cc7d83d9367f13e27c3492e41accfec312e1cd3e27cfefb9384f8b0c9e7efb5192f0913782ecf5613f93e5149114b13e83ab9fe9f2712a9f946b0c7d160a1c765b0714f2329e1f6bd2de7e24c9529d3f276989f0d6bf08d26acc20ca39d9a62f536a70378febd2864e4ec3292a4dcd63ec37ba7458986498651c49e92748e9ed39692742d42216932fcaf11545a8429deecb0a7328e23fa4e85cb54a48c286968aa431942c294ca1874b14e4ea2c53a8efb418fb26e9e8ba8b50c9c49d234fb4d7ac7)
(br 140
(br 123
(k 7 11 0x6598e50abc9d0cb50af42f4e6126cb6382f5662f537372064e94a8317a25d4acb32a645097a658839389b32e3e284508debd2b43198e28b0b52d3ea59bb0c57a0665a3a508a113d4dcdb0313736b2cca2073732d8e28452a422168a6525e91b1d7a2f45e8a1d754552934489030f6bd529945ea853a25e93cf4afd0d2310332ea33713714b433f840a94da4898e6f25d5aa7)
(k 8 13 0x4bc9f41ac4a717a2953a0a797c2d8f210af196731951a29d7a2ae93146a132c5288bb687350abc2b853a455ead94893bec285462864f130a294a852f445a864e69a9c7d8a3a5827d4e5293448a841de8a4891f529964e53d2f13e909472769a0d3a15ea717e57c4c3f94f53c8c6188344d160bd4fa74569fdf614257841916715ebec5697a194a134c5095f5924d4b3b53c9c41996196a5458ad2f449996459a6a553cbd8f1509d2f4aa1c53713a83488568a12b66e9333c244a59ba751624cb114a9d4c8b11292966e9d33d861b44a432ebb373699427e160db3765b1c9ea421c4cb42d8ebd0de1b6529b89163ab431d298e8419352220c4f89131e9e6552a754f03))
(br 86
(k 8 13 0xc30a793aaafb14e49d864fc5395f277dd8432d165398612ea730e262bd474fc518a357c9df72911642c9d33d8649caf53ccf538932749122c9386d858369bc974da9c9b8e61226f4eb0e3f0313a0da4f9266f25e520db292763e1b5219b83784d9be531f09f3792790cdd86f70de1472b6790b49d1327e24df689d853a1cc970e6a12865f93567a7f031266794eaf15e4bb2c4fe8685a4efb2ae27a4babca193c4e5242c49a069d01be4e9340cdb290f7ab88d81d544da6a8587f1bc8192650a8c4ac8b3f99e0fe46c4d3f5793cf66f090c324e49e17098992113e6192346c550b0af89a6e538b11fc57c4c214fe4f95ea79ec9df6c7)
(br 80
(k 8 13 0x14624ea739cf48592115785cf63f0317a8fa3a136bd909091964dc7c8491a244919267f5e9ce7af710324e13e499b616264933f96f099e9033dd4a0fe578cf5189339c2417e734999f030994267af746ca4474fe22d2229cfb116c3518a723ec37b8b5a7f5947445986122b753c7e064fc5bc9c1fcb79fa4e14f273688d26c379267f0feb78ecac24cfe5b87f33e4f1384a748382362b35089a4c9d29d16274a77dc9c8992f8a80c6a54fb0c53a2c29d3e9393c2e7ac7)
(k 8 13 0x2169929cc31298593afb25a9b851c74914e89929c5eb0c29c932f4af8593afba2c9c8ea96264a716b8fb0e4e29cc39c84ad5e599476b06f93a1669af2a723a93b0e8af725291a3a14a48a3a2a8db292741469dac94a48cb63f0306f25cd3539867d83f9a6a717a49d5efb398c34fc1fc3f9be3a2dc6f5863f6b07f25d87133ed3b1513f93a2a15ef71a6a70d349ac50b14e58cdce624d0332caf4086996e85af35723a27cbf36c0ccb15785abe5227d294fc1fd7a5b903949bc81926bf4e895c542be172915724cbd9b851a4caf94c9df617e9309d4b8e613b273faf4cb10b97a4e4d52706724eaf0b399272175794abe2709))))))
(br 138
(br 78
(br 140
(br 153
(k 7 10 0x17a6b13eb125e48e3e678833ed3ea30a720d22a286f2f4b70aa23572a2a7cd64d1721749f978cf1065ca7d4620d632906f25c7f4d8459f6515615652e9b80822cba9734d4e1173d11a9ea7c4b9a6871a6a35c87740ca7946134592ea2c2692d47d0332a7d06a5)
(k 8 13 0xa31542ca942864e91206698c37b92247d2f51ae427e4e29e5e1264d13b5c94ea5a7b1cb59211ac4bac42dd42a39388094e9b42dee1eec32f58e31c469ac14ebd4d986f72fc9a0f761a5c358fe63946fb1f6bf528970fb51cec5ba8450af6275f0a3508a37d97e30dee4bda62fd2f6385f9ee911164fc841168d34e4f4508b4f9264ed2761b1c9a4ed2f0fa31df67129c1269f638bf4bd46b994849d2f50af463cee265709f8984928d4a3dd2717b1325e55e6aa5b092328cd322691bdc294b11fc9f428fb499135ec9e8a25ea334c4992251c9c50bdc4b850c2dee518a345d5d0394861934489423e9724be772908b4fc4ca79234fbed8e83))
(k 8 12 0x47ca123e89afc226cf50bec8b94628449afc5fadc7ba3646484a30df336989f14149afe2605b4cc5ba8ec3238f85fa4c4fe425197ea10bf49d85f6b907f4a98e16e9516ea331d4214e7f26c8d14e638a326d6ea19185cc7c84c4d7e4cc654b461a66a122e99ae5a644d2d0b13f96e9d83f96f57499415e93396a54679462dcd35f87f34cb74a8c363a85f73d1365b98651847d369eccd2e25d8e4cc9b284b0a7a8ba36465f893a66bd09f93cec63c0c4fec25f8c7a7c8c56d3d2fc5897f4f63cb5a62fcbd1945b93e58a265197e8d07f4a9465fa849e9465fa664f4bf63cb5f701))
(br 86
(k 8 13 0x508659fc3dcde9f1eeaf46c8c579661cc911fd2642546bf14e579095fc4c2bcfa52824d9e7d2946794aafab85f99f490c37b95c67abd2222cc329d4621ca32c52f99c649093f49cfe49d3f245215788cc9d3f5194742d27554539971999bec5384f95e934689f2bc8b1265388d67a5e3233c236aaa087d8ca4d7e2bc57a9c12b3328d3e28d5e4fca32bd7e931339f95ecf7dae44248b4687f5097e0fa24e89a9516619fc61ac41f57a32d4aa78c889a7cbf0e26593f89857a5a7122d4a619fc2264655f9ea94fe579274fa9c4b8854fac5f6c7)
(br 94
(k 7 10 0x8d09fa4b4c5794e234af29e7afb10665897538b126695abc24d5f1312ea73ec6413e978ff612163fcf62629c9ecb44b64e54bec45952939eea11524f8f750b4e021069113e2a4b141889a0d4e7112f3dcde538fea107f508459fc9352962284972423fa5e8353844d268d14e52d2683579f632c7)
(k 8 13 0xf73fd0cd3aaa267da8501093d2c22d4f2f968698fe5195e631dc3f95e8b3e83b93f3309f3f95e51bec8b46c6423e9b539174697e6991d0fe8d13f4ce2257cf5f62348188322ca3579f6328105398699c652e5f8a712a932328b6989708b4192e2671f20d4719146fb1332673d95899cbe32d30a349afcfa3ec266518f656d322e24df6bf12e7d97e2432b2fda6a18e87da2c25c8b4fcccf726613f333de327d899cada61234768afb5fa4d1ab903fc4c538ff3d2fcb97d89ea9f2d1356591622c8796a8449e7a27b2796bec7dafe0214e49a843f9260fea125e971163fb4d4e4d0a71fd421fc3fa9cca29cfb38cb4285167da3424cde51d4f57cfe9797e24c8b3ed5e29f492bc9e1dd03284930fe5f887a7d24459f6afb69f632c7))))
(br 94
(k 8 14 0x89bdcd33ec226539f5ef1916267a0242533243016989b23449d2a52a844b93e80b4ca2c65ef371f62d6fb6983f96e69a554248cfb03fa852ad3808b140ca2bde329d0f7469f61a6f7509034cc50996f78c8fb14a7bc643eb4ca180b1c4b90b6990b19e53cf5f609f32d625399632284ad4042c4a73e94224303569d44fe7a2173d4060622f3d42c90c05a69524e9f853cf44bac48085092f3d5389f58ccc8ca7a58853a96032181827c7f52cf484a2e25c85a669f8cac43ec05a6659b80ff094bcfc45e7ed305bcfd2aa1090a0c4192f38b4d4b191a64a89752c053a42c081a4e794f8fea585cf410a52cf61625d62ad1261fd4a0ca52c84515553284bc0d4b3d53832a953a0d3499f44bd2e4453e6558c6448cfa162d326e9f897284fbaac84ea3ec9707d58b4d0a10b3e90b509f72152c058f2d)
(br 86
(k 7 10 0x2c4a7042a7ca55387f58bec968b133d1a508cf5f93d0abcde7a9484bac667557dc244e91f4b91f918932c51f25651a12cf5f85f94b29274a71175fac4cf8cc0c13b358984ecd612274b913a63a848d9189ac257e13665ccca718e26c7b4eb0e32f7)
(k 8 13 0x5fae4899f68f93d53a85190cb5097e0f250c9df70120209b99a9f0147cc79185cc7c359368bc057e29d014a429d0e51851a4d7eb90a74192e14e83ab88fa5e6620d465fa741ed26173333594e29d96c78cc0c206a731c9d9e85fc1c49d039ea9d4231c49a5a81a743889f2864e81ca44bd4e63897cb4979f53b338c92117f0320699a741f71997a9d72d317e698d31a73d508bf31e0211b231524cafc5fa2253cc383b4d7231d5d2574509b32e6e1472b32d7232d8e4ac7b4ea649ea6e5c9034e8d3a298ea723e938cb52e6ec30d335a564dc9d4d87106f4bae4c765cce32f7))))))))
(br 122
(br 105
(br 128
(br 95
(k 8 14 0x8f4cc4ec9427f0592c6e721f32590939505197e82347b27e47394656a0d72313f370b54de16c706ba6c6e12910fd488f9244fd3f84792e69242f94e83b8fe3d8d21fe67390974e98ef9308fd07347a75860f68c9fd6a25cc720640e36639fe12a106b47a6e7f9230f73f1ae3613f373fd1b0935093e6d90835c8c1fe47372471b8484bcdc4bc6dfa4847b11e8d881a3cd7230619086b81c1d6a14b35a168dce44bbf48d89fad4d7214ea648da2a27c9720c9b9084f9364bc858620c9726e6606f47c944192ec312141a653a1869d0da8d1f2991029b092d2e0e42440ad49936837d2c997ca3c1dc8d4ca5cd6a9)
(br 130
(k 7 11 0x2bc31cd630d12ab12e359131b12522d191162564af9488c318739448914c889266369d13f9c815e7b9ccfd3209926caf9fce51248c26cd73f4644793e1ae7e9911ea8a72237399fa264eb501fe9f348ab41df32548847d4c7fb0d1247d2754d1b3fc46d5e6d1274789720c91a0e93a3eba3fd869d09f9188f838731ad259fad53321)
(br 74
(k 8 12 0x11f0b69998f2746c11f0b93a468fa369107cc94a232855be4995087cccc6f0d24493f7ca2cc34ec8422cc32367f98e614483f98f393e41a4f9459869d50c542bc921fd325092216e2453f370914f95f1b3187f09922cfea10d69147c2430d0950932061acc7d1b44bf448c91d05591243d93e27c7b3fa867248c91a846b8484d8f635c8c0aa6b479ff074c847c7f8b79fc6ecb392cb21292ac8c72ae83151599c92327f1b4ccf512b5)
(br 144
(br 53
(k 7 9 0x6d558c34e8b715337a6cab5aa24349f25aa449f828a746d25dfe47c83a3c4791d5bcfd6a9911299a46594a98d261cd63e196637f8cb2e25baca7cc94b59f8f9474659125ad4c2d64ea3a6e9fd942b8d22d63a0ca6f7cd2d1ea9)
(k 8 15 0x8c8d2424b5b2892c65f2911fe4f95e4649f3f898a7e839f2830ca8ca3d3a48c47c1d6a992a448cf91272741c34909264f66182ba2cc37cd1c54d3655d7d1e1099ba4d3e09b83d4d1b9f861cd53b2ad1b13254d4e3e264a913f252d40be8b23d3ac37fa8457c8dbfc4dd394d6ab1f619530a92d5fec30974553a3fc9d31cc29f13e61cd4f999836a7c83a8e8f3f6128907ca2c9726c8f1364589f32d0614792a666947a7552464651064d93f41d1eb50f6458ee2b69f9f29f4187ca2ccb1ec3dd8d1e9d4c9532462a4617fa6a9f28ef90a9a387ed1d5e4fc2418e55d1eca1324dbfc2647b23d365596f47a9ad5124f))
(k 6 11 0x8487cc5461ce53a7e8af2dca9a7e1be069b18e45aa6ab5aa247e923091a3e070711146e733f5aa64a12724fc9fc9c83a47035a883a3241e4e5363691a3e127ea44a9)))))
(br 138
(br 124
(k 8 12 0xf230abc484da3cac28f12f30c344f94ac70389e495939211c65eab0c7308999867dd6d2590831e832f143a0a66929f7212fce29d091a4e29e9fa4e676138a22093544f2719784e9c57e2668c9f6830ab31e664fdf67127e97b2c1be5e2c319a387949c9642a91334847d9b52622cfe255560c34796f251214788b9797490a663fa541fc3f95c9f9474bd3fb79b64abf4e845a4a27d072f0fb3889d1fc308da9392afd8ea1)
(k 8 13 0x2241071b9f88faac566669dbfe42790934fcf2bf0b530d3a2765e3c8932667f1869d5f849d2f639ff211fe819e5061fe9d13b2f0974e92f12eff498fe7912631d4f3f8934eafe4b190933c92a5f8bf3f83fa544fa8f1b818bf2558f090a1b293e61a161968913e4798e9384a220c723cd70997881444619065c64a9d5f8ad187112223ecc37f877490c31ff339ca228315d5a8ab156c7149b2bfe667d9c43fd3e4ce5ecb4942ca8e8c245ccc3fe3afb3893323afb6588b1864fa0c4fa5e8f92a74464a19992f27e4a7d84788b3892f65ccc888ff8ebec23d3f253ca4e42a9))
(br 133
(k 8 12 0xb516b034bc5a8974eafc25c8981a5e25c4b9069d5faa42256a549fa264b52a44cbf57f111113a89f4987f24cbf508bf116414bf5ba644a97ea1156414bf5684797eb74c830cdcc75092f54a4e6217ea12a454934408a18d98e61063a867a49c998284fcdd7e1cc812ac50b1e5e932962bca19e847a4463a8481979d52e29b1946d2704fcdcc7938af27e373d0ab489318da548da4f052362652640a565341426da6a3c30bf66b2f44c2426e931d64a978af2ae8a464a29455f8bf48943254e9254bcbf5483eaac97a0ac708f55889578954fd149292597aa44a8954584a9c45d7d93220c6b1324792f389e4952864a3ed252660a9d9384893e5097423d12b7152288c22ad222544798f2f2fd429305fa4d2231c639844dd7e7f12623e8e7550c943c9375fc4612f9)
(k 8 14 0x25ca548c3688332d2e2647152c7423a71528ad91c350306f1164d99657a98309f75911250997359787161a3b070fb97897bee42262fb5f92f1f67f9e47dafd43194450925e5f82464b454e60e86a2282a06848af2fd2f4250540c4e49924e819c512112919c4cb548952fd430744642f920e25ca540d0d21b074e841a6e5bce49bab49793e7116eb507938b0d121034487f9320be9d61a5ed2264c398c844eafc5f8a513220c9761a741c5868990aa63208da5cf3210c27eafc7e93d18642992a48288d9569f0f3412d44bb0c619fa4e56a9903595c9f998459ad86a990a26231f))))
(br 99
(br 88
(br 132
(br 136
(k 6 9 0x2562568da5e6f5112b398fb46d2b4b91b4ac4cebe4ce86fb8aa3415479558ab2d66e82c9c448448ca8f7daa45f8939396f2fdf61ec399528909f2fe92973e66f0b)
(k 8 13 0x46425c832ac963ed19a68631f68c96a4b2327db0cab9287f2349b8798cd3416a30afd1b253d88d28447bec39afc970973caad5b471271563d91f15a0a0a11a7b25cacbecacc643d92f059290b1eccb2fcab0ab4492e46d273dcdc8da2a1ec8f93bec6589125c793d8579ec8da0ccb47c669a2343ca3cbf2ad5a810979b9f632cab2824ce9b370aa13e479569a23c55a3bee4e3e43c97e5096b4d1279e8a3c969215f27a6bec938a4c9d2f8ad0616127a3a3c89085cdd274be9a9724e99a5e4ad2719641cbd1f158c9748aa4e5f8973e66e82a3249c93cdd192e91749c3992e54a4f370ca42d4319a6846a16bf2844b8468fa4ea3e2b1924e97a8e4bd4785c164a93))
(br 138
(k 8 11 0x524893e4a91593891254871113272a602156af88ad48588f20288d555221725038a4a934451a186ab177cafc448813fd5223657a34a8a36579228908f46aa622287254ec5491b3f27f3309d4189f93a83a3c9df2fb0499c55228e7f9c56a3eca72a89707154aac7b0ce3f92f54922838d8a3a349124d5e1065a9c5254e9274bc9793f1b10620e36af31820d4e106717da4aa9071a387140ad4419f651d6aaf0a9aca5e2d4c312224a4b54a0e8f1b0d22e83dd1c932d4e216a7192a751f19)
(k 8 11 0x2249d2d4558fb4baa44ba4e54c045a9525752727493ad4f627488aa488ab21ed7e7f8bfa6ad52f1908ba4abf415f225cf9049c95517c88f61a743e4e292849be497a8aa423cafa38a39ff694bad633030b52fcf615a794b8b5449f22fc83a22b5079558f95f9f6225075a9c6862d488a7e9885a9f733839e47d9115aa2424e0a559f6f993856a4a4893a5ad1c2758613a712b6673126625f334989724c9124a61a7461a4b3b122cba3be6322d47c956932969fbfc41c4bac8ab498713edfe25c8392e18d492bd12fb88ccc558bf7c8b54bd1d5321)))
(br 128
(br 95
(k 6 9 0x8c9fa8d91b2d4fd426161fa9d55a841ec2d4f71b3f857a2a7b22aab0f6294d71b8c91709cad4f71b11b3dc26169116aaa8ce15c2b8d21bdf26ba584f9b497296368583e53a8311935a4556a9)
(k 8 14 0x217093f46b22a42e1222c7b7ea541fca908945bf6968d99721212484e22129521245d2711593cbe82897e84ea1233c8552ab0fd22a7ea75122ad22549093f5155087e855bf53a8912e45556911153e556a93584f9869aa744ea84a9244488ab4ea9424b4b4ce5f1509311249aac97b2d524cd2f45c65d1d22f990c64548a0ce44bd963d857c9d5671055d6d3f408de1ed4afd4451210645a84ba4449384f51f2784d051913e2051e0a547a065ea908f409393f5273789ba3c8b52a2242e7a11e81152454e27e9bc24f4b47916a597a24d624e859fb3928309212a107b8593f388ab1edfa894aad412e9d9c919052c650b358971ecff394888c9f25aa8446493be64a5aa464305))
(br 124
(k 8 12 0x1052fc7d97e82c24414bf508fe2acfb9383eeba7114748c96320e292c64bf14afb54c8424efb416121567dc9c7d8fb4ec648c86f445f6a990a9c4f64a274a524e322460a1532515298a4b175f92709f50cdc93bec498ba0baa19bcbc978a1a3893126a193c143d93726ea149afe130b085a4e912a4d60ab57850c94a74e850883489751727045b2c49a0ca7a895e24a6b08b50891419753b2f8c851d2254ccc1bca548943270a98b82a64a9d29c53a964f217d82364b172332f093a389397c2c4644e9c526a109d9292f0e31741aa57f15)
(br 84
(k 7 12 0x98a751142424e0688a130b4542249785a2a1862049384c2c4194e65c56332f0979b8978c8c3225f61065592e32d4b19156618358d29f65bed3a13a5798624a20d4e61a767627dfe2765f190af9988f20d3a20d4e24e95a77514fc9da3a9d35bee2b211073ee428492142556097c664a9d13aaa96a84a22071379029d8ca0e2a20e9bc4616bf)
(k 8 12 0xbf14193bed052624bc6493a5e4a956255f68c897c657f1515623d6a2ac93bec973c8a0a22b50f247bed2a29a79504b526244a2a4bc665e8284ba2a444f27b09a9ba4a935fc2c5a889909fa3f4bf858952fe2a0973c97f51224187032fe629d25e5f9052fe070b0a09869d4187e91e9d928559069d46d4e08f929069d29e5e24a9d06d0a69d92a4d7f158c89b9f695414bf0979091997a0a23c5f2248d9f6979ea9c24c8329e324a97f1513e12e8aa3d2a24c9514d9b897456825d9789312f33927318282ba97a6f254ba2a935fc2e12a1)))))
(br 126
(br 84
(k 8 14 0x25c8912f0b1124c53a8f846987473fe2b194450113712798bee162371f14f158c95346c8dcdc2374d52c66032f07d984754b86b4dd1923a4fbed121944f1127928498c648e84b93e6afb4e826cb744ad452912ab25e4f9869709d13a835291227cc3186832ca97986a74bc663e12e44d5425ca535994a127e2052e1568d89f4766e6b52ad411e55a376552c66021e44bcfc97956869fe8b0479164e95f6530e8e24b3b7f89d22caf97c6423c47c744ea7e4e4744e8798ed0d5e9fbee2b2122208bd2d0b47a1a466367f8a933454a111d99cc498c2441a7e0e2835286193e834b8c320c978f88f1867f1868b94b92a0e2b214e9032bc5ba231b2068b87f2be8e40caf4fe6a6d11b275062366b478b530ca5994fea52969b8aaa97354e85a986a50eb118da5e02bf)
(br 87
(k 6 9 0x1191159090b33d154abecbf0bf85813a9797bed9e08955927112977d97f0b2327d899bee42cf48c242744cd12ab46e322751b112ab4a89d11999aac4be331b2657f01)
(br 128
(k 8 14 0xa5903532329d2ad3746c4de72506128c845a06a5d4d3746d3214b45a07532ad370aba59038cc6d126b2060cfa9c9c28ecfa9c0d1e2a7034e927559474bd3f8d83facc9329c9724e8192eb0a3c4fe2e97a7422c9797aac4265e9fc6e9626226cb79f92e25ca5a2d9e992843f92e4fccf458971863681867a2c40eb68da6c93aac9e2ea266f2108b42d1e2253a25c44c9d568d93f19e90c9c9fa5d0312e535131b9b834a1244a753711284aac2663aa683fa66b31ba5a5481a36274ab11e9708ad053a8cc0c446331b4889d25c4787f42d3b030fe445474bc6d32bf)
(k 7 11 0x11522a454bb2f051e4e4bd963e282b2afa9d2acff8ac8446d0325d3abf23244893b3c47d0b45a36894c88a9e4891373ed9e9990825d333322b1b5fc44484bf4b9221e4952fd42538bf2cc4ea5c97a261642c52d2f2f25e2457e90ccc9791952d3790c9d9f09))))
(br 129
(br 90
(br 128
(k 8 14 0x90a2caf24a8ca4648e83092428e93945509a08a9a5884b3d158ca4648c91c251919e13709464d74115eb122e2967f24e6b839471361c5967f1394264e8c9ae464fc91a4f092328b67a64476461ad7e48d62a9b0a3c2469b242b7ac85fc745bc853248c93aa65fd067227a2de2a93d04a0c8e120ff53139a9afc8aac6329d1194b94a2329b91a7e1332124291a17392bb194e8a92253f45a133713284ab22b33792909212999e844adca99086b24695246bf0bf5bd66724ed652775913e6b276b12769bafe331b)
(br 132
(k 8 12 0x2349b2dc81484486468288d49d232de82910fe4d96ea12429e85bcf542a70234fe35afd3d4891b5348cd05431528e5b85d2dd225342e96f415094d5c444a2b4140c2c5f93d2fd02256b72c29ec9e42465234ad254f4a3a465b92351d1f2112341841a764b050d685afd221163da168f0fe5ba7542cf25693a7aa0941919414f4a12e84ba0c9b9074723359282a2c8d32233271471747b50cdca7a361261a51e6e8cc8e9a07b33e0a0f73752e9a8156426e6667c8e4ab1)
(k 7 12 0x3fd232242bc41a5e8e7f89b22f2791a644c9864dd233d9962bccf38857a2537590f248d4e32c8b8a88925d2358aa4448bf1473fd17218a91f42ccf1fe8dc5467a2a4543cb3e422ba9ca4acf8291533d7e9d5088f2bc23cafa39ec8fa8e51cffb4a5c1e49d46d1e57a3e99c8c4d93b418711754e658a727caf186b491a8f13e5655e7b286ff92c544f94e1e49d9963891592a3d3a24a7b57b3d6319)))
(br 84
(br 95
(k 8 13 0x4850924a84a6c3fb0c4ca12186426186130d09465373303e62e711428cc95364651d3e48d0de468c29d41c544949941d2390923849f23fc0d74592a1290c8c204ff92c662a618f91457ca132311f194dac42966e9281fc9da8a9452a2f154187f25d8622b4f26a4bcde1245d1f495377cc2c2433b06d46d2cd68582966667a99354e551133551239aa764d67f610a53f8db534e917213234d54b4ec8ba4a9ca130b9b89191952d3d3f14b370fe2966e9fc5c4e646a6c244ba663625d86204a9a6e4bcd423ed230c8c4dd1930d178d9394ea953701)
(k 8 13 0x1f280c8c448973e6a24c4f94ea3e27489294973e6168082bc9f41d3d1f186ff0d4116af859f26192c8d8ac642469f4ea3e48e024962a27c732bc8f275f22671d3e465a7cc314e455967914e32d3e265257c9864049d47cff13a8fbe4569329f35c652e1871f23c9f3fc4b9017ccdc4fc8d432129a5388f8489b0968f929320af22a8fa2be509468af29c265968f14b51e4227cafa2853a134d4495127451d1e57d15f21c54d1027fc962a8308fa6840a467fa3e4a48453907454ca5e32b1))
(k 8 13 0x91109274914ac042448d1e51e11a859e53af909d7c84ca6e422d2a08ca9b8485453af90914d84ca4b453dc251ab1102389220e248a75f2808892648aa3e8099e911014c9229719e7c9e64246c51491486467b26c4d94e972668a8a7425251f292d2e8a46e421fd214e94d1032518c3e975228358c644952214f471323cc7e4210b48a3c92a3e28f2151656494a74d8a785a75f228a8da429924425ca9a8b314c9314087925c4ea0d230b1252164ea0d22cf1472553248e4ab184c142449980962212275f2830998089d47df220418e4a7cd3e129385823c49cfe1248c8f7ca444893f7c9174fe12b12024052227f0184a6536bf)))
(br 87
(br 88
(br 85
(k 6 9 0x5f194a6a4a8899c4d9748da4e26c8caa666244372d44968e99c64bb6b1127924245666174751f5225a892a23331332f8ceb5469361e46720292995528f)
(k 8 15 0x1528cd155323291c352b0928928117e8c97511a292752d19416a70b10b2a6a686bec8c9475b527266a3c6646464919f68caa52e5448d20b0b0ba4cc64a944c6c41656416162a5f62331711a829258ccac8ca0b0ba2846c8d1911a54bee1a930449e48fa5a4e5467e20cfba9a1a42c7dd45198d92b48d3f49c51d015a923828a3a0ca3a5e331b3190d1f68cc6ca0843553a5cbc8cc6d27a68b55155392a049fa1a931255369680a2a52c92c568a51e372324ea98a3c8e3711469ec466665a85ac95014787311791a333324648ce73f09a2672392a3e8a27e8293f54df691c953a25629a9399bec8a915ab8add36672326719868bf2222ea5c5f8a69752f1914d979339fbecad8a689fa4db5199989923c8c9ec234b5a4a3263a3c8e369b))
(br 84
(k 6 10 0x2ac8d0ca468653e48d53a2a85bec5389980c644194e8aa1604bd2e16814863224c24e5ea742df6791362ae1646cab8088340480ce4469029f91f252653abf)
(k 8 17 0x1f65a87d96aa733e421117d9568d4647da5e24e9688c2cf22744ebecab4a84eb3d0b828559238da5602890fb1273d8f94d87ca6df73d5384b96b21232796794b08197a5c5050288ad44a893444f2fb1124ea36309020db2798c143093a8dafe1612ab5236bf80a645a9f68ca423c8b53ed2a1563da349c92e9b5fa0a5048d2acb53ed1903ea3519498a3a321ee474b3f9e4504b54d94b3f9412d4ab5ba544fd2608f3dd2c8cc6cfebf8a8ab24efb15622a5d8c88124df72f1565a8b52ad2a1f68d93a418f6559748ba828116641a4cf34b125a3a5e9993513b198d83f9269ad2e2ebf131a58ab24c9d92889112f92a731938b38dc161646cab1565aa543d87b479175587f8dafe024843eea646506790be9290642d2b49ea705123599361e5051eca9a7e5d41a759e91)))
(br 75
(k 8 15 0x4bd2311948c85c451e4f854a3d1611948e5e8f1633731ccc132489528f20255cbcd6102631428f4aa0a19e631569f58c9c42d2751d2f4792f59893889404206deb1a3a3c5386b809632f3193f1b11e3194e28e8f27c7dab64bc8cd1e36635892724f2f2cb2380832e671910665c9d9f2112312240cbe2a679330a6a3cbfa3a5e4fc6c18c9fa69332358c3488902828958a91211ea15382ea853a1020ba7f2351f4b0d682c9d9e27ccf2b22068e88881445479392f292a889b466b254d1e360893f9534748c3f9742fa06968f58cac2849956450c8c1cd225d237110f665a04fe204a14e94756493d041ec8165c8d3716591ab31b8088d19620ccbb09054f5019bc9d9e15273152812568d9fc52d1b3f86924a6554a0c4691b939ec99a8e51e4648e4a5144ce9b3724f1b2e85d0ba731951b88a6d633f)
(br 141
(k 7 12 0x50ce4285368c96e7349ca91279e88954a9c284fe4456623d130b03f97f4b5994b9f84ccbd654845fa7f3949647010265367f24e548c329ce68f4487f0fe29c7f4793f273dac44f91e0a7478a13fd2cf248d0b0fe50912b74a8a71bc46a3d1914e80c8e5e4fc6709b50a748b9519f9fd7e1192ea7c8893f9283ee8e91c9511a4a3c4d92f44492a93231534b4793f5f99c2ea224ad3fa5925919fd6315)
(br 147
(k 8 12 0x4c9528f2ac9b8b732d1e42d0155a244dc8f5091554a9c1ad474cd0b4889b2dd4227b014ca74b113e538a1296992c56147899284b19b921143052c53acf19e91a7e2543da968aa46a712ab34089ba469b20283a4667c844194d9bcf48599f051233d9236586b5bd2d1e504a0cf49293321136b12461432532d9f054e9fc53a0229cab27d6229cb70be5baad1216f019f855a8eb113655c064613eb10954e94e35d849ea5e27d62ab8a83593f41a649f162a70b74e911296b74cb2d9e73)
(k 7 11 0x16e8cb3c92c050b2025893c13a912859e80ce42431748e0267a167312548e02a911195846d2d1997a47151114490b67889232cfb78cf48e7213258b3c67c2c8da5885888a253691284b18a888a2448d1ea72c552504619965fa0426d6242d7e22ebf30ccfa5d1c45e7e0bb178a99f59065a0cbf47858a168933e6f11152a599627cb14dc8cff33)))))))))
(br 105
(br 138
(br 92
(k 8 14 0x10a28450a0aa54586b24cb106b4acfb58a152e06b25a5c932dd3a10a45aac90a66971124853345adc9f3f09d24e95a5cd6485013f52a1ad2722cab7b8ab2a43d8f7389265ba769e6f13a50858a14a921a8cb1d260be931264492a6f55941142a0a67194ac958d64993a58c952f2f0f73691126701428928db215294246446525a08fb4ad2525f19909ac9084665e6b63bdd524ccfb267194947ba0a7124a116379c633210fb4aa842772120a44b1e4e4964625667014ea3c4653a28f1944842a4c7da760a4946106199c0430c852a0c242a54419233da74428f6970613d83e8c2c74286138a4d62af14252824a7130a4d5e2248d294932461865e7b4b8971091bcb67d8711f66d2228d35a3d5224c959bc85a56c3256fb1f649adc7d857a4c85a7683929c53abf)
(br 134
(k 7 10 0x12a42aac9d2661ae461fb2b0d723a8984979ee266ab1f6a5359c499c0497a66544c248d330a691923a0cbcf738a02a90fe4b8974f83fcb4258972744b3fcad2fac86125f0918e3f8f21fca7a32c7429f52642425c9e4e89b17e663f9ae46b1)
(br 99
(k 7 11 0x52906bf08d5f88d7b9f42747b93335a4ce3190fb0113a13b0128b2538880a3291a7c3690a2734f8093353e32933eac44f93a529474bd2728f3308b389974f30c938b1a3bee3248c25e461f6b1276675927a3485d214fb2780a242751e1f73f49d3e041905264ec965e12f8488b24cfa22c7f52c95ee2329325c465267f0c22aa7d6202d9f64b3b13b92c2c47bed7ea1)
(k 8 13 0x7dabca92126190930d2a30e3208ca1479499367d2564ab115e52a8a515217d84f94acb15e529c6324cd278084bd212fe8a514d6711453ed2632d1319405521b4790fb65a240e64f4aa797da4c4584acae127f50a3c999f62951216e254fbb0c7542515333ec8b14a26693d14a538942838c84854a589c447829dbd2e4d96ea19284793644c9d1d1164491e6d27e8b9fc4a9633323a5486944d86029d0b1a4897c25964844fe92aaac52a4f5493dc848fab12548ba9e9ea925530d4212f4fec3210933c86d7b895a3cd67112f4992f7b986a11454252a5089f02c8c29b88926af3eac64a13f2b0a12c64b2706d4cce23dd4258d3c389625086f65cbe3257d3f53c379864592590c9c24d623593f90c5c1f4a9358aca252a4745490a7d58cce02ab))))
(br 123
(br 146
(br 78
(k 7 10 0x6924690a442c5365914a23aa9809626515245893295321fc8f1bd362448f1529b24c576c24ed4790a957e7105f8ff4761a3a48a5447847d64478fe5fd1d233486387714d7f4730d22574938ea843986f3584cafc5f94a4adfa6f49853dfa6f458504e21bd23452c2fd12637c851eb9)
(br 88
(k 7 11 0x25c1423eb1d264d89b2e52f2f12e5f21a638a3b2e7e2552e4fc9142545435367f12b398a292c9b9ecca5c8c74dc9b98e6d1e43ea45262452151496a8b0d4dafc1f49bac85f9373731eba424851569718f05918488f2429f4424ca2fd8e4b61a614987d214215575d0f655a5e229f)
(k 8 14 0x1857f372028f0c280b1c88885808c29f0fa4a92e618951d68a4151e20a7d10b1920abf638bf26e1a31c1bcd61c5193aa3d4a2544d93d978951f471a79bc3792a4da7c2566f35a3d569103686f30a2e4223c47c2430bf48511e3f4de9155ae431e0e42c3f97f1123ca3986572ac3aa8e61b1e5a26f591729730c5c98f472ba791119b95625d726d908c70c74dc8f368f2930499b67a24d8e4d0fe4b91e30c97488f27512e4f97e908793297255824e6e97d754763986121264d0a66185330ce64b9d449a8e27cb92ac2953f6153c5c89363afe16617ea8448a4228f21359412444f97e4fd5627e971bcbf5cc844f87749b1cc21433323242d1955a1a5ca444f92647b1c4cd3b63a6e23cbf5cc86ca12647da45f91e55a1a9ca442ad4f378ab4f851e9e6b47ccc27d2647b1ca3c8602a9)))
(br 134
(k 7 11 0x11661d148884466ec385cb51d0b142952a78588851c552930a8aa4e2a58e87e9194894a970895288f559362249b4fa145452d52aa6233312258a66a0a132f12245871244de048a54b937d3e660c227d2637a444eae499aa6822e4a910a610ea4a846cdccb254b942a449c8ba25c9f42ac6132b)
(k 8 13 0x10b41455c244cc993f616828b18e8a4a4448aac2660a55ac612952167ea3a2468e8479767a7ea5612a124225c8584890c25fa244fd1225256309097849332182ae46595611e244deab4a89d0a9aab1c8495632d8e4ec754228a42c249fa7b210e24889d90c15730716250a22a8933548b11c44e952650b1a68a911e9d38a227511230ca93887d48827d567d58a14187112666e1428b11e9965891214a9274e2a5968268e25ccac5c8e32708b23d729d282618cb17e5065eb94cc860a085a7a2c38897269729908914aa1458a54c9732f065a951e25d3a4bd562449d11e4e92f55a1497a5d73337ec64554959095506fa7a163230c85888a126499d549d13f11f3b4dc23e461bc8f1c52733aaaa431c24cab3eac65a1b424eab332669bb1d52858e9210ab90c9c63c8e0b01)))
(br 128
(br 144
(k 8 12 0x2a49b98e99048d1d8e9b9d441d1e5593a95142548a1126991339189f9ad26a9aa8714ac7450a5a4d8b931e0e51c3aae4a3b1d375f8bf28e4d18c3a8d68f8c91713fa6a769308f4fcd6b70de578915f86b47d1d52136509fc9f0e62449949afc508de2a68e49a3c22f3f49aac5791e378bf2be8eb9368498bfa393454e4e24cb79b927a3a3c969265bcfd3b2516255857a7eb924e9faac56d25a3a7ec748893a465768e4d20e286fb065aea64489732593a3c7dcfd3b05)
(k 8 13 0xe24c438a4512244c74cc14082488fa9f2bc32a32c7929255faa42623eac44cc7f2fd420a163cc5629d0fa5faa4235620a29b41d2a4dcc75fa464a27442b1c4f447d3e169182ce44e9322149f91f25488891429d083a3e1606ba7c8e1a914a8ab31c8698eaf0fb328c73ea7c27e9b18e8321a55893639f64a4aa4431d324344fb1df61950d2464f93d49b1c4faacfa850c34a89b53d074fc4aa464a9d58831d424c8a134c947d8ea1b64a1072563aa48692a53d370c7a3a6e8f0c783a1b3f92a457e162ab4341267d58b1c7d9861948ea46c74c92344a744797e23cc78396b0b747c2e4e24b0d0b13e956c791a460b2d))
(br 133
(br 126
(k 7 11 0x486aaa1242b912a5b94a41555a388988cc45fa5e14a6b2e49792a4e57e918bc34488a3a9625d7ea11725fa4eca26ea7a7c529427f21a12f4dd26a163972bf308bf14b9b88fa3a9e9788f14ac75fa84ea0e21dd2a9125e82a42b914747a9e25e5ea10e208da5a0d7224c9750afd3b25)
(br 150
(k 8 13 0xa52451e89089a28a915289286aa1c47d28413b1781952895295f45c5787547d1e4b210c7508712255e264a922431eaaa110d465526b498890e3510612764b212854b2f083c944e907869c424d8e55a1a7d48893cc448c35130509d26261485121fc47a7542434ab23c24f3db5a742e88f5b94a7f48a5421a4ecaebe8b92512b61a568e18e86d7e2241d194986398c3198e939790d1321325d24a9363956869f415685aaa244eaaa434c695578c7434254e641c5d3712f3191727b37aa9254dc4287f17b5a4c5ae6f114fac4548509b44f68e2966e1c4950a7253a912912a51e24d112dca524a41aa61a162509b488871498fb4954a911313884b9d64aa96388926212b174de1a8c848a543ba84a2a627192dac7d986132619c429a864a8f0834484cc652538a953abf)
(br 130
(k 7 10 0x4ed1c245732b4e463c941733d1564a8935ccc5254893127a24e62b912263c953b2711298857cad3d4c57228e49a446385fb1e8eb192c245f92624d474487dcbe322449d891a3ac44a85fa94e29d928096994968ebf092d1d5e5f826a449d97a4d7321)
(k 8 14 0x792e4954e67a3aa44a925e4bd724bd420e34516e914aa74978c72344a973690fa795783ea4d114fac417e912c4589225fa749e852cdd7ec79c81729348cf4750e24a8b91729111a715fa74579274fa22119a7abc9f2fd26b1a2c0c27a3a9e463afd222452a4f4611d57218e498aecdd473fcf49506d31d272f0da4dd8e31cfebf508af25c9b98e9f13e2fe6f110bf9b8ab2e4c797a4c4b8fe31ca5ae55e12236ae4284ba9cb1d7f4758c24244b92546388f5fa84a9a39475b82468e2458f5d52854a3c97aac2fce217e8ca44fa22e9f4bcbf50b1c30ae5262769795647d74978b99da4c2bc9f93c445785fb1d4231d525cd1cea4ec4fc9c93a2e5554b5165e9312e578bf0933eabd8e5cd1d622bcbf0bf2691e5ca4c3c8b3aa72751d1eb7097c64bf38972a54ec850d))))
(br 88
(br 163
(k 8 13 0x4252b3d11145d093f9175f884a555f3115f1911145c1950b193f83fc5d7f3703f97e57c5d2a0931ed2b1798a329d05f996620cb5492f42d5632c709d31cb924f19485327d8c71214c90ab984c14639195785fa44a94443f97f370bf04b4aabed641e7e9d07dafe2e88a32c79689b0b94bcbc4b87327439cfd367f09112d3a638975c9174ace6bf0954e87d63972af9092f4ac4acfe5fcdc49942c706d24436a5d7e0b76b57ae61325)
(br 153
(k 7 12 0x31e4707085a482ad3744a167a216631728a19663110654c8a9888559f4635550b1926210a93848858c85ca16231d0570af17d26175234bcbe0e1267f27c9793eab04993e6125d42c712e57ae61225c4f18e7f1195cabc1f64e63931142979ba7e232529626e5d4b8714e87d09e1f53e655486b25cc31864aa4431a7f311564f9267d4289f22e1e65e4bd1742a4c928d64b8af27c971566b42c8e130d)
(k 8 14 0x4dcab2e4c720e8c8b948e0a9124a8ca0a48e2e3ec4aa4b1749a7413e5fd1492b1c4995eb9488c345c9f8f228673254ec0c888938b85656b49c5c224ff119b911127175594516c6189f24cfa7f8684b93e6509f8b9f661a244f9f4a108bd45393ea4d8e0ea1071942a0a44482a4c49a23372ac9190549b1e4a7d09fc5cfb30d0a82a245ae2e868ab91a5522232652847d9861ac931fe2e954ecb48ba4a244a12e45c9432588888a77253eca184aabe9612a92d2e7f1749c841fed613f374bcc624aa13c8631e495a4e26c86a6e9f8bdacba1732b45c1fc9f92cde224745ccac2e55e4fc9c4957e24a7907d2548942dad3f3703f994950fa4497285b58f31720a4292b319053ccbd2709)))
(k 7 11 0x2423f52b314f52514224426e47314a9721c4912724a8baa109550cb4a9a8e1365d97c864b0728a9089924489284979c65a4852f7e87e9e52f24412e5d97a84a3826c9f529c425cbaa12e65f2192c647e8912e67a978910b596f4b48cb52b0d))))))
(br 99
(br 138
(br 140
(br 123
(k 5 9 0x5fd1c51c38962509234b92c4c32ca5a2d422961b5974f3781c54b4f55cbc929253d9414955723)
(br 151
(k 7 11 0xb124ca5abc1ed722447152a744cd222bc57ccd121c4a11225cd445c9124ecab38abd2652c20e966b04f1ad727b09192a26ab4e9bc24c8350847a0d628086b156930559c5274fa8855ac4558da48a4d5e7d10a368b128471214a92965a42d5e2ad3aa720a5386f358288e26b4e8ab0ba834486d27542414509065d09d294ad379ad228b)
(k 8 13 0x12d0fd44d0649a748b2462c65a20cc329d3a244a1459fc918216b2b1968a529ca1458c33ec929b47da2681a0c2e8d63ed63334ea3c4e8389069d9292d275f6bf12524a8b8988308b48963259d8bf85abc2fcd61f525418ac95e3ed3ab1998bf0833e94e38ac42fcb138abca59f624b4b498f62c5569d91d3c4b87141854a3df62b4715587f172388fa931f6b12a852cacbec42a0d1eb196891083488bb21147479414fc4d05458710851f671418f614e71225564f0a712652a7d4f38838a7d4f5c93d295126b09720d1220c931228b509747dac53a0b13da343d8b13e90553a0c2460a8b0834e885234712a54e58bec58aad5f27)))
(br 125
(k 7 10 0x27f1313ab11224eafc8892289a0a5f857e671127e29d47a8abf2358a344e95e2026b9f891a4b3f8988d1c44b61a89588715faa44249d2c4829632d4ccbfa3c2c1c56205d5083e92d6325152508af23d63013b90108d3eac45393a5886311e45906552ea867a44cb1163490a731a5a1754246cf42492d428ba38c05122e4a711657c4c15d425894f3d4955b27)
(k 8 14 0x7b32d0d0712b4b665c4c2bf25434ad2599629cf614fa1c94426a30d49ac417244a4cb62c4f612154cfc29e435165856a4448c3432d53011014495ab196a5c4ea4e858935490b275624bd5f2a49e88f22d5b0b7b850d627b96ccb9187122c44b2c659eea90bb278085b27e56d0d2732e26a10e25684be83134484b602a912737a2224f0196a24d612238a4a53e032f153237b838c450d4042848946892d147d154e22355b2358aac5865e7e842cf64e27b2f25efd27b275092f0b19ec9d5a049174851c69e1745888b5ca167b2780c142867ea4cb6858ad55a122a4fd42d2d212b095a3f953238682ad5317808589ec5893a6b2ac0da93274e22c4b91ee713d84e9c55743142fd03e9fd479d845e075b0cf4b358489c47d55aa4588a548956244489c44eae41b5ee8493aa149c2e4abf)))
(br 123
(br 130
(k 6 11 0x495232035113afd17226e9d8b92725c94291a5a4ca5a9452d1e458a5a3caf4984e50930a4d7f4792c2c0e22ad234508f65c84fd9b8398ab42c841c4a1a5bf65f19)
(br 85
(k 7 10 0x1431d44c88c348ea264441f50b1d8092f2672d86aa488a1b0b26e86bf49692f7e92d4bd3354a8a08999aa54a48c8ea8a222a9a78534f90157ccc14e89378b14983f6a2712450152cbd0b190a18492d426220e6910d648562858c8912bcbf2be9bc44a58593f4dd2f7e87711a5f9949ba467111a48a84469f55325)
(k 8 12 0x16288cb4fd1fa4889f2649d29cb142d144893a51ccb24d632523251e4a1625395b253dc8c8c84650b3c84994ecb54d5442c8b32e32a5968a547452c65fa2727e8fda5a4c08fa3abb4b2768488229cdd270b11a0c7371526f47919232549fb4b2167e8548f35d8ccdd26cb10742cfda587740485cf6721bd3a4250b3f4c28b92a84464fd928d628e35c967626f2d276576869b89d142388fb391424c9411fb4b389868f258584368a914241634b8ca64a51264686d1e43f4e2614c88d222839c43895a1854b0b48c94f6bf)))
(br 126
(k 7 10 0x10d2e43aab489a2490a5e1163ad54a5898a5485134be4aa10a1224ad9792f5293788aac5689329c77126b92b64e2e44c64e97a86262e4308934ea8452ab64b05052e26939892d9b889a1a9397849905a3cc537848934362e09d3889d5c89d2644ea126150a4e4abf)
(br 132
(k 8 11 0x10d0a9175432527a1277d9433d3a87d95b211f649d3711afb50cf64a44c308fb50c9e0aa704b67a892e491c368a1fc7d9268d1232b43eaa5562a5f7330f62fdf7479292712307347c9df74782ac45167a15a6b097a3c84b12fe624f44793d4bd1c569432f25e0f24fa867b3727a9393d2c68efb0b114293a38589ec939bafe4a27a9b8b112eb906d2667aa4a865e9317217542568ad0b15697f253d8b911ea10a11864abf49d1e0b0b)
(br 144
(br 133
(k 7 12 0x5fa034720298a1498a3345222284bf49d542267a17f4717e899884ca9c558895f9c63227aaa9e5420994b97f4780a94548a53c849d2c39aa6792a65a24d3a07fa3a5e791729d15a1de5e83cb52e24ca55589390a5493a5789d4fa95f6444a514a9114aab0e2294f2194a12e4529c53a935fc94274a797852e4b2723280883d2e4b2f49853c645fc04284b61352e5fc968f05)
(k 8 12 0x474b94f44197252c6429438a441ace2b98cc942b65a7d8fb1f6ad928aaa147da95258c8659427f24a2854a4e8579050b199ea9c5fa467d845cfb3295b310fa51cca27a931554ed0665d1d0b199689ba4e49d374ed178ca4c838fb8894b3eccb12c938cccc275422a57e25a579cd654eccb8cd1e4a24653927929259d9971982ac40fb4c90b235481c54a911567d8ab3ee32850b6a3a6529596559f6a99687d94b838a551d7ea912652a8e294559f65a51d5e1bc359974704da58cba3a4ca5489472946722caf429430ca4994b4b071419177d9753b19928bf4642149d928715593f7dc9e0b01))
(k 8 14 0x9112254c052e50cb40d7190d7254e852c648cc961604199719889432d27424a4fcb54222252a9c52b2c50c96330b9e9e42154591829ccb3cd163213a54c8c15f3342e8b19928a112e569433140413e791066593a54a3cca15e7907d419968f42c648383c86b1ed1e65d66328087d0fa85274910adafa5c3e93aa11223ea367a24ca12be9785c965ab105b232931ae4a0a9928a98b9ae02203170a12e4299c53a071a2a729d06d508e32d8bc9616bf24e8c853c8c93c949da464eccba3c656224cbf04c9869d9bc645f85097e939695393c961705))))))
(br 123
(br 84
(br 85
(k 8 13 0x42d112264de231d25642e27150de1951661bf4223558e941121586831f4ae2ab926e99899c465a133aad041d6aa52a2c99b0dfa037ae69f2f11393a47418ac640712164755999214cca68e2889d4359163ea141844f1ae661c586a59694f30cbed062b0110a42526889194e52d528464de854541c65aa5489110ca1d495a5e99996aa8ad05fb0d06f4991a4051e0de4991e4065b4b07d4bcfef652d3f4b5410d64797230d420de6b30ce3694891d43450c250b0b13e8e242d4280cb4a7a5b1920e84a33232c2a69194b69f1199849a674d2233f17d378b91ad2688d0488cde424fc388979bd434b071284de49d05fb25)
(br 95
(k 6 13 0x5063e9da6e6b21a1729192c2c0ca4ec95372e616972020cb012c4388fb159288ac04294e21bd1f254e90147429632fd07fb48328e647d64a551d11908a17ec966e3f5010809fcca3ec961a9b)
(br 80
(k 8 11 0x9189b24e6f1d0fd4066f2d1335ca424051115a88c866e32c85a23379691d23b372e426e3a757ed5489a324653a2c27ec65731504dc8e2a06f4ba2c0ba389bd16c314728f19504de14d2e91a6d3a24c1bd2647b2c37a2a4ea2d235c87333c5c9230b30c42eba7e90bb28a5c660211e6f174534ea2c0de3a9cd2e1bccf595162e5262176547b2c242cf3f5163f49fd74fe4056528e4b98437a8efd398fd217654051e0de8b1fc8ea3cfd4ea6e6f25)
(k 8 13 0x1110de1fa6f47b2c122b94348ba590d2e441244de27ccb33e6e930539947d2b64a49573230a71facb29453997158c92314a65cb5158087d13351d4b809631992890963250294ca9b92c053a223550fa5694b1927622c9b8ec0423c9d4d92b22c8f242cb1fa478fe9b32880ccc88a568cc84fa4851156c966e0412c51132c94449512c51132a9c88922cb404529331d5155399719869154943f54a2428b32c90a764a1123ec8435a446d8ac657297))))
(br 78
(br 140
(k 8 16 0x11ab908b5cc5455d12fd10511361d14a54490b1263f4de8b5cc8414a47da449a29fa5155626ea2c957e514a53c822c935c92479173153f682057d6545959366f132618a3c2c4ccae4abf2ae42710a58a9322348291a8b5cc048ea8a24d7203fa16bf498f7454c85f9729710b1ed667f26d86b104d9562ac9b57c5413d1538bf6820e28d2ad161132e62b4d3f496a8a7161840cd6bf0d6a50710deb9a2c15320b29b126ac94a82839afe8e2d652cb4fd9b8a5a29c412138a4d7e3f51ab992a4429dfa08ba188b9bd75413f60a173613f62a51d5918617e73a3a443f86d5c8bf2cc9b22cc348c544984dd0eb242c89a2c1a49147a6e8f21024e3b61a588b2be6f24e820a69b30c8ba3bf64aa1)
(br 80
(k 8 13 0x1fe1283a16954041267f4ac7490891a3b399e93907126ebb2180c14898ba11b5f1745f9c60242c2fe164d8a73fcf6c3153f4126bf2d9161665b22cab9386f02dd76d2999474897e934684ad4e459bc4de1248a4cfe22c30d7f4717e2fd225ca4e160de48d7e1fcf629f09244bf33cbb810735f8776788b25c469177b0e2914ccde212930e26f3fdac488bfa38bf4dd261fe473f0de2fe8e5652e2fc97a0a0a4ce465a449d43379262bc8485ccc998af039ba3d3622c8284dc169e30cbfa5913a09bca5a0a4ba4c25c3792f374d895a16930769b5fd1dfb25)
(br 128
(k 7 10 0x4b44c8b9378cb050b64589193848c1452cb5565f9c422d1209a992252e5f9fc92a5a58891a822965a890de9155896b0c8e8951c523255f91524f39484b112737a460a9b12224cb10e291968c0a64914e60a091c96d2b90bf37a462a8d)
(k 8 13 0x21261afcb0c144260a12e5f9fe2a3090548885cb44daac85936bf90a245597e30d0b21282a469b18630c9385936bf07b4daad621634509089f61529624dd230512691a0a2998626d22ab126474aca8e49a4685d156250496b0c42e5b4741448d2a52d1482a173748afce3250bfa388a91584d041647196a0ab10954957e82a453625cbf224a2956710e2b124a5597e91858591848928226ca0a2522ab2564ad254c84acb495d0522bf7ec3416325469211233d116939c4496430b0de1c52651562495228d23a90838d864afd828fd42c970414b72538890cadfa0ee38c952185a4d7eb9))))
(br 85
(k 8 12 0x40489915135138c89b9289b809f49511e8092a2328524b2323296c44fab12429689584849e2680a3e2a12180c650a5050d465fa3f484a5448a430182a243a8de46642494612462a848897e88d0e68290549c2c2462a4cd2590c644ce32fd42ae4588b121a928a2c9562799685cd05334964224a4590d4ad253096c5c9162e458d164a6d8a9194048ca5b0d10d4668315115a2c9424e821864b054891f4ad3310d465268b495fa71)
(br 92
(k 7 12 0x16e2a7ea348581f46f8aa4437bf52610afd0934050a2b523154585521649899bf449c8516854bc644ae1228ea0a332b4ed0b085459be420de1c4b685a4c2b47137a2d22116499229727624293959bdfb052561332b8c9154241b62b2506d92c86160db09265fabf)
(k 8 15 0x2c4e3252b50109929d6248c64163254065a2c4918ca5c3f51f41d3d4a95a2247124238962a78ca4a80c141b4793f64a84909449224cafc12ca51eca2a4e961ec9b91858a4c5b0b6424f61c5014dc8d1a40453c6444a2c9b4b8489f444c244168e52a6495a32265098592b7ea4c8ca022c49192a6d7e8f044985012c4b3248b6488b1245361844c94eb124616112917e8913f4a2a1448c5417d3348a5e322c4a89c50b0fe2c4468de71a2a149593907149a34808e26fa784da172d92a460a22442e4a7906195c24fd2160b72b42d2644d1f4ac52d1b253d892ced1f0b72b4da457f0d)))))
(br 87
(br 126
(k 8 12 0x1bd254ea5448c3447d1225486889add118590d8aa2682ab1564ccba9289d2ad4a434ab2e62a454225069d24a9993b41ae495a3e24c892e666ab9082253a5c9bca70e24784ba4d728b126ab33e27191564e9722e49d4c89d92886c5c48973254ae2a1274140d0908fc0d269985afc2752256892aac42e4a9d38885cc445893cc51385a3c8fa16264a78ca7485a3eab44885cc449a7e24c959bc9d92683216bfa3c8448525454892763e24e160de8b67a457305)
(br 132
(br 130
(k 7 9 0x10b58aac8590b48895937470e651d270b58a54ad10ba48912c67a24f3d7d92311e55c9c40e8e93c2e62156931273d9167f15755adc9389d2aeaf0b89a2448c48cae8e4c51525692a63470b61268d48cf64e24e899f695b3d6e06358a14a2aae6124e5265692a62912564c525a3c8616b9)
(k 8 12 0x12b42c2c48985a3c26e7a9292a9d0912c656549334dc3412a9d4d895494b913626d3317542d451b0d5892524a8f2741628d9582b4b68d89ae42928d588792c6a30d8ac8c2dd2a224498a92dd27a0c4c2dd22958aa1613685a5492a1a494469373199c8d62ab09ba3972039cfd4796a6d2a03d9674724e972585855aa492a1a9b14b9295a52e1a7f17256a1a43488ae45cab65751125a5c2e2abf24e24e9524a88a35622a49b21a5ca4a0f2b74aa7492952494954dac666274b922658c342a67f2567927024d2258d354b93c96164cc48ebe21ab14d891c3488c95533f0ab275124a95a44cb15cc9e2afb))
(k 8 13 0x254b10b14d8b146c8c3c88358c6456a3e33d0b24e85a9e6229e3292c1424b154053685afc42e7a2b4899092a58a021ec46a6e4611253a5c20e1622ca753e2a7912192883a28a707d41d3e2ab18c89148498a3292ac429e33150933c92212e41c668e20e9f0b8288aa4c123258a88ac5e029b12624e2f0b5fa3c44a024a93d09b58c9458c044da56464544da173d22e85a5426e2b0112a2469b42ce3255f84da16a714f3d2549090b38c960a244b11e44d9343c94a29e2a242a782a2417506589253c849a6491906a74960a23e6f14549a657e718ca7428a28a7b5450b8aac51a2669192e47d254cd07150b724e4a2669da15610bb2541c86320cf42e32117198aa448592ba3895d1e3e4652541c860a42c8c92147d1785a4d7eb9)))
(br 129
(br 95
(k 7 11 0x44ae467092a035b35a56731fc2253a80832c2e6e33d0b1ad729723c9297211e4ec948f86b4ee4ab98a8991332d0b98bc542d92135c9602294fd4547d465012e496a1222ea79fcb147890a8a714e9732585a0c26e8998852a76320969fce250a764a232a52122c51e20d3b258591911e4ec962a06596c9492a2a8f12d12d486a72552a76029b)
(k 8 13 0xad404b948c92a2aa128a1cc8f0e2809429d96850a751f33dfa29e8f1429d2e62b190fd4949d2e63e4dc808c293a74b94f89d42d0122f154799e0cb539194b60224aa39971967a3c8ca4a496029d24a32e3e0ca992324dc960337092a7ccf35ae52e23e3abf44051e6790b47dfa5d2162e63e679378088f99e2668599e97479753b251194e9731550c8411e679968a8a8fa9288f80847d15154044792f259184fa0c92a5c8a8971069f33e8a731369d04199653a3a65a292d25e4a8aa3e32b1))
(k 8 11 0x14b42c9b1fc2e62a67a7e486668b04e9731542e4e0e2329fd2f0a54e9732199a0c93a1626f214be663a91f2970b05d93a3e30cb706f45976669d928b98aa841be4a859198a8c34963e2331522647a5f0b0555133790a271f45aac97a3e89886a2432ae4ad099d54ca2970b92a866e0cb0b0cb32a841d66ead14b2b6172523e97c365a485134bc296431f08932873266653ab3c17321285171522a8f921224b999899975429d8ca5c44d2b8aa3e13b254245cb0e16bf)))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H4_R1_H2_R1.H4 :=
  fun r h108 hp hmid e1 e2 h3 h15 =>
    OMA.W315FirstRed.closed_to 121 (by decide) [] [106, 102] (by decide) OMA.W315FirstRed.r_bits121 OMA.W315FirstRed.b_bits121
      OMA.W315FirstRed.closed121 r h108 hp hmid
      (fun q hq => by cases hq)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e2) h3 h15
