import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H4.R1.H4.R1.H1.R1.H2.R1.H2`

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

def rootR120 : Nat := 0x3000800000000000000000000000000
def rootB120 : Nat := 0x2000000000000000000000000fff410000000000000000000000000

lemma r_bits120 : ∀ x : Fin 218, Bit rootR120 x.val → x.val = 120 ∨ x.val ∈ ([107, 121] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits120 : ∀ x : Fin 218, Bit rootB120 x.val → (108 ≤ x.val ∧ x.val < 120) ∨ x.val = 217 ∨ x.val ∈ ([106, 100] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed120 : ClosedState 218 (rootR120, rootB120) :=
(br 98
(br 124
(br 99
(br 85
(br 136
(k 6 10 0xa1889bde7f2515e28ccd4f4f7afa9e3dcad434cd4f67f2312558a2666c9c928f7a29074969a4955a57d3f53e1a41d5f13e43cfe7a2148d21c9ea059b33)
(br 101
(k 6 9 0x13d3dd0249c943dd5910f358c93f8accc9fc4c4253e5788741446b3479a78b13348724e7f23152465134093d448379b437ab54229c899f51a1e4426626d21a668899e9bd272f)
(br 87
(k 7 11 0x7dc9c3ece32344c4553d93a0e4bd178ca4a226276f12597a262248d2147122a89a0e7d91886a62898bd6c1f632204a5929258988d24a7d91bdc89a4a19d0610d4292f49dfb13448868fd23626892fc8682d8fc6746c1ce293)
(k 7 12 0x2332f0a38ac9c1b4389e51a51c8c465134365e379133dc668fab10e2814f90d267191f7151f71323289a9eae8510913d379a253c351906f4494e849a31321268838a24df499790745c2265ea35fa4c4d482ce4499472514a2fd027127292885494b73d23229e268b8698ad34da41ca3262848be672151a4548cc9c24ca597c4c92a33177e9132463de268bdb489844cdf3d84d5c52c555aa1))))
(br 82
(br 69
(k 7 12 0x454196263f4a7b062a4650d112435255cc54ef3b034d159dcbcde0fd16d46b911944d3735b053e93056c5d2f3dd1392a0a28f2f25f1744dfa226c12265d226fd1f689ab62aa109ba669f5192749626103257b99b1122e29717a4a4a4bd4e335f616c4967ea3a5f1529e26af)
(br 61
(k 6 10 0x27657c64a720a8c891cee1ad11194355e43428cb9b293986cdd2643531adc5c519ee888d306d4793b46bde060dab117e714983e96c3ea055e2bc38a4cf3250ee28d1588838a2453a355efb)
(k 7 11 0x2850efb0bf929a221df65b11e6b05f8fb250e243892bdcb6d19d8d12a27b9a68f13e8d358bf2bdf6a30c134da2232fd4351520e5fc944150d60b44b644c6997f2526e5fc5c929a33b21a4348c9194a66efd4e62e1b4671e45fb4e4a21ac168d2cd693)))
(br 88
(br 125
(k 6 8 0x1151073d57a84659424f55ea727a9da8c93a524ceb22b456c949fc34ac8fb3d9191907d57c941547da6c55024fc9ecdc9ea9a21515accce229f)
(br 101
(k 6 9 0x86ccc20e86c8d3e4f50d4789fc8c8aa1a9ecbd27091421f51e1b4852047d4f8b6cfc36c241e4d39e8d3839f5272509323286b4e5e1fc4512763918ad2133d2132521256c3423c8da2c666ea7)
(k 7 12 0xa3092a15461a725499f428c86a4e2e1f4a127c3ea962b6b6a309d9f62a9305fa4cfad39296c4950a22e9bc96062148b8d392c0e961467d9d87d2133734c19a46d2e2e5388984a3c3ea7c92afd266b057a2249c362e21b238487928c2da22429023ea7c1e4a60bf36cecaf3ea4e4a4dd4e7b)))
(br 101
(k 7 11 0x20a89cdc5088b46cbc1f64648d9a52c4f4893fcfe26142448fb4d1c65eaf075849334bc87216b20de4ce236f565422268a9bc9ec8d11448cd13d89a228cd647d40ab4468fa26697dbd591f4da127372de335272f11a4399b3345ae492a128a88f20e1a0df2f24b3f4de26a9)
(br 125
(k 6 7 0x3048aae486aa451a149e8ba2b50e5fa8427a4f55b2708b2ecfe26af26a8a93f4de7a28c56cf66711)
(br 69
(k 6 9 0xa70cd1f48d5ca4c409fa214c14695a5ad17564baa1117b591549c92c1c5199b17a592f4fc112933de834b89abc93a26336671117217542568428b6ad2268aa86b22bcfa13f89a24c10fa46ae5273b)
(k 7 9 0x45cd128c60a0e154af92a2e68a4c334bf498d317261928bf2b5a33b1461f552153252669dc651781a222e42aa12a911ac1499ac24d110f738abd1210ac11c491a22891ee8895e42a055a126579f5727b)))))))
(br 81
(br 143
(br 69
(k 7 13 0x712e48d2c6b72264a972a5071468a72bc5099d9e0d29d214792356e1dc194ee1e55f632754b5f28e24f41576762bc548ad8883b2ea7c26ed6b72662dcaf27c5fb58651ec56c56762e656a5af96c6796e27a3f6622829f568b733e0b270b74dcced615a82c9e77370ea152accec888bb6b4f8a9ad7274cd6e4cd5d13cae9319999499c554a832728a821683537b895b4456aa741938832b495cc666ab)
(br 104
(k 7 10 0x16cbf0cd4e92a46b0423662ac9262344ad649a9f5825fb3c4c66619c7793adc25471959363d92b21a7b32838cac9b21a7b9ed7e26c4e4f75b2932b105435ef3b2da94869594c486d6d2b9986724a9aa764eab)
(k 7 10 0x40d2b2723f51599aac559072ac9bb78a12957e1fb59149acd74565fb3199886ce498a730319a558fdaca63338b9843dcc6162772d92522aa09033de4b5b3d92745d33958af0838a95d92ac44d4a4c566622a7922af72764aa54d93d0ef3949d1722a0ef15415ee13a9f93d048a91727c77ae87756ccd567d15a11a3dd7c4990eb19593544431982b71113eac536a7)))
(br 87
(br 69
(k 7 9 0x52c4d2b0cf9d92515667dbe5707046d2ca5898a595d1c869258c90d4962a294ab7b8a55cc86a3292d2c49aaec72f1474151a568cd2268cbf4adac82faac2b4e23c96d263ec9f1062db3c82aacfb272629587dd8d4b948a5beca5cae2a20c224b641a968f17)
(br 125
(k 5 7 0xce4551749dcc569dca594b8b886a128cb4e5e2273d2b64e9f)
(br 83
(k 4 5 0xa6cad1a0d3a6cacfab1)
(br 139
(k 5 9 0x10d4948992f4a4a5a8b254c6b67b26c86aba98aac3f95149893a39479390d51c4fab6972b)
(k 7 12 0x41c55c4c97a4e4bc95a0f052763da5747b797e24c31a2a16c6395a9424c88bdd56b925e8292fae87b0b72ba3ac4fb2509fa593151c55937079189f1294fd2c9b135ad8777b926ab9786693a334ad82cc5130fa56c9494a2627ed73d9392756c97a4e16c67aba4c3bbdc468ee1dc8a2ac630309136d3368e5b3eac41268d38b3c448e2564c220aab3ea7e5709)))))
(br 103
(br 136
(k 6 9 0x495371194193641d3745ccc4dc83458da494fa669fb270d24254249c849835f23871494b622c99b040db579e8b166c266e08984d5d7f2b)
(k 7 11 0x4647ba670d256495531504194f3d0fb25848344a7abcae1a49453cae2a8512511719a588491968d5d7e277258385496c9f0b68b939090fa4550d3890d4ab040d30d9ba9c346aebf95a4c98a3241d2b41429e5645cf493a5725848a722c939ef25051e93092e9ef2b8aa840a3db4e253cae6a20e7a49c958b65f88b27697079286929a7d116235a28329c459ee4ec963303))
(br 95
(br 73
(k 7 10 0x10306e3fd2c4ed039294b40e2e7d0a3c947f12b8ba6e978de964bd2babc24a3a5e4bc1b925524ff17a592babbec4ae32898371fe2e2332f4ac959471ae971769a0626f190849827b4f844c353d95c4eaed1)
(k 7 11 0x13b24a8bc0c344fb9d92581cd421289959091ee7d9bc444d5423de22ab13b4dcd352d4211e3f9a53a1424247bc34d3472328aa564666f3503e8d351425459bc4512c301425d1a6534b8b9039badc55e5e1fe2e1ef0d297251de7607195a6ed33de224644ea6e4ed2b7bc9435c5e06a5))
(br 79
(br 129
(k 6 9 0x28ccc7d45c2db0c8bb043582757251929253e986f722e0ad9bd6cf62468b8ad9bd6c92a2f4b359291ac499597b96c0dcb75f95c244652593a76a589d91a329ae6e45d062a47149424d112dae6568b)
(br 136
(k 6 10 0x2a32b2b6b798737069cad860b5cde7b2b84d5c27a6696e6e699820fa60a12235166b2b6bf3326a334fd9985cd5fa4a9b2b8ac9c2ac4694a6b308831ec99aacfa4dd3b4cd1649c22cca2dcdd86f7)
(br 73
(k 7 11 0x4166e84ac4426aeb913a55c7b9bb4484beca58fb93894c4d19233654cc8ca13279ba2c4248b68835b4438a2ca591593bed828d12b44c68c6492a663069317b782b5525ca2c4f4d12b6930993856c4c38cac84889a1a7160b46ae5b11a4ad253e9160a5869c5a246486cdd1749df6d3)
(k 7 11 0x3ec8d2b123848ab7bcbc4acfb8a8cd2b47d84c9c998fb4ae4e3fc5c939ee344b91f43eaa66a2b26134469907495ee7d9184650d689f66524e4550d7b96d4a4647ba1a8ca2b6b20e8c8fb8acd4999827d9a23e953230e210d3a49d6f20a92a1a8abdcb6435193de6ea534cec12b4666ea9b5805b619f73b86aa66a1f4b1212a90faad0a2d1918fb22d6e85))))
(br 151
(br 73
(k 7 12 0x1152324662b4b27b271254650d15d336128ca1a67a58d14650d22e8c95b8699da652c4268269aac66a7a68bee4f492969b9f6464459a233c35a73b03baae121139ec2519435f60ceab68884cacfb538a713155c2455b448c86098cd186becbf57)
(k 7 9 0x7710e0ad848829f5ef233bd2484a2a465094566a257092669eb4646a10fb45c448f30922e84a0a7da49092127b97484a1a436af23149849097dd1d0a22b5922a92836d667b0950ac4999253ec999ee8b344be3dd334795b4cc92bdc4ce2e86d24eea5))
(br 71
(k 7 13 0x20688ccc4e88aa333b445a6445ee7d03e87d3196d72434afa8efd54a2ca49474ce223f52581c5cd122e0ee7d3c911434a721b17a88a72fe7d7b8929dc5092549e224ad2581d7e12b102ea864e4ae06285110da45c9c3189b3685299517039b88ca2f032869624f3b20e2ea8483a4f1169b0c59696446665bc9ca84932825be9288cce2e7b8a152450a9288dbc544573b8574cd4224b3388d7e4eab)
(br 175
(k 7 10 0x1d46901e66f19496065d12b18c1b612a121292c0c9626e8540cba10b1311242cdc44b4c56a8453484cdcc68d88ac440d164443191a34a85f6b70a9346563189d4dd16274653b9173ec8b34c7da2e28b3715b255891234a36220fd9bc644ea563dc9d46c9606a5)
(k 7 11 0x349432968a4b1323292c1c525264a5258194317113459394650d1831195856aca93444a18b95d334222b12391744d44296329d81cdc5290a16f33889170a53c983472b52622eb750bec0ba44c55119583f657119b892c460e1f695a4c9b8b12955995c462ed3)))))))))
(br 87
(br 126
(br 139
(k 6 9 0x45a57132544acb6cd0cd44d16b725e2265b458a396ca8a8ad395a94272953365689892cbd134ad26435294952bad866cfe3eab)
(br 146
(k 6 9 0x49c2ad4b2b05d8a8ab3ccf45288ca95a620495a4ca555cbc54d474ee4e20cab9fc141165d07d9ea06be5b85b4652b5291916e498a9c7d033d55c4c4984fe3eab0f250cad4abf)
(k 7 11 0x10d49c88cac2ae4f13049d574188867cbe3224eab8989b27ca58f9f44551944e5e22b3b4e4508fb3d0fb4f8f855cac41956255052dc7c2da7a2ae83139f83c8de38c7e0613f130a53ed3e4e8b13182a7a22e4e9788b0de69cad4aa7)))
(br 63
(br 78
(k 6 8 0x1173ec8ca4a8183d93725938929f67b12a9395b3c0fb496269354902a50532d8425ee713d889255f69f)
(br 166
(k 7 14 0x49416c45e96939bd5a11241468fa15a711f4659168920cbb13023697134ad2745a4af70891f6268bb344ae2a22b2b82837aa493a567d7b99acf19619b2724e9fc4c89c551622666c9df6b70ba4689b29669cae2e12b2ed6455335f628a8d5389f22a9b28f1105ec9f9fa4ea5c96567da4cfab1)
(br 56
(k 6 9 0x2949f0cb22d2a4ad9e34d05113134f89f24c8312ad352c3416d2d97445bdc2ec153e27c9352ab44a99e2548b498d33ed4acd)
(br 45
(br 86
(k 5 8 0x1133348d2248999a810cd408f2b70813d87da76a5c4c92cac3cc5516a5)
(br 102
(k 5 8 0x22e63131094fc8d1f1094f87b45c9c4588d224b1848957dcac4ad4b56e8b17)
(br 134
(k 6 7 0x304791134fa24a90fb45d821e47da056e9512b52e2e4fdf64ad2384ac451656a594b8b892d2c9292b2b459232769ac55f6a5)
(k 7 12 0x2222549b12a4dc544dd74ba49ac415345928a9304898aa0a22ebaa511741c792b68c95b83c4ca587b4acd3a287b34ebab13de4a1e47da2e1036d95ac48f92595bdc5251992983138a84909f44974c12972522683d760a8d0f24081f713b7a7d12102fb0fb60adc849f6b14a81e481a2c9449a2c8994540bec27e2644c49a5657094680aa952ea222569fa3e6349ac4fb3d))))
(br 34
(k 7 11 0x7da0c45df645c4345d4a95afb95a4c958966796ecb1274adf692a2e7b22e15a41c9d17929f6898fb1be568b13bae8819ef234aea245c8acac86a27310fa1848152c96960f69591705454afaa62947da5c964e13f91a570d24644e4f3d1022347d5889dd754b25bd92949c82a1b230cf658f649caeaf79)
(k 6 9 0x9ea523350d14f3d9585d1f64ab11364a94a2c48149afc82a7aa11274ad13458cb918cb14260a2e9641c51d6282cada6335f68d))))))
(br 45
(br 162
(br 102
(k 5 8 0x1f691c343ee471110757d4749d167dc4c93a5251e5651c30d6e6317)
(br 70
(k 7 11 0x494cb08b49d2c4ad4b8a9154992b41ca5c5eb64952b2970725649a2f0da389395c4fdf693117479ea5424d2728f2b9280fa93a3cae12246a5c951928f2b8bac42acae22e41916a5a39572462064a98cfc7d9172745c319174749c4c86a264365698837a064a4c5232df2b848714588cc4c40c9c494ee26cc72328e4550252cacfaf7)
(k 7 12 0x2a44fa24b110229e9f4488b08149bed2b3d0933a8bf1e44fc4c5d4484d0e2751f6459750248c3ac94a5a4695c5d6224d172dc19c71559d42acb737a2e7da048bac52a4ac4ae2f5b1f652e2e9311e4192644d17473dd4b0d0ea27a95272f74099e44ca6a2e84cac658a3a967bc8d11479174447bc8d3645d2749c95622fc92a2f2b17efb41cad92625725a3c4cf720e3ee2e24c8b89d754a7d)))
(br 171
(k 7 13 0x24693c1c65c7c4f466a2449ab53f132462b6254a5235ef15958f78c84e94a6f8f89d67855c7d13a09f4093828799ecc64e24c7ba0b3113f49c3646254ab24c2355a49e7a9f898ab13a2e95a9f1473b93e3dd56951ee67a34448fa17f154d44fc14e228f0d455350ba60cf52a9395c244ad9e4fc525024acad26fb)
(br 69
(k 6 10 0xa1184de8d12a51d5d4692b529a4568ba19f2b47d13469c41c51a568ba2972b49d9a8111915b3d938cd2b63e254ad29657590e22b62615a712e8408e3276692a9310d2b626a9)
(k 7 13 0xa92542b4714e8cd4f491c352a8111334913668935ca348f8817b84ea067215a4a93a8123493a588115649c4ca593858a4c469dc2c526a929852a0452afcc32522651cf74fc9fa4e464f5259384e8ea9316249a5453cb799e7bd260a5687ba393f51d268d95c244a94b2574f19f3f09b1eedf274083895a454cd40c9c4353d4093d4acfd26fb))))
(br 162
(br 56
(k 7 12 0xf29322c3dd3e529f47b8f21e54b0d049a2c799788b8988322dee8d11652b34678f74f8ab1ed4a14f92a5622e0e5b5f69528e24e0f1316d839074ae4af7468fb4ac5291a9512352e8e529e44f94af7869113ec5592b49c5d9a49)
(br 166
(k 7 10 0x9351c4991b250932364a6f1122250244d1afb0f28988d7ba2c8ba324bcbf3de4a3dc9f899f421a9b1a72b58a9c42855135023dcbf1e453ac4ea16267a6c37844a05f69322cba0ab8b9f645c4d9a4bc8ba530722b2b44c5599e5c88124d1158c9489a7633e57193e831ae4b114e811255891345d9a6719a3dc89a22cd5c9828b19622e2624e4a4bd13539e51a37)
(br 36
(k 6 9 0xb129452926bf27a66aac51e1a8c8cb4960e0f639bde4622c69a96b13362e24c7b1ee49a8e73147609028b89a344fc3dc1e4a127250f6a73ee4624c5393e7b0b9a368e8b8994711a66ca62f63)
(k 7 10 0x44beca722c42912408ab24ca53cc344f6522ae4619e9b0f29392849aae267d19648e7a45c40a8f255884dc8dee1027b24c3ca2e268d12558854902589ef25558935f93b4c40f7234eec624e9645a0445d1d1b79))))
(k 7 11 0x39a7c3de6a4f62247e0aab14a4153e7b27a4ae1aa7049a266248e1a2531349c27c8d398f649cae7a0b7658cd4f556952284fc4c66cac668cd838b6a34cd95cd49189aa7c9aa4e570d38c2491a569a88d24e9fa569322289a567afb)))))
(br 105
(br 79
(br 126
(k 5 8 0x2764988165cac24c81296571509317ea197c6495c44998a140cc23b8cd17f374ae2317)
(br 63
(k 7 10 0x3dc2562a88a3212a38a4e1a7db04102854d88aa553d3dd05959f625440cf50565a9c426460b665cce3222309115445967d22265a9e5624c659f64a14ba4c35254ac4dd334d95153657118b81769a4f52588a1b3f13d496233745df6b1)
(br 153
(k 7 12 0x1250b13450a60a4b3d3351713a9ec644094a4a9622a46090ab19d8a695458d7597151522a4ee3dc4a902ab2c47baaea9428cd2c52630442ac458aa5970d0c19e8a913f9e8fa8558854c942ad0a459530d7b8c112b42ac59b11)
(br 54
(k 7 11 0xa94dc94fb32c8ca6e4ee4a16e56495963ed37105959c4549632524a8ca5ecb2bdbc92865c25119b8fb1970997848d119bc245892f54c94875b07149c5f9633784816d374da57458b8952fcb17da4c8289b0c6cb91895d162e3eccb2547d86365ac66e13d84a2acb21357978b14164ea712349c86cad4e618a48e32b8488893b4daa64af7)
(k 7 13 0x21ab121aa919a445199e8a786a14588a5334cb24d160e32522ccb20688925659f43b92665c355229ca914eb142d1440e7e9393b21a6693b2b119445459b854a3ca1928b16589d414e257b789fc9488cdc929a284cacabc8eb61a3052fc7dac4cd498466d69dc9c92c8c2161292cadee5b)))))
(br 85
(br 71
(k 7 11 0x414da66c9d3f14d4f4953dcda7ea844fe469584364677a29254550d999fa4cc3dcda7ea8516246cd11aa69fb154649793f91c350b491054fc37902f79586693c86cfe46204852a4465258a93386838cae126d97b2c5667e0a9accfd0e24b3f7b88b2059b11)
(k 7 11 0x84a1a24e8ba5695a4a1495b2c66c4484a324ae1a08bc352a85a492329b2b65d3c4351722a86c8d0a4359608baccac4291646c962244486a2224e0a24d11669c4cb2fcfc548da7ea2e4588924ad112b86d5ce20db0d232fd0959be1a1faa78cd5d0a17c6d22a8bbf5420de435027910d27a1486aa4438be10e4b2049e379b5972f))
(br 88
(br 95
(k 6 8 0x21a870fe952844552536919496062a47f88a6c3ed25147849f6103118b9fcba10d4a8dafb1f58293)
(k 7 11 0x24a10a3697e5e932060ae439b6224cd9632e5e9b12b0fa4350536b04a10ab9b656435f68504f99846c543cc368a24c3f1024f36b2e5ea703ecac95a0e889157dcfd262b2a293784cf43a8cb4092b0d19614b25197154a9f488a52918868ef498bb349991124e4a8b8cb438a1212cb24e6e6d4d92b25703284850a9ccd234ac960972b4382069e2b23ec5545a3cac88a1b3731b2d4e7f))
(br 82
(k 7 12 0x4948a8f74961b3b40d110d13389e21a8cced111fb0325f493794922a86a333b08166c44fec1081bdcde1332e97c445ee6f4590522281bdcfe40d1ec322229f154352a40d117b826e9f038290d1b4959f67922c8a9faa197a9c3de1a07f8bbf5421e452cff1710d3692b45cfed121a4e94745cfe49515434dafb498fd49517818496564966e335027f28a86aa622bf)
(k 6 9 0x42a1c8f1333f50e27441d15479b4fd5fa84103034e942a709da1c36a66f73789d96c83092c0cda49511a2a6d7ea9)))))
(br 102
(br 129
(k 7 11 0x95c45168b9a245d7ea5088ccd1702dc467b094dac48f89d26b1f09ecdc5b95c46660c19aae432cb995c451615f16d3788cf449d112dcd6124c62e9f093a6f0945d331a31f4d9096593513f3d44498c5c7e87ecc53d32c7d16b7)
(br 123
(k 7 10 0x42536b1068c14346730d8f86122e2247d7ea52121173b86858a162626668a6c56a2e3e0a0b04b14dccc8b88a7c26a91c2484c4c95c350a44d9641436a2c86a0b4126a141379461b338f91327b2327a45881a0c7c868429170d1033d8fcce22ab)
(br 69
(br 153
(k 6 9 0x26b092928fc5c2ae3e2ad2b4982ad5a4dd251f8bc345292b5594d09f9b8be27d973d56840a6c950fd40ab4a2a56a56093d27d7311)
(k 7 11 0x8ba229f294ab11f45cb94f89f5689325711256bdc7d4a2571124d1f559b432c935691747d6e7f0fa56827ccb1f5b89344441c7d4a24c40972389a295c7d56fd23e678931023791323e49cddfa22447e0a4f5297ea04b6ad0fd4988d88ae53e27c27c9389d251126a34541828d17ec7d6e425134442b4712fa4c7ec7d5727))
(k 7 11 0x4091f102934466e2059605b95b04831112232b60a6d4a4351102dcdc8388a6c8ba12424fb86a4c4ae2284843a6c9f24e1acb589171acfb09fa8a7e84b2d6e11718311529629b22e415a220d6222284cdc498b71356a7c7dade4e7f))))
(br 96
(br 123
(k 7 10 0x8f9a2a508fa0621b1f40e567b52a9c3e91f1fd4e22345526120fa84a66a911965a22b16791923f1506f86ccc88a06a709ac7e1ad152a6c68919344d627a2854195a9c898ad40c91a6b5795c248fa268c852c7c8586b44f6232294a91861b3315a86c2484a322161ad106d3488342a9d369f)
(br 129
(k 7 13 0x4ec1c4ec7c47d4a84afc5393e53c49c58d3e328fa9c5bb4427657093682e6328b1195bb4455d3f092d832c8b53b3c47d3645adc424d64ec35d65092d9169f99cf433c94a7a9f848a734453cd42d94e2dc9b29da33d8fc144f97e13e5ca2c5f8a79eca63e1e44ad2641afe32fd)
(br 69
(br 153
(k 6 9 0x56972659bd371fa950a4997156790745d3f4b292455962ba86cd63f2f0aca1c29c46ae5266585ca36226b4f83ee2b4944440c7d6f3d)
(k 7 12 0x7f13782c7c47d0d54b3c8a888a5e8fab67a47e0a1099ecad2922616c8382c7ed221b2f44d3da2849c4c8886b49cac5660b1f7ea7c0839edec4e92a52bf63eb72121730713f1313e67c267a2849ec7e0a1099b8694ecf49e90256c542dca58fc14fe2354d13e53cf68a47c50926a71524449353b3c498b98fadc89a0a3592650a7dfb27))
(br 63
(k 7 10 0xfd09529c4ae23374d87ea7d96871175b886a54cb4fd2c0d60d26b65a9d3e1ac27e9e49bed6f3d0fb1f49593e31a9e224de122929b24c9594f4512665917a4c261a26ccb2561f44fd65f74d8aac43ed6e3ec294d22b50a509ed3e1ec4dc953799f2b0954fa2afb498fd0ad4fcf452c1424d11a6ac53727)
(k 6 8 0x33d1f58a6c4984163e9b67a9c4988fcf5053f536b715a82893534ad1f68d249054cc26e939ec2459526fb3688120c37a4dfa9f)))))
(br 84
(br 123
(br 134
(k 7 11 0x26c8f5593e37847b2e1253865cc5866d12530c8b9da2214a9b22e3e29ccf30d967f27614a9b24a38aae3e08b37b0c4d8953791eab08f37b3d9614f618694f94a6f1864fa0c8f93e2a31f37838a9a4fa7aae2333)
(k 7 13 0x1562664ccdaab8f997070ab91c248fc444194e30d97191115599613f4dc4447b2c9e20f3b47c9fc444191ecb1364790703b487d041d364e9fa969f08b4fe2226ca781b0c32e0e1f62284b3ca59034e91faea94fe0ce9b222ab32c15a8b26cab888cf2ad964f1972b14d81a22a799c946194e4ac10b3555c7d0913ea730c9fa3e187699d8ab65c94da44445a261f4a592cec4d9171f32cff15))
(br 129
(k 6 10 0x11961afc33d2a16c4991e2089f23caa20cfb4d5885293e8309d1b47d1feda9b1872b5fc946788fb3d2a26c9f33c95b0d7efd)
(br 69
(k 7 11 0x44421e3f0d23e92c4c89827d972f44cfa106492265b86d148692b47e2a43515a58408ba52a229f08165a22c3899fc8692b8aa228f895b0c9d9971547e26fd12589925227153f824cbb4da28c333d2f19e9523f137ec9c8c91132c56c7e2a10f1f7e88acec67b2e960de419571f21a2e88a9750d67b2e5f33)
(k 7 12 0x33cc32ac9f47c4ae2a89855ac6234d0c333c9f47e2a44d1f92a74ad22667986465134451f55bf46789ba6cfb4389f30c6193ecba59250cb8aa234d05b4dd4748d968895130d4a84c356216267a4c2234d58a6c9d91388b0e4e7f))))
(br 129
(br 126
(k 5 7 0x25427afc9884dade7a27aa7137258297f1f1722e53e2dca53c9374ad7f19)
(k 7 11 0x4d53d5ca7cb730c47e621ef2314f1f4666a2b52346468c7e7a254792de8f96c4793e8f93cb789e95a3ebf13e61bde4a14ef72fc8fa63052333dab9b47b827d2c1f53e27d4ef792847ad66f27c0c324cb65d4fae44f86b26cde91a9c4d898a129b3cade7b331ee5f861ab4b716e8fa3291a9e7a27c4fa9cb71865bd2c2952353bdc4084d986a52dc9e95afe4a16e53d4f2314f1f14a5b92353c960a7f))
(br 123
(k 7 13 0x29cf69f13e9aa328ab0c4f8813389e226811b92b48d132daac16c8b4f822c1f5164f96cbf83c9492c4c0b6b992c55873b021c819f96c36a668b61844cda9991546513ab9bc89a56bf55a843d9165f8689753605b689ec16eb28b4f93d4950d0fa1c53d4950d999b40e335a7838cd50d9995b1339ad3e4a1f498a048910d998fa71a096d571f)
(br 69
(k 7 11 0x11321a898ad2e60b1f22a8492a24d1f8991f11f92ae60b27226498cf508951573d1571315b058f81758667a848c8ad8aa0b3b22a89a0b1f939b4204935696e13e5bc7ca1939fc2ad4213e49c4e762dc8992a82aae3e2848ccec8986796e4fd3c418b72d9572582c7e4efd0b91726b255264650d15a4f573159d82acb72e67a3f5372e6b2871564c5595ba563f33)
(k 6 10 0xb72ac1f6b94f99e9309553d2f5596e67889bf4d117268a4d3f57053c165620ab74d89ea4a8a9fa9509f2d9fb130b67ec15571f08130d5a27ca147d4e30cfb5b8fd4545b9874b09f538fb5bcf6667f)))))))))))
(br 88
(br 99
(br 166
(br 125
(k 7 12 0x455433f0f61ee2e22a86d6527af9fc5288555afc8ba2a1ecb249c45e4652cb45291a1fcbb15a487f0fe1a2461ed4a8d0f691ae8ab14e7320c52922539ed02af20e15a36cfd33889278c87d13f2bcb32946436ae64a154a52b444aba1f489a49742665cab2cb9f911295a66d27e20d8220c7d5792b4cc53c9da6818a94f0db1115a36a965a224a52221a45b52b4c3fabe1a9f)
(br 83
(k 7 11 0x49c350312609f52c66074b21a4151740d01202496071915e4666f0da59ec979112153eab22216491c062a4f4a4ab62613dafc8c9ecbe1a564accbc81c9d132b24368a40e9f238cb2c295a62b35706dacccc368f72711593c143f91e2947b57c36be12cd322acb2ac4f881a051e7ba78cb41469959658852f293abc365f2b)
(br 90
(k 6 10 0x2bd03222609ac4497e97a4a182bf2261a0b6811826b51e333b1028683f9ef2324a3de328123295c453e7b10d549194551128f0d1072e91141d9aa157b2c889962255e107112153eab)
(br 62
(k 7 10 0x1294044f6930507bb2d0240646224c149c4d1908f898af15ecba7aa248d332f883aa4b92574946677151018a8931268d969371d4cd81c5c41d968193b14a24c27d02f73dc0e324ec49b2d7207740c54918b21ee7f050f703a484f946819966d41c69a955325)
(k 7 10 0xcb2ac3690a2a5029f0813da3c444f627d969103696c793da948a8798394a244851e4f6142419fc41a7cbf36a4c24cd62225ca4e56404b90af929732b3d8af10a3699b1110ea115e93558af0f236a4c5190d405269596c81a2221a36d4525335266b0675095e49aac8b17)))))
(br 134
(br 136
(k 7 11 0x256932567b0fb45e5a3eccb998449a4a595b044967611351958a791667070af08f3f92653d7c3f94f4fa88c105ba28a796abe8e1153753e6723091106b92a64a19aab8b84893d1ed2a692a455a256a4e5495641a4b94fd441ad3e2b50f3351df73f)
(br 172
(k 6 9 0x96c5c498fb3dcac1f6859585d21e5f15049b2e5e7d85ca4e2f0707b978af4b62e27256cb5f6a50ba24d0a176ba23c5f1ed611264251e5d0fb29cf257a168e2147732d5b23)
(br 130
(k 5 6 0x4ac49a0e2e4439267952c942d43bc9453ab69323)
(br 160
(k 7 11 0xc135a142153e47b2c96896a5e426567b9f842a4a878a8af32c690af44c25834715b45d124962a0d7258390960a4c4289528c936085d212c1ae82a65a578f325174478f2514c4db5639f95e85212c1a393719666d2465c255b23)
(k 6 10 0xfb14a83c949292552cbc0f6af5295120f2549c5c7da120579ec933cc954a1223dc967e2947d8f71760d1c3ba7a14ec18c83d8af55c5d253ec7d9570927a8ca9e8e14e8bd248bc655b23)))))
(br 130
(br 146
(k 7 12 0xa17f86788aac931fe4992b889ec3c8da5243ecad46698f6a52560f32b2d8368fa7707736853cee6d29e5b3ecad4625a95524a397c3ca126d6584fcfb3d28e57d474fcb64fe6f2b2025265a424164b7493ed3cf64a5090a79684796cfb4956c8c09365a0495179392e48b07)
(k 7 11 0x20665913a4ab45264622260cf4ad8983cb0424cf23f8e63dc8e5614a94b0465c8e6ea72228a8494464609fd259b113065241cc112b9e99b11101668fb239cad4498bf0daad558c148d9624c7b27251d5ba4c8ca49431509ea5b794ab065709))
(br 138
(k 7 12 0x4f52f1832d13d6593d4952d7dc441f692cfeda45e5a49519aeca428d2d7d88d1f64a15b41494305ff298987da94a3a34ad2327dd741de024f4ad9289f7dcfe462b288c24174a55793efb24a8085d15a9f7dcfe4e5252715b291072d4042b653258ba565b0a64448a214114b59592d7dc44da32c8ccec464a9bea1432e53253e9251832913f959097dc451a146559f484a26fb0b246b2d5a87)
(br 146
(br 131
(k 6 7 0x204a90d60fc9f658953d869b2c6997e6b49d8c2049f658771ad460d695205561f43e9548114a6b0bf359b52645)
(br 82
(k 5 9 0xad9ac5c9ec56bed1311a5752d2b4f25487b4ecfb36c647d8fb8ba262971781ca45c95311)
(br 145
(k 7 11 0xcd10946a5a66d1c4fd119e840a345095e65d76325f077558534985c96d88d1d0a5188724d4729ea387f9fc45966d2924f52a1b4888479265b84d2488a1295a381de134f059468db191638c909a7ca6ba2963eec7192a29f893b1c45027b0b6438f244503949111f63dcf665a447d8ca12ad)
(k 6 8 0x14724c4995aff12b0919a5693d4093d4ac442fdf67f9263fe26196ff0532feca938492b3353d2b4424b643aac41a4e226d))))
(br 150
(br 136
(k 6 9 0x4fc53d9632e7f0704aa2665a248b2b09fc4d075582d8d64595c5c3043da9656a70f611a4513f37608a713f37958369535151e2e244266cb20d3e6d10e418f622a54b0aa67efb)
(k 7 11 0x14e7d8a73ed8283c642250a5682ba59a8a4d822b4a5196c15381ac7f60bfc9ca82accfdf713126257475264607b1426d49cfc28527071963da563ee8f239c87fcfd07256a49493dc8d5a1f4b18b6439b4439fe575010afa3d26467560c243fd823041ec5b60bfe56126ad96c6b2ae261266b0953e86b22a360e3049f883a7c8c3d95a5450a1ed82ff06b519594a4cd3da95f717))
(k 7 11 0x20f2920f1107b818ad2bc49df6c18995d0f665c0cc1267071492be4656582fb8c92f2b25654793a5232d5b3f1261ad2b07057996959481748224a56b20faa32568e49b06122067dca53304ccba9f2fe6f2b03dad49b92afb12a25512254f627cdb0995cfc3ee521968195c1ca7a72564a781a662d427eb2fb9fc8e233d)))))))
(br 134
(br 84
(br 166
(k 7 13 0x46c4ce22d312697a56af0a4cccd213649c0cd32be8a2063fafc932069b2bcd352883934a522a528db4948c9440d4632c858a88560832e6e446669f1972f3692310a479959ea7069d1488ccc32e7e7f4d83f99e8521c895194940ccb17f11488772243fa6c97a0d4ac306d88899c454632e0624467d5c51ceca3c0cac923118d8558968504b3f9070313647b2c46cd248c45eeb5)
(br 136
(k 7 12 0x16b3f41c53b3c305362d89b438b520e6798333518b530ca7818a75792529cc369d1414cc32d67e2d4878387d94f4960826df66196c4aad59e6909f30e7e11b918759fd251221e0e9112d8d8d392869ccd251472d7d87f23699a0d86a5)
(br 160
(k 7 13 0x19e8f96d47230828489529d0e07f27df684c8ccf2d92333eca0ee4494f233aa1434caf28e461d60e2d45b10aa367c9483844926d31973320e91a8ec6186899b9250a627caf7dc8c84a24b65d02d5385329cd222612c1)
(br 172
(k 6 11 0x4bd3b0d24084a902cf147233a849d8c5a9865bb0924409264ad2f4ee2a0ee7515e51c5c1ac8f51ad451a9c4f91b4fcfe57bee4621e0e23ca730c3594ea367a1497a6e34ca38b92f4ddf626d865d)
(k 7 12 0x213452674910a498c321333514bb3f1452ea94528c329e8ecf26612717a88d39db045791b2acee06ba7a8a4fc8733e9219e5ba8a14c18489f13ea313f849fc4ecb6af7d88ca14c153c8ca392614ea31fcb0a44518a34f8fe6d918a3106c30fe48848cfd232d9a6535287f09b2796d9f25)))))
(br 81
(br 79
(k 7 11 0xb511f0708388b3c348ee89909213134186947c8c8c88f3486792f5654191c6cad84a142de2a2e5190d709919a6237173ed0932a44558d629f238d94b898b7045a0c8c938485f2e448a125c8dca5a37137da2416e564b4d6106692e4898d93946492ae4c215e60d2c4dcff1b112d32925269a88ccdf6a5)
(k 7 13 0x29c2966e29e9a7f10a41912cf101a795e182578a5566374d9794745d334bc9310a3a959183412ec8e1208fa59ac929732b0f2ab0a52246da69598a8af2834f91c6c8a849aae0e60925304a4d6460d0647090f244a9e13cadd5e5e57bec8a0f220e2b594445c922318b94790909a418bf590bab93cc8c5ca94c24bc55a3c2da958677))
(br 105
(br 79
(k 7 12 0x2b26942460a2432c858a8850b6659fe46246998a78ca126d1cca299a34a127f60dac42915ac8c1236245f6898892b32cfb4983b95b4926653c64890ef099198c3346d0da911234466669a4a72123113ed133f0334fe488db118b8692446d5393909b9994f1930896a2a7f4cdf6a5)
(k 7 13 0xfe849869b24ca7172848c388823ead96cf688abd22424245599f984c34d8a6c5c8f8acbee7e45499dc5f89124cab1493088daa749404fe9b12222abe2e07b48abc80a6c9fada4553faca4df614a911fd8615a4da32915145689e9e4db591234ce931514da2b042b43fa6e9247caf8ca954e8115e4cc2da4c84ab27f5f8849fc91126c12285fdac57c8c2fcc60fe5d9fd641fd36a5308a548c60a6d4e95))
(br 87
(br 45
(k 7 11 0xcf2952314a1ed2214a914f94c0893063695a568e244244899fa7c4055924e7ea3a56470909f96891296469585292277222919269509391a067efb2b248e1252891d65099f89fa591b52c40a4c9b0a6935027b4883b94c27cf6205564d9868b17122478834f923212c12252ab5)
(br 166
(k 6 10 0x1234ac1e4f629ce6418eefb0931ec9b8b8772563bd5df6464650cb2b26d4e7f24a2571953d141fc931ec9b8b89b5388d9dc4d915418f6817da445387b4891e2728c8cfaca0d3eb5)
(k 7 11 0x14f2b1261de5b2324a2fe5633ca71274791d144091246c4a94f2b60a0e1ed4a295091266599479919fc4467ea39074fe4a5651151e5656646b51068488324df611252c6c4fbec848817da4c20d3e4ab2cfe2724b622a53ec9327ea5a2a83b2d2212a449cc4264667912835a914919f614c48d3655c5c91a9e8a18c9b24c7d9ed2248c1cd2b11089558653da056b63)))
(br 90
(k 7 12 0x3050953434913111364f89f12a19f571fd3f591494653f4d428b70d22ac9b27cb633e734122a67d663e2549f09f3d8da67d6444ab227cd27f0ba9a4cf2252a6788c6cac8465593d9571f2928ca14aca32cb408bf23f5912a8913e99c6622f719e2fc7f4d9494e45fc4467a47594a88ca125b19e609a4919829b2b240446eb33d9188d9ef59889ed3f03)
(br 102
(k 6 9 0x32c931823ca129b06796d371b1560c133e926142536f713623c930b69b92a13030cb21939225822ca88cce360b65cc96060ab8894b257b88511b429cc46d0b33133919fe129f)
(k 7 10 0xa28d25287f65a7c9183fd146988888cdd4a9b0a51ec9326cff1713e1364f9a44dc4dcce9225688cce72a53fbec9ca323c94d445ee29b331fc1b47f4dd24d208c9b506f719c349fd4aa728e1fe46498254b7335b85b28ef72464991b5b9fe8309)))))))
(br 129
(br 146
(br 166
(k 7 13 0x8b88f1fc418b69f33caf107b1ad50329196678b2528a5ae8910f6a72d5022fc52a7c33cfa53a8cb536c64b189fa795f0ff4f09b5acfcda0b59fc444fec61f69f233d87d146cd1062d97e916783fc8c4d96c831063dabc1f53ed312316c83a7a8d4b4920e20d4a6781023fafd3652caf959a70711ecf12647a94ba27c3f9462da945197e2db3cfa4aca733c26da632cb641a7c4dafcdaa9)
(br 103
(k 6 9 0x14b3dad4a3029ce647ad5963dd8c548cd2a4fe20ccb488835191420d3e1069f6695210a8f20c3e9066d2a5465b)
(br 82
(k 6 9 0x14e6d1199b92a7f15a48a7c26c48a7e5227c698792da6e92cd1262fc9141891a04f6af08316eba13e5ba485b20cb915d8c95a4dcdcdaa308f28c6d4465aa9)
(br 131
(k 5 8 0xa915e54893698a94886b12a409ed6a17e9b24c65a7cdb6315232d2224da61ad4645)
(br 145
(k 7 11 0x1e4910fe48835d4546450911f536578ff0fa5b518ad1f53f49212244b58281fd36b52449eabe52952a42d53e28c56a7cb62bca307f244b59f8911f6529f2c89f0fe4fb34244b5b1abd0213d4f94e1fd36b54a9ec146b71527b946a77f85aa6ca723684a8c9e0d6a309b9f951948a33ccdcfe34cb5196452a232e7e56d5194cdc9ba9e42529279ee252912a4b59f96d3e6d)
(k 6 9 0x931229f13ecd22240abc889094452a4ac57cf502b50450ad35997372525496a5b4f8bf34c2dd6a5496c7f96e88cdd361373720ca934d266d))))))
(br 130
(k 6 8 0x2045a8d353d1c2d5ff291294e56a292ff53d4f232722be9228c699b54e34d864f466d256b1125a1f6720f660a544aa6e6d9e867c4456a6f23a4c244a537539230f73f30460ca56b1f)
(br 150
(br 84
(k 6 11 0x51b045289128e3691d34aca0e8cc44a6865cde233323641cd61d5371704191165a7c9b182a33ac2495a3e4cca36094b48c35a8d9ea70bf14a7f4d82db3d46c3)
(br 54
(k 7 10 0x4651faca9c5f88b0922e8496c27cb71963599e6e26c84a7cb7330bf049306b29b8b9864647f14b1f539070eac184b4c4ad4e418419f480b0ca7a691f2321f63e4d23e83404b613f4d14e3ea12c12921847d8ca966ea3)
(k 7 11 0xc128c564b630d17a6d24535364454d5194d9989b20e2e590a5668cb3066611ba48ec61c048332d2230460934835191420323a6a2244441cd6a3306661eca33048ca0e2e52428cd62229165916123054e9f0446132b29cfe20d2222e53924856982dcbf9b99c8496d8295)))
(br 158
(br 132
(k 6 8 0x608db1912a3686d67a0e255835913f4dc4fe6e6d1829b8b5306be9595c444dcda16b3f28ec141d2b29)
(k 7 11 0x26caa1ed5e20c7b60c7c30506246679f5393052b1b0d333cc18fa9cc313312ab5918cb2d6950c19b9fea71a69bb0c2d67e13f3760cce571109f28d72534cf305064449bb066628d861eccf30423e3660cdc4f86da695e60a0ccb5a95953c2bcf646ca6a36a310ad336c8c2d46da6b3cb1a9e26e6dacb054f19))
(k 3 4 0x57ad480c5d11)))))
(br 139
(br 150
(br 84
(k 7 11 0x1f64d8b62568cc46663fcfb8d9fc7d9234453651d5624a89c44fb2dabc7f9372be222fcaf27c932aca73ed0a16cfb0da9b60b4ca6883528c144426efb60d9483d34a698244e22a5a8860bfc16d0ea510653a268fc8cea0fb2329a3ec1c889b4369113ea964aa3)
(br 74
(k 5 7 0x5b26e663ee367f12224c9b3f895a2711182fb2dabc12707339074286d1fc2d9d582d3)
(k 7 13 0x8346c2dab44ac9b99b344892324aff44414b3d98359498c17f8ad52becfe2329ba4aff4445294d4dd26fb36b4c514910ca3a96cb220c9122abc6094a0ad2dc8d4d2969211124e9a7d2c93744443a6f652942271124e9a7d369252b45697d150d655c1cc105b2acbe899066d0ee494fa1617d9951941a941acfb2f9060926b2ac3695a5b89a248aa3)))
(br 138
(k 7 12 0x1252668d9455247da5692aa54616c48cb7635789997d2569c4449946246fb57a3e929253687f34ca31297dabcbb5d15e102af94892ca6ba8d02dd254629d255249296da6ad1a65193308149d6a6992b51bee9211b518959b5a74905ad24fe525a68124aa98894917288a922929120e92a92b540892c45527d20e4a5f69285196afba49755f4d)
(k 7 12 0x3bd251f2bc698d32bd03011392c9721a6ad1a69ba4c4426d9aa69498d83b95b1b11bae91b91a0e4469aa9519112a4294fe136cd4892a548ff444db3f08dd951f7f8a988c8c54c1da60b3292e4a914b5d0ab26c5ba296a41d028d0fa2950740b34aea9207b5ad2502156499365d54d355f25)))
(br 149
(br 84
(br 150
(k 7 10 0x10941c539d46787f28e0f2520e84a26c11f6455071b4bcb3c3594e75428a30eb091269b8af4abec3fceaa760d6416cc65650e51d13133b0a33593a9330b7253ec22546c352c449294e1f4a7898c30da294fb2583834d4e11d8699d66234d)
(k 7 10 0x1822fcd38885d3ed112d869c450e7d2761ef3b32c26d9e52abd113ec94658d34fcaf8884fcfe7b9a6cb13e49d2c3eabe0e1fcb514634c7f4db0c7ba264ed11928b530d96539b4a48a334e765785d0ba25bdd961a699b2c239a6a715f25889f62b4d))
(br 74
(br 105
(k 5 7 0x94c94175f694c5430523456b21833d94c24498a75285b0fa849fd9619649c258305)
(k 7 12 0x26c1ce367bafc4f62227c308fa9b8d9ee5b2124550544488943090c182a227393850c25250a1acc5450c140ceab0895f8ff7b9ec463624b057bad4424fe6592d2d5561596092d91c2446c849f619c63112735acfe7a4247da265b11246424fe19c735ac16f214a4962a445827d13d8887d82ad49ea2afb1111762a4445d448969247560c24b6af))
(br 87
(k 6 9 0x3ed094b444612cd149519f444505a487d92ad444a5a668910ba88a4aa33e914448fb408893ee5a44444c259a5b0b97d8cd5a888b2c659a6911a655a8c1ee26205114649fa4f4992ad4fb4d)
(br 105
(k 6 9 0x21d4e948a729253bee9b150529f6920fe48cf502494a736840b0453a4a6d24aa530c44658368fb232964a2446d53c148287d2162a1223fb2d122243ad2582126a722282b2cdb09)
(br 81
(k 7 10 0x2933d11252cb4244892965a24d110ff444ea44cb61245105a48a4c46de173150771acada4c26b20ca912148ca92a5969843d8d6252591d92d46cf7223098994d445724b51f29a850b24554da4c45567d1114948da14fab5)
(k 7 10 0x368a4d341f693118ac6c3db34428bf40a4ec11f684a2653888ccd961f684ab4b60b32506188ccc92860a4ca4c464f096688d9ed6a7f14e84905156414b72512382a5b09668608da5b0cd5350a2daac429422d9ed6af7))))))
(br 150
(k 6 12 0x10744452926889b4808d32ad2783a2624652c55133fc52c1e4a2ac69956cb44c65956b0c96227d0c1444ea1b51192c247fa128387f8996122622c313e454acc45a65789313649b0449a14fefb)
(k 7 11 0x8f9f62bc7db2d1f1373b2e826d8216cbb3b0c17dca6da7d16d24e99d84fa49e264ee034d07f3592620eab32d1e0b652c445a8ff074d8bf26c247014dc7c7724c4db2c20d3e5592627d9640465c1c7b9a7114dd34da32c3fa3e6594557ca41fe768f9962955f5d1962bc67b2e02898cb8389b2ac4d91caf88d34fb25)))))))
(br 82
(br 97
(br 84
(br 136
(k 7 10 0x27e8b1074de6a0ab92cfc22cba26cdb35a68719684d9b61af713e0ce7d2253621ad313f96a1af7418f746ca682ecfcf792a6e9b3fafc52499c957e9b8bf4dcfe1c5254883ed3416e6e89cb50d4493712d4366e698b69f33d16a3)
(br 129
(k 6 8 0x21a26e4af70929c4b626a929fc4369a7ea4a674dafca589f0ca7f9b844b3c45a7cb629a7f0ee3dcd69125a86a257ea3)
(br 150
(k 6 9 0x12f07f45c4c69841d4c778dafc4d90610680a4b4d3bbdc1de365585b34cf74f9c41ad2222f373f86b458cf22e48912bf11644a7cb64542dc6d0d2924d11ba6c0436c941ef1b5f8b6449c4eea3)
(k 7 10 0x17f1b0ba8b29a9294d8a845c5c489163fc6dfa26aacc6d2f86a8c44d07a687bc1e6a4943f935459741fc8b2e9474d8a92f1171328dfa0de8b20c4fe265f91b495157b9fe1a46c8d8a33de0f250bf28e9a4d480d34bb153f452d1b5185f907257bc34ef3b))))
(br 81
(br 104
(k 7 11 0x41444836c9489892a276953637052330d34cec8c8719491313f1744871464893b91744cada27050f71eea3a469b1907b9b69a226bf38d6441d0144e9a11a9138ca4d32d07f95919434448d28da5831a3c46cca5f9b83e912cf2d89d1f4534d245e528f24445e5a86a257f03)
(br 129
(k 7 10 0x13b21b2b262808b98ca1a4682f9b4773cd2c478be0fe2f9e4da15b4ec7e469ad3f37091224929b5fe2448b2259e0f7358ee9104ec5e6a5c54996a1a894f96c45c9cca5253681e4da6b0f28d91b7b9dd2221a465ee6b1dd12bf)
(k 7 12 0x794ad72fd0f244cb4478ff1106b1dc0fefbb8a265a1f7711b6222a2fd1a71520aaccb45c9dc44972495153f69236c46560e28920e2034d8a8fb45d1945507969a45f8b6969dc388fb1c43dcfa4691996cdd121b573119aa7c4653e4481136f1fc44bdd3f3b348891fc8b888f714d999eebf1ee892668da222dae4ef0d)))
(br 105
(k 7 11 0x17e1ee3fafe230d096a22f786a2c21b052fcf7348bf09b22e1af7888f750a7c839f6829197b90d08f22d223ec7f5f9ee5252982cb4d250b442532b0da68c9448869224fe9fc360a040a44d68f1fd7e1130d0f25cc941174b9bc65ef03)
(k 6 10 0xfd20a7bcd41fd3e227392e47b99d01565170d0869ee892d889458892fc8cbdda32d02dc345cc941fc91a68819ac65ee495371730d8286b1029b23c45eb2949a2409fd7f03))))
(br 79
(br 69
(br 80
(k 6 9 0xad454369a22326d63cb4569fa368ad1b43695ac720c140da7b9695af70656095a8726a414d3368c1998934ccf76393324dfa5d07b4aca4a6a68a56c1349054d489ca512cd)
(br 52
(br 45
(k 7 15 0x7da3e3697c8f20647e6a86935434a98c91268a0c1fb3388a0696a0283a6e8b92d3f64e6b08ac1eba688fd8b88b9a32d948fd436220da41126a31125d09d3f45d5492b345826ba6c4c5750d5cbdc4197231d0d80a4a2269bb048fae6ba4b5a305068cdd01ac86b20c894067244d0726f2b20e95c950120e8fb46522034f4acd122692cd)
(k 7 14 0x2e48b93b0125a949a24b62f1305f0d1574be3713d467e863135434926b25a8193c3f370ba1ac5d8986b17d46fb0d6534a60a71328df617c4f9ba3421a7e93e6e928be4154ed30969fb2731e261b44f1760a23c5d7b913668c73f47e9747ea66b720e99a564ae1a31d338ab04d66f146669fa304609742485d218bea3226cda685d1a2cd232194862fa8e6e83))
(br 87
(k 5 8 0x94c4d4910d32a0c912322f8fa41a042eaa47d9174a6260caa31750689)
(k 7 14 0x17c2fa0c9aa22f7112cd173050cd04933652ad409221039b94f80a224d6b244d031922626f0525b1394925824354919a4a51f89c5d1211f51a0b3544426a614e91f21b1136d65720ea7da4e8f93f434fd17623130d6224830726b3aa8d525b06d1d4a71ad822561c9d4655481fb5d32a8d724d42e9468999a82dc43e8d6828c789c4489ca51293))))
(br 81
(br 104
(k 7 11 0x2a4449ac225ee7b2b22670714945cd713949c444844c34226b72d27494c6cf71f0653d8fa25a86a0a949242764a41cac8ad94c4e5a5661a4a60a5b38a4c83a362763241428c35121f5254b50d549dc8d93b82a4a41d25416ba2770522682d769a23e94c148dc959a4d48f9599dd74cd8692958525304236cd3d8c1495065b2523e9c4306b294860ca55982cdc52582232493e90166d365a69)
(br 125
(k 7 12 0x14f49c7f3041a45b9a90d609a73b0a4c550d60925525194549bc35a69312227512548c1129609248913732aa5264cc6b29e7f1c49d0fe248db4d03fc5d0d32a5644cdcd246463a4f492728c93356d533524e296938b98f2911731d8224c8720d53592dcb41292497ca5a4e5b49834d3529224feaf18e4ac56cdda62729bdbca7a6e7f8d94f0c1a7d9c5254d29f2d95d666711)
(br 139
(k 7 12 0x4351996927732b42bcee0ca309fc77609721dc96933a493388a3e612dcac16c6549a4e20e8085f96a1a93172306535d112ada594910360ca415b2db89032b65288a24889824eae6b67b0b956e2208a89106448faa996844cb45cc0d3a6b0a92527ea1a6921aa6a52ac96e5a57830a022fe4a6b818b90b65c9b44d499d2539b395bacc36231b)
(k 7 11 0x4e435c64a4a762766ab906b8182e489ad88c9735d9596c2fcee3fcb71b0d240486ae4ee2329d819ae6a15b2b159958771b08dafc86bdd12235826b88ccc4de6a1ac35cce928995d266aecd48c91981a0d7223295c6c419ad527d))))
(br 105
(br 125
(k 5 8 0xda932bc538fe872b22bc9f9fc2d8fe57c6c3fc56529503698c435119f96e660e29127526bf)
(br 45
(k 6 9 0xff3f48c8cd95c4412ac130830bde230d07f6697e0e2bf48871445532512a12b8f98421b3354c457e292691338d93624aa4c4657291fa86a259b1724a8c8999258fafccd276f78687f07148c7e0ad1)
(k 7 11 0x19a7f12221a88b34f7414fe63088ccd524e8bf464da3f888ccca71223f8ecc71b05792688c34a4a6f1947e2e2b6bf1223f8daa19292946505435a27b1294662e5383459b29464891ee693f89294c7b9bc4f1b5529b)))
(br 87
(k 6 11 0xba4a99a9296c1fc9124e9f96e264abec8b84ac5cb64652f255f68320a06f18511869fb130654091344b362e0928ca522d9068109240a864a2924088986c4df67b)
(br 99
(k 6 7 0x1fc304da1b4a92a9ac549822a64a2a4c16896c3ee225f8c12e5261826f117668fb36afcd21fc7db0468bdcb67b)
(k 7 12 0x2443f4d63da7410238a3244a0c5cc153a0e32524a83548c10f6911174965230692692259a5b09b99844d1b2db45221ec465a25b4e8d126d52f70a14b4f71a48920e86a4e7bb459a44c88bdc8a8a121b117b8d13ec508d12dc6ca590766cce52491173ec96b4626345ee45c3b8f644d06d1669a5821f68d85d49c4c4b5a24dbdd527f))))))
(br 151
(br 99
(br 69
(k 6 9 0x4ecc6a11125c860cb4435ee99cecd22447bcac82c554221a828f6b92321ae1a8aa56c1499bc8992992a1a2268aa1b5922a89ca48a44d250f244a4c92bdc868473ca9e9aaf)
(br 85
(k 7 11 0x1fb19434348929dc8d21cf224a875490d44d132d10d22e86ce453c14f245d520eea890d69925969b434913494e22a61a6768a4c0a630a1c928ad969bcf224c812348b905929e4cea11ee1bc8924e2e24e4aaf)
(k 7 11 0x23caf25a8c68917494d11398ba4a19da24b95a4c114d149463068d6e5a3467669519194349c8c12567986a9c2a8f29cc5d2525a21ad3488bf21ad33694b23286b4cced1499ac5c919688b992896b448f29cd209cbf632869e4146475f8de545734ae731717325122415192330d368ced149886a02112bfadc5c949023cc943ca9d5e7b)))
(br 104
(br 81
(br 52
(k 6 10 0x11b94c14416ba4ed5134cf7414db4d26a4ed4992b344ee9a66919566bb0d11f82a260da48947a79ef4d8c883a0289d345969ec1113a4aa68b9c65229a38c1d13436b32d)
(k 7 11 0xfa8b0492f8675f9ec54a1c174653d8fa388699ad1e1b50e59c8b24f17123190e23d9243ee2e82a1a892f84912b559c496a1aa9224ce9311b80a0e828306032d25a7bc963223f050e2145070d4483189e288cb2d0a220c71acc355277))
(k 7 9 0x2265a9d15647d36a91424e828632c125a20e1aa94dbdc248d246469bd90704949c4d0da288fc048fc346521aa7999228b1561526f19d364151641c4592236c65421f71925a2a64b074148c91254c352643423d5245ccc92882b065a868f72ac49afca7a69b48687dcb50d5fa44d2d3))
(br 84
(br 87
(k 5 8 0x49c948ba6d147d9163ec8b86a441124191e43558fb4985d56467d3516fd)
(br 73
(k 5 7 0xfd17432b3c459f6a31079990792a2e7d87d9be1ad3)
(k 7 11 0x69aac33a6c26b5d45d253ea8c5592d4348751a2c156fd3e8ab7b9331742ebf4175faab45880a328ba4a8f89e7d0ba8b519dc0a733559364ad351bc4b50d9991f92aadee20cab22e7da4a435252754d99a6da625afb25a4b4fd9492525b17a691f20e41e9e8b9f72d9a9f5464d48fc547bcb50d2444ee2a9aa9a20e4f11f17969375361aa313347d366792d2671f55bf51669)))
(br 134
(br 87
(k 7 8 0x2249147c3cc9420d1267bec3c912348831f6539e6b295053c6c8cbed06558669598fc5c66bec8c8f2a73da047e9350931bd2229cf359b18490d2c12244554624c7da9dfa792ba53879499257ba469a8b)
(k 7 10 0x156773340f2cd558c153bdc5c93323c60a6c36aac26d2aa73483787dd64ce7949b4c1a66623e49d662e2ae5f19df629b63237590b99285caae66610c1999598d8892b2790d2c1abbeceea3122609593057215651ab2792240f7308f35951ae4ee5244187760a8c14669d8e3eab0d33063ea7348329a4b19255269a34ccd3f232608f24485f1bc4499d72348b9acb4d268b))
(k 7 11 0x115116415a611705455255183e9c55f5d3346995e3eca78d8a334caf82bf4236fd24d1f20e245f72d5193925b59157290a396bec50ab2fd0fd8fa05a613329cd32d2663f54ea10912e4899c8fb1f6d3262ab348d337a4cac9252e4fd69c7d1605f49a3ea31072293546849a369a56a4422bf4519221a74f4e489565fa9523e4e5221172922453a3f397ea055f17)))))
(br 70
(br 99
(br 130
(k 6 9 0x538a7c55172b226d1113459074ae4a4ad4f390fa41c9fcac95d3d164ad4e4fcaebfc609a5a329052657134587740c932563f92b7b89dc1d26af928498f645cad4e7914e1bd16b9)
(br 136
(k 5 9 0x1333dc899eea70fba786f1c6568cd1c7b99a8126a869a4559138b857a8df6890da1ad16b9)
(br 148
(k 6 11 0xf32518245c543ed5e1f4fb7fa8c5394653ca329caf7d9fe3fc21d4257bee2e10e51bee2b4b1fe0d6ab15635c960ecd04950926478539a2937f88b3ed5f13)
(k 7 13 0x2965259b1708b4ad07224d19ca931320e44d732510e3fcd6116fb3fe8e518ff28eaf89895c0c369a32d7bc642247dd25464654989896c65ef1515e24c53c0c3cabe9627e9312b3c912af8988b14f03256af7bc348687b8f72064b07436720a33362eaf4486d21a8b5c8c118257a8c9287b53bde3335))))
(br 104
(k 6 10 0xa6982f726aa304db36064fd1f33d16415a608d9c606cf10538c7d472920a26a22e52b76684dca58222e89cb53523f0506da6c6440ccd4b63e4b5056791f29519a420689cb49cc3427c154689)
(br 129
(k 7 12 0x29c9328a4369a8b1164a5a622d5e950c21e48ba252a19e8317c4a49213c5f34b044ac6b3f8be7945a8c26a6f6088b5183c94641c94232911e69a8b57826e3e47e9e2570da6a23392e41ec8ba687b22d5f1953bdc47e6a88933145534c198a031794895937492564dca64acd14647c5cc349ca925cd3d16116791a66d2563594f45a454e146959366915e5193656ca41ec9326ef62b546792e64b05)
(br 134
(k 7 11 0x44d051fc6095653bdc29dee8292ad3112a31ee1f68b94e88c4c2567b53bdc53c1502124791f6894aabc5794e4094b15e48bde3216e9120a89913a4b04d2404770ee53a4c8987f3dcee53abc24eba244a396c14f24cc7923e889b5728b)
(br 139
(k 7 12 0x490ee4994929d5e792e48ca72404cd44e926923241ccd349733508f95ea33351360857a8ccd4892d24d1f146a2abcf329226292cd34973111452034d5789cabe261a71f1a711116699392268aaf66a0444a7222d7230453b4c34cf244abc5789b41d8244a8e5233444855a268aaf11b2272d44a8e2295)
(k 6 10 0x1071125cc544960e8988b27ea7b4ca32be2b290a7698459fc28f4924c799296d5e15d1855f250f28b51c145189c924894b55e1a59b11))))))
(br 61
(br 104
(br 148
(k 6 10 0x29e268299a5fc6c8299b0320a54d561f67f2a645d9a911b57ed310ea590722e83cb57e40d0766a0ac708bb4cfe2365b34c44aae3e1f46d22e4ee36cd22e44d1f45eeea9cb57ea3)
(k 7 11 0x21b4d08dafccd44e5a4b4cd9a8ff1474744c54cbba8e5b1f1472382866cd4534da66c345f9466691b44cf7a68913888b20a899fc8ba268fa8cc760cb6b269139838a389866afe1a4b4cd25aa382a2463a261f61833747e1ad30699686d49b1d7e0d27f1221f46d49afc4066b1f518244d23049181d342763e96cd5ef19))
(br 99
(br 125
(k 6 10 0x22abf14629b19435155fcec244797f87f29e961feb26687921c34a442292a895fcb41a65a439466689127e2565a895fc443c8bf4894956d12af)
(br 139
(k 7 9 0x5cd2cad86949afc9cb343085fa4d465cd6456d4b25852d7e9351ca495c443f55e26f4b818a3254bf1229c8d2cd88d4c2259a5cd43ac8af22556135aca53450615fcfc948691e6b32dad9030f2449729324a83a022261aaf09bc65fa4665a4d52d869a69765)
(k 7 10 0x7bc545cc345cc1c13ba49732b8a8bf21cf78c91141c2e62a4b61a1bd4720a6692a7f88cad174f25626e692e60a25669465ee127192470d3ca9c8c8de0da88c64368a7295f894c145595ecd1118cbdc57afd02103a59ef19103a589383ca4819261c55f053c849a074b08b24cb63cc157325)))
(br 129
(k 7 12 0x79102d30cd8bb042e4ce106b91e64a13c418b633a96ff12a5f1fe2e1fc5f1e42f96d16a30f74891249492d2c3dd227e9bd1629e1e64b051018b88348e4acd1191e64af740abc0fe8122cb98283c9b5ee0f295117050daf76083c9fb0514540bdd5ea7)
(br 134
(k 7 11 0xab182bf29c4e9223c888b054ef708fafe2e2e5173ed2ad31594445f9de2e28ebf17e777da8c125418f7379a52219b17448692fc79083226261fc915f91166c5c7b8f2a713f8997e66bed02af03c8d2c13f8273595cd7482b063e46c96a233f3dc255056994f7b844a767f1f5594e15a828ab1bc5b7b99a812ee37a448929229b13ac912539e55e8b)
(k 7 11 0x2fc2b32d3f4f2a7116cd05b5c8969fa5b5747f4588dafdf6a314e5790e29a56a5a7eabe261497ea843f4d2524f244d12af6691f2929a8b1a965bb8abd460932d3f445b345c91f0bf3ccb6b23fd1f2fe5288a8c5c869454fdac90717efb1f6fd94b4d2a29288b346691f5587f5fb4c272fd898891f57e49444d144a512fd66abd0317)))))
(br 52
(br 169
(br 69
(br 166
(k 6 11 0x99adcab17c7b8a33345199a4b8b8790c182a2666a86be334869e466a0d6e7f1174ac8999b293f94e2adeeaf18e44c8ba0ecd414fe31cd622ecd998af7b9bc3ee3608381a8c51bde323de1acf)
(k 7 13 0x41d472523240e4b5d24acd16e44d115187bc4d8f2d23e33d1947e5288bf46994b3ed6e09f3f113a3abc3694613cd37ec7d5621afb678b71317e98e5d304df630f7414cd174c128cfe29c2fa8e3e378a5a66819fd3f19b1f5b87ec65054359f37146435355b8a3698de1057ec7d569d))
(br 81
(k 7 12 0x1dc7f0ee44925435063fc6c418fe6b106ab0bf24b0d45cee63899a2f630f3374a9844d48ca3e446572d5491f1071b8198e2330320688cb480a3256e3e83cd6662669bc45294e499a3e1c6b660a5215337888a9a6cb62e1729517e5348fa07374daa64a7d05f1de3e4b482a6c33a24339ee832328ba3e1c54d8d9dd7e4b48920d9e1175f9a64150d4b4d39ba6cfed1)
(k 7 10 0x29c40c7bc35a6688819a2cd5b8671a27f0de1fe2e4650d68b4d7e24a53925434fd8bc6c868958bbed5e831524e89d2a5ee12a449bda60812562efd5788bbf438cb48963aac5f9822fc7ea663f51b4cd7ea91529d33846cbaa90a93466682b04fe25a869fa6714e68c141a27f60899aa48fa66d133afda69b)))
(br 178
(br 134
(br 69
(k 6 8 0x67c666e96bf43dd4e335833525a53d63999639f8accb4a7ccd3f18253c6e6f1108dcc48da97374cd464ed374cc5799f1b7b889346274d)
(k 7 12 0x23c9b20c3457e53860b44a7498928c168afd370309d2a5562a4c14dbdc3457e538bf498a9182d115260bdd367f08b94f1b12afb418953f556af0f706f41afd5211e41afccd6886d14e914ab4c4783c9ac305a33b49896a7e99a4c8955b1c5c8bf2acee2acbf998ab15635d2c12349564ef1b292638ab3b9862e112bf2bc195573b9fdf64dd254c4cd12398a775d4b5a2a3))
(br 126
(k 7 13 0x1114948b29e4051947d2523236cdc9987f23e6f4951949253014959a49caf4fe262bc751472508f5191989a2d5317028d3628d1729a485fa969cc5e0229c358c21948fa9e5b08a8311e2f89f3745a8c26e66bf8c826d1b3689b54afe4b030a4a2c94c0449917378ba2603c8ff4b8ba4c4dd4689a2e32c7)
(br 150
(br 104
(k 5 8 0x116911ee7f116c708b48889d35255491760a8c44c45bde320f751c664a2fd826d23e83a52cd)
(k 7 12 0x8b3ec44d173f18241c34cfe57bed462bca5a8e264959a1a645a44aca72a34a9131a6bf0bf9287f7d916a354c5c2fd523dcbf3694b0d6bf3341ad7f2529c7b99a8b48892a334b3dc30536bf3366646c8cd2c24a774ea6e2d9844042fcdcca17c8f2d91f16f371231941a2d470314e44d162248b7d855a84839f689a2ccd8b851c5d131f645c66bac7))
(k 7 11 0x22636d349d05fb4cda2a53a22d9a047a2e9a6d3349d51c5c548a30d35f9474d368a322c5f9b45faa53a091a4afd9b030f7025d357ed31131ef03a6a8cda0fe4590351ca59ad120634cf7152bf22e8190383a8e4a2fcf78c8a90775f9250b68b51c0d3a40c8b9a245c1c458a4afe0668c946396153d0745c459b35))))
(br 130
(k 7 11 0x28c5251f51c0cc707d51a1a0ee5fa8c9b81c9426e1a26e0663a9c57a6e46c60931524ba525fb1f12b51c960614d8acac9fc4d8e24b3f18f3713b8d85cd6656f71378d95995a4a3065b472931f86a2c14e911367f6989ba9cab4588b6384ed1fae93766ca491a268f8714de521a71fa4cb546d1)
(br 166
(br 104
(k 6 10 0x206a31ee1ef3b2367bc0d466d33440e368387f8b840e9f1945d7e0fea38991744d1b6695912b4793641917197bcb42457e136f709b819199dafcdb0d)
(br 69
(k 6 9 0x13924a5d12529d5f0d20e33caf9593353d25818419fc98cce2ea308f6392b9fc4c95a3689a2e92b342be5625715445136382d907258193b27695abe1af7)
(k 7 10 0x34c2ad9aaf1a62ac83578af2fcef0d0af4193626ca38b849936bf2bc8da4a4ad2536a8cfa3dd4f030a33f8a3478bf41840e4abf298830f747aac3de56a311b33d33519ee9b3eaa44782333b4ad1e7d14944bed46558a70f2518a8c357e66c5d26c7)))
(br 136
(k 7 11 0x4cc292a395c5451916cd1466688b1ee6d818a73ec4fe267b99a8b6388ba8c49916c74a9173ec418bf3dd3651d0345d467d1ee8b54cb445cfb4984e54995ccd1729ea4bed462922a66ea34d895a3e5b1a64ac95d24b6237174ad499ba8c4ae92cd27f1345bf429d1e15efb41857c94a73ed263dd364dc66a0c899395259a7b96d170d)
(br 148
(k 7 11 0x7dcac7db1d170e2116a3608a945c8b11e49916c72ed741fc8b2bc52e2e688bf1f606a3ae91717e51c0d3a45d0311640d46d166c944cc8d9f646d16a38b83e916a38185b0faab22c51916fb638899c4c168cb4458bf28c6995e8da56564acfb0a3959f7156384dc94a727e9b93734e3e8b8189318e579a69515645b344d9a6bf10324e9652e9e53c89a4a8e2efd)
(k 7 11 0x2671748c8bcc41171f8bce41f7236389d9587d17451a74fd8bc543dc8b3ed5263845c6e0640d0744da21f6a91f6c70fa53c0c08f6696ce2d191846cfe63dfc839fa773eca5a6e1a2459fd1fa7949344a7d843f906c1152689c6461164ac7e72a38bcb47d9a223f394b47ecdd161c4fb346461fc8b1263f93f4e63ed31264b516c72c27e8779cabe2f0d)))))))
(br 69
(k 7 13 0x1333f4a728c2267bc647f31d020ca41c652244436c35722ba4ac6596a8d524d1724487ea1b593c9223f5561571f519194458e770c153883a269d8cd88c948c8f78893f89cb58ea10cd8887d19a792a64a12251c0c669ef110df13968564f2a3272aca461a3351315244c44a3a3f591f695ca5faaf)
(br 85
(k 6 7 0x2748b8bf86a8cc70969e58ea11ee434fd6988720c68959869dd471f044c354644d8e2048ba25faaf)
(k 7 13 0x3ec6b12a438d6a707f4aabc232f7819a21e56e0ff1b222869a2f70929e4894e92225a929fa6754c0c434fd12254c96062a622d35f88ba4a1e489869177ec6c869298bbed5e8311f9da363f5119589ac7c29b354b55263c44464d7034366640c35b1c88aa64a4443f8c6af1dca4952436b240e5288c6c20cbf81889889ae2e21c7711246c6b5f90d2532541c0da2a3)))))))))
(br 130
(br 79
(br 92
(br 99
(k 6 10 0x1f43a8e2424e637a4c11b094996c1f48d8a88d609ac305092d52a40c2aa129311549abcfa7b12a469153eb2c495014566a41d1549860a36228b)
(br 129
(k 7 10 0x26b1b0adcd6364d493868a3244b526e306ae9fcf6232b09d02d9756a4ecf4f61451124e95a4d9f2527a988a71467d22c9f982b59a84f4f6b513f9aa623f4c19ea2eb31f09d2d9224247d5183dcac1749d15e7d3dcf56b23)
(br 134
(k 6 9 0x49d2c44e96af07b5a92b24488ad5173f12b3791f88bdc2bc9294e5ac7e6a2be461dd6e11a912d6231b)
(br 154
(k 7 11 0x8fa741f4b58fc6c24d1a8f9221c4752848aa3e695aa2c8495d11684b045d33492a74b60fa8b1ed2223695b3c3188b2ac839fc7d6aaf1865a95b47c83d7483ad4424a3153e91b47d9a24c95abc459065a8b52dc7d3aa3)
(k 7 9 0x16b1f23e334c188c6cac8cd3f6222442dcfccd3f5268b3dc1f44556b59378a4c551f33e22234952447d2d6461bc389124a96d26af2368f91f7f81f6b68fd5c55d393ebde4619489236579f45aa56222af0922c49d578496d26a3)))))
(br 68
(br 104
(k 5 8 0x8b11b9da5a3363e9196e52c248b7570d695c9d26a3)
(k 7 10 0x889a40cf5fc454634c4d6ae7eabd967d12b1fc916989dcad5e2229aabc56e264de6aa33e8699567d2dc60cd4489fa5253744d469345d0465a06435a64ac3496f0d21a34c8b95c44436231351b0c2e8cb608cb25228c8e06898ab2b448cff96929819270922dd5d26a32924b4934a92965923292aba4e26af08ad3c9bd6c3ad5d4632d130ab16e5a9557c465709))
(br 132
(br 104
(k 6 9 0x18e458cd3d99e4c41cc7fabca41cc8b2ecf582a10cd988c728e46679134c53d60a4c3d8c728e466785ba35832d)
(br 96
(k 6 10 0x91c0c26d3d13a694997f3519713021c939e964ea0fecd08b9a97431d2626f3d459b5420de8b40c9332d3a13a9e9741be7a1bd5b969d52a4d53d5bc379ff2d2264a93538a4d1b2b)
(k 7 10 0x49ca4c8c26e47032062b74f26e462fc4d97f35678af07d29936b52fe7f2544c96926254a712324d9f25093679c6060de2d99e71578229f46d236232b0f667893256f722cda3f82e9ec2eb3d5e27ebf44c2e8cd174f622c7f2fcda1165d67cad6a08b21e565d12349d566597c26f2b459134ad56247372acad659b58ea1)))
(br 52
(br 172
(br 104
(k 5 9 0xa10a78691b669fa913047ba3613d8dcfd23142c18991b48e1a27a5d3f523116cf3063eb5)
(k 7 11 0x142ab142c115e28450aac50b05174f06f2ad3a2bd2260d042858e488459c4fd4e90331caecac6999645a0695a7582a72369d94e50b0c07b50cfcba38850cf49d6081ec9b9f983351fa60cf6064f6264fc9fc7c1c67f238689b2544593b29b493da044586d334f6a107d4349d3d87d2750d679c429cda2867a4eb0656b5))
(br 156
(k 6 10 0x494a794e44d0d5a8659b495b3d0792a040b59fc34f66083de4b3b49e0f35095a7a86ad4f60bfa7cad9e608c32d60f1113f5789d244c7538579f56b23)
(br 148
(k 7 13 0x34c8b31c3f53aa71163f64aaf15e454a763a8444483cd5864948b5794e91111284f61fe8899e91cf4a6116579eca10fa53887508cf3894e564d855cfe0e40d3f19f1b5fad4404c726aa3274a145895a754e2856ac115669923639461167d2da5d20e9193f92b356a18e66a8451a3582d1)
(k 6 8 0x28c2d9faaf14e4fc91b3d5e28da28d0cf4595e29cd163a846987b14c9b5783d99f2d4fd1b5fa448a99e46ca78638fc566a256fd44c40e4a8f84f6ee7b95cfe2214444cf67d2367bb4646b5))))
(br 44
(k 7 11 0xfd1fc45b348aa46c70cd8d9ee3f44592548d3d3dcfe06b518e2d59aa116e8887b4085b28cb728a445a8b522c45b35421135ba451a49433542b5236938c163c4c67bf5033908b6685b55cfd4e87f22d8e12333cb7035a866ad45396a41d16c750816d6a7b28c4589b91a0eb748850974489c446d222859b251465a845c1d3f66ab5a329)
(k 7 12 0x564c72563dad45ab3467a4489a3646e9e0faaf9288d96ca12b7030f68392b67abd6a810fe6998e41c7b33c7ec955e20e8aab51631c2a99a5b13d3d917032468392b67abd6a0952aad58222c3694f0bb2b45b1c2a845954ba2059ab550883abc45d3c3f55f2530c4fe0617e5b8d8a14587b26d5eb5488519dc56a4d2d0c72ea85a329))))))
(br 99
(k 7 11 0x3c916ad0718491325b233487ed6436c24869fa9fa0e4b539919a4f227e97ad45264a2475d9c9f48a8f6fd40a548887bc1d315787fc44af94849a632344c578db2ba481ff3f849b42be127f9ec3e94f230ff3ec1cf221219dfe930f6368bf2d68a344265e17e7fcc492a1268cfc8aa7f270d1348af46c8cbe48c849a33f2fc91a5614f294251aff2469ca5224a89a56451c6132f36897a568b13f94b460ea1)
(br 104
(br 85
(k 7 10 0x1b51a730da4fd1f7ea2c1ec898d817cd33f45ad4254f223e8b11f3cd5cb60f31f1318fa25fa48d2d27e3484fe46ff4688b97a4c4582d9a52a1c51a44c7cdad32465044a9132f499594a498a47095087d1e4898f884a844ae5e932571f46891a4e83a3c8d88995afc4b5122252ba3a464ad272f1492547195c7cd2a3)
(br 91
(k 7 10 0x235829b0893053619e8f8ce9b469871b0914d88323e5a91f60a6d1a61c0c93a062e8c133c89a09864fd0724e8da3ec10f284b3d1a8b11f818792442ea26820ba8961846c46cb71f67a2c0b7318fc0d1aa3)
(k 7 12 0x142a7050c6c8b0f645c0d4eb523e51e0612584a84ba2850e40d2b05d43509959ed2647c5fc6c4b57f2b23e29aa195d648f94b95a468711649d1f818c195a4cd22848b53484b0484c9494a133512581c8c3e892c0e122d4d25d24e8490960a4d1aa309b23c8b2455a12b4499eac9744494246cd546c3)))
(br 129
(br 97
(k 6 9 0x2b443512a305acfcf64c50d44886a56b567a2c4894e14f1b0ff948cf2fe13254353a037caccf45a856a0e21a61a894c486a4e52cbf95b3d466d)
(br 103
(k 7 11 0xcb12a519165d091225462454e750cb1228b578b52454e17f1b22d4611665abc658b545a9d03530955788322d4e23e92cf531222a3a9b2b5182d5962d49145abc45a9d0222ca7499a44ad6a25644ad54610637a444acde8b1068157836b041b542a3256b50694a8da40a754e7b08b4e85ca2d6e5a925424204f62dc7145a444a92b45ad55e11691116b553879212652245a8a39267fd2d2353cad468d)
(k 6 10 0x51a54b512a45ae40ef1b26ca29116a212a322c4c53f84a6d226d13a1b484a8cb54ab043696a891824c54e4e529304895a8489e4b909328cb23c9725f1364fcb228cf26d9289b48c3693645cc6128d)))
(br 134
(br 97
(k 5 10 0x5c912f7a799e2e67f1132c5589f9973519f5919e26e7f115a9a456897a445ca254677)
(br 103
(k 6 9 0x8b23627e8da2d729d29c958692e64a5382e67f2b46c8d9fd16af08d9e54e2247b85b8d9a516a31161a546658951074acd244a055eb5)
(k 7 10 0x9d23ea7a7ed312a49502af28ea78b92267e17244cfe3e8b1ee669162b279225a66d17222495d3c3cc7c58d272f45a8c1ed074a91247d1b0d244bdcaf40ad45a85ac4d2357891a26afa5879244b524a24c4b512af89860913411728d8fa2e7e15e8929c50512334b960a2e36b7)))
(k 7 12 0x448f65b09ca4a697b9166d0a78d93f45bf4234b67e84e9a4dad307d11341234b67eabc224d25c87b1d436a5a4e9a457a3446a5a4953a45848b9112479a41746983912af459070f6b93ea8c204b6348692369fa362209292bdd9641c3e91ab90e237a255eb517222d4e32c8b5a8a088b469fc45ad55e444a114e3ea4c53aba2465a3e9d48d13a5f88d93996cdc9d538895a9a546cf))))))
(br 136
(br 79
(br 64
(br 102
(br 148
(k 6 9 0x69a274927e3054995bf42676d958af22e0f3507b31d031563d92b45cfd1b5acf422e661f4bf3fd172a3378183d9cc2acda39b1c5a9fc958f6af10655a2e7f25)
(k 7 12 0x398b6ad24a8b9ec08b69ab4bf998d33f445cce2ec133c4ac91a0e2d67e459e8918b58da7e2ae66304cf4fc63c8ca73d156770b61ed6a55cac1ce7e67982bfa49a4306662bcfa4f50d3f45945889c1ccf11b9e91bad9ed6a257494dd1320f3311669c7e2f39))
(br 123
(k 7 10 0x4648cc944de3216b9bc642acd21229b3690717ecf1b4faa992d34579195a851564da233452451a20634ad444cf6af3ecf418645a2519a2845ad4a93eab499834922a99284ed823744c4596b3f8f85b06e47a6e370d)
(br 137
(k 7 9 0x2a43f67e7f304494fd24b3d15a5a9531f9fa2c6093f7e88fa2c549fe1b1b107938ad9f93f9e91f7e8ad15a7b256c115248df68ba261aaf08d2b6a20d32b7e9072a245895dbd83372575724a7dcfe7ac7)
(br 95
(k 6 9 0xb51f4ad18267c34678ad2d886b3c6b46d6a10d2dcccb560c0c9e98256b1c8c9f69e8fa8684cd1f2dd155ad3)
(k 7 10 0x41d2b2566d1f48d93f4cd2b4598ead01a6a267ad63669c348da668689b2b66e3051b2662ae7e8b8fa32fd28a8a892a8a8aabd1a868af26d2b225fa950731a6366093f3058e16aab0937d996451fa3ec92126fb2e96d5e07b34c0c818699fa2cac8b71ecd31b0b534b045a9162b4b59f86960b1cd6304609fc9b8cf305fa8d8693067e8b14ed316a7db1d0f3d)))))
(br 70
(br 96
(k 7 13 0x7bcd50d1467b9263205196ccb30ccc4aa9227f1386bec89c5d134527a2261a3dd13a49a463a564ac95d25467b95b89899a6e8989527f49959ac34c9acdedf1b9ec2445e521339e9a6921aca4cd48dcf612cd1268d8695a8f732cda16b1b1ac9339866ccc499ad16b9)
(br 68
(k 6 9 0x7b86b3dd5632d5ac72367b90d2b51b89abc7ba5a3de8a2ad1b8b86995f457d82dc6cd33dd861acfb0d68bc4cfa41c83913adcb47da571522656e3695cf612a3)
(k 7 12 0x7b8f75798e36c243695ecd11b1acb24f69232c28e36359643599a9ed24be46d198682fa92a33de2a424af3dc6b0d67bb0e0e44cf719ab736a44658af2d4b619a9ea1a51398af4f4f78a85a9265b1ccc38393d44cf72068d9ee45b341973f35b1cdab9)))
(br 46
(br 84
(k 7 12 0xc746c3f67e2ae6621a95b3e6e8b34c3e88b4247d0fa3b9b87d928d322c455a6848898dd9ce230444c6d72a30679ce3610a3ecfe4a112c1236cf9b907236cf2128938afc31e8a93a7e7e93f1f71b86c4c8f826e9a9ba77031161f5365595b3f9292520e2fd37679f66a30c45c9492a9238855b0c8b1bcd25ccce1af7)
(br 92
(k 6 9 0x8d9f49e9ee254e6c10b6254e67bad427e6db7926999eec712b4a8951fa898dabc2573d91a0e4345acf5071f65ab052a2bcf72927ea6a45e1b1b099c35f68bb0512a3)
(br 68
(k 7 14 0x2fc5fb049e9ee3dd335f8f72fd5ac708bb0445d3769bec568208ad1bcdd268b22ec3a287eafc3f50d60a371712b4dcd6999a61fb172fe36fb11b5fb0c20d138ba2cd24ac499355fcf61226f3523655d24a4c4cfaa3135436363f52a46e7a47dee236fd1398bc3626af)
(k 7 11 0x84cf5490524d33d5aa145a8b24cc28cd72b1461256a5fc6e12950c71b4959e9292a91316abf0832b28b5a841ad55e53cfb4cd8f3d16a5785fd2582fd3487ba2b4924a898c79ba669589bb04cf8dcf612183490daa4c945a8934592b213378dcd59aa1))))
(br 58
(br 102
(k 6 8 0x9517f490bfa4ca441a9212b9e96445c9ecacb3495680e71b5f9649aa7b094ab040f64252b2b9e93f18267cad079a8459ee8da461ab9)
(br 86
(k 6 10 0x12d7b90f090b210346c53cacb33d8488bd141653f95c2692c122644c849b67a0af3ea133da4889a145586a245f9133de123e89ba27174ad3f3f445c36b2a9)
(br 134
(k 7 10 0x12d1ad1b0b534e365fd248d9ee28e4683c6446cfb22d463f4953dc8dc4d5e8918e6992333e362668dc5c67bf54633d7e48c898990733c55236917baa44cc4acd73f459514cd8e44d5e22d464ecab7b8af246a32d636b9)
(br 126
(k 5 10 0x24446c34d7f3f4891328c63946bf4499e60d24679829527e0bfa49a5822fd9ea9)
(k 7 12 0x67c65092fcf707da45122bcc184a5441a6e2448bd654645cfb4957e495377b92b2b7174fe26a91ee2a420d52a32549f92b2128963c4c8494e42552f79685650963a84912b214e5a9f71b348aa46e12c12e64acd62d636b99e9b4092892449abdc9557835afc9ba9289a2483935a6ae5461733d26e5ccd56a1468933d527d)))))
(br 102
(k 6 10 0x20c31d073787b5a883a8c67a0e8b3eae4659168d8cf1ec6b46d7e0d6f746c8b5aa4481a568da2e96a4a0f717b28b9a36450ab4916a8b9b69a41c5adcc60c6e6aa1)
(br 126
(k 7 10 0x9544c5acf4bf23e292a34f6571514944cbf44b04518a39e91b5fb3c11313358b92d4a94395944d7e112a32fc50cf5822661530d8da1c9988b9ba8c8188517e36bf67d9426f1b4cd3d439192244fe5616b378dcf6261124598685099c6df6459866d1565c9527d519374ac69983331825a92254c6d7f4d)
(br 134
(k 7 11 0x63a264cdee5f9542f8cb839123dcbf2aa449b93346ece9eab249492a3699d3467983375f93b4dd1f494a6ccc679831b7b88927e7ba374d89a14304cf4d5520d651c8c5197e1c5257bc1d2221c9e91ea3146bf18699bdc4fecb13448f4639a62a63622c99b1e7a4a84e62e5a92d7ddccc346d461173f16a7dc6e2626ab530c2a67f2525a54ccc419565ac6dee6d)
(br 62
(k 6 10 0xaf172a322a96aa41f68fc54b3c1d4626e83a8d7e455077b855a6ea310751ae67b3505f22f135183dcdaa35c895a6aa35a899a8ccb20e95c545189b7b9b422d6a5fb3d534d)
(k 7 10 0x244a108951a0663d944dd5b48912212855f9ef350c133d4633d7e33d077ba26a90a94389520c44cdd464fc9fd96264fd357b8a910630d1bb3a8c4ae4e63a7e8dc4c618a95a8a992bde9a3dc8d9424aad45a9f622c9bc24b53ee3622586a310e4a94f27efbb9b1e7a6d)))))))))
(br 97
(br 84
(k 7 10 0x8a8ab26c8b83bdc10efb519ee3dd127f0897b8839a546ff069a6e9b09b92a1a96aadee20e8b156f71fd0f3f24a0864d90e5d95842a8c2069a9b24a8783838a265d44afc9f9378d9372564366e6951822e6a96a1a6f25a26c8b86cddee46c9f9ee9b21a95a8d7ecf)
(k 6 10 0x24af71ee4795650a048691b40e7a8989b2b48d11b0d7ba2c0be81569565385667eab29d0e1029b29d0d7b8a15fb4c3f8691fe9e17e8933e1a08f3fe6e5fa245fc1c16cbf34b3e06a3))
(br 103
(br 84
(k 7 10 0x11b05f947034fe5a7e8a7869d44ae5a2fdfa1ee28e3759868bf40d0440e4a13f5fc969a21cbf08ea0a8c5fcfc7b97e2fc5b51c0e5a3ecbf17f037e93f17ea6ccc7b9465fc9445ad48d92a2d48b5197e2d48b7bd061a69)
(k 7 10 0x8b5a91b5184557cf52d08b509465796acd0d229d72096cdc8334a8d1215e5aa24b909cdd53d5a9a52a29c668694aabd030d08da8c4aa9cea126cd0b54aabc4aa9c2d69a2d4b61c52a20c8da565b45a8cd207d48840a859aaf12b2d52aa72562d48e116b52d93b41a8cf703))
(br 91
(br 129
(k 6 9 0x9528c4ab2c51a2c3fd465f99a571964d89b5f99a8127a578869faaf3fd4628cc15f845a8d9a6916a6091b22d462042064a65a125cc1d9a8d)
(k 7 12 0x3f4cd112254cd60a2c112fd33682810891232250751a565a2268930481255fa1074aaac4aa8d9a69055abc60a2e26112955184dc8c26d5e519334fd1707136c166a349198248d5e25aa30a33360e8b11651b066615666834ad52aaf0ab5c8da4489526d828b9f88b2d49f95f231461413491a89a8df6122955a9168906697e9b408b946b06370d))
(br 84
(k 7 11 0x434ea24e95a667b9dc8b2ea245790d2674d2e90243c1c4364628da627e6992744d0995a2486c1ea6534254a386c8c3797f07a091347d1b49d2321a929133f11221b3f83d4c83913412e95c899ee27e95cb49984acfc8fa0c36463f62a1467bcd438cb499a7e28cf727e7ba1e830d27e998f728c8ba0d360e69)
(br 99
(k 7 12 0x41c6d54c849d422c95838da690cd28f093689ea270928ecd2fa342834527b092b8f628c8b246938d39f93fa988528c8ba095c8492a7b2e92d26695a5254d2b8987fd3d130bb099fcf493a7e3692afd24699a9e53e7e4fe270d34889c24418a3abe264f457d167e61147579eeb546a244484ce8236cf444e7efd20ecd34866a54f65b47fa7f3d28e7fa7f132267fbdc4ad3d9f92983b351a81)
(br 134
(k 6 9 0x1a641d5e8d0f78c9ec3f55e699072b33f5a9a41a4da3d816a879fa2d1a46caf0515acfc7ba662d67f074aae41ee45e26812555e15efb518f722e955a9133dc24cb589cfd1689)
(k 7 12 0x23416cf64488f8ac6c46a0e2367e8b07b8d90745b341d4695048d2d88d38a8c44871348b50e22d9448946abc2e48914f224d246c550751857a25074fe263f5332563a91ab90db3f13f4cd73076687e90766a2c8388d449071fa8938a8c3f51208951a362aaf4a889a2cd30b53e91a44dfaaf107349231a7074685aca483a7e699135255f4714510d5f5b3db350317))))))))
(br 70
(br 148
(br 129
(br 102
(k 6 8 0x22d091169f0814fad4658be13717449822d483a572567abc8496a4c5072e91741e9a45c1b537092668b608cf09136a6c26e47079289f8c18fa6da2b7)
(k 7 12 0x16ead18ea2abca70458e34531d5e1a3255aa5430d3a569095793148ccf5389127c8499e204c14fad498a4667a9cd60fe63abc84b046891260ad52b3d109678b530d1246444a32b545d096092b13118653bfe9a60c6696123adc1d1f4dc33e334b968830cfb3c8c569a33722f4b928b50daa71828b23ed110648d5d5396a20e121b4a19292747da2cf112425829f16e4fa0e679fe9bb0e7aa3))
(br 99
(k 7 10 0x1f66d22ccb2d45088b65ab49588c97c897d844a4e0eaf2568ca266581a5a2a30e289a2c1a516cb8387f99657d14346269e9a5f653c95d5c55e57352272d1273d84b044f9159f85757868a4c27cda4fcbea10be50913389391749a9c512af8483e9a2931352067a32d9a5f1969f02e8e28949abe0e142a31a634612730a72f9022d483b35a2670d6424d14992d539b449612228fa539e5feab)
(br 104
(br 81
(k 7 11 0x27d171274d08bcb51b4fc8c22e93a293d34b0447c69a7e466781b5268fd14cd60824d3e8fc8c96b3cb24b496b3cb6a6ac134c0423ed39295b55c93a84aba4f3b47e6a2ea8999a5916d609a5352b71796c1c27b271314dd2b9aa7b5724b2f26e92a7acf49844d4f2b53f2309b96c694fb04a7c1c60b3e5b09)
(k 6 9 0xcd2d4848b76096a0d2ab25a8fadd9a7308993d44d3eb7608b7669fc304cd80931306264fc67a852d8482d5572f44c5b93355b360e8b14e4249d23e496128087fa3e5b8392536b3556d3))
(br 139
(k 7 11 0x1829fa599a7f2664cc99c1c4ce0eb76696a22666add828b14e3fd2f33405366c7cf34555b4c2b5072f893284fe8f8969a70722444a0eb74a8b7113919195b8c17f96d1f09595a711f65f60a4d3ea31465a8f6106328e2a36092f44c8096acd4090714489304146468aa0e6085f44a8c44ad52a122244be19a5b448a596c898928b60d142b4be25582b51072f82fbec5b4485f20c52cb6919f67160a8d3eaf)
(k 7 12 0x28caf0a147d4614309699093ecb51465aa255eab05a982952924ad3e2a13d51a4c92849b052aaf848934cca312a66849a54b5ababe0e46c60a8dfe46cb5304609a6871a61fc256c1849f65b10960ad55e950839c55e15efb13157c251241cb51074f52b4991b4ad5f0960a8c5a857a8449d2b98b06121165f32d2583b366a9f)))))
(br 154
(br 92
(k 7 12 0x22c45a7c65982c70144b65a98e5d16ac14fc0c579163048b2bd3e63cbc33d1f4f9a61572f47c9f0fb8685ac3636cf15623ec122acb4fcfd161828b116cb63a1c1b58e20f4711283a4ccf1167dd8d5e2c62dabd821cc9f08957aad6a950398734c4be22cda9f236cf818af116ab19645a7e0e2bc4fd565799e8b16e57c0cc716f24cb6398c145a7e12cd)
(br 132
(br 104
(k 7 12 0x3349d2d4a30a35ba145b87322eaba5ea35588511b51adc34aae625f077285567b0b528ce28908b296a35b85aa668b34cc70d250926a355c1c2028524d46cf06b0e249cd69307114526cf51893a2c50c6c34a8d6ec1)
(br 96
(k 7 10 0x51c0c0be41c0d461c55e8b0ee26d2a2bc248e2cf202389361c55f3f45adc4da568d89322c7ba6c43a0c25669519ac4ace241937669ee37b588b2632b0931a5466b0a256e569ec6cc620298a6c98a2c4056a6b46e7e9f)
(k 7 10 0x26c42a7c67a9c2f838a7d9e13e45b3deeaf067a2c9f51adc2bdee22cc75199a2548b31c3fc9f23d565b9b480a6227e7a31c9f8c863aae0e5f34a845b8af2e855c1d4921b5b20c9fa567218eab2d449a8c4a98e4fabce289)))
(br 140
(k 7 11 0x46d0323681a74c7304338b5458b186768aad8e2d4b1b1d5f2f13e41ccf305161829f8d8ab63a1c4c45794f67a441cb05161ac3ed0689262c14f826aacc1638679827da0e39246839a5a2a305aa0416d028b5787b19681ad5861445f040a143e9a4be67ad492abc26c6b5a9a2c14f847a7c26b1d56f7)
(br 156
(k 7 11 0x12324b3f0f78f867a8cf792c0c669a218668a8c8b9a2cd3deda16a7d1467ba444a88f519ee6914223eab13a3fabd0268b364b071223dd023dc57b3c9192f9fc5c06b9fa7d224bcf7408ab28da3072c86d0a35587b97d5f071174fb04d30115b14e68bdd1747e8a1ec5796f074887ba9e9dc1c5198e28d6e5796a891465bd175a8a35bb04d30d)
(k 7 12 0xc74ccb530c2dcab9998615651c7da240d6a2d55f0d22e86846d3e911a657a0646061bdd3e918a95728cb52023de06913359e46d1722e8dc34579a25f1467b96e14c772f8d33dcda202d33dd1b68c8c31d0e4a89b5185392b5aa7c4fb0def1509b28e1a819a221a80a2d3319a51c5cb53453ec1348669829f057d6df71715e519870303898ea318df630def150690d3170d2fb30d465a8a33dc8f57c351349)))))
(br 134
(br 92
(k 6 10 0x27cb70730de5b4fbdc6789f378c15b9268b0932148b55b4c3c93e44c5b9e51628ef727c60a5438982256933ca2cb648c932dd2212b4712b235aabc5788b65845b0526c7)
(br 132
(k 7 10 0xc7244c12b499adc3b8c14588da7eae8514e22c3cb1d56305462b4de34cc70c14fa8e4622c41e9689a8d6f2d0e22027944ccfa3889d1c89a7ccf919172972327b1b13e45c4d6eaf0c757946488cf0ee45adcf228c34a2c22d4689add8293)
(br 68
(k 6 10 0x18eab1571f09d5b8d30f2c7559dc4f9a21c51331c91a8d562aca35a8b52267f1a2a35b9a4345469325e519ee18e7928c37bdcbe4185acfd2a24c49a0449b1c2d82549a7e26af)
(k 7 10 0x3d99f3907bd14be3d99ed106f204931ec5794723146b7a4a4428d6e28cd32be4616a531dcbe28d9e26caf28c9ea2651add8217c55d1cb72d628d135bb04979eecf9c9a483a4628cc798a8a126a31315168e91abd9e22c4d865d2cee4a8cf45abc45a8d6e79))))
(br 104
(k 6 10 0x24e0f3b19b1f9c866a36ffa4c9448d465b8cf0a32dc9f9199f1b80851957231822255693146b789871183131565bce60f2d)
(br 99
(k 7 9 0xaf4b4224ab96bfc2b4be17cc10b63f9568996c4c5587b956811e4b992c1c44cc19e8ad0d67d8b645b04898933fc5699a3fd3f2fc8cf2ab96c2456838a92c1848ad049c4cb6af44891abc60a4c45b2d720f7a49319f87316d4989a255715)
(k 7 10 0x3052b2d196578a39685cbdc893053f131722d4b94a89596c1c1834915e2bd82959e87b9c47bc4c518e260a565b0908fc8c8fc1c8f95eb90fe5196b49928fb1234adcd1f0772b69622547498a85199b4724c44d82b721228e467f9135b851d24a4a27096087f106a491f1265bd6e26a344a7c5b9a620eb72255e11384add823fca5c8cb73045596e8951a565b17))))))
(br 64
(br 154
(br 97
(br 78
(k 6 9 0x133338cf438d35f9197ba845a89fc35074388ca1a8ab4d7e43454c55ef3b1ee3de323de1acb12546d197b84499e5b1fc3fa6d7f03)
(k 7 10 0xab29c41cf722a8ca1a7ba142fcf7838f72fd9f034f9074548399e7bc645f9ee6d50ad44492f3dcbf8391526e4c57f1b6789dc54819970719681b3cfa13b8ab4c3ed035fc6c65a362162af73687713626d7e6d2242fe36cf27e3f99e34d7e7bcec26cda6785b12536a6d7f0304d9b4cf7bb2e1aa9))
(br 79
(br 102
(k 6 9 0x237250b58f91f4de2e2d5231645796a5fca64b0327260857aac8b2f99647c45a6613a6f16cbf81ca64b071a21a657c8ccf17e8bb06922bc57b051241cc11179f9a27733e730d)
(br 134
(k 7 11 0x65b043fc6c5489332cd61825b0d199a7e8532d0e8b13a5a8a70f6b54a899a74c12d57f0323e32c95538cb26653a1c7dafd52d311f4e8d3122aca628513a609a54e0da67c94a710a8b5491940c55a143d87bac83dd65499d9a56af71257b85aa567eaf)
(br 78
(k 7 10 0x29e7af7157070b65597f012243dcbf81857aacf7276bf8391f0f768c8c558b6688ab34c1e033905f8b7078092f3dc81afc998bf2dc1e4aa90fe69996244b52567f107938af7d96d2a24f0716b039e90334d7f290cb40cd61fccb196d34382dc0cd35f845c7caf345ef19)
(br 62
(k 6 8 0x9131c838da3b81b64af781996a91157b87dc550745871236465ee7b1ee8b81ad42d60e58c714a95d2d5252325d1c5eeaf)
(k 7 13 0x10a5fb1c7babc98a32c11034062e404f745aa4839498a869928fb206cf3de32b518e22cfb579822064662a46422cbe4a90715ac97e695acf46091b30483a028b1014967e4051660996c734e5e0d34d95640516851171f232cb438b53ec2d498c65830331cd35f91922b494ec928b58cc0c8ca4b3d098a86324ed1f54d75ee6d)))))
(br 85
(br 61
(k 5 7 0x86abc2152ac708b97886c6d2a435eeb512a15eb59790d7ba748b929838d32bd3f3dc5a9661acd)
(br 151
(k 7 11 0x11f033aa4d33699a1746d3358ea10b5a693aaf0c78c8b586b2c2a4da4ea1a196a92bc57996c73e84e9526d0cb36b1e624e59a45083aa4cd23e65a766641c5f2256a41c26a7f1563880d3441def250cd459a71708f7b88f69c348ca2e8ab1cda69)
(k 6 10 0x23f0111b47e7f0d15e34cbe6386998ecb0a99996b1f1295aabc8b071174549d579962747b912b58f8891254eaa48a4042d5130d27a86c5422d6a9e8852d61a55c2fcf78f99733272b54ec1cd341)))
(k 7 11 0x1529b23681a9c669f62d61aaf0358e645b2d4e117074355e4514e4355e4945fa745f9ef0d54d042554e43420e1acd579ec538a121acb5a865bdc5096a8b548a909d5ac355f2f19a1334dafc4db3606116c106f45a74399169b16a7dabe1a274cd19647c8fccd161374947e3616c17512cd57c3682b7))))
(br 126
(br 139
(k 6 10 0x1030c1a5a3e87112256175f6af8a89f60a5413e8b31cd3508c734d268f8fb112ab57cbc9b901a698226c60a7d6e47ca49ed56cd)
(k 7 14 0x3ec871494595f2f47c1c51641a3e80a4a7d852cb68b6788955892cec33d0e7dd25871b2364be2a618978af34d2b150d316e3e2d4a9335422555f1b4fcac4c4c11ac65a1d3e24b3b4acfb2564965eab8ab1c668b522ea62a4418f6af2963da9d9e2d45a94e16b3d8fa545aa4a16c1f55a8b2d63ecd4f813b317f8a92b67e679e58703))
(br 138
(k 7 10 0x17e6195707296284af5fbec4cd16698b533c9f578cf2bc7b30ca597e1752a9f7dcac3ee921dc4a97efb57c5c284af2d48b2e8fa56822cba56a84af7d87d0d32beba5d0af3e83ecd2a12b67dabcbb4d2b556c7)
(br 158
(k 7 11 0x4fcfd5e69c1c142b57fc6ca482d87f508ab6999a2856b1b7f84f9a45a99aa149e26d113e7d84595e60a7e2624ccb1272e857c4eae19a2ea549f24d96ab83b1c344a74d8b5658c141d1619645adc5aabc8fa9d9e11f5f8d6458cd254f6b511b35a9c5796a4e8b53599a46c9d5fc953e14e9d196ad15a27d6a6b16a0d64d8ff254eafd8703)
(br 146
(k 7 10 0x3463f0141c678d132e0f331fe6696a346763463f1b1079589fc1ca287b5abee2eaf0f641c7d3355e12b076582fcda5690766a84839f6af054ab4a9b360ecb4fb1c61867a752a26cb505b4ea7c5a87f4eb0c30d3acf5f8459964dd4c57b3c2b4bf1965fc1c7ba987f2bcee41cbf67a7d9b03)
(k 6 8 0xaf22e81adc47e2e898af83857c4d173daac2d60640c4596aaf32e0e1dcaf05b69c7c2ea9a22d5b038b883a568babc2dc9e269f))))))
(br 79
(br 126
(k 7 11 0x244892a495c6c19b4944c5c509125482fe92930a12a5265bc0424d7f258b85fa4cb78fcfc117038f86194f038d87fc6d533114244853cc55211653cc6064ac45c0e3e22cb516a53adcff8d92b28a2ac6454c042b68a2a8bf3488966d262ec1)
(br 102
(k 6 10 0x40e9a16d5a8b23683a068493545a8c2495aa68b6af16a45c45adcb5a6a442456e5a95ad10923455a22c2dabc45a8d12c1)
(br 86
(k 6 8 0xaf28c5198e6d08763869b1cda5aa843ed3744e1240d099eb04608a15ab4412653c5df632e0e8989fa07070a3499b64aa9)
(br 150
(k 7 12 0x28df6898a38fa7b2326b072a4699135798e4d5071f60fb498bc8d468915e1b546508a32fc4057e31e266d488619073ea8d534d23e898913d91b4251f44d1228e0e7108b999136388b3ed4631e122371722c8ca269ea9c63bec35c24dac1)
(k 7 12 0x48c5190e38a4b07053cc50128495608c716e34d7e9112651aa64a6d16a2d445e0292d14a2cc455548910af32e0ea92d4fa28c7d8a348952932261f6d35fa84619165a91746c48c957f0336d34084a929a96cbaaf0fa1e8daa344836b1cb55093f48d0749468d347d94e1a68dafe4a6d488849a25fa243ed0963a84b52067d8a1849b5833d)))))
(br 97
(k 6 8 0x12d0795696a2d57e0dabf2d47f97e8951c0c5095ad11fa28dfe818ff9f889cb51220665d3481ab4438819bd1651cb60ea9)
(br 91
(k 6 10 0x304519fa66a24669fa951125092222ca74a8bf08b969fa2d4daa31fa951165ab34d3030d2609031a59ad1)
(k 7 13 0xa32bcb50a39695a7ea24a10923684957892cf52d12341e5b175199a1131b45dfa9529e89a129192d175255360e568fd3ec6592b0725a56c24a68ba56a5b134482fcdb4d4b4ad3f4448ff36c4c49c1c4967a9692d21d5b0950b1c5095a112930da56a858e5a8b52b59ad1043942146ff498d38f9b64a0fa2d47d51bfd07a6884a243887751c8c9f98e658adc5d4631ca338c1e5a46d194c43e88b98a25faa9)))))))))))
(br 102
(br 103
(br 89
(br 90
(br 70
(k 5 7 0xaf123491c441e529507ea8e7a8915eb910a1c40df1b44d255e1fa8947444ca60701)
(k 7 11 0x9127c5c827e0a4063b2725335509744ad422553d1fe81c7450c168640c27e4b1117305939a41fb290ce3f95f354a8448afa9889a0cd494a7a9293d416032727a49d1b47d12fd5193d4152924e41d099a9014951b4ae0b531014960a2266a1fe527b508a8834c467a94a027f08d9667a80bf53e8121a8083fca4458fe6950912a5))
(br 132
(br 81
(k 5 7 0x1350d30d21a92a042161a49e02136939f64ab111140c4764b2ba88b120a8193895d4c96a366aa1)
(k 7 11 0x8d57cd426a55235422355e256af13538a4b274e935524f923427ca193c0d0a1368192b5250d8d89ec0d493e64e850714e8428f938c34a140857ae51b35ab96c5888b26c92a0b2711b35509b4988818690392892a749b58840e4a26e461028ea232595d4481a56a492541503271253da564ac7b40cd5427f))
(br 146
(br 92
(k 5 9 0x11112250c4ae43272dd3b0513a16dee4d5453f55e1079a89182dac48a8b3f3f5168d1214e922b1)
(k 7 11 0x28482a3488a0a8113f49d425460a46951529a41fd423eac4a0a0a4d43ec15224745951656d4b4acfe5964249d47055083fa84829f5633914a1fc3fcfd8da06a34a8bf20f030d29511b4d91b40dfa46cf740d1a7d4887d5889ac6d0314b7ba067f15e4adee16c9fa0e7f81da42fc46cac9ba887b0fa8d9aa8d4329))
(br 69
(k 7 10 0x1f22060a52a249aa3a8893711fbdd260aa12523f5f23f4ff8e8a51a43c8d33d88a54828712dc8fbf5f24d5051fb1d46ae44a8692254b0d0a586a022345b9a52a4d51d2430740447d21a489b41e03052569ec454216e691f282a364063a8d5cd74415122061a4c501488b722286be47ea352a13a711f2484d2b720a80a357341)
(k 7 10 0x11b2530711f5ee9246d1f5cc1482a6a0d27ccf52a2bc713f573112228292b256f77c9630d11a1fa671faaf079819fd2a41498c0c8189b8dc353a4151107181846c0d11415471f23647e0b011054d8892e66a7ec34fb41)))))
(br 134
(br 91
(k 7 9 0x4a926fb1267d9234fd36af08926e4604f4ca6e66a3089518529bcb52829941c0c448892652a2c46f0e24aa65371b16a418a0c7c41cee060d3113e56d13a25a99419364b5f741998328fda0d3ca3880a6cb9a796c8ea824468efb13216e3a2e48911226a66821948934cde368b)
(br 126
(k 7 9 0x1118da643ed1b4c912a51f2236954c94ac111b88ae42c9121133b04d45c7c5fc0d325281ed7e99146811325ca2c8f8b98da7e22b5052c865e0399a9638882dd8df28b2227c86f4ca6e3e12a5cc44a512a2987b3b9124da6636af)
(br 77
(k 7 12 0x1d44ea128112a46c9a991124ca94444f9409322654ac10ea4144e5253ecb2504fb44a13352568fbe5020e29292a6f4cabc194519f44b93622205090f74f94c494b2611f27d2d87f125308829e42e96cfa4cbdc973b884995051024cc955eb1)
(k 7 11 0x652944c90252afc9da461f27d95abc388a5448af4cad42464de567d26e89519032473b3ed06b112a4494a10995a668184ab048931a8d7e1f440932950b6890834e92a5293242449bec8b449c55e1c420d5e9793e591372c8af38a644590a0e2a38195e895a8458ee970b545abc2d45b25d1b22d3e24c7d2542d96a755798d7335))))
(br 124
(k 7 11 0x21242562264fb424459068388584cf55e15e9b206838654163e8b23afb5ba244c818cfd9ec45822428b47d2b0fd26e7a95c44a7c1cfb5789ea2c44c0c09193d3d3345c1c88bed6e9511d445ee135444f69f132848bf95a3e938184449384cacfb4b85b21249e0e7b12e24cb72b3ed5e4142dcd457a0e26b0781c844ad5e11a2dcae071d1339a82dcd6067e8914844fbf60b1f09ec84fd578754fc4516b9)
(br 129
(br 92
(k 7 9 0x3f409d9a9753e5b09a9753e6b2427e81f4bb35256939fb114f9ec4c91d123254853a2571d4445b9fa994a9271252da344164afd4fa4c5b8713f4b73493d13e7588849c9c4fcd44fbf44eade0a13f351fab520d324944ec142965b4985b3f56f1d2be8e9fa27c2d9fb3d1c89f3a9334ecd51a8b)
(br 128
(k 6 10 0x254bf212107226768345adc4a8953a895408514a33f6528b46abc17525112fd1128d9485ba263ab507eafe4a284bf2256aa50409ed3e05b8dad42d9f54620d6eb1)
(br 146
(k 7 10 0x144a10d28487b3f6527d0834c8fd49e3627b2784a8c28c9d3e92b4f451ca52a22c4ad02a3252889094a5027b5092b1f44d5113da8532af2121dd3220e994aadc7e96e1c4d216e6913a4fc25021fca35087d1c43dcfe9326aa796e7e92b2126b2caa0c6ce2a34cafc20d3e234a4c9d461ec4688193a8d42b1)
(br 152
(k 6 9 0x9f0ea828939a9055088b2652aa307b4c9358486f20d161ec51a428b5081e4897ea2ca08a395a652aaf0954c9424249a9fa9951afc264a51bc48a82834586f12646d469913244a2d2ab7)
(k 7 11 0x12a9f26a2652b1d09f1095a9ee6b0720a9489f9a88b8ec7c212af2fc5292940ad66a1465f96a58cae0a14a94a2c5f96b2b26a306524d623074ad2428d623044c916af2dc22d46b52f82656b291333547d0611a58a145797f351322c54623a7f3d906b55088b2641fa9951afc4c89a91aa311afd45abc22516b70518e67eca5114091d444d226a46cad074cad52b3d)))))
(br 79
(br 154
(k 7 9 0x952842652a415074251224a206125b25d42bf1074452a12b948728b22284a0e7b50ad44c8c12652a4150713141c25122568b10692a6c83881929ed42af0a12563aa4c0ea6395abe120c6af8391f82892d453d08b319d622b9)
(k 7 11 0x12924e94c9457962475425a9724a64b0915e22c58c24b5508b5252a1929275cc1499a4e20b490bf4d88b9f95e2c64f25509274a9255cc44163252655e2e4af08b5cc149287b2bc8b5cc440f6af5ac064e202b513244abc88ae5fb21))
(br 74
(k 7 12 0x5aa5c8b28c5f96a5cc7428c46abe6a2fcaf94c1c1333d5189b0c199a36a35f9721fc91a8d5e4f56b1111d25d1b528fd20e88a3646dfa99518445074c89d7d9fc9291b4ca8c348a5449113fd074ca2d6e44422d6e995c88123e16f1b7f92983a6449422e7e8dcf5324f4d3115a82d63b0116a92c1c5067a8389b92892a7b4147657110fd2dc9b8d93d888a583bed5f21)
(k 7 10 0x26452a4a49622828a57d88129602a11322960220b370992960e8320efb40512b70af808a323e992bc5194a57c05124f483a0b2727a83a0b4310252c0542b510a5a8a1888af22249527273f60a3a90707538c4483adc449119ebf532b9)))))))
(br 88
(br 134
(br 105
(br 79
(k 6 10 0x45d25196929254062e4bccb2469b849942952545e9219491a152584ab43ba128920a125414db1156482a267e515250a3a7c16460ba889d485415f27d)
(k 7 11 0x1727da147d3dc498b94bccc27f25425361f6853dc3e897429961f48949ccdf26d0b2139aabed09328829643ee727ca12654d814b338bd242467f49c255a2bc7c9d5053e90544a0499a2e2049b266b7a790720f5b578892669289b8bc1c25e225b926c18f8489f5170929f5364bc444887d995364bd644eadc7da4a82a4e7e77))
(br 91
(k 7 12 0x650fb3b8889ad3e8309f9189f839f2cb14a1953e264b54d9671b07da247d994fe2a34b08935ccc44834994772e489adc6d3e1833346e3ea31721574fa0d3223685496124fc8f26c895ac0c659362952141840becca304f9294b60ca9f23c9b2256aaf)
(br 77
(k 7 14 0x1945993e57bdc28c4cbdc7ba066725e3e2d50312f33478ada4a81579348f884994b51413cc7e060657c9827f99840abc4fd027f1ddeecb0408da44cfc9730523328579f60a3ed4a27d6b01089424f9113653296a3e48915e7ba660a16a8952db432d251337c91365328810cb569374cc8ca49492c9323dd337cc44ea24a8d83c9b4b3224f98f9f449a660a494a49f2615296b51)
(k 7 13 0xc7164929092658ead15e4fa24425073e9124cd2e564591032be4709266f92244948940beccaa31f23d9f65f5053e844d373eccaf92655a9318e2c91231c9f358c7182529129f2d9f68322e24e1210a92c255a5152524d053e897204a544acc2cd3a4c81f66711099569053ec8d3e2124ccfb7c99526cb))))
(br 146
(br 89
(br 63
(k 7 12 0x19650d4b2d94c1fe88d2481a97293083fe3e444ff7bd24829ff39206a5ca4a62060ca29a06967b24e10265a792783b2c36a6c0db518ea22948c251d114a48b2b84a841ee5b1032a9e6921ee2867f6d27e52697430f7247032dd112cd46522962db2c328b703093368650b64540a843c92e2dd2612ad0a4cec888ba526469bbf92b26e2e105a4c8c2d893c150965a4e967d)
(k 7 12 0x4b8cb7b97c4b89731c7c424da40a92444b29f0ab03ed269e1263bbfe565b7b824cff29ae52e14265cfc428455c8793ebfd8e2527d425468d0f788a0616c2dbdd3e48c5b1298194524692f70f23e99c19e22971293ea8e3e9b032c9b8f99c93a6e24dfe2b4b98f96e0610e4191f42ae546b7))
(br 99
(k 7 11 0x528daa195a4c52e46cb0ca25d5a7b0cb4f8659b52640c8507b1b6221b646cb568ff06d95a4c8389ba4cdacb50d4432c95abcbe40d05424f62ad0332caf838ff1952b0f758dfe212939f9b4a51027b855bfea307508918f6af25c4ba4d728d1268894984851cb349111a895eb91473dc269a07b49c241ec6d49c042ac83498932ad2e425213dd1e7e52880a04a54460f27)
(br 129
(br 82
(k 5 7 0x4f9a64d8919a69b56d240d34f8fe9b5089b2dc4fb4d5b29)
(br 54
(k 7 11 0x424fea324610f238f93f1e4830b09e62249cdc83a7e4fd26d325257cf21e4991767f233fa6c4993620ca35cadc24d5a509061f59622241c1c4999641cfe4e4249313f9bc443c85d9493217613234d8b95b93724c5689329a7f508cb424fb230ada28a12b499b4cfda69f)
(k 7 11 0x2b4b9151949641a6af889fe48420d369389bd6da711048965a6ff054652594d94929294965a7234f94d12357a342d45350832c255a7f0fe1e66e41848a7caf0ca7f91a6d027b1061fcaf698552b56e14d4dc8c194f6939214dc4420d96b74f841adc948531f4b5a69ed0307)))
(k 7 11 0x11b12746e92a3051a34fa2ac3f9ed424dabc8991d84a0e093508fb3f8891146caf212f74d83ea048494d82a4ca514a4bc464e253232944a6470924e524308fa6d9fc45a62dc91a369b49c8887d26e02d38b9010975ca4ca527e57c440e73f2be2252a6c2c95a5cadc8093f7f87d07d0f6ad9fa662252b4e429f))))
(br 128
(br 99
(k 6 9 0x45c2256a7b1233e96acb0978ebec415092d59625a8f7d8792bc5a9ec224f6fb246829f65a8752d612cb3f89316a224977d9ec2251e48d3e49b2cab27)
(k 7 9 0x34c2bcb2b524e26da624e215a6a147d0228cab0f260a6c40abc4493e23e814db4e8b1710a52869a6e8a524a0cf4a691783d14fa27a9f1b41b63a27e5a858482156132c7491902226c242cf56b0307f28e0a23a7f2dc4753f2784850e4e8507f16c9b81d162eb3))
(br 92
(k 7 10 0x99adc81b4c5b9a62dcd342c448191b10b275998e0b742c9df3090f95b9210b7aa9b4f93a82deaa6d0b734d328491f4ccd3aabe50b1d2062dcd39087b2bc8d34c486066396124e99c1df2990d355c5e23451f259853d0995c9d8e48c938f969cadee13e59d047ca663f05)
(br 86
(br 164
(k 6 8 0x28b1140d0720eaaa8a2474f23e7ba6c4fb4e0a7d1031564dc44f24445288b29699270ea52a6c2dadcd396c5c1fd661fdee49e7a44c7c9d6aa44e0b09)
(br 158
(k 6 9 0x1112664cc843facc4860e156993ee2626622c725232d33032061a6cb1273f87f95acc65a4ec7aac2444df632e1244c88946659fc9b9969b3a88996e93c2444ccb3f8cb5bbed0af9)
(k 7 13 0x40d131454cc44598fb63a071d1f72112103fc8d970331d33051f62660af923a82a5226e49c7469b2d2d849291ee1378ea5a659fe570959889a3f1d4b62e45d1309f89b2c41e5232e13276388d9a7170d38b9f68919663a664247c4b62f370f749c4c3ed26cb0f722f2d22f1f9b8f765a6c65addf355)))
(br 80
(k 7 10 0x2ae90a669f20ec72cca520628d66638c713e9b5a87bcae130529a4ce2e90851c5d095990944d076386d10a810b3659a6ff44e3a18e990c724eb395c260b550b314d65b1e1226481ccc8ea22fb07f5988181c250a49c9b09f9384f9b537031fe9389f88198c88a06af91a0e7f65b1d6b3d)
(k 6 11 0x40c83a26f90b734dfe639218181a7659196f0744df2991233fe428e8cb4849f95f137cbec27cb342842accc740cda408750af28cb39386334d260d331bed6e857cc24408cb25ca3abd8eb5)))))))
(br 123
(br 82
(br 104
(k 7 11 0x8fa5a2cc5f96735869a444c89afe5a0599c63e2fe730d9a8969318facc8fa36bf82a2426d8220c92a6a692268d9ed7e991253051a24b3f166ff3d9014953e27c9d8bf819a725838bf22c4ad7ed3256b324a8189f976029b8f892ad4bf24e46acc80a6e360f64b53f5105d599828d49e2729166988b38390317e1fc9159c163e2ccbf8984d4b6b30d39bafc9dc4c5f8126712dcd56616d374dc7e1af9)
(br 90
(k 5 10 0x31c31e4a1072fcfe4dc9652a140426d330d2021664dc74b4cd61a89)
(br 76
(k 6 10 0x31c89be49aa3a23a950713dabc26cd38eafe061fc55e068fa26bf7c881c7455c4d8f3115e0d326e3abf8188b2ac56905444e27b63c945787b5fa6a09a3fb05370d)
(k 7 12 0x5f9370331cf917e608f244869b05f30d1562b4d32222631d81a02869f29b609114357e6110d31e720d326d7f0331c95a6a40c69a7d7e14351207434d56611a952b459956a163986532503fa1b0125463881a567b3fa844a9f286a02895787b26c3da55011fe4a4c21a495a268888ea532b41e4a7b3fa8489599114344ac8e94b3daccc73f93669ca48e9a686a244d85b3f87f409222867f44be55a8b))))
(br 85
(br 105
(k 5 7 0xf284c341170508b8f88b9fc461a425071334289395c349ec45f2b9)
(br 77
(k 7 11 0x12926a8ec241864a4a84ca54a19aa7c444f22543d9644ea3b09408134cb9fd8c579c5330d101436821418fa0416d025089f48c1424c613ca531192881849295aacc4cc4ce7b11267094a9092124cc155a0994e53f48c7ca2922849332b4ce1af9)
(br 70
(k 7 12 0x47535095958954056a5ca7c22695bfd16255054d612184274a63089345da45cd1488a9e416560b69f83a464a23f01256b91856ab320a84a6253c84cf425471286132b9287d24aa18989528427caf30c960ec704c8c3312721848b889333d4a8754f447e7b111119ea4d72f9)
(k 6 8 0x9590983a8484cc41a50959826a658f250af4e8755a859a0e693e5224fc8f4cc349aa3a15ab52e53e1744892a6916a9f598524e2952b484a3aa291f82ae5f327))))
(br 79
(br 105
(k 5 10 0x135475111099490343525016ceac195c24998e8d14960a0f30d49622ad)
(br 77
(k 7 12 0x4444949930a230526e204b735222949f221505256120c30568ab44052216c3fa8422259a496394a4416cc27992848d027f1254064623482a066e5b849251f30d4044a489404b70568acc868959a840c9499a28b312556d34fe08192ab4203234ae12c12dabc82a52215a250892ab440d079aa229543532b5)
(br 70
(k 7 10 0x2244ad2a44a4c8b12a809a2b52461ae227f91640d2b20ad120af9080d150568b0526b92024f5070b72b928a596c254852dcae12404b95a8609ad1b14d8294d52d49929259a88fc148fcd5820d3494244e8c2f94296da2b3)
(br 63
(k 7 11 0x5b22c103254d5427b1163d86f0a116e0e7cc448492d89911929ec848657ca4ea2ad088a524cc1d160b294a049913295202a13dad4174b6344c13488ea233716b233d89310a689295a8ad92a04405253460a12b0910a82b45f32720e869a216483a84d192cd6963e5050d12d456c95022b5f3511a2928814acd656b3)
(k 7 9 0x12a1ed42af11fad84a96e5634636b30fa4a8b35090568ad4304994a94246c5b256931328b5c888c9495c24d15988b1ecb34acd15a884acc3d9725983460ab92dda44457333132688569d5162056615a993dad4ab27)))))
(br 87
(k 7 12 0x425294745fa464be0f350f6494e21964acf43894b1bd96475414acc491a0e1c4f7253f84d91632cf73d2463dc956b031964588f1c43e92a3898e6a2245ad8c83912714dc343da6a2625ca349b21a71a285684b08b89de52b3d0ee45865c155a5050744c49d579ac252b31116af8de1ec9b5fc34fef90f941d1622486a26f911a9ac1d964c50d0fb253d913227312569ac34458bf26b233dc94e2c7)
(k 7 12 0x7f689ec9b18e235963e4d169ae43f83d882d45f27f4985f9fc3883d9f3438890550a2d8e2867f1f2930829fdf29765903345a62228ec0c37c3416d9ea54a8c14def94dab46593622426e6d0573f8de959e8af9b49ac1d2392a6c494954dafe061ec9ab2cac8599aa229b8684455a2b47192a1a7b0f644b2c868a13f90d4487f2227183a2d8eb5)))))
(br 128
(br 82
(br 68
(k 7 12 0x8b3ec206931708b5b8b72bc579bca1a2e2e032bf4f6af16e8b13f7eb1df72112344d1b9689b5f96ed110d2cd6a4842dd468dd25a30516e638b32fcc72be2e22eaf31df6458c71fa815ac746896606897606b30d12d4f645b1cafa1827c5d68accb5938b50692bd3e8ea2c3f91b518a69a516d15b9332d418f6da4865408874ac5dfb29)
(br 52
(k 7 12 0x31d0d18240c3f49590a1a8b5b8fd5fccc0bf9dacc90abe7240e532518222d6e1073da855e2ad075983fadc498d6fd5fc5c5b97e2fc486b2a4a72af8b8aba66b7869214352d15e96c758efb0419fc938fea36097e0de4fc9c1c58e9312d2d85d459fd6622c908a496e6623f3324e306af3b2532d519ac4fcc14b6767d89fca549459fd6ed1)
(k 7 11 0x103929fa8122ec118e4592514f45bf4c13fa849fa2e26cb3a193993820546459ac16d167f5b8a3116b72fc1fcda9b60b449485ba2c2ccee2fd2626cb32fd427f08b292409ecfe1fc32a4dfaaf8b84d91b5b8fb15f177ed661a45c8da1a45c5b97f338ed649389f0ba1953e9b08a26c6b4fafdfb2981845d7e7b0ff431672711d7d8498d6524f6bf8bbf58e79)))
(br 130
(br 91
(k 6 10 0x2245a9225c9129f24660816b139fa368b44c34929413fd2724224d223fcfd16b30934885f2cd1a1131b4d89309345c9c609131b08b44b4d3e16a8121449d1b47e828e93e8923546d1)
(k 7 10 0x50912af2d4c12369f9a28d2363048957a6c9296a19649ae58e2e45cad642564b5126b9146c168c9c2255e60b4c599a22cc5ab1cd19387d2d449a2c0bab98f926d14682d67e93acc46d6ad14d921116b91412448d8fb45a6ab))
(br 142
(br 91
(k 7 11 0x27c37a5420c6b3ecab4aa044e93e48d2ab9034a8d2a5ab444590a2e5174243f947254e8790fd3ca12811032d916519a52ab304e9170327cd13a83b97e4dc5c99c0d0d42845c0cd12125c8379167994a352ac105ac85164853e27da222d2a0af8b84dd06069520651b451a13e45a2e7dc848d8d67d9170d146d10fd3395e3454645a54d21fa950af51ad50289)
(k 7 10 0xfd142d31964a8815088b1271742512af0d19281ecff255085188142c9c40bf52ab312756509428d13a83fe2e849a28d4ab041fc9f96668c9cfd40942b5123304ea11265126957e8b51171716a494b52e88b49c0c45b451ab92425a9662d5a22ccd193834a54a12e5fa34445c9347d5e814d89322c2cdff1723e49b451a2848ba54263174852a68ae5a6ab))
(br 148
(br 91
(k 7 13 0x19468a8a929fa950af2b86b4fad45a89d2d49581881a24ab68860a2cd11fa95349891234d12a68b044492afd4f9d44d9121965f034d3a592064b073045aa26065985f24a81c1c2d5177ea243f9463f516b30de59516c14a869a9a60d14288be59c95a28d)
(k 6 9 0x23468942b527214695598811756a5144a9a27560c9c688951d57e45d2557b4c2556606f4ac5d8228459a056afd0d13a8b516a757e83f4a38ba55a6254b516ab33451aab))
(k 6 9 0x2fadc1ed02af23e2555eb916e1fa9557a2424b235c84da545c9965f11b26cfd4aa256f030791465aa256e12e9f1258faad72d128a928b92256a494fd0933ca6c894a9450f240d73252d5a2b3)))))
(br 78
(br 153
(br 91
(k 7 11 0x495090cb4a9730723e9ea4a173354b44fb2e0f212624763f171024a91d569722944a8cbabc76621964dc8c2e66a94c1ca592c0c22cfbb289ba167a5682b6ca22a3b3123e476120f237a6e073d4a90347c4ac748fcd572f90894290724681997092242e57e990a322c9f44a966a08b8fa242d8955fb042e44da557e264c149d5c6094a3c8c15cb4e3a3ec45eca9326e3888b1a5351152b2d47df30d)
(k 7 12 0x43441d03939a69f2068687f34e4a990d12543e64e435a6ad4f838a6c4c812e71c2c753507f25c834d87169c35f2d152b04559033448191d4d61a4948ba0f35689fc68b4d324948e93669c348e84c912869f71d3f93624aff41d0d69b454abf12514640d7e4bcd4e24690724a3fe3ad13e5a62073510747d039abe40ff49b45039290347c45997071094ba0f259aa353eb9))
(br 143
(br 124
(k 7 12 0x8294ab3136af1361bd16b708ba6d5645c8b5ba5421499116b7448ab10353d16b74acf44589b0fe48ade2e4c9178e89508b4ac0c3f88b5bc4e7a49c8b0ab5ba644d8e21fd325056f6182ab43891a22d6eb90993f96e2dc9b5785796e4d9167f9fc342ad13938b317e9b818bf1668d0b655cd44dd4b030b655c9d46d1)
(br 130
(k 7 10 0x69ab4b90bf449733515a27e8b989355c8b94fe4ab31290893fa655a0b744a2c518cb56a66622aa22e63355c891136a315a9916651ae64b031722b4b94c8bf1a6ad11622cb35b93eb992c8426cd32dcf211345add121a64fd16b75c85f8cb579fc4f91665add330d)
(br 134
(k 6 8 0xd32dc712245b87f28d3f391364fd033f8c12ada61170355c2e582d35bc74196ad0bf95996af3f8a32ac8b32d6e9912f9c8266d33f1a7398e8b716671346b2a5)
(k 7 11 0x1a2c12ce6a14b215bc6c90a2e27ca52ada2d312112b3d34434c5b9fe7f259485996e8b2631724298a64b913e9493227c995cc9427cab518b32ae4e2e4bf2ada6d19ac1c30469ab5259488d5c82dacc44a6d17252449728b0cb1a52a47573255b832e4aad1a29a8b732e4a9126a9882e5973583c845ca4a68a8d32475251259483f946bf8eb454b03))))
(br 146
(k 6 9 0xaf34c2de36415076982957ed32de06910b32dc83b2e7e29f2b45c509333f57857c5cd1698af14abf2a245e96b32de067f1a22ccd19d84d9a72b2cd1757852d37a89fc9b2de06a3)
(k 7 10 0x11720f0325441d332116683a844849b997033e4ea1824c943079a84264e7f34cab2dd2b3d0aac0e0a2bd057c94f13f0915b81c5e6a415420eb033e41fcd323ab781893addf305568f92071d1a61d56ec14acc4969fe46d2728c7f8487f1572725ad38387f25b278985987ca6cd35fa9606d1))))
(br 73
(br 143
(br 124
(br 104
(k 7 11 0x2fcab9692b60cd455a575115a3f5725585cbf4b70957eaad173f2a23f8a52dc558854bae61b331567e8ad0b655adc0b648cdeb2a3aa2b307d5594656516b982c9c16d4a5197211a3896c911fd660fea55f8488add050a4aa6d6f03)
(br 92
(k 6 9 0x266570324e26a9f9990518d32971320bf319d485a88751f49560a8c24e7ea42954ca2eaf14627f05488b741535909272dc5bd54558854bcd66621482a44545572b1554f995fa8b)
(k 7 11 0x40d6622d6e22d5e890af9e8a30af035f927444579665bc0e8222c96a227ea7ac199828edab7474fd8ba542dcc1518992564d9c47ea24aba2e9557895936a52de670d13f49caf828de0dec1998609fca32be2e0b7aacdc5b0beab3045ba249145865a5c8b0e24a93645abd32ad)))
(br 104
(br 130
(k 7 11 0x2e4b7256c10fd358fd235562dc5caad173f0ab9f9121c4790de4ba2456ca56625d354ad8211aab28c8e8d24693e8b5cc9c8ea82518692248d598a55f97223a46a6d6f03089ad91d27d4a1c4ad0d648ce2992256e14628cad3b934716089aa4281a7e9d9162fc9795a649f84d4baad72d3)
(k 6 8 0x34c25e7e69c743c9161171d60860956adc75a6ff1822e63a3048b25c5b97e60a8d322b26926c5f98335112d352c342fcc14c8b7948bf2dcb98e88d1665fc754b03))
(br 76
(k 7 10 0x9ec44224af2828894182ab41552eb945c844c57e56916182bf518929fa95578ab26d2b69c5c569821573f459350d2fd4b8b92fc4ad7ec1518712243053695a544bac68b57c34458af14138844c75414aafc3057e69ae65612aaf0af38c753703)
(br 92
(k 6 9 0x40c22e07351fe1fa8b182d38b92b1a68b81816c7545adcd386c742bd3e22c92a6a9f4b89a92a4d4ea9f60893c94af24e9fa2d671116655d254f8b34c486b04568ea44cfd1705)
(br 68
(k 7 11 0x294c1116b706d2049522e063061b1d1a60ea40a6ac10de45a544aa3aad81860a7cb30d3a4a42ad8289b34c9b9a6b786d043053e0c14dc0cfd34e52102ad2553115f0d8e84a94669adcaf468bf2bd4b17)
(br 52
(k 5 6 0x166a51666087152c342be46528af59a5434d4a2669f45d8222d2740d66a1)
(k 7 11 0x8ecf448d5e59827e7e8b246af13148e2ed356845a06b320a52ab52212b34e2e95256506068bab5821fab30b39f8b381c94818a5305a71750ca40da955b88b91645d5e95285820614ac74929424ac444349f4889f50c143e88892740e833d27a95a07294aa35660d33053e13f0359a8423b03ac8fd4962230652952067e865a886169c354a79)))))))
(br 146
(br 104
(k 5 7 0x2354ac723ad30fe5b9a631e7f0525e2de7e50c2434c475a6a55f87f5988d25491a656f03)
(k 7 11 0x18e415119fa06b315657a645b90359895937232cd5e31c3da94294b38bbf4d310359adcf22564dabc40cc72bcd39f9171a70398afd32950459177ecfc1fc9b4fc0c23aff95b1d662563d9fc81a6c81bf44453e1ee2e29606d35fa8440cfe7e9a6294da16e8b34d2254457a6c4595efd08b9fa06b74091723a3dc0d32ad))
(br 152
(k 7 10 0x295a28316e698997ea542847cab5321a663cfc4fc8da3052566388b265f26882655af908b4fb464f130b7344ad3a87ca7f274a82dcaf3aa244f97ea115e24e9f608bf4ca566a2bca313ec111ad11665f93ea120627da249ca37cab60b090c1266ca2555e17e57a9431cd352b44a28bf12734e8aaf4ca54ad7c8ad2fc2bd2a2bcb7449a2568b75fd6e0717)
(br 137
(k 6 10 0x1271f2b71492bd6e0c115645abdf33d93a541670522ea5638b393a84a896e45c5967af993ab49c8ba5998252cc73f822d3ec113eb32ae4e49d6ed1)
(k 7 11 0x10342481a22157434d4d38486094516660d75fb1726b11a4a545988ba7e6a2cc4cb052a4443f9a63f58f17528994260aa1103aa8fe207451fe84a0755a1903425a6444a2869c5d4b497e845d09409329511145d3e7ca96da293433f4a4b4e0aad1a631d1d7f860cd495848bf296062b44fedac118256b4e0ad1)))))
(br 82
(k 7 11 0x11b2fcaf2d45b95e1a2bf4fb4c16da21a32b8195e8dacc7c97e8b886afd324bd1d5a8bf2465f9ac19d6a5f96c13e5b1ad7ed30aaaa234e925b82c6da2a308d3e6068d94640ca368868a8d6e474429a69f146f92066991d3e546d15f8d15aa6c518909fc8bbf55e1bd663453b4d529252694744884d32be56e8b)
(br 91
(br 124
(k 6 10 0xa3067819462555e9b0909468525451c16821a5054889f2449532a2c22d5e095969319a89982d060623a96c0c9b90637a2e66cb)
(br 130
(k 6 11 0x15e69a7c908909474126ca0b2e062af1b26ca0a8e1a99206b507243521289214ca3a52440a93031829fc349fc868226e90d053e8b14134d164f86b46c69a2d4610a71149a093536d1)
(br 142
(k 5 7 0x117116ff0aba8cd64d832cfd170d12a418954d8ad0de992d59703)
(k 7 12 0x4aa665b030d62d4a38d8af28c734d8b54fd170d0fd5056a4d886d052a1a2954f8d31a2ff146458cb819a21ac8b869a4818874dcc186d0428c8b34dfa1470d1a6fd9b91b22ccb196d390a7d321962d4b33463646dfe45da6fd46cd459857916b5908c12b49526a5ae7a4deaa6589eaab414aa6446ccb4c9fa56ad6060d28b08d81a6e2e34c27da6ff08d4dc0da329))))
(br 76
(br 90
(k 6 9 0xfd1fe9a85cc15073fd17211371720a8ea6a4a51d08b5ccd6aa0a2a189b5fca51d9ec0c519164bd0512b41475370d)
(k 7 13 0x1033450d1a695206869131373768c1441481a0b374d8418e26b0d3688ea34d1b4a92c415023451740c633e43a90a4a95e6a9b51afc1f29720ad365ab44b8415969722d3e3e468c142fcc7350bf429314860afd0fd9a8348aed182b4d46b921a7c90d116f9a38cb12a9b21a7ca8c2553645bf6c641445cd4951faf9434e226c459964353669d0642af))
(k 7 12 0x304ff2a2938c108169ab6060cb56b4dfe12b177eca4136659bc8b8189b868a322c4aa6e2e22c4aa8da31d1963452a12aa35f84ac5d5e4cc8b1a62053645c5c4ab458228ccb22c8d5ccd406f4ac0d6645d5e1962ecd42bca332c8b9abf572117270ea28c8b25502fd56be460893b2cd356865947355c87fab4c12e51607d2e982b92b4242cb69bfe821a6bf26e28c8b89b042365d51ae5a305))))))))))
(br 90
(br 88
(br 134
(br 91
(k 7 13 0x5244fced1f12b1130c2567ecb09ba6689848cf27c9b2267618333888c126e3ea317e6793e4a8518a34f8a327eae33e3a650cfa6a244557e95428cf23c9f2b3171124da562227c958fc6c0cf8c8ca5b3ed0623d9629a6526d3e16c67a0ecb26d2aaf0af4188f17ea5a1227d8283182952d8a31cc4fd3d47d7e838d9074fc2267f010739fccc36c7d3609526e7e6d1070713f478834ab3d9703)
(br 140
(br 136
(k 7 12 0xc733c9b14747e7233d1f9d8c133c6323c54a966646c9b9ba0c295824cd1b67a9c4d92333d1ecb0f746e3e918a3a3f1b9d81c89e879991b2373906327e3651ccf81cec19cf743ccd062563ee36cf5393340c5298227d9f1b29a3d936f79b9f408ea317c1ee47528c6831f63ed9ea740819e675146c9bbdd524ac51cf641ced8e89)
(br 172
(k 6 11 0x28e46e2b3b40c0f71b2bd033de9a2162abf1325449597d0a29a529ec8aa46839db1c8f88357841cee0620d32cf25631e5e8a84bd4747b1e4640d9ecb)
(k 7 11 0x4f8a5638a55fd5c33c54d1d462fccf18c9f8d88f2954763cec2f94e18d064bccf3dd4a33e4646c1d9073b14f2b25620e76c7a3abc9192b7b92b19e751522bcfa2a51e33caf41cee8f0308d2458e5485391ec7918af256f740b2c819ee2245960881ccc60c7c99a5e47e6ef7528af40cc720663b2e471d)))
(br 84
(br 136
(k 7 10 0x4cc659234ac2250f336387d9864d9952e1973333ebf3f0735357e67c6c32e7e4854d13687998a317e8317e9b32e7626c26cfecbafbdc28cd22d9961974d0cb479065b328a541c51b3e9231c51a367b9f47b98e8da56a54751351)
(k 7 14 0x9b19ea3089558a7678a55f8ab3ecc31f623ca725636cf0ea9191ba6a24a6c1cbfa4852afc41b0c23c6b67a8e768511b67c7c259591ef4d5298e4fca6a94bf61812f2b7b93b8da8d9f0318e5393626cfe1fc4ae9a46c551e05b95a3d9ecb))
(k 7 11 0x294639975913e1468157997090fb14934a8d3e7d17e8f84cc8c47a055e2659659146578a329cce5f8a38b87dc8ca514a348db1163a242bccb2c861c4433abd1215e5912ba391d88a258e1962051e590af9ca127d24a2be724ca12951ee14e7b956c78888f8183d95681156c757a26be8d196295598f8fe5f8f714ac14f93f45523044cce7e57899225ee23a8960c452a9b))))
(br 146
(br 99
(k 7 11 0x1961f65d579644a942991f6254f64754d4f597090da32cfb5113207b4a942992a83da8e592655e204a128e8293f8ea5457a06205967d84c9c0f683abcb22c632e7e57a133d20657923455972b0f7074aa3448ca581996534579ef1d222a720c4cb2cca0db23424a50b232d0236c75421ee1655f4d14757cec1ee46247293de9a29af752c0cfb1913b339ee23a9588a0620e9529c8aa3d96a9)
(br 84
(k 7 9 0x10309b23e564adee81b2c06d4dafe3e05b32c760619f0311e4dcfd970119625683b2d1a48c97206cf8ea548891f8d91112188a6dee1eea58181fd4b3b27e7bc44294ff036188d8b640cf752e56a3678f714d4d9b43fc1c40d2b47b3d967d)
(br 129
(k 7 12 0x1065f9425d16e9d0a54d99e7d19625cca2fc6787b25ccf8c96e5d0cf5ba75422bc84b3c52a0e4242dd259f2714d67c64fa81052a0d9e212cf2fca714a9b8089f08325d9e5fc649b10a42506b717e16f3f29b09659fd4232d2746465a6cfa6d16e07f4b974b74d8a1abf1d2bf1126c8884f1fd6e6d15f4d83f9456f2315e5bc1d960972ea3488c9c41add9e95)
(k 6 9 0x11128457afc444fa4ae4e294222a33ecae322dc971114dbdd7e9f1118496e47caf11d4b897999ef114d9272dc509fe88cad9e1333d26c578fe4d96f072224550733d5e50dee51d07454cf93cad9695))))
(br 142
(br 140
(k 7 10 0x2847d2fc679ee224cf65aa457c5c9d92e449824ec9d9b59e26691d2c9b1833b8092b3054e2dc8111267aa597032122027b9ed4a44453997034a55125e95bde9a102891f58210665c0c9989b9ecab7bd7646c7)
(br 128
(k 6 13 0x991329f14257c5c32e8606d2da424ab3c4ab04cb9384aa5cc129460c8d36136955bc0c3d8af7d8a16590332d3f304af93b1c0d64d974992376127e26cba5b818cf2fd0a224cf0cf2251e4dcfd96a9)
(k 7 13 0x11709b4f90922a67c9d2b2b1961113fcfecb95b1c196a18187d956af226cb40d23243112a246bfc2046d658cb93a858e2dc8d95efb13f658cb4693f46d11222c132c60a36425119fabd364264f2b07b9f89fc264e4fccb0b6af46b1c4693f304cf5664e179afab33f4d826cbb3f304b78fc0d2b3d)))
(br 130
(k 7 12 0x1368fc0cc709f4d9f4445365b88119723444b746a54234213112be7e8da6c848c140c9d2a1b4a190993a8432d1a2bf1148d3693a545b9124293216e9560c7e062468d2132763cf4ae89d1f53e4f58f01)
(k 7 12 0xb72343ed6e46d25010839396e4d9098083eabc174853e8a12fc2bdee7da6cae329f27a215113045d32cfe25690975362bd175b888cad1a95046ce63fd74ba32d1a2147ba563dd974d8c85767ecb80aa454911468fb1967f509091114485269b272232b849fc2571184a367a4f5334845798284c9ca98085d13d579ee850fa46b04609ee9d8651f695a767d57889658af424cb50d3632c7)))))
(br 103
(br 134
(br 136
(br 84
(k 6 9 0x1ee8b14e236fd3ea8c958b926e959c6360ea349f48d9954626e7d2e57e26e25d373888b5cc6c47b2def510a33a8a311651a963a2958689)
(br 68
(k 7 11 0x14b3b28cd22569da8c95a9cf6257350a7c6d7e519ef1961a047e96e146b734851ade3a2fc2e636fd3da541ecce1ed5e2947ea54a0a3aa329e364dc5466f1b7bacc4b847ccefd90a0a23aa7518694a9ee8b)
(k 7 11 0x4aeb2710c228c2fcf74b83d9f53751b0c5191b4cdee2bcf73e97e9f40c647ea3213e45a3efd17e7b947193e8a3414f73892a6908b5b8519ee8332e321fb213dc5450e519197bd64e24aa6482a7a5f8264750eb598da1c3aafc09e8b99bde322fc2549da369f34cf5fab9)))
(br 130
(k 7 10 0x2bcf715f3f05ccf63e9189eae53995c0c8f8cb9188952444c7c4e4e22cc8b44abe375125617f1b4e5592c87529429656af08b9f8a55b6371f0ea46d2b45c0d120f6565171f19695abc919592fe3e55e570311255d0347cafb18459d6b31b5ccd42c881a2d12b7)
(br 142
(br 101
(k 5 7 0x153330999ec0c4c81d5535995846ae46916e999ecfc548992a4de2a49fa666af7)
(k 7 12 0x3ec4b9472b05cace6a14aa35496f1b045a95125c8b74c88b2a31b14645bdd5228c2cd7e464a9519eea509ea551651adcd33b12b5296e256a327a5192a8b9985b1ec8b9fc7c28e465292b4ee321334eefa6f1472327e4fd3b7ba955223ea311a429724fd824fd333d236bf14a548389d4a5448951c4854cbde6a22d6f031591124ccd444a95ee4ed2b0a544c6d462349e88b44add2aaf))
(br 82
(br 172
(k 7 10 0x8311f9da56a3095c0e8e8f9464edee8b1199da6e4fd032be4622e3e4fd0310af72be562bc5b17e8522c8c8d24ed3754a8e369f15e7b8579ee8dc6427e36fd11513636a95185caa49f880994a78dbf5172f2364ac5fc6c54bde7617f1b1725fcae06c3)
(k 7 13 0x839128b17f3f0b35fc6c256f75994757172449213dd52484599a23e9525bc6744a8c99aa2bf152f734cec8c89d28cf7266bf34875548bf28e61c84f744c0c2328125620e5e69519ee28cb322d12af15e2368540c8190a9f2568d92b46e06c35f8a9236af089b48718cc0dee236a35248d89746d171f10645abe5f35))
(br 154
(br 76
(k 7 11 0x97236a328a5c93faca2c44a02406b220cb38488fa2cb32fd72851ee2026b11280a8c95bdcbf848398da872326b2fd7248c45c7c5cc6c5ccaeb3031462cc80a2d2aaf13f9e93d207015650e4a90912f2b465eecb)
(br 64
(k 7 13 0x8707b4b93ebf28a2c72f3e838c6eb2a304a966b229d011c5524f4bf3dc5fc6c8d85f3dd5e12851493ea028483a8714ec7d01ac88d8c18c9f48da7f59257099e90946d194adee27e255258fc6c61cad7f030b24486313b46c8da77194e4fa13f1f4ac45cbeb2592aa7ea2495a370951844a13552369598deeaf08b27438a5d0e2752a4ac4ec65eecb)
(k 6 10 0x8195e891238186722e364b90327c58d169da5cd6b90a725d7246e3e4fca96595f2f10332d521833d5c8af44a54424a9a088b46d6ea30af449522244292b65aa472f7)))
(k 7 11 0x2568b22a83b2c1ae4620656a311f48d1b3492b46d1246d2b8486f48d733d14740a472f21254865cacde1972b4968ef72462ce36564b911baca4622d6e699d84aaa451916b78f88b2e47b9fab31fa59916955789e9ac951bc4aaa445adcacbf60612a8d1213592a25c8f7baa49093d4aadd9699))))))
(br 126
(br 104
(k 6 9 0x11d05ca35058da148d846e5e5b4084cd3f459a63a25ca32b225e7e8b0d225c9f5c8b902da2e7a69acc6e0b1f045cf45cc960a1d49d4649c9171f2769fc063b03)
(br 129
(br 140
(k 6 10 0x8126511032cec44d354b211020b665a0582276a194365a5d4b4582052f3d8da1c0b7271073345894a3a8ba583ecf63614741a2cb329220e9aac87b3ea02810b62cc6b16d16a99da8c2ce36bf)
(br 128
(k 6 9 0xcb5792945c9c4844f8f7592fe6a224bf94c7c266820a5a4a240ba813e9233d2b252afe531b0a928c95a78a32552144816e968dcfd7f1d)
(k 7 11 0x1054a426469948591a60a2ca46ca42890222cd30544cf429452c8446cf4bf9a8bf8e844a9335097658ff3d87fa347f9ed173d82ae42a63a4fe0a13a8da8c2e4952a63b4b2722757305a790525213f82d249f9538fca4fa81264187694c9353fe0ab99e854cfc252a99fd2c8f91d9f941a7c6d7f25)))
(br 89
(k 7 10 0x9e852ae4898294628c1bd325291940c8444a7f0557c7c415729e84f573059293d8088b102af14b218cc9c5c9124d53228d1a224812949f234b6293054d45c8b982cf420ab99e97f2523b0142844cf4b927b19889192553d414909bd5f1b)
(br 84
(k 6 10 0x23ea308190b2c4062a888954ce3e2228f9a4cb11d80a251990a2c2e63e2fe4a0a592a0229632a322216d192263e8b90c6c4ecb92fe4a2424ac449dc944ac7c8fc0516255973f)
(k 7 11 0x264bf8dc945784c994bf8fc045f8bf4f6222370557ae425e76445f62fc4ee7e8da5cf611b8f9a54646cfb5793d225961354467a5fa549da3657c0423e8d9c4af52c648fa22564912648357ae53e14ab906944532808995ccf49e91b33905a189fc45f64a465c76028908f972449a453912af52c651721)))))
(br 142
(br 104
(k 7 11 0x9f9fe4fc45c9e0b1f0872465b9a61213f3da5c528ba8b7f84a54b27146b782a8493845c6494aa48c9ecd246445a9c972a4ea2a459895a030946d472329645a0a4abfd1a4042fe971908cafd3a13a7f21cbab30692a4ba8b2769c8c146ef6a35289f9425b236a312a2a4b62a4a727a9534a2d6f03)
(br 129
(br 140
(k 7 10 0xd7231463585b5fcec2e4ea2229a9ecfa5fcac13b5d3491a23455256a1d7457cd5322fcaf256f752acc25c529ff4b4393b1ff4b5183eccc4b9591f6972b7ba2c257090b665b050e2743ea03090d64047daeb05461833b4ad7e16699d2c99b2c38a4a5c9972b7b9b4999969594b45865ccdeea9)
(br 128
(k 7 10 0xa10bf9aae45ba24555611c8a32fe82a925227f3d12a7b8b4cfe7b235c8a5d855227b232dd128d035a1cb39f91b22c37a6a7b508a31169557890a244fcda21d6e23d526527e5993f36cf596991324486d4d451aa69e1533b4fc9dcd57ea5)
(br 146
(k 7 10 0x1f4256534314659afc7b943508b716651a532b4f52a2cc12c6b389b48da557e9920a7b86d5f8a5255434d4c6135b4ae33d11b0da9d47d851ab912b22d1b518439d53fa5822c87b09d5297b88d9d4174e250ca57ea9)
(k 7 11 0x1092865fa25292a4458a1c846d4d5965392729c93a6acb508891a449caa992352b3d26a12f274d4c61617fcf51a54ae44a9465f8a9254a1a7f052fd7214e5c88d4acac9a8c13684b95e45a34b74ab2e7b1f))))
(br 84
(k 7 10 0x8482562a6988cac46c8da428b7d8971fe88a2c50996f795ae41eecb7f8a33de223dec24cd4b46d3f5f87f8ff7bb2d1195c94a59099984b912cb7b865a5ca5a2c88a8c23c9765bde571927e0f735a8c52ca5cfee68b0bf9fc6d0a5088b4fd21037a2c8f27e979abdd9701)
(br 89
(k 7 11 0x898893f7fa132b109196ff0ff1144869265433d20a2bc4fd16579ee7115e8d95ae47b8a54464e13a94cac4c9433d2fe7e46c5cc45099ac9427e8d5c832caf46cf4bf4c8a50f76595e9944c04a595e9385795965cadef19)
(k 7 11 0x4442667aa1256a19612232b38ae44c8a51969944c0423669236999e8146bf5095e998085d13f45a4e6915e459467fa6428d5e3fd968d95a544a927508a5235728c9270c122e671988888ae5019084f4bf4c92b1592ecf4bf84a84849214f4bf88ae40f6f73a95e2bdf64ccf788c642be3205da5c6542116a12bd7205d45a84af4cc066a9f)))))
(br 130
(br 104
(k 7 11 0x4042250951cad3d13f52d2b8492b9083191af791818e7b35234b78dd2446c368fa7f49e5624f092134992a843da4e2133d4a51a2dc9ec9c9497216f3d84a364b030b99a96e2e55913f272de7a0b94b9ec252a58da8c1345b9493d24f293493f10b3d5ca2d1b1f)
(br 129
(br 146
(k 7 10 0x4ea4416cf69391a4e5092fd227d04ec269e4249d4a65626b1b0f74fe524ea132b5f9c413b09a789d287299587f24ec327e7a16f1b5fa841742ec9e7a1d47b174a51619a9c53a26a9d12e59a467f89f2ecf51ab9)
(k 6 8 0x129252a12248d0b2348c350884c9cc32128d44cf426a714e89398e7a4d422e6b1b48d1ab91352dd42448c11a44293ea108d2490a60a267a49d3527411335b0a928d0ba174c63fc853045d46cf5731f))
(br 89
(br 147
(k 6 10 0x46a24658f645c1c454fa2547d1ed3a32c37abd1b2b12b8488f9969d5cc944482be6ab92251b01112508a3ab27b2bd724a90212a40abc3d8ba40a867e2242e8af46ae66b3d)
(k 7 9 0x2548928656f712a4f5424f57247d131b03dc1d2b579234941ee932b7b8a324a2e63f1b14da4bdc41d2b3d93eaf9a9c42947d50a0e11b88a2434a867a48d1b808a1196591a4286a309929fc46e023dd722031b0e24a9121bd732b578b1c8cf7658524b945cfc809125cc6e3e8d))
(k 7 13 0x10125650e0ea12246591f38ae44e8af0d28b0fa34a8c8aa5245529ae91b1fd279e8a124ecb4e9ec4588b578af1728b65a36569513d11147caf3e8b24a50938c943d9168f95f012362125d3d85d45a844b91617f1f8d89ec6d5eb99a9112bc42529579f42bc6951a547ba72176520c73d8493d93a8418d5e1c47b174579f64e46ae6569f))))
(br 138
(br 84
(k 7 11 0x5ca945092a236873dd73112321673b928a34fd1b3de5665845c4465c6432d2e4251b4ad464254b25683c4516a12ed3447c2ea6a30c97a968b186a4a56a3a6a850213e34ae483d242fe7f2513e2fd872b8889f12b9da3f2f24a8892542b0d4a7d0c32cc95a8d1f92a022149591f9acbc42bdd7247d2a22c4ad169fa541bd164792b4bbdd968d)
(br 89
(k 7 11 0x24283a56aea7a69095a4a4a9ea120f7a1c96520fa84c066a292f71420ba9f57cd6328124a1ef253487b9a44fabc22cba24b5d7ba8632256f75ca94244af9e87d0fb1926b015192a4048c91b20e81a48929c49595abc8cb2dee254af123a0bdd728d)
(k 7 9 0x10106952c6405da1c44d252a84348e24454ab92569a86988834ca51a9514b8389dd3632464b90f78cca493c46560b3491099ea844689e87157a3613010e2234810ba389f55e2947d0f6458af3dd065d50c642bd1a88ae66a9f)))
(br 136
(k 7 11 0x17234a552106552972f71192a5461533f253035f8c3246b313b3da7c9d91665aa5ee7d206939520af3aae64216654cfc84c0d7e05f98d19409f4295661744ecf67d4f9c4b90d62767d458619f596a97bd3413ea18486192b4f975724246912a993f834c0d6e28622e669dc0e333d)
(br 129
(br 148
(k 7 12 0x50cf4439ee432861529f27ec39a8ff3de327d09528cbf50ce22fcfe5ba745b848cd45b8b38c9b67a1ee5f9c53a990835f9460e2bf464a94f87bc6586a507d839a20f638a96d1438a5c64d17ba3468a7a46d7e236a313fa6bdc9da369fafd524fd1f4ac9daa70710918ca94fafe6a2fe8617f3b0bba068af7276a1bfe325d)
(br 154
(k 7 11 0x6d0552463230e133d0bfa993d3d909464a94f87bc65867d0f72fe129d202509525c8a92e87b9acfa1c4b94e8bf4047d1729d61a94528bf5c9190ca2cc9a9110e59c244f98623d3f36ae67a50c519ee5f9c4a59064b90e5fae53a9914f101274bb07a590907d8ca448492a9927e4b92a0e4d62cc9f2bc970da9d13f2d92e6b2eae67a0e3090e23ec648c906425193e8b4c1d1938a45ee8d)
(k 6 8 0x93a86694249091b5fa7a4ad437bc641a25f936caa912a24eb94e8d12a5233fc68adc2e4d19e840c1cd17ba451b41)))
(br 132
(k 5 9 0x15e2a597290d146829c7b9ea0459a65421293e974205eeb3578f72647baa59735)
(k 7 10 0x46d2f051853459673b06895297166bf9ac7e36ff11f6886597ea93465225eaf0afa5996f724e9fc7e6b0126a4d67650895a8c548cb94885284cb9aa2e661a28d12128d4b4d0b33394d4f465a351612acb4ecd64e2349a9a21ac8b54cec5293b4ae52a1095899a5cd566cb7b890841bdc4094b4b9aa7c9487da7c992366a9513252895256f746acd5f07)))))))))
(br 123
(br 82
(br 134
(br 140
(k 6 12 0x2045cc741ed7f4715122475a6cdd3308d46e2b350eb2f0d13066a266b92a2c18ec7c18e7129e5622e5eaf25628b338e85f29c4e9123acde9a186759ac0c224c2d4444d166626c30c9fa6c6e6f11)
(k 7 11 0x7126c4ed1f9ab44a88998c79dd463a47481a6c8da69039a8bf26ac788a24448c19a8710895facc8b4da641ac89a2a9a1131d446a2b929a9a93526695c76a24dc8e93f2b1372fac9355342366a1c63b5113e61d64a6871b0838cd51da892117315ac9a6761731d11d4d4eaa8a2b598f8712153511290d343ad660631c2fcb9ab8ca6b17e106bf5c9d46391a61a2622a9))
(br 142
(k 7 9 0x26c95a4e4dca45fa2426d4209b50afd32445031c5532504da853226ab328a9ac0cc744851afc1c4aa2e8cb0354c04809122ce5629f034ac9da57219388322c818ca2157e40e566b10a8954ae499a46284af959332ac16d4257d2d2b6392b48c918bf2e6574509f0b6bf41a562e5164dcce0719)
(br 146
(k 7 12 0x4049a9662fe0641cbf639c45f936a12222bb11638a7cd488a524a5435d0bf2f27d40d3607190c718703388c32fd422cc61c0d3a990fa2226b4f98e1361f4d7110329367f13e3797e6ba6c0d86a904da3676274a1aa28d8fa061433d91a1c45d26e25c91206867b17ea19a69b038c8949a428d0635a351f06b46c0d52d124e468d122a3aaa69a1ac4f9d622b9)
(k 6 10 0x24f2126a1136d90c041a64241ca107bb691b032bb1f94b4494a024849481f502afa6cac27c5fb6a3e0fa9f22d5e29c61db543358c854cfc2bb595353e469532b10a4ee9a88c857315))))
(br 76
(br 134
(br 136
(k 6 9 0x9726e998bf9f90725d521c4b92251b5f113350cb8fab2196ad22689196718e8459ac5599d735117265a6a2a4bf998cb0c6b33066f19)
(k 7 11 0x1968d1968f93654df4810bf579012a59681d1cad96b6084aa14af15d54b2d031d0cb37865c1cc14d91d0cb40c7ea30519623acb549378c93b47ccb23a47596a926e7e26c9bc6567591075f8832cc9b609591825f9a6764048dafd5e0b1a6e7e593063e09ab32243db1c4fd072cafcc18193f2cc1c4fe1c53a510fe25ceaa911d9f93f3065e8fc059735))
(br 142
(br 128
(k 7 9 0x2249b18f2318ec113635831bfd12b3089599561ed7e4dcfc30cbf3d860c0c27cbf9ea7eb34da846092123f35ad903484c791abc6398226b1f598a926c32a7a8127a4dd644393621e9e1967b353fe7ecb)
(k 7 13 0x564a965cad1325640d2b93ae49a8b927eacb2e0617e568c72fd425f0b315e9b608894d57e951661fc634088d26d5a2ac6f4a8a1acb2c46ae65631c8d89cf432e562fd5b81897172638c7255965118e670f64dafc6592ea99f8c72a646297032bc40c8532e7e9a944672a44eafd67250cb9585fd15538191f49d37137ac8bf409ff2b0cb958cb8fcd5661432b26ab3196c707b9ec0d8231c672a64719))
(br 130
(k 7 13 0xa1c842368215b2790ae48f92b659098190320695b2d5a0b326cd427d3631cfe6d08b26ccb94955095085f9971f24632e3e18250e472bbc93549d43949545f9a5094a91f1672b12b4ac9d733d2228198e2757e2cc5d2126d508cb2fc690b39ec252a40c90a455a13a8b13a8389d59c9c50eba4aa35732514232c4693a2748d9ac7d6648d8e284cb2764301)
(k 7 11 0xb94841524ab2e0e32e568d0cb598b990a745c8b946890ae53b030b341d9647ca107f54b2e7e0f659abc1fc6f83b2d8e48c69244ff5144b8ff59d0e07291198194390945232b9ae835ae51a2be93a872128aa1c0ca8cfd5b1123e658952844d15e30d4265db44a966618955f9a4319362c8c72cc9a9107b5092e83967099e859b2c65a547146859afc80a0e8188d59b2d3b35))))
(br 97
(br 134
(k 7 10 0x26ca91033525e2ce37051358284bae4a946902112549bd050bf8da2b3534cec2064a1126f8284488d549bc8ca063a15275136304fa4251938a34464fa2157e8102fd6c274bf3f8ea36899ac0c54a0a1fca923254cd4549bd1a4d44b8fea926697c6502cb0a9a8a325445466f1912e59aa4fe107306669bc64c226ca9236999fc3fcfc28c7b40afd1311)
(br 130
(k 5 8 0x2873d88ca5271275cc84639492e997012222cd21252598187d2b69213e639d54231c4eacd7325)
(br 142
(k 7 12 0x13f2255313464454c1495199a9154fd5263884c05272a51940a841fc9fc4cff5984052e59a2b350ff92cfd52cb089548b91669faa64a8cc44948754a54213e4ba35725488d24e811720fe97548814d5135b26ac180860cce3303)
(k 7 11 0x525010cb2931356a332914232e3280cd454a4227e4f111521731541e922e4a981850cf5011b4a4a327d071284cb84a7432c808fb038c8a58e303849070feb354a366a2a431ceaa11021668d54b2c2466a1bcff469070915f9ff1940c0e5227c9a8bf27cb38ca4449d3e46ae4379074553e4cd3b5faa46393e2327d2b5661c4ad408712b44b95159a2a7d549fe2325))))
(br 85
(br 101
(k 7 10 0x89a7e8d4648ea4a476561c4899a93604b05e7f96d132b46a542263e95a4e8c80fcb6973fd1ab321a444898c81664a56ca47fc649aa3a8ca251ac7067468a69d431cd68d92881234378714b9d61a53d1912e7511e37a263aa9)
(k 7 9 0x23eb32931516657a3f0d075225521532b0bb3f8f88d57c7490966255214fe3f051662670d8c93f27e41d3f8f89f99c351a0ea46c951d11a41cea44c35531110d4688d8c844c755211a7d254469c446a255e43438909569128d246999131912a44aa622c7))
(br 136
(k 6 11 0x135464a90ad2860e8ca2c4a95a8c9ec0e2509f65284a3222a6b548a92850d4dafc26e12a484dcf5424255a8683d936ad28632c102d946758d83491b5149d193588d0eb3f41c9dc5516b9)
(br 130
(k 7 12 0x1ec45a3441ce222d43352560d3253890d28536bf050cf61205d9aa844dc0652c10a194925286121363fcf4494a4a768fcd4ffb7a3420f6d9492349c9fa471f9e9f446e761c63f0d34b44242689bc4aa42689764eb9)
(br 142
(k 7 12 0x1033dc648c916a12a41ee325086b26ca354afc2564dd64bf25284cf542285095684dc0e1a1433d2349b4a60240c564a356cac56a028d15e5fa0632c1123116698c88327e349ac34a2d5216d190bab31037fa2d1ab9)
(k 7 10 0x2a43463e578ff17606b913d639731512e608d140c348c87f05d53607194088fb451a24a5255a4ae32af04d9d55aa18aca41846889b50cf4a39293d4043ea7b1907f94a3228d524f4af0f61ad7f0384c945493b0718cc7da2425830d409074648ca1a4ab040d3253063e4650942b451b35))))))))
(br 128
(br 130
(br 99
(k 5 6 0x4bc5c94f230b22bc91a0ecb4c9fc1fc8b5093d1331d5783fa659727)
(k 7 12 0x24ea12524c845cfd731f09d5cabc4c89b186891272dd9632d8707458a126493ae53f210bf358fea491b132c124e46ae63e2949f24ec3509962943787b234714ea655eb30892fc9b25e8b9f89b112b78d8358f6559362e5173f14a306a2304895bc6e3e658b925e51c7f8d9471fe462249b2831b4fe3e9957c342354a24a8d55893ca426a6b46ae44fc8b55a24b62e50ad1))
(br 142
(br 76
(k 7 10 0x2e44d8bf1829b4a9fc4852e4a94646d7e8914647d662cd030fe4ba073f5f881a7eb3609ac4f98e4d8c75f94631ca320619d6663afd120f6bf3fa842de1a9f9234fd5b9094615b48e4219c6f59a252a08b9fe7e639ec9b06f44acd7eaf043c0c43b1d8215e63cbeb62a4b30873fb1ca5a829ec0e460ff210e24e8fe5d09731d12224fe8712e458fea788b2ce7a5b9ae7ecb)
(br 82
(k 7 10 0x1032bcbf3041fd7ea113f17ec181b449a94231d0340899b042fd830368c645197e2fd0a21ca32fca5a421951b5f9fc9f9ae06a906b51a1a44cbf9f8c708b5998f1918ebf428c729cbf5091f29d2113aa311f688a3a7a7e6b0633a88535afe06b915e2364ec0caf3884d57f0315e81b1dfa2fc35b1d0a89)
(br 70
(k 6 8 0x1a2ab27f13214518894aabc5993f54b2c174c118244b0e963448924627e9f274bab91724489f35b067b03)
(k 7 12 0x136bf08dc54975faa42bc8b9aa3254ae4d12ba9a9a217250cd4d19eb044fda2578c765aac4b8c1182974f8c16399656c4fb0606c30bf548d12f846d7ea33448b4488b34582b711912ea95f9a224f1f0b338823c4f9fa2552cb5589ec0c81b451509395e9fc844fd0f0365a256e27c970a344d6c7da764f4bfada2a4251916ebf4e912a10adcbd2e59b2d8681))))
(br 82
(br 134
(k 6 7 0x8195e8fa8ca488b28e3e57cbc9792f57a061ee3ebf17e8fa062fd5e14645c7d030c728cbf30bf57359)
(k 7 11 0x27cd6b930c549728d13211b035ca745095e2364ea8cbf81ca44857230c8d15e9d9ac5431c40983038c832a6431c8b42861194bf81ae64209f8dafc43a4231d7ea10c75fabc30e425182a4d69f30d7f0394818e872fd420653dafd5e0ca7b1369f30c61afe07170a15cc544c93e0ca8b28d7226c28d667b5fc7e6afd))
(br 76
(br 134
(k 6 9 0xbf0bf8da3e91c0c2fcea2cd1a850b35fabc8f89b4f646cb13f8183fa54bf8b832e7e874bca309b1ee7e60afe3e12a35a14af07f35b2e4735)
(k 7 13 0xa128a5cc0c5cb2c2e509508c72cd5e10ec72cd9610e359ec9118635ae41744d35c2491a7e4266f29506073d23e578b32e606116b365a34818b35781ecc39aa83030d6b365a746397e40c45cf6c74484d9593dafc2262e8fae67e2845f8de11b216b2bf35c0c44abc564accd57f1f5989503dafd5e8fcd582fd))
(br 70
(k 7 11 0x10912e59aa41471b44d2f86a2445a065991227f1354b2c48e068a8851bd2386ae45497213f46e270d8f88981b4410e91819a21827d245fb2903faccc105d5c9829f818cb52c448359169f5c81757260a7e9703439032bd2a058d2ed155c7c1ad16cb2be5e23ed120657b054735)
(k 7 10 0x6196e5197f5d18e30cb713f4dd3e91819a33d0c1618a117e973053efd081c653e40d862756e196ab2dc59b0dfa1471f2bc54a1a7eb2c459564f59613b07a9adc3ea7a7e845a12856884fe066b2069d5fa7c83a2a849122cd3a275092122fd3b07818b324f0765b0e6a81))))))
(br 83
(br 82
(k 7 13 0x10e82a2c458a14fa0719113414d24be330d0579c65212982a2d421a61a44845c4c819826b8cb1c4b9110695092188c542164221b1921a4be2a82cd4ac8cefd8d9214164f1f458829ec1ac95c162a8b63890a2c22e4222e0b1f81ae425e6b869422428dc340d28d26b0d8dc163e4a4acc3490c74a48a1c94c194c1606d1)
(br 91
(k 6 8 0x4cd172110e8fc0c8689b2ae3ed1082c7e0646ca31370368c8c49d5245c5423b198b91d415a247c44c444763e2262269868a326c8fa2e06c1)
(br 85
(k 7 9 0x46acc4588b4691b24e8b82c7c46d665347e92782a431545c443f4ff46a0a24f052370d08ecac8b4bbf4d2d111a8ea0a234ad1192b6524262a7110d3f52a89a2622c7092a1a2750995a5d2a598236532511a7ea133d46486a3284a443f4aa84a258ecb)
(k 7 10 0x34442911414d150c6c5663e428fd50895214a193b04475051a26912a1d55b1120aa1609fc28495a6693c462a20a85284568fd4f5431160a2c47c8cca4952321d5fb3d25226d273f67b0560c0c9e84a9ee46223092228b8a88292a7b11388a2d82c7))))
(br 78
(br 143
(br 76
(k 7 11 0x40c81c64419670d1465987ea330335afc0714b9ec35935464fd3dc0c0e232cd5233dabd3e2066b026bf5461bd23579ed664d5590de518939bd662cd2e6921a1bd0d8293516b920a0af93c15662e416f3f48e7b1d15a2cd73058191d4148290e57cd4b70fe5bd661acb)
(br 82
(k 7 9 0x26c691365fab22dd130d15920546204418e2b304196ce29f5fc648da062329ccbd5986838c6451a245fc0e3ad101c6b25b07d0e3594b9ec16ce2a34f84fc0c3d93ea3598415667b3041a6429aa8d16b9)
(k 7 10 0xfd0e3190d24a48b8815fc74389fa1c607598cb048ca524a438c663ad12b25f87b22c7222c44cf6459a4e21752f1a3134681c67f3509ecfe6aacc9c22b615a66aacbf60ab9119579050d3254a8a8a4a464be8159844c34102fd44a33354a428d131d68aac21a436b26910d40a2440c666a17f0310225582fd94860c0c89829170bf998c12267f0d11665c0e3ab7)))
(br 138
(k 6 10 0x2ce325661ac31054d48d619661ec608e28b1faa34fae41024da2cb361a843f47ec148d5cabc5b92a0fe57a3566cb)
(br 153
(br 129
(br 142
(k 6 10 0x28440a24b9182235729f15a25cbf5ca644488b5ca94264b93467a2dd2a17268a9546136971a21c572a55fc9430d3f9a9365f8bf5bc345f89f1064dafd8253e4719)
(k 7 10 0x294103592436552c6427d7227c3e838c257ec34082053e0e25ba0586bf948bf19628c9727d7220e6b5fcd5321a2a30fa68973211192e53e204b961afd4b2511a42444a969a27c5ca646597287254529825b56f8394f27e46232a52fa8c95840933078cafe6b0d))
(k 6 9 0xa35fc1c83c643f633210894658628c2951651a7d721124a8fea326d7f0d186a120e2dd2a16e8d07f6193f5ba043f93545a661acb))
(k 7 11 0x2541c57e4a8388febf59c945f96719040a0a8b0975facd86a11195994aaf07ecf52b49483add2a25c7f2bd66cb09b234102a161bf5079e94349da2147270b32c94d4f502fd8c895204990409433f438ff0e250cfe0a51b0c4f96e528b30fe6d4c8619fc51add02bf14627e715fb464b03))))
(br 138
(br 63
(br 97
(k 6 12 0x1fb190fa4d9830d09ac35828909f8a32fe370d548a54490d237358c895a26ad24220e6b19ab93511b5490d44a9505a4a146382449b49568811a45faa64b1109fa5d6611d9fc4d52cb)
(k 7 11 0x13f424af0e24a9ec3e8e2569428b21a081aca0a712928494994949256a4a06b313569055092ac110d2553e2a50d17f1727d46255162b4952124cd4b4591d1a489a367ea965adc5f9051ec9fa4a4a3042cd5e2bca145b1e32304a911a89226609a61aa5))
(br 82
(k 6 11 0x61aa45facc868a92ccce4348f863428b633aa41ed7eb38da8caf2328688ea1a8523e34bf5115ca2c444860d63da3c879f85f9ed5e44d16c7)
(k 7 12 0x27e1fb35416364747ec15171f0958d846a552e2a5462550511f7e9a51711082946fd458fd1c52aaf08e91684a544251b3d888fd234234e29557b1c16654cfd2e5791d44457a358ecb041936af08d8691d2362ea34a8cb23aa354890b2d16b710d60859c150a1a42dca98995a8150882a2d962fd051660d68d63cf622c3)))
(br 130
(k 7 12 0x14ab90cb13651afe7a28caf5c93f23aaf22d565ba5426b270d31b09b5fcfe7a4fc7ecd5215c83f692b95287ea2d56b304dafca2ad2cb9e92127b355c94a0af4aa6c8b32d6f0304d4d8b4cd5724d49b5f9560c64dafd4a4fd0322d6f0d08d9ec8d475664d8a8c34a8c754627e81a6c436828ea2d6e12447686711025a5514fc8b34bf556d1)
(br 142
(k 6 10 0x4349599cc112a29566af0a3689823051733223270cb2acb74a9a20faab2de1a1a286a94b75f88b294345028895e45aacb789cfc5b857ae44a90ecb2de7a56c9b15ea52dd7f03)
(br 126
(k 7 9 0x32c5a65eab1a24091b7f93d5ba343489ea7e8b27ab35ca648688b5ca945992a5b9032ad962957f290d228c909468b0d68dacd722bc2352a22c45d8c45c4e7eb955834922952a445cd28b5b8a311b59afd4b11)
(k 7 11 0x13655916b70b7a28d22dd7e5ca64a51325291a2dc8d172999e85a52a5ca657e3445ca648d91657a965f350a32bc4699cab2de7a9088d95e8d2de26172a311b1314645add8244d452e426ea62bd1b3da948dadd7f11)))))))))))
(br 104
(br 130
(br 103
(br 96
(k 7 14 0x16e29c8e9f2b7368fe2062de3f3d2b2949f32d1265bc75460ea449724d52d4f5f31f7ea5416c8b4984048b9392d406369b5b84c6064c5458f895cc6f289103b6a3a28498c0c7234ca48f8b78ebe428449e6e2fcb49395c25468d13747c458fe3b8e9519691f0a140eda04b96ca346eae81db4d28d05b46d2bab8a38fa071d0a322cca5b4da1956d2493734cb65223f4516e4051a5b22d72a5)
(k 7 10 0x25aa49251c652a508e9c48d91b3dd366952afc45a364a90346c8b27d1a11685186459850152ae42532d2e909174da4298646d6e3dd2b3f49b1367ec6c47d0345a36b74a90312446a244a64e40d2d526a2690f795a363dc25f5134c6d36bf08925249d37a89a65a4ad2781b0c4491f40c898eadd4aa3))
(br 123
(br 82
(br 92
(k 6 10 0x28a63a3490982535472710a21c4486b4ed0342c8e621d50392834cee4229c9728a9da8c2d86990a2e3ed3)
(br 96
(k 6 9 0x23f5186a6447e1af923e47d366991f09b7f82da4c6b4fa376d4689f46c499464dca73e53669c7d5b29)
(br 99
(k 5 7 0x10d30e764a65b3524a7ca348692b49532207257c92b49652d3)
(br 97
(k 6 9 0x3e52926f1b27e26e6f0309787f369c652495f21fd333b12726f1b9683fcde0617c234c216d129f2be7f0c23f936bf9da8c44a0e8693b40cf94a64ad3)
(k 7 10 0x11a235131f12d44a7c4b51223e81cde5247df27f085868da1c447ce26d4b65246c9311f86a5a7b4c90d13638c7df24ed1b2768d9ec2fa76265293d89da56634f91f7ccd49d8bbc7cf625aa8c7df29b51817cd32b49424af995c344d9264955b3d8894fc7da6bf)))))
(br 86
(k 7 11 0x12ed311ab307b3f9a6c716660816d26c112b49a8cc74687fa5cc711fac92b49b04fe18484cf5291292d91a28d153614991a1421293959298fb05a69f12d3f8d349d1bac88db046095998a0ed337869c95fec3)
(k 7 12 0x1b4a2a8c9f07d07f95b4c3f8ae9b51831a8cd326d3ebf13e69ae417c509267f47c8f84dcbf2b49a7d8203c9517c9123fe031f4f92b49b04818be4f8215473512e4894551c8e3e12e48c7dfe995989924c3fc934898ea709da56c149a7d728d)))
(br 128
(br 82
(k 7 12 0x9f88dae4b614e9b36a2c2e91a27f1d27f293489ba7f1d435327f126358f61a5368d826e7f8d9a4996183f9a43fa658249c47e8a8d5ca5c61982182499a489468fe4ec9b5444bcd63fb0cb9069a891f9ab044763eb7ab84c8c3448c33fd445265a8fade364ec49c752d93a8c86891ca65a44cfe4b64ec7)
(k 7 9 0x11251adc1ae7e8d88dc7d46b305b458559ac42a4e7e8d8a724c27ea296d571f69ae43f869936890fe995b91f24c52d1b4f96d7228b1f24c27e768f9266951b0414f2796849a5b23698a334d7e24ca323a9f6092723427e46a3b1f55b4d7224e8d9fc8da5a4f91a3063aa309996844d14b94689da7ec18eb4d6e95))
(br 83
(br 143
(k 6 10 0x2369523491845a551227d4ad30a322d0346d1a52acc46d1a4854a5184bab44b92338a3490a95a6b90b716ea323a7c90321d326d11246d0334d327cbf52a1272734d5a22c45c6c9bc0c94b4d4ac1)
(k 7 11 0x2e45c9671b206698b725cd3618a359859c24f92066983dc8e5a99638d323617da68529e7fc0d728d132236d35b83f98e9f2468992b93a3681a65829518e1bcd36196e28c9383aae65ed3499274dc30c8e2de6e698c137dbc61d3cff81ab4939a65b8b714663a4d036090334c6098e49a071d18f2d5287fc0c81946b7146b3126818934b4e219d034b532c74685ba86ff24d5b29))
(br 143
(br 73
(br 105
(k 7 10 0x9da5496a1a3da3a0949eeb69da8d3ea512552455d6c6b5688d27d1d4aadc16e8d06d4d84fca4e2a52b6b60bea313e8eadc4f91d4ca952ac123a1fa5763a9551845add5a474fd0752f92ead12e0ea912fa3556206459ec8d075a2c754ab9)
(k 7 9 0x1277cab48d04767e969c54abf13f38a4e13f27568912151a1e442a068b13f3f7eae47caa27e856c9c989277cbf57227cf92c62831d96a54819168d5ba8c4f8a2a36561fa9f12ab707f5685ca7d1a7ea5e7e14a2b6828b12a39a6c474f9518de23446bf5732b93816d4a9b2a28d1312e51ab715a2b31d4abf606c1))
(k 7 12 0x2642a8f28d9468d26e4689f2da9428d320d325936992ad2a1f32d1493e65b3509a38a0626c71abd444a8ada92635193e86b4d4abf13e5592713255bf546294469faab69ae44891a22d1b2628e9232d4a82ae5af9234abc754a2342ae5a4f8a346a5428d1aa569adc12e8d5991317c969a626d7e9551851a548d936699468d4f84590351a5440d464da356ec1))
(k 7 10 0x1b4a506d4ab4c38836974717fa34519072af2b698c728c8eb4d4abf11d2354ab307f7c93e2fc9f518a346adc34c8b2ca4f9fd6e17e4fadc83a56d35184aa8c41d134f9137fadd1a4bc93838b4e5689a7c1a663a35fe28d3f2352b049fa4e4c42451b075b87fc8ca88a31fe4e69a7d82ad))))))
(br 126
(br 103
(br 142
(k 6 8 0xc10ea80a4a97aa44988dc9445a36655ba8c46d46126a95c88fa2c8da068fa8d6e24d032071f2e25c932266b30160a542e4b33ba3e09545ae4b3498ff24c5f9d422e3e951725fc96069d)
(k 7 10 0xa946c11651cbd3340e1a2544a9dc4052a2dcbf92c0c5996e5f8b7146b32fe4a858da644b88d5189f8bf4b88d1f5471f8684aa242fc953b8b32e4518f6bf12e5fb0d0a990c1448b328d32254a354845cbc45a55728d8dcd44f5725b966305465f82e52e51c7e1a30449d0392a7632f9))
(br 128
(k 7 11 0x45d1f12e5b925598306931747e6a8d1865f96e2fcb79f889a2e8da156645c13a974fd7228cd31a73f25d7e25ca3598690514ad65831f9aa64598b72cd5234c49a5d7225e51cd5821522a5825f9d440c9359c944c8755491f24d73354e8b92dc18e4ba7cab24d725bcfc5c5595b8770d6934cb052b1d)
(br 143
(br 124
(k 6 10 0x428ab4486521526b92fc2253222421516a8a4d725f89b8b6850a79e8bf2ad12955ba8c4a88ea5526c114623a954d5822cc92a6a9728c9aa7d7228c9f2ad7e9d)
(br 142
(k 7 9 0x225131124b9a6b9146b30eac116e6088712f1328d26304eaad1a65f853a8c36b4d6e0a9266b27560849a8c51afcb7051afd32b0b05129509734ca34c8549d49513e53946996084ca8d661464984d24e5655a657e9d)
(k 7 12 0x9d2dc5bb046992e12b53a5d7208db4ca39b972895f851a24a75985f9a6893052a28cd310e34c9f35a5c34d725386551b040ba4fc6e4251acc559251472f27e36bf4ea64448b709544a8d8226422636a35991b34c2748da5cd3b4cf5728d)))
(k 7 12 0x26a9290a49898a8e06990937c87ca150312e7ca4d32b914640c935f91926b2d12a934fb04173032863a436ca0ff5fc0e4a2a4b93066a43535207257cb0c40d3224d0346881c749090d97a5d8625a81c748ea1a895b89340c51b0cb77c840e3a956084484b8895b9668514663a1a9329e12f1b7fc0d33410b312aa18dcd4182752163212a4990b2710ac789be67aa7))))
(br 134
(br 82
(br 123
(br 124
(k 7 10 0x2a28d26697c645c9672b256256bf8c8608612757f2b9a85ccae5e931363e8714dd2628ad35c89b9fc9b26e5cb4d7e4c62624c69afe4b3b0494fe4fccd860b72b5984ca6e92cad7f2d23226a8d13a5b5991909d5194e4dca74dcd5824d492a6d7f1f)
(br 154
(k 7 11 0xc199c642fcb32d8f64d84eb049bafc545825989d4dd7e859589f136c11063d93ebf8dd5c4e49ccad1b5f867c6d8646c8dce5833b0612a4991a42f912548d23f5f8468b617d7f2b0cfacc6d6656422d3b1961cb480a4a4dc9ba3480a4abf046a7cc24493a5b598a91529cced831f)
(br 172
(k 7 11 0x2fc8db0c690bf25ea334a6c968538b6b32fcb99591b10a81d366e24c9722ca313a48b0c52d16c797c645f9864fd2f0c33b13b41a6ebf3488fcec4ad2624c8b8f861276772f5cb4c2fcc73a88f8bf33e433bb28b90d6c74f86d28cd312634cd6c797937236596433b1322e89a4ecb586a9)
(k 7 10 0x9b34c34d7e892a42cd1a69ae44de3695a5f19226978bf234cf1a62149d2dae65644c16e4a34d16b925f19b2a4c1364dda6bf4484bd26484d2d35c87517e9d1464d9866d11a4fa4c3592128a143aaa24285fc8551369a5533b07f234bf30d12167251665f92b639a42a26d929334ee42c3548cf2fd3117e53cac63966618c35fcde3303))))
(br 103
(br 81
(k 6 9 0x12d2dc32a56c113695afc25a69ac89bcac9b5f96e0a92dcec5fcac8f8d29b60d5c5f96e4bc544d3599d834d665a17e5bd663f1b11a464892a5864ed31348c12fd1f8e8692a4bf2dc1c63254b0eb303)
(k 7 10 0x2e495c0c0d73f46d2e11b3f46d161528b25d8616d332668b46d832f1865c89fa2c5993b61c6c5351d5998703548694648cb0d2f2111d4e91d608a923a2a586609fe361fc41b0461aa6064d460c6426e538d9f695b0c8310a4dd332b33f34a6d2ebf))
(br 143
(k 7 12 0x54c8454c4c26c8d4ea8c2d91a22d5213a8dcbc54c4d214b91b13a7113b1912644aa546272a29ac49c84546b28e842917594e912a369ae46988951adc45a3624c469369d5185ca75a64fcf989b048da060c12e66a8ca4c80a6d2e4049d182448c18093b35093275831d3e546225250d61ad2644ae5a6bf)
(br 128
(k 7 14 0x1365bc842de9a28e6b2329b1b0c32de662dcb99f933609132e4c30c135afd2e11d9fc4c9097f1b3f92322c1fc2dc9f1ecfe85a6c6c5ca7446e9e978d2c151cec4fd2e2a5465987f5f92f2fc5fa5e26b2faba8d823047f23a1573f3065ea963a4d2d23a4dc8f14b3fd3d4623aa911b3fade422374d2662dc59aa49b9fc757f03)
(k 7 12 0x60972d30458a2ae5a6609ad263e65b2f0d340e3b2125e90a5a81869a7c7ca8c389364d5194189f17da61ad4f2f6089340c28a8c978388bb2f23d26d35c8d31269dae49da06a913e6189309f8c97d4f4ed069293b24d73350b949841aa49b81c757e9d)))))
(br 86
(k 6 11 0x49c74f91337c8a323ad3498a7d051d81a9c16713548d3226935c89d4c82cd329d13f4b93a6085c9ada651a4e3a24cb727b331264ea8df31f08fa6c3a88130d0a30527510ea498c342c65f2f7)
(br 154
(k 7 12 0x133304b91864cd1f5c8c327e8dacc4f93246c618934fccd1a69ae67a6b14e4293329d8225c46cccd35ca1c53853cb5863e43e65693027cb72b7ccb47c9331f59bdc47e360ee4dbe4a97b84caa66627da618699102b33fafc19ebf4288cafe7624abf8f8559dc61972850b65f8b32e4bf4f9571f17e5ca4df21311f57e7f4c88facd1aa3)
(k 7 10 0x152c324ab324649a9a48c24d9f334289192ae45c922518c12fcfe2fd21103619fd529916619ea909733d52bf23e33d2624649b3e0669ae4ea33c34cbf99a4c4fd86598cf518cf5fc0c4cca334d731f92c7434d7230c519197bacc9991a69ae50a17e9b0b97bb4e4af9))))
(br 86
(br 142
(k 7 10 0x89d15211b4a927e599a6b70fe6992f51838a8ca5c4c35a267524e69a553ec112559851a847fc0d8627c2d92e69a4c9d8fb3feca4ab04969f27f8813fc57d027fc9606c399a74698d36094b49ca5bfca788b485ff3306fa784c91ac725dff3d81a9c24d824e946274c10b927666d37f85bcf6071f)
(br 124
(k 6 8 0x23eb328c6385bcf606a71223f94623e9f5c93307f408df0361a740b69d498a55191f1469f14a7f59883cb53b0fe49cdf030fea361889d0c2947fa5c658ef7)
(k 7 11 0x96c64b92a62625b192a449ae60e8480e4f6c730e06f714f3fe060914ea64485a6b70d3498485a6934cae63f410c31873b7b84f83fa2d4a27d6629586f75083fecaf709569add26286f72de3e31c69adc43946c311a2cc5de864c9ed8e26eff61bde0729)))
(br 128
(br 129
(k 6 10 0x60a6c27eb3548cf6098f4b16e5658263a5493897a1c84297174793b678c131e9e8fa8c29e609ac3069e9b99816d06c12747f232a8a8e7613697304a7912225664daa67ebf)
(br 99
(k 6 7 0x14b49c1ad533f1834506ba5a4e0d6a99f9b43d893b04d7570d24488b154619fd322643eb0632545532d)
(br 81
(k 7 10 0x13346ca8cbc60c9ca887f33e36609a499ab6938a6b0cb72329aafe9e2244bd9ea92d9270d667c64d32d08b5449d9793e4cca8d5d7e45c97ccc16c6bb3d5d2760a4c1ec5ba6e6a08b274d6b913abf0b727cd6c199a4f1f)
(k 7 10 0x242a91124c986126992257e2cc16e42c31864b636bf5491b09f49d2d130d68dafd827f132619720b73f1fc8f96e61ccc194931a5321feb330cbb215489f9b49f9fc53a768fccc8d8692a45bae67e5b60a2c368d22647b8f93f4cd214989dc4d862267f16c4f90e4accd820b73b26c2767d9c53f3346d7e97))))
(br 103
(k 7 12 0x975fccc60a362433347d161f695a36bf4bbfc166419262d9c44c9124ae327f5f89524f2130c8cafd2e296b9257212542567149566bf548458b74b11695106bf608b3ced1b4ad250838c88ca0e624e64a1c45b6187121c836095107f9da57195fd3c6096e5fc7d4703)
(br 143
(k 6 9 0x3043fa5c4993aa309b22d825f89d2e44eafda6ff0c12dd2a15b9ca74b7116a89124eae416d3ac15187f24cd31472b1254e92551a6d7f03)
(br 148
(k 7 10 0x296a344c4f91727d8245d7efb3fc28df67fa263fd662a47f5f9dc50a9c5198e17ea32a2306aea5b1e261a72f1a693a7c2971769afdf613f4bb04469f645d7ed32261a75b52ecac77fa4c9288bb0cb7479252567e07b34d8e95485fe1fc9728c2e85f44a56176321367fccca392a757f03)
(k 6 11 0x31cc13fc60c0c1069f05d4fae449afdf6484992cab913669afdfe28cc1125afa42c30fe2645d4ad2530d521074f8c9254dafe069d)))))))))
(br 96
(br 126
(br 82
(br 128
(br 134
(k 5 7 0x45d2f2fc9908b8baa4818ee5fae43c92f17f3322697b0d175487724d734d)
(br 129
(k 6 10 0x4dd3c5c8ca9f04759e8ba794f46d171064593735c653f4b23e1339ac7cca13e6d13e67aa6324d88cd341f4b641c74358fa32cd69ea3252ac816e9f598ea548e9191371d9989b24e2ebf)
(k 7 11 0x2e45cc545c94e2e6671f11d4c9f62ca8fca4a7c7516051d3c9e579f453e4e99c5428e9e2fe664bd171f9aaa414232a7c4d8f6953f85fa4d1f5187f14ea124d1f458932368b12f4769e951421fcca4aa7d5f1706b29f154665e1eca78698aa328b3ee4e1f661d351d89845abc8c8955fa4e2ec7)))
(br 103
(k 6 10 0x8b27cfb08dca47dc5553312361f71509f8fcd516b9464949355c91b29e5fc7427e5295988a788b41a8c5391d08b99d957241d2cbf8cc0c818fb5f91511b45cd65f0d)
(br 83
(k 7 12 0xf925622d0e89915444284f626d3f292562064bc7d36f94a84ad3f1109f8fca4267154be3e89be55b491329491b47c5092647da72b4f834c558e29f1d13627e0b1f81cc424d114593e8189f11195a6a7c913a4a2c49916c78a89f0f92c3353295a34e568b8fae42bd168192f63820e970324ca490ea14f9131425793695cbdf3191f2a591f899490f96998e932be5f0d)
(br 78
(k 7 9 0x4f89347e2e28c3eafe06266619c47d7cc642a66a23f3512f2fcfa38cb5f30d26295a6a7ca1a499314650d22e8c8bf86a4c98a3225698c757f039989aa8c28df2869dca91468ba7c8aa3a9894f5866a86a2e3eb9)
(br 73
(k 7 11 0x12afb17e2569f4a95b171034acc43e82fdf2adb285fdb45b57ea11465fab53f192064ae7e254b9698a125695116b908b5cc353240cf915a4aa7c86cbc8692a184b94fafe663fc819ed2b13e2e4ad459594a52ad38bc7c17f4931cf9508712fd7217222e32f9232c73e89f0a38b916f95691347c9fcac3e63e172bf95ccca48f95263f172621ec9fa4bed2a4cd2f12b2fd73352668bbe61b15)
(k 6 12 0x23ef917e89851caca5d3c7d9ec8b9f69f29653c9b2fe3e89be52a4ad132968fa26f956d24638794a9533114f27ca793f4d9585fcac9dc4df3192669a94b44df30d))))))
(br 74
(br 103
(k 7 11 0x4c54f459332909998a031d44422e2a2be3615f1d8087523428e029923a9791a8b13253a7e3f3513d9aa522652911665cce3a159a7c76022342290e9913d4cca42627553c143d91665c763f0327a53865c0c37a2c26cde41abe9e22ccb22a9b1364599625d733d99be415315468b90fa44a048da666a0ba8907da7cbb3d888af2ae9f93d99c7df30d)
(br 76
(br 128
(k 6 8 0x2b30315981c7ca2c5c27c99cbcbf0d7598f8555662f3516e4995e16e873b9361d45095e7f0f6935f849afc439deb31d)
(k 7 12 0x3fe07311a62aef99e8af1bcd3958732bcd34d91d2aef915e9b1ed7e2533d25686d151d057c16562be6a24cbf4a50517f1d81cc440c4997f2b989699a95722f698e92b22e22b944c7c2568da07292361467b2249b818939a70595c7e6240d1f86894a232b40c5044994257cbc9f95a07050faac91f46e633511347cd33ebe67aa7))
(br 91
(k 7 11 0x23e890fba4849a7d0398853917031039895e9f3aca43ac4429d3f0514f4588ac45293c87dc550d40453e5331548599034d9bd173ed121126f3ec8b5ca34989318a853c0e5245ca71728b8f86b44c94ab27580c741371f9989b8b9151338ac7d162054ef9)
(k 7 13 0x1350659272b8aca511202acc748ebe41cd26b923e8e8aa5ca361272947d1d2e6564551f405361354ae931523a88ab31f23b010931565680ca4b922c5c4753194893a4d331f30d23a8bcae2a11ab9172f9137178f88bca48bc76026f1154063a2e6221d444974814445262e9394bec024cad26733a9031333f98ecb24c11f9e9cd2665b4d02a7))))
(br 86
(br 97
(k 5 7 0x1492048d444226a946b2c21d5232d027ca0a9d0cb3a90324e81b2d02a7)
(k 7 11 0x4ba4d1b4512b888889f2a79984dd495197e9308765926a794843b2ca2c5ca726e8999634d4f1d27a45e27110de4594ef98f9d424e622e63e40cf953c1420a71499114a432e62888cb44e3aa91fe4ae234922249be4ea4f42e67b11141a4952ff12e4587151a4d1a46549095c665282d1424ca79495982cc47c912564a92569398c750315))
(br 78
(br 130
(k 6 10 0x32c9fc7d6613253c7e07311f2a108fa7a9f9589fc7d3d4c60612b4fc5453d164fc7e6a4551f0a705bdad4f93a7e8b8fcf5f2b9)
(br 154
(k 7 11 0x23f3d0ff2fc65a7e665862a13ea32fc4cd5440d321468b1174f147337ccf63eb905382fe56b94cc0e3e23eb950481942a7142c38d8b98acc430c9f9781d6b34f28cbf818a91969f8a8bf196349725395999a7c5197e998f85f9471f14fa589f5189f5fc0e2f010554c532206c30935f89724d032fcaa995c85ccac51a9e99c7df30d)
(k 6 10 0x7d2863b55549f275030e3b3140552126b913f29958b9153018ba1a0c324cfb190cf24cfb0d17e4f8a16188b5b9594f51749ae5f315)))
(br 103
(k 7 10 0x4cc0449a3e49d1f80ae411547cfb3580830c8b97cd572a927a828a324e2e4a399c5632f923240446d733d9a8b982c0c9aa2a4555e4557206545aa44c88dac715459f6af9784c66a651f23e53641c55470d)
(k 7 11 0x2a48bd1422e9f9789f2cd4f4ce7b3520659c1443435cf66a4647d4f4ea82a4c226a93e889aa4f920a89a7d4245cb31f6a90a0cf6922e61a5490d8ba7d124c5191f426a894f9665c9f33d0a3449725bc35271522e54a3a44cb323e4bd5e49c5d0da28a98a8b322e9f4f40d6c35495f2f0a92093644917264a932a8e6b01))))))
(br 130
(br 134
(br 97
(k 5 8 0x65a0656a9c11a52d3e3697c04378a59fa5e11a0ff3952d444493b4e94b358dbdc46845ae54acf)
(br 83
(k 6 10 0x202993e489236b72563c9f244b4c588f2448b74c8f77ca6c27cfe4d86969869c7d035ba745893669ab46988fbdc4c8cf9cc0cd33688dc0495bdc7cc7cfe1ec8b34d8ea5)
(br 76
(k 7 12 0x254691265bc7428d1225457a4c22caf28d2a894d857924819b446d57448894694a4ea8d6e2245185796e8b9fa36953fc7c59a8a4b8899798fd155e0894692aaf3f91313e57c8c52a8b1f5198e26c518feb78dc04528a515e52a54fe4c495224b9237014690111fa28bf9881ea4e3a952025155126a9536f7)
(k 7 9 0x46d0334c1f244a4d2a24d72f712a4d8b94eadc4ad5e2dd2a4eb3c528d32dd724485ca345cadc5cb4d2605ca3636b707f8d85bae63ea58088dadc7c91b5b89b20d4615f455ca348191b5b9729d0b75ca959e8b))))
(br 86
(br 124
(k 6 9 0x65a264e94a49a2c5452d3f84fd45034d86f20493136b12964ea709fbdd364f64e24f154a6262264b49393cf563091361be4e19637c5465c4cfec3)
(k 7 12 0x1fd63090fec30fe1fd8629c3f88d26c7f0932db4e12b14a82061315093578a78d8566af097ba6c619ee32d4e24c81445121274528d721028885d206b3153de13271ee53931448c329ca7b2e525153d4a43890a4f4b6f784b4d3f2b04453f2b848c37b893c4c4f865a7da72b53823440b4e570958b1c29cb90bf58c267a27b097b95750c9fb4e52212f72121b49f5398729988ff1268b29e3f03))
(br 74
(br 83
(k 7 12 0x4256226f3d2949a4ecac16e4d2767af913669a069689b34e3a13a8ecad351f29b6790323ef95ba8c1ccf746cd34f8991ef31132589272c6d657d2f24e9f2c6133d23a4f53e58b4e5613f2b0939a7094f929133598fcf448c96c7d1d4ccc6060f711649c9e6ea78939bcd344e133d7c9b44c90119623b2b4c9633d938264b19ecada6c7)
(br 132
(k 7 10 0x4f8a126a9f34e7a9308d5c8aca4d111be7b1523a28cbf2be7a296931fc9ad5ca0a6b034fbdca39571fcc78887f235272d6d349ac494a2a16249a34126b1958af2ae937cc9c7cade7b130af3fd3f40d2b468b74e8ff2db3527eb78a855e56932fc9ea65ef31)
(br 76
(k 7 13 0x7f28df21fcaf2a895dae3b3d0f61365b9a73f8ecc42bc69a066d1fc3d926c72a94f1276b8eac41551d576062c69b5789f6982365659abc24c9f95b4e8a26e59c9d1b0559ea630334cda40cb9475454b49351814b2d28a8dbc90f2b09b9564ef93fc7c46824da71d988b90c71fd961fd36af2564d4f9b1a6ea30ce57824e3b6b53cda5198eb39ebdc22cafa287f28c15e9faec7e6a07791b4d8f01)
(k 6 11 0x3e53111a69ae481adc959157c9fcc710124cff47c4690e7f9f844c7e061731f7c81e4fe5c8b9639f3154054a11d234feaf1265095ea32e423b3d4c547030b728e7a5cbe59e8b))))
(br 78
(k 7 11 0x34c84cd48e8cb84acc4750951c0c13e37c9c8f997350da3fcfd660d35396e6d24e5b89b2dd7ea381cc430cda19f091fe67b0d4630d6629cb716ec37ca842cd0327af94691511b45c7e6a22d6e698f913e8fcd424d3e8f816d171f81845c7df2b734d46b90d3ab8a5996a73f89dc7c8b30d4613261cd56701)
(br 70
(br 128
(k 4 6 0xb9aea469930c1b428d13354c986b3)
(br 92
(k 6 9 0x3dc45b3c679263dd1f4f60645445516cf9aa7c8f90922d261272b16deeb31169588b8f91513f3d7b90928a8b67be422695d7516849314adeec7)
(k 7 12 0x84cd45b867c24c351c0c57a062de124c986b3212504c3127099a8b727c990dac30be408db0981899286498da9ac24197353fb0d673d0998f9ee4a4456db099a8cf1ee67b0c2ccc77ba641665f958f733c9344eba49c33c93b6893c0cac8319f379ac2433d163dccf24d1384be67aa1)))
(k 5 9 0x949b44a51f14f3136c0c8a86d1fe3af914e6191524ea745b1c619274d58f010959ee8fbe63ab9))))))
(br 134
(br 82
(br 123
(br 97
(k 6 9 0xf925c32a0e832e4ad11a264f99a9527713233c8da2a77549f29b26a2b45c952770de9b8e84dccc26cde4fcde330308234d722e6364cc4fcde3311)
(br 83
(k 6 11 0x4ac830cb3513526a9bc463647d032be5652c52d378ea6aa6cad262049f13f1b41c648fa5e40c9ac7c4fa3e9395b4c49a3e5342493f3581a2226a99c7c99c45f29b)
(br 76
(k 6 10 0x6517f1b2a27c89d9acac4d57e465352e49595a4c8da0c18d7e498a917e631f29acad466b07d20e327b12a1551d8091d3e47ccdc9a9b)
(br 153
(k 7 11 0x7f2744eafc268bf4eb4c0792158f5734cd62b4b94d51d3e6569308eaa49a1319daa53a1e469808b29349d7ca6c2fc4ecd5192227c9952b5189acad2624d3b26b1f0d7116991108e691518ea22a9223192228fbe5367d2224463616cbf9d8f94d6560bf1dcec27cf98c9ac8ea6b2b4988ea6b2b0f9595268fa226b6989a93788ce49bc643892a13f119bbe53661)
(k 6 8 0x1533b3e47ca7418cfe2547c98cb6124f6af13a4d51124935455512e4469a7399da8c3b877349114d5528c87f515f29b)))))
(br 88
(br 140
(k 7 12 0x11f7c87988ccc578a3a7297a764b5119996df61fd868304f9264b96c6b26c87998c70be27c97699261fd373330e6ead0a340c43926c72be8e14657d1d1f087678fe2f8d35fcce221069bcce3a34c49abc9bb1c4dc838f9a663830a8cc72f849937370c6833fccdf27d08127e662147d2365166657994fe40c88a3ed33689724d8ea7)
(br 124
(k 6 10 0x5496c7f3eabc3ecc3568a59fcaf47cfaa30fa548499f51ac709529e4612b3b95a5ed313720e3e4f8be26c4aaa52e2358e47d115252b23aa4beca8abf4b3f8a2c442f8fe7d13f27c7f49a55a733)
(k 7 11 0x3b3ba6cd30a346881a9d362222dccd1f69ab4266a6a6cfa690404ee9b34cfa1f445ca78fa0225c671fe669b0c727e66d307f32adcd33911b41936083b0a232d525f625e444fe83619335448195e4dd2f4ce922bea24bcc325e5fcce774d2764dd1f17f33a4c44faa9)))
(br 103
(k 7 10 0xaf4448188b99c7491a5648c4acae0656c9513245a0c889114acac88a6e66a31462e516266974d88b30c22e3699c755228c29d5f1b4ce320ef2d15f4f0974d88345cce6b2f10351841c0c97936256568da06a34c8b920c51cad1b09a1fd2a9b9988092a3fa6df6bf)
(br 128
(k 7 12 0x1ac1dcfe63c4c5b936a32fc3f9262dc9b539e428d6eb906b9792f0d2bf99a2e45d332672f459134bd86a90b726d320a34192b4f276a593a28cc3359267726c3f8fb35afd521ac93045d3cd64997ea91465fadd731d0af5188b9dc3d9864586b1fd474fa594b14e2a6968b13345a6e5e40d1f0d6264614dccc4dc5d7f35)
(br 138
(k 7 10 0x53d3f1862fca78c8a724d732b4cc24ca78ccbc3e85f9fc9354821cfaa78c8a4a2e9325ea75ccd420c8b26c879992f2fc38cb51f5192f11926e5f333eca88bf69c5d2644c465165798e69cbd4e0fb23133a4a5b170a3abcac51df68bafc95c4cfef9)
(k 7 11 0x24c6388513e936989f45d2c25c8b4d8938ccbc4f83b8657c9fc20d729f518549f29b136459f25ccd4419575c94f191524d6324b5f22a49da2d72d3978d34dc54a0c5496e69ae57e9d15e26c8b999171725692a35a2da654413ed399cecaba7ef95f89fa2e26117190f94b9169b0bccacd64d916d3237135391b11a3e536a326ad31062dcd35cafc7cc4d3b1f))))))
(br 74
(br 88
(br 105
(k 6 9 0x16f6553d1448d527d4745051db591d089a0a3a5f498499191b48c7d8d7335bc244ad2f8491d7d94e48c65cbc8b9fe2a07d29e8b2b13784c75ee17c9f13f9196e45c81499fe66f9)
(k 7 10 0x44b1c1f4feb325c22526af11d448732bc7f4c88e926122bca2bdc4b8ff337c91b13f91c54539327cc7c4991f46e22f7093a0a3a1fe460fe2dd162333b6a6c4991d15e4ed8f454c86553899d0499c4448e8216d575153388cec4ceaaa2be4faa902dc26061f69321259c6cfe16d5eb7))
(br 76
(br 154
(k 6 9 0x133166f70b9368fe99b3c5393f6793f1065f98dee6119e2fc5796e5fb3cf79f8c6891728ea121ac9b22c2fe3a93b593345d23319315867f01)
(k 7 10 0x3dccf26a8c809ee22ca367abc1edeeb31ee247451fd5e47c8ea22f733d460f98fbdd660935fc7c2224d51b3c5ac93a096b24e3a47d3346e22f7b6a6ca08cf9884999ea31ee7f1453fbe6f280aa45fa7a4cd1b55ca291b89d049988b9f89babc75121468fa24818fe51cf54e4f4a2a831123ef913f449379ec759e29c51d5e02b7))
(br 124
(k 7 11 0x53bdc26cba3793a26c6f7b94f5f1ee9990947c4ae12f70c65ccccc23dd4f351ee4e9262054ed30d647c772bd164cdf61f645c552628cd31a645ccd3a4ccd353adc1272b5391f196959f757578af22c57952fb9f853e5e2a4af28e567d7b8970814dd7c408de418cb23e9b4ad2f352de66cf)
(br 70
(k 7 12 0x45cf7404b69a69307f23f5f8a86f7b93b34c37bdc2e63e69c5527411134486f7bc444486f5c895a4e1335067378d34586995e518fb22c44e8a892a5093f90722d27418a845cd602b70b9458892a4b99994f16f33272fb8e857ae4b711545aa4458a93ea8e82cf)
(k 6 9 0x18536f71125c9361168954b3c3de3a275a64e4890af4dc266a22a9c8a744cd59e0de26d4e4f51584cd469a060d64d8b69d99853ce4898fc756e81)))))
(br 86
(br 88
(k 7 11 0x8ebe4a2824e131509384d16be8d0cb8487d07f3ec8cf9293098aa6c4cd2329d4d8a9512ab338e8f725699d55158484ec9b8890b3705b13e8524e6e5f06b4ad0aa71264f9ee27d8ecba2c6412324cb6a6c541664688d16925349189b32d3b88a9b450a7a8c76320932fa142d8cba6c5612d3)
(k 7 10 0x89d143f8a349c5424dee1a64663e2fe66465097ba050b1d2265154e4cdef11063a9c9d14e4ce12f7428fb11ab90899fd1b098abe47c8f9538464a940a144cd0af911a3f952999199b89fccda7117b8899fc2e8de40be62ac3))
(br 154
(br 81
(k 6 11 0x234448f9234be53972450653f9014f8995f8f9296a793e5f9a65a194bf0714f96e5b8f8b7818d313eb92fd276b1a6112bf5b88940832add3355)
(k 7 10 0x55c7f132a715713f33469a6b90a72e66629cb98d8b969adc5395216d722dcb913e3fd2eaa0d344adc296f92dae67e871525c8cb22d1b34c6e136f922c4cd16cb1262668b65ae67f2f11f173335b8a934ccf26eb7408d37c849ccc7f4cafc658c3133339d8619c48facc9589f8fa9df2f7))
(br 138
(k 6 11 0xb72a45bc244f96e27e66b9065348fa8c8cb0fe5f2de12b11ee27f2d47c7bd5cfe16e6b21c3eac6662e41f47107f959373b349261f4b98fdac5bc4d46f9)
(k 7 11 0xb6add4d0d2848b31094baa68e0fe695bac42fd6e27c54b3c2e67a46c7dd5d7eb78e89734cf77c85bc247d5885b9754d1a65bac46995217ea922c9fb58b11bc5b0d64dafd6f1d0775c86b3dcbf4c9231164fdac9e8d35fade3a21c8cbddf258d96661525ba642f87baa6760b335cf513166bf5bc7424cfab10f78e8b1232f7b2be4fe85))))))
(br 138
(br 82
(br 99
(br 86
(k 5 7 0x57cc4955242bd03192e461a764588b89844cfe5b1c5f6f9)
(k 7 13 0x3f9268d12658aa43f845c1c3f9a72b949f224c3fa7cc31a489be692a10d21268d11a8eaa52b3124e146359167d9a8a6a6a7da48c31866b3ed530103fbece21c54e24c8b1fd491166191b351f645be542142499241ecc32c652a6d248118658aa446a5e3dd87352264ec9e48ca7ceedaf93ec64255a622d2b10abf26845a9c2fcf697a3a7ca4cfa2267b86f4aa4d1ab9))
(br 124
(br 140
(k 6 11 0x931ee5b0bf3dc7babcfb4508d508a5cb4ca26cc32bc632967729689a2cfa44d4b3dc27ce327569fc52e5e6184fa4c56abc4ad7f477da8c3787722cfe25a6529ead4f88b2c4a38f853a6c41a2e5f33)
(k 7 12 0xfe7d256a70b6518124b614749cace27d3fbec9986ba785b1fca30d74f097999469b2fe3e4cca313651d7ea796c4da9e5f9fdf72d11f4aca79986322c8fa267d08752cbf24e45c4cfa46d24fea10b61371f22e6647c8fd2546444a358428d2727d244594e61db44cca38b92726d4e45c7c5398713133a1ac2b6becfead11f4adee17efb0d3499ef2ba292b12f45c7e6617efb13b2b14999c7d46b9))
(br 139
(k 7 10 0x11f29c930a4a54ad2e526d30ad254f22c49354abc15a9f2a44ad268f8b12da55a62027921c9545ccc2fd420bf98a044593e092813cd255a4d5491865897ea980834e0e7dd2450cc446880d663a790b746a3aa94a9fc46c25683a34ff494a9495687d2554923ea980817da65fa4d72a3)
(br 84
(k 7 10 0x6951a2c7b946c38099480880c743fa351695067c1d724bc519eec38c89b14f34a8c28cd2c3809f40b6b10fe8b05f96d62fb4a8fb0f761d5c7da0e5fccd7226c8b12f45cccfb80cfc3ece230caf4a4f744cfa1627d22c1467f33e9216d628ebed2a13a9724c223336793e8b30c3ea8d732b)
(k 7 12 0x3f9167bd0c2fe9e7bdb4539f6d325e22349469318e9e4459a634d46b91f632834e528c8ff5d0bf998ff495088ca041fe5288d255a14e794a849a3456d24955c85f92b491ee51c043dd421c483404a732c644589d51ae66a9f)))))
(br 86
(br 88
(br 124
(k 6 11 0x25d270a74bccc978a78fa8c4b8fb46b1c5382dd26120bf49d24a732cfa29e3e24f4932c65a9cc3898a732c63a665b27696a2265cf465d85f67f19632d4e1967f31cc32a84d9267f23ea331cfb19)
(k 7 9 0x3ec26d4930c24a71f62234d53887276129f14e1fc84ac2d34a82d9fc2db4c27e568fa8e9317084cacb64b90918684cad170593ea13493f88485b3ed2546b30939a6899484ac44cb8485b2352712e3fc1c46966a6cae9228e919ff4920632c7))
(br 97
(k 7 11 0x225492a44f95d4a58e44caccacac9ff3128e4acde22dff29549d40f763d1c89a52ff44692226c728c5189d9ad8ef71ee659473fe267f54a344c5529582a66205b98aa6273f0ff2b9d827dee7fca69209f95cf4f788a046394649dee03cb2e9632cdf2b14e65946fb19632cf22dc4cfef9)
(br 124
(k 7 11 0x49d2625cff2b0c791a4e2929e9fe568b93d9994c6587b9fc65cce3e13d849fc4b8954f4ff33959bc1965ccccb9a8e3e52c49e7b33126a395849e967f1469389a2c24ea3498cb255133fbec49cfe22c9e9fe662158ea7)
(br 136
(k 6 8 0x4cd3f45c6388b9fa2e9988b1174993c1c8bc7c5c92a10e75176b2292d35f8539e4892e4afc267b2b)
(k 7 12 0xab4913152626a909398a7a898ff41d13a4c248b926b9232939a6256d34a88b56c24cde2bd174944ca725e89b2d521ac659fcf712a7b9bd231421fd96ff2928c8f744c95b6a4d1a4ac7b9173fd247b916518fe69a4c8b91644df684abd0329159038d66569593825ecb84cada64fc28df7171f632cacd56132b5484acde9519689aa51a4243f95289057cae133d136698aba6cd3ac8fb44ca754cc5031d)))))
(br 81
(k 6 10 0x80a328fdad290c38c97284834c051947ed694a7c44c892e53e27d2b2b0a12566247e0223eb75cc5c5b9862dd2a2dca18988fadd7247c40b3cc324c4fae632f9)
(br 63
(k 6 10 0xc32252911a58c2447662424b72c602a919e61a3230e0230d661ef1927a7bc0484a553f3508d6592a618f744c892553e44c9558cac2fe622c6031723eab8b124cb2409422da5518649893589f632f9)
(k 7 12 0x46a5c46bdc949018e962163093ecc34baa458cac6184c67e95aa4b327e1213e98a33098d846986b37bcd4234b75ca32187197bbe45f87d25d624bc952fcb12d91917e61c0420eb99ea320c245cfc3780a7e6a30c9f2c65620287254404b969afcb18b92b47c4a85bc7d733d0fa5cc65f333)))))
(br 82
(br 128
(br 99
(k 5 8 0x49d352e47706b5ca4e22cff4f2fc35a6b191867d8c33ecd6a9)
(br 129
(k 7 11 0x30d1707b22d3e2363d9174f539862f75909d93c6fa7bdd365f9b461a2e4c42fc5b54cec8c9065f8611f4b735a7a8c7b86b4f80b65c9aeaa9f8c8619062e495359169f29e9e0de4f92b5914f3793ef74d8549ac379324aa6d7f33)
(k 6 10 0xbf0f74d87f16d174f0f74d97f330539874b143338c88b266a35c84d82d9f54628d174f30c21ca32fd7225cff3e8ff4accd53351275188b0da4392a5f9fd4226c45cce3e27ca92555f17)))
(br 140
(br 123
(k 6 9 0xfa50913639f229c29cd616d073381d2c509374cdf22f74f0bfd4437d3ce253cce069b1134dca11463e4c749ae5320a7b4cda63c0d4e0e23e972cf28c5fa6e672b)
(k 7 13 0x3ec50815aa3a5a7d2657c5c4994ec70d645d133f8a5c5c7d94b8ba7d2653be4498a5a7d4f030ff95a2e7c849ae41f4b936a9cbf2c49ca9ea381c7c296ff3ed521168fd744194645d3e06cf1512c656639f612e51a6e9f1471f0fa5ca7412b3f9f66eb11169788758a9df21731f26a1c4dabf17252d2b38b3cb10204de3eafce227ca30b6bf5ca7458a9e0733))
(br 152
(k 7 10 0xc37bc4c569355c84ecce2e33cf747d5247ccf3dc1a6939fca52a256a5a54a712650bdd8eff06d56899bfd174a89b28c4dafe3e28cbf1525197f334e8998da8725295538153334397eb926651a559e2a43589a4e8c29b1724aa6453da64da9c25cb64d97256b0def03)
(k 7 12 0x953fe568ba071f2567f91f81b3c2b32b8198ef71fe4ce2e3dd1f8198f292524fd034ce3e4acd326deef9089b1dee3fcc70937dc5c8fc0e5229cf723e999ee47c7bc4ea27f26647d377ba6c28c8b286a896e3e89d85f2ad09f9585fc0d3a3ec6189730e67036782a52629da72b7b85fc0c8b9f2a322c5f9179594f4ad16a9116b712b81b4c7ba667f8a722c9595a5fcce076d08b4adfe8bd863eb9))))
(br 88
(k 7 10 0x45d29425191097bacc65b1c939a647e2e4b5110d34fb2d8e818cb1a6a745c53c0e321967f19625d4f191194f8a74bd55f2751334f61229aa88f74cd1731eaa818c84155461a266594f197ca145561224e69b1c639f33318e7ccf5f634d4e95)
(br 97
(k 6 7 0x8196c659fc50a8c409fe16c6f819f3330cb3a8409f2792067ccf50aa7089be41bd524ce33033a898aa489b1c998a920663031338cbe50af7)
(k 7 13 0x222d30d388b1c93c0c93be434d2a0f99ec45033c8549a73f1fe81d553b3305fc0d3d11740d2644cff5549c7da7ad308994efb8b8a78185f946937cc64ea24d270937da62d34aca427b3f8885cafc5386f29d2b3d818954cc9fc5c215169d266a77cc7c95a328889581a264ac49c0cc21a71121469a4d4e40c4a8810de4b8b6699d6aa0ead3a2cae12f7))))))))
(br 126
(br 103
(br 87
(k 6 11 0xfb9a9257ccbc9293222df63e446cde4b9f6994ec847c94e24c0de5ba6b4f06f598937ccf63e8d458851968da764b051961f2474d2b71155ba3449d1b37a65161578ecbdf695)
(br 75
(br 129
(k 6 11 0x34a2c3d9169511b3e67a14e45c7d1b82a3430e425f91a116ff2551947d258e9192a7257c89395b9fc960a9d2762fe362427746516a5)
(k 7 11 0xcb1f715116415971f1f7110b63bc6c4e84ac9d161dc8b8d845a3e30c8b8aa9429495459971d4467ea91f62562211f45a7445a560a24c9f21532119999873b13e27d119fbed1b27e4666627e368b52c8446e5e4ce7a1dc854c93317e56490ab27745c6d4a47c5292b3314b1b88c3412792893999869d9d8416d71f0534388d4accc8890a3591f8292b27458894f44accd96f9))
(br 78
(k 7 12 0xcb13e6187b1bd671b11f7c86547d321a51f52852c850d3e48f9f73f2429aa1a8fc6d0e2dd3f23ef94a8cb1964fa422253d7ca369fc7e0a8b21a8c883242a52348dafe6a1338c93f92d2d212548dafe3a0619963a2c2909964a8cd2c4392a8324a6190e5b2fdf209ea6a5b13e834594f1f12765a9652d0624e9fd7c9fd2cb65fc960b03)
(k 7 12 0xcb2965f8f211a6b32c29cc38ed2cbf338a52347d13e43b0cb70314a46826a73a5a35871b10e454f28884396c6f7c853e0244c748abe52a26b6526b0109a9f28cced1f43c5447e6a27e6b49cbc0cb358091d3e62a95468348cb010fa2986927e513b90d4d52f29f270299a45146cfcd62553f484cb1523a88a254a8b))))
(br 83
(br 82
(k 7 10 0x8b14b358f652c82a351613e4f41c0c95a0628f0147c51e3e4bd5986c6c869432be3ca4e43331058f9057fc0d1697097aad2b7c94f10d466928acbc1a6424860b1f45b4c0d713a8882cad2f698499ac53e5705458429ac7d89340cf67922e02c7)
(br 70
(k 7 10 0x22a8f8d32be2e638b73fe071d1166392e4551b47c3fd67039e8d343cd48192b6391f4ad1b59a2a2bcc789c448f8938a84e916699ae7a23e4fa2cc72be26f9047e36972bd6646c45c7e06638af34c93a571515e29f2745c7df305)
(k 7 10 0x34e566f2b437a74b710a8f92f69aac4b8b74488b256c78a822516b78ea0a22c69b0c49d1669aadf222cf91f2c31163e6069f4e9a43e52e6395e12eb33e437abc329f22b627e627c9966a1667cc7e0b034e8a31f2d3146c715e618af7ca0228c5193a57c745195ef98facd0a99)))
(br 78
(br 124
(br 143
(k 7 11 0x20c6f13c5b2fc9717e8ba66a32665794653e56495173da7cb710325ca3358414deaf28c973d90510321ca3146bfa8ad33595a6451913415030b641a8d4a26b3d0fb0514b5113532a0a52d653e4dc8d09529e9ea669f9aed65b0954169e999bd6e8b)
(k 6 9 0x4ac8b27725257171134ad4228cd308b69cac1a4a5478de4fc9e76c309f4988cb0c9327eae0a54fc667617c5ba3c494ba4994a295162571d14b192da7e0733))
(br 82
(br 143
(k 6 12 0x7baca8c41afc15b3da0c27afc5b43546772a48189ac744d69e7b51acc2d87b4b81ae675322e99d444d5074f2665b51a7c89952484a39a90d0b79c93e654645dd474fac89f4860a8b)
(k 7 11 0xb30a6aa6563ed2590a6a0d3a7d661a2cc30d3e970c3a3a2c8693ea3808a91164fa332129e8c8a33bc36673b16622afb17e434bb3322a99a8d3e25f0d27c8c9254650d8ad9516932a24c6969085b262a89ad7e9a94f2fc5f93f19ac836d445189f9091d45d7f3513726f194fa9e4cc27c5cc35fd660303))
(br 76
(k 7 12 0x99c0cb323e2fe066d12640e67210b38f841a8c1acdabf81c945f96e4b93347d1659a14579462fd2e28c20d12bf17e9711f30d2e4c546262a330d7e6d81880cfc9340c2dca398a7f1f45835c0c81ccc9295f2fca797f2b98a7f1f4f8909870345c8d87b27e4220d471f59cd44c5162af314f94f14fb4cf56622c4ba7e9f2ce4305)
(k 7 12 0x4aa4cabab625cbf9fcd4a934c16c972fe7f1f1252566225f252145fab7352552f3312b48480a3f354593147d2b998a7cd5f647e2f1508b4489fa2e3e25422d2a6d26ea59f63797e899993526a90cccfb45e2ab71034cd1f92898aa449cad178a88b2cc45a7cc305791b8f9753f2f13f458cb22d3e22d031ac4ba2b3361a1e6a8d11f4592b04d6d2972cea69f93f2549fcd69f1f4f89f2cd8705))))
(br 128
(br 82
(k 7 10 0x17f031f6a7a1a49e6a117358f91d81a8c81b1c638428d28b0ee9729e9793ea39d88b09f2fe669724219c8b9aa8e3e27c9709f8b986c723ea783f4fa8c51986bf819ac1a46527d16434a91f69f40d2e117214345fc5c8f97f032a245a7d460f71711da59033dc944fa2d8e93)
(k 7 12 0xa9116ab18e5195e47d5634c895b8d31a66395e3993f151ec8949a542bcbf8198e47d3f2bd6615e5fc0c2fcf6c72068fcc42790e3590331d7f3f0af8ba3eb39a9312ccc71664bd12af1173db4c9896624d8e2255e2069f9ada71d4aa642be3a25cd32be6a1525bc744590324a4c9f73f13e8b4b88faada7353584baa457c5d0308957a5413f3d3589fb4caf4acd5268d))
(br 73
(br 138
(br 82
(k 6 8 0x23e7fa7e671f24fd524fc794588b2fc3d9e53e970fb157173389fa895f1ff4b0be4fc9d16a324a3fc51a7d16c70bf95833a8d2a21a971638f9fe67459250bf95c5d8ed3)
(k 7 11 0xa931c9f13e9589f7dc447d93345cfb13f2b8ea550512e51a4a0d6ab4ae2e2aca32bcd225ca32bc439468ea0a8b56822a2ca325e8bb4c4ae2eaf4abe413e970aac734c7f92f4f53e8b358f231c7dabc578be3d966297618ea2223f612bdf28b4a92b27e69c7e0a8d))
(br 82
(k 6 10 0x27e4e27e7e8b1160ab7c9dc1ad2b9fa7c9989f9fa2cc2434f927e81a2c5fa7ea2970c217f253c8651845de92894589f3e47cab25fc0ea2a324a8b84acce9f9855122516d3)
(k 7 12 0xa91129509fabcd38b889255171104fa5cd322cd645c45cd65e22e2634caf1119ea2d2a8d11628cb34291d2cc894fc5991d44abcd34aa648193f4f8af59857a54b34c9032cd312ca4f9133f45c1481827cfa4ccfc469353e90b514b84c8c2952147d10b515189ec95050d682a340d7334feaa26755565514b85b2ad468524e9f861225469545892a0a8d24a8525655d259e95555d1744a555ef9)))
(br 143
(k 7 11 0x4450515e45be445c8b88a0a25ca30ad518514aa2d177caac256221460a1465692a8b7cadc2a432d2e57a7cfa34c44d56af8ba342dc89a42828e51640c9ac6c8ea6a7c9353e4c333099be6a31708eaa4722a5170b667bba2d4628c1ca2282a2da6a515a1f2b34293358c8b2231b0ce8d916a51165bcbf8da15462428b16e5f94682a55a61f3052cc45ab49094345966850e65594345a555e99)
(k 7 13 0x1218898e2bd054452a2556e45d3e6913f34c8b51d11116699be664450d8b9334f9335bbe44463632cfb4b8ab69888bed8e45cfb57a3488886c6c8dccc95c5c4fbed46255a628c42b4c95c5c69bed8e51d330a3999dc286693e68e46531526673b44516a5)))))))
(br 130
(br 105
(br 99
(k 7 11 0x88cad1a256a752c5422d5a41d3225e6b11e4354649cec4394e5181beaf1d235272b03089a6f17e5688a2d4af74042965e9193d126cb83a0220e91885529f44b89742ab49fa5e919fe1ed264eccb7b923a3a364a0a746c55230952362a0e6bf4bd1c4c90a2bd1a9306b4b8a74987d43a9656b1)
(br 74
(k 7 14 0x4594195a8c4fe8240e4a5b14a3dc841455a4688b2de82504a348532890de45a7424d163e4b64ad4690c541a64a4753213f55c7e1b010773e52b51826a2c07d2669f2b8f8f99da8d4a0ea49aae450fa46a1c47a3ea3244a091d3496c24e5e8fc3441c89a0c841bd0a6586f49be556f70f94e9222b64210a918af49cae122140f69d92c84913e91d126af48532b1)
(br 69
(k 7 11 0x4450314a2d946257111969d09352ab64315032e8649c85320eac32429956931434f9469314941d451a764af92430d444a2a430352bdc7fa1b01242435215b93212f2120690a7eb74e9034689f8752268b0d0ce569323489d3dc854b1f)
(k 7 9 0xad186f7126448af9191f4b892a5d5ab1125488f747e429d04991aab8f87d495ee274489462be46499f562404f761c349fa4e48525a3a2a2aca37b89fa8e7bc949e84b7ba653a126b112b12e4ad473b7b8858aa94c6f9))))
(br 91
(br 81
(k 6 9 0x8da65091f28b06745a248ec542bc86c6d32475170108b8f90d80962a50f93b884a4c8d9331f4f91f5988dcf51f81903206ff0f99b8a53e49f2dc7d169d)
(k 7 10 0x1671b23e0eeb34891f33c67c24c32dc0c3e64e8d8f946d3f8f8931f28d85b9fc7c4959e8fc0d22404cf47c33cea5296c6f90a2c6788dc051f33e1a2ac46b2df22969309d8fb2d3e16c424b69312144a2a80aac2d921a3a2a1be3e67b2d2a0e2f915a891f290c550121a48a425141c5f29146b3d16af))
(br 70
(br 99
(k 7 12 0x2cc3c9ecaf22c4fe4a97a5629e4627eb37f92529d0949853a1293938a742411e9391c949f85b57a132b0f99287b24e5727a3ac457a126181c53e8b4252644c8495e45cad4f151318aa3a3e449c1ca52ce4a2ce46f7)
(br 72
(br 124
(k 6 9 0x22d03049c25625399e970de918a6c9d26f70cf3d9561ed6633d162e88b3787b2766327c38a2d26af)
(k 7 12 0x22a930934b89357cd424c9fbfd354591f29c80a6a6b080963254267e7ba4d2e29c2ea46cf107a483dcf51595a4c53822e2a7129e7b1759f3557acc46d66918495feb3588b32da27e7a597b859a64a71fe49a2e3e48c9a84bcd63691cac45c7c57d2657dfe9193d0ee7fa766b2567c0c5391f4e91f22c8fabe021270129cb140c4f91f59bdc2c4f659abc81a3e57a2ebf0d))
(br 87
(k 7 12 0xb107c92a9927d123e5631f12a4fa4cf71963e4de4ae12cf135868cb2ac934f867b2c2fcad6648c679ef2b7c8a70f293071498decf4589351c86c041269f2ccfa43455d8cb34c89345c7c48d2a4c52381a1a49df25989345bdc2ccf66588ea3e9345b3c93451f24f8cf254f92ccfa12b4f87b59a4c6f9289308a99f2b49a7c4d59eb3093898932c4f715749b3e56f98484aa8a930de4984f6d2559ab3d165b)
(br 75
(k 7 11 0x4cc7cb113e84a4c65b3c4f93f59a06207097c827e2a5763e9329c95b3d1630c8faac2cc957bb2c47d5661ac42ad2b8491f27d1693052cad16cf24d144fa8a27e021667bc2440d0d7bb0d121feb31ee404f79291684a7d261670921a59b0d622568b3e44ad269f6784ed1f9facc47d3f351968fc347b88b8fbe461d5d3a5b)
(k 5 9 0x3b926b323e2be937ba7c50d279591f7c93f8693b32c9fc7e6a8b40c40c7cc9c81cd53f57)))))
(br 147
(br 78
(br 56
(k 7 10 0x13f2b13e67c0c8a84c94ab327e3f350c312534b3d161bc4b8df1f2944ae4acf30d6645495bdd1f09367a3f254fc8444d3e0b651cad3109f4994b257b8a52ae9f8f8599ec499665b06f24cb648a2d9ef9)
(k 7 11 0x1264550147e6a9f0932c8959591f9aacd0324a27cc333e9a33c928ba9f30c999ebe432c80974994fd5c24c8f95f354f8991747b5993119f251864f8831ed9e91cf6061862bd333d19e6193e19e7bd2d4d49c95f29114a4fa824058610637acc2cd26b10dec323e9f29465b3e4a13b32dee4accb67c969b21))
(br 86
(k 6 8 0x31c458579169f8f88b24a9f7bc8457893458af28dee2aca58abe47c82152e9318e4ad2f475889531c5296261c8457be62a0b69512652c0c4b94a4f963210a545be63e63)
(k 7 11 0x33ca2ac5150b133d45162910935896d5e51cf4908b6264b133c16e569357891a648aa4d471d22a6789328ec7588af1265896c4f99e58a442652624d62c79e954454fa4051f121255ee8acae3a3dd1f22a7bd344adee808f98fc7546117154058ea5)))
(k 7 10 0x40d1533cf72bc7b95e7c916ad13f3dd57246ba8185b22df23dc67c0c2655e1331f81861b2deeb323e6191f40d9e8b90a748089ea028aabd2622c65916af67861b3d154041f48b44a2a80a8c80b1d4a46c28e072543422e424363747262528a32bd074c53f1514619f1b86851a6606146a52069fa36995993f33d164fc379554fd3240d4e16e9f574fc7d3b35)))))
(br 134
(br 82
(br 105
(br 143
(k 6 10 0x25c95a9c4947d45d46951465592e4bc4993b1d234dea912b41d159a89fa14ad137a9a7e9dc45ee1d489908ae8a32f9846b15a9589ba769fab6ba930a39ca745692195a9eb28b)
(br 123
(k 7 11 0x1572b0df3329c22c5fc766622e5e2fc6f29e569307d5192617ea317e93258f923a7cafc92b1cb66185753f2f86f47cac7ca24258deac926ad45cec90a4a2fc23c8ba7cac3e98645cfe3b030bf9d95f1173f2fe6711)
(k 7 11 0x11f4f2fcb105b55d7e45863cbd4e30c9725e6314e2fd2e43b1d62850972fd63110de4783e53baaa931941cad9797e9324648e7e2c4bf998accaca7a5f5b0693e4b1a7a5f339d93317f170878395a3e57f3f152639164cc8b9dcbd2715)))
(br 99
(k 7 9 0x48446526790ce4ccf21273311f5146ac48ba46958c39d85897e8511a5fa4e7e2569da5f191268d45c5451a5e5f8fb1ac9354c044ad2627ca761915223514585f9ac959bcc3548b32669322c2fd2681cae32f7)
(br 81
(k 7 12 0x9d23617f514995122cbf8088d92e5fa162a6311b3189f25663276660ee4fa748d916470ce22f2b3c88945a36638f9333ec3b96646d3e23e97a4d16471f622e6653d1f4be36638a8c34cc4ccee2663757454309324f87d0b68b17e9931cadef190f922e3e0bf359a60213e8b4988e9f3334bc1ad7f3b4ac9dc54aea2c214895fb0deea917e27d6253c81aaebf8089f2fe2a2ae8d93a9922e3eb7)
(br 75
(k 7 11 0x43d6429e3641e672f19e99afc11b3bb0d6233c22d5b3326735979154048b30c6194f518983bb0c8b15b1529c494ee1ac9e8a94e19e8b24e57517ba3422d9e2428b8f92f47c90a9c7d986b112145b3e362ab152aa9d4844e926bf0ee8dac66630c4cceeab25e28b6b9b91f5951199a2ca2a072b7bc6445a02206c34e91d56434d35110bf3e897a431b4aceec36786b4ac95c948b3ed26a9)
(br 84
(k 7 12 0x1acc30ab2fcc3a68d7011865fccc3ec7ccf0bf8099e2ccfa27cbf61c0c819258f91f0b6cf40e8a30d255344ad9f11908438932764aa6d2c358852782accf1f8acbc256839a69a226232199a2c5f899cad262224ac4f7cccd560d6bf106b30678fa22ab3e8ab09e88a0d86534a69657ca15112b292a9a88c8516f7)
(k 6 10 0x5bacc618c32cc931865b8cbdc594b790827ca7419c4539868d186b73684cd3e71234b730cb7030b61b5334691323e564692dc856e8b))))))
(br 74
(br 105
(k 7 9 0x15a7523f013dc809334e9233aadca0a6a2256e2bc3dc745595b4149a3453eca2dc95a669789ecce7e938a88527e97a4deef91f625c5592f592e88fa5c31a3eaf9191f17c4e9074550abf10a2570945cceaf499230d71722a99bed6eb1)
(br 91
(k 6 8 0xcf27465933032023e62a6782d9a4f94ea2c2753e4557e1f28b2ae45a36998fa8c51d0627b232d9174f490a260241c5893af923645d5645a263e11234be4418b6b18a88b10645c859eaf)
(k 7 10 0x57c0451a6457a4c57b3c80912679621674119e80cd433e6a3ed275715a9a9121f689455265896d5e16649bdc4b92619d1e57ac58e8d125a08a0c0437926f78e849bddf22241d48999bde221f4888da6f22224a2d9ea9)))
(br 78
(br 154
(br 81
(k 5 7 0x23e8aa7c9913347d3e8315e8f93347df23e4775fadc7c986d3)
(k 7 13 0x4ba64429862444592e4fccd328d236b708b5bb4c4c88fda44bd5c8f92665ccd1a69865a3624c46932cb99a5c152fb4959eaf34cbb2f0cf30cb6132458cb40d873f2ae8f90325c8b679865b23647e069120625d1622c9ea5d9620f0323295a0ecb61ccd1a40c8b0cb30e064596d6e404978db1529e61ccda68715240d6e40d330da7cadda6bf))
(br 91
(k 7 14 0x2668fc7445b3c146bf4c89f97e1269f0bf34e7e772fccc9988b9fc7e3a0b67758890a2d9f6506f599161970334c1acde469f28b99859cf422d9e59c74b13e4b61e45b2fd468512128d3253d1329ea3081a3e6d9999ebf8e849a7c22849a45334697e48ccf2d89994da6770a316ceeb35893f47c8fccdf3250f2166859ea2624c51acc2140b690cfd33b2a8325229dd621a657c8d1f2ae8fccdf315)
(br 105
(k 4 8 0x3e50324a12557c8c14665a764592a4ceeb1)
(k 7 11 0x4ccf74f99e7511e42aaa992c47b84fa4e664283de9b2b4bd338abe424d9e48c81b0c9311649b3cea25caf3dc30c937bccdf2a90a722cafa39032be461ee711eecf4983dd26cf30c22cbe4b849a2d9f33428cf2271f126f71031631f3dcdb7b20624d5e1bc32cb383a4dee911238fa0648d074ad963e4b149cce4a2af511662cd274d11647c42a4b4713f2307983a4cb624d23411ee2c491578b149be62a8d))))
(br 88
(k 6 10 0x2151e23ea2c70f2454ee4f88d8f28512715318554da3ecc6854b947247333dc3deb291c558f192dc4b84b9273f126bf0a324cfa8bc7cee29c12c7b42a5d8ed3)
(br 138
(k 6 9 0x14715f2315eb718e57a9c579a634cd6931963a895a666f6192648cab266c308b4ce3e938c8f712e5789dc7dee934696ef9)
(k 7 11 0x444f9234d31f2469a6ab1a63e516b72644fc46d452e518f911346a5c3590e54cfd160a92ec7422e268d2648caa2f957845c451d69a4c49a06578af34e3e34c9731caf4693211642a268d18e579a67588822d0b337ca9c4588b29d8e44493126af1f2a392588b1ea2097a56af3ac744ce0f110c342be63215192a34498f9619d55223e22e7e61c45a6f7))))))
(br 138
(br 82
(br 99
(br 105
(k 6 11 0x891c458d349a9f23e5624c44794645cacf97b8a729a43ac6928511d4596253a84839257c9254ad0746a3a9311a5f88b5687ba2e0e1133f4ec58913337d93f2fe5711)
(k 7 13 0x7d46449aa4539268d028d865b44947588c34ac4ad627b2193b1f285444d610a6b1627b538519f48d49d444b91a2c56612eb16182fce2429f5273f202838a37d835d347dc74ad0d6a79387f93e6b21c49d74438d74d112ad8c8429ac9529d1a8b04ad1a939292b53911214aea358650d2f4acaea227ca3516f7))
(br 81
(br 124
(k 6 9 0x34c8b276f7112576a2225162fda624b3b7b9f419c8b34cf79593b4ce3f1d127459eead1173ece24ee4a9d)
(k 7 14 0x22223ad32a49f998f715a40507a6a3a88ccc8c89347d11699ef5d458892228b2229f6188e9114a98c8b27df7211664a838c754d4453e27c45bdc4f9ef4d8c91f4448ea55a613e61d34889267bc75532b0fb699590d395d369234e3e49d3388c5c4bcc308b49a7cfa08b9f6a2698aed85171f4c422cd349bed018e838a7d3b35))
(br 105
(k 7 11 0x1b52f222872b23dca10f693a69614ae3a56895ddcad1ecc3476232126a4ed1f8ea4a22c9356a54224f79d8bf2ac92a5c5ba2e3e1ee8d0f795c75260c390bdcbf88aa4444939fa5e5253ba797e4ec9d9b46325e8b8c88f1133f53cbf7d8a289da23213e91136db424e7688c7492a7656f9)
(br 75
(k 7 11 0xb2c6467a3a22256a9eca222a723c9c5398653632f7045b3e6a46a542b4718ea9a8892b3ecad4664217e930fb38a766a9f1ee22cc34e82d921928933b47d110ee88b0d9e1c5251f69f2571d23526a924a2745f95a937d88d1f71d1867da4a9d09f4994ead9388729cb112610e9345ab42c64a9d9989faac89a4a56a328b4adeef9)
(k 7 11 0xb72b598c32ce4248436c946196df2f71f23695d4d4f99987cc9485276b790a2c5998630cb62cc55becc3ab8ab30e664ad353e424a6b33d1b270cf27cfa24ccf4690119e7d12667a367f4525e4a91119c1ac8267a144943ccc10b3b4463a1126f20c4493e5b4ec85161272b30c55a4a619b4558934e8fa2749dd75161168561c85eea9)))))
(br 86
(br 88
(k 6 8 0xb725c4bb4c5b91124d19518934652e9f1265b824c5b8498d4624c8498c126fb2ac64539268d4bbe42d99632e4625c8496e224ec48df28532e3229c3ee22c332d1a2225250aa325da6c7)
(br 124
(k 7 11 0xcb197231ee3dd53110959994e7b946ab0c728d120df277b93ac309d2bca39389f22e32195529304ac9d334595eb70a32bc49a7437b0cab938f730ca3a4618d26a32be3232c6585b88a2c7b946930459be7665b0d5275093459ee32c9e9973329c48bdc4fa5e899ee934b87b92a932455e0de45b2d8e8d)
(k 7 11 0x4f87dc85272711f49b4c4588b658a3498959bcff61aa447e2e2768b34caf90adc07b2a8db216998e5488b242a95b8a32dc5190e16d1628d26a94fc4425622126952be2e25c7f85b4994430c8b5b9132552624c878bd0511548ff5047bc458e8d)))
(br 124
(br 146
(k 7 10 0xcf0c333e433b12e51c7c2be325491a2bd3b6992c99a4e7b93e152938bf699ef3b619bc469a63dca32bd3f2307bc85523de3205ba59ac27cb646ac64e519a6931464cd171f62dc9c6997f3f4995e133afa2e3eb7)
(k 7 13 0x8d34c45adc5199e4fd334ac95cd5865ba845b8b7ab93f90946af0bfa789f30cb124c57a346192647aa4d39586f162932a48d2de2630c8b1f6af8cd34146af4ee568985fcfc7ba269fd863e23d138c895bdc49afd9e3ec57917131171f5b9c467986468a369891c7d6e1167dadca7b0e3285))
(k 7 12 0x26a9f0b6215864fc7bcad9ea934c458da99a6a47e2e2768b13efb90adc5987da4d52699233fc7dc9c7dcd53e16ca31173f09d9973380a272145c5864228e2efb5b9a4368899ee91a0889a4a99d05522a44f96c6d95848d052f8b89f10a4fcf4698b0cfd86214cb4584bb2d3e879aa3490a2e2151719721698d345d6e4846594d49c9c8f849abca390add3e126f710a9712e8d2dd66b1))))
(br 142
(br 82
(br 123
(br 105
(k 6 11 0x48445b1c549197c98f1114e27e6b16c8b56820c932dced7e8fa322fd4b4ec8b9884b93f43c9435a6410e6d358c6a722e5703)
(br 84
(k 6 10 0x63a56930f94ae66ab088a07335f93f5984fccd1b4ac449515f8ca95ced4647c9fc45567d11140c9242888d764218c4999c3a89b5d51a2c89898bfd0a1349ba2622494458a32157e4bcc606c3)
(k 7 9 0x1ae4a574929b6a3033e4819f29d226959664953161889a575145b1c495f251813ead4bc9418c7cd4499a7f594bcae060a331c0c9dc86032713a4594623ea3598a7a8c8b1660c2a3959166d818428da6b0a5c4eba88a2c81cad8e514184ee95a8cc71331666196e969d0a8c449d99a9626e99c4503a2a2df319)))
(br 128
(k 7 12 0x36a428b0b62a32536a430316648516b70d667a662ccc34cd219d89fa433b47c112a7cfcb690a15162ccc322c929865b24a61afe06a92660bb3324b3f5484ccba9f22c24cbaa99088d2a519186bf81a5c8f97b2dc24c7f27908a915259d448b0b69d9a8464ba9f2fc45c7c3c9352d97e175534f81a8c4589ad2c4598ca94983d9f663126a9ab87b14b35aa606c7)
(br 103
(k 6 9 0x909259fa36256567f91b7da5c47dfe48490aa6228b12b90883369164cc90a2cc31625fc94b624cc322d2e21d334942da428b1164bb0d5303)
(br 143
(k 6 10 0x1624ea7ca927e99be425ef9999139fa2c539625485f9b45b4e917031fe3fe565462e2a24eccdf21332b07d959e416cbf9a9f25ba74545f28b81a8c7f895afe06d3)
(k 7 11 0x4e9a69355d3b08b34d26274a931eae0975491625d3e9d9dbec28c8b31c63b4ca9498a931c63beeaeff0c734e423e47ca8cd31f610a9724c8769b1d63110518b7250b719588ff11a54d3cbf2960b69f09f2db0ca3a785b2dc30cb6a95fc941ac5b22d1e22c564a9a796d3e16d7f191fe4fabe27cb627d2e30ca95fcad3b03)))))
(br 123
(k 7 12 0x9f12648d3f0309d92be44c44fc8c6d818996387510332cda4ec946195649a15f31912a8185b7c8aeaa3032baf92149512a24e07454b88532c8b63a34446424458e264c31214ba4e06d31165449d9286b0d6931268b3a842a241968b1168537be586a9)
(br 143
(k 6 10 0x9f9ff2b45c5497e1168d9e96e2749512e699b449afd3225c9d14e4bb4d630305b4988524a449333f4b94624d2740c10a934392b33126a3458a357892a7c45aa445add3af9)
(k 7 11 0x16e49c0c9092a7c89381a5c90919819f2a305f9fe9781b4c424f98c88f25d1a2064a90a9769b1c4458e49caf7c89f0af34e474f18e4bbfe06a72127f9f25952618e909f26d24c7ca162212e6b22e063e51912a4fd097c91981a5c81a2242996c70772152e25d2ad3588973ecf912b499f3574eccb1264f89f54845994bf0b19f9f25b5bc0d3b33))))
(br 88
(k 7 11 0x40c4f85b49c9c1f25b81adc938934653e09399c6447cf627d27277c94313e9381a5c49a067c831c0cf98ca8c127079091f8b83ba4ca723e3fd1f358adbfd1f3da5e06d314a8885b3ec97a393b0f2a89ef112667bc0c3d8f2a89ee8532e3211ea52067f8a78891742484a7f11a39eccb4688529c42a063fc428f6bf88a5da6c7)
(br 123
(k 7 10 0x2a457996c713231d1a61863c648d2669da7e45aa53e2ac8d18e54a7ceb111338c842a4ca39395215e9313e4c94e2da8b49c64999226394e2bd268d9e842a8c46b1c24d1145986a93a82073b9389f8c9529330d3af9)
(k 7 10 0x24307095485330322e90c444b89728e4e8189ea5e7e16e44d1b3d146754592757be4909218185bc1d194ec4f96f03089a7e4e22d522268b5bc7df29d2064c94a20663cf62249d3324c22e671104ec4e4f1f1232de7b032bdf2a7)))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1.H2 :=
  fun r h108 hp hmid e1 e2 e3 e4 h3 h15 =>
    OMA.W315FirstRed.closed_to 120 (by decide) [107, 121] [106, 100] (by decide) OMA.W315FirstRed.r_bits120 OMA.W315FirstRed.b_bits120
      OMA.W315FirstRed.closed120 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e4)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e2
        · exact e3) h3 h15
