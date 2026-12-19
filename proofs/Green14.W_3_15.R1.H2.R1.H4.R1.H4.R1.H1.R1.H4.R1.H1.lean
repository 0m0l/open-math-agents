import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H4.R1.H4.R1.H1.R1.H4.R1.H1`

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

def rootR120 : Nat := 0x1000020000000000000000000000000
def rootB120 : Nat := 0x2000000000000000000000000fffa00000000000000000000000000

lemma r_bits120 : ∀ x : Fin 218, Bit rootR120 x.val → x.val = 120 ∨ x.val ∈ ([101] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits120 : ∀ x : Fin 218, Bit rootB120 x.val → (108 ≤ x.val ∧ x.val < 120) ∨ x.val = 217 ∨ x.val ∈ ([107, 105] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed120 : ClosedState 218 (rootR120, rootB120) :=
(br 127
(br 99
(br 68
(br 121
(br 123
(k 5 7 0x56a3b0114229cfe14f0f4698a2349154c942b4a796a62628a71fd5313)
(br 128
(k 6 9 0x2d44555a7124a2b48316e5e525359184ccfe267f0871fd425a88ecfc9e9556242449ad4b36687956c9c475621671d4c85d0ab1d508a10f284a1d5b19)
(br 138
(k 7 11 0x96c64c510e4888cac5162b6125913e56854576872fd3249443c65626d122a922644c5dbed0e4256212648c4cb154cfc98a7a2857e10e2ecf5f6426333510e2eca12a422cdead898ad5f83ea1c3e96d6349)
(k 7 10 0x2d4951fa8c91d0ab19b191996afc3f6325248ea267f1492ac64fd9eac43f62625b552ccfb4c6324c41f65e2648d66c942fd32548fb58c66a24b43ee3b5121e8ecd4fd26221d66255494d5f7199eaec4b6268c8b32c443ab47d9293d41d130b346a7a56c645163289cb5f62b612c5))))
(br 76
(br 102
(k 7 9 0x7ba3e47e4e256aac752d85ab447cfb8e81557656c7df33d16220c9f1070748e3e0552356a832b5ee40c2acd4308b22aa3577250558588b4fe8e2d4b14193e4f44b5f31f14f0b568ad51ca8a5a84c7c9186d5c495a98a3aa72d7c97351c559abed7719)
(br 86
(k 5 9 0x1622346f4a90b7b9cc2d4fe1cc63368968bb42e7e5352d4f5f2fb262bf20caa87)
(br 62
(k 5 6 0x27d0a27d46bf0fe4947527caab10fe1feba368b12fcaabb)
(k 7 12 0x5d96a7316a7f17e2fcf75aa6c2edee106b5439625f9544d81fcbb9aad4d22d6621d459a0c5897e43aecaa1d4832ee5a02dcc5769b8e9342c93e3ec7dc757628c9f0aa87226b309f2aac4b62cc43a16b1378f721caeac56a2029898c31a1ca18adc755d8f85dd4c930c6a315d0b753969ef1398a6d7e6d05525b315d8516324fe6296aed2a4b54623e42d1398aedee8d))))
(br 67
(br 90
(k 7 10 0x1713e4931f242d1f5b94d26a85be4aa40485a769599ea2227010b67dc9e7e4553123a95a4a98a6b693e5eea117644e024951942492a26f7a69254650144e7e494176f7aec7df247c931d5012764263e49aec688da8323ef944e629b)
(br 86
(k 7 11 0x830c63154618d7e7d23a8aa4aa09bc202244a38fd0c1163ec5465063791f42d7f0912547ec64c5159691f8488590b989438acb41e63f09ae9150aaa63472c74396c2cb1a1242d1996c7df249d191fc8caec93c2e7efb)
(k 7 10 0x3446287db162681a7c44c8a9f50924a9aa5afb62a8c25afb5d9063148313f7da12bb4aacc3e4c2a590647d152171d6886344c837d8fb40447cf22aa0d6618c928737d915689557ea10b25d90941888a3a314fd89d04849f7279f8fd202378a37d9b4518932a9f62ab1)))
(br 157
(br 79
(k 6 9 0x3147dac40bf2aa131f68a6c8f8d13ed359e85764ab1314da9122691a1e5697e314fd3d5627d109495195da3ecd)
(br 73
(k 6 11 0x16e5fac4668b13ed04668b118b2b4e433aee46418b15fc9462891cb47d588b1328b1419195f8b166c245d848adcbf5085da6c9154b44279163391f7b93d3f56229a426167d5f9254659ab5)
(k 7 11 0x1529b0cd56906b319a56952a30ad3ed4612a5199a830faad59a340aa7ea851619a83142ad598569fb1548d46b115216a66ce47bc3d420faa322d5a0fb1f546ad1463faed1a632167b9622ed52106bb22a7ba2d5a04f3c8faad335667b11f4e43d9162d536bb918ad0a12b4cd31a45f60cd8c9ec4aa2e1e495190d625662bb1194b5f684b14284912b563150fb12266c96c684c7c29b094564a8fbdd06b7)))
(br 58
(br 166
(k 6 10 0x2265095a34509549ac495095495a791135395a4ad2521e89cc552f724a3f50b9893627c9b24d4222b2742d5abf15a4958a3d4673dd0954a8c5194e49c51c2d5acd)
(br 184
(k 7 12 0x2d4ad0ad4f85b2c6bf27acd539548f88aa3ad15096a9b14211d80a3f434194344c837dadc1ef4392884c955a23f092122a9232511f48bee5a1f64d26c538d68f9f6550de919e889a3ed123e4fdef2523e359f73d8e94327e93a5afb7aaa44ad1f84837cbd3d1f4ad9290941e5ac50ad3368a49e2a445152232b47c499468ac9e7a1f739256a1a273f8e85b1bc2aafd090631cd4e51bee5b0b)
(br 175
(k 7 13 0x24ea70a78fd4c93a3ea315b18a48a564a42453946f98fd0c0fd5899a4aa9ce647d09518a309b54a54cd1fa38afd272b0f7334c62c48ea5acd3dce6254f72fd3629c5fad5260ce7bcc50910998bed470b029cbb96a7a8ea6c694a93d5193d4b4fd5945496f1d5887dcf50166c8c425464acf5494346167ac753703)
(br 142
(k 5 7 0x5a5092027d9eb511a22c5eafd0c6519370b2629e9ea7d849d6d2234536a9)
(k 7 11 0x8fa1622e27314b498a2a4252d1fb318fd4c4f60241e5a848809a34342e2b2f0c542e5a4062a4c5fb2321622d0b8990b96898a5b1326268a03159792d1f7098f9012447db349ca62849a647650b57ea7a4565e4549ccf6462131f3ee5a48c7ec4c399363ed470b98be4569fa22e7a83856d74a77a9f64f5398f883cf656425073ee5b11)))))
(br 166
(br 40
(k 5 8 0xa33dcc517e7bad48d0a3399222067b7bab41a2f5425522447d569e45393e3dc53c2d5acd)
(br 49
(k 7 10 0x5aa4c9f4b450891569526b14243cbb5490142d5a790f2629422b5022a4ad4f87d15afb15aa746a8c33a0222a7d4f91d4550b2ed6a4bd4322b2742d5abf14644d6a2630f2631d54bdc177250fb5dc656a1f70b10301508a196e40c0440c2d5acd)
(k 7 11 0x5096a548b52c8a728cce5d8859cc7d56a0495a7229c9b14ea32c866a9ca326d762cca70faa356a341235db354e3dd5214ef72fc8594353b355a7b0b234542628bf5a85aafd362d4fa18a6d0bf3dd6a7d48880a859a93)))
(br 49
(br 184
(k 7 12 0x246272509f2464a7a9254258b2f1425a8459a29b06f3ed52912ecf47d93e50889a7d8a0a322b141bcfb54975232d055168ba4f47b14e7d9a23ddeb4b548a19424dafd6b1d13e25ebb628bb5a9f4405251394d5f6a1c656a27c16a45c9e028150b3450d1949c7da0e2fe3289914b39e92f49e028a8b727c9e8bf84a5a452ce3e29d0917c7d3343c99a5f9ee16ad)
(k 7 12 0xf71eeb52a4c519a4d943011463354f0f10b3dc4f6468fb349b5a9232631f17e5396c5397f0b5091d5499c23aa92d52623ef73356e9116a24646b354e5188fd2cf71f68fa0e35cf552bb1165388d5191f42d7e48d1f25a14e7b9cc2d9a11b492a45b91af910b66a067aad))
(k 7 11 0x66acca91ee1f5622d4b12359aa717e7ba6c58a8c548952c48d3354e16a8d4d853a34b15199c4e53f4c63a14f0b96a3e3346f958a32c44e5358cb3646bb10b8e99a25af7334f65ba444a96619a7b96273538712dd1623546ad))))))))
(br 89
(br 76
(br 88
(k 6 12 0x11d1b4ad1424b51d8c83c9f48e9b60256c2c2c976093879e73d508aea3b3f50c93d144ad073ecd449cfb3d8091d0ca6d8c95d5152d4953d22c9ea7e37a1d5a550bb4fd478e93d1cd2aa9)
(br 93
(k 7 12 0x791c501344057afa168ccf5013cab485aa21c46115e7a9520227a79689511528c88322d1b3d4a9a4a892a234635189317c9e95c95a4a6f3c9f47da3e9d8569a29ec2c3295b192a87dc2c3695b193884acf456cc4af895a8c94a8b4445495d469e8fc651a87)
(k 6 8 0x1154053d1e441a169ea548e86d809068710b3790a10fbfc04f27d11a2148d509154f4fa214319f60223a611192a63b510fa24a4661e3d5790f39cf52aa7)))
(br 88
(k 7 10 0x22c524fa9514633487909419f5260fa4592d84a0d2a19a3ec94fb08cab4ae8b50cec4b6720d29554892a84928fa933c892a033916f49458952772584c1420c34a2c2928b2b9fd42116694a90907f50b349294241923485253c8c5849f526f3092c4c9298b2b379060f2c5519090b26f2dc84b152a0ab190790f3192ac9425b494d4aa42c7f9fbed4287)
(br 80
(k 6 9 0x3ec7d8fb43ab40d2f3468ad3cc56bed0f1507db34fe5b8fb43c0447d3d404aa4583c9f48ca3ecd9287922da29319a1468d31880c8c9ea032b828af0879f73d34a2de6a7)
(k 7 11 0x21e5d9e6a706f10537aec37c3d467910220ad1468d133526b510b5d8f962890a93454647d8873e831c84f937b151a23246aed02ad1098594e29c872127f5d8468498f6cd238498f6cd3faecf227e57a5a7ec64348fa1f495c260a1a441d267d799e58a950bb29c848d2c52dd2a344f30ad20af537879113b2cfc34cf447e0b5168aec154af15f058793f5d89579a9d1a4fc792d49f93d3cb4482c2526a9))))
(br 124
(br 98
(k 6 8 0x9b07d46a8c4864a4950e1f536ad15e21e63539310da7d56a044d89b4f887a9d0949aa448c3acc5fa2bd1a5e84193f3d089abe8e8d08321caa98ab64a11aa312556a1df6a1)
(br 86
(br 138
(k 6 9 0x13d48c27f439ecbc89a46a1c94518438ff4b89a46a1c7c1fd1a4c8fa4f44ca9c7f48885aeca19fd0efb0d12644caecab19)
(br 158
(k 7 10 0x3fa1f43206a1c7c8fa624c687132269191f48ebe13f40cc4cd8c88cc3c18e2666cfd2da1a9c3ee4a9195328d2309934523038f843c9496a46fb0379fe273110e4cc7eda1324d90e2772d38cc43ed314c9541f6794cb3632bb0635790e48cfe10f1f10e5fcc5761468d0cd39a644c8c6915382ac65a24e45390f3f0cd4c8319fd221cca343cb5f70b)
(k 6 9 0x8fa332d1765353b7bc947d899968995384b63e9b26266a657647c8989b2349921e87257b9348991392909066c0ebea1cb63e47c40ebe21e87257b82663e7dcb61675)))
(br 80
(k 7 10 0x43d4348c87a7ea192f27e3221e4f98c757ec4c12357ce52d53c7c21da2262d1898877d8611a229df73d48846c64938788f9f73923f3d27287a7f310bf538bf7dcb4eb0b09329c6b898933ed1987824a68abe267f0ea4c88b5ea9c93a3c5429cd19ea5a1073d4b6aa9c93948421ed19ecc62625a914542465f0328f1308e4d4b52a5065fcee4af7)
(k 7 10 0x5a86b539f6a914e47cfb1f6695da6427cfb54866a9c19b1f4c69e21ccd7daed32710758594e3dc3aa1f0b5790b5e8915a88aabc454f748ad64a7d1767b9264550b3dc4651310f1f46aed3610f46bdc48afd4e07b9b57ea711f23f153eabd32d1))))
(br 131
(br 121
(br 98
(k 5 8 0xa916254a4c7da4a848fa9f152464a99289584abc5084292a46d4e320a1a5c555154a12a7)
(k 7 11 0x24a90c9c509f71926a93951143274c86b28493bee32a712d91a4a266429a840ab4b1264698c80b6993ec9519a8aec5493217e99388b117e58a64fa24499464578bb29d22a9568589fca4a9c458fe5397d431507d4c9420bf988793ea64a19a835932ad284264a13fabc284fe9f16a5ea4c5a942a7938bd27ab12b4990aa34a863301))
(br 145
(br 128
(k 6 9 0x29d2229d6217a8b509a458902534bd50c644156229a9126c8b56925509e466963092a28495e0faaf27aad3c9354f56299)
(br 93
(k 7 11 0x4249aa652a688794b50956c7c5892a4d59afb24a90a127d0fa4252226cf2c50993168a25a66a66a207b53aa496a667a3f52d544549321ed5a264fb3d316972b0aec95195245252a8ccf63e27a8b27a837d92142cfd3e89f24d8b63)
(k 6 11 0xaf09ea463e9315a1233d4a93d66a9c4a8b7464fd5090b2dd5ab113e18c794952142522c50d15485aa4e164c43e8fd414992a5433d1fa6692d82c7d4e1270b5881ec5b53aa479163588933cc258b2b)))
(br 137
(k 7 11 0x2a454bf456c644adfa2844ed164cab632b1132548a97e84ccc632bb14e3c86516c569222f9bd5229e32c5037a458a2448b508fa12246aa49913145c655a24c8b2645b98a911524ca344c9f5771504ccb5312b4de2fe7628a96d8c264dead2ee5e1327325a0ea6f9f92d4ca9c9b1a21332d36a4e570b162508b1284d218b2b484f227e98a7b0b4c8bd3354d1433d4be3301)
(br 73
(k 7 11 0xa5aa4ea2c4a9829332b15258871254c5132849f5773b276426562c516345550d18f98b2b40697530d613321494fa4ec5887d4cafe3e4158b6302eee647119ab91fb1a0e762c45891c5a8fd589f454cc427abfb1c7c849522a4f22c4b1aa4dec59590c5d91f153152c5062c57e1bcb1afe1642d0109598879808bf68c7c2a4b137b16566d)
(br 65
(k 6 11 0x8c9524cab48ca3e1f48fa33550738cab454884c7d6f633d67695ac50112a4c899133519d84c9522a4f72b2322bcec47cfb5498c545194951f9dadec6bb)
(k 7 10 0x1010fd4596eb106f57b14bb0f63187ea17494244aaa4ea2a4968df0b3ec2a95ab112d85b3532a72162c4c5aa8b110957b1458a0a2a5093a93d2c4cd4ca9e5629c4c9631f4548487dc7cf2c5095548f22363245458c85330b5681bd4e9107956a6c5ba8458a660209b56c2c5492247c9fc2d5aa71362a53e1e522c509953c04c753))))))
(br 138
(br 76
(br 104
(k 5 7 0x2bc4595e0de41ab576870fa5486d1f57644d0b29b4356bdc3e8da1b5ee458a19d55ebf)
(br 140
(k 6 10 0x4fc53a7c5196249c3c2d4a124d0e5f962f30da1a4509f6554257b010da2fc5aa3e7da1ce21164190efb32aec5887f2ed0e176879f91f4c642ad)
(br 128
(k 6 9 0x870ee8fa46bd07d1c44590eadae8588e2772b57b430bf458bd2b6120fa5b1f6879f92390c9c28451c8c58beca61f4ee2c48f9f6bb3297f3526a438bd5185da8e461f4bd27e6d486269b)
(k 7 10 0x90c4c5e8559abeca194242c7d28496a5f43b09431ee5f9c4874863e27ab121df6ad17e5e88728c89abc44d36bb1368593542d76bf3e843bec0fe6f548bf21e863ecbf85c4d5b3109a468b11e7213e8f717e50def4d0da874855b25))))
(br 84
(k 7 14 0x14ec516a50cb541a46ad12256843d7a79a1479a4446ab446a854e11aad5ac4ca688d5e88d79858cfd6a24c51a0e13190ea2b52212646955090da2dc7b56a469a48c2d55a839d8930a757a3456a45e7250a346889946a125a27d7ac522651ab522fb07d9fc831ee7b489230ff1320d3e47c98a3e4320a7b9b526d1)
(br 140
(k 5 8 0x9327c20d3e43ab47d98ab10fb22ca7469620bd7d96b592c50e20c79a1c1ad7a58a2cd2a1)
(br 132
(k 6 10 0x931364f90ead18a149799f64a2868780ac4628b71ec6321d5a146c507bb0a62ad7d84eee21b50ec529a43ab493856a1d8af39282f66a93bcc51c8c8ea9a5348756831ab57b438083ed4343ab5a291)
(k 7 11 0x24f0112d3dd762e32d3dd4624c79a354e4955ec5141379161e72d48d2753a3e48c6f92ab47d91653a84568fa10efb93828d0e7d0fb43a458a3ee16b106d2f5493ed8a29cfb1f4539f6c5588b51465ebec7dd245abdc2f6022f5f68b509a269)))))
(br 145
(br 128
(br 76
(k 6 8 0x24cad2d484aecaf09b36905574fa1f55e09b5db4521569e424e162841deba7d0be36ab4fe4fd25574508fb350f73d2aac45787d2bcc629c3eaed36a3)
(k 7 11 0x4249f20a66a9c3193662a8c1f536b51164d88ca7c84a6d0216e3d9093aa6c1f4fe9f3cab42c8fa31546334a72b4c524e629f53e4248fb344150b369f526b103eb34ad2f466a9a599c8593ec1959aa7344d21e6b124a798c5a6ab4f22f54d1e65eac44d57a42e9aa384a44538fe464aa26ca7339462dca33c8ad2f4a71e682ac516a1))
(br 98
(k 7 11 0x7da3f2d41458e3f2514e7d9a447cfa7d89b2b49115e569627d929e42b49192895c140eaa39687f9ec4c568db255392d7daa44f8815d95a7993d928f37dc645795a24c96a555215e9524d624949583cd1549b1c7d2309)
(br 143
(br 177
(k 6 10 0xa3095232ad09e99419461f53ebb0fa2447d518a927682add06254ad3dac43a97a11966a3491204c62c4f6a70a94a9623443ecf5328292546446b44da93)
(k 7 11 0x2da069b212a31053f4ce3da9ca596a464d136a4c858798c9fab10a33a88c9a26d4984c96d4e0b695284ad465631d1424c95a2bc344f2264d14aa6ca33a8bd2d52628c5b0b74b5389527a5ea0451ab5633909b40932265313e92d0cf311fa66c649da0a1fd326d0fa4c9ed2a0fa9327ca713d3ca6da21329b16e8c9141e68a9ca120f69996c2d5a12a9e9ece2bb))
(br 133
(k 6 10 0x4f4ea9b29c93167a697a2b4a19f96a4f496cc5322728e9d48ea65a31323a28d5a1a3392ecad98943190992b4955d8b10b63da545693f8cb354e4c53d177192b546fb)
(k 7 13 0x952b44a95afb1f4a115a3e85ba0ca32328b1fd425f016cfa50946992a64a14228552fd2ba2b67f4389939475f64749f2b490bce324152526319056b3632fb3da9c42505bc84c8bf6792a320c23e8d295988650ca953444a99b197d84cc9513232464bf310998cbee7abb)))))
(br 152
(br 54
(br 98
(k 5 6 0x87a26a7464979ee51c244acf34194e1e72546456c4cdea9)
(br 128
(k 6 8 0x539a5092d44954d29a9184ab451838cac89a6d761dc82a269b5a8f75689b42c499e6899c485ab57e99)
(k 7 11 0x3a93231afc2da8c3ac4c5a8a9419095fa4c3ed5287a2644c7ad4d2d4fc4aa5b658c8998f8b5254415ea415a23ed2aa90a32fd053e8e228d2a99a8aec1bd5a978548bb4c9cc934a89b09931a9c5aa4d7e2644c94e7dcfe260dea93ec990fb548bb1f5335112a56c25470b08d3496e344aaa569b5a84da16811a2590eb09568d121642d134daecb52b532226950de4c8eaad14ef523e89846a9c8387b4552f7)))
(br 47
(br 137
(k 6 9 0x216629534718b3b13d538ad5d98b2d2321333d5d94380a2c8098a2457642d015390131456932bb43cfc5683aab4a12c8b5349521bd0f2164dafd32f7)
(k 7 14 0x629ef2524262c642a454a32995dcac62a027b9164ed761024897aa720a468de4657ead0ea42e722fe32a120a7baa45da64e615a548874caec84c7c8fbdd07532d61533d404f7152bb95846aa5092135328e2fea699858a92642a5ee5d98a6946676a30ad8c8bf21ea3858871095ea8e0221c84a32a362831c3def430c5116f75687d2b57610982c9c9097e7bc3d4ef3))
(k 7 12 0x31429da2b52b482aa4992324658a80893314bb95a0c5395e62885a029b1ee5f8bf68a9d6a42c21c9568c650956921068aee769523f0523e8ebdd5247c8c9199592d4263ebb10e1d4ad2ed2a5fc2c5a88b5697f0123ef74cd4c466b229cc54a84ca0253c3c56c667a43cad16a56c2d7e15a54856c95330f7bd0c404c5578c51ee2bc7d5fa654e1ee80a647bc245d98b19569513145692168bdd52f3)))
(br 61
(br 166
(k 7 14 0x24a7da64a90ada18997dc644ee4a40d3b8c8818fd9ed5656bb24226c35aa4259762fccd2ca6421cbf33532358bfa1ab6327a82fd32a77dc2c15a54bcd030a987d0e4af705fa9c3de86af4c92b3ec466574356c041223c95325908792a632c5)
(k 7 13 0x3dc53962f54650142d2b11985a56406e6470f72c64a80bcc7b9622b4b17a86689358c2cf3808bb3dc669ee8119a7ba64b1929f47aa324654e3d42c4b219aa72c55b198582b4990e6a987c95ee19ab514ead1e64994eb110f7b90e4953d0b31d4d5629980d0c84a022a45488356c264a4f50929e32c515a8598a5887312546532b13354efb))
(br 98
(k 6 9 0x539f71312d899f71142444d623c8ad13e439e649ac6122132f3dd1354c945694e3c89f14e9354884a4d6319)
(br 128
(k 6 8 0x438f2990f74c8f73354ebd132b52128c8f24c89b21c3c90e99a19f6ad23a08f1d9385911cfb8c8264e6a724e16b1)
(k 7 10 0x3d5193ec264c23aacb1311d7a8cd928fb8cd44a19267a89312653866a9d5b438c82554e6f8989925456a1c5699a1cd2aa77dc2c0859526f56cb62629c3cab4a97a85bab456a649da267986324cf3a1aa64af70b23e9f642cfb56847164a3a2666bec9396ead1f64a28e952b443a165910656d0c4f92a56bee32b1)))))))))))
(br 87
(br 89
(br 83
(br 76
(k 7 11 0x4d61e90c748123a852747d0fa575353e51a27a551f49ea2a8090142880d149bc64f530a36428710b24287c7443cde8d308bb43ea23cc2daec58de62325b5dc841cc9658c8c8f4de2347d23a3e8f4c70f9ea544e8fa27a9527443d011e9f4c607a809924ad192c9bd1aa3)
(br 100
(k 6 10 0x1013f4439f445aa44fd2143e7a4f68a5169a43de64f52b3d43f895bd4df4d518c5101959642ad248989298b538dbe48094562c850e8d)
(br 84
(k 5 8 0x2745da1e8d11af310a4e9ac1ec8f328d13d53d428a14e8f546c1443cf3318de95)
(k 7 11 0x3f4650fe1fd2a829468d242518518d71987a74928871464f5fa658c92b4f50911a4ec6602b510e2053ad11464a90e668cd14d514c28dbc93a272590874f6c6255133353d9fc663a25457e327ca350508d8cb3e1e26a899a449e923367f0719a21ccd2c8cd21cd32b27e2053a0d2874682e7215269a8d0b28766c66022548c8d28710e4a94748e436343de6a1))))
(br 98
(k 7 13 0xee1dd9e3e4ae2b50e79089a42612153ec90484a2cacc242a8d9220e953c9526f13d5241be7b194a95a4e8256592b5468d0bb3cd1a95274f21029f0f21e461439450b26f10e5351a359254c944a83ca1d5a4ec242053e226c91e51a1a435c6441aa421f2b4664e21f192b66e839e53ac3)
(br 103
(br 76
(k 7 10 0x2d44d1f44d6028d046aed1da2a1e95202464b61f68a2028c9de1e1cd2a4041947d3bc3c3eaecd62345d88e42cde3e51b452d50f3d20242cf51ea80c741c66a21e4e2ee173d268798f55d88dac75f80a1c3d4c22ee7a954683c9dd3b210871bd0f06f2cc051aa3)
(k 7 10 0x95a3301254829464a884c64f53c81dd19409e5a29d13d23461a76324753d275a24948b4aaa48388ca742ecf50227b39464f94384de43192027990707618b388f27256486333712b4f6727c9374f63287256809e7079289ec3d1d27a9fa0e83119418598ea1da2a1))
(br 93
(br 67
(k 6 8 0x2b4951352272546823cf48d8c87911c6f0aa30837964928da284f48e9bc650b09a4f501248f52e637a6f1930a364299)
(k 7 11 0xad3d5190f32a627410569e4c9468f31bd532528a494f513b19908793791944cb6991324eb444f882c951a22c4f9e45691a6f4c84ca5448532ad10320721468999a9532515a4aa122541a64b214cc644595a4e9155443ecf44867a794cb44af3708ca053a0f23fa7d2a113254cd9da0a27e7f79c948b4693d09546d149b87b22e47210c63d9e6899579196d3307))
(br 78
(br 76
(k 6 10 0x89d5c3bad44652715749e02474de761e49aa320faf39396c8fcde4b2127a1ea47a384b18e16345092333516cd70f048e6b0142ceea3)
(k 7 12 0x16c8387f3f4ae7920247cb28c8690d3195088f98c7f0f52ca34f254c9420228e569e95b390f38987751c6502b520a47d014653e33431a0b1f1070b72766c0503092be799190693ce4266a0a43c23c84a4a6a7f3cc064e2be44ccda6c666e13590c0441c2d053ce0ec30f2534a3a6f3b90a261fa879ea790fe3f4f24dd071de331340893a6e79226484fd1fcf34d08ca4f0f3f48fa127f3cced3ed1))
(k 7 10 0x23c648c356a34a12545089eb455a87028d1ac91161bc9ba1d46795682e85d0f67956a2c22c82b0d5a8d54879a1c1f2ad439e7250ad43b45431509dc66429aa4e205464d483a4e1f527a4a6ac35091d26a7d09ec6491c9e42ad4c8a32d43890246d234ed27242a33cab4335024383cab51926b0792a84ff01))))))
(br 124
(br 98
(br 86
(k 6 9 0x27a8ac4c89a1f310f27d14d1fd02438a346a9c29a814fb0d0913b4191a1f6422a4468de81284819e4fe234a11e54725)
(k 7 12 0x1424a8a107520c9f5086f4ad164a21e958ea20d9ea161cf4928839e8f27d246898fa2a4c90ea21e56a1539314ac216621d656a161bf4a99469189b898679e4fa1840b34551c9f30a8451656255767928a3c8874f946c99290f2368aa8a5147a8798c9583faed0f9194d18e26810f710f9ea9a2bea9cf49ba2c4ca9a6e51656a331b254e8d))
(br 103
(k 7 9 0x10f61bf48d11a9924a4c9f49888d538a2a352d11f5da1f3d4c93d1768d11aa992a548ca0624423632a35396a42d3d0519d65a43e7b196196328d1b23f0304d909ee4d67b2b92a844889e9f5322169aa2a7d23e43e333d50831a4a8f95340e333d1038fbf52ad1)
(br 123
(k 7 11 0x4d49ec2c9e9a218d2b5189ea8496a7a9516e1327354ab49ab46a6132ad0ad245333d346071f05095a2b617219e89ea6ead8a88d0fa153379fd5b4d176489920ff5d5684a86f3fab6da85cf6631307503ad560695cb5425149595f81cb52a4c545272a387595a851a226818753ba568d0ea9b3e91340c9da9a1463dceebe9b27644e8e1226ba6aa497add5b25)
(br 93
(br 86
(k 7 9 0x23487d344c903251524d92a48d940ff1faf8cd25b3147e3220641a0f2d859d48ca26234992463f1523212a33533193595340d574863e44c27ea75490b4cc84539a24cc3e620d7130b781c7c3786894f1f31c2d233d)
(k 7 11 0x19a99095a3f3d7e932d10217134ccc68a2276d2431f9288d1d48ca6299968a8889cc4ead17e80d6a3dad3319669314944090ea724a23c6ba291f14583c8c53a0eabc4e620bf90c7c51c6bb5c659a9912244eae29cb787931a291348cab97f1f7eb467a95))
(br 83
(br 137
(k 7 13 0x4e450a3298d144c6ca15398a328d53451e62fd336f33f15a26cad469fb1f0c92b64215b215482452a56c86168c91f0ea48a85fa2342d9d446a44c92b56d06f398b19bcc61a2952dc2c3795b191422a4298b6a13a85310e5b18d2264bf67e15a4851b5f0c6fd06358e5f1987cf443d42122d10eaa17e887a851a3e846c7c7d2455b15)
(k 7 12 0x88a336343c4f4cd3f47e99b19346be5f95b1f17eafa6e8fa7e3343353216c838fd8fa566f4ad8ce647c3e87d1655b2b2570f5193f1472b61c2c858750569bd2a66a644655a87a988fa541f4ad438ad4b52a66d4cc628495a54bf2b52515b19518bf335871b27a928b1cf5faa891f15a669190c71fb1a1f3daf87d2b4a2a1e569632b50f9ea5446a7a508faa308795a639eb353323))
(br 133
(k 7 15 0x4f49eab44889fcf51556c4c5a8ad61c64438c627aad4cc1c8f90e97881cdc81c7e7a22aad07d2b66f3989b448c89e95a66c8c9fc4c4b52a3ea8d039b8ee4c491cb60e2447ea84266aa98ab56a2aead84866a647d2b49ea2683a858622656d3417e4ac7d139c89598bf4ab895aca6243d572568fd8d0348cf5a275)
(k 6 7 0x13db6ab4d1247250c3a3a1e246619555b191a2232a1142d1a38a13461e4648f96b55d4d9bdb55b13)))))))
(br 103
(br 104
(br 78
(k 7 9 0x47d150fe87c64958fd8f8778ccf41e6a6818794cc843c92b0e71f21e1e5fb1940a541ec84a0e562849b212831524c94340cb27792bdc2543c88ca84b263a982c98e8616509059a9a96a1c650648490cad254644896a7ec7e0687)
(br 74
(k 6 10 0x4145147f43e0a92869176421a4a39e45d8ccf4438ea2451f34a320e635a628f94275548818e6a91163f8e63d4cc74a890f2448ca3e7920e7a1e5074c4acc6431ace18c379cea60f33981c7ceafd)
(k 7 12 0x1fa3ea7284a442e8f24ac3c8712ec3d1da1a622ed1d27a7e82dcc63a753588ea56754d85d3dc7b8ba23e75174d73d48aa44569a1e469121466066191941d1c8f9f4ac848d255934835a455220c45c3e325d9e9052326b27250c2cc0e32878ea841ac9680976284792066b3a8329ac81a1e3a1dc61a2a7921c46e028abdcfa99)))
(br 84
(k 7 10 0x13d459321e53a2348b16290a64cb192624c51945839c7c399e7310bb9ea5b194c848c7c4ae3f4911b3113fbcc654e4b4b1abb1d1454c51643ce68d091b19234ae6e40cf3909be4a9509531921799430df2b27a82c8c489170309d90826a2deef39284586b48cf52b09d90c64489e61ee570761a84136562464a2449d8490f1fa910c72b3cd4e4b48ca0e95a747ea4586c5)
(br 129
(k 7 11 0x1333d051cf5329512249c7b9dd3a1213dcee91628b10b2274d3494a89d27a4e9a4234d24d490a36561a67b39508939eea112146a54774cc944e8a39dd3227ab528ec328e8b5085150e4ea43254ac6422d621f4c54887d1dd3a29259464794a9671f41d50f23887a36ce95122a59214650b37a4623347879dd32f5)
(k 7 12 0x1191192cac4404f54649a1473146a649394e18679a469929e3a30ca74685d09ea5679d7cd23cd328d92879cd4349328d838a6a5a5920c468baf38ca8441d1945883964839a4919e71953963233530d28cbce4a2a691aed1d20e8cbcd3224aa1136274c6468c518aa348462c9692591219ea0a316ba0916293b49929a410f37b16827912196a3a4e94692c6443e4611b217988d03d1651a6f51a665695))))
(br 61
(br 104
(br 78
(k 7 11 0x1fd032129fa071947c8f9354660e18c8f9fd0f4b11fab87787a0623f4714240e3f373c8992068c98c819fd0f3d1527ea3254c31906a143e1629d0f29aa19188c9dc58e2a91cde7681c8491a963e88ca8e7722b3724aa7a189e9198ad2c9b94e9b9890b152a7509151527ecc63f131132870992887a574354d13989131dc8fd4e2af7)
(br 86
(k 6 12 0x1e56d54a324cc4c8fa6f430998789fc4d033fc2ca1899244d648e3f010794c8b748aec3a9164390f4ca9c90884d0e4a47e2a50c5486f4cc4c509224cd4e62f7)
(br 76
(k 6 9 0x1dca71aca122b1f4c48f9423250f40cd6851768090f4862a1aca9a56bf3ac743590f1155f9d6160eb31455ee48c5f90e81c2d767d)
(k 7 11 0x22aa6bdc9ea167e8fabb2864c616a68fa455fa750bf3a9ee07d40e7b0b10e7f192a6bdd2253ad410532bf49d8a99fe0a5d8a83891e23d76359767a26c9120a35c748aa628f93147e0a4c46b47e7afd3aaa421d05a197121efd4762640c8ec4c262fd476262af534ad3f0d7039e9d61621f19272194758c9531d0759ebf54e0a92a6698acf5eea1))))
(br 129
(k 7 12 0x4dcb792a335b26e7f08f7a85aa3e334716a4c9eb0b0fa1eab747aec89a122447f44e4ac51ea3e925508478fb3d2dd76266164650542525628b1414494b582ade3f23242669ea27e4668e8f23256cdd762869bc943f91d49522f57b91315250c64938ee9b8a97bc958b4d)
(br 84
(br 98
(k 6 8 0x20a798ba20479a455b2520a7b87f4e89156c249f8f3a292b7e95a3f5214ea9c1926b20d3a1acf71fa56c4d22c3)
(k 7 10 0x5d94e3a8a7424c34e8c342c84aec35a9c5389fc7532b132c643de4a2349d4c986058cfe260cb3d91a3c829537bcc54ef511941cf76189aa7f0f13f32c7427642f320a7bcad4ea102c9fd0b2ec87a9e264249d2ec4f61ea721ef79587ba847b9762654f3147c30c9922cfe262995d88d53c5498a3e50a7642ad))
(k 7 11 0x3f6267995aa111e3cd2383c04899e6f70b74655abb0fa1fd42b12a6192fd0cd2354256c6626334b1918c90d28ca843eac5e6a71325093a26cfd588b1264715d848c9458a0b096294109d7996e19aa18cc9479835c04cd27632990c920d1392b1642274c513b58a0c31612274c5a69012c4bb47d33230995d93a62bce6a9f))))
(br 131
(br 104
(br 78
(k 7 10 0x2fcc3119859258098c418fd31cec494a20fd3c98c839da7c42d278a8a9929598c9494c5197e8792164c633131fa8cafe9a750711f4319dcf252c93a6a90c8c5b3597e990c952e3e4661642c95afd4b3988cc2d0624298bf4aca6228c662687)
(k 7 11 0x1320919ae6a93a66024d576254a12628aa4299859f431a4610f192dd764ec5b9318cc4e2a46491c9e0210e4cc84a4a6290c5616ad12244d3e648c9095989d616244549d4c95383aa2a91232a8a5576fd))
(br 84
(k 7 11 0x56c548aaec5d87aac5152473d1fa2e93a0de9956de6426b2566486f5683ccfe90ab62a12a37a644855ac385829c254c6999ec8c5692a46bcd77310ad378a754cc6495094192b0959598e4618ca711a6f79c7c1069d6186353a84318b17982449d28502635384a922631cc4a9224312221bccde32435a7cf321435a4586c5)
(br 79
(k 7 12 0x49c48a744dac491aa2bb0c3495222ba96a4612c51765898afd0f3a08b146441a462ec9d799e64a3158622a21c7980a74b125a4e962c58488089e98d772320216d3a1945b5dbccc34ccd44055a13aad3d4c5a091b58c464c94e9623258b5328f130f28cbce4a0d69d06b64b158648c335764ebccc312380a3f271012ed1a4e91f66c653321)
(k 7 13 0x4cab44cbcc5688779a9c2c91979ac45888d246ad4caec3188ca1c6389a46618a74d5197985da3448cfe35ab533011764e96262843a74b1a4862c9632465e6162f316244cf348e7abb4c94120aaea9c5d8334fd50cf551538a706931a1d3a26d634907323e9896d4e5884c646635d90b90a645163e62c265695))))
(br 138
(br 104
(br 40
(k 7 11 0xc905d975164790a1fd3e17445c7420e62fd3aaa43c9528c9362a519484b54590ead27e3f4c3a98a1a273f0fd1fcb353226634387d10e834fa742271d116ad24a9d1f6421f4fe2b43ca7493a86899f61e99)
(k 7 10 0x9d24448aa4691222b45da3c3aa4552b713a4889da44d2378852741de26913188f2444eaba771fa56a2c0ef3189cfceac90594e92247c428eb1354a7c2d8de0ef133dc37c849e24a2161e47d4344d226516c3dd47247573b9bcd6031d76867722d7e99))
(k 7 13 0xf393c942666a1332311a56bce4f010bb2353250898a655b19079246799869913b0980862c26324ec8b30d2524b2718a50bf4569e449d5a226c31232562b2480891987014964e991862b5331990a7c2129f30d8a1231311f4888d2648b98c855a43c5d95a7e94314ec329b1387cfc30e63218c8264c3514fd9fa43190b19f884986854fb142447f8991f2dc79c9444e628b90ab486a9))
(br 104
(k 7 11 0x9096a272957ecdd2708f5495a2130f0d2fd4aadc2b49d254204c635a661e266422056aa715a9e94e2649f4e96a2729527a9d7ec7c89a429e85acf4ea478b723a9e9fa754a80d6a749e7a754e89ec3d330b1214d91e0d6b749d3e29d6a0aa0fb5d3b9aca74c84f91f2729d3b01)
(br 84
(k 7 11 0x22d1e5724a8c8c37a9fc8c89930dea569ac1aed23d44acfc254c72b8784889d8795af546642a708b1ea8ca64b706b7aa32a79eaec1dd861dd3221e952c49fc4d2153c2c7e96e26d192b6ae53c7c9292d848776187f15a9127e95c3c56c854ec5)
(k 7 12 0x16ebb232a715b2d4c3938ad5b8b114666a354f0113215f5da65ea27a66a9e3231418d764258b371324891942cc59080fa9898e7aa8a661ea795a54254d64d4fd49cfa132f54657623293c843e9624ecd602133358f92546490a4ac926b0962a7c478fa24e997aa324d4fd544b746576264f5858ad132519227ea548496ab78f9214643c922648c99b90f192a4a456f250c95192548c258b03)))))))))
(br 93
(br 83
(br 89
(br 159
(k 7 12 0x892748d1524e8b5448379a50f46d3440af41094e8da7b22cd22165e92c878fe6339a540817dc66b211a37c2cc5898c52342363359b48951928d3f89932445a368a254368c299125368335846f309168d90846b2446b444d67a895aa1c438de1fd1a465352349aa1d6acd)
(br 135
(k 6 10 0x494a2aa33113b3d56c2629e98c9e9be362433d89d3c3366a8989d8592179a37471f6899213e99b370fd2a440b160a234448fa635184ca0a7b13aa891b2767a4249d348fa634a8829ed9b2b)
(br 183
(k 7 11 0x1bc66bec92a4224347989199ca5b130870c6fb1124c83f9ac534688d549bea71b07bb988299a7b0b5458c287af88737cac13a7b06b9ea2c4e5354f55122d1a7f3492120b514d444992fd3147f3e90527af94d59b23)
(k 7 11 0x13708b3366f1310e3d88728cdf2b0fa484d65187e9f52a66c8c10f1f7d8a30f631a546b12a359f4849162328d2d4aa879b89512a4c91a6b918dc234de1bc877e83351a6f112875a85ad4c458d7231b882a2420a5e9ac9ca7a9a9f66334a34951122269e18ac916a89a9a1cff1b))))
(br 121
(k 7 12 0x24a8098a9ea449b919a5a1c43cda4887d244894eafc4e92295115276324498a4a889495eea91357ba468387ea329d4f8911a519325162b456cc456c948a93b1954c84484319376722e460d68b838329ac4591aad11ec55483fa426b25532bd087c951347d12465250d72147e0e23c9ea0a4fc7c25f514f60a4a880a7a9135d9e462328b424489fa9d4f48cd4445a7a2fea30f23e234a989bde62d1)
(br 145
(br 81
(k 6 11 0x8127a990673a93219cc72b1ea90840a24f5486ce4947a9ad3147cc5a9833a047a98a6f95aa431a564f4a4a8a19e7a750629a51a409224498ebe19a4da543fa2532f911e468809ea7f1f5321f502bd)
(br 102
(k 6 8 0x8fa26be1ed214ca54535054491f545194ca7c9e8a49458c8639ed7d124643f93e47cc73d4cbe43f9ea1fe32bd)
(br 74
(k 6 10 0x8d23c2a63a19dfa4fcda43d214153a7b087a36622f5f62624948498c3cfd9ea2c0da8d224b7a3e7e9d4ce3fa6c4c84e8db0f485927d0ea42c7d87f9ed7cc691)
(k 7 12 0x13d95a7ea927c9089d68846c5498cf5534d1f20f69d689d44685b4786f40af4909494257a3d440b1552069a8a35a2314315032111633af41a51ad1069546622058aa919c1417a3acf5524d53217a9911b1857a688f5345528d17a9d1524e898c84f9262d146a2cd21924cc844caf4fa2647aaa457ca2404c62a5332115af908d2766a0eb3d7eb45226b))))
(br 137
(br 159
(br 133
(k 6 10 0x7f1527b12a1fc7ca1d7a68953611314852d3d8531a27b9b8a92f44ad74d12d964208664a90e9b1525e90efb18a5694d408ad0cd524c5a26f)
(br 61
(k 6 10 0xf93447c9254f5a3313347d1f24f49ed7da2b712a408f92553268c649e9154f5320bf3d12a9998aa44092a1d552c5)
(k 7 13 0x17a54dec9787c9a287256b20fe992f68f1911a5699a09d4753d236bf31688379d55223439a044691ea95e8cc1b48e2d84659a9f21cb214c3691c5b0e62d8cd36314689528937e0c465f23e52a48525405192c83456e34632870f77c919689521cd2a992035f08b369f221cbebd988bd3e8409325ec64a97d8c9232bd2a44685b43be58b53)))
(br 149
(k 7 10 0x1fa6743cf714757d13310fa51e6262c1ca2a3621f5f1a2fd3167a7bbe4404f713654a32892de1ee6f54a325f989454f4f710ec57cd4c438f9379313e5ef0b09eaa47bbe51e3f44ac2eaa52ca9dbca5d1c968d1254a9a5a1f5f988951f28112a34aa58a7b)
(k 7 10 0x46cf72367baa48aa624549ea2b318d9154c5eed106e5348d2b4cd4f4fe4c5eef91192a4872f433632999081fd3648c6c8ca75a23356346df29f1479893d4bc349226690f477c843cb321242b1d1c68cdc53464a1e434b3d82893d3dda25ecc420b316897b1517e7dbe6a68b)))
(br 81
(k 7 10 0x9911fa089b3357e8931cac23515225213181be3731a984690219c5f3a8ad314df3195aa41be3646ca8cae1e2f88d2662abd0bf8f884cbdf60c6fb4c5258d88cc6c8d97f1fa988108d3f50218c5499c8f3aa5426c8740ab44c57e16d0e8931656f9)
(br 169
(br 49
(br 124
(k 6 8 0x47c49519439224951937c6ca29224399a19d7e344c57bcac968a898b099784495a871229516acd8d93d27a9504d56a898cb367efb)
(k 7 12 0xf7aa98b2b101494fa4652162895335f73f2421199cdbca597ef79589091b5a91c5a8f7489bc9ebecbf2f8a8a5b1f23280a3f4b4fc43a424ac6c4a95246da2f736cc466a36119a5cc5052fccd09198a56563ed053dd52237310f746e631f68a244f8fb5488d2028ca657a0f748c6da315))
(k 7 10 0x133199fbe4bd0f97da3e7b93112a66bee7f0b0d13e4ea5e83592a473ed32204752f56e254bd2325f8569fc71315f6f94385aa24910ad4399a991123dd224cb44bd13248912a937c6c18af7488a94482a8e262cc43898af9438bf23ef9314b0919a6d2c90bdcf72b))
(k 6 9 0xfb7cc2c8b0bd345213e63647df663087334de16b192f4cd255f73f0873dc4499a43954b61f29126454a24315f2873783087d9e98d7f2b)))))))
(br 91
(br 104
(br 86
(k 6 8 0x4c498a3498a3e9306d49a1c908715a8da55491c7cf29b0b21853d4566221d032369188ad4d3d3c98e3e4f443c55f691)
(br 84
(k 7 10 0x8f22447e7a4988b235063ed1f1163d93b41cc44593149b3d2a27a51206cf479a48f9674c5162a644cc51f4683691b3b479cc8e823cbb15908758987533d2a24a98d35ee2544a9d44a9a4550cf8f92a448cf479767a91)
(k 7 10 0x898c63a93d4a8795ea448a88dced5f9e88acf4fd3a843be51a1099190691119679314e5193693d7ca357a0ce8e88b7e875488db3106789a0619e471f4a86d3e40bb133988fc54e217cea9111f7b91b48d038291f27e7b9173189a256a9b)))
(br 129
(k 7 12 0x27a892b5192462435d9bbd45158a24448be55a23eb12d2cd8cc242a63e1f31f5684ec7c4495240a3e32b512a568872c91e464ad26d8a2b47a90e8f122c527a62cdd1f3d83aa0a8f15b1f3164625411a794db144090e48ab5f24dc2a50767116308613291a4f56a8f0f7416b6c52be4de0a57df291c7d12224a9123b391e8fa559f25)
(br 124
(k 7 9 0x12acd2f427a5ec4d1608da266d43a256a9b08b3488b3884c5173d2452a4652547d312629ea4512a90911e6121254f6275509144e7b314589119a43a256a14d44a4c31a2a2468b9ea44225264f51548a1df6ad)
(br 94
(k 6 11 0x1528398d4c8ac4c7aa028caf2404f5478692a66323131569ea1366980d744898a41d2a23e911e55b0908f54a02b5126419162453e262f55488b0f29307948a7ca99a8831264197c7a95a6d33ea6fb)
(k 7 11 0x610c26d4c5072a6cf048ad4b14d9073d43d4d28c9c53a2461a59eb14a93116451536489e498c655a8b12a40922648f20e29126d16424226ba92a133b1093ed22639aa7c44a32569253d5192a73108f87a431320e929ea48d1333d1e27a67a5662690f515f9ec4d1e224ad2551398a451611f1923e989ee2268f4c67e89031c7d224c67ead5a89320c2452a630c649b3df6a9)))))
(br 67
(br 89
(br 155
(br 159
(k 5 8 0x3792562a6a8ccf429b1989c5412a8d92a33511a2a89192499b0b)
(k 7 12 0x6895a9298c56a4a68a3468bf42b4b5388c62d4aa264b50c2d146c64c50618488d2b49918a92a326d2a85692a8c9c454519455328d458dc6892a568ad3885a9541c67a8aab632255fa15b256293c7d86d4c89f2b48c9a29aa64aa15a26a992b5a31520f250ad4c8bd2b5a3193cd5c4495a265a2544346a28d928cd0bd4c92a569645aa4a68a363303))
(br 125
(k 7 12 0x4b49ca5a9ac7c3e48fcd53227228c999ac7cf2524f90da3f8ad264aa13266c64c52b4f31f44e5b570469126351892a5a98d5d2a54498c64c57c93d12b3118a8c9b462962569313e52a7f2d6a61fcb50ff4704498d463d5194c92b579ac6c9a88d928ad255358c93111b25a2898c552526b1b1318598b13092d1e264c6b3193688d0651f526b12b42c63284992953f898a4a2333d9aa656b3f)
(br 65
(k 7 10 0x1848a8998f9547942427a992a856a64f284c643c8aa84a0e132551e45ac26de1326896b199fcac8c96b8f82ad1e57030a296a992a8518ad1f642993c92b84c2c324c551892962849852a254929eb3512a81c2c909465ac65331b)
(br 55
(k 7 11 0x3f519112ad0ad16a1e55b1b15b2b3192b62857cb31b0ad92a827946a8c2626395881c7d1b4ac81a563d637352268dd7d1a0c28d0c25506d2d67e0da612c65647098a349ca5a9ea62558993d4b4474c637578c91940495a5a9ea627cab4328795689eab47d318b52a9511a2f946dd45a9c61699)
(k 7 11 0x2c4ad2545692b0915ad12d411b9a86da8d9e5620285dbe76a392d2829ea6b1bab892a029ecd44550190a7b199fa643c862a8c519e4fa2351668844a8d6a2544fe02a8a7a13130c2d012c92115a36c65624ec5acad1b9aa648f5f)))))
(br 129
(k 7 12 0x7a9a2991a29d05995a6ead1ea27afd899353dc4ed464a51c4c96a84cde3289096d7e262161b5369ac75ea2aab691246a6af711a1fd122c4db51928591a2369475aa3e333f0fd8984dbde4a4d45a9a3478c89910926512a3125449a2b5099968a3132cd0d185a467aad8fbe44688d8d82c63b3f7a8a7d1e3253c23e3347217679588c91a990c62251aa301f4b5ab98c8d4493d46492a3416672fd68a763ecf)
(br 124
(br 81
(k 6 10 0x8f8f798a35322367b91b2511b3dcdb315a89a98c31a35f689059a096a848637dab43c861929f63ed095691b42484bed12c5)
(k 7 11 0x30aa28aa646691a2ba49636989ee6d4da248ca3e1ef3189b4413268af47d9a28d8c9fa3ed8a9f23e4f4c60de7da3f3d8982d63e8ad4c8f8b598c4d3625b1f0f79ecc509262b527a8ab44969319fbee1619a98a6525098cf6968ab448a9024c512b514b9ea622a7579687522496c2d150ff3d9fbee321e4fb4258aad))
(br 104
(br 86
(k 6 8 0x47d07133130f747d1398a2a9b2628389ec851d9f884cbd313ee2b0b1322c84693a59989212f7458397b22ca3ac64c498966af538a89d42d3d102289152ccc483bee7f19)
(k 7 11 0x424c92e6b187d3ec84c7ea647de61f73f3de2689030d4662264918a9193f6261f49ea54fd15183a35e69f23e8a92b22a8fd4d367e91f8592547de63cc8d1073188ea250779cd426321454c689c2e5e23efd26d093252a3cc8fa6e55ce633d2647de77b0474993f419e7470991365998c4e329d))
(br 94
(br 103
(k 5 7 0xfb4a9cc4e92b2422d6333b4ca0c4656a9313284899809ea257013d4faa3)
(k 7 11 0x9b0a33cb14ad0714c8ad3cc6456909488a344c7ad1c2d6273f2327da27574ccc4226994d98a5682695a9926afb8c8591464e9a48c9014d91b7a95a9998889a328b07324e021cc938c90b4662699089a6602132718cad4629ea568b12b49f8cbee7e6d1197d89d5a9198491933485919b197d32264b52570918a8c8befb498792328b10b26eba992d62707))
(br 79
(k 7 10 0x9aa6489135449922a280cd533314fc3ed126498a2028ccd533151478c844cf5fa22525628b1254c913a2c64a4cc648c94f49592c590c4c3e87d8a88d24a84b14a5a3646d32848c518df73544a8c988998c8449f5254248090147e624662a2334b83a642266e839159fbee6af3)
(k 7 12 0x26a04d9ecc632712c43ea7445531899e69b11a41c9f9133ce0f5513d45533318cab4a29faa3899425ee2655a1928b2664222462a44458c24c9b4588b14c87d1928ca2c58a64db219f88c9932522c22d629902ca74b1a49126489b2353284cae0e1172108e3f44ea7f1926d0679ac59e95)))))))
(br 123
(br 103
(k 6 11 0x2f4165a2448fa3448998a743d53a710f53453a46c348fb2b40d468d090a0d3a254bd20699345eb0b02bcad2a7c8f55e8246128dc952168a6c49a0625445a066b1e73113f79a5681a3e4aa9)
(br 95
(k 6 7 0x1034c9269d131262a34c8225a3314e98c7c9ea11e1b5269d68c2c4aa06224989269d688b5265f29b)
(k 7 12 0xbd08979aa449626f90c55e84c5ea992d55242cf36897316b137c93c7a88392a163446892143c8eda48d54c95e62f462a544c96aa989cfc4d9521ea4aaa6268b0a937842d3ad1254f91f22434d3daa5063150b09ea64f64f4dea9898d12c468ad4484b59eaa52606f54cc44a97a17a6f62be5472b0a9378f5153250d14e8f554d34f612c4e9527b1bd1244c4cc7c548ea4cc95f303)))
(br 131
(br 79
(k 7 12 0x1e445aa49aa64369fa892124c5233cd1640498cf43ca7e90bcc98a3f234ca6c689e618cbd07dc6e7a2cf4b80c8cb48d1469f64fe7af39a889a3e44e2ad17e8fb13a5ec258a9109eaa2994a87f1234cc64fd23e425e7354488942566cd03cda27fa888925648e42c96284498c84af4b3079426764257a10131d2d571fd332312547d157da7a4851af39a88da269197e89325fa7d)
(k 7 11 0x499331324a4c9163f4499329b95a5422e324d89924d0b56be418c8b256464da265194acbe934eb445f97a688bf45842c7f4183f9f48b4daf44589922e4295a55623d5191217aaf422e4295098a0e4227695a0c8ca4d7e225194ab453a1f6495217993127a9191a2c448fb1a52a930954ca6d520d22c4fa9d04f646419a64258a641e51b3f4fa39a54116469a5524a9fd66cf))
(br 51
(br 171
(k 7 10 0x2a45aaf4f9246d106f289233ed7b3f0fa2c444c164a68c0c7c89d6891f495193e606bf1f2818b55e8bd255620f5494fb031123ca32d14e823e32b5494fb11e49b4552cf1034499a10544a6c4653544b364a082c96a248d159a9e4629fa18cf39aa2441606c93e83a9121fa894a88946a6c798493f646899f5a29f)
(br 155
(k 7 11 0x22515051549128ad8c12ca224d7a4752179cfc689ea10568aa4da3446f44c0c4a9a24951953606bf12a468f22c4da163193162a22679cfc4590592a130344915225a23f45898a6d0f315092a0b03a8a6a28c4164b036296323f037ea24fa3d495163190fe9a9fa8ca259a9f)
(k 7 9 0x22c2d4d149cac589131f6bd3cd533f1127cc0c102d14e8f94aafc95a065e83fa55623d4d14d4689eafd2566891681c653a1e65ac644492b2512afb12a39b4552cf1623ed5244868bf4a3113033e83cbd5191fa8ca259a9f)))
(br 155
(br 43
(br 103
(k 6 11 0x465064e946bd2cc59a4aa9079479062a51695055d6679a3d52d11322cc4ab453a7d0a33cd7a4955223290a75a29b)
(k 7 13 0x17a3d55244d1668cc4315214a88b5489d68aae264cd1524e9326d2327a946072309922c45a6d524657a275a315099276262664a688459f684a54c50cb2512a255322664a28e13191054f552d134858c659ab308aa75a2bf03ec0e7aa89511513ecc4da1fb3d10592d448cb3566314d10f24c9f62a9f))
(br 103
(k 5 8 0x119132f5232b308f26e32a90919f89913254cfc793fa5424c599fc8f13d3ca6d522433f4e92ad1)
(br 79
(k 7 10 0xd12544f5ea4252a2753d455a335058a7a8b7a915255a2fd0957da12c50fe3c83ab462a15258c948b2a28aa64da9b0fe9f8f581864bf448b14f631491882a664b51369091e4990794cb462a7d1092652a1e4997a8b126632cd)
(k 6 10 0x9d2c49908b4acf627f2358a54918dabd1261ee2623b3f9193f79aa41ed262433f9190f4fde6d110b48cda2c4414da459a29d0aa82aa4f7031f6466121944ac664a4153d265a24659ab3))))
(k 6 9 0xf51197987aaa6268b1f32b13a4f4c5549f30320644cfb3f866c647dc2c494ca485ea3ee3313abacc1f29534656bf1192cd9a44d150fe7daccfa9f))))))))
(br 81
(br 103
(br 129
(k 7 13 0x264b50bd2a4ce9513210e9d5aa8484b14475522445899c224ae478a93396c4e8a933c3c0fa6750afe4e2350e2e65fc9c4897f430bf3195262cadef2514727228462aa68ec33385897f251164ead50911ec3938b1212bd1024251250ad50f19246438b1163252664e162204995fc9c62cadeef5)
(br 149
(br 123
(k 5 7 0xb13e43193623c8e9f5ea4258abd2a423a6f5e97e95)
(k 7 11 0x4246930c5a8c518d7a8704657ac5aa88cdbcc6a723254919424849e4c3628445099a9521871162d9cc6670c519e8e04896d8b550c5348898c8953798d4f1b0c53488b1342458b5508961889204d2224fa2a49d315226353c3c476020b1479f42ca4a2751d849a41e58a9ba1d664648085faa26998a336b11d80a33095e91d5146914d4252534987195490f11931afc990635fd045fc952b27))
(br 89
(k 6 7 0x870f591c9d1b28685884b150e8309ad0e327ac3c0699195e4e50ca1a472718a468c71b5390949c8cc6d0f01)
(br 124
(k 5 7 0x16a8916aa1254c51157b8b52fe7618cbf8dc9425b1b22e8e1439b9a61f19)
(br 94
(k 7 11 0x18c539329512719ea62d49e2726729c9cad4c6a1212c510b8e88f50c34a5441a3a87a8516237472623482ccc44ea8a6950ce493c76a719246908458f24cce632464911ee998e89922c4c646a787bd449d0b3dc3f98b09b38a7a1ca70c54388c96e4f090b530d099399cf7a987a8fb39272a49a453c650911b6196aa1244c648c7f1ee9b4d4539ef432872728e93c651701)
(k 6 9 0x48c6c93c040b29b3f562f516a13af55893111a43d3a6950c641329b5fa5414e84b15228e91b0f74f4c70f12b1d4864a43c45c7632a9))))))
(br 124
(br 123
(k 7 11 0x9e9154f542bd0fa264bd4dafc95846a9d92c5206ad14212b3e936bf09150af67a27a9bc555a1f428a8d44887a24753ead44a8fa264754dafc535862a43fa26baad98811ac93194d95a9c90a62c362c4c548834ad6a13207da6d0cea9b5f88121c43a9aafa34534ea0fe7943a6c489435361298aa55a07743ab58b25)
(br 83
(k 6 13 0x15b194943197a5995a09baa9317ecac554fd95c6431ab4de18df65fc7c3264a8c8a1c951956c544ad4229a92a628d64b144f65e8d831a2c45bf515236c5898b34acc3334958bd459a6330f)
(br 98
(k 6 8 0x12b618ee7919c5ec2410aa926e3aa9a8961a7c4491b22a79568ad11a20d5b1b9283256652d5a790ad92a6b1b7d84bd253cab61287)
(k 7 11 0x2fc4f8fd5fa245689f2d440d5731afd126717a568969928d3f4cd2128c87d3ed1aad06d4d86346a6a7ead5128717e618a97d861c4c469523fbed4226c44aa64a13ea92845a9862d4d2898c91913723289d2ca5aaefb439fd5b1516a46450af586849198193d17a5a83caf58719ab83c90944c0d471424a875204634499c87922568fb3a8fb449dd7e1f684a2450af48cad422612455197dab50f0b))))
(br 89
(br 83
(k 7 11 0x24a7f4ac1426f3f95344d1a6288cce42647b3d504a4d0d2b31c040c695398d23f4a9a34c543b248fa164649ea6e9192e3a17a4cc8c18e92fb8084c9f6731024492a469a47da1d932709939905102bd4792b09985c6c4ca0262c24de49d2342c4667b1b1121a5024f636264814e90184cac4c8999584ccf4c58d8c540612204994ecd4c70f)
(br 67
(k 7 11 0x26a8092726b3711b9abee3e404ad8598c8da8e9a91b808591325a9f735858af9f71b8fa34b11624548aa84b122a795699215b67213578089f324968f284ab66e40493a36c913e80cd5f67f0a4bed1206146c95921a441a244f5f6c98d8852b4c9226123ed091093eefead0fb4692156c04c9236a0a4a7dd34f2c5)
(k 7 10 0x25489314cd51c17b093499b571622f6ae2f4c52c61e51c5897b5780869649dc2126933434c147daf4ae404a932489274c727132588c9628b105e9e6a27f162fd314588894258a4683ee3e631f67f1258aa02773cc9cfa1092b927426028913a406127eac59a9f)))
(br 138
(br 94
(k 7 11 0x990f7526264f5497da8448a3e8490b07da4a3e7f3c8619fc46a9d52ad15a4f94e1063cab61230ca789856a1c48a1254a7df6c51221ef4f30c50a9cfb1166194e7dd24d231423d8a4d45b31a46122fc268fb35234298ee7f14e7ba6d3301021c9b094c90f5090921ea71529f6283cc85532a7311533cc255b19)
(k 6 9 0x4ca4f0120256a1e7bc4c43d424c55b191863e88f9e55a7e8ad8c8c962844a647da028cac443b166a9f18a0c6a1315f61170f27e3223d751e456a2c488da468ad45a9c8f83fb14ad89bde42a9))
(br 145
(br 83
(k 7 10 0x42d0f314464a24c89985a03211324f4998e8c53d61e0c64c8c5464a33d908288ce34cf41d5fb1f08f28434a2e7b0f95aa48c9ea2364664f3d8e93d47cb11264091a45aa55a47d3d9589ebd61e1f4469a49b08b3e9444792637ac44591993a848d83b9fc638787754c6393a6602bd)
(k 7 10 0x58c84415624258aa910b2756a6285757c15ebe5118a7aa3f0558c0c4ad038f87ad5e1680861a1f0b314848d20fa8124469abc04ee3150b167619164d6130193af47e87d3f8f53ee4e15a5e99e3e03f9dd7b354642657b278083e901489dc619f684c9d8a9f))
(br 152
(br 94
(k 7 10 0x274f52b42fd4e93895a9e1e133513e848afd5b0b0a73493584909488870fe7729d330121229d52c522644e028f885a56670fe8598a77226a18a8a64a8aa656a787834cad1921ea923e858bf80a648f89980ad485c249abee4e5f)
(k 7 11 0x3148088fc9d5a14761a258a11aa710f5391f42e4e0d2897b84ca9c44d32f74dafc64b152b2b0993253a8588b8085a95a81264c97b98a46d012a6958bf9d89b89bdc9f2fc84569128592d19c6493f09112c362862c3c858994750f8dc849ea3e16e4e1b6964f55187cad4e0f587a3a5350b4ee424d23650cf51ea62c861e6323c5698b130c547cadeea9))
(k 6 8 0x17f0142cf710f3de4a8cb153511342c8ca7b2b539eea90fea8a8e4644c86740afe164751311d20d6a56c9492afdef03)))))))
(br 84
(br 123
(br 122
(k 7 11 0x4db0cb729c21e7f20d6f431a24c97a8f0e631986c510f4758630d6e5393b2651e44cc3628879253fd0c87a3cc5a69ec2442b6870f459a25386d06b8e9fc4bc8e9fe7f0f61a24484a1c3d164c8a5c3d2b0e631d4d4e1b446c3da232418e429fc7411a6329f2113a46b453f3fc3d8731)
(br 146
(br 97
(k 7 11 0x68ac69112f536123fab418d126787b1fc1fd5a44a2e7e1fca733da30f1364748e244ad474de0d1a3a3a7f41868cc4cf87c6c22c9fa9ee223a6f131908c5116599fc3cff1327e2251650c9b6786d22484a1ed104ecc5a250c854ef30d63cd8a6796f03)
(br 91
(k 6 8 0x122ad22611e071d29a469035685367f038ea0c3443194d45a44224ad9f9a273a182888931cfe270f)
(k 7 12 0x344688de1ecf91e71548ab4345268d83db468689837a6e7b818258f7038e88b24ea8b4498c850315a5098a1be633f79a6c1a5424a869688f34db3c4a8cf8e93a474f30ba915a88321e89a06534cf958679b5e66f62a3c4986f11e50a4e561cd2b1221bce6ad091318ad39c3e862b4a6cac1be7f1d2562b46f2c67f0f898c515b3126e37a1e89455e6a7)))
(br 137
(k 7 11 0x132af829d42917c8c5a6c84629210a75698a6d0c3799fc3ce9e31682284c561a467f2d03aa84899ec74345222851618a50a148922c9ba5a9ea454e17b3d314d1348f318a27a969bd5b5918a689a4629a22655a910a19ec74ff1523a3151e14ec529a29e7ad13492143c505232d4752a16a619173d534568ad688f99e856be69b0f142288ea4c89990c745698668bccff31)
(k 6 9 0x536424f60aa71264db3c246829aa3a284478f353b144996e53ab42b522d18a8538635b87368d4c47921539a2f39884c94f3d25a9eab5f31f))))
(br 129
(br 103
(k 7 10 0x1254646b2322ba4ea118a68a321632792858c6425563258e88ca644ad8b093442756325348344cf1f1632548a3c23c8b09e9ee4b1d0a6c64478ff2534bcc494ff0f938878c33468f1923a79834b461e476af253bacc475a21a30f8c8b125482845a452b1d142162730ee8ba1c3e4ab7)
(k 7 13 0x5a859cf435d349968c2c918995994713279a0a48c8c22cd2b34a8fd414f3448a3a2c85a8e997aac4489e633863414f3232bd84b1444925265ea41458c8cf98f8550da9116282c244dc484b7478984966e89a260a3f4f9224d6c362a7c5996a2d4d1166c33d616224ad112b53463eb7))
(br 135
(br 103
(k 7 12 0x13d45b0cb30448734a9a31d9e88ea5662fb07a3f9624a8691cc29ce659ac67e1dd1b9088b2565614ec3286b711a27642282a3aa28d82acda3251167993f263214993d27a4ec85662121e53a773e53f484a1adc4a96290a9c26a9d9e82648b3b94f3f58a42b33993714b9a8d73d4858719)
(br 83
(br 88
(k 6 9 0x48cb31f6890b39e93f224db25092a565b9187324e7e59b148a8931fa3157a739f89fc74fd59c641fa5e9cc5ea4e7e0b6414bd45cf64626a2667f1d3f566f5)
(br 74
(k 5 8 0x7ccf4c52cc6293d5996c919f259a2c79844cf4c69128a4fc893e67a629052656673)
(br 53
(k 7 10 0x8ac64f5314919864c88b318f559cf4628b39e8e63ccce2b53d458ae891a6b143186359cf6364f525186599e71911b9ebd53b212624944c93a45c4e2a28661a27150c32d9172308b4690ab39eb444f62622e32f9)
(k 7 10 0x2753f0fe18cf333846c853a3ec8d08c96d1b4d0e6bd9fc544e87b24cce27ec32d89d39824ce61bcc32dcfebe16c399551b10248912670e63fa74c63e47c9cd7b3d11b7a8458b38dcf5a201ecd25996c734e8b345cf65705))))
(br 91
(k 6 11 0x1214fc89116b315a9286b4c4698c834962a1c6422d27135a9190893f8ad22517136181fe7a1acc38ccd5f65c48b24473105a1a267f68c549f8735a8b3619ea3e5f62cc9e9cc2635d9793f9e9d5a30b)
(k 7 13 0x89093122899ebec79a432507f24d6624d7a3ec8b2ccd3190b33f93ad10b39e8275325aa122f4ce738c83facda2264d17ac2c9f9667d9124f49d9291507dd1ce73f13f8e93a7eace3224e85c8c3ec9993acdeab112b338772749aaf612c50989431309ba24ce227373fbed864f444a46f558844cce2f5f684a4435913a384ec4d27227373f84c5f295c4c2b69a5ec850533b0d8a9f))))
(br 141
(br 83
(k 7 13 0x893f491619266723a7f056dc51d091b8cf67e244893388aa7aad474fe631318aa7abd1a211ad15aa427e8d1484fd3389eb44ff0526a474c9031a35927f348fd24a7a9a31d126ad13245b24e60fe631fac5489ac7e8ce325362b43f8dec933c4c99f213f4e618c750e6cf48a542f4cf398b3456262425acf4629eabd4767e0b6950b6c5257193d5fab1)
(k 7 13 0x7f07f4dab44984662682a2493338fec30fe48c7c3ecfd4486b3edeab11f64147f61b1415d075084963a3149ebee8e770fe9592148c1c349228e862c84b59599d2624b1d4d92b59b3c224b1488fb285862d430e967d9fc911eb0b12622a9098cfe2d4d139c7d5a20c8b1067327c8a8ea44c95449622544ab459e91b187a9a2122d18a9fc56a747aac5921a31542c4f5a292b3e3ab7))
(br 147
(br 57
(k 7 14 0x42d1d05aa3d31284909fac553cac5399ef31922c6561eab1a19e64551918a9e9213f46d20a4cacd2a2cd632b262f35391d071484d18fbcd9e471431632b3cd1e5b8f520a27b1d8cd0c62a7a414752652a1ec89132b358cad4e5b18a8aa3e45468c7d6e464d118a9e882b152a23cfd58cac8abcd4e2451d3cd9f4b0b38593d8a85ea44c93cd621669523a7993f5eac54efb)
(br 69
(k 7 9 0x48cb3166952862b646599ac3ee46839664f5121f7232cdeab113e5693179890cecf39283ca42ad0b1a48479a53190bce32474f3162917dc546183594307489198e8932cc33b0e564c483b443460a0d29d90c946192a5887ed951590c65e6cf)
(k 7 13 0x9127ca71152d4fb19ed15b89153d0c2b51d8496a50d0b33da215ab54241e46d8a99ed1a591d7da4c7d9ea05acf67f193d63b231a224a9d1f6849a246b24d2b31093ed1e424b55994e928b55084ea9d8a10559b3da20a7839f692c548ac25220954c9a25b4dbcc212ad476864bd217985b242f3928799a26b0f38a9e5f6c3)))
(k 7 12 0x44cb35343ed5a63113989f6752f47d9662452a1f6754751223a7ec4c2ccd31941c888fd89a328ea2447966445197dbd68eb10b749832ab51d3cc8e9e656c84fe51ca3bf4890b35ba4c3ed5a2b5928ea8e799fcba2dcfd24c349867f3c88cbf51d3cd63151117d884a3ab11225163a95928274b1349872b47632cf))))))
(br 90
(br 129
(br 123
(k 6 11 0x449f29ea8490a3ead21290b444d856cfcd14e99e1eca133d325053511e5b98449c2acd48d4796e4d95a7b4483aa6c4d96e50c4c987373fab5f325)
(br 103
(k 6 11 0x17e43c9422d7e3cc8343c644241de0a122b75fa264a2fc9292584a1da2564692c4bf2dc408f320d12878ca741fc8f939191224ec956e13b1f03467f3d2aa364ec95194384f64f2524e43c6516a1)
(k 7 12 0x274448db3f14203a95d1e5ba2d133d17e2750e274b111ebf13a5e8893aadc1429d142569a33f3d8a123d122b5f222566878cc2c8ca7a848b73e4ea2dd6224e8f2dc870835b88ca4af943c6c8e99a21cb756c25122fc1fd6f232cd3b1f)))
(br 123
(br 104
(k 7 12 0x4c40fb014c6360fb018a879c953189887c56f2891314045ecacf34d895cd441935958cf19e3da3de621c7ba1c9495cc53a47c29b433dc94a6c553156c2420cf34e91f2373129a98a2b4322a98c4c4869af353b2414e24d374d9888d9a9358f82b69b318988d03ad35361fc8d43ab64af9)
(k 7 11 0xa192a6211ecf2a661a273180a642de02c919e27f1d0fa488cf40cd421c48a3c9b8a8c30773fa4c8f67a6602bd15a54c3a9365088d053c3cff4d4487f56c4e6226c8d2c618e564d9f441a844d8af9574fcc39b88b41d0cfe117435bab64af9))
(br 69
(br 103
(k 7 12 0x4641a43ccd33d8ca846884c67b1907193c05321654f4d261c9d424f027c9d1224f2b5084ae62a19a4a168c148ca0248859c04714c879a869f90946696a768834ce4a19e6993e479a871950a1c0c38c91990d54d13884e927553456e4c5fa1a250d32772c63447c9a319a1a9c34686b78784cc0454d43191320cec350c841f4a1499311192ca74a1a98630b319a1b464ebf11950834879a7e698ca857ab1)
(br 128
(br 147
(k 6 10 0x29ccd14e95a6a4d5f68716647438902a12c63226ab184859a1cbf4caf4668b127aa1142cd8c859a1c49afd320fa9d246799fc59a4679a9d932119253893278ba18c935f879c74a1c55072cd0ed1)
(k 7 11 0x21c2cd2b8ca1220e59a1d32bd14e21cfe5b850b3633210ba2dc935fb442c48cafe8e1f498afcb153848b4498c856f0f0599fc848fb1b4b34c8a12ce3293439132249d334b11fc5895a44a4d6e3ec2ccfb40943192967dc2489966c923a5eac45eb354f3f))
(k 7 12 0x6904d68a251908d1d46968b24284d1348d12ce3234592870a1344d206950c84d18c90f44afc8c912cd127928898c83cd4e464f683a84899eac42b4c94381a532a11e61a543195e817e79c964e993242c4a71a4c3878a17989956c664210e5b8bf8dc94508992861e56c65f229c5b93c24d6e5d08798d4e4749149afc48909568a764a1da315)))
(br 135
(k 7 11 0x27a9899ea10b729e4629ca16789199eb184858a3cbf4cc04264b129cda27450c845896e53cfe2a20ca724d9f190b7334bf8c819d43198a8672fc8cb354e232bf67be4678f921667a856e0c99097e9d478bf06348c4c3e4c67f1224e8898288514367a4492a6295a257e7353b441124c9cd3a2329d4159e27a63081319fc19280cace70507f44b354eb3)
(br 141
(br 63
(k 6 10 0x67a8450c648ca124cc042e8898c6891194c57a31a8431a161f6638aab50ef92126484b18c8aa02b78988315a9326cbad12023460a2e88926280a7ac908fa2af950ab50eb3)
(br 51
(k 7 10 0x4397e66a244497e2259aa716e8ca2a85ab421687449263f54e678a710b47d128733cc6a102c67f09808aaac63210e46526cf50af4828242cf50a4c899124553d405269b5b89123282a4d4e2a67320ca9a6d7ed1)
(k 7 11 0x4048c853cfe031509980b3c21d1216e43a848aab52667892a3298d4d2b1197d8915f8dc2848aab50e66cfd4ef92163e5355099e2048933464a1d4eb3093216499129b12644a856e214910d28ca4c49c154e1224486f11248adea6a719e849f24f4cf3487724f2b8ca4d7ed1)))
(br 104
(k 7 12 0x10910e9da198c48484c14fb08ec550184d2cda67a4c9fa0e2859ef30c94250eb30cf33849c64c94e8cf29c6499c499315399f0982844a9c1fa895099c85a3a5e95b091021074c63e67d2e126487f27264cf5129d43844a9c47d125399e6742424d2b84847d03538ca757e73)
(k 7 10 0xcf14f05212870a119287202cd9f8cd8482c8f334c853a7f0cd126b14843354258cfe3227f191264d9869923a2c66b098084ca13311628297e33c32a1d324fc98c542feb6598bf98cd613012425f962274b136921598b14fd2167c64e6bd)))))))
(br 102
(br 123
(k 5 10 0xad03fa25622fd5a2249503dc9692849134951f44ab56f030a780af424513538538fe5bc7d5af9)
(br 128
(br 89
(k 7 12 0x11d464539b41238ca854f2120e8ea4229e467f0f25398684a4621d497d89f0f2a12424f4bda4a74b65252b3cc6d0a750c84524fe90c8c43a92fb16e50891c14bd5396d1727087ab90b116b70a192845a854f1990c6c8297a4f8fe11a9d2123fa7cee24b3f5b82825b95a24958739fa854f0f)
(k 7 9 0x49cad232b115a46562a70839653a56962b711b43e322c4933cc83b0e4e1165924a61c9c0c32ca2d431990a7c4f94e1432724e9f2dc4f5398789f284fe45a9e4627ca71fc5394284830e7aa18ca2e0ebd))
(br 133
(k 6 11 0x21e1ce7ea72fcb70266330f5391916e539270f20e8c8b7879cc8c9fd5af916e30d1b1f30f53af453814512a7878ad23a7a89d2124ea9e330f3facc848875f8aaa9aad30d6f03)
(br 143
(k 7 11 0x41c569e62d8f37dacc4f85ea9c9f838488738ca9c1329329ce648ab5f22849d2b4b729d671b1274653e5688f24e9f5f84fc156e089464fd5895a9f0952253e1fd5ab79185bab5f21e69f2dc284ad398fe870fd1e65b0f2849fd3eb10fe5ba756703)
(br 88
(br 158
(k 7 10 0x26456c644c9122256f031e64c8f3266461fe0e2a29a9fcb73f51214232c84284894cc0e329f13e3f88b2327f5391914e7f83af48792114e5b1f62148953c3e3209f819e47322ca77e8f513e87a2445ab56e3cc3ede72713a24af39fc3c4f95a79c0cfeb3)
(k 7 9 0x266330324a7a8f57e8fb22681bd4fe264a73ec2251e17ca7509f68b8ccfc2271945c1c284f52b51629c43d4e730b21b55a8b8c8fb2b493bd4a4a1e3ed4993c9487a064fd034593f43d4e10f3f7dc64feb3))
(k 6 9 0x10716e3e686225fb13143191234f9075e9662251945c9c4d53e5e96646642284892cdfb1b1122265626a894f8995e89ac644a831a751b4666a895987da327f2427da568c9cc8c9194499df30f))))))
(br 129
(br 103
(k 7 10 0x61c64488b616d0e2450f45afc142553f50e464fd4581dcff250fa16516216594cbd44c94745c651eb11ea6891e18684c64f5344fe57d2316d1d0fd458fe495190fb3d2dbccae1a31911aabc944753955e4655d06345052c4689e61ef53bacc2c9128c8abc661205b30d5d211431d1124f4bf34c3c28672448bf84a464ab7)
(br 89
(k 6 10 0x1624c92c4c9e67b30c61cdc2c84c9f5061a31f24f251629e987197995c3160a799327707f3e88961a7c348699ea3e45a1244c448f33d41586b7)
(br 145
(k 6 8 0x11f0f52b9272648b1dcf6b10fd49cfa1f4bd2b63e30d092f58a9f186314c38c89143ca119287b164a2443fc263eb7)
(k 7 11 0x212794d90e4fab4b12fc6284db25093de4a8cadc08e509fd0f568928997a8998ca3d624641fe7a7bc956e2163d52521deead24a8cac415b253d5ee2b67bc958ab736cfc338ee438917ba7e21e9a116bf27c875689ba1e7f42cf71196193d2fc5fbde4a3d60b5b11d7b9098c89143cf792d356e89))))
(br 123
(br 104
(k 7 12 0x2125b1e7212169ac3c2133f929254269a6d242849ec46e4a8492503fda6633587a24cf2022661e64c542662a678c922443e62812654ebf1098aaf41fc9b9284dc852524b092427ba690b26c649fe622641e4ea648834c9fc4d8c93fa1e2aad)
(k 7 11 0x30d15224cf29c4d92550a027aac4538fe5fab4808597a8c989adc848c99085b963491625bc24c93685f9a50914e44d6ec9988b744849692b12dd9e952027a834cf489b1429cc334a1209a774f4bf4cc062a30d9ebd))
(br 135
(br 104
(k 7 10 0x1cc9fb0e168aa3c30d138aa7c2662aad089a7e2a1868b67afc1867911a4cc864e1332144cee1ac3e9fd3e1fc8c9dc3f899464ef2167acc5988c99c731927f6188a9154fb0c79932b33592a13244a17310ea319331514339b3d7ea7)
(br 89
(k 7 12 0x1fc213193f9a43ca1292892c84fe4f42c64a49a172b24a61925464f54cc851e1865b4fc9c4c9195891a216628fe6924cf21fd3e41424b197aac44ad217aa3279679dc33e4a416122035d2269099f253ed093490b44c3ccd485942203593cc8586b70e62d94218cf3266422249911a5b98a6910a798d63d55990a5719898f50d22c90a84cae0a0b7564d28ca852aa7)
(br 94
(k 7 10 0xf5232c513e53c048ca12116bf4c8fb2fc9f039a048b5fa9cbf3109f132849dcb729e021329f2dca77ac8c29c5897e998089929c4594e6908f29c8b50b0e331518a0e6a71262fd1653b0e323ecc329deacf)
(k 7 11 0x123454cf2b467afc2049933d7e62986a72dc8c99e5f96e46433d6e6918ac95383ce4e3ce3267ac48a91967afc5fa9c3d59e494f5404d21a4c38c889cc592b745c843e87eac4c548901455861eb233cc48e02c310161adc29b3161b144c83cc55871990879b0cc51f64f64661adc919234cac66a9f))))
(br 141
(br 89
(k 6 10 0xd2b70b12d9fa90b3c404ad319866788096d6e7312330cb633df62847916e5b0b789962fb11e02568919e45b226828a891cf2c34f8416a30730d067f)
(br 94
(k 7 12 0xa780a2c5399c538a761901849a27f18a1229f689571627f17e5ba46022dc3fa9ca315084a44c34f94e464691018c8989430134c84fd212914589120c41d1c539a24f5314ca13013fc1c0e29f29c26871aaafe0213253c05ea484792fda229d8a6d1867d8fb4a87da458a1cc916889324248a2c689fd42cf)
(k 7 12 0xcf2b41f60e67889186cf5095abf11330d7ea715a648590d24c4b3078099eb71625387ecc44d9fb075f96e2fd9e12522e0ebf116b705fc1d232c8d241d2364a9c5b94e5fb3e42950b136922465fa2445f962fd338fe3143153d24c3c98d2261adc43932b19a8b13f45894e61c6480a3e40586b723229d92c590a7c234a13391620cfb33cfe45507246a75684993f1541ccf09f22e263983aa7c7361a9d7ed1)))
(br 147
(br 63
(k 7 11 0x91adcb130c458a10b6f3928791e7252655a22d6e0d64ac8cf35392522d87210f323283c05322649b1323cc658631458c0612bd0f334a12449623d458a0b0110544a7c494d2f32d8f31e7253ed423ec690f34993e7d079cf6028c8b756b0cf2b30508c639d4d4330c3c8b6f35e88acdcfb186472844f98679568619e42c87d3cc8566d1)
(br 69
(br 126
(k 5 6 0x254692242fcb367bd45f96661c6441c5f96719679193262ad1)
(k 7 11 0xb14ac5894e5b8f367acc3ecd24ca12bd15a5991533d7ed10cf2e8ad4392a82901588bd2032b3457e2f4d1174569a28710195c1480ac44057a4065668afed26d16e5897e958fb265095e884af4ad19e12661da62abf68a443d59e809151672530e924c53d3d5011422fe02c30b3959e725349232ccf319ec3155799eb250aa3ce62d18c8b31667aac4ad098ab52661afd32454d1186798d12b53d91c059321))
(k 7 10 0x19eb112b8399ebf0a13258a41d7e1ecf333c3ce4ac990a9c4c8a76188a97f01849152445397e6d7daf45688ca1c955388fa1c9333c474c93186321e56a75fb441a3012032b42e42232fd4854e679010c62554f2b2d856ac46d29df6b3)))
(k 7 12 0x2dc678c95bc845095a5999e2b490c04cf5b9742dcd26499e9508aa0e679a519508c95b82de423fb255a870876788728ecf1b451deb218c84399e590a3bd5196793e8332441cd2a13f850c65fa48cb33256eb1)))))))))))))
(br 123
(br 124
(br 137
(br 91
(br 86
(k 7 12 0x688d633484a46aa0a99bc8d3fd7c45afe872911a54ca99bca5a1e8d3f8c72455731044a1c2ac8744a46be1565f92c8da689111663a1e8e2445f92c47e96287032628bafa36532524a2854394c543f98e2a943948a931e3eac8d12ba8b2a455988929a2a126668cc4638d1a98929a303afc7d2229a55cc445ca59b3d)
(k 7 11 0x28498b341312867aa961862a355e66c3c3144db451a2be9b4495215e6691d0f4aaec8a85491b31a68a99eb24099986aabd50894956cd15666d366217b2945494a634d6885385498f4750a364a08b5d8c253855b3662950989bd5212b3166a242394e9895357e3ed12be948d12a51a5ea867a91))
(br 133
(br 138
(k 6 8 0x27aa12b41f67a1f69ad10549bd4e28d1e2a55ec507995a53d22a19e86f62c84b596b5686f24da329)
(br 158
(k 7 11 0x3a86b48abcc318ead378bf49ca4998910ad2ecc953d7c57d22bf15214e489bd8eab9fcc45498e2b5322843ccad326bf3117657952509a54e2b5860d6ad14e61a852257cbf1565fb1c30c5597b5a57937d3d2264abcfb21)
(k 7 11 0x3f87f68ca4246aa62c8414f5f3795e5f8af15e51d6a1bd5b5f16a5755abf3f9573117a4ac750619bc9394a448d0ea24d1122230d5522bd50821d6a55a244684aabd9aa6a04244a12256a534244df535fa4c28ca161844d356b473266229cbb28c19240a9d0995abd8b45)))
(br 98
(k 7 9 0x26e64a8c5090256992af18e548ad15b53378ad888af64aac5383fc95522b4ab29c2acfa2ad0f256393d0b684cac9e87f56857d035d46cc446846d1cde1fc14f5f46d15032557bcc37a1e429124589e93156a2c79a6cfe2b41bd5a7f08945c3d4612114240c953145ab55ec3)
(br 84
(k 7 9 0x23c4f5230f09ea84ff4708ac85295681bcfead98857d2c1fd035f050a355f4714d51d5a12a50abd1a6f92bcc509124f511326beab13107f87cf51209157cf5421fc3795e43c6f3f9aca10de2448b578949e66f3fcc55ac3)
(br 161
(k 7 11 0xa32ec5d992b52b42d4ad8789143cbb3243fab57e2d47f16a22c7756c3c22d5a15a5a9dc5692266a2cc73fafe8e93024cfe7d2467a5e84c9f4bd13646aed4e252d103fa24d146c956a14e21ca763a349b24292a522529f9bcbf63929669fd5af315a1e6bf5a8bf5188797aa30f324512b5102448bf43cf24f44988937ca59a454a3a648110e895aab4fec3)
(k 7 10 0xb527aaf1a2bb13147e7aad09153850cf429e7b31142568ef2557bcc57a1e7995aab22217711438912b4bb2565d93f568ad43ad5260935f8fe52ca7dacde9109153894d55313fab58611548943591762fd2b24b3f4dd6a932624c69a4de526f798bb222444889fcb556aac4494e4f4fe29c206627f56b0c1bc8192891516621773d90bcebe9b))))))
(br 146
(br 132
(k 7 14 0x559b4b5051dad114d96e950c316e798f3619746186196f4d48a5633de66d44aa4518f354b142249b5592b3cd5e09bb1a452b3cd6a2258a7d25e186a3b58c321e2228603937a4481a6bcc8fcec12e6394675aea9b2f07728cde28d0221cab88d7d360fe50e5e932aa244c73bbcc57cfec35487b186752228912f379e58a2049794d99a864b28621e662868797c456ead)
(br 97
(k 6 9 0x314ad12253d5b110b72a4c5a3a0a15ea392ca31365498a7756c6ca799e2a4b7315318d85a95a9b15e1429167aa456b167616a9b0ee67aa457b15e70716e628a10895aa6c24542a91524bb169f03)
(k 7 9 0x4ec5d95b2f2dccf11f5d952f326633ec62a5e707067a0ec5958ad15b2131ca38c588a6a8322a2b622a39d92f19ec518ab78184acde40a6c1760e8a90798aa42847d83cd42774b83a2a12b0711a81a2b15e6af)))
(br 143
(br 102
(k 7 10 0xb51269a93548aac1fd0f57bcc4996a2d56e89040a6af357888a6c53cd55640c87a9c4c52287ccd095ba541b4954993b40cab2a65549ecee86930999684ca067af33f888cec9589e9fe76931054f51199a06ab081828819ebcd36043a26135340d6ead)
(br 132
(k 7 9 0x6898abd153454fe4550ead0bb5e893568c52a649ab62a0ad4db465b2f0fa4b52a31c5a98e9b5687d152bd103368875198ead62aac548d1206346a6959685d922d15e9330a4cb65e0975594c0c1ccaf089a4ada226aa8796d4d5ab7)
(k 7 11 0xb1cbc4ce7b3b152f30d12d6c6958ab2de662b4bb2a5e7051059784ae6a64aacb70c955c16a65643eb252d243352430509e91b6331c3de611a09131c44c93eaac628c54d511324fa2d55a4d5a28708d9a93521e81324fa5abce76af)))
(br 131
(br 102
(k 6 11 0x7d9e8af26aab2deaa9522242cb721616481a66a9a24459e56f29aa85bca497c467aad0ad4496e2de1e15a4ac2c5a95ac3122ab2de3731)
(br 97
(k 7 11 0x9157ab4998f32ab03063aac2d22a1116284c62b5525b86897a514fa91031a847d9abcc9f8eead85ca45a82ea447d216bd10b3ce5b3104f85a1e7995f29f350c70b48cf5422442166b48cf531568c92b58b21091aa8184cf48cb43ecd496a6b4950850cb535689214d58a2d4a90a196a443e8c5a6c3c5a952c92b6631b)
(k 7 12 0x11b16a1321bcbf5396b0b908b733e37630914ac3fab61667ccc2ee42f3216819e61292d50695c2d4268829e432b628879324a4fa689cc21d5a2d54242da2830a187bce764ec63c2c346568d8632d448b461683242574324fa56d36375313587a42f398abc16ead316664d4a9315e64d6564b62309)))
(k 6 13 0x42c42c859e697a6d6a12a4551e24cfaa329c19f6b24e2a9b5e89b1024890f0b56c2422a87cd59e11e19e831d49150cf52d142ad2528a9f456c2404c92a7320ec73d87cc616af)))))
(br 104
(br 133
(br 122
(br 152
(k 7 10 0xc94a9cd4ebb09919e955d8990da67a457ea32523a92a4ad2d15321f2b9eaba7d4cabc53a5620c6f968b725696b246f368bb11e1bd4e3db245ba452b43d1aa914e43d7617c7520c33e570f57884a044a5229310249a8e9aa657e9d)
(k 7 10 0xa32bca946d270bd15e51b3e5626a9d13abd93c240831bd5289a684aaec3796e61aa67e1769d16e1bcd67daa44c93aaf838af2dd9f2d0913589d26ea19f6a99f8a92ecb7448324bb96aa4554992565a3eabc5797e5da760e26abd13548946bb13a4cabc57add9f29))
(br 137
(br 138
(k 6 8 0x2dc7dcfc95a5221c9925b719f9bc286e24f47d34abc326a6a38bb3254729851a4448a86e2bf2621cd2224d472844ca52fb16c949bd5a7f)
(k 7 11 0x6911c6b1f4a13ec894a449d5e0fe579ec7997ebe3243e9ec894a57f3107b9483eafe422bc4c8934eafe62b8879cc49c8bf7996f290f3af8b62457e3796f213fd345f8f32b456912913f8c92ecaf1424c91224c2fa053a16ec94aafc4ca722a424d3abf799fe620b728522bf292af838f306f2dd521b57626ca724c89638612748948dc4489362ed0e5ba541bcfb5682a4dea1799fe7f2d))
(br 125
(k 6 12 0xb717e99a4ca30a32b69a05ea3cf64399e9d13a56d36522a467aecad9686489321d769d192a30fead8ac24438fe0ad8a9fd524b529122244ef311922b4c93bc5546c3)
(br 131
(k 7 10 0xad2d4a7126bf2dc4e8aaa75222449d64894a5a98dcce64542453a3e9432922aaea4295848c54a6c86c615a9125490a76a73141abc2b50e2fd4e26e11b3137a9ccf5484dd494d53a5b19256c848aa4233c7796a455ec3)
(br 132
(k 6 10 0x13510f3f1262b5929688921e9d9acc440a6a17aa35a952564988afaaa04438f65550298cd53acf0a71468f5e8f62d4ad4389d0b54ea1cbd9a8a92b4de2749113a8f6485e95b2f1223eafd2715)
(br 87
(k 7 10 0x142348419ed22264fa93c545189d41883a18318b6871ec6f26a835091549cfacf10e2fd0f3d8cf3786fa988707d679bd4616c1f5924089d284f70f121a7895879bce621c5f2b621f3d534d27b25e4a95934b3d0731)
(k 6 12 0x5a94e6393c4197a5d94e6397c8f17624ca35a9bd0f04ea0c6f5d96acf067a853a5d8368de992f5461a434a4d6abf0a32448a912b5478a32d59e081338c6a3115133312fa4c102a367a6d7f27)))))))
(br 121
(br 137
(k 7 10 0x2ec05f64cc522a716a2d4ad6397e5354e07b5697e9d2429fad4ff430fe204c9538a75ac9c5d9255a8b5a08bf15f37840a757ebb9887f2fc3797ebb0fe5f8deb5a6a6c2632d28635a634d3789d1224d9872d28e4988b4953137d34fea9)
(br 132
(k 7 10 0x18d3b352a40fe975e95225b071933110e25a98a1d924bc7f49a5d5a41c8399e4bcd56b2709aafc4885b4daed3a26c9399e19e631fd0e0a27b4da756a08729d02498934b9fc16e624c4be2d4f64ba6d5a4d41cd2f3b8b593a4c9a87737b0c26e6f61b3d5325)
(k 7 10 0x17acf15b1f4bc0c33ca70fa5ea5d6a21ca4ab2a6a529356c1c5663e8089733c548516ce9086d2a6f71f5dcc60a9b07d2760207f98a7426aa79899ea98788d28453887a9e6a25ca793a743265e3788d878c943c879bd4e2632143c6f67aa60ec3)))
(br 151
(br 97
(br 84
(k 6 9 0x12149456993050ad92c24206914ce4a4a464a764307286838ad98c542753d4b89d1064491b5d4f4c60de972867d8a67f1f65ba0e7e2b4929ea23475176635d4f5170f)
(k 7 13 0x2034310743d1b313ec7d2842870f46b24b7084a2b43809f650af44d60e0da8a9fd5a21287a0418e1f353254e9d20212e7dc06360dead8488b878ad03f92e37d4d35a1c062aa30fa4c4879353262b4326a41d927d4c90f40d075091520225c5b83c9d354e91541d5aaf))
(br 87
(k 7 10 0x47ce30309a98c97326871510912f2781c1c15163c1e76a98638a931aa631d5356c56862b4244952865a4a50949d5b0781adc46c9acad4642493a6a5bc56a60998088395c54152639e8634ec3e862020fe4391c9748c9ca912a50ade06cf)
(br 122
(k 5 8 0x10743c21287b3d46bd1034b8839032fa0cc920e1d6069111a9ec3d52b7)
(br 132
(k 7 10 0x274bd0e2455523ec9793ab449d6a24e8a9fd5a7d23e958a1c967e15b4317a56cae2a2ecad13b2b98a6c28c51cd53a4d41c57664d356a25d0713595935a1c557a0f3510a38fa2a9b1438a9c4989f72756a1c9a8935485dd356a11e9d202a326d7acf092a469a1f68fa4a91968a726d7a4c483a2a3ec8a9c52e8725a808712866f94a9a8aa455ab7)
(k 6 8 0x24a975b90167c0d1517a5699e3ed2d2f44b9f6ad49931126818c6a13ed6f0722a22aad22abd8092b26a2d44eaec4c95d94ab5265bc56629b)))))
(br 130
(br 97
(k 6 8 0x43c80af4c92dca12669388d8795a4c4ad64a8c4c4939f5925087f2dd5aaf0f58d93115e37c1d5a27699c1d922669dc1c8399f254c61ea9)
(k 7 11 0x8aa8cbb11284992b509728cfead22a3f89741e4eaf0a90b2b52b4bb9885fcac2b62b1f8485fa8ca97aa4c9890f09799a7681ab51f8485684a9430741cec28aad4ba2a98d0c8fc0d5e15e9524e0be6d8d92781a1ea97aadc4064e136a3256b52a6121764ad0f5ea8dea24e7d28c3c8b794a544ad06a110f2eaa55ecf))
(br 103
(k 7 11 0x5ec9c5796ef50fb6183eb0c1bcfaaf80c6c2a4b54996e275ea25aa9618b74dc959bc8357c1c0b79dc1cfb488af5d83eabe57150b79d88d14657cd422d1aa961c3c24d4d3e84d946851464ad36915e952136871367b40c7f5649983dcacfbb887db0cff3512b3eee23fa4d3b09)
(br 97
(k 7 12 0x5b95e51cc954c4c2fd3a40d52892123ee1f3f15a2dc56a8b4728ac9898569fc3faa53515ab787cc45e93a51d218182a4fe9d2f61213b3127efb87a5c5690f0bd27437ab4fe54d1cb716e5c552c9898ad28c7f09d2b4fea92ddf71516e29cbf40d3a16f3f1f625a914695a6f12e2356f0f548a12444d5227d24e2456ead09181a755f07)
(br 91
(br 87
(k 6 8 0x26243d2f3d041a44a117641a560f2d083a0e7642515a1907a991511637c1c5086129753489ee2625ca3c1e06ad)
(k 7 11 0x4bc0c5e95b1507f7d92e1533fc0c931cd5b072069b17a6388d2256a31cb55688ab1d422d4bb4d83ed5a7b2a64695b310bf9697a43d5b150ad9892d50c1d231301925d48aa4959684a88f25522975e88726c97254839433ed1f3d89da07073ed1f4b9c43887143907454ba50c83c0c2f92f53379432268fd4ca1a3f033da455b0914e46d034b8122fb83cb43f8419fe767d93f23e061bc7f89a3552f5))
(k 7 12 0x44c7f20eaf2122be0f5913f848b52bc912ec7d8fead51e2a839745192e20d6a41d7613b1541d5f351451fd6a1fd5a4549a8ff0757b247a8839fc122a13fafe260d2971094b97c98a0e4c507639094bc7c8489b8aa3c41c975e884cfd314542f5223ec1d6a4c41ce130720f1f22a8392584cfd5a7f07d8aa0e388489931513548943071ea84a5cfe4c5154dafe7693))))))))
(br 99
(br 131
(br 121
(k 7 10 0x131b69bc5a8b537c2c29cdec510227abf498ab3798a7d0993e8995683ea9c53cfaab9a8ad49456cc44492a569cd5226a950de9162c245689aa2d4242ca7cd556cd11a408a12125d12a569422b48d989bd52242949f49ea76a10df3185837aa44ac241bd221bd175962854d4b98cbc0634c9f48d98a9c5489184b166aaf)
(br 133
(k 7 10 0x5fd8d330ad39abc137335681bd4e7317e2de633394b341bc930de49de65213f39ca5f609b4beab294ac37a22ad99bd40752654e49839ab5566f9f8ad4ad5e2f4992047f0ab488ab569bc27a5ea85225da4d7f13)
(br 91
(k 7 13 0x19b1f4893356d4c4b466a7a3364b634891f5d8cd878a4b3513212731495561283568bb2b5eb3b29299c1489913a989891356a449b3366622c8319a1cc835694220d2b630bdaa8af879131567320d5a7127ef59dca4399260611ad5aaf0af3356a2b61351418c5122ad0feaab36664a5255048fa4acd3d44a9495689162c26072f)
(k 7 12 0x4ae122a5ea0a92ecbf4c8b1cc56a9b16249441a5a9554c243f92f1fd0f54bd6769304ad5e89ca457935489333d4cd44d5b11a98792a41fce7290fa4c846936ad3d653590f53f97e87a4c554e27acd4334612d4e243deb119d87a92b579034db1424484c446f81d7c849ea2bea633462aaaf59992b40484ab607510f59990181cd65eab))))
(br 138
(br 137
(br 133
(k 6 9 0xabaca8e99132548bf2a66f51cb798a24989615ae56243574c4a3d863a23caf2ac9e9bc4895d3eafde6a111e57889091226132b37b142648d2ac87ac8ab21cfb2668e4fc48afc16532af3796ead)
(k 7 10 0x1f68e44a4c87a8e56aac11abb43d1243d5ab71262ad520877da8421d6a54c87378ad55a256f1d087569422426f4c8a149899224569124cd14694685b0ad5769e9f9bca38a137926bf3f83fa8e4c5252b4de9114256abd525055924b47159569422ad12549bd8af3))
(k 7 11 0x2032f42c9d85ba1ea62162b48fa850f537d89b2dc9abce031d1019789a95262aae56292b52a49913254c9676858c50de99262a926a628994d65f0179abc5b9112dc2b63e95b15310ad888a94996f259d9251262a6a29a836a8cab62cac152932f65623eb756837af6034397851ab6161532f05ed0cc5156449333597c05e709))
(br 152
(br 133
(k 7 12 0xb51025b4dc6f2ac24d474c87d0fe51ab502bf16e2a4de2acb53e95a629092043aa657e6d14e4687f5a8812d95623b3f378319464da044754d54d5d3e99a9351d7e891562044a522449bd5a28cab23c5f54834a0429b0f1b45f37aa4558979ccde89538ad33456ca612f50b72b4f5948a6a044096e8913228d13350de5fd4e3a5bcbf0de2d4ad4386f55cfe26fb)
(br 137
(k 6 9 0x1529308d3351256adc498892ad522b4a1153508de54d56895bc741f4cd5f899578aea4abf508ac9bc564fe81568ad15689628a38c5224de912bd52f3)
(br 135
(k 6 10 0x4d4534daa91522a4e743978a99da4c628912bc3ee3af55492b1f73b9aaac3352a7a894a455a12aa9122ad3d4da1338e91d9aa44f533512b70af4c9425684a55aaf4698a0da912bd52f3)
(k 7 10 0x4bc157330ad99bccfe06d499033315649cbd360a12ad13335bc7454a5609b99d7cc590826cc543a041b53693266b78fc144d4b79d81b5265bd0e5e26440ab4c507336aa444cd5e6276226a69319a4ed5356ade3f09))))
(br 68
(br 137
(k 7 10 0x9dadcb698aab15243c439bcab5bc740df7d2dc5855548c465a272889bcab2fe3b0b2125065a2a54118b4792a3af30a94994706f54c74c5558ad3141bd22a97982b6128ea049323ab79bc1bcab56afe1601655aaba7a1f2915243d6a53ca9378ad55c756f4d)
(br 122
(k 6 9 0x2dc5496e2dd5b2f0b781c742dc4aeb6ab39a762767daa4b78ec3c54897d0d6e2dd5b111625695607d58a3d4e4d54d4446686f56ca61215b2915aadc75f70b)
(br 132
(k 7 9 0x2ac8124c18aad55c4420cab56add5b0c55596e08756cfd2947616fb25e4d652135558814d5e67f26c99ade3b011114d6661529312688a6aab9d87f26cc513654a4c3ea3e62aae5e13b56957330551b59a309f74d5b87f314cd073548a99a9dc62985e725)
(k 7 11 0x2dd1140c5bd6c9a91f53d355b89b15f5b93643cce223cc8fade072513d8588fc0d6e42d0efb0819f6875b8b74dc044d49b25e8f9f6b78e9291e64d9033ed6f1d8089da4c9abcc92a0258df6b78789ec7616cd))))
(br 61
(br 166
(k 6 9 0x12921653d6f1d05bb361e16e5926481aa63a1435bab613250b76687da9ea1ca6122649b0b12b666b78ec048789b2dc2c9338788f81aa63a0a754c742b537848ad2fe667dca616f5)
(k 7 10 0xb74442dcf387c94fb16e2650e4dc041565bcccf31567996f0f9291d80b3410f0b4a454d3b5bc7d5a2b42b6771f628b73cc79c76024cc99adc5b98a16ead99cec629529abce4b0916e848b78793b2de22069539531d2867d8fb56ca616f5))
(k 7 13 0x25a8ec4c4e47dd85493ce2644d1f848ab21d1f0ab2dc48d565b13888b742cf344e3aad0b78f856c441be1679cb626c50a98e8cd8882b56f3b0ab2a58af389856adc4995626cad5bcec2c4fa2b52b6292b2b6872f162568771cd522b4ab62bce132504daac9384a262acad18b137985895a7f0fe991569b8ec044757a1030b5383ed091ce168712f84add5a11e6f0de2f53b47a4c8e91392add52f5))))))
(br 129
(br 103
(br 122
(k 7 12 0x264b126a2dcda40a7425680a053551af4378b1415022ec579769d1094eac66a12f48a756f2518a186790c245986594e89d58846a642ecb12dd1661a74519435896ebd9484e932af132ab1064798ab108345ade5f2109d2f451cac5b97a52502918489996e9513a519229a96ebd94c2c16f291765ba253a27529225620b236c2c519762751e2c4bb7dcd5331d)
(br 128
(k 7 11 0x991f4b50999aaf40e25098a8d908a1234409f64eaf08d2f4a1316420b53898a5e93d26abd50c864e4f5298db0c18b2b9a8b73165e4d44b946bd93c242c436a64a10da2857b479385e9629115658a245785195e4d23d3f3f850a7ab52bce2999a848a856f1d)
(br 146
(br 142
(k 7 11 0x9544c9c29e3ba127d589421613f9f4a14c855962274875a9fc30d3a30c875a98d133513d508a10b11566d489868911250a766a15e61a84892669d88aa43489d2bd5213a5aa1c55ace478afc6d2f7da45120fe558f657aa542b7)
(k 7 10 0x54a72b73cc4495311256488a11f5e64a41f622949a499a2abc94a6a49cc54a4a7ac73524e2c6895498b114889aa84a979b0c5a96e535522a44398621c7b478912edf735122b74e8535032716a264814e963353e88926a912a4225565ba758b09))
(k 6 12 0x952524f622a13142ae4e44455c9d4262abc55952037cf65249e2225a5e93b559aa444f516f3508579571162b0c48c2427aa194862a46222461207116a899a8875b8b72848907f25d12c354cf63afb))))
(br 131
(br 121
(k 7 10 0x4950351203353145495a17e57cd542a28af26cc515f4f92b0c2b29996a529a846dad3592b345584ca0424aa94899aab3f86b0c95a95a7d0ba40a845e95a4a56b1f4b94550430d253baac4f49d9096a4d4a68c24ea064a9757c9c0feb52b4afaa98a2a4629526f04e96256a6ca9a6a042256a548894e8b53e89d62cd64b09)
(br 151
(br 97
(k 6 9 0xab0a14893580992b524ead13a50827502ad0c537a45360dead31516b70892845eb15222747d13a5ea8484b16021f448b15929703ea649d808a9569012b54225d8a2b47d152a10ea31b1522af)
(br 91
(k 6 10 0x18a314d22cc954115e2b45aa4aa1314fb48c9c404b58f9f6163489295da54408f2ad13a4895a8992b3462a4af524a21d5a4950128aa4ab63e1b418e5a912f58b09)
(k 7 11 0x7aa129719ab1127848f53350944536ad19a84ad4a89259a892cd612bb12e2851f4691f554a19a864d54649229793abc1fd222b5010bd4ad2ec51223165725848325527f0ad2f4912e8de31592977a8489015e9fd9a20264d04255353168a84cac1ae4e3d4aac94a154a455eab)))
(br 136
(k 7 11 0x15393a4457e126685ad7cbf93ab493b243f99a57d1c4b44895b2509192b15338487da54ad669292132d4cc5a97615b5558d22a5c962649492a8425e12c513362b241ee4aa9ab64eb70af1849d509122bd8a2ad9209b4ea1cbf13794abd5ac3)
(k 7 12 0x6f19a50cd457aa45eab42866b011eac91353f9355f91b3795a26a37af60244cf564d7c1fdea1fe2611a952a55f471922844d942b517a972a4de26c1a5019aa2d7e4d5274dc9a89154d1d5ec315a4a82b5524aabe8e2566624e8b0de9513b0118645bd4afa6725095116ad9987f2be8e254af0c34eafc99ab64f552c8f50f5255221fd5b277d87d96b27057e7abd5ac4c48b0d4215a2f56b27334a2c263eb7))))
(br 75
(br 122
(k 7 11 0xb5992ad15abd0de998c91be3a3ec4c95262c842f4fe1bcfb54c768e2a4bd17a549bc54b265eab125253091478e97efb938b5d0d1d9f925091a1c24fb97adc62894c6cea4be02648993247daa63ac30ad37881324349122ad931d4a4fa15a6d26abd2a4369526f0ad3686b54b2457a05321d4c94a42f4fb1d6185e9233517a812dc628fac906496f434a92d535524d4b75eca6130b)
(br 97
(k 7 9 0x1432918a3152311102549431d0a19488925ec54889915289152a18e85a9f440952a179c94908a19392751c772f65226c5f87f26cfa4a5433312264912508992f6b7278e91d4843263b552aabd2427d935aa8c962d365f01)
(br 132
(k 7 10 0x2dc25297a22ad55897ab56efb0815a9275685698a6d18a9527ea95584d9229511d3696a1b5228906d3c86d48952ad5b89a9029b16a1bd5a7f15ea979c94948a7c9d1fa99532048eaf56e2d4ad2f462a6a324c53697aab13a5689d4097ab7978811029b4d440c941926d2aa815a95a5ec9de701)
(br 142
(k 7 10 0x142568a8ab552f3064952ad186665aadc5a97a568ad5584a55a534ab44d548fa1d6efb0ad3f93626489254a95588116a22499569fc50912285029b29a4d95ea979894a843691f4aa24284ea4495ea95bc949a8af2ed02324da1fc9b5e8c90c9369c49b559334a48924e56e6a9979864a044cd410eafb488fb34af56f01)
(k 6 9 0x12112b1f12f5b91f79c9415a80ad5568589491254ad5e60f392c8492a02b557823eb794bec2dd7a07d5eaae5e79c04152ab978814d54d79c952327)))))
(br 68
(br 166
(k 7 13 0x30d16ad2aca9056977258483f9465a9531d6189d1094e95325798a385a043785f1bcda40851952c32acfe15654c751f47186336164045d956618b50ee9d2a5e72584cd430cab7a9013d63a89b246685da3e1259c97a3e3a47602244494c32c91ea97a8af97e5911ea9155af97e1574747c76264752f2ac4be122aa9ead4ab116bf8ea75f6b7)
(br 159
(br 91
(k 7 12 0xcd0ad3349db88873349d948ad1565fa76230916b57ece558a95096b47c749484d90e818ec048482b4de5f90f6b0fe5496aab8ec7c4ea7a5145c555afa465a0de871435f16aab8ec4c24a5923e5223e3af5)
(k 7 12 0x136b5212bb15221d770b16a26b1f66894a6b258486f2fc10eb59a8fe1625da053654c9426d022d66b018ebcc4581fd3a48a1d5a13620535438ad474f33fc956a314fb54b0c439253b9253f8929fc8ea3c88a6a929dd6a2124f5224f5258e9fd52ab))
(k 7 11 0xbb23cbf064c145fcd63e26abf0a99aa3e1226a176814dafc80a3e8f8ebcc475354464a26b1d3ec888f39ac956a57c6f3d4fb5484d63b0123a88a6b255fb0c2fd1f1f68f82f8329227f93bed1f31d7e3a2bf1d11e4eb351f3d60ab7)))
(br 61
(br 166
(k 7 11 0x9b2acad2027acd45a95a5f1ea56b2454854d54c53ed5a27a7a9c464ab55624aa92d440ab5431e6c54d9fc8097f7a89b2b626152f507aaa652ada198a0918eab5f6b71ea23b01152f55b8b12a420563017981b61237aa6168f23a62921476022268588f8e9fc2650985a45ea26ec3286b726a40bce4aaf)
(k 7 11 0x24a8fbcc8ea16bb23a7da263ce4a3ce3eab0fa44d427d98ac308ec0440a6b25798c523a88911629f6ad6184d98a712844e97aad559fc89a16494cd24b090b52a64a26c8116b3580c75e68f27a4a51d568a1314afcf42be5f96a3ead0a99ec762642456c760226c17ebead19b2915a2a5431d9280a984ab68729475eab7))
(k 7 13 0x5a95a315860a937a6b255581d4ab21d5b25152f55bc241bc3e98a8116a5d93a62cd64a4052524acd8fbcd0b0ab30c4895661b165a15aab30df62b4328c54d95ab70792455aab08756b0e4b1105a95a58bccc313a48aac11d5a2cadc799864d556990955b91ea99286196e9d16e47aa5ea13623d32f307f26d3264aae031d))))))
(br 94
(br 122
(br 103
(k 7 10 0x244266164dac44590b4c8792172926b1d7d89cc9c5dca44798b2b849869d133828a9a6b39406122129122c93d0c314599ca3b3388825687218786181ad23378498e161363e98b051293e9330b08598b053ec3c4789ac2cfa62c2656a3)
(br 131
(k 7 10 0xab2dd3b010fb2556e9110e25cbf8587f54d2b55ccc55a420feab06f48ade520ff2985c4c55a1e5f85fa450f7d82de12911e4994b8859f7294850f5d8591ac4a4befb54a4c204994b90f4e8ad26a90c3d52c3)
(br 75
(k 7 12 0x12f42c1e60a94c6c4252249c8b3c8912b55311094a44bb858bb24622132a7c2e3a4eca318ac31061e80cd440652349321231143d522acb709980b0eb721212878ab21e939792f1468f13584c3e172b084d0d6e4ac84d0c87a127d21288bed2650c5fccc7d8fa938590f475873f)
(k 7 9 0x51d2b54c15b5348ade261fcbf0fe932a6b785ca411f1343d531d18689a1e26661c3c23d53138e890c4ccd2743fa8e50d6e43d86a9888a7212879297da7494a6e87aec1fe6e8788f7daa6160998eaec4250f978798888f1663a9d24230d35576220de8f8eaa4db3f))))
(br 128
(br 132
(k 7 11 0x2b56f290479363ead448a5e4e18af350ca8d4d2b97c54999024fc23cbf33e5693047bce7e81938f31e75b47c49a5e798a324d9f2b4d88fcfca9a456f1d0fa1371d1872719e79d3c4dd0c5fa0e4b89b67cad322b71d19e33cfa3cd1e7dc9d0228c9b23c4db0c5fa0e6b1563f92b679f44bb152335)
(br 76
(k 7 13 0x24d2f22af333c67a8c9a89312ef38aa4483893c55e71313f0fb9a93537c543fa5d0e04dad46f2fcdb3f24e4d97e44cfe97c5447cfe974988f1227f26c938bf9ac549779851927270e243cd49b67c746794d89849cbe2a49e3a19e33d432729a2b32f8a89b67d0e4213d67c3c1a5423ec549d90f99c1e6ac3)
(br 148
(k 7 11 0x1335bc744acc3878b789d345ba3a1bc936698626cb749c4ccfb499363ed33143535bc743b9369ab0d2297126123559989396f33668930feab142b78992724e4da4499cd587071465a89b16a51a84a7a567da463a09b1c52650cde9aa8586cf)
(k 7 11 0x142489862859a9733c1f4c324e918a889cfccf9c9649a9e63e8f353879a2cfb488a7899593cc49cb7979e73966893d24414cf8da273929297c543e84da5d432120e8acd5861b44da5c7b0da4b89b37aac4594e1b47b4d84dccd2ef313f8984e92e7b99adc28e9e7db3e3a69))))
(br 98
(k 7 11 0x3cc548a979c1c5bbec8a825d22a9889151e4488f343c855389143d160ea37a452ea983b0c8aa725396e4788f20ea71bc1feb229c4d9fe93157989ca4461922a9116488ff0788c4c1773f33e5a2ecad8a8889e72d29223c7f1bde7158982457656c54a2cfe3e12f438f3478df1506f97a5ccf95879cb44bd1479cd60f09)
(br 86
(k 7 10 0x13f0a979923150bb2a62a2dc972a67f1d2560799dd262a2a6b74ee7f090918a847d26914b897a5e1261849c5497a170922ac39fbec8ea12948849fd522127dc2c84adc618915b91d2228ecf4fea99f8549e7591522a5e6424a985d845f83faa5e61fcbf85d262b131524887da4526245e624d2f3ce120fb0b2dc22c6f48837a44fea98986f43c45cbd8707)
(br 80
(br 131
(k 7 11 0x88d25293ed264d409e9394d553d99a446791512f3d48bcc2d4ea878a4c552d79885afc9e947859479482a56b55889fc4a56ab748c4c2a49d93baacd61e2d4a925c4859e8b79893a171521642e4288837c855394d541e6168892742e52116cf54cf4253554f5262fd3a0e23ca533d13b5567cd522c32264ae4e12948a1f339a826b5594a46164441beab2943d862b2a4cb5e6cd)
(k 7 10 0x11d33408788cfe762671d5b9e69714929291798f38ec548a8a293f33e7b1117e1bccf216bf61c552226a126cf94b0e1e1871533c8a861aa52967d4e3afb0919692d79830eaa9ea462227aa98e8a92450b2b2f328e958a3a461679d262b13))
(k 6 10 0xf24ca5313212425f64445d9230b3ce274929284848ca484d25f69733c0fb1394879a45131e70904ce5288a455644499ca56e79b369307))))))
(br 84
(br 122
(br 159
(br 97
(k 6 9 0x10726664c2c64c4c1929799c4456c8442cb31d064ca6163ed55324278f694ab622098a0c6f859663a7f1264e92f4489d13a710fb97a24c54b90b097629f72f53892cbd111112cc74ff0f)
(k 7 12 0x22211f1d899117d8fb21298841c1d0f2c9117d9fc4c9f68f9d8fb15b09037ab4b2245f70707317d5b0f97a4c4c82fab6124b4ad7d837ab5362228313aa6c3c3d8c6fb26448a1e369bd1e122fb0f6c54b8c925d0f1bc1b4de4ba1e8f0c612937ab4e689bec4c475399333d88f244c6c553c2c20e0e43d1625c8343e1243c41a1f098590b12f92c3c97a4e87c26860ad51e4b1111e45a4a37c7626b7))
(br 149
(k 6 10 0x105a3a3c43d094b91f2f06f62836c251e4c5254255eab15e26613b5d5361f31478af21e97cc61225c98c3d4e2628f122af12f2bb4d98c3cdf0b)
(br 144
(k 6 8 0x30cc51565b9876915b0508b1bcc3a1c3ca185bb0e761565b8932dd869d3160b3107f4bd262450f5594754c94c4d6e43c88a5297ab58707)
(br 135
(k 6 8 0x1f6555871b15661c954d187072c6a1a1609e459344e8da4698d87310d64ed1e30df62ac4cc2d3b08927556fb08927429f066d31b0e631d)
(k 7 12 0x831bcfb5b86f3ed561fd1d61a2422d258d9f625efb46d86192ab30e66974c4324db092522ac5dd351225a4e92736d551d3249498a36a452e2127d993270c961c6d1d98c2c3f9221b494d1c9111b3f91a2dcc536b26a62366d0dac9618c515697d54378ab3fb266707)))))
(br 97
(br 159
(br 125
(k 6 8 0x42c455113fa0c8a8893165a2630b15667c467a913242266222283913299e86792ea12264b0f252222379094c61e739790942d111123dca4fead)
(br 137
(k 5 9 0x4c5252c87b50c748788937adc44498bcc0de55c94b31d44837c75113cd5a22a96d65474458a7f)
(k 7 11 0x98cbd1d0594c4c53f89b67bcc8e87733de60fe3796e5956879cd58b0904494e67a84c54883fced5a2743da863b1115a2dccf222ad2c91d509116290919f11a1846a249705d25c7f44b3de70f1555687990f979568914e37ab6621232d21e9d15a4f427cb52222b3b87adca750837c2c535222ac3b8e32f64a5d8b07)))
(br 144
(k 7 11 0x2362a9143c67a1e8abcc43e621b522c50f38a8aac1662ad0f34750f5698a0de7f0f33795ea13162a0c9afa8e6f1560ff5f56c742bd420de7f56bce6313079d2444cf38acc479cb457a1e25ccf2bde69d21e44446ca494b3d233d5093d2ab5925e1ad55949299ea44a68f397cc55a2b4204774bb242a74d378c667a458b07)
(br 131
(k 6 10 0x87c26aa43c9ea45f619ef343e6289131aa818d552eb3caacb52211a6f2bc45b3de606322e764ee673d11b3191646d33aca761ea10973684bcda976486d48842922af0c6a725c3ccba4ea2e1ec5)
(k 7 12 0x79a3a62a5d3123a79a24296898eb3c33d8a1fc79cbc275e6cf44c251542c3169e9e8cf328518fe5b846cc54e630a125d3a13acf2ea2d130f0974548a92f1d13b4bc3d4225d8a4c5090632ea443f87f1bd564bcc71d11d4c4c70f449114551b25b0b08daad131d18a1264ba84949c67a44c3d9efb))))
(br 87
(br 149
(k 6 9 0x4c4de43cc64ca130b1091bc974a86f509254258aab20e28429d5b594741bd4f319082b4df1524a752c456b1522f3109494c652c972128e9bde6cf)
(k 7 9 0x10b43d090a78ef3187a12f32622450f5098a116a125a84b15e70721e43e8633c52d3b0723a33ca5c1c629dd3b0f79c948a9533ce621330b0a798bce0e13167d0c2b60a2ec912b6233b20e51d3a8aa7615b1593bce4a2b4c52162b5e7310a12b5e62b56e3155715056a2e5255a1679c1e2721))
(br 77
(br 103
(k 5 7 0x2433358d2b2ec4d58af32567988abce621572b25679b16124ad354463b25)
(k 7 11 0x27f1d27ead16a8f09fc963a4fe124f5258a909989094c60f2f08f4be56495138eaac62837a9cb54ce6227f5f1fc8f2ac5098a2ed2b476624ad3f569be270b20e98a3e47d2e12e5596b25212c54790744c4ccc457e264bd5f98c948b24a156c583cd416a5698b09929094c60e24cab89cfcfe20e8aab456c4c4fe271d27e27f258e895b1495ab6624fe264b090cc55a629dcdef3))
(br 72
(br 137
(k 7 11 0x5093b21e8f93299ca55a7f07d98e7e3f91e3144cab44f54d47cac23b312b54e5351f3f37c2c4754d87898ab52b3786f1424555a933f88e8ee6f47bcc1633f4ac8947aac41d2a4f51541d421554f4df295693d4b49eaac2255f2ae7b11262494afcf498a7a92a24c60de8924aa13a93d24a8955c767eb7)
(br 142
(k 7 11 0xf316e224aa96ead9d9e73f25e558ad7993b84cac1265b99e55d551225c5b956a116e55a2499b3e7afb0cf3cc18d6e559e62ac6f679b5122e2895e42dc831064b9571f44c44678cf848894f623330963b8a167844a3e12f39f844a3c9ab3e5725)
(k 7 12 0x3ec559f72f15a5343fab64af304996ead92c444be7a56a7f0b03f84f4855397ab5261fd56097b1a24952c696a84ad5b8b724d9e26262d3462cb4539593fab5e70724a13141d6e95222958894ade7250839bde625c6f67b165a4fc7f25a8aa9b2f42c4fd495364af322a94add5b09)))
(k 7 10 0x28d0f11d87cfd2b27e83a629523a2e8da13f87add3a2ac4d61ef34ac94798975599e1fca31e6649b65a1e667ccc7f43c324fe4ac95cd61eab4eb140ca379fc8f9f72f49a1643c929fde643c47d2e7f5b8f321e51cbe56ad))))))
(br 74
(br 149
(br 103
(k 5 8 0x2ee0e9b4749aa164c90b26c4daed62f50949e74183869135949e7072530f9293142c51c3d32af)
(br 131
(k 7 11 0xad1093258a66aac28331424c597a3ebb10b3cd091366f3255a1bcc50c584b25569719a25de6858f518b093365ea719a9384ea6af34d898a6c26e669133616bf24e9a98a13284d4d13559351cd292629985858d249aca49ea4a1d52998a642766a62c25e6af)
(k 7 12 0x47c79a16bf05697e62bce262fc55c9cc54bc26d625698af38488f2fca721e5fc2451d7ecd1325387b84aee173f10943cad2bcbf9d90914657c155643c4d98a9ac265e2bc5f95f13798ad21e4e99aa714e20d1e4d61ebb1094894766afcaf85cc49391a2ac40bcd362bd8a8792f2acf3156978b4cd5e69b12f4d4c955b16120dea34cd4323c649f61697)))
(br 131
(k 6 9 0x995dc2c264c95dbcc15a9eccd222b5e7270838584ccc44f6832779abc5599e4996e2c4ad99bd42ac48ade926489395eab1ea246aa50ade522bcbb26691858bf2eca3abde713)
(k 7 11 0x5ba16495e68e8791a4c94ec4c5596ef524a4f4ad4743c9929d8985baedea7b085aecaf4c9924150b23b13046bce2685aecf731122948b7348af3c9924450524e87bce4a2acb77aa5c44536223433cd5e50c4e9633326705099a1c3deacf)))
(br 122
(k 7 10 0x286ad3144c57e0f2ad4b84bcfd0f3b16225d0712e9356cbc0b2995787b3155ac312e4889fa0e594e8489652956856c1d62b70592ec43e86b74e89d2bd8a26682a028f13306341a0a87d0d3a5931562cf)
(br 137
(br 121
(k 6 8 0x2ec41d42b510f3fab4326621423255b0f8aa0eaf0a15895a1fc8f5a9154f54d2b49ea9a5696d5f2707d2b45088d2b53264cc55e2c4a68692660eb51314cab4ff5f)
(k 7 11 0x2229b50d27314099252913fd1d7e252bf9382c4fa508c94755b3f4c507afa4c8095e4056a2bc94a3abf50883c4529129939c48d26c1be529fa628a9fd5a1fcaf62b0c13b070f71d8089d6295920e8ad1441cb2914c51d2aa8a857d235583ca55ab7))
(br 128
(br 97
(k 6 9 0x13264a74c513aa10590d2714eadc3e867992629dd0746abc389422c8a1a635d0cf4c4e33d475321dc7d64ad449d0f3d893bce0e1932f1924dcec64bce2aad)
(k 7 13 0x2d423a1e3792ead49cbc4e95ab70995a946cf1075a87f56bcc4568628663989154c67650c97cc53b5b99e41c971bccf4c5e69b19e8da7625c4bcbc4d9054a55ab70971bd0f20d1acfa1856cbc5691b2b28731262679353262b3b11a1e4c956c9de6af13b4993b7999e4fd4f33d0e5788715a4fd6a2b52e5fa4ccf19e2b4af4bbce4e1333b27eafbcccf4d8c946c4bccd6f1d))
(k 7 11 0x262f333c9d9861373b30d2e3159f111862bc50b0d2e0ad4c934611369d316621433167c1457a4e8e897ab58695826d5ac39d8c30ad37992af4d49b0993256a15a5d3255e2bcb62b52f2779c542d4cf2dd2b126ad939535782856a0ff6b5649156c9c284b5ab64eaf79826acf48a1e8da84c50b7949328dab424eaf5092756bcd8707)))))))))))
(br 131
(br 87
(br 103
(br 104
(k 7 13 0x4282a6564d194aca425d508bb4c92f10b10f27509752242c5bd8c7c854a4e9194c0c4c945484919492954c8d2b2d034c5482ca54221c48e028a9e53228a4d50baeca52a7d08b54922465232322bb23989d52afd12a49e4220c61906872b249e6a20e63218584266a58e168ca0c20ec64ee1ec324f0397843e6a8ca0c7713546507210c6598fa2450f3b85461f35464fd419e43b91941a56469d)
(br 129
(br 122
(k 6 8 0xb1244909e443e6a9913a48c2449d620fa62ac6121f47ea7443d3a48b14f22cc80a7b274cc8c424c34e87d27495588b39642e9fa6b24e7d3152249d3329)
(br 132
(k 5 6 0x4d4feb146429ab19ac043f93e4e81c66a7d27522c5)
(br 162
(k 7 10 0x4596a4c84d51a99809c458893c95327d24a57454c965605d54c9522a0a549592b3c93e1e51a4ad2a2424aca48d0fa485867948b1496a3e93947889272ba9ed1e5218a54c9425f2562be422c6f62ca4a8c8caecd65624b4d24a61cb4446f64a52393cf522a1)
(k 7 11 0x7e87948a43231232f1fa469324e9223e87d234fd8089eaa51910191a4287cd54213a46c8413d7e9ae469162d64566824be6a0e2245424a5113ea7c48a569555897d35411020d76397cf61e4649ab147e850a2c949ad2259d5b8788b79cf4505fa1027d2cca19ec064727))))
(br 124
(k 7 11 0x61974fd23446a6429687cf5327d14e514ab92824663532ccf337896cc41bd6621e6f79d15329510b3e898a8a257459293485a8a63121416bb294696322c4ee3285acc9aa3224616c32764650b98bce5a20c95acc85b0c8cbcc88a4216c61a0e17631194196679d2c599e64d51961c3e7aa1090a1258d4b1d68b2ba987ea548d27d6627b0f27c4ad0f9ea858611b450a92864b4b079469414ac3de6c5)
(br 89
(br 144
(k 6 10 0xb52548c8f29d28aac83cd3b238c94546e161e685a473d21691a528d1e63fa764ea104ebce4a274952354e2ec2364ef34585925691c3c51d42f361aa412b4526b3127a4ec9de64652791a1699)
(br 74
(k 6 10 0x1314954249464458de790e637aa41ac732466f87a643fa8a7ed249289908b94d7494d0420c6f9495325a2911153414949dca61f2b)
(k 7 11 0xa29459aa649a90ba28fea113526b19508a2cd53225a8cc8d111525093a46533353cd2c5248d9239390f0e66b291e64c66b195090b0d7354c952116a908ca570f61a741fd45a794513595c3d86a11234a68a0ab192327ac3e6a993ccf41e53a28a85d2542116c52855305)))
(br 144
(k 7 10 0x509254a8f52c8fd2a48b4885d4f90753142285521e42eaa58a284c5415358d89185b0c8c85abf48d8087e93a5924e997a89d04d45a64a9132959893520295c2d19094a467a4f61e236032750891122a927c236022353e1864910cb1bf5228b62c8c1754228243d258fa568a27a7127a951254ea7aa1938992a44693a2a48aa7a8b2ea844ea5662f3)
(br 149
(k 7 11 0x424619e4388c33ca64165ea4d52743cfab12523c93249e4a43d3520b2761a8445a4a618872c612c50a7494275453c90f5160ac35094514e3b89137879175172309da5bcc45a0a22cf2c362aa4495224968a28a87d045165325419250790c6a996a442535d495420dea90de29a66624a58b451299a9520df2962c3e4652c1e65a92a45e695)
(k 7 12 0x54c588f2314b145843d2a58ca47aa02793e8404fa62ac61216d010fe3891a4ec3d332305d3151624687ca4793e83e98a9d849230e34b43c4e96d32f3035b15224a5424c87d09143e7aa1274f2c313e5da1e254a13158d04ecc52a50884a758b0f9192f0ba97a448da461ae5f0f618c511a43d3a42487b0cbb2f255e6a9)))))))
(br 133
(br 104
(br 78
(k 6 9 0x3c9928ca049797e991023989fcbd06c3147899ec9aa0220e564fc89d4c77a38831dc2fe6a7d64aac9b9565f906464ea07f3ca43594a454d3facc654287)
(k 7 11 0xfd186319668710e3f4eb2b27648662ac9553fa0c1fe0a9092743ab41fc3e85d21e62bb41855c86460877e95aa729a7e9d58624f4929b210ab1ec6f3eca41d5faa6cc49da6250cb62691192489764d521202649fca69d43d90ebb3e92f06f8a8c71be5b130ff054855a99129ae95a44c2b49131a9c98aee5a2ec7c9d5fa95))
(br 97
(k 7 11 0x1ea9d1ea2452156cc44853a489ac2467a14e639088329c899d67e20afd1fa9d29e56a110a1d43b8e2c94b9211ad22c50798ea991639ea44fa27a915686322613cfd2467b3f13d7ecac245fa3f50a122633ea9d423f431a7e95a1c10f45959929762be44c864a34a2a429903ed5e0279a854e2358a1a490c653ab3)
(br 90
(k 6 10 0x244c946d633bcc429c7540ab44c5453aa84286564a49956a0207f56a64b7202ab898a115a9939866ab4489f4a179b1c3252e4e90522666bcc7b1451a6528c91b7ca1d4227532b3)
(br 76
(br 89
(k 4 6 0x1354b437cf48095a1ec40a1d77450ad50c84c7)
(br 99
(k 7 11 0x25ef31e73506687f5fab489c04c679a041ed5a4d53d80c8c9f8aaab69a15aa107f568ea7d9e84695aa196895284809f45f9131cd4225697bcc94c4eaaada2828b5594a325553d90a46ad6689ba7ea9a46ad404254cd9fbcc28b2fb19131ce7ea7043898e619b3f7992b12b63919d6626f)
(k 7 14 0x14e798aba8e5b5db344d53d4b45a56182a5221d1466c84544b616cea5dcc4c616cab1bce63cc43242730e6bb25a94a623b8e6514f54c4de75aecac5d9e61bd2a1644acc5ea255134ad2156aa45152d9881bed691cf4226399bed7312563dd1cea4888d334955d866837d8e629527a96a843f93116b37cf4ea7d798f30f396a42245219ea040ea73b1890a7f317981fe7b21899bc9ec8d5af9)))
(br 83
(k 7 12 0xa915a64be5272ecc70c7358639528d254b60912dbe50e28450aa4f71310e2a456a54de73176142988d424abb494a65624e89cdc48913469bc90a5723548ad23437a4648ec69163846aa498887a2a842493154ab446b24468fa4a93d56a45f263031a86421ec5691a6f54851e6321515f20a2d8e5e6f63bcc799053cd1a4e8972544aa355218c669ec8711a43c04f350992b3)
(k 6 9 0x5d9e6a49a458ca479324568c54a890a053a2b4f350992b3192244f350891ca421e7f3d568951477ea84aaa624fd639ea44ea2b446b258af9))))))
(br 121
(br 98
(br 99
(k 6 10 0x25e8b11a4a9bc588811cc771bd2b5b0952e88ca2d0211a409572f9a9093e497cd48285d8992a2353d0fd2f3cd764612246c4c5d1227916695379fc508954688d254dea7)
(br 124
(k 6 8 0x1433d1f4424b627e6f48c8ca462864b4b3f83ca2e1ead125a5a1e29687cf52989853d5ca09164149553c3e6225429e8f13176a39e68a8d)
(k 7 12 0x9d102952120dead1165d8a83f87787a7497ab64a44d2728e379de5aa908b54884cb53d0a9254e21e5674524845aa4a09272534592a12952d853962a90a5a764a9ea5a9548cac43d524b461a74b33c9092cd0e02767b0fa7853c3eba43e4b2914f1910e55ab7094acd49492d27b19a792f1024bd524ad164a4bd864bc4acd496a6a911624ad161303)))
(br 93
(k 7 10 0x1164c8fb230cd4a89956be4408ada492312340d150f818811239e8919fe62997cd4417498a352a1175113191a642466398a3489a0a909ed5aa915a48d478189691a9927a96a544c54e4cab5f21474695b4513a15347469474ccc6431913213a46a64e223448a429d808991314699b2914e9d10f4c498b35333d4a90113a649dc4ed314c9933d09f2553264a34fb35)
(br 83
(br 89
(k 6 10 0x99119a384a53d51e328d37c4ca58a154a4f05090a6a992329aa84227014c51ac9a5a1c464c24e8918de8d94837a34812667a95)
(k 7 11 0xad2c446a84515099aa4e27b2723f1990a54242ad256622c46311a6f8f9154149550aa4568952b4b2545353e90f4b5424850f8f84848cd5e62ad1f48ca844592f31c3e7af9081568951192a491254dead1055692a8d98840c9c2fd3335090cd5326f3e89aa6418e7a810c68d07d13d4a4828d989bd42c7))
(br 88
(k 6 10 0x40a8427c958fa6c164952064f642aa9f491902a13f8958fc9ca3a3ea913d4093d9089522e8e2d63e40cacb1d4319)
(br 78
(k 7 11 0x142a9106b31214093e4a8a154d6c4ec4acc66a13190ace32484992264c642c354d1c0e3090e299989154a4fa254a111598a4b3f5483ec9d319092740449612939f45aa86061427b27c5aa05667f07b232812656626b294642da461f4719aa653e087cd64b294652a48495265531f)
(k 7 10 0x13264ab49aa845083ea866a9f142174c923e176626f4855aa915a264fa2b29aafd42c715951d5a648ad13113156c4cde8d549350ad8ca6a989bd42b309ec6527818a156d8e26459a06a10a1242993c8a12650e7d13e819668d29226498a058e42545296872fe06514b5a4b2790ab4409250815aa4b2750b34ff01))))))
(br 145
(br 98
(br 85
(k 6 8 0xb110f46be44ad1ac706b3e8c350890a15629f0649e52e424c342aa42421f53d3f5f3418783cd2ca2c944e91f96c265695)
(br 130
(k 6 8 0x27c87a035d1424088b54894ab2989bd2b2b1ea326632104692b6d9494b9289f2bb0f5444abf67a48461c3c1d55250bf662f9)
(br 148
(k 7 12 0x24586a914242be464a1f351163e4c71f28b5b85692295d150f378489ad8679037aa68a2a43fd758e21f3d079a2a35f31314e404ad245160d6279927d4f96e28aa113ea92c68189e5ba44de16e7b27c5095258d03489bd87210bb11637a456e4247d1bca14fa545491622d6e2066b1524a91747379634950922c5356d2c9f53eb1)
(k 7 11 0x84a549e9faa9054cc6ba84b1d031faf90aea6a90a2cc33c840c0d3514e61c863249490b0cb3089c953506387c84fa1ad869f648c92b5470a3bf5169f12151d3d7e87944d3d569bc325473ca2656d4790b0d534d21e10c5330c7b1624a98e565747d0c9a5c9458c24c39a95752c4bb0c4f6264aa7df33b))))
(br 128
(br 154
(k 7 11 0x99132bb1329d1322657623ed107f3ea3e9f07f4facd3a790b34c8a17e840956b515693a843ba06598554fa64fa4bd032cc8490f52e769489387da59e49120693a96715594b55d274ca7d3a6b0a17e93a4f4319dc4a53e55c9cfab1)
(k 7 11 0x49c9ec64a8a4e7f2961030f424cda89fb2b1fa1fc66d44a0a7ab73f6ba334b14153d49e92c714d4965e2754d3f562293296683592750967490f28c932819ec0c1874d988265673d8c90518653e5227d333d93830d3e284b106f359632945d1c648f549d4f94cf5fb2113a1ac84a5c915b905939fad1))
(br 93
(k 7 12 0x1030ad81aa4d10a94693a4cacc468a90d28caccd14e8f52b47d34522484cd2a36919a8d1f2a89319a8f9486333d4c98c256121c51619413b3d9aa327119a468fe954c881ca43fa073d21e8187fa4d442c4c9a88c99e890cf5321dc8d21f3d94cd4fd3e894a549d13aa94644e92afd68a7c5692a7c9038483d66a3d64367121568952b44aa3553314587ea44b3a621d52e48ab47e9514a6628fa55a2b7)
(br 88
(k 7 10 0x28e1162653f2109d5488b7ec0cd6f528e51c84a74879eb3d1eafd3590958e3e95206526a213ef52433d938c947c254c7558de21f254fca66a19213e5994bd5fa7d20626ac71323da4b038787d26a8ca64a28fa4d59b254f894a4b353f656a1)
(br 83
(k 7 11 0x12b2b50f4a99a9915a648c9a8895cc5fb05132899fa43c465f246552ad06b54966c93d98619ac706b8cc8491122a2aa29a8f97ecac1bd527c9514d5330f20a35b24c73d119b1927828d615ac705959a859a6192b14268c3c7ea440d7451fd52a8a32ad18ecd12b43e625990f5092b31c638fead4ca54df29)
(k 7 12 0xf50f22c84d4d6f53892156835cd4fd2421e4cd9a9fcfa9f0a3bd4ad358a9a0695b0d42a925640e8e4247d4f90f4256e95119a3947212ad3d9471fc994facc8c9359091926aab4ab4443d4b5596e425523f42561f354f8ab9fa9f5990f2d4fd42606465353f5a31f))))))
(br 97
(br 98
(k 7 10 0x1134a451e26a9035c3e7a8dcd4a38468f3294156628f130ba48a1f2f415532b28e51c6f948a932443957111930504ba3992152a737ca6564d637210d6558a3c843b9167926e13a852468e6b9483bcac4890c0df290d4a6a7a3b945226b97c0c51c87a2c35a7e7a28e972b6a3a2ca39924fa15fa2564ed2b87cf451494cc656206764c521a3bf5422428715b51e4287a2d5af9)
(br 83
(k 7 10 0x88a5f3d4a54720223592b31279792794b44285fa0eaa12b63251e52f9242688c9598c982866d1df31b09ea85fa1fb3124e7ea85a208794bf49d26410ea13365221d928d5984f4469232937c4c37c15532b)
(k 7 11 0x28443ca3a6a88cad42a928eb328e64b441227e9660649c50ade420d671086359f4a19a85926271106ad0861e68ea12066b54843d2154a33475986b51c40cd693b2418d7f3568ca4a39270cd2cd1c93cbe062b5a225f5b2062ccd194890c0e6b474e8a3ca52f10f2649d245a243d279acec4d68e13b3597c0cd701)))
(br 91
(br 129
(k 7 10 0x3d5254a42768e2349d97c049492597aec66a125a8910b597a760215a68d1d2f5dd54495624be02a10438c655a83450e24a9495155156c265e28b252d44ab446892a5055556c26531f1f2246521f294c4c7ca5345928a9ca45749d0c6ad48cbe12c5)
(k 7 12 0x1a2829f28318e6885d89558aa4254a158b1c80891252955db45073b1a234435aa55a50832612a94853a106f50fd41a54a1588908910f2ad639f26362d4c2549d94a2a4a44a52ac715af96292f808a1232908ad7cb1424f374f937568f93461f29050b44a9568d187c5494a7697c04fe2c431462ab4b522e53210a08f66f4f916f914280b468e484a3be4569224ab457713))
(br 85
(br 129
(k 7 11 0xd61f5921fc91123271a2c94eca49ea524d592c509ea76aa7ca6a4d5931f155324fe324913589e9f4a124a325ea43e7a6b58a3e32468d4409e98d227d274d73580837a3f2b62cbc46626265ea6887d13277346022847e9f43f68277254a95898b47)
(br 137
(k 6 8 0x3253b2921e64c550118ec52523461e4a45085d68c5437a22c54fa027f0a11f521628b1256c54a84ca74b112a92b15523f44a6327ea75a347)
(k 7 12 0x12a7c9526383b9fcfd68cec284959d8952a68eb1125508c92564c68e9d68c5464a6a6389d68c04a3992132f52427e9f49092951d2242656951324bc9584aa45647ad1c1231baa85fc6e573526a1f64ec994b453a4d5213f44d636f50fa669faa112550a56c70d6a9031cd5214e8a94667a7ea556215284ae29f0c74263e2131f31cac7c90954b258b53)))
(br 79
(br 157
(br 89
(k 6 8 0x1f4ad2324266a689fa9d1f264b144c899468990f2951328d878d17eaec3c8949f341648a10fa790fac9928ad204c984864a02ad275a27f)
(k 7 11 0xb1314588a9629a25d1624258a95cd447cb1315223f98e47e97110ad3453a2447f3f5624dd4b62b2442552325a24d50f3f425e7f94b453a34535808a293566c950926a7e9f562830689fc68d1cc98a87d28562809474ac218d6c728e64be58a0c587cac62be47eb457713))
(br 169
(br 98
(k 6 9 0x81928ad88a0aa924288a8292a0ac912e25cb11039b92ec93e881cdc97458abc4c92c0cdf290ad978489627d27464d765309)
(k 7 11 0xb315956942414de262a91faa12ce8f1307f4855a1fcfd3e9a21fa899195987d81d1c7ea1240e6a6b0b6192832ce36554649f6067f949114148ca06970fa84a0e3e9d03f9353f68e5915293a6a7e9adea274fd4a847e4e9aa449ab1c49e261932581892c0e6a7f02cbd652fd3e893a6a4c927949f418e90c6535a79194d4899fe4acd3f542b1))
(br 151
(k 7 13 0x26a9d2c42ee521fe4e31d0f4563218d2b0fec718e87be58b1324e49cfa2a509359511517aa4a5ac7f9ea8e7d28ea158813a6694c83b58c67f2a29a95a5453a6b80843ea27d5d92528a63d45358f88b14595929325232509d48c258b03)
(k 6 9 0x1fab11a258c6c31636b318a1f4b1316223d487a32cd2026289966d754194c0c4c55a5d9624a53a24b1120668ca6320bb68c15fa4ad21494588df29414468c2458c93e925534b6ca50537be58b13))))
(k 7 9 0x3144ca131f0e689aec4a9195687f3f58af90d64e81ce2ac944cfe2327ea0c7ec4d76d12327ea6a404fe3f49562884a544d68a995dacc345768c862caec63449a89162caea62025d9012b4bb8cb44245459e9761774562be6261ad1f2c4244fe35c04bb176504ff5111f589255d85da349d80cd6072f)))))))))
(br 102
(br 91
(br 68
(br 124
(k 7 11 0x9729d0f29a4394d21e624d9234baec8795f2172921d769523e7da7a4b51b17699a528b98a4442d339889125c2463645944791565243c27c8baaccc45cc60a23e9108b3789616627a1df661ccc379f6c796848bec288aa8b30c87a9e7aad)
(br 99
(k 7 10 0xbb40480cc45aa131f09d8be244c7638f884c7c526c7310befb5d93d14998d3603231f60592b67f195ac2c8093b5d95a1d53622c6f06f2cab53e22c5ac7c3790a5a8b5266859bd5a5948837d54308df311ad1f2cd2b29)
(k 7 11 0x8dd4c87c8c94a9b3330c4a83fa74978088b106379fc37a5d5a26b234ed1325291c9c61a5d3e4cca730c8489d29e533587acc2ee4a84a02275f64263e2028f89b5dd7c275f659d36461ea8b26c9d176a3a542fd3611637986914f8bf4ed544ac7c425273f8919fc61c3d3a4aace5303)))
(br 88
(k 6 11 0x29d0a9f0ca275054bd2345a061e58e27c9d59c04116594f8fb8198e27566f5099965165986b0f2830b28b0fb23f493c84ccde5994a458e51c7dd7c4dc8ca494d84cbc09137c948b2cca606ad)
(br 72
(k 7 12 0x14e4ea175547e43010ad4f4755d87da3e9512340e3e1ce66594e881a7489a2c2ecc749e632380d243ed255d9114953a809e4909ea176c756840e4b1f4c52a18ead0b52be91a2d3622d2a103afa2d5abb13e1fc6f4aa9c3b8ad254f59097a0ee30c944dea631a465fa2cc381a74b32904b662aaccd5a22c94c6c27e87a36599490f22e7aad53898a9cfb0b522e5229c8b9eab576f9)
(k 7 11 0x4f899c255a4261e9d1252aa98aa28fc24fb4a88b14d81c24f956aec2428b30d254e89295990a74d2274bd0bd3fcc49297b2f84c044e80b69f9991924b2987a742124b26eaa212bd8f9f6bb4a8309f6c70fb3fa1e0c394c3c91a22256533381a743e5f631d16bb568c72cc918599489fc3c7f59a760279))))
(br 79
(br 93
(br 140
(k 5 7 0x12cc2952c408e3fd1c9647e46990a75989981859cce6a2cd0314e4cbe48fcd64689)
(br 126
(k 5 9 0x35ccc919f48b949f2912c44591340e8e12995a6a4f5f2a722e4689)
(br 154
(k 7 9 0x252912c49914e848358c64d9e46d4ca549e93a588793d48d8b35552399d2446cf348cc6527d27629d3b5988fcbe0617c18e7a46d3c1f51b3b05b98a6e464f5331311f51b4f4249e8ee27f6d46c95e689)
(k 7 10 0x7d11181a764ee469512581a4699112224a64588953848c0491a272920253e52929e4893e87d131448fb234c83e9e48fa4a29e468915d3e64648d2a3ea66a28d11f1f60689888c4e761f422e4281798f5046d253d44844cf5331f12b3e48b44854656754ccc44c652808c752d034867a0c7318cf3d4c6da132c7a89f6469b))))
(br 88
(br 99
(k 7 13 0x48cf31e691d3ca4ceca7a76449ea25292a67770c74f24a99ced433527a9a9323c93584844d233fa667d13b999e66bb39130fef321333aa9038f8494c6792b653a668b22681a6679a467f50c9c9d841d665e276a19a8a18896327a92892956c6a191c644a4fa07d50c8d4efd)
(br 63
(br 129
(k 6 10 0x5ea849a9fa28f113c9127d26a4b5354492d4d450c44f226aa140491bd65228b474453548e3333049e52a19e9797a8bd4d5238ca6497a6a88a461372379c9440494a4af359a3e223254d4fb09)
(k 7 11 0x88c4cf310959929898a4a430191840cfc92a1349485e7271e6908994249ec8e6b0f22248d3b10e9dd4491c9e9252420c651be530128432943195e8fd46642265091e443966891661e61eaabd44d855a787d35a866b33))
(k 7 11 0x1fb792cca129e939ac48e321e5367eccc9789ebf49b91a6b1f1297ea3227b239a8a3ca484cd4a4a4292a13238d921445353f426e468887d9a89b4d6524d63f250db098199c46499c9d4251c9aa4e890b293ab51923293c04da27b3505f1be669b488a129c0de59406528cccdfa8b)))
(br 83
(k 7 13 0x18f293e48990f6187f59d1c49d6661cd43e55a29a7c8a21be533147d8e19c939fd6723111899fa4a5114d523639293e45565244cd490855cc66a7c9130f61a44468c39a87cab4a3c4c4855b233f837ccd1303ecf4b1ca6628fc8d8e9910a4a53548c2443f58659d1e5210ac39aa471b33885638bd267354448cc8d162f4b313343e9e2430193c8c82845c064643cc749e5249c99a7f1988c4cfea1)
(br 128
(k 7 12 0x2435910349cce49d8f293ea442427d3fa8448927094a773340d1640d868950afc8c9192361e3f861d251220b272127f408619fa939e47ea3297055929233e9fd42b324a22479206461fca49e44a6468921281938379421f4f27f4d8b316689045b0e9290a8632ad059136555759387ac9cd622cfe7d9492925c8b08ccce7e27a5526729459fd42bd)
(k 7 13 0x16321c4ca125b24a84a0a9493d7c891c0c4f532f98c9293ce4ead2064b8f93f81e4ff3b9989d9fc3f8f33549e4a49e12b30b330e6a4d64e30c51d3561a2456a660649e4230cad1f49926a8987887a073549d22093965330312abd0fa3caccfe2f421e534251224e7f3eacc87a428c849e06993fab63e15a9922444a344c8991e521938795997a7f17a44566569322cd3544c66669d)))))
(br 99
(br 133
(br 83
(k 6 10 0x4cc37cbc9192e9797e264df3d09936a6b5123e37831a8b1fb199c1cd320e699246895689aa46995d8631bd232d26a15a7aa44a1888809cc39d8c2655a80c4cdf3f)
(k 7 11 0xad2cc9b25e9712e4d8f6bf17e27e3c9f4feab04aab56625491559bc2b52e0de892ecf3598f322296a4556fb0f350833a455610237a244094d1133d2ad8c56a02798ea1ed761bd133f4b83a99c98be4a11233da2536b50ab9585e912a111337aade625c3fa0499ac6899bc25ec72356825ef348d5a9704aa42f3aca6a919fd7699))
(br 121
(k 6 9 0x40a843f9661fd424bc849fd2e1227f55c9c2b52f2851615aab264496029ea52a8a84feb11234c91a04b4aace6abb)
(k 7 11 0x2025d848967013f8bb09998a9cb38788cab4488fd4d61ea705ea2d423f52e464fd53c04df2303ecbe669191123f2395933266899bd1148d5a10b0f509354fc91cb5221fc87a568526a26b0f4ad421bd2356a649a9ea2427f56a4562109a98508f29bb5ca44d9421e5232f1199eaa24f5254ccf284c8e02ab)))
(br 95
(br 94
(k 6 9 0x9716a286667f15625c9f86f999fc61a2d4301129466063c8ce3f9331e6fb0974392946516c350a74878ab42c4bb0d42a7)
(k 7 11 0xa72ec7b1354653ac314e5d91b275560c6a708799932bb858bb7984d5115da1c9987353aacf31335dc2e569526a4e840a8602545355d894a844cc9145a758626711405562b22747f2ed029b1094e89b5dcd5e70310e20735204f35a8f32b45a8912b5871b858439e68910e265e607f40a6616ad5d88dd4c85c4c48b0d4ef9))
(br 83
(br 89
(k 6 11 0x10f1f24e0fd23636999be5225c9f9be1647c48549939fe47010879a89a85ad3e927b91aec9aa2214238c668e112674249aa741fd42ab26a6f91846ca4919f29aa25870f)
(k 7 10 0xb11ec50c8c5592f42d234c891cc491c7e5626b0b257235da541ec87448448fb4ac2c18c8b3d933235d8398fe48aac8c937232360de7318e7f0b5690f0879bd12ad042cdf318d84f66a6387a4586f9116031cc64661c3c4d61611a6391aed3211330e8e25cde25c8b91c041fd564ae4661c3d42bd))
(br 93
(k 6 9 0x8888caf63e2f5354665e871022547d8fabd99c2c3dc8c1fc3f91a38c7c4fd1f7d8895ac2d0eb303d932ad7c97a2349da048fa1d66f3)
(k 7 10 0x10e798914ac1deab1985a25f2b512a27e27efb4a8f33bc2df2ad03f9f5225a93f3cd421e621e6961a853a1f491ad4811fa48cc31be5222c6f30e32a180af443a1e378f31333ca13013f842502f321eab30d3a10237c2c87a4e06f9fc949fad51af30818f893c7de61e6811e695cd4799be168710187b0d12b3)))))))
(br 97
(br 75
(br 95
(k 7 10 0x29c99101818894f9a29d07d4060642df2b50910fab5498d14e87da04409f54ebd20240de62743f49d9ac051626b011f44a526fd4f8f31f443cf38ca74fd68915404408d23c9613cceb190799abf4081999a53a9b10199901938913ce7e51434cc52795c2d7aa1)
(br 130
(k 7 11 0x17a68c04c90bd2860264859b26666f1e6648f35e9a2284c520262a2c62af4d199cbc808a90fac96287ecacd125321498c52024e98b5b0da4a4c5909fa938d85e8fd5087ea85529316e4c552890f3388fa9d0a9224dec599a7c7e83ca34fd598a15e88914e4ea85522dd1516e93c06424a43f47d94cc453cf5f21f5010850de8d59a9da2037acd126493154cac0da8955be58b0f)
(br 144
(br 98
(k 6 9 0x50931549bc40a522ccf3010bd509522ac3eaf4f30f1421dd529f0a15e837af4f22668d9b55291054a6ca74889f3e83cd847d14e91a784ec049790e1e55761ac92f2ae62c9)
(br 78
(k 7 10 0x2dc94cd4e24dbd47a8a76884c8a97993ce3311e61c53e2027187acc9fa5e0d30b4be5617a2f65e698086903d9a4799aaf42ab3534ca61e153310692065e87d65e6a11923449f2ccf21e487a02799a4993249e7d)
(k 7 9 0x1a2bd09a688e3310992a5ea4a5a238acc939fa85885af499598c95a9f443e7a7e8fd27e8793f3d2e92742cfd3e93d464fd27f0b0f627d0f3c8fb275ea842a468a0299368852057a2f5424a450af499324faa7)))
(br 151
(k 7 12 0x4ce6a9d02ecce6ac52dc276662761e43df61d49d5086d43c99a1ec96284e9c47da24454ea3cd3aa1084a6b334f9922753d4ad3587b14baa905a9f4a199838a744e96a7d0ba4ea860260c9107925ac936aac999924f4baa962c0c2a53a53b444994e42d3343dea809a224ca73e8948798aaa429cb72727e8789329c9d99c6493a56274611d43aa44f39fc2d42284a9244489e58abd)
(br 67
(k 6 9 0x2f50b0bd5986f2f5429309f344fa26abd50a74424795e9197cb144e901408c57c8c93147e96a629926f598465429d42c37c043a922c55e82766a629fb471124e8f962ccd3f3d)
(k 7 10 0x7ea742454293192c52dc1d4c9548c55e8aa98aa92f66618aa97e97c324509d5525e864cccfd2458a6f16e5497a498a180854bd47d4e8934885154293275fa9f064acca9448f912950932b30de224a13d66aa90a18caf52627c409195666ab3089143593d66aa9142bd4e8a92f45986f5482bcd46f5eca42f68a3ebe58b0f))))))
(br 90
(br 103
(k 7 12 0x2cc245f25989321c90a0ab333c6c2857a284ab54882891a36a19099d670f09d9095646d0928450a750f0311938912405192348c97e10f49cd698cd67a4d54546531909c53211b43e7aa2af48ca53271454c53248498afc879493d52421e6b299394d242bd21e43d2779cf632715090343c2ecbc252bd4f543210bd50c15528b)
(k 7 10 0x10f3e42449fa1ea9569124e84e966028b1421ec1c49e8b21d3b030a1246161b50126e0608180a7443926a15e8464fd508b756a4c4c9212f45ec450599826a6950af49a96f0394a74949274d532135388d6992329aa857a4d4b7084a064e5ba6b2f81c0516bf))
(br 84
(br 103
(br 135
(k 7 10 0x12671126c52da3e52ba2a243395616d3e498a28f516a103391723819ac125819a29f2d9033984f1ac285312e8a1314f25f45cbc6891507baca7493cf54224d8a27b231e691a2d1b1e691a76632113d508a8b451a4ad450ba4ecc5120a1316c72b46c73498691a3591a250d1499a4628a6f95cc51705)
(k 7 11 0x1231bc7912398c8498a561bde70524226f3309e3c8d7234fa561154a5432179853bcce72709f2d9fa1a24ad555089f2458b5927a48a57319081bccf592b29f82c6c7985091b2b0d6915592f25e245fa6b28a909fa79458c54945089162c84458ce224a13c89a96c9aa44fd35cf53f03))
(br 83
(k 6 9 0x7dcbc4a53d3786f1923246fa69faf9898565426f82c6c9a9359e895ca49ebe41be7e4f5f25b898949239e99c469923da749ec6e423e495a749ec6e0b0f)
(br 91
(k 6 8 0x21e2b49120a9da270f45a244bc35a7d1615a224ad94a2e1e93103569921ad034f8284713d96c99a06730ba2472135a2e1e9d)
(br 98
(k 7 10 0x94c8449c14a390599891358f90d73d4850533c3c4292220491909114a62627a88a53132229aa7a4093d489accf030e2194378ea4bce23e5110eb0532ccc9e20b511fb3d2435b27e2f61f472761c57a7993182cccba2624f6fe5b244fd13d2da42489fb0312981a423f523271215693a4d67a7ec3cd68b)
(k 7 11 0x8c9567ec4caa94298c147a95a989432115a44c3c2795f8da7e93835ab4890f2a187a2d0303a8db313ed5a2450f22d4213d4166226b312dc3c2b54228ead98a2d131509095a4499e360ce792427e9ae064c54724c1c4899aa066b8790f0a3cc61e8921ead8a88b07956912671122c9134f47acbd052fd54569a220a127a8ad3d555819032b27aa7b35879ac8988b3ce4282cc6669d)))))
(br 129
(br 103
(k 5 8 0x7a9e4aca841f53e0f26727e42b325e1429e99cf2ab09150a1c1cd5649c48a2d42bf)
(k 7 13 0x7e9f44f512244ce6b06b949338c84890f5580af448652999218cab44ccf21e48d3f41f61f2935acc4443e8e32989897a268925255b24d6c51298789993d3613d1622d3e43adc22c4d64e6b978871123e89ac9cd69f0fdad8d6246220b2915ba2e524641554096c733264e22c735bcbc1552ca2d6f29087bd4466a75916e2f65f27aa88b10e45d65433504dcad0e558a15ec4666bf))
(br 69
(k 7 9 0x25ed1484c521e90c648c98a26a99464e2bd04f38887c6479a1e69509190699093d66cf0711225990adc688d148a2656c50b3e561f4a1257299f93f51c285262859f2b17a689199acee1e33c8ca8e1a66a5bca63626a4c632712428cab444887948bd8c92b2447ea6abd34a841c4ad90ade66bf)
(br 135
(k 7 12 0x16c7313c6b26a90adc2260a2ad194be6a12393a8519314f590b3cbf0a14656620d7e53af455818ce6ab5f894c4cbf4bd4ed125eaea7e49cc5466421126d17e979c456632791e64f6461eb2f4f48cd66666b9a8d14845fcd4448f24850564e1c1f5224d4856487d3f471234f2ab0d194a22112bf1e66a90c64ce9f)
(k 6 12 0x33cbf19e2ad7ed10b36793520c9b3457e14c9097f5b0711f4f264aac90c648c956438388fd3eaacf207d7ed1cc90892444b38cd57e4d643290fd316b244993054f8cf2fc256ab5fb44e71b)))))))
(br 122
(br 99
(br 133
(k 7 12 0x49d2d2fc3aaa296cbc2b4de4a86f5897f3f0970a92b4b13aa526f9f8549bcab1625ec0455839d24dead9782ad221f526b1122ad5fccc0915fccc5d86f56cfe522acbf2dcad93bec5586f24c49aec0d72996a4552d1)
(br 151
(k 7 10 0x99a464ebd25a4697aa9113948ad2a47d99a9c4253649d3526aab2dd22103271029b2dd5b011564f9264588b29c54cceaa2f45b9cc84952174bd9aa44d64d42fd16358c65449ac25564a50949c9cfab1151888931bd52156792671144eb213e559f48b1573312254a9e5244c2dd232d15224cb748af44b8915b84d9e48955ab612c5)
(br 91
(k 5 6 0x1f6bb31454c14b1a4e49e061574f898689fc41a7c58cfe7729)
(k 7 12 0x4a5a2a903eaec833fa1e5fac43c8c55482a67ac50a91e57b3388925545630a9316674f14e9997c5698a4994e9b2072711124e4e24d5219d0922d8b139487d0fe54ccc88aecc5226316b29a899ab431666bd888b12a484af4d10795e9f527299da7c588c53c95224ea88a2c4e13530c5ac8b19a9273b948a70fe54899a457a5455ab113d5492b44b1622ab))))
(br 93
(br 103
(k 7 12 0x792252907f3e90e1299a9e53e4daf49194b4862222cfb34895267211472ca6b0394a1212ab340d124244a52343e6a7d12948d0f9abecf213b9a9e4951219aca494c2da29d02e97a7922448cfe7d9a9fa26a7d2167ea0d3a0fe5bc948b0c245acc7e9f442e9225a592266afb4a9234cc958bd919f536b104aa429b9181fe764c537239a83fc8e1699)
(br 79
(br 145
(k 7 12 0x2c4358cb211fa4f56753e6a4b12b4d67a58cecb398b131224f61ea2a422c53d14558a424ce7b4f16246d339ecee6a20ac962858a244d67ac97e9f4324a99e8b39f6a94d42a642c5ad8792c4992627daa4c5a28792a4990fa4cc86065f095988848918dd9c486029ed7cfd3e8a92258a9b)
(k 6 12 0x1fe5313236b192b46d662fc3fac52144462c16668192b1259fa67110afaa4c5ab8ff2989d1c4d47f3f509346365989aa5cbf99949236aba44a49fe2646d332570f82859a273f43c44e7e9acce233b))
(k 7 10 0x1667f11668afc4987f4143fa1d665fcec3f98a4989aa422ce270f53c8c4b8bd344b3438d12f853af42b90e21d4eb3344fe0994a52643a757f0b03dc8d224192e27618a9181ca50b0a7549a25f9f8b1212bd12345c8489b449da1642e273f1a27d8fba3a47033f84f4c59aa4281c8e1eb7)))
(br 84
(br 79
(k 7 11 0x11329c3f4bd9e88b17b279093329d0989b14628ca0b3297e8775eac425f333f5214b868c84fd0d67dc0c7d8b222ce256ccd3a43c99d5497a0b313ed4e22d6249c89cfc58cd444c1c57b23458aaa0a1c57a8b99c84117294bcd7036297c267055393303faf4fd99965622c4a72268195b91a2c91a5e222919d5621fc8b82ccd8a9b)
(br 91
(k 6 12 0x39a36c92262ce470f1222367f6488b29c81bee1e1fd034fc7e93b0fa3ac43ee5e192d13f86f1494eebea787dd7ca9d3eaa29cd13ee8e7f8d91b9f81fdf6b181ca47d8649fda212ad18da7f0b)
(k 7 10 0xab2464168e2f65e24f5f4fc3ee4f2f94a4c4bcfb42526558ab4bc26d5a485232337b14629661acb34c849cfc4cd272f15a6f7dc2c9fa1e0912b5f68b266971167d87322c9ac258b0f9784bcbc4b9bc569927f13d98831cf5664d448c858b0f9187f16658a273f1664895a22658cfc39cbc7d9667f64c9c3f8b19f8b337c6e16a7)))
(br 75
(br 89
(k 7 12 0x2375f0d11e4938793e1123c992ab24cfe46d6e224379e48290ec962d1c3258a1fa9f1353c9a221d927f94933236689fd0f82cec0f2649fe6a1927f0fe94a029f93901325fa224793258a43c9eb245b8de3fc04d3231012b4c93f89521e7f0b)
(br 98
(k 6 7 0x8290e790ab4d512266ab4d5929f2668492b0de1be46ad3caf41e421eab3cc86461929f2f4b72ae5f03)
(k 7 12 0x10b2164f92313f3368a06ab0d140d9227d034eadc045c8e027924e99909231233f9365bca41bcc91ae5e0f24cc86470181ab427cd64d84ca4c4cc8d4e48c4ca741fd322668dcd4fd21268c9cb748a4e520fa35a442045ba6a9197c245b8b7919a40d7239a84993f2393a66024cc99a52691297d9e49aa6616bd)))
(br 129
(k 7 11 0x21e34602ab15a5e8564fa7f5898a9f17a49d355f92143d2755b3c7d8fb564d24483fc0612b70994257a5988098c3cc9cfd5898a1a4894256e0fd3eac462aac22d22b71fa34acd9f231625557a55ab217cb124eab9a85e97e4617c3f9f49aa6458a2cfba383ee6a9f2aaaca6aab5f89aa4417f279ad54599572b16255967476787dbf421d167d9fc5561233cc5554bf459632ab277da456f29)
(br 135
(k 7 13 0x4caccbd3148d4bc6889959aac5e9a22f4d155afc2623f683015444ccf4c5959a29085ea4cb327b231621e5561e57a2b32f4ccce6a9f0a7225099a8a7c0642b72462c48891ab30f2c59593b1323ca4c3cacc3ca5f3312a265623cc8e6a0f2167274cc8e42cf)
(br 69
(k 7 9 0x21c48e024865e4a45b9fadc4855a5b84d5a30913538a657a1fa5958a7c3ecc520d7a5989b3f56217a5b9665b93b3c99a761fa91404ad499333f489a669d929a9c9d3e4045ea43295b85ea4268ccd9ebf)
(k 7 14 0x4ac67acc5fb445b8fd17a792c4448f3050bd2c6b64a87d1e4d124557294f843af4d126a9f5fc6c5b8f2099a472746cfab10b23c933214f85bc0453212a713e995e9093eca713b44c88c9d3e4981fa9acecae8d91148e4e9f3c87924e5933d627d0b7539a5661214be6689a7c1573523693949354a61624ca99279aaae024a68ebf2cda27f))))))))
(br 132
(br 67
(br 93
(k 7 11 0x13f3448fc0c89a0711226f91662ce6a27425d6ead68868add353157a12a59c9459ab4c5888bd2b4c57ccec4c901345195e93acf12b9fa964d519316e6464d13e45e92662caec62dd19316261513155af913a1f6b756b4468a6a1f72d4d63262af6661f50147c7d9418fadc254fa4e95b514d6072f1f21a325a898a40e3209f62cb49996a8a9f4628c54896a2da766af3)
(br 75
(k 7 11 0x80a3f0311f81856d6666b717a47d6e314f90d14e95a3157b29acd4c2de668f8b72cd8a34494a3e8aab5010b33c922c5ac8569cc5e95a930b768ccd7f3b1665a83464e202d18cd655a4d5154657ef309d2f48cab47d3ed2624d8a15a5ea4cf39385698af909d5a96e0e29324ec92dd5ad12324d6020a635a458abd99879ccc5bc7c93a6a2b8fe359458fc06072f)
(br 90
(k 6 10 0xf333cad0649fcfa252999fd5af901272f5bab49d4586493f1f73579a7497ab4fed11a20b393a673580af43453a56a02465e62b4aaccd0115b1f5b880af468a759f03)
(k 7 11 0x7322c7f0559fcf31163f8ab62cce6a9f2566282de9b2f4d602bd17e2b44065ebf2ae4e24f5344c5f9562fcc92b65f33092a6b334fd565fbccfed107f40519255625e91f4cd19192889fd5a1fd1124e3fcbcf35f99e129aaa543fb2499ab499c056f03))))
(br 77
(br 98
(k 7 12 0x31c9d19e4b95d2b58ea9152c915609d1b5232f3e56e2a59e2acb72b58e790931bd523e4bd5b85ea44488fe0ff538aa66a94f93712244a7cb72ad8f130b72a4bb13797a46c7ae89716e5b25e7996f379697a176b74e84faec5ba7416e755d93348c97c0d2f2d64a549b9924dd7ab1)
(br 62
(k 6 10 0x56976404bb5e8950febd55cbc588bd274bb4aa9c5d903558bb979e6bf058cd4bd3f8631359192d111dd229f024f2955a469f8993b5f9012d44a51598a02bd0f2404ba1e53ead97b1c2f576cf)
(br 143
(k 6 10 0x16ec712aa925231d0397867aa4b11769591cb454897a525aade069d02de469d4aaf44444b98e5dc8d292752a2ec2ed6f030f2c797962ad)
(k 7 11 0xbb33c5a8cf5d96e4ac944e8bb24e5231e2aad2668085b97e9d031d6e4fc4cb2ad9485dc4cb109d5dafde62fc5dac59f550bd8aa02678bd2b5763cd233e456af4b72523262a5da7c5b90191956c789879a741654e5e92f1fd3b291e64bd6e2f53ebb4a88aa026d2549d18e4aaf57f31))))
(br 62
(br 98
(k 7 11 0x33c64a264aa7c4d49112a276959ab253ebb13b2ecbd4f838b25561f281881d75769f1334f8c94aa06ab122bd97a5c55837bcd3b48cbd156894f837a9cab28a9aaf41bd3ead978bd29cb3125379e687aad2a145919b49528abd4d562c7)
(br 147
(k 7 14 0x8a9a29a9fcf240d0f246889fd6626b010ff495894b267132c444626203352ab49589fd569f09f2cd62cf0d125f03559036791326b3324b034fafc2c59e24d7eb51565e97e40c2b4b5a6b4480868a4c98bce2abd97a5c9a881cd53e4ed262c501919152545262a5364ab1799014d456c545593e4994e58d365ec7)
(br 154
(k 7 10 0x202b32f49daec4eb3c638d14e89909f3ca75763cc932accf5a8d10b7015ecbc4a54e27cab4e8c729c29e1e9d1fc3467607187ced3a9f5da5481a668a89d559e61a3150914faec2ada23cd334fa767620624c55cccf368a759ebf043d3e67aecc718e2753e679fe4a13340cfe879769f12f48e9a59b1c27cb35db3e02b1)
(k 6 11 0x274b513ead06d29c9f569f2132ad6391568cbc369f2276ad24cf363849a75a2bf12316711a4ac4325665889da7d7695))))
(br 72
(br 98
(k 7 13 0x9f0c797a9cb713b4a897a4c97a5c446269f33d5224c95c8c9586f63bcccf538c71336392981a556e27ccf12f48d3b3ccdac758cb44aa6a4d54e095949599ac0d6e9d0b78186f1ec1e4c6b763ab412f569bd164999e097ca44dd8e81c4cde6b0de954f81ecf2ad1354ea556e040e526b4f96e2c66b49cbd2ebd)
(br 91
(br 86
(k 7 10 0x18e68cec8198eab2f51512f5ec04498a2a9b257d95d54ca69561fcdf132545eafe6244cb134416626f90fe2ee265fc0eab2924e54d3b9f92f1763fa54b131818cff2f106b1638a2ca4a2863a4cbe071f)
(k 6 10 0x19e6f548b13683c8735fc0d3a8913317e9194d97a6b034e97b010a733cda0fe49976679765a17e835eb445e85d9553fc0d314e840cea94aecb12f44c4f6554fe9d9989992981a472d2f481a763e95))
(br 84
(k 5 9 0x2e863975318994d58a243692d2e92989b4429cbb2c65a9512e5d8408def353893cbd26ad)
(k 7 12 0x1625d0bf539626d25e5897e4a87f13ebb33da2bd1563450324cf35f9032ec8b49499c3c3897c0e2795d96243d574f1625f87f2ec3fccd2b3b4f85fa242ed0f9784f926715fb459e9d1a212a68aac4aac65a1629f0ab6892aa713e24b0355926bf4e8bf13e5fb449aa557a0fe4b94ef31a2222bf8184462a715358eab29a68a4d5b27))))
(br 78
(k 7 12 0x24c2569540e5e3449553927112193254ac0c9db457eab0ad4ad3531552819a226ad15388cc0c2eca724cab9ab457ef3226948ad404c59790f4066a1fd0143d6612f8f95599ab45f94d97c0606b70f3629668184ec9379afda2cf)
(br 86
(k 7 10 0x7cafc12b593e444d124ac458eab103314a94b9272b240c64c563862be44baa5272f08796a43d9237aa54e17e8122c378f258a64ac92794a558e24e8c89354cbcbf4bbcc253134bd5263887aec8797e97ccc5fa9d162d4ab2fcd115694be52618e81cbd2eb7)
(k 7 10 0x9729cb52c499087a243ccbb49992c597aa429e5e558c579a543cd4e08179afd2e4bccf4c8539772f33d52404809e68958d344a855a558a0c555a54990c595895315e6b1638192a779a546399e995d8c718eab16264976b712a628c564cbc1bd4e0df132c52f63bcc5db3d532d)))))))
(br 137
(br 99
(br 62
(br 133
(k 6 8 0x1e42845ba28de574f94a4f32f0f226c122a1988f293b1afc18d7e345562fd020febf498812b27995b1510256c841f241256a62ac9514ebfaccc4df3f)
(k 7 11 0x17eab2027c95924e529f1634fa5280c8c11649a7e5243cbf0f2ab0bf4fa1e80a4e5e48487ca501918a714949ab3152924fc8b27a79acc04538f2246b127d1622c5ad8d272979c9c456762c4bb07955c0646fd08b2cc37a9de643c6f29c1fcf237ac5264fc112f99e90f94a027955810cdf6322cb13e42c4de55a253ec5))
(br 72
(br 133
(k 6 10 0x4b46f0b53456e4443fadd560c5b8a9aa718a50a629327a96a625655aab37cfc5b81bd5b450f91bec73d2674d2a8d13c8a7292d196cbc558a14984b542932acdebf)
(br 98
(k 6 9 0x2055a58a2c46a9c4592f53a4c29d522f44854e8d94a7c9281fe527945adc949295b89f22ca79789325aa70ad9482fca57a8b918ad2a496a9de66f)
(k 7 10 0x12314e3faac9f13125b251433d3453e2ac798f34986b559bc44846ca5a29fb6aa41169f948a714d2f57e930d625a713faae5e4f5019184f9ac509fc50a9c2ae6250a4de7270d12b6528087cccc4a95b290bd94c06aa45456c04688bd2b56abb98929224809fc398f23fa4d42b7)))
(k 7 12 0x13e5baec5d94ead4044c89da5f33079499572916b011325ac2e8a42c5baed0134d54978935f84492aa74f822e769f16a9313f232dd7610b91a64815689f9169980cc427cb724e2a1fc33afcad07f49ad6161fc569e48b07f49ad602a10892a53e10a9f25e85a46815389da047923294a02449423cc8c4fadd16c5)))
(br 93
(br 79
(br 62
(k 6 11 0x1314945155d98a4a1fc6768ca5011933d1154a57e79a4646d034843c91a64c043f87f14c4f4893190cf6be9b0969e91a0a62791133cad034489d4fd031254ea472164b1464a46fd)
(br 72
(k 7 10 0xfd2545496e2dd2b2512f3cd23469fa274bd5bc0457d1a5b9fa2f499388f9448a74acc420214c93949dd1a7e9014a4f311aa93f4d60772cca42e91aa907746adcfd98b4481a225a491cf51154846a2ca794835c9443a9d92c5)
(k 6 12 0x125193011933116679b44798b116668a34bd2768e1b49d408bd88c6468992262d17cbf43e5124ec954bca764b141164cdb64a2649517e264f345aa8a917a468ea48cda99988c9152a711246a2d8a9b)))
(br 91
(k 7 11 0x2072f2967f09d256622f48d2b49d2ca96255633f12543d2a1164f17c7f087ca55a207299292513a5eca56b552c8b54bc94a4228ea5a2df30f1f33f98845af50362a4491862c0e5e17a7ca9c8b17a7cad67e9b)
(k 7 12 0x1192a4c588992330ee9f9664b1ec629224dc8c2669d4b65e05b88a6e879fc2c7ca423e65e2054b045a5b5f90c8cfe87bcc7ca064fcf9859fa42d224ec933cc7cc2d3621614f0b95a543f56a56be413f36c2cfd5390b4eb46623cc68bf4ae9339089d68c2cfabf)))
(br 90
(br 91
(k 6 9 0x21ef91298db447c91b12950af44c6168db44859298dbe5227f252589014442857b294ec0c2c6025693620210356d56525921e4065e948897ccc5228b)
(k 7 10 0x4bc9d25e85cfc2cd3a0b3558f943d1e7e7f0b33e5571b10e23293cbd261fd2f79a2c2ada224cf3548fd7c929324f93ec3c859e61224fe02bd07f509194eb44404ff032024a54993a321fe76284fda3a2d0e07d2867ebd0fed11423e850ab6327ea2d26bf))
(br 84
(k 7 10 0x2648b0939492f99a17551329993345cc492916a10da3793345b145155a0dead236c998849ab4f33246f11b4fcfe45a7d8aa708b4954268a2a5886d13d87a066f252999fa1d4379c57a8b62895048cf3879be62ad10f498de1b4fd4f9e6c5538449265890f539cc50837ccd033465a0de68ca6367f068c9d0f29e524a62a58a2d6e91)
(br 95
(k 7 11 0x103569648926c29c8b2c9a492a028885593f2709f22e4281ade5285a444d8e2569123252942d334aa4222d7a0ff291e70b68cc426e568197a2564a2f54e28f534ec3f522934590b51cf32169168a84908ab818d127c92a529ea2a68cbe4e7ea167d)
(k 7 13 0x2ac85cfd2f0d12f50e2cd56156d10a12aebf21799fc59922978316432332556485e70f05e922a73f894c861e2450f4584be6694c9487a2e06b707f35aaa5998a2dcab2b455db4a3a22649acb3192c52a829cb259c0495166ad0ad3f9fad1316b226649e52d1264c99884c92a45493ca5a2bd2c481adc484c953b15222227f0feb11233faccfd31462a06c92523f4f23f59212d23267113faacfa9f))))))
(br 77
(br 152
(br 99
(k 7 12 0x2c699c2c2b54e5d98a80c8c4c89f14e99c2d024cd6e12d95a02b1c7cb1cbc54a7d2624c4fb144caec2d4998fcac2d5425448b4cc0647052a62642ace290cad262ac9f2dd2999825aa8a9c9938c7c539329f0a72b4932de3e252a7176994fd8e4612691d8c5689348d76994ce16950891fca7a9a664ce16256b19767d10b809766d1224caf4244faa105e9fa593a8d20ae8936ad526bf)
(br 93
(br 121
(k 6 9 0x4f48d9fa642653e67aa44652abd23e9184f8b64bc8e8a2fe7e48c9799be448cc953932338999f854c953a27ccf25d1721)
(k 7 11 0x4bc9f1f2bf132cf04ccad9e17e93978244fa4c96abd1227e96af99d8a719e5fa643e49e5fad61763045a55057c8bd13ef99d8bf12b4a97a54c1445be59e0955b90f3f33c95afe17330cf4596a13e27d325acac5aa9699be60a0c6a716a45adc628fa9f33e420c6a72dc6483f8cec93e9329f33d2b23))
(br 75
(k 7 13 0xb58fcec538f92f56b0b0a915a5e9567d1bc54ad63e538ad2f4a717a54ad617531f22a4c9558bd3e56e204828dea905f1fe4282af437a542857abf85ccc5e89d29c64b1464c06421525e91733828bd4ac54ab43e8ab53b252b2313f8f8a992916116ad2a43f93abd2fe661525ec143263e9489d99a545eafd4ef3)
(k 7 10 0x2dc3257e7d26691992798bf95a9cbd0999bc993f83ccff3346d9e15b230958d9bc2760a1fd5a3cc79a47332471b4ab254ea9042d12bf8d952266093a9afc99809fd7ab50fe54d233cd4e27c829f2b713f2314ef399895afcb71232672948899c65e6bd06fb190599848af52b91882a433379aa59e8b))))
(br 90
(k 6 10 0x16f3324d2312ef31567991f53aa41429779af4978c928602192f38f91f5bc0c56a421330182b1c498404aa9363848c04a112250b1d7a2de06bf)
(br 62
(k 6 9 0xcf266bf11624ac95fc85030f309d64aad2a192ad0da3152aab81901143295ea5c5f85fc2c80c8d4e4a45fcac828f301558c54051517f291323cc1480c8d3e485052072f42c0f33d80c8d5ac7)
(br 76
(k 6 8 0x14e67d542ade639a071f2842c94248882ccd0348d3e25e85afc27e7f50af6024bcab13799c2c80c8d5ac7)
(br 83
(k 7 10 0x42c85d4c4852b82ccc55bcc8295aa9216c721699854af454ab45e9254aa76a609693ac94aa5de71f040643233ce325884aca5224b434a749f648cf12b678334fccc64a4c246425692164c8c64bcd52c5)
(k 7 10 0xbf27cbd09f47d6e4bd7f0302556e55b16065ea5c6288fac44fd213fa06c54f99ea9122558b72ad424bc97a0a9f54b1c928b1568b127c27666b7162f3152cfaa82fd1258a7cf317e48d333cd7acf5083f5299192913748cbaa999a7c58a0a99bcc13f3348c95a6af354b3d8a8b))))))
(br 121
(k 7 13 0x285165e9a2b52a4ab0d6858fe5a889314456b27f569523ecc5588b125a6b0d1969014f525344f27f558968f25496a4f262629427f49b1c1133d127250fa2ad3b01315621e468a657a1431531462ac5529f1a225f2d548c72a4d15a81e62aa1345015e9230c72f4a9264d13fd644bd5268a4d5a97095548959593d12a58a2c94cb58e284324fb3d18e45ab464a76421434d23ead26a64a7485a528fcb5a2a7)
(br 145
(br 128
(k 6 9 0x8198eb14c5210b52c5163c84c4c545adc35a621e4fa62a7d3b351625a89922e421162dccf5aca44fa657a1f44fa86062527d28458a2c3e9e58f3d)
(k 7 11 0x29cc7192b71163454e1dc8b6388598a68cb4794bcbc0c545ade428198e18aa918b03649fc98a52242b7628c712e5bc0c4b96e53c867b0f1a23eca114f3113a96a42d1948b72f45b97a9d1291ae6a28642a70fab19e890b2432642fd0a74a96222e432962a7c263494d4508a962c8516284c58185b96a8b68862a7c50a6262a2c9ec0c98a7b2113545b461ecf))
(br 129
(br 151
(k 6 11 0x6b16e4f89aaab214452555ccc5689f2ae4a1f4fb9eac43fa669493322c949ad3ec512e2f53e2b29aa755613a7f13b335bc043ca5a2a51627c62942b72ad3acf)
(k 7 12 0x2b2bd202bf18ab113e5f84ecf4feac8b11f69d9a8d164aac7d98a2747dac4c510eb6056daeaa9d9985acb54ed54a13ec7db14fe17e9ea24c52c44a96a9d8fadc5896a4d56b5f95916b35558d125468964c516aa15bb3c9996217b212c4b7628a4a759f11))
(br 153
(br 78
(k 6 11 0xbf0b23c99244a52b7094a4d42cf12f2fd0e67956116535ba569508b5b845a8526bd10b5f92f49895afd562ac7324d9ed1156299264d480aab219484324c3ccd44aaf45eb465e9f)
(k 7 11 0x5396e67aa44baf44bb4417b2f4ba7c8589e9266b97b1c85855aa59e4a53e6713e314935e9a21629317a9f2ac68add8e7917e438589522f6233b4f93b10fac8c59097f295b84aaa43157b116785497a9f33c628c5a697a56adc2fd8e548a9688a99e85f1ad7a484d156a4e5e8b))
(br 73
(k 7 12 0xfb0d17dadccf045becb55e98e07f4eafda33b04ec959e15ab5496771117a2f5214598e2028b689f72f16a3ed52638c72fda30b0bd24ac717ed19d8b524b3b888c7484d19784f63e97ad4d116a6898ebf85d8c6385ec04ad4c87d18e2a5295ea844a552ad253015a9012362f57e90ca68252cbf48463cbe4a13a0fe9d8dca45fc2da353)
(k 6 9 0x9dadc16ed19da56cf11f9d99f114bc29d525e98e2dda30b2021fca747cc58885497a68c6e5218ea72d46397ed18585f94e871526898eab2dc2dca75498e2acb768c2c3f5522fcb768b3ce753)))))))))))))
(br 121
(br 99
(br 87
(br 128
(k 7 10 0xc523a2627fac8c5a3c4c7e85aa847d5898a18a285fb13142cd3fc8c23a56a46124f4ad17f1d4cc2c589322663a2655a6694331519133358acbc2b5325588aac44867a56a6448932aba38a129cc59a8b13142b4b73114eb34089ea05214d4a7d1c4c8b1334ada0a121c69e7f26a90a9e4727)
(br 98
(k 7 11 0x45422b2d2b65f091668a895212b11e6b62c54f0f21e5164a2c54e84c6440822e8f5d5249384796e8e51918564b2a49f42c88b34a849184337a4447aa62a119a3a3443d4e8585ba3a056623229e7aa124a0de4129e7a8ca3443897cf5021f4a746ab5f313)
(k 7 10 0x97c644c9521435fa64a95687cc8c53c825f9bd431315a102a15a856c541bd5af94c8b54244cc542848aab65ef93a850ad6330b22a9388d17e992a61e2641f2ad4cafc43d66958c8991163e4c618d332312f7c96623285be50f4c9bc22d310ae87acc87be67a8189a9c1fb3d508995262a27f2349ca99294705d50c547ec8e32b1)))
(br 102
(br 128
(br 147
(k 6 11 0x12ea1081448aa91f0910249a252eb510e3f93e11d26242a49fc931213e9429f11d449494867a8f91ac4588389e52250aac488a38ff3f149484ff2345890c8d3e224919e52ead0929f6a13f91eb3)
(k 7 11 0x7116256c24102898ea475116a84c2c24e2629f23089424e643850d3e471d089509564993d91c4cfe0226467f5087f4f9412d527137e81b6b2ab16644a8416a91286b22d50297162508b18489e9f494a84895aa4e173f))
(k 7 11 0x43d13206849f6899474f4fb0b34cd0243d261fd0543e8f2593848e7a48df6a17eac45465e26a9f9fc9acbe124d491cbe0642453e7e8d879230a8a1cff3743df651c9e9662655a6f16259a4cfd89aec25498a655a5084a9bd662133f51d56213314988e93f96ab48e83fcfe4f3d24e2ccab878ab13248ab45697e89a84899fcc5f70b))
(br 132
(br 62
(br 98
(k 5 9 0x2cc8997a131456266f53a4489122ad22a456b249d262b49520abd15a82d24404ee7dd7646b1)
(k 7 11 0x12945429e5f0114e44d762b62a44d2f809c4224ad2a2992c65e2c458cddf610e344bda8898d3c879acbe023e5012ba15b239fc56267f15a1a28acfc68a630f7d895ac52f808ac8ab98cfc2fb45576622b5f22bb318a8b12b69b2f89c2c829624c4d194859b4424d5731859134c5258a889a5eb5226bd24a247134be2aad27e9193f505498aac60327))
(br 67
(k 7 10 0x24c8ca7ebb59a6440489112d18ead492897c2d27808951669320632b115624d62c522a4a497c5497c044c65e7dd44fe2c44ba2a98cbe324cc1feb31501fcdb15ac90301938bf0fbb583facc96a528abeeb33f262accbe162458aad)
(br 72
(k 7 12 0xbb59c92afc224ad3f889548e32f0ad92ac42564a175a211337d0d2756ca42a454cbca6c9e4a2c41bcff134bd2756c5448e26474bd2b47117b35978ad25e7193c0417a959885f9633f17b2f808a712aab6887b0fe4b97498a0497855cfc97a7f31899bd5b0b1135494e5891306f89a9c49ac4da2c489a7d7a2c47b1bd5ac5)
(k 7 11 0x3147da330b414bf0c580a327dac44c9562e9022548f29cde2acbf49c4c8596262837ab6528984a52a89a0aa93164a316330f14e498935584bab4c58284b6630b4a88f12a56cfc47c548958c9c29cb52c42e92aa9928589ac478bd53616974c4549624c97b158c844902b52c440af60225aa92c40de8f54af58a2644c92f590591ad127c90198a055b2f))))
(br 137
(br 72
(br 133
(k 6 8 0x9ba3cbf1f23ca5b2f07f568ad3e4895a83790ebb152931f22f912ab6891507f5686f55cc49c9121566daccb5f73f)
(k 7 11 0x1251124fca77ccf4919f32913d5095a484f987a5a06f56aec5095a7f07cafd42939fc548a8bb24c589425585f569fe7f012421633f928449f3634b6520fb4487f5095b3f8aaa40fb58a267a1a323226524b45a95a8b8a8ad0a71fe4644cf427c863f9262f4ad45c56032727e51e4a22487c8e5227f4d80887a2c5696213efb54cfe2ac5))
(br 62
(br 159
(k 7 11 0x929fab10897e9773d0ad92844ac52515af99eb140935f9fdf2525621fb4916a56be5122c424d595f9627f4cc547e98a22c8f0c591a7c86315761129f0f2990a7abb23588f252512a13f89913222d63413443f512b549c043f9013693d4c4aa3c8ab2b43e4935fa856a26422542872cc5997e931424c8ea4487349aada2103394545d8998a88f5ecc5f70b)
(k 7 10 0x24643d67290bf98a6454e62948fda4a248598af91628598a1f2c58799c558ad379260ff290fe47c9c62925315270f5990125280c9cfd0fe47926c59190b25e56b15f2792527e89f62891a2a48e9e7f23c4492380858c8e528aa7e4e22ac524727978fd2c458966449f33d4a42e963150ad7cb161e8b))
(br 159
(k 7 10 0x51c2267afd2ec24d123e47ea4d4256c54978fe4987f24c504fead93849ac449a85fb011663e55a2c4ab2b6822ec9351e4a2047cab4bb0ad92d1df6c514225a8ea62bb22a7f568ad081449f2a15a865454a4912284adaccb4455423e51556cc5f60894aaac3fab44cacc7c96644a85a30b)
(k 6 7 0x45562fd0f24c4b396c2c2849f7d8b32b516c516a55a623ec49a648b8a87922c7da3c459fd6727116968794b51215a50a2e2a4551942c1bd5656b15f32f))))
(br 142
(k 7 11 0x2ad8d3f9ea532524e2c5294546754c3c22b352a61efb0ab156bf9f89e9a24f4cf0f7dc2c58e6a121569625f9fc5886f12c5f5fc2e7e2432315a42d633f15a908d658a2e4f011019f880a4c97aec224999fc2cc63ec7da2c7da17372032f1554c4449a22655b4353e033f3f889207250893464efb0a15a61628450d45359784fd2eb52b4b393c042c4939389797c64aa87)
(k 6 10 0x4d67a458f2908b13164b0f25a1e43f90e5884b1767b3f2621573d2c67f2d7dc2c21caca6b2d0fe42c524fa569fd633f7dc541e41633d7dcfe162c47121d2115a5ecfe2b01))))))
(br 103
(br 87
(br 140
(k 7 13 0x212a93e44b49d26a7ccf5321455666b0f4bc59c9d862a4c527612791421324e964819592f9a89d0e232a64a392751c815aa860613d0b72faba96a17ca1c4688d081d1d5727b276197542071a2a628d4c82cd3240cf4fd5a82856a53a4b270b35a94e43c87a06a161d6461cc53b2116a28450c9d4590899194c508193a8606b104f64e8ec0d0f4c8a2a3b0f9292128a276429ac3c90bf54e95)
(br 128
(k 7 9 0x14726a2851b2f0b24f51d50c9c9391a909219183ca84468fa999aa7c5a91d1e4a38691e64f3d5088723a91a1693cf48e91b214cacc475274c8910fa1f4ca234ee9924e4d63aa1438910e23e98b45484fd3c8fd3148312791891409f48ea856303)
(k 7 11 0xb33e493c861687854a9cb58294f24eb581a8429e8a29d2213d93a9e424849181853c860a2427ca9dfa0e69929c4c831c84f953cf61e95095a390e938b340cf928a489033e5fb4f3e8a920ab31fa2561ef953b143e52124254c9e0a26a62cbc3ec9e1228a5498b671529703ecd49ea048e25454a852f27818194775497490952b11278192790a6a4d6521bc7f4c89d13f91a6b1d23a7754a561f25)))
(br 97
(br 84
(k 6 10 0xfb137878b31428193c6443df651c25ca787a13359292708b1e52e53c3e332f2060a14b9164d0a70f29750a7632257031314ec3da3211164b88788b25c7f93dae4b05)
(br 90
(k 7 10 0x40d13250bf21d0319022e02116bd8cc9cd65f8476070146480a328143a6422c81928bd1164be1303808bd1fa11cbfaa9f640d1e818ca5c495195988ca1e0624e102bf8caf52e24282a07270871ac811764f0124e40c9bc3c9ea3b272e90343c6516a1)
(k 7 9 0x49e0243d210f31924e87a9da2bd09aa7c8c91987a057e20a80c9c40c2c9082aa5a815f845c3d2720687d64f3195ea844b90343da221687a12d10f24dc47c9ce222c8799c348f29750c657a2f4232bf87b454e090c64ff2724a243278cc0c2b3218cc3d669d)))
(br 132
(br 84
(k 6 7 0xbad13144794e4958ab10a7629a231493c14b1928b10979acbe327318a24f258291927e93b15629b)
(k 7 11 0x2fe0249ca726da2bd0b1162b392a322f58a10f53afda29d0d109b2dc953a405250fa5889ac951924a8cb453b2f4387d2f48c92f68a1e9d4b91924a8ca744eaccbd0bf232874eb466ebb0bf10e899aa4e21c9724eb3135978b193af6022cc4088f58af63246448c74bd24680a569aa4e7d08710135a463a5ea9c24a8124d7e4d5254648ea32fb43a75a2b5))
(br 77
(k 6 11 0x8ec166e9fa2c098a8434b460b1f143191a280cfd7a9710554892aa562344a9101464a95390568a5d7b2724a4d6328090b15305405a24dc689059baa49090b68a7662bb)
(br 142
(br 67
(k 7 10 0x9f12b0326ad110b68a069d2c4b309fa649d22e061014ca2c459430359850ce442c4bc7cfbac9a449a248193b1968ad490901464465326f8185aa2481a16276322cc8b80a666a0fa3f512b52329d2028186f85a65a2bb)
(k 6 9 0x5ec3c938a92d52f033ec5497612ea12a57b310952c55249e072516a588bb4f8b581893a657b011012852e5492112e24e4e6b5a8549dc9a9fa975d90f2b29c89987cd42763e80bf453c2d7ed1))
(k 6 8 0x2c450882bd27ab516a4b5522c4b581c9422d6a2d57b0120685a1e0979ec7d0b0d69292e45c3c1fb1f4bc056ad1))))))
(br 95
(br 135
(k 7 13 0x1128a9f33d12a7cabc13f3d4b91215e4f93b58caf4ccf5f2cd13d4564247d1517653cf5f23e5fb1318627b355e8ad19b3d7cbec4d50b909090a185b341a5429d5e856b344a8cd2455abb17653abdf33108925e0640c5da7e6b251764e8bb24a859319aa761229d0913b1d17653855cc53b350a78ec2c2263afd48818c539fe624ba7586d10f91a28193e97025ce3354f89768a069d6182554ef940d5f19)
(br 143
(br 87
(k 5 8 0x1225addc9294e9512a4c9225a91540d4755cfe132ad0cd4ca55763f4574fa568757ecc54ef9)
(k 7 11 0x3449f93f68c74264b54389a8815aa1d130314e5e9a21fa9f2f47e9f6d117a688fd4fcfc2648943a7a1229925c0e3a970f94c92a42cfd6887d29cd14e899080a6440a6a8943825a64814bc0c4b8aba64911fa9d9890142e7ed18e829d2b314544f90b3f53a9fb449e891255fa10b9fa1d5af989aec40c21e064053ebb9f8204ce2829aa050f0344880af52e04b6168756aec0fe8756c0df2cd))
(br 155
(k 6 8 0x4ce128c8bd85a5c8c84e92f1985858c9442d2f198499b0321226b0981881c2468cc44b921346629b8c84ea7e27c9d98b4626bb)
(k 7 13 0x4544750968cfc2a27f9283fc744d6124d63a8980c0c25419a48be526ad049a45a29d27cee1099aa7c92c0c4e880c7485c4e7e2169d98b449a96a1c55127e7dc2d1956be50e13b1d13b094848986d27662d10ad84be54ebb1254642d68f0b12a10e9956aec89a32a77cabc26e4a4960627e8189517653a05372584a2a474d140c6897a9b2121a2690ee7dc263b3580861a12bd3ee16474c32bc95c263297))))
(br 135
(br 87
(br 140
(k 7 10 0xb322a27566790970999e91aa759a545988d2b57630c7b4e96223459a74ac8baad8a895037acd2a8d12a9d2b54f2114758927599212552f0312a25456c54fe15a4aa657613da3b0d8a28e8d04097b2ccdf4f9e84851b47a2a554ef9)
(br 146
(k 7 11 0x1fc4ab144b8c53baa4a38cd4f63e334955d89eacd4e1e4952cd8b3517622cb31dc1ecb35da34589314eaa68e12a56943a2aed2e4c499166c903bcc53a56aa54e0b353cf42b53a275671f1931593c845d8a915a4aaed2e47e4f03)
(br 143
(k 7 10 0x25c53accf914e3e846a9d2a1667cb3429d66334fd7ca569f311f240cf923527a7844d0546be54ec50912854e48c53be502264a11f2c54f83f94ea1315660379e6824c8379a49953acc55ccea0957166204c76353be52b3d093ca60625c8ac9c4aa9e422628aa344b89153cf5f2ad)
(k 7 10 0x5698b151425693a5d98a53acc49e520ee538549327f29e4ead8a8bb1fc1924c9de874702cd2a9932686a70c33f94f279ec843b8774f43bab5764c451e62ad0b3208811bd2a284957ecf54e10264cf42b5174711a5686498c8b9ea9d8af9))))
(br 75
(k 7 10 0x1536324b3f054d8d4e5db449e856c96428184f49ea768c9c2b52a2eda212aa912b350ad97a0ad192a33090b32f4f99e9a24845093540d1268a7468a9e4a27c5487f5e859d653a79042ce268cc53b218cb0c508b34489f2d44a942bd13ab18de2256ab39e84cc84f9568a11fa4f49ea3e899aacc2ae7e59a6af97d89aa7c2251a938a12c6899aace4acd)
(br 83
(k 7 11 0x9491264a2c64aec409929d3e41cd2a44df23e464a6b3168c244a864c9456cc415a64cf66222ca98ac4e422128f8bb22e272315a11b135dcc5a227a8b425f291121339353e6120a13267a56a4a454549024fcc4acace332122627b2127b1398b453ac3)
(k 7 11 0x12749519314a924a8ca6ebb0b17e88aa53219398a549771318a2c44c5a2bb112c59b8b11254f4d189aecee242a918a68af4b193a449b9274dcfe3ec9acdd276288c9f7351a24cd021fc1e51259c966b2713340835accc59acdd3ac30fd13b279e84dd665dcd458c9e4a26f3d27afd2341353cd052559c9e3ecd))))
(br 87
(br 143
(br 124
(k 6 10 0x9ebf4992d4a38a12545092b3d4641bd0eadab9fc1bc4ca5d5abb0ad12a7dab9fac52422b521828a92844aa3437d8dfa26c9ca2a4da34fd0a92462aad0ad0de9512afdabcf626a7)
(br 89
(k 7 10 0x2d9ec4792ac5123819fc3152a4e96a1f4b5ab99c2d4494b65aa744099292b16bf270ad1957641a1c2056a15a388fa98c85322352520a15b4515a8ccc642995da5c7e86f11a46502fd4a8651933d89881095a28fd989bc7ea2aa291998a5e4249e0aa7)
(k 7 10 0x5149108d98a7f21859197ea5c3e9350999ac550e156929333126a4cc564e3f44ca420e29d9ac052e9f24a22b272324155a974c82360b152572305692750cae0a9753aa45890e2a4959189d2429905aa754226e028ca04a92552f03)))
(br 128
(k 7 11 0x15c1f67a7e99a56d1c2d64615ac98a9fc5889e9fa56c8d02234ad64a9c48e423143c9fe6a9f15610940c2d2e1624f59a7f2d4fd16b2191c0c2ca8e918691e425e8e51e4699908909fa799a881a325727ca0a568ca5c2d9dd020b69d628ad19a3ca7492a84fe284c910e812973511a43d24264c93e8a126443b251a204994ec854eb3)
(k 7 11 0x42c48d425698b1528e858988c329d4229c8b62aa62b2b12353a16152a18ac8416aa18a8950fea12b53a3249510291a854e1fc4f50264a46fd1868496d8ab30c951d6216709628a94862b250fe538a77e9471fb159584ba2a1ec97a393d91a9e42246b110991b160719)))
(k 7 12 0x12d2d43260a9d1521a2b51a2ab4ec751312a0ad7c9a23e57a4f1924ecacb3828d14149517a4aa6e3a970ab1a2c94e85e9a2ab2d4a9398a98a96610b27a2b2117a68c145e90264a54b34bc9c3e50e4a84ba764217a7c9574ccfd68d4444932548a9255932d2760a4148705aacd0e4acd416ab343a0ad18e95348c37993154843786f2793e27e46d13e4688d13265a2247ed8c9d3eace26bb))))))
(br 125
(br 99
(br 102
(br 133
(br 159
(k 7 12 0x509327f11a48d32a70ad4b84b5310ab194c98c15b194c9cd4e2355f1434d599bc0e691a644c9d55a0998c9cd4e255667b16a5887f5684caecc61771913d4b555568588eaad226c71f3990116244ab42592abb59a1c0eabf988952867a0a75099e3227a918082465a5d0958c8b144e5a6f123110de3fc8d5aab)
(k 7 10 0x899fd2705695ce626a632dd124ec8095aab27284a4e87598812244f4be971394f6267f9195915a8142440a24a8a5a84d4c44cd6624642ed3248a24558aba1e5aad7cc7c58d122ccf28489513b3196e898e88c9323ccf4b11ea98a1258e32899a8226c73d05696f6344c65f30f))
(k 7 11 0x4fe22b104ccc4b38f91943d1f7c84f67e91888b3445624c52780aac2a697568872b56657c43ab5f223a8910f44a2247df2ad5d88980837a24b344562b708328e764c84264f5f15a8c86f15b114667b3f47d4e1fc9ea247ea3aa1083a3c643791340d5d119a3cfcfead58889a24ad464568b1266333f15ab75d88f5243f5571f0ad8c87f17b193789155cfe0323))
(br 122
(k 7 13 0x5baec2d28cd1cb713e2acb787d6d121570f59ac4162ab598b122654d3b99a7e7f1111144d3e40d135b84fcd48ca274713e48962b7938ad0ad4ce229f9fca4a1a6651a2644c5e952524b358a3c5895abf9391d0812446919d2a549622c5135d0bd5398a2acb4cf51224eb358cd61e29c9483a9ed2a89aa41be265f8792249143ab418d4e4390f17e9114ead3d8ad59ac67f0b)
(br 132
(br 67
(k 7 10 0x26a8cac48ab1499a273f0c588c7c0fe62d666620262cd64e474f918b118faac20511568565113fab62a15a5512a569fc9ac65622ccb12f4998f93f9153e63ead62cec2675f2528a9fd5a2bf3393862a5c9522a988892455f7cab63eb71a2af8d157c5895abf938a9d145bcc4f98f89909548aac2ed324aacc80a324057eb112a446261fc5d8ea554fe71ac858913135fab67f0b)
(br 62
(k 7 10 0x3149a98ab144c28e2a4956262cec49d3f948de18b1f49eb20b12258b0f09127d625fc9e6aab0ab80a4e2ac9f628c54a826ebb2253ec5519490fe524ab27e4f0112537a728095a4953ec558c8c9f8de29cab4891e1e5324a8a2c7c40c3c9193587aac4a531879bd4640480a24878fe22b3f37ab5624cd312524c6273f2271f2929ac9d7f0b)
(br 72
(br 133
(k 6 11 0x29ab13691f8e97b012542c4b73697ac511f49d3f80afc5188ea5556d11463d93f0ff2321e9fc45560f70f2267f5b839c3c5897e534ab89cfcdead)
(k 7 10 0x12a6295ab114e5d9622f58a44c62a0256ac67e6f115406264061e2263e474afcd43fc8e4eab11268849562893449fc066a4ec809a323939154ed2315d919b435af58a9f252629238f844a7d272028ad3d0f1562ad5b1f8989513747ebaa6a248fa2aa6ab562b7))
(k 7 9 0x2531349d0f23a15ac588c7c56927a6a227c8898ed7c8a919232ad5892d2f4ad62cec4b91e404ad4c88f204991564c98a56a25462028f0da8e86f56a256216698c7c1fc6f56cfc1bd5a5e943464d18ec3d2b0b))))
(br 137
(br 67
(br 159
(k 7 11 0x8a9fcbb13b4f956c51193f5625d95328eab17a4891f56ced8b111425d8893e42ac655a45489262f94887ece4a4c55191428a922245155697a7ecc68e2acb10bf5095af915618a910e28ca555a6d2025d8a2cb5194555ab3ac8a12b47caf49e88996a46230b)
(k 6 10 0x15a62acc94c54f95bd3c3e58a9f1475b8bf85c9c15a79858569422a72d40c2ca591d0ad33ca6c696ade628a8a109144ab45095a15aa12a9253cb14abc2df31f))
(br 72
(k 7 12 0x3142f58b3f0f92473fa192393aac689122528aa03239383197a9dc4458caa45c8d8a9f11e8f93d2b48f9f8919f31f0ba888ff3f5588aa632d028a9e5a2c4ada68449a29e95b234c456cb5573f37c2c4f91e27c4742eca429c54f9a59fcce1638fa4f230ad44be4f2217314542b62b4f0898a96391c7e5a07c9bd5b4f12744a7c7cc3d16b7)
(k 7 11 0x23efd49cc54ec4edfa62d1ca3ca41668962be43ca7e11259a2b2719c599e6527caac8f87f9f8fd22a3f6033f37880cfc29cb19fbf42f517274fc8c157313e63e1bc55c7cce40493ca4f229c449424cc04ad22a988ba91aac80a2a12aab989be7f0b)))
(br 142
(k 7 12 0x2c46f08090f47d12b1319231630393833cf4a1146d154a7c2c47f2266a225524b64eab08318d234c6c68aa025d845a7a8940494ab562b71238f844cf4d18785594ca35f8baa54baa8cbf33868a6291c7cbf96c2c5891215a599fc44ade2a4b61609ea33472ac0c59c0468c542ccab0b938b716f6321642d029a92d107634cc50acd6f311423f4a9add121fd354cc563e87)
(k 6 8 0x40c81879559035bc3c27caba396f1507f5596e2c4794fc8c47d0f2fe6a9f94d4fc9ec8c4fe7b013c8ab21cb72fca348e5b0b))))))
(br 103
(br 97
(br 75
(k 7 11 0x10f40cf934448a1ebd0fd4f8891c61ea90c55093f3e49fc0d6a87046d3e3cc3c4f92227a7187cfd5218b114644258a1d6331b0f5464f30f5e8aca131b43da222471344bd1015a943351125eb14878a11d51d1c4baa981cbc8d93f4bc33d1e1e26b3f4bc102719aa860643c3ead44661e4653ea17c9a2204d125e87a841430f9fc2c68bf57abf)
(k 7 12 0xa3afc338679eacc50af49784fd1d7ed1067142bd3e50eb50a3a3a7f3b94e338f2a904492f31a9d7e11933cd566232465ea7913e53afd7a4bc4fafda23e56a3142ccfed12321353ca7cb355d679e99c84833cd67aa754c3ca3a5e5f90e1dc9a894a467e2033597a1d6a044a7c4f9ae8f3d08da3b479e91d979dd5303))
(br 122
(br 93
(k 6 11 0x21e88a32794faf4819039aa4621d669921e232bd345034384ce6a9fc451910e25ece5bc2d0f4a899c3d03216d15fa7491843cfc27633475990b4743f4ef2313348e8f195e88cd1cb704b8ea1e06b1)
(k 7 10 0x43c645e9671102c62347598538bf2c68f19166464715ec451733232445662c48caf4465623cace6a132bf68c3c17e97c7523ab88eac50e464b32ac4a63a21e32b1a388ecbd0f5bc0c21e97ade0627c1e6228ccfc8c8b78ec0c8cc3d7a97))
(br 132
(br 67
(k 6 10 0x17a819a29d09ac057a7c8b740519819032324bc8ca6a5bc766681a5da2b51661f5622ccf95a9034e89f8b797c05195e84de3a40e5eb52168c93597a75a2bb)
(k 7 11 0x16e9d21ea913a5a97a6289d1f45bc944d4b75ec042766a4b44bc75522a56ed11525eb152213aab2a4819035a952404c55ea5ca739cbc2ecee3f839aa51242ca72de022a49d29e3214e9162ac42d5f24057a0e61fcb749ad44d4e649a75a213b5726a8ca5c8fade06bf))
(br 67
(k 7 10 0xb12d4bb0b111b5aaae995dacc4b976142b79485dcd53225c4d532bb8caf45f96a232bd1264666ab509e45add2e2d4952749a8fe8c859cd616995db44264972d6b288850c64156ae466ee990b15d96a899a844a7434468ca519226a6975b84b44444cd450848a253ab7979013445d966689fc68bf45d96a2c53b1912e12e894e89527a8caf4d150ade8f03)
(k 7 9 0x80ac4bf06b9e925589332ed0f0eea78e71b4aaa446e7a1dd624a8972dd7ebd10f5a9765b8a92de5e1524faec8789ea52638dadd2a156730fe7ea4cb75fb444e8e22766a7e8952c5522fcce236a94bc9526abf4b8b14bcbf17e5f09cb453d2c4bf8fd8d6f03)))))
(br 95
(br 124
(k 7 13 0x8f824e1f294551f48add0b25e8fa3285a8c09fa2a711555b194382b67e8785aec8f91f29c968a8a1d5abb978ad43c4b89340d231f5b856aec4ed462252948c3e170909785a2a4d48c8ff472de52c3232899192272f878899138c91943cbd76226bb0790a3b1a26330f8590309155cd424c5da1d322769344c64126875d9470b21e81ade3ecd)
(br 104
(br 133
(k 6 9 0x499335591561c9c559870f24e21d3ab502f9de1e0b218cce7d0369127749a444d4c98a912c393a8c244f5a390ebb)
(br 151
(k 6 9 0x93a7443aec4e9766d0c33b8476067f226bb438c92d42127f43a764e5ba248c9462128ec0d0e4644756a5ec252624d015b84ec058697)
(k 7 11 0x28e09d9aa5d870f2dc225562251549889618932dd6a27c84a8e931425eb0c24d7ab74b80ff472f92e9312e51a7c1fc89af89f9fe8eab0fe1fd124bb0d3b2709f3390322abb4396e157a9a4c9f12648a06b74b88994747059cff474eaacc3112b7878c31564f96e910c381d344f96e4990161a5c61a1264848adcc9b3c564f1d)))
(br 129
(k 6 11 0x10e66c04bb12755935056aece24fcfe871924f8649fd0f279784d65e4d64f0161824e7f4eb0c9793356e4e8fa441172f4eb356e8911d4e95a4d6025d884a4f2f4f88490980cbd1f5b897c058697)
(br 94
(br 75
(k 7 11 0x979cc84884c065e93202c309faa7014393e204f52b466a85261030126aa161c6423aa14988cca43ccd480c9d86fd0a62849149adc30c61a7442522938789330c4a9429140430c9348a0349938809222455a931ea2330f50b0e7f0b)
(k 7 11 0x10b4d50f119aba3628e3e4a4a3c2c85893216a330e0335939014a45199a21586a70e27a94742d292fa761f31084a330f10f014998625ea76691346453a530f135809b53a19ca785cfc43887a858614280a1c7d142c35a88596f0f149a3a7685c9d2224ec307d93c2d4715))
(k 6 9 0x4cd1b49c49c3c12993a8526971eabb13a7a94725c4553b2748a8c44a2a2520c6a72da24224cf158789d24e8951894a4c4a49987a752ec3)))))
(br 91
(br 135
(br 102
(k 6 10 0xa72740f29329d2a0718c9e53a5893b13a9dc2d12b309d5989d44c0c0bb3ccf52a1223ccf55a29c53acc4655b4d18d12f9)
(k 7 12 0x15225c9d2ed2a5890b13ab159cd42756297c0c5d92f4a52e1334ac75128a894a24bb253158984f8d18a9e410689276629522ab19a89d112b13d414d94a267a5356225e5f27044a763a2747b2f65313818d12b415b4d4485555b4d94a2a09345aee7b137ca443189e88d1e53a8909d3ca5d3e07f29e7aa925231a969d5990b25da244c4a5533d7c89731444e521293d91e4a4ff13a6a7606c3))
(br 147
(br 129
(k 7 13 0x15ab118625a7ec7cb14f40b29d899634d48a241133fb0d3ab313e2463e9713a8f89d4a8896688f16a892cd631d19a28e912527f4cd3a2b4c510f014bcbc488c5123019784f58a914a84f9354f54d27a56ca4fe47a456215ab10fe47c059b23)
(k 7 11 0x25e18a4aa46468b21691926972164a464c2dea314a91094f88597b949fe269d6199ab312622a9145885cc4b322661c54fe21245a1d6a4f5232032f11f84a2a2132f80d9d2ed12666885091258c756627c2467f94c244b87f59c2dea12f2f1629f12f4b89d0f31512f094f90945517331624c50b4065e1fc80cbc53a5428ac53f234889d25ea9129454fe4bb441e4892a4fe4a52e9f6188eacd9b35))
(br 143
(k 7 11 0x1f2b5056c4df2599fc22496a4d09688ad7c88908956c25669704a91256d4e6268831ab456c4df2bb23a2ed097cc0c8482b4569fdf3138d83c92a9f4b84aaf4d112a56923688952f452d12ad7cc244f87f27da227df3135d86715a12a43a25a32d2742f8ad25a56a25f30902aeaaad4f5131381a444b91d404ad46c8095a44a5d6615a7f112970ad24d0e10ead3197abb7c92313ab308956be606cd)
(br 129
(k 7 13 0x2025dc246684eaed0e61c744588b23c9d27d7615a9133494a029d3fc4c0bd274d3012ec89438c54042b4d15da0287849ea10268c04c561a5c849ea6687f315872315a2b50e62856a7a4a53d43aee2644d9af9)
(k 7 11 0xd10ad848ad66be43e4345127cc2424df31348856be59a8b0a96186d5e9016889498b09335f31b17a7c9a24884955af92f480b445e9a24fa461212a80af59a3352320c849ea668bd43a4cc38da5c6884b8bebd12a568bd4b8bed10ba5e92556be61202ea253ed10ad948d12b53d5ebe62625c8492ed123646d5a25296a4aad84be50e4c44aa5c226a74492a18c8ca274d2328756be59abb)))))
(br 135
(br 79
(br 97
(k 7 11 0x224ae5b24e5684d64e79599fc4a5668a9032f44a68ed1113359e9298999ca71f21474e99d1227af96293727b278a9154fcf953aa45497a2242fa745e95c9a9fc931525ea032f3ca5c49cd14d51240489112c54b9290912249d1e68e53e4e3466f358a8ad2331513744b15f2a3)
(k 7 11 0xbb8985dcd5634718a58cec25ca75e96217a9762cbc2ccb19a9a224e5e98b2f4b8b35d894a03351019ac9c7cb154613a255762742768f0358c743152f2f7a8d10b39499303206a31a23165297aec62be6267d1ea4bd3b49892a7a8aaa6261474eaf44492ebb688a725e9725e588bd938b19da4c274892ee62157278a8bb212c54ba8e6a23b470b144c9c8ea5e9781854c4df291))
(br 83
(br 124
(k 6 8 0x4ac2d2f1222a5193165e55c4c8c956227191262329389cf65e2c6892c66742616cd12918d464659ac3)
(k 7 12 0x11322657cbd66aac2c454a32bd7a91966909049b36ab1915a5e8899e88945aa6272f056a329e9cd2a4648cac5ea0a3d8ce719232b366c2c27b2f4a5522f59ac30932ae4e12e59a02989128cc2e1242c42d46bd14749e16b37a93d3d418e171915685acd9a0c73d25231a8c4641c6333d66af41a67a44acd8735))
(br 97
(k 7 12 0x28632bd13f62aa4b31a210b9ea324658aa15e8c52067f1f29fa4c94a4f0b18a1c6172f548859bc4993549d193d53a4d46f628ff47599e40f2c55e85497ac57c9a20f2c581a8c27a7e8084653a44a7f0b599f2cd)
(k 7 11 0x5192a889f2ab4bd0b17a599a281c742f4f90ab5997a958587c97a68aac315f226b01315195ea4e5f0915617ac59793f02ac999ec9e6ab32324be6abd85bd49789da4cab8584ce76932ac4ed2655c2e6a2ac50a027a8792863293079264952853a1264e93250c667f0b5e88ca4cbb1660f33d56a622b456966790935a966898cc2df2cd))))
(br 102
(k 6 9 0x10185a24ad0da4ac6457cb1c6647490672ee333527a177351775321691cfe32bd10b44858d3258d0ebb8c88742c9e8932c73d44c645d946488fe9e98d5af9)
(k 7 11 0x21691a7ea92f4b33e41549d438b128d3d146894641765559a1e6b1d0ca4495a1764e9f485cfc2ee7a65156918bb858bb43a25662ec51976652b57a15aa32ec42d773f152628c51f49156c6df3131128c8859cc875682ee16894656625f1912ead5e842ce624d0b48885aeca343ab5f309)))))))
(br 129
(br 103
(br 122
(br 91
(k 6 9 0x25c3152234437a3ab39652aaf0592d922908892ce1e43cb3299213f410e592d92f5fa450f459292c4bf0bf48c9c48cbe129d)
(br 147
(br 87
(k 6 8 0x2727d10f3c8949f5634111958c94588204fa9128d3b090f2204fa5983a902794ab4410ed18e9552ce6a0b31ac7d9ec2d022cc1d4919ed9e4699)
(br 81
(k 7 11 0x1094bd0510917e8b80ca44a53a45a123151222d093c8c52cc6b21e848d67d5889d4241f4595fd5485acd333508d047234d699598793444593a99203095e89ec051d10935a4484a927d58c8c43e169182cce51911e3ea564d54180c257a08f1f48f09589054d44c8fa0fa47939524d69184c2d7e81)
(k 6 10 0x20462cd44798ab3c8cab08f4c827c8b2057e7d0fa1653216d168f5885f8da12d2a7d3455610f3ccf42d9fa475473fa1eb10d111e8e204459a64721123458fa84c15669d)))
(br 163
(k 7 11 0x4851d464369a24a8c31868962aac4798a53c0fa673cb0d56344879e445c146198a53c484f2c38c99d662867d1cc8753c94bf443a9f1958a742428c9e53e23a874c846496950bf214148ca1d3a58c338fd91d3c50cfd8e89922e328758aec6282f2797ecf61e26458974346869d166266868d022d224a966cefd12261b1642244b110f1fe86998e84eb0c9693a8ea6632af)
(br 75
(k 7 10 0x7d3143e89aa1c9187d9ad5d3abb1326287d4aabc8c9250c38588962cae0a26428d326f8e95550cc59a8618fd57d9c448f2c591c3c42c3ecd5324d45d275562429d0e2992455e1014ca13355e889122af2f58b2f)
(k 7 11 0x1572f25697c3eb22acb32ee469d10f97890cbc8e88d97c3eb210f4e90948b144892afd91abc0aa3c9f50958932475294bc848814c92968d642acb1ae9022c4b34ccd4598bba7c8d3a25418a8d22586a310b1633548c813e88148da228c3eaacb361a74cf5709d8c84cabc61a325fa761627c9aa6437a6ab109930e6a9d122af8e84d546bd102859014ad1d9aac48e8914191d5448db3abe5e87)))))
(br 97
(br 128
(br 90
(k 6 9 0x13548c4393d85884a1caa942979acbc9491d9a91d8c894a45fb4711e509354b85f966362642b964509324497f35458b32843e9fa81578994761327)
(k 7 10 0x7d3141b47d3c98aab08e9747d9a93d4bc6f0ab355ea8444884c9cd63e8a2c2c8b5098a253474bc25e5f4f474b08b2284999ac9c97c257aa31353c8770f27d07790bf5220a332c748d21643e6a204d1939f5324bc9aa324663b4711a0ab359e9358ec9d42af))
(br 140
(k 7 15 0x44c753a10b3a8e28ea852ebf16a4e82d49d95d651d50a1c469524753a2b2aba852f0f24690846abc2f6473d12b57c868a01e57aa311aaf5084d1748d5489094687a84714e99c1e57a27aa12e91a1c53a9f0c5548bd4f52d50a46751234e8a9275fa59ac84c9428714244a8e3b4713da393d27b399185913b5913a50afe2205950a8d3d11250afe3b27)
(k 7 11 0x23b4721c479429714643c2c9e89196a128e8a182c9c1e445c1446912a3338474dea14baa43e859a24d14e92f2cf234689e93a91264518bf4e91d5aa248ea866a1023da8451a24979dc29e8e9754297548771424482ea247754a5d8a15284cbc87a128108edce5e224a15fcd4489422929d4483da848954c464f25)))
(br 132
(br 128
(k 7 10 0xb116a589230b18fc2eba2c52f0a358c9e6a7d07d58885d3d672ce9aac4b797d345192e25ca34489392f5bb45224bd2717e6d0da6f48c93a5f354c847967351466d58c7491a5e24e11f2748c8cb78e87d03ec9d468124e43a649396e3e92b62a466abd)
(br 140
(k 5 7 0x9c95e2f4992750f0b24e5f962578992749749c276b25bc7d0f1d)
(k 7 12 0x972a421eb28287521e3b2709ca8c9d4389141448c764e1572725d5217a9725a8eaaa915b8a341482c9c5e9522f5229711248add8b1f0369f5321f4d14e89d2aeb104e96b555f88797a266a25c8e9cc97b4552444478b13ecbc2256a204894e9530516a2449f4e9a22d431a2240a74fabf9382c522a920a23e915fa744b88fc752241552d15b89d12755a8ca90fa5495eb107d58a458b25)))
(br 87
(br 147
(br 104
(k 6 9 0xb74149cc7421e3b191024b9222467d0a391c7533010878e85acf49e9e4a982cac24672147590d691969592467a4b41f4b59ad233d948a10753ca55292a60a244871324890f590974aade3b1f)
(k 7 10 0x41482aac2452a54a5d4123a9ea64b51234754248c8126a40d3cfa4d490a6a40cf4298cb1d4c850cd4b70b13e9432310e4f532b31353ea7a4f4657ea056b0104ba563a4764648c4ac753227aa1132b32056b19282488a93289e9a4a98282a542b78e91923a4eaa62325))
(br 142
(k 7 11 0xa926425c8743ca34c96aa103bd9cfe28a4e87b50a5d5223ea9152a15bc9416f295088b28e5bca5620de8725c3fa16774cc0409721e6ab550821ccb354c95251c95a65254ac644ca022ce978a116a489be3f59439192a48090f8c9193f44aaa63f591528c87d8fc8d2e25487a647f3f44a81d4d6918faa4518a58b2a1438654ad2b19a3880a3e910832e91947d0ea11528c87e922878fa556ed1)
(k 7 12 0x43d2351ca3aa42dd2f51cd127a4d65668c3e524bca3a5e8d90c041032f18a54c46ce0a154c3c244d254cbd6f250accad0e87850c04469424ac3d6e2d4d11325a9a27b25a2ccc546cae8f19106378fdb38a126462a56284c59ea328124aa0a5492aa52e1527ecf50131519a38a12a4a0a556e464a9122b70398dea92dd2b2d1f42729191bf5a31f)))
(br 142
(br 67
(br 140
(k 6 9 0x5891668a549a8dea3a644c8d12fcbd50a5c2c4a1264d1a3a8c4c8d105ba3af54228516b50b506d5aadd120b28b2d542264591765ad1da29d)
(k 7 10 0xbb8b3271665a975472166f1322dd1217a5ba5ca31352dd7ab55087ea5cbf1765a9745a8b5858b57e9bc284894badda31f09f9fe220b2b10fe2ecb531a242fcfe999a84ab4416652a10d11b56a0dab54ea256f2514268851ac4689625a96e9116aa1948a11a236a6a5bad51206f38a2c5d89aaec5e8dab5259434d50b379553301))
(k 7 11 0xa9a78a9b1a5c5196a0ea4b4d5115f963272dc1552e2fcce2fd6e2dc1ac89549542f4fa672767a28c2a556670ab939fa54a5c12e674a83aa5c735fadda31f09d19c979a87725d522fc8fac454c464e152d12c44e9424a5a2bf2369381bca43393d47c86a9b193a955bc948d9162f4ce2fc909a2b5142bd4b85089aa2d46bd2c468a3645ad64e0ab68c84bf2c56f01))
(k 7 11 0x146bf2de172d485294443e9325a85bcf42de72fd0815f9565bcb5a22d425d7a5ad7e5588dcf439cb56ed194c7c40a6a2fc893456e17e9d88c945b89ea6a7d5894f22c995e85ea8cab6889eaf4558bd4bd8c7e8bd344b19ec6c5f9fa50a2d6b01))))))
(br 99
(br 145
(br 87
(k 7 10 0x19a7b4cab484c644bef2479422b4b515b0913d8eb463e7503ea642664ead3c90b51853612812d455a859b0103ec7e4a1dc8f26a939f6028c8266028f24e929f4f6b12024bc94c7e4a03ccad01aeac41eeba914b448ab612c5)
(br 102
(k 6 9 0x43c2249b4c8b7b3966bb0a7a848f588992cd771911227e9e23c4a8fa2b519589254249944a7ec61d42d51d5ba249e96e1f4994faed371f0bd5089b284aa50525338a7cf5253c89f23c8fa6e1301)
(k 7 12 0x909467e85e96a4c9127d0aaa19e8992b4f21621f4f33d48c042ee4a53d2f8082a52a23c9299d63638f82249997c042a49982899112d14a8d151c7d371d21607f3eac41627d82b141f57662cbe4a8c8bd14f58c742f51e628c54d91d494519634d3ecbe0216e9518a448ab2dd5ab121627d8aa32162ac55a54aeac50513ea3629f45e92f2555a2f47917662c14629762263a95a98752245751a6e3f09)))
(br 124
(k 6 10 0x13e5b89ec2cb75685da648596e898cb342b4c5978858c54f974345259789cab6168104b922bb5698a4b4cd44ade3f0913e559254256e2dc5ba872f5d87d2bd09212b7084ade3e97aad8b13)
(br 89
(k 6 10 0x87bd4cd0aa31467062c14fa798986f345ea0feb166d1c0a1589a31f8e90f7a8892c59a0958ec7e12b72328f90f404b566811eb1a8c3c87b45ea10ea110ed12655e12f0115f3705ba1d2e55c7e130b)
(br 75
(k 7 11 0x10b2170118a8590b80a5a910949332f92a3285882add0b8f82fe164f92f5b83e8fd50da50e5580c74a3a5e4bd5a5d9054bd8a2a4879e52d85bd44958a3156e2dc5bc064e2fd0117f378590505ad64f64650140c2e3e15a62c94928812de3b0124a2acbd2b4b780d365f09)
(br 68
(k 7 12 0x8fb34f51625f93566c244659a7ad1c205358f84c96acd3d68f1d1ea11f0f0c25ac7d9a47cb19eab13363ab70bf26e3a1bd0f7a99a0a340c7d371bc518814dafe130b10f9a913a39132132719b0f5b81556254957470b13361eb78e880b34f5080aae8e19a80a4a792672d5bc4ca8a021567f2a68e3d5254056f1d24a4966a2ed6e4d456ade03099791d3343792f1bcb768bd42de6e97c26174d)
(k 6 9 0xb751cad11f1911ef51ea8e8f54fa1ebb1565ba3b0131415258d7d1e13647c24cd3d4425ea33632af9b847bd61f0b))))))
(br 91
(br 143
(br 132
(br 124
(k 6 9 0x55652ad09b4a8952f5a225c334fe952455abb25a66897a824b09125d0e9287312e87336ab5356a242255ac5)
(k 7 12 0x12c274cd4495a6149c6892d449135699b530978c8cd569a2096bf33512344ad2254b0da4b91295112b1112cda9c746895a5151d11d274f61a29136d652a15a6d225622d43692d4a51d44a457e66c2c2f4ab668d110e66ab65223a893444b87b4eab60a21c4ab3616b323a96a9231519344ada285697c449625d96a2c6029b15aaf040c05364946d4a95a26d12cda98b115acd12a254ada28ad48abcc323))
(br 102
(k 7 11 0xad1670113e0b389a7d5a4a51d4aa24122ad5d8569b4b3588874151222491c64f930ccc4a64625491a52ad59891d7c58e93050f230891274ce44cfe598418df0f15b48cce2b76337a448e95a899fd2b2944c942b49b2be467c836a6d12b5)
(br 142
(br 104
(k 6 8 0x4fca92bc5fa5c2b52e4fd22579fc4392a12aaf26e4621c489362046957a552ebb09ecfd2e12a9727eb54d82fd3d4b99c4aaab2d04bafe5225d0e55cfd2289)
(k 7 11 0x10112e5493f48ab456abc588874493d54854a2448952ad5d850a5c8c9129d15a4493a9130ccc64836ab4c92551210e891124ab257627b3f5488727e91a44614e854a5c2b5924f5532357c94919234493a2fc9b04ec657a13aad3686d44a1e7e2b55eb5))
(k 6 9 0x494b53449296a2eda29716a4f4ad929a32324a4a50517f3f5a89ea2448c2d0568c9c15ab515a7ea7a9115ac521e4a42bd1a2455b251a33dafaedf313))))
(br 147
(br 128
(k 7 12 0x19a58c750b1565f9fa12948afeb610eab252476b685afd6a1028f0bf949659a89068cf5490f25883197b3d66d6c588632f53b6747935628c317ab550c8c47879629212853e3144f51d9791d5f9d43f542874088f6893309b50ad4d14257a972421fd0e1630909e9e652c34e89497a9f0799497a9d2ad9ab3)
(br 98
(k 6 8 0x9d2451324211f4710f4de9b3389b0c99a3212e7f1230b7ac241ec486b691af956244426669797864b0caf0da99c260b25)
(k 7 11 0xb50b356942c34245ac64479232c9661fe12f514229254ca50544887a244a61e55ab5660f6a107b82884c169a8920ab39291d23ab327a66c8e333313a4488925eaa2a51e598a968c2c7aa4a27e57a1e7b08b8797e89a188ea8e91c641230991bd422d9a5aa251e2d54213af50f54953e0f29f56b3566b1)))
(br 135
(br 137
(k 7 11 0xc54742ee7a2c4569429d999254ce0a2449d23280a3c4ea8450ab6527b0fe5da661874d808cd8284596ab108f5dcf49f8ab4ecce3a0aaab52266877334c34e964a994a244ce0a0349fcf29d13acd94acc0de8f9e8af94856b0d8af9)
(k 7 11 0x56912b11129d097948f91a27b8c92f4a4589ee4a2ecb10a158c663aaf1764e9621e49d4496a0892cce64eccc44ad602095949ed232cc3990113a4aca473b1a264acd1423451e9ba661e4af6285f88966ca4478a14b8b34e99b0b3163219b2917e66ccca69132f0a19ec8e02c3176578979cc82a0262962af458a94044152357aee4a15f0109557aeda21530b1669d24282b1586f5))
(br 151
(br 122
(k 6 9 0x62d1c588978098a7f09794c2c3f9121fc22d9a915898a2a44785eca48f48c24d185d349e83f9228f80861a3e1624282b0c2252e4e97a48c258b23)
(br 128
(k 6 10 0x13d1365697aa689d92c242751e50c744f51ecd0911234d89823d43a6a76122ae9d10e91ad468a463a1028f1164f8bf4e9659a8905d2349d618224c943a04d10d2bd8e84f9029d1a2ad2f61297)
(k 7 10 0x48b14bb30c44b342b8fe998895887c9125911248a3d7607f64a74abab448d3a56a458b090979484388f48a24136974a942555129d9985491294a3d771d15a589764ccbb6285f9567f17e13c7f55ccc3fa66a38b528437d0e7ab103315a6f2c85a8de3347aec2ae663f9764dc6f48b15124a53d0ad94a7a6f315f313)))
(k 5 10 0x44c899871108b2d626849ea2274d56c9f618f54bca4899eab1061a5deb0b)))))
(br 95
(br 133
(br 75
(k 6 8 0xaf23280c24408814c8992057af516a1f44455b094a89d11f80ad44663a80a85024748ca03093d57a8709d2f5ea4bc93a3e0209d93a5f0113580af542c3)
(k 7 11 0x334de61cdc479572715a5896a2b4d126a8ea1301464f54e9013448cb34f55da1c16a848b54d59b1f4384e95b1926acd23256c266e28c873246695643c7c5190e264c32d66a64c064e8905a86184c7d0e136a3146c315acd2da4884ad4234523593aabe6ef9))
(br 97
(k 6 10 0x4dd2720a3263a88a6a8c8c920a6793a244648e9d5429710e444c94d66e9383ab448793f35444c94bca44d65e4d64e0fe9a992099206b68f26aa18ec9c13b35508b526abd3fcbd2f01)
(br 85
(k 5 10 0x404192878fa5e9d21211f1fc47d92d18e935446133f4387ea9a9d93a24f9)
(k 7 12 0x404495018ea26bb136284fe4750926d274d56a47d016687119a84d4464a229b24a8499b355da2419294c7509929ea475092124a4c942537255da3e2855149d3580a5c5a99a26a952d484aa2ad5dbe47a9332c44b91250c064e10e9d232bb05da1e3a28c9193849e536b4d59a890551c4fd2463a978f901424cd3d40db3f3e5769b162334910d69780c9e5e9f))))
(br 87
(br 147
(br 145
(k 7 10 0xb113e1fa6b28d2161a12c52126893d2ac7b588c911da7a646494648c243ab4616414649f448c258af510934692a0868ce5417e9418e95f56c274a13596230cb5077359f5564cd3e6a0f27d2d43cb0cd118668ca46196a68aac1dc9f244d61ad021ec919089128c25d226b68a667b01)
(k 7 11 0x5ac2c619092d6173710b3baac589252ac82b0d8a2d640a65092d6174d2828789d4c8439321935f43e530109f23652324a982b15863454d1a30516a8d08123c8d80b0c8496a7b1a27a9210af3d80a6480a1e16b31213f4ab8f9210992d4d1a3aaca3b0c35cbe0225e82a4a84a7c92a12ab25e90a0ac3628fd1d490a0ac5264b516b09192102754ca12f52422349921d661d44ea648740c061697))
(br 143
(br 75
(k 6 10 0x284952b4d125f0109f4692a56901464ad4c9a2bb12392b144c90e10f193f53e405194089e9ad524bd0521da21a4d1464a94ac744bd0b48d5a548956290b315222756b09)
(k 7 12 0x7b27cab046952ad4f89555d04274f61224a93b2355b443e93214505265025487ea331d4a851c2c509464abf43da75a218a7d2645a9a2829330b16a948d18293323599f2570ad26484c2d66048b44ad84c2df213258a0a7b1254fb3426e4a4158a689254e99a146a2a0a6756c26473710b6884a9424cc2d664242455a68aedf287))
(br 75
(k 6 9 0x11d0ae4bc6f18735a387ec8d2f35c04495013d646405191354cbd53ebb11949482bd53e32525559054dc8c9eb4761b1490a3a5a8628ea812a5216192130e02324359234ae0a991324f50254b0deb0b)
(k 7 14 0x35da552bb404c57ac8c9793d346524844f4b361ca58a1dcbb2c5210952661690acc0fd4e962790b385a643f6ce47966a9152c59ec8dea2cd2f0ee59ca47e83cce5ea1667942c30d0268bf67b238089f252c3252f9099408c3549a27c859a744eb44ce162992d4d13b9ee334723297823267a3acc4a68e7cb15862b21ee8a2cc9566c644c9a28cbd61737))))
(br 75
(br 97
(k 7 11 0x12f14244c1667252431925e82bd42f51e5989d1d4bd28d21508bd2a44ae0ab37ac2c5e8a6a469aa7642246369a27d1475652948d354eaccf21e5470106d44889598a2cf49d54929324599e6024f4a3a4251d16324bd2109e9bd5264c15eac5)
(k 7 10 0x27c80aac2d6028cc2c42e7a2ad0b568ab688ab92a331d14f5d8bb3160a3165e2b4bd0692657b0126a2549d7eaec54905648792a4dec5918d11f46489d91c04324fac5558549bc348ab2f4f24486d2cc1e69eab649f42a4d69f85995b01464f226a8c9e4ac8bd20673054ea6616f5))
(br 97
(k 6 9 0x7aa33471124656727105449667ccdc929474dcf926e9383c99e8eb38cca451d279187f08f93a75670127a82a6a32652464f51199ea434f1f222c9d94c4e8e224b393854a24b315151be66ec5)
(br 102
(k 6 9 0x5dcfc465625d9e48ca748f9019199d370893d66a47cf5253017e8599127c984b1a7e4ea663347091ace022244f603230fa203233cacd622252328e91acd3b27)
(k 7 10 0xb1314a925e4fc56a2462ace8e91a743168ebb18a152b13164a808549fa4a58b473e62614d58a244d53d4ec8e4e910b12261e6aabb3145dacc2cd3a5dc168e16262a265e29e3f4bf010a93f69f4713d4869ec50992a67a2c501192c5a7c9e46f5)))))))))
(br 122
(br 104
(br 93
(k 5 9 0x12a771668713b0f1434c52a17e4acd4b892b5948d3a0793495c6f26a8751cdc27e8348d2ab7)
(k 7 13 0x59c9c5f94e1cd670f11d30c8ea57339b8264898ed9cb30c3338c353cae1e133350674ea043c87d11a4e964990d6799aa460ce3cce44789db3a630940af48789923646b393a8c848772c85910987a05461650e0fa59c9c97a7a5652f9ac3cf21447ea045589fa0d6f2921e939e52a4743e8d69ba4f3d24e5f24e75262565350ef239e8958ec3d32af))
(br 94
(k 7 12 0x2ce125393327109264464f267132775996e2654f0f0c39aa4630c734096e97012e5fd3cfa53c9cce4a4a730c41a653a2732743c3e93243d872b3c9374ac4d6529192320657572624d5532ce725244890236cd6024d53195c9cb387d26eaba0e570f84a8c4a5622c4fa24423e6eb18493d10e4bd9c4bc8d32bb)
(k 6 10 0x2c4fa4caec21ea34cabc0814acf26793895212b10ee4ad09939e61e254938398de9587a655e1032b14980c8c4ac4c90309939574ad4f0f51821d2ab126576b3)))
(br 128
(br 104
(k 6 10 0x12335c9d56912ec618871029aaf6121673d47443ad41024899d099a819e6a9ea047d91af64ea307ec852f12735cf52210e10291cf64e7d10e51c7532af)
(k 7 12 0x3f89939c9c9fa12bb10f49e12a302c98aa7468c329d1914e9fa4f3d508a30ee8ec843b8779f82f93cf532af16e539322465bcfe3a28c51a9c99091cf4bf48ad64e13593a64509020cea10aa999aa5c2ce95c9cce8da8d862641ccc321d2e4893335061a656a48afc23e6a5dac448e9a2570f29e244992044b9f6b64ac652fece18e5f279aa8e12bd))
(br 140
(br 97
(k 6 10 0x95cdd1b27228e3a2bc6897a23ca116502a395d5c07a872755e274b52f52e27419d3ad11313152ebd9c85aa04a92f4af958d12fe3b3f13a518af28e6e2248d538c51741c67e95aa46287950af52f0f)
(br 87
(k 7 9 0x23b2b0a3958a31474587a3aa70a3508a34c96af912b4764623b238492147439c3d4ea917687a3a84843a644de7a43a856a2649527487a354eb310f05d9f89587cc67a10698a84991062ed2b98a565a5b42acd4879069bd6453a6e87cc44090e43d571032397c253a13a8728c87a563ad1)
(k 6 9 0x995d946b32668896ebd09d5d946d1133689524b9462644e96ed15d93f17651b463a9b1763988f26d624ad46176b128c9d5985f8bb43a75a210287314bf15195a5a2dd23a68650f2c59acbd7b09)))
(br 143
(br 104
(k 7 11 0x16b1d0b755a4414e5b9cd231b05baac39a9d230f04c9022045f8f3355ea464e21ebd17a48cb612244938ce7d21e3aa310e5b8b70d24aa1e3a274a384aec55d3710f27a9843a7443a42992422edfa8e8a787a54e62dc4aa9e4618c4388731a444d64e8ed4cab8812ae4f2b5184750ea11029d27a8ea6566af)
(br 132
(k 5 8 0x2a41f546b3087d1546bd09d0af136a395cb552274a3598911229725aa2a8d7ac5)
(k 7 12 0x4cd8ca30a748c6c4caec1524a8fa4ccad460a74a895a99cc1fa96aa54e4ca8d232717628cbb598a14a491a657a0a393a7f3d14e9b54c749faa64c92724687848d0f31a0546a714699958990c614f3d51a8453b14399464c8fda7a55f211a48891629231bc8d4a8e6a7548a327451a845492b4749ec3d42a7051a0a43cac9488334cf542b5053c3cbb9ea6566af)))
(k 7 12 0x2d4489866710930e6e20a40c24275092c8cec3ab827b5733b0e1e214619e4339f4416e2424d28712230c7d21cce1e49921c97590fa19d861f663350919684e97b3517f2d84a064ea321208f094c53627437a6b1d12f4ec250ebb27e8784ec251d53c87ab9234fc28d3b0f5388330ca3187552b221e768ea8443946b39b819cfa19d02a314659959204d24aa1e4eaf)))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1.H1 :=
  fun r h108 hp hmid e1 e2 e3 h3 h15 =>
    OMA.W315FirstRed.closed_to 120 (by decide) [101] [107, 105] (by decide) OMA.W315FirstRed.r_bits120 OMA.W315FirstRed.b_bits120
      OMA.W315FirstRed.closed120 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e3)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e2) h3 h15
