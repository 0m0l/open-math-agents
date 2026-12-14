import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H4.R1.H3.R1.H1.R1.H1.R1.H2`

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

def rootR117 : Nat := 0x200500000000000000000000000000
def rootB117 : Nat := 0x20000000000000000000000005ff000000000000000000000000000

lemma r_bits117 : ∀ x : Fin 218, Bit rootR117 x.val → x.val = 117 ∨ x.val ∈ ([104, 106] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits117 : ∀ x : Fin 218, Bit rootB117 x.val → (108 ≤ x.val ∧ x.val < 117) ∨ x.val = 217 ∨ x.val ∈ ([118] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed117 : ClosedState 218 (rootR117, rootB117) :=
(br 120
(br 103
(br 81
(br 119
(br 133
(k 6 12 0xb526a19d3594af45388b5a9033d58245c53c8d7a2ae8bb04b51311f69641a46bd33ce428503034d0d4e29cd72d6191708e91898a5a9cc5d3548d066721d7a912869b9035a84cc8d7b1d)
(br 129
(k 7 11 0x48a1c5e99c51d8b2112b6192b8c84e9472729edaccebd07b21daec18fca4304bd338bd4ad2e14d4f45665a9ec7ccec16bc8c50850d1cb21432737844a756a10e4bc7c3c8d250c25cf250d0f1f50907590b234843a85393c87d0cea1379074709d25e3e9ec8d7b1d)
(k 7 11 0x12b3143693a13a97cacfab5049cbec649e8e12f9ea454524e7d95af4968b54288d0b53ed3461cb430d022e8c3a3a754228a98922a59bc0cf2ba5a6e379374acb1cc507475ec5c35e2a2f63a46435c918abe51d8f8cb2f519919272465ea445ec743065a8fb5e36304c50c52d692851514e56a60c7c6284f9af3560bd43d40fe839b966ce1849daa8969a4914e58a2451d28b398faf62efd)))
(br 107
(br 98
(k 7 11 0x2748da3c5c49e328f8ab8d9471eaab8bbf48f9ea3d4fa24c47d3749a24859688baad3a4b4959239ba4c17e8a92c7c29e46f546c249887acbc57ca6ba2143d4faab1ea8d9a8891f4831424e8a77aa36462bd1f3d54b0f12945cbaa393d4954d4684bc9c8ca5692c8c25e5291c7d2624294bd51947c41c954b03)
(br 96
(k 7 12 0x51c8123e26b378d8a3a6a40c7c2666a40bd62efd1354487f22e9b4e95226e9324b1f46c248c84aa363e52440a5447d194a6924752b5f239170f97ec7d191174695325a58fd22f19418a90fa4f507191062131940c96470311a285353d53a48d3511941a963a0f64a9065d1f28111b234d67b0f)
(k 7 10 0x89095c7e528d23e5788710f59205431910a45aa424a8d4763e08b3e93b1957c248ea122764a424af27633032362bd038c9491028929e3efd08e9f26323e7ac5dfa3d44d9531f84895c7c46bd61e49495a4b611237aa322764a5927a3e88d4ac7c54c2606bb)))
(br 143
(br 101
(k 6 10 0x2447d091cac9f4695215c5a97a6731c3c2763254c24244bb27df28ebf4548fd7c8a388d4bdae521fa878e87e91433a764703)
(br 83
(k 6 10 0x1124252257d4742de64d51d0fd60bcc305030b1124b5094291a2f4c140c8ece4f13511b23878c54a51d11b2384cac3f50b338b1a967b8e92317)
(br 77
(k 5 8 0x45cbd4ac4dc5745c84a5d7a910fd6090b5ebcc424de1fb238b827a566f04d37a050e4252ebb)
(k 7 10 0x11719c46c3c4d51a7e91d509348c952246162d4897ed242ecc14690954c94859faa381bde687a3b0b93891c5c7e91a975d846c0c9392e3d62efd42d7a9522e81a56489e64dc8599c81a744f90b2a63b095a89542c4ebf42ae959a52a8d0819746d43aa5760fa469575d854d5e3b030815da3b1727c4a51d48e0684cad828f))))
(br 149
(br 135
(k 6 9 0x9da747a88540d6a40ca16088148c3ecd57a8d22e9da46c512346a6a9b833a352e93b2ca093dac8a9948f50f546a062e314af32cf52f66a0d2c50c35085f2459617d7a484d27aa3646a7)
(k 7 11 0x18a5a97b2718aa588d26d022f429a6941b168f171432a4c54768e3cc5a95265c764f03065ad4c1478498d241a949d8c93715197c9440d6a608613d433917b3cd57a8316a1a4595ea9d1a24a8d1b43690aa732d523044b8919f66e48d358baf5360de1bd2279cdc8b8f39ba3c4293a45d470b32346a9c2468d3490a22e674a547608439f4a52469d5784ed679ac5c5392f235ea0d8b09))
(br 101
(k 6 9 0x93a36fd0b3cde470924e23b277aa33030af30c9d3f8c34688b549270aca6b2f5e9fc4c54314eb3cf6468d7a846be5034d6330f)
(br 83
(k 6 9 0x10912948d1a1a58a57c3c8e84b6171d12622d42f39b9394762e16b5909d61a048e86f2053aaf87c640c38ecde164d4914762e1319bc2c34b161ef5)
(k 7 9 0x5eb1613231e645c3c7a9170b1ea5a91942cfd6095142ca15557a2bca5212bd62c5c81a4e454214f591c24508c12edeb0b10a508c12edeb179ba3c4b8c12f64e2ed258b88b9091eb0b8e9e6c1040a47398591748e12bd17a06f48e630b12f177aaee6e9b)))))))
(br 74
(br 93
(br 133
(k 5 9 0x20d2343deb430ee9695e23a919074323c91cc5eb37123578a94d523558a9246ab479371f)
(br 135
(k 7 12 0x7779c7cfb1e6cb091a86778f838d0daeab256a1a3e4c6527c91f3c92311dacd0ce235c8ed0cfe11d2b47c25e3acb8cabc7c8f2564f91f335389351f6ff2044bb2e329d0a19e627646778f843c0df61cd0348dae2bd96a9)
(br 129
(k 6 10 0xfd12f1908ed0cfd465966b84991d230ff204c618ce2978fabc2871d465f612e8f24650c448d2fda39de3eab2461dc878e91f25f1d3fd23359210771fc877dc768ea9)
(k 7 12 0x22465abc5788f3ce3e65aa4409261e68111d32a4e3e15f3732c476a31f9193548c55d2623a7ed641fa71274cf6791c7c47ccb2752d4b92324c40a76af2f7d879c7c23e629332c499969d10648c8365abdff190814da322f4af7f89b25b5313526e5b237d891a6c6bbd49ca5a9aa46fb2662736791c7dfb17))))
(br 94
(k 7 10 0x77c750318a23b0320dde971f68f8831fb238b81e6739ac7c20e6afb122cb87a7c98839a64aca7af9608f9121475fe474f37ea1e694ba9c878838582530f1f31741b1446dfe9b958c50f2fd1234ba6e3eaf)
(br 87
(br 101
(k 6 9 0x8cc8c918fd4ac7ea0e321639b98cac9514cc8c8ca0e3aff0478c91925e9aa3a63a18949c447e3aa991c3c2a64a1ff1d4647ec7d0e48d2f1531f4b8fd50d2b47e8f03)
(k 7 10 0x25e91a86ab881b1c1e58efd49c7c9191d246fd49a9c45c8fa728ec8dfa2448ec8e16245fe9b11d45dfa23a9ea4648d1da198e1e50e06d711d4ae0626c7cb14fd8b93d2867f1296b93948e56c587a1642cff10b3fe863f51d91cdc40e3a969234ecae3283))
(br 96
(k 6 10 0x24d1d23a4748ed2e524912620d369907eb5d36098bf63ef3079c7dfe0d71f819377dc748eb5d26a910b968f57e89b0f9429ea732363f51d7fa4cde42c85cb49d47542a7)
(br 98
(k 7 11 0x4b4fd0fd43d2e4ec6485a1e7e9a42853af90757d91f7e9ae2471f87847d174a5f66743e063ec3ecce41c0c33c2d8e40d0b45d4723e53c3c4c61ed74eaac2acf335d3a35c50d233ec91b5d570f9e8910931be32f335dfaa9)
(k 7 10 0x126476471f11d91a2efb23a4891928efd45d29475f620c9125e20e86565473dc75df0309199c918f891c743da45df0b0fb2467d9d63a244f31420771ce470b8fc767e3cc7d9032990324cf647c74f2a9))))))
(br 144
(br 94
(k 6 8 0x29c5094e27ca765c3d031369398a2848329e1e2bc1e55ec509750b2e072b0793b93e57840d229325d4245d0b1e6ff4d849abc79a5d4f1f)
(br 93
(k 7 11 0x830da46b2c9b11f8592b47ca3b2cf232c3f4ba9b57aa4a392e2a4871e49121ecb3b9191ea8c9648ccc43d61e51e07434188cbfd0b12f034790b11725eb68cbfd361534320c94a3223d53032068bbf5ae9d)
(br 87
(k 7 12 0x216a12a4295ae858919d4d72867a14f4335ccb284a52a63a4d0835289ec64c523f0b5087726c48b2cd7475525d106206d723246656832e895a44f53c9194aca7618791528cbfc54a330365a7440c938f9ae13e48c7cd75486baa445dea8f8936b9e53a26ca735d32fd)
(br 97
(k 7 12 0x508a1488832853aef26e40c8395820eaa8ec2c284ce495230377a9424c95923032064f497a2efd4893e42d038e9dc40d1a4ad3a8ea85de15c4991c9712ea120659d377f9dd96a911a7e92d294a1638cb1970f25b0b3f52232c65cfd1b5490b43c85c653aa7)
(k 7 10 0xa7206ef47ca5079245de091a1bbe16a1216818475df0b0eafd9f91f13681cac3a89ec0e3aef3caa43f50b9c89147d0f94887a344ba849d8c8779070343c38a943ca8487841c3dae1ae87bd4f29d558914ad0b0d75594f0f27a35d3b032622369347d2224d176bbf552c5)))))
(br 67
(br 151
(br 82
(k 5 8 0x2123ee33490d7319261370979cdc8fa0687c9447606ef21e85a322061243d0960884cad5e83)
(br 73
(k 6 8 0x31d522a56aef1522d5df1f05ad263e778c513abb116b57dc642ecaf1deb57cc5423a4ec656a4dc8f97d95c955309)
(br 64
(k 6 10 0x1dc9b21e85a3281a0c8cb2d3abb10965865c650941915465423cc834f8bb2128ca0c46612cb4ead42a29ac3d15464286173741996af)
(k 7 11 0x20c959f6c31962567da7ccb4eaec4287e98d0b3ce3ea9196af19632e6624471418cb79ad4284831df032124eb2d6a26e8332d5e15e5ad0ca1a06fb26a8cb2d764b22a4550f4f816d1e3b8f34d92b3ed069d5d88f20ca10c6798a141a7d6a26a8c83ca7485a466e8332d5e2bc2987db5cc679a6c2bd1f319e681aec40dde4651d7db0d525d))))
(br 158
(br 133
(k 6 9 0x13a57a0c5095ea7266418a129d8615e8313a53942f314253b0e333706b578819e69d10347aa5763cd361cc5a982f353c7c1871d5484ec749109d9fa0d4eef)
(br 135
(k 6 10 0x2ee862bc2a686bb3584f93abb79c7c2a5862a4e230e6efb16a2a576d709a5e83daed3a3cd424f9194ad4357a0c3d93526b2b6188ca74bd18a5e982f915e5ebfe86232a147de6a7)
(k 7 11 0x3fc57be42ed3a5095e24553291421972713aef5a91f32d5e4940ba93478f6ef5483ca72bd0d227512b51765aaa5ff1d065a3eb57985a9771f7d85da74a11ae8e9e6b523aa9818a9196af09b20ccb4eaec5d942389532ec4994253996f34083ec74bb14ef334ad5ff191de2bcbb1264ad1f49e8ebd7c8b52a44e96a83126418cbb1a451d11e7da3e65aedff15)))
(br 172
(br 140
(br 126
(k 6 8 0x5da748fad49385acce060f653a74b58fc7465a6e2ec9daa4b58fbcc2bcb58e9375d8a713b8faa49bad5e6ff)
(k 7 10 0x3fc65cd42ec8fbce163cdfe20ca787a747d8cb2ec4ebcdfe08e65cac95ca6062742d66ebb3ce174d0bb819f2858294a185cdc5dc7de72d15e0832e88fc0d96af5086d0ea5d0e62e935520dac12bd4a184a90ea2ea856a0ba5acdc879fe833bc2d9425a98657a9c8f93f176062871f7fb2d3b1d))
(br 142
(k 7 12 0x8785293b3785bd450d7a1ecbd2d6062d616ef16a52942285fe658bd2d5de50e1e1eccb50d33153299bbec16acb79833883a1af4a3b2dfe295272a425d7a30d525abbe072b16a0c718e9b298c74311e931765abce6e134bd2d5de0e60e66d274752d942c1143399e642526b5538a125c9d2ecaf14284ad5971f)
(k 6 10 0x2ee6e4e5df0b041cd6561072b3ee530f04e97b0394846862af48d7fd16120a787a74bd9a877c0c5d8bb79c2e5a286818a92d46096aa779c2dfb1f)))
(br 121
(k 6 11 0x8190387c94818c53049aad48eaa6132b054895a4d6a5da3c2856a839b9ae27449ad449942c15384ead59719)
(br 101
(k 5 8 0x16afb0b57da3ef9176578f95ac648fc2447d5f0311d4244ec656a23e8ca75760834ec655eff)
(br 71
(k 6 10 0xa124d6a1d4f95dbec2ecb57d9f3151375d96a1271d8fc24475524756b0323218c8330e6e1cd038f8a9232b5295df0b15246450c758214e46506935a86924d76ff)
(br 61
(k 6 10 0x1de8340c3bce62167dad453af49babd07351367789b1ae9ba1e833be5247cfb1070f40e8e152fb1df0b0839b9af0f9a974419762568357841c648ca3b2b47d4eff)
(k 7 10 0x938f9acfb26c4252661a9c15f195098a959f68309ac256ad726a1f71540e5247cfb1070f10f9a94a6326ac38e91d26c4757a5a98e13b1957a0dfe26c5a89d57a0cef186304e6a72329a8bb4d6523fd358e9c43048cabd06a585d0c878938f8c3779ae3fc5094a5abecd73bd0667))))))))
(br 151
(br 53
(br 82
(k 7 11 0x14d1e66bcb49cc748487dc6509a68c31ae7db14799ae4d96d2442515ae8f54ac84bee9a304af2d63a7108ea1e81ad484a32c123aaf9584251d8cad4c1315f6832568f857b5e1e11a8ecac8ec7e13250c130e324760620e16ef)
(br 87
(k 6 10 0x4bc8c48e122128acd51929a9e9175eb15072b2061dc9791838b1d271f26a4090f418489022d53f09919093f526d70993b94740d351528cc8d2ecb)
(br 90
(k 7 11 0x8b1232051ea108ea13031faf3a390f23efd4264648d353bd7a32c79cd48ca132346a5c9a9e621349494ef9187d91577af5069f20640c54c24fd8f9096588d2a4fd12f197d9632aefb08ea5e36fd40dde93)
(k 7 11 0x9b24c85b044991591a5c3bd1f7ea1230df642646609153f5094ba7c8f8fb5e9233cd96bb13e4b885a1f3d20622d971d2e865a7c97a382ed251f08d61b2e6a17647d329b11a8f1428f9969f25e461823be3b0311b7d8c78f8c777bf4315ae23b1f63c2526a9))))
(br 60
(br 87
(k 6 11 0x206bb04bcad3750cc64984ae134923a245fb3791a6c43d179b88aa763217a13e40c3d3b351554ec648a89aaf612c595a0c18d2320e1e2a4c58486320c937eb5c849ea40e3e21ea127632cb)
(br 85
(k 7 10 0x9f20d43286f518a7ab5c9ea3a21293ad93d13a35d8b2d122fda4c7c3895219c849dc974e824cef1b1fb476091b236d72134729238a5d8a1324e9225099c972328ea8e918a99a9dd86fb11e474ee23c4b5f67a8f57ea7c8ba0d8222e8335d156290342d8eef)
(k 7 10 0x8aa4c4199620dde972568f8fd29265907357d841c5c24df31577a7c4263e658bd7d88ba172d4551d2169ac241dd366190f25b094bc653abb06bbed0f9ea2a35d1f26b2b1af4d8488fa6c8f9f66b9de9330dfa1f625c938fd6c5d98623f09186fb49cdc3f5261f69361bbe3aa9)))
(br 65
(br 87
(k 6 11 0xc745c4653acb216a19399189197a40a74a52168aa84ee63cdc918c5464ce6382758b7d187358bcac7e9659193513ac54661ed7)
(k 7 11 0x2251522e33a74ae9174665a50d198eb0487a2e8a89ac3c4ec5d3ebd14219cc34e91723213a67abbec8bbbd823bd8eab1430cf2b0ae338ef312628ea7a4a6aafb0779a9fad74eaec286bb24e4a4667a4a519aa91527b1942d423bd4a35cc71dc931f677c0d560bd958bd7dcd43ee7b193f47cbbd3eb5))
(br 77
(k 6 11 0xd72441dd3abb11d8486ba4c7d9aea56086baa4915787d9faa90e23a9023ba75761f432d37849f234cc4fb5e96c578bd7d8f385a848e8a94f89d6b922ab)
(br 85
(k 7 11 0x2ecb53391548c9311e46aab033bc7c524ee27284a92c1245ea45c2eeae7738bec7a92618b0911248bf692049aa612779287723ca495e7aa2c8aa4ce2d72322946b9c49323445a8460a249e186819dc8f18e6ba4eae8a8c331d22ef)
(br 73
(k 6 12 0xc71825d96a48d3a549dc5d96a4258f2b16a4258e3f45a86547553093bcdc122a15e91d18efd5483ebf41de3b035abbc24a8e925aeaa612d70b584b2c548ef338c123aa92ec9bad4ee30454aedaefb)
(k 7 9 0x6340cf327c274eeaf0cb0a98b82daa4eefb4f877a6ec710992a329d47b0c1c45b27a4264a8d24aa947848cef1f0eefb0fb3cceecb4faec2846ba7d6a1dec70ee77b0d4a1373bb0d520548e34387b5d5e8b)))))))
(br 60
(br 158
(br 84
(k 6 8 0xa28cb524d3151ae11ebb858cb11ebb7fc644acd71861c4bafbb68fbad89b1ec9330e6e26c4797449b0ddf1d)
(k 7 11 0x93a4c7d90665a5c28eef7c8fb20ccb87a7c23f0b43c4ad1f35eb31d0637fa1635df3150cb10277ab90f9b87fa6c7d4b9236bc653abb0c74d9ea315ae43ca3c749f91ba3c8df6464f91f285d263e13ac510391a16c177aac40d0b8e8cb35e462071d4549ac3e5608da6d2737246122fd81d2481b2e3e47523196ff13641c2c3fd0661a47370978f90f4766e3fd966ba7632af))
(br 87
(k 6 9 0x24c7710b639238b8639ba6c25af948c38c0d26d712d8b94391a3a246d721e859ff3726e48dae9d8c84e9431731c4ea326299e56832568f87fa7632cb)
(br 85
(k 5 8 0x22e63a6c48d76d71aef506bbf515474e2a4c7c8c87b1868f3e62e3e62a4d47731e16ef)
(k 7 12 0x11507132e3e51c9ac5df6106fd2d6f9455de9f0fb23b1f3899642d1723a8bbec50c8e338ef1f22e8e88d26e5626e3f7121e26e2f5b22e20ccb3388d1f29307e33a04ef1911a475154d88124d238cb5d3abb26a3cc65aed0342e9a25665cd4659af4d848cb2129d8a9151ae32de7197e83ba4c9b25640d3b7da3e711360d7b0a252661cde3aa9))))
(br 84
(k 7 12 0x55c91c546bc6c8ca36fd093a388f32e460939bd16499d423d8e389763b0311a2e91fa387d9968fd1c819bc5d8e8712366a35c24485236868da9c81b2e470f10a1968b236fd18e57837a2d971d3a861c9c8e9dcc72e829e1ec32ed1aff23e47d4e18663c75df0b)
(k 7 10 0x10f2f4aba8e32e4e6092740cff47d2ea1046dfa910f58789185a358a5e885a841a6168560a9c20c974291f2164a61ec548891c3c628a732e32ff23f0b50abc1af238c91f034a5ca78cc8dfa1298f9de465169723e7e89735e32af8184b91b6313e26b2926b194b846ca519539c61e2bc2463e4749177a9e16b5))))))))
(br 93
(br 127
(br 144
(br 87
(k 7 11 0x4d454992c50ad276ce5399622afd0fa34cf66f190c5196fda3865aa4c53f67b2b11e0f29d26443a3ccb59810e3abf66e3f52e4b28a61069a3a833d81c7c0eaa926a8598a9114752cd6324ba9db48244ea3cb0c3cacc963151942cc307)
(br 78
(k 6 8 0x11d12f0309781bf44d59681c941e57a21d97070933387e99d3e538f31929540d0e2623ea64629e681b252f1f21629c9aa1c978f8f309943a4ccb988fb19)
(k 7 11 0xbd32c4aa9c8584cc0c9332e32ad12a569322644651f4cab4937520e12ead8f8ad18b2ba9907464628ea2ce771f4d54d468a93144b9531f26e34c667a45d0719c4f547548bd1070332d5a8711f9aa329f13e2cd1f32d5247c8cb2d5ac723227692acd1a2065eab58a97b19e42cd3741d2613e53c1d7a4d4a94f5973f)))
(br 74
(br 158
(k 7 11 0x4d6570f0f365c9481c7c1f63ce3e79ac8248f29b9c99218c752068fa1d531d0f62bc9f4dc970cb91a9cea1033727c8fa5cc62bd1f2064fa3ccb9d88340c236071f3ec185f2cb438a71964f9e481a75e719)
(br 142
(k 6 9 0x42d5e5ecdc4792f5ea072b24621e5e4fd2f8c8c7246a79592ba3b2c8c919225397e84392f2fa88933cc21eb271126799fc6598cc31f07f2469f21c4b98c4f90e938f8a8a6d7a2a49d18e43d4596fb)
(br 146
(k 6 9 0xad262a888107547a4c9f1e68784a7424ccba39454263e21ea28d084a36ba5688f25c9f18a4da1d3b2f)
(k 7 10 0x45c7d88d2b44d8a762af6562be9da3446ab421d8abd8fc242c6672be3e266919e71f98bf48ba1e839f610e4e93e1f2673051afd8fcd442d1f4e824ccba89678fa3415f65b383c93461acab68a083a4c43b2e9629d8e13e4392f53235375110e2e66596c4ea5c9629c9f514c2544339834546c7dfb19))))
(br 67
(br 158
(k 7 12 0x2f503454325961e4892a6060e2bd32df71d26a53936659031034e91b514d51e40c81aa48ecd43796a46d45662773743d8b25095a3ccb49935544719984696a54ac655152af28a2b51e659e566494fd819e71f14e14e419d48fa068d548388a734902435a88fa6f030b59fa4c41a3e1c566af0f2cb5689340c81c7cfb32d3b19)
(br 151
(k 6 10 0x9b2a28ca06831260bdb1d450623b5181cac3ccd64d51546507071258184fa066b2669b79c7c0e254c745a93a8facb1949bec40cf34c892d4d364689d4751f4566a1538aab44990679a7632cb)
(k 7 12 0x9b9492f4cb98c544dd7a65c749a9338ac1c878a8b2e3b2b15e26c8f1f6834989926e9d455971907129c639988f26c479367132d271f071102134cb3c8e2ad235351e69c88d9abf63e0f3538e31f17a8f996fb8e865cec819972b29a1675340dfb3720655e768385691ab340e6f0b1634988d59a061fb3b79c7e3359)))
(br 151
(k 7 11 0x79a3c2750627d3624cf34799c275061d4f3479254fc1c27d964191f4db1c2bcad478ad13a4d91eaf27cce0afa695a8f1f69f8388fa6c8315acb6388d26c47d3a5ecd42bd5a47d3b191268195a0c69d2b55e425155eb152e7905ea7cce2bc79a7e0e106a91969f26d8e09f79c7c3f63f0311f4cabc41cc679923a492341af52e6b)
(br 158
(k 7 10 0x3aaa45ea9c2448fa358e23ebd4b8bd5395457d195689f5e99c32d3e1e71f538633cd192f447e3244c0d2e9d2764ee32476560e29729e3eaf1364989d2b456986513cd1e24ccb1969f15a465e62b4a28f2b8ad11f495194eabc9f3392526b1d1667dc54276a24558a9ac7c4dcabc7d3a47d5b194b856c64a4a4a65c7d8e79)
(k 6 9 0x8f89d2b423d2661abe6e4715a4dd1f1324ecad5e3ec8ea331f32d3e670ad8f9374d6322669f8ac1c234ad8ca3ac7))))))
(br 107
(br 73
(k 7 11 0x1f31341d1f1fa81a0f3b0f912a51c263e3f53d1469eca462c8447dfa4ad1f3ed531d81862c860e15ec520659d7c518af7ec744e879578af7ebe627470fb8a88fa54a309baf92b4655f218183dc7c8f28e124fd1f15762abe27231497d8a915a48be62a24aa4a2a23a955265637848792548911513b339a9497e9760e212afaa4454779895b1925663b141be561bc4eaacee63bf6272f)
(br 85
(br 145
(k 7 10 0x28c5694715286419253d4acc7d2a519251c49515e8397c2409d41a544ac955e2869528e3e254a313b3d7ac3c9f909978954f52f969eafb1199788d3165a1cc6f1dc3babe8d2a437b163e1529126441a555f13)
(k 7 11 0x10743c146a987c7414c83a588f51c5c7ea5a8f87ea0d5f2f0f5a9a3e8b848c95491226325a57a0e5e54d171224ccbe266f2268f91341d0f948899eb0f47e3a4650f41c998951de871f13d12d2a628549de6221c7756c4e5f5914907751851c752fa1c263e1dd29839331bcaf8b87ec7c489324aabe274709108d3b91e41cbcba21e8f9cc4b65e87a0d0e11fa189199c1c57a3ea9c3d2a43c4a8fa3bc7d4735))
(br 67
(k 7 13 0x51bf4afa7f030834ec1c253592e93d2331d408a1906a9152b308360a8c41a766b0f23e44d0328cfe276a9a92a316647d5b4b0555497ea8e3e2267da8cff472e820e0f332cc4ee1e8fa8e6a23c51cec8ca4b032961fcfd51c7d0211f4c93a6723cdf1704ec65f689841974629fa819d82b632fb15b070df13968974cc0be4549a8bcddfa84a8cafc4e3f2f)
(br 61
(k 7 10 0x13b3d28c4e8f547d2a47d470918a8c847d3f4ec667a13a25a912755ec590c0c4c92a255213891f3d47acf51b0f21e3163e464c518a912329957c4c2bd3a48c834a83f55e912547ea6451e06919069d908819eb0f1fd4628e7f25a4958a4e5fb1f132314fd4eabe2717)
(k 6 8 0x3f50283abd2108120d5f2f09bc7c7f469032469bc7d02a316615e839788fbf5039089d1fa818a796a348fa0657a662626caf0af9789b3ca749ea5e89a3443d033ca4247caf89a66466f)))))
(br 99
(br 151
(br 101
(k 6 10 0x2b456c4c2063e2d631ab4f3a186f548872a6a30312e2a5264b48d1f53f0723a5a95223e8a881a8a1d5b09)
(br 143
(k 6 10 0x9925c4944f46a6c568ee4da6616c771ac64a6e0616e268708f296919dd521e4b54da4c899269f07916a54a4c81a268d103aba54eeab)
(k 7 11 0x10942c2b5e62b587070de2a50e55c4c4dd1e4191942c7998655c1cef3b21626e129594d232859fb311fa7d31626594339131f6135d0f34d3f60e930c584840ab6322b455d0c6b3162626491254c527c3bab60f2d11e4dd8a23c9ba88c9a18931529198649a3c49a6e562a262cb4fd484a8c960e1fa8724c12283a1aae2703)))
(br 143
(br 67
(k 6 10 0x81a2640d1312a4cbf4559f6a98e9f347059955fa84cec3e4fd59859bf64255e2717095a190324d1e207574d93759840d0c96a7b57898ad23456994b52ace30b)
(k 7 13 0x2643ca6c4d84da36431711e2429ea3d524c94e15a53d0d034a81ae07218b93d32c3f6b29ea56467b2264c8a944c951578992b292661603f549e465a567627a79256be252a932c44e524cace8e93085a34ee40d0b9e87711aa79083fa64910ee8d24e2614e424969fa849a4ee4f10348ebe40d13a397d2aab11799926167849197ea56461568b89e99d2d91bf6269f))
(br 159
(k 6 9 0x48d1707dc8c79d9d2b0922e45d2a45d2990c1c9b92da184dd0ea9286957a823c5f96a54498792465b2183c2c18af58b84fb2e46315e62453d29a8ea4cb388712a48aac992fcb496bd61713)
(br 131
(k 6 9 0xc3226f31135587925a90d7e1625a9544d21798afcb496c85138b9fc9291725af324d2a15ac324c859e52d90a3c90a2626b4b12b194851379889a34953d62e9f)
(k 7 10 0x12144d5f30c89bcc132cb91896c4de61525994f3d20721af9bc7da2648496c4de62cc8ea1313859fc3f490c0d099190909e9e49521e330379849a545aa6a1b52687152f585a3c4ad3753cfb9687f12b4f0555496661a3dea24692c0c37a4b2d1527ebd64211af54b43d52dbf9e67f0fb7aa7e2717)))))
(br 131
(br 151
(br 79
(k 6 8 0x2551332c1dd3a32d1aa913aa68cb4951a2365b510fa18e665243bc9586197332b284d6de73503bc553a2267732d1a3ec644ce924aa26fd)
(br 87
(k 7 12 0x1225d26420e16810ee21e4bd44a93f60643e264d49a871859fa5d41a1c3189d254ee106c9818c98984c5069d25295106912eaac2751e4d52e2f4ad0794790635a76ca0779aa5c83a788306141a444e98a8f2eb0c42d193089a984ba93)
(br 75
(k 7 11 0xc32a25658a4b08962a4c92848b165ac9050c9664c0d56204c617c7732d271f1254697a4a8935a831ccc9330d3b3507118c46c0d0e24b035582f4f29d619514d519112c549c24259922543ba74929593c8938cab6ca4b49d4484951a6b5a9514d43bc6596f3)
(k 7 11 0x8306941a1c3b88399aac2ac8d9688d25aab34846887235929d2b4a4a82ab3bbcc3148d96892a6ead3bb0c15a54a1c4eb0c3155192aacba212ad40c0c254794e8994655a448ad2129d1f6a92e8fd2a56a93))))
(br 121
(br 144
(k 6 8 0x9914e4fa345691a2351e4cd3e790a9a695a234bd4fcfc4a91a23295324c29289489a99252950938cab4bf2d21e26b1f4b8468ef1f0bb0311a3ea4d1e2a5190be989223ecd53e9d)
(k 7 11 0x4949688d4b47d8c88d92a7c968cb24d358c92d24ccb928368ab40d3b2911f569354ec64196ad1564b97e3f2daca1c2f66a13f3b0613151a144814ecd6320c29d9484bcec4ecd54726aa3d2e4a22e8f27c23c9f8c853c2e3f5996a54988cb43e5251e4a216819693f13))
(br 133
(k 7 12 0x14b98a6a2c9667f1ea96a6b3f0e659c7c9aa2a96838a4d35046cfe524b63359439314a43e93b190ab298871a499324e61a5064fd272d4a859c7c2fcb41d6960c25f1d67e9390a3c9aa5221e3215a4e91c5d10695968a689d9ac64276324c883126b33c9194acb69650d470e34b09d23891274ba8305d41a86ab10649a5642484456cb312872912a2fcb626af)
(br 139
(k 7 11 0x27c21347204c996c0c4fccc4795e23e8f27e66232a488d92a7c47e2a8c8c99689f2be6a2b48d92a1d674b0fe4b8c32ad5e3f4a94f8fd258fd20657aa4ba27c3d53e1755ec34ce6a1671f23e8f24a4aa7c5489d629377eabd93210bd3d4fe2127f4083168e7b0fda3aad5e1097a9527ed1c7eb253f13)
(k 7 10 0x324992a45d132bd18a18453a76598ca743a8fb40e1e32e768d05d548bd1755e0c2a3abd26232934f85791f3b43c51e071f55a544d55e24d352a53e40c5491f1f66a40d8b470af3ad0d5611e53a868d15ea914ec513a468fb3561c84156af109afa7e8f13)))))
(br 135
(br 83
(br 94
(k 6 8 0x264287233cd1b131324087aa126946a8c4c9353d9353148d42d4642e86871094688ebcc38c8e862471f859434c49ca531f9a8814d5233cd8a95)
(k 7 11 0xa3a26ab0ab4a91d43846a1d6613243acc7751c2c1ee262ac1dce2549ed2a51c8c8e91a56946234ad9e8954f5824c51d26a489194d6b2464a98e9dd3af303dc8c95b0cd64a84aa731d07b8ca74ad43abc8989513e254f6a92a24ea36464248992a9d79b2c4aa6a30d521466f257358b84a947311664a89d51c76160cb98a3e9eaa48f8ab4ea128d42c46b1646f5))
(br 75
(br 132
(k 6 8 0x832862568fd664679a544a8c53e95a22ef54688d253351759a879a2b157aa312b5789abed7a3cd972f)
(br 87
(k 6 10 0x22a90c8c8f93264c7427a94a44fa1e57a1e4979c53a23e634acd43e894a7b354a95a1666f2d24bd3dabcd53b190f99aa46274ad0f2bd908a1aacc348e7a27291cae5ec5)
(k 7 11 0x79b2c2b5e73d1e630df64194323e81bcd668723e4f5151f68fc76861bd1f628f311a6f8c859cf4659f48f8f365a34acaf66a0fb47e3a9907d4f8fb23a91c7d56950f34f63292a344ac38c7e46ad22a9aaf6a27913e0e31f0e265c65e690892c0ccb978fb20d0e464c5102714a862a3231519bd87d47450cdef5bac843162a928f523f599a93d4d5598cd5c4d6b2464fa277193ec318e31f8e9597ad44f29d)))
(br 87
(k 7 11 0x7b27c4fb2c2ce160f297a3d87370ab4a89bb0d1e59c5c2acad478cb13e5e9e5134888f1972f12f929966b13e55c4c5e93e559e53a1965e98c65a7c8f854c8e6244c29d0e8eab4a9dc217033b9370c94d54392a6ec347881216629749c90b494bb431154f5024bd294f6b2274276a2611379da5f3d9acad06167359192a4ef2f898a1a6456a3d6687)
(k 7 12 0x1359e91af30a31473b0274c659d5938cd52b232a244e3a609194a88eaa5354653af38f9dc44cee146599f73513f89aa63a2ce2ef512f7d8abc8cf33ed133b89ad5c89bcd66bd07d91a2644c89cbd3b26a276a3232a28cbcceecb))))
(br 139
(br 87
(k 7 11 0x8325a4d5397ec8c8fc0ca894f4ddea2cc8f95896a5443ace3e1671918a4d92318ac347cac4b52a275671f7c821d673710f1f85d2c9ba4a8c88f25b6b8f91f85851e6ef5292a3a7259c7dfb2124a9b87ea0cc39586f5ac244eec98fcbc4e6162758a2a496b142758af925a9cbf43f67296c2eae07785a04549fa4b61662b265e3f4a93144ea0c4c6a648c814ea9c3f522464a94e9dcf713)
(br 79
(br 122
(k 5 8 0x91932fd424c912a7e9517da8ca78a98fc84153299188d1fa894a592242672a490bf68f13)
(br 94
(k 6 7 0x136f914e48d2afd12a255157c8a712349122957ec7c9193648c9cd1dfb1316b4bce2898fd24651cd52afb)
(k 7 11 0x2cc5452b2b2324d8c97ec4c97a264abec2e8a8a32f93ed2a254fb8e859c2438a264abed3a4d47ca6a102958caa32d468911c4a714b9c875a2a93131022063a27522957ec7c53c7cd6e3212aa348c96a32f90e2538f348d2afd8f91904892b394b63efd898951fb130953e9354e9354bdfb4912a246957ccb5f677)))
(br 143
(k 7 11 0x2cc1ee4679a542463f4090e0f6970a4bf66e4ba04245fa5e93a13563469beea48c8125a8e88d848234d24cd45fa6fa5a8c558de9a8aaa644ca44969a5fb210afa368a92a3a157397e91d3f4489124c8993e5094e51b7d37858e72fd4dc8ea5a1ed1b5f25a62a164e5fa6f4092518b2d1459cbf64713)
(k 7 11 0x4ec6485c4cfd2560f334a3d2a11a3148d47892a34fe6951a422049298a6f89cb41327c94934bf5461f24d9fa1457ca3481629bc4268e4b539425027f89af489889c241874b56d47353f895495211564251b671fb2347895ab63584c51a69baa8d2125251d664252962c4cdef5))))
(br 83
(br 133
(k 7 10 0x55a4479a3427502488771fc799bd1a22491264810de1e66fbea349f1305f918ee79839c8d569504091ab31dcdea32ae2b28e8e3433984d23477518890aa991bc408e2b52356659c55cdeb309d379dde687)
(k 7 10 0x3e5fb131478487ed1e26ab09f1edfa27cab08d4f95955c252a4ac7ea126f5188d2a4fd11a4ccfc518bd28cee2667e6f2be12abd265fa9f18a1edfa1de86ab89c8c28d3d408234819ed9e46272156379de8e59cf991bf626f3))
(k 7 11 0x2068f01c56687848877ecec50e128187ea4c3f4eeab89d1c7e831c268624c3baae2625c3191e359968711e3baae072f1033c8de4649ea6c89a7a27cab4abf4ce26c6b13e951fa0f649a52559c6073d4b9251e455cbc55a543d956549fb133bc8c4789323c2f67a9b079498deb333823e7a2f46538acd0e15a8f0f240d0e1ee269d0f243a26910c655d4755a54ef0b))))))))
(br 98
(br 87
(br 145
(br 107
(k 7 12 0x47ca312f3594e40d366f11f09d77a773d8a9214f52509ed854d90d1c1d67a26d471f818ad15a4ea8e1221445d029d0ad4893b09899ec44d2a1134953b09a3884913ab946958faac518f22ac4a93b298982bcf43ca8c4dcb0cae8e9ec86062262752b6912d5b6535310a3ca8e1293)
(br 137
(k 6 9 0x22d1f1452acf6ef0a3498f64dcdc43cde3bd260752b4509668eef3da9c20d5629c48984f62b4c90fd37a44a3a0d47171161224bd5a9b20cc620cde20d56244a68989d5fb6908397cf526c7)
(br 119
(k 7 11 0x8318e7b11f8ba3c2b8834e9034ed2215cab478569571f4b8570fa9731d2628a81a5c87a9c499153dd1cd73d0ae45cc618e83498611e54728e5ec3d569512e4883ca3d860fa8b12254a0c3e9433bb254a3fd4518e9b939123615368f033d83eb249b879a392c948f264cf52613a3e8f2c90830a677a18a1274f74755c840f293959060859f2bd4a4f643c5955d1cee24c4295a7b538fd15a41be62ea3)
(k 7 11 0xad3248ba1ea70a7325fe494a787d0c8ba162b4c9498a3539034e485926ad325363fc29d47909471741cdc6389514aa38b9264f41e526c7147174d81adfe971fe3d8fd0ba4ada48acf526c728e4a86f51c5d0621f211269521ea353cac4993d1dd3618f3d0c947aac930ee18e752ae7a9b3c831ca79ea4c7ea8e87aad2a15d1712a0debd4887b5687b2ad92771263da9d471f))))
(br 156
(br 139
(k 7 13 0x11e43a5ead2f49ba5efd085a8e8335d1f8192b3bd8621ca5599847ea162ac87b9887599370f9a5bbd8625e4ac7e06771224acef438fd90a5e2ad2b5310e51ca53d8912cc9b378955585ed152d12252d34c3130850f29110b9a8ef4dc3f47313a3a0cf619479123351750e0fa3ca55564b4fd2141e57a951fa47d7a913789164896a454aa3)
(br 133
(k 7 10 0x97c648ccdc3795624c4a9bc879ba5f131eb0f26e4a98e2acac9929b818539ec2058e9b89855d472f94f3d4986f1e43ca1d6640c558de529927710a43acd471f1139889332495284b6a7a4d57a919494d90848cd41e4f64392c3ca4c21d5a2557a813265aef)
(k 7 9 0x11f09ebbe4212aab8fc0c24450aae8f1313d12b13558bd4f5870f0a34f53b206ab8f88faac4f656c3878d7085418de2f4f34789be48192b35e1e07695c24ab1467ea4c4d8c917a9555c0e3e13d41b1c4f69a9497b370488c2c741a1c1d542184794aaae272f)))
(br 46
(br 158
(k 7 11 0x83a388fd1d57030c922677d1d570f0b38fa1e47c1ae6f20e27474990f61be48da2a06f6b906930c96baae261571f818d726e6bcd54715661b261f2f15a24c8cab44d94659b263e2cc519671f23294993378787ca530f242ad1299ba8e4a50e831294c53ac977c2c21c4d9e55a08747ace1e30cb31de9d26e9b6488aa36ef4ac638519b8931dcc79d94343c6506ff)
(br 126
(k 6 8 0x227374ad2f097d4555959af1915245c3cd1d069589345dae64c844bcff227473a8ff418830d2ab3e5af31)
(br 94
(k 5 7 0x13142529212257094184ad070906951ca61f351317788395a1e149849e55b15)
(br 86
(k 7 10 0x4ec44d0743d0f2f27620e5eff0872aa6252c5c4dd864c616485fe14a4998e5e41cff106519ec20c7f9ba0ec30839ba0e6ba4e762cc24b4b47b0c97a0ca38b90b16641bfc95a4af913744c83aecbd0f15)
(k 7 12 0x2151526a8aa421265242cff43c959af094ad7485925465fe4a5098b890a4aff0f977a26485137ac5e8e126438de5922e839583ba0c2333b45d06810fe4793b45d06c311e3b88f3bd862330b2123cd1d06870fe47cef3b91341aae1e20d1326e41d7483a276d10940d079d8872ae5e141a5a276d8b92f7fc959224251a267b0e22c83cc1d039da4c41aadae9d)))))
(br 167
(br 133
(k 7 12 0x4a97a4ed2e5290bbc84a422f652485314d4528df29b1a44849134be2a1ec6f156619d477a0e4347159296322964225e818a9472067aad25250c4653a4a57aa39a85597b3590935237479ec3c4bd219a95a20cc328c89c553a20f217e859a271f07b488ab4ebbe7ac9)
(k 7 13 0x43d074a835cfb0f51887a3e957c86bc250723f03978c908b20e534789aac4f429d4729878ad8d72f83b0c8aa4a18cab30cee0d70320c52c8335b0e5e13a41aac7b4d4598b320d47819bc94952a5035b0e0e536061bdfac9909030de834a87b28e649bcab12aa6a5a61898851ec4e92aab0ab84cd48995623e89a44126132b43d7a6f232948ad84a944890a7e95a2ac4d9066f4eb254717))
(br 178
(br 86
(k 6 9 0x11308ca4cc38392544c83b0e1f2f10e4650252c5c2a47932642154a58c82a94b191023cb265b0b02acf43cd163215487cbe4a2446512f5489b649d42ce0e8f9e642ff)
(br 94
(k 5 7 0x98c4d1f12b212268311777a0e25437a6e3e51e2691089a15f212a89cc53584851a3e83cd6530f)
(k 7 11 0x84b5cc9216465fe08724cb3290f22cc2522424ef20640d471f0f2494d70721697c4d920f24ecb29307989aac28cf655c5dae0c2a524a8ca0437902518f2c3035c1cef29d861926125e5923e899e5468712a3d4f2ab87a7485a2642c85c4d9222e97b5e3242c1eaa93ad1c55926d70aac920e51d0785a2e41cef7f863226874ec77a267564a4642fd)))
(br 35
(br 189
(k 7 11 0x11b44c438c39ec3c2f53b499571f064a8e3e3bd1f81a26242c38389eb0e1f2923e15628d271f848c3878494d6c3838359570713655c7e0643c35b249e9924f5ae9389cbc1e52661a1e495920489d58649c841ad216196725a382f4f2938fbfc27aad8c89328e3e1932d1932928f2177890b0cb383a270b)
(br 133
(k 5 8 0x3ca1d5b191471f2368a91f5265a20c9ec3cc99492932642ef09330d2256993072424f59313)
(k 7 12 0x10f46ca3c4c2f68e28e771f20e47d07206116d710aef898bd83d1d2647c13a711d47da3c4c4ac1d5628c4f61eef41d87291ae28d038f903129a9a4ca9926a38d6c383835b241f592a3aac4f59222d3f27b536ba4e272f24a0ad59a1d031673b043cf55b199b91b193217792130c49521a3a4e0e13d48a4e3eff)))
(k 7 11 0xab0be7794e35b0c8f9de930c651cff4392621c9337853b0c4ba4ceb2b14a10ec320e77aad3a14f355e92f187351663bd87479ec3c21dfe52926ad08ba3ea35591f44c1be272f49b5c08f619d43aa4c87a2e8992f4f5458fa1d5a12144d0e611e53ac9)))))))
(br 99
(br 86
(br 67
(k 6 9 0x11f07797c248a897c4d174554245d2f4f42ce8f158fbe4479599b92f8989109b8996639cb63e4543ccb5df0b0e649536598793b8494f29b20d42ff)
(k 7 11 0x48c4d91e8111ea511647d3613d8fa6c8b0d68f31c2c1e502424909664d9e51aff08bc952d4783fd03199e8529428b978a189bcc7f91e1fe48cff3cc0e7a40c83a3e77c2c549033cbfe427b084a0696a348b0fea189850c6497c24ba4248ca429692f42e3f592068591384d1c929ae7da2642dde17c7726c978fc8cf2ab))
(br 85
(br 121
(k 6 8 0x53c643f63225b2f84b5c3c92b0715d1af4955e5e2250912a21d13314967e1fd4d27f3d262fd508aecbc17e163fcfe5b13)
(br 107
(k 6 8 0x2933d08397bf4438f997c548fa4297c5c8f95d12b2d97c2408b38d765e2832f3c87b4ac1c978949fb4729d420da3c87f2f1f2ef49846c8c97a4c469fa7ca1e3f13)
(k 7 10 0x989f71709584a0621684a554e42dde425f623445a24a114c4a8fd55d425f1094aa9e2640d1727e779033bc44bf65f1341d1c7d884d741e6173d1123cbf63e25f571ed0b7790913653d0d2f14e2644d1712389bbc0f2933d4a1899df2f419131478183fc4d43174bc24c8750921468794ac7ccf39)))
(br 89
(k 5 7 0x45c4950eff08949843c5d0b5299c2362e24c877fa0c25b134687ea1d5246496c4d4af3)
(br 83
(k 6 9 0x77c2c42e5a24c757e89ca330b46c8446a462728d0de918587ea1655e46750abcb5df294982350a50d3de713109212ff42cea48d0b948919ee2e4f484a34348698cbf48486f34cb5e695)
(k 7 10 0x1ec8725e7fa4c47e168b89b21c9389ce483a2e25e9389b5c4648b8383fa4e26f310b3d897c550b44d0e22b2f44c89b044a89720e5e4bd5389c252610e24e26c11e69a097a4e067fcac49b5e7a1fe8ba0cf31ae419e68727622660cc4ea44cff48d06305ae44d1979a4dfaa9)))))
(br 107
(br 85
(br 81
(k 7 11 0x12f21f3b21ef50be4789acecee509177adbc22b2f2f91e4544550997a1e7725e8ba1ef52bd6c0ef099791522a8bbf5df4708ca4b09455139787dc8c43c4dde931fa8488d0f6950be89a2457cbe7d318a093b8a97c2a5fa84d2484c9484a54ee0fb411ec671123d51a4f8b891c3cfd0f24ebe5df1f)
(br 84
(k 7 11 0x4a48fc3d1311f948f524e5f092469d87797c554d22a87cf497a129d8398ee5d2626f5090744d2320f3f20e24b57456132f3bd261e5274f4918f38392f849de3e242797aa748f9218b88f93c8cd5c49d0434c565efd)
(k 7 13 0x1c489a1bbe3e49a1c4bd238f8ef499e441d099692f1cd238fa5449887a0c338de1bcef498898fc4c458da3388b37849d6c84c94ef104ef2f2e8a109da3e776483bc7df26122e41d139f92544e5e3d61e22f1329e3e7796443d062871577877a2e5b89a250e11743e62f90a2c923e47cee49c252a41ca0a322471f1de938a9f448d2f9283bcbd1796c2450642849de919418bbd4f29d)))
(br 83
(k 6 9 0x8fb05f31323f092128989fc4c5191f4ac24f644c4a9468fa7f0949c8c21d063047e9094ec4cf6424328d3352129aa467b51c5c5195f47e2646cafc4d1f0f637903177e88d08d1be5a8524e12f3)
(br 81
(br 73
(k 6 9 0x13749c40e5257de713084bce6e26f03426468f1f68a8c125a8aa4aad84845942468ca5f89cbc84a26276fd247093b9492565613da3ca4f381c7c8a92f48e26ef)
(k 7 10 0xc90fec10ee1948d3fa941e5f2849036490940c81c7d822321de3f0352bcc7793b3063e236899fc7e93748e071f79844e5a7e93744c5f56c7c1f27ec7d82ef1427a8f94245d5694a7f8b9ec20e5e4ee1e44c9d9ea21c5c2873720e770fb7887cecb9aa6294ada58ad9dc5cfe3ec97c244b5df1712f1fd4313a3864bf5090639bc4c7ea1f3b0a5968c97e95b171179bbce3e87))
(k 6 9 0x45d0310947a3e3ed0922a849229397909798812462ead23e3ed1515b0949892a128f10949a3e6f918819bc7e9f6878b84389397c248cbf5e6a9))))
(br 97
(br 119
(br 81
(k 6 10 0x1230cf291237d8a717a67093958a593a46ad7cc5448a72244871fdf619c92ab5f31712109da497b1503497b4b33a6f2d4889ec843ccb55b0b2163d62e4a5173f8f51f294af50e284f510a46af54f0f)
(k 7 12 0x872ba42d0796883a072d90a941fcf243ab425b299093f4b50ea71928aa1e4be2e324ad478f95382b4918590bac9e489085a1ebd2cca4456168b93587be4c943a741e43cc852625f0322a90c2c56c1d162451543d173f84ec854e2530743c64c5c8a90f2b45d9ec2d0ea9))
(k 7 10 0x17a832ba5e9474d67a51beca3a42b310e3c9095683c993210de6495b2f4e840d9294c842a4ea878a52a5222a43baad932f4bc1c3c9254255a24c908a6cde324246f1e64b032853a2a4b324232449a0d5217a8310ac9599e52eff09d8c84ea84f5878fd3d494953071522f53aff1ea5ec3e422048c95213f379ceb307152102a12f4f54ec3d0e48c4ea7a12b94a35427a82526f4690b2b5ec3d46a7))
(br 127
(k 6 9 0x2322f6361928d18c932f4f29714a498a91e4a74e8a91265e9e446b252f211f2449923241363ead3ca121fb1f15b1927e2b4f321034b24ba56cf5523cd8287)
(k 7 12 0x812f45e8bd326429e9bc7a8815e82349a4297b352048fb26768726a6490e4d4c990aac43a4221d219b864c5cf34864a092b262f214bc1c13b0f5585588d2f50f0f8584191b13069428424d26f46a8c21451cb28d51a1e2e20e8788d24e3f1321c0de6942885438bd25a6917b0f098c64df1f46a8de6a7))))))
(br 83
(br 81
(br 97
(k 7 11 0x26a918fd8a9190af2366a2bc8f40cde171708d9e8a10873ce7a94c64f5a99193d4408bd9acde2e454548a12f4cb46ca6570f04c86f11df32b1427cc8e2a256a13e62e284bd0852357b3d09d5095e4c57b298788ea4296d1c40d0c4b52256d2c8ea8e6f0f52726b23b431ec8c9a8af22ef52f6622f67a0d6af23abda1c3e16ef)
(br 133
(k 7 10 0x87a6443d1740a544393a3f50a3bc8ea6a9ca631740ad48788ea535523b431028e90687cc5de24cb58faf41fc969bc9ca3aaf23a2369e2755f1923af58b89906d43850cdd4b4084ea049937c7410e4b2066e204992748d37bce3e47c9e93a4c8f5469bc4f49a3d4da5e8f546a1e1eb3)
(br 121
(k 6 8 0x25a8d27a4f5425ec3c2a29e9a51a1bc878788d2645ae6e877ec7c204fe5a851d427f608c107b2056a0fe8159bf63ed7)
(k 7 11 0x17af97ec7c5e8af89bbc958de2f61e122959bc94933191674ad32fd43c5a832af4f6ef57843dde49b05af2314221d098f8a113548c9abf4f640c7d823f4950817ead49887f10eef948849fa8148c6f8faf55e17a7e90946cd43f9fa8105090abd0e69d3f83fc7dfa1ea8fc74fd5490943d1f469bd6717))))
(br 74
(br 99
(br 133
(k 7 11 0x45c3791b29113969fa9923eab2ba9e839a4655cc4579eb397e9d455a442868fc8cae3791f3d82863e9911eab91348e3e75498abcfcef12333c7d571d0811d4992b891c7cf647d56ad09ecdc44c1ebef3)
(k 7 12 0x1793abf489a7c89aac55947143a3c4e1283ca413f314e53d3a819e3a4fc7d5608d8fa4a8e9d45663eab08d50e272984c8c15a73839fa26c8faae2717096ca60e23a96d652984bcc50a7a13d3dccc305093a93273075264e66587523b4b4f4f7230a116e3a0b71d3aa4e3eff))
(k 7 12 0x12311d3f4ea93049c2513a393d43c1ec9394c26461de3f6267b1093e49996a3a47cf57e9ce2e4245086f24ca18fbf5e6d72261be4641c1d4b691bbc424c237c7d26bd28e1fa2f6131f15a5ec3e4647c8faf5e6246af15e5ecf5fecb))
(br 67
(br 87
(k 7 10 0x1131de549fb1f41c4860e272465f23e66b3d1074acdf2987b0c5a94b205862f4fd5985494b2989c5c4666e32ea6232b532e962569323ab38f89cc7459a870f0ef499671f0695a88356c667aff11609d4f632b52523a8c29eb05060ad8c8d2b523ec14988bcdc20686ef24307618a50619c96b1d23a5ec3d670b)
(br 101
(k 5 7 0x232b57ebcc6191f79c1c4e9190a1c2697150e6499e659c7d6aff)
(br 97
(k 7 9 0x11e810f98aa2e2929127ea38811be869d272c185bbc4651a0594ec667a4748d0efb291940a75422127cd0c95a7ac15e8a923b0b7ac3c9f92d4890f2326f4e89f08d5489390f4fe326f4eca44b52149ebe4b5de244ad9fc2eb307)
(k 7 13 0x50a3e89c5c5663ef307ec4e8e13b093f43dc4e2e1fb1f79b04858898e8ff49c47e2e799ff1927e7fa1e8fc2cda21f0b1c57a2848123a6ba25fa0d2bd1af1f4688910b32bf49484b8b9e63cd0f8583ce3e85a2529898ff1330b4a6b26d0ff13f1f42cc243c27eb3079490f9eaf582045c3e1643dfe8e9343cd0afd10b23ef3378b54988fd65fe6d10f8590f2a31f7991f7fa3552b3))))
(br 137
(br 53
(br 121
(k 6 9 0xa92744e9fc1bc4ea7e5265c1c46a7a4f484885969be9e2353d4fb1c16b5f9eb5c2867a16b3d65c3c27d962147f11b0f08d5487f4e9bd671f)
(k 7 13 0x31cbd83ab22cd4b291de4c8cb548a12f4cb7c8a13d4bd152cb948fd3bc2bdfa77be435cc72bd1f54a4e77ca527470549fa778f85e9edde1de7b0f6b56b83a93294c3d1f65c8c4e8c733a0e2cc59c1cde16a94abcf717049c763e252930deef6385096a3be46419ec4e62e839bc0eb3d8f94783a4d5f0b))
(br 32
(br 89
(k 6 11 0xf342c8522e4f5e6810f3409569d16a103194ea7c559078ba1613e8fa1e9d2a487a0c4a58e549bc5493a529fde68d08d2a6524753985854c7de693)
(k 7 11 0x9f106f3109134693990646aac20d3e10b3d3d89f49b044d81528591a84a52f4f63bcd70b59e9d5292168f8f977af526af13e13e274a93dc3c4991a4fc7e460b52767b0f16a4fc7de6cb147475261833d91850a4e1611b0b23a46a7c5291a23542939489f26c838b841d3c9ea7de62943a9063fa848ea5a7a8ad9ea4450d079f9191a450ca65a84a3556c7))
(k 7 12 0x2cc15f29549fa106af77a4c8e863bf4ef11a77ca68eab1062d441b1cde1428fb1cb528ec155c5c47d26305ae304af0752ae7a1329309f4491aab8fbf4989ae8f88faae87096390f1fb1f65c8c4189ec7d2607560a4c9ca7aa1aac33a5a60bbc2147549abd8e48433ce42263f1d59c2c24e9f53d0f94859d3d0f35e7a166a91fa2353db1ad4969fa9eb063ef3)))
(br 144
(br 53
(br 97
(k 7 10 0x42883b2cf546aa47e87fcf54265a44508adce52926522670ef31e2e4a44c86d236529183cb4779961e694a8483b2c8bbd55243c839ff5b1fe879fd324c559296329d2161df234adfe3f4831068f8b8990993fa329d2b61e25687ca437d1e0eaf)
(k 7 11 0x21ef311a4cbfcaf0ad3f62e144549d4b195f177f87324e1627aff79b1c54d3e1fa852948d27e2e234a51451722a5793a997f90f2328fa949315e998588d1a4469fa94a6447eca47d96a92943fd9632d324f94a9d79acc0d2f342e3e04ebccaa991e6698384ea64799a5fe45c85c1c4cbfd5ebd))
(k 7 11 0xc31197798f2323ef318717046d1a6588d54bcd663ccab5e88c91b6346c65a4465a36a961c3c1b4bd1ea8d6182854aa3b0e2e252b315acb0d2bd79c1c3cd1a4982665aef236a96195e1de8f99c2ad232d2bd8f0b))
(br 127
(k 6 9 0x8d27456b1c578f94653ac315acb15a0f940abc8cb2d3a5115e2b454c7450e3f0b638a91de95abc549f28ca758675166638b331e32f30af349f2bd)
(k 7 10 0xc323f4717b2324e30e8e13957bbc30dde7591893a471947de6fd1295982bcea94b043e4ea94b2e461029d2348c9527ca467512b5095e65ca586232a1102428814e8a3c7d1ab3252252b5349f28cb2de70f050b0c61abc59986f587893051d827549b1c275022d52646ace3e24c5a91a24ceac71222046f4e9294652d46b0ddf0b)))))))
(br 133
(br 99
(br 137
(br 73
(k 7 13 0x7d1095496a7715e6b15e10e895a9564f44d1953f16a329571f59855904f5295423049b1091f6aeab0d627b573eabceb3903ed356a15f3d5484553d779f429aae97a6d569106f9f9de194918f859cfcef29648c7cce3bed60ee9ec7c4f5394b556efabc744f5524a499598752524cacc9e9f55e12b3123a9ec7cb323a55e7a7d55b2451d661dc549ae5e152771423288b086a137ace7ef3)
(br 58
(k 7 11 0x13d64877b24875a92f1579ec7c8aa855a9b1074bcd648c55e7ac92ae5c4c99b891ce65e634dabc508a127a5dac8531ea5788a99d573cd425f13d2e88d284991c9de8e1dea123b1f25eaf9183ebf447d2a48cf592ab)
(k 7 11 0x474f32a41024c86b52cb4b628536ad0678e89b4888756abc0a19ca94ce14a8aa1d5a26e94a722049e92db29be7ea179acc23eadac89922aa10f32fa468e24496bcc8aab54aab11d244c94d899294408de2946f33c74284a52a4def3033a6e3e37b256648c9ea3a96bcc1f542911ea4753d8f83bd9c5f1de8b96b255689)))
(br 119
(br 86
(k 6 11 0x5589ebfd593c92a4f50f192caa68c29ec842773d9b9434f5571d10f1527a21e2a0878fd6454cf63a75)
(br 85
(k 6 10 0x8924c3e81b47997a6c7d4992d4742e8fb3d44a442473d94a424c62a2467b112508ac975234ad0e3a750919691d3c8990ba3aa7a9b27a7d9091d0ee50d132d1213a95749cf52ac9)
(k 7 11 0x25244cb51d07d23e42c909ec85154988d11b3d4884d92149cf59211e7317421c752188f3ca552107b4d91e174750ea7949cf63aa91161d5364554d0d73d4991945481c750eb509b9ee062643c88e916194d0d64a9232474390c74478c92d5364acf4ea08f8ea542d88e4c6472106b3e85d23d52252671d52a5acf526af)))
(br 131
(k 6 10 0x156578b356cb44995b1911e14a569751622a48975561e65d49856a2c2bce29335cbc5495e558a10a15584d59cb5e62bcab12249d25924b51511e579d55b210aea5aab648a92ade63cd5a95)
(br 143
(br 73
(k 6 11 0x59cb51d16b3d0997e91a9e890bf53d3a87aa6a90bf459cb53d6495b21d3d8e9342ad224b53d27a6b649c44f55e5584f4d6af2a4ab8e8abaac35abcea48cabaad9295)
(k 7 11 0x3253d225524dc95569ec4789135abc3b8879e8a92b6064745aa44c94491d1933d1fa8e8571ecc99eabc3267ab51219eab4ea9b286234873a8c944848992892464f592754d8c92b23f51d9193d649d52aab11a19cad43856d0d564dc2950e9e99c9eb2512b3))
(k 6 10 0x979fead15e3265ef512a3d65e8f12a2b495224753d875294ad618579e454a1c57a552615a649ec891d45a93d57a4d37370939f9fe2b4f323a21d3d79a4e6e079adc749eb25eab3)))))
(br 87
(br 131
(k 7 11 0x89cc52112f8a915989599689d2cc34af6424b43e93a2549d96c6497ca42e87fb0d3a2757b21aaa0ca9ac68992626a49ca50625a20e2b2f0faa38239de75aac8586227295aa442d6961d49d909134c5211528ccbe2a10eb330c30a4e5aad05d9684c62a9d22a4eb0c93978a9cc5294b62612624c7b0faab4e97c5693f7e9d642c9)
(br 119
(br 73
(k 6 8 0x1132aa8fcf44c6262f4ab9e8c91ac4720ccf4708f11d4623e4a51daa99c55506479ecdc4dd1e3582ab3d9ba3d0687)
(br 78
(k 7 11 0x25546790f228cb291a8eab043cd523949477ca0c4c5f244c2b502a321e32b525a90823906a191e791ae7a2044191ea19750e2847d23c3c8fa5f1ad46c30ab2867b1871790831986559e41ee8e6b9e95727f1d4b626c9)
(k 7 11 0x40cc328d43232968c38a86330cbd9e92a50cc343856a1d47370ab96a42122ab89906089a7b398eaf54606b48cf4a1c84474fa56a8d8747090a3d864e6262732d15ac321e55906bd51c5c5e8ad136bd8a8aca1c98c4d21a693130d212724e56b138e891254475868f0ad4792b370771ad224ad1c35a266188f41a1e7a75)))
(br 143
(br 89
(k 6 9 0x15a81294bd14209aad04d32af5468708ca04ba5a92d4f49956a1e2ae672af0f37a749b95948513309472275713b3c90e5ecde7a93)
(k 7 10 0x1370c64d8d61e46b156953bc8c4a91e2748f3d84bd92774f5365251735c0c3f8992849d3d8d645d3626c7ca529d07ba3af47ea7a1ed3ac93bc4c8e8a52b59228e770818e95a55c5d7a17a264ab98cab649dc1ae8e324bd9bc0c24593174ea8c12a6b23c9e26c1565e97e7b139f89b04d25672968bd9e9ae0693))
(br 137
(k 5 8 0x1470bb1d142174815e8a1252a559ce48e91d4a48ecc56a475664c5929d23a2ac6f1424da069a75)
(k 7 11 0x3fd0f430a31033d21e1eb313a56856d3c4d487d3e9690a756717043c7566262a32634f8bbd4918ad819464984ec3c274f251c7412cf2ad61875474ad4d91d14624c9d43ad43fd3d1dd173c89d43b0d064b53d0879eab44e9467fc745190e28d3b0f59843b0c8e90e4e5095ea0c474c9618c94d8bd17a4e8ea5d41c5deb37)))))
(br 97
(br 119
(k 7 11 0x6b22ea90913262eab11545e5e3cab41ad4a5688ca528acbca1a0f2125ea1893abcf5527712264a425582853a7956a3c274aca8e2f66a915582ccf49325a9ea755a0ba7524c49c5422e7a9154a1c4a53a15abd3f8bd224ad1824dd4a3049d9aa3e2e26ea3a24ad2f4a58a14a4519b8a18ba3cce1648f1264e9f448a24568bd244ad4e91343438a3aae17b754b66f1d0bd91a6e44a441433749ab4eea3)
(k 5 9 0x1e66e9d0a4cb5212acad30428642324ad97a751f07))
(k 5 7 0x324f315a874844e887a764247c25cdd0f0fead23254a0d0eff))))
(br 138
(br 73
(br 107
(k 7 11 0x838a992a272f0a928cef1f0979470991a26839137eabc4edf6899f244ca39189b212a997ab4175139789b3f4a4a125d8f9de1f289a955e12f7eabc3b94d89c2552c720e3e507a383f43ecf63ef941e76b3)
(br 99
(k 7 12 0x7cc7cff0b511f57aa5ff3d256779961571f3bc20dfa4d8f977ad48f91d47aa455895a53515a952a12e8ef1de3bd1684ad452abc838649b612a935cbc528ab1feb3458ef41c47552fd57c8441d3e779f28e8af47cef91857bf457bbe8e42496a327e9deab29aa907d2a4997eabe5f13)
(br 87
(k 7 10 0x8ca8c97a8e9193e59bf43266a8c9491fb3d9587ea326b26d3e0ff4759be48c963319362324f4784dad49f8f84392f1f23a56cdc47c8566ff147918ab48d3711f48d7b3d083a3c4df21f2bd21d217fbbc77a4227c9b8efa3c85fe1933515b19192a9bf65f07)
(br 119
(k 7 9 0x28e7fcf4839f32f1fe97a1c3e4fa0f3071374acfaf9978ff04bd8d22f99eaf47d921132877f897a7a7d10e917cab44854a21d5a14a56cbd3a4c4a11fe21df73d07720e621dc8750cbd5249c91a4e9bbe443a4651c7ccf64e0671e63b759bbed46c3)
(k 6 10 0x9d59a7c27d672115249cad2a44d57a4255a9765cbc47854c860e4f5f641c24e7d1f33d4faf43f51926d0eb5075195524650ead6589723a0c69d2f53e7915a8723a2b51627d1d4ec8566ff)))))
(br 63
(br 97
(k 7 11 0x2862eabc878ad0f2af21ea39ba3c8791743c4f55eff92acc27c9787875265270af2ccf3377fb2c658cb7f98e31c2b4a965bfe7a51bec286ad147177c8a92b44c68e8e95acb25ebd0a59e66eaf7f8ad15a54cf47ca3a56a6e2b62ea37d88bd2d4326e2668ecb262a1af61eef)
(br 89
(k 7 12 0x24e14af98fa0ead1f283c3c7ca1e83b5c2bd461b45d5491f41d4ac920e41c6591f44df28715e5093b2921e83af68e43c28df2d741e769f23e2869787a0eab0de55857c1d3e15e54c946495307438fd1ae2bd93079086490f92abc528a8ced0ed723e7d90692a7d47170c912e65a7cc61969f5e8ad32492d0ccb438ad2f441ccb56a1c275969f15252b2642ff)
(br 99
(k 6 9 0xbb3d19689c24658ffa19060fd97a7e26af0fb3bd0e28ea923e7db24ba25f4789aac7d899a86877c9218b877a3e65be45288364c1e5e1dc45a84a1abc43887a1b2c4ca0dfe25e9f25ea3aae26ad)
(k 7 11 0x14717056c5c9f5182ad0687d0e0e20c43e8e43e2ea37789f10fa19fb2f055ca5df478988fa1e8387720e6b21c5d7fd0c50dfe22e5d27e0e831176b89f1fb178fa8d92af0ef2b497abd0e1471f0a3a754689c3c1fb4789c1c1d65e9d90e1472f64864c7477be68ead12f28dde1df2f51d3583af53e27c3ec834fab410ead9b93721e8618c9f41abdfecb))))
(br 78
(br 107
(k 7 11 0x9b0a315c7e953473b88926c91a26519de3eab106156a322e837e92345d36af24607eabd069f0af41aae5e11264bf444bbc97a6d0e23e20d5e9f15e3be3eab898ef204325fb3b10e45c872acef1f11740abc43a8546b512924251c5c7c8518fdfb3b4f90f20c94a2445cdea39e556b3)
(br 87
(br 143
(k 6 10 0x2ad2f3fc5586494d194bcd626cbd12f4fb2cf3230aba38fd9789f1dcef91c4c7f93d3f49dc653eb31de3f5199d8775591926efd9789b3f519156ef918849929b3bca4bf62ea3)
(br 53
(k 7 10 0x89aa49dc6443d13a38f9129a3c3d8651e46ef41c2a49b1fa4da8e562a47ec860e48449491cadf287a8ddf1713632e3226b21839194c5434f5deff21e26e4a30c618fd41a4b1795887c65964662613e258c683163418a987b0e0f2f)
(k 7 11 0x4be2e45cab44c41cbe0e5d0fd3be2ea32567fa263252b8392945cff26ef977a1c0eeff1fe23e5f0711e418a932643172e8ab1671719627d0659bfcf23bc7e9361f48177c5d475b04da8e564856644c1f53e61b2e1e26c3c90ecb1253cacdfe1867f87991cf5137795c1ecaba196615697c1dfa2267720cc30f2cb0f2b3548870fa3b98643a8c7b0f250d0e4ad173fd13b8a0c518949650e3caaddf47)))
(br 97
(k 7 10 0x17b2b3ec4197a3ec794b81ae4e54a329f65c3c32d3e1e48f17a65a7e5f0711d20d66284cb478b320c41af449d0751cf249d0735b2d3eff10a5e835a0c48df6796582ea851e17a814d45e8ab4bd4265d1d0eef)
(k 7 12 0x87aac5e89da3e9923e42ff1f6879fe1c4f95263e4860e3e5252425197c242ff43eb6559c494c4e4e20e5263eab7e828d079dc3c9e9219dbfe329f1de4bcef438ef10e2a68e64cbc939df230799a9358392f48ddebd26aa3acd3e23c918ef418835e92127a7959a7c425193256a56a1dfecb))))
(br 89
(k 6 10 0x25c45e5647d138e88fa1d1364b1c1c4a98787e8fd639528721ea38b91f4f437a8f1355b5c3f5469f13e25cb52a50eff)
(k 7 12 0x9ecec83cb497a7a3f6271f25ca30ff4384265e8710943aac9ba26549de1431d156ef7da12276872ac5250264c5dfaa36bad4359094383ed1f43c7427dff3d227095491f494ef1ae7d9de23a3bdae3f593438fa1c50a1247c93cbcef96c4d56c71f683892b1d4a43d46244a514252a8dde32c7d9de28d971d0cb8785d7fcf552c3)))))
(br 78
(br 143
(br 87
(br 81
(k 7 12 0x35c2ce5281a1221e89a7df24a5033e5de3e5fb470cb9aa324661246dfb3b09b8184faf49b84a322043baf448b25fb2f0819ecbd4da322ac3baf4a5779fb2306497b513f9098c87b122649bd367794752464c84475022f4f264d45fb17)
(br 158
(k 6 9 0xf948c5596650c1e5de7b1de4fb2e470f0ef4a47ebe68e3f65e3f4ef4dc1edded791c4c153293e4aba38932ae5e464548f2cb1debd91c0c26d7a6483c8f64650f0365831a4c65a7c38af566ff)
(k 7 13 0x13b2ac59a062ae271d04dc0d572f20659bfc14d5644cf7231262a5435686b5e90309f4ac8d962768b9fe795992caca5218cb39a8b307b21e3acb8c8256470f126ff28e2ae5256646495ff0322e1ee8f13779842f64640c81c848b88e992a3d0ca3bbcfd165585ded791c4cf6485474bc51d2f64c0c7ea2e3f68f130ef2f4f2184794ac8d5620f3b09f90a27173fd6677)))
(br 107
(k 7 11 0x27679a2ea322e9b079a26775483bc253622f490fa3bc4dfa126fd2470f112438fa488f71377aac425264a6468b8a13e5e648c932953e02ec5d233d8fd4ad034987ea32779750ea151b043987b8992f206f31e6874d87ea4a77a1c939de7ec4d563bc79c0c8c992fd09b92c2546b507f949079d91320f3b4f87c9e47cc4d562826f4851328e2e40c3f6b224ca52e93f210be1fe6ea32869eaaea0c4de6b3)
(k 7 11 0x11d55879799173ce42970ad3cc569e52e119564baf315a9790bfc9aa329087ec5c3f4f25fa4887c747fcf43f5197fa1f21388ff27a43d47351ff2792896c5c79c9cfd89a7c1272f166f30accf44ac74b379c3d2e15a971fa930bd81a1dde07959a3c465093256a4649b56a1dfe21ef348c44ca387c74ff09ed64f2123339e52abd20e8e92741de67facd3ecb)))
(br 148
(br 107
(k 7 10 0x4ed524d9de77226839de931364190740cd63be2651abc25e937da12819130a5899dc838a989a4d3e1748790f77c0c9307f3d8879750e40d26a151b0438a0e41d0f9d89b5088ba466b2331328d5e22e8709b35abc4d91aa381ad443c55927079089f518af3cc87aac3b95e9f1078c89f93907afa4e26b3)
(br 87
(k 7 12 0x51c4ba6e5346b55455d0ca1a3c0c1ed211872f0c94da8e6e495099583fa8d6652dde1926b1f4a114a4face27170cb0d72b9a897b2c25e9ed5cd72b19659c4d524bd171578ea7b5b0f67f8c9132db35227250c92acc3abcf455a461ad929a86b44c55a8e8e5f77c3c4990e1874315649986ef0c387cd64207da086f95d44534eb434665e1bc59a948c9de9324a77b2487a86126832ad0f77d1e2707)
(k 7 11 0x518c997bec496969094789acc26a64a1ca37d87d851e2757429135ea7d663ccc31570ff350ff47598a3bed135ea7d970f17a49d354f95f4bc7a8f55497a90a7c5588354a1d8613e6b44d670721e43d170de90c1c499923d881b25560b2a15ea1c4764e8b843964284dea399e0627c871ac7f1434787a8d86ef)))
(br 107
(k 6 9 0x10324c44d269f0679f93eab1263cd1743835a26933d44651341a953ec108781ad444d5646d1741c7cc4d3eb3)
(k 7 12 0x44c46642214bd0bef589acc2f42f4bec397832481bce4220e5ec34792115a3e91e35890d04bd41cbcb315a5e893a32ad2f5e6cb4fc1c9582f6429f8388540ca14785ec7449a0641cba23a794b9254fc8566ff1264f90e4bc875a91d5e90323aff45c648c92e8c9908a140c48e067956a3c5ea32465214be2e22e2d9072183a7c127238bd49cb71d81a0e1f2ad142bd8ba1d86ef))))
(br 73
(br 143
(br 99
(br 127
(k 6 9 0x18c7512f92a123e8a94849546d743393e484eafd0753ca4a77852d0eb565830abc659271dceaa94ac7407f1d3c96a598ae8f2952d55f3d)
(br 126
(k 6 9 0x951de4a8ab898b57cd1d3b13d9d8ea2853b1d5821524acf55e1ac770ceef44d6a137831df0309eabc4d572f27a3bccb3c8752ad2a2733d2649ca3a64aae2723)
(k 7 13 0x11a9ebe459a3a1432d0b52a4ea1fca950cf4f9055a5513548b52addf1da392515255cf41955e4755255a56464f4a28979ec74359594b51d4d86b46d7c579563a92d64854a563b5111d5496aef97c0c90854956306ba8d0d657877255572d97c1c96855a563a0958ec641479ba32256a32f8eaa4ee44c5a9255755226cd755cbd1b09)))
(br 87
(k 7 10 0x324b3254598ff4ac7464ab43fddebd16628e839e435cf2c14abf45692a9a83fd2b1d2b6324752317aff0bd28aaec768f13779849a8ad8c8919294768f0377877cdc3c879608fb4735dfaa3152778569399b9af231532f1df478185f44c6ba56c1324a39932312af97e89b3bc56acc9a8f977af5ff3d)
(k 7 11 0x1250e292bcc7e8618e91d2695a2ca4f8ad8da5e422d427cad8da5e7aff23a27687568872f5fa09697a56bce42212ad97a5e0e0ce9f2b4a91634250eb57fb2c54896c0d095184d9fa44cc677a4484aa43f4eea3558839fb211fb3d27a44907426523f47ec851379aa56627a4f5e70325a849fa3f6269f13ba584dde7039e87e8b6f389acc4adfa2a4fd0fda3a848d81a8d82d7)))
(br 131
(k 7 12 0xc72325eabc2bcba3697a870c735d1a14ac777a4e15657cb6332f13549c2858e45bbc27d42a96182eb1d560fea10fe8b2a5664dc1f68eef578b31354898659a7caf5ec84af9525984b53ec16b89f12d8ccbcef639190bda3bbd5f13)
(br 119
(k 6 10 0x9eaa447496aad8e242a523a368d6a915b21c47458cea36189528c4a97b3d097958d7156419f68e9bc855f0303e8855ed1cd7578978a196aac2ac9c8ba83a3abd8f13)
(k 7 11 0x26c4f63aa9466562848f2cd219b84acdc95cbe1211d98966af0c14fc9c848c1424d63052d93a332f89b1c9f92d978474a3cf55251b044fe3290acc90a32af8189baa45495e9528c579532f84884aa48c952c72cc09bd5d1aa32a65e1d496a7a5d25aaba353ec12be26d7))))
(br 89
(k 7 11 0x1ae64a8eab23a9f23a234a9a391d3f67625a8ed44a93f62e871ae52ca5bf47ecde2e2067eb5de61fc8d3f53ea3027697659830f4f892c3d560c94bc3de6164f33249f7fcf4648509325299cc98b8fd11d54aac7ebcdae12dafa34fd2d6a3b053f13)
(br 99
(k 7 10 0x22611a8ea9440c8e9fb174db2419cc94dbfd0eb511d1ff3d3d91d424a507318c7b8ebfd0e47497a7b2312365c4d3ea90a5326062472d3f51d3c94748e7a1924ccbb071432e87791c2450cfd648c94d8752443bb25df03978a9244a52132312d47606c94a95d4f4fd1de8ba3aa3974a511d35c917793927dfb2303ca7eef8ea5a7eb2626ab)
(k 7 11 0x10f1e6fd21e779fb4b4f44f5fb131fa9ea5c1b5faa30f348d3627c13f6b969357ec5c9b840d7c81cddfaf311a43dde7993f2351b047ea7a42464bf53d4387ed24ef27a8e9fb1355877a071d4248e94940992fd51ad43cd2e3bc4dbfd0ecb)))))))))))
(br 126
(br 100
(br 123
(br 87
(br 145
(k 7 13 0x2c47584cdc2e509499175194d4ed090c71741cac84a2231c7f98c779b85193228d3e6b25627c9dcacd6935cc7c9aa7a0ee859689ea9a4c9ec35a8e932985198c28e6aa689122e7a7b27a3aa4cd228c256831ac774e9424c9ec1dd0a2ec6b3ea7c17cfa264d693a2c4c8882749ca64aa7b22688a4ca64d53d0919ec8496a7b11348850972ac4420c7d23d621ec7550ce68aef)
(br 155
(k 5 9 0x11b1af1322b3b0770ef15519154183ea0c8f47c4ae2ad749cbc8fbfc35e270b)
(br 175
(k 6 8 0x9196a671735c20ca4a4e3630c9ea0e2eef0ff3d87fd0cc64bd3d6191104f9ae5eb94986327d1751c7c6b906499357c822e7b212865dcb616142a320e2f13)
(br 150
(k 7 12 0x9309338824c9ab92168bb14d6217433b90b44517509bc97a169d89f09a5898a9ecad132822698a58bd62e83113358ee0ff17b991744d073913a4c91f44d22b991322f1f37862a4489a7506bb061cbe3e8da221ea8330e2e97)
(k 7 11 0xcb3bc0be1dd072f83c84b986d1f23be221d6428524288aa5064452f1b0878882d9114b9c67624cc31869797865b0dff1f0a32129ca0e5630c978f890a6a9ca0ddf1722e10649c6c26b490a999cf50717778ff14613a6292c6341c5e561266188741c860e10f471964e54641c5e2741)))))
(br 93
(br 79
(k 6 9 0x22e45c9991cac30c995c8afa8d4312235b0e931f2561ad87070afd16120851de8b498b91f8882e54961c7c2fc465efb11a3b87d11a6b2468b9de8b13)
(k 7 12 0xde979fe9d26495a0e41d133e8778fa4c7da260eea3222c31861dd471711796a6ef38f8cb47dfe1863cd3a518d71f12141c1c20e2e24ca388bee5e870ff32e5630e0e246799ac79b2c28e7630e5e918a38b9e6778fa5c95a0e8f90e2567da8c4248195909445f693979fe243078589347c2bc2447d264adff3b13a7523e99919e6146872a66f0a365bd44b52379c7c3abee2e8f))
(br 97
(k 7 11 0x11f2e246cfe9788ad0c90a932f35a0e779f69106b11796a46778f881244272858b9fdf6a3149097ad83aa5c9dd2e927712ecb8f84f90e0ee5094d2e41cbe0e2220d25f8b9fc938a489d41c465e4e450d249ea6a718fa1c38835cbe921ea84cbd069f7d89e9237ac45dea9)
(br 99
(k 7 13 0x9345424cfa4bcd741a7c508752149b906445de9d4788397d130851f5093d6567da0e48d1789a0d3e23c3ce5683a268309d9f6429c93b21e22ef49ac425ef54190b3cc34c8c8ba467304f90f3b97a468ba0d1e22a20e132b243070e31f44c9189e9a622ef22a959133be428fb5d26a9)
(k 7 10 0x4ba4c8abe447e771110618c9da0e22b52127990921c44c44c7d0f112268fbcd6a4447dcbc446766523e7c87dabe8988a7c89a3ef35ca8c23e4ad53479be2e1de871178fa8c7f9e60dea92567da8e2e8f2220bf1f23e879d88fa8e2e47de6975a93b23e873cc438fb47e2ea31de8f90e7f9e6274a906f959ea4e5f6a38ba3d62cb)))))
(br 88
(br 99
(br 119
(k 6 8 0x97a1c4bbfd47088d0d237fa2c818977f9470af2751f1f919ec40cfa47d121fd2106fa1c451347d42ab12f48eaa4ed1e465232333b3e850c4c4ecd650c468e10e55cbc55c8c2bd1e35cee3e93)
(br 65
(k 7 9 0x8192f41d267a984fb12f14357ce511b6c543cc49955909844bedb11958508a13d53e6122e43957118989faac7aa7df747085599233cc9dc5e6e46d112469d9e7179593b44488a77177d9233cc4f95f170ea4589d1848550cbe2610b1707597c45eb3d)
(br 137
(k 5 7 0x57a3e2bd428712f5088557a2c1432f47cd64bc7d59a4c48c47cfaab2f9174bcd69f)
(br 155
(k 5 7 0x2ac930a155bec318af23e63918bb42de649a3c2151f4b90b1413e9fd421b4389f526b3)
(k 7 11 0x8bc64919e63fcf359cac2cc2ce7a8f8b88f91beca9c1c8592f53d6621288a5c932a28aa3e5645d2f42d15839237d8b312e498f347cacfb12e49c1c599271fbf9c4112ab0be2a942970d6938384491d50aadf610e2167fa2c852fa8497a9e10e4d8fa4c53e2e979fe216327a90913b4e5fe5f25e8b9fe558fa5d664bc598b331c5d0b22e95bcd1f5b)))))
(br 87
(br 131
(k 6 8 0x54eab1d1174bcb445d1e1fe8bcdec2106bb2a4ad92fa1a5eab2122e7f84baac5ca0ca9a4e5f191561f526154909f42ae8ef5b48559072f106ff25897142cb276930fa47aaea741)
(br 139
(br 81
(k 6 8 0x95a3e2722e6a31f8aa067909b20cd6455395086b0c637a6e3e2d51e810831bcd626e634782a9bc899969b98d4285)
(k 7 12 0x2266b12eef091bbd568f2569b89747c4bbbc558c73799863236810679b9de7d0ef558c68f91a060f3392728189a6c318de15340e6e47e46632066f3e88ca728113d31a153e27ca14386347b2c959ea286262ab2b1355b68f1324699bd6221f46d21572214429f4959337789d27ca1898fc2757648c9f5496418d0a88bd67a83))
(br 119
(k 7 11 0x2769710e1b52e4b27299889aae8f5323621e5615649d7e3e20644d033d88749d7c0ba36d043ec86265563eaba3c4423c67498930a99eaacae139289ec298f6aba388ccf51f27a2427b81b141d4799e87b8faad2f231211424bce4f627b1912f113a835a5e761219bc0c4f6228ca0d0eff)
(k 7 11 0x4d87f41cdc439154f66ecb0579b88f04f8f66b9d8ea834b828606cb23251e228343cac13723319261464d94448d36750b9206674daae8e24c7fb2c9188a89f3d2e5569b0f64984f558338af2342cc68f9b89b23c5591f3727a889c42466342ae52e56d1312f4ecff9ba3c7fb2d0f1f))))
(br 101
(k 7 11 0x811f42a8fa85256898c23c87ad05094288fa267d4ed1420d3a42c643e9524e83ea1442c662f0708ea3240e3eb54d895a0c799194de069b4e93d22a26f534fc548734ec5e7b191671f478a0966465071721d3eff07d2750e106ff1524ec5d1e0ff3b222874988ba148c927a2883438aa24f113ea753eef)
(br 93
(k 7 11 0x11f2b47cfb2124651f2aacc408fab91024291fb3c4c47c2e63eb38b90324c49ace5e4ec49cbd0b15717478338b32aa12711eb130fab94fc1c23e6e12f03215661069d27c359669723e562160e3cc8f09b819033ccb907e26accaa0eab384a5c45d3b59a7c4d8f347a763eff)
(k 7 11 0xf547c7d2668513395a3e9708faac8fcec2146d968853d4a8cae122076d4dcab2f1ea848e650499cdcab1711f96aa223e37a162eb94bc1c8fa3283a6e1b44d2150e236a12430344507038d46065091b4250b190e28c84d9b84d5c88ea7a4d3c8aaae636214b94dc18a5f2e50b5584c7d2eff)))))
(br 93
(br 87
(br 137
(k 6 7 0x4c99c559dca3a1c27c5ca4cab97a17070de2153d4f87d21c754c93d3152226c8310e772821bea6919ad3b17)
(br 67
(k 6 9 0x13725e598c347caccb25e658cb20c4cace6e27a832ce56ff09ba44ee265664dd1e658619dcb30ff4ec963bd64afa6e8c9233d38c7c8e8ab56ccb0774e9228322f379086b2ac545673720e5f07)
(k 7 10 0x30c4fc8c95859a5e3eff11e214a92749165c5c1564e99c4f986559de3e27c4e922ab83859c5c30e2f2b0de132b348d3e61c7c6193f0735cbc11e97958634ec7511e999b83e8ea9b172b323ccb8b91726e75172ab12e3b84e9225d8bd6e3e1d4479061d4d69d0fa992fe45c753ba444dd224cae60f21)))
(br 99
(br 137
(k 6 11 0x933cc4d8549dc8326cb22ac9d3e84c95566141379069d26cd72f1379789921d2624d571f10e2aa5e558674bd3647cfa9f)
(k 7 10 0x23c5593f0713e55c7c4c8831d5521e656d868f0c383a0d3b2110647d5241cadc7d3a1667a89f23e567dc5ca4c7e7a2d4a911e9d26c9f18683979ac20e5e3fd2fad8799072fa19177a897acc8f3d66e061cf62e8f3fc5a8aa222834ea132f95847c5df62d4a1a752720659cdc49a0623d86264fb2129759d6c9aa7a2a8992d6a216b5196893849c63e87))
(br 127
(k 7 10 0x10727c4c9521bc674bd3a0678fae4cb4f846923094bc842762e8392b20e33c7ccb4f879c7c6713b95a0e8fc2440e568395b3ce3e9d4b9ac216b6136425668540e6e24e9ba75964ec20d3b1140c40d3acb95859a14cb838714dc9b0cb4ec0c13b219b89b9969d8cbcc08ccdeb255a88971973784ace3e87)
(br 131
(k 7 11 0x47c1971f8bc8440c8304d24ea228289968b584acd0e35cbc9d8ab8b861957172925c92d55c2e42166872ac43a4c20d3ac397a3c52e9265a4289859d24cb0fa4897265c848c957138b8478d61f65d1aceec325a0ab51a485d5cacc9344e5e9f)
(k 7 11 0x4acfb47c3ed1f3d4cf3d1f62134d5463e2a31f3ed872f1660f5a8acc3d6a28f95847b0c3e92f2aacc1ac772a922a38f8b199c9d0913b9eb517dd24599ea2249ebd6563d5f619c2e9872f12321077409224ca8e3eb91660fa4893a6b9ea420ee9109d2c8c22047da3e892ad144693b1951b2c659663595610a448fb110cef51dc4eb2e8e19d232ae3e0774ebe67b13)))))
(br 98
(br 87
(br 84
(k 7 10 0x1ff1f2167f82ece62f3d28211f9bd1612186559262cd0f1f9c83bb0c23e77619068712ea4917419ae332f11f48a3a1af2b10e3bc7c4995707ad92b35d06276ff1feaaabb0910e914766e3fc43a2e9105d3bc75df210d7978d785a4620c8b5589b0de838b9174bd0f13)
(br 72
(k 7 9 0x8323ec324c8ba565060e6b22a20c77b0e2f3d1ae17e3e8393b45e6e48c40ceaff45ddf2113d1d65e1af5f85a461069ccf62f1309dcdcc66b817c831ae9e44e726f8ba8c9789bc850a3bc834ba2a44d2f1371ac83959de89c5e7287)
(k 7 11 0x44c32ce52110620e6f35a4220c8b898835189720e8fc547791789ce50e551469084e62f3d4bc28e2f13a2889ce5ea8522e91917a09131247fa2f818c887565819095b20c9790e4ad473725a45e8b13848839de8722e47521839de53e3e792568f92177c8d2e59c505518e97430c93978a330c838bd3c8fa27238a9491562ae5e8bc4c4d8ee8b9aea3079ac9134ae3a41d3744c773ec86069d)))
(br 89
(k 5 7 0x13722e97843c5c3f90949cbe6e97084a151f4392146c3b90a4863e794252eff)
(br 85
(k 7 11 0x1f4711de5e9708f9e532439164ebbc90a5e41d1b0ef3cc7d1246c7ac5d1315f2fa271f07997a3e992b6a3a3e51c3bcbc3bc7caaa15193749d170f393cfc22cde498ab9851525cef2f24e8b915524ef1f23a1ee42ef4e845cdd2745c83a168ba3c4ee2e44e3b3f0ee46c328d28b509094fc8b499097acbc20e2e13949c4e3aef079498519e64f43c7d52d7)
(k 6 9 0x12f4bc1c9c8779090eef04d10e838b91f859e621c6f06f9bbcc930de1bc9e839791f13b32a4c89a3e1ac8497d1349cbc51d0f171198fbcd46d7))))
(br 133
(br 107
(k 7 10 0x11349aa427a755aa6c0df2f44d4226e37c4d321d56a474f522c4f4de9bc6c1d6969bc2552b327a4b6421e51e13b2112254bd65e13a894844e53d52d1218e3f499e63e09190cf52d25b2f1262253d488774ec7e26ab0ea1ad260938f9e4172938f9ae7a40cb30be5ca4c156834e8ea49c1e421233d077418f69d2429aa5a9e89bd262a5483eaac999ca4e26af)
(br 99
(k 7 11 0x15337037a343ad265eb3166246754d8895589b2bcb313aab90849a6c478754daa41d53626d26af1324985f1ec4493d36ab1364c9562ac991c526b33c89b24c4d95f1c526b32e624ebeaf12627696a935c7c549665585992661cb65e2bc49932b32ae430713624d5252c1d5326f25e935988b1423ea744bcfa0fe3e930be1565e126618f92d27a25562649b22c55a744dd6635a4d5f13)
(k 7 13 0x848f2b31870727a1344b6069d06b49835ce6064dd661569d1379c9d4ee4b43ace62f2f04eaacee157035c87723c4ea8cb98bc845993fa38ee8b8ab24ca32ce6f3d8f9471529d2424de724de7a7513b178992d25b1303aa14a9aac860eaf)))
(br 138
(br 87
(br 78
(k 7 11 0x23c9b47d0711195a0c2ea833706b2ac6441e3a41c21c939bc7d2321142478d66b923167a895190cde3ea32321232fa6e6595e8a23c6b35c9bc7d233d1ae9b93790a8247ca3b5df246426a7b4197a4713)
(k 7 10 0xb920e5e9bbfc2ad179b8912e6422e5190b9559662ad473797851ae42ea467b1f0ff45e6e4dcb90de4fa0c5c906ab97c1c95890a5eb39b8b3898a08b98ccbe0e44448c84a30ea5a93748cf497a467cc4c3c859ced0a4bccab98f84be768527a97a26a909f26f2b97a45ae93))
(br 107
(k 7 11 0x439269d08797a2e20e9b9079da1cfe49812e7997a4d52b3043c5d3621d4613651c5c9f4ead4978978799da4d4624c8fa2249a8cb54fae427d4683a26978a8cbd3d1231312e7915fa8a8e3e23c518f93cc7c518f245cbd261172ea84a3a7c28c5d5091349cbc14749449133bc7d3aab)
(k 7 11 0x2cc4eb2c2925ca8cfefb097599562cc51ae4fe4ec7c13e47a74549732f618a911d3c91d9091d2e4a89565e9759c1c4f847d3a875a84bc1cb96193d0aa5c887549fd66ff1fe3790e23e4be6e873f9261512aa1c5b51397a4d323ec89c7c4591f4982aa1cfea15588710e9b2ac89a4d6a13641cbd135484f52f27d0e89d14a4c748ead49793d8f8fb077a1a271f43aad3ac7)))
(br 143
(br 78
(br 87
(k 7 10 0x12651d7c1e4fa1deb6899bc7fcdc1aca38c91384c8c1de5e1ac3e9e67a18c9f50c93196c390a5c7fa3a5562248d133b9459eaa457e5e28c919233d9de5a0ab8ea2e91a8e322443b89b9bcbc4d8ee65bfe4303)
(k 7 11 0x91a3c930a5bfd0e499233da6cc30f34d87b51881a1c4ba067b13d4bd133e92b43a4d8e3fc8f09340cf343a5d96b513e5084d92f48cee2fd5ca1a0648d039b9ec26c771f6af13638774cc9323290bcc3ba8ca58f993953136b8444f27d2261dc88a3a9b2227d3cd5c43a4e81a448898691a06899eddeab))
(br 73
(br 87
(k 6 9 0x11e6d2267d07197a425183e8cb2f5cd444dc96519230ab266a212e852aecb2f5c93489a4644d214665e15590a26a9889d45593b3c86bced0a44d224651348d115a891a6f3b11948cd6389d5533d)
(k 7 10 0xb32accb1095484252e712e5672f091cf56a10e3caa586ef25a1c4f28484dceb095488493b3ccf2971092f8f3264a8d7ccaa35c85c9127910e3caa421c5f44e7e77a4427e6d449132e4eea355b5caf8e246c719d94b2935f4dc4c9127144e5e1af2f4851308732a85561d443a273f2231b0e21c5133ac255226c6b1091fa1c9e91d2075997bbc4b65e91c4d6ac7))
(k 7 12 0x12ecb057e229f45c57d3725e72f36ba8c1fe8710e40e2ec71038b93d565e6d74d9172be25e92f351ad42652e142c72a2154a12ae4d96a5d0e0f29718e4ba1e76061214554fa8c4d903272992850ec7015656879684d32c9dae4f2978b85663697798c72364bd3d3ca5dfeb304f1279692713e7a44e729125a524f9444f2970f21dcaa474da7c8a13e5179c825cf35f88a8dae2068744c8e9e58eab)))
(k 7 11 0x43bbc8188ba0d3ed719627e0e464a177b0c27daeab23290a2648ea644e221fe91bbd1735e7a1de7d28418e0e779e495a0e4853d779ad2e4851311997850c1c35b5ccb90d4d11123779ae8bcf55244c7fc8490d4c89c4606af))))))))
(br 125
(br 103
(br 136
(br 88
(br 93
(k 5 8 0x81a3e97a1c848ea970be8fb1c2548f9188397bdca0a720cb23e47414e4eb17)
(k 7 11 0xf29b25c559363dd094bce407954a6d0e2548f6384e94745a544aace2560640dde754bc74464aac253a4649523d8e25a849ef3910928634bde47550f64b5553687b35879424c21175934d1d2e830b51173f98eab89857e7aa0a9f2318e4752e7bd0c7bcccc622e4bc64ab18e4ba54e613a8713b1716af70268e32f439729711ea1b1d069f))
(br 84
(k 7 11 0x24c9721c3b926c10694a92e48d36c709d9789da392e44c26cea12d3a956394747cc30933aad50f1d05f3c90a25cc721c30cca5abde6230d234cc5ac4e1247c2768e63c4c61cbc61a1e3a2243ca5c3c8caf75ca7c2768e9798e8b90e48c4990eb57baec4b93e2250e1ccab21d1e0ca9f24d824cd2f5d83c92aab24d72d7)
(br 90
(k 7 13 0x790f28f041a4d124e5093a87b3885c8d248c751ece21d47baaa0c919233aaec3190699b5dee1f4424f79da5e8311f51e6620e5e25e8335e768943a5c5242265f558e9092931d2124483ebbcf35541897c2440d0e895da74205063e86122643a049987b9e9c6321061f626810438e733a4aaa718493910632aab091493294baac742acd78a9f4f2455729f)
(k 7 10 0x42422cca4e90a21d2e8929620c4197c4192ac328a4a9cd3a20c891ea954b9e41252a2d2a4a24899237ba5f0925e2562f194eaec4ba2a5d8950ca892ec1f5ee4a844d9c8b4ecf2974fae4898c740cf2226891e5722eca390363947225771310640d8e794e83cbd4ab8e296aec22e8f9e5eac710628f03638c755c895da752aab))))
(br 142
(br 88
(k 7 10 0x13a548693d5564d9095dcdc5490332e729ac5c658bb3192f4dc9ba5f351065d997472585dc7c5d9973737a1c1ea9f264fa176ab27d121ec459bd2a4b4f51324ec0d063d50320691c7d1ec726e8f89cc7d2f8184b1cc8309520e7303a38a998c7340cde12c7a8795e98c4a9cc839a85b233033d44ca12bd232849a64697)
(br 90
(k 7 10 0xe241a7c9306932d03a39261526112675226b28707121d2e25c81a1c38a7d761dd0313a5d5589f1dc6913ebd40d061f4890ee4fa06830548b27520679ac912ef49cbc4e89d558ac9dca4af53e2929cd1c4389e5bca93bcdd2713)
(br 84
(k 7 10 0x5d05da4d55190bb30c9b889a4a4e12425166518a37a1c609478d92681996276331309d3051ba493b4dc49cbd31aa89d8ca54226921d68235c8fa6c3ba06971ae5266e4386b90f2f45a7693628a3c0c9c8ea9dc7d8e24c24c87979dc49a558679)
(k 7 10 0x9d1941271f51e96126a3d262a7914920cf24bd1226b495652a97097c4d3219c974a89f1bca0a1c89a6497c2497c653abb13a2758a608c12445da069d2e8a0b046092d47ca3c0d8e9918291079a4a329d89891ab2971191e52ec315127444cb6929c8abc7e32bb119919494e519898819eb470f23dc7d37acb1d2aab))))
(br 145
(br 93
(k 7 10 0xa92324dc4b9ae132f25a1de5e27d962c6969639ca64a0a74cf130ce96881d448b8ab369332d9c86399c59e3ec12ae9d8ca5426c84a0c8f9b841b2ca8a3e2e20c41a3d8e2742157241cb5094bac49c84ace62e8a849d7c7aa0e12f7)
(br 156
(k 6 10 0x9f264d6225514a917455ee9717219d2a226b9488990ee81a558eab0412e43ba467e4592f848937baa465a0656556106ab898338eeab27c9797ad44f92e12f2f2d841a550a11ec71069781996b1)
(k 7 11 0xb120665aa486cc4899523dcb144e63091153c8c72067aa5d621630d988b52ac4bac61243440d8e5c8c725d6a32d63190c725d6309aaa0c54937172f744e62152f784a448ca1263865c662e425ee45c8fb1c2e5ea5ebdec61ea791064c9153caf4a92c42c61b31096a628397c268e9f)))
(br 139
(br 154
(k 6 9 0x12a7b9628309f5895620cab265765485aa7cab2a496956bba489b25e338b53d9969f0eeab9cc4c1e491a484aa65760834e922792729555897a7d720ee65a4552c3)
(k 7 10 0x4f441cdc25d6a35c4b94781a455618747172814f86f27a7bd1c48a05772d1ee25ebb2c50204cbdd765588358cb68f410a94f85dcb4de2e4d711f978b12565abb40c642c53616a775593e0f27baa42452a2649189aac4bac4de042bdd2eb90835d90320d2eb107320d3eb54084aa268d20655ad413f631e9e44a9725a93d559031728358cb68f39))
(br 140
(k 6 9 0xee9f2cebb152d70774fa722b255ad49d0eea96b974618b59c9ae17c58937671871f13a775da049c8b94b8a9d5d76304bb2e5ae93)
(k 7 11 0xbb24c3b832d253ec3156156772d6875d83b8ceab091248ea2e6a2979cc0c4b93e2144daf5ae2ac4f8bd6ba6e6605497d6a097aca25515ca443dc975c89b2e57a9f498ab1093aa5c96a3e51c5490af7a4a7d871b1825485c9525aa4c2e50a54a6c2d4ee40cceaba38b90f2a913e1dd56b59c8bd2143baac5c98259552936b9492829d13f314e48f89f5e89f499492ac468ca933bc2454d0e6b85f40cb57713))))))
(br 107
(br 93
(k 7 11 0xa3444afa22ab27a8984690ea33f8ab1d51f17146378bd45c379031909dabc4c20d36518a9bdd53114389d4d5092121a48ba2689424ef2d2a24d46f44a12bd089968999d61311558968cb1d2560f48da9c444ad3a51c6413b6f3bc4d272f)
(br 98
(k 6 8 0x12f08ccbd0e2332f49aa44ed0e0f2ef23289cbd26a326e93a2644dde18e37c4ca3a8e2e12f1903baa4ba9b232232a0a76266f0ee7a97a2a49749c265eab)
(k 7 12 0x16a525092131d5ea7c4bc97c257aab1134e845d0e9d5481ec77a1c9d51c5c778ef88aac9da7d6a13aab0933ca269f5e80f2813f8ab27c7f88926a35cc5427699b048da669dad49dae48da66bd4f85256a5c97b1b1064989da4d46152a4a129f5a953224935c850d129b03cd252e935ec465ef7)))
(br 99
(br 145
(k 7 12 0x13e12e39a549f55c7c2ad2a27e269d0254f71f4d85094741cfc44e72ef1393ac7d56c51564f83b8ceab08f8f9969f4aaec3bc3a9326fa38ef0953dc7d2e1ec41a3a6f0ea31c7d1e27e40ca10f747778731ee3e751479f8a1d1dde83558832a28f5d91b32c285564a99747196bb1971f4fac44d86f3bc0d26f41a3d620ea7b1068f5491f23d7651441b0421506264e65da553ef7)
(br 139
(br 123
(k 5 8 0xe641a7c1069b27e92b5149958a491ef527e6aa90c34389926aa93793e47aec5895339)
(k 7 12 0x4448ca933d09fa4c4c8e8b344cea4f8b52ac43acc4d90e4f957139c8b3139439395593f1388a245096a5493a2843493ab59ec544d90e1bc25e3e875984e60747139a3c4d56c5034d451e09940a22b330e3e30d2a1bc4e9d49ad467a1fc329571f1969f89aec2a2bb9a844bd503156a132e8e2ee3212e50a0441d1ca38798fc740e641d1e7e51cf27d9c88f272752ec7aa7c34855cf29fa373d7aa0e22b1))
(k 7 12 0x2be6f226acbbd56c513958c541deab89825a9540eb289aad8a27d760fe40ddeab27d63470cb599134f8b305892b39a3c0c19e7313558bb2a4a12742129f2ac9d5da55871f0ab77841a7c46e26475deaba39768a865acc89a7c13b3aa1cb159844ad43aa34a189aac1649f4e976c38f8a991fafa769f30def11)))
(br 123
(br 97
(k 7 11 0x48a844c848d174bc7c6f22eef48a8c84a6225e9721e7222e38a5c874889a84ea1e232f22221c7f9ac5c4bc8d06a91178f91f0835493b1126a88c5e5e22f2f2468bc7d2ebb01e465a4c263e4c45c89d1d553498d8bd4544ecbd5c8af946512f52a2a50709918992a45cce42168e0f2bd2a66b498b89512abb0a11c6920859e9414ecbd06a91174ed49268798aae48497225e79a4af6229f)
(k 7 10 0x6f1fcefa3a4c9c9064b8911633951c5c424c18bda994354d0f11979111331f2123a9328f9191f1466f25e2c6ada8d138fa1c28d02264de48cea8f8b95f47c399398995151c5c1d6264a9721c488ae49528a4a97ebe47d150959cc4d3323091c7e1228e2e1536d25491aa65f22eb903a98e862f6a74988cbd3ebb))
(br 119
(k 7 9 0x8a93a871479e90e9313a49893518499471f147154faf45192624ca3147154fae48ea4ea39470ff1d4987520e2e475174388ca1d270792a31951c5d3eb114610e795482ae32752448c95293a7d3a2a4ba85cc5cfea322e1528745e9620ca99ea762a244ab22e8ea8c21c9d8eaa58ac3)
(br 131
(br 151
(k 7 12 0x47427e3333019d1225ca93aa1c15479305124ea7e9212e9f5cc7c4b82553e974e84ac258ac30899a8938f844d242ac6415689a48c324e325f9689316a30e2f351665ac7c2cd032aac6a221c9905f8fd25194e8b32acc31664ad629384881aac2e93ac320619512934792d23e8cccca8a3e2f4b51769247d72b323e26b2d0ef1fa8b0c544c6255493a884a665f5ea4d3ebb)
(k 7 9 0x212875985d93a9561c7c5897661a3c21d66275862ce2a51c2cec38f909a3a557623eb3152cb58a7c61843c75664ec9f8c84f90eb38a98a26a8facc27e5a9aa32955d84653e47d354bacc27c8fa0aed6317))
(br 93
(k 7 13 0xa34bc96b2d152928ca731f1154c952899961724752b2d9c891c7e3227a8aa042265a4eac69e9632c6a38acd4b1a7296d1e936711f222c1978bd44489ac71f3389d6592446489264ce5248fc653a25582750bd47d328c848e331f2f4f54a8b5cf495040975664d5872f1124c902a3a484ca8cb14bcf55c8b9464631136b1622e696b325b53119afc8d9751)
(k 7 10 0xa3272608173392aa8c889e52eb30a323e9246428e565ed256612f49464a965a744e8fe4389d1fd4620cb910614679a4a758628c9d65c544e8f5444b94b8f52225cc54fe4e5190f24bae63e0f215632a32a596b1))))))))
(br 90
(br 103
(br 137
(br 124
(k 7 12 0x29c831065914655a2451881539042ad12419541dca7a18af35a44244a3a4d5e3cc83519562ad3e7d10a5d927a3cc42ac9f99a721f66a20c9f1069d0eeab98d2c4bde7191499a8a798885a087b28c435313aa4c22a7b5792683a38ab9c841a8c6090663a9de737)
(br 58
(br 73
(k 7 10 0x15391d1c63cbc4f67223b37a4c7c29ebe1533f1533da3857d764626f4913f20937a49dc5258e839788915e5907746d52658ecc451e62798af426470d05931e8242457ce6463dc8788887272c72720e469a4cde3a4653918e7bd25e67d)
(k 7 12 0x1dc464ee525069d23246606505231ed22af11a15ed748aac8ca829c84de624de92d74e61649ca913d98d2c98a4ed74e62215232e7289196918e893a967320cc77989f94cab1cc45d96469ac4e6867995e8391a9c4091d1f6222931d446962bc98a3a4f5653ec463203f2a8fa4257a4553957a0e469f))
(br 47
(br 145
(k 5 8 0x24e449534111254cc51914d988bb96c241f63a4dd47418930fa9f2455f39)
(k 7 12 0x91122af12f579644e52221c83518915591511155a5f3949d3e7909f4292646922a913a4450320d4631d1749cd7539273dd2613188d1d2f45d2707988b5d568913e558812446ba152715739538afa8cafa9c53a4c49d7649c4f6baad1222e79d3c2adaf2f41cb411b174be728e9e625f5f54daf190f31ed3a0d73da455e5389d23457a4556149429f435e928ea24215398ba0d460fb1d3cd2737))
(br 179
(k 7 12 0x7743a74a087220d154eabc2bdae19c4eabd063baac4388715e81418d7204419968744a8c65852e6311263232825064691a3883464ab9c92d0ce5192d3dc5c10f2d44c45ae2440f61d25a263a23465a1cc779a9c2227d6b8af15e7d3587310a7b539114bc8a93b1d22aaf3b8732143ca12bd22a1e4819ca324553991abc9984e903311f69621a7910e7d9cc444292f35eca7bcb5069f)
(br 36
(k 7 9 0xf335c3d8bb3b83baed0e4454941a7429caf9c8ab2bc8b9e6a7a48ab2bc8ba9e829114f9692d4f62210657c8c41cb67220c6b4347d222d7a091d47c7d25e6b28e88b5e929f23a205ae1e481225260e68aa0c4be6284a04854f91f4c4d74e84ed246bce5310ab44d05237d)
(k 6 8 0x27420cd7468d748aac279ee2258e274ee9323a475066b94b0d73c8e283848f7122d75ca7c3892223572244d251cf34753914b27b5d12a7))))))
(br 119
(br 142
(k 7 11 0x4dca9a66a1c9c58d3349c7c47c0c2f4874b83ca0d3e2928192c4191f11115479065d5584b98f31525370f24e8fb1949cbc40c93206833c859206499e4693e86bc4469206870ce48e628fa6e9344a8c46d123e8751c4791f6861a43ec7c32cea349123ecc646116a9aa8cb19759197399b91f4442a51ecb1064cd3b47c0e32b1)
(br 107
(k 6 7 0x28c9c8bda0c5447d47191564bd062146951c5c3dd034b8a19e55612f2f4187d20444aac8fa1d4711)
(br 65
(k 7 11 0x69aa96313f4b7bcbc4493d554f214f3d9cc8c998f94e65e12231d434dcfb3991c54349f228cab4f67220455a44359a44b93e55946349f69317079102552a299cc4b2a06499f67240c4e962388b23c8933e93f34c8cac8cb9185949cceab19)
(k 7 11 0x91a9c88aac4c62a4bd2388a4c2a8f20fb1525f194588cc8ca71239ea5e932be47d171e4891f692a333ce41564bcbc19635d5526f78d89729c3c8d2ab8b89cc8c4b94e55d2d2f12349bde2a9123e52d4397a461eef90b998c8e362a5392731f0e651d262e27a79073a1a473114b7c9233c9f43dd3d408fa4f5153cae62245c2b2732dccca314697a4c3c8a75894635c8e329f))))
(br 143
(br 81
(k 6 10 0x1492922a27b18c1c97e6e297491033744b5c2b7272fa6e8f2c69184992333a244e5092c9f63a22e81a24a4a72849f576cb10244834a263a0818c93de622e8d21c22f199da05aea7)
(br 88
(k 5 7 0x25c2ecabad8bb3ce6e8f1312a51ecb07529833ce444c748ca7ce6465e6a7)
(br 67
(k 6 10 0x9711349206cb13e6b9e6a713a444814f9266587324c9f35cf3538cb4bc642ecd7318ff9992f32d2659d3f79cdc499031cdae18c7340c9347881927492067135835e867324d4e18c31a7e9340d974b)
(k 7 9 0x2234340cf31e69315e0af8a922b94b8a94653953c8c578b932d2624488b5d565248ca46b94f865a4c19d1e6baac358919ace248c35c45729fa59e414d1e081d5cba7715719cba8f5589b9724deb67749891a7c819e691a5c2f84f99c975ca4cd72f))))
(br 140
(br 107
(k 5 8 0x4188120d4628de614ca3057a8d028397dac25d2d40de63ce5f590a3218df11)
(k 7 10 0x28c7f851abe47390a3b38ca3ec74518934b52ef30712e64e63838973273fe0648cff3b87fa467723a79a4e6e8f22e22e7fa0eaa1fe8d1fe59e46819c8ff28c2bceab18e840b1c872344366e8b26e9379a9c24ef34783cce4bb3ce7a23a23de72708f4e8f353bfd0e29c99a467988b1e552444419e681bfc8b8752ac8d3a8f5888324e2062ebb47546cb))
(br 134
(br 107
(k 5 7 0x27c27ca3a365a6b21c173119990679bdc96834cb440abe2e04d44d048310234a9e22a3)
(k 7 12 0x20696a46832e42c4f728d76798ab21cf71091a52eb10f92a3091a62e2f46991a8d073722e79888ae46991927439271132d48c49d234e51246d3748d533125a91c2422e464b523419e6695881a62e27a469a646833cd46a705c9532349d1721c799e85d917419e6977b8919e6a721254a3d6222e424fabb22e1a50991a0d46cb))
(k 5 7 0x41a671149c1729ba2dee14988a25471b10e9784eabdef0b))))))
(br 123
(br 107
(k 7 10 0x2e65a9f2121de41947418a8a325c5192e549de838886312ea3262173318aa22834fcbc5d93613abb29c41a6cde263154b51147896a14a4c555f0b09f8984bc7c53834a15464fc4e5a27e4fc4c549125e84b8de8996c368228e13e8589cb612f3)
(br 93
(k 7 12 0x3cc8592779841a8296c362e45c8ba9ebe6f098a5b71859e61472b8ba468f14995a0e28e8bcad07b8a7c98a4e9b84197a3e47c9528365c3424d1e4199698c2656ff13e32d264254914996c4e2e2e4cb7f82e2b5c5cd2123177ccb5e612e6b06f1ecd2a791c7c4c62a1c5370c67992657d3eb9063a19e7498f82f97241a4e0f2f)
(br 101
(k 7 10 0x1133bc77c443be368aa3e88888a4c8fa2a9122a8343cec4d4ef41857a0c41bbc57c4e8e20d2725c319074b1353e86320d234195c5c15e6323e934891741854a1a52e129310aaf22e504a5be61a84a0e56ff13547a1223d354b45354137909479417fcae1a2be5f26a969be261f24bcb63ef3)
(br 99
(k 7 11 0x2469b13189891a631577a4c91884a1c29ca998a92849d5272b23e29d2629e4689a7c98a22438ef4467613e852a421d127cc541535543c465e4adfe1117798c9e92b989d6464b4a4a132b25633c4e2e832368481bc839bc6d2b10b2d8689693e830509bcd2505493ea4e26f3)
(k 7 12 0x9f25e91a0c4c5f2750934188326d3e08334d242452b49ae67a10d4ac3f147172626341c256244531524988a6abb3786be499c24ea850918da2245e9211f97a7c8fa1a88a4d7243424d3f1f03d91ea9d461a0c6830ea9354e372b7c92312345d064bd3f2d84a5c2452f3c9f23fd2f1727cd1c9d97997cae6e2e4506268f95195be64715)))))
(br 88
(br 99
(br 140
(k 7 12 0x1a49308f3fd3acb246157231572f3fd17418a7107134f88ba3c47b2d761065399632d1f231275390647d6450a7665bfde73d0ef20d261de7d918877fc548bab2888737f87799653ced2632c55a9e471f)
(br 132
(k 4 6 0x32c9b90d538932be274742c556231f)
(br 156
(k 7 12 0x435130f24495f1f126538a94787519d2d4184bd179ea0c671d4855790485a5e7fa4622c7f8a785a4667af92324697c4d06106811d4918ea5957cc49b84b89c7433847e76932268fa7cf232c4fc4c8abbd1620c9f1655e7d)
(k 7 13 0x7d44448d1b3e94740e3a42c29d96ff11d43a4cab9883a9065dd7c4992e8723e77aae2240c7d22695c4424649d7d3b21e5610f2f3fc2ae2747419131ff075dcc6d28910620d1d3cd4e22686a0c8f3c8a7086c468e8323ebb3cc2ac75135923a065d1e37591123cc768211241c6e62a9))))
(br 87
(br 156
(k 7 11 0x9ba6c2f66e83232a7232cb232465964666e12f4dcdccb0d699a0c8ca9e5627c28f673ea6ca714781a8627170ab2f88bc8e269b831c5c8726c45e46a365845cce811d54f1f09bd6c35c0c2cc65020837f964ea1fe8b964fa3fc508fa41a1d471ff37156a3c8c55c5cf2ef)
(k 6 9 0xfb1523a10d41a3b033cd648ba563bc834f84091d3888334d452e11799c7606257233fe2b1925628c51a9e8e20d3e45ca9c1c86896a0e0f4747d2f09))
(br 101
(k 7 9 0x4e51981937465e69b2123c937348a18ca4c9e8a94261a263150bb2aa633d8c8f340e3e8f1279190320c937f8a94e48ec662e45c4ad07112b31d111476b681ce428e2e7fc650eef11f9d833af426cde75919394244790f198b88e91d8cd0c2f48795a4c958bd8ec8dfe48c156468f21a8cbfc564558cc7de6a7)
(k 6 10 0x11f137130679593a2132b4b89706949a068f90323ef39ba1d361094292681cacadc7c4289dcad26276073747bfc418ff42484a252e24d3e4650940c2fa4d1f07))))
(br 93
(br 137
(k 7 12 0x15b59c5c3d88b8ea6f21e1645d1d1ee464b5e645c7755c7c8b86f799261061dc8343a749b075988f91d56693046cc4ee418faab9784d93b0b14b43a4c29d1a49aae3ec7152558bd40d3a272a49ec538f62750f0b147638a38baae3e2742f4774ea1c438c7418de13b414b4eeab97b5c25a6bafa46122a711a775581f6231741e329f)
(br 81
(k 7 10 0x2f50b2567b0818ca16870818cbcc21469aaa325461a05586a328147837d6c46887292a89550319212524f996837a349ea06a2698f823e7740ae53f17059cde5e106870f62050f1f1028f8b845d11448fa3bc7d56d7)
(br 67
(br 151
(k 7 9 0xa189344566c710656d3759bfc223036388f21247a0c84acdff2b0f38c8b312659b1eb62ccf320659b1e9240c9323c7fa6c27951425feb39bc7ca088124c69a4952156320ee83296a8ace1307054e6e9b25cc64dc2265a84a5ca95985266a84c1d1944506d7)
(k 7 11 0x892329d10b47cdc2ad2b05540c651e4ad3f1722e0e64450681c5d1ed726a4993f070819e6694e66e45cafa77118c88196653c2cf3103859e73727679c66b22768b8a788ccc9321214e814462e152d785ace971f1091a5039b8a71e6cb2c683053997519892b47d31849a69623f3b0a9b2c69a8cdc4d94e1029d6596341d2c4d9034790647c349033721cf632ff))
(k 6 9 0xd70759191979c7c48de63d8489727b47875247513782e623194fc5c2ae0e1731f0b959c1d3e1dcb323c9ba6c55a0d8e26c37a7447906ab6b8379e6c735c45cbd95879d2479ae63e83a7cd72f))))
(br 83
(br 81
(k 7 11 0x9186f1ec938e885a46bd33c7cef09ea048d8c81a50937b2c42abe562568c9bc2e4698a82c9ec6942abd0621c9d224899095263e8ca063b1727a11a6f1728ca063ef30818c8889031f22a42abc2e90a8fa22285194250252cef4fcd2878b825cf64391940c7de6d7)
(br 137
(br 121
(k 5 8 0x1374b42852d6b837acc464de34b1e9e45cafb5d3f3d12da49234b6731f)
(k 7 13 0x1131d08988b5c8e82cabd4b4dcea2bd7a0bda0b5d3e2bcd7438891a435d12a5c45574702be7a752ad8e7784faf49e93d98a72752ae3f231967795e35d3e3d89f55896a3b6126e2e65b490f655ce63e444a4d1c2acce292692e4f6d707b6b957399ec5c8e9394758e1574715739091224cb1d8f813d0e45c33accde3dc7dae51d1d0f6d707b6bce55f0b))
(br 67
(k 7 11 0x10b1668c9222ad3e4cc7327685acdae0aab34b493c65e71f081858818ba222066e15483244f311f85a2e42c5588b5d125488bb5c9bbccd235c6b85559c5c4f93741bfc5663e7fbce333d039c7e768b8737f91f45cff488ff7988ec2c232618e9192aa13170558ea124fc7d661844cd1f1704255927ace3f0b3cdaf4b)
(k 6 10 0xb38cc7cd74fcec139579d63e1d5df231ae1d63f0b11199966466471723213b198b86924f196b9230b3acc663ef3))))
(br 133
(br 107
(k 7 10 0x71a5a6e8f0de22d0e2228fa1c449bd421bd3ab325e25e262758fa1c4c53a3a9be961494c4ea5d13a3a9be6e9b23e478de88847c444b50e0ef4723f59444f26f448a4c7c3b9098f9bd3aab0918993aaf)
(k 7 12 0x1d49d24e931d0834750eff04299c918f913838a4c0d3a23e4e65e23f399ecdc3b91547424d6655ce66f133aabc3cd6613a4999c1c42ad6649d2696758fa0e4e4f30759c9398e9e6791032b2b33a8b38e9e6879b93d1573122b4913635abc4593649824e92755588113655a467557ce44e942548872ac196629ca925654d0cb5d26f493aa4e3e272919d49d57c744595626f2f49bce26c7))
(br 78
(br 138
(k 6 9 0x21d965588763a2445c8eaae6e3bcc727e974925677a2647d3744d22f918e1e45957863c8e571900ee8797a2e89a091352c489461e4a3a5c5e9220632d7)
(k 7 11 0x22e83888c5e269f1decb10e2b28ea22793e48ba5645e3b1981abc0f38c9ac2f696790c22f4e7134f879226bd2bd5645d1317b094650343b5c7f92e12f4944d3e46484a32ff22e24e461598ca1dfe8f0753cd0e976588723a245f28cc0d5e4c53d12643cac439133ec7489a7d8e29689946978519ec738bd2452e2e97c24147174bcf3408f3acc65af1f))
(br 73
(br 143
(k 7 12 0x27d721e6879bbfc04898c26c8933a132ba5a1dfe28c91cf5decb15b97891ce4f989a225191944ca392e43bbc9ccde7a08f97a464b8919b98cab5cabc10e35ce4ce5252325e1de8f373a93e0ce3acf44d8fa2929c8b27d2a2a4c75121d6b32f779474f47f8ea87658565498ecdc7ca3a9bd1c2bcea4f8446baacde5618ec8e26c7)
(k 6 9 0x44c5ccbc20e324de7a11941e968765bfc7fa46ef1194be6e48c4c68f137788ccbe0eaf27a0ea43cac8d95e831423590eef979474744e63a8b0753e4b234abe26c7))
(k 7 11 0x3fc21dfecb12f3fd0ec701e4de9b0f6a38b84d8ef51c5c445462cca3a8cbd0e22eef0989bd7b2f11b77c4556d70ff3ca2651840cf37fa6ca34389da1cf34b840a1c3cd0eff5984ba04ff0ff4d9ec1e4c1889fe1fea133a1c3047988a46ab63810288a8440ab288a5d0eb313d8b95979a229b0f626e814389b9ec8179a8c3c85f12da4cd54613925e5a45e12871e4de88aadaf1f)))))))))
(br 85
(br 145
(br 119
(br 103
(br 72
(k 4 8 0x1030939a65a7aa3e81b04484ba3d52a25cf2b9)
(k 7 12 0x1e58e9507d3158e99146458891e52eb10956388f5891f62aa4908609124c9214c55277978c722c7aa226f1824e95277a18a931426d5247d034bac4819431e63ec78e8b114162aa49f9163151f3cb1e727522e40ca7233154e8994642649e13cef47608454d288d0c2762281cbd8e8303ec54a74e95225d722248324e79106a36081c47d4593a25cf3110f24bbd5629f))
(k 7 12 0x24427506c70af0f224eaa836381ecea40c0d34350c4506c7a3ac415d2253831cfaaf18e9329e7231d134f44593a5e8832755f43041b1cafa1a26a1a38af2f4b14dd138ec544de2a31c3cabe8e13d57c5d134745798f473a8a3abc8a913a39415543ca5b399eb1d06c50b15787d1e58e2744ba8e17a952c672af0a91e62204ed55523cc463a0af3f0f6af0f6799cb1cea07b58abd3e1f2a72bd231f))
(br 143
(br 83
(k 6 11 0x4491ac713246aec46a741cd76910c34b89ebe509488731dc9f52c349f28ccf48cd9c968cf135d87314c4f9ec8ca122ecd24c99d8e950891d58eb1)
(br 99
(k 6 10 0x9c9dc8e81ecea9b9c9e4b108495f393a854a1275314578e867425762749f0f6754da5484a624242f9e449abc5092a4c99e720891e6229b13a448ea778e8775d846d5c44a6d3f13)
(k 7 11 0x11317619c974f44ac44b94d8c523ab11620c53cce4914a9d41c50345d2abb4780f254c752ac527412faed0d134aaeceeaf22e25c9f0951e572914d93f17648c5c588bb4a8915c99c3ca12389724aa5d1e274a92e48e8b94f9e4609731312e549675d8af2ecca19c46492a8aec4e95e75aba54eecf)))
(br 137
(br 103
(k 7 11 0x96a247d0c7112c1276224555e8323a4b43b906af9c8831de8e224968912755e8311197a8e77988c71dc419392ecef673e86395e836292420d3a1ea7d282895188ba0d5e6388322444c347d5d88b98e836297c254bb136a930498a7622274c12edea0266bb3997b1c1dd7624c95244999ccdd1709d1e5063389b274950fa9929d1d5e75)
(k 6 10 0x27c62833a7a835dabc8598a8e90d31454a72a1a389e8bec57990b18a98a2213d434712a3e87d41aee5e27e9789b47483a3c448ea853e0979d6730b273150ee2c4c541d1d5ec7))
(k 7 11 0x9ca3a4fcfd4ec711e31d06539272ec20d722c54f47868971115cc9d477ab3c47841ac44e43ba7a51d1d06c52ed5e27a834fc499772f0ea51c9341abd8e23c8308ab1cbb419dc5d8832ee1a932ae8a9224e4bb43506af2621e42ee1a992e64220e7228f2f17721176b184bd59f37))))
(br 140
(br 136
(k 7 11 0x1772f11353bbc20c9f539771735c2ec5da9e2e6bccc0ba9f2ec4d9d438b5d5218e611e45d9c52a49c8f29c4d8714ac4c3a93e41bbd6223a49d77131554194b2c53eef4eb3c5789512a53ac457ae4ce14ea118e951d4338f653a746394e77ac63a0e2951863b9669d13677966b112a6093aa74f851987171865192a7709d4aa9d7624c53a84498f251ae5af1f)
(br 73
(k 7 11 0x41cef18e4b9df3923e89a0ebb226274ba468c52e4b34b91522ab977b5c5d8cf3bc5ca8c9dab2438ef2e5463be5f1f19e97c4daef9113639ae14e25eb6c58386ba6e97c4d9e1ae67cc459a5ca78f8cf77c744b820ebf371664c6272f639274bc59c7daef3)
(br 55
(k 7 12 0x4fd5b83a4ec5206cf081b3d6224e51d7c3c91e1d52acfac9032cca30a34e8a74ab0ed71f051c7d3e5d843c7c67c4daef9176629ae9389513ad78fbcc8f94e35d9e30431672af13e6b99e53a7441aecaa305de2ec81b14b34b85dcdc56d5367c844e58b13bec5c6395e20e6babe2a1e641b1c83abc2bb5d8a0c3579df1d3cc588b34ea7c4b93ad78f8af47c89b5d772f)
(br 46
(k 7 10 0xaf0af1de72cf11f4e9621867767a7c8f99e1063ba758ad70ef578aab3d0629cb11decf4f8c5275af1704ec5d4e6bbcc2bc28c7d3a5885493ad716247d2f44d5281abd8b1d0b11de89b3d1f4f8c52668fa75ae18e610ea2bcd762aa46790399833d2a7b0c2a78fa742548f8f8c733e06b18e8d747de759)
(k 6 10 0x35c6b98ea7314bb0f227cbb4ab3c29d3a4ac7c2c4cf4f8c56b88f226775dcbc4cccf9695e8188f254a78fc749784aa9e3ef3)))))
(br 155
(br 107
(br 73
(k 6 11 0x3ca2b271460f251cedf231cef2ce5e2cde71f2ba86a7a4795e152f38f8b34565f0b02e62aaf458979bd8e504848ce4595e650dea129c8d988a31465798cb30f21e5f250b1c7f13)
(br 55
(k 7 10 0x4bd2119e8591f42d210974491585cbe86630b933d738b845d0e16832162241e4a144aa425cf29d8facc6387a92f50b1cb98590b49d176285493ab38fbcc5d99e1669d2ee3e22a9d2ed7a22c9d122a742c59c7d422744e52ac5122bb07d4c9224ab3d5f13)
(br 46
(br 172
(k 6 12 0xbb5799f13079224a962845abd9f1b0f60f24893a5d952871ecbe10f2f474ea9dc7c0d2bb176b9969ea31cb38f891116a911e41ae55f0b)
(k 7 12 0x456920ab1f33caf3be731711f98a7284cbca485d946731d2368991b4565f410779ec8b1b89125a234892447584aec45aa49e0fcef226798f61e4a14193c5f6387b0a962a2ca4a72276125ca0d5f47016d3a48a26922249d33c4eaee1224434a3e57aed721a55335))
(k 7 10 0xa71e644e5ec52ec8da26cf0794b90f1f11f798f30c557c4d1613957c4cf33d8ef33c43636af418f31e68b2263ce3e77a1c6795e8325d1c2a61625ca38f8c72454e1ec8aa3e8744cb32f53a2a49112aaf678484878fd0c33e2e831ea8fa8c8f97a57c4d7735))))
(br 103
(br 93
(k 5 7 0x8ec2c1465547c5c8bc342552125e933bc7c3daa66391713ac74192f234aca829d13a57a54ef13)
(br 142
(k 7 11 0x1e4952c4c641883518af2447a84c8f339579d6266f22611328d13592263bd47476290923f395892c90a1244d3510651a2747a4858d1e721123cbd49898b130793a9231fac974778798f91f2a6c51413ab1e2693)
(k 7 10 0x1131364b98f1f18ef523e2649589abc44e5e93084a72a498277898f50ee2bc5d3dc4e2f47063946692bcaabd62e09e8ab1d17079638b12555f3989a0c2394e1271f1131327a4e47c85a2ef524c449263d4af4194e7cc4d7291)))
(br 99
(br 121
(k 6 8 0x8dcf48bb14908fea724220c5f1f5623150b9fc34315ea485395084b4a1379270b9f8894e49ccf496aae9cc2e5f13)
(br 93
(k 5 8 0x20e426267f28e24c89927473b91353c7c053a1a071f1524ec4cee0fa2ac4d072f)
(br 142
(k 6 8 0x1391bc54deb591de931129c9de25e57ce627471621be8641d2659857ce6270b1de9d9133bd2657d2f28ea9bbd422a55f15286152871e49cac56628e4987925ce6271f)
(k 7 10 0x45c47e1642d2608acbd3686c860642c1bc4f44cbe26284c54343163610913d8a89898898acbd07471151662b26781c7c2bc678f88b19d090eaafa3c4e5e47c53d1e2e0f31f4fc1dc9389c244bd3650d2f89abc26d2626e06598952c4a12644c942af8999e1739))))
(br 87
(k 7 11 0x2072f49c7d1521645d0b41d548a903454ba2a61a4f5151038fa2a9327522485152071f10962c5c98a2b0b3ad1c8f8771465c8ef131725e8ea24d230397891226818ee7585877a8e7f28eb108337a8ec58bce442cea4ea2a4244ace5625647912f091261dc4b2eaa417465548acc7cef3cce58b1d27a4d493217034789d14789a06953b83bc2c212772ea2681cbe0e44c4a9dc62a1a8323e2ebb)
(k 6 11 0x970fe47aec3cd62112f36093a2424f4cc85a2f1311a4f53914934973218b869224b93bbcd771f03c953158e88ba067f0ee49a068f5dc1cef)))))
(br 150
(br 143
(br 124
(k 6 10 0x5399e9512a9d0ef48cbc438b9518d71e69c93ec32ed2b351124f53a1de4494e911de53a750e3bcb95189d224b914e7993ec34a9bc2849d2450e4a86b90e7129cef17695aa86ba557293)
(br 156
(k 7 9 0x16b10b2fd644c963351622ecb14c8d70bebb44857ac4bb4a8c72bd42510b328d12538c3778619e7174a85d8a732a64950995266a1746f8ea246395ea189a7c51cce40d2e2bcbb3b9136b8a70af3b94ebb12a4c9222649357b5e162349119e5d8974494451a269915e5dac62eb9)
(br 132
(k 5 9 0x6b85e966d74e8b948d2c226928b9498ea5c4484eb5ce251d4ebb28e35d172931d4b91d4bd765f)
(br 164
(k 7 11 0x31c971ccbb09767976b918e35c9f678d74758a7914e498c7304e63ca845d86518e5da54e619e5d9953e1e4b5a16799cd8a9909f089b5ce649d3f1d3ca742eca74d52a2b25d9e8c32653a9107325dae799475d8972444bb5cbb05f5d9af0b0976bbceb2245271ae79a5cbb9a8a318e1bc4ba59cd2719e63c0cb5967a3aec17c513ca5e3a89)
(k 7 10 0x4a9cc2ee6a1469f14e7312365a3c848ea242ed1279895244991225da26161769514e2ed2a912aa488d712a53aee1679a6481a16799e643592964b8a3b3c27a2ea748824e969125dae14ec325c3d963538953b8b1a06912fd1d7641ca71473b94ebb07348b5e62b9)))))
(br 119
(k 6 9 0x11109d245871722e97939226b631e8e44d1d45d0625f1345daec5063c4451d8b1d818c527a9f12e93a44d78d89a8bb4b56d470d2276233d8b91713ec123ac73145cb5e26cf)
(br 131
(k 6 9 0x14b2449715e4f9ae9d1af2f28eb12b649a8e2135b51c96126792669544daec513213b4b41922126b925e9d31caf6bc2c2e4ba4fafe4252745d0baf890ccd0324c2eb0c90d1e5ebb)
(k 7 10 0x2064f50b59cbc8599f2702ea9c9ea7d67170a7678cf93879ace2f0d13e578f345d2f1e68b9034e4bb97cf44be720df314bde65dc2d8e4e48ea72a713988d9d2f18b170f2246725dc9d9f1312785897b163629c9d33c44b14bb8b9212bd1b08f85c9e6219f1b1225d8bb51c5c314b951c9e1a45c1cd3b3309d9795f0b0af4bd264bcdec515e24d3a15e49a4572cf19e97aee26d7))))
(br 137
(br 103
(k 7 11 0x274bb30449cde0ce63a0c6098e5f1824e9de8f030771393c9f4c5a384e9825dcd48698a1ed12314f3478b93997bd42c65e1942c6725d9f66a13248d1c90a731737abc31cd79f8c52a4794e435cf289a39277c87718a3eb1cd797a4c418ea1d5274f97603acc4be6ba249b5487906d54a6c31cf289588891e53b11)
(k 7 12 0x1de0ebb0bb8ba9c4e58a5d8c50eebb83abc24e7e9785dcbe7a2732f8a8a12bc1f55e11d9ca4e5f50853c74af1e68ea858b3f18a418bb3bcbe8ec70142750fa8363d1d6223ac78a897d1c830f254c758aef18e5e86397b2f2bd2624ebd2bc3e65f154e893af4c75384593a17c87548f2274df470debd152af12f2bcef3c8ef2bcf30f32f54a4d8a0774ecbc4e93248abd76d7))
(br 131
(k 7 10 0x18b1d0bb3151554cbc2762a5998a609174bd7607757aec2b65d8eb1435d3a57c555287186599ae35c4f95e4482eaccfe49c762a14397b5ca3ab677c758a791334fa8e45d761cc8911249cf35908f57aa63ab1)
(k 7 10 0x88cbc6794f2709d3143ccf5671711b67848962a78bc341e64e1e4550f3478b828e2b271471b9883c9471786b5c286b167848a3a6bd0c9e91d35e86798a82a4b167c449ec545883eac59f1d8182e9271d25ed712688b3c5895b97c5414e9f35e233d8d8c30a9244f21f582cf31410651b3d82628a961cf62eef)))))))
(br 80
(br 145
(br 87
(br 88
(k 6 8 0x45c9f115899df4728e7bcac9922e45e664749f8f88553c644c88f9ee32e2e8106341a14921f477a3f1d23e9b947658f745e2677d14f339)
(br 98
(k 7 10 0x4ac515415a656f914e8ec647ba5e22f131064abdc4d9072f37ce49c9de8f88311741cdc3aa9e7a4dc8ba9c81bbe4214154a731789898a82a93e5397b9ec45e568f92b0eb1f3dc8ca7317539170eb213dddec3)
(k 7 11 0xc3097c4d36c715222aef61841aa44f87927d06c730ceaf70f74180d697549ed964ac77be5190f641aa5869d13232c99378c10ba3aaa4f61198f9d49ca8c2329cc7cc73a92b4e62f3d0d2464a7a82a918e693a875215332112212a759cbdd86a7)))
(br 99
(br 88
(k 6 9 0x79a54cb25c1326f3cce6a713242e3a79a2c3aa2e4c8c61e74729c968312a2662613273538792274729c89bdd061e539465969f196778a73bc3c93a8f32e761f53229ccb27c4ea3de693)
(k 7 10 0x3dcc30cb8f9ee9f08abbd1f44e3a18d0607326def3111f42cf7989a477a268fc74ea79a4c54a32305321e63a906a9264d22643a9329323a4ca7c4fbce261527527af303a9e6c539a652a0e689a5717034aa539419d45167295a6489bcdeea7))
(k 7 13 0x97146a723e11d8ca75de4f94eb11fe0d69f7b8912a521274484eec50a36293241898aa53ef77782663a48c7c429190f63ab049d8fa544ca229c91f8c8465392c9231f2728c932ef51d2c3aa561224fcec9c93f8c9f2758f9113e5194e62f3d0693a97a4ca2e182a926719265df211de2a47ca45398fbdd4ec3)))
(br 140
(br 98
(k 7 11 0x4e946f34763e8ba9c6184ae3ec397844e568e9066f23a4f5139ca062eaf08397840a0e2e4742a4d28ecbd26102a726e97a4de6c725e1bc8994e818b837902a77981a497979e6a90a379a9d26d7095499362c50624c4a87358bcd4e20c408955492ea761826a6e4a98c8ec0c1aeb647d2a53b0c16525cacd63f8b153a0d5eff)
(br 88
(k 7 11 0x27c10a2a93a5f20d2eff1e68b9fea704ec7c93c46767988f14ea320642abe2e26e24e4e8ba3c2ca1c4f50621d1781abdfecb09f14e930b313a930e69f8fc46762cc8311341a7c4e8d23ea4e5e0b38fc462e24c49cac49c7449a7c45cba837f82ebfde6c7)
(br 83
(br 97
(k 6 12 0x52d210a90ea9d2383dc74b64b9113fc3a98e4b9521d53b1da58328aa2e93b1d0def3518ff0d2f390c7d1511112ef38f9398b8a09d4a5c5c4bbcdff3d)
(k 7 11 0xa341c88b04204a5c463eb318e59a7c6386b9d582932265181cca3438f6d760913639211af3d27c578751863e204559ea1d671708324d8e5349c9541d457a1e724fcf566ff12613f3d47cba13f6b12e6f10e2ac5c9392eff09d25e7a0aa6f205468ec7d663fd8ef3))
(k 7 11 0x77b0c4bd66d70f645d0e2051161abc6395e31e5e2bc4ba5637ace2e31c40d96af196b37f854abc9708f21cba65c758632c59b5de613eff4bd1d13e1d49d8eb0c639376bb044b92f6b8ff47596b349c7c21c936b89f5798613e4eabc9313e25641b1c89b5d26b30be41834a4ddec39784fb0c9cabc418af4facdff15))))
(br 155
(br 127
(k 6 9 0x7540c484f6207213dc9b319154745d3dc1a6d27cc3506c510e539ee5883f9ee6309dc55ee8310e4e83aa2f3958c0d5ecb23e959e61e65263b1f9781e52e9323aa7908378ea1551d3ca5d62b3)
(br 73
(k 7 11 0x12f10b3cd5223b1f60a9c778ef07f48bddf221af779b2c4bd0b226f35492107f47de697c4d0b6087ba5f0b455135e91f23ef305493a3fcc6270b0304cf31858a93e62b2f59b5c8f85263f13a393b7c93947c2432bb487d9cac43491544e82a91152a626d79783c88733ce4a489fce54989c7421e3e9ea5e7b854d3626d78587bc6c589ef0d07d18a65153413f8a3aa4df130329fc989526f8988f53c2de6c7)
(br 163
(k 7 11 0xd2a307b5183fa8c89a2de6a708f8fe7b1ee62a1d461bc7b53b0422e7f25cf6458909ee6f4daf4778a325c1bd46a78b9e645cf358b2c419162c50e06f53a0c4853958a2de6c71065191328cb1a68833a8a34c84e562cb1398996283162a38b903123131493e489ce58aa322e456768582eb1496830b129e2e7cb2d0e22a81be4819ee89c2c609620bb21113a78bb493e481885245461fe273962c5cf6af)
(br 55
(k 7 11 0xc71463dd06af07f8aa3eb316228d8a2ccb1146c5ad84d906af22ab322ad73f88ea72af166d78f9212c41fcaf4389cdad62b309ca4315be91d4e6d6a31494e63f1353c5c8e89540c89cbe726384c47d6383ac4d2f57ce463a271d598c73049e9ee22e26af25e4e48e8fb4913a57cc626b36bc2c27a4c51d8facd4e29cc114e7baf44c51d8f91385acdae0524ff1359c2cf716644cf741a9d8ef3)
(br 64
(k 7 12 0x3dcd7059c56931d0835783fc549cc7d672f18e31515578af1ed4e14659a2b498e831caf2cca3a48af2cdf3156b83f94eb331c0d7899ed8a5ad622267b53abe7317029d671f10a40d2f2a8fb17578b363857d241fd5f398e8bd07f43acc4c4ea5253110645ce58a3dd393dabdaf0b0439fca487f9cc7d662164c5398facdae0978ff1385acc0413fc4d1d9cac58ef3)
(k 6 9 0x31caf15f170a4a73175789eabc5194e4e55f176b9ec146d731cbef31316097a6598e29298c2c9c9af1f29d660b354c7497ce55e2929cc5dde87))))))
(br 124
(k 6 9 0xef1179ea9c5798e6bc2c45d1177891869ae10a48a9c8bbbd862149d57bdc30453b0cc72bcd218e579af0b988c11eecb1ee7786f1944a9a48b9754ec327a4eabd231f)
(br 156
(k 7 11 0xe49913e4baf48e9ee58b2c628ef47dee47c88bdd4ec313d22e28e3b1f5391f42daeb311742cde3cd0244d261ee496191707f9fa7a1fe263d65f0b10b45d2f409271f59879a143cd2a14f0b42cc485a3f1d58b1c6b93d44d8e063cfe270b2269ec5d4e147358ff1727b117b885a2e6f11f3de1644e5e4762e8162885a26f72171f23a2ac5d62af)
(br 164
(k 7 11 0x41d1f61a449f0de49b5c6185788959cbc4f84b27cf2c38fc74226c56b8d717b137b859b5ca6a3aa718659a5e3ef304bc75662bcd704b8e9ae48c7d3a0ca2ad448ea246394724586695389f3cc4babc20c91275dec37b87b21cc318e57a043dd5e6f62c5c48a0e5991f44c4494f4b25ef36395e2bc5395f471826395e599bc59a4daf0b)
(k 7 12 0x3cc31cb38bd044ae2e8990b9887b27cc390a642154b25d4e588c7628bd32cb34492c85a2e1eef30b1a3c5e8225c62a3e7bcbc7b91d90c5c47d4e7bbcc1ccf798c2d326f28e4865e4851b1ae7bc4c2cccb4bc7de64850385a4c45d8e779173044baf5af110f783a2643462c4c89b5c25e1a89bdde6107a3ac46398657bde2e29cc715e83262d7858af106c71136bc2c579066bbde2369)))))))
(br 75
(br 140
(br 88
(br 103
(k 7 11 0x22f2d246af2221573fcc295348799a66e8f1e645c9bbfca1c8d5e45c45d068ed9e229b045e5b1122e91abe728e8639ff3b79a9c419238891d81bbc4a9093a93e26c91a3d7628c2551f0348e3a2544aa3c9b29de71f)
(br 93
(k 7 10 0x4bcff36d4409b26c7c8ba462cc8f7fc0ea255095154859d8951fe858fc2440cde10ab32a3037f92f45c81c1c4d95156d3759bfc479364ac7ef69d1e697a3e13e49cbe0e4462f2d25e91849cbe0e54c9ba3f037fa2eaf)
(k 7 12 0x45cff24d231273906d145fe8ba0c9f22e45cff9580f35195bfd060833c92e3ac51e62e5554760e13e850b627d0a814462e1e655275110da2a93a88a3e6296c7993a931555163e9c89da4d064f83c8aa5cc7de6857facc818ff48e3e48d2f2231710a2158aff4193e0b397d65233fde6c7)))
(br 98
(k 7 11 0x2bca71264bd5e53c7422e67abcf243a0c6794ed708143aec1d58667848d3a815d86f23a4d92f0c7173fd235d9068157a540df1725e4acbb90bfd663fd231fe919542aa8d4e9915e25eaf95857c5ca2bfd061d48b2743fccf8185f1d63e20d26790ea144f2af8e88fa5ecf1bc3c88397a4daea9)
(br 93
(br 78
(k 6 8 0x6f11f45d3f1122e2663f2311a4f932ff2864d90665a1c3a92745c61c7e220eecf1ec8fa7e462067ccf481d44a7a464fc7dfe19653cc432d9f4319619c63a7c7d0295)
(k 7 10 0x24c45c53bfe431f029e3ea336859a1c29e3ea32ad445386d156ca11751a5e55a8cb41fe919ae5e23e7d1b48590abc368fa46888a7c8512fac8af9182ad45fe9927a3fea28d358f32469910a84891a649b96681a8c5cd751ae453865a3e9f1fe79a9cce45c97a2f1f09f83a3f5922e8fc8c8fbfe123fc3fd2367a6c18e863fe06919871f053c5cff9ea155e95))
(br 103
(k 7 12 0x27c24d4ef30f24a8799e47711f79a5596234a309d8e91f79a554ec3242538659d4d75493a23a4fc7c8b87527d1d8fb2d2aaf1965389512b554184a8d7170fa4a92335bbc1cc93186499dccb3c8309dccb4a89348cd71f4f89914e4da3422e86658264ab5146e3e6b06b26c30aa29e9de3e4f4a1a1b3747d967919609a659e67a95799591ac499e4f9444799060c27d2343be2a7949cbdaeb9)
(br 83
(k 6 11 0x45c0aa9930c61926b98fbcc5ca460833dc45238b8c71329eacdfe0ac8ee9924e3eb31fe5453d8fae5e66b02ce3ef35c8264a979c7d86a308b9fe2bc7ccad1d8f9d47f8aca426146c9d8fbcd8695)
(k 7 12 0x30dfea91aeb9097c556615eb327659875619dc639666bc55522bcb30d6518468cb3b3ca7c3cbcc0779d9e5e60fa469ac3caca651753e91ab2cae5ed71fe57a5615e4acf32f6bc5572931ae35e3e6191f22e27e3ecb57857b0c9335c5792665a7c979fe6bc546b9e627a88892289c45f4f8f365c7c37832e3e9f8890747c22a716bcbd260e29f4553d7f9ad669d))))))
(br 145
(br 119
(k 7 11 0xf2931264fbdc4fac4264792e45563e3cce5621269127deebd09ba3f1dac88e9ec93549f21622c6067b24e72c50794f89f24d7213b1f5eb2c24d1d2747954881a232b4e48fc7562c70792657a5895207d88a7d720aa47e5a0958fa7cf27baf440d223dd2f196954fae440d162f5117b8852f5033cac67226462aa44e52a3c841a647951af44c9124d961554d2106693cac63acf)
(br 143
(br 101
(k 6 9 0x12d4fae44e9225493eaf15206b4fa06cf5c95e7917217284a04795ea8c3c939564f92e65a4e8889d4acb3d5e14f172f4619d61295)
(br 83
(k 7 11 0x8d2ec2357a2aa5a19c912ee12a30851d55e214639d61219e673ce5ab10916184091a5e932691723493a44a5a46933455dbdc0eaa9888bd4b41d586f7186af9c83daec4897a3ab0df20eac3059cd3553ab1e1295)
(k 7 11 0xc3186af212bb212b1162639031dc9326d5e1ef392ce51963095dcdc4e57a5898e0eaa96187bc444b4d35925a125ef391ee4ebe428d3e1dd861ac9b17cc7095d8cf19e4247ca127131aec2d875478a6c357a5416745cc2917b86d0d665234554b41129f4a94658c242c4da4cbdd76176b11dc79a6c96881ce6a22c4b3cbe126b6784fac4818c61f53e930999789f24c997b92a0d68558aed5eb9)))
(br 149
(k 7 11 0xcb084a5586a71464a8954faec628912a4b91e437a567a29c3da0c31a3d62af03a9e69553884a55764bc8f14784a9d62c70b14854e4848195e5e90946a54b15d8c329cbb40c2a4f962847ae57645d4eaf9ebfc1a4f5478bd8a8c513b7fa0e122728f2720f3690f3517cc544b53a04b41ac58a5c8a75ec255ef7)
(br 134
(k 7 11 0x4dd1d62af31ccb0c72be8e79a9c7f94642562162ff2be06bb085234795c9520a7348f2bd14e9914e65aa42ed1a3fcbd3cae64217b370695e9e6a70d254b2d461e669172a7a6c96aaa2e46979a9c14c694197679cdd62cf)
(k 6 10 0x212c55782e67aaf53884cdd760a99ea9c242af5ca12bb65c5c5d83ac245791ebb9bbdc8ba122ecbd0f247906b113eb9a185e890a0ca728d8a31563099b8274f2af06b3ca12bd27a4a93d35ae596cf)))))
(br 136
(k 6 11 0x127172f719e7b91245c8ba3646e42cf10629f175d93e27ccf6bbdd72176f70b35cc5c4194ecf58c3412aa71066389f59ac49d93d7caee2f2b06baf424daeb97b86bae59eef)
(br 139
(br 55
(k 7 12 0x1965dc3414e3e52b1f3bd7a588849f31f122b96588f98aa70869b573513e576a30cf272c55796232c9c96ba49f31f5dc0c8f844890a9d327cc7d76f3162868b92c6564244353220f1d44d458a9e88e98a4484498cc54cd24264b18ece44857658ae44e8a2275022f6d658c24b9a96b5be63eb3)
(br 64
(k 7 12 0x33cf718683aec84a72b1061ae5ee3dca367879bdc5ca8d7617667dc53958c3413ac357848b0cf35e84ed449ea457627a9127c61946bb5c85d94e9111258c74b99c8af172cb16231aec5e962214329546118d76a30a74eb0e122bc4249ea452abb0a3a8ae5f31f0f7579762ec8315f0314ec39cb144fa3e6288f97abb3150e17253c7d460b98fce49593e8fc2562b3)
(br 154
(k 7 12 0x1a4519ee990ef7ba3e06953c3453c7d865549cc7d0d67af447d9eaf0c353886a0cc367ae4a489d25612485724ac4ac1c5cc7d864dc449331f7993753c47cac4cc344489ca42a74c9731f51aec5c8a8a65762244fae45192f9ca42998facc33c6793e5dae6661068551966b1)
(k 7 10 0xbb29cb113e679ac5799ec50c384963070f27b9630d0b1399764f8b12e4a73d8449761ad22cf1969f519e61e4242992454ea30a73d93e9561c7c838af15ef541cd62bc67ae433d46a786884abc4ca9d8a2bc4a8d6bb29c48576f306927d2ac31765c9962345457a24586692929ca429953a8e3e4b))))
(br 121
(k 6 9 0xbb086a3e6e97ac45eb5c2f4b186bdc7a89baf49bac61acf0f74c87b89990a9d7a14e995d84994e99598b312a53b3d622549d12a658f75654ebd206bb09dacacdf31f)
(br 142
(k 7 10 0x58b1c5e97615e934bd8ad70af62bbc6189922497aeea21124f89f84aec27d76b1a3c1c21c9914ebd06d53ac5262eca304d2f512b31461124ed25669f0775d84497d7a1c45f59a4e5e1674ac244e97a15ec54893e792729961c7c35ccb7a8bd7784aa8c4aabcb115f4909da58c52748914eb1b3c263ecf)
(br 124
(k 7 11 0x27d9e3bcb915395a62af30def1b24e1732767851d5395aec9d93e6199eb90b96b9964d94e27ccf44af5ef0d0b914681af52608549abc4f9aeb31662cd0e4989381aee5e2bca713a4aa7c4a97a4794ebb6180c295489ae2553ebd14e40d2aaf035a7d034aae4659722045793b594aaed9f1f)
(k 7 11 0x33cbb2ccd73bca19af090c32cc2cd63552446398659a7c59926d7087258b349aee430716613ecf7785cbdccf6bc6c5991213eb330c18aaf48c0eb233c619669f12661a06bb35d72132b32f44499eb91325e97281aec17a8959926d719e5c893579762553d0eec561a469215457bd45d8c557a442cd266199eb99c8b92cc4917c488936b85f5d8892753e2745ea2567491664e586102bb99d9e131f))))))))
(br 140
(br 70
(br 93
(br 127
(k 7 10 0x20d372a227e76b9098d45964e63e27c4eb1c34a9e7609f8398f1f9789f2c6a72a4479066582ac5cf953a767a6b2a2608835489ba6ca70b2cb20d3a87021d4e610a72a612609d63e9e85cc93839969f11761a9ea295)
(br 103
(k 6 7 0x2da7c41a6ea31469d23e44ca38b89d7c9bca08cb9d84aa27277c91f44cd797a4c23d5244d372af1f6091f32c9b26ea3a886593641a8d3b23)
(k 7 12 0x1ac44484c8e3e9506b8fae488c4c2a972cb1119d95f1bde60f3b1a54b3a8e4624289df40d31f4a91f4ea04659638fc8c166b996895b193d4ec462ea70954f89314ba88958f9269f97c1c22243a767621df212661cbc7cc5c2561230c874eced238f848e2e9525eac86f43a76a2c710e23ea310e899471127a899be2e28c871524e9bc51a4e5ed7)))
(br 103
(k 6 8 0x24e9d11f4dde640c936bb0484853997234f87711e53b1c538ff65b0de66baa4798a59dc9394b48ce71f24e6ba4d3e29c49a469ea7c49b5d52b9)
(k 7 11 0x1e6d70f360acca30cb4f9ae10765a7c4fb1cd79d8d73aaa4639861110aacb8ba7cd718e7990745d3e6bc7d669d09f21c9e93d54947171529ebfc4989d8b9fe4f4a90dea38fbcd6645cef52d2724293a971f22e1ff4b49d3e3fde73d23e8b9e6a322e45e664ec43a7c919d4f38faa586265172547fa4635e763fc41c8e2e12aff79cf58ea7)))
(br 103
(k 7 10 0x8baecab86b3162e314bb9b91350d0363abc5187328d036097699040b5e06246629dcaa987115386bc0d5e4bc9bc8c91a6eff0814a89920547175da7453a261de2e819e66b9764e497b5c7d26e9557ae432d2a22ecb4248bcb5761f54615e9526c8b8819ba8cda26e8bce49f13ec71118b857ce5159ba8cf21df1132c11ecb8b9cd151116382ca062ebb23a77c0d3ab1)
(br 93
(k 7 11 0x952c53daf89937c8cd741c27240a4cc31624cc8d8e6bcbc2c44ab0d5e11e7b11e57a1c4eb0e2235c589468f12a4f53aaf4083a96b48d3b3d1624c86b9dcaf4ed44df17087308992c443a744ed5e53ae62a16243a7421d2a32d3a6115e53ae6a20eaa911757ac43395e950cb63a4697a2e2c4879ba767aff)
(br 98
(k 7 12 0x21cc30ee4e67a5ad2351abc538870ba53a756621d434ac21d273715221562a757bfc15cb12bca727e57a4e4624c3f926b10dea9162a7798a90f342ac4af1324555e5886b0d31b54a4e5e162578852bd4f2314e57a062e24cb104992e56af0ba53d2624c774cacc26562a77fb1c10b175389357818e6b97a4d52d7)
(br 138
(k 6 10 0x5389358857b0c58b1ddf231076181f952932e5ae2a449ac58e10e35cc74f9869d13eb11625c9ae9357cbc29e46484af2a48394eb92c67630cc72be5e22c58b1c328da3a8a75c92314f3b58abe72ff)
(br 88
(k 6 9 0x13388a7d07152ff1722a66683923147177791721c8baa5fecb2469788729dfe0a79ccf62eaf25e0ef4998e4629c9327d3921dfe2749f29e2e1035f45c42cbc8d9163c91b429034ebfde6c7)
(k 7 11 0x35cc311141d3e4ec97a4daeb31179ea2235c8748c65c5e064f51154abc549114e8428efa5a74a9618a91851160857c5d721e63fd1742ae4919fe8b9173fceaa9058cd6c331e4679840acd232ab118b879acc3ccbac37fa767aa7)))))))
(br 93
(br 83
(k 6 10 0x28df284c7c47e262be4d3d612f71514f62e7b91e11ec32a23dd3d7c9be3e3ddfe6911f5189f1093ac7e2644c8f1329f3fc4e4da4cc7def451864f9fe1d461096619b63e95)
(k 7 12 0x11f13784aa49d26e1a4933d4b927709958b92663ef72568f99623eb90f930499c263e9527aa292acb23e9e99647d33138b83d5322651f2b12a5c9331f2be47d3209a8fa65363bc4dee9f0f7275099b91765865a6f2126e65a8e1a25e1dc674ace5098f89b1969f0774e8994f9d626cf0cb4a88311e41bdd521373732c67a3e97c4d3ac7))
(br 99
(k 5 7 0xef32c9f1e68f21a133317793e47a0c3dd321971325679bdd520f679aa52aa7)
(br 103
(k 7 10 0xa31de65884c7d4ea922677a3e226f327d52c11de4bc958f8c120c4ea6626538f30be4cce43dde69b109264849a5e6a7226989134de7284890aa2694261a8351af444c39c7d3e0be104ee4bcae22eef47d134f94f3d4888d9ee2e91653cf453bcc515968fa7d52b9)
(k 6 9 0x2763e9f13eb90a32a63ea711f4f89d7782a5722e4e26b08bc453eef7b9213dc7b8f784a743dd1f84a724ca8c65a2e779098f84f8eb1f7baa54ec3)))))))))))
(br 132
(br 100
(br 123
(br 101
(k 7 9 0x2745aa3c3e9174eabc2951e10aa529a96a455e47c79cad2e2d41f51eb109a45cfaaf12ead9a9c41b58624ca35881765a3ea449d578c32769323e7523e873cd5a7f03aa4e5e7f9e623ec33fcf311e4bc5e9a574979fe8bcc497a3e89d343f91e3bcd53a116af25c8f9153ed1f3fa4d5aa9)
(br 87
(br 137
(k 6 10 0x12235d3f230d622e834e8a9a146110a9d3e830ada7d2b4e3352529a91748e9a4d55aa913513b454b6be28e2ec51318a8a1a74ad9a86bd5c45d7c51c5e5b0b)
(br 131
(k 6 9 0x4a44a5064a4418e33549d1c4dcb9319064d5273b0a92a29d8e254a7d060e33526ea949cbc4e9294d4e24a50f253375489ba1d8ac3)
(k 7 11 0xb8c2c20d0f2f2521534d91cdc978a93164623c9115a931069d85896c2c388fa5352254c8dead70fa48d174181af29b69f4ad252ae95a96d0ce22469326e9d1fe9193a831234d506ad5495d4b448cc651cdcd725e7f87b18e468ba0d8b2b09727cc3ae8a315ac3187433f89d926918c33bd747fa468b8a1b0cef4d18649ab5521fe35e467b25e91a2ea315a96b0d8b1f)))
(br 93
(br 78
(k 6 9 0x4fc1d0b0a942e264bc9690f9abce0e771521dc939ba3c83a1623d529522695a0e97a7625e47a350b9692f44c4be6afb88a0c3b84391e3bd163e20c44cd641a1c8b9e68f1de5ac5)
(k 7 9 0x26a10e31a1693589072523ec49c1c88c4e6a714f9f4256b14b91f23c4a9ad3e2c4b513e38a566a8598b2d23e24cf383863a0c7a91fa69dc48c8323f37a6a3d522da95a3d4644c29a65afc7d072260733b27687ca60e772568393ba1a3d3e8d))
(br 97
(k 7 11 0xa90236bec7568a35c828e9a95548569466d12e5294656d0c4dcae137a6d44daa912d2a52e2b52d51b14ef1f02353a9f26a4198a975295a4a5152531f129aac4553070c71069d5287725494ae54648c94a344193b15252214934ecd55248c4550f110774f8fe43c7d5afb)
(br 99
(k 7 11 0x85a74419f61f4d72227aa0d3e0617a9f52d2169d4781f60e6ba273542d26b125a44e2221c95a5af342d1e50d1347c839f689907114fab43d50626e455066947c91907110834dcdaf54784ecd747ebe91a5498a564ee0e8344c4ed2f2748d419550db3125f1f3b84e8db3b47cdd26a9)
(k 6 9 0x1fcb12b4c50f54b51f62a1c46843ab552932464b65689bcc4a9464e89727425e22875684460e8f9fc4b5228d5c888a3e50e5a712356a1069d23e88ab5529f))))))
(br 107
(br 88
(br 78
(k 6 9 0x4bc4f95e47ccd1f0a38b9e67f2065790a4a8932bd1ea90935588f20d5f0b0fb1e72b498fb2166f818a38f89320c40d53378ce2ecdd5e9b)
(br 150
(k 6 10 0x20e79a4697a1e8fa5c59c8f2ce87a5ce250c8bdb4f547d3623c938585688726a8c91a5d8a7912331850e8e714f821d6649cbc62c8cf34b9354648b85f79b15468518e95)
(br 142
(k 6 9 0x27f07146fb25eaeaaa5560e95c44959073fa7f030ab45e66858971069f24e0e17c45d234d92671958ab42c9709a2e8fa9b24e6eaf03fa8cbe26c9327e8ba8e6e26c54a4caea5ce22a52b1f)
(k 7 13 0xc72269aabc7aa3e49848d3e42d26615789ba5617e5e8f98e47d2b2533757a4ca3a3e48d8a9715262a8cdb5d08fa7c8fa6d6a123579238192f48e3e9707f8195e2e63ea309bcbd235492f8ca4cdb4d23e29b1f3c81e6229f23d8e25683c4424e5e0eb5d91c7d2ead))))
(br 98
(k 7 11 0x9d0f34991f438755691f0f2938eaa48f923499e624e3a45ca3bcc495e70311743c7c2a5e69356a8c28e8fcb4da12f48cef1f4b91f0778fa5d5a3d44ac7c24ca3146958fc75524fc83a4a41eb6859dc28cef1f11328cb24fcf2934eaac5683ea449d1371737844ca3a39138fd7c3693b2906d1f52240d294ec2cf62a72f1e41d496ca6a71328d2605d3cc743e917418833ba7556af)
(br 78
(k 7 11 0x10f1f12b90891c95379792a89a4c4550e4f889a5f1542d261e649537859fe060f643a6c4fa4c438878ba8e3ead2664b89b8aa1610e9b28e3e10e37a6c8fa8e06b50794d90b3b89b44c54a5451a26778f91526c97aa431c898be7797c2c42ca93bc7d26ab12655894a7c51c5cfe48d172468bc8454d272f252a34d89f0ea94a4c41aad5215725236a18418eeab92c845590649cbc418ab3bc4e16af)
(br 73
(k 7 10 0x17c7523a9188d97d444bd73192be1475d12551d364624a1b6a24dd5f3ad765e28c2ad46958eaa41b47d489132cd1a1d44de9b515b44a94689a341ccda4ac755329018c9aaf0c6a35c83ccbca3089db68e44e464ad5d979b55207521d532f1531328d5b1503ea455609ba3d8e8d0958fc74ad54894cbc8ea5a7907556c4d5f0b)
(k 6 8 0x28c081a1d5b3751c5c11aa9598495431f5232157859a34244955595f5d20657857a2c8f8aab4eb0b)))))
(br 99
(br 88
(br 125
(k 5 6 0x47c47d1f2308eaa52aab1ea44e3e9f10e2ce3e20e76ff)
(br 71
(k 6 9 0x4acf50bb24e562bc9da4e6f230a99592d7ac5c2a66f18e2e4bc419159bced263d52d79c1c319175992691c7ca191d4b5238f91d4b493126af3d66f0b)
(k 7 11 0x3ea7c85a2c27c933e8732ec54aac934ac1c4b92640c934a89f25c9309dcb52e2a52695839174bd2d899ac0fa939b89d838ad09f309f43d5114fd0ce206d4b93e4e87d49c1cfe1266d0ff81a742755e2747d499863212e1ad266d0af3da75528326e4588f91f9ba5a4b6326d1354b443cace28ca3ead4b8a51524be32859b43887f9b9f526b3)))
(br 93
(br 78
(k 7 11 0x9f48cf3256ff42c54a171f2320ee8f9b94323e568387fd6c3ba563f592329b8ff95849a3cff1269f838a3d0d0b4b5194dc49d7e3f21091c7cee23291c9537478a91432e91e8d418772068723e934dcbc3b8f32ac872f8833793e42e3f13)
(k 7 11 0x3d47d8faab0b323e567da3e11fa6a5a710798ea5a40d1f3ea6e5e27c3ea6e26b507dc0d1f08f3288724c9a798eaa44a459bfe3e24a9f1664951e3fc8ba3d06a9908799ac4191ea912547a7c8c95b8fa6e21c754a64a9b29a2da94a5e5a2767993e6eb39780fe5e9b1369f89a348f9f61f6ca45ea245d221c50b5581ad1f3d9295451e8d15f3591e7d83bcbd678fc755295))
(br 78
(br 137
(k 5 7 0x8f9dcad216af1174bd368cc0c0ef2f8c8af8583bcbd1f2bd37150ee4d93e20d5e47d26a9)
(k 7 12 0x4d91f2b0a9478a940cee4dc7c47cd63b8974d848e3e770a93792e91a3c4ba460ef4347d569b92849a3c2a52647d567710e2ea6e6e0aba1c0ca923283ccc464d61563fd0d192ec55072f256232af1269708f4992524a7911e6157aa4232af419254dc0e664961625cab1524b87755c95378fc848188589b8fc0d56256839f71128641cd67dc0c47a4c40d233d90e1dd5621d8649c7d5295))
(k 7 11 0x41974ab15f8fa6e134718ca4aa50da2eaa44f937619564dcb347d0ead0245571f92855a6cb30c34793659cde5e26e8f2b43d936a94a846acc56a3c90a6c56a545595f133ac2c4be562d4954bd219b82cd1a54c844c55554a560e4d4a9898a52a44bd2354835cbe5b138a82a52b3715e4b67f138586d1344b91a2a48d9b92d1528d92cbc2cc9baa51b21217131562343a92336d751d54a563e93))))
(br 87
(br 131
(br 98
(k 7 12 0xe2928c68995d599842ccdaa90f63184955a87598a9ac5561b4308f2ad61a3c438d6475525691d58a5c4b51d61a4424aad98d0e206775583ca3c439ad862ae269d27625b2fb4892db48aa4b5d2bb29476a693)
(br 84
(k 6 9 0x1370ba4f90f4b097c555a9309313e7711e5d8eaec20c2ea3e3ab1098c9494d562230c3ca7c4ecd67b24c875687b25e9347894d4c41d0c5591543c0c9aa528ac4cee9d)
(br 140
(k 6 8 0x56cbc15b1597a4cbb049cbe9a2ac9345e5a1271f8eac4588166a715978a198c832866b0c73b7fa2e9d)
(br 63
(k 7 10 0x8599a74184853e8854eac41f56248aec2687921d5a27d671dd534ec544382e8fa915d95314a4889f24c8756d2e2a24ca9a3d62494cb126a9c5435a6eaac0d3b510ff4792f0bb154884451555a0d3a1c4b90855894b8aa0d3f43)
(k 6 9 0x7d48aec184853eac458a264ed1732ca61633b242c322717ad87d55a748990e949130ab18cfa10e4fcbe86915d80f53e499ac8f0c2429f45a8ab4791d4b52e10a4b4c2834fd0d6271)))))
(br 143
(br 78
(k 7 11 0x7f2a451a6c29715519dc6185599c3f90b17156775197c1865d25f2325915518a34d8ab18c3c90e97c0d2328cef370c62473f18d1e2ac9098c97c0c97c8c40e1618c97a1cab62a8cee51c859ff211033a9572f0c6a34dc941dd522166715c91a16559dd174d89b62c4c28e6e18cc322ea312e4388751ab63223d523fc31c5d36cb)
(br 86
(k 6 9 0x26cea8b8cb196a3439fc15285c4ca3319133a9192a50e9322e978f2519361e52e4987144c519e43baa50ec5)
(br 142
(k 6 10 0x2d4e22d64b510ee4b922c50770eea95d92609724cf2a92458b2f1260c2b3244fe1744d548b309aa92458a870134da7f5292262a8c4dc91a866324ca34784d1025d1f53621c3ed7451a0596b1)
(k 7 11 0x2e546439fc2ce6e38a4c65ac416687388c324ca3186519dcb39bb14629225c8b9185627d146499622872f48513232b924c55936b13ed345a86324ca342858c8c92cbe8610f6745e32126852d449a9426c6b948c63ba2e9111eb18581dcdaa506d9490e585558ba458b2d))))
(br 139
(k 7 10 0x2ec96b14a68cb96ac43e8cb4e897842a8eaf5b628c54dc58b2e662cc4d52d9ba3c9788551a6e1719146548a34d8cb16661cbd7623c4798ca90634e8fa9b5884e50e8f2c461cbc23e6e41a8d8b2b0a925a915d88326c27d0b26e5a6b1367d5890b153451534d262196633e8d7354e8275473515a55d3b4510e20c872153951cb58b13)
(k 7 11 0x1131fc47aa465ac42327d4b88f5895223ccb44d2211ea94eaec4be4a146ab17694b0e6e30e5625c19456cae5e875981ae5ea3a1e26c505752d274c242a8e6e28d670b0d62ce768ea9a9088ecdd6227447566c509d9b8b397c550e42c54aec25c8756b144392121c9b9b91565a764a26c8e8a90de31a6d3abb09b4e87126cfa152878eac423e6e24b654b892a0c52acab343b1656ff))))
(br 127
(br 93
(k 7 10 0x549a51f106599e6cb1868888d27e9d9dc1c889196586f30e3f1711123a48ccf1f8b8fb52d112333b83859a471765a7c46a326295f8889b11ab33143166f190f697cae065744a9631d18a4da744aa4a22f4b2332f1364f91959c869a8d8fa5c1629b3154d3e82a49ab309554c448fc0c4a936cb8e88f20c4b90ab34444dd6703206535671f469071f683c451f26f030c647d374db2d3a87)
(k 7 11 0x232ad10ea942c47cad4750e10347d5a7513b97a3442a1d2ec5026a1e3a314a191f8c98aad25681a3e8bc752eb125e8582554a0f28d59a5d8a2228fa7c42a3d3ac313654861a3c5698654a7d3a4bc97a3c4de5e7f0ad4ea1c22e9d4783f9369d43ac62acb))
(br 131
(br 93
(br 79
(k 7 13 0x9d2b6559f4a1a6695097acc9aaa92a2ce3a196b324cafc4cfa4a54d0958fa231d2762c61f2da19c4174e232d225c93350d2a2cd331ea49997512222e677433e9fc4292a2563a23b3b3e92f0ef174ec6423e52e767732e3a126899dd3aa928eafa764b51f0776196547d5159a1c92cee5e4d52d53447966899849d23e7ad462e2552124b2f44e528d)
(k 7 13 0x959dc747d49ac42e91a23676174f623526235e6a90912c43cad4958e8c34b4ba574faab0ada1e768b84acfd2f4982ca3449b15864b44958a7779a7445cf321c154b9b2cbd1a1727d18a48a55563cd4f2551d5894351c4acec23c9561a8e9d877255e62547797d943192f81a2f4f32d3a2343891a872c56a97))
(br 97
(k 6 9 0x234529669725e8f9154a53ea923a25e3baa40e21c4c32f46acc1dcda52952954bb14196a94a9214bc408f2ad2553e24a6b2b51e9d)
(k 7 12 0x8aa7c21d26474ad62962a904fab4b997854d1138ab50e2432947c10e4d2b66a153154dea28ccbd2608d3cc5c2b55649cbc38a1d8a1c4b90b99aa32173193687162cb4388db1d0979b50610f0324d1f26b1138ab5629710e2d4a94e8f3151598b338a322cd532f498ad15a48a4cb109799a2a22a7f58a744e88358aa53ecb)))
(br 135
(k 7 11 0x54c7ccb23a45d96b111347d67439132227abec46acc2cf1d518a37d88d598f5899de8e12d959eab32568cb2e2ebb061c7d962b51d588b1134599f49d0ee0d230b0cf34787add5668d1678fc757648cab11aa323ec30c647c97bd50e25e6d23ead0e2b15583fa3e8d61acd8a97)
(k 7 10 0x10a9791e23c958f856c643caa5969d0fe8c847ce2ad4b9192329d13aa965ac4969ea08f9ac444551f2d3d6562aaa692d8cccc619475f0ee16251d449a28d2b1d8f88d4d51f08da2a6aa6bd4359664dcb62653d2b0fb1326691a269b13aa923a4ec6596bb))))))))
(br 90
(br 123
(br 84
(k 7 12 0x89107989f66b93435eaf6d26a1e74b439359b88f35e164dedb252924bd0b48ea2277230ee33d2624d97519a848d8e658a3679ec9aa9691a7c8f8d288a1c4399667a4e2aad22a18e67a4c7f99e79b2e4a898ff8f93b0b949c7ccf35c7983ba4c49b3d5acba589312f5d8d34344c4695a57d771f10a8fb5e474d093679ae3fc7724cc708f9b9f6cf9d8ff8f8a6c5c9aa52f326aa588356c699bbfd970d)
(br 133
(k 7 10 0x2bd112474d0ada1c545364654e232d1366784ea1e6313c4d87533d06d75789b116ad15ac733cb389d4b50629ca4a3c9b91b5e2a4b43fd8e9b21e7fa9c4b5376389bdc52f3ba3c9697a91847c8e92275114b506d75dc940fa969bd764953514d24c878aab55e09d41946bb678cf12933c753d83b9ed3a45abdaf13)
(br 77
(br 93
(k 6 11 0x24c959064f92b26f630de8893f433191f08fa5cacfb49cbc89c5c2568fd2d26ff0ff3191114388a3e8d3788d23f4d10a97cb53e0eb2f23d2644c244851f53f495ec8c969372872392896a7e26f3)
(br 107
(k 6 11 0x23e92ccc4ae2aa320d0e45496a5cc72f04295d5f8f91e1d49baf4630752f64b674d52b5783bcd45ecacde1d4bd0d656c54854fc8c2566f5e90af3)
(k 7 11 0x1332531322695a4c95cbc215461ee661473dd2e27170ad8fa560773a9ec9318e6eff23e22a21515b684fc568713a385444fd262a755684d6af1713b290a1a447d8a90a18d2ebd95c8c4f9264be6e7d8929264fd1e46c715a9589acad138b893257437f895a5de6cb)))
(br 70
(br 93
(k 7 10 0x1132270f25a9dcdc4f99efb11e6b9237d95c4be5a3ec8bc4e2229ca30e28f9da0c29c96a3ca5a7de707145878a320e5e09d4195e4610a8f29de616c88a3e5e9ac495135e9dca74fd0c43479a1b079d86b8ef37494a75e92f25e8ba8c3ed729ba4d238fd4425f1113f237d92f27c933ce0e25298d3429c5393e6b5e89f88cd46b8cf27ece3ce1f2d8994522f4d17253d563f5f)
(k 6 9 0x429ecf310a9f14ea30a3978a3918afcb5e69731c1354184723e572506b79c4d2607141a7c4a46941a8d0a10d4d65ad71264dd3591bed2ecf))
(br 56
(br 154
(br 93
(k 5 7 0x870cb6791e9d1e68b8f63cd0ea7196888ee48cf396a5c888f344e5a9f)
(k 7 11 0x88c4c444f6fb25a8892d25a83a5b5c418ad4592d3ed3ec70f36ba9c2751e3fd173cd4ecb05891367a0d3e1aeb11ad1e33d2224b4d4e886883a38d729106b14291328691887a999f2b25e67a46d78aabc3ce5a888772567dcec2b5f7116782b4d7a19ec6b98c4b4c69da4621d25888ee67a0d5e21c4a47b4ad0d41b3c86a1e67bcd9697))
(k 7 13 0x4b9ecf310a8fa224548525e5a9f08f3d90e7f856a5b114fb1c4f8ad4544ec952d88895a0e5e22c35c94cad069f2560ea59e4b4709d94cac1d6ce95b5e2a494d713a56a5b2b4b9ee4610ea722a7b25686a0dfeaf25e4adfe29c9779b2c97841a74a688f29c97a28973491f252afcb5ae7b9189723ca7798633cd3ebb))
(br 93
(k 5 8 0x774f99e1dca997e5efb03b8fb2f0facf51b5c978fb4992f33d46cb12e33c67cac97bed3a83)
(k 7 11 0xfb20c959f689a4c2759e2751ecb2aa2269d8788f54c35b3e56af1624f835e629f22644daea3678930cf87a8d9608344d2731196899ac35934479314188f6bac55e850fb4f841a5ecf13a23c4993a67a0d0225e67a0cd6af958428fa9f0cf9ba46a36bc544349d4188325a47cac4492f41bed9e2c46b13433e5a5ea25ae97)))))))
(br 88
(br 77
(k 7 12 0x48e3ea71e68b93e47c41bec5ecdd0e1bc5e9a4819c4819d52e247173cc869378aa3e8729d96ff0fa554ea4f88ea1a750fa1d66ebd7f87d27c3ea1a83222758babc558ae22eaf3d93e031abe17530af8ba8c5ebee6a47479a8cfb2e83540c85a0753378379a4478df030bb51cde4faf43789b9ed471f12ba3a168f93720e52af051c7d12a7918fb14e2aa7129e3e555f71d2569886daacb622d7)
(br 133
(k 7 11 0xa344c89b3c8fb1c28d434c513579312cf1367a0c2ed8e26a4edb46395f4d15f1d0799773b43ccb2d9b8bb4b44fd1740d5e1c5376793763c763e8f19e272af1fe938e9393cd1733d0f96879b3e2619f2d24633ce6519271d8fa9c348b647ccf43e5a13d7a2ac5d90367a0c06fb5b3d0341abd3a15631abd034b496cc51ed7)
(br 84
(k 7 11 0x106c714ecf10e4bb5c5390647cd71aea720d2e31ca74990347ccb206499971918e83a3e1f68f9cd9f4947895a0e7d88f6bc0c6793719e5d47b2eda256cf1ae67c443ee0e931ae156651751e0e6cf28c9353c7c47d4e6388b0ba8f67b2eab1d08fc5d0747824d4e47a064b3ed8e13f2340d1f6b891a9c4795b1166953cec6b8919cca35391f1f11f036783fd1649a9c45cf21e66792c3d38a3d970d)
(br 140
(br 103
(k 7 12 0x21df640e2628c57a7dae7d06babd3e4c53a0528e4da349032d4b83e8da34a8c19717b5a5e9d15e9f12d1c8ea0db2d4093b4bd2b277374b4d2972386b9964550355481b5d5e9d1ae8aa7c9da5ce2830d21a4ea4b479c35020da8722c5661a4cd23579238fa5ce2a704f97681999e6475238f82da0ca2a1a565498ea9a7181838c743c8e30d11738a75968f)
(k 7 11 0x18e4ee0e9311e0e29d63b2c18dae2ec1c51e41996c714d57a5ad79788331ca732c4ee1a4eaedff1525a4b5762ed2f798a988323cc6af11e57a9e2e26f233cc4f95347c5c658cb47cbd8e25e8714ef3038a3c9757aac8684ea0c7157a5a9f6bccc4392e32cab29abb4788725ccb2464fb1df62468ba3cd729d471f))
(br 56
(br 161
(k 7 10 0x28e4460e9f1f64b6224352d87a5c3fd4ecb0872969f1118e881a0e8eab8390d0ea12c25cdd0f1d7f89787abc7983edb491d352da98aacb62227cff7db1c2bca725e467984ba5b1111e4babd564451f4b53ed7)
(k 7 11 0x41abc8ba46c73fc579fe1ac8f52e670713e57c4c14e4fc4e5a4cd2344d5ed714e658af32e56898cb838852bdaf5321e6b91721cab54c96cce0e35e271115e6584592eaf32e3a1aeaf11647b2d3a1af57137ab883539aeaf10f53b2e1a4442765652d3e8789d6babc53b2e26cf09f1fe975d89f1febb638ab22242a7dae2744f92e8532d9efb))
(k 7 11 0x4cc8f28e5689abccb1965dc3c899f6c710627caf2ae971174dd0a8f95843d37519f48f4359612f2f17641cddf61069f43e26cf11e27c8f42857a8c899f69f3e8979564b4bd67a5c3e89a44c8567a8d12d7))))))
(br 137
(br 103
(br 133
(k 6 9 0x2633f15e2bd0f37098abe9a96c5c6b27255891275767712d3d94626e9fcc51f9c9e6a71524e91754c4e9dd562969b9ec418f69d5789a87ba6c5d4ed7)
(br 84
(k 5 7 0xa725e94c0c439260f67729d1b4d10e51497a474d49a2aad14d91a52819970d)
(br 140
(k 6 9 0xa68a6cbe2aaf1032d11597a1c2ed1597a4c25e8bd965a81a343ea9a4bc43ce68a8874957735176799af4d408831dca735eb29d)
(k 7 11 0x3aa5e7c8f940e534d14e8f8d729d7a81d146b8d7798d797a532d21e17a57c3d0e6389cc8c276cf4b8b8854566e16f94a2aaf12242a7c42a8dae09d6b9dc4ec441ad0d53b2c9494735e2a22ad74eabce228e5f4941de5e5e4d643d2f7d8a725299db5ae4cc87ca61b2d06b8fd3e20d46164d753af51b35))))
(br 107
(k 7 11 0x2f65e57e3eab08d8fa8c5591f4f9194d55e0bd4fccc91a2f1f39a0608fc8c96ca53e4d556718aa747991591879cb4af4466a8c887ca48bc7d1a1e68729691a7d52a70834e95f45d4e0e21bd1b5f23f173d91f0a3468ad54cbd0e4b51112f43e5a88cd5192a43a84193c7797a3e1de1e8d55aec2eca7968b30a92750ebb0bd4b5123a93aab9785393b498f94d29caca9a9a8b326a778aa755f0b)
(br 99
(k 7 11 0x45c26e939ca0654ca41573713f23a1c7c2a4ab3ee8e24d1f91893127232732d4665f1512f4686f798f31524d89b96a332f4392d4444ed0d192a41de5e8fa355613197a6ca9465260fb233ec469372d4faec4669a2ee5a1573944423672a3a9248cabcde9a932725dcb65e12643a474d27224d772d8f94714e49ce55f0b)
(k 7 13 0x8ba3e253072331739a2a9d23e3b94d267454a4a4cd5230b39a9372d4662e44438cb51943e0ebb25a17a969bc9f98a1a658859bc8ca7d6651c1d51a5355259c5c2872d94bce0e0ab1bc9f91d0c11a9f25a2369b175dd7ca58a4ab2bb968274de55aee9b0b8f93547c2ed1a435532987a9c0755cd1d361372325210a7b4dc5d4e22f1f4a5474954d4d4a3c0ca3c553a51c5983bd34ea56d4e8bce616af))))
(br 81
(br 103
(br 140
(k 6 9 0x4dccb29c536471f14f0b1ae0d28d538d73ed944dd1e5384f578d72768312e54a9cd210ead65d446ba6e8588315ed710ecb97c54658cb5d91f4acd78a8cb47d172b240b5e069d)
(br 133
(k 5 7 0x2ce4590647cdc928d6204b1a464096440ab54f1f)
(k 7 11 0x13722e21e850fabb4566ecb1372055e56d3742b5c8795b86840d3a43a0c5e90a34a9e56215036b891c9491a9c6b8b3c8d4f5f8f82c95f34a9c52cbb5e834ca50a8323ed79ba3425d5a45c91c7c4550b374790306943ab44dd1a43a25ae25c44cdcad658569af1f11fa69af2310a4690d4ad1f43c3c3788aa528532c9336879d3412729ba929acc351d34cdd4ea9)))
(br 107
(k 6 8 0x8f1572f0f6439372a5571f11724b238f891c7e068aa748a91fa6a5247caf23e878b9e6a71022348fa1f173d8a5c7d0f0be47c9a42cbd0e17c48e92772471f12546c4556bb)
(k 7 12 0x524b98f82e6573546566bb13a51c598a93bd6c43967252e48c9250d33746a5d770f15511ab33791e1bc9d99634aa494a361a42e32234408d26597b510439e6b346ca41dd0e2ed7a27443d66330b878349528c8a92055a49cec57d1a1ed528cc5c409264646f5dc8c3789fd0c40a1c469bd770b8fa9c4d88693a9b8a89b90e5393b198f90f21e8e90356c7e16af)))
(br 151
(br 103
(br 140
(k 7 9 0x35caf1f66bcb447b2c1772d7d8af1072d6b88765ccc4b91e6b84ba3d96f30d785aca8f89d25d1f4ac4e92ed75788b14a8f25d97231761f64f4555a4fe721f68f9ae3a7985693b3511f2515135c765693)
(br 133
(k 4 5 0x830ee5dc7c4189d22d5e20d56d7)
(br 84
(k 6 8 0x87a5c48e4ad711e8788ea3e472b0b932d254985332c4992e6b91c7c23e467988f499973726eb689723c930e2875696d2b66a24649cdd492b48192665db63afb)
(k 7 11 0x106fb4dc5ea3ebb26e8fd7c24d037ddb448df648d5f8fd352d2969b97a48e3f2511e1dc872ed9648c9198c46871246774ec95ae2bc49a3c3190a48d37123b2a352648d5e26e4b98d7a831164991e4388738b2e562629bc8c8eaa62f4cba8887276ca1af499998c18c83a59c5f735))))
(br 93
(br 107
(k 7 10 0x8f26c8308893cbd4d92e63092cb51a25c91a6d7a6f0ad25c3792596a6e7da6cc64b44daf454c45062961be6e9b08d4663e8888922a71969355ea5d66870ad20c5b24a77968774cd238f8ad25c13e4a8d8890b2357aab)
(br 99
(k 6 10 0x32d2b1971f0ab24c9e478de1269b23cba1671f43cdc4f86b4688d50ca4c2e3e091b88b320c9bb2d0c2b51e599370b92cb4408ab5689f3589328659cb4268e31f15a4eb2d0f19)
(k 7 10 0x8332c9ba6c4688d9ba1eb30c6a9a6626c8eaa566fb10f23e65a07374388d3cc1751154a1c54a4c174ee2a606ab83a3c25a92c3d1a20c96a225eacc47d3620df626afb11b3746566ff088a0c88acce246c1d0e9723204d59a1c2faf5f63ec4947143919494bd3bace1e47c43ea29a8b98cace2e24c2f4d6f31254688716c6b38ace0e9f)))
(br 78
(br 138
(k 7 11 0x27c4653e790ff43b2c85a3227ce223c8310741a444654341a044191e712e8634387124a9b2e295c6459c2cf2af10b92841a063220ccb26d0e1164191e7109321cab92a6c56a57192eb1c2be1608bcb50659a7cab388919bcab21d36d7)
(k 6 8 0x13511f5789b17a836bc945e9962cc47eae9f6b89b24b0b0b34f9c55e6b1ae65a668f8d72f4cb11f2bcde47caf4f9c4d697286839f62bcc794831957438f8af12d9bb1e1703))
(br 73
(k 7 10 0x3ed371067d841a3a56c566e870974688e95a8754c1c8a88cc550e25ca983b2c2b4b315b074ad1f8c82b5731f23f470798aa53374d93747e16af0cb8f9158c91f2528adb43e8f34d4766e4650712546c7e5ac7)
(k 7 10 0x2b66e87a1c22aad47936af11f4d88f12546acc81a6e6ec722a3cc2150eb34654b1674dc8e9ad70a911f47552ff4385463e874b84da1d9611f43a5c47d1143a6c8588725c8ea5a4f8faadae10347e6e8d11f9bc748589721cab8fcb58e89)))))
(br 67
(br 165
(br 103
(k 7 12 0x24c49a9cfb1038f9ac9ab5c42dae8323e3fc49bed0620dae6710623481a22711fea7958a78f8830e29f7d853c2dae7b0c63ed1f399062a5262a6068f08323e6e40c8ca4c2a52635a9c8190a8f9592b6bbcc1f4b394eff959377d82053a24cf353bfe32cb)
(br 107
(k 5 8 0x51c47d56a3ca44d89b4e92d136bd47d7610a8f53c5c53bcc2147740d1e2f61e40c46ace3f0b)
(br 93
(k 7 9 0x539970d11f2b222286889cc85acd4f1f11ea188f11f1d598bd1f695c450679c3c1dce224d521c4a90ba9aa362e56c4566a7122aa9888712a496a35e7070931c51e4cc4766e934d8f3538bd1358393595c45060814ec64a9a6d96ff)
(k 7 11 0x2170f1524988faa4718ac1c95a3247a7e4560e28e4f23b0b27e3e2177d43434c74bd87a9c7f845cff958ff9ba3e9d3188aa0c1b62eb3388b350c4e926275065387559cdc499671f85abc579e616679a9e2e8f8a72329328649c7dfecb))))
(br 143
(k 7 10 0x1feb31113fe6681d7c40ebe167377fa6c5263a2ce1e4347dc74ffa888eccd0324ebea92762cdfe24b111531d87d0c4e8936787513e569773b15a5dcddff190c72ee861dca7498752ee0623a751fe53aecad5992d1254dc0daf0b)
(br 135
(k 6 9 0x11a54a9c1d525599436bc2c7d9ae3190b4ed0626f3b5991142e864b5e6bb21a09786a0e6e09786a0e564dc7320df620c9ad4daecf)
(k 7 10 0x3cd77373ec15e8ca3e6f0b13e819e608540d1f3785b5c8ca5623aa92533f7d8971af191aea90a9948a98ebec479af0b9bb3c33d0b8e854b3c99aa2bb1762ee0659c2e4a26f1d23acf7d93721b3b05db2cfb9d89740e5617679d445da3e6ecf27615e9d29e862ec474eab39bc2e32ff))))
(br 103
(k 6 10 0x8f1260ea9d47b2c24cce2bc936591f2b1234f9262469f11aab11d8ca4cee4cd0324c389cd1e23ca965c7c2a52647838907474fbec1076b8c8838e88ca56719188f47d37859e6d7)
(br 107
(k 6 9 0x37a6c8faac43d1f5591f8b85791f4f95671919e69d06f8b8a1aae46bb0a6cdcea4b4af4e87b1723baae3e26c8f0eaaf0afa9aae4b0b)
(k 7 10 0x8fc5c4ed273717647c4ec6526cb13a499170839d8a949bfc49bcc3ba22ab5dc1c8a888c1d47233178f88fa6c4e9670f2561dc8d24699966b98fc5ca48f3928a90ee59a35722ccf31671138c1d769f1174793622b371475cc7d07498ad4952b45c8ca871f0e3070ee8b91983c0d3aaf)))))))))
(br 125
(br 103
(br 88
(br 75
(br 65
(k 6 10 0x48d2d1e448e5a6d25e207478e9fe91d442695a4e891a75ea5e9474289d9fc91a6e97a1e6396cd41169dcbe5b192d68e9fe5ad579190312d7ac8e5ec5)
(k 7 11 0x38956d70fe38aec38ab459dae56c8c8fa5229f3588896d245c8e33597862af4999294d66e8796d21f1997cb6a612f9acb4224ad2166e38b1646630a6a49115c888ab4d73892d14962af6a614c8f15ab91ae71919cc979521c52f6285691e38c763303))
(k 7 13 0x830ad318e612f7b9ae711fd1941a7cab1ea5e95a4bc2dc4497bd4aba5ebd418f52f5ae9b1367b90e222f74f838a6daea90cb4389798d194183dcc72f32d3e51d113fd6b25a5e92d3ccbd3612f91cdc9fa564fe06d708391bdd1ebb0834e9161ec834f87a9232dcd491c644de3aa924634a0d1ec7))
(br 123
(k 7 14 0x12f2b689a349b09b5e91a2220c62fa9a96c8e5e9b2464dd23b5a224450f97cd53abb0b59272929a9697a7ac8d1a5ad110c1478a72308525abb25e472f4dae405cd54cf234bd1a26e839a98aa509325a9b18e4b5762f52e8d0bd4bb16465552d1e430838a0d134e9133ccd622ad0f210f35eae6f1867913791a268d2768889365ab66a32e1aa9)
(br 137
(k 7 13 0x1ae9f1eaab9a936b908d4f93751d36bd15ac50a39aeab6290f2357a9d0915283ba8e834d846d1cd74f87724c7f13c40d1a11a6762d1d56c1075499963b90e2ac97a4daea909d6b8a3a34ad27c8c91a9d3389d0eea9658d71af450872ca77b6a6c46aa44e89d96c644492d2f4c227cad9dd3a2f45ea76cb3597aec222ad2a5360ce9d2a57626c8d252c54647acd556c7)
(br 151
(br 60
(k 7 9 0x4b9dd3ac525a4d92d8c8914ae6abb14b2ec972353ebd1ae53446cb4bd4b90324d11558974dae427a06628cb40d3a18c4d63291a0d034b95111a4dd148fa334d4b465cd576ad2468895a274ad9a88735c4d9561c4d749b141dd2613e712b50e4bb0e3aa9)
(k 7 11 0xab1948d15a5e8ad5d9522b4bb0eeab1865da353b3514a4dd524e8a8a763212624dae23c8b3baa4cb1d13a4dcbb1376197a1dd769d9a89d8ccb426d723154a11b513155a11a9f0778c98aa56089b08d61a7d760b66bc746ba35520ea1c58a4d51965ab46289f9aaf44d55126af523646818712a48d46526b94b9ac26c8d5e8289368c91a9d5d88cb2cc5196a8aec62a449d569192355287))
(br 67
(k 7 10 0x4d91abd05e9e58a47d964548eb152256c8cb2d3aad11f56861cdc83106ad4788cab48ca7596bb07b6287161aa44694a2ec8c99634a5c4652e6d0c59c9761cc6294c8332d2e7911d62a455a4747fc649a92b869570be6198a7b23e3a790c394a355359)
(k 6 10 0x2227ca3c8ea3295a3e6732c2353ebd12e6b936b913632d3a32c8f5d87fa229a9cc2f5033d8d240d2b3aa0c2f5fe9aa22634bab44652bb68ad888c312e7b23e3aa9))))))
(br 123
(br 97
(k 7 12 0x4f84f87143d0e1f2d47c4de1e2869f13ea5388b9294fe2741fe6e8789f32c35524fca1a7c3fcdd1f0a94393e51d534bc3d1b2904b672c53b85ed453e27d6d28a1725ea7cad2ee5b4309f4e89d2b50e27d7b35888ad234bd3d44397b351539b89f2a697a1cb61f2f05ecbd2e0ad418ef4325e56aa43b89cd9c5faf8536cf4341a353f23)
(br 93
(k 7 11 0x4d95246ca4a18f58990f44ea60f246c4c8a97b5388a7c25b0f318634ad4621e9d2a6a62ba5ea5b11223530ee5491aa34f8a4e0c5ed4d272f23e0712a4bed79794d1d51e20c2a4a34693b5f0429f56226c714e91b4d15220c54a87494e9d4bd3789b2ce8d13a1c49ba692f26d7b490714e87126cfa26d7a26b672ce6b46d7d3f23)
(k 7 10 0x11109351cbc5e88f15d472308d2a5264b48d2a62211aa49eb2305bb6c458225e972529794391a342448591a6d7a9f0ad3f83fab50e43c3f90ead97b2c2c446aa41069d5888a9d53b5691304d9da0d53114f82b63e9b1625693b548de8f0254d7a19c5621d55a54a7e46c7)))
(br 107
(br 85
(k 7 11 0x2f454a2a454975ea4c44d7a9d1265e9113d58eb10bd47450ce254c45235882f687292bf330a994a3b4729e9fc8eb243e262349d07d3189d3bd241c66a1dd1a8ccb44744acb5353891a235531109193d1abd97aec3d487cb489af65243e3a1264ad3c4b4bd24cbe89cfe4617625a952a49da49dc1e5765485f4ba4c2352e4e952f512324d2e12d4a984969e448cee9d5daf65ec5)
(br 79
(k 6 9 0x304bd0235529360897aa5114b57225c9d5eca444448d46935c97b151234be5a51899a522a43fa3c4425c732a652f563842d3d2f26d7ab1)
(k 7 10 0x2c42527f83aec46846ca4fea308f5da26252935188f13a5498e26c8f5d9bd6323046552876284393331a5d6217546153292c45488525d46c54994d2f45ed44146652465a2b446aa62220c5698d7a870f28c88d8888d27444d1a8cd36ca26cc52357a17b35464c596a4d772f)))
(br 99
(br 88
(k 7 10 0x4fc398ad59c7c89894c44cb83832e2b070e71f9d95350d1320e8e9f1033e93a47eaa20e5a40c81c7e3a4cc96cfd1f88aac32cde1bc2d9969f2ae7e25c8f11e65a7e3f231524cd0e1cc1951d43ace3e22c2555a7315ab30a934a0e7648c438839dc5459c7d96ff)
(k 7 11 0x4681ecea798eaa43fe1a2e8ff4693f196ff1fe65c7d5abb27e4ee3e47dfec508ea1d524755647c6190ea94e825e3e379fe43aa49691f8eaad8a286a9a469f10e3a91f48ecec311d2f82ec751148e3eab11d3aa9a43a2265bfd769509d0dec52ec3d52d949fc62cfd1f558bb47d3f13))
(br 127
(br 93
(k 7 12 0x65a3e7505992cc311a933ac1c30c933384aa5e8d5e8951528c91a750f24652b4d2f60e9f0ad3c91f4a84e9e461a22952a28cac4ea23449a3e7923e95a689508da8a6c2465f3512a274b30f31d0794e9673597b157a9722a0b9d460f1d13383c5497c65263140bf074bd8a792357a12f4e9442b51d5492f41e6a790b397a668d8886324c8e84d2b4bd236b25454d4cd5b97ace3e22b351264a95a4ec659687)
(k 7 13 0x9712e9d10f4d51d5eb143aa32568ad475528a8ad21444cbc474ad3c8ad8caa58a8727641d3e0f31d1473ca330d4391f23e49a1a56a1c9a8ad436333b2f4444ea5e8436766924cbda88ad07156cecbd9ad1c4195a474ea2b6764754905f3c90b355eb152eb113a2a4bd4653e274bd17a8ca552e8a8b314a950ea41af58ac308ea7d5227c56a1c43ac62acb))
(br 131
(br 79
(k 7 11 0x834cc9792e2755a5e9529310620d0d1271d54ac48a9474bd3a4384a62a7f0419727f126719aa329758acc3592612f5146409f2f8eaa63e8ab0c05f99a4c948b92c66ab3a388fa221c423cc28d94a558626a88ccc8c91999a4c468872f66a8cacc8c87754847a551a4752d47d1138b0e5ebb)
(br 75
(k 7 10 0x8fa8eb123e8732c1fd62bb11f5992a2a27f15a879494de3ab358aac3163e18b1f28ebb4ab0c8f98a47438ab48ea4d622a220ecab10e2c52a262a250e18ca8c0c5e8c544acc4d5433184b44606ab26a8c8bdb288d31512935d859aec545192a63a936588e91a8cc7c38aca23a794492ac511a0c7355ea060f2894eaed872f)
(k 6 8 0x21c55ac458cbc234a9818a959895d44469d5260b194c0c81cbd56bb0ad5d88fa744a8ba4695a4eaee5ec3)))
(k 7 10 0x25eb128ec532c51862a15668897abb28e51e862544d57a8898ea617ac525ea3a229aac566ab094a751d4663e2f49511d4a97aa30f24aa75764d48e9e451ca57a8895ecbca323e429474d57a9562b0c4a913599962cc2552e43b0e3e51c9aa329732d6225e4a5114d52fbba1ca5a86a995197a5c9792d44d46474358a33b8e32da1d1d769f)))))))
(br 85
(br 140
(br 143
(br 145
(k 6 9 0x2e42763b2f26e5c8ee2e5aea30bb2aec7568c7176a7a6861d5cc713aa78ea546789baae4bb3caf47886a5c936b94eb1)
(k 7 12 0xd74b428ec62ee066f04392a9728d5aa50da4e851ab54a35ca749863ab4bb126d743e5b0b03693a6f15aa51aeb1a4e9a27438ab46189d2352e24d5a5f96cbc4e8a74994a294294792a58a4ed265e2944e97d46314bb2945794e63a4d2a14659a06156d62cd034b9bc5194e935887513a99a5e5f14a5693a33d627113f31cba24ca52a4b186cdc4e962a7176638792066161a56b31d))
(br 107
(br 73
(k 6 11 0x99bcc3c9725694f4fc89d5d520a3a7a7e3914689d5d3a21aa6a9e2b67f515891328cb18ac8c4789d2e4b1579212c69f0b14d4553a1626d1f48d1669d4b92d0b14b9b41caae8aa755b2f)
(k 7 10 0x1e55abb0919e55ac5216678bb97a74519764b93342d5a0c2bb216c54693317639c2c97c544be16774ecb45d85d99f0d1d4479b45d5487908f3c9744792e7522a309f448d2e6d5889719e8595248d358a9235da0d3aaf))
(br 103
(k 7 11 0x12f2f25ec715f1722e2b69e25d62a70836291e15a8f24649b149aa3a96a2a5d9785691a4eaed0f908569766920d4611e184bb41a4669106af58cdc468934e9152071713a274bec73e90f12624d3a63ab58b13)
(br 131
(k 6 12 0x1a457a74b14bc49bcc7988f9793f1a4af9a8b2cbd26bb2064b9764b65e4bc22697a349d255772d40de6297571624aa9c2c67697d463ac515b15)
(k 7 12 0x13a5d84aaecd22ec90b14eea7096b14b116262c7448d1e4eaee6e2ee26af1662cc69538b329c5dc2e5a10689d6cbb18630d1f0b57c3c31646858bb11d4ab166e3cc56c2c2167740d5ac52ec1a55a1851a1dd3aa7908af24ca793f49acc34926a75885d95a2ecad9fc2cf32725da0657c5e2615b1512d6289d8aa0c4758a2b62a9b115274c53b91d49ace5ec7)))))
(br 135
(br 98
(br 137
(k 5 6 0x14ecf12396891a6a9d5eb5c20d3a1e52d4a9392a516af)
(br 107
(k 6 8 0x23f1d1ea92cbc5797b29286254bd3d44e9624acb6a66f0b125473a98af3d54612aaf2a49da1cd44e8955ea5a1e43caf45ecbe4a4854b86858c2dea2c4a32ba51a563f23)
(k 7 11 0x1dc51bd45292a42c3bd1e864e546af12e12942e6a56d0b52abe6e8f25e9a92507992af4f5a3acc61a4650c57a8d233b890d1d671f1760bd4ab0c97a6a1253b97a792c68eb34b8474bb2f54c4590e4792ac357c1c6093a2ec9d4a89aa472d1298f86741d43969dc3693a46bd48e9079aa46bd908a3acd62a7)))
(br 133
(k 7 12 0x772ed0c6181d4b12ecde868f18628cef1f33c5997a7a8b38f9432ccf51671fac91f2748fa86bb4a8bd18659c7e4258a9ca7aa6222579eb5313a2b52a77a19354b57212a97d0c12abb2448927687351431435dabd2a4893b235e88d2756623c5750647abca910659a7562d7)
(br 103
(k 6 11 0xf54345784ecc47d435eb3541cdd1f1224e946588a346891ae4b128d52d723e7a9523d4488d74eabe6b13)
(br 93
(br 70
(k 6 8 0x3ce0e89879c1d2e7712d3d66e445238f8c33ce0e8f1e6a188f4aa423d5292bf1f89a9ca19113d6a620e461de26d7)
(k 7 12 0x10712250d2ad7047b0cf39b87abce0e49457a227ad4dae8991d07786cecf50d71dd598ea222beacb5e471f14e2b496a549d3bd1e867109697b299b8ad2f60e4c47d8989d9ea8f11e2f5e6a741d1fa8844d47448b94b9dc83a3c51d1156a9e867f1116b8d7146772563e1233bc7c6b8eaf511eaf86848d4344cee41abc41a3e7ab5d3aa9))
(k 7 11 0x10744cb335c89a1a44d3a21d133f830d2a9746a9c25caf388a1a0c8f08e99471544194bd83cd52eb33f8f544552b11224b8c125d122bd62246a735c399dc59a5d3a2cc1dca78e88f1254bacca788d0cfe13ec10795e966970b34ba9c6187959a751a186599635d11159a742c6530d16658c75531f)))))
(br 150
(br 107
(br 98
(k 7 11 0x25e9712e5185885f51c8caa162972aaa336a24308498fcbb898499b5468d091a3e9726aacabc7a22e99a168f99d7a09f472bac72528ba164c646a3abc47e469736a54918aa18e51ac43697a95116928be8da391f20f1d11f2f92f5664b234b81c97a34d1c4bc8d5a7924a8388728e3e47c518f2490a31e64725a591724a8fc2d239092541c8fd5c378f2bd4565e47d3f33c37af448d06af24e269d)
(br 133
(k 7 10 0x17a5392f4999e27ae44a91f4991224d62c705d678614a88f25562af11a25e8d11e51e5e9530892d1cad3c83da871f33c2798f2f48aec638771765f1be5e24c732ce3e25e772c59e20c52cbb4a9dd5e9d)
(k 7 12 0xc789a9c889f2bb2464868e9d2c45897a4a897a269320e97aeccf48889a9c56c542e89124c87568614aaec12e3095f3383a26b105da54b1838bb456269d38cd457d2e6391318f1f49847d8f135391325e89ccc59c7d3a4bd1f25f252668ba5e57e3ef95d89ac4c89ae59e8d11f4994e6791713333d2e8acbc59c7d3a48d1f0f2af08367a75629b)))
(br 131
(br 98
(k 6 8 0x2744e9e415496b10a725a544b92f63ab444d0363bcc0c28d0ee9d4389712f929dc8f097568974e97cf20932f95e711354ba8e7925e9a8afa39852abb)
(k 7 10 0x1032071f276bb25211eb19d92922a8fc74f35288ea75291172f1722bce2b1a387f121a3a7490a9ca3947aaac42565ebb88d0c3992e309552cd3a21c9544c43a5e52086d1d5f4b15a47438ab42b4e34759a5d622c44394323d2a23d633b02ca7642185624bd1e8697d7623cb321c6181c63a8ba19672f44c4e95a8691e1949d11ead59ac62b35))
(br 143
(k 7 10 0x14e6397c53be42c57213a49a358e1729112ead27cc767a6cb2ae22947763a467cd0c45cacc8d5a254c7246a75d89d1c4a704eabe5e5f8eb145892a274b12563a26cb94884892a8f1dd7622e9b14640d225da3c4e9dd9e2743989548586910c350e42898614aaed4e062a34959c99c448e69ca069113a58ab43b89553aed8f0b)
(k 7 12 0x274b12eca7b14b312e5da9c15e7f2ecc529e962bd630d0bb4f95f1305398b218b8629670b2c45d98a4a607219b82b6168a98b252165da2a62cdc418c54564ab3979150f32b5673527e454bb97d0c1125895b392ee7e2ecad27256ace5f0b1173ce9e4e4bb9f8799775d0d2ad97b1626c709ba79350b128d06c525e589470b9b95f4d49b90b8bcc41269d11ac756b1626cf))))
(br 145
(br 107
(br 70
(k 7 10 0x27e2ec9d3163f2514f27e4a4fc548a992d763e09f5ec94f547e969510647cf562a8c5c97a888c755c548f2b921711176bd9284bb15ea13e5cd763f2f0aec2e5e4f84c4eb4d4950d3163e2e462c7d9f13)
(br 60
(k 7 10 0x1151631f09d929f247ea2bb0972bd629b16212b1f8e91f23e8aaa33729611eaf24e43338682fc7cf523e5dc953aa912a5e8ad318bb274ee2f5f29092544ea6226af24b2f47d8f0b0512b4bd2c2a8a93150ee6392e5667f1d8f8bd0be7ca429d7a9212428fcdc9bd461a23c86a4c9715e8fa54498978f8451449757a74ad12a4baf64ac5)
(br 50
(k 7 9 0x5d99e910bb4a8bb11d8fa5caf589c4448bd4a8b117a36a555e0da9563854d5eb931d230b12e25d6225c7aa8d12c50c533c932c458d34da1124ac7e3a2ecc524d1318aa30f54489328d061c48347ac61aa9)
(k 7 10 0x2f5224d5254e974499ea5797a2ecf52f52224abd30a5424d765792e2f4418e2f54eac418aa34485d92e755892a1d4435125d11e6d548b10fa33d311532541abc58bd42c5064490b4aaf53a5128e4fcf91765498a3d8f89fa4c9fa8e98abc2a5720f6774758b1fa584eb15462750d13af5908498aea0d5e6d0aba0d5e9d0a91b55f0d13af50fa2b44b9b49d3dc7d6355))))
(br 143
(br 83
(k 5 7 0x13662d545da34489774b286628c72ed1b1308924d8eb1)
(k 7 15 0x6284a9d4792a4b13155521abb0b19b92f1d47850eaa9512abb2aa9d12e4e8ac9593cc752ac53b8b1163550b9a392e794dabc19492a34ee0975ca6c5c91da4cbcf24dd462ec9723aa913e4e95e1d52e9b588c50f29b1dc86a7e8ba3626cf11a2b4a1aab473b88e9e492a344a88d0ea95289de5e5883b99492943a6a1a790954fe9aa185f62a3626c7))
(k 7 11 0x12f2f31c67c344358e2c59ea725f431764e94e31462abd0d14357c8420d8b2f638af3d47a906a30bb7ac843155e18b477acbd9f3713e18b47106bb5782ee5f0b27e45498c2cc597a4c2ecad85c448a87d8598a2a49b42c13b6941b168eaf63824c77b1a8e9d2344d90b234be29a63c2c8d3a9f49f8a9a3c349787aa367256b159f13)))
(br 103
(k 7 11 0xd70a39d848b5d5e55462d1c5793a51b5c48a5c30ca39aaedeb1714a3b8d75784e89d58b5c4694b39146bb7ac2c4862e8e894c847c8c58e9e5264bc25d1e796182bcfc24d8ad751c7c2ecfa3e52626a7d3141753ad71370d57889274449226528aa6a1a7929a575595361a8d8f8752443151b3913a46aedeb13)
(br 107
(br 143
(k 7 12 0x1252e86337d0c86c4c4b93a54acc2e86313ab33798416689549136292c4a8899bd222cd2eb9095224a39f48b9e58aa30a95c8c551a4c31c4b9465f2265193e8e10b4bca36293c5f25f252e8a325e5197d268d)
(k 7 9 0x15318a8b3791597c4c8e88f8a84be2b13abc2c588b111b0b9789d235250df175d828c8d97c6c5493a51c5d8af513a4b8bb1772f278c511a2366a2ecba42cc5235272f2f846d174ea6c8ba26c537af4152b108f54aeca9946c58b89d1625d9474ecd4a912a459294bd26c5898b91267906320cba4951d49a544790649ac42e52607d63a4c8b8a85d9ac4e16af))
(br 99
(br 137
(k 7 9 0x22b4f18a5d1230d1153e88fd1e1a40cf52bd3a5125e7c952435156291f1f457c54568fb4d858af42d159a994a2885ce69a2ee6a51e1a79086d1c97a1ac521b298190d0be5b4fec57a90d0ea86d363e8d)
(k 7 10 0x4a50b23ac502fa347785a3b1f2528583b9e4314ee651668d8fa1c57a3e474f347c9621b2915f1d14e25c7eb2b10bbbe846bd66a5555d9492979a3a294a924450e3e81a349dc74f386c844995e136c52ce0650c8191d32b15291262ec560e42c4e5362748d41b15ea12681a349c9438e95a13cad46acc8e95d5351d3285d8a9de3f2f))
(br 87
(br 143
(k 6 8 0x4ab149c8fa2e9294ed178689330ca38ea3c97a3a0f633c0e8e2c4932261e47581d1d729b0a3a54ea4bc3cd6481d1c255871d6293a2a4952757677)
(k 7 9 0x8313a5888362d1c2e91ebb1765893a989474e58b1317644ca56284dd1d630d26a549294e87f2a51d8a9474756228eb123a1765e13a77a3d0c44e2e274ee12ac331cd44ea1a23cb913a772eaa57612a7701dcf2bd4a8819dd3abb153498871e49561c758b07))
(k 7 11 0x44d3b0bb89af408d799fc46a3d76f509544d763042f5124aaec3fa169132856a8f4310baca421a52a25ceec31626093ab3aa89d244aca26bb46c7c3788b9dc58a3a569e6b33f88aa24a1aec7a97a2ee06c508ea4abd629032f652474588f2ad8aace5e1630d2cd4323437b14798bd898bd599fd4e4a454ac48eb14314f22c63b150c33ccee499177a8236535981aed1f07)))))))))
(br 135
(br 70
(br 93
(br 122
(br 60
(k 6 8 0x79a3c35c774b93747a744ad1e45daea31e62771f5193b48d133b8c33ce0e1869547a7c42dae3cd2e45d4741d3eb3)
(k 7 11 0x12a9f2264458648489cd5e6a70692a847bdca735cc21aec548a8c8992345dee48d3586aa45395b3cd3a5490bac89f29c1c68a3ceb69d08f4f9232b6f353aa64213579a9c9f8992320ec311e9f10b444f6b591e30e0e9d0f6b588347a0ea97b85154e4198429c8f20cc244a742a8d7a5aa2a2aa48ba4679b15477d))
(br 150
(br 83
(k 6 10 0x30c7b91151c5c47a8651c2c4dd4f9aa8ef313e61a1628cf78b81bc7b61bdc4e8c3308d2a35e9172b73b54d4714659c2d0e0c248c8513062c36a6a7bdde77d10e42d173ccc21a58aad)
(k 7 11 0xbd06197b1467895a6ecf419663dc34cdd1e25e8733daea31ee51879a5c871aecf3c879a3c8b9e697135565ae15923cdd06cf3084792f230d33562ab43b9060bd97a1dae2262473f4bdae83678799dd37478445232b7693cc8444a472f0d6478eef74ba74247438f89da86c33ce0e48c979e71325e899e7073b895a86f7478b910417343a3c1d669f))
(br 94
(br 134
(k 5 8 0x299e4628c59a8b335c83a8ab483a2641d669f12e41a8c06f51b0c8742894bdc3f8dea321caaa7)
(k 7 10 0x20d1f0de83a26c525e91d0c4bd434384fd7e2625c9ba468322e79a46a7518ad3052b3125e48d2f95888cbe0e51cf34a52f48e276d12f4a843a0c3d946a79589710659a1c9f1e6a78392f06953bcc3ba7c274ee6bb3e27352a26292342dae59d461e53e3cd0b21d4e21ca31e56614ef721ca3106104873bcbc18c533b9e53b25))
(k 7 12 0x23cb348cff50c539fec52b229def351027f81dcc553c2e6b192569ac1c8388759887538b9106a927c59906a310750dee948c321d8aa742c34948a314ec58584b94ec591c7c10f4397a5613f5f8f83dd2fa1966870c659a7c5566ac38390b14e6b96627e8635ca7859d43feb68390b28e85d0cae8710b97ca64b11))))
(br 89
(k 7 11 0x27cd725c21d520def330d2ea72a214e879d92961c7c438a921c2a4de2f50ea35392f21daf0b1fe44c09e69a38610d347438610d30b14b308a39a50af337a8d4e083a869792e8e184859aa1c17b4797b0c8697a97bfd2ec5)
(br 97
(br 83
(k 7 12 0x8510a34a4437a6a88ab2a90bd3d5193089f23e59429224ad434b89ba870d444f52231f54c842986292d1e47cf5368f515b1f54a5452cd24350a47c50e3e41dea6123e83a153a2868fc3483bd5522a65350d2ef728e43652858851b4428fec58b91121abda1947445234fe3e26a3d486af6a2cf2ce88c7c86ca656a3)
(k 6 9 0x43b3c2b4a51eaa97bcdc9b98a85a3c28d434f90e25d1f1f09f358972763e628869ea888f54466aa91062a4d69f17a122a929a5def07))
(k 7 12 0x8385a46c50f78589791af48f87ac5d8aa317a8f8bd8991f172d74b8913cc245062f5e7210f7135393b2471f123245ea35c918879a9649aa4691428919844368e91a14d2a7091b5e3ec115d6289cb155a45c872476744c2b3355461b3741837a6b3948d0d23e86a04439648687aa1b5f24b5142e466953af546cf))))
(br 75
(br 98
(br 97
(k 6 9 0x14e5992c2555e53c8c2555eff1524e9668715e478a325a952424b52b2b53879599bc1b54e7b94647447cc236cb52aa50791ee6f4a87919f2b418890fe8f9e5661ee852554ebd)
(k 7 10 0x2cc2c56635e466f1627b97625e7904b5eac566ff07bcad0628d7628dae089adcbc5ea862f6a6112652f497470795e90b3515e24a795ebfd66870d729ce61e41e55a7521c3de6e4b47195a946ba6e4be56b141858b5ca725653af546cf))
(br 140
(k 6 10 0x9d409dc475624752a568ff22e774eabc8b89d79b2c589871f10d9da5a4352d9b8ee28c8695e2065ab1539ae8f856bcc4eb0c56a8d96cf)
(br 84
(k 7 10 0x23a86b0c6189565a74147236596628c894344a94f1d0cb4452a444f29d61c7c3d412cea47cdb0da3ac420d3e143538f52871183a3e9d14353a0e8fc358621af314352d3a45e1ac365bdc21ab1538a330e3e2c5ae12f48ece6b4ad312468ec7c0f63acedee519353cc3596cf)
(br 63
(br 161
(k 6 7 0x1729f0e2873cc276b34f8b361c7c29d86f70a317ab34387728c5c87d5eacd3e2f5862b4b11e459d1de6bb)
(k 7 12 0x98af45ec945e8bd7bc34528c332d2a2e4ad7b8cf2cd1f3d5635516686841c879dacc8eb0e3e6587d435ea25e40bd4204ab0d0ff4beba36c957a650b38385dacd255e92f6593b45c59cbdea08121e76b330e3e7917a5d8836184abcc8b97ac35383c8f3a3af4a3ac45eca5664ecf34a4f714bb3a6ecf659536b8f3252438bd79ace0f35))
(br 154
(k 7 12 0x30d2aa710d51d66b11079d90e0f2cb7986187779c1c41d434f9622b50eb3a38619074fa54b194aec7981dcf643a0c09d3d9de0ef35d9430a7a1a750d61bdc1f50d4184455a3ea1a839592b435962c5aecf16213b071aebd7b84a95a4eabcf5079599aebd256839ae35d62868d75e88318679c1d3af721a277074e90735cb35eca5761625ed9c11d0d41cdc56b5d9e63)
(k 7 10 0x4fb2cb30794eb0c25a4b61b4759ac48e8cb4ee461871148e3e0ee88a3e86c745693b2509f4a90e2cd632da3aec4ea1a2c47d095cbd7647d869d24688ab68a2ecc30c34eabe4a274b1204a53cc6189f2b42aa7576f90c383c465af7))))))
(br 60
(br 93
(br 79
(k 7 10 0xcf1eaf31519aaf459840c75118fa26871ea4351965865d46571705ed0cee2a53589889cbc3897b4359d1c44c47d0ce24d5250ee47c3552f70718889531a264ed475989d222952e4bd6192d24b5123a96a04275961dc50ceebd7bcd5e707)
(br 78
(k 7 11 0x4ad134648e18cfa830f63799ed70817b9372a2a3a23076184735d9e18c31af4ee117548c66b35cf6af1377f88b9e67142c3de7679a2ea93d90761a3c081a19dc833188f3fc7fa232b5492b2f441bfd8a87)
(k 7 11 0x4451f0b1798552150f0d2161ef3b45cf64dd176193710b3dcb5e62c5510af7fb150ead0ee8f8d75e8cf658619a47fa1d8a42d5110da8cd44ad139ab140c6c32f58b2d57a4435c618f642cea8f5690b10b5698c31af44dd068391747b0d5e9508f20c8fa269597ac543854c4c3ea1a5697a830aecb6787b21c54b3daea3)))
(br 87
(br 84
(k 6 9 0x30cb118643b14cf045b2c8323d6232c8b67c346190e30dee6299ead1061ed1f33d96598f74acb31257bb2c7bc1c21e7e95c7d869d)
(br 66
(k 6 8 0x1c4cf0a3318e2b101f5ef3531847deec333ce29d0952c65a5e9350c659cb53b0b083b0d7a2f4874e895a268713986ac448e8a51e5a4ad139aaf546c5)
(br 156
(k 6 10 0x5ea5444e6a2f46da89fc2568fa269f5687f48b3c3dc87419195191eb11862b4bd5191f1d52223e18daebd08f9ba3ec34a9630b1222f52a21d62c5)
(k 7 12 0x13ecf17a56bdc28e61af52ac50cb186f747cc626af747c8c9aecf389430ef1f35c204c65eace161068762a743dc51cf741ac53e1870b17ac54a85e8eb0b26acf186c54888f8599871f4deaa41ea31d1ee8c8619bd8b4510b5ec941673741d13a385320c3598cc37b8b9a0d4317ab385cd53a3d))))
(k 7 12 0x10ec51528f8bd2a6260f59ac4c8c952d70fe85a0c568d710a8358b14514a9ce58a085087a3ce66ec541af546cf021aff45cf358a3dee26abd2b456a1aa923246535569355e952a367b2c33cc55694347c95a0e8f9964ad1f32e96ad4e88f08fab59e7bb2d461068711d8fa7ccf54b0c35d628598a23e3fe1a3155a8754865b0cd711d8fa7d3ab3)))
(br 140
(k 7 10 0x4bd1713b3b3fc57a760a5adabe2e1a485799862ec436a2af7fb14274519631d2149c9595dcb54e14396a75ae21cc32424389ad2d574e62f730b18e9399688756d0d5f0b0af5293e2ec2b47d1b672af32d4615156c58a263d5955e2bca32c5974b15e3b9ae65aed3acf)
(br 150
(br 98
(k 7 10 0x3dc950af4a84dd0acf51af42555e3dd4e13a42b3d466f13a2bed63045395e56a449d9a8af28cb329e8e871134acc214e6f33d0a19e42d1725642e6ecf37a1546b10cf398c30b22c47736abc2c91244d3736b3e72a5)
(k 7 9 0x1c4af1865390ebb053a75864455e2b49d5d888b0cfef713e578a75d8b12ec2ed630d44e5259c28e1b371632b28b1367828d9eb109bb3d0aaf26e2bc9da1b0c4e850d5e9520e21e869d31aedef351629282f487a3c95661eeaf2ceb8acaa7a18b128caf12a1850e275eec32ccb9a86bb9b8b32c5370b34397a58d0daf0b))
(br 50
(br 84
(k 6 8 0xa51ecb113ead176186bb13eb183c746297627e2627d461e68ba3c9f1aea3588c33cc94a6b1715e4853565bfdef0d)
(k 7 13 0x57bdc42922cf122bb1620a7609630d2b49aabdee35d9e21aa72b5767113e618f322e3193eaf58850d3eaf21ac37b86f3fcc35d83dd5e5ec4c17b5151cdcd7679fc5e8294adaeabc4a946bd9287d1ae538b351af5eb0b14a11d34a454e1628f29435cde349ee2530d43a455e0cf86a1443abc2962e7999e2953543bd429ccf42af546c5))
(br 40
(br 84
(k 7 11 0x10d0a786ac44bd0e2bd6251b147a857a764b0b15e65837a4632c9688cc45799725223354e9174d61af70b1a3a52858c37b858c1e3a2eca3ac48ba8e9abde1a1eef5252859627babccb14748d5e659845392a2ed0e7bc453b55)
(br 98
(k 6 9 0x3d4bd539669d14e2f53abb15d47492a6abd4a817b2f3790e6125e4bd133dd0a44d2fa5b3d3aaf19e33cd74350a21c855786f274af095d153542b3d7aa3)
(k 7 12 0x2ec1fe97abeba8682bdea1ce4ac32ed3af7071578af29c27d6627d9657a765228c950c69d5d84eabc4a84398d3abb7b8429829f1622157aa30c1aa842b061aa5226929371eb133e94b25eabac4b7a96bd2ee621eb371625db2eaa6ba759f3509d2557a28c59a742cd3aaf1462ccd74eaf64a1314d57aaf294a715e4dd435d9662ce4a1767b1aebd1eea798a75eb0b)))
(br 170
(br 30
(k 7 10 0x33c2757667c445d99ecb196186c542d5e1ed7695062a955e5489f1294d586a9868185767b15ec306157a7ccf5684dca77ab0c45ccf7aa22bb19e41d86af057a966a29552cb4ebdc42d66678cf1eea96587fa168f2166b99e9d5d8f73fc868f7171521bd8a2ec95bdcc7231eb0b12b4eb3d5eb1)
(k 6 10 0xbb057bdd4a2156233cbb568cb3d49abdc578cf6bac53a7110d2756225686c5c6bc8c56c45eea90a92ba4eabe4a1629d7ac2c42829616919ff251fe91cad5e15ecf14a43a75eac5))
(k 7 15 0xb185cc45d8568c32ed3af7a187bcecf52f58b4525e25e79bde864a491af58a166af13a4aaf617250c52c55e0c57babc8b8c667aed5a18aa72227ab0c58acc2c59e7bb2c42d293dc589ee3d626cfae820f8331bdd0b4a489a5ecf0c52e91358df696af0de1c4f635d9e2c49ba0ea1bdc95b3cc6bb4e82ca749113ab12557b350a8a4576678ad11757a45ee2458b0d)))))))))
(br 140
(br 75
(br 98
(br 88
(k 6 9 0x126d70cf29507170c7106af8b8a8a9dfe29c834e59e6bc34679173fccf308679ff033cab45788fa5ed70c2af0ff48eae97b3cea24c49b1cd726e21c9aaf09a418839bb3cf31d)
(k 7 11 0x29ca52b47fa2e9799e6b1ae8b99ea313a529662cc8357a1c2ec5dc5e5a186a725eaf8ea5425e6bc8d1707e46bfd3a4bd17042a4abb46bfd660eb1d2761be2e20cd76786f3fd2328a755e1598fa2e7b15e8725e9a88d91b3c33cea4391f46bfd5a7903d985fe6b9591ec2bdfe8724d5a1ae256757fd661a272611e4a5a5e510f248c59bfd2f3a91f4389bd5d2f67d663aa9))
(br 103
(k 7 12 0x1ac87146c325a1af2f3b99632cd75790e9d23a27c53bcd8e47d0d29c8e9dd86a92463886b28cc224679a06419d4919fe8d3c861136539a49da568fa5e6b13e468ff349e48fa1d8e1470d24251c5c98cbc5292691c7d96ad26e56a9a969150da8ad352d97a42b911d9b906434ad4754e13a9b10691a9c91b5d5e23cd7818ad2670d4763e3cd2f13a29d025288329e771725e1bca58ec7e5ab1)
(br 143
(br 150
(k 6 8 0x2549d1662ccc628cb34384fa741852a4eaed8617221d5a4907e4697d272f0a33d98612a815d835a945d90e4aa053a17d6317)
(br 59
(k 6 9 0xb324c4ab0c13f4d1771d4ac8c1669f30c6ba4e9a24c9193e9d8ecbc13aad638ad4742753f215984ac747561bfc13e9d599862546f48d7717)
(k 7 12 0x1170c740cb35d93e5465e5962e9d058ced597fa46139b8bfd238aab45393e6b89325eb156d342ed46215625664629c56aec2ecb39dac5ff0d12652887568c70613ab0c18c8730aed2a4ec43d6430cb34f9972f4e835d5a599524e8b329caa4b1265d8a759985631d)))
(br 138
(k 6 10 0x5895a4b4409624eaec9a90e125599977149ab60e25ab12ec1dd3a56a9a96a4daf2f18641d76274ad15abb978215770d0b34993b81ab562ff)
(k 7 11 0xf335c2a8774e9af2f1377991d9d8cb0774ea041c4774ea4e5f070d2588b1378b12544a94681a343e8b159a7503171032bd2a4ad2f4356227c9340c97acd3aff032d3f07798cb15a79c1cd797857a54bb0b340a744350252ac62e09f83bcc4f8bb35c58a7cc62ecd7438c32ec65b1cd779cbc4bc9f468a5186955388f20e659669f1964fabd2f4e8612e423d7659a04a558c5e5b33)))))
(br 70
(br 103
(br 93
(k 6 9 0x1e424e564b6268fa7c45cd781926a30ff3493b544753c881a0cc711f37126d730ab48f90324dae495374791f0eb134dceea924a24b2d47d3640d064947921cee9d)
(k 7 12 0x14b14ec311f5689d5394b10b3395a48daf1f14e6ba4c8b9af0362a8c53889913399e46140d5ac708f95881cad061272b44c38c7d3e44c4d8ef37798b2a7d721ae931e645d066bc0d46c105cc7cd615a9327d133b89bb1d1e30ca31471f266369fe79a4d4e24c49ae5aea9))
(br 93
(br 127
(k 6 9 0x2cd071172a33747843a0c43cdd6627e86d460e21c4a8f3439a54f3b12a8b98e4ad3743c0c12b3b8386390e5398a83cee1a22e4f8b34398e5394b8390e9b1f)
(br 107
(k 5 7 0x40c51c7c54606246a38fc5c9684b69b5f8986f2b31f43c2c44e9a8f849ab65b2f)
(k 7 11 0x40cb4206d691c7c5366a2664d1849d316fa0d2a3205239d8810519be9b0b29a51c8e3ea7165499862062e2044aa5e93798a7a773526af35392f14b8bcb41ae9620493a8cec255595365f1f4fc1c9d89321c6f9b84ec49bcd1e37cde462b28757c9dcfe164ec37a47038b8a6a74a6cec5698a0e53b2d978a6c2ca6cbc97c8e3ec7)))
(br 99
(k 6 9 0x49aa43cd5248e069d09f9d92f4e84ad351748d4f1f14e11ea925eb329de629c49aa5ae4b4a6c7ca6aa30311f54a9d5b0b1e625ef35993953903139969238f8ff819e55ac5)
(k 7 10 0x15747c7993f070abc4c9aaa44d58a8fa8e2ea714e4ea1662bfc8f84fa74c58390b09d4fc7dfe1fe8fc847fa3f4b08562891a2ead8fa8c839fe3fd23123acc3448d3f4d8faa54ec30b34e92f8f823e979bc97a4d524bd3ab38588fa8c8b9e651a9d8ad7))))
(br 103
(br 78
(k 7 11 0xe6818d751b04898eea71023b887498c781840cc596ad25e8992b32cc535c6ba5689955314d73c8f6964bd132467fd9c97cacd78a92b32cd781abc6b93735ed643891b5ccb5188ba474d89835d5f2332e5ebb2624dd1e1151f9f48a977315788f819172e68f26e1ce2f316589f16b8ba1691abc9993f91c0daeb1)
(k 7 11 0x9b2ec868ba36abc6b93e7d10345486b155e0d74d5949c8d6868fac560a941744555e819f5462460fe26af03f45c85a46d757a6c6291735c8acdcba3ea8cf20c545a9c9b091c555e65a06a336ac490a261a50e4dccb4bd1327cc208123cdc62c5c8722e9f3c92d2bc86a2ecb0d281a3c935d8919a43d92397a6c48d1357a7d8e42d3b177172bd0326e8bb2d46ad))
(br 127
(k 7 11 0x184870c2b123a9521ab915e658af32cc29d043ab59661976186599769d0afa6a6aad9787525e871714c5514e61a31d5b3b58c54474ad0ee9d598b329c4a90e2ea3a2cd032c6733757840d1e4e50f3729d770b1598695a4e89d618875d8952744ea4d8e2b6a1d54b2cac43879185152ea46ad09d26e566b6a8984ba91c740f287a1c355ec5)
(br 107
(br 133
(k 6 12 0xa6a4c14d3eabd26b914f4bd26096a9b2f53d5740cc69357ac44983151e87126b18eaa458849830ac4df4f075498ef2f5991722f5f1634f25a204873bcbd7625e3ba067545d5e9d)
(k 7 9 0x9d4bc548af24d622bc931dd3b2312f4992f15f2325e935888724d3ac52be15e9d10ab14f8968af4ea7c1acc25ca4e5e2742bc855893a9f8b862aa424d8eb109f49ae5e7331135789f519524e88693b5f1264fd356215e96ac44f90e9d25a4e8bb2cca9096b10fab9a6a4e5f15))
(br 99
(k 7 11 0x226a90b36592f45d5e48ccb24d5281a744bc9640caca46cb13991a5e8babc979e69da4cc2b104a9635f9189d196618b8a910ead1969d97aec79a2e40caf4bd1708f91bcd6215f174bd0e0c72315258bcc96cbd26c509c985622b49da9a43a765f15)
(k 7 11 0x13ab30612a53acb085518a34e9216192313a6f15a4ea0576a714a2ae97b0c97b2d3a28c9ba5aa6a1ab95884a93a8148c6f0de536464ed45761bd232949792c538c3ad9dc21eb6a3629352ec9ad551d26a8eaaa5d0812c6d69a8b15294da7840d3535296273985abc4e94e0cb4f95e9d10d57a9e2e17254a7ca713ac3798c332c5897156abe2a30c870af4ea0497a4d7707)))))))
(br 145
(br 70
(br 107
(br 93
(k 6 10 0xf744ca31364951f4ad1349cbc8fa5e4f206254f73d8751ef2949a3c7aa5662875534bd9788fa9e262f51f14e20ca7638a931d7dee6f0f5495ee8984eaf492cb51f978832067a95d46cf)
(br 81
(k 5 7 0x4fbdd1f2ce92b3c2f91f31a5247e2e10aa779831c7c53a75373d59ec5)
(k 7 11 0x3dca907bd44c556835c95131132dae479a5e1f8979ef2547b1d5293062b3d5a1e4f75ca5c4b98e9b089a4d5233d1f09d92bdd136082a63e9325e2a626cf23ea187348895a4d2e53552f75c825e3e930f289b3ca192242850ce72560bdc898d644d069d5ea7c54827b141ad7a9d126a931e262a45492eb912e428de79b143d9e62871f4baf5eea7)))
(br 103
(br 137
(k 7 10 0x97a743b8c55295a0da7717d529317647d8e51cc79783baf51f60a7c8f92b2457223e91568c12757a1dc57047afbcd769b0c531de6a718a349ea29e3e0d2a75e89c94d515398b94e1a5eebd2f862a9c314bdb3bde4aa3)
(br 143
(k 6 9 0xa2ae4499764ad1e15a5d973674ad362b4b9304a92ec5ca5cd72f17a8598a2ec4b8aead9b8912f4c52b54ea3)
(k 7 12 0x2ecbd28c51c34349ea4c4869a442cf5214d2c551a9c519ee28ca71ee51a0e760c57ba6ca721a5390d41a8d7a2e4a717aa32edeb3709718e5399c9ba3c9b92e638bd53bce42090c0c90af68e8ba0c24abd314d22f4c5a2a9c6298337519254d48517220cb913b2549d944baf44798a12ec592c0c5e972f5978c12e4bb3144957a10ab92b8bd2e4da4958a9b1721a52f5d842d5d3b60a0def2b)))
(br 99
(k 7 10 0x2ec1e7674aa9c569762ec5d85b79bdd1e27e7fbdd4f4314e5488f9d88f4bd0d81cdc9098a0eb2f25e9b24297a3d764a48f31462d9c96a23215388f4b44794e937bcac47936152569768f075569769b29a1774d348bba2a9dee2a41b58633a9c53a7c538a6a3d52bb22e5754d3aab52b1f0ad4d8835d8f3539114f85494ef30c55d9532f1069f49831a6c5d8755494e93063a1a7e3f13)
(br 93
(k 7 11 0x12b047d7d2b1f08fd14d7132424ad2a1313d529a6d7cc58987b314a3152958fa9c5444eced1f0958fc5d1e125436069b2be26d8b1f4b87997a19e3e9553bfc8f8ff47d3657c245724a8e31f1dc89a864c63e9b4f8534def30d6f50ce518f71f143379fe8328679b154e4dd2b1439face1267fced2d9593f45dea8322e79b151ef7)
(k 6 10 0x12b1f18a8589f25e3eff0910a3286afd756735a7e3ef704b95295959fe167a694d56aa44895aa38f8ff18af550c5462e2736709128cd63dc5ebea1c7deea7)))))
(br 98
(br 107
(br 103
(k 6 8 0x630ad2a65e3c90d51a4c24a7acbcd62b4bd7b8a92b4f27526e418733888f378418e75746c41cbceab1)
(k 7 11 0x58d7cbd0bda3937071278bd3cd1e420ea4a4da1b4795ed1d6229229e569b8511e64abd7babc4a87c8a2bd57dee4354657cbd58c7c25652063969574bc3a8c71f8ea1b5f21b29588358aca45ee4a8f2af29c428951e4f6b15e9bc1215eabcf24a4428f2bd58831c7d4628c5a55e2fac4750a9abcf258af65e93))
(br 103
(k 6 8 0x14725162a716248441bde8a28ef597cdc2443cab54629c4bcea9b58c7c418f7929213dc20eaeb11065694aa3a28529628f818650ea5126e2f5062bce2b10754d818d7a79418fc5e94a58bd65f2b)
(k 7 12 0x23ef714647d2a17a757ba9c8f9212544ac6b26d7b2f7f8a1a568f9ec958329ec6f18e3ebd7baec2c66e254b195899cdc9791e2c54f2b7f8511d428af45ebd420c639d87b0c69b5ecdc0db4516f59e76533d81e4a541a752d3197b2b7b8589ec3c98c4a8f24b18649458a9cf631984516aa9691d4b52a3c9de3eaf0a92b4f229d1f23a96a3ea54a8819272b47d62c7)))
(br 84
(k 7 12 0x33cd747c33d630d1ee589b458a740a751c7cf7618b163851c7d964ac58c7c4bcd651b2d9e19eb16b9945889d2c62e2c5ae32c224758e93ac30a7619aea32c63e4352b28cb16788fb0cd77bd544ad8645596638c37b832d3a9f0cb4fab4758f81de3e5ca4dae23cd715a3ac7c65c359e79)
(br 77
(k 7 12 0xaf0eac72e428e3e03ad0d225686395bdd5e242a715e31857cacdef76baf43c92a3cc79bdc794e826286da5fe632423cdee519bd7abb17a3dd1f9688fcb57618c0ab694b57a6f6bac41e5765283c9d55a295723dc489ac7b9463deda9a94486a6a4c50d35edb2d5e88f9ea86ada5106936d54275ea7921a59e3e29c3cb5e564ae6a4acd7b6cb562cf)
(br 154
(k 7 10 0x4aaecb14bc2c61a176952c6571712b5dbfc1eb4313a2be8697cad76f710d6592f3dcb19ba56cf07b9ec935d8f74a56267b5c2bd0d0a1a75ee3ddfe97cad7617a58a0c47cad9e29ea187a33e5686ac45d87167ab44bd7626f216796225692a7caf7baf5ae63)
(k 6 12 0x9d1965797261c7c1865698f1f4aa9c97835a544bd593598e3e18daebb13e79844a7dae08f47ca2abcd74e91f569ec35a7d7629d86f70f75d91f6386f15d8f95e7b063b3cb5aeb1))))))
(br 98
(k 7 11 0xd70b194c1c94c7c166af24e0f3b23a244908a3abd1f4ac760e7bb0c11226c772c64959cf31d8fb3c1866bbde4a18e9b1aea32cccf1225db0c59a4e3e2ec56acc5d95e11337495669303ba952224d76c383cbc33d1a30ccf2bcf633d0725826d5e5dc0c5da8c97962b33785192ac35294f14e9129ebb26ead8a32ce9f0d19e0c661906cfb88428c23cb3c959ccac5992f61c1e6b17)
(br 154
(br 131
(k 7 12 0x1fcbebb2cc9497aaf0b950dae5d9210e25cac5669f176598c72ccfe2cc635788696638abd0e32d4318e5d9966b1ef0d162b34fcec9992121c2e53eb159c5c29cbb908a72ed2a1225da8eaf27deec31767b8f7afbcc598b330cf35d8bd09f2b56617a636bac488a8646aee662ecc3176f335dee1af332ccc350e2b2f)
(k 7 11 0x2f656cf0a735ccb868cf3ce56f71962ae79a9ccb3589129ebb3cd1e13eb1598af29c51c5488946bb0af28cd618d1e27d66b10bd5183591e6358b3cf79583caec59996539762f59ea30855c9462d68326ca7a6e6367ac4a794e65bde1b17))
(br 161
(k 7 11 0xb10f35d9eb2f1e6d7038ac56615e4453eb19d894c85862c5e6087599fc619669d1ae2e427cde21e227159ac421d029daee5f0718630e3a2cc4eb0c4eaca226e325978c34bdf31f0d74f89f20ebb619e61e6cb13e4bde6c3529292f4af13e79aec27e0ec3a3835c9f97c9427dae27d7661c1e22f7)
(br 175
(k 7 11 0x1ae87222294b15c851a9c37bdd964458e1bd77171aef30f386a5e0d7479587a98c588de52c75290bd51be63ecf086bdc49c7d3e5389f24d7223ea725e47e52b96798e47cf723c8b8cf41d173dde6a7618a7c5cd722f2b1e64092688c1c81893b3a5228cc30f6318a723d86811be2e14ea37cc7d768d)
(k 6 8 0x7ba1cf30a72c4bb40887888af2cc4e94f7caecdf17222978a3bce5628c6b2c47b946445632b08141c362ecf))))))))))))
(br 124
(br 90
(br 123
(br 119
(br 103
(k 6 10 0x4c44bcb50606f4bcb54717146575271309d4194b4f883569432b48597942e868396c444589f26ead5186d2362e46995cb42847d488771d47d1a46d56cdd264bca1cb485cdc47a6e96cad0715)
(k 7 11 0x4c44ec9464cb44d52521e64cb4c70b11e51a1c48c6314530a0e361355164696985469f1354952d8588d8bd91d152d88a4c96a568581b53a30a8d0e44c4ad2d30a8ca2c8d3e28f2d4dc28a7d5ec8d2715020e5e8715d4195d4b5929388864cd4a5c952d8584d9064389b9d527478ab1c1d4649865e28cb1a0e2a2bac94b496a6f154984c52d5798c99a0ca6841c546143a8e2ecb))
(br 77
(br 93
(k 6 11 0x4542f6b695c5ca19e71f13e4994579c4c8a92b47ea30d0ae97a6388a1641a2623eff42c8fcbd274b25e2872f88a1a8ba1647c8586f8bc35e72d22285a5627e26126799a63f23)
(k 7 10 0x22691266899138592b7f8a2a2b1322b2b919ec244c62145ea8e97c56569325e4450a44d2b2471b23f2f8aa7c44e5244888a244de1a89a4e9645d1113f1312d46a230d428a1a2691ab491a8624e1a2469f89d1e2ac704ad27159783dccd138b893214a5a6f157f92d44c4bc35e6cb))
(br 133
(k 6 9 0x24ac712d92aec3cc9363893061aea2a2377386a0d5f3715e177431e73786a9c6399e3243d92926a989827b41d2c9ac555f13)
(br 70
(br 101
(k 6 8 0x9492986a1443c86bcd1e45c8721ecf5190f10d9ba1ef35398433c45d1e41a1d460def33fc79a275f43d4ebb21e11e8fa4af38b854546cf19e9325214c69a8bce1a97)
(k 7 10 0x2871126e20c34bcd4f0d14e49c7c27d0649c4c1468587828e6e8f10a838689389b3c4bd23a1a2e29c8308396c3e560f324d728f20c519173fd0679a9e1a25e91a5b2513e3b8f324d1eb9146919514d5e6a78f86914e611254d6236917a88d1626bb))
(k 7 12 0x1230a391c4c979fe91a26772568f21a4351521a6195a268321a4366e126c927e3e3ce26c726e1774be2a839588310aa30f39ba96931064ad0f3eabe26cf1493b87fa5c8aa1acf41aec7f913678ff1128710664a4cf35285db3d46cb1e643515958f30be1423ebccad9ba8e264ad0d47c28d0e4fc4c8f98d7727)))))
(br 137
(br 103
(br 70
(k 6 11 0x29c4c5454e54e6f0a793a4c0eb3f2743e94e6126a14f5f94a4a910eec1ae8a32aca79cc7c4669a52d1992c0c4dc8719d464a4aea8a614e54ecb)
(br 119
(k 6 9 0x8ca0c8d9069f122ab04ea84bd958ab4f95a256214bda3d1485acb3945506a3033d964e1d6ba47c7d5967246c3e9e62a1f43ea74ad8c9390779f93a2b49d33d1df693)
(k 7 11 0x13913b0f139454fb9788aabe1e8711541a3ec71462b4f34992b1224ec3c8aab55f37049947378d9821473743d3a296a33589f0bd51a1cab271462bd3e3cd261f69a2669ba4f65127155687d90f50d153126a2868a55079a292b43e2a7d4ec645594b15f155684e9dd76798c12ac2628aa1a8357cde730b)))
(br 99
(br 138
(k 6 8 0x56bbca39924bd3e55c6c2072f47d9210e9b3be8e9d09f2ad364be3251c872adde51c37926439573728ea6cbe16af)
(k 7 11 0x1172ac4d51997a2e9d1421855e8186f2bc42a7d4e272af2068ccbc979e64fc9d272921a0ef49d1eba21cab156a71239a9de939cc7c21d3a4f89d8c8359063bcbc539bc9f12655a471f4692f23e09f3197a4c97a7d36bb09ba593f3bca5a8e64abed226b3f1e737048a1e3e7789157d2eba47cef4bc9f9de244678faac47d2653b043e94e1570d3aabe730b))
(k 7 11 0x465278ba748f97a234ee2f5191663ba3479a6e2ebb3bc3064e9c89d26c4ea368a09b2368b314367e4fd391e655a6e91a6ca39e69ba469ca363e0cb9482ae730d8fa361e77a9c03e95b158fcdd3a1231526e9329c9c93b174d8185034ea1f294563245c559271f1234995715778854cc494efb4d2c4d525a3d749ac5477a2e9188aa1a759bce616af)))
(br 81
(br 103
(br 119
(k 7 11 0x17a1e48127c83969843ea5a8925a20cad1f6969d0812ae5a11241cb6c659440d469a2b44b6caa8a0e6e17c731f4a5a0d3b170871a65a1425e99e724e55b0b1422746d1e68a2848310e49ab4d247c4d65e95c6424d5a4189db3cdc19ec64ed2cfb15)
(br 101
(k 6 10 0x15b3743c9689bd451b86a2e2a29acde1e8d0873c8436b2615448fa2ebb43d0221d5a40d1721c56cdd1b19)
(k 7 12 0x972324697c42e972509cc9e4a46486965276228ac9d179587d232233499397c9a94b9394b85c963e4548aab48ca16f39ba3c0d297159508d28745c87a068ba36560692b2a18786979c645e90a2149e458bd1a5e70b9ba0c1593495f0f2a28acacf3408814e8b3cc4439393cc8cc3d022bc735910fa19599b9251c9a6164dd172525ec3c871519ba2e3ccad4de163ccad8c82146125eaa56cb50d879a51aa7)))
(br 119
(k 5 9 0x43a4c1568bd2d3aaf056cbd262469f2ac95a3e8729c91a4d5f1514b4553b0b)
(br 87
(k 6 8 0x4aca723253c3c29d368cc544d8b90fa43ab440e5a8aa74a78cc7c5384561e92a74a79b892a749ca9e3f0b)
(k 7 10 0x1571f17a9a8cb868b923e2e4cba89565abb1068ba3e45d1f09d2362e8f0bd3c93a233258baccb95da7c0d28d9586f1773f8c881236ce22e91a166710ead11af31193d90e233173cc9692d274df0bba8f325a4b6be91c2eb2bb8f8f30d28717a43896a04878cc2c3799617a6143843c7c1865a8cc2d2916621d775134a361ea7))))
(br 151
(br 103
(k 7 10 0x9d1970f4552724a26afb8796b8ba342ae3f0b079a766aa6847d5a95a4d358a8bb1734315a5dccc5d8b956a4c10e4bbee662e686833ce5b19096c4455c568622a8b9991742c349228597b154185687d4eac711069282919289ba447d5ec5526ef)
(br 93
(k 7 9 0xb350e332d1069d0ad97d665c84691949e4a5cace2e9f24e2cc9b4f92e23c8cb2c928ad8cacc4d9671f2228cbed0eff196456862ce1642d1522a85cb53607996a6c96906b315acb8c9150ef2d13a8aa5b2512d43b2e3ec7)
(br 133
(k 7 10 0x13720d0f08b56906872064956624c81a6c81a0c535253a8794eace6e40c3586b81a4c4793652c5ecdd262b53ab38fabc53449cb63e24c8f22a81a6c9c84d2249d96a2ab39b86b1268f09e1acad246062462a9b0a5a743aabeba8a89d96ace4a0ea3590f152669b2ac3a8439572d488ab64a4ddec7)
(k 7 10 0xc72cd193ecef25a8798e4655e49ca44392e598c910f5d103438c955cb58e2233529a96c644b888d752d63bbd2627c9726a8cabc77a329aa4a494efaea5ac74ec7c2b56695865972af8f84fa94c710659abc569962b459a5647578c963a4e3224a8ca6e65bfc5583ccdd26af1961d464a249192b1d3621c438bd21d2e9312d43841a1d3a49b1ddf15))))
(br 67
(br 172
(br 133
(k 7 10 0x2ce6f270a70a779cdd9e29d377f89bcb61f1909d9b95e0a779907376781d567377fc9479879cb69218f4340cf31feb39b93919e57d2c4493a678b357cb64a24c27bccb353c7c8c8af4e64a19c106af30a3e5aef)
(br 143
(k 7 12 0x1ccb340c3bd274714387a321432cd7649b1c46a9caf86cec5d9513056699850cb32be1b5b3067249606ff11915a532a24e98e86999353bc4364e4b9765455b1949893c951981b3c87887cd496c659ef3)
(k 7 12 0x4644364e2a30d27665c65fe20696bec5ecac96c661ebb024c9796cac2b687277789aa0c9abee1e4dd0f21e4adfe8d14f27868968ad3ccd2a115a79053c9d3f4ced2609d48690f4dd270835094f5b2af3326ef39698450c8e2b4ef12b819851e1e479985429d049cae9a24d4386857996791a55a24ccb79d4632cf)))
(br 119
(k 5 6 0x11f13a20d5e294ff65c544189b18c7363c2ca191e19c8f41888a5d96cf)
(br 103
(k 6 11 0x85d2485c9424c7b8ca867723e145305272710385c7e4a0f38ca4e6e8f10f46824eb64d8cbec8aa1e46a163ed0f256ff1fe79cde328311a1e6a11267fab632cb)
(k 7 13 0x2170f1157f84cc8f8b9ff2b24ca692659c7e3224c9287586a0c87acc499671f85abc8c90d45e5249d173fc7fa6e2a127370ad479fe9b1373ccad4795eb385864a24889929d0632ce2e9d9032cc9385cdc649260cf39868933265a13a9b8a9342b49185c963ec71fe3fc8ca4e3ecb1e64645ed156642cb332cfb0c649856d256626d971f638f320e1e47c888937da0c8c91f4db2dfebb))))
(br 103
(k 6 9 0x23c9abec11f0b96a2b1f0d62349ba4cee4dd1e24d964ac7708f27e5b1709f7db1c569e73741c6420d3e0ef4323c8ba0d56ef)
(k 7 10 0x126cb3bc8f89b25b4913659c95769f1198f91549499c648cc7c2ae2aef4e88bc3459c94419664e91949cdc8196651d271f09d31956ef85abc8c8fb12da8c64998831fecba8c357624d252a24489b9975149c3448d5613a8d8bcb63e4348ccdc12737868479ec598eeab24e5b1f26e8b8918f849cdd1f57c941234355bbe16c7)))))))
(br 96
(br 85
(br 137
(k 7 11 0x23e8d3baec48c1e687aed063e87a9c4e616265762958aaf2062753e25e8fca4a70da3e94a91c2c4c94a24d0347d1ac59c849ca44bd267ab148683ea4e728cc2de6c713e878a7142c59cbbc4e85da6f634e411a778fc3e6a24ebb0da4d5273e93746ce5260faa127622cf)
(br 81
(k 5 7 0x11a4ec7c20e1643d8a21ec58fabc2363e45e6e1398bcdd06cf13a629272724f52288c5d9eef)
(k 7 11 0x3b96641cf42367b170c59b8c324cc526c778fabc4889109379ace162168b8f586a373913786bcd8ac709120e72247393a98aef0fbb6a9a969de4b441c643ba5b1f22e88bbe9640c8ba3f391379cc9c9111947d268d9eb3c4450d1670b639112962e4dca78784998a3babc24cc59cb1c2953a0b230a76b2a78f824e9d61c3c52e1e9cc2dde87)))
(br 125
(br 103
(k 6 9 0x9b15d5162645e5a86896a8aef88a7c117a5a565a24d1a22737107174dae4868899de8645e3251d17468954e889d1cd72a689c5d36bb)
(k 7 11 0x13751a264bca38cb5c2553e3bd461ea51a7d6644d8e22e9b24c41a261ae329f1429193e49a8dae9d11711a3bc7f4e5233d886a333f2332f49a8dae1feb363b144e897c9ca1986599474724eff2922cc8f9ea5e30d2a1947aa54b9519274e54589c5d3e11a40a8c2472f4e9bc478a3a391997a4daebb))
(br 80
(br 150
(br 103
(k 7 11 0x11f35c61bbc2ea6c0de34cf443d661620ddea710d8590326e8f9af0b4a90326e8f9af0b26cbaaf0318f447e168c853a1e4e5d0ba4dcd28d9e8690de651225d94840cf6419753a23ca73bc88b5c4aabc4de164650d4690b77a0cc2a3)
(k 7 11 0x7b2949aaf1e6c70afa3841d2dded72160f24d8f91f4650b6ba4c1750e638a36ba748789f3ce4e14a3cc8e8527b278c887a8c9d9e643d642ccc3879ae35eba2167221c6f93cf61643d0b0e643c9161a549491f8b98685a8ddea7))
(br 140
(k 6 10 0x4e8cf3ed34316970d1ae6794e43cd63e8c727cd704790703acb3caa1654b3d10343d2718e6b94ea59ea1b750d74e88790f93cf54e246d7628d727c4acfa4ad0f126d730d2c37a1e6bc9d9f45)
(br 135
(k 6 9 0x19ebd274778519eeef0ef9193e67c4e534510b5794e61867c4e8e35ca79188fc2e233d14e11b3911394a7b276789ca1c5393951b3d8b0d)
(br 145
(k 6 10 0x9ece54f0b13a10711495eeef1134998a1df1353b1c778a71323ad1c47e7b398590d62abc45d0b9e8af27c5793f458982bd8a29c9d77c4d032730b9282bcf64f97a3abdc85a4c77a9e22d7)
(k 7 13 0x18b3d052ce67b0b27b170b36b98e5395e1dc7b20d9e33e8e0fed731c93b3d261263fb1caf5286b86967a4e9b130ff818cf272c58b8f70aa3debad70b328d1a5ece617251266290b3152753893cf59e4a461d2d277b8f32bc629473ce26c733c94829e172979bdeba2265190eaf14ac7089c2d8e9315e61bdc2bc94bdc30d4b3d85a9c1074724e267b8f59eb3c52887578174be53bcc1bcaa8367b16730d)))))
(br 135
(br 70
(k 6 9 0x3dc81b144b441af435e5b0351b3c465ae1dc89a0d0e4788323c0d28343b5d460952e5e67723c3ccef134faec28c9d42dae47c0c287ad8871de265caed3eb3)
(br 65
(k 7 12 0xb3206d71371399ebbd5e2cdaf0b1662722173d81a949ca1d5ec51863bd350ef4d511a590b9ccf430e6a62c355ef723227cf38990d7b851cb50d10a175233d9ca9c4f89aa6e4d626464c595a541f66a35e5a91579113d494af45e93735deb39233035183d58b3953b3c35e6a539460c66190eaf4a97a1c49ebd42548f199693529ca30f74289a62a661a19f3526b13043cae6a96bd4438876bc653abb)
(k 7 10 0x619e63ccee4784667a7789aec8f91e6b8c37b881b5d136798a20661a3c4c92ad726b135dabc2733d778bd0ff3d185ee13d8f9ae5ea559e2269113d89a1c8f1ea5ea557662a8c09ec9d1927b1342a7c995d98ab3)))
(br 140
(br 65
(k 7 9 0xcf3cc99a16d714e226a777857b14a763889ccc86a5b0b6ba147789d3158e2269315ec50935995f0b6b8d728c45e566babd9f4b0af63857946c527e57a4c4f55f0b6b8af1aea367c0c619022555e21a874bd5710d40c5d9e226cf42c4e8f224e7f232222bc6f444aa09d9ed14b940c5c91cbdaebb)
(k 7 10 0x27c274935993ec71033cd46296b94fb3c44d0367897a966b27b134988b27c9b0d627e26935284bcd69d0f3a7a3e97a4d6623e67c0c478fa9351b5c8890244caa5c89792a8f12f59a1dfe0a381a3c4e9dc8b8b98fa6d9e12f92acca325e3f99f132e5aebb))
(k 6 9 0x95a3e89bdc9589b3fe1a3dd252547bae63e0d6f747e269f18a7b892a269d5d8bb3149d11e9351913035d157a57cbd88bdc2f51f89a753ed70d747cef7b89327e26c7))))))
(br 138
(br 123
(br 100
(k 7 11 0x8762a8cb932c6293e4eaec4e95a13751a468f08f18e2e9da468362abc52471196a34893a4d4c55793d146c509dcdcee65b0d4a48c9328c3fb0ccb56861c9c4991751836a8d867f5cc7c6598e5d8534e2bb15ad74f89d2b4c527a9cc2d5f13)
(br 80
(br 98
(k 6 11 0x51a1d5a18c85a5e8712b43ced06af08385b5c6b86941834a8d5acf08722c775691b41b0c14a6314641a1d5e679870f03cab55e17a56bbd860af9d9ec632f5af23)
(k 7 10 0x26c67bbc43922c70ff9ba46af9138588708796b2ddeaf028e6e914d84da4487a8e2626c970919ba4c2466ea37789706f679fe9109b9e54628c9348bbd9657c1edde7927426eef49891bbd3e51c4ddde9313f234da45aebd13e538a7858a1c9ca3a870b47c50cd22768b2314e969418fc3c122a35e89110e9d5689ca5a610f69d57cdddec3))
(br 135
(k 7 12 0x2e4cb1962b450e5a9d77b0c3154e25a9156935315134eaec30c4399ead2569d9aa1616995a758a31496a4662a6ec377abc5d8bb19e33d724b50d47d77433884ed4353b0cbd32d1f3f829d7b2b1871f628b90f6bd07b91abccb77a5c778779967d51851b3c27c7f77b0c4bb2d5a27421d5a44d3e7142c4e92b44d1f2f546c55d82659689cd50b03ea8d7a47d86ef1395154621d5a21d454eb155e79)
(k 7 11 0x4389167877a4526ad04d9decf15acb48856d0daebd093659474ad9e19f436bae447d26276a3cad46a992f031b5e56cf27e86bb0a732e1a14e7f2ec9f8fb0c95a3e2b49f0f6bd778a52b58a29d1f6189791e2bd8b2b18a2e65e1c4d31f5d89d1264f842cb46d3186325b2977ae423f3b3d8c6c504e9226f4d87d1ed8a27c97a4c4dc3cd16be7b77af5af23))))
(br 137
(br 100
(k 6 8 0x9d13a2766a2ac876288ca744e50ec587abc558935795a2bc97a1cab4eb1c5995614a36a4cc557862a2c9356862a16af23e568af47c872aaad3ad7)
(br 85
(k 7 11 0x6d8db1c36abc2f5ae339168d9412855e910a563863a85222955e4dd2f07d2463e57cd497a4c6ba953a8702858b0f578a110737678772846299c49a2c9d07d62abdaea3176778c526a62c3cef578932ed9e274911de9313a498525de9d24d8a5dc8dae79)
(br 80
(k 7 10 0x5384e95aa367b146b91b1e4518f28da443c8aa24ca348a759ebd2cc6790b59843a755ac70ad18e83629194f835cf6c59181166f21e6e2733748e5ec7166459234dcc64dcf6d78582e9373788343d02c51373787940c659eaf)
(k 7 10 0xaf97b1c528ef08727c52a4eaf2f4eb5c3c827cf2ad5789793eaf4eb3c5d8bd5393e4bc7798b23578bd17a9d232af678bb0ef316463150eaf1224e89d2455e15e65ab462a4ebd51b3c5d8ad12f59a755e4bd233bc67967275ea7cf30f0bb6b98e32c4eaecc709d12377a4e795eb5d3e1e448ab46bae44c93e488ce26aad3c8670f3434eaed9efb))))
(br 81
(br 119
(br 94
(k 6 9 0x1224eb0c9b99667a0c1b47d4989167a5c4eaac7d90620d8a1a4c533d5a50497a4f430fe67927372474928a48ec693cf4fa791063e93a10ec326ecf3c8baa929333d22a1)
(k 7 11 0x10e25ca149849a5ca167ab4349561f6872949307956a848f926ab6b8872844eaad5ec50936b84ca4c49b5d2e0da4bd26d755ae41f53a628c52868b9fd5a2e4c527432c77b18569fe5a244adba99419747223173f9e5f628a5161e48a74498796794b4eab54233c3e93a9f11143c3c4790e678fe4eab556c3))
(br 107
(k 7 11 0x7f50a1c9f0ab488cf1ec872acf226c48e32832ad3abb14a2e8da24c41a7c47caaab4e81b50f3b0db1724c9d56b244f90625a9f25a934b87f15a936492d43458caa96c7cbb24e4665e8fa4d56b913a13ac92855e15aa18b8a1678692147da8434b250e324a11e52647c3cab4a10cf5092657a3e9d558a489d1066d57b24349261a461578898faad4ac5)
(br 103
(k 6 12 0x136bd26e8f99647d22ad1065399649e568f862a0c42d2f5ea442d65d3c89334a5e3fab66ea126e3163eab0c54ad060d2c55387f65c3c1e50f50857cad0f13641aed3a4d47d10b0f337b59a55b19)
(br 87
(k 7 10 0xa721b5f03fc366f0b05d3030d10b399bb141428362aac2758a0da91b1656c91353f8a11e58a11e4194ec5958b3cbc62a5f2b21627b0b6282ecbcff3732c508dea78cc3c32cfe30c8762891c6443b15421727f21ec555836c6436879569fc17e6a8c9369d06152b15931f)
(k 7 12 0x192b30852f53a2e576fb23e20cb97d9fc4dcb932d862e4fb2cccb0bd59996793f893a44418fb47d0d5c997511062f596795d93707d5ea3e6710630e6e796283cacc4297a5b53abb0fe832e48c89daccc93fb2d3f0f18a315422ecad24448a863e10f1910e619fc61b161ea7)))))
(br 151
(br 60
(br 87
(k 7 9 0x13ac935c5599291b149b8c9598c948daf0b19e48cc94d841c3d2362cac2ad92122c948ea232cab3266a3252362c7c659663e865934679747d5090f27d3a1966313e8348c4393eb35684facc9348daf19)
(k 7 10 0x21d2ecf09f4b89aa229767b2c918ef1de9f1de9367848c934bbbd96bd02764649bbc4989d91b144e95ac96baac43d3e2ad0f6b89b8ad8cbfc8fb5c32e330f4bacc9591f16665c65fe47c4e95a65c659e26459a7465966bd4f84ae4648a744b95691ab5aebb))
(br 46
(k 7 11 0x19e62abc3fcc735d3a2ccc535c27d6635c6b9654a9d578af31d5b1909d5e83bc9ba6d22bd67856bbd965984eacd8e42c67c6429506c557a8463842a956627c48a568fa75762845a55141a741fc838b87f106c543a9445d3685a455ec9)
(br 67
(k 7 11 0xbb2bc4ec64419662ccd73bc26d7629493569671f96865abcb306949996ad8ca5c65888b3c77b2d7a464c70fa85598b332d5ea110f8c89f465ae284ad27431c9d6ba946ba463e272c777aac10aaf528af3688fabcc732d5a494834dd1f10f95a3ebb23eaf04f8ef1f55b5d3ac9)
(k 7 13 0x14aaf1669d6b8ad63c6413e4eaf5ae17b2b47d5e15a4eaecb33161e2f43799e2453e33cef49848d7a6f24ca59ec7ca19df259683eabc5d89957a741ae934282bdae933eae457a942cd3e67926ad8ca5c2457a2b5966388ca5cc7599253150b13e31d971957a84214ad5987fa749f5d9254ac3789d4f9271f578b320c59c9449c7d8e1bc4ea7c57848abcad3aa4daec9))))
(br 158
(br 60
(br 72
(k 7 10 0x10ecf1de3ed9ec319625c41996a1678ef1decf32c7da4677b5d3ebd12324dde21e67a3c833bd8635d92ab064c7ccb196fb7f90f47c2f4e265bed9e28e91ab491926ab6b89b2922ace31f11efb17acb4faec30e3e21f2b19265c7e6a0bac94d886cdc64a46d78588fb0c87a4648c936b8938faf5deaf)
(br 87
(k 7 13 0xc52f43150b6496191ab430d6b444ff24e3e958bd2ac55a749b9de3bdae93919f49ba56918c533cba3e8679ae77cb47fc645998a20cb330c7fc0cfe67cdc9a87f315de2eccf95c3c629af235686bcdd2b48d3b6d2326297a45d0f23277a7c9ba566b8d777c8d3b45)
(k 7 11 0xd710a21cfa62acc20d9e659376b87f1966bbbd3e1ded755820e1ec559af41ff43598ef658d7628bd0ef88a6acb67ab46b8ef35d5613eff43ca3b5d6612324daeab13e23eef55b0c7f9ae3ec41c3d3eb33ea7427d7a35c5b5f6cf0d73feda8f05590f0f2563ba0665b3c7dbfeda975681c53f0f1662f51155df6ff2567db3c8ca1e3149b91b5d3abb)))
(br 67
(k 7 11 0x50af4a514a50b1c2acc95290f19653bfc9bc2cc550abc4b8269fcaf6483f94eb3232af50a14464fb5d88ca0d5e4455630caf508ab2ecaf1f687a4ea146445cff43d7657b268a284879ae445deab2568f90677abcfa1571f24caf156c723e57b254a9d0cb1872726e539af0b508bb2bc3fa759291)
(br 100
(k 6 8 0x19663a941c4cb52abc528d75c88ca16a509326ae55e8522e6397227d762165d57a4422e9f23ec7618915d92b0c2a523e6ba455e9d)
(br 80
(k 5 7 0x8b9feb325ac72168c90b314c2af0a76198e1f55e9d23e7d8cf3fd966389d29d0b6195e91)
(k 7 11 0x274bd08f4eaec14a85578ad0c39d99ea71deaf488a735caf12d61bbd3a19e63ab4a50bd779766b8bb63a75f614e52a143fd4e286ff639236ba76328322e9d8bb7d8b92eccb18a77abe4615e3ec3dc8d769d288a52e449d1f48ea243d23b195e91a085ca1435d3e9d12324d5a1557a910c632e2ea596849a14ad04fb5e76a50a1bfd6648c4fbfd762bcb330a763297)))))
(br 60
(br 87
(k 7 11 0x314659fe87c345b4cb87c6433c23d92c58b830d8a6b22ebb26a65b3e1f2b0fe8587b1928f628c51fd0b87856c65fe14262a0ccb67cdc1931748d3649449cac95c8d8a15ab685eda523258590b33c9348e32d718a16462aa30f3e824ce265d45231f1377f8ab5e847a3e7f0a1488fa9d6186321c7b06321d42c32ad8aef)
(br 93
(k 6 9 0x10d47c61996fb2465989d4199617a7117acb4fc3c86a3e5b420ccb43ab4479969f7dbfc8789d2b6321c4cb8f81c6da9d196b6ab5f6cf0915588f256cf43cb6a4a914e96b51c55c8d5ad7)
(k 7 11 0x3bcc50d70fe62c3e1a35c62c3cfab30872ac9f5999635c8faad8a2076d2da9aa22cb67ab447cb3126d732cfe2cccf35d8a246cb10639b3ddebd0fb3bd866b8ef35d5643c4fa1ed75986b91f77aac27c43aaddec30de13241c3d3e2adaeb33ea743bd863bc43b2d9e3bc77b2c25d5acf1de1c4ef6b8ef65a7d7a24e64b5c5ebbd5691)))
(br 78
(k 7 11 0x47c3fd7661bec8fb5c142cf35e56294c92463e28a48aedf74919e284c96388f578509928f619573718e45d5e13695a859e14249d92918f8a12acc96bc948b99e6b90f33e563fc7fa6c7f99ec57d8cf43c9bbfe32830a120d8e5e850a328357857a5a8ca0c3ea8a51d22a16189a94a88d0d56ef)
(k 7 11 0x86acc65ab4bd17a498b335d8a196ad6799c47dae7799f2d0ab2b4ce19ead09336a965ac712d25b6d5690abb14a2ec65bec678cf4bcb55a47cd725a5ebbd5630c49849b0ccb67ab420d9e6b996187473fddebd508bb2ad92910ab324498a16798a830a130ace6e324618835dc3c8cb3e56464284c947966c58f8284ad7fc65961fc50b15deaf))))))))
(br 78
(br 150
(br 123
(k 7 10 0xad097a1aec5793e568af64bbc2bcbb4d8bb958bb04bbcd769b8f855d92af192c377c5c6795e5d8bb15f316b8c32bcad17ad70931494f537ae9ed5ec977c2c246399234bb5d7a0c977a140f72377a5d5e50c308ab94f3142bbd8642c6792333e872b26aa1c7d770f)
(br 81
(k 7 13 0x8bc7ca70ad5591f12233c2d42ef23e879191070f4facc2ccef8582963f1942cef8b88fc642ce6e3263f0b156ef30847e324de161e5df0f3250a42c5095626d2564c7e06af0aa5795647c9f59b5c558a73bd4214e778779850341a857acf166232957d87da5619255adc9c3bc6431a561e1bc91c7c46c3d4e10687cad1f67855c5d1915646c3daebb)
(br 74
(br 93
(k 6 9 0x50d318cb3c538919928f95c5c4c4f5a187119e6395c3c21ca1a7e1e26c3c90298c659efb12e3887b1e69f3c90b232859866227d5910e3da5c564f2ab7a887a7cab325231f22e87a16d7)
(k 7 11 0x85aac21f3177881aae3e2628fa5c4b94e20ddea13ed9e5644d957170fe48ddf0f2630b6baf443c4ba4e8bc7d3e45c87a3c47c7d5e0859bc3d1742c8f0ad8c8fefb679272ac3f8e279a5d4e45c4f8a787992852161230b4450e23e2f4b22e324ab2b8ad36c9ddec3))
(br 67
(k 7 12 0x1038f9deaf21677849e56779f71114e41c3d9e43c2ad270b6baf44ba0640d5e47d272867da3f0355b1c4ae328590b43d03216af4788cb3df62b4509ac6495e8f8f87f157275390f21e7321445e7b2722e85a234b77b0c8781648153c3e8633c5791f1714e41c3e5633d1911e97c5c4182f98c8397c3df611937a5f1725f0b2870f6b87726c5f10b48d2497a2e85c9455a9e3ebb)
(br 60
(br 122
(k 6 9 0x40c77906c31de81a1e43cd785abc2356d49c6b93f518ba1e35e16b30a5d4425c9fa3c9c67a6e2e35e162344b95e7120e1ebb)
(k 7 12 0x35c42daeab0c642d064ac4dc7cd781abc33e564f5258f90b6baec35d564facc8ba3292825f6d8ba1efb46463a2e6bc957645c7d8fb3be2e51e5f6d15e22e835dc659e2bc8ba06c722ed73bc879ae578ef5eb3c7d92b24efb26e2e54543106fb8786b9ee32bb9ed1447c57956ef35c558ef57c5e962ae4e156c72168fabe0642c959ae0e33d4963e25e9f7dc5c3ecd79ec3d7691))
(br 53
(br 151
(k 5 8 0xc710b6b8c98fabc8f8af35d7ab308fa5de6246d72bc79a465e95487a44de47c5b4aa48bed3ebb)
(k 7 10 0x35c14755d5ec985bbc3ce0615ea115ec985c7c578a1a7c2954ef3598af10657bbc42a4ea76194330c29ebeaba869f0599c52e2354ef35dc3c2458e1934b25d035794b15ea123e2bddec96189f0de4193e4bdfc20d5e4b88d4653f570a727d1a29c9f418449bc9f4bbcd6625c1ecde64903190de9b14e878d7379113252314ef34793e8d10629c79a7d1a64a457717))
(k 5 7 0x26d426baf44dc2f616d741abc3d61e232f3638bd11b1743dae3ed3eb3192136c98f89f245f6bb)))))))
(br 168
(br 140
(br 158
(k 7 11 0x31cb32ec6390f3fd6643c91b5d773b18e2adae3fd6633c98bfc308f2d75da4c9389508730a9d763bc30a9e622ac63986973254b1f29643d2e47c1ae8f9ecc2409ac8723ea29e576af08fb0cb387859b1de65148fd648fbfd235d8a308d20d026b0af2ceb23e9e5af03)
(k 7 11 0x2ec7911e418af539845789b5da54578cf8186ba1e7724d76a30d76286b21d8e598d75d8cf2ac979feb319e4bdae21cfb4c5febb498b30538c2c34a90e51cc63e3254b12b33dfe8fa5c8ba3e97aed5e1aea329635d467d12b10e67b5c8e39d66074d))
(k 7 14 0x10f9788326e8faad4741033e06fb47e5e3ed1f5188bbedea8d06b28e461661ea835dc5df62f435946b311f9e8a77aaee1e31c87a3eab23ebb22e25cbb87abd93311f61766bc8c236ab778af8fb26163ec6284f91f2721c9729d86598a75dc7c678795583092ea71e586146a75992b2567915646a9c835dbd421dde35d2fa592b1ad41324794b84aa5f2b504c908795a3e795dabe1f35))
(br 140
(br 93
(br 60
(k 6 7 0x24e9591c93a569b08f3ed9f5b18e4ad138b89348daf330d745d27ab913246d73d8fb08f93acdff3d)
(k 7 11 0x48cf327c2769f8784f8af37a9c2be266b9ee2e2ae92c5d2748c4f9673b7fcf427caf8b855a9caf28679a7e1e20c47bedfe3ecaba2e831369767a545a5025a4a214e20dff692c8a71fe6491c53a7c9244cd72266b9ec20d9e8bcac444937dbfc49c8ea730a1c21477378850aa774f8851dc398eea78790324c91a0c3baadae23c9b20d9ea3))
(br 103
(k 6 8 0x10228c8730a8443d42c3146898a76183b9e5aeab11740d0606741936954b84fa0c1e5069740e1e1e5aeaf)
(k 7 11 0x1fe8ba770f22e91b5c42bcc79b1c26e85878f393b0c27d0e2bcef29c49a1c296ef5794e9514e77a8d861e7131274fa8d672909f1ae79638a73bd8613ed75992b3243cb5d5f331fe5352921c3c8c251c5d5e1461ae267fabd9214f3c95653b1de623c4bacc9e843a1503adabc89879984599ea9e1e24c6f43c24cf2898932ad46af22e7988b9e685438a151a9daec5)))
(br 135
(k 7 14 0x15f13057a0c9528c7995a26cf17619f2b44d5ef70bd398f74b9473dd4218659976f51deaf15ec92485590e7a97ac51de2ac35a267b946979bc8762a8410653af4a3a46f55d8ff28ea359a34c33113d53851a9d661434fcbccf7d848c50cc5eec377c4491935958a140c28e8ebd7d840e4e46aec28e4ebd0ab6b8ab29d9e2ac8757b1626146ab2f452cf750b0ddf29)
(br 136
(k 6 8 0x1132ec639ee3dc50d1dde23d13137435dc8c1de4faf59e27a89b1c5b48797bfc45e261e65ecf5dbec31d5644c98a46ef5791750c24a871318e7fbed76c9)
(br 137
(k 7 10 0x3dc5e8c2cf51c27d7a6395e31c57cded727d77230c77993526a62a4f4114e94c8dae49c3792657b1497cd4638af6bc8d76ab18e13ebd6783bd26c51564faf5ae23448cde4fb1c979034bcded72624be6acf5dbec1de936b89f9989a93ef7136c75d9352968b94b0f7357bbbc4392f48cab6b9ee505318bb155ec9)
(k 7 13 0x3ecc91e464a54a33dc28e67a8ca399f4b4bc81cf66e18b253bc3166e18aaf9588d07b518d63cb15ae12e3cabcd777cf4578c377bde4613621ca346aec4392a35cef51ca5f64cd3d2ec28cf7629deaf0ef5594b48d5e5dc959317)))))))
(br 72
(br 150
(br 133
(br 107
(k 6 8 0xbb0ef7ba9c17a835791f1073150d770f05d24d7aa10ef49976126bb438b923e9aaed2aab018c832ecf431bdd5e25556c9)
(k 7 13 0xcf156294c947b1c324c326c819868324cf757824d92af2ad8e186ab17a55a6c61a0d9f3711a15e1759e4fcaf86b0d4225556a70d6559422ad17648a10b9254deab67827a6b57b2457a8456aad8e1670e586a11864aaad4f1f1560d62ecf43d926f76499e0f731926c92b49e91224d0eab63887286f74f4359127914e33cf243946ab2768b93d3dd5e55b2442844ce6b22b739215ee224cfa5a8586ef))
(br 135
(br 93
(k 7 11 0x47d2f14ef310653a522e48313ecb35ca79e89f35c97ae46ba0c3cca34b8711dd3ecb14679a9ea28d0519eed7869514a5f630c15e634a8997bc8c7bbce3e30d511aecf246a999ef795cd44f98640cc312af38f8a3a8cc327df628cab6b89528c61a4679cf54f270cf9a88910a9ad9d4622435d564fd465e1ae539bc4b8cb4f94f470e32311a558cb4fb267a20c4194e8d09fa89c5ef43)
(k 7 11 0x246ab17a5c8954f84f95c5ea1ddec319604aaaddf1f24e3f9df3d61a9c45c11a9756bcd964d4419234b83dd4c64c8e72ef5787f26ea18970df4338a9c3fb2c9a89fa1c7c5e95a2850a08741942af29cad9cbbd86f711f5795a938d713556becfe29ca30aa2ecf42f8f728d9641af41767a7bae51acf))
(br 139
(br 119
(k 5 8 0x324bd2ac3fb0c61a9c648ad2bc9706357b259613e55d5ec961bdc519722e502142c328e8ecf)
(br 147
(k 5 7 0xc33dc27e5625cab539ae40cc328c91a7df6bb14e28cc3959aecf)
(k 7 11 0x29c3cd7661c7cab0579763ec915a5ac37cbd76fb061658b920c11c919ad3ecb35d763dc5dcf54e08f9ad2ecb14655b3c63a9c3ecd75c8fb35d061bcc733c3b8fb97a7d964f4f753aeea28d1562ad4e31c53b2dee28d391cc28cde2e502971725585ca04519bd2f516786f27c48d1a12b3147d0d40851af4de9709f9e93d254a32a72fa8bec579234fb25769b)))
(k 7 10 0x2e4bb12f5d89b55b1c1fea2af0af5095632cb92a85f32cb946b3c29c21e4ebb638b9172a724e5453d28e46bb6b8a715ea11e61e6bb3c8c33cd0e35d469718e5d8c33cd0e35d46ab8f83faf4c72bcc312635d3e32cbb798bd264f320c194fea70fecb61a5def0d))))
(br 100
(k 6 8 0xda226c735e16ab089cd49ebbdee25e7ba267d0fe26cea8b8fb3d85abc4f8c74d89b578da0778991765a7d1abb)
(br 85
(k 6 9 0x42c85843c2c859df1349b5c4f9de22e43bbe1615a954f4a153b0c898f55389321c91c4e3e29489a4c89c8e16c7049a346d2b6261bd3561b3c2b4ca15a86c7c2a95b133ecd73c88329d1abb)
(br 125
(k 5 8 0x31c4d59632e7acf19ec321a46821ccf8985565a34818c733d1765d455abb)
(k 7 9 0xf731ccf0ff7b8f76b90b13651c4d9ebd236868cf29c53bde162f5dec31de14e3ab0e16af0ef8b85dc7e0630cad19627cf7216936baf54227c9332cc720645d0b44daebb46c8c3f9de1fca733d5a1eecb2bc6b996419477ab3d7a2b43f8a78587977cf41eea73fc35863d4569942272724e44cf38f9fe1a79067ab4f5658ad41851a269ecfc86a7af753a35770f)))))
(br 150
(br 60
(br 93
(br 86
(k 7 10 0x35c7998655a3c55a5c9b1af0b2327b8fe42c7f4a92b24f2547c43c652e1f68cb3c874d9347d92b3ecaa3ec4a8aba4c7d193492b277190839d99e5589b79c36b3511f68789b8895191867a1f2b19efb10fa392b2568f10ed725e67bee223ecd791956da23e93c3497a4e8fc644b96647d0e2cde70f13b33c871ecab6bc2eb33d)
(br 94
(k 6 10 0xcf35caca7b1f1f613e37bee1e5663e10f33c9f65a361b511ae7ba1a8f8872cc4f9c61f430879de3e2d6979238ba7df66b887a7d67271af0b)
(k 7 12 0x11f7bb2c47d8eb30f52576d32e1e11f2b47c3d44dcf6be3d6a2cb8ba7c4d91f2db1735c1669f7da3f2f3dea2991517a91f5592b47dee21f2b22ef50693d52f1f1f625e3eab67911246658cb26e568f92330df649c9b545eb171233ccc33899251c57eb31f2873d186a1d45eb0f4f88cb2c7ba2e1ef3587cac19e55c3eb213e49d45eb1f5787b33c9321e8bbd4af23e88aadae95)))
(br 103
(k 7 12 0x2544f90650b1c9ba3e49ca17790f52c7340d963ed5909f236b2554b8a1a6cfb2b31f0ef47cfb2d8fb81881a3c9734d443bc8ba22fbb6879c9eb33d63ab443465c7d3e21af347d5a27b1177812e7f86b2c49eb31f10b41aa29ebbd46bd095c3d0d1ea56c7e6a2849b9968fa544ba06ad8c835c7cd78589f085975428335c41a724bab536af)
(k 7 11 0x324c70c727cba3cd1764acc6b9debd046accbd6b8ab638bd57a4c9c926309122643f912a119247cd73bd2644aac2ccab939510abb6cf606ad638ad3243db5c3beda2a8957ace41367b9b87b8f87b6bc0cbd17a9357c2c3bd966b93e3bc87b2d463cca30f34bb2c21e7f8f9dec318630c799364351f4f9ae9627d1f39b1d5a32477a163f8ef42d920efa99867f87ce426a1464926971de4a8955e9855ef7)))
(br 93
(br 100
(k 5 9 0x10eb31666592a1675b1468cb2c958ba7cc70d6af0f345e3ef7)
(k 7 12 0x5ea8c18d5e951ae7ba644ac644f8878ac9863ea33dc8f86987cf54e1963dd4f294c80df578ba9cf75ca344462e6791f45d275e82e5325ec7e5e23e8bb2d0e2868fca48b93d87927868691863ebd22e1561e30c9345c631563eb95184dc5d1f4649a8c345d1f8cabd2a26a23471a1c3c28e4f170a719f435cc35ee97097a1d6625e4d97a8722e954f9191198b98649ccb2553f0f35d46fb))
(br 87
(k 7 9 0xf70a57bbbc5293d5ec2c18f294991728d4f1911f8c9de464955393567886cd41ac529862e88bbdee9719e45cc38c830cc2f777877b0cb30f7618f68319e3d8b353c3cd785a8428c519273d8582e49a9ebbdeec9)
(k 7 14 0xb31195997277a4c24d665e8c34aa9c29d7a25572cf19e0933ce1ad75e8419963cca1a0c7153c3586f706b98627d66898fa162f42361e4f5270df198b89ea4f1711b0f27a27a8d8fc65e64dc8347c438de46c3e16b313747d433be1ec353887b5cbd1963cd0f22ec98f9dec37b826cef4b8a1c350b3bd06bd67a8c3bdee3dd4e0f343a840dec985a24858c98fa4c1be2e8fa9d66c7))))
(br 100
(k 6 9 0xf74f49aabe8d889a7ac78598ab308fa2e1d62652c2e7a21e8ba273d62abc1174d8f793a7cc59e8a304d9ea7d1abb)
(br 125
(k 5 7 0x1864f8a59e92622ec762acc4a51a19e6bbd61a4a8c735d8abb)
(br 135
(k 7 11 0x398df3f46d46cf0c54f4294ff0d53b0c1ae61bdd4e3dca714e42d06cf0a720d9ec551af42354e8591b2369762acc5e91a6288d11ad727c27a89a1d1aa79f843a350b06f10e8d53b15eebb21a2f45e8f247ca714eb350cf6162853d0831e67abd77840a5c791869194786a858aaf)
(k 7 11 0x15d5353d18f0d0c586b0c53a16b307a94b0b9e8cf0ff1ff5b3a8ff0b0f643a2e20d9e61ab63fb161aaf1467b98a5087bb5c29d8abb468d730cbb0989137ab148fa266bc2d42af9e85da7c5da9cd706bbddde9ea5d7b23))))))))))
(br 122
(br 100
(br 84
(br 142
(br 156
(k 6 9 0x26eef23e47ebe9bb1c264f2d70c32bcafa6ec7216d73284dd8e6bc2c4fdae57c7cda9303b91e43c3d5e1946d63aec3c91310f0f5788730dde194438ab1e9e5aec5)
(k 7 12 0xbb0af31cd742c8321e85a3cca31cd718e6bc2d0f4aac4328d7a4b140b32ad635312659c9ebe18a5d9cccba5895abcef47c8fa972f18e6b9de7332e0657c47d2c2cc4ac1c8f639de57dae7385858b1c21cab6287349b5c58a7df6176951b61f51))
(br 70
(k 7 9 0x15f9cc4435e2283a272913d6b88f0d65991f3963c2c8ba521de9320d1311f0b9c87d9971711f5b60f291294f6233961bdc4a90e11e65c3d0744d3e27a89c4444e7f3922e85d458e4a48595b88ce5eebb)
(k 7 10 0x42c7ba5e91a1e2ec4993e2ed0ef78887515e639ae8585ce4629ee14b8fd44af26f0709323e77ce55f132a2f79484bd8a7bc3c31c46d56d74a94628c8f08f579edef0b2365789528e162bd761844992a757bc46ba6d)))
(br 150
(br 72
(br 93
(k 6 10 0x18f0b09f2a28fa16a3b39233cc65a469f1232eabe7b0f15623cafa5c1c4f98e62857e2e9f2bcd71321e89a2e08f1eabe16f7)
(k 7 13 0x3dc41d0324e2793963c2c4bd4b1dec7859b5121ae6d49aac83a263684da4c9494a6b1b418c6ba0e7a5d8590f247131de3fc5c106544d61ac83309746db893244e2e0d65d2a66d0d74b0d650a16530b7b90b41d130d79c9ee44e46630df17089a1e5e44e464a61610ea38b9b58aaf))
(br 60
(br 160
(k 7 10 0x1730744c21cf345d6625d56891175190f44c3fc5d5ef711f15e4f9ae265444f9568983847aac990b34b865c5d3e8d87aec4fa6a3dc599af4747e4e41c43d1e44d0f4fd0c5588f32cb335d3f270af8b9ae9b2eac47795e2ecaf1ae2ccd7ada26a31deab878ab2ccbb2be0ec5)
(k 6 10 0x6ba2ec515e27d8e5d8af629177bc4c49caf25d62095a8c5d770718e156b12655f0b0ef628c72be3e15ec515f1f3de262acf7156c52264a818d3e952ae4679aee1e156c72be1739))
(br 133
(k 6 10 0x7baec479762246b44d662cc6b966930d698831a4a3d62c718a58820d62284772be837b9ee6223e9ba1e31542142f7af98c999c86324c529621ed425d48c9b98f39106286993591e50bde52af)
(k 7 13 0x35caf15ebb15ec51ae4bcb16384bc932918b3957c7c316822ede6282b117657b162e16657cbc5793b9a98a93ac461bde53071627b89f5d8932ec54e6a2ce4eb16389f1330a38b9ad1f588359ddef351769b24649bbc91a2ec557c4c598a3618c308bbbe7a30abdee32c49c799fe82b326aaf58822f5b4bacc8babd8a45d2327a28c9f4498a1c5634113e818b379ce5770f))))
(br 72
(k 7 11 0xaf18e1df1f57c742edee1deab6389b1eeef23ac557c4c48dee628254cb44d3e3155f1d5dc3c0bb3d6b83e92f2e9ae8995d474554ba3ecf5deab6395d21e9babe26cea558779ae523dc778d7293ecf4628779ae7a518ab89c755f0b)
(k 6 9 0x2bc2ed8e126ef3155f1317662857c8cf39ec3c31caf49850cfe77abdee27a9f31caf24e46bdd7711057e7a89acd8e57487a6e2b6a13a818daf2347ebe142c73dcef94cf55f0b))))
(br 125
(br 84
(br 142
(k 7 11 0x111a3a6643c8798f118fd74126c332cbb83819562cb21ebb4f90745c8f47c195629f0b18b8afaac9f939bd8e18a5da1c43d76ab1629f16b28c8f27e4e2c60e97a4daf51014c8f1ee3e79638438f2c52edaf39)
(br 134
(k 6 10 0x236c318e61a0c23d1acb7bc5c35d0745d7646c41c5def11062a8dae1d447a346ba8c32ac6a21473fb2c438d75453ec722e4faec3f9471bc7f419761fd3e9cb0def29)
(k 7 11 0x9ab0def0f48c4e8bab0cc70decb275ee2c44d1ee639ae5da545d9ee8309f5d88d7bb2e7b17051e2f517b8c735cf7176639ae44e728d9e84aca14aa5f1741d1312f8bd453b291ee5144f90e55ce4f213b25e750bb30c8343ce6aaf73685998f1f0f29fa1ebb176639ae1775f1876d7bce51a43c27d865dc1c27d8623e91d7576f71563d9333dd06266ab5d88795841a673d11b4cd3b41bdd134fb1d3b11)))
(br 96
(k 7 12 0x31cd711726d274f889aad8f1f1274450724e2e6a3174f9176baec136bb8b85dcc61a25ec30bd6b89f5da6e22f7055d263a25f1721e296722aea31d10f8ea5f113f92f2731d1139c91391c345d82ecb57317113254f741831d1339559721ee83273135089cc351d1773d3cc4536cf0b31138eaad8e25e9b2ec97a468ba8dae23b491139786b8ece49681e607498e887cbc13e6e3398f139caad9ec5)
(br 78
(br 148
(k 7 11 0x206c3226c72cc45c9710744d97274f89f67855c5c4fc6daebd0f744cea1d47ba268d30850cdef735c4da86cf24aec519ee3dcc7136cf35d6249c6399f0355858b1c44e4e9f5991341d772d19e978cf8f8baac41bc58b3ed74b08d59cbe2e2cc2f8de3fac60f51)
(br 136
(k 5 7 0x4d4f2cf31c4b861a253e4d49b26a7967af4b3091bdd7a48cf21e692bb)
(k 7 11 0x3dd47939275449b5dc5c87a26186ab2cc3795683aee2e8921e3de2630cb320eabaed27176c58ba6428ea2315331d12f878bd2cca8aee2e4bcf724f2d4ccc45462e19f2314733cf76284faec58976cf09f33d76f79a8cb35cb32acbb938cf2cc33cba1caec4f976b1a8c5e5a0d797d1c4be8ecf1ae5d99e2ec8387f6387f27daeb1206cf3cd463b49)))
(br 72
(k 6 10 0x4aa26cf01ee2ea6e2f5112f3de2e89ca59eb919e33e4621f274d4c509f5189f5cd462e20e28e2ef71ee89a0e5f94aec44d9e13589b3d720ab6b9ef0d19f1310f4f99f1d48d7739)
(br 66
(k 7 11 0x3dc8bacc7b99eb921e27e2e21ef76598e2933567887b3daeb109322e49a8dae0f30f31d66c5089a6d9e1124c8892c573411329389f33e6a62d262ebb0c37b98e12eb1678b124eb34f886bdc4db3c51d3f075dca46787f7b887b3d72314c7598cf3dc89c8c33d7246c457739)
(k 7 11 0x61d061e4bdaec51174fa1e30dee45d0f67ae443d8ab321e20c9f8b93504d41b159e206cf2932f14967c8daeb1135628545869f8f9236b8d730deea304ab3c46b155627c81b3c4792e4f839a7e931758b1c83a3e30c4aaae1e2c59e27c6797e4619f3519e4d53f4143c4a84f8df415c85d58d462ebb))))))
(br 135
(br 156
(br 98
(br 60
(k 6 12 0x2f59ea31862459eaf2ac5992f3cccf30c6199f3517b23518870de3ab3c91af55e2db1d4b557411764755620d133be6a1deab2ce8e10689b3c5d94647d56d791a6459897a1ccf2f55e81)
(k 7 11 0x5048d1ee598869474d52346a654e42d2357a1420d4621ccf5393548c8590e79a9d762f45ec2c8706f21c8112506cf57a442254653867abd4a29c268faa314ecf4c81750653946cf508a11de8923a899469955b0486a3aa9))
(br 103
(k 7 11 0x1272345389ea357227c8d5d841cd435d3741c2d5e851760da2acbb2d27a8d5c8cb15e830ee20d468d14641a857a9109710665a7c65906a35e88fa2665a347f2ad722f491a6a88a542563e89923445969f106254ee6baad7623e950d78ea2244e6a7f0778f9036bc2d5e79037a8546558d71ee899af35319474bcf303cd1e3a938792ae6b1303cd0d5e1e546d73f8a323a830a12068357b5c50a9e16c1)
(br 93
(br 60
(k 7 11 0x27c599ae631862271f9a891264951ee8e7f2a45493d474a195b59996bd4f92b618d755c4444e4e47cee27aa95782ad1b1f4b823d2a8d2a5ee2a5af2323a476ce4d50e25b355453d938a3c9ca3a468d28eacd45354bbcc26ec3479667b89540daf0b)
(k 7 9 0x2665aa30a360aac919561235112a41bde6a63147488ab609514b4c179855b06227f0c1539ae7b84a9ec872665a35c53b05570b2a26b8d7608875786d435ee3044aabd56a915221c2a9dc91a9c91b5e7e264919692342c91a16a727c56d3e61a1691aa5ee8d))
(br 123
(k 6 10 0x10ea32f44bd2342e7a8690b1de9f5c92325e3be46859e57aaf32c2a53e2a50b4182f4fea31354a932af13d97aa59610a8d4d4a942d4e214790952f4f2af0799e89f2857ac111146aa5dec3)
(br 133
(k 7 10 0x10ea908943a8c599de0b9558ab41d666e30c5597a8310e5eace8e23c4aa0c4a8b343a848897a20c8f2ce3a793aabc18cbd5788708710ea941a2566d71522f55e6082265ac1ac860b0d2a2445998643aa4558c354d42c19e843acc21d666197aa123546a7)
(k 7 9 0x1232f4ab02ab053e23aa93055605d2ab042a64a5ca5de6b315217a9f10eab23aa911143a8dde2a4969e52ec30c1919e6182ab1466088754bcd6623460bbc8eaa58604ad1d86a911b1128ef31de4687b1967554c8e7aa7))))))
(br 144
(br 84
(br 123
(k 6 9 0x11abb27d2f27a2748d5d93d6bc8c2357665c5c235de1fd962229d19683a868d4350641cef0954bb2c4693a833d9234453522e972466f222a12469aa354ec3)
(br 93
(k 6 9 0x196478ee9f35c45dae2353f5113e8e92386b048b8952445763a651b556474f2af18635e2e29cd79188f9ed5627c61a9d1a35c8f15e45d1e7b4acf29d)
(k 7 11 0x79acc88b0c61886acde6236c31968d8832368d9a8cb11ab337c5c6095e32ca21be372311b119ea9c2ac836b95b4b94e15e4f94f170419ed5e0ca834f94f4765ac4538a32ce2e25e3cacd0e1af2321a51e3a655593723aef08da0d324388737a9d86c5)))
(br 92
(k 7 13 0x17a9729c1226b1e52ecf0c37b8990a74891e4baac1565d48a7d7624413ef7a1a0c4c94a9ea1a971e59e27caf21a97589c42f52f4f8bb13eb38b84ba9c50d2ef7618bb12eb15594344c4f92ecb679fc8b8f76598655bbc4f52e30dee2ac79a9c3587926a5d9e27b2d01ad3e53bcd23511864fbdc7984b9dc8f55879a2f4114357e7b114f9e5768d)
(br 76
(br 98
(k 5 8 0x1566199f471ef2f26e29459d1e9e30cbb7bc5c6b84195651b5d136788f28d6b46d4f23)
(k 7 10 0xcb2bc12f434e841b04a1cb441996793f8a74b427c87599e44b86b53a751abb14e1354fa7428e9d46a9d6649c2693b3525a25cf223ca74ea35771f051c5d9611a6b20c4bb2ca711a4ebbd860e335047d0e468d5dbdc5e89d538b11966ba3e938cb12ed7a1a74e228628cbb79c4c1ce86d717a5893acb3f8a70a74eaf447cf24189d65aed1acf))
(br 60
(br 172
(k 7 12 0x30c6b84b9fd6627d9677ac461865a8caf25d7af713a4a89512eb123e27caf3dc97156d7a1a74e223c5ea5c618bd4fa54fe3dd5f1137bc8d1abb0f39b820d7aa104b5ea544ba069d0bd4a9623dc57d1cc310665a5cd74e9c68620d1313a5eb2e6a196bb1963baf51acf)
(k 7 12 0x65cd42bd966bc8c27d9640cbd57d1c6595e196bd61bdc286952766a2f4ab12a9f13e4bac44452a1e69fad89f1dc97559ae9d3889697b354444892b473f82ad2e2ad1e4453e950ee5991e9d46aec2ec46c8c3b8d7358993528e91a222766b434188d11a9d14328ca1a748ebd2bc5e9461fd3ab1659116bb3c579861ae972bca3678ef35d56c5))
(k 4 6 0x17af714e29d7acf0cf4bac446aec52942c1)))))
(br 136
(br 96
(k 6 10 0x518ef42d4e29ca35d8bb558ef19f2750a2442cefac827ca37b99e25576bdb49e4858ab77ae41aebb29e7a284438bb7bda53aa9)
(k 7 11 0xef19e19661a86bd2edef6919e2f4c324aaf286bb7b8b3d0c47d86efac9e46194e1e57607921d871f4e8cb2cca716635d768d1865996235d762be8d539367a1870b2ecb11862be165d9ee6d1627b89517687196f7288b308332ca77bb0d2e21cbb2c4b35587b90ec350a76baa9))
(br 152
(br 84
(br 174
(k 6 9 0x10b1e6859948fa16a10b330cf3053c2ed2832ad3b35186565e6186f79785d98659a9c579762c52f59b5c36bde166f085a7aa7618a7628950ab4aabd7635c1d50655abc9d5886baec539dec31b5ef23)
(k 7 11 0x117259173786991cf49e9ef0d0a12348785a5e7988ba346193e25487258599964b58c7458c368e19458a747b9173cd4e10ea759855274f35da366a4bd3d0cb8bbdc8ea5e9e9177b9a4978878590d5589d435e75923a86855a2e47acd3ab137d444aa5e28f2358891aed1a0b337c5c51d5f8bc8e7b45))
(br 96
(k 6 11 0x5ea96a109f59885d2c85bdd4e19f4b518678c542d0e9d29c43a8d7630ca318659d1c53c8c8592d30ddf5950851c9c29de651aed56891ee67a166290a246a32ccab9386790b5190d7ba0d7699)
(k 7 12 0x1ee51b14b11ee28d8a24e859bd2358a6430caf09953acc4c94ebb85d642ac919ee995da441e75122e7f11b0b3bc5392eab6189521d7a1ac4fa8d6621c8b9e69198c42cf643a0c438c57b9bc18d2a51aac3dca38ba460a379941282f737da485d665a566a28d5d81ef699a9fd271462edeec510e519ee8d07349c918de85aed4658861a46970c591a16bb7bcb5329d)))
(br 96
(k 7 12 0x4399ebb27c21e6a77a9c67a065da8c565231ed46599863159ea119e93a0627c3f98a8728d76ab0fe778899467f49d76041d1e267f678b32aca3146bb6290d7ba6429cbb33e5a156bb33cf71fe1ab9077a1d464f8ef558af30dee2ccab629754349398b2d678316d32319e47aac35cc635cfe21d8aa30fe62a648e8b9968a3c952d3f907494b927b139a8b944c899733d93a7d7679)
(br 150
(br 92
(k 6 8 0xa79e9627bc5c3f93d46b3c5d95627a8d67a442bcc327dee1ecc30b38ba7c4baad7619659c5c4baad622867f19655a359e79)
(k 7 12 0xc3314a52c421c53a8cf76186b13ea35989a98b691475112e44ca35597d769d09f2ad76911125898a47cf718aa38970c62caedef694e8899eebb19e3cd175db15229919e25c389354ba069d33d5e2756649c8f9ae77a5cb32bd8a18a852870319ea3c9c1236ba0d9e18b5b59a5d6212e92a266592b44cf735d593888f9669713e579ee6b31a7432d139a871a1a4eb11e66186f51d0e44d564cb157679))
(k 5 9 0xf233cbb05991ef35d9e6a21062fa1ca32c425cff591762866b9c4818c333d2e7fac9e63a9d)))))))
(br 85
(br 150
(br 78
(br 129
(k 6 9 0x89937413bc4bc8ec7d8e44d9e544c5839df5914742e86147419de7962844b1d674913744e5e1767b2463e4dd130bb3bc7d5e678b310648a3e17ebec702ed1ceeaf8384852fa3a45df29)
(k 7 13 0x1af490776798e53a3e6b8d777ca43cd8e678951e4b16bc9c47dae47c58b5d9e35dde7319e5383babc4a8eecf6ba3ebb14f47d8e4759e7788bb3ce64a413ec794bce4e29ec745ca1b3c2254e3ba4294c7d77130bb51e8222e97a27414485d8c52ee82792c53210e4b843c7d76890e6474d73cd2e4857679ac9472ec939666b9770ba48952c458c9c909629d91f21cb144c2c98b212faee5307))
(br 96
(br 98
(k 5 7 0xcf3ccbb36a245399e3bc8ea72cf26a64a486796672a5)
(k 7 10 0x33c20ca785aec8594e2268367a946789cb3cba1726d2929c91742d725d4885cc2c1730790a9c1df0342cd2cf52d442173967863a4cbb33c85a9d2224c34a9c20cd2cf52cf48991328c9a20e8591f89a9c56616c73bca0ab2519414e4ef89b3cda12f639df0b2b21134fb1cef9cc7c24483107398582d9df39898ef81b3c44c89c7d4e1fc9f8391367aecba89))
(br 72
(k 7 11 0x2525d1293bd072ea4c12f1f7794326a91c7ca7246ef8587794f1f24f4389b3c4994e3bd0b678a7226cf42e7a10b9c9751241d030cf0baef81c8435cef44a1c33ca51de9350c4c35d1f53881a26ef67a5652c70b98f91f81826b3767a3ca71731f13551d2ad78581748d94c8427d1f4494794a560e282894a626bb)
(br 60
(br 93
(k 6 8 0x40d0b11f1709781a2e216952e4ef1f19e63c4c91857d1e16d70479ae95a8941449272e43f95e4f93b42d1e5d588992358b07)
(k 7 10 0xc72e42729f35d8e8915e1ae9563c2c85885a4e8185d9ca858e5cb3c6b9035789f24e9363893accd74b851e06af085a4e968194993b1cbab10af31e1624c89a0e2bccfa4ac44d883a5d324d8e93745c51e069cabc4e62651e06c74185091ac779891d0491d644995e4bc1c9cc2daec5))
(k 4 7 0xa733cc50a1ca52a0cf41e528d5c86bd0d32bb)))))
(br 145
(br 96
(k 7 10 0x8fa9c1219ba0d13628819363bce63eaf14e4e58a85bbc888419dea19c9031362733d77c450d3c93726e831279cbbd4613aef13a9ec0c2ee6e29e4f0d90888d1cbb142488ef31543a3c85270793a8ae9747d50ce626cf)
(k 7 11 0x33cd723e778bb6babc172754d99e77c0c678bb33cef57c4c7791f13d8b93e2c479a3bbe2228ecf0c55791f50d9ebb89a7444c4468a1dc9523a799cc7d5e12989a234521644d8b39778a3272792744452aaf21ac56baa41524e883629135dabca78b8a391d51e06c57783c8af54aec2a5761e58b0d6b88b18aaf0af89a4440c5098b139e8d73bd0344e3a51c9749e1a791de81883314bb89a759f21))
(br 160
(br 96
(k 7 11 0x3cca5c5c7793350c5c912474f29b3be3e0f2cf47e4f11044c7d8e0e31f67890b3ddf032420ef39a065da250e1c47f2864853e47aec8eb14f30713557c9ec9d4e27d351124ec5c4cd3d4fc9d7628e97b1c9cabd8a2ec62a4ea717662abc24e9f4484fa2497b1672c78f92f5b431e2209ec727277a3d0c224fa4ecd44849e8e81e68f1d9cb144447d9ca8f276783ea7acf315df13)
(br 78
(k 7 12 0xb34851f1335994e67a3f270c3314bb4496224f114d4f202eaed12872c479a8849e3b2917693a646b8e61fc772cd2e9388d15e4f9c5764758a7990c1c39a4e4d494c9cc55d8cf1434d53e679cc1f51f9a83babcc7a198abb0b31669f31ca1b3e8e79c9e43130f323e47ccf44c749ba0e8fca6a21dcb320e1de864dabc8ea9294b1c177433b94341b3e4303)
(k 7 10 0x2bcb2a52e4579465da64639e66b8a12e59e2643b90747a35761e7031e65515e25e0e6baf481a268390377c750d588679df1d4345da1a49e3b07629e48684f95ec71358eb3c67bbe2635c4750d94b1c47d074358ea71de18e8d47626cf1075c91735d073c91726b0757aee4291)))
(br 144
(k 7 11 0x949358bc7c2a4bb8babc28543488c52a4bb8b862952af8e943285e6c71764893a2765250ca1a84c58eb3c5e93d2f652554bb51e2e18a7b176911e648a758e2442453b2977c0c948a713a3157aafa39e6152c512e54ca63a1473c9827f23a8f23a4d4c58babd770723e18f5f1525898aaf0f2cf8e85ca5c5c932bb0caaf18e20e6557aa4579512bcbb2bea763a46530d)
(br 156
(k 7 9 0x15f2923e24463aa4628518f99e798e86395ea994c34142c55784d91f548a91e58b1d4a58e4743163ac167c4c97a2652844b5cbb2dec71deb9a383c98ad70869e6a225636c70798e88744e1a23a7944cdaaf54881abc508f252b3c2b2794d94ec714692bbd830b)
(k 6 9 0x5450b9892741c6388728eaa2bcef50c0e529d18a6b8bb2c446a9aaec2e6213b1729b0b11a5b53a43963079485885da34a30af32ac6535186aa40bb44952aca1c85a8e62c1))))))
(br 145
(br 80
(br 97
(k 6 8 0x53a749093781b1427337679ee23a9cb054f0b04ac7d5e7b90b45cf753aa4968f74bc339ee53b06722bc8e9dc8599e9499e0617ac12a4908a73dd068ea7622ef)
(br 87
(k 7 10 0x25d3a9b1de6b87d7b8a95383dd3729cd79cc2d9ec107bc4e5a35c7b9d51720689b3e423dc7ba2f215490d5143d877a267b40d226bcb6523dd2f0793db5c6b88ea9a949edde67c0c539ee20c8167c4e72c5)
(k 7 12 0x8fa8c5493953c2c4853abd23e47d460fa1129b5ebdc54a9e2223c6f3bc3d9397ba9e16c114644d224e841ca47923a869133bc6ba1547210ef518974da529d5880aa834bb1428e068991390a4411341986521dc831e6429d5e91110d13f13a08a3889113cda43dcd7419de3149b89a1681d644762686a62316429918a7785ebbe2226cc58984ca8c518d6a785ce582cf)))
(br 75
(br 129
(k 7 9 0x9d23f2d5892d2429d5db5c1e53a5889d2c5522c53912158aa435e42796284a6424cd1f3cb1490ac4314bd3c962252c590a4ddeaf0cb9089d2f479ae45e92d58b5e4e20c9c8589e642d76284749d90ac5decf)
(k 7 13 0x11abb23e679deb90bb7b8cb26c578af5291d589721e57b43678af23ab10f2bd6b88eac467ae5df2124213ebd1eebb4485dd0ccb47c555968fc5c57bbc5789b678cf659df213ca742bd9647d866baa418a5d8bb58c5c3154e5cc7c519622c4c53cb3c19ea31e58a58b5e5a1274c858d0d275c8b1348bd26eb12565eae4f2cf24e548990be679e51b62b5e430d))
(k 7 11 0x2274540e529d13aef12254a9c28e5a9c97ad7085a8d1396a429c88190d40e42a322640e429d5e9035cb3c29e429c93e33c7ba7ca74e8f722e7ba7c85a1a7ba9d52c312a15f8fc4e8a58c9d4b4316272125a9cc7d4e18a18b13af9bc88c7ca1a168f08fa874589a7dee2073922644d3e2529951cb4a192db3a1a81c8489929486069d6789fc444ca82aca532d21688ce5aebb)))
(br 80
(br 150
(br 148
(k 7 11 0xf342d1310b44de641ac4c312742d4eb301fde649588cf30c6790b49cdef327d4ec706f1ecc322685b3d064fabc379136790e22644e96694987b1bc679741ad8aa557a448391f4dd0735e160f6af1e6b32e8b5d2c59c9c579671316661c1c1755e35d6703378b330c1755e0ba589bd6703a386bacd269d)
(br 156
(k 7 12 0x3bd9e33cc53be5e2cccf79c7c638c53059f0d057b165e798939dec11e620e5ec567c4c639ae1123cb1d861123cb1d6606b33cf23918661081428f2c557829c20d5e7b21e8e4b1bc93294678cf35c67887639af5944975830b)
(k 7 10 0x14e77a1614e77c1c629de81c5c40d173cd8e3059f13a0a2430497678cf818cf898b13160e1de93a9cf715ecf24eb18b8b319ea33dcb1266176915e59986486068987789330d8b0718a3bd863bd9f038e8b343459c1c9b113679ae44d8ec579861a9c6ba1441e3a33de66bb061759)))
(br 97
(k 6 8 0x3dd8b0d1295791b3dd4f0b07962c848590342eb21e70b15e77c0c4b8af3be072194a74564419de53ce616c12166390b5390b7b90b45c8b9e7210ea90ca53a13f53ce5078e89329ca314794bde1aa9)
(br 103
(k 7 10 0x3dd1d45cf31068e9e7211218e8a33dc839c851ce5e6c10acc744e8bd48ca44e97a49d82f39081e53f3dd22bd12f62abc50d27315e626c2f90653b163ac19cc4c23b59609132f428d134a50aaf2b24342ed64de52b06730b)
(k 7 11 0x1214744a53abd053c85e68ba3ac12722757a1eea70935e87b20c9353ce5830b18a0de2068ec8652c58b8d74a4c106f5387b9ec873085d0de833a828eb6609af1d1033d9467bc358b3985abc13b2981a2631437aa4274c69b8b9290c62bcc543840b1475152874dce61631490ac4539628379849de64a53ab11e64e616c120e899e68583ace490bce1a2b3211e63ce2646cc185ce63a54486bdc9d94aa526c7))))
(br 131
(k 7 14 0x17658844a4d8b4723e62b0c6289d3155e23e9d31566126d7127a4acd6224c61bdcb15ccbc5985cc854e30c4c8f2b34e87f0992e643355d85ccd5622ec8962c5c53966135acc7c935d8276a27f23f2758bcc26a7798b1711a62b0c5d966f390862ace5e2ecc37b89f3cc9d588b918662abc6293ab32c4de31ccb35c9f3cc7b98ac35292f11a7789915e9162973211865dbdc5d9662ce4e628b34eac52729)
(br 134
(k 6 8 0x2c4d733c4f8b167c9c5ad26679871f0cb4993e4cd9e47d86f71626b8b1678a72ecb32c63ef30b1448c55053213e1bd7679176915c8bb3cc2594a79924438bb518cb7ba465317)
(k 7 11 0xd73bccf18e7789167cbc589ae12ad767bcc5798e6199e2bd2233c6199ebb35c57a4652162bb2cde71f02756658cbd8e15f476b94716327256162796bb159e26cc517c712563e77c742bcb34e841b1cb35891f2bc6f5d88d49ccb678a79134912244ca58b17)))))))))
(br 134
(br 90
(br 123
(br 148
(br 107
(k 7 10 0x106a725ca31062ed1551cd423d061b546a92264452d20f3b4188d51a7c4b9134ccfa294e228e4e2669728d1a54b3c22e5a4b51e6783da2c18c8352a3c379133da455f0b23e13685a944fd2c8fa5e5af3)
(br 96
(k 6 9 0x7b48a6c50a76832169310653bcc3890a9f11742c85a4c42cd642d26911369fa58abd2e1eaf1373ec5092683a8aba24d5d42a4ecf)
(br 184
(k 7 13 0x8727e768892742c9b49cc4a8912551e64189b20d26912167993e18526b909f99847c5c9f41834a349b26f0b4992d27c5088d49d3de6c711e4dd434192b4dd3313f433889ba4c9988551c5d362e46908350e6a3790749a4616af0d247d262968306943a8c57cce2e47d0f79b2c43e560935d9e68f26a4991a24cd21a54a839b871235f621420d4a7114652a3596cf)
(k 6 10 0x8fc5d0b10a1be3ef314679a7c85852d4388a76834f88f27de6c70834f8a1a448fa271727e6a4cc51a27174d8b9d2d5d0d644ec69185abc0a385a0e6e0bb20e5aa3898bb2229da0df6cf))))
(br 136
(k 7 12 0x2e424ebb35d120754f99f4349d722b49f2be9d90e8332c9daec4ce262bf337db3c43a1628d9ed754d743a87fa0c41b3c33d179894b92a4ebb13349d9ed744da45790b6b90b67893a17593c8cf2b22a99ebb21628d9ed74489f33c5d9ae67c2d732d)
(br 160
(k 7 11 0x26cbb09b799765335c579966b89b35e2a26d7769049a6c837f9e621415506976789b1e6535d88fa5c9b6ba24658579966f14a634d89312e49b3c41883318934dabc4db2dfe02dd45771f1369304091b69103514bb2de6b92768f98e6785cbcc79906ff6593b47c678de8fb2ca6106ff3cc9da3ebb0eecf0de23c5891e837f8752c412eb9246a26f79b2eb647daea9)
(k 7 9 0xde65a349b4d4b926a379623499687aa41af5122ab9578d72ec24d72afa59590b957d1c67aec54cded796c2c4d90653843a9a83958b933c18c9b49aee6e152838784dd2d0f12727136b921e9baa596ff))))
(br 88
(br 84
(k 7 11 0x20c24d03ab9e69b151219513c95183a3c4da7c20d26126a722249a0c8f9f88323cf22228fa5c4194e9327e36c70adc45f681838c44ada1503478732228b0d2f353b3c79828de64b236a510f419a67624652bce3e20f3f13f1b8884748343936479e606d718e1e69319e1d491a1e799a5fe8b5383cdff5122c851e51ecb)
(br 140
(br 168
(k 7 10 0x91b1c96b5c96942cf32c45d0b40839c5c6bc2d4a47423d770b49c1c83883a7c3c92696a3d8e4b429d2f1f6b8692724ba859e23e87a9cc714ecf65bcc4994e41841936935d91f2859e23c49a9c9b1599d99e83578a710679a3c43a4c23d4a7126d96ff)
(k 7 11 0xff20f6d5355e610ff3e9e426252dc441e2e35e1679db452d54252d79d90367a1643ccf35de759308798d785d64f32d09fced8e44499cedae32e2e444a132d9e35cab0cb88b3e0631cd78583eb3cd732c9318e4b51f6b91b67a95e629c478c733caf4191f106a9abd4e15e52a05316591c3c99657a6dff39))
(br 156
(k 7 11 0x41a2665c5c4a65a1ae65ced177dc9c6795e2bc2be6ecf4182859e6395f3747841abc33d4a57d6cab5384399ea714e9ba3daf0b10b57819c97a5a6f5b40c3a8a3a1cf2cb0eaaf7f91f0b27d1e681a24889e5ae9b)
(k 7 10 0xf36ba6c639ae968cf14ec735e630b0c635d3685d4447d353892d1e64e24679b5c57bfc6b9e536474d74c46bcb6161e6c733c79aacd718e6b9fe79065a6dfe69a8d649692d938a527e578cb35e5a613885391ec70f320e5acf23aaf0a7448af47b5e162bc2bd2d24b5d364c421c836ba946399e31c49c755647cbd6ba24418cf35ccb318798676b99e57a5ce24d9a6a329))))
(br 81
(br 103
(k 7 12 0x8ca5ca3a1e4652942e3e87085c951e21f29898874f443ca597270819ca524a51a2941e6828754a32d726e47d2d6b8ad9ae9e8f240d133911234ca51a083968839ccde162369744c9ba3cad8d2a723e81b5d5208d1a4818fa9cd72369c8552946996cde32f3)
(k 6 11 0x172449e60f32aa2455ae65abb059bcc47966173117dc5d769f0a13797a1a65a1599ea529da5b1987919232234a937ace3ea72bc918a99da0615f9caa2f38f91f5391748c9fc4443c0d76d7))
(br 137
(k 7 10 0x1e6bb2bc49881aad7625abb79a16c716647d564b6162a4ab5db5c96a1e4b63e45cd743c2ae5a50e6e87c7e72304d732c21e6f1f23e65c3ca786d8fa1f2d94a9c24d5210ea949e2215f4749c43c3e524a44452d4f9273509f43e528d13e4450e46d3f49aa5f613e49d752d19649aa41b48396ca44b58e4b50e4b50f53841a7ca76089f6bce5e6cf)
(br 67
(br 172
(br 133
(k 6 9 0x4b43aabc4963e25a8f12d4795f039bb1c40d1e40e3ed71ae53853cb66ecf09b6397653847e72b317657c0e6e26ebb54632ff)
(k 7 11 0x9fa06c71fe63850459cdea2f36b8f3151599196595eff49c7c2332d8f9192a61e15257c3d2724f1947dfea721e43e0616653c3de626c8f9e6a90794d91f43d3754c0c9f8cba8c65febb27e272a1953299b85294254ca61e11b3949c938559ca24a90cb939a45cd530ea8790743a8c65fe25a498f3352569ba3e116a787aa45093796c65e6253431972727e27f113ce5b1908f958a19e647d6d259caa606cf))
(br 165
(br 83
(k 6 9 0x42c88da488aa445e66176611d6164ec52c5c5d95f0ba8a2b191528c82ac6596143419271957bfc839fe4ee1ef3)
(k 7 9 0x1110ded710337a227fb1c819371118cc1d06222a159abc42e0e2a49b47c8fc2dae22237c2c85c7cff63a244fd524e5197f91f27ef310665bfd8e08f20dff1908f9ba3e4660f0b57a4c45d3e87889222a913e4566a42d2688c660e23c59c5d0f12d8cc1ccb7989b1e465a2244899a6e7247c8391f1154d6c479361d4308ce3ca4d062a29b65c65febb))
(br 127
(k 7 10 0x88a2a506d2166531a6a28921e29e82888d281aa48786311f59c2c9b9b8a69378ed5c2be6ecb446b633c5d95f3781ce423b375988331c41abc8ab2d2623c9ba0ccb67817d664dd6c59937371269d8939ba0ccb5d88118430c74509022bcc33127247ea25515a799a54f19)
(k 6 11 0x45d76d71355dc3c87ab665a6ecf04dd275f47d8e6b95e31c8fb5e162168ca0c94b2d9f030cf47d0f40d1245d4726c26ea78f99f0b9c93f2172d43e5245ccf15155d9e2946953c7c53c3e32f3))))
(br 60
(br 165
(k 7 11 0x13655b5c26cf655b1c8393e136ff41d5e51cff63a4c498ab6b8444ea8f0ea9b06f44aac9b88fd664a936388324481a229b0833d9568f026c838cbfe6e6388ec660e9357c2c938ce8b8f32227b24c88aae0e23c3cd1e8d26c32dfe79a8e932ad8e6b9173cc47936ff0889c440a22b98cc1d3ebb)
(k 7 11 0x55b5cc70ab26c8f6b95b0eb37638b320c9b98e6bc0d5f0b19628e42c9b4666eff5782461679cdccb63a4c4d903568f30f3ad9731706745d27ad9278cbfd3e13e55ab623c6f9b8f33fd968d638a926c88aadaebb10b5788d558a113b40d1a40ceaad206ab4788ca0c465aef34f8830ee93ae4cb0471ddfe79cdd26cf))
(k 7 13 0x2ec9318e23caf6bc2c35d27479261727b1ae8b4b52e4655e48c91c7c22d534749d96cf09f5d98e2edae46d172868ca0c4b8a9a388f8bb2d9efb23212d4baee1e32d2d19696c645452d4ba46af9230de40aec4b6beb38cc7c2e469468cb14ab38cc3d4e23285cb48cb2d8e2765e95f42d19969352735f42c4292f198fa9dae2529c939afaa28d21f3542c4e63e0e2a78788196c659ef3)))))))
(br 96
(br 123
(br 125
(k 7 9 0x1bd5250cc49d852a0d43391060b69bd451a30c54b3d4222623485b6a7d7a27cc70932953ec31425289354b3e77291ae57d3e1429f67867a7e6628c57cb946a7c67a6c9da2e1bca167aa66226c328c341aa44f8b6a7e762769f2da344f8cf41a865311)
(k 7 11 0xb892241ce418d5e272a761bfcb487f98e67cc552126c70ee5053641b3e72f3216618c3488a519e4ed8f474181fd26c709b54b3de72908317a4e4a950a8d9e2a4a313e6789aca48510e52aa5398ba0d5e077519354fbcc8b9359da0c2150e5182e5e6899dd3e8d5d8f34d4152a143c1ca70a5ca55e4dc4d653079da0d870f))
(br 125
(k 7 10 0x51b5c8b9fe47494a7e3fc4d5626c49a8daec505ebfd174f42e62ea344d3e14717146936baec272a13c90f46c889e6b69b9234b451cbb4d95331147508a18bce445e728797a0c75592747818c550e5b290c74f8ab0f61ed0a9f24d52112418f24e543474dc4626cf)
(br 85
(br 131
(k 6 9 0x14144431682a91265d94e62c642ecc59a89a926bb3168242c85aee224468e790a0ca5264a54b49d4e4752924d1117246929a1a160caaf54d1d764758b21)
(k 7 10 0x226bb14ac524626e8f1f12642c41d1d1d628914763ec70a3242778f94103bc3e8f2944626cf1132a41131d2e4eebb8f9130fe5e8bd9c9770f1124894a4a4a0a5a1fe1f39898a5246431f53843b141fc938588d52d8ab329c0fec542d4242cc596c4d8ef3))
(br 80
(br 103
(k 7 10 0x23a8f20c4182e92b41ce5679b8a953bcc4ad0610343a0c28e73370c542a9de73d0ff8ca1e928a3c0d062a462a141a552f353826c24cd2a754bce6f21011b2121e8ea38788521e96ca48785d294939bce4a38770ef4724e6e91aa5e713)
(k 7 11 0x43926c326e838ff0ff90a26a521d8aaf1194953744c9e8799233790a2729499191272113641d2692d2c3ce7b3744e161bc8728e42e0e93242ff226f362b1c54a320a961ca50b9086f26e8fc2c428ab19126a90872163247d0f54b0c4f8d6c77988c834aa6a262c85fea7))
(br 135
(k 7 11 0x59a7c5988757b1410a5edf4232859eb0de6a7246838871ae3fd0ea928c226777992183a7d1a21c3fd1e3fd0ea928c3fd223fd32af08e9dcb344c8fae5e6172f383a7cf2bb01e7133ba357652843a9499578b92cf134f93918a8553846a5a5ec4c9ba0ca7089236266b92111a87246d741c0d46cf)
(br 140
(k 7 11 0x20e9f0a92cde64fb1c959464f84f9dc9ba6de6cf17252c2e6969f83883a7c5c93f2126e877f81ad724f9468f26e4f9dc909469b67aec528b319e9f5c8bb1e737079a7d265dae69609381cdd46d70a71e6c563891aec4a55e4f52191a4c4845c94b3da7c2c538a728d8a1fd4f49bcdae090b5d4a35d47036785388757c2c43aec14f6585c860e83)
(k 6 7 0x242bb0ff5da7c8988354b1c4d976252934f84fc7d46d714a5486b5c93751a2620d1309b79cdc8193779ae642cf)))))))
(br 84
(br 125
(br 123
(k 7 10 0x186a10b96784fa0d8e19e3fcdcb918e4f8fe8361cec0e3473f8afa1e7f618bb67b2c98a7231c9cb0e7606f41b1cc35089723c7165c5c4f93d6793b30c9d89bafb3c879891309f6399e6bcce5235cc333d172268ba1e7311)
(br 103
(k 7 10 0x1034fc819870f0a194cdc3c8e223b573fd0e55e6e26a97237170919a52e105335d9e5973d1314a5154e50a1af1b0bf3988847523a89c60622e8f65ac44f844a8536284bb438f665850c9b9ee3a8bce4f222f399f826d8e6bc463713)
(br 138
(k 6 9 0x11322d0714258b1c818a39db5c58847a4c9f6bc8c4e551504799d84fb0c43b1d420f29f65c5c5d98e31cbb43843926bb3c81a6768331cbb5883f9e445d1e4fac596ff)
(br 93
(k 6 10 0x21ccb0466ae877f9af392229492911143bfc0aa832e62265c5e733f0cb8b91132dfe791290f251c8dae232877f843ca41bdaf2381894a7c91bfc0aa6f478a34fc5d9751)
(k 7 11 0xd720628e43c0c938389721c23287ab95b47ce44388349d45fe4ec8991b41c45030ab8dd744792381d458e2731708b83a7c4fb1d96b110e61851b0e1e21cc37f81fe73171429da1c91a3640ca194a3a40d3b9caaca8bfd8e1bc0fea39da1c3baac2466f1fca3a8843947299fa4daec5)))))
(br 135
(br 123
(br 101
(k 7 11 0x469fc38a42a587519445a34fec304bb0ce31714239821496b10ea58cc6af0c67f41841abca71fd86ff0711867f948b1c951f0b1cd5174694331046b0cff29a894147c209227f9c93b11a37a9c379fe4a53b34a3c506b69708d619fe42f3)
(k 7 10 0x296571707b9592ba1bfd06af1aecf1064a46794c20dfe8bd6cd742823c87ac9721bd3546bce3e1fe8357aec0fef39d88d143469a450d379d9fea12528babd4e4a4a3abc4d4a594cee0e13e6b29c4fca63ec3))
(br 127
(k 7 13 0x1e6a712153b0c418f213721cf21e443956a28f81aec1e751818628abc0d7653a1e7a29cbb3ce422328b1e43ca143cd2e09a7943c0d62b31662cc22aa8c0c8343a3d7620c8f08cd0d0648566876299e1667523c419427b0c33dc841ed4341a1d4e25ca72ae21e868358abc2e4f22bc3cc8d2651e4f9e5760b32367a6b5388b11653a342354e578c345c859e51caf28e349e562cb)
(br 121
(k 7 10 0x4b996b13144f89fa889082e4aa7732ea29f3caec284cb948b3252cb9094b48490c7c9086f51843d6566a111acba888732d164ec59c7e36a710e12e5dc84ee1e4a1898a30a161c8411b213b8a350d442e5598fc6c469428b53890a343d8a39eea29717258a2c4b9e596cf)
(k 7 11 0xf2bb314b118a5d8c50c3558f2bb4393b2ad6351197211865d91f32c14ea161abe422ad632915b20d762c49c897a8b1451d5ebb5598617d2535ccb1972110e899ae25d9739678bb2425892e44d0757aac57b0c10f5115f218fa260ee8d25d96146976bb3e521af410b15791f12ecb67851b3daf5103b9164bb3d966bc864703))))
(br 140
(br 127
(br 144
(k 7 11 0xc32bcee33cc74d849b1c63aed061073b4dd1f23f2b539ec4182e4f2ad6784b906ad598a8cdd2724e9b9275c9e443abd768f0c36789f33e4e2c43caed8e0d22aa354ecb1415355a4dd4119641d357707065cec5398e29d2f2b2ea11acba8cdd9e097539549d8b39b8b9172b34b9e63ef3)
(k 7 11 0x12e41c7447ccb46aec0d2ad4b834cec7541c5432d1688ce44984ba4d8a42cc56384fc559624c9927c23a3c32ea2c75d893106c52ccc72728eb3c418932351ebb0ad6791731c47a3576cb9e9e4578f320d8e14f1d18a833cd6608381a357626c8326e4194eb311e5994e26f3d41aee7231cb316663a0cbb8aa1c9d9735799631e0613d42cd6439c898ce62a25679acccf2bd1519e1b56657ce52eb1))
(br 131
(k 6 11 0x85d6412f3b8ea4d150935398a5d90b29c4991f53b0c6b9e6c52eeb28aa1c20c4f9af5315727378859278e9e665174799066d4994a42e2ab123e47c2aeb2a6abe1721)
(br 121
(k 7 12 0x5dd451e8706d174a523ea2b1177210b18d8b19c83d9164991e3bcec2a8973c916cb90b3c5181e52751588a742c49a0647ac41275141b14cf9bb5c284cb9cc5c14f3b14f3751897588b90aaa72c6724dc2e4f20779dd64aa971419b972d71261554246cac954de2b2554ba9e431f)
(k 6 11 0x48cf258cdc58a5c87123a890b9b89ba730b48e3ec71729584788f1dc5da1cde2731d4bd6c4792eb98f847c9c8fa5d96cf0af4b90e2ec3c94d57a4e4616223e2a23eae838599ed7))))
(br 145
(k 7 10 0x32ca8c7c5885d9633f90b1ca88a10a74692ecb90b3c314b19fa3628c67ac6a233e42d71766794e5799633cf258834a9c31cc353a84af19ecb90bfc6795e6ba520792c63eaf08d25d96cf31c33cf258946d7a889b996c712724e9765b3c2e59ed71fe9b89333dae65abe4303)
(br 85
(k 7 11 0x31c28e7789b3c14313639ae44c498776289fa4d72d78fbcc5d859c74b98fa2a47d291263ccd76283b97577514550e23e5c98e57a4c2e503a895ebb0adabe3ac590857a2321455630705d21cb1948a3976552bc57c2d8e0c5206bbaca1c8194757862abe3b2120623c90a2a8357ac60e0bb9fa1cb148445a7e28213d668718a5c9be3ed72360f26f9f9218183ba270b3147f50b1de737)
(br 127
(k 6 10 0xcb33ca895e07f8ece42e90b1032a95f1f9cd6566871261e6b330d4e628cb24c65b0c61bcd9f210c6678932bd961973933c4bbcd86f7)
(k 7 9 0x10baca1c30e53211860f2c785c0c28e9333d8e2d66f51d8633d3931c949599cb0e16f7021e3eb308728e3ec35387f1bc3b8a0d6c6937b0dee0ff131e49fa160d28f62a1c30cde0ca911a526f76387f31c439467bb0c348fe9c88f29d4627e8d9fca78986f505397bb159ef3)))))))
(br 138
(br 140
(br 127
(br 60
(k 6 8 0x206b156ae49c8ad314b99e962b31065990f0d283628a1264b16583aab49f19f0f5cabc15e658fb4b4c96226c589029327c40c49d4d9e23d07162b39da5d72bb)
(k 7 10 0x284569669715a2952e50abc6397629c972855e8518e19f370695694b3b5782650aaf508831773717667ae45697647e72839ad2f2118e0832aa65762cc9c86956a0c628c2a157a1c5d916485395788b2a231caf9ca0c90aa21370322caf9ca5cda27c9713b4183a95ab333d2e8b19627d2e41ca8d0d3941abcc2b1))
(k 6 10 0x10f21e295aea306ba4c6ba1eab33cda35ccf30ac4578579f6b16383caed9e2c4a32bc3154a5c96267a5c5185c9e562fb6bc8c58823d5eb1295ae284af09357b5c1728f172933caee0f0b))
(br 125
(br 148
(k 7 11 0x14a50b1cd71665dc3c5d8fe12d93aec5086f5c94a7f1324894ac587848b14b96ba8c1ae8799e6d21e4f99e8596891b1ca3b3d16b10cb9389f638ab27dae136bb67c4c3b996418fe2149332d760d252cb4930fecb588214de33cd752cb4cb1ae214913fa4d720d74fa44a319635d724da5d7a33c3fb2cbd30d42f7)
(k 7 12 0x17a7d1173fd76910bd3e86bb1d4a106c32ecab48a2428c9aa46bb3c94a25abb32ca344c5d996f748a641629727c7f8b8b17f8851e49744d9e17a28d0b356b9eeb91666584c972bb1fd46588bb32cb97b85da1cb17fcc42c4bb4197265820d9f2d2853612e6399f2d18ea119eab14a51b5d8a544f71e459986215462c4be2c49924451a95065ccb46396d57c8359a84fe32c9b0a1659fdff39))
(br 85
(k 6 8 0x52b151394c3c186be4a485ce55e8fb1c89b3c5290f48843d23294389aa44b9484f221e5790f30ca42bcda3cae56307)
(br 80
(k 7 12 0x26e82f748c578c72bd230b10f5050e909ee4dccb2cc1fcc5a0abcf2ff19628cc3628fe226f70bd085638419bc2cd1d5e48dc5ef37858b330c91162858818c6cb2ccfeaf43dff391665888730d5e44d9e18667b161e0fe61c3c5290f30ac60e28e52b3c48af430b1c658cf4d94aaf13785b0def29)
(br 135
(k 7 11 0xa567abcbb04793eb9578a71febb489c48399e61a2e15e8f1224cb2c1415cabdef437f9fc132a367848a6495ce5ee7fb144f98658837a8c61a94b131523818af2cc87167210c557ac5fe30c4e58b2b32c618afa1bfc5c8a76197a658c39aca5ee9715e65a462ec6287f4894347abc07731a655e2ec419fd3ecb139588cb24e8f90acdfe79)
(k 6 8 0x169135a0ae53927233ccb418cba981fe72a732d86f720e24f3b24e32cfec3197530c3488cf5d93f437bca418aaf2ecf258937908d73fc94b160723))))))
(br 144
(br 60
(br 127
(k 7 10 0x4d97a62b3cb31626790362abc31e5633e6e65c8c599967b99e0f32f52eb304fd1d967f10347997275d8b362c3c5c8b95898a0d2b115a58ae59e18aad1663cd0741996b16383b9077f16262a3ccb41d5e2644bac4ad15a7d047ab66e27e0e5456541c46d647999eb14bae57719)
(br 121
(k 7 11 0x8c9729717258967070b94bbdc5e90b5c88c91f5ca5d62d715a35d3f559ee26e1f6867f42caca0f1958b1c9f8564fea1a16ab137acc660e50d1f7b896a5cf72b246848d64ff5104c95a5ca5eb31987aec564819374bb1cbb5683593741a8c4dd060d27f65a5d7a26e85a1e177378c93621e8306941937374bd656243c959434acbd9b88d87941564b18ca5d72cf)
(k 7 10 0x2ecad9599bb160eab28e6b95e157035d8ab628a325cd767c3c839ee12e9b6790755c445798e26c1bd36bb0af43d06a6b15ae28e832e441972d724ecb67c8c41d5e6399e918578935dc1c57b5e3223ec71594449124d8e578aca8f2d5dc1d570b)))
(br 72
(br 85
(k 6 9 0x20e8f91fafa4ec7063cb51f79a9c4a60e41d5e20683a643ce3e6b8f383ae6a24fe4ebb1ae1865dd645dca4acae60f0b)
(k 7 13 0x29c1fea734a06c723e1864fd0dee53c539275f0c540d861727f4fd1e0e57d1f14e5da642871f5dca5e631c62b5c62bfe46970ad3fd96578cb15e8361879896a3e65d44fe938658d2f31972946b0d4e2463dde74349c1066594e991fe29de6b9a895115179d6dee8d5d923252c33fd8b0f1fe15eff7b847d2353b0e16316723dcc71ee4199618a4dd0f46c1c52bdd4ec313730c53c1d8a41d2385abe52a1))
(br 66
(br 80
(k 6 10 0x3fca53fa16b1314590c718aafac8af31c5952ca479a162cc85abcea48c42d4eb3216af1271fd4e67a965249d0b588ff2b2cf0ff48d4ec762a64186a714e58b1de60556189957a9cb1315ff19)
(br 75
(k 7 11 0x2c4c512d52ca432c8329d861e6918f77fa9d7a159679c4459ef27589a42b231cd252ac5e615eb17fc6448d4e129968a5565eef348e8648e4e0538ef598fbcc58bfe3248c7bbfd8a990c333c5390f48d9e671eef3468cf087b3d167bbce861ff0f3de4e176ff1650ce8dc7d4e5d8ff2371f58bce32b9)
(k 6 9 0x3cc4cb1420ed785858b1de642cbb15eb1315ff190bd3159e315ee1234ca9c29e32a5638919ff19216919fe7b90b1eeff48e62995d89b1fe4b61e7ba9d728d)))
(br 75
(k 7 10 0x1290d2ad14e7b99e4e44187f53ca5864a58aa525229c9b3481a496a76a567bccff8cac40eecf3dc79946a76188ca4d6624f0347c98cb48cabcf75d8799feb329d62991ee222bb55847e5a87c0d11678bb256cf9189b1767b92367a3414aa72c63e0ee65cdcacc7d9f197984dd047b90f679515da34598af5d90323ef367c65feb9)
(k 7 11 0xb11ee67a94c5058abc58972bb16252b5e167985caedfe04dbfd5ead06bc0d5ea567c645998a29c98a641eeff33d3623e9dbfcf33dd4eb95da34589726b848c938cab4b10878f38fa9ca3b3d1ab914e6ba65760b2c52c4b90cf41e0623d075da655eab)))))
(br 150
(br 60
(br 136
(k 7 12 0xcf2bcb318e1ecafa869f21ccb7b818e164390755d65762b28344c46527acb2d9ead159838d7858d72ecaf7b865a5c93a16a167af4839ae7b8c735caf8591942c3d8d72ea6d9e10341b3c639ae44c8ca168367d64d2b122e14742d5eb108f5593b51d3e12f3b28e85aad62bb838bb42dae06ba7ce2977b8559264f8fb4daec3ed627ba5d9eb9)
(br 140
(k 6 9 0x2e6d69aaeccf04bae562172815dc1c31c58b3cd22c463b1425d62cf20e8f8b12b61ebbacbcc15a24d595dc1d5e2c4af2ed9e3ccbb2b4b11075d93779d658e1729327647e969bd65af0b)
(br 156
(k 6 10 0x6b98f4728e43c9f2e6a2bb091639aec5172cf15e132bb2a8af19689aed225c889abcfef70b14d8ab628bb176f733caa3144f89f3161ebb48bcc678b16387bd1c8f867c4def59578acb1ccf35d570b)
(k 7 10 0x31c25cbb5597281b3c4d89162b5c5d82360ebb2a825d5ef73147b93583aed221074bac4cf1472c53583aec4d8e2f75cc5c18ec511363a0e7b8f744e1ebb4884b9770f12e5dc7c2b59e3dd1f226a7c3d075dcd42c4bb67a6c6390755b16b2f3))))
(br 72
(br 123
(k 7 11 0x53b0c62aec4b976226bb62a644b8de38ae45d9864d4c62253621d1a226bb30caf628c708fa5d4e7db0cff3914e6597656430d8b3950826596bd14ec30e244aed2ef318657837b14c32e2af9cc2c6197646827daeb913ebb13ec37d83fa16af0cb29e4e0dea785b0d420fecb06b9c526b913649abc28d3e8b9e649d26bb196538379dc83318a5388a73f84f9c47f49820e6b0f7db0d2f29)
(br 148
(k 7 12 0xd723eaf3ccfb42c29e3e32ca793857a86164698a18eab156bb10b3160eaf0a161a9c2bd7653b2eb22acfb15e6594ea1a5a1c1962e4fb32c65a6a37cdd2ebb878c3538c557849aec4192ec56ba8c578ab09f5595ea16388f93e5caadae3ce1f13)
(k 6 10 0x27a8998ad70a35dc0c4f42e5475118e61976518c331cd79cb15f71719661851a7ac3538995d8a731cd762bcc29caf043d65139cb1d422b307089ac94689ce5570b)))
(br 123
(br 92
(k 5 8 0x252970a1a729794b0c107434b893a869788b3c2229738c5d0b)
(k 7 11 0x889f64452e8904bc9d121369779a17590a125c922c42c506af2eca62c4bd08327d42af3f8bb13e5894261ac863ac4af3489720c87906af19643d4e41b0d4b2904caed1a09937a8ca762822e67a0cfe62ac5f62bc4a68629e4ebb13244af4479063fac453906c54b832c8597d9eb10c519f0b58b1c62b0c6287b1be16af5083fa8489216830fe85abc3fb0d4b39))
(br 88
(k 7 10 0x31483a2e20eaf13b57b5e1645d0735cc779c6445d293ccfe2bc33de6c785843bccaf1e6c762a32a10d79da461fc94b159e4a4a390f2ec9f94cec2ee32466225cc5e0e1265291facc65e6970978b99612f175d883a2f194f8bb2b63fa329f639230c55193f3b0c551977176b8b90b99a9fc35c834bb159efb)
(k 7 13 0x14e694baf4598cf57a842bef36390b57a9433d2eb9087a9caca65761294caedf6094d6532bb3152e15ecf29cc550a1c3ce1e3ccaf5084faec26d76cf7dc4c32d869190f5788f44ccb20d9e6b84ca3250d642848ca5d4e1354652ea7618a75dc5c46454e32c35389914f195d851d33311358c9a58b0f14e5d8a720d7a2724c53234a9d8acf08ca358ad77982e586264b98b85dc5cc362c3c62b5df6a3)))))
(br 72
(k 7 11 0x3dcff1fe4a51f3fdeec321679862bcc94c2deec7037dc5291598fa530385831986f77fabc5097a2e63e42cc781aac25c87618cb3cd4e2343288746d441969f798cb7f9e4545feaf5d850bcd8a2ecaf35cad88329d861e661a9d966ba345799610a57a9c5395acb619fc28d4e618bb79b15ef0f0c735d8a3fc43d3f94c0c8b9fecb5d8cb0fe65c5deefb)
(br 125
(k 6 9 0x3dc21c43b1d8ab30c37b99eb926635d1733cc6166c722e67c6c6789da0d8e65bdcfe35ccf62ac43dd86163296787bae55732e2e2c5febb)
(br 135
(k 6 11 0x18a57b3c32d6222cb91548fc6d4e2359e232795d88da9d8af315e4f576678579fd62ff0b1419966b8a72e4c32b66baed1a2e4cb30c32d865c97aa3142af3f898a8ca70c353c5d8af7)
(k 7 9 0xfecf45c186f763841c6d2940d5f0b0c37b8628cb3fac59e1fc5994f0b11653b158ef316242cf72c55eff18631c57962d7858cb27a62962c717220d8a25d62d70a52e4b14bc7de60af528a72bc975ccf41e44babe3e85ac5ff19))))))))))
(br 125
(br 138
(br 119
(br 123
(k 6 9 0x17b230970c651d0ea38bb2c2b4f6c70b54184fd0ca7a4e36272a3d244b8b12d5064e5174391b3c418a4a86a3a8ca94f95a27441a7c54a1e1ec3)
(br 88
(k 6 10 0x45c8704a5069d8b90e0d71b14d23257030f2834bb3c6795648d16055d1d43294eb1c5192333e360fb2b15a8ece495a4643cf4f2d7)
(k 7 12 0x9f13a5696a8731c5a95225cb512eb912b4baf4f2cf1524b456952a125a794eb0c18655a253a1564baf4f22369726c8b24d390659569d43a246b841a7c9322d9e795a843d04619e46790eb554cf40bd564387f24d722f49321d230874ec5d961434719c58cff1722e2b4a1a3a1c22556129a3a1d42293173ca7586a3)))
(br 84
(br 123
(k 6 10 0x19329187310e265869a48c31c430e2e8fa1c4c53e4990e48d06c926cf45088727d9230ccb20c61996c95285d98651186a10835d99620d86c998a742e6723266a2e4cb2768ba0e62ad)
(br 158
(k 7 11 0x5dbfcd7196cf1967f99e6ba2c7f88b9ad8e27dae16a7167c6ca28cb23a978788f05f43d0ebb30ccb7f85d9c43a91d4f9774932d9e33c8ba1e870fe49b25ae7908330d0e18e87508ff29265b3cf232c65c5c4798665bfc1d69241b1d929d)
(k 7 11 0x18741284c926c74ad056d92bb30c9a30cc741a742ecc38e86597661c3c4389f65977071335dbfeda2576d4759e7907f22e1e1931d2b5aea312e35e360ba368f36d10f3fd2e6389f2adae679963a065bfc65c1cc764db53ab1)))
(br 77
(k 7 11 0x16a3c972bb16225c4bcf4f20874e8873cccd175dbfc2844eb25fe8b84ec7c20d3aff43b1c2f50e275625c858aecb93cb3c5a94607d3cac5062927938b5c45c8fabe4fc8d7605aa7ebf236b8831495e95a5cc6ca19722f4b9a4c8d9ef7)
(br 154
(br 56
(k 6 10 0x63b244f52d22d6a8716a56852d3e9d15a5ca5d6622e9f43d761454faf4b52b4b9679e45e9925a93a3088f19645d7655a7c5ca5c4e92ecf3cac42d59627d8e2c4ad2d4796781e4fa9f24d76f7)
(br 63
(k 6 11 0xb32b4b114a56b246485f1fe9d93d2db2d8b99e833256228d72850ba1eea33e87d5c8b916620cb387a5c2e61e7ba8d5a790b1948b344856b2c8ba1eb322e87b0cf20838b9eec331d929d)
(k 7 12 0x972ecb50897fa1e43d929d10f4b9173fd0f4f99e790b565a9210f4e95a971fe8ba7ccf3c8c735d933d09f2b665a744faee2e2d4bb2e5aea309d32cbb2ae0e2b62eec69f176978b89f2ad1747d8e25b3b17621547176b94912e792e59eb10f25d87d588348c952cf47d5a85da8c1e4fa9f5e9711970f22e8f88387aec0ee41c5d7661b253af7)))
(k 7 10 0x30c3caec4b49d58b1c5d934619762ecf2518ff2ac3c93acf58a0c678b17fb2c58946b918e2b4b9678a9c3d86f70cf31c63b267a1569741cff13e7fb1c558b51e53ed72521af493cb3d6211f2311e163494ba52cf05dd4e522e45dd142d6bad791a7dee71)))))
(br 150
(br 119
(k 7 11 0x1470f6190f1969f5ea745e844a1d6a10ead10eb56598e09f42a8c4488327e529d61bdc15a509e57a09f449e57227aad6386b92941a9452aac21586216261e4852b8b19fd069f60840c644592e499a442ae4558631cc834f8773dd267914a4b8834987955a242063224cd20e69f24cf21cc9726a9344a1d6a17a870ab8ea55691565e8ab2f53f2923a5545ad2d0652d3e56c6451c9f2b68a8e9e53acf)
(br 140
(br 103
(k 7 11 0x10ead2e45c8d756506b10a14ed5a20d62c70ad2561ebb14244c9552b0458835e669f24cf28989323c5096227cf2832288311e23cfc4989755d0689cbcb613e5294227cad2948f3f09732831a0eaf2f43ad411e41ad447ac4c30b21dcc23cab6962c4879e52e15b172ab0f81895c5c2fd5d769d)
(k 6 9 0x35c25e1e27d298389f4cd8e9d04e9969f8b8cb83917638794a455ccdaeb11ae838d797a2e4bca984fd6d538bcf61ebb))
(br 154
(k 7 12 0xc713b2ad8e2d5ae22e6589d55a7c5ab5c43a2e55b1e8eb11ae1af2f2f9555b4b6a7cb987aec44d3a5d98e1669727cbb839ae2c61f2908727d6a10ead15a9d0894bad59628689a7d8e22618e5e5f041d0d0e4fc3d7628c41a945e95a791122248394a7586f70835896a2744f9062ecb285948a5156475769d1554194365a26b5448a3c74568b6aecab690adb6a3b393c858a5c89ad45d9634b9e572cf)
(k 7 12 0xc7176d7117638428f32f45d76f713a2ce6bcbd474a5825c9171625cd9c8b3cb3c63828e949c56ad713e51d0e55a52c7588449732f2733d5d87b09b5a996639768713b2f5725a98e18d769f1125c8ad2e4f213e5da25294eb0dee2ecb9162569765c9e4639aec1097589825d9145da1c94a74608f2304c72ee262529d15a589767909db4a7294b05065ca6d9f43))))
(br 96
(br 158
(br 89
(k 3 4 0xa2a331715661a3ec7)
(br 78
(k 6 8 0x43d3eef1de11b41a7d52f722e11ea97baec8c8bb143478991911737aa52a1769b16aef10f50aa5eecf08d2d4a19491d8c8ab156830f741a7d52c7)
(k 7 12 0x44e2ebb3dc26c46a7deec727211a9f2be9497a9b7b976d70a1294958c850af536cf0a31ae9f7b85ea7cab2959eef1762be77a6c4db1cbb0c64a44d9524e5df231df1b6b88d5da7c4a50652483548a377b0dee2aca1226246f735ebe28479b6a6c529394f956ef03ca7c63aad1245889214899de794d91e4aaa59f63)))
(br 142
(k 6 8 0x1aebb20e2a43a93a4ac653e44c9563c7c41a2612b1912aa93a86ba6c97879286264aaa51228f130c754a553acf)
(k 7 12 0x35cbb09b7b99e832acb50d72eccf4d96cb30ab5d8ef1ae5da6d9e599f42529f31cc37b9761eec735c4faecb647c44d3ebb59a344485b2ce526b8cf35c2859e255af294d8518851cc44b0d3ef703ca153ecf77af419eef44863a349b024a855541a1e4fbbe5244c8fa8e3210f67a55522a454a344f91367c65769d)))
(br 90
(br 158
(br 156
(k 7 11 0x672ad8f5f24c15f41c658e45c870faab106a90f21e5069b6bac427e2e1e44f9573f63826e5e8715246aadae196ada1c8bc65febb11311c630e4b13e88b46d021264fa1cf244ccb17c4769289a1d52cf043b5c3a8faab588812247913e1ad2f6328e97a1d9eef)
(br 174
(k 7 10 0x65bdcd731c7b98e6ba6c5d8877b99e3dc7fb1c89b5ccf4486b9ee8332d9343226658f735ccf43e5232d93351ee4989724d9e31ccf19ed744849b2cc709eab64bbc5889fb1c43b5c20d0eff5d88f116710a199a1c43ab59e097b5d0e67d5c65869679edeea9)
(br 119
(k 5 8 0x10ecb31cab10e63a7443a4c5e9ae63bdc474e215a97349122489d2ac9327cf235d1d2b552cf)
(k 7 13 0x6399e691ee31c9f3fd76679e549092176c735c65bdcc3291fe6b98e32dee31cff5db243dd8e6b84f9fe491fe795da6c35d0f5d8949929f7b83dd2e691e52967d0c7f91f3fd8e6b92635d0f0ea87c5c47d0eff5d8459ac34881c3c928713e2688f568879ccbb4e9e59f1918e6b9261ae63a2e4f15b43bfd761e44591e3d9ac25c9f1ecd6711fe3d87156a1d9ea9))))
(br 142
(k 7 10 0x35c77b1c6b88777ce44f9fe87aec0bd1e53eb16b9ff331124653a09731bfc338f24ea7d7621c43a5d9632d136384ea7287272c777c7c448f21e66a2251b1123cd15de10e752763210e750f243a244b90e47916b15482c63210eb1779f672cf)
(br 154
(br 123
(k 6 9 0x87aba8f2a443cf649a5c6495a20d135153ec705697b2f438949ecbd4fb5c97a1e45c93ab94510e4993e7d5eaec3885da74bd4484faf4ad3c952cf)
(k 7 11 0x234bd18ec91fe25dde930a344ca59e53e4b87fa1c976593344d8e9d1296b88f106c74e97ab11ae6393e13e7fa745268a3eaf49218e7fa747f9aebd2f89f21c79087a2a761ebb226589191768914b2ee8a794e83ca4c514f29f06344a5d7a13356d3e790f24ecbc3d9264ec4d5acf))
(br 123
(k 6 9 0x7b33c7d2745c992ad1aebd09b6b87b21cc927d8e1d50f5da3419635cbb5ecbd0e31cbb18e7b252bd4f85cab44a53ebd67d0c4992f47d0e6b98e1ae891266d274ad678cf35d7aef)
(k 7 12 0x1433bc35dde7d10e21cc7af8c977a34ad1aebd2327f9de931138c89710eff12643bbd964a47944d8e9d10e7f89b3e89f113278f2750f30f12f43bfd1a10f0f07faa50e3c9d55a1c4891e57a31d431ff194eaec1af2f99a5244c8712643ab55244c4fd0ead8c83e9ac3ea1c27c8f3c90ead13ebd12f3ca75decf)))))
(br 84
(br 162
(br 103
(k 7 9 0x27cd711b4fb1c254879f8753caec21e7e35e366d0753c84ba54876187944c3ca1c9563c748d913256c64384b9ec1ca7c7527a3aa1cf2ad01ee3a976191d1d58e1dd7628ebb13e43d2ec30ea14d862ec9f2fb1cf21ecc312fa0aed0e9d)
(br 93
(k 6 12 0x8f27d1328c83a3e4cdfe8708708344d0e554683aa1d5a13cff9ecfc9e90716d0831fcf4ad7fa1c2ad238f89f3fe66c725ed73a91d4f61e7903cc1d3e0ff35cf49544d8e13f2f27a5b54997bfd0e9d)
(k 7 9 0x8741cd71666189f638da1134fb1c43a1eb34683a986639e63a41c4f9de43b0c3cacd271f12e4f82b51d8fa5d661073ca7c47d2a970ef8fa1d861ac8710e20cc94a9ec439134f9ff3309b30cf227e260f6ab4a91343c7d8e9d)))
(br 174
(br 142
(k 6 8 0xc72eccf18eb104aa5d9e8b18e2adae18e8903fa6dae5552eb167c6c1434767821d871f12acf878cf31e669d)
(br 158
(k 7 10 0x7facc5091ac724c648c96bac4639ae3fcc708746b5e7ebb10e558c750865a855acf041a1dfe77897186a167841a27312947f93e558a167c6c6499650ccd8e9d19e13e43a844f90e8d27691a0d8e50483041cbd0e8d5d94912f9d90e8361820cb2c712a48d06bb32c2765941b0c2ed2631cbb43887618f6691333d88361a9592f7)
(k 6 9 0xd731c64a1e63c7c87aec5b4832ec2f906c34392964bdc43c875d9ee67ab46598e7b99e196186f741d554a41d1f226cf1966186f67bde629d)))
(br 142
(k 6 8 0x10e5991b63a244391f46d8e46daeb103ab1cd743cf2bb0c73c82c5ae639e4b655d4718658a5c4f4f2c7b19412848b0c727ac32e8da569e50ecf)
(k 7 12 0x7f9ae555d99e21461955ef6d0bb33caaad0bb31d0aba8951665d99e638c97b9d45d91721dee8d0838babe31e364588baec41b0dee67a16622c4cf43c4b9ae2c58e8799f1b19e8b07b64bdd4a30c61a66cf1364f91e4191abb0f2508ba5690646986464791068d5da1cab3d))))
(br 78
(br 100
(k 6 9 0xff3bcf70c281b1c7f98e0c33d2b48777856cd421d5aef7bb0c44d0363aac27b1926e2e27c65a1dfe47c65a35ee0ff4d9d4186324d97d8ebb)
(br 140
(k 7 9 0x45c296b3a5cf2cf0f28990e13679678792549723a56c0d56c70ab878ad12eab8f8b3aac8704bcf5567967b0c8ba1e7f90f45e968991751acc43a0e13e439565f6389f43e2e1174b9248722f1322e879e59e0878bcf5febb)
(k 7 12 0x1dec318667af4b30bd2891abb09b206ab639350f756bbd8633c27d9eef5e889cd49b47d6621e31cd48d1ee7f99e9b5d9e45a5064f97609767c748eb1c30d3e678f70c317c734fb3ddebd09f8facc33e6a3dcff0eacf4daecf3490951c8f628c41bdc51942ab6189f28d6605977d54879de0a359912614fa341844943ddea15e9073dd3519e9b16d87a357729)))
(k 6 9 0x2e4b32c44a4752e536bb172598f72e5760f27baed63350bb4d9de9a8c32cc3dd92bb3ed7444cb95da343bccf23277b1d6222eb159864a6c4f9ff19043cfa798cac441a35773d)))))))
(br 123
(br 100
(br 119
(br 97
(k 6 9 0xa1428f32d2b4529421073d4b496a850aaf07920c7d4f90e1f483528a588587a474510650cb55e9d2ce8f9215282c8d2834e662a9)
(br 87
(k 7 14 0x1212d45aab44192642cf69d2461625ac8d2624d230588c2834f8b13d93b57d2349a1449a46b53e87516a935688348c89a7691a4c8994347e761f46b20e467b4ed141ed5a24c49906a089da0cf6a542923126ad5489f24d6a2268ba474555ca9a26486167b4ecf43c96a1ed6d0ff3d4284fab4a10333da94c227c870539d90fa9a2644c8385885919ed3a294b52b43ca75272d)
(k 6 9 0xad2a40c33b41ad420d6a16a87107174b81667658a74a9065506ba4bc8fd7c9ea3f3ba283c8c33b96ad526cb25e8585893a549ee4628a9d0a2c8cf643ab4b54580d6a5aead441a46af8d252aa526c7)))
(br 137
(k 6 8 0xaf16a8d0935aab4ad95a2ecfa90a748586bc8d522a457c8c579775f90cf41c55a2bc5dc9d3a35c5ab1c418ee5193ebb46d146385f5d8bb2be4296ad74f9352aeafc2d5f2d)
(br 131
(k 7 12 0xad2743e894a7683126cbaead4568659f4a54ec8452847cc5522624d1439482ec9a41d0cc39a897aecaf30e636d4e88307f65a4cc356c54286af2ed0e1062bcd7b6ccc388c72ed2a2bd062ed73434f92757c6395535ccb9396d32e6b3b498bb10649abe1627c50d3ebb0e24193ec726a294b9a19429708385abd872d)
(br 143
(k 7 12 0xbb16ad711751b2cafa765c9969c8a0b0e422344ed5f3dc8465a746588f25c9f38ad68a134b932c23c9727eba718ad0c21cff658ff5d83695a8a9dd8727046a8d6a6395e1475f5d8ad14649ad48ba759611a852744ed050f61cd44a996ae84ad753a56852d5a30ccbaecc62a2768bb2cae95f65cc44a88f65a967aa9)
(k 6 9 0x14643a772d5893d4b55e8509f93a1628d1ab515a56c9525e85a4626a0d399e8a324c831346d2b62aa9)))))
(br 135
(br 119
(br 97
(k 7 12 0x142851e48a843c54f26d14a4a87d25a1f652855084f4ad2f6729698456943153cabc27d1a28c9f29ca15e8579e45394a839eb044c49214a3d2c91a4548aa9caf508a523453982a14488a9f457ade8ad14a2a97593ca742249d438a59429d2365247d434c62a10eaf22e4388d98a0e7aa9)
(k 6 12 0x57c5a85ad7cbd919bc276835aa1ca31533194327c5e9ee4603d9ac5e984b19c87d2e62a792d5464e4a927254cf43cad506af098d6d46cb))
(br 131
(k 7 10 0x1432a55e03bced060f246aa4c7435da1c50ca9418388794a98d769f2428a84f94e892e65a2f4ad0633ea744393e528875397a8914a5e9821c4834e89d3051b299a92127627450a250e20ca11b44c66a8d94d744b96d4e88756c5552c3)
(br 143
(k 5 7 0x2ec53a8c2544d4f2a357a7c2ec9f5a8afaed1a1775d54c8c4393e4ec274a946a9c54b2e6ac3)
(k 7 11 0x8d22aa92864d4455525cd0d472f153231825a9729a8872b552cf02d4a9aea0d5e50d770b172216875d91748d0b50c2a62e85a463fe86af22ea1b0d4e09d7f8448f24eaf5862d49d67d0c0afa198dfe8b89093b43678cf52c5788b67d0d86a9658a9041aa686bb0b910e45aa686cf045abc23552bba1c2c2d4e28588d1bccf54c8daf25))))
(br 90
(br 107
(br 145
(k 7 11 0x9bafa4e85d742be4fa35732d11a525362a62a1728d0493a94e1d4e29b0e2a9aec7c14e5193e8d49e8a42d2713e8d96c4cae93659c3cda45cd74e25488d19e8f17a9b85c942a53e25d9e4548a98c8a9d4bd4d820489b096227aa942b3d46ef)
(k 7 11 0x11a2a67a23e898f27d1528acf6be9f1de9e8c124b694688d3bcf2235528709b4393e3caf47795225e93bbcfa27c972257acf044e4e185de79083389273cae53e41d1311294d0d3514344a26ef439271062248751bbd9e4c498ccc29cef44a522ed73430af4597713087778ef4d929162635799e5da0e172d))
(br 93
(k 7 11 0x89a6c516273525f432a6a1a272724a26e2a41d1347e8a7928693ae4aea7aa912607727e4e9aa4e0e42c49d9623e0e49e3e930c64f99e23e17439292709f3e95f33e628fcf433cd627ccf9884f33c9f3ecd48594367c96274b071a288f27cbd0aacfae84dd167e0d35d0cfa1d162645445545a4d0c5262b5f8fc8c678be28689a1c9327c98aaa47c2e0e44c3c8d34311e67c2c85ae64b2d)
(br 86
(k 7 11 0x1ec933028aad28709b3d90e49abc4693643b1c24e2628ca4a4ddecf077c8e2a42c4fbbc1d53e9ba581c4f63a88330d2d8e09da5a1d9649c22a9f41946ef679e491a9626cef4f8ef4999627c96a4d9eb912623c3d93e8321d8e24d9ea9)
(br 79
(k 7 10 0x1ac3ea0c8988344ce33514b173238f8791f43aa16269b0bda287d48e2a968a5a2a7d4b572ef1238fa264b6862349ea5a9b3c88fa273d54b1c5483594b3ecd5272a62627a23d3a5ed145528aaa9f4a912352e7a96ae5decf)
(k 7 12 0x91bbc778ef4db1c44e162bb134d891a4ddeaf0471bd3649ca924eef4992e44c54a4e96cb14b92a5a22a877791325b431171d4f649a6caea5b0b25a49bbd5e12650a87130754992d43bbd8e50c48eba28e7a4c54396bbd9e28a9d25e33e4633e175d22e67a172d0af4391a54a17070b1aea7a9692d3c93d54bbeaa83)))))
(br 145
(br 119
(k 7 9 0x9f0f65686b4faf4a10ea13a49a85061527b56b1c4a496af53e3689d30494a2ea94185ed245797a9f13aad0f63049d94a2e8350b0c22a9d5898228d7a115519e4454f29d2a55a0fa9f126ad2aa4e94356ac45694352672bd4bb3c5482da7ca3608af2a4468a726d7ac1508ad0c64ed264552d67ae41e65a0f7432869e879a4d7d638aaf52ed7)
(k 7 12 0x304a92755e3059e830e24ea7c4e8c730d5267ab426d3a27d3f46aec2eca14d856a855227c54a72c72bebb46c7c514de4f894a7d8e27c54abca29399690a4e89b60952cf50c4c938cf24abd4d8ad4f55244cc72f49ea4a4961693b04a95085ca1485aa4519362e53e8f89f8985d96d0b92b051ad7))
(k 7 12 0xc23490a3cabc41e161e5dec310706127586ef57d1c2269b3bd5e9f04f99f1318e61c1c6398620d9eef3cab442c796387926d0b578c331c61abddf3910a3c97a26c9321c379270b0c6439e58ed70b12f5123c97217689117659ae790d73cae64a32c498935cb5ca1aec15f435d85e9065cd0d3ec383833cf2ad015686cf4f95a50daebd19e5693e286cf6bae5de97)))))
(br 131
(br 150
(br 133
(br 85
(k 6 11 0x286af0619855e5ad54296399e45998e60a26b252e331d0938e67963ab45a83ca4c588f2890f29563858a3c9311541a755ec90b15a95ed715e12aaf4bcee63825662aacec27662aa97e7ebb)
(k 7 9 0x13a831674b1559f93f46aec47453a75861fcd7598a59e458b5cad6386f22a831674b57a849f8ad478ad6389324a4a6aa832b55e2ccb16b92f17292a3d76b514a23d662c4c313b588ef5aa4c4786d1e4b549acd8e2542553a4ed628f5d816263a5a3c3d87b2db2941a745aa4d5ec9))
(br 148
(br 88
(k 6 11 0xd24e85d9acc31924e8ca845d95e1076d4eb24349272a8a723c9f38ad41fc714e89d9d8bb35caa15f431fe8eab14335cb3a38551a449186761926bac2adced47193438184fd0e422862e97)
(k 7 12 0x18446586c11761dec32ec5d9653a1a58287286193433f8cb2bc5560651e86ab17a142bd43883324d6c328e30c9f35acd3a25d031926bc9d1918e55bbd262d44ba142fa321ace29d08332eaa274c115703b68aac0e1e8d1ae2ae86955dcbc4994e5d82ae9f339a82be8f037788193e64a74bba1c846b95f324bba785daae8713))
(br 138
(k 7 13 0xaf3bc5a93a3f9965d95ec9057db59212e7f1564faec935c9e4274b51e4618b330cbb4384baccbb30cf343186ef16a2ada5120ad499c4a18ab2cc2cd0e1755743b6a4a7f6489f1fc35c8f5593ebb1de935ccbc2acaa3482f5ae59a5cab5c96913a2ad3b9388707f4bd3f3b09d418e2aba1db592b1)
(br 153
(br 140
(k 7 10 0x10aa5a7c4b87921d1718eab568ab15e165576d64a7427cc920627d2ed79d94b1666493e978b838b5d56b10a5a1c9513faca748183f9f8d723d562b33f4393eb19d93f1964f96b712ae5e55d5b52e2ebb)
(k 7 10 0x2b49f35c4faec479666ba5c5d9aeab0d71aeabb6835d6aa5bca249083ca5cab5d8ab58ae418e2e9d9565d93a2c49d4eec2276b11e42bcd647a76dac90599ae6497687978892e45db25860b6abd63471625dcbd5743))
(k 7 10 0x2aeb27922427d66b909f59b241e6f2554b36482769f3cacd73350c92e61e192870eeab97d0c2bd262cd3e1669f8b97a1667915e5d966c9438932cd0355857976b48bb2bd92871762cd2e40d5eaba1840d7659a5c8b90ec9166ab0b95e8c94388329cb955d0cfeb1)))))
(br 138
(br 100
(k 7 11 0x294a914a85843c3c65d2d52af1763393b5050f284525415895643aa55e1062a6b7410be52e77493cc741662ce969a962973c93524c43c3c0ba8f27c59996873f8a942d274b57ab42acc3216839784fa164c44f92661db5532f358b685fa498652d5e525571d3c925152830c623c8354aec54b0c4d696cb43865ab4659432973141857a0c5f47db5629d)
(br 135
(k 7 11 0x176618c32ea745a96930d3a872c45097a4ea5e2f56329162b91de9a857976ad12f4968a25cbb3eaf49aace9782ed3e558c397db4fa9db481fd5a1fc712cd2eab0599fd7a9f5c9e421d5e176619e48b1964fabe3a30c28492a6a98da56d57a1d5a0bb4f9866b14141841d0586872c443a8440d0e619568e9e53aa9)
(k 6 8 0xb12742bc4e95e872c63aa91722e48f2867d5d85ec9ca96b89aa4f492a4ef8e9e4475de548b93bca99789d172af1de2b492aed1e2cd3e42cef579e696b5)))
(br 90
(br 88
(k 5 6 0x7d09f3e9aebd252177338c849c7e3a27d2914e4a53e713bd7b45)
(br 137
(k 6 9 0xab24e9a99227e329d4a449897abe5f558a3d2c538e2468faab28b5f4faec0c94ecd6d23bcc72bebb0b)
(k 7 12 0xaf2744499209d9da2f458c9531f05e9c4b4a35121c48d6491d276322ba1ff5b8ecfd52bb0ad11254c7566262a4aab3f5dc2c85a4a8e94709dd253a49c7c45cff63899c5d1e4cc4697ab34faee8a791664a5261928cccd294e955125599935d8583ea74ad2f52520612e872ac5ca7ce246a1612620c52c86b343cfd535d0225294ba1cab2529f388794a4b9468226827fa1c7954d15772f)))
(br 96
(k 7 11 0x9d4f8892a42a512798ec7c549122a43f91a8943844a7c8f3caec2ad76216d708f21d525593ebb468419569f10e21d0621d56bb4e8499d44ea1c21d3aab42e3b192420a7358a943b0d3a13e2a556b30954e8a953b0e3e1524ea3459a7c548f227d1ac30a1a1d216188f81aad770f)
(br 144
(k 7 10 0x2744e91d588bd2b44768631a7447a3576790af5d9622ecaac753aa908332cb35e9560fe790bd3ca3421cab4eaa57609d59aac579522a4795d8a94eb0e3e29c559863da74bd13a2f48d53cd6530f10b2c55a2beba2ec2bcb3255522bcef1664aaa55612a4795eab85ac63a0ef1625db2eaa7d29455c94554cb2aabb4387f3bd562ecab85c753ac9)
(br 84
(br 174
(k 6 9 0x4eaec2ce3e2bc9d5da1c3aa522acc31ac998bba5a1c4fc85a3f5f0e74b8ea553ac9166929432ce5e16687166ab13a1599fa24aca750ec38f850a1c4ecbe530f)
(k 7 10 0x43a24753caec449621d4892c63f1d2b44193e56859c7e3a44c951ac5791eb12069aa1d769d0ea0ea8d5d96216243cec44d3f1709f5daad3a21c5693b2ae3a750c34392a9d11d55ac63e2ec8b22644c41ac53e186832ad769d94c6440d3a58829d673b166ab15943b0e3e10e97a76530f))
(k 7 10 0x8912750d355263e794a49a9de30e3e3bd1f3c8939de87156b11034c64e0d68db6cbe530f1625599644d6661889a2e18e589669f55ab66624ccb2cc2b50ec32768b96625586ab8f93b45cab0ab2c865c7cf28715f55a2f4b02ce3f3b4b8af20c5f55ac42ac9f8bc4d7719)))))))
(br 127
(br 140
(br 158
(br 156
(k 6 10 0x16653962c70c78596220d4eaf14e59a3ebb0932ecc610659a9cea678bb23e58d5320ddec711f2f90653acd0e8baa43c97625ca73aa2e1e59e19eef1439f91657a9c2ed8e54e2ecb19653acd0eb5)
(k 7 11 0x45c9d824aecc98b9ac45cc2b119e6391f5d9968711792a3e7913b6399632d5e599dc508bb4788f65861a9ccfa1843a2ebb5990f8e8a9c5d0f9895f2bf3b2c624cb39dd2464d9d178faa425ca73aa7667a2e47c8b8b363aec40d1e49b3cf232cb3196bb13b77b3c50cb387a2ea72ce8bc7d0eb5))
(k 7 11 0xeb1d0750b543ac63b3902d4eb1d0af548f2ad438ad2ed1d4a8cb1973b17665a1c64a3a954e91d1cc1df1d2b50e9309da5d3ab358d142cca72ed1d608b121c21d631d9cc2c21cb1a28752c63a08f9d68a8711e29675438a732d0320d631d5a811f49a84a73ac758212ac10ef938ad8f887d951f4a8ef40c8795a41d0c569771f4384799641d0d0358d153acf))
(br 100
(br 119
(k 6 9 0x32caf04f62f4b4eb0c20e3a8f89722e839e82d63b4708745d073d6590322c0d2579d4879ea0d8eb113d4855e2be8b26d8f0b)
(br 143
(k 6 8 0x46c9d26c18ebe0e2c7a5abccb15f4d95f15e2553a9b6384844dcf4c75f5dccc4b86f2aa973c90b5784f49ec852e790973790e2e4cb90abebeb30af1969da5a2ec3)
(k 7 10 0xcb2cca1abc286af87ab427a7557c2c236425a84750e46acd52bb0bb2bd360ee8baa44790f2726c93aed969d11e25454a0d8e4955e2a454c842d53613a830d2c732c4b89c9350eb354cf56210e23d522aa9d90c740f33913b214d88f54cf5772b)))
(br 135
(k 7 10 0x419860c354cf686a722a5a8794e8af0f29d2eca712acf54b2c2868754854d6d760f2b90a5318ea03797686af43aa62a15f2f4847908b2aeaf549828785acc2cd5212e8d2a57613a8d272b50d2a95385a9833514f2713d53aa59f2b)
(k 7 11 0x224a72eccf17667867bbe7a7905d99f2b47c67bbcf220cbb474ae860c7c67bbe3b594f51222b2547c599772f2073d54a1c9c93d5484dce4a98f93d10631e064989340d0e20d9f1d77ac432c8367a3a2e4a94e67a145ac952711129c9522166758a9cb9093afa4e31e86cb8f9032bccf09723d9e7323e1e53a588ad67b2c4f531a39318a94e858894e47967a0ddf4b))))
(br 129
(br 119
(br 103
(br 90
(k 7 11 0x3e942870ee63a4c51a2c63a3c2265a45a5c1aca110e7d49835cbc38b2d2e2753d0c73cc751e7503ca3ca34392d273152733d4b8a123d8e8312631d1e4b8692a45854b519e50ead0879e962204b12569fa1d46d7)
(k 7 12 0x1629d0d751b046093a0ce9398e9d498b145879274c113b2735d4615a9d306321e4c310e10e7951af4c706721cd75186931d06c196a842e62a4f4aa4592115a4f57b153c8b14e91d2b42c55a9d8c83cb1c56855508a16baf4215ae56ae65a9704563ab10f2ad4b8232a0a3d631d548ad232b14e88f0a1274ee836088920c4ed542249596d0c6092d3c83fab497a871d4ea858eab))
(br 133
(k 7 11 0x670a1549dc27b3f52d4787a1c5a9194187b4961e16b3d0792d67b1d0f2555435594264c84276872da3abc15523e7b233a89cc8d1913b2d568a1cb443ad4a1aae3a4bd212429cc749784489d4aaae872d64b1c30646485190b59ec8c5acb58e14364c845acf42bf398e8b59eac55ed7)
(br 138
(k 6 10 0x15a4e56a2d58f2f0752f52e0ae9713d17b674ba4d5e24cb16385aa6ca315eb118e5ea4daf2308f43849b1c4ae1e8750b0c87890d0e8e4bca3d0d8eab)
(k 7 10 0xaf0c957a14a9156234a14665631d0610eaf2ac3390ec38788714a9310ec312d9792d8987b90aaca292d8987d90abd929d1ae4645b4fa19691db53ac99489d2a50f10eb5087abcc732d0ec918e8982849557ce686ab8e821cd732cf30f1ae9cc64a394363aac21d5e20c3aa3d8e6bad67ab1))))
(br 107
(br 140
(k 7 10 0xc14b6520de9fc8c2a50623c9b5a91b179eaec8e8872a48bce67a20c9e9e487050a1441972799e88723e671796ac4968418df3915e5dc3e7a4e52d58c2c28c9758897548a32858214f37cf4a30839e88396ac56acf)
(k 7 10 0x21eb108d2a61ebb11525b4764a4c28d7627f3d4a4a795f154d88e91abb27a8aa4d532324e0a387cf552cf22e48d2622eb543c54c8d764b49ec8c4395e5d83aabcbb9ec3e1628c93a5ca105550b04a9146b567c948b9270a951ad59f13))
(br 103
(br 137
(k 6 9 0x49c2758e3ba4e4f51d5492796aac2b45050f1d5489d4952d93ad4548836083ea8c935a8c72a496a3a56ad4c15092b093d14fabb24e96ab53b19)
(k 7 10 0xab08728cbb4497254ad44b98e4764f1916a1429d10eb5938b523a1ed5a97548a12b450ac449d420eaad4baa44591e28d2e43ad418479aa8b147927508391558b9ee5a9d8cb2c2748aad29723d6a32d0f10e21cf225d6547cb64e09d2b6aa0f27b1bd429712e2b56a8f5491d12e438b12ce8731d0613b58acb2747cb6332b))
(br 99
(k 7 11 0xc98a977170ab998c98a9152ed0b5990b25abb32452856c2d154daae86454bb65cbc23b334e89d5d8cb58858976cb8bc642733d1932924610e9b64c565f2b08710e20e532d97864a32b30871be8a58a862e1771751ca3a7a2852949c999774396cbd5713)
(k 7 11 0x166a1c54bb1236598624e9d5dcac659662ad621632d25a9d5dc6410eb3186cb54a1622a27b1543aa65642e32454bb052e1e64c553a2acc95daa45a99255856a4ac954c4c898c99989d4f44d91e43d972d58825a71274b3a7cf43d957135dc662eaf)))))
(br 107
(br 150
(k 6 9 0x1b48504f5133945556790f65e9562147949abc57842a954e50c9488744d135d2273950b04899191a47943879214ab6784e5571303cb1d5648d534dcf512b5)
(k 7 12 0xb155c8c5793649956c909b14e83162ab57c324a92267b23aead427b5d91b042be7a112578a92254f3d15e55ac56a60c3c2d562899130933cac423c9b58ad63a2344291a235571915f57952c91365389245ad423443ad54e55c3e7b3911d5497263982508ab3061e08f58926ab14a57e3a56b1c26d624f4ea22c9b23d5627a853d87b49abd932118e1373d5a8b116b3d57822d5611eb157d0e1f15))
(br 99
(k 7 13 0x2be5aa11364ec8749ad4ab1150792d67a46ce6467509d454a915275116cf9183d9d51b14339143214551913b2d558a946d154e5192272d5ac7454a324543ccb5420733ccb53945556157131e4875aab40f7312967a8e92327a938d858d756a15255cc42c5571d9c89e9a44953a1567b9ea945589d24ebf1d908792744eab44983da153aaf13a4ed26b5079499124eaae5ac9)
(br 103
(k 6 10 0x28c7717a60a1c60a9c0a98ea9e4613a274798eb0cc196a843054eab083ab90e2b51d4e4875192d091a2e7a112733392d1133d41ce444830a26ba8a88b54a731d0a943ab54eb5)
(br 97
(k 7 9 0x2bc578a39497a6708555e5a2ae2a578abb25527715a418ad55a32304a9152890e64295251e2a9d87a1c90a2a9c89d46854c7542182ab23aa19689f8ada5cb49ece63225a8545421542af2d294a329d0de4690ea9055c667a96b061ea7)
(br 100
(k 6 8 0xb59ea3b394852d25a1424a9ee721275d2972d10649a2739ab99c0f73d9ca5a13a7b90889ad53914b4e92689cb6ae77)
(k 7 11 0x634a4872f4b90b9a394eab060aac8a8cebda394f23041a9d831914e438275472d4557a2f5250a39ccb443896a0d4f3d60c3c4b55a8e8a32c61e17a55ac672294bd1d4572acee4ec752ac498933c912bda390f4b44767296994518831f4f2bd0d3154394b43c5cc54339062e55b2d146899622994b43eb66088ea1e3255ce54eb5)))))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.H2 :=
  fun r h108 hp hmid e1 e2 e3 h3 h15 =>
    OMA.W315FirstRed.closed_to 117 (by decide) [104, 106] [118] (by decide) OMA.W315FirstRed.r_bits117 OMA.W315FirstRed.b_bits117
      OMA.W315FirstRed.closed117 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e3)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e2) h3 h15
