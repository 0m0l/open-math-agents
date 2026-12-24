import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H2_R1_H4_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H2.R1.H4.R1.H1`

Every 2-colouring of `{0, ..., 216}` with no red 3-term and no blue 15-term arithmetic
progression, with `108` red, the next red cell at `p` and all cells strictly between blue,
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
    (hr_bits : ∀ x : Fin 218, Bit r_init x.val → x.val = 108 ∨ x.val = p ∨ x.val ∈ xr)
    (hb_bits : ∀ x : Fin 218, Bit b_init x.val → (108 < x.val ∧ x.val < p) ∨ x.val = 217 ∨ x.val ∈ xb)
    (hclosed : ClosedState 218 (r_init, b_init))
    (r : Fin 217 → Bool) (hr108 : r 108 = true) (hrp : r (Fin.ofNat 217 p) = true)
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
    rcases hr_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with h108 | hxp | hxm
    · dsimp only at h108; subst h108; exact hr108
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
      exact hmid ⟨x, by omega⟩ hlo hhi
    · dsimp only at h217; subst h217; simp [c]
    · dsimp only at hxm
      have hx7 : x < 217 := hlt x (List.mem_append_right _ hxm)
      have hidx : Fin.ofNat 217 x = ⟨x, hx7⟩ := Fin.ext (Nat.mod_eq_of_lt hx7)
      simp only [c, hx7, dite_true]
      rw [← hidx]; exact hxb x hxm

lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 218 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 218 s :=
  reject3_sound (by decide) hk

def rootR116 : Nat := 0x101080000000000000000000000000
def rootB116 : Nat := 0x20000000000000000000000000fe000000000000000000000000000

lemma r_bits116 : ∀ x : Fin 218, Bit rootR116 x.val → x.val = 108 ∨ x.val = 116 ∨ x.val ∈ ([103] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits116 : ∀ x : Fin 218, Bit rootB116 x.val → (108 < x.val ∧ x.val < 116) ∨ x.val = 217 ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed116 : ClosedState 218 (rootR116, rootB116) :=
(br 130
(br 94
(br 117
(br 95
(br 81
(k 6 8 0x41a032316f2b2a64f925426461f5254265747147388b79191d85cfc848f11c63a23a8d116858092342d07371011c51a428a74950229d3b27)
(br 78
(k 7 10 0x1c45bcac4264631c3c38b5c50ca93c61e8e9ae0beb121e8ebc6ca8b038d4646565454768629d2514e92d0d3386838d4435e3622ca787d0c27d4f27a99cc19e4648ea2081b2a2c87a46a7a192585a4e83)
(br 84
(k 6 10 0x26c2aa1e1f53f51061aa70143d4e2ab534ad361ccc34fc6c204b79793743c962472f4fa2c2e51a4f831d1c9aa2221e46434d88ea464b1e25ca7d1617238a7d873f)
(k 7 10 0x1094693446916b908b42a0c2f8e26b88b41842c9c43d2b8488545a5d724241cdae8b5ba6c4692343d0921f1b2ce26e4a28691a6e1f3f429230b123646831ff1d2362349f9a647011365b89b2c485a1c3d16a70fa468891c48d45891a2d1b27e94a365712761bc4389cd0a9f))))
(br 77
(br 107
(k 7 12 0x2132349d251494fd0914f39a9e4693a5745246939099586f92a7487a4642c53c8e869584ec8c2a265a9a470f92ca4938b791825ea727053b596f23538a993b2727f2392c343ccb650e1e29e46524a7ce44ec9cdf1b)
(br 125
(k 6 8 0x7713a84a5c95a7e44c6ac94a8c8e8e832468da7c4fd7248dfe21432aa6370128a3065244d236a92910ed59f84bc8dfe21c84a5e5ebb)
(br 149
(k 7 12 0x3fe962da46418a0d0e1e4968e2132343eae770f30fb670df0f4955e20cf3458ff354b928a5c9ff358488b125a194d3a9710f17d333791b3e92d46c9d09d37b064b2707a1175b4a4c21843cd5e518714e8f44e983270d544aecde0c679abc8b1aa5cc2440a752eb7)
(br 137
(k 7 11 0x4045388dcd612f311b4a48da149d53a130f21a2c66a4948495f35546a613b2946d0d28e53d4e1e1772d2a680c6c9d938b70fe4e8531ed530f0f65196f011253893af321a2ddaabb9f9bc444812dca9d1c86c3d5e08128ab997bcc5cc3e121630f3cd3a970a8c364a4a453c361e29c9294f0d938a29ab41247094cc4461a6ac967e83)
(k 7 11 0x13e79c6c9290d495064fc9c1cc8d94ea6495e70f0fa4587d13e8b236939274fe4648d3f87a9d1a14f2307745a46ff123538a3c364b0f27e5453f3e8609464ea4b3f53c9d061845d9f4a721e85abc1654e9d0f3979254b52f87a2d2f4308d93878a36462a69fc9c4591a2d8df1b12d938a4c6cee25d162353e49c46a9cb79fc8e0249c1f48b9fc8c9fa4e91a345253f8da464053f939bde74f)))))
(br 107
(k 7 11 0x3cd16495174184351a61256bb49abc8586f5d9262dc8545a944192749927172735ba74859179388b2a31738886972934691741a7c4588984a4e1e49d1239aa57093f90f15e7d26e899730921e8b46853083579f4247619bc244d6868b85a5c4993a1e428a8393a6a8938893236919239aa8653468810733ca2439a748ba2d6ea7)
(br 83
(br 91
(k 5 7 0x9d1462053a1cd126f0f644e8279a3a792e244878c750f13f47647013cca68d)
(br 70
(k 6 10 0x91dc4438833ce6e38cd43cd234dde238d443d90648cff61d0c418813d9268923a24689a0c91c0446e6ef39a91b3fc2f9169fc8e8646d2320cf3034bc6468dc06a248c89a6f511fe91d0e1e53)
(k 7 11 0xf220c799e6ce9f84eb062f3d116449453ba9244d0f1ff1d494274ee44c8e7e13f234a51d3c87b27c399e23cc8da7d0a411e641954419e646d3f4511642ae66a0f29f0c18b8831e53f3d0f22750689939c446e7a3b90f298890ee22e7b44c4c619473f3791714f3dc4c8b0413da752ea9)))
(br 92
(k 7 11 0x27c4ea5c30d2e4595e11a974fcd44b986275263cd16a913a22d52b713a42491a2d174f52e24b0b45d5e0af3389f3b92f4308d579174f9371fd2f3513b2795a0c4e95e2dc549dd263cd012865492540616774b8274ee8babc3d8fa4d48bc2ca69741c4c256979a8af2029727d1a27c4bc0552fb)
(k 7 10 0x1867923497061cdd45578459e54b3510b99860a9448ca6b1618a8c2e4a2c432a8e2e187431862a94b3508a9b93b2795a0c4b95e15e83216bb998a3a4e83222979285791154546838bc4c30d5e4f8b113e719a841abc8da7d1afb))))))
(br 125
(br 132
(br 93
(k 5 7 0x58a5c448fa9f13e4dd111fa85a054ab313e8f0816a90e1ab674b87d1aa8521c97a398e9b)
(k 7 13 0x1190d52c63235537252324e94e4db1c1dc675798e1069b125275071909b2bd2541c2d2f2b2462e42247d919722e50661cfd2e4dd2b578a989bb1c7d2b48d8e116630c26897efd26c6183995f3749a36369f09f29c53a6ce61367721737232469fe2366ea74595725ea75793727c9d14e8d638a523449666135b1c4c6ac967e9b097d2c4dcccb626d3b1923292c2d2ef3))
(br 141
(br 93
(k 6 9 0x43a0e95153370871e52a478494ef6321c6f4db0c2bc794a8b3528875493f0df4731d37130af4a887529520b132a1d36ff)
(k 7 11 0x10a2e55267135598a91cd250f246a2d722bc639841c4f2469cc29f51388715f91a8517ea961a7c27c61926af46859abc8b182a49cc899fe854d88ba2d2d2aa52b0c54d3f136c7a8c4c96bfd53011725295e15e51535539ce322bcc32e51a14e854d863ae457a6c4d98646a9d52f3))
(br 153
(k 7 10 0x444ceb918e49916ff11f41d0b57818c9ba3a5cc789891a228b545fe8321641d195393f4d94f5c8469522366a8b26b23445fef308123e95225fa8595241d361064bac44babc30616a52a423e7e51e526a98e9b898a90be21d1631c87a8a6dfebb)
(br 126
(k 6 9 0x24b4709d92cfe269718623e26c72bc2e52e0c18fa46c36388fd148b9536357a7c103538f89ac7c428c11852b456192f11268cdca3a6e8f31e26bb)
(k 7 11 0x4ad013fc224b1619722024fb0cb9468c325680ae5524ad0104ec4de62e6033f4da5c5c91330cb94692b27c4ac053630c9b54b1c5c9017fa2e2e4f389895a5f111e71f18e79c4d360c789bcc89c0552af08961891bfc59e7e63c4d3618e530c789a3d52bb)))))
(br 121
(br 77
(br 75
(k 7 11 0x378d6490d6512a649e56691333baa6172a2c7d1649e566109ca5b532a657c9d3f8993f213279596c49dae35478cb5450d592987010c245ae63e1a276d4d452e4a2aa65cc26276316e2dcfa608d74585ccac9f87d93c4e130b23e23b4347d138782c9131f9991f50d134964e0b9a1a3e8b227091ab259f85c89545a4a84cfc849da92c9c5ccce569d)
(br 65
(k 7 12 0x47c84cac41e468fa56a320e47c7fc1d1647c9cc1d5f330b93088b428d5276722468b2dde33f1094753a27424b434cce69cabc8b5c91f15e45d0de223a96d0d137fc3c3c49d3f8451c4494e29d13a0c2b99cccc5b578a1a7c609a367076a137d60d4ce62a292d4d3f1259ccad4727)
(br 55
(br 147
(k 7 12 0x59c53d1a16c44ace8229e7f2ed8735022c069e8f8546e71b1aabb89cfc0c238a341c672812268935d5e53c5462692ce5464951f24a80b5c57c4ce64043e90244c4d775324a495395194f0fb3924a89a255f2b)
(k 7 9 0x519772d1472b26a354f195977232ae15e4ea9e8e292a7ce5af1b0aaabe9e2ec5794aa72de3e48caf22e0f330a93c489ce44e4e24ad23b3a2cbb3b8f12ed6f3f1fe14178c7d078e9532a268cfc1ccbba9d04a0871a8ce6270f))
(k 7 12 0x22c6191c2de3a93c3c41cb745c8c9596e53d2b9383ec9d0f8396c2668dce48394ea32bdfe22d6e1025ba8c93a3653889c9e12af2393f16e83ccc6bc6c10313518611f55f272d92726a95a7ea323629ea7172b741e663c4b91e25cade7e8b91884a0445ae42de3af12271b08b3468689bfe1e8d))))
(br 107
(k 7 12 0x12b47c475134682e65689a351942e121fc45a367e972264e81ee971342c4e90b2dc8d5ccae12af09f1cc970fe27c8d0e29d5792e7b15e4b84f92f379f839a7c976896e9612e812943089761cd44fb461623c27d27371669d0f64993a0b6931ec499bd72af07d23c9d8987b4a87b30d7223c9d2e64a9795c9c4f89d2355e0f246a9c234892da7d8614a57a2457a549d12533a15664650b26a6f13e53a35171b)
(br 92
(br 69
(k 7 10 0x10f25e9189ebfe1f430a799a5e91a374f16e46e9e48d1bb0884c945ba171d48c2a6929ac6cef3714f9f97b2dd4f998b71c469878a78dc7c8792399c1ca587fa343baa50b9f88ea0c5f595391113c4ef4f9988d42cb7849352a6372b)
(k 7 10 0x24cb308f29cb38d99c274651ec479070b9389b95393a3ca78d9cc4f89f10641cf69d9389d27c8da9d1a5b89f226838469de569311a46c9d3da3d52c70a71bd1a59883d2d1b037c9d672b49850e4e1de260b72783d2c2364e9296f2b24e8396f0b41abc89889c249ec9cd644d1f3d893d86161ac8493542e26939876707b20c6b93c942167d41ade5697))
(br 97
(br 89
(k 5 8 0x2bc2949522e6f1b0d5214951373291e78a94fe25437a255f27)
(k 7 13 0x26e834ba948d90778a7c3c60ea302ba8e4e05f9ba8caf31c978989f0e23fd1a37abc1ff2b99a5cee31c96a8caf23237a5a8b839371624ad0757a173321692c9d06951064b83e90a3ccdd0b12b788de7103b7fa3546039cde36939c4832353e49c1a5464b92b1e33f46cfe45cdc4bc2d4a8f093a6f4b5193714f939199bd2d8e52c5195e639c4f62a69aa4a6f0c79acde36a7))
(br 87
(k 7 14 0x4b44bd14bb4ac25d77131760df4545c1c49e4a23f454583ea4b2785a0c4688d389534e8499bc8d07b3c47137a7636026687a05063cd0cc6548ff46de42361e47d067145a9c237113c83f94f1b448d546ce21073794e3d2ed022241c53a4a9126f1128da9e4e47453c9de2b3)
(br 82
(k 7 12 0x12b2564acd151828d06d1599772712e25da3191164b9766889711ea30ce34546b3166bb93d4c23ca74b8bb898bb93cbc26e7346e6a106d18c8ed29c788f195a36d193a7c8d9824acb329de21127f106a31192de968b08323e5645a5da31d0f13e8f1459453061226e3c4738ea260cf3593a0da30b)
(br 127
(k 7 11 0x23516b111622d062ec8b0d260cacbea312ed10e62dd2e46c849da24e5f3ecad4654c2dd27474939a66f3f5d8a325ca92dd168f0c7a589d43e362862a2694692e41ccc8ea6f0f0f24651a3451941d3741d2c46c6d16a7)
(k 7 11 0x8d93731d76a90be41a0e5452742ca9c6493cac96c1d1e5145bcb51b68a8c3d9498da9c20e6e0be41a8e2621627e4ea313e89aec89a569747851917375389f08351c4c20d6227d1113ed123288ac66e8f1274e88cd2c8b26b1b9ba9ce709))))))))
(br 133
(br 97
(br 82
(k 6 10 0x4ac47cdd1b12eb911e8dc0420c5da566b9e52a4d89ca2c7310a4acd29747b049984dce68f93b44808855c89f20c4fae4f220c4e66f3f27317272a2cacd2f1)
(br 145
(k 7 11 0x22d06b103ba15724aa5c93880a348741d160d2b94b9769b03391b80afd0e46d3723701202b946aa412e694a8872028d4d83893749e028d5fa8c598d74688b5f88523a8d26aa8a8b2786893b5c9bb44e65c91d514468f2b9136a29f5e29f)
(k 6 12 0x25ca91274f88326ca32a8a31c4106c1a1a5425c834fa2410abb35d0eb12a4448a928ce2bfa284da248d2c48d847b04d12fe6e9f8484d8951e48d4f9fc4f9ae8b10a3ca5d7335)))
(br 81
(k 7 10 0x26e4ce0e831664953620c696885d93f808b795a6cfa4e50124aa2cac4ad06d152c9c4cc83a2cd149536304f106941b454a0f138a6c46b456f1d0b74d92792847a962e2a2a52dc5d941809255155141c9cfa11b1d2ec4de669f95193a0da3130bb14b2b47868cdd6624e4bcac89a3ebb4d8612057e49d1328b1f06acfd6e8baae93cac8ca561f5a25fcdd0709)
(br 93
(k 7 11 0x59852c1cb741a2c19c52c1cb7419f4345074d8a926d6e073609e29b52c742dd360af41c1c8f1069b3e93710741a549b68c9c5b8a0aa327928a2cd413f41a0536b7296662bc9b68c4c19d1b5296e2a69b10214d623048152a5e4a12b0f0818fa6e87a0c52a5d1626a832c493a6da2d716652881354b729506204a4a4a899234adaa9b23d2f09)
(br 89
(k 7 10 0x11b49d3ad70a668a9443ca621e9d27c838484fc9d0f35da27310f35c87a962e2941953ab11ae5261e818481132741a95a27f08184841a95a2af09f95e83a28b7047a0e69418f13ca963a26e9fa0c9bc3e1217f1b10252c3dae8b)
(br 91
(k 6 9 0x21e730c23e8608da30cae129710135d02404d74688121eaba4e514c32b1a23e8c33f41abc809ae52d3355c78c3c7894530cfd068b)
(k 7 13 0x1274251307d93c045c8ee84c3c4584a53345c1d5e89a121ed0793a0c938738791625c7314392a4e8357b5c404d1939ae22e8a184a7a2d72224bf84cd443c4fc9c4fb5ce609f9fbc46bc95093f8849494e63a8d28a84a3a8723b074591d4947d1498ea2c299aa5cc252f2311d4588521e5341820cb945d0c45c0445b0495a266ba028f23a89a1259d4f998d78794d2ea5))))))
(br 127
(br 93
(k 7 10 0x20c2dd1316f3741a5c3b4c352b5c41c9ba0ea3294f235d2e30cd118668c8c30e4f2b1fa294c73341a549ba26233139fa56116851f44ba5562045cdd2b999bd528f0611b56e378892c4449bc8a41d3310fa48b741a032b08f4b98e83c4cb61a32320f3309399c4d0e9b)
(br 97
(k 7 11 0x31c57901518d720ca32dd2c2972d63a7e27e9727e49e02a311a4186980b1e4612e63c76669b20e5f93633833ac4a54192d808b123cbf13633c745894a41d368399a2c56c89286a79c54e29d7e2fc8f18e9b09b8397e8b8e8a1cb454cf451953392728b27a2fe731711a26cbf54d260229c9b14a8b6bc6c2562e6384db1cafb3841abc4797ea30d79aa32a50c7228d731ce29b0ce80aa5172b)
(k 7 12 0x5ba0c974fc20d4ec723a29e031b0c72de3a0711855eb741ccc4ce3a52499d465a0d1469624ad6e8dd245bd2c3ea3747948c74ac6096b2988d8d96ea79cc3c608b7538a7808c72dd0617c2fa3e5612b4065b4b4fc8e907334d92b10145c1c95895c5e028f0718e8c718e8b80a6c0693e9bc8d8085b47448d1b0145a9c4ad1d3889b11a6980afe36a3)))
(br 131
(br 97
(br 69
(k 6 8 0x5145d959469532d05da6ca996825672c77ec8c5f972958b12949ca6d0614a4da0d773313626cb62ecd73c923468671530135cde28c214e29f1ae9b13e80aa57f1b)
(k 7 10 0x86aa7274cc91a029b4ac9c9063d92d49ca9959331532d08541b0536c7256af14a26cfa49cf207e994d54aabc9b0ca78a9506bb27a9c8fd17642a6c5faa6923f4a98b88f24c47936c713e37abc3caec2ed0135e92a28a4901a99bcbf9cdf4931b))
(br 93
(k 7 11 0x1f4d12260a2a3ad159a4c4668a24cb393a555e44c59a55ae23a6ba2c4abb54a790b12dd5e475363448694aed9386bb46464acc70ae4789b40bb42c52ad1898b726c6094a0be32d15294355f2714a2c5fa2bca55b8c74dc4e6683)
(br 89
(k 7 11 0x2e43b4fed71da9b22c4d8769a30f3f94623293d2c9b57c4c9987f09d215da68916d78790f3c55e5042e4fe51cb420489a0abc57b464f2b1a22943b4feb91e2404deaf09d26cde769a2d72486b8894dd04a7153a0bb452b461e47442b5d171b)
(k 7 9 0x11b2bcc715e504c16391b1fca39294e6a6af1629d37c3c6093a43cfe0c293cac49d294e61f5357887a9c9cccd8e830ed938529371d45893a945b9f44d8b7539a31d2828d89598e919f65b011363da464acc75ba0e26a3))))
(k 7 11 0x9d10a4ea6c4a94aa1941204d17e953073a99bd371b0952749b1e89b42941095275727b93cac4da8643481499664a45bc36462cc9526e36bb1265385b46d4a2c52b4fc2dd2d2e0e29d01bcf72711937c6d3a7325613a7b93895276367f256224958d87124c38a74f6af5985ba24811da619a23ca547e84292a7f58a5c3f96e46cde3064a205da4dd1b61a957713)))))))
(br 104
(br 82
(br 87
(br 133
(k 7 11 0x95bc41e283959aeab1865999632c65a0473419b428ccb20c78d365620c73879ae7d2b25996e20d466588911234a0ce621c9106759996a10ba658e683948d70b39b9be360a39bacc9583ea8e6e8378845d372dd06910cb2dc5dac86fa0a25571d)
(k 7 10 0x41c465274192783823b3793c1d672b21e3fe3a2cdae2cc7fb0d1d958d712244c7557130a741d8655837c744592744b5d671b1272a61e22ea98c60933d95c9d06cb2364ad358a841d54a6cae321869127d52fb))
(br 96
(br 135
(k 5 8 0x12927a8b226928f344e521ae858d9437fa6c25d1acb2828ea16ab)
(br 141
(k 6 8 0x46916771f6559fc458fb2acfe20e9f0eef3116d746cdc7994e83a2e30ca326dae5b1ae07347d663b0b)
(k 7 10 0x2167d9e74b2567d91d79a5c8991d9b93747616a30977d894c76171520e7f92a23a799dca72de960be831071526e83907a991d8b9cd461371d106538ff1cd3665bcc46bed2f3311a4d895c1c4dbfd86253130e6a712a12e4fa05072b0694b87f7f883474e69b7984748d4bbcd961e67313741d3495a6e1472b35e821e66bd76528d09ba0ce628ca09670da46d766e7347c761727)))
(br 97
(br 141
(k 7 10 0x9bbcc22cb622e6ed70fb24e9bc1d3e4dde62529a96c3e8fe45cddae8d0917d82da15ae11e8549c9b9cde73d2c641d3e49de66b89bbcc468fed79f8671fcb30d73fcde56ed0e65391e518a34d8a31ae8b469273fc44b5cfe27acb26ef30b337c1d524dc3f9254deb3171ae8ad26171d)
(br 147
(k 6 10 0x9728c95c1c4da5665bfc3c56639913518b309727e6e832d8f1426564253611358cce4de129765bcc399961cd060fa47a8c42506479fe6e0e61b6bb5119d3f948834dde30b)
(k 7 11 0x455090d745de223b1709aa33377988bcdd2b7fa5e134b1e63c43ccee47cde160a926e46ff3cc23cea84bed2e3ccd751cfc9b91d518ab4ac9b11faba6e8b7f84192a8b8382da96419e2774dc41c1c83a8c45a564d88f47d3765a5de733)))
(br 89
(br 142
(k 7 11 0x10b11252cf11cc39c2cab48c3c11f2b52de6426163cc4266f0b1cc85bc4ab879fc1cc9a379631e626eb785cfc85c24ca78a8c2ae1e1e2f311e1946f0baab5b8b76bc2d07a5a2c798e6518a34d90724ef33f937226a4c1d524fc156918b9379fd642fd0435d1648d26171b)
(k 7 10 0xfb42d3310b3fc9c7da1699894bcc94c2c7393894bcc45caccb24e6bc2e1e42cf14cc26ef342cff27a69b4919568d842c3d1b0da2c49f4183f9b637277993346df73d0408e655c4c4589b40956d78787f112a921442b5e36ed))
(br 91
(k 7 13 0x23412e20ca745dc5ff1d2564d83f92e54c3d571308b87b2c548e63f88788326e3a6bd2d16244469572b03e964919491f45de22128955c75470b266b18cb11f2b8487f0b29726ca39f86f25c7f92987a664dde34b45835d279fa0c9f9ac51cac9b32c6589590676a32ff35e968b468939fc4ad3f46a8c4fd2b41936970514e683236968b5883994635d17370738793f93ca44dc50d073f8ebc616f3)
(k 7 10 0xa592795a5c4bbec1f53e29c1cd1a9779a2c4b87986d7fa5e660ff799fc799ce4e2a6361ccfb12ef347a6c8d89f8788da3d5211af33fc7fc3d16cb046c6e0e2bb2b24e49e568d1074dd0623cfa1cc8f46c761609a8329699a4e7d24e848d78da35e6a3))))))
(br 74
(br 93
(br 126
(k 7 10 0x938da164dc40d15f6af20e858619744d9a443ea649e168157883c9ca98674098f13246ff58a0c23ec344df67fa5c25efb6191f4bc39cdc9bc2e2644d377f94307b1a68e9792f4b6ce4d52f15f1f4dea713125ac9599ac2daeab)
(br 118
(k 7 11 0x26afb9bc6d0726e26e9f2bc4dc8f61a8457a0e0f271f6838f349c9b87bd42bc7aa86521e4a18d8409fc49abca99b89ba7f3555c4c50e361574348e1e28c9b9fe26d72264a61e4d63641e4e3cccb12ba0a7e9ac6e32ff)
(br 150
(k 6 11 0x878f9359b976b2c312e4fd8e4382eaa66f1309b8fbd49b9358f89b7a93731e2627c31d3792a5c40a864ef31ea2c6260cac354850bcc20e47672d6888c3aca832b93c1c2ea462c60e1fe26d7)
(br 62
(k 7 11 0x83b0cff236639fe85c4c6b8f24bcbc20d0e35c8385ca442e528c8a4a53138a91335c798dcdc42e26838cb25c9fa0c799bc9c1626d25665a0e79d164e3ed27216d78ad3479a163ec9bc2c9ba53138a8fb153071524dc4c54bfc89c2e6612985b5c40c4cff878810815796285a0c63902a11964f9e64f5d)
(k 6 7 0x42cf5152ff10b41c9c26eab6bc5450962252465feaf348c735cf511e3cd8f2714130c6993bfe9a6d)))))
(br 87
(k 7 9 0x6f2ac349ae2530f4d8d755c4c41a5646c93cae0ec308ba572741895d052987b2c4cc96cad062ac8308720cbac3488a2c54419372d18e398ab8dac6fd4fbec4549bc9d064555612b619bcda20c5195d41a043c6566f3e9272b29f0ba40a450f35dfb0b)
(br 88
(k 7 11 0x12ef31e6659560f396a5d3713063cfc8b46d2d9588325de6c311b49d1a19679db44189b32e1f5d3e8899968343dfaff09b0fecb93a1e13efb43c3f9161368148d2ef396bd46188db0cfe12779cb52ed7)
(k 7 12 0x24de6ff11b1308344d337a826e66ed06799a1e8da34fd7faac6586d1372d798f535c0ab1320f1b6ba3546c11076b89f236d724e11a93a8c46a5cc79689bcb463a3636f35387db1c8b46c3783ed8f3f22c4dc6cea29cba9108d45a7e2b288cdc1762688b1e5a0c74dca7769bc53a3636f35483aa5c4f92d4892d4dd3f41b1c7ec2c8d85391e91998c741bfc1fa46cfd46122fd8db5d56c3))))
(br 70
(br 88
(br 132
(k 6 10 0x11e11739cdd06a32464dd3539aac39a4648c9ea6f1d12f2b61bfc31d06fb0ff619564dd1b51b5c39a4626f4d29e39cf4399372d4088b256c75b89ba931d29e39cf5fef3)
(br 122
(k 6 10 0x33a0e79a8c619f679a5c1ccab859e63ccab7fa2c20c4199e164d89196ea326de62a2a365c9c4d8735599642cf332d170f08b619ae7d84b8a326ccb938e68148c4589b22e7e9592b63adde72d)
(k 7 11 0x1463cd371330c43c93bce7a24ecb236f3b6bfc46d863f9132272724683c6d46d71e66185baa49592d79a8e261fc8b1e665aa5fe1079389bd1d238da8dae7d2364d95665831e5a35e37499189b32c549364587351c2c4b546399964589fa8c9722e522266b4ac8b63bcd6e2ac9993361927658a0ccd56670976193625ca955cfc99a2c6595339a52a4c6dff1d)))
(br 96
(br 81
(k 7 9 0x13309199c4c4de6b09041cd53e95c9c919294356f1d11b8e8918991b4cd2761c1c49e0e2969b98e5f89895a6f2726f0912b93a7e63c4d0624f2912d93c6d36f3091a4f2925645cdde621b3f0e640d2e26474a5c1e36d7)
(k 6 9 0x3eccb093ca50d10f49dfef310f63c4d36b724626d6e1cc39906fb848918989ba7e831358b8cf0b6190f1358986795a1e2bb2948ccc9fa1244e1e11ec3077acabb1399941257598dc75feab))
(br 84
(k 7 11 0x10b14ef30a3146b7858b7799971d1466595686854d23489e6a32ad8f1303b94e8b14ec779889c3d1d0899ad8e4750f46d7e91558474e71b1170f65bfc28c8bac8919db0725c83a2cfa5653e42d073fc42cff5f8ef3744ca7489274b422e5a5d2db3518eed11ba0a32ff7991b24e6393731e3622d1b0f19fa366f85d64519168d92d46e0f23055cccce29e7e4cd1632ca714ec72568994e65d05498dbfe3ac3)
(k 7 13 0x1223c4ceff08db5d1612da5bcc4890b1b07899dfeab6390720e911daf335d46c31866b87f09199a36123337fa1e46dae8b1226ba8cc243c3fd8628daf1b428cb1aea393afc4d95632c65bccfe44c24f2b418d6f363842455cfd276bc4c418f148c2c96a121af379f9e224f2b0d71363bcd46b7))))
(br 66
(br 88
(k 6 8 0x13343d431e7270de7f8879ff431fe79997279e9f43fea25461632cbb19618d766793a1f0d1064b89f3ee1208391aed86106cb2364baedfefd)
(br 84
(k 6 9 0x176f31670b1593a9e69b13706f76c6d0d5d98f1308d91b44ddb411ed76ff0ff9f9598d817636bf4f86f5d8bb4aca0c6c63bec22e565dbfc1be4e494a78dbcddac3)
(k 7 10 0x43cc328e167dafc27d0b4093d22cc72e893c2e1ab321a3a92721a6bc2cbabb0bb30e66176d730e3632c20d864faee4e21e8dacc35e36bb3f88d93e50d02bb21ebf4dbb43d5277693d1750d1fe2ee4e61848aecfe14536ed508cb11b7691b61876bcd967121a0e687a36f376a6d4ec1)))
(br 118
(br 62
(k 7 11 0x9f32c7d996bf19679adc318f68da4630c8db5c4fc9e0e136c37d865c9de64a43a9fc299469b28a96a5286ade262dc7b2561372b8d89b99dd45ba3648ccb93d15febb1f63ce4e0bf99a46bb282f37f8bb0df2b08b25e56ff23663bec38bcd860ea3d89b21cdebb25679b0e26a9)
(k 7 11 0x48aac122b726e1e16655c4cf3048b5d671b49cfe30d2e2668dbfcaca8ac3123a2b5c496a2a289aa333728a9ac4ee20d78dc96b29109b9989b27d4193bd576a109b7982ad22b30ab48aee264cc4dd4c3ecf344d0e24cbe4dd05fe1126712f3f46c41d165524ab8925aca4586a9))
(k 7 12 0x85afc27e4e85841cf34993f2708b298fe6bc2e6e1fc7f849b1e0f271ae9bc2d0624e931ec7589aec2bca3858a324ec725de63cd0b12d839af371fe3fe4685a0ca0a8a96c4d76b707f4190b459130fe338f63fcc75ba0d763ec93a168148d3e3fc799ff2726632e1e8b1067d8ff6588389abc51c65a27273fca647aed3616e99c1c20d095bbcd0b20e4754d5761616e8379c9d46b1))))))
(br 99
(br 125
(br 92
(br 126
(k 5 7 0x10626d7654d2320d3e8112a2344deb2954fb04a7a0eb1)
(k 7 11 0x2025d26c618eaa920207529d3d62d396a5412f2b41d864b5331632b16307699f44a9594b4954d84fd866f0f6619f47554bb40a13aa6c4ce227b5484e62e6f0f6227393a963470a9a2c45a69d20e115999338da6eda18679a521870726e731b27e26e1248cf3182c3a7c56be29e8acac8aa372916b9589ba3cb453e2e89ce5a634c4fb0c830a9284ce22d22799066513996bd44a8811c49176a6e6a8d))
(br 80
(br 70
(k 7 10 0x18d2322a7a93948d197fbcc7a9091e689c547ace55e830835792b2a454bfd22ab1074193348c8344d569b11b23735213234f8478ceacc550946e5625a5d3fc54cd5e644cff1fe7d1529aa37593d672c3)
(k 7 12 0x1134d9338c9f40ceb320c9f2e94f466265345d9532d7f9191624fcb5ea46446cba12b41cde3b835d3d0e5d96aa586950c31867d8c93608796b0d52d51aa3cd6225c2ae262adff398c875355361e7133fd529d))
(br 84
(k 7 10 0x53a749512a1029da08479f49d588d325a916a8a723d1a2044b4fd274a6750919693ad54dc4c2bc3bccd562ac875d91b538452667b0759693ad54dbfc3e8d54889f428612c491469660713abb436b553634c2e87d58a233f11a4444fcde9176c6cfd17658a020aa7b20e5d48cb52ac3)
(br 88
(k 7 12 0x1ea9d03fd16711ecfd226d33e8f5428af1ea91246465fef346a9c11941a762627441a361223495a67194d5ea8f0ea79896b4d223cc9a891969948da6a5ada620dfa771223e847a447d9fa2f198989d1f43ea34b691b2d7f91922e898f346cb5ea95)
(k 7 9 0x40bd44cd398ca447a939489fa9510a9c9aa9b0fd559a6244711fa814189108340ce536af0f326ca9a46268483dbb4699744e632817aacc20d3a20d1a20d1313e20d0220c41d651a95578d30d37a8ab899fe4da74619a626cd340a554ec1)))))
(br 121
(br 149
(br 92
(k 7 12 0x12a76883095419ed3a3b4e3271398d94f8a8ff8e884a4cc329e8b27c41abe6a0f68f1424f9ac4e86f57a0e4e8d07b2be9a1ec6b30d1a2227b0deb34e84fd2e7704e9ee4e8f2cddaa909322d3a0d7093b457a0c579da8b46adc0b18ad352a186a9106af4685f0b141abc47d3c41c9d3ad3)
(br 89
(k 5 8 0x95109939225783acd586a11095b850871579bd0993a7412a6f57837a5586a9)
(k 7 12 0x2320fa819396eb10faa91861f425b273ea0cd322c88b0d6244c23cf651a444b4d34bb0d520dec322c3bb4c96927a6893ac5ea4953a8357a5449d6228d6e234a911ab74891949ca911a51896a12f541adcfa2341fe9a9dd1a8b05d4a93a6a9133d51d2330946a0d5e0aa954653509525ceea90832e835a8c8b20dfe20ca0c24f59aa3586a1)))
(br 89
(k 6 10 0x2a476a1447422cbaaf3d4c35088e9bcaf30d52d512f6193f2be4e3d493a36c33686187f58c9c5786f61aa65a2e4f576a5444eba46e325b91b236b9548f52e4539ec8494e37c6e4e9d)
(br 83
(k 7 11 0x1a72f44d0f26e5c9867f860a6b4f15d48c1e4e1532d152d525a8d899131832743deb4b25e3d64e2e42bd1aa90811c6ba9d8390923292ccc54c3eb67b0a5b4e5e9188e9fe8d1ea23572d3838a7a366e8b06f34e9e8994f4dc2547da7a841c69ed329e8994f44cc39ba369211aff44c2357261cde6b1b)
(br 131
(k 6 9 0x2c489aa41f4c3548a93d846ac4af45976950833e85496e7d3587d5d899bfcf52bd1622cbb61a843e82764e83769330fa1bd3a20ddb273d8a95d91511a4eadc4eb4d16b9)
(k 7 11 0x1091862c4a12a57727149589355c8b954c6c2127aa856e424c349d6249d728307d588419f423506c350861a35724bd0f16e54cfc5ca4a146b12a4b93e8b112a3fd3546a8d874b3588e91aa924e4d51a54a32a3054a34a31529aa1d424a91ec38d892aa4b916254a541dd193e98624e5756e7d7aa857713)))))
(br 131
(br 105
(br 92
(k 7 9 0x11b22d4e5490d20493102fd4da144ac95a455e1ec7723d5243c8b5388b0ea4887717e46c34da3423d2658849cad5e2566f59880922c34d88d2cc4ad4f37ac5169513907baec9d2223649e566f29c8b6092b888b320c8890d5b9eca794f42a2d629d)
(k 7 10 0x91a6c40a9c0fa91214b5a468d53ac41ad22478911d5362451d43c8f46aa41f4915b95208340abc9159849d231b22d4e204a91668b0a9c3d02a74da745387d1bc37a9d222ccb1162a71627d1029b899332034b21e8088bcb5231b05db59272b5783da4495a04c17a8505393aa8c1760217522a908b91ac58695))
(br 97
(br 70
(k 7 10 0x162831068b26c9c9371311d589395c878a72b930537231421e26096254cb515af857a0c6f0b1969827504acb4c135a864f2b14e4d93d525378a94111f379389515b8e895aca84b1095436beb99c895091a8a9c4749f2da85531b)
(k 7 9 0x20d36851fa126854dae43f50ab111915e1beba2368586c9daaa11221d444ceaa1142916a9512566712227d431b42aa423a6e26cbb918932566b177191460babb49aa5423b41c4a98dce48dc0415f39388ed4b4af54cacde285191729b3f50695))
(br 93
(k 6 9 0x5ba4ea149cac1d4812dd4223aaea8527130fd5c9428b09b5c95249c2c49393bd54333020d2a9b2a572ed)
(k 7 11 0x76c9c9b11a2352a29d623f552ff0a7468a74e88d508811bc8d4aabc2c45ba84fa15d93a84a74e8549d4694a841a849c93922f2da59aca9c6c49a472b46820d828d10250841d749d5b9527d10646a9d37130ed22d723b536142a70794292a4753a6f26e2613a35542af03aa84b14e90f4052a76ae48b9da918d80deb94eadc5c89d2555f273b656b3))))
(br 127
(br 137
(br 77
(k 6 9 0x254559828d04ce72b72ed4228d527d10f4088da755646ca346a9c99875298549d48d5185c9434b12b4e51da5a3446aae36c3)
(k 7 11 0x236b12a412b359d48d54a8c41952bb11a7e8fd4e8912bc5f0c38d9dd52ab1ea9592b54a66464468faa98d896a5458a329d0918ba35561f5335d91925a8daa41dd562a65a0f55599c35a8e72156778da3586a111a549fa3f576b90951fa8523636272f52331b5187ea549d0ce8da3556a7))
(br 149
(k 7 11 0x12e55a54a5a4ec312a2c44b53f3da36a9152b90a62acce234a98da8586772325b8b90a393a325ba85764b4b923246a8586831825484ec2454982ed558999d4b9254d50ea54bb576234ab11aa112a3b4ea0be609eca5c6d1ab91762ae360e2759faa5869b)
(k 7 10 0x1492e63a80c8c5c9561daab54c6c1371da783491a9b1fa33aae462751914248a32c323a2a7199ca034f8da9c11a8326e3a2845ca6d7626c8084b6928d2163aab12a35536bb918539366193555a45012ee371f)))
(k 7 10 0x39c2527081298305271d8da6c4dbd4275ea4750913ab912a4e9da9b3d6b6b30a68d9ea4a88b5c87b46d371f0a94da1215e5996f41305ea22c4692aaf24c4a93a46a6d732b13a598b3058ccd4137aad2a09cd1cef1b1eaab5389d2341d469b584e8fb39a392c9791b2309db291a29c7d9784eaac549836ba0a053713)))))
(br 134
(br 117
(br 78
(br 88
(k 7 9 0x479372b27c51a46d726e24e9b24e83a3a3a23c9b2dc4b8974d96e6f95ccc4396e4752b7f92b878b72ca1f56ebf1338ea1ecb12e839ba2c534a8c4ca8cdd064645bc749f4785ca3a8d24e836584f64e812ddaf17)
(br 96
(k 6 9 0x1234b44ddaf1b25b1721616e8b8eccc9587722c9291d4594f3f43e52850cb35c8f27c838b8de1ae41a0469a7d4f27)
(br 91
(k 6 7 0x43cd70379d552a10f71117e48e1e48dae22f2724648eb33f08b65cce3af105924e9b958f50f67d11a44cf6a78792724693bc5ae81)
(k 7 10 0x9b3c4a90a93d8834684daa4ea1a73f247434f43794f26ceb4912748c6953a2f59788419ec3b94749d367528693a7e22b912b349274f86f11d27d528b10b459254cc53549d46990f458d34f9a5e22ac4cd1693a34928ab999d5421962166e8b4cc4d89f93a172511b49d3e49cd387a9d02bf))))
(br 74
(br 88
(k 7 11 0x11724e32e2e832ec11b13559a63ad3c6509722cd3349351fc8d34d7223493a0cd33e869c5d2725d872b1769588b9fe8314ed39c88b1066d3489ba0cbb0c34192f2ba2c6435cde6991625c4592e7524e4ba0c4192ebb9990f35d4e9b14e9992d8b92735d2b379170bb1fc89a8697a8c9e8e4dcd744d2725a35ea3179a84fe6a8510a3398245d14b0cb646f5)
(br 92
(k 7 12 0x57c4c1831751e261e28d2a59642dae4d4516030b202a99b9011423aa0313216d7a79dc6189f25c4fcd4c627cc33f89f25c378c1404f19aabd1a3c5a611a61c04acbc51154cac21693ce5426088b45de2f50793a8c23046f51c6987f304df2725e4a305169b)
(k 7 9 0x4ad192a488891a4e8da9e0225c95a4f012464b95e9f15e8350b0c49d0b4ad422ac42d0aa19981de6e23e4ea161aec6190f5393330d762bc379a6a714e81a2830d0635d2b37abc35cde69a9c45d5e53a05eac1)))
(br 106
(br 88
(k 6 8 0x9f12e2ed3626c42a3d533310627d9625c9f2a51f1726e2147d4ad1e1f46d4d841cdc54c5d968b13e5751613e41c6441a6cda4f4a911d9eb4d0aa7)
(k 7 11 0x2ecdecb26c2ac444ce9224e3d5a6a724e9b9c89f29c49d2e49d3e7d0719e8eaa92149990a9b88ae4465025493e29d255244fca44b9524595645cff3923699842d0c9b42e7293dc5724e41fe72751dc328aa27e6f154eaa95b88325c8da143393745d068b2468ba4e9f0ea1d4854faa586a1))
(br 70
(br 84
(k 6 8 0x11922e61ce461a329ca7c6193f5102cce4fab110f5391b49c9ec3d9623cb9186cb95bc48991e32cbf4584d4b6d328c8e94d4e46c49c9d8701)
(br 92
(k 7 11 0x958679cccc1564b94e731709b5786743d2e46d1345c46e6f012ea94a7b0f35d0aa70a745e7214342a9e1e0ce4a506855082acaf8b987396088314eaf808aca6b1b1861e54f231872b0d32de724dd2b35e6b17789dc8b94e25cc161a7c25cf12165627e87bc441a868591a3627e8dbc66a4fd0f9490125cf1968bf29cd70a7419aeaf1a653d2b9a8d785c5e728b)
(k 7 10 0x4cd0a51899a149f45afc14e671568327d0a2ad16c307fb0d064fabc9f95e9688335ca33e85b9ff3921ef51294e5ff1d45ac422c35d36af1063b916ab11661a7cd2117330d732c8f9cc5c4e52765b0e3ac1)))
(k 7 11 0x53afc5792eb72264faec4d9460cf234f878c8cb745ac44593643d4e45c9b29c91a2e8b7890b252bb21693a4610b33ca666bf1454e5170835864694cfe16c35084199634d3553c8c27d4f2713e509560de698d34fc9d4f396089ac5ca714e4d62e9f06345e6a13f8eafc9ba2e8385a2d6285)))))
(br 133
(br 153
(br 93
(k 6 10 0xa88fa544eaa116641d163eac41d44d9b45ca147d58b540f6b93d4c326a755098230d27256b924ef51372e2aac1e8b2358893a8ab9089ac49b4192e509f50295)
(br 142
(k 5 9 0x119059916b926d3a2bd42608751522a51a1dcb34e97d62b7)
(br 149
(k 7 10 0x2a461a2c619455ca5c89859a84b1272c17a88b16275a29bc4d8832747d0833ed155e2ccaea52b1272c17a81dd2a2a51ed322c41a5d72810c17a96908bb89828d12e117695362e955ccd44d87d5155e25c8b12e45a343aa7572b7)
(k 6 10 0x1131299ba0ef506f4e8674ac9c4d8cb2cc93a0e83578971d572284c17a8c145c5fa6f270a15f8a1598c344d6222d7275b592708b3aae460bd66a166274ee4d8773ec4c4587722d1a34c8b4eae56f39))))
(br 147
(br 97
(k 6 9 0xa12e4359015f9512bd96a91420eb3954552d50a7ae545809452e58220e9f20c3aa8c418ea972ed4208f379f56295)
(k 7 11 0x254589cc57c4c23d522bd2a2fd3ed32029592a5493ea315254562102a30fe57acd420b13e973395442ccd326e022bd43594a82ceb33710210a4dd64a628c9b162b337ce53b2527e2dc6990613a4a9bd6665abc106d3958b3a7ae40de9d59b5e7232c9535c2a28528566f50379069559820e569569ae66b17))
(br 141
(k 7 10 0x13958859d644dc8d1692a2f1d09d8b878d6422e463c6b29f26e92a8b010e61746f59859c5d0769ce69eb91362c5562e5162c4bb11758aac22ea7ac4deb34a8559cc1bd022a3370811c4df398b93792acd3ad70a921419d0b3950883a7d3926a45c5fcdd079cd64143599bc7458b5d1a34c6f45c27d01a7ab337050d66730706f58b5d2ac3)
(k 7 13 0x57895a549c9dd72d30bb2e5ea8e8b115e95a28f511a4e96f1d256202b99195948cb78ed3e7e8b0a79673f00695fa2cb34e92b4f9cb4d727ac5c9f8fa08342cfd622ec418419628b42cfd42172d324623e3a1735995cfd1ac3))))
(br 127
(br 153
(br 93
(k 6 7 0x26a21536b908b1167d4dac44d89b45a8450845aa28f2b69b6aaa4284609075098e4e2232b41d5221c970b141c1d3695)
(k 7 11 0x831825496f2b0952352e28caf12a4ea5d6243c97608af1cc975ba6c54885608955c8b910ac13485ba74a98e822d722a55ea103bae48f2fccec14689d2869526c87a529caa28d136a958aac26d425789b15f2b4a8a10953b91e285067110720c55907395090760833a0cbf41d628d1624e60e9b4582ad1333a84b1162256232b47552c3))
(br 135
(k 6 10 0xc1a8a8654a351d286b111a5b929768589832d4a41834794bb53713049d424d953231532b76aec4b51da189308b2a67b2308d2555e2a517438b9294dc2d9172317e2355e398a945d0d4ecb)
(k 7 11 0x4ba346bac42dc952a5464ad5f1309b8f54dd2e54cac23562d79fb0c44d2b57b2c4a8a927e91a569561aec2a6a130656404bb17e3b54508dc0d35432b1762ec751464dc9715e2aa0d76a195a558630caf4dc54946bf0af768b130d2a83186202a9255175189b5dc8c418bf518c1768a32bc3395ea961cad9727)))
(br 131
(br 97
(k 7 11 0x2a44dd524b646bb04aaec5c962515524acae5ad30bb4a89527c51a6cbb918a915e69a54519a6751da4a9762555ea195c9c2c51622c9b3b67217eb92a457c9c5c96254b4e562c4a91622c5a69524e7a89b76a85773315210a9f018c7742d666ebb508475595495942a85aa284af1424e5726ba2c2bd422e5829f0ad9db59508accade258aa51a11ac11ae35cdeb11235da852b1b)
(br 105
(k 7 9 0x2543061ea7029e469b58c744689b20ca74e887c6c58cacbb4aabc43d024e52b78845a749513999a9d82f511b9c92d12a4dcad4f45a2e4e4609630f5394543c4693623d294989d5bce4445aa3c4b14aaee66b9)
(k 7 11 0x6086f58c74af162d7087ccd363d44d9af0f17254abd279586a8f121e8e9bd3a254d53b542af127379624e442d64ed50837a55e2b90e24586f4a9dad78dacc4d9525b81427d4ac9c28aa6a564eb909b58bd6663040f29f939521d536b91ea4bc10b378da469f93a85dabb)))
(br 135
(k 7 12 0x2c52b2b17e24e56b9093a1858972812ce662e4c12c44289560d4c9f538c176a6c9189d11aa75b8b926d831d0b34e8af17677176874a87b16b40a4a87272204b3a1c9c60bb5361567722458a6d4f13053accb7409722bea9aa285274ab3b44a889ce50aa760bd44682359649a549b09b4aa9d821135baac4097229d823c489a056ecb1274092b27a9fc8de2b34e91b44c32e4e2ad1a29d37230b34eadd62d7)
(k 6 8 0x589fcb72749fa344e855a566a30d1b1b1725888b94e61b0425e56b14a8812c42dd0258b2c58acd3b27))))))
(br 139
(br 74
(br 97
(br 126
(k 6 8 0x2e64620d4a23283a0dfeb111b1f683ae5829f24a9a88f3b91b1a657995f6195197f8a32bd1b34e0e9129641956d7)
(br 150
(k 6 11 0x9abeceb34c758889633515ea934df683a444ddd613547d3df60af28ea34b49cd38991b34e0f390588b93a8b148bfc12e8f58bae6a3fe4e44da72b08b28d1a3fa4ed7)
(br 70
(k 7 11 0x236095a3e172746d4a49dff41039a0c39ae4ff938ff99a373513541d722e537ac883ae475cdd4a28501305fe4d4479565cd641656260a948088335d6260bfebb3908db5d16578419aeb948c2bc8b419aea5589390b9a6d658241e0315)
(k 7 12 0x8b2bc3f88aa9516142ff57a0c4cceb45831a0d5eab2164ae662bdd62570b8aa5c41d72d326a4de1615e45952ff1ab0b998d5256ff938a115e9721626ea59aa0dd669933182eb07f2849752a3c5787f49d4a54bfcd5a69b446d274553e6b895ccc95c9c294b12bd062952e355a73908b25d72479a715a68d507fac5163555e830a927cba3494a9714a7920e6ab4eba7d))))
(br 92
(br 105
(k 7 11 0x15f131254b62665080abe26202af7d83aac4f1245674f1fa42caf2ae26770939c9391f45d27224cfa495352ed8cb3276ba2bc42d07271624995e24d06eba69270b14b8f12c55eeb44e5b2b0a53f6728082f8a641ce496cad5e5042c4817ece41d50222d1358cb56707)
(br 117
(k 6 8 0x43c91227394ac35e4a4cc96a4c4ea0e564e52d89c9c2c2635884b9572f07f41a7cba58495883b0ac49bb041e65620e6ef146cd46ba270b)
(k 7 13 0xf6a909699d164b8af8992b8da3489bf422d1a7eb5c46e4e7e93503f9ecdf279591b2a48dbf60eb3236458879439c9fa93a96835790f49c49e26af6bb2c29e8b3d67e23446aa55e0a9a7abc8a88d9c96d54c1e362924e55f4f273077ebec15ecba0a2a0cb879af414d51a3d53316727041cad075794f2ace4378af5888b2bec25658315a6893c942e850accdf394e9494946bcd413a9722ca683ce5fb0b)))
(br 96
(k 7 11 0x196a314eeb35c4090b3acfb0a6cb46abc28dae758cb3eceb196ff1aefd579542bc39a9dd629da623cd725b0720e8151a441d665abc579b69a24f411d7254e8eb1d67f19675c9e5af52164dd0b759a619651c2cd31354650b9bbac65bfe9a12b35d39a9c2cff0d775cdc659ae119419af37758eb32dff4d468d31376bb2cfb1a641a1e6bc2dfaa5)
(br 88
(br 117
(k 6 10 0xd79adb44ae928c8834ac24502529ff199c841cdc9b9b4338f6913d66b5d1ea10669ce63227441abcd395d34488a649e5651ca8ac25456178cd435d2b78907277a9134ada72d)
(k 7 10 0x3d48b0f53fd06af0915793343dea2747a89154cb491a268cbf5fe42c4ec6c85abdaeab14a898789fc87a4e9d7a89d25685c3c4ec6daeb31fe35e3649d0f2862764e8db5ce621eff458ab1eb0f27c7f896a34637aa0c8da261bc7aa34e641b5d5ecb14e244a5958af2ac0fb5d9c89196b5626d3))
(k 7 10 0x1568114aa11572b0817a9277f88d75a0c8586375a7c272a0bfe870f13949d0215641a053a22c57527319472b50b5c0ba4e9029120295a961649ca30a74eb4c939a6a510220c914e9aaaf899331414ec9c4ec3c87a4e46487c2d274ea4493a842953585bc5ea116ab083a05fb1b3c442e2a938ed8d92d78a8446cf1a188da45fa1ea41942cb0df2b9390f2b31b0df2785a75aeb3)))))
(br 84
(br 117
(br 101
(k 6 9 0x11e6d2051104f9f51eb10da15ea12c63ad514258a6e43d2b25733475164753d8d89f57a344956e4b82ca5e564f8a12c63a48e1e9d)
(k 7 11 0x4f9aafb13a475ab130d34f54d4689eb4d3a22c9d5288d2762626a9cd3d2b7dae4959224f89d2669589fb56271d12b44daa915b84693b2b5ca3c26e8d8e88d96e475133753c8ec4c4091e5c86197448a35aa34c733ec534ecf6e227d0f1869ec76b61aa9f1aa4ec7632a7))
(br 127
(k 7 10 0x2965f29c2452b8991953ac446afc4788f48d135c93343cb113a404b946c6d7eab08b5c95e2fc5caac96a4e36fb0858e85195e44cceab4685591a7f0ab3ba0e8b12b3ba5d722328d5388b08b99a4e8da357ec311d468fa1d5fa578a32be4e17f4353c33a033d15e295463d08d475261cd1e45d6c4e895a03492bd1a4ac9cd0d3d8eaae362bc732ac4f5172317252a4e1ecb)
(br 137
(k 6 11 0x4ac234a5a0ab31d1254ec9c2c54a3e97223cab274af2c63a2cd22fd1334b5461bd4b57c1c968b930e7e2450157bec4e9aa4b572d3)
(br 97
(k 6 13 0xaca449f5fc6cab20ef10912e66a91865065994c2509231b0fb50996ab14242d0748ae42e60e53bc6b28d3547889122d5646c972ac40636fb658f1404fb11669c1d72a5)
(k 7 12 0x5f8369a64895f255989729eaf65c2c29452ace36354af2fc52acda608d519a6bf2ccb716616e8d65abc5590134cab2923c6b217e8265598af40447ac596a585c74476362b25b94b1d11e4e880a355ecb1fa116852963a1bca14eace1624c14d1659cfcb694996c6c17c8094d1aaf7d92b11b83a7e52c749384f672b8a4446bc4a6c06d62ccfb9f8f152d3da6b9)))))
(br 89
(br 78
(br 107
(k 7 12 0x4ac8c8b79683da44817e9e21ed434655f4b057d2cf655cfc2c63a50e462de570f1da3794a2c48e9c686055cf4e6813c5fb1b07b958831cd960de7b32d2f06f20eba96ac54189c9c0fe20516851023c9ce1e4dc5249b3930a5fc963624b392ba44c8340d064f0b)
(k 7 13 0x1ea3f6264ad5f4b296959eb331fa8ec6c7aa324e5137ebec8d8b706f45ae4589e2a58e88ea16124fc8eccc2fc3dea2669ca8e26475394cc1be3b1b24a849eb0f39878a9441a048e8819c8f1959bd5f0b12d3a8751ed2211b3993db8a442e4735b91b42d4ab13c63a10b33122474e72d03d9bca558853a9502495233989b4c44c2e4529235d9c8cb2e6832b14f9c881a0c961727))
(br 82
(br 105
(k 5 10 0x49c0be9f29d0a4488ed252520ea748c6c44d020b31d48aaca7a3a2c5fab923af1)
(k 7 10 0x12719622d2795c3c2c6a23c5fb1b0a322c78abe964755113e6ba3afd8dc1c8da3246c4093948abdfafb0fe579153c5162bc8b1cc99a4e8f116f115e459331af0f9b91e78d74da4fcaf24a41c9d0f11b3f95e43c42c6d16d77e88b0ca2c491479562bc9ba2de35d15e2868b878b92ae7e214918dd2422cca14232a2c918d91e2367f789b63b0b))
(k 7 10 0x13555a445c8a31fdaea115678a3a4f42ae4644d0940a4491b0dfa2acf110f26b1b6bbb54247424485c3c4990b45b5d020d39ca053558bf572850519d4857a893a3c9f5c8850853f90b45ae4c32bd42d5)))
(br 64
(br 92
(br 105
(k 6 9 0xab12287a9c3e88b5390b4bb54418ab106a7298fb42d7e2bca78389ca4f0117f0f20ef213941abcab95a34539061164bcae16a5)
(br 117
(k 6 8 0x13e5384d12e5d5ba16d51169396ea50972bd6e2bc97859f423d2e5393e1ae9326b13578910cb9acae662449aabc95a2d068d)
(k 7 12 0x3e9da25b2320d1b3f3f5163b44fa34fd11a7ea4e361263d5068d57bec4f848a1e42daefd4286ba7297bf46bc2d4a1fe0c68b6bc6c6ba1691a570f07dcfd168322625c9ca2dff332267d8fb44d0644c31cadaeaf46aac46d3323c46a4d0a21eab11a9339852bfcd74581cc83938fd99c2d2e354898c649d061dcf539a355ecb)))
(br 88
(br 107
(k 7 11 0x8d95e8d2369d2362761e2de8d0e641a755ecb0fa1968da84b74688da4ea124e834ea8c214af28c9ea0d4a16ea33e87d26e4dd194aebb410a3538f541cd4519274d5ea48d538c8a395d343695e41cf51a1f4a120d3aeb)
(br 101
(k 6 8 0x1cc87bd51313e4188351c9c1f672879273d50620d3eaf236938af46c51c9e5650d27106af14a3ea8e722ba7e8af22e7b4387bfc13e6d2763213a839396e19d0f0fa7aa0d1aeb)
(k 7 11 0x1071424b60f1310620d5e123093d47e87d9cc4d1f0b11a4ea26275ea10f53bf44ad0f7a9228d11b5fa75feab1ea0e71b7f87aa0d5efb1068491353b4c13b2746506083354859e934959068d0f120d467d4785b9a6a51a6356326d1398c9a67d0af246327aa354eeb)))
(br 96
(k 7 11 0x2ac9f0d3769431d72734d4e851133ac7f9d648ccc75a0d5627c9113775a0c838eb41b5d4628c75a0c50539348d727eb2cb57a34519063fcf50e241a8d9642485bd451996ff35d7e21eff35c8ca4eeb24e75b4d4e9d09f7593325caf27c87a1243dae235d625c9f3b64e83659331d6832ac4b916cb08d8c8f5939131aecb7ea16a34786ba1ecb2325bbac50489ce53d4eb4d4ea5)
(br 95
(k 5 7 0x22ca310b87bd442d1651b5c28e1210651c2dea236ab3ec8788393b2dfe46c41c2dae9d)
(k 7 11 0xfad52349ca4e3185b20d0f35c9f7e93328699c3c51ce420dff27468fd1ae8d2029c9ae7d85a9428ced9c8971ce1e4f85591a736b86b9f4ed41a744b8758556ba8c3ad4641abd1a32ceb6a8eb1a643dd6a70fa578e60e70f7f84bcad0f75b2c2ae2643c39c9d96232939ccf1758759967385b5d3a1d669aac35c69a9dd61164bc8d9644cd31ae8994eeb55a34478836b837abc99a269765c2d4ab7)))))
(br 79
(br 92
(k 6 11 0x1fac332c46a362949f87320c9357a368d9a89ca929ad3dfafb13a30e6a22c65a5c32d2e45d2422d1b3552c2c20e7a30c25d3a9320e5648c4ea0dea8587a8cb35e7a3c48395a366aeb)
(br 88
(k 6 8 0x2744e9c453b4c84bf48492b4653d75909196eb4ec44859f61428f29c47a0dd611b31a14938d73ac3ec9d3a83659a6a5)
(br 96
(k 7 11 0xf510f559093d5da85032e7a6d8d9564990976a6a8d1a693a121f73f43d277a891925175a6a7759ae9d065a8693a169aa844ddfa69a9e360da3acd72ca0c49ceb69a9d3a08d6188351c2cfb10646bad1ea5)
(k 6 11 0x8d0f535d16bf1d66a855bac8b15f590f157cd49346b0c444e234d2742485bd4d75fa7450912404a14693a0fd42c8d658d353836a35431b0eb508a128d1a8f1065389ba3e1611a7ec6e0e6bbc586a5))))
(br 82
(br 154
(k 6 10 0xfb1f68f0ff659f73908f2e5d60c6c37f90b1fe3fcf1a6b0cba30c61a3c589fecb368c30eb3ecce41ae45c9fecb46cac859ff0108d8d92f18278a35d685846c6d86d7)
(br 54
(k 6 8 0x69a9c34d4eb114e69adc50dfe46e0e3c51b85850c6dae1421cd394195b4bc2d1ec3272404c1186b12367fa851a3044e5feb17e96ecb)
(br 44
(k 7 9 0x25c80c2cfd0fd7fb2c23636d713a13a8f858cb21665b5dfa275a6c112e7e84ea5e161a6eb538fd23596b11a6858ab25c659cdd6b71623ad6e30c61ac5fa5044e8fa46ce458d26163eca088d9cc1c9ca92a0c2c75a75a6b9)
(k 7 13 0x4cdd6b71967dbf478875ce4a093778c751e30daf0b05b9f49d418eb43d4ed31fa0f12e996d7244139979ae7d11d35c725d1ae8d85a8586404f12456e22a4693985a846196e1aec37e9a64ad3985bc5722865b851859a67d2356349))))
(br 78
(k 7 12 0x16228d7e5bc2c53b4d090b126687afcb785bd43f5f68592b41c1d4379667278d3da6b9048d257e10a9c9625053d1fb498dafca188d91a9d560b1a494e5cc6df6163391fa4751b1b246284b1306870f65bfc5390a20c85a3ccb58825e56d35c87892e8f23a78a9c1652ecb5bbaca18286f13a91abf51846b04b765a162ddd6d7)
(br 88
(k 7 11 0xb725aff3c485a6a30c48d5661996ff7ea149690a48c699d6b723a2debaff3e8759a6a736b547a9d618669ae5090cb95bd46594eeb9a9093d45cb0c4d572538b965bae461d6f10a775ae56e25b2b1cc9593d5261f2317e2ad4e1fc5953da1aad73390fd8e87d2e67287b2dfe8d)
(br 80
(k 7 12 0x7f9f442d7e5588335d865d15e5c8857f8cb6bbb43fd7e42d72216b91755661b544191b6b8d72bc518fb41cd78d9fe55a45821566a9fe91236d75f9233ec6bb2d0b1961ff397d94f859af355c89320f23143559436b8daff2023c69e9c878cad014e5fe46d3f6bcd5868d)
(k 7 12 0x244850d75f906579568d0fd42869a9cfa20cd709ab5dd60be38ce5f6910914067a244719ca821064adaef11fe5ba46921ff012443fe566bbc4b2256f10672dd065c57e911ff011861952238b5e6aab1437f901919f64d5d653ceb69a9d1ab9))))))))))
(br 89
(br 78
(br 159
(br 125
(k 6 8 0x27254c4c0b347899fc2161229dea8b096a4440bd4ee53b4c29c29cf7094b69610252c4cf59c952af)
(br 133
(k 6 10 0x26e5bc742be6e0898e8a989a94b95b85ccac57cdc33c4e4f4115d9b88ecad727a878add360f152cdc5bbd4508deb9a7a2c4584750b4f147132be6e1232b23b4b5b91315f3720c2bc7f9bc764f09)
(k 7 11 0x7b0f7190969183dc9d021ecab5bc241fc969ee964950aed0913d5135b94e5042de122dc7b7693c09eb795d74a0869204b1929db39256424ed8da468512392bc5af0f2263b48ba18898f1929dd3622692a9487916b91254acdeaf548294ed8d8ed91a867f05b92a469b6b837a2d6e26cb9081a7abc2bcb644459d5e5c914df2512d8987f9b87b2567f205421b51d378d74186f0de8157c264ef3)))
(br 149
(br 147
(k 7 13 0x15e5b42c78c3c85b4c15f3985911838b10f70f2329c9e288bcc9cc2e4a07bb793744caf1727b07bb7926959c91325513071ae205ea5c88157bcc19d5f0ba09bc1bcb15062651c65cf5e62b31d1065fd061709)
(k 7 10 0x6bcb56ef311676c1c83a4a7da12af0a517284a2caf8591383ccc0f17aa3a8b3ec2c6273383b4c8c9527d8a99b8af474a08a0aa5db138384e5db196bc6c2c54169949504d3768d328276c1c929da5be82b77a82be6e5bd761215938a2ced0e21e35f92a6ca087b504b127adcaca4a0df5922eba84c2daf0f))
(br 135
(k 7 10 0x216b129c58c941366f58d046992f4cd2524ab785bd45b8ac9dc652fe6f090f67696e538afa974129c3dbb60f1312f41e2608b4246f7e86f4dd4e360fe2c56e4dc95093b6465044d8755f86f7ac949bc2616d7)
(k 7 10 0x7e95e6984f8fd48cdc84d1e36fb09cb4d6e4cc53e3a294910de329ce131b081848deaf9b81563797e8b9bc6daf0b1da8e8ed918fb42d5e48d1d6987ac8c379db13998458eab913937c4c538a52447326d171d06f45b5e3707))))
(br 82
(br 159
(br 125
(k 6 9 0x44d2523d2912b85953370d347861c54bb4d1ea2bd8684cf4898c35488da1ca769bb4478ce34d3e44e72fd)
(br 133
(k 7 10 0x1eaa7a2c1fcaf9ba4ec311e4ade29384dc833fbc5864de121a68f4a42be126191737186f1ae9b4589e22bc33d9d270f254ade82575410f19b8f15bd3c28e6eaf4583f95f3749d864dc5911e6d526131d0f18e9864e4c3898a0c750f078c769e8b4266efd)
(k 7 14 0x3fb0c97a569191b44bb45b913538852baa0a368b29c7e92f5bbb5af0f09b2dca93c63a4ad2f1e31dae927214af2ec49cda1b4a98ebc446d2f6b835c9b2dcda54bc63a8b1be4a49c22e6e479278d9b4479725bc761225e8b1533711b9b91b33c9c46c95a3aae86592bc4fed7618a150ca92dddaf3)))
(br 149
(br 118
(k 5 8 0x1ae89a12bb08b83ccc7d861aa66e227196b86f2860f1b08d8cf41898b76bc3cd3)
(k 7 13 0x2bc8b02ba855e69a6687ca434e12425f61fc9b378d745a0493889c1c85c9da68f21e43d0b459a6f11ae1be4e49d1e43c87a2c83b4de243cfb1079986baae1e8b24aaf10778b4cbb4d2361630923657b0e4e2c5411a67a9ae57a2c57b0e0e26e54c6c9b952af34df62826f1a65b9416ba2d0987cf41464595f3308f6995f278591b15e1473723cb984c9de62448dd048db0e0f1d))
(br 164
(br 135
(k 7 9 0x50c7485a86d71621eab19990b34c8e8d77ec6e826f10b9287ec6c92c2dae2c4509635d2163f637418ea2c44dfa22c282858ec6c8eaada6a713323a36cbda64bd37858196659bc2c40cbdfb090d39793eed)
(k 7 11 0x2460ff4b978c31ae619fc9b47636f326669a36117332bc7ec243f53989b4c7ec6e5e2c71b11b9eaa42ec9f8dbf66efb084a366d1aefd979091098ed2ca7ccca0a9e35dfb1b9bc2c48ced22afb5d91da587eca5232831d698859871515134e7a76c8c979fa76c4e6626c61aa4d314e2a586a0c7461a3a6b8d72469e4766e99bf63707))
(k 7 11 0x53986fd236424a7938a715e8da2e5e0fe46d5f2761bcc998f19392f4dc7a94b20c479bc23eaad311e4247929cdebb2736819613374e48d95e45b5dfb0b15e28b3346d0e34c9c8e6af5393346e8e424af1099ec6e6efb))))
(br 74
(br 118
(k 6 10 0x222619bcab083cacab5481bc832aabc7f4086723687aac7da2687a0e8348ae41fc871158dc6507489862571341c83a570f2869a89195a0f1b6b84ad0f6b90f4551b839fca95c883aed3343deaa1)
(br 126
(k 5 7 0x55a4434c37a6c9189986b120e42d077892526e83bed0241d62b9)
(k 7 11 0x6ba2caf2ec2ad86a90af85a0e878579be4e3eda6b911e6a878b4c78a846935434e4e1ab3f19cd3899aeb1ae9b44486f9592729c58b5e1e14e618f146dae7a855244f50de61cae4ea114226caf26ec337aa5e62eca38b99b9fc5d8bba3a6c245124d986223335c91157aa440a7e538a4d3cf5a3b4df60b137a6c2b25d508b937aa440837ae562d31a64d85cadf2734e823d4d7459f661cae0f2d)))
(br 106
(br 84
(k 6 9 0x1074d9d422d5e285721172b142f3619744b4d3083cb4de9b898935792b3cd866d1073ccde0de9b58879d0421c83b0cce1e643cfd161e687579754226f0b26e928af95bcde31d)
(k 7 9 0x52480c740fb4d8f65a29cba8114628c5ca6c89937490de45c74ea49d1d42884a7c848f33ee7e49d7616f1d45a6cdab1085a485bc745c95e8123a2168b5c885a2d8642d5f49268c3102aec9c42d076190b7aa2c85a9242d0642cf3458a740abcbaa1))
(br 66
(k 7 11 0x15d8e86ba0483a16f136a848eac4898f18e922236913c58620ea73ecf121e839f641d0fa990f41cf621e9b2a616815c834c6fa7c2c849865cbec898d3a79099b848afe4e7dcd562fd13f6b90799a12245093d49b35e1e50c9b08726e2661831c4daf358d82ad232512b3cd078db0d52ed)
(k 6 12 0x26c8b2ec408fb9aa4435cfe5193543caaa8aaca7e9aa1e7f122a38a88ca6a912e49b23283a1e8db5d76a114228c699ed5320f454d89fd4559236d32ad22244f341d862ed1b43c43bec50c1d72a9))))))
(br 84
(br 149
(br 118
(k 7 13 0x4dd1b5dc1cf314134d77130f35097e17e7d1364aa444d8571ecfaa112a18ca344cfb415dbfc34d363ec4dcae5168307509561564ba544a97f412265065a938a0c1e36a17fb0c4fd1b186559d49ea36b21febb43c0f65d4a8bb30cfa4688daacbb1869353c2ee0e79a7ceb595092746c87a373d22687d248da1f39b8899c4c79c9d0f0ab49cce27e0f1ba089712ef312d93c1e22b9)
(br 78
(br 125
(k 5 8 0x1231364792ef358bfc5157eeb27219e824b622b9)
(k 7 11 0x11d29424e9734de6af07550897798771d5a6b907512e7b5c8a0bcd6eeb16e5f94a2555e34c758eb99a4625d078988169ac5363cc3aa6c49478c75417994175a4c504a0baca0c2d0778b4d726f089addd63ac93a0eb14d88f0c6af28431afc8990242d1152a5d96102bf2dc4dac5a67d1961e683ac53641c78c2c3b877a78a54dbcd72172f332dfe1e2a0a224bc8d5f9dc2c68a2961e9711e658b15faddd68b))
(br 70
(br 97
(k 7 12 0x3ec45a3a7d9d63c6162e4d51d6ff0ab7fa16f1b39dc7888fa1648a0242de3675c9fe971425f8a32bc239fc971fe6765c9c518fe1fc65abc8e3ac3c5d68591d79a2c29996af3b8bf2272d196af0f365a2d2f3713e3fcf112b1b5184aa4da614c9557846d2d7fa551707)
(br 92
(k 7 10 0x16eeb171489e2d31e2932263acaf509e2cb0af798eb49853255a646caf65d04578b77589f15e4b8ce810f35792e47bc59625c8f699f479a0e4ccd30af3bbce9e1dcf332dfe283372fc9989cc3ebaa09ddd68b1018a89723691bfe5afb)
(k 7 9 0x4cd1b156bf16246d96a517e32d4b270cb528a32dcfb130a35f8cb5288b16e5fa8c3f91651b2cfaff0a51545185f939f51e11f4134c8b5b91b3fc51917375fbac5592a21f133cc79ccc3fd1d79a2c4f8f1859fe23a93bc4ff799f596af)))
(br 82
(br 142
(k 6 11 0x1013c42e5e21e7013c64a1a68da6c8f32c8d95e89a09bc4b9125c878cfd1b34d36c322c30e36578ff23cb94b89b23d6223c92a6de27d)
(k 7 12 0xc31966712aaf11ed309f24e898af65c2d021379f95e6f34d6211657bcc57bac7fa16bb1fe9ba0e85b0c85a0ed3789f4809e242cde2551627e57a54972ac88ae4f1618d31364a91e7f9bc255fec3368bb15e6f0f35c8af2e5962e4f161a5c7888f5cb4cfb4d05cb4e0e282589bc8b7f88b282589bcd3759f63fc7fb2c3eae5873d))
(br 106
(br 142
(k 6 9 0x26c57a84479968b0ee1bc933fd36122af44caecfd42c32c4658cb45a4a1fe9b1feaab2d86f10f60cec34483fd96c315645ae44ba6cea1bc93837c6cd383a6ec3428224de9b23cdb41)
(k 7 8 0x4d972810bb30d365c9d45192e222b9222c33b8c33da542edd632d5e2226f5c8cb20e3fc57c1ee2a1618bb12aaf0fb88ae4ac865d65e21229588b0e5a5d08fa686f4d95e26c9561892b0c698d35ba3c5d89761a55226d))
(k 7 10 0x579a6910d3379f42bcd35c89722caf34d865d0c3558558c32ae7e579a65d5c8bb1965d9565d099a2c88abd3f2eb0dff4d0d32ae260faa12adfe578ab282bb34c3ecf65d5c849dfe83d64939a689c044ba4e83d0412f27ac9133fc45c1e021166f25cab88975860d33ec9c9bc4c48e0f451223ebfd632d))))))
(br 159
(br 125
(br 97
(k 6 10 0x354e211b79abcbb4a8af15e959b9dc7e91a768d326cbf5c8a111a969bc36c45aa871564ddfe4b5aa26cbf5ca5c33885235721fe7593dacce4565a675a7daaa7)
(k 7 10 0x57aacd313a8d9aa9b09b8989b91891a5a9b79bfc8c91327d3644d1e34d4eeb2364eafc1752a21d377f9334652375887136a50b1b69f44389b6acb4ed89aec578ab22c11a975591b4b47ec8d16531014bb4e9e354fd0ea9d4d821ceaed2749992329d3ceb10146b4d7eb9))
(br 95
(k 7 11 0x46c4dcfa202d322c29e6545a449b0b1389f63a0a68b5048eccca0a9ed35c80cb1d9b8a15ca35870b21e8d92346d1d809394f5015c84f6464d5398d8a38ca4491c050f12242d6e91c766e43c51d23929d492aac3c4b18ea2c3897243d4e0e27592b4d3aeb)
(br 83
(k 7 11 0x58c6c9b2371309d4b9464b433c8d1b042a85aa232a146c7586ff0d358837b0c44cf607b50c758621e71475a65d06f6192543c5bc75a66d6a88b43c9f34d3a0b930e7b1b26a172539ec8c618c34487896261964a71d1224fc651aeb)
(br 77
(k 7 12 0x13347d4f266474eb23aff3ce9e710ff99a3e42ceb34c69bce9e9512779c94969fa1fa6f52810e6d8e9bdaa1258e9bd3a23c5328cd33ec4c998eb928495ab1d0d592a17278f8529f410e6d4cd2537b5626bb1412963a295fa0e247d2553de249542754eae45586f2ad2a3c54a0de3c6471d6a9130ee4bc74bb7f8d312ea506f3fe3a25cd336b55e6c3)
(br 71
(k 6 10 0x1466994f8e9730b24e7f88ba788b5b91d3fd761a74f5cbcc2ee662ed461771d79bac2948d4947d51891558d31da92a9eab5c86a956eb202216d548b4d6e0b7998d30de8792b547d0de8cbb57713)
(k 7 11 0x5c9dc4a85bb4d7261869ae48db0cef0b12a6194f5c83b68a22c57b4e9eb908d1a6ed8d8956a972c33bbcc618bb768ab0fa76aec2bcbb28e6ec34a9372dc4b96f4f5c876ae42757276abc24ad55bbac25c4693ab75cb4c5794a2548d3b572ab14a5092d4a8953e89576aec4897625de62ec975c8af25cbb50b0cef13))))))
(br 70
(k 7 11 0xea3ad138083c596af14232d3778b0de65511e116812c448dd693c0596a51f60af328eec38991911346dd67f9dd4e49c9ba36eb3fd7e911f60ee9175a3e194759de2623e89b4caf9388b28444cee3acfb1f6fd5fa463625b1321679c9c9c9e64fc6e8242c4fbaca7bcde215efb42cff15e69c4c4bd378abac6994e61c9e02b9)
(br 118
(k 6 8 0x26ebb2bc9b9561c49128636c30bf3aae444d765784d94e4dd431b6189b2821dd42955cbcc7da36246263ec4652b39618b923289b0de64649b2fd76ff)
(br 82
(k 6 8 0xf12166f1968b202fb202789723cd0165b0c85a2626c8f7585da6c7fb2cde4dc58bfd1b7d8531dc4bb2c8da6d866d11349e822ede22831b2468da2c4d996c37f8c350489ac5f6fd)
(k 7 12 0xc33fcfb172538bf619f630dff1b22c405863fd6230c3acff48ac4da24a4590b7daec54e9e3bae444c4bbeca74888b15e45a842bc8b3792f11799273acd380855a24514b98f8a19b9dd76c32e8c309b1dd870b186fb5047fbc448ac5fa95))))))
(br 79
(br 154
(br 117
(k 7 10 0x49cb1186236d3538d31eafb58825cbac312efb5ca54419a615e8b172fb29c1e4ee2e52e538cb4ae4ec32e8cb15e8b162fb0d347b0c4d89fc6c92c9da6a736a943c58635c65b0c4acd78dc25824bd0b0a7c062a4ac45d3de3231ae579e31b0bf61c9d728d)
(br 125
(k 7 10 0x11b2ec4692e25c8dcdd76c313746abc4b5eab1050c257614c79906a1236cb578af14e47a22d311f3f21223e7f3726f1b61a944557651d378d87acfc969367aaec7eabd1b4a8fd5286184bc8d1545cfc8aabc84c6d1ab9)
(br 121
(k 7 9 0x19646abc7695961a1226e8f7aaec24f254257629c939a68f26e46c6c18d421251a4dc8db5cbaf161a94408d330d2a14e732364de126d528c32369bc251a48d1f14e15e8165c9c8fa6e53c6ddac106194e79060a0d86952e9152364589b5d9d5da47cd71ae84a5c4ae2a8fabc22daf1b0e6186cb4b8ed57c9d1ab9)
(k 7 11 0x5c927acb0c32e1223d16284c1404f117278d6586a518211b2eb0d2a1825d9a72722c304af65c2419e5234d1e8d8a178b0d4a6d212172c34a8d724b091724d9ae8b1061e536489e2c352bf46b972147372fcb98488b0ee65abc48a12c1236938bab920278a521e249ac8b946cf12ea95868d))))
(br 118
(k 7 9 0xd3478a134d378da948793abf0187418dc9e0e236fb24f0752aec619074d90f6985d94520d3761c1c65bce4ec10f5838795292a20f1b43d1a0c383c6d0f20ebba18498c62ed870704e9c48d4bbce4eb9)
(br 97
(k 7 11 0x49a3447a5423675a346a8af4ac9c4595e255770b2e8eb498bb3ae46a109b0ea3c8fb276a80fe5d4464f4d2224d8ff2d4a8971fc42d2e25dd72320e25d2775a4d1ab9041bad7220ebb46d3619caf3ac3c69a1fe6ef39395d476321468f1d64ba4eb911b83a4ef146824436891a6bae4e8f69849da68f1764bae44fc93b4cda4dc83aebc616a5)
(br 125
(k 6 9 0x859a69515eae8af46a3612f4f96ae4305a6f50fa2bd1a15f378589d8c8a569c2491893978d34b846cc641d0c58b4e8eeb)
(br 132
(k 6 9 0x2c4bf091afc91ae51a13b238c8b169bac2053a52846a049d608d31aa4ec8d110cb9393669a956222a4b88b6ba34a0a7b275cbcc2e51a1e651a05234e85d9f4519a68f0b1305969d2e54b0b)
(br 146
(k 6 9 0x1270a5938a53d48db5c52c9d6249d72f317660838a0d725f8c12949d8c8bf07f3e8834eae4c1939a6eb2ba34d3a204698d33ea944194669a764f0b)
(k 7 11 0x87a16a513abf04da4f0724f0b34d4abb176759e65197e20eaf0fe51c9ceb4184ac9da6b11e6758eb3f8eb3cc799d6631267f93a16b9196578bf519a615e519a6b12e5e62844eafc9197e69ac449ae5d74f1d642e6e1e69b42e0e2745c94a46d028d6b89735c9b8a53044551ab96bbcc2e4a58ac2e9e08d5cbcceb43cd320e758b9799a63049d85d644e973110d77990735ccb57a96ba8b)))))))
(br 118
(k 7 10 0x1464592e6994249cd31a6a348a943c9223fc20c97a0aa72734d0211b6b9fe7f1ff1907f9ecc3ac81f6364732e832750aec35d16236ff5d92d4b8d725d1a10235c8dcd542bb30cfe46c8b20ebb25a974d84d9867f1e6970cb4d94150aee4eb9)
(br 150
(br 88
(k 7 14 0xcb22c9188b25dfec30c320e8b25c921fc973da6c4fcfe3d4c33acff187074594710f3ba0e6bdac3b9af3f1d67aa8a6357845bcceb1d67a9fefb1fec34b963515774308b2ec5797658d2ec37f88b30dd62e4f57dcd444d360fa8f106af6587fa0d255d83f92e75cd44192f1107f25ec6ff61c9c15e61c1e8a758b5a4707898bb08e9b25e4ed3)
(br 92
(k 7 11 0x41abc5792e45b2c41cd74592ec30f66188b1feab25c759473fd967dabd1b4315e558ba0fe4b975861fe759ae8b25c759f6af46cd427526274972bd964957625d872708b3acee2ce8fa9efb1ea4ebfd2e494c39387d9873948e0e9b0f15068e35541878aba8eaf3389d2be4e08f8fbed2e48c24c6f20682af2760ed3)
(k 6 9 0x6ba8c9734c1af594687d408ff49c3ccee4dd2741d068d61abc408fb30e6a5643ed042e85d7fb0e4ebb0f6618c3186910d741e823d986f55183fb0c812355ec1)))
(br 166
(br 147
(k 7 11 0xacc2ceb3fc3cceb42cdea50c11d69d49837a753624af30fa30b2d2e25c9b69ae4758419fd363ad2e1d69769ac46a9460de9312e37a6c4e9fe1f45d49572837989d0ded521e85a0eb96987d12e41c9596af1a62e86a8bb0b92857ae485ac442ec657a5c790672a9070ff0b5c9fea11265286758b4cfabb14230448b4d4a5887f0fe42d2f3f1e4859d6c120ed35c8af6a8c12bc5192e57a85fec3)
(br 117
(k 6 11 0x4bb0c6bc3c5cc4411657a3573151762bc92986835ca8e22dae4552f4315e6198225caf1018aa357258cd448897509761173725d624dd45608ff5151557c64295822bc879dc975c88aa5d62d3)
(k 7 10 0xaf2e511222f30c34b97626c9730cbb88bfc69c1c83c2c798509f6167d9566b8fb41c588a1306b30b34c286b22bdf6ab61861b5c6995e22cd32be1615e677dd3c798972bdf62ec972be1640433ac5a67d5cc542e4ab2ee162e4d5698cb2ecab6b8cb2edff0f)))
(br 174
(br 78
(k 6 11 0x7d0dec1088a82939393669ae41134ba6c7da271942e6632d0b8783ea0c378fa9b0facb93820c977fc65d644d2751da6b1)
(br 70
(k 7 9 0x29435cc33e86f196a13c54aaf116205473fd5e25cd318665abc7fa2d4ab107fd8c899ae93c2c93a267988b6b9d73752b0443e72267130c16bc5461c9e6a1a6791fc7f90f6ba0e8b21e97b18499867f0f260a5c7d996af22e6eb9)
(k 7 11 0x1aaaf0f12847fbec41de242dae19dfe8b5d8ff49d2f11f0b60823da6911d69388f85a847f90b9b9d615e3fcde4ec161a94759fe1864598c9b34d370f19ac2d2234c659d6699bc9b9fec31d67fa2d4ab108590b69bc469a0478902a15d8d52041a5e2196575090b40a955e142bb2bc7f12620ef152b4d7219c7f05719ca19faec3fd068b08599d0626cc332cdeaf0ce3bb4d627d)))
(k 6 10 0x699d6b11264d89369ae41d5723ac8cbfd628b04d996698df2735d6251c699bc509e2935cc942c4935c9d6fb)))))))))))))
(br 106
(br 125
(br 99
(br 127
(br 83
(k 7 9 0x21e8dc04349e24ce8a46e6b1111a9ac2456922122c3469de222ad4d848b0d532d08d61a1e5690f4ed3546c8db0c469428b79939276a1881a9cb42b51396d2c1035396c3c668f61553517a468f6cda1cfd0719)
(k 7 11 0x7a821e62489137a9fe5ab11865daa446c9d177190f13a9225dcb5529b07d3d52d45952a108ba2284cd4ef1624397b19418912367f1061066921d2b192a5762470946439a671113388a5488bbc2a50e0a98da1d421d499a1e227ac4c8dc0536ad))
(br 97
(br 84
(k 7 10 0x45c1dc3bcfde61e2894ae2f252469a8cd7688196896a8a81235e31904291a9f24483bcd4e4c4f15984f90a439225d1228d12279b35431512a255760da4090aa74f88d9e2710cd8d85d96a541b65a78a9d2311)
(k 7 12 0x3ca6d35464889114b43b9368cc6d2aab13526c4d62a8d48a9c1e53619b3525556236d32344568f290d340c5c1b5362551b23109368789b65a455094699b355389b59a6446a324652a4451b424854d840c451713e79cb446c6c4d91b091e24bc654ebd045cba639a91b4b4b8c551a46c46ca517698f38c86326c175e24ad9b195984d2344ac8c8cc5c6690a0ce37d652948cd556a1))
(br 102
(br 89
(k 7 11 0x1114d49b22244440cb4fe46c4b5353cc4536778879c49aa46f112d46e8e29e7b95a1f118ca54464e212b3ca6c4ac66223bd029d24610a3fc5e6a46d0e0f38abbc8acd502a122e57e1e1ec878c8812862a12aad11f2b12a43c3e22a9)
(br 85
(k 7 10 0x46489a86a10a99288d7a9478ca54ad1360b29ba488d2029b29a38c652a1fc9526d53231224d90f13338c652aed0594d82ca6d3a1655a2455226c4b4eaa91331369da273f9289b4668a714ac443d5222453622e89a448ca0d423d5130e31912b2ece3114a8991e48a86388a455b35)
(k 6 10 0x21280a32216228322a0eb231221d657114daa43be2a48d110912862a8c8911e62335418809d43c9064392d514eb114dab491887889112666abb)))
(br 122
(k 7 9 0x1bc78895998b12b66b190ab0a19aab5ee284b196c4c15b358992d15b338c88d34c29e8e2c5031987bcc102b32b6322ccad87bb42466a25a7f25b190911ce5b354183c5432d232174eda1c3d5625c969cc968734b63208d39bde6a83568f121e78c6456cd56717)
(br 132
(k 7 9 0x1192cc5e8bb1ce6aad1665d93a5689713240aed7a9b053b4e5a12e9b4e85d9029b5e88994e9b12b10653ceebad30e626c733c91310669cdd233556c44465620da464fad30e6bd5396623458c648a92239848cb52baeb4c2768334cbb48cd55af3)
(br 137
(k 7 11 0x9ca2aad34c548a956aec4a8a1222a99691925288bbc449323c9433556acc8c95a34d4e2b5767d15a4454e25a8a93352d394566aad4184465aa911154ab5764d4b1bbc50912a92349d0aec45159aab556910bd2b66a3dd15a38bd40456c552d9186d048d75569d106bd073558bb2a50e4cc2a67f2d3aab6229b)
(k 6 9 0x11945446e32256f183c8c569768ca2aed10e4f8ea2a454933aeaad3a4fc25a654a9073b1d55a1d441a251b0ca4fcea38ccd7b11)))))))
(br 94
(br 93
(k 7 13 0x424969fe75a5412b1961a7c8c90b84888c2c1a50641cf31966acc439d6848515354bc261612a4b53f43d06ff44e32ad10e1e24465a8cbfd1ea9012b194467ef12622049588a272d22637c6c97a8f093b94750c47ccc8fd5ca18429945b47cfc4fd2d424cb2f2529a8ff4d4cb1b4392d4241b65a84d260e263331e33f0958ccb492c252e9b)
(br 75
(br 132
(k 6 9 0x2c444a7c3cab42b66a8d2461468a4bc9fbce4a1ff1f20279cbeda12f329132520256c8e6a9b044a9ca2266f343d0221c7314e3ce4a9b58c6419502468f3589195144dcd55b0b)
(k 7 12 0x88cb485a23332168084fd36833dc56cce222a61eb910f9290f3c63226c87aa62280b3414e445013cd3641cfde21363bc9b41c44798693353f41c665a4b414e58a0e5b1987bfc2a62229e3209f54c4420e7f1996911405eec3083778a9878ad172a908b4192d95a6c2e53e5152d5694541bbe22eb))
(br 69
(k 7 11 0x2c443c878590b5c91912b0b66acc22f3d41d06112839a8f33fc7fb3632212f34051aa711a758889c480a35729f1d6669115caa479880cfe464050e44448d1b97a7c888f19192327eff8dc048dbcd4e20cf313f1b8390927c91c05ee9b)
(br 117
(k 6 9 0x4455256a4c429529f0518893d788ad2262249d88a0dde4251a27cad49552a70838992b26a858484fa144fd069d135b8a5e27cada2aa6229b)
(br 123
(k 5 7 0x46c242572554ae454b3426b112a53ec324a44d25848ef13542a7cad88a029b)
(k 7 14 0x92aa57229d9a9317210e952329d66acc4f94e232a754b0c59895495013b854cbcff4384f6a29299a9b2a466c654e4bcff203571524053747a48a72b484a3e4268e9f9a84dd5c40572898f3405fe4f59aa777854a7c66ace2e7311927d0612a107194eb356607929e32cd1255caa52627cb32127f9dc599726690b849fe871523fccd8ca9c232cd59c5ce70f))))))
(br 119
(br 92
(br 138
(k 7 12 0x21e16919e64ac469db3914ef399a2c42ce64ade6116a9939b198c659164dc8c6589899516335314dbce7e1433909b76a4458ab406540d859a22e62f399a5c3393743866afcad5386d29e66d262f1b0a7c5e7295a021f48d7991156b4c5593e24c532469b9c833a4c9f26e8e958b14455aeb)
(k 6 9 0x3dc136917bc4ca7a623ce37010f7ae8254f24b953455688b06d4895a730ada2aa426d22137454f94556bddda2569513e26c9e2449f2b4e63dc43b4d5227cad4b9b65b11))
(br 89
(k 6 9 0x8726645d156988b274ed8da944b43b62b474e4ad69c4c1e6a18aa6625f0120279a2c202f3ab822a6f3b6734f8b99e36cd)
(k 7 13 0x998f1699117b89712e1f62a8b14ed32367b88b8a9194ea6e621254dbdc7ba728a8ad53b4e264648ca5d331171b7f8419221a641a455a48c56b4c4e91642a0c4f853c8cd34887d27506f19ec4427a8b9c9394388b5389d272d34bc6447891a6cda2447f34c8ba468b3e91b26e4bb4d5b1575ac4236594e8912369d5885687353c6dfe0934889380c6c49448d1649c552248c9380a848dab59abf)))
(br 89
(br 105
(br 122
(k 6 9 0x958ad3b67e21ca797c6443894a1e7f0b26a4e65e4b67f1341c3b81b6ba42cbc50bb50e3b5071de570f)
(k 7 13 0x51d070bb2a65a2c30f17687a6487a85da06d274ad88cfc5691510250cd5db474dc4c8b8a6bc6323c6220e69ec4454c661e10e5322278a3c8ba8e678a895c45190852fa4b1b0a79e8839593d5362e496bb0f0cb153c6622745da1eed0fe33a2ead89a941b53e1b5364b53226b5d5283c9364bce73556c249284d9962a45509a68445368110e3a91140aa42ea848ba565ab9))
(br 93
(br 154
(k 7 11 0x14a49440c4d373f1198591319a76c6eee0cd8ca233346c56c265e8714a195727a8ad25428889788f2a566d5c4b5ea2959a25ab9266cd88895ae4cd8a8cd8d82054acd2b6120cea53d42e5024cbb488962ad14a1dd02cd89d1c9691b56a1246d095292b25a655c8ad10278a959b37)
(k 7 11 0x2944ab345c87722d4a14f45a959b0b172a928e254b983a6c4a90923633613472364252d91c1d3645496c4d521ea6d85d24528572328599c6688b2a519529dc961fc66a3c529de2619a569dd3622a2b4cd8d86d4be26546229b22a2831376a22a9212669094086552a5233622254a976c643d69a4c5115688ca949566c2d0f3f))
(br 135
(br 84
(k 6 8 0x2b446542ed2328a8a0c9519898cb27662a5125769614ad0796ae458d3b338a09b62e2248712f89a76439fe7ecd)
(k 7 11 0xb910e4c62ef521228496a54ed2b49c9e239892a62f11ce2e9d7a84ee72810839dbc4409cc98a7676a2c89a760bf3b8b9fd4a112a50fea1071b8a744ec8e21d173f92d39a559b1915d4e88b21ca699c8b9fe765ca12465251dc8724a29663177a821e7ea10f24ed392633f33a5498a4a88a759b0b))
(br 141
(k 7 11 0x76ae4c310115a66cfeae2aa92a7a276927fa392983a6c66844e8e7f13952a2c4a916cd9fc64979e621c5c99a3b672671424d88766ab419a7721e2af39f90719a5c8cd142ed6199e5625ab927ac308933916cd8baa415533aa5865c9319e91315133942c3152b97684de267f212899cd5a294f312aad0e65390e21e7e15b638b84390244aa44492b19a399d9b35)
(k 7 14 0x83a7242c13a9b33617079584ec644ec2c7894f4ee2a24b2b07f1b677398c8f111579d3c8bcee161dc7899d52a5085a94a73691576ae44e48abce6a1425292b2b14a4a943398c9191018bcec79d3e161d52b22af354b344450b8091542de6872469c915798cd809391e6cd43a6e7e8b)))))
(br 139
(br 97
(br 84
(k 6 9 0x8d5099c7f12d48a72f73ac3ac96b4d22a70a12e48ca9c899c92d334ea0f766c949fc542c6779fcb5229724a23669c551a236cb2867a1123bcfe5a9f)
(k 7 11 0x1a64552d5ca5c2467e2733f26af734d2ea51d64fd2d4b9394049169a9c106d34b83d5ee97528cd122eb0eef71357ba5a975589734d4e9525a0e25314a9acc496bd67e25a8aa6a8d1fe361fc3d51a3c4792354a4b48d5ccd519758b90f55c9fc545ea8d0f5508a12354b357b84bc9548a9c5387910a6750a95a69f))
(br 92
(br 105
(k 5 9 0x45952a789120c3194aa6a5b2b2b5d6971168395aa7)
(br 84
(k 5 7 0x4b44b8ab4eceb95c94234cd3b50745891d3d614ad5715)
(k 7 12 0x8f1d6a71963d5069708593542d5a42d512a3294d52d7aa0d2e3ac8d0e67bc2d56950eb3183c9c48d39875a349f88375cd52e3ac50d3556a0e4b5ea833fa7c3699a0ff96bd4379ff014695d13e52c544f9b44fbb4cd2521624f9b64a5246d334ed8a9c47a8a4a7281262ed8aa36860539fa3743272809398d92b75c8c9f88d7592d7aa0e6a1f42ae2a8d336168b)))
(br 95
(k 5 8 0x14387a2c0e246a7cad7b8284b14598c92a621029d8c9ce1ef507515653a4450c0516cd)
(k 7 14 0x3dd0623687d05194589f116a769841a2c5688b1cd4ed39d855bde26465350834bcb5fe052a7d173f0be4952d4650622c4ea544593b2513b194b4e70f097a1929858245064b4e6ad9abddea48c7aa0c12b0fef596a552248d3e4c4458fe9113d1fd16a508b1fe5af541820d3e7f56cd420d2e2ac4b52a9724641a7d3a48c8345c6429e7aa9048cb52a5688ca54ad4f81fc64ad53b4dd6b1))))
(br 84
(br 149
(k 7 8 0x25c7f9d68f24a2565a4c53a9b0ad4d896c1dfe15a7775aec669d64b4ed2557624c76a0e9b699192169bc543a8da38a6c954bb0c858ab2921426725ec2ed8a869cb4669da16e5a6999c4b66630cd336a5e22b9)
(br 154
(br 93
(k 6 8 0x2268f226968c38d9fc5694a618652b5726712d898389b495618f154444e228ccfdd6771124b489cfc36a6cb922248ab4de4c42791b23cef132e5a687)
(k 7 13 0x454699b434cf789cb45289b4551975a7c45440c654e2348db354214e25d431504acb4da097448eecb29de3114891522ad31360ce8926c5091b1953c6de63c419c7769a841225d788db11236698cb29e7e5291b194fb0c1b53623450879a051a3cccb618a89f88ae4989331d6699b622ad))
(br 136
(k 7 9 0xa7759361a69f528899a72d48ac414f96a5cca0db2d122cd4d8368ea9b34d5ab91133f91e33876a5b133acee4cd131365cb4d0ebb14e969da6691509169aa32514348cb4da1233d06d1dc6548cb5e2c3)
(k 7 12 0x1d651d233b44e8c3669db4189c942b50e2e4cb23c619dcad19a96a6e8e58461a85da3346695b31858a533425c32a2ec2b90a14b94e3c4a13bb0c6695a9b91c541ff31295622269b294569da875d8a728e751da9f2ed8719))))
(br 79
(br 154
(br 141
(k 5 7 0xad15aa51318aae42eceda288d98b0c2354e29d625c95aeb15b09)
(k 7 13 0x15ab930e6f150c39b8569ccc397c247a8cb5281b6128a94c7a86d56a0d7214b1914315173096182e8dab12222628d8aae5173f12d88a3212d1e4dab98aa12bb05894af18ca2215aa509a215422854ac38a93716256cbe12d304bcbe4652d393c4bb2b49690936ac6320cf1f8a89eb0c3990669ac425cdab9172ad88bac2b64625ab113669ab622f7))
(k 7 12 0x2fcbb3ac8db0c8388b7b9114bae409e932ba969da8aa2ca79d6975c8a3d44eb25d868d1727584ac1d7646d097ba6c294a3a5576294eb30d2f190a55d822a6d9da9488bac9695b09588ed2ec9b92e33a9586d3))
(br 93
(k 7 10 0x1110cd559c4759fe3acff5694d528a529eab29e7166c6444441916f1529191e69a3fd5a0ce41c6752a0c1a48152a5c4b89abc4ee33aad9b0b1113c488cb51b3b878ca5111ea76a4688cb60e1ea38c64335e30b4ba6c5297221eed0f152c2dea29586d3)
(k 6 9 0x214ab20ed325c2028b468f785885bdd3621e83a4c9b69911101a68f766c2d2eb908593c85a7536759a60f1858def721e5caad1608ca6dea9d1197aab43ae334d07fa6af58ccb52eb1)))))))))
(br 105
(br 119
(br 92
(br 128
(k 6 8 0x48d1b0954d95b2712b4b9f444455c765612e12eab8ad3e468b2424ec9b8f855d3c46c86460da9b4ee4e11d4f6473f24636a70a59ed2e255665389d95c8dc755717)
(k 7 10 0x8e844d3b8ed051788bdc4d8a922e5624c9b29d5a26c8b29de614ead4f456a2e4594f2d8889b1264d94545cac88ab44d94e2b2a7a972f45bce2a0fa9310aa714e9b286282f79592d91a2e3b0711a4cd421f49da9c8b1d65e0955994e4ba043aa862e444b10f248d0a564933e9173aa863a08e9bd2653c85112c55b0d))
(br 95
(k 6 9 0x13b41c4e93550c6c2b49f89929e4e2649da9e371d809111171d83a4458895a3629e4650c76023b51d07d1b63ab186888a441653b3116250c760e9b)
(br 89
(k 6 9 0xb11daa1405070a7d5562474ed5091d83c4c8e8549431d6388ec964e11d63c8c4753327808939234cab4459234cc760e9b09b5688b08550c6e3aa5)
(br 88
(k 7 9 0x5593628456a8c1ed529b8e83ec4c3e93b8ec94ad88bdc2451d0878ec6c8ea2d4e3cd294443695b1522a0de45d3c3ad05531d4dc1c0859a91b53c750e28c971b47d273130fa4ccdb1d4d8411174195a6913e88a467d1424d9552843693f4e4fb1953c75d70d)
(k 7 10 0xa144c86846d331d80a6c46ca18e91d41c53c452241d0d444ed10a23d261b50e3d9323b4eb1d4daa4889018e8889d47b0ea3dc3501202889da122ed55907405324cc88cecf71d4d94124453848e3b214ca6e26ad)))))
(br 131
(br 134
(k 7 11 0x612044acbb4aabc1f48523516a725e91a228e840c8d2d5da6c25e91bd4a725e91c264288ab44d94e29f21445721115c911acaed8650c439366186545c863aa9042c8e122e52a0fb2724f1d096aee5f094dac43e972127456b32b6188b2432b15a95ca44293610b0f45c8c99c2dea46d2145c2a4858d8c793b0c4987d5bd763aa1)
(br 99
(br 77
(k 6 11 0x474266528ea22af1012471d4cacc3a91148893264758eaa44a5320732128e9b6924a9521fe429991a22ad)
(k 7 10 0x53c74265620f639a3d5b0911e4451b53a262c45bab6122841ed6ead23645a9e3a9123a5091d285661ec8f29c94a3a6f28284add5af50914763612b2b4748e849c7636a754b0c568ad9489124e3a05f9984cca6b6ad3d850c748ec5c475174455a7ba59171594c92249c76362448d252b5a649506f4e890974815092945d2a8324e56af))
(br 139
(k 7 12 0x9ec852d07b469171512a4054e45b0c11a48ab55e53899a5aaf4a84cabc46d1556a56a55982962b2b405173112b2e491a5c4c538a6a5a9959901264a545c245793a1cd3211b42a854a2149154848adc2862a0bb4b90a95171d)
(br 89
(br 149
(k 6 10 0x2bc4492a9b11e226a512ab92bc2e6229b37ccc48e427888ea0d4a5791515b2925b23475369907892c879e290bd51d5286d5c91d4da2c968a58e88f2255b09)
(br 144
(k 7 10 0x2e493a26a53d45c84cc8e134d1322ed4a116a1294bb3d12a2bc8b5093243d52116a91169510997a46995dcb452dea294f541a1e9d08f2548889591a6cde0f29b8492f2d6859bc41a95234cab45293a2965da96122849d5385d2849d0f2508baa54588d873a59374721e50916a548d331d)
(k 6 11 0x56c24132ad8ac2c5d86f56ca43c440cb5ea4c6022b613230758d92d46c4d9d446d23294f242a8532539161234cc044c93645ac6131d)))
(br 144
(k 7 11 0x1365055e6f14a3cd0b57b0c568f54b448dea52ab53214b4d4b586bb11d4795a538479414bd2347536995d89688f12a931023aa6e826f2364da9d7221c9312b2ed26b91e6a711d3a94d4b555474da9b0bb3ce5a9561aa48e91d50829dea9d14ea55b8a55d84d92aa904d479422ed2aa5618a12944094e1954d4754a6d212a58e653e2a54a35728b)
(k 6 8 0x5dd34295235dbd478ca42e4bb30e472d15e48d8642c26d872f8a8a52bc89a6c96ae44db0e2222c7bd044db0e3aa9))))))
(br 123
(br 95
(k 6 10 0x27461936a1142b90a1618b1848a15c90930cb945c5c61a220e6f58782c6b73b48c56c8456cae122570930e2e9f13b42dea1334597c3b53e9b0ea8ea024fb0d422569b588ad10245a8495a6d730d)
(br 137
(br 99
(k 6 10 0x6b5191d47aa41f4830fa6b50adc09691419230fb3b07d9da0c6b106359bd465ac2dced1ead0c3508732455a1cc50b0ceeab13a24699569110654cc75529b)
(k 7 10 0x25ab716e568ab284889029b5c89b58c3424a19e2e770de496168f26d7229448aaca361a540f71d4d84b52a469dc2163a8f11196a1a0da538ea6d72244872e4ad12256856cfd2b8e8912b448cadda8f5b82446747542a321c4e51d559dc7681b67e52cee7b8ea6d86a9))
(br 77
(k 6 7 0x23a234b1958ad63c2461a6a2e64230ced2b58f11056b1e7618ead1631d998c32b493ac422cc388ae6862b4a90938e88197ae43791696ac6570d)
(k 7 10 0xad21ab109786ae45596253ceb2128ea4c8ba1245d0b4769eab5c8f50c3090a5849092770d75ac45094ab70eb4b89da2d6eb941cac8495244488a1321152475015595b0d5c876c349aa770902963aa985a122a61ab71250b754c761684845a844b90aab23aa986ae6568f))))
(br 121
(k 7 12 0x4ad372ec25e979590f9bae430cb9908c324e5c8971dd5e10690a5c47c9d872b858af2eca787a54479274d829c9b9388d2863f356194f4dc26d4a58cae1287a7c4952e2bc4767ec3119475871f3b88aa3a92ae51e095929daaf0da4695aa787aa41432b5795a0ad8e849c6d5e7aa9e1e29c464da1dc45c64fab123646c41cee6e06149cb68f15e4ee6e8395ab612c7)
(br 133
(br 89
(k 7 10 0x9515e848871cd238ea645c95ea126a4795ead2725d94d276565789ba1c21e6e8b032a966e990a6aaf2b1073752c5e3af110e8491d17695a3af19f8928ee5bcae1e13543a8443a5456881528814e8f14a9bc50c950915a8ea664ef5)
(k 7 13 0x2bcc328cb71eb0d1762e440542c386a3c0774bae4ad22e6184fcfaaf30ceea1868c310161c35174a9531f1521dcc30c350bd61a1422ad722056f018bc4c24ec35095a20c8b15e559dc93a3c45adc30d0648ca2c24ee4251e5ba5d72266a126e8788f2ee4e957a8950a54aaec5752aaf14254b0de32b11d5093a0b778a4450b0cb921261972818b845b0c22d42b93d61abf))
(br 117
(k 6 11 0x121878a723a91b0cad25625ca191ae61af514a5c8b126aa6a3246516a515e2454e4b92b45ae4ad8b840ae429c9b45ac61a23ea7097959195392b4dac53f09)
(br 122
(br 99
(k 5 8 0x45acc19c734de7689a9c2455a564932dd431d14e5984a91b212455aed)
(k 7 10 0xeeed5da5414e8b5c93b1324ea2d7e0a3a831376a5577210959088b25421516a75c85fccc4752342a9c10a8b10a45ced7eed50c344c94e4cd162dd5649c8710aa708b36ade76958a51845293a4ccc456eba42a1aa11161bd33218e8bb16f2b43413a4a9be8226613219186121a95a0429c39a054a1852a2053a28695a275d2ed3321276958af3090d42a85dab3))
(k 6 8 0x2fc39acc1031910b2b59a9444d2baea1a2344ad13aea9a9990ab489890a1aad8489514f0d12ab35c8b988856c242ce76102a125656af0a740966234a12ad162bcb34aae62f01))))))))
(br 120
(br 133
(br 97
(br 94
(k 5 7 0x810f3370ea4c902bf12780931097adc75529b11623b23026d151657cd532b3)
(br 84
(k 6 8 0xcb4544d5968d242256cb46d343dc4b9ef5b4d8ab45d5b4dd661349ba4f5548457cac2bcee2649b3f8651b4754bcfd971d)
(k 7 11 0xbf2942951a8e83bcacbf28b0766a844c91d1068d335422bc3366aa14083de868341c809068126a20c26a5e9a5349aa9b1d45a3d4b17026e439767f1d20e8d9171e7379fb351620c9a89bc74ba8719a8157880a2c22caf9a89ba2e471d4c845d34398fe2bb3727e8d883a5c5d16106792655f1d26e3393779921809070cf3f41b354ab3)))
(br 139
(br 89
(k 7 10 0x21e4ad0143e764ae4f4d2362751b3995d49d1b3f94f518ad92c879cc574ba55cec8dd3d171d0995e837ce53a0baa12749905d458a141a963aaf14243d2b4e90152857cae6a26aa12744295d0ca792851644a963acd04acc61e21e9997c458a59d8be398a557a0e3af5)
(k 6 8 0x11e47c4ecdd06b1106af07377adc4d52a588ef5b84d4ba8b13af526acd5faac4a8eb33495778812dcbd4188a9f4f526b1d2f51e474f526a2dd354597a40b357ea3))
(br 153
(br 89
(k 6 9 0xbb29a20d0f4ea9422c993692b43d3af508726ca55d9378d89b96e6f4e87121f673bc77adcae86543cdd171d11d20d462943ca55761deb72561669e5b90f3717695c1d16cd)
(k 7 11 0x4dadc3fd3a2763a41cb766afc2435d13683b35769512b26f1d478bb4d81be571d06f8ea6d96a908ca0c4ba6dd628c3de568ca3c51b2c7ba6e3a12e7ba6c2463a66a8d7e13b392444e4914db34659461b53646448afc98a6d171d5bbbc5d94607d9592b5dbfd1e0ef18e3a7d106cd5f8f32ed1d23af71eea69238e9f42552e5b91d7b8bb2468383a2d36bd))
(br 76
(k 7 11 0x4daec7f88366afc5d820d2394aed9a1075db3642950f3479152b71d4d857c84488f74d95f1d65aa41474f8e88328d7eef19a10620e8b2117e17d371d7f898a8a8ea6e461d666a8caf23cbf14f3b880d3e4e7ba6e6abd09baed0faea4e7a90f2bcf54e92349caf5e857cfd0f10e57cdc10e9ba2e7e4fc9626e8b1969babe6a27ef59185f4dcef52d3e3ab3)
(br 69
(br 174
(k 7 11 0x25d373dd6205d41a55765fcac4d8f320e0e1064ea6d6e2557619a9d5fc8423aa5275364ac2e8fb1d5889d28d7eef0cd2be5620e0e4797e0cb21107290ca3ec7536bd26e41c4759a4755f37a585794a4ad9b2910e294879b8cd21c9b106a55bc767e4c4a1a6f1d3d61eb3)
(k 6 9 0x41c79a3c588cd5d89d5ba6c51a3a23b235bbbc8391e23a6548c1a52a80a5d36bd05eadc4757af751afc958af335e612acd5d8142bf9fa1c2fc5f95667152599fadc4d54a1533f438a957cde3ab3))
(k 5 6 0x2bcbb0815182ca8d62ef136123a2cac4ae8a8ebbd46bd))))))
(br 127
(br 97
(k 7 13 0x4d49b136a511a4de6a27e833ce32a114e13720e6aeb26a8b1d6a75288d4640ab714b4ba2fd9a46cd4a6a5a3366a8150c5c22e8ea654e0ee41caca750b1c9597e4053652c63a7e9b0e246bac4087126d0a25a9eabca33351b1b53af48e93d4b60e41c90a32f30be38cac25cf738c7536232f30c61ee7e1bc8926c754e25a95c444d5e695c644dcc64f6422be561ee8b1ee9b10aa79fc7596a9)
(br 93
(k 6 9 0xa519a4649b95a544db1c8ca0e465334ad1e1624aa2c46d23a7a667d23e63a0e994daf44751e243074d9376582560f2d475164cd2b26c9bb2cdea9)
(br 101
(k 6 9 0x8ea329d1e650abc2471d26f0f2cadc2748b4d90f20cf32bb2b57a5419d465b83ea8d191d65194348d171d58bbc23e3a5791b4acf343c7b96f1d45823caf32c75323cc91a430f24215e639fc754ea9)
(br 117
(k 7 9 0x7f23b198b93d4ad1908b4786d53c7552256a320c51907190a3479195393948d371d77ac42342328d45c5c4f61e1b63aa95389cc5c4f54e8b8a72848926e671d77adc4d62e0c6a38f888a2eaf28e5622ea3778f344421c972de671d4d8833cd0f23ea1849916711a67a1073f4dc754ebd)
(k 7 11 0x53853c75deb106745dde21ca7bdd361df014754ebd17a2652723a9ac5c8e8fa6693a1f57aa777afc1072b4a829e3aa958857c1c41e4229ea98ea32a763818e568ca8c83a2c1f546465168f0fa23af7243074592d0a7bdd163dcbf1d23e83c85329b2362368d21e20e968dc65160a31cc9731c9c579171b4da9d7af3)))))
(br 131
(br 97
(k 7 11 0x11b49c2ed274f846abc79a468b50857a844da2d4b212362855f17052b363646d16464992955eb309b45c6691b2112153967234c88bcac20e2a8ccec938818cbcc4f6032350b1c1e693a655e11e5fc9d3e2bd1b53842b1cbb22214538a7cbb91a2d36bd28a8c84d8a895d665a4ac5b17a96bcd1127a96a560cb2d5dc8d3651496bcd6612737bcc8bc6d4ea9)
(br 121
(k 6 10 0x22cf75e845af5769b12759a944d89b5d92159b344552d464cd459274646f20c5d9172d4a84cc85361195e99aa79292ea2c49e429959851632bd24ec728a26d4b93c854eaf)
(k 7 9 0x27c5299b170af294cd88a2f2b13d80843e4f4d528276430f7a9330e613e858da9c80a2d9b23166908992a4106a5948cd88a6e562dca52a43347d2f65225acd88a6e6610696b34f5052a2d9ab305ba4333668fa51415d414acb47a99b214ca6e46bb)))
(br 135
(k 7 14 0xbf0af90952cb23e2628eaf42348b57b1d4e23a49c4ccc51d90abd962baa12642eaa48e84a93a195535d989279ea32197274764aaf26292a9492b3566f304ad77254a92b45cbd418b10919653a8b89d26f172473f54adca18f31a45496e3cd23a194e7abd539230579de4af308b5892354cac2321dd1d54bcd5e14e15516a95bc8596eb)
(br 123
(k 6 11 0x1329b5ebcc77b2c48d36c312a659865f8a3778bf2462663a9b5ec6c335561425ecd5871704d99abf8d8bd2454309ba7d7abf6184fd224944dccc388891de6e90a7ec38eaa45891b8ebbd9711)
(k 7 11 0x8eb1c8e9274d93f45d9ab3918459331d6591d3348eaf449444c5d9a264a58eace3624e8da7c29e5e26ccb4f92aaf23a8f85292a9b90aec53b1c8e91d26ccd91a3614252c7492986cd93acc939274d8c353853abe3e1279a95e27e57c9d36998eaf5e701))))))
(br 95
(br 119
(br 133
(k 7 11 0x994559aa3146335322bb1d2e4599465bb35173f13626c45b356619b1751c6c26d2e142cd09183875474b92aa8cac4915ba6d1609d2856e48c744ba2e274476d2aaa456ecd11d5ba6eff51ccc4194623499a4a9d0b71be66496471d4d89b5c810248d556f3348d9af7)
(br 101
(k 6 9 0xb12e427d425889b10a45ac4a18e84592f170a193bb44d943335cc34475462471d5088b45c27e9745c8d730104e943178d84892746d3217d3b1719d46ff)
(k 7 10 0x10d172f716e83a4e26c8b41c5094645c059ab31ee4d88b29d1711729d170d10d45a2ef75c8a12644760e9b14245e0e116a180b356623b010bd2660253901445ee9b0a18ba3a49ca70913788553c7423491379031780b34c093566899938990fa569226f2029a869969418e8de2e11a408dc56934508469659b5553bfd471b)))
(br 133
(br 89
(k 6 9 0x11623a86a65769b14222d3acd116c31465689b30c41c51c9d3661d553226cc30fe5191b4fd16cd50c04474a39997628456a8c4caee4e204a12661ef5)
(br 94
(k 6 9 0x4ce0e8b266426029723a11733aa895c752591bdc2aaf7428814bb0c2f85bccd06213279b9251254d987554ddee08ba128334a344959a4d52584a044dd2791927aaa6602a3)
(k 7 10 0x2449d25cc31ea66a8c5d825d42c37b89713f3dd2ec312e7ba6cbb0fa7a8ff202c33d5422859aa340c3446a3a1871d5091d1862ac97a6a3572234ab26480a0ea16691d42451942ff3353a3d446ae499b34489ea66a8c4c901469462028ecd542c38b8f71ea66aac4291a55ae49c885aa8f58cac427e9ca56c33391b80a861a8b)))
(br 123
(br 97
(k 7 9 0x2028d4dae48ea02a11014d5561239ac0543171025584090a9b5c9011dc9aa028b50c3488a0e4d4718b8b92849aa0e84a34216429b9193521a8d21a9b8da7c4b91d4281f61b391331d24e48d3246c0546234889c484a02389372324280888a14e24dc6d3ebd)
(k 7 10 0x459015ebfc4057a9b0cd0b9292cd5ba6a2e6432345890921849364742b59b099ac8d3eab02cadd3a5087fa3aa15c888c3d350a17fa34122734eadc0e6b74e9421ea48c9d46818b8a3136b1136a111711a8b509113b420e860eb3b476668b4dae61acb))
(br 127
(k 7 12 0xa717211d998429348d8d99d42c302e51a675090f4eb2cbb08d40823448a033546516a12322450140a8d8610f4e9cc8caae8da4ea309d8c91a50eae2363623a276334387a2d97170a395851cac9b17250a2e66246a1a2c50a8d9626c4cd628b5dc3426e0226c8d53840a5c8da9c22c9b998a78d93795893a048d80a8d86bd)
(k 7 10 0x4e9cc5093a45b34a4a029b08b66cac23a9d38884c750e274a1669292131d23a71405371b0b94d94293850acc9491a8ca7c4f9cc4f88d46542474435214059b234da2e36c30459729b8685cc8c4cc84939233b5372b4f89b126ad06d0da710db014da6566bb)))))
(br 135
(br 89
(br 121
(k 7 10 0x2bc2bca5909fc4e9165789d1da45a96431909d8493245c2c3d5161372e49537c9c7ac668226f2742c49d3a52c66127905b22d5e10325668f5336ba1171d5043f89bc7552ed03db351d54c967e2bca52e48c8fef524acd0cda0c8c1fc855287f7a8a966bb642a1)
(k 7 12 0x19a98c5c4cc244c956335432508ba56322c64a0b745d075d22e41a7499256622bb1d15e4ec9542f51193995e464ed08b4264323a585bd750d9d8991fd195d8b79583d4b991a2695d042ecb794a3288ccc10db0aab234ae4e2569d5ba33093c92b1275794a4357266ca4506371d1279084b4b6a91fc8b5c99b230cd95bb54307))
(br 101
(br 134
(k 6 9 0x29c9922eb11630908b499565888bd0c4ce5250e2e8d578a15b9133acb91431d54bdc58849ce646abd325089928691a2d52226af2854eff)
(br 139
(k 7 9 0x2c43fe323d49ca0616af057bd53b3fd02b725623aa99e896a3295205eb3309793952152ff5bc8c27a23662af7b84e92e45adc3183c91a953984a9cc38a5c4a98506af7a820d16b711d509014651a2028ca34e622c9512a7741abdff43)
(k 7 10 0x44c4762615ea731bfc98a3a1de4af321211a42e4a8c857bfe5af54a8ff54cac2548b2a54a106234b23fd1d32a9429dfea95b89522c45a0c2768b7b9eb43096bfd2b1311d5095d4654a2953e2627724b19099a3a82f54a8a711653c6452a628e9dd52f35787f9e6a91523cd0b4ac9509052adcda3dcf5282ff27af346a2d7321)))
(br 83
(k 7 11 0x116285520f6a92868b4683788cc25027b212465fe8b12e41827b3946abcf6464212818ca0c7fa3517215e83d509ad9ec3fe328b2421f4ad0ff45af49d8ca0c3fd1945a843583895b90abcf53d9093fcf545a358ef301ea8b4684695af354ae42127aa3516b79091948c838b8388772b491bd51a54ae420e3254ac41528d45ade1a3cc830832b6420d33d798ad84a357aeb)
(br 65
(k 7 11 0x44c31d138c90944c95a442b2aecae12bd5b82657a2775d2658ead2428ca560ebb045a35722868ca841f4958cac4908951db218cab58e1fc45a128d15f195ebcc1168bae479a12bd4687993245c848e9ff0d1e6bda1921435178cbac3355e3d44bbfc99a4aaf5d9251728b908ab2de2e1dd2b0ff589764ad5e951091fe995dab57b0b)
(br 131
(k 6 8 0x9327cf60a6a1a3516b908d2e55e49854ae516bd05f578a149857a8516c703e92b769c53e18e995687144c48e42f5086abe66484714c92b76c9d2abb)
(k 7 10 0x2c72324d720cd3d52a6357aac57aec5c863579095d82a516b92856e2e4a9464b749bac2a55642c86c8d09758bb035a5c9f5c8955dc843d857a5576bd79c7c242a13b97a2a4424eeb7758578a91dd7256a343cd5263a852617aad0e20a590bb4fe955d899234a111a8ca549585cbb4eea931d5713))))))
(br 85
(br 123
(br 119
(k 7 13 0x10b48c282938da16494ed0992c4a92764a76c76469b092a2f235ba948b94145c4755286bb6368590110b1d45c54bb646b91378ea4a0b99e8b18ed0517496224de1aeb051952a11222dd3626d429d929da0594da7476a4447aa44cb1c1529176ae65a4e44aae48d172ed162264b12a5365284991ea9236855cc768313)
(br 101
(k 6 10 0x25a9910ab10919aa223d61a1eb0d85a542465a8588bae4c386896a462206f99ae4af10a448fe25ceec32622664288cb42247599844abe6527428586851367589d063aa9)
(br 137
(k 7 12 0x214cd0cd9acb42236d4d891122c33366a48e169510d8d848936a10732465aad5b82350611a6720d861ea83668f51ad22a1091669329b11a1fc22add2266936ad9ab1c26ca0b364a50511485da4e52b8693917248a6b2b968911223ba843b4f631d2b2432d8da6c19485a0a3e3aa9)
(k 6 8 0x952a49990d8db1c4d61288a1a162eb1337aabcc38582e63a266b986c2d1f3715e4d89b16e3b8c74dc26464ec4cca341abc4dc8e172b))))
(br 119
(k 7 12 0x96c4c4451d63c6c26eed1168ec5ca78dae45095a46d1722f190a78dc8d6224696c5d72eb146059c754a43491c75728b9f82e69f3723b178d9172e4509222863a56addd70b090c8d7226c91a2aa524627a08529d3e1a2163b2345ae67e48d8e31c10b1d63a6c22f1d2b566a514f45a2e53ae63701)
(k 7 11 0x132539865b9164fc8425b354652a4fc5c4766e1dc234794fcb5198f8b1162509173314e22e6f21919191632d8bc3448d721855a1625bc748322ea74591753c4d9238cc7d3f090c35d9d61deae30d1f1529b152cb4b8b322d6e21a0cd9acce2ef58c899895ccd2a86bd4598b38dc066f0b)))
(br 80
(br 145
(br 117
(k 7 11 0x254929365892125a92a04a95bbdc23ab111d51adddf0b1de30d2a2b552053cfd86a98e84b93653ae44759695b0c8b94eb790bfc5c91795845b0e3a568a326c4da2c1168324e9f94a42b912e53b0cb77a89f10646d3e8eac48eadc5bab5df0d)
(br 123
(k 6 9 0x20dfe484c783a26f31fe7783ebbcb10fac72a626a323a476022a52183925858b12dc56b1c76aa6269b22631e0e484c74d84dc4c83a272147552c3)
(br 133
(k 6 9 0x3bd275ca5c3b9de54877ccd2e20ecd23ab145a6c3bd624947d2a56ea30f524acd51819e3b4f45acc1dc9fa363bcdc86921436370745867519211030d2a52ec3)
(br 131
(k 7 10 0x334c324490bcc59c9c2153e5488526c26c778eaa5161db1d15a769218ea9480853a148b8eae442916c309f4290145b35671b11622d0159899202b34d848c6c42a4e4046f66acc2369f2d8754daa586c7)
(k 7 11 0x3f91665ae415a4fc6c8b59b344193e2648d9f4ed56a3a9b04b916b9658cd2b493a6d670112759823b1b49d4a4959ab309b49d2e4fd1b45ae602f308ca3453aa44d98ea5952b718e4f52d43502b15188ea429723a8b1deb104aa32ef5191653b1de622c49cfe45ae4b76584ba049512d434ea1bc939d63a4b851b2d2b33aa450d194188c99d176591b25d368b11d4d88ea031b53b1d86ff)))))
(br 140
(br 127
(k 7 12 0xa716256bbd0b05bbbc952a54614e5b23a5688d1f6726f2420fb4b4ee728326d8f131464596e4748ba0d5ecb1465b95e28cb72be561470d2a63a2a449bbd5a22eaf21a8bac506eb1165496222c93a363e9174124293a36a763bcc106eb57820e72af25d0225c41abd2a10b4ae7ea59d68313790bcd1622ca5a0c3ce961f4f38da9d8e1968992d434eb3919b2b12d2abcc539124b5264b53f45c7552c3)
(k 7 11 0x2c4c32de2f0d23a3363616f1775bbc49d664e4a3d2d2763bcc30d2a0c39ba0d162726745d6619a998b79cc35d607d51c4d1d0c228cde47516cd09d22d2e28d6eeb77822ddeb1242af116b3242c379c2c6388b85889a6ca2abc3b51557a4ea51175693ecd475662bcc77988da2c3ce424761aaf1e68eb1d8707))
(br 155
(br 133
(k 7 11 0x9521a57bac5c95e8b08ea4ab97b96e1eeb94b91d20c41cad5ecb09520281578810ad75bbd6220ca95ba8c99a7e519165791b12e4750145a9480a062e3dc7ba5c809068b0f541d06af8690d0de578774b9164d50f1d54b0c15aa58d88dc741bd02cd518c3202cd2371d4590d03791749a28ff1d20e56c055eb3)
(br 117
(k 6 10 0x22e95152f7029d6e32c7729d86a98ebfc5ac45b0dea7784195aef8b8a916e56bbe3a30c51899a4d725b986752565796261a0c58ab5ff0d)
(br 121
(k 6 8 0x116ef19625c8b61aa451921186a97b854c7461bd58f13024d8f2708b54bde3a19a61b1c7fa3a8b90c1c938972368b5c89728c90a2cc761845c7445b3477c6c294cd3fc9d6701)
(br 101
(k 5 8 0x2cc2e4af30e1af705191657cae1a2868b15e0eaa32bc8b61aa63aff)
(k 7 12 0x2c63aef0a963835adc952a5ff131726688bab60215293abc57cac27d9a76842885a48ef909534145c86952ed8ec6e0eb30a98d90d0df2123645d0c4552146d3ea905b1ad3f275792908366c8490a2a8d23b271224f8938eaa58e1532b152a3083296772a656af13386a3a26a8390a2dfe2770d08b8698e47553070af28e1a6391d54c4deec3)))))
(br 127
(k 7 11 0x31c95c5c15f2b4a89513666883a5cd58f130cb778a5937133ccc36388987f79986c71725bbbe923ccc30ca1fceacb54c747a99a4d8b70ea41ae4cd7599612e5309741a55870d1de3cd162dc89996af11346936c31163fae69610679a34899fcef66877bac77cad2e1371323acb05192e7595b0c41d1366bcd5321)
(br 131
(k 7 11 0x76bbcc70ad5789b639173b65617317121499212a4df1d1deed8dacc4ad16256cd50d5e22a66a2cc74d90d1228eb1d2b9390d48517256ed47552c32268e94b93847692409135492aaf958548811bd9aaf909de2bccd05b1bd52c3186484ef66a2d8ef3)
(k 7 11 0x24eb30c31be722046f66a4e24e6f29cc3a5b1c45d2aeb24e2de2e2269b0ad46d66cd1964dae42de2eeb77c342e5964cc7796f1775841b2d8607aadd398ba040ce9320d721da9aa0cf357a544d8911da9b28d6eef1171bd462358616f1d4db1c659da136754863a06b639966f3b443a42c379aa626f7))))))
(br 140
(br 75
(br 133
(k 7 11 0x10925423ef3618bb7595a7717a2ec40abc7a9d6b10811855ec34aa0c848bb7a85ec25fe21a8bac5d6295868f1522f5064cd2a4ae4a9b152cb2568e8eb23b334e9525e8a53fc9b08b9ca3aeb58875c5c58ccd5aef)
(k 7 11 0x15a22d622b4968ad99ac5ea09d2b64286c8c4e96256c5e12eb13642506146ed4a88312a9b9188e9769b0a98ea9c26d7a20495529532b61815e834a952c311e4a94e3bca1a2d06b1057b0d2abb12a548b177ab5d6ff13714f275ea6a1865ec7c5d8bd45cde4215e52952c3958ad2f4b17789d27c53841ab656c725e2ec8b1f4c39b83e9868f1fe579868324a9b95af612f3))
(br 65
(br 117
(k 6 8 0x4551666a9445d964e861a04614aabc3fd2abb0c2ad09bc247fa9e1a28c9d22c45a9dde13f0912a4fd2c26ea37fce62eb1)
(br 93
(k 6 8 0x2541da951daad13745a964231c26d0258af612ff2122bc4ab35099989b18695212ad0cd45a964307)
(br 99
(k 6 10 0x52c1029d5395a9b898af222bd61c1c45ca79d91713aa7a585693aa74d92b29d86ff28e44c8acac58cde120e70926690abcc3838968a784dbc13b3b53ce43b55a13b2153d2dfef3)
(k 7 12 0x1665b9e62dcb17781b4ed5299ab330c5897af38384ed4a2dd3661c2c2c5964e4cd61bfe7e8b10222d4b5885e8b18e89fadd17898bd2dd9b0b779091deb1212bd798459deb127e52e2e52e12bd7fa8c908568712053a4ad2d662f499a558619a8baf44ab0c4854a4e92acb7f886cdc84cfd173fc55667078587710929d0256cd49e883d2e9a3fdda3b4712053a1855b2123e7f9331172183af5e6af))))
(br 121
(k 7 10 0xed52c84ef0a77faa44ad021968b11e6594e4aa064215ecb242a754b0c11681538ff30d5215eed29c90a364d61229d5e6156b1c26e4e30e168982054645a9c5494e57b0dfe4d449d364b53553a0612bd)
(k 7 12 0x28c858bd1d65189b45adc47857c6c8db0ceb538a9152c30ee4aabd96677fce4205464584d902ff5e8cb116a518e45a6c899dea35b851c2c65986ff5487fa6c29b4130dfecb57cac425d631c91c9c5497a86a431b83a7c2bd3618e31e4221c53c8636ff42d462a5d6ad))))
(br 75
(br 145
(br 119
(k 7 11 0x5b1ac5ca2c93a6c5cc04568ad2672f0f75ea8c3de4a4e4912b51d99add370b13621b333b44fe034f0468db0145a6676a6c80c9d72cb2aa8e95a08b5889b5bc75fe136b1122b72e44cab61608b5ca7c58c748b9113cab61aeb)
(br 133
(k 7 13 0x53ceb5d8a9256b9619dc399097f90d2131f7589561a0c1012756e474cd5ca2c2756e23573090cd4ab0e422572523ac3549334949fb0c2ed015c9628b86933257214744ae4af718693c048e840d253f8f92f4d53f808659590146c257a9b1724a952cb)
(k 7 10 0xa9256b920ca70a91d4a58e92117b0980a6c23f352dd0621a848b790d3c96a131f4daec4dbdc2a454ae45ea6ca77f92518ea78092b116a7172cb028b519fcad7a9b84bcc08b4d845aa54f1d7f82e65ab15444d94f2104d94f2d588bb2dc37ae4ad90bd61a29c2c61a5ea6c2569b5e8712c61b510bb5ea1a176bd9591743596b71724dd06256bd4d88b2f54e21ab965cd612eb)))
(br 121
(k 5 8 0x54a3c8326c63916a717aef4544d465c9e6e2345ea6e5709)
(br 117
(k 7 10 0x56cce428b8ad77c4447e423dd6207f2ddeab18b9333be230d09b97a5617a9b8f87f0b12e656632de2f09098c75115e88ecdd1f16f2b908b915a8d1067f2de2e10653af41d536b11434194e3bab44688340ae4308cd40962958691115ab711156ae5deff)
(k 6 9 0x4450d4d8b709188a3aa90ef88a1a8ba56b965bdc23e835b84ac850d47d3612a5ccd44255ab70b1a49724aa6e5611d20e96a70b990a868fa6c106af4a972548a912ab94dcad86ff))))
(br 97
(k 6 11 0x1012029b090b352783a7c83845c85ee424f741d3eb90809dcf741c2160e65c5d1626b014a84863693c1d3ea521a3dd724ad0d6592183aa44054626d8e334a9096a129b1231baab1e0e434f5425d6a7)
(br 101
(k 4 5 0x26c9f0a97fa2e8b1013fd16435d6b7)
(br 92
(k 7 10 0x5491522aed4253e5387ba0e9f1528aa9d16f320e9394142477bb5ee4ad3924483c044cd2183a2af345a6c2a516435094ac84c4c2b61aef499094f89110d5b9ee8b0a62f52b97c253608590c3442c254eeb)
(k 7 14 0x14ea307bc4c48c248dbfd462431324536ad0cd14f0112653c25e606990a02ff202cd042d1334c85017f84198612ad1012b5fea7518a7a572127c849262431742546ad15a868f32b612a775829e26ff42c9899b071fe758a393c349a8f340c24458993dc7991b77a9d47014daf41dea317af70f784b1c262ef99a122128a99a832450145c2d363bc898752b515435de9b12256a9dd6b7)))))))))))))
(br 118
(br 125
(br 97
(br 141
(br 149
(k 6 9 0x2545c99c142549c454acccf471523f9a737136548cf070de05f46ae5362e53e33466a555610a4aaac2ad2a6f23552c7)
(br 154
(k 7 11 0xc748976ab1375d922af08d539195988926c5d8b348c652acd042a9c9b7993e27c9b5daf423e7fb1d36b92a2688b09a2fdaa8bd1b4409a285254448f731d363f5a275a08751a295968950ea910ea48b363229cb946aa4548770ceb1acc339eed148847eb3154f829d526699c1deaeaf7984f99c9b9dd76a1)
(br 144
(k 6 7 0x2947514a988a5a2a7c479360ef375083b9a33731d2abb12551552335421dd3723269a9d4a594a94b52af3)
(br 159
(k 7 10 0x334fd214af1fc4f976bd1113f88a8eaa515650aec4aabcee294a133b442e53e4e51521408b1923522cd538cd2248a9fb4f4645595ed14ab1c2256609cd3cde9512ab363879a8449542b3438a2aab1322b372228ca541e6a1a0c94ee22a8ca4a910c62da7d4ea9)
(k 6 10 0x26c8cbcc8ca7c1dd36bb06d2ec7e8da67a38712560e2a450accaf1453892a9f7bb444785ea7cab2a4e2122cd53865454755c88cce52912268cb4378f7314a891304ac9b44fc7e4ac7)))))
(br 138
(br 99
(k 6 12 0x26aa7232539569695e25aab10648abda29526a7e8754d833a451ab915e09bb44ea4ad542452b199f9113465a255a6122a7102b946aa429d0a26c4dae51ac1)
(k 7 12 0x12b1a2549731f17254cdc529422e4a14f8fd688a129cab2e5533f020552f3a993e3460e344a92cc2866a9f9b85094e812ac27d1a20553379fabc1e5355c93526d421074dd2240cad212852a2144dd5695136a1688b912aab28e2be6e83a8552bb26e23ca760847c7ca29eb375092125651e523d66ea14a8a394e9ba0552d3))
(br 123
(k 6 10 0xaf1a25eca44a94a335eb2314a2cca948921344a2c8d2f4fc44508a531d1a4d952345fa2a6221394ab1e33071225e86754892aa41fd9633ace8f13)
(br 144
(k 7 10 0x5296654cdc54bfc2248154cfc9f8a97fabc2849523e7e1ea950a93ba8450bcc8f9baec4d8cd18e85548a9176cd4a8af2ec4d9e4d352c443cd5e254a56997634cbb47811e3ba55773f5585094a834fc255e6af2edfe09f8f88327cbb9fa558f19)
(k 7 10 0x14e4d952c715e152af799a6344a95dc4c256a1b1d2a1074ab1d36176639545c85d1bd8e2ed5695549a7111fe2545720e7e2f4d11fe256733f578a92f447a55762a5a62a495902335222a4bb15f314eda29563c6417753688952f4a52a67e27e8fa558e51c68cfc48abcd31a2bb8991f2ec8f89b27c9ca5a9591b1e0efd)))))
(br 122
(br 140
(br 99
(k 7 9 0x38aacb32ec14e4dd4d562ac7b59a4423481418813d890a7287d0c4a90333558489a4276831ea05669d045eca833489a87990a0c0e6891e642a728823642831435793634c734fa54c207322d4c43d334a8954d47b915067b23522ad)
(br 89
(k 7 10 0xf70f3dd569115e454f72ee520fecd55a8499a2a3dd5622cf734c7ba451e19c6d0f47ba1e8b9cc6995e13f3f33c5502a50834892a3dc4aaec41a451e1ee9155ab40f63ccbf34c82699083997423c7b699a5221d44a696669ed42136f74fc2bcf626caf13657d4e723d1397b93b8790f8b9cd029d)
(k 6 11 0xab3fc46d4c8b1e68127e428babc97a1e8b8a1c3d3f34d3e07fa76938bc3c4b9a69f5095abf14a3fc27eff50d04a3d4d2a2ac8f2953ebb)))
(br 105
(k 6 8 0x7b4ea4ab31829b846ce53b2107b599822344d8e74156b1c2929d13b2d25a7bca4569772159c4c5098212a5f95b2990881252a159846ab58f15)
(br 154
(k 6 8 0x15ead12e334b92cd8e57cb4578cd0c6a159820d1ac756bdc1e6953455e22eaf06750953488510fea156bdd664dca3acc5089bc852d4ab457713)
(br 77
(k 7 13 0x7bae4bb177151fe5d8f725a7ba7d730f22a3de262045ccae1eb30f7898af29c5f8f759a74a1a76ab3fe1f210bba385fa74ab157154b61e51c97a5cf712d879eeb31febb89b441833b47c2b583478a83d92b1513dd4e832525659851a9a77210b93d9832d09d254af2ec4ab44a08e629ae4c19682ad3a2057260d064a274c12b53b90d0e1ec7)
(br 70
(k 6 9 0x10f45444c2aebf0f578a1c3d7f212622be2a0e69f2b4af9084fafc2465ab924287abea31721ed108ab3506117a8cb458523155c91521e8ba2a1864283569211072d0cd1ce863465b0f12a56c5556c7)
(k 7 11 0xf29f0d144d763441ce2f218783ca558eab1ee253174589f5d8bb90a845c89f5d82ae1f414bc87a7e422acbf2268aa1eaf15641d1394aeda227c4fae4bf242ab12187850c553eaf8b815e834fc541e53e55c5d8e1a21414aaecad90c4c25696978c74f8ad90850accb90f6ab252ad2c69f7bc5c4f89d5992a2ada21664f92ab9928a12b41a5669d90c3ea27f))))))
(br 127
(br 144
(br 82
(k 6 9 0xa24b9520a779a2c9fa5e32bd09729d3622c7325ddec119a43cad19a8344c65bce3254abc44d2e247578c95259489d05debb)
(br 154
(k 5 9 0xa917af30671e48726d8e1555ead0ad2f44d95aa989a62bb152578af7982ae329508a2ba8576cd)
(k 7 13 0x2820a2ad2a8a7136ad3483daa4a0bbc9b10f53863d05522a4ef31c639455a5515b3114e2ed42cd0bd5385e98e9b22e9dbbd5a69b2a14b2826d5a54b1c4d840bce3246952af2a8f309b63ab443d39a98477991a4dabc11cef56936bb34846a32ab2f4419e68cabc77a32bb66a54578ef075a0aa57618e2b54e9b1761a49356bbc2b54e0ab63a14639d6823daa63745)))
(br 140
(k 6 11 0x2f43cd2aaf14e4ab1c286a6bb15351d0721d7615e9b1e68b2ed7a2b45699b350ab2ee462ede69563c6c568bd3a8398cd2bc68922ad418a979b1c409a2bd2824b6a6bb4a868af54b0f)
(k 7 9 0x6391b43e569b0ad3ccbb8dbbc4a8d131d3618f1b45e8646e6a267130f363c6dde7b1362369b5d90f21e8da6da214e56a140f70f46d36956382558f1b77d042e66a7789563913998a514aef31c52b44951395ccd63645cc71565fb461e8d)))
(br 137
(br 93
(br 151
(k 6 10 0xe2952cc549668f0969fd67370bd4d92a1d493568b33bd4a254ad1dea53c84519a3ea04751dea5509dc9f89b1e53f5e8fd1728dcd48ccfcd35985995a6568a1c569534d87ed1496cd5a21c5de97)
(br 160
(k 7 9 0x4fc90bbc11ea99fa1c55a1e0d2d13bc5288134c852e43d9c2d89511b4d8a52ad2a772288f08cd4d358d99d6626cad294bd12ad128a4d636a943d1c2b495296426984793556af4d17e91b44452c855337)
(k 7 9 0x599a33f3bc7789ba65e7350b33467f23119599374a5239089b0991faad2566f65689290cf47779a44fc94a5a34bbd2e2a42465afd9b84199c488ef5291b4d9dc9284abbc68bf662948a511eb38c9a68f53)))
(br 89
(br 135
(k 7 10 0xcf2d4a49493b908a9c6c9dbce32690a94392512654c850a2523364a857992d2372112a5290b2913f8cc94cf41232929219d92d19b211424e9524659a5cc968213a48c64d324a26c914a89b34d0af7949ec34e5209d9fd56324664b2f)
(br 123
(k 7 11 0x504549ed372515266c646893514a4ec651e3d8950cea50ce3da76aa8313faa8464ef92d1d1710b2910a668a9336ef353d855663194b48cca45491966cd6a6910ce3b8753989d1cc509fc488e7532b9454a44294532c844cd3faac64d2484a88eb3110aaaa8b292aa2a4918c92950cd4f6ad)
(k 7 10 0x13f548f35394115279c841cd5b359b91922a9291514a54523258ccfc3f9414647f548a1232a9334cf35a3c6c3da6e26e8bd4c9acbd224bc1cd157e953371fb175693f79abc13a153358da2a75a389fd5426b779f89d26b1ba3a2e7b08caa6ab2f4883bd1c3bcdc90c5d5ad3)))
(br 94
(k 7 10 0x136ad14ef30fd4650621c7707939a9d26237414bc4bd4e3bd4c539cd370f15a1ed0f06590ab536f71362a4194ee9b5684da9de607b4e9dc87a7ea72829acdd1741abc21e9fc64296a6fd1e6ef11e778b925b3728e8f7e9a5065acf312d87d4c3cdde3ce4228f4b25b0fa99a52f4d8334c71914741a1e56bf456bbc3aaa44b521a587599890a5296d4e1e2b5477ba6cf697)
(k 7 11 0xa088326ea67995a8b9211213d93f4bbcd5268abc92890ab47ba2a90879a5c56bdd4a9b1024fd4a8d84855aa569a9c48a362b439a9492a45eeab7783d936499562b55f450837b8f7a289326c9790a94499365790f0ada99a47b4bc55a2c11fa15a957b91521e4fde6532b42b52e9b54826aad53c6c7991512997ccd5a970915593612b2956bdddeb9))))
(br 102
(br 93
(k 7 13 0x28450a562b351371126a7e9372304a8af50cd4fd26c25a574ad1b4dbbe2a87815d2a2558f4f8cd4c9095e12b19599a4528ab4a84ac849b888c71a48d98e5598453d478da94a18c89b3f61f41095908af23c9b5e919778fd12b192fc8ca85672f)
(br 89
(br 135
(k 6 10 0x494979c4928c790db49793f4ac4a8ab52c8454d2b58ccf25a091515f253daa4aa9561ed8f1913b3da5e1032546e82fd)
(br 141
(k 7 11 0x1023da6c42916ab2821524ad3c40abea653d195582faa5199599ca389ba984ad3c2569f191ee9b5581c6aa9d329d4338712ba321fb174d5193d8a2919aacbc7ea3353329154643dcf73550a44549de4d8ca4d542f3)
(k 7 10 0x778a8cacb1a45ee90881245fb171214e9222452a18f2b4d890a7ef34ad53111070ef3289d90ef350cfd160fd32a542065aa90ab196a69163869294a9204a157c540df399da66095a7d4dee22e53cecaf15f33048d569ef74e93312a0f695a7bdd561ec92a741a4ce41a541444197556114953da458f19)))
(br 99
(br 85
(k 7 10 0x234992443f5553a915489114861e71088a82812161e54d23250466674726617ec70f3d9114544ec3e86831193890f4c91922a8d48a9c3b8399d491a788ad543daa441a365645450657112a6446664452108a3ad06870f4d94f50430871246a6570b248a66419ec38a363295)
(k 7 12 0x20e2c72587a0c20e222354e2043a9035321f4108d9c62a8d01e6573388a2a51e364552d4961e7b4dae48aa1e41d1e2233343d36a909924a7b878872044652a69092a430f4d9ec8ca2a8d41841a55e6af))
(br 94
(k 6 9 0x232f746c2fd5225d1b3dd26232f725d372b20e4b95e830a915e8da6e22f30fd1faaf232a7418fd444549fa8cced2646cb9039c968225ca790d4d370f)
(k 7 12 0x8b9eeab95a2cef22a7b89d26c999eeab9584da743be667b9cc999eeab3a89d2c6998e6ab87aa47b92e558973dd3612e46d247e91a9503f5ee87d2502930286373595a2e2e25621ea18baa2a0c94a48489028db0c541ee5aa0c455246c284a745833c6d2607b2352f3346d371577ae44a9174984649b24d2b2112a2049549c5e1e464a9c3d061369524a4d91b4a9155caa5e6af)))))
(br 92
(br 138
(br 152
(k 7 9 0x4d48d0af8ba544b43d9952a52acc1ecfa1ed2a26cea106ad0e29b46b1c31d1a2ec914a84da544d9e695a943389b489e68d4582baac9b3abbc3a9113be5a1de45294779d4f23bd3f22d472366395eb19df1711648cd51a9f)
(br 167
(k 7 12 0x9588d5089b88a548b88122e7b122126673cd028db0a22a922e438ce3f865c8c50ccd2e15c975dbbc1fcbb4452a19cbb2bea6b3096cdd234ad3f5d93511b17578515de949e419d2260a3441d1794a86369f152488b34a8c14b8970ea2b4f69b32860a6d1ac7)
(k 7 12 0x13f3a9ec19d023aacc4cd36329374cd761e433a065607b4bcacfa5dd533a9351d4a956bbc5495a2369b3ab1c1dea13e8a125679528339078da84793aa7c12a46abc9a9fa4d487d253946a2e2e26d665484dc4456936c109b60a358f3b)))
(br 136
(k 7 11 0x31c4faf4a784b69ebb25e5629e952baa5d0e2e1d44fa544e8834fd0d8e7f0f29683dcb4ca20ebb0755db1c9795a6c24a91a5f3f4aeaa17e48e9f3f29f2ba08551073da549793e3d9d65aa912e25695152756389ba5e7505594e9e4da557650421cc7a8a63550ea2ecdb2d0e618e815d831d375f54d16362a4911314da7c514e649ab5eeef)
(k 6 10 0xf746ca50a55998e0c29b5ed149694a9ac5c23495a6d2b0f12b1ee87afe2f2518e9185db1c98cfc2b4bb948bb98bbc2ee63358d85994b294b61e4b52515b3512296939528af9ad3e2efd)))
(br 87
(br 162
(k 6 9 0x2a44de6abb09b3f6530718e2eccb20da2484d10832a88332af53627eb312156b1da624a53cfc7995b2154c4420cbb27da20d234ccab3152d15289bb449bacc9f1069b8919db1d5b15)
(br 157
(br 99
(k 6 10 0x56c641e6bd2b633351534888ca767279c944188cd4d220d141d0c23507070e62355267878732ccd311a83568909218cc3c8cc1de695152106d14a8c1468731068714e7b1363049141a355b15)
(k 7 10 0x232a51e69515610646b2d02107192352b172a43f49b8a89b9ee8ba0d96d114e1cd2a4d8931cd5a2748b9cc4a60e9b11739bf50612a4dc644da75e6bd20e3f62e25439a96320cea58a87ea2a91065908658aab4699527ea2b0f9b8d327f19095294e70f45439a2b07949114643491940a547e87320e32a513f8c9398bc953ab3))
(k 7 14 0x275a25ec651123621c6f25f210ada99e6c72f44f89f9a6829786f174aa9a6a6d18c88c91af78b8c72664cd6679c649b88a5445d1a22eb3698b32f45593b2106939a72d18c9faa51ee2b4f78b81dc874dd2abb8dcd48889cb4e2f250a5598a9a549b97c5286954d2a8b688d38b8992344f906952b58f15)))
(br 82
(br 157
(k 7 9 0xa7878fd14ed38b95f0ff43689dec12327e89b7b8731fa54a4c45a6e1ebd1170cf1954a2a3bd0799890aa497a82fd22a5489099ce71987854c849c8e62726754c64584ad90c5c4289d4dd5246529484e70f067a9c55a6b3)
(k 7 12 0x22f3f3dc90c6c8a83ca9e2ed34f84f9cc8dc5c4794e4dc55de45c32c55a2c10e6464fd459193f52ebd0ef3f4839159fc651604dd4e2a8b07a8a9fc85232779ce3614b488fe3d041c45de7e852d06d122ea9a463273282857b8aec441e91b39c644dcd31522a244e642c5da6b32224cd3f8c82566eef2a6b326e9f8aa423bc871a6244cab348636bb))
(k 7 11 0xeac70e68a90ab318ebb2228a97695222a18d15f83a8911c52b1918e7bc441d46f4ac1d669d13e5da0e0a19c58e8d8ab04465153dd1f41d8e2a245676c7538d33dc8daec8ca2a4551bac915232f72ca8ac1e86c74aab44b91941d760691c52b1926696c1d8e3cc9f1ccc70ef32aee36bd)))))))))
(br 105
(br 123
(br 89
(br 137
(k 7 11 0xa1254a50d2529369d03fa6c3da455a6115a528409563f2dc2b495559027b488122b73faac9b1ea489ed3b4b22e9088922e9aa455a0b2ab28ea1a6c5b94752496c5cf74b4e9cc2ac7b5687b474ca1232913a55c754211e5594495a049d0abaca8633a86828514a485254b456cd49aa4a96a44f629537a089d4dc4dc363aa9)
(k 7 13 0x11114b22f5d88a94215422ac31d1154a6b5b52d2b488929de0f6a186ccc6393a7e8fd77c8c50cad3610b5b2ac9b52d2b52c740f75b26d3a4849d6383dccd562755313ac795840a744d93310b2b2fa861af5091a58874289b136479124c9cc852562ac7ba590a9aa455a0be41cac99bbc1172bb7cdd4b09))
(br 95
(k 6 8 0x12b23b3b86a841cdde4fab44090f13f0d5091d0758ec35529b01cd169d8784dccc50cee1af521a11d9dc3552c3)
(br 97
(k 4 6 0x11d1534386a6c09b8eaac4dc355313)
(k 7 11 0xa63da6c3bd36a91de1de7384890a122ae1f2b7a890c3499a46186570912290c3c48ddf114dab46390d4784854a8f43626b7017e1af54255a04fb1e123d61b2b4184fcac26ef595c351e0ab84cac9592b87b1c12599b1e3a27e8627c8120d2543e570d4d846a3aab10f4da06264344ac81518915588d435294855b132664364e959174ad562ac24f3795a3c2ae569b5282973555c5d270d32156c25dec1))))
(br 121
(k 7 12 0x27d4b2123e2966e23e7e23cc395aa42bd5ac723a5689b2949b89b9ce4ead5dbbc14ea5137272869bc744e8bb9bbd64223a5788b4edeaa763c3c284a59b8a70a7608855dcdc9b9832b4f88d883237592927d9b8185ea48a3c182488c36f9b89193a0e56ad6387d24493840c9d1b14b375091b0fe478774989339cdd5abb15a4da2a204c79593714ec7938a327c21e6aa10571b64e9b10aa78db05df09)
(br 119
(br 132
(br 96
(k 7 11 0x48cd44fc551a3aa8c244854daac27d0aa70919a8878a9153e9495050a46c8f2aceaa10e63a8d22856907593d54f64f89bc541574b46d3b399594dcd51a4d41a4e68504bc4d1b399d682ad15627d361ce7626d37938a2d04a2cbe2615aab8b890a3c8baac5584592e655084747cde5645c4fcdc4f9772121e36a5)
(k 7 12 0x11b26c8da448ea1495afc46c93a5f0d4d8572450a2ee8127697c34fabb28e979372ae2e2aa50a7c9ec76362051b26eb308197a3633a8576a521a4ece61cc4b94248c9c498731f469479114b935489644ae8e1411a5271b9b9dd762366710a3f8e73710a4d52317598734444d5366128a4ed519aa458ead))
(k 7 11 0x142bf2aa4fb04889421ed82ad25e2b93ebb1665f89b1664dc6d215482a4511e68b1b4855a46cbf0bb8da4e9b50c744d95a234348faad608a108197a6d77130bb8d856c6d17304bb5289ca442329159a948d93b48ab63a4742462e9d11948ab4558914d822a44a5538235233556b043048ca455a52aee26fd))
(br 122
(br 99
(k 6 10 0x428a63d95e9b29c40acc53b045593628250642245667b121244e6ab0c26091d4890d3ca429ba1848acca7121a1aaa3ca6e76122ab20c48acc3ca6e56ad)
(k 7 9 0xab156bb2dc5397e2fc4aaee6e29c9f2555649cb715d1cd16bf4ec843b94e4848110aa12455644d2b25ea7089246722272139add3ab30695989b1673b5f8e24ecb340827479348a3215687710a8727642a9c9b93b53afcb724e15c7b9d9598eaed420a2a1156545424bd4e851559ca744d89b0f2694fab5830d))
(k 7 9 0x232814bc40d054ab309ba45663058f1d14a21522276931315a136ad638915990d31c4ed373990d2ed42b33a826cbb5088726d4960c342050d50acd0a2ec53c5c95a7c539134ad5644ca78d95923646ce7179bacd4b09)))))
(br 135
(br 121
(br 89
(k 7 11 0x18e578b75b0be89863c655f4b116274fe294912e4c75b8af244a513a52c86333b09189a3a6689da95092322456f1d3366e25e4be76a54244dbd41fca99b89ba9b350242468c4c89a6c92aa5198d8f52bc50d254da1457aa43da42cd4e845a6cb724aa91525bcfd72a1)
(br 99
(k 7 10 0xb711a4fae452e3a485ea23a90bd64e9dab40d7274f8955788b24d6e15e7b1155ca2d1a03dc9d3eb90e652e4e9dab42b62a49dea4aabd070703d6327bad88cbfd272143da32f53c8ff1ea0f5609ae9641cf53dc9c3d55a5ec650624495277150f645bd51aa7)
(br 104
(k 7 10 0x52c4c529ea9f24ea72527a89d2054a9b08b5288ca9dfe274ff1fe974daf42d92e2965214b533988ebd42da95fe4648d0419954b1d08d39bd48e94a53bfd1629489a86ff4dadc8e9ea25c928fa7aa86262cea99293bc4d36bb)
(k 7 11 0x1424b8775dc4c27c954d8ad29c13b4345a6d820792354e8b5b84b52e17c529dd429524e0ee4ba56269b5dc84838b93fc5dc4cee14a5c885849fe8b5383dc4c1ff1945a9c4852d494cd2e63e12d496a74189a6d2e0a553a749d90945cdc0a58cd9642ff24ab9172227217f840c652d12744e832525a3194a282734b62721a9a6d06bd))))
(br 93
(br 131
(br 80
(k 6 9 0x4dca48aae45c84fae62a27c818488526cb794cac4a51b5792907d94c562612b296b93746e3a475ead110a0ea42c2491c75364549557972475eb0d)
(k 7 11 0x1290a55cacca08cd2a31394896a544ad05732b11d25642ca55a244af4a85bcb532d11199d88c96e91568cd4251d4c89d8e2505eb332128ec8d36c70993d8998ec34334a5948a8a4e2e536951729f9584a95d48ab45255a5c92a7aa6d8e11d3d536c1868a8ab4950fe5790d31d6e992468e9ea9f689e427d72345325690d2e552bf))
(k 7 13 0x68adc12679638791c56e12d4ac9c4252d9389525e32530ad63895939ec5694248aca264ad285ea52add072b04bb4451e327ea54a93da3626ca93456f1305ca6e1a0754da85a221d52bf121345424353611d68a64ad284a55b88dc755225675226a58c8b925a28240a0ea6bd11d9b9fe2b4955589925c4aaae2625636d17e8750a15997a858487f95648e42952cc508a17f89555b449189556c35ead7))
(br 89
(br 107
(br 80
(k 7 10 0x5496c2a6568d9dc38a4a9b14a8b09b9488dd05192324dca5ee10aab7a88c96f41849149d9561524dd4e462a6371d07f2756e27694d2e3220445aac279254299a9d16eb99592524a8550c92a6c4969666c66367b)
(k 7 10 0x14b28294a967b0fe5ba324b44ec75fb3b276a1c8c4295a24a65215322050d548928e29b2aa92cad3abf2125464a9481d48333a465a2a49d1131c48333a46320fd52a2c449029d081528fd3a92aa91fa85a089d4a53b0957ea868c89ebf5434cc6c489134e972276924ccacf622c4da144d89b68839a72d138a745288b3a911092bdca34142aa63aab))
(br 131
(k 7 10 0xaf2823463a3f6474b23a9491da4929466a61fcfd91cec4ecfe116a52456f2b14984949669ea13acd95afc476969d92943452ae5360f71516e4dca4578a55c8752153b1d23a1fe764a4f6d1899094a49d22a94a944a494a76269b1024ea52cd14a26c3faddea4bc9f8aae6564ac8ec3636a1)
(k 7 12 0x10915292c744dbd4504a194a32294b919a52c6452adc9b848284bf192824894241adc5c9569b7acac4654226d3721a1d48554a863b1b2865b89104fa590a66a74f64a44ad1b3396f4116e4d89b8dc744364a4b457d4c578754d90a66c6e8254d1b4363a33485949ed4219a9d23aa9282851218e9fc8ca5a948858e8cd1fa8510a4aaa682670774d8952859a4fd227b23a1d4a50ea9da0add5713)))
(br 85
(k 7 12 0x23222ea7a18c712a4a52d5c9de56ff12a22c8d254468e6a95cb5c4d866aa57e152bf29ca1b1c6390da18b9106c795921424b9334f55fa345f90d34453b1e871d7f868a6c868f568a3447572a96bc8c5c89d2148d6087b2350209b5461ab94a89526cb722a2548d3dd0d3b9364951595ae5523d43a92b7a8236429494b4fe3aff52adda313)
(k 6 10 0x1eeb91155caa4234548a93b9d5421dc95a896e11aaf133a8a92a19dd830d1ea528a514152c95ee2950d090a5d4a4adeaff5bb44a985793b53a09192ca5bc852d7f83dca44b47d94d0496bfd2ebd)))))
(br 95
(br 123
(br 101
(k 6 10 0x173170a193c34608f52124cd2786d553a13349eab0d5ca0c0d21a2f546c35174e88d45d733913a4ccb928516242509733377c7447632284a0a761216e9d2844251940a8dfe075aac35732b)
(br 97
(k 6 9 0x1032310d3aa8c9f21ab91a2166d727e123460e09b4b90a754ee1aa11562ab0d3a90d4449b08586a22ab6b890a6eff4363a173273fc5c88b26dfe445571d91842c44928ea9bc3676a9)
(k 7 9 0x2e51b1717266838a15116b888a15369f3bc5c9116683a90aff14142c463aa913a7a88ea2cab668992a48c952ab6b9450fe42925a0b5c9f085558aaa8aef5253b1d4d81c53a42c2427485848a94de1ad709d84b3656b3)))
(br 127
(br 93
(k 7 9 0x1aea1142136a140c3435c91a6c48d37271373350b442431d1470941c41d2614260a0547279594110a56c841d6ab0d15a50c7666ef03ecb5460a0a147545a5b1d9987d083a2e3a7521a20e8b8ea1646a9)
(k 7 11 0x2728d0ce9bc7417e2e2128d11aa96ba8c4b9274cda22671d12199b5d161428b5c8137333a87195a8d7a1216ba8d2b13695c9c4588526e459d61a256674b419c75ab838a14756ba6e8b8eccd52c313a060d2ceb1712786a2e81075a581b9d64e1032733bbd46cb))
(br 131
(k 7 10 0x524408ef5253b4b0835259a1c5af2b1493bd366b84dcacd745ccc27d521d4b91196ba844548533881434b93a881434b96baa5160f546b444ce1aa91024290d3aaf546c30a93d5a24241ed42cd0938aae5de55519869091ae49dead111d27e4e216130d91828502ef1094354254a6c22ad15095a54b5c424205df1550b343290d3a89b0f649a1aa10f6a91269f8aae656bb)
(k 6 10 0x7d5cc55171175cb2c939155c99a32e3b2317213a509351424ed557327658b909f25d732791c345d82861a4089320572bb998a2aaa9d09d99ae40813ea84ad9b95624e935caee5709))))
(br 85
(br 123
(br 137
(br 84
(k 7 10 0x3d8cda0acc66a92c324ab9040c652152846a8319668a0c95732b0a8cae5a49491a23554d6329107708121682675992d283255c9192247761b5c27e9adc6324945c9864d9d461a154248d2d908a52aa7521622234a51361124d9ed66126b75c9d4508a161a16831d)
(br 119
(k 6 11 0x1ec73056d2cf653ce69123c4881ee96914753a26a9b2455a4754a7f0ad4b8ad3989ad2d22282970b34b52adc5291a106a5a0b042b91a8e8d71d44bc76822565ab9)
(k 7 12 0x4d430d0a9aa343f5198ba045792b234fd5c8d761a5426d4252d4a2964da855a25415a4a9ec9e4d4a522e1766aad3fd2c96a6a734889b0a10f6911224d9c49f4b1177e9258c89153d6e734e91d30c33c8ca10fd2054a1fc9b19d4341428951427f0a099d428516e1c6329d252476325452d8b8b74667e3d43ad5433a84b0cb44a8eb199aa459ab3)))
(br 145
(k 7 13 0x20c244b941a351d7f9372b26a548a52e4cd7e8669ea670cf092327ec749f153373994115a6690a9f0a68dc753611d54c4433a6f0961acc425195989ba925cc74255123b93d90c4552d711b5c89b2e63a2e454b5c255729f2424953d0eb5554c7622ef)
(br 141
(k 7 10 0xa96bcd52112a54cac3f54f599ae2cd9695cb4a78cb4adfe494cb6bc64295522cdfa35c8ece46188d2cc4690a4ab0daea986cdc4dd6618e59c75364acad14159c754a44488a1b5f0a09d5531d5c8474e6b913a4289122c388eaa92bacdaeef)
(k 7 11 0x11722e953bcc30639ed36119488fc465424651d549ec29632675989508533acd0d26e4de22868758caa5ae2048ba548c88bbf412245398736bc653a42acd97330a09375063aef0334eb415b8852b4cd9aace122a4d78685293624465a4a38a74a96b8a566ace332b))))
(br 127
(br 97
(br 99
(k 5 6 0x41a344b4ea60a6c66a9c0cd41cae3226c3bcae3695)
(k 7 11 0x232a5284d725a8da325bd1912b66cb6429524611ac1176a12567e2873799c344e4215431d27e99a372b3b84b4ea974d83a92b2d2ae25547210428eb4110a3ac863a86ccc3ba321de7e505199589b214a5256431b6baa4294954b9762bcbb8984a8ea972ee4627f1312b237e8971dc91b5c4ba8654cde6632c8f0ea1d4a58e9dca726a23aa93a94a4ab5e36d1))
(br 142
(k 7 11 0xef31d210a93acb49b8a94785095ad10ea42aa5af330d157b2c25cbb7791925aa125a99a7f4112d5d95f21548bb15e5dd049f8bba5bf42bd6e12e891ce833368c4c50d8e779529083b8852e5aea9052b2cee6b88b53b44539436bbbc50d3677842d0d4ec7a0c6c29d162e5de2e5520a7458a51d52ec10a12a5aebb688a1a0cef0ad274be25b4346c533aa6c6691b42a9d8f23)
(br 70
(k 7 12 0x45c4e62eaf09b294916089ca2c86a5d722aa554248ca129109153b358f230952a4ef1358b896bbd171ae56cd52efd09b3a8c1568ad5195f21a58a52449aa5ab919a4854a48a8c90922af9f8689174d50d5c96e9722e48abe671319628648627473b94e2572d8b899ae5ae3bc48a9c4d5229590a9ca6d8f1b)
(br 61
(k 6 9 0x1721d5de177334ac6c779521debb4ac4c0cd63d0caf09b63cce362527eb4496a7e8dbbc9a8974d8755b8952b5de54c862741096a45760ad63a0d1b51a862429695f4b1226695f3f46e2719)
(k 7 11 0x4de67211de63cac4184aabd9719172659473b85cccdae254ef63c6c908bb46dde2bc970ea4aaeda2254850b9339d553131ae65a3e2dc35d46ef31e5631e4614a8332c2b4953358f238c85b9de57c8415241add7657d2c2bca5909fb3f1a22dcd754cce2632ca39dca710a4a88b254b999b5c4a9de53b1e3645)))))
(br 119
(br 132
(k 7 10 0xad2822dd42a52e424d7228c9356b5d772b0b34f8b91721dd7663a4c244512850ab38e8bb4d632039a4e6aad0bb5c8a32edae2b4d7399d426f1d39976a515a5d9362ecad304e66ba16831b0b74894a5c8b915ab7a5917142b751a362b4a54b45c95a4292152d057713)
(k 7 12 0x12344c2a58e14f3a92a468889d63b375c8b92cc5c95323465af1b0b94764615a5da944693e56976b926e988a9a09a31d0735c9355051d4dc96c5c9f8ae8ea828b5994147439cdd76d78d89135c5bd2c4b8895ba8d1b11ba08122d19aa829596aee26fd))
(k 5 7 0x20427632b3089a0844d067e598af8b8a325caf0959baeda2fd))))
(br 80
(br 123
(br 145
(k 6 10 0x9f11368a8c689de9b1524dae444d192269b6881d5371341d52c3085a29ea136a5d263a0cd9a8cd8c9532b0f32d941474ff4b0ea4c90a568514eb41475469b89866ae44e903190b7a14cd40cd612b3)
(br 140
(k 7 14 0x548d14d92b1130a541cadfed179adc84826a94d2d22ff68868a949557b2c7a8659069bcac40d2e122bc7a9369d23a94a36610498f7358d87b9487b5791d26b1b14b293f91754d29504b8c753b4b07548a3aa98993714a1060dad724697293dc4c26a7b89c6d9ab320e6588328c972a6261665b2128ea2c68966cb9b829626d1948152913366b138d84b88357b4412a3acd6266baa5fe23b3346e1ac3)
(br 155
(k 7 10 0x9f12593952b908ebbc3ac35723450d57b2c214ef8e8af2e61a0639abcc9acae1226a54d4c1fca942d04659531d89acc50d0a27c8d996d193844d1b9a95950d0a45acce215f2134427d5e4590b0d4692113f0d1ac868858ea2d52c3)
(k 6 10 0x54c6d1705cbbd966183aa6b2b59c2479859bbe37071e626d7212e9b344a95b8d1242a9618d73cc6b9e61d63b5f25666a0c3f8ba1ec5d2053a1fc7a9227b4a87b26cb7274a90f67f3ad2d6713))))
(br 127
(br 93
(br 150
(k 6 10 0x9b3aaa40f68124246d135556540b34ca2335320e8da2741196a7b2290c74eaef0f52a432bbe268384b906839ec95b0e3295)
(k 7 11 0xf530e4f0d152344a97985bb4442bbca999c74475df0916e7782396e6b9143bd171d30d262bd532113719a7aa56424d49b49e1a244d7197271ae90a4e8da6da230d211073ac755323095668950ce8124665a2d4a5046ba2dea0ea65b44668eaef08365a9483a46659e6953d64e2943a94a810b2a0656205e6ef84854d41779a3550ef5292b4ad94122756bcd63719))
(br 97
(k 6 9 0x12d46495a6e6b8af1e7194ac8425e7e4de662bc9593c348c90a459194b832d4b1957b444fd1b3a91b42923868851d52b35d3790875256321af1312e11b6bc4d46752565aa9)
(k 7 11 0x54ae496a66972bc48e42091a5982ef25452ceaa99684853577b0636a30a54252114b5192f2d77852c8426d2f1d6882a63a84a5c8da128b5c83a94a26cda9712ed103aa8e6aa95b8a957bcc519a23cd162971b0ef254ff275c94b3cd6e117419e74b14a0c71d20da220d2a79c9d5ecb)))
(br 131
(br 93
(br 134
(k 6 8 0x49d1d0eb092664cd5e254755c8475271b4ce1224e43424939528561cdc619360ee4db0cb98d89b1369f938419d4a8a161323)
(br 119
(k 7 9 0x2c2a796366a4e84c5449a4e1e75d84842dc6371d0812e4fa52559514978f6cd3288da6c409525862ab93a81ee2691097a06c227e52cd12659a26b94acb412252c9d1319a52cce523ce6e213414ee3719)
(k 7 11 0x1154242059a4d8951d5732d28a12a4f9fc9b2a57211c810eaa9256364244fc9cb70752163aa99b854936b91030991cac0fa9f938a29eb3746e3a0fb4913f270fa57adca98a92b44cb096194c5489a6e4dcaef50813e83dca5224dc8f7aa565a2553746e32d1)))
(br 141
(k 6 9 0x3bcd160a8c4a86f54a6e49d1d455196882153f2386b0c4a64645c579730d3f9360ea42c7552435150ad27e8b2913f2d1522a48591a6f1d7790d13b4894a66bbe32b3)
(k 7 11 0x59c8d1512b48d6622d2b6186896e2048e8c6899d5669da5cb42331514b68a2f2d899e6af1235c852a452b35d664550d26e86aa519618ef2dc94accc31a259a1a549df2301ee531359987195191743468a1b1957ccc9185cbbd362dd372e451982d111551972ef7984292ad14342553786abd8727)))
(br 121
(k 7 12 0x51b0caf2a69baec9687f2de7eb327e13f3fcdd762dcbb93b446ba562ee6e1771949d2b08cc9d768f256b923295c6c4b9351732b32e4e117358d8429eb355dcdd3e2744ec645cc8c9a85ccd577372424d9218c8a394f190ff379ac6d662ec1d5768f2aa9d09ac6d6614a8146d77191661272b1ac60b2d2e2cd165545c99b355dcdddf09)
(k 7 13 0x91846cff2b246ad9a96e1353ac6c9d22a5da0632b30b332d1343893c8d362ec658754dc8d720c14bd414b8c151c4c5193306b9941952f2b9ba4d725bb2c28e2626ad70816b8a2a6b4b1ae85454ff378dacc1947d153408635cac2759581959a3ea06261d449ea626b536b8fa52a050d276a09414d5af1b8c832cc61948f2dd2f49cac1fc9f598908cd9a91d271b9baee12ef)))))
(br 140
(br 75
(br 121
(k 7 11 0x31c6898f1d35e667b9374ac5dbbc2764a4ab1e4f110ef25b37a589d938295865bb44206a64ea6ebd7bc4c26d6e56921102ef528811d4a55ec24242b7568c31a57a13634986bd1a2ad3a8c77a8618d64daf495b1c9b9debb2569ba2d2a26e811ef2b24eef0b72ecd22a5872124e2dcc37bb454aff)
(k 7 12 0x4342a25b994951d55a52cac5e92a1d55a28c486ca9ca0c93528a7a6c56b5e46ff13609b3aaa4a56b88335c54a6c4da9c5493f52cadfec32124254a295761ea3455e9d0ef3456e61a95eecb0ea176d17e8a5a6c84af4bb77856af413a52ca4d15b92b252ad5ea6c4a9a25bb2c295a25e952c37b84192b2baf4568bd3456e256bd7ba6c908bd2a65a26dee2f4a99fb0c2b4a52564296aedff13))
(br 65
(br 93
(k 7 9 0xa517a56884b2d4a0c248ab440a965623c52c2626ef0755e89131ca598ed12130d5693321b3b49c2cddf1330d2a52c1c0eaa35e8bd06789abd2a2f4c70d224cc29513f3a8a5a7e694ab44639a29156819d02bd0cba5a129f8cb93bbc7792a2dcd74593f49cce32c45944f235c6740c854aff)
(br 121
(k 7 11 0x899aeef0bd4ec1c29d7aff09d90a0e242bd7fabc83839bbcd15b95a20ea5212a35e8bd57ccc5793e77819d4ac32dda20c352bfc848957fa8c929537fabc15e412a655aaa4a27d4a9d5ec9c187215295a244a52969d5986712b7fadc98a262971335d3ab31654d6264adfead68bdc3d493a0eaf4e883b0c2052aff4257a23af749c1df3b4ae4293bfc2466b09061959fef54555ac7)
(br 101
(k 6 9 0x137186ff1ae424f5126d77b8d14ec3468650c812362ef757a744256622c45b0c40a4249d4b68abdfe1a353186671669323a5b95f171a23464e8b85793761b45ff434adeea5)
(k 7 13 0x1a2b715e27440c249389da5c1c98a5a596429fbfd46bd1225294b0f7094e807b4ed2d47137784ecd70913d903134e8a54b5155798f4b10d54caf31e762bcf645cce0e10952a2c6bd2c4e82dd22ad2943da5424481344f69da5c4c5299a3d4a5334be07f2dd22ad294a5a744eb36272b7bacc7f8c7838956685789563c1cff5e84588b68c1c93bfc5988b68bdd4ac3))))
(k 7 12 0xa3a75de68bdcaf07faa4839de4d5217fab58e2de26a30a3778ff5488b3dc26deeff688af1fea920e425de0ef90bfc9ac251514ef53dab58ef3116345ee0ff799228b1eed15288ba043dc48bfe2ea557b2c10763a9d9a0ff11657a05e72108b7f88b83b454a26e899dc79a548d91b89a6ed71e6236c7838957fa9d52c3)))
(br 145
(br 70
(br 97
(k 6 9 0xd12a626f709c9c58e518d10cd8d936c75388ec8425c8b8eb454a08b46da31d4ac86a36d754bfc538c75c89391b9ca3ad1528a091b68c74a8c355307)
(k 7 11 0xad60a5c568968a6ef5cbdc5384dab60e087244aaa7aa7a6e3aad77868c1c4d5a3131fe0b6ad26e26ef60a8c29dfe839073fc185070956883a26a51a277883bbd469b2123fdde1214dbfda220d8ead60829d8e54c75131de63c1c4b8839a9654d58f0945572f3115529e62368ea2c77a2e93a8dfe27c4f9fc8b115475fa86a5d72cb))
(br 121
(k 6 12 0x29c9b60976d12a422ca55cbbd15090a6a96a3ad1608a93bd725042829b34c857a34577131ae344bd4d937938cd2949f2e4c75484faf4c72e5df1115a32e4e2f4b913ead9a8172f795af53709)
(k 7 12 0x4d45e9a3272a44d89ba0c9ab5c53ca7c36ae2f49551a6d76294a72565392b6baa41469510a4a9a6a2459093452b08b288f321528a918ea33aa6d86ff17a2f45ea8d3635c7fa269b61bdca5a568e8ad6092d2e4a0a5ec115b2711d51bdd3613e8e89586ae596ef)))
(br 121
(k 7 10 0xa731ca916e5dbbd1516e32d3e6397a0fa3b9122f536751766577c243456e5485e9a254cdc5dbbe4e334d730c9b18630d8ea919a93936b795c445d84aaedde304bb1ea46adda24ad351fc6894e4ebbcb728aa98a9c94a99d5024a8a2c9d3a9b5e8cd22a7d18628d36752555313)
(k 7 11 0x5c977091362a5ae344b72e596f71361df1d5dbfc5b83292b3324d72264952e5767b91d17254b0dff2b07aa8e962f4b92dcc39585bcad361363456e23a9b5ccadee12295b041a47d95af4478f61ef2b5e8914ad823fc7f93b4b13af75ba6dde17a256ff54b0ccb6b868bf43f4b726d7aff1324a89b255fe5cbbd7713))))))))))
(br 94
(br 125
(br 154
(br 93
(br 132
(k 6 10 0x10eb323229a5e9b23c206ce4b84fc468f450b321e8f1b10e216ad26c8f4bbfc4f89f24c4fa14398ca9959843a64299e69725e93568792144c9553f25d1f3708f21c9b2c55ac7)
(br 102
(k 6 9 0x1028c9e2670ce97137888a18cf0b789e488a321066785abc25cc789a3230d2f88828a04a1bc6169b2ae9b85292b119783ca54ae3c616b3)
(br 82
(k 6 10 0x10128b1110212ea3d14ff88ccc505314061689bf48995722620e1681a2a529b841c2c8ca549b7fc841dd4759877909112050e0633cc466f1b132204859e56620c24a5c32a64888b38c867859e52af1)
(br 152
(k 6 9 0x1ff11157479fe9b8c363c848588f31caf89bf43890b47825c8732c2d324642655f0b4abc41dd37578398ee9523d8648c91b1d3630c54ac4569e497986589950f1b)
(k 7 12 0x438851c4af131199688cc6c9b89b63cb62647d3315a4acb443c6dfe1e3117582549b61c6d13ac954969324995a5493f0ea15d2f32cb51b28e639553642dfe25e4fc45d646497c4d0b232858814b8f29525e26c89a228ca54ae26c50de295859555e27c8f0aa3c4c732a6c3f5190f27157a558745)))))
(br 75
(br 121
(k 7 12 0x7fc44445fe465862bc57cfcc7187378999b2d2160af26e3f453fe220ea4ad1632f1136254b98591f42d19a291927f0b9886191a63cdc418a9619373f89831d949b17266a349ba7ec37fc842648d28e9ba5e755699a618ff578c32b48f20440b454a14a46cac4688d80ab572102a29727fccc7f9015ccfd3709)
(br 128
(k 7 11 0x21478d644dcabbfc4d986c7908c77e8af1373f78cc412339ab48f9b98e11b237fc2461a164793f485099b88598721425fe484419373f78a9413f3f64a14d16654084922c49abd1a21223c7e94d166d529092a245d548d09b20d239fbc50a2bc654acad03d994920f72d2a292cfcb22af0b30a6d2ab9)
(br 86
(k 7 11 0x1e54a7310934446c852608d89c851911a42c253649085d155e20caf1529b8991175858c4c214832110a3cc45722e49ba16162b991996135118e242737f896bfc63854d167e5165a7bc4d36445d6528832948c90689a6c3c8495887968883309ce1275)
(k 7 10 0x1cc932322a447a962ec313f3dd0989a6c242ff1fb371fe91cfe2627f3126650e7ea50f14db344fd36b98584fd0952972c325a9889b5c91984ac68e831e23de16173338883fd06af8c8af1066193668a94919d63ae5e3389b42d06b984cac448851d50630d7e0d1399e2eb0e61858ec34a8298f2a5255729f))))
(br 87
(br 121
(k 6 9 0x4850923284a4345242ff13f8fbc44d91a4451b1fe66c8441bc52a24c2350b4aa0cb333d5c618a5c651a26c8d2a43d91a38bc63e4648d3c65ea709561913117194689520e7ec7)
(br 128
(k 6 9 0x569943f66252a12730654092a2a48b9cd1ab910620cf60aa9561b1c20e166188324cc344c849cd1aff083ab90b20e3e204990535ca34652944996641a562ef1)
(k 7 10 0x1e30b0a737232445192990b33bfc4d8f1498934a88ba4cce4248bd2c7fb348bbc5072b0833c54a1cc2c8c2830ce44519a59e42ccf241bc52a9f08d32897a164726c8d39884a34c224c4aa6c4d8f645d070b24230a36961ec8d11a4999552ad)))
(br 99
(k 7 11 0x5393eb93342e55a2c50910ab9232cd538794253e830b1424b93354e11ab94fa2c4a91e54884a25192335511ba392d46d099bbcc4ac054e22e46d4e85111464f2954fb0ca383d9548528650d0a4fd47298f6b9419114253e0e642ae444686615688508b1cc855c9947fbc6020f661995529b)
(br 69
(k 7 12 0x10b4dc466ae53bfc26ca52a42bb3483ab846d72a923678a94ce3ac2cde2cd425ef2b0ff4d8a914ef1528a92949553c29d1a29de214d53235c9ee294a929dd7010a51529b236b32e6ae9b89bc24ff1fe832354ef314e46c7b9ce1228a730e24d9531b20253a2ef17584fe6e14e2e755c846cdab927e831e54a9f)
(br 117
(k 7 12 0x9b29c2e43d91aad499550b990a22ad12b01539572222e4ff3c6033f0ea56c6c80a8f093dd3645c3c917515ee849cc4998639c6c58d3f484ce2fc9b29c958dbc53e8507fa8a5cc453626e5626c3da36a714e5cc455a1e25cc441cca52e6231b4f85cd443c5373f3de02a9)
(k 7 12 0x29449966b93fc53b0c7f8bf24aa761aa4294a7498a7618a525566cd13624c9b144d12c55a0d12fce2c326ea3c253e26c9f0713ca9de626c5c936ad13630d4ef308d5c8bf61a7d522cc9b136f3669cc093569234f9ce121e2b352880c4d094d88d8d10e2bf398b326caca8abf78a7d8611b4dc4c1e29f5fb0d522a49b222b30f14d87959cad9af7)))))))
(br 146
(br 140
(k 7 10 0x44425c91aee7e12e9f7bb0c889e6af12b3cd5e20cf3152c33358f3b0e6275454b93f27e63d1d061635d8784ec3c53abc9715ec77988148d2913f8d9824fd1b43d1c47a5c58b1d77131029188111e5393a6389d4bac5e709)
(br 50
(br 77
(k 7 12 0x4591b42d295da1c43e5224d1121e889e7473991b3ac60a12a2a528daee467721217351878589827ec3e5227f132a3099183d9629d10f4ecbd450b14bd3a94a8b51252a2bbe22404f320279a572f14a91a12ef21298c3e169718646e824fcef4850f1ec84b0e22c722242e564bc505730b227298784fd7297c4602f7)
(k 7 11 0x6749a749489320e2e88abc80a8218e8340459aeea60e70f948a0a950f12e57c062efd1ee5d9094b866a2cf71165da65662e4bf11166acd3a1c45152a814455e2cc8b0f30e66759abc809e66190620cc395a5c459823386759aed4b0b02126942d0697216bb52852aed66ef040b0c809e6516567b4b8974590f54c87a03171ee57a8b2b498a2b0c8099a445235ca2d7e29480a224fd3346cc779b351ea9))
(br 95
(k 7 10 0x2cc61aa4216976189b2a572275d6751722129fb0d2e07d88ae485a47097b8a3c8c61c5e360a93993a5cc45d69f186669d613f3dd0a9b1ee75aa5723bc4dcfc61c5e37012521c53a42e1246c9d6687324c34911298a99ce5e9b5c8a9ca5d70f)
(br 75
(k 7 11 0xaf334eb30c8f2e4949138b91744bf445d9a26e978e6f3848848b2a3c9d9f912f389880a229575bbc2bd02294c3478af23d122e5451730995c2c1cd132a2eb8789fa43130a597c244c5414e9730f799534fc7b8ef96879ac7419fc4c2ed017ec264622658986172491ee593da541d4f620d874513a51475a89de9092995cbe222a7011e68090995cbc52a4614a5184bbc4ea525cc3c84a8a87bde169b)
(br 65
(k 7 10 0x43d3d2e48ba5214abb31c57c5d12fd109638a71555393e9d75bbc399024e819e8aa514a57a049d4490f1862054abb2be570b1d65d91622caf408f342c77aaea3d14a3a1f29398af24688bac888a779a530f4e842a9d7243c8985384c8c3a8891c48513e3d9d68a2143a94c7b4ac458e9b)
(k 6 10 0x23cb9089d047b30d135b141798c388d1444e2e404bb91866a271744bf43cd4e202f73ad2659976ef1722752a2ee8a2aa3ac7b0f2cea3aee522a47bcac4fe3701084d1e36bb91857a9c5dd1de69b))))))
(br 126
(br 148
(k 7 11 0x5db0c2b50f21e1bc93bacc55e1e4812c57215e6392e9f12ebb61a54063b0e8e232c74192e954f8c31024aabd76184c156d144292e1957643c12e9561aed020419a479569cc56a1e9706541861a5502bb6082bd063ca7c0ce83ace770f1454aaede2a5)
(k 7 14 0xbb47c1771343d4b3114a0d23c6b2619729596c5c9b860dd6a627c20c1d4e7534bab48990644ccabba28409e2a514b6522666d5420e15a932ec9b20e8f41a9856907419fd163215af7136c718ebb18e32a8a28a972ed2ac312e5dc24568f1404ca4aae65a20f1b26e55d3741819c9721ee3453289578aec3358651c8fdc68a46eaac723663bbe6323))
(br 150
(br 74
(br 119
(k 6 8 0x17713334ff0f725c4fbae2ef11d625cbb7f9233fe37011ee27c833c5d6638759e5760f6eb0f69b07b4dae52f11)
(br 140
(k 7 12 0x2bc63b0ccd0c3a3863b0c9da62a2abe9af31862ee263c457976d1a2ca4588972ee260f29f0b22eac55e296af1cc970f2bb6188da8ab366c443ccc34b8e64597622cbb8385d9a511205067882aa832ecf334bc42ecce813055e2bcbb10e34a5c8b05d14c8fa99cd62ff)
(br 77
(k 7 10 0x2b50f2ec22cbb8392ef30bb83c8c278c22b50f3cce643d2e25d76ff020e5279abc7f9e691a2c4caee0ef10539ee27c69639cc8b0c789a5e462a70f0af15e44d2e5334d95ff01073579161ed3a162af2427322cde2ecaf1cc2ab6f4a60e8b0f645853398991ecaac7418591849f90fb3a9e979862e5315894c21cb221f6d249ed2f11)
(k 5 7 0x44c24de31712e6691746de32310112641cad5e58bfc898f144e5241d1391857c05ff43))))
(br 162
(k 7 12 0x187470bb40ca40596a6694ba0d5a2a6f32b54eff06193e839fc445787d265062bd5a44c4ca0d760975696731d77132e43fe264fe222047fa22898ca0cca0972ed5a831760c2ad4bc4c88ae4ea9b226918a71e65db0dfe15a751945d8ea22c7b30ccb3f88aa412e5dbfe1209ba3bcc2b4972ed06ff8c85492ef32ecad28e799ed2f1ee4b97625cbb75a7e22ef)
(k 7 10 0x44ca3cc449a8ecd48c20cef8cbfd591732925e77822507193be620f6ef12f3daa5731105cc8d3e25d5a2daff20289cbd364ccf15482edff1b44d177787bb0c849868989777bcc3bc2c55a834b82c506ad5dbfe32465130bb4db0c4bd36cd48c7784592e8f1e25d94d3613647ac45d92ead8cbfc549fe759312272f4d84bc7b4ebbc3da5ea95cc46aa75)))
(k 7 12 0x1231ff2146425e9b5991124288c3c46e460734dc6e5f0153a1480921444478658dc05360691963701778a72ec0d3217fa0e32a5176136c72ee0e12e9b09b5d95f07798c37f8f304dcfd06295e697040994a5798a541abc294654d8af2467f99d2abb8584acacbb06720e47418c84bd363d92318f1941cfc11ea912f0b1234ba6e7e12f0b2a44ba0e9b90bcc03c69e779fc2d194a96612b211073f4daee2345)))))
(br 120
(br 121
(br 154
(br 133
(k 7 12 0x9b05d2ba515291f5b93f13f4d89b75c7d2e2cc9b7b8574952cd4a5cd3ceb9ba2c418974793b49d4f2bd6616c9fa0d369913e4b9270ca80cdd1e14f3fc9c9fa5cf74d8f71fcaf22c7ba6e7924e8359b0c4189f28d8624e9b758832054ad1)
(br 136
(k 7 11 0xf71724dccc93a9ea715e29dd62cc41a6c598974da559a24e8fa6e7313645d3d73411724c92753a7c15252a3cb326cde20c9584dcce9e8fae4a7cdd1626e95a94b3169389069b4c8990e6759368510a53cf2a553c748d8b3236a78ca8620cb99588f2cca72a66ec3)
(k 7 10 0x6894f192376508b538a7346328d09b29e32c314a30c548a68b5c89bb0ca918668a943286552a651e2e54f4842bcee2656e7b9c53626c4dceeeb46c4687952a2d4f1d256264c322c969ef2b4793f4ac1c45b93d3d362156649d2f5385d95e4783995f274da645792e12a4da5d37758b92545c56e9b9fa2c4d8a575a9e3f01)))
(br 142
(br 82
(k 7 12 0x266b7459867753c42d164bcac8fa3230e9e4dc971872724e8ca16f795a3c16e8b4661e2dcf74dc98a6e95a661626e17d374cc2e9e24e9913720e167961acc43d7227eb73dc7da78286973dcb745ae66612e7bae58650d012dc8d9dcf74ca6c0f28b5b88b8c89d051368ff43cd28b4da9c27e9716e53a6e8b348a72cc9d9d650d168323e20e864ca6e1e17c22cef3726226e8b0ff3f34a0e16d1)
(br 66
(k 6 9 0x45a163de569724c4ad4f30e224ad4f30dfe8f04f9ef1161acc555d68895527aeb8788b7fa9c7fa1e46c9d9388b4b95553880cadee43c53e03231065cc44a7bfe7e9b)
(k 7 10 0x26c26d6f0b0b12a51e4d88b53bfc4b92613ad1418c3045a656eff478459a29d265661267129e25cf7172b745a74938af21e8b5ba653625c9323cb327e9b10622cb12a51e132714dbfc23c9b3e9374c84da656f0ba29942a5164f926688c353cd122228dff2b478b73dc2753f5b9ef5b2aa688b79fa0c2dcf745ae461c053675)))
(br 150
(k 7 10 0x4dbfd071871120e2c5fe147076183fd3190a9307107b2c05367514e14341cfe220fa20d36750b128ca9478af30c995992b20d494d9960f451d66691f48d3693895c6c46d4f197f8a322cbb11a93b34959165dabc95a4228e4648d769b838eb3341f6572715f1920e959439fa6e2295)
(k 6 9 0x484137658384dd060288a148fa562dea1a2c529321bd2aaf8389388f22c85a0c9b8fcfc26d324dd0747d1661c862345))))
(br 117
(br 134
(br 74
(k 6 10 0x27e6b1f49c99cac99877146efa79272024f9774f4cd36234469dc9fa1e4fa6d4f232661dcefa7899c445dc8d370b0579464fcd63e539350a329ce5de4d65717)
(br 154
(k 7 11 0x95a2c9325c61a7c32923a78a92142e516309d48325a2aaee669b0a31076b4c87510a9b116a92666649c9f28c8daa432a6586bf0bf08d21547374195b4db44808834c883408f24046720d1a4fc998f268ad71f1338ec6c19d1b4f93f80c8c4fca61065568c5d0aa7)
(br 162
(k 6 10 0x68c7d2724c5f92753d1cb711d05553a0c9f5f89f4cd364ce3f11099c4427c8393dacb75f91f49c5bccd370b12e4f89f688832e4ef4d850c7726e3a4fa154f23)
(k 7 11 0x13a1a29d24e7796e995f9371d0a93798668936888b785849bbcd1216bf21650e469bb29d426c53cf44fd4e61d664611b77cf62227e9ca7aa78ea2e0a950cef5393d14f3f4dc8c50cef9e97e4cd371db286f26c4de1e9394799a9d0b236958a793c46aa85))))
(br 128
(k 6 10 0x77a7f2353a1426ca7b292a256472d0a791891a4e5ba6c2aafc5c90629f2347d3647d7e8b1275fb0e173527e1bc9327f232dc9fa4ea5a0822d86a913e995f846eaa48e7e852954f1d)
(br 135
(k 5 8 0x25288a9c2950614aa08a568d0d3616e8b264d15f8aaaa49b2a648e7f431434da954f1d)
(br 133
(k 7 13 0x833bcb91114fafc1fcbb9f91f45a6c4b93e2ecee5c891a7da2132bb2e4d17782ed3299a2e5310230932772e42966ed141877a3e8324647d069f13268aed36147391a261893b0d0a9f5fcd4275fe2666a3bc9ba0d4a17c1a24c9dd073f16eef14aa09a31f4d851bfc5494647d3f350654cadd7f1d)
(k 7 11 0x1174851104b9471f9c939418a3958754ae3629c832e44b94e5fb0e233517e4d9065d88330c9b3f88329cefa28a709c94d46ef26c0a7373be2e832ec88cad2b2d14a077388299d5de13b572f96f3314ad14d88b13626ab745cccd114654b0d7e22ca1cd4779464f636a1a1424683a1a954f1d)))))
(br 133
(br 154
(br 97
(k 7 10 0x22e9389713e52b466e830bb4184ca9452ae52e28c328aabb27e8dc5d019ba3c9f841a2c38aecee202a39388b1733f4b84bd0dee9b045a663a15f2b13742a7cf21fc286a59fa2caf41acc1d64e7b83aac52e0e222c971d1164ba0d014c87ba6c970658ea023aa2d521164b8a2a3b377ba153e2041c53e8513147552409d546bf)
(br 104
(k 5 8 0x28c41bfc2a8b7147272ee628ea6c2cd324aabc195465992b1fe93a0506a5)
(br 76
(k 7 10 0x4048324641cac5299a4ad06bb0737fa3cbf1373283ba9f1d404bb24e7bcad4a4ac6557acc7787b994be3dcef2553e1deb75d9570cab70e62546557c9e0216ebb4cc518ef4ad77570b7458655dcfc39c9d069b)
(k 7 11 0x2cc5997ea30a1c74bb9fa360954bcadee9b12b6691e5f89f19a952956717176146792c5065c8a52e51e106950814189b8b745d071d2ecf2a5598752ec2da1c48d333a883405024051ab712fb18a1a0c8fa9f019f949254b999a5c9593e8ebdd3612e5b8574e31d7ba6c38a6e28d02cd0a1a150e5bae57e8b))))
(br 142
(br 82
(k 7 11 0x85034a8d06d1116257633e9a252c8561a3c10621a64ca10c4c89fadd174584368a0cd219d17132774287788b26506432aa853cacc05745add0647c5b8774cd0ca194361ae495a7f0112eefb18bb2748b3dcbe9b)
(br 91
(k 5 7 0x1664d8ce9d1662bca1a2d369911e5f89b166116834d995334508b5184fe8680a2d3675)
(k 7 11 0x2cc9bb0c214af59857906654d84188759cfcf729f374589ba64958a5afe6e8561d544784595e99215661eec328d7e20c26506650a1a0e7e7ba14754dd144b8c35984392e7bd0536344b32623aa6eca132b31439f9164adee9ba2c8c2a51e20cbf23d864ac458fa4c8c33a93953cf742afd461864599461a147b97d36ff)))
(br 134
(k 7 11 0x419553268d544452aaf09b99888899a7e7591a2cb3a7ae49c820d368b264b7aab3440840d94ea4e488d550ac30e627e4648d462bd762dd1148d1612a9f24e832ed3217ea32ccb90b94593f12383a2d065da6e66075a6847906bbb2dac4f9772313e5dc458745)
(k 7 13 0x5999c518b333cac51a6620f4b094a469b83ccd3f4592b27e9b4c89b61a0c4a84dc8d113ea7c1d4779953606183a468b1024c923444c28325c94a22794aaec41dfea28d1938b93463e3349512a5ca962e0d24ca9493a1e2cd6e54e4741988ff0655dd1417665599361668f995071864ca6d06a50bb4c883286bb19d168ba5652fd))))
(br 97
(br 127
(k 7 10 0x8b8a5418bf8ea2c88863d3d5b50e3a9b20ebb1768394b538a525b0712d83aed0115731e9e22e871d4dc8c5c91e202f741d365445290acd53885071519524d9d422e3a28c9b3acd57f1b14a5f9192e48cd165a26c4d8b123d5441d142367f5c936a58e88309b6395f430e213638d3d395fa8cb188388a3212ea528e2e8f17226cbf38c6e6b2b)
(k 7 11 0x4364f11152518272fd519769b919d491a224e4339173349d1b86899c5c9cc8d1b7ea144cd1b8b8a322cbb91a949da565d82bd065dc35338884da8c4f94e1fa754db1c25a45994714daee474517226a80a640e31b42a7c8ea9566152752369f26b0101e66aa313545aa676116a94d6371d5f88692383a7c42a322e55b2b73b29f1b86c748d93591c0536f7))
(br 93
(k 7 11 0x11b7ea94cd21a9586f4de371d0991fa959195e528256468b12f4d8a3222919e52a52ccc20d1148d2a9966c1c2c6560cb1d28c8eaa4475deb19981f6474f236476469925a28a3acb4d220e87588b731c6396eef8eccd364b4918832369ba99628b26a4b5358d8b191a6441dfa7790725d37334a9351235bc75a2ff)
(br 89
(br 123
(k 6 7 0x9ac9c4d62ecd1358bcac20e9f4064e203412329f66c8c2029b4c9014651615b8bb348b8d919214a509b4293252cd6571d)
(k 7 10 0x14127d1d26c7f14b66936a312945c8bc353e1fca51655c50a86b363a29c96a7b4113b42c748e92a52c5e031b19a294955155e12b114da4e27c3f52aaf2943393ecd0cd868a5405fb178d9450fe45a541fa67428fe13958bf516b921e45901a093ea514a4aa8a21c4e9463f91669b28a74fb364707))
(k 7 13 0x48c4aabc8ba944f89f26ca791a2ecd1014d94a26cbf8ebdc88a469a880c8e6252853d0e9b8e8282951655050aa780c8c7e93986a03170994d8855f84d4b28553c759aef2027797e3bd4e1de750a72428bc1d2b468697793695969fa26cbf11e5fc5ca79a8ef26c45a2e8091777afc27aef29e8b42a9e3aff)))))))
(br 95
(br 117
(br 127
(br 162
(k 6 10 0x29c40a8c9588b4e933344c34b83be1b333453644490b0d46750e225d363bc459554e5950b51a0c4b90621546ad1235388596e79848a961850d4ec34ce2226c972aa96a2d6229c32a75a31d)
(br 154
(k 7 10 0x5399cb71371b08b8590914ed1b48a73c8d110a9b10aa710699aa8972a4aa8f2a761dc42dd362c46894f1d3994319d060ca972a4a761d6c2351622d0a1068522d321d4854d88eadc9b88b3dd0991a152e5311b5391d1030161861a9e84c8c84cdc4ed1baa9214766f87299691321c50b552168e88584871619e6e2a3)
(k 7 11 0x858f24a52343ca642cd30d0b1468c3948511c4c61df313cc742669bc852d868b1146c33463a40442533a4a569496743d3790c342887990937426023bd631d42d948d8859084d96f21187119692119b2d0cd94ccc20cce5b8c351c9c90a4e9992748468ccd0b7186820da29d1869722ca30a36188b25da27514e45845ac66628ca761a163b55)))
(br 128
(br 154
(k 6 8 0x7356839c75525390b25b1d51cdc08546c264614e4c98727aaa5b0d18622c8330e1612e8105336a3425d3653a1646b9)
(k 7 10 0x4da2c2a63a85b0c53a22246a0c6e3a44453d6b14f3f426cb2386a1416e519963a11d539cc4b53242a8c32b0e36215720b991a9c474ca9922291a161467593b0e1b5508b54d0242c91a1572236854f89392377a154e48d0b216815190d29cb710a48d0b32a8d322365cd549b9238d86d5cd041af41918b98891b8e9955325))
(br 132
(k 7 10 0x12314635c40a0d3b4b0d74da1623a9723aa37799414942e472121677c44859deb18ea1427d2f475234d91d48d6e778852044d9462e53e5119617250831ae8b1cc4dd474b2a848d2b5895a9712ba2a3625e6ea3328869729bcac9bc6c5c8a39bc2c9294e35d721468335cad9bc8d0b35)
(br 123
(k 7 12 0x8b0b9a8a6e47250d73289f43d0a928b18ec344de3a344b723a4d51651cde1a12e43d1d135a1b5d16a92742dc2e6cf233a9236ba6c61a469f13e8ea8e4b0b0d7a29291de38c6e6a30c5c9df2315b339e8ad35c61d561a1ec8692328d3b1d1434dc3c54b5c13a99a18ef91a7e4b11)
(k 6 8 0x26e46d3268c7433a3626c834ec94aaa3a1334313f2d889118d93349451cde1620424b454f89fc963b11029a74216666741ac6470d)))))
(br 97
(br 123
(br 79
(k 6 7 0x4c854c6d1211da5c44fb252368b9254d6164947323a92ae6467521a919111119bc36162420d29b68c94495fa0af55889c63685)
(br 81
(k 6 9 0xff0bf170e2928869fa5924a7d1fa713ace445e361d642216224dc4fc8b5490b1138c748ea2e3fc9aa06462aa654963701)
(k 7 11 0x1966ad72162830b6ba14459ae48c474eb0b11d859952eb1102202813f8869d44351b92b5d0a045195ae3ac943aa2c92a5d621d4474ea855ca6c1d45cc9616232ff232750ca21432cd4ce3ac748e89ac76460df2507137d55359dc048e93588a764951d85838d5525214448ca38cd636d745892c2c20f1d3aae4ff06f45c6d36a9)))
(br 127
(k 7 11 0xa914e54c6c588671351d65ad7080d5cee3f4ce07198bf5194b5af1b54a2c2d845aa66e0ce58d15358588b26c1168358c2d0a22d2d19c49e1a8e9fa96ac4ea9714b42d1b4452107922e9685a36718e81c45f429199a964a499e562362068b4924e4ae4296cdc4ae424666a11b2111eaac6e3a24f317e9c4ea08b4091b3512752e6a969d602a3)
(br 131
(k 7 11 0x14e850854faa42167e9635509ed74c87535d3628aaa9d4aca22d75489911d3a9ae9b19a42a7c13e33c8c37c768a21681196aaa98da2c49c85c6e021531b49e3a3348110d206468ed54ea3f49baab0d24e8dc750a0de246654c902670e29f10d1166525a81919d68aa3)
(k 6 9 0x28c15467868a392847a5c47902a39ac9c1ae9bc36aa48451c5e4b1b12e0cb2946c4051ab925e9f8b9939278dd5449637419a83f93f4bae45cc9e46fd))))
(br 133
(br 81
(k 7 12 0x23a0f742a2d09b2842a2c86a3a99aa8ef08b99a1283a284c50b1d23b453ebfc434fd494ea4247fa7eb71317ec1c869024ec9d06212ff4cd1b15242bdc328a9264d12f888bde4a50511345de2dcf73890e3a237070aa995332780a6c203414291a2648d26e88a14ae4dd0749d1111646adcca045add118ea4a714e90911d3894532a2c7d28aaaa65fe4352b20e86d5421b554250677d8492c0502cd)
(br 89
(k 7 10 0x1091fc8ea2c4748890d0a49c8ebdcd124e7bc24fe3dc7b9d483c05169b09f24a9b7b90d20440c6cfe2042150221e2de96fd111a29379abdcca994585bbf43b8d13f8d120516f74eb5c3f881458854f84252540bdc998817ba2d3acd)
(br 33
(k 7 9 0x26a49509266467f1fe0eb338388dcd4ff6b8d70b9669d480cfd0f5ba2c1f4ca4047f9850a22c93c94779217fcccea9706535e4a515255c8428eb113fcb79987795f92c6cff0ea475454296792ae646f7)
(k 7 10 0x4243fd6e6b8ef3fd2f3317216e8b7fc3c22daf1b24295a6a11653928889fe759985c93b251943f916750ea4fa1646f71728d9fe5b8ff48dfa286f73fc4b8993f84fbdd1723a286bc6c84a5c4cd1e2dd7235cca8b232a1a46f79a88b172f70ea348715ba7491c6e4a292222471b3dc7789741cce1a116b70974194180c8dfa1a3274cd1b07599bdc80a362dc7535e667ba2e6b61))))
(br 89
(br 123
(k 6 10 0x406224064648e121fc8b274851254ec8c2032392c6e3a9b24a49d358e92526b1d13642c463627c992743988dc94fe9b91b5c8e9414290209b959178da153e4453acd)
(k 7 10 0x92c8c993f44594510a84c76361d491a3a71405361364e9fc8b21226c7f4e89d26d1642c6dae22c9f0ca3a95542a8c8ba120d2a312f1a4ea6ba2e669d66c1c6688ea8d3609f39c244064e4a51d83a6c83a3a4253e2041ce828580b3636ef))
(k 7 9 0x8e89ac5d1d39bbc80a3a4754e2032303ac8e831d838ef116495df1d7ba6c475fa4761229c5050b1711a48d0b1d8091783b34aaa6a19b550ad7ea43454d6a626c9a9fa7115aa720e5388d33bbc77a5b01b29330d317101429528b2022355538b363aff)))))
(br 135
(br 146
(br 65
(k 7 13 0x44c4665291aec425369b92b10922ea6296569b5c868b5c5c93a6b91216f31424ca275a2b30d794835ca6a51494a539505ae812dea69b7ec2c48d3626c4d89f86c8e022e53785bac16c9b89a126692119b415789696c730e616e7384a2c53bae6e22ccd2bc711fc578d152c2ceb2ce5392742458916a69b4e89d27c3bc2c29516b705789545d0eaa22d4a9f953506269b5c8ad9c4b74658ef3)
(k 7 10 0xbb89bcc44d723ce8654a16eb152459d6a707ea557625e8eaa50b75b5c99a4617323053b387b2de5729898b94752954c7b85b9a45ccbea3237587314c1f6572924295ae41828094d4a35c849dd025056f5385813da36716e2dc82588a56892d3accd42458e831340d4c9f9163bae5e69b))
(br 82
(br 126
(k 6 9 0xa0a3a7f85111fa9c0435d174326280a129785a6c83854e0e5b9d9162b4989961646c91a3685cc485a04f2b32264a4ff4187fa3a50e16832ccca35c84a6c808656091940a0ea6bb)
(k 7 11 0xa721275a3679a6c53a1279909444f2b32265c9ae13b193ad4e3cc7fc4c859e6b94d88387789aec49ae4266ff5db5c459d6a7049a2f37328b74ed1b42d3a116b75caccf204ea6e265dc1c53a12459a24248b12e45b44ca0f3213043391219532d14e839a2d0b2129b5cbcc22c9b79976858eb42d13908eb143aec2e2213650d16f342c9ba86eb68bfd071d))
(br 74
(k 7 15 0xf71ee80c8c13255578fe2787babcc2404b148553398534bbfc889ee80acc2272931c939e60e35c4ba6cb17faec6ba264d841caca726dfe24e5da6446a9e02eb053baccd4691b3fd3626e2216553c8493a2629dff5334632f31437f891ccd17598418b11e66707266ff5d9293fc26dfea70d720ea31775c344c51926296d65fe4a523262ff8590b282988815c9315059a79598ff2527fc2c458ff68a5d76fd)
(br 170
(br 50
(k 7 11 0xf3136838b313a9b79c748da46fd1261ae975d89d5983fe2635e631d4343fdfa3fe1a44cd78e9bd373310612e54bacbb6b883c74ff1aeeb16ea19fb0b0b78ea0ef34d89d26d668b042cfd7fa0d764750d7581855ead10a25aff41d7623a6145a0d362ecaf26cf31418ebf5663fc8d89b16ebb7fc74949fe8ec3416e49d063afd6ba6409d1e67f41a5dd61fe7ea0c3fd066ba5d76216af1067eb5c6ba7566d1)
(br 58
(k 6 9 0xb91729b0b326de6839bc599231bd36fd17212ebb6b89d5984c5ff1d107a9a367fbf42c5ff0d4dccc39825e869b7f8b34e8d72cc4c5ae474ffa1a6dfa0aca3a9b7faec2869b7fbae1ad1)
(k 7 11 0xa70d72cd0726d162cc9b1662e536f31ae4dc1e8242d1335cb30c17fa6e661d6ff0a95c83c9ccff0e29d7588d25d36f353c744ccd159841c1d7675933136286a768bacbb7fc3449a464c5fe24d23598ff22d1b5d89b17240ace16fd)))
(br 66
(br 178
(k 7 9 0x1e694a6c26e8e46cc7918de3cca923429d1a9b498932ecd70a1a35d6a7038a9d1a9b7fc7450ca95d8d720c2873d4a51aa775850dfe4b9446527aa18ff89a35370d17642c8e8d17fc4d3635ca0a3a949e566fd)
(k 6 9 0x88a6c25cca3fcf229c3fd4eeb4688335cb385883d04608a2972262648b425066513f44e4618ea74993150d137fa35371d1d63c89f2cc4b994fe3fd1d2528e995363fc688d14d8d153bad1b0d))
(k 7 10 0x9f1265d868c4dd6ad13e1e713176ff21aeb56a0c4352e43526068bfd5a975db5c334734f84651da5b5c37b353ab32021135bb1e1254de64ad337f90b226ff7e8a1a63333463a4ac405495bc8d1314958aa3333461a9b))))))
(br 140
(br 75
(br 121
(br 146
(k 6 9 0xf707b26ece7789d4de57270478faf76bc2c1369d938af90b26ece95d15ef1304d9451226e69275a21ef5d53426deed140826d3a6509d4792d4d9d56309)
(k 7 10 0xff1871108344d861df65849d4176c318258a2dfe2bc7d256c388a54459110f24eb468a3fc99a1261cac84b4468899d1612ef3a87ba67110e64eb04998ef4de12d152c7447545999ee26cd70f7a2a6ec38584d89b295a220586f789852cdc95296a7344305112065a26deec37f8af2b4419de8998618268ab5ae4d9d46890b40a961335))
(br 133
(k 6 10 0x13530c669ae4d8a528c9b3ebbc0cb452963a2ae8314a5683ab5ca55d856dbd36ef9a840b5e4b0915a4a925474fa2132b47414d3377b5c514faad4d81f66e92b5d86f7)
(k 7 10 0x3a94b0911d86a13330b2c254620d264b47d24ed114a4768a9ac26a659435c9b6093768c7420cea4aac646ff14e6b92114c6741890a0c47cdc90a56564741f49b92b5deec311d13a2763a9b2ecd77e91d23a7d29c539a29b13f2d87590b0c3f5a228c90a3d86bb7f895a543494a3ea3c4b4d2528fa8eab46bb0c3fcea14a6f30e3a4247d1fed156a6def13)))
(br 65
(br 121
(k 7 12 0x26eff0e70912d8989b9ce1229dff4b10742d4ba289ad2e1214aa749452a4b094e8e62868b4ec53d2dfeaf04d9ae9d27883a7485a0ea5425462174520e9d5789bc244966f0b39ccc30e0e89849535899ce12135a5a9cc3425fec71fe8484fb44c3888a09a23be227fd14608c1275a2a58e88f1cc39a8cc72bc52a742c44dce6d1a6c264b27)
(br 133
(k 6 9 0x4d5a261bfc5787352ccd5188914647adc51a0440a945be6aff5dc24294be294ce4388ea8a849cd6e6686bcd420536b7135408c139a957613b336aaa2c360f33)
(br 127
(k 6 10 0x31c9f84acb51d4d69608d9dcd54ea30a53f98e2549c99aa54595ec318e4d4a5d943995a5290258c8e1224c2dcea9b0339a5fa956884b52ab129586bb)
(k 7 12 0x2ec52c5c31c29d3a63a3a8ba12a389889bf495c2576ef21219b3b519162764dabc6691128b239392344445d3b1da5a8c9d99a4451d4db1e264e4cd08b2733b408295559dc9ccd32abc19a8b4ab1d862948984ed261e48b5b94b6512b0d99ca428b0d99c4442484ac4c386c8d7707))))
(br 154
(k 7 10 0x475091a29b8983ac4c54b5d86f70a746d4646d392372b35c688a71169b58c74af61bfc3dce6578d7459133fd3147509136cd5184d9aef761c2c619a211b4db449bb0e1626ca5a36a7136538a757952c314e7bb45fe4dc6195f4b11e3455a3bd134d9ce12f3)
(k 7 12 0x1c5ae8b1ae3463a931391cdee45a6c54b0c4762644d093fdde1869327230d09a5bfd1e1ef133bcb1272714da8c518a34d9166887b8a983c3483a3c51bfd860af28c734dc4cf31e68b146d114628d3654b0ccb5525244cc383840b0d13798609371330cf37f9273fcc38691313ec37e99a95))))
(br 145
(br 70
(br 154
(br 77
(k 7 13 0x10b2261164fc7bc4d46b129e3de2721304d18ebfc68a62608ef8d91f05c9dd165192e7bd0e1623a971fea310656b1c7fbde26fd12b35dfe7785575840a14975c8c18ec345b9163ae1a4fc4fd4645a9c3dd46c37f8799d68b11653986975cc04404eb3ce9e435ae172eb3dcc79582b4f34bae50d31e2709)
(br 117
(k 6 10 0x46e3b0b13753890a6268a9e3aff15a689ae344aa8e9730d07b9cd0d3fd3261931474408ee569554e30c4fd0aa75cc0425d7215a51a0e6e1464ba1a39ab4b98985ca5dae15a68a154f09)
(k 7 10 0x5388b68c75fe35cb98086b84b98f1339ab4a784bcc8da1645d5a3dcc720e1242c42da2ad11b7fa9d0e3fc95c2c474957fa9d9aa31013444bae4d785884b5dee35c4a8b9172d74bac41ae0295a8c19cd78da9dfec3)))
(br 74
(k 7 9 0xb9226ff1163fd46a58b2a8d9b070a730dfe30d7241c9920e77d063701131272569a48591b83b35461ee4b94151c4c98c2d363fc9fc2c4592718f392629cb35470761bf4266974d885c4c859594ad014dbfd4642c4b91651bfc93c1d861af3349c49cab211334bcb5d70d)
(br 66
(br 134
(k 6 10 0x3fd09568ef3fd4ea317246d4e6bb0c998ef8da122e48dd6483a4e8da671daa87fa0f21216778d17fcfd09217330a72e60e77c6eca9b2b22028da673d4a42375f53c86ca4855947480ae6aaeb)
(k 7 11 0x53937071363ad4f01058b0d720ef75a17334255a28c6b02cb354661c6c2e5e68b0ad7fbad4e404ef2126309d2e616808c120260d95ff3f0977f98e758c37bc4c8591b242c7838b980860b0d337fd55371d083b0d7230d4e1fea35691d41c20e728ec4d014d83fd4ea320ec30c3898c73de0e41c8dbbe621448dcc5018ea6eaafd))
(br 170
(k 7 11 0x5cc046898641d134b4839df314dbf468851bfcc74d89985358a6c4db453a2168b1ee859fec35cc7416230a6ceb999a21469b13654ae5870d04ccd1499171d798569a31d1af0d75868ab5462e44750d54b5d864043360e80cb4117073be62fd0d21ae730a34c987272ac342c546458b1369332c53a1ee45d6c63cbcd730c753665)
(k 7 12 0x11319b072262e513afc243aca34191b1fea383c0442e7e26e3642e6605ba2c9728e029b84854ae451a6d86275a31d051bfd5a40463c1c4e98f134dbf43fd4612ed76187310b8093f4b509899de974d8d1137214b5d70d)))))
(br 133
(br 77
(br 50
(k 6 9 0x23aef13386945504a0bde3a7d1063f5768e84d6434f11da7bf6028b1ee475017eb0c4c5fa3f68a524b925e75c4cabc066b0911d9992f7e895cbe1252494a8b2b35def25)
(k 7 11 0x1092221847740c942034f4587ecbcef11d35ca6f79286922c6bbdd87550ef3a855e030920289bf47bc944a9de20e263de4b454091d3f414def254e81b6033514342c747bc9573412127e87d0ef3a9ce8a203090eb1d226fd7f91d5c8c33048b0ef9998629ea2add1675868779d435d8284a8a810d799c3452ae64a51))
(k 7 10 0xcd2567d2267f8eebb2664450192bac448a6328692947bac4eec308b8084266e53418654ac3c8a5298b1429dd86b90ff22677d150d3e8ff063a29961214a991f5093fd76145a0945869f4398b732a6425f139ac25d6ad0f2514fa3bd322764a4d52584925425061f499425760a89966b273fd0926a92bdd86d7))
(br 117
(k 7 12 0x12a2c53653a7492ae4282699686ba8a5cd064a26d258e892b5c58a3b1309f92a3aef88bdca887d1853e5163a275630d090ab4569076530c5568a96ac61a3bca7136275ded18ebfc4952777925137214589b2e4c3495ee0d30d186ff12530d2ab996c04328d7928a4a571d4b44be4b514d88994a92a6d6e2e418d722e4639ba0c2b456ae65e58c4c2c6d62c4ad31b5ca70d78e9622268110ab997a6e6b09)
(br 121
(k 7 11 0x504a09632513a5c9371d0539ae7791f3bd37331364e89d528b73bccad18ebfc22e3a19ac724eb9a0a4b0113a6397249c5cb5d3e514d72e5624dc515369d266216423be8ab908b5cb1e3b111ae9387fcad6e1732b25f1314aa735e6a4743acb4215724e85ccbea32512b7f972978b9a0cd53709)
(k 7 13 0x5694e47458a3aa7345362264acb4fd1a2345066b8c129ea3075308d260add371d1066b8a34dac5764ac77176d712b6baa453bf44091d5291d4250a3a869294809d69a0da3ac04528ea514b6429b61bfc4755a618949fed71a24ae4a28a754068234509495624058612ba2c94c38ec4d36f71068e95a3de560692c64af70ad96c34275554194156bf44ea5a7bc7536ef)))))
(br 121
(br 137
(k 7 13 0x9d31c9391a549de4453611246c2456b444db0e6a345011323e98711a890930d9a4449b91f1d0f73be8b413456e5043be8a63c464a6515a6b856d1536514fa2229b9286b1ecbb35c3bce6ad153938b12049d9fa5e9b848651768f1fe9b619d4a08cd9a9352a663d0602928731f4c315e399866698c938ff2767e9b3be2295)
(k 7 10 0xd726c90a0cef29c58921419de6527e75976334c3478eb9b9357f8c318e9b88b1aec37f9963b011379a93793927335de06bab66b3708f808b749c60cd5072b12b8092b93bbcea4bd2b256b7257273be4b090a926dae50c4dbbe4e0faff334d726ac39b8495366199411d367513626cc347a6f5b26ed719a3ea565711))
(br 117
(k 7 12 0x4fa4e8bc448b8ad0b9a1a66d712fa1bbe2215b171620ad1f6867b6bc4477a6a5ba224dceb1d89bdc26e2b4d789cd43463a88bbcca44cef26a77b5c4cd1388a6ceb0915a2b4ca49d2b44ca1a5689c362301172418bb15ab920d014d8b72e4ad778833bc848a2ab6669b3a8c31535392199845a56535889594d870d0a677c5c61c452aff)
(br 137
(k 7 10 0x4048ba22ad4748899b2b1174455a446563452b8ebbc11a7d568cd1d43eab4668d29595bfc6b84a962d73d85452a28ceaff95b0c4c4d18e92f4750d8889518656c445ba22618eb1d7b88ecccc32425ad332986951a5488890ab51d9984754721619d5fe9b1fa10d4d9af11778b707d1d5360ae7d14d6f330695ba644fd1e7e895242754db0dfebb)
(k 7 9 0xca80a1a35e232b0d2588b78e88e9f49b9064756577c24ea22d2a2dc5ba3cd729247d493aa6c8ebbc7793688a5666ff04dc45ae116d72ec4a8ea9b0d79b89bac423e6ed726cea1622c66f0d484419361e4c7114acadfec3))))))))))
(br 82
(br 142
(br 104
(br 120
(br 133
(k 7 11 0x9b116578af2869d9fe57a2e6e8324641a6622546ef057cad060573cd1611d5757a0c28c7f8d87f45a3e6ec30aba790f08b9fadc0be7f26a73a588937c5c0be7f2246f57c9eb613aa32bc4ccce5ba870f49c4649dadd1649cfe19d5f3f4191b28c8b2bc51854d749d1b51650ca357c642ca3ceba4796e91328b750857d0cf327e8f2dca3419fe6eb3)
(k 6 9 0xa7458236868b4dbcc22c7f8d8ad99ca92367f065a18a94666e8b1193b8fe33a75e6b30a74589b2f64de968b7988b0d78d97ca189722caf95a0c23c57a0dd61aef31d68f45cdc8d92e57a9d86ff))
(br 135
(br 85
(k 6 10 0x4688baa68326c33acc4893646b2e160b3ae8b31ce2e1cd39a9c2d6ef50778989f9493bd0c53c8c548a99fc4d6e27441a44418eeaf16e89a86731123baa596ff)
(k 7 12 0x2744b9fe39adc85b04538a725d82232469cc41d06655ba2c6b94e3fc79cdd061274ea0d82eb12e116ff5b91b0da469134bbfc4ba75829b057c2c8d7a89703291a8cadd167308b4b88b39ca44ba75e622c4e8e6538a945a341cca1a2d6e05931d0ca1c2d5e837fb2c22de62bc859fc79a1654a2e6e8d90b39907232f332c8c93233c2d3ab3))
(br 85
(k 7 12 0x7f26c8d2dc8f83191b350e7199b9df0908f11e51a0e6e0c12be6f3305ba2c50abe6f157a88a88951adddf0b24614e7796e29cb784c8d134b92b44c4494b41b2d5e1cc7508b3b8a73986723ceac312e39a2e54841abc8b1ce8291ade660ef1f13947cdca707f1cd060fe4bcdd1e53b0dd6287392262ae776594e779cc226659dd86a90ee1cd4e6bc8e36ff)
(br 140
(br 127
(k 6 9 0x20d96af041cad3779a5c12e39b05364ac9b61841abd97271de4793622d4e22c5d4189b284a76087712e8f08b2e85d23d228309746a9d8622c6194b4e55e8318257a8596eb)
(k 7 11 0x9749c45d1459a74272aea2e6e1cc8322dde0c19bce5d70b1e7071e64de1675851bcc4e88f08f23a0c41b2e6eeba5828d1e4ebce4e08f7988f75cdcef0c383a1641d3726f3349de62b6ababb3775a0ce625e52ccb9b92b32e4ef313a47e8a091398cac3186cb9bbad2f09))
(br 145
(k 7 10 0x84a8c8b216759cc0b2a358a7430e0f1b1864d8cb26ca78d8c3305d614cc314b34adc4d996c145bfc5987fb0c29dfec175883c6ca5bfd16a10514ca4ec45e64dc9d3ae121361de534588b26d6e14e8b26d82f30834587d1d46d4db0c3bcce274a661badfe97)
(k 6 9 0x109859078dacc30dfe0d78ab0cb385a2c18245bfc32c25e63bd969712730e0e196658592742c41b2dfeaf058bbe128590b4e4659861fd832725dfeeb))))))
(br 119
(br 105
(br 89
(k 6 11 0x44c3295d3c83990a5d94682194ad465225a5414656229e4dc6c8d9199dc5de2fd176157179d93d4849bc4442ac442a843987356a46370913644d76424a09d44d8912150e3fa863707)
(k 7 10 0x4293746d463ad2ead0a98d8fd7885920e534ea6c83a361368d9b5e2a72127e92946e0e1330716241d1ba0bf44b96248c255a26f1b11694a370750aec4ed4e07d47c4dee53c539764586d4dac44593622e9ef17e850a831b29c2a6829b2ec91a2e0e12e5922c4b9b52113b4dcf24ad3b11e8246d2baac444ad2e26cda1b516b10bb8389323c97958854589722c9b36a8612b9))
(br 120
(br 93
(k 6 10 0x24b2b0fa4d9532ccdf1b2c61bd3713753d164d912d78dbf428e568d88b2844b9167d20c116d737a249b99bfc574fa14f4bd0cb7458b326d3225c45ac4aba366f26e670b)
(br 89
(k 7 9 0xa2c65173349ca0a4e4dc044d916f706f26c5a66aa0a241bcce4dc6f6b995fa80c6c23232a1c226ba2ac6fa7ade7e2328b99837d5ca7cdca793544c5e3613f4ce329b8aba7a2c26f3544a9e4da65ef0b)
(k 6 10 0x5388f29d1642d36eb0fa08b3de570b478549f47ba2d36a304fd3345a6e1623ca1873b99dc85c64216a1aad1642cde892469b75adc16f2345a66077256a794e468b256f70731fe2e5394f45c6d56b9)))
(br 140
(k 7 11 0x266514f78893f196f71168584b9cd973326684bad2225d42b71098587b9cd27658f74fc3f6622aaab9cd23334584588b244e654bdd5621245bdd42b30b37b90b998a321699a0dd62cccb3ac4793aa39383dd1ea332d5213a515ee9b212f30a37b8ad99c2c7ba12eb4bac43c8ff9f9073fe4e44dfa025c8e6d948e70b998cb2c44dee255a44558abaea8612bb)
(br 145
(br 85
(k 6 8 0x8aa9cb728c809417e88b504a790a5c3994525ca9a0a4aeb0b3809417e9ae05942a2c7353c6c5994625ca95b854ace4af7)
(k 7 11 0x2a454bfe7e4cd22b70a9455162a68214f1b3dc46d3f428cb46e2a8b80ae42a47d51915458eb53ac41fe4e921349214cc90a74b29b32d6e1161649994d3a9b29d6228299a6ca0a4e99b2d729712645966116b11223f91632ace3646c5bbac4ba2dfe1667f25c46cf74cd0a8aa2d72a1))
(br 85
(k 7 10 0x10b0a3858b92ce374f11585a361d6ff26250c2eba9923646dee46dfb25091284fd07f59c063717044c6d661671b5688dd54b7cd6221223caecb92ce023ac468569ccbbaac6c8dc5e42214599fc8daec75c5d4309051c2d139f9093f5760f2972a490a1273212bb758eb4ac1cca95b88ba14a91cd670b16e51c4dee08b3dc735c91729cd73dd66850f745845bdd66a91122b4ee0de896baee3741)
(k 7 11 0x3cceb32c4890a46cfeb31e629e75cfe163cdfe49d212660e0de4cc0636237350938d9e72120e1fde75d84aec428b33f92e14f3ae167fcfc3fc6d763ccb920e32acc46e164cdfe4860ebb45d946591624c3face362ddd717))))))
(br 89
(br 120
(br 133
(br 139
(k 7 11 0x4ad430ca2ecdc2ed6c56d37a5883224de45286a78d395841d0c7b9a72b10719c28458ff4b43c459bc22e86837a9b4a6ab62e48322686a7c8437885244895582249648cdccaa91a652cd314ba1a0ca5a7e8dcdcfe46c32d2c8dcdc6f15e7ba0eb61421bd3228a14399168913f98a8279112959ea915589fcdc36a0e3335)
(br 97
(k 6 9 0xb94588333d9c515190ba7f9fa36574449333557cdc4ad5f2726e8d91926b377989a9575b20ccef7)
(k 7 12 0x53d2b2ba54cdcad89abd69e959354ae6f4108743ece20226eb6a1cfc379734f5b9192bb5b083aecac3392114647cd4be5cd3dee53c3794f4accaa90a2c669f3511e23e568c8a129829945123cc2454679945591225daa49ad0ccb5d9ba2c27f4324f2b4194f0a7a2cd39fadd2726a4fd4153e6220c5f95bdeb6808ae86554d3d350bb28c8e57cae6e99)))
(k 7 11 0x92c8c9089b99844d0e2e92c6c46e6e187374967e93846c8926d2b9fa4f258094326d1915b5b93656d532587bcc8da463ccb78789b46d2b80854a6b251370f08926e468d8a949657014c88c99c8cc8cf346c1124dcd6468dc058646c11f4b9acae2ef7))
(br 105
(br 131
(k 7 11 0x11b08b4890b52d435d2968d94b46e6222d6250d3d092961fe37410a13dd1646cf7a089b906651228f142a0ae6132b14f52e261528f0a150696834c94b54d0b53ca1a6ea7975161174b538bb52c194b95dd1e1321050c55578583fa443f87f459949d116b9a5a3717)
(k 7 12 0x13729ca08ad48d2446d22588b1a1c5c90845d05212dca755823d04a0c8572f515a2de9e16253262652b66e5062e17247cfd5712250adca0c9deb0b10a4acab48885508ab48447956485734f15a90cdc244855591e215732b848859368725628535486168324e399528f4c8979cc33ae48f17c9ea33372668b8428b29acc4b12852185d3c2e48f2ad0a54cad16f7))
(br 85
(br 123
(br 84
(k 6 10 0x224852027f10a164ea224e61115064a5c944ee53cac88f28cc49bc843391f412371132a2c1dca2a0826d13279dc7332a64224e622c85338651d489121446aa14682853b91b19c9baaaa0a14fec3)
(br 154
(k 7 10 0x18755187411418b9867f0a29088f2de8288a028b1013994142a6445ca29091b226672de8218713889234ad4b809e40f4cd3f8f24dc85a268b87ac4ccf411370142a8489a0230d4f0fe85334739b8730ce88b363291)
(k 7 10 0x26e899971920219522fd2264265652e2eb729e24632858856191628309958a0c2c668cd48c662e591fa8ca161864dc2c3f90b134ae82888329fc42eae9796e7906785a15435d08b5b83f933134ae1721)))
(k 6 8 0x26e22e7e203171419a8488feada4cde370b0a0a6317858a952454b5cae952146933122e84a45fb0f))
(br 80
(k 7 10 0x93c1c4649b8986d85bdc15b37858458ff491173fcde0e7bc6c44ccb7b9073de1e09989a4aa1a170f8d90f1161dd765255d484ff090fe22c9b0724e22d270fe3cd170baea4222685d766af79b9948591b22cbb8390b7b88da127f21684aec26e0e85a2c42d0af79183b9368522c1b4deae86d92a128b9fe1eb9)
(br 135
(k 7 10 0x1bc3ccb748a2c9915e8b8cb8493242c65bf4b745cdc52616048c652185bde52731073ccb64651622c993cc8c99e1656cd70ce8bc65969d0773d6167e82c4da8b5bae44588ba0a668491b8b8a09230b216425234916e85c84e65251726684a2e914445b93685c853a1fb312871109b1eeb742e828490b8bc857279)
(k 6 9 0x4e8589ce2f0b24ef30afa5c1c1cd228b89d0ba1653a4f20e3396e47b3419c8f2de1673458669949a9cd86f7))))))
(br 84
(br 120
(k 7 14 0x799dc4b91630c55bfc5d9170b3dcef2b2164ddd61172b798eb04fcca2ecdd16f311179a16d35b90b3cc42cf795b4d728f02028945adc7b89f9ee7727f4f2232b45ae5e643d017588908b8d8f795ae55622c959f446dfe87a02895d93f46c9ba2d0103eccd164dc45ae67e12b2fa02898dbfc3b88b3e88c97d3740512f761b5c35d7611b93c050b3fc92a02f761885a1e750a66d0f761a15729b)
(br 105
(k 6 8 0xf712645c1c898a0cae0e245212564ce6f11799111168992150656f741d728f2222e5ee30c8b4ae0e9b)
(br 85
(k 7 11 0x237370cb3f85cc4226261964d996174111b3b9414493f48417565d062f1b8588f26dd7011722e42163657b2e8216e283335cb5c99a3d1626d3223c2255e87a36cb282b98b91b0774690ab90895781d682778db2c8da6d86ff10a4acee28c4690ab96b9132e51e08dd050ac34d839a2499a6e444918c839a2485a09bc9914b404853b890aa610b28d062e7344b0d96f7)
(k 7 11 0xc32c41eea358a3c2c461917377b8619174118645ac5fecb1623fd1b6191b14645bfd9609fc0507798ff65a2c3dc8b80b0d732308b5c899a8290a2c399271765c3c1d645ac51e22cc34d8798731f4c37bcdd9607d65c2c61bfc99bcc95936f71e64d94145d2165c3d7297))))
(br 79
(br 105
(k 6 8 0x3dc1e72b61bc4849378bab48792779861bcde27ba6c26e8b858f78484466ef312b938286b3359bc2d868f109758c1485e6a7)
(br 120
(k 6 10 0x92bcc495e620ca315d7ba2e1642e2e14eeb9aac410b959368b79ae442e564daec26b01959374ac9b8af93cd420c972329acde57117989ab5dee0f31168f9acdc23e6e25d721e69722caf41cae16c3)
(k 7 13 0x12724ebb3dc12e5dc9d7283927172accd612f319626b0979825caf426574911bac9273dd1ba0cd5870b0cb4e8f312b35c7750d861dc7d65c2d7230ca0829e2a8b18665a5e020a285c2483b0d82b946861c1c458f735d0761c2c30def3526a9092b26e128389b7b8404db3548616b950c8c11ef3849ee32d0b3ae2e08347bac47bde6b192ba32e12172f3538162832353a5cb2e2f0f)))
(br 144
(br 105
(k 6 9 0x3dc8bcdc9ba167ba3c879ee9b1e63ccf587a9c14e4d9cd826197617665234a15c860a9c5da84bb07)
(br 120
(k 6 10 0xa7075b0d1e5388db0cf36bcd479a1f430bb1415ca5cf795c2c478f36b87a912eb3cd4eb70ae94f0fa1a0220d015d89735cf76190b3dd0127e1de1687d0d729b)
(k 7 12 0x46c8da965dbcc5d9fc305e630d068d0f59b8d74dc4ad0653a3499addfe187377b87bcae16ab2122ae020b795a6f097985bae49b7b8c32e4a707760b2c53860a3597350a125d82619769b1562353653996b77f85b9eeb91434b9015b9ee2dcee9b858a728685af6b91726189b42d76a183c8c7985bae4bb838a1c2dae53884b04bb286b94d8a12e4c124679a869b11a3cd4332add970f)))
(br 105
(k 5 7 0x61bc5070f14f52b4194b83ae416f37849fa52e0ea7)
(br 120
(k 6 9 0x5ca6aab1352dd1e20d730b085a3ca7588d729d6eeb2164d49a8da1734b7fd0d061379abfc1950625c7aa0c419966a56cdb0b4785746da1d2c8dcd5aec3)
(k 7 10 0xff32ceb4d42128da3c47b04d761c2c2ddd6405092929aa86163f46b94f1b3dceb10625c2ca151e4cd1b6bc2e82ab14e42ceb6b933266fd50d970f0c119aa1558b714eb10a720eba39b05d6424f70ceff41c3fe96d71064ba3d8612f093f4a5aba25ea6f7043e8683ae9439c858a0ca1a5bfd9719)))))))))
(br 126
(br 139
(br 120
(br 97
(k 6 10 0x13945c1c8f236839073d5f63ed3ea7202232832bd1b8389f40413e80cd4f24d50632abdf6b3052cbe5c8854d5068b9993541e36d7)
(k 7 13 0x2c443d4e7785c912d78daac4d63e4e49551c2c43dea4ed0610143d633992614d06955792529e53d17390809064fa2e7e8dcd572fb1f63ec835cb4c28301939392968b4ee0e8793541c83a7d0143c5265292a6a11729a986524b4f226824a45b4fb5e3613f3b6989da9e7ad04948d30ceaf9c93b8095c4ed2287ac443dea0a6d39da7df649c93ca424e811a97249d37449072252b391279ac0616b3))
(br 105
(br 92
(k 5 7 0x41cfb04aa3429a0672832762054e7d8b159c3c4b9263052aad)
(k 7 10 0x2268110740b0c40a522449f8dac4465228784ed064094d194fb048ca261951944d8244c329298cbec9cc1d869514e418836087308314e739b93589b052a46c28c9f8d956c177ab48d8899e489a24e6226895588c90a8acec8c84ad0627390b094d3d273199da7d020e69ca52ad0b89ce6a949e4b890b399949da53194891b4dc9a93b131254f4ad2568216f9ca1e738cced62b3))
(br 125
(br 128
(k 6 10 0x40ce4619673d17230c46d8651408894a84aabc4ab0ccb2529e9da6e2046195e8d9ca7b4d11b57892cfcaf15a44b3513598f715266a4b1b61d045995e1eeab61845cfd7335)
(br 96
(k 6 8 0x30c4a5ee830839295e4a6962b5258d9cc4a84ab0e9e495ea51d2589a1e9729aa494917232a0430cca95ac84fb0e5315)
(br 88
(k 5 7 0xaf22c87acc5798643d168d07561a5c2752e283634ed162b494bd489c65ee2549cb2d5e83)
(k 7 11 0x13965abc4f91ec30f219aaf56a723d61eb309dc3c5851941a2739658f70f539c3c458e69f135b09ea44d2e835c88ccecf70ceaf15e9f12f7aa770f5989523c7ba0c3381dd969720dee4ec5391a6757ce49f95e7ba369f61a0444d5e24a9aa52652527912fb8a53195984a8654651f3f033a04ab9c92524b29b1abc9aa729492a157394a596f726a94c6d8691))))
(br 85
(br 160
(k 7 11 0x41912d73bc56865d75498788519a8b6bacc2ccea32e1e22c8f0ce579167715e896baa41e6921670b44e6a224691e52a195530121e4189756b04658af3dd0615f2509dc9596f7286ff266578957bc4e7252c6596689cfc65c6cef1666593589bde020f533ace4ecf585acc7aa7650dfecb87816e66cb0b333c6c0cb0b599868b28c44c6f65abdae81)
(k 7 11 0x57bfcd72026bc6c1028d9ac4c5691b106af6b84ac953580c2c1e502226b33bca92b877d8d13a987ba0cc114e56a4444def014684092b3910159bdd872315e2354e13940a030b6b8d74bc24a6715a7aa125f48a030b5984a9a41cd434ceb294c2c949524aa35970f1666589534861a565260857b2c7bb0d3943c6598654b5d0319))
(br 135
(k 7 13 0x286506b68d8939af39051196b3251024ed05291014de82949e616b31fe808ff6088d287194084bae4859944de728aa36b22cc42e66919668113d93b065249ca913b16502289cc7aa4e6310254ccc27a9ba0666b71274ec6f2748b4088526e7aa767349cf2b3106499169392ec1a0892bd53d2771927a4ee327aa3562cb)
(k 7 10 0x4aab45c94e22c9e94e4ac6e0ec327628e4e28dfecb080c9d96970569af4b12a54cee82204b10812c6273935d6623d293fc2968b41b5d86058a0e4e2bdfe4a44a58697186837bd1c20e4e1026f898af16558a0dff39146578913048141b5d9719))))))
(br 119
(br 145
(k 7 11 0x839327d94f590ab3ec8dbc56619cd353cd41628334d367d919658d314189bdd574716649c976585386d4db04b36989b9ef1b7da7c29da61a64bac41f5a6c14d853b4e36182a7505561139fa5cf719b1b7dab432d2e11665d3d3b9f9ee93937194ab166f12343c4ab59d063701)
(k 7 9 0x2ecad69a66fb099aeda7070ce609161af336593b6993351cbb1a73b7dc642cdf629da62ac59b4cfb5690749c41de241da6b35d82ee82ab03c8de4159bc5af1b022576d78d81af355dc6de2212bb1771b44e32ff))
(br 89
(br 133
(br 154
(k 6 10 0x11b3dc9f9137bce44588ba0b5d011ee0cb375da724fe02fb2468d9373de625891b0cf13a0814c81a08a22045132cdd7629e89d0672d309928c5346cca53d279c861c9e02f1)
(k 7 12 0x15a2b4d78dcdc1299ba5e655dbec24a7dca4a224a999f7311f7293287dca4f224e6b96e9b2b44089d93bd6830f22a15a32cdca0c1d769c87aa1cab99cb787b4c4ce1e4050f8d87dc3e52202c393bc498a523ee820a244e82fb1297d913a0b4c9b92a91a4ef19c88abd5091f6aea82194c2aba511063c52a6794cc61e506033f))
(k 7 11 0x1871906f8d91b69c1c1e3370bb78c1e2a8c817cf278a7cad20ebb8dbec334f18d93b699153c53b7d9414cca0879504f16bc6c4f9379db4c9793729c6710a39c1c83bc676fba4c3c1168334c84a26ab7b90110a44d0133bdc8d9fc8aa721e5413c6028b7d93f2aebb2ae153639bc6c335f620cab49537848514cefb16e3384ca44aea0986ab89815d4130e26ab80bde6b23))
(br 84
(k 7 10 0x1961369f5c8f725d86fb2360c355d062622665d046bb0e32ff21e3ec4d9970f9890f2acc322ab2bee722acfb23c89a6ccba0c2c2ee8235e362c2d7404809762871b495af418584dc0465a34489764fe02ab2725dbfc4dbde46186d709b5d92747e030b78855ccebb1e28988b80cfc3b8bb9bc6cf712e33880ae5163c5010eecb578579dc4a99d76157397bc2df735)
(k 6 9 0x30d9619649d72c34690922c65b0d066993730de30b0973dcbb8482e4f19fc8e2a3c5010b93c67f671a7370ad23d62f785839ae42e4b648b0cbb2c461bc636fb)))))
(br 102
(br 89
(br 125
(br 154
(k 7 11 0x19d1723c45d199caac88a173326e3390b14c486a66740aec243372891740abc204a18485092214491284ceab23e320f2912328310b4bcf2ad88bdc2ba12aa8752245d8ab18cce81a084a94e4dc44f218c1dca73199d4229ca3c46331b0ce7b91b4ac4dd1b3c9ee9319e22257410899cb0c918b8f72bcbb14cf308b2ee7e4e52b7b99e16f1)
(k 7 11 0x1073dc87ab2f312f3cadb1122a30e224948bc041967aa2c4682a91767b891285213c62e4fd1b3dc87c5e8212a54d1623191ee3dc678d833c6de62033d3de2eef1ee245414e833c3ea6194831ee849dc849fe6e21e534dc4590f33aae2a12b404f31e2679fa2c55d0745895d5cce15c409dc870877899e7ebb13f4aeae9b921838486af3f33abc0cf2595bde8b0b))
(br 120
(k 7 10 0x959df172364584dc944de373561849d2b34c944d6564964ec379c44506564ae5288a4649c9b79c3c445234594e26d870727279976809012525da02ef2532b27f214592b15f216185b9de20cf319dee0a6bb3ce6e8b0ce20e4e232837b83fbce6ec323295c5e6b0b)
(br 85
(k 6 9 0x2370b24a8b89b85c3c5050b12319929199a911095c969e19daf0b45840943358490910711465012164f5359189111348e6a838c99d86f7)
(k 7 10 0x4ce5288c1c4593561bdc339336ba0e257254d5ef0b2124e93788a52425e6426162230907346e2f01454f30f24aa08f71097bd4c929254da170f24e779099a9258590724e9abcc849095d9170b29cdd022ecf306f8a88b919338ca1f072264953595a160d72e8cf0b4591961bde5242477c54799de21f1785c944961641e324961f2921645dee4052577d04779194de16187197bcd636a1))))
(br 97
(br 84
(k 4 5 0x202ab1564055e4bbec7d9569b)
(br 139
(k 6 11 0x1419abfc7fa0f191377fa0ef111afb1e2918579ee8dcd5f625c8f8092b2450145878c2c8dc1d3ea129c3fd0742e6e3dd07918ff41e3242d192171525648cd5f695)
(k 7 10 0x42cf303ca8632ff41c3c8fe1de7e4fd2e579117583baec464eeaf8dbec455094d6163dd0791a32445072530b12b2b33785cd5e29f12b26e1609795a6ef1798772331f4dc8ca3dfe28a9ba85193c60e3cc78c2c8da32508af78c1d3e10b235561b5428cbfc8cc1c1fc29a5e7e11a738d91957bed2b21)))
(br 93
(br 119
(k 7 10 0x46e172545479c241172909139a0c33a861642441d0445a12a17fc64465357f894a428b0994a91222c9919d433585bc44bd0224b099ba360a18ca43411418ca43357f9213c4908f19aa0c0e721a2935789dc92a8a2af214d5fe02052a53b1c85e29724a8acde16fb)
(br 79
(k 4 6 0x12579a168390720e9bbce12a1)
(br 74
(k 7 10 0x9bbcc5090b26de2991fe35e162860e8b11b4da3219d1909740bc48c8eea19a8972bc509328b09ac7d07b1823bfcab0899abc67e6785bec808a1252f18388c9e2a0cd5fe2ac559e22acf133a2c559294d5e299858a0c6446cf14de23350c641d064c806279409dc4fd0234a5ca63fcf133c2df72b)
(k 6 8 0x3fc465070b041a0251195f641d0b78a6c4d92f7987f283197f891cbe0e1e2559dc3b9064da5c80c1ca0b5e16a1))))
(br 91
(k 6 10 0x8c93f78a026bc2c7fa02eb11142ca5c1de2f3053bfc539aef1758a713589a05571707baad1ea908aa430b3dd014d9012b4456028d75828c2ca3122eb8c88b05145cd50120285bade2ef)
(k 7 12 0x3c422f134acf74a844e2f013ddaeab22641889c5d2b2652a6b8952ac4ae6af151c2c20e4211f35e6a8b2566bc95e2f310741a0242de65392f0f39aa3450c6456945839160ee6755c2c3c4ff236864466a8c855cce8385cad2a21646a548b03c9fc8d4aa4e2e44429c0552fb)))))
(br 122
(br 139
(br 70
(k 7 12 0x8aabc87a2c568af418a745bac569ae68a8c1e30b3dc90a2b0f5594b2529ac844b917157d84193f294851508327cda78cd5d6b9090a127ba1e2566bc2e2a8124284a1ed15591329cd714e6ba2dd6b70af3acfb3de8e49d15959ae49c689cc2c682a6c64a1c8458c561ecb1ee2aceb32d5e26f093c485c56561f7211d7093dc7dc541431585a6af14f9150ce45ccdaec3)
(br 91
(k 6 9 0x2e458a82cb06d658879ce17190919a50b65a5ca121e8c8eb3dc91a570fa98eb46459c3e5e43c539ae59a74ada090f0ee59a747bab616ab10f3dd6621eb34e813b3159c3e16116a735dd6f1)
(br 133
(br 86
(k 5 9 0x22a87bed2e22afb4fa0ca32ac7da1e0e63fc3c39bdd56b3)
(k 7 12 0x21e8cd049b9e3350af28e82478d743e6e504c3789f409141c64a1478d743d5621eb3788911e494a56878c39ba84619a24ad66f18a9190af8abec609970f12b61bc4fa30c8abed1918214d6620ccb142b35cc3c4592b61841bdd0f59bc4db4d0d716620ccb2ce4b0f3c6b2162658f159cac55b5c5c8d12c4b94187320d9626235e4a85107270b2589ccf159c3e823ed193c6529d))
(br 63
(k 7 10 0x5c95a89aac2864644d568789d1ee3de9a5753b2b78acc789137b9aec3126618b93c53741878cad1e6b856a84ab15b1989bac87a428a8932ac8b27d723449f2bc8b5893f3dd4b61894bdc56c8430cdaf19a8a5bdd211670f13e6189d58bc632fb)
(k 7 11 0x27441baca310f24df628c9327dd655b041069f4e84f9b69a1069d58b2c759eec321e1e26d0e6ad7b946256f71f61cd970f4eacc3c50f5999635cf143dd621230dd61d6ada0aac3ad5b2313f75855a0c6d7bbec3ac30dd645cfc61bddf6f19a878ac4788c11067d9e2c3ae9f45047d9d74d608af1ccf1599b4588fb59a7443df62add659ab63263)))))
(br 104
(br 133
(k 7 12 0xaf618b72ce1f255048a865abc4ad06b787839cc5157d9e27d06d948949b4e6252f7252af1e88b26eaf8a857ca47d88b9bc544597422a8b6188b5995e6d509334e42bd43155583e8c3106b336ca44596620d6e1f55f1578d344c432c96b22a725a09410af2cdef297d92942492925a0c3c94a8339558489072978a742752b51878a8c6d09999cf7948599aa15860fe3dd463d1b56e8d)
(k 7 11 0x7f26cb71f7071562bc9cbddf7130eb32c7b93ab3939293c4a69b45061e43d6644d0f58a75363accb28c3990285107419369d0f783842cd612c346907226f75bc8c8993549e1241c2c48d4ec2646425f62dc5bcdc495629d87bcc919867d861996f713a25cb746c862632c11b4365d042dc8d65c861eff))
(br 89
(br 133
(k 7 11 0x2ac589431521e95887c643390741caebaf108cd06a608b7bc65e21730f10619d22fb1194a522d315e4cd3f49e5249cb75ca8449e7e22cd39589f244bb0fb30cfe839488b20e32f1a69b47d9416981cd32d32669f879285eefb9483394984c3c5bb4c2666af755ab44fcab12240b4c9c9eefb9494905941ac493a1e43e7e4665681a0949464a4ca5e29d)
(k 7 13 0x1a64553315a789773f8cbec619f7132562ecf77d83c4ad8acac4e8418e6993ed5b2169c1c7d83de32fb2530724a34ca15cc3c7da1e83bc4da0938bb29da7291a6b990c1c22d6e699415c8a0b4d570f9e869c1cf727e7bbec0b7a0b4d09879097baad5a232fb44c7892b69c1c9288b27b271e2b734e830f4ec8c8c884cd5197d925534a696eb924a90a761ef3))
(br 79
(br 133
(k 7 11 0x4252511e3ed72ad1a621e69d05020fa618cb23e1341036a864b599b846506b14e820cfb151874178d7449d1540828caf409f66e16225457a05431594887a4f254557226c146833eac4b9136c378d343dd1626ef7618b91e6618c33cd0623da6286b3378493f186f77d86d05320cd39fbec36b0de335)
(k 7 11 0x1e208330e7e569a72b8abec3c5863dc7bc85f7071724adee12e5dcd49fc54485d6204a6bc49d9f8ad7bc65f62eccb34e1e4245dc860f2305ccfe2a3ee0e464205a759484938c12ee6e3ed733584a1ef3))
(br 144
(k 7 12 0x6597661bfc3c4fb30dff3504acf343d2efb5c8832322bdf669bcd868d0ffa083edff4160ab4504fe4a4c321f41698ba2e4f10bb30d368c8cb5bbfc3ce127fcd469ca4da1a643d070cb8cbfd8241c32e470f5bd053a1f630e0e30dfe671f67ba0e30dfe83065ade470f20e9abcd1a8b)
(k 7 13 0x993ed294648c9f735058ca5f715133252bb1433949e160285764bae4ab85c94ff879392ed0f252fb1ee93bfe321767592efb1f6698d35cbcc12e45ae5624dd830b057bed195891917657c2cd350ca62b4d1f6455a68c858c3c58a4e7b9e3197f8af23c5466aa0836a86b20d34ba04fb370b112e41bde32ff15aab025cd3349f515505355dbc6175d))))))
(br 138
(br 86
(br 125
(br 104
(k 5 7 0x10b1de42e3226d0b27d432923642cfe4644a5430b57acc4dd291671b3f9134252eb1)
(br 89
(k 6 9 0x34c699e48ba52a1117699de8c9a469a3212250ca5172bd4c45cf246d429f06995e99908651e6220ff3b43d2206557ca5430b176464ef4d4a18d9a634e2eb1)
(k 7 12 0x25c91929349234a6a685aecc11a68c820e2291aecae276c1468bb25d620759fa1e9734c3ba0eac8cebb2be172b0b19a8c1468af858c10a653ac5a71723646c39cdda621e57ca47346c486524ee2ed3608468f27f10b87a5d729f0499fc738d9092b2a6a52c109b9f860d649399ae52e2c45886d8888b9266923642b96991117789ca42e489ca52e4266f0b5d9212c458a43171353ac45d6ef)))
(k 7 11 0x34c60bcc559a6991a6a745c233097590921ea7798959d70969a7c58a2234e168b90f3cd0b142d34c8a12acd384acc4652e5082be171912946d66a183b445990b5d9d6046cd63675c244461268c2d5646c1833584bcc338fa848eb156a368c2e3224e29dd7010c13e93228da30b9185ca2e304b12865288c1c45c8bd3446cd58223735588514f32f27cb188c25a6ef))
(br 70
(br 139
(br 125
(k 7 13 0x236ab0a68b1cc93126d32361439b8b71b1825cd8d16107630a95c9ce1e30487ae5a608358a54a1b2d5f31049cae1e20e8332d5e14eb969cec14c78cad7214cd320d62eb067538974789cabd4212e4055ecb5488f11e4d1027d0fe60ae46988157a853e15e831421fc7360a7c57c052ac3)
(k 6 8 0x53b4d370b969bbc46c5cc9d97011d632e030f0d777820d8630cb9a6cade30b18642c4595e8db0de219c5c8e65788b61a0da707))
(br 119
(k 7 11 0x11622e56d31221fd062369f5c93144d82fb1967593f46cb710a2994d4d4ce19d6eeb4582996eeb53899d35130530a667a688358badf72313645858a3c58c6e122e64629eb91622e58309698d31a645a5c4d9294bb04698a7a2cd33384acd54d4bae5f6f30b730546758b72c4799aec13e879ae44deaaeb11960b5d1629b1984826de645a5df70b)
(br 84
(k 6 9 0xee65bad8701061cade30b172658f1196b13e8cb0ee65a0e6bae51620e2e5aef161bcc478cb2e6465661623657b2c40422e7ef329ae66afb)
(br 79
(k 7 10 0x8390b3ce12284957db0429cf1425d6426164d495c244d516f143de641c83ca43ae9b2b11b298533fcd5f6b9078cae02798a3a6f2927ea38d32be6f357d9298387da6e789a7292525ca6e205e34d24e83c847da6e78cd616c3)
(k 7 11 0x43d0714d5c833a1e83ae652fb13641d065cc2c53a52788fb43d1f41ca1a3e95a0f2f0b79db0572f31e63cc29ed35cc1d165384da0eb927653e52c17d90740441df6f361847972f341c3392e2bc976190f2bcd39d825d632975bec186d3838589643fa0c34d82677d893b4c19da64592e3c55efb79850b0c4b9a657916b11a69b88319df6c185d765695)))))
(br 62
(br 119
(br 120
(k 5 8 0x8b94841a2e9aeb35c29e95a2df60ce45d35d669ae48390788833bac0dea9accc616bb)
(k 7 11 0x129075ca5770b0a6c0572608eb0b975c2d432325222c50aec94b0422d06b17985d850aecb1176799aec1aeca4588d7689834d85c64428fe45822c9729d3c4b9272b5c829de68b246949e612a40bce16976094d1728da6f110eba6865d3ceb9bca44c52b5c8a7a269794a6f0b5dbec27cc109395ae62e284b90d22e69ac1050d35025cac5e62e622d3))
(br 104
(k 6 8 0x232232c350c1c46caf22e5208b2be9b2b85bc41ce1646443e529b15e4dc2d821fc1fd06af1428b588eb2228b92b85abc9f936549298ca5d86fb)
(br 139
(k 6 9 0x42d2343c7590761853656c385bc41e28b58895618c3548cb08f5ca2c41996af06757b0e16fb0a6cade227ca730414d3e5392ac3033d3656b97d8b90b9a68b9aca8461bc60ed3)
(k 7 12 0x47b4c85bed1908f1869b186d779a1630d2342d117dbc491a223ec2a4d378c448c8d32bd1178bcc8ca1e698a14dc22c972989533a0460a3df64dc4d9115652abb26e4dd06c378c2eba1422a4b75cc8c42d4269c1c2e5a68cbcc30d4258869a844b8cf1940860c651e1163f8c14bc2cd35cbec3ee32938bb30cb90baaf8590b28efb69857bad0b27e4595ef320ed354bc69b2b))))
(br 158
(br 121
(k 6 9 0x1191d69ad4c8cb0c9294e879357da3246c9b23c4d582a769a7c23d1b8c8b98789aa335323c9ac6df6b323214eb125e2148722d62b969846d3ec1236b32c5f6ef)
(k 7 10 0x29da71722e0b7458a74f8a961c8dd70104fc45a63ac3ad723ad572380bbc0efaa8c395c45a70709f2c5d62ec549a2eb27e9ac6d861a7530d3598ef34d829f0b38d9a61fc4193ed350ac4548651e4a146e6a1069c8814fa85a6c38b89f13e59b0c4d836b2d522cca769859a7cb177d5622fb))
(br 166
(br 54
(br 120
(br 105
(k 5 9 0x9b1732b11e23e564ad670b0bb26e53b0d3e7793b598531665ccae2efb08b618f34ae4f07)
(k 7 11 0x26c4dae4b309b4bb0c35ddebb1f68b8bb77bac26c95ace1e1a2c32dc4daa5d62dcb91d67da16c34b90b3ec90a57073bd77630fb14faac2cf31e6d7998f342d071aeef12e41d8c9b96e839af4b5d8b926c5ba2eb335e1e16e95c3c5b962ef0ef5c9863bd6f7f10b5c96f1775a2c5b8a7a2d7205345ae5f620c9b2dc35d16b9798d71fc2dd179d9ae8b5990b3cd3b21ed75d825c839585323e6f0b3ed873f))
(br 80
(br 92
(k 6 9 0x5dc1ca1c2c3be16eb045cbde63adde3ae172320e79a170f13642d172985d92f2b41d2a45c27f3545ca69f09741d1729c2cfefb1f63ccfb3bd361f6eb48e5622efb0fe4b91f0ba7861a560ed3)
(k 7 12 0x18669c1cfb1ae43de63450f186d3838c37d88b34cb70fb41da6b3216699e67dabc93aec8388bb4df6c30d14654e2eddeeba9897accc31d61a6b330e2e5321675ade6e811a642c42c9b4bbec4ade683b4d868f))
(k 7 11 0x3ac5cbcc6b9730b1a30922e4092529d1722d724bc3c5c90b598b9778c3688971861fd733f12f09166688feaf1ebec2427314e4da04599868f1214adf6425deb9aab4c30df616e9b186a71f6b340841da687833aed3b3adf7210ef41da607f4f98667097858976194df71121e2566713630d2e537dc05727921623d222a6f31a64d9070b0fb49536bb1f6b34090742475bed621d70b16657beda319)))
(k 7 11 0x464d317669c1c1dd423c8bb1e5d6fb12a688fb3c8a93bca72cc60a5441b4632730c345830e168b758f3212eb8c88b232eb2cc3f92ec37d8a169a3c405d68590908b6bc2dde1de7908b2ec3babe16a10af509831907f5787f75b45f6ab22e4f9de1d622de669adc42d0745b0d1e30c69c5c61a7c5dbbd42105251066186722e1623c7f22cd24ac42d5f0748935663ac6b98675a2c7d92b0d28385abda2f1))
(br 120
(k 7 11 0x3ec4d4b745bcc7d8b77990b26e22e8683c3d6626c4d93759c2c1372b45c1d773b097a2c97c1d7616e8b79b5c8393f7d85f26b3720e16c31865b8b92dcc34b8ef5d820ca6950f39aae4c321e77a2eb745bac4d5e609f20e2efb11f0b41d8642c30cce798954fbee7647c14d6245d86fb42dd6d3)
(br 125
(k 7 10 0x2e492a571742c61840bcea6117508cb6127650cae6e27c90bcd73351555cc447592a50883c2c57a171359853d435309b50a7d72256d31176994c34e5677bcd621fc9b15e9fc2c2852a11ea14fb4d8729)
(k 7 9 0x5dc1c2eceb94c2c4248b858bb08b6b8ef759a30b94c644ac5cc456622d7613b44d672927e4588b5b952b979c3c29ca18b91177877ca44ad868f1368fa9e77a56b979853cf2288b345d0222ec342d43294460ed3))))))))
(k 0 0 0x0))))))
(br 102
(br 136
(br 74
(br 76
(k 7 10 0x2bc95906bb15e568611ff2b136c74189b9fe63aec43cf330d8e116f330c9395abcf2fb09f28e1626a797990d1f64dcd485a0d76f11e230cee11b4ce6afb3c65635c618c77dcad52090d047b30d8efb226a68c338bdd364ac959e4908bb35e6a4cd0f95d044fa565dbc616ab)
(br 58
(br 125
(k 7 10 0x515353ca6c25d36a926a1ed520a67b4daac2a52642d564d4439ef3f4ac21e53a08793db1d36b918e039cd65a6125c959e55a4ac2ba173531d56bb13341d522dac74d91b8c89b26f0b8a93741c5690ba79310af4f4da333fa289baec4db1c19d761e54163d3c18e8d9855a46e32730f241bde6ab3)
(k 6 10 0xb345c1eeb38ca828308b5da5c22d361169b5dbc48590f42ca0a16ff21a9abde662869ba56a0bfcf71670b45846566f73c62eab))
(br 64
(k 7 11 0x26c79abcbb22e4190737acc14d365789b0f39694d762bd869712e7b8979f897958a094c419ed8e1e5761c495cd420e570b0ca9b5787ba6e29f3fa2c2c4acf241cd566fb2162564dc95e620c9abcdf6136830a64da5d7624aa2c9c95cd437a6ca292b9ac2d66f11f67898612d50586ff3dc3ba56fb9a8f7078a6641b1cf6fb30d364cc9994c4cd416b9bc908bb9a8bb2be56fb12b9b8af4b89f7bb0e16ab)
(k 7 12 0xfb24aa2bc42cc968f2bb87879abca2a4ab378c9c2ce1e35d2b22d2530d562cdf643cfb4ad0d3c855c052124f2ba08b3435e30b1f644cc33ed8e51d0f8b8ff3ee5621f170b32bcab7dcae4a4ae1a1073ed76c70b37ba0e31df747a28a2bec1872d7db1c43df717186186c77dcae9b19))))
(br 84
(br 95
(br 58
(k 6 9 0x9fa1b23173331337f9eeab1fe40616a320e1231711d9aa2deeb30a348e9e4d6824352b26af799bac1733f8a82ce8e80cfe8a264b34ce6afb)
(k 7 12 0x4049190d4fc4fd227b99bac266d74593a11d42d163d8e73348aac4ad0135d162367b1f6ab489254eacc8ea024b93e4952b0f726cd53f48b0c1ef254d47b9f73f228809af251af352a84cd16d70eb3dd364598c8090185a8c9b9f67bacc9585741e02c332a043de16759f61ae8b0fa9b0716baae6623686a6cab919461548aa6a4d12b7dcfd8699))
(br 85
(k 6 9 0x59975151161ae814d8993dcfb479543ed2224442cc348bed6647901166c316625cf735d370b409944c8809edf6505171416ba2c499164dbed721358b8d745bdc22e6a9f863d1535af8c799bed6675)
(k 7 11 0x5c98e8a8ad9a954539664fd36569144d8ad42d667511631d1e2ccaf4989311648acc958f79f8c31ed8e9b23d0218e9b13f99a2a18e1dd173fa2accea650fb464ba3cc5ca5a85986fb8a8fb24cc307b7d91e42cf73ed0f3cd366ba04ca26cea97)))
(br 76
(br 99
(k 6 8 0xf179adc6195620d357da9c455354189720d762ec50e429aa0df6283350b74d626f7242fb55ab415a3aa3b13558f778841a6a4850a3aaac0eb2128735419452833589ab5f69b)
(k 7 11 0xb70d751afc23c9b5585bb5c579ae42d769b788c310b519d72b10b55946d713f85aed7e25aab0c3859d6bf18626e162fcb775bc4ef0d079bc485c356e154bb12b759e6b747810b3ce6a5521a755bbc5362dcd724a3a90742e3a3ad0b6b977211d64fe1615679216f18e8eb42dae5dc357e8b0868f74dc40957419a9e2bf8583aafc495eeab0bf428bb3abc5369f))
(br 86
(k 7 10 0x970a775afc0c3333aaac55a167589779a7c7b88bc561e0de8ba13072122de2e1d66af75f826e1a8b844cc2759abdd5642c9b08a2166990d15150834887ba6c4dcf720cc28f3acd5f6b30b32ec9b87884bcd2e29d654d42449b89bdd5622a69242a2a2a754648a820cc321a2a6c4887925c3c87b4b54341879145729b3acd5f6c7)
(br 92
(br 64
(k 6 10 0x2cd2b0cafb1f6971fe7d8ff12efb9a87f9ee651d56e22c32a5e16ab12f21a92c2e468792f1ee5a3dcf3a08652cc3289a94e82194f6c77da6c494bf22885aacea9f)
(k 7 11 0x10d2169f059bec758b727de619566f192a745390d558ab8598e1ee85aac558fe93a16f159a147895624a9d2ec515353dbed8e14e91125789f69d59893bc5354f974a2945908f186847922b322d563c4fb083cad214d5f6b31454d5f6c712d3c5170d4d88b1f53e75))
(br 78
(k 7 10 0x969d5f69b0fb3ce4a53abc31de621e799e32518e44e1a754d94eb710b8ea2e08cc7516692061a3ac495470b4fafc8e8f186878c34329333de1a75b28bf21af73cc574819fa42fba28fb2323ecf3789c4799f625690bcde2691e67d837bccfb78a064ab3)
(k 7 11 0x16e40afca71154d5865389a974755f8b72fd02ab1761870b26d7e9f055bdcfb4d8ab186fb53b1c29e1e11661a2f0711b9abdd7e42d0f116928339948561a2e214759abdd5610ba2a1424f2b79861d8c4545def252367982eb0e173578807b639764a3ac647bc2c3aa6c42897a161c51b3dd86ab2e96d216ab3acd5f6b3)))))))
(br 142
(br 76
(br 120
(k 7 10 0x20d6ebf2569bbfc35d5e5b8adcd4f726b0b5fc5c0839aafe169f026b4355a9dfec71d626aa385851899a7e754dc2d6e13346e6aff07f14e6b0b5dbbc136c37b8bb136bf0eeb7758af2ec579765ba6c5d986519352dd06bf8590b146eb1361373f75adc85a668daeddf0d)
(br 80
(k 7 11 0x2142ae1617e61a43357f8ff3dd0b2bc83aec4da16bf86a2c1572330dee1234db0e0e4353521a55c8e164d5e69f1265190746c8f0859bc3442bfd76ef2b2918ab26dee143559768512b418ab53856d052189cd5fe20e89abc41cfebb7989b079228aa1e46f435079baeddec7)
(br 95
(k 7 9 0x3dd0b20e85a7c3a9073dcffb8aa428dfeef1de26a9f2a5562a45dbbdff41042def354f855c2c8dc1c75891c955661bdd523acbb0a385a75df3108da8cbb246c38382ae6a3ad6e556168b26aa97f93348c85a750d1d6555465dbfddf21)
(k 6 9 0x152b70b74db1c7b85b95256c85fe1e675976ad91a5c4f952106bb05bbde269b63c3c26cad7e88f18ead13e549250755bc4d8e9b7b84849a9551e8b2a426b2b41921898fd53b1dfeab))))
(br 70
(br 84
(k 7 11 0x172f31731323c2aa421d7018acf411661afcb93a8a74045598e20ec761a84ab5511343de6758a38588f0bf759466f998bf156859d7158b848de6b91233fd5648d5d56541247558587793f9bc2cff405d6bf458ff1e7372ab012ab070cf1320e859fe4fe6e80afd8665)
(br 99
(k 6 8 0x41e26a309aa0d5e424849fe83a2d72f30ee419230f1ada32ff53b0c4d54e26b1310a9088da9d139abfd42ab)
(br 119
(k 6 9 0x12e7b9e29b10b1372345a8c2470b404f14d8ff53bac4893e3fcb24cc9d46c19522a3858a109d85a02285fe8b1fea775afc5045bccc9f91ba0a672312e7bc4d3613345c8de6b9)
(k 7 10 0xc329c9a8ff5187fa6aa16189d26aab85afc7f878cd616b909b2e5e61235c8a7bc56e9b0ab80afe162bc95ae45ba3675a9c2aaabafa169aafdfe3fc85afcaac8e0f211ee28e36116ab28e1675879cd55e156bf1d6a722a41d0aa16182124594e6b0b1099abcd729f))))
(br 58
(br 84
(k 7 12 0x30c3dd261eed74588b40445c32b0d224987ecc50150516f75987bcccc34daac5188715651a4666236912cc4fe1624636a38b91b3dcff2aa3293f5566290a030b14b8587352d2d8dc5c869fa7b865485ff331de0cb373bcb9858517f86580d051646c8dc04aaa82eb24e4b422cdf558dc1c525374891b4dce243602f704d48941405214b891484329c50145bfd86bf)
(br 86
(k 6 8 0x21631cef7fc8418eabaa8ab80c244b877a8c80acd7e4d5214055717037a6b0b3cd662ec27626ab0b787bcd8e1849723637afddf41)
(k 7 11 0x4faac28a42de2b71eec7999869b0f73896e2dd4630d3e27c19516a377afc22c7bb0d7e4d4998b7465358b93561bdd56b3078a2c21a9745bac425de6391921af145a6d6e085bbd4655c5c1c64245ceb77a0e1e2ef86891099d56427185a2d7e0ef5fc8426684d5642710bf45a45669d1e6598bf4f820e435ee5bc2d16bf10b4366610e7b93f5bc2d16f14d87bacc9f1fe4d4b785a2d56b9)))
(br 72
(k 6 10 0x42d7f1712e789193c57614eeb2ec3288a554b2a35fbbc3bd175694ec717e45e1e41cf78c8266b785a2a8b29ee28090f42de2b3)
(k 7 10 0x3bd1b78a9c9f21659aac2cc7fb1c42cff5fbbd0a10f2fe4e858499fe91afdde859088510b3bcb342afc8a90b42aae02ad0425de45bcc77bacab1667f9d61945988399517558592d23675a175577afe423bc3bcf31df0b5ba2c43d0b37acc13f0b1d6ef5f94342c99a2f0d59a145756686c95e29d)))))
(br 148
(br 70
(br 97
(k 7 11 0x12b26cbf3fc19c8350c1c8389aa86562fca748c5c3dc4666a20deaff10707508246373d0ef35464f52470753b1c539fa0f72057f0b9a840c1e2a216f14842bcc78389fa053585a85ea9f13e4194e106ff55885863a0dfe7baad023cd4295)
(br 99
(k 6 8 0x115838a17a8f54dc4c8987ac4c1849989a54899239ea327aa9dfeab08b256835096e22a83c8c83c3d72f3)
(k 7 11 0x50bcc3d5af170a18a82ac8350c2dea9f1ee7f9461ee9b1eeab8984caac8b9373c656a385885cade69514e29e2e4d408b91a6e1648de635dd71577adc22d4245485cd53e3acf329c5392b8592383a2e42284799157589aa2ab713e7994d37237788a89f7abac9aa2a1d69f7aaae2eb925685a0e1030711b7f9eeab1167b89151c2e2e41c8da2ef73ac7a841bde6b0b4f842a2b073ac4cceb102a38ac2ddebf)))
(br 76
(br 120
(k 7 11 0x1365bc1d0b10b24ac35f885cd6568787aaaceb6bc5c4953624642a6e0e7e861906f51ea2166a9b1ea26ec320e6abf85a7c87a0ec713e75a165b87fb5d0742d76ef09b1470b20e4d616f357877a570b13663a5677c1d7695)
(br 95
(k 7 11 0x16f0742c28e1642d87170b742e425090b16eeb3b883aec2b8f6eb30c6b8a15d9070b40c348390f435ee2153521a55c8dfa1744de1a92a2a7aa044fe1a90c8c50aab3585a7c4f89aa2aa385892c2c48d3f0d13e85c55d64350b099d561a85217252162045799c5576ef)
(br 80
(k 7 11 0xc31fe83aec2ee0e79b1c3fd563cd5e44cf321a254c789bfc4590f48e564f92d48d8f075d9fc21e91c1d3e1235dc1c87bde1a43d230832b626f763a6c3dd3e3fc9a95a6bcdd0f579372469ba2c7a82bcde566b890a572383a544de0e9f5dc2c4d84bcaa4ac348ac1c869158591583cdd76ef)
(k 6 9 0xad1eb2d1360f342d2a9b5783dd36c75b89f136c712742cf2955dc3c26d1f90a261024a98f137b88ba267aa3cb77f9413dc5692b0f7e8f526cad10f409fe30e461af21aa923256ffa0a5616ab))))
(br 80
(br 97
(k 6 7 0x17eff226f71ee2fdfe3cc9f2ee0f271ee20e0e9b13e26d7625c9baeca63cd46106f10f759c8c92afccf0b)
(br 133
(k 7 10 0x2ac3f90f33acca317e5d83f8cef7598999e2ab13e879aeb38b94c5590d45d5e35d7e2bc7a8aa79a8c87a8246d0f9299d6626f0d495766f0a35f895a8d5e4950d1159fbbd767d0a6419e614dae20cd7579254ac838ce833ccd759842933454a73735c9bc1d763bd2527c5760ebb0c6998f759b5d7e8b)
(k 7 9 0x11341c83a2c3dd6689c5c799137b9177fcd43da820f579976c73e827deeb33ae2f2722687859c3de643c63967137b891a2c91a873383a6c27dd6798eb5f84fc348b917075991325a9bc345947b998f13ec1d76ef)))
(br 92
(k 7 10 0xfd42c1952b49abc3f5069f0c74ad0d9994192a6c799d62ec8b8590d0df1343ca0c2d36970f575a163dd070f52990b0b4dafc8b9fa22c43d2d3dc5c5bd05fe21a8badc6ba6efd7b8b2a8a4acf24d6ab3349487c5c7ad0616ab)
(br 74
(k 6 9 0x61aec4d9762668b9e5670f08ba8e1641c1ea478b8df0b5989ac2d075dbc43fcf761889bdd3648d1b45cc37e8b30ee37ccd252821eab378c5c9b917a0b0e16ab)
(k 7 11 0x26c44d0b43c32bc536b713e22f0b133839354552585bbd46bf05bc5d1e22f0b5f936ab03be6646e2e61c1c11633a8ccb0b5f8fd0ca7ac2c879258590b30e26f75591723645a2e61c1c92c3c45cc3428ca27e8b45deb0b78acc0f192abc789eab74d842deeab1eaf159885bd57e9d))))))
(br 76
(br 154
(br 120
(k 6 9 0x2ed2a2eddeff17e256ff559d6256ff6184889595aacaf7dc5c1534a93ebb30d1775c344d84d8a34aa7cf357883434ef5b8ef10d5b9de9b106438839ba5576242834ac4191677aec4dd8641a7d7f0b)
(br 125
(k 7 12 0x256508f74aaac5594e4daa43dc8b559330f755c8c7b88bbdd568d9fec3548ef56afc4a95a12a8112b1b12aff79abc4dcff3f9361fea18591515619cf550c852a2b490bfc9b9217fc2ddebb0c320d4e1075522b2b558a126d7644c418a1a0d375311b7e93784d055a1563dab456aec30d765383dc855b097f94303bb0d42af2a4486128aab5e62452b2b62ec7)
(br 95
(k 7 11 0x848eb2ee1aef0ab848869251c556c38bbdc4f9de1ee77a861a435611e4b0a435507ba7d8651976a124a1469f7ad050227eb711675976d72831727e8d9d73724a496829b89ba4a9f91bdd570b0c342c0eb41549df1b7e846d76ef84845a0c75ab48da16d721642ddebb908409debb3ac4cd42a8c2c5550250b0e1aff)
(br 85
(k 7 10 0xeb12b35e128b94109b2b58f2389bdc7b92a569362edae4acbb2847a90650b5cad9b87ba7c95976950f74fa6cad0fd4a89599a262a48b5b8955db5e830b22631c44d07214684ac8d218595121a8f29c958c75da84418c75dc85860d78d863ab626fd1ae9592b63c2485a362bc56b1d1b89c8682ff)
(k 7 10 0xeb086cad135d9d661bfc8a8c789bcc7987fa26f35790b3fcf36183be6e1de3fcdd8f0910977c2c848c3908899fc4abbe5aff5da847f96e26d8e29c77976424bb63ab52e26cc31e61068b11320dea9531cd77faed4323)))))
(br 160
(br 146
(k 7 11 0x1de27efb3dd8f130bf5498f0f11b5095277877bed8e136af2dca931e1ef31567d93e126fb3ae1e1137eaadaf1704197e819385fa0440aadee30c21e9535d02ab102bf1aeb78b91b778bb0fb579765597e812de430b)
(k 7 12 0x234ef057bed2b17063c4d3d798a28ad63c4c4fd8f2345df60957da276b1f689c8cb7858619e71f4ad131df550755496e20d130bb7d87735d569585d15ff210ef42c2448d8e778858bbf44aa26256161030b8490f44c9b8af89a1ef324e5bbfe4242c7d88185afc9590b4fb0c5f9ae1d6d745ade2ef5))
(br 133
(k 6 9 0x10f55a2e779e33125677aaa2bcbb2ad43250a92555625477afc5f92a79136256c28b8bb77a85031513a559fe468bb0955dc8c6baacff509e321)
(k 7 12 0x2ae427789b1864da9cbb2b58efb05397656bed8f090a95597663c3c2427ea6d8e0f151c84c7618f114278c8420e424852ac75dc1c3bd4518622cbb919f687a5642ff1ae0f745895a558eab2b41569531cfd8795aaf7d8f53c5d617eab14e4557e911fe78cac246c783a7d8717))))
(br 70
(br 154
(br 121
(k 6 9 0xfb22a8991b7db0c4d952b72121fe1868363a862642de2226a9236485fe78a5444d06107134552ac77dabc919e24551613e4dc8e1246c9b25c4a952af31df6b9)
(br 133
(k 7 11 0x20d164fa849593e41a544aaa44dadc618957d8fb26c7d9e233a565630c9b4f83ecce954188491630aadaeaf1462a5fe1af09484f54085495c38ccc8355afc4d878aae2e13eab848d71073713927cda4194f4ae66bf1d627d0e4b89b20d6f231224193e95bc51622e8b09b48a5c41abdf6b9)
(br 127
(k 7 11 0x9546453adc53abc4a94e5791935d7f1b18e5f8bf31d4e18f195484fe3231e268357bec2fe422fe32eb1226b85fce52b35c5c97e5390721458bf17f210a1a0c65523ac9722c9591341abd2a0c6fb2127da0c12d4e4cefb7ac4c44c89becce41a5441922a763aac25641a85162268ca0c899224651341aac2ac46672fb46cce48a9d8e2272146552061559d457a0d2ac3)
(k 7 11 0x77bf45c8c753987130ab31def09053bacf746d5246cab5f85597e7a99c4549b77a44834ad722a44652246506a71424a93650c6741aad8efb1de08f89aadee7581c4f1558c729c5092aab14e24d2aaf2e4cf390c72e5521871b172f155861a54b957cac2ad7e3d57231cc353a45f717))))
(br 122
(k 7 11 0x2bc3ce12b91723fd5e951f643d132dc40a2687ae5e630c558677dabc8b7fc8412aaf2dcb9958eb0fb5c97e4aaae1e30d0b3ad3e42ceb6bc5c1567505f40c3df614629d57130ce8c8419ec44cc3579565399e42fb7f8fb1f70f15e5bc4de6c7)
(k 6 9 0x12117e2fe027eaa48488bae6027ea1484a0221ef31e6418b929d8e77bfe42195fb550f37d91f1e71353c6195f2b7f8af15e55bfde208dabde630c29abdff2b3be0222ec30a391b1dfa95)))
(br 120
(k 7 10 0x30d565f813586fb59c5c3d5670b21a0ef4facc57966fb0637d93ec38b85797e5d845d6656d87392ee1a4585a841edf63fcf30a38bc2c24cce419e6fb5790b1560b19dc55d3ccf2185bed764347b94f2452b7dc5c958de19cf77d92b8bc2d6695)
(br 80
(br 125
(k 7 12 0x42d131666191b2adb4952a6859864ac542c7178dc9485bd4639097ba372b16650d8e618f5425fe067ab9ee95abe1683090a2a84a5d724dc33c6d6611359d0445552c363884a2b6710b90a1230e2b5728261b1d5ef305730c3bec29bc2e2a0cf1b2161219c4db1c229134292a57136c30534292a2bcee15f5733c2e42bb)
(k 7 11 0x1175997684bbc4ac59bd612226ab27e2ef70a322d665f86f213375d841a6e35e37251569bc25ee09ba7d2b35e13417ac2c5797e1066b9ed5635ca31ae8b4261617f3321689a9e35cef14cbf99c842fcef428ab095d87ac4c849eb2b21a90a0c8693790aed86ff2a63be8261896bd5251eac389a2a8584f9873710a137599763f2a8368aab97ad0612f3))
(br 125
(k 7 13 0x2fc25e61c5d0b5591342c55c56c2b322e858798a8f731cbba089731ca7aee4246c7e9e47b8c73dc3ddea6789a2e8dd0455907215988a8fda0a426757a5425c97a169b84859c552db08bb9087920caf12e8ba16ab0f38493f55e169ba0ae485a2a136c223679c968213485d54224b9a0aaa671364bbce42a9)
(k 7 10 0xc354a6c950954194142d094dae430d2b2d0c37fa1627c9989f84c2c4ab0e4642c1fa9561c8c12ac37fcb6c225aff9084d04193ef5859213d5feb9089c5dee3f5fe3d492a2efd85a5682ab1ee3d5095852110913ef55cd061628c6ba5a86aa5febf)))))))))
(br 122
(br 88
(br 104
(br 70
(br 135
(k 7 12 0x75996858418e6fb10a4e91639b2dfe32c26d969d12e2866739aae46595e7311271cd9648dd70d1e6938f348d2e1cc2ae4697accb40e6ab3f89b4b863984971cd160735fbac9192e20ca49c4e6ab26c93b2d3b1d)
(br 121
(k 5 7 0x8eccc476472742431e5649e1210291a8c28e4e39b1c5ba5e272d)
(br 107
(k 5 7 0x48deec3091a6def0b26e91a5a0e626c8391a761625b1725a9ac8e12eb)
(br 142
(k 6 9 0x4b54b49c9f923a5863916c3116ab99a4eff14626e8b99891a8e4f0b0bf0734ecde164fca0ab24bcb626eb)
(k 7 12 0x1271f64cd571721b230cb3adee7d9fe1cc4287a9987fa5bdc2757f27858758857dc249f839a142c8721ea75ee2764f0b11651c1e463ec938fb3ae2e899fc4d91348c75c5ce622ecb22eeb93a7422ef7659f675a168e832463de52848519565f12ec348e1a05ba0cab30cfe51d2c75c9c97083dbd464bc8e5b2b)))))
(br 78
(br 147
(k 5 8 0x9b17ecb7e9d45f841cb4bb29020c63a4c3dd63cc5fb2dfe32c8589b7fd26471d)
(br 75
(k 5 8 0x1af0f3ccfb23aeb117475d644d0f799fc1313a907237dbf4124ea2c8fb23b0f212b4c8ce29b)
(br 57
(k 7 10 0x4fa931d196799fc65bf45064a4dcd78ec2c9b12345e62969333de52fb2167ea5a4dd471ff1d216d79988ba0c9b216d77589187726ca49c63b430777fa2efd1239897d5064a136419d4651c63b0b87aac5593622ef722e8ec3d9643df6475d6bf)
(k 7 11 0x3fcfb09b87bcc989333dd0f92838c3e3b0b12398a5a1071342e521d65195e47c2c87a6c968ab26cb332e1e7f8e8475fecb22efb12587894acdae4cc3dc3e3b0b0d7599164d947230d741bcc9f4b0d713e7f208fda080f792b5d670b509f610f8590b6bacc7ba1ecb08385bad7e85))))
(br 62
(br 80
(k 7 10 0x94c2d272dc1e67f5d88ec2d1635d473722a49e5a952163ac2dd770b9b91d2edfe1f67f22c919febb2b88b28c3d4087faec4264ef33ed8e8322a14683252bb48d0f868bb9682dd36af18ea30c7a1aee3b13)
(k 7 9 0x4b423b2d5da644dcc7799969f11d86895cc51d7fa6c0ff2d418969fcaf1fa96aed3221691a2c7ea167318e949fd3e1cc7fa0d36fb08330cfe1fc4f5d87ea168b24685aed3e2ec731ee87a167fa0c23aff4592342cff5db2d36bf))
(k 7 11 0x3cc93bfc84a2afb43c75851986832ee1626aeb216a1918eb1fc1372faee525466b0b5fa1f0d17629c9f25e1e48d0b19622d76ff5f93150445d3f357dbf4216a13ee2a4d52304b9772345df62ed1312e57c5d564961f417e9291235d89779c4c5d9f7071f62ac3edfa83579353f52e1943995e5d05d41bac2e9aec33fc5c246fdacc3e5a95))))
(br 99
(br 125
(br 154
(k 6 9 0x2b52d1ee2b4bb96c4c254ad968a1cb626ff08346841a35ee075478f67f0f141a365a0b19cc5f4aa0c4190a9f7e82450639cb42768339bdd5b17)
(br 127
(k 5 6 0x46c3c99ca450e2611c5d15a7346cb450d3187a5b19)
(br 121
(k 6 8 0x92c3c116a14ac54566268484a974818a9fc2571522b2d22b292e895a5a94c55028d276a091543d334b4185154792f2b25a23e5699d768f19)
(br 139
(k 7 10 0x96a349693e4952d4a506fd094c5487bf43f9fb2d4ad6407396a0d1a8c81ce5296ab5fa6f047a0e5a1f5e23dd310479cd072d468255e2ab1ee78a2a83a18575ee96a0c20d1af18c83c4e69530c27c8a274b21a43f97c92a5223c53969cd2a837ed1c9288aa34f128652574f129aaec3ca6cb63213a830e625b6341a7c399251ed0659c3dfa81)
(k 5 10 0x13315a469fb1511a3de87131022843dd068d2b4a5a7420e9a1863985d41dfd4d10743a8a568f19)))))
(br 121
(k 6 10 0x4248aa4e177134a8408bb13ae89ba570911a5bc4d2f2d2ba1f48d4087d2352d4245dc9e2649dff1903eaec8ca2d420a13e93a712265693a4a8ff51d4b22ebb192dd0620c8b0f645a9d1b0f)
(k 7 11 0xb71567889d256325bbdc4cd428e82327da0a0d337faec95a3a5da5a235e220c50c75ee23a8d08d9685ca35e32b7fb0c13b4194eff8c8ad13556c5c96bfc9a8f78cc7542464a5a1ea15983fa5423ca3a5a34464fa4690aa125d862842849596bfd7611a25a29c5d2a731fa23b419aa14429334b47e9bd5a5043395f190ce29cb52a53bfd5713)))
(br 89
(br 78
(br 125
(k 6 7 0x83a2e8b0cb1cc8c9fb658bc3c87a56103198b87ed064646483c8ca5a5aa4974399e24651396a0652f7)
(k 7 11 0x59379071d78c2c5090778a8c1e3238392b35c8b9af1d85ccc4244760e859bd175085063b0b78841a4b0b5fc9c86a262332b44e3a16e93cb489c64f18b81af4140aac9fa6622e962064ebf252434b78ebc6164942845594d0309264959498ea2e46f70ab285023f50b2dd3216f230ce919254c48ed24e70b378f741cb716f5d21491883859cc9181bcb2b78ebc5170f))
(br 86
(k 7 9 0x5f942f720ebb0fe5dbec7ba2e878915f8f77d9cc8b9ee117b0a5626093d25770b5f885a529aaec2166af77da3c23c958c87f2ec855090b216bb5fc3445c91a4435e4637a161e1cc91a2e7d9fc918fb9aa15eeab)
(br 74
(k 7 10 0x2842ae1e7bc642ae1e20d171369abedee4590f26afb5d9173ec6f3c441de24a48bbc5f65d3fcb43f91613578c2c19c8b85a0f235d845c64419358bbc5ee45e1f0d0f7559073dd065d8acc5c2ae9aa0c8e1efd)
(k 7 10 0x87a2f274d40f19fc2c52d13559e2f79ac747ba1e22f0f48cfe49c93a66f71329994245c8c0cf27256f79a91722e3af185c348b820d139ac8dee2ad0d41c91bdd7e4361e1ee8bcd5f64fcfb41c86c3de2fd))))
(br 134
(br 69
(br 135
(k 5 7 0x266ff11a8e845d07437fb2c46a325b8a1ade3aeb25a8b878a7475a356e25abb32dfb23)
(br 117
(k 6 10 0x26f0b09d2366f23119858f14662e0c6bf26ccb29d1791a7c4b4f14662e454464cea10b78aa34f1172419369791cac2fd2342885a149d465e248e671d)
(k 7 11 0x2473317e2fca191aec2b24bcae5a4ad1d9989aa8b232463ecb47e937335dbfc8e88323abf3c596f727e7b929476664ccaaafc4197e8d11d7b91d999335da866e2ec4dd862fe9f15083aaa3b339188323a57506f71769a95d8ecce3227e9f13f3dd233e8f71873faca6b2b29e9b89ba0e5dac8832b3370cf233eaec30c2158683ac95d99c75e30b)))
(br 74
(br 93
(k 6 9 0x20ea10c375a0f2d46456551509338c899cd5e30b21e8c913256c31564b9373396bfc838fe25c9aa9a8310a339427d998a13c441cfc41eb210741985363fcb5324b53f41d8723)
(k 7 12 0x3c495a464b61f1304d6a32b8590b6b88ba670b578a4a5b238784a65b13227177baac3f93322f2d1ff193c55e267193c5ee4b441899a0d5e4cce71748e1ecb1334ad0b35d2e23241e5b2b5792d1971925ad77bb0c47d2727c4bb5e5a4ae3235d193c616284a8ab215e39986979acb50f2a20be831cc9fabe6af1097b592b9ac662e1563c66a671867f30435d564da74a18ad4aca614d3a45ca733a5e46eb))
(br 79
(k 6 11 0x14e9489acb493a6af126b198bbac2841f441976b29abc5320759473b4fd37aca6af18bc2c127509f60e27e4ea66160cb4293a9910620dae65c5c8ca6b0929dd723)
(br 59
(k 7 13 0x978c9e33312e9191d87c4c50e1e2670f11a968e642bde26274f708e8e66bbdd0a4753a57cce16ab09586ba3666ff0ce0ce8d9fc2d2e2355e226ab1066bc2c9b7bb0c15678a748d5784dd2d464e69d151398c3ac899c757e8521642d864749d99bc5ee26c850a742a348b9338ea469d87b2c1432383850a14509f616bb)
(br 135
(k 4 5 0x246ab16e538a78bbac4d93acb)
(k 7 11 0x2ac45deecb13a4b936eb075a855e519133ac7fa175528d1a4a509197174ea0c9488328c7baac8ca5acb8b9354b51909726dd7238489d1e29b19620d36af094a0e6e107159189b23c93a2a838c90b78a8cfa20ea308350abc28c8550bac468ea9761cac468f74ce1609799c2ceb5f89d133859d6970eb8a93a26aeb84a364612975a8c3ae2a8d2529d8c84fd4eeb08f28c9d75c5de2d7))))))
(br 139
(br 74
(br 97
(k 5 8 0x7f956759f6970cb5787dcb4fd4ba0c42c8d8a87f2bc7d9fe9796cacd7)
(br 85
(k 7 10 0x11557a842be1f1921e43d254a6164acf74cc7d90665c3e329d0eb12e39c3c39bde32ad0ad43cb94b88335d0f1f6566171557a345661e25e8e20d3344dfe2469718c57831ab52b4bc4e6a0732bdf675d4d3344e332d1134b87dd8c65d1d5e0af419254b4e6fb15ecb879192a699b2c4b6a224a34a1475a0c4deefd)
(k 7 11 0x12e5943c910fe2469abdce62447e9a41ef358591348d357e9cd2e4541e3432e9fc565352ebf496a2a87a355e8308ca5b134b9234584fbc48d1f62a3194b6269739937235152b32d06348cfe8592d3dd1b2909fb594d91c648c8899af2911f3796825cafb1cb5e33541bac2bcca21f0b14187bf4488e60fb2ebf46357c65061ae1cc8387abd1acb)))
(br 64
(br 70
(k 6 10 0x41aacfb2fc75a9c29d563acf72bd9627475996af41d1c2fa2622ca322aaf41909247154b57225c619193ea8d1e49d2d65cac5f94e1cc837d8a77591965c3c28d8649d0f65919454a0873a6c25d6d7)
(k 7 10 0x539e2fd05bbad2232c5ba0c9f0eb4190b46586a15782de5a3acfb8c9e28321e78a2aa14584a5066ba8420e166bbc5467d15646478c2cfb5f87da262fcac7dc3c57885aacbe83083758eb51b5d420e6bf25a505658ca0d969d))
(br 79
(k 6 13 0x39bdccb3ac7882acf1b198c7b9313c5194b61e730b917c73878a19cd597b95e837d857a0d963ec732567da5a78a3283759749b9f67885c956eb56cd487a2a8ca4e1728b3dcab32dfa3f442ab66b23)
(k 7 11 0x1f72d2165ba6af116e7f8fd91878c2ceb3ee6a8d0535e2a13e89aa0c9ea6a8a93596ae4cb468f126696bfceb4ecac7e8bf0faf1858eb5b87eaac75cdc2fc8f20e1675bc4789fa8d9a83f66a8d17ecb7fc7441943918a7758a1bfdf617248dfe8d10a3fcb73991a41a75970f))))
(br 79
(k 7 14 0x4643c69b0b04ea0d5e4b5194bbcc455f641e3a7987d27428cfaf109b9ef5d7d95d87820cfb5d78974509e24552587a5617591d64fcf77dd1c455f608b1e2a3419f49d858a13ed1979a048aa1e176789f4ad4d884a2aad1ee116a18a9e34d22a78c76162ec7dcfceb13678bde33231d64b5097d8fb1562bcf77d857bede2fd0ab3ecbf3c5fa850e61564b9d455a16120e6f77dab61735)
(br 150
(k 6 8 0x43e834321e898bb83a6d3508f3f916284fb5792ef324693893aee1e2a27f2ec9789865abc971fc899769bac8579764bc4e6aff)
(k 7 12 0xf73c4978cbec43ecb2512e5da1e43cf755935253157d8879ee75977654d632ad1fe3ec494bb0f3c487957418594721e7b8bb3decaff8c9199ad7409b97542bb25c3ed234bbdd278585d88d4bc8c4a45792f0b5089721679abd1afb8a923878f71ee1f6833ccc35792e811ee75a3c7baae334d))))))))
(br 76
(br 104
(br 91
(k 7 9 0x25af310b518977991d4552d5da843dd96bf11d4b5e64b541658a12a72d1ff415dc3c8789b2ae26252f723aab29678a2ca584f939e2a38591d49c2fcff0b0fe4b8e645c3c78a1ef765848cab274b4458659171d7fc3de68d)
(br 93
(k 7 12 0x1293fc85a4642d7e49d371fe75a17239ac3442cff45bf4879fe4a50d0a18ec4c78879cb4f13fc1c3c63b0fa1850ca4879ff1d93827e0f233fdfa49d3726f3f1e2691e27f9fcd7859f43ecab89850ca60e879274d5fe07fa466d50d36163ec831fe0af9b9af3585aadfa95)
(br 89
(k 6 8 0x26d0b2524d85f9e33585c347da1e78bf448e3a21f23475fa52d270658792791c744090f17f273790f0df1d91d0417e5217d238ebc6169d)
(k 7 11 0x10b0fb8ba2685a4485a7c858f11f63b0f1e67587fa352e474858fb4aa7d5e15efd13e3fe3a42dae1fed728c33bacaa8d55b0c11aa314245bfc4a61a8bbdd866590f7d8939278e8474d793a349b91c342ae8649e470f7589b1fc8b035d1733286919e30f4eaac48e0e2764e11b294d52213b274f8f12349d8ea8e16bf))))
(br 89
(br 78
(k 7 9 0x9188ba05297dbf41cdee5fadc8e891c7522408938ab0f30f39a06830b12b8392787a160e7211030b25690c4e522969120e89c863ad3252282fd2de2e039b2d6f0f8e895ca46590652d332fa4632c7ba4e5f5bc7616f1)
(k 7 11 0x34c4d9e2949b442de234d571d13648cf185c342ee1a2bcbb1b45d8bb91c36161b5a69511e3ece6524898e6f75591343c8993539bed5e247073cc8ec3cfb1352469acc4f241d0f11ebfa09430b5d81e416f2739d06168f21e4c5217b922ab0912ecaf49c73859492fa958394152450a5b351ee939765793b2dce72189ca5a6ad))
(br 79
(k 7 12 0x3cc216857b88d42dd63ec8d1379fa1a9ac2d5e4243c66b0b69b0c45894bde1621a9b2ae4642c48d364693f85bdceb61885cd5a63ac32e4f23102918f149d470b34d3abf1079491d8586d25478c1e4647523908eb12783c8c788c39ba470b86893c2e6abb1a6ad)
(br 74
(k 6 11 0x15e2bd13a58f38aa3457c2c455e6d3083ca48aa6a94c2cffa6849e82ff96841da72d90830e0f2925327187351299b83e9868391c2e1abb10b3fc919ff413c89a9e4ab21e83b4e42ad)
(k 7 9 0x5f95a1970f3ad6f212162ddd625caf61a8422e91addd62bcb785bc42756e246eb42d7e215861965188328e16bf216c30cb4e878a7616b78ba04419ae5f84de170d5d88335c869aebf46869a3c3cd2e78b2c2dcd387907196b734e3a216f18682456ecb3ec46a820965bc75e30b8bafd3a8b)))))
(br 70
(br 92
(br 154
(br 120
(k 6 8 0x41a564fc5c5791615e8314ec363896bac7ed8c419873f4fbec619966384598efb18ec38bbfc6192a4752b45845bf53f0b)
(k 7 11 0x29e9ba57091024ac4c4f9222b49f91820e6f091231355c5c242d313f2384bcc12f3311f99a2d5622d9622de6091a726750a2c26d029731d86ff030da751868fd4245fc9d3e1d73709f84d062f0b0a14a84fe12974f89689ca0dfe79c4d8e31c545fa13e812a29196a42971222bd0656d2e2efb))
(br 142
(k 7 9 0x18669ce453987211ee1eec385bc48b8f761a7c32c5bc2e2e1a739099b4dee4e616f18687fa0ec316e3c5fecb1fe87bcc7b915878a183b4e428b08b14f0f7983dcff3690aa112b7fbc58624441d135391341d86a13c5a6c7)
(br 160
(br 144
(k 7 11 0x69956af2467f939339e68b1a67d824ce5e6c727c9692b33883a2e7f8da8b419074f92d19669cf47d9971719689bfe1e4f47d8d3838458e6551b48587db5e681116136d3838c31967dc3dfe30ceb3ee2ef1)
(k 7 9 0x42d0910f41d2a196af22c977fcb47d9a64e61e0fb30dff2d8992784b1c4ce564f8f74cd27508256f74193ea1a892324cb72847589f85a06123ec93d244f9b44a8b795a4ea105910649a55f6f11062ace64b8cb93a065b17))
(br 139
(k 6 10 0xc342c619964ce16245d7371968989127dd72d097619ee2ddd7230579168322a9f4092d4acf74887bd2d2d13f15508ad90824d3e710f74193ea1126958937ba46a2fb)
(k 7 13 0xaf408af0bf33bad430d1a6c709cb4c91bce0e2466727cf73fd072570b3ce9e8b20e898d3638d3226999064fbae1aa721a41d136392b11369b1d021a63dcff5599c833cc7ba0e9f908673dcd30ff3de1a436163dcd383a2c7fa0ec750b0c8584aa862a03fa0d5ea10a9a0cf383a2c8aa7e4210a9cc84545ee34d43909212865b131024a8813fc558efb)))))
(br 86
(k 7 11 0xd30d34295ea125434e16435d634c737da7c8e9199a8a113548677197f8b74d40e661a094eff4d8a125a91424a7558538df0720e89907a084d9571343e6652c90c3d4f1d6991345441cf73321e1be0e89d047f9139a8613da9c4ad6e34d2d9ac25e60def312a2ac1855e8326e42ff13744cb226d2a2846f09b50bfe43291331cc8325af38c87ba442be969ca8496a42ff2969fbce2606157922838bcd5f6c7)
(br 80
(br 95
(k 7 9 0x22cc37b9a70b10f918c37f8c33eceb1568b4fc84879ee4cca385848a2df628c4fdae8b61c5c43da62671d758f749d3385834e16759d434d0b45a7e6e34c2153e8ebad4f0d1fe435d64cc619474f859177d88baac30e0f2912147516ffad845b0c35c9cc751617d470b0d785a1e22ca38ebae6e09f4761a87bad4ed1)
(br 91
(k 7 10 0x15eab1aeeb0eb6ba8c8994e878af418af3ac84b4cef0d0a5cec8e9f4d6425364b509559096991321e8386b89d049a94195c25e6c71297b89ba1ef33f8ab096c1d1343d06f36388e9397bc4c93a5a03d96b1e0e84bcc8990655a6e78c2d46d1)
(br 97
(br 87
(k 7 10 0x90a2e811e6c711396a42ff1a6958fb63831dff394188ab1de62053f290459b58e51e423c463ce478d1c789be1a2730d485ff1d12b4dd0631c50e2e3ed1363a0e96041b1e56ff0ef0b0d3868675585b2ad8f131567f833c4d8efb9c84dd070b22e4fbede335)
(k 7 10 0x45c68a1aa7089c34ee4dd3ef70f712375a9e1ad3139476767f9133fd21227357992d4852913e7991733cd5f622e20e26f70f7419334ac99c4cceff55b1c17c7f99d0626b0b3ddae8b09da470744cce0ceff958839fec720ed18e8d126ec77984092b17345aea3))
(k 7 9 0xff4ac9b34c28ca093584a0e5641c41cad16f31a62d729113a1ad64e4cf354189aa2c9f9073fe529aa0de6fb21e28c854244d522a709133b46261e3350679c93944e6aff09cc4d15a19331e3174544d6731333ca5f6ab))))
(k 7 12 0x4592e0e633bec4e4cf1343d8eab1f63ecff53941252fb6887da7c8ba04242f334c94bed4ec7579291ff1d1d67da7c4594f0d21e7b8a3859417d91d21e81245971710f4090f216a32c8f724e40bac7dc5d07037a45470b94835e870f32c8793949d470b21e85bae3ad15f840a9c32ca70eb32daf4140c5c435965390232ca7488489af17073908cb8bc74e28b31d6e9d))))
(br 142
(br 58
(br 86
(k 7 10 0x5090744ca169b1c20ed3274ab5985089b879571320e7fa1ef306f83b4d8f4108c93744da6bb5089d2ac42cf750c356621ef32cc50aecab1fe9b21e3054148626d363ccc31d5643cbf1217baac434c72fa26a1599d717)
(br 78
(k 7 13 0x4cd171175f90b5ca7c6995642d0d1d669c857e2ac85a1a34e42bf1e63ad0b5f93665a5c75a164793665bc56e2fcf107bbc61ad35ca2c16ea14d9562dde62dc91226c128445ae5a6c70854954210a41d0b93a84de15669a4516b31d618eff136899970f03c6870f5fbac1fe91afccb878ff1175999c2d564ccc749c35c9e286721fc9b32e4e39c3d66d1)
(k 7 13 0x31ca310f4f98eab16642cd3458458f269d043dd1663bc536b91768b8bf0ce1f5a6bb998bb1d62eceb9f89cc2c9b1379caadee4cc3de6b3969a158643c7d1d7172423c66a26e75b4cf786b0d3e4fcacbdc56666d311730d137b9a6ab59899a0ebb0ff4db0c156f79a87d25ac34d90d5bc4cf31139291341d86434fad363833856687130a63da0e7ebb04e5771318e839fadc63b05a2a1)))
(br 86
(k 6 9 0x4e5a6c1086bacd353a2e9f21e69883a1e43cd389d04de2fd0f21e7baae2eb31fe798f34b85ba6cbb16ef3879131212e2aea434189bfd562bac150426ca787d1c83a266f2dda6c7)
(br 78
(br 89
(k 6 8 0x5f9a653a443dd565f850e1e83a2da7210b71190cab74594ecb8785596e8b27e93a2e45cbe5c9be16f1)
(k 7 12 0x2dcc11723acd35bbc45b85bb2d7e0b2bf55875adde21a6217595f834eb33f217395bbc61a3cc559235fd0c2fca7558f31e6cb4b850e1ecb15b50e1e8bbade2b70bf7b8a7878498deb911e53adca5afe0ed390a2c6995632d7221ed332c86bac8bc2d7e9f0a77995620e89adc9b10745883a2d82b929da6c7))
(k 6 8 0x31c69887a7cc710743d8ed35390d45c8b31d568513642cd35589b3c453b4d8e26cab34c85bc566b9))))
(br 148
(br 78
(k 7 10 0x1132669cbec6989c9edf63c43cd2ea72263c616d165abc34e0e1eecb34c34d3eeb868cb3ee2e147171ae559063c57d51b4616bf18e8692b0eba5a4e78b5e2eb710744c57c2d4210669a9c50b464e34cfb1e6a1428459a2f71a7071ee35ca0bdd5669c2c45d5e6991734d0b465eefb39827ea5bf5f717139459494d9a634df695c1c41a565957d68c2de2b3)
(k 7 15 0xc33cc83a169f1a24f89f5f8759ee9f34d870d027c7b20e9b46506fb42c8ca16f312b3cc9f8c92b26f0d85b0d5e35c42d3e42dae8b1aea35f8a31470b3ac63a16f35b9f422cbf21ad33ed362fc86b4d4e435561d669c34f350ae444d0b3c496bed5e13989cb55628c4b5f6d325aab15e464d396a1ac307dcb55e86acd4245c48cd350c347ba46698797dbf4a08eb8b9861a7417dcb57295))
(k 7 11 0x10d216bf34c4e53386aac89a2e85a7a7ea1a3ccf2b92123ccd321669afc7ba16898f718e2ec322e858d389accda216b3216bf266699eec386a843de320f361bfc6592b618b92bcf17dc5c1f661bfe72186c1346562bca714ed1285e71396855bfc35cf7559e23c5f7171ae3c8af3068278c2dfa30cb90c34b8a327ca769b061a95))))))
(br 126
(br 70
(br 154
(br 125
(k 7 13 0x15ac715aaf30c246ad2c53618eb118e7ba36a961856aa55f3116257846d7e53aa42ae2e0eea98db45862a4d12b626910d131d5b0922e5f83392e58e2e46c8b5faa422e8b5f936ef4886531c50e469b41891a2caf3bc44d4f4b9a632cabaa2178a9b0a6e24ca926e95a794d5f1780822a8b94d173f0b1c5ca6af31c4d8735fc6d3e2bcb1037b4d6234e02ef2029f2a49188358b1d5ab9)
(br 133
(br 105
(k 5 8 0x9515ead20256913202489dc47d3757a0cad8bae461972bf)
(br 95
(k 6 8 0x5ca7c6b972266916586549cff518ff0eeab20246d22652e586a909b7b855b0cfe1279ba4455b0d46d121a2a586202405ae48aa4ca3fc2462e7bb0c0a31d24552d7558c31af1b1873f4cd728b)
(k 7 11 0x39b463acb034586a98da2ed70af549a31315a45913474d78b8d727cad8490947441a44d768cdc20d13688d156868bfc68c4d56425724c44fae489b4586202b91729f0ad608a358851c4d6ed14d85caa412eb94f82467e8d9dd52c312751b45972312232d5232c9b588cb5789b08ea633f54b2d8645c53d368b116548cb4fb0d72f1)))
(br 127
(br 101
(k 6 9 0x474bf2bc8e986ab26245d22116ef8eac42be2e214f145ae49c85fa2cb10caf18e80eec38dbc5ae194770a722e36bf48aa4339069885faa4ab4881cd531b06554a2e3ad1)
(br 97
(k 7 10 0xf10a9ad93647454972d745afc50c51b5e2e2a4d18ea3eab23e18f0daa91f9c8bf136c712e5493631d5653b463b23051d2c7b98e9b918952a4c70c13b9374b09731e96d155c4c29e868f8d18985594ed1053a44b9b1855d0e3aa95f822d56d10689dd561728b5faa5af1b)
(k 7 12 0x1a309173390c12e62e849a2ad0bf344ad8ba44116bf5498e1cc399369731da31d06095aef918a95f82fca73468677c744d88b5391729c8baa57e2fda2910a30c18b9cdde639231cda2ad131245522927368972d755c6c918102b1305462b5ee4743098268ab58f234d84a95263a6463a9c3055a6b863ab4c18e8972bd722b5231709b35c914ba364c4552471d63b455713)))
(br 119
(br 105
(k 6 10 0x26c91226122ad84b048e8bf2b5224248dc7536b112e475364751684889a36202859dc742155a40885488538094f78c8d4e25cad276a706548860d251d56aae2eb9)
(k 7 12 0x4748bae4608912469b58893a448ea6d7e304912e42b4e7090d14893645c8b3c5731d35d571b16e4d8608c11a2ad639729b9182b483639ee46cb112ed18ea6cd7136568972dda2912e557130939569135d8223a9b22e915888d8b1a03154ce468b09f459274bc5d72cb))
(k 7 11 0xcb344113410731dd5f17548b768aac4257e4d893936bf11668956d78d8d715686848a62a92c636bf6190926f1d6989bc742ad2d48c5d9632cc32ac4d986c71a622448ab55717068b1d5a5583455ac74dc8e26f7)))))
(br 138
(br 142
(k 6 10 0x157130af14f789f478b0d961569130d7f0b1866586f2de1616eb969c5c4d858982d383b1c5585fa8cab8d9330ff1b22c5fa4622d3378aa499a3691ac596136b11365592345ae5a6ef)
(k 7 12 0x10b20ec3091172c77d92744dde15ecb2546597e7d05cb4e730d8587d8fb53996af0cb3ecd3a6856a1ed31074092afb42eb2b90d33ee8e34cfb48e72c38bac48c9a634e1e2b4af2e491b0cd785812645bec56b4e9eb905ca049513f4f7db0c9ba1e78b5e2e0f1619a7070952b55e6190f27c53e469b2b572fb6389f0b165c9c9184f95b4f7d8fb2b5a6b935ddf29))
(br 74
(br 148
(k 7 10 0x10f1a661c1c43d5e46c91c1d7246c9cc1d86fb0ab32dfe6b8b16190f1f6c120eb15cc5c568ad7f91b41d726bbbc779ee3ec31ce678ced5e4cc41d0f60bed7215f072167da0e9f6181cd1765c3ca09628da16ad7f8cb30daf75)
(br 160
(k 7 10 0x113578a7d1d861bdaf170c1898d728e6bc4c8991332da30f98865c3e32ff055b1e2612e26d8263ab5fe45d1341c9f61c8c6888da6246cab77860cc58e9b10b41d1b68846c9b22ea70763b0e4624689a36b12464c6268db1c5891b55b45ff55)
(k 6 10 0xcb68c3c43da30b046ceb53aa8c33ed8e20ddf2322e8591342c639a323aace47d90d838c7435fe196ff30e2f2d063a1b233fd8632cfb2e4c317298c2c18e8361863a0d0f5cc8d634d)))
(br 66
(k 7 12 0x3fcc7063c8d8632dfed12470d1a231c8db45fe136c7186a911b9895a7f90761b464741172558b935d9648cbf6184d9fe48afc91aac5c9561238d9fe8b5fb2c2c5015cb4dde184b163c7443c20572619ff3918684d062e22620e8bae502548ff30da33904d996d17f98684d0646196b118ead30c4088ba36ef48ae6521728b048b4d5a1e2b92b4b2ef31c589e280aa63b65)
(br 58
(br 178
(k 7 10 0x3456e244b7588d184889996b76b987170cb54907465a28690d2a42ac26cfac79cb4626346132306117e659f55215b23688bf055ce6468cb4444ccb96c3562ff16e16323226919e2b77798e2b4c1a483296280afc17e911fec3329011feb13eb2d523bc5b98e296b731d57130a95f89ba2d6f0b20e2a499ac5fec31fe0ab9ba72ff87b2da31d)
(k 7 10 0x30c89936c7055a36b14dbbc1df314da12236fb41d86d110958c34618b12fcc32dc848ab61c8da286c2c504b177a1a19655c8c2ae468dcc54d186658b3a7f2346d574168bfc1230b5f9966b8bf6191330c9b6384cd7e912b44d8cb36ac42ad7e4ccd765aa5de236ef1de3be46ff0bf8d897246ab7fb0c8d94b163277fb2c5898632d6e2a57e26eff21e9f88b1ce6eb755c2da31d))
(k 7 9 0x569fec70ad2a646ef025e468daadfed119632d72579ae32cbf35d86156bf0cb99adc458d384ae48d95624596a97794130c1fe9b569858e1aebf1de18f237faac5193728d6f0b16e7fb2c5590754b0da31d))))))
(br 88
(br 74
(br 105
(k 7 10 0x7d97261b1c5cc345cbbc187593c61b0b0c344d8e41c5160ec325b1386824a75aa8aba0c4cb977c8c1e3235c9ee7d8fb8d84cab4bb898c32e42e5e2772b6173507d907a7cb49abc5720ab48973358983b9478c94783a0c204ab8ca458717)
(br 85
(br 127
(k 7 10 0x639df31434f11230e65dc4e1a8bcb486a2e45d437894348cc38cca4a2a622ec4b626c73bd1734889cfc8dbbd173ad0429cd14ce462871b0ce46cf72be620cebb2ac4e8250d372668dc7c569225dc4e5a0ee53c6d170aa46cee4dc7de335)
(k 7 9 0x85a5c91bdc107177d81566a9b262d185abc77a162b5f68bae491a322ee364662e45c91a2f197b85d92e7bd543a9774185b0c9193f27f23aaa5a3dd1748e822bc7b8c73de475518e7b97625d3657d047bcb66b13))
(br 75
(k 6 9 0x779a27525a3be82ff0f791cd4879e30b02bda3137f8459e30d85aec8b91942c4dc8e62247554b426cea31d1734d047b95e4dd224b5733589bec465fe8588cb1d2942c5c8a7cb519a3c5df6c3)
(k 7 12 0x7fb2cb30a94e8e60e70f578ad5c92345c48cd6264d4af3dcc761bec1a29b91a2e24e4de62d1858bb22e4c5a2cb7f8cb20ec315e899871724e618c72ee2723077a2cd145d961967322d8628261b1cef34576ff8c85dc1cff0ee4353683c2de242d17129579294b58f07107638c726d075c9350f19c9a2536331757cec839478c8f785883bdcc791cc47b89abdca1b1e4631c9ca6aaf8bc4df683))))
(br 66
(br 120
(k 7 12 0x77b2c8b91b42e6ab304dd6665aa5170cb43cd61634c5989ac6da665a1ddf1d0fb23ad325cda20d0f868a745d0b16641bee6ab906722c979f9358b893a0e1a2ccc71254d52241c5df645c41c360ec32360c722e6a5fa3f17236ef5588d97f4341d8611b61917351418dbbd96ff)
(br 160
(k 7 14 0x4d61677afc5994e2fe6ad31764b851acda63ec29d8ed33ec4c2062e778fb2fc5682b66e7ba26b329da65f8bf7d9ce6b0910b26b1b5f83ee7e20deeab599076383aa0434cbf8e907358b885afc91a36fb68b0c2ecc34b8c70c7539de65cf432d867711363ab55642c3a9771b15220d8665c5c5dbbc879061d4836191b5db457eff)
(br 170
(br 142
(k 6 9 0x69bbcc718e30cff212ad5589b8c72adeeb310e5cbbda627c48986f73fc32dfe2aca78dbbd7f350a71bc85a1c7bb0d7ea9)
(k 7 10 0x1f65f986a91722fd870d186d1023def137d82ae26b32e5a61570930cb95fcd42e4c363a1a106c368861b1c4b89761b44849870d3a90d1ee83b0c54a1b13426ca15a204ab48c4c8d8730eeab859eec30f71a2fb1eebf39c24599f677ae66b2314e688cb87853a2c849dcc73bd56117232468dbbc5d9962ee468db457eff))
(k 7 13 0x3448bc548b939426476520e3bd7f1d1865585da36ff5f8c3425f7350ab3b854bed1e10e48b4c61a1e44da64d5f67741d6649c87152c30ab21e167d9ff35156439feef1fe61c357e25c9a8419467391c244c53991b0c48d1b5f92eff689353455a4d451b444f91e7798e3ec426cb23689f442d7e425f618eb369a1c48e2e638fb68b0c55a1e1965db44ef21e8ea6a8b5fbfed251))))
(br 86
(br 58
(k 7 10 0x68a0cd31a234441c36aa1a685cdc31d2f1311e41a5afb9ac24599762ccd185831cbb2129768c8c25e13357da1c34c2ae273559a1a1570b226fb6889ab4c5181f6327f6992f2377a6c1fc73688d14b94624689a5cc73bd7643426a9989b1c399364793a4bb4556ff)
(k 6 9 0x69bbcd10ef94868c4eca1a3558ec549897620c9b3f8da2cc559a6c72a89bbdc4dd137baac7ba2e1ccab89b4c89bec7d91d1a655c4c7b94b49e471baabbd2335))
(br 146
(k 6 8 0xacc344d84d9d682a90ab8588726e461570ba0b449f9a286865abcb944e2f2d024448a0ecb138b8c745cef2a4d18ec6419654c75def1)
(k 7 11 0xc7232ef0ff2ae3ad125a1a6659f50d9189cc649ccb44365a8cc8e262a4d18e8346269b10d4d92368aac8b9a2117235f92d22e68c650678b2dfe2a4c73bc15665bfe32d12330da287d9971308332da3091523edde4261a0837b94ccb68a6c425a286c2c0de9b5498e26c8c86f4dccd0977891bbc37883136ab91c2da31d091a6c84b2dde26cbf32e1a0e6ab2325597ecb68bfeaa75)))))
(br 76
(br 86
(br 154
(k 7 12 0x18e245debb0ef35c8d9aef75986baccef5dafc8591b7783be46c74d823b4b1cca58e7137bacd22050ce72307322c4e82c70f61cd238ea16d17f839acc97015626859cda2bb6baac63839bdc48aeca1936c7898bb31e122ec2a9cc6889544d3759994c757bec639133bc5998f3130863c5c59c8e021eeb326244d2380b1d360ee2ac7bcc4c25d85b914e6b348859c2d5ed3)
(k 7 12 0x91b4434636858d1918a9246c70fb8d92389b468ab299445c9b35d66778ff638d726d5244c5dc2c4d8ffa2c8da275063c4e467f8b31362adfec798a542298e8a92b290bb34dde1942edae16e9199522bf0f748aac4d95e48c39add22d3598b32ec4d9317faac246752de02d36386386b9bd6620d770f2360e65dade160e6bb6b8bb2669b9cc3beab237faada31d))
(br 78
(k 7 13 0xab0a7559a6b710d6b93e475a22823bcd18ebfc429e28695268b5d563fc3fda2d713e68a8e167d8ef69afc7b9f620471878751f684994524b88b734e92653463b4b24a24aaac2d7f270d18ebc52234c3ee4af1578ab0e6429291a31d559291bd7e4a43bcdf1d78c6ca0a367b86524a1963ad1878aca82f71415490a8b5fc2daeb3)
(br 74
(k 7 10 0xc726257986650de2bc5dc2c5dbfcd79abc47f9ae2bcc3216d71dc1d58e9b98aac7d913087c8c98a1f13a0bfd562bc1cd176391348dfe27e162168b236859cdaeab6189abfc57bec831860e62acd5ae42d4d06789845b5e37357faad76d1)
(br 104
(k 6 8 0x48d4ec30d78d9febf13e8790b6bacc918bf8daec618c391a17250c3186b3788c711b61a26b3226bb7d878c2c9b11b7da16c313746e16d714e8da165dbfd7f35)
(k 7 12 0x17663a6cc30505ef1d6188da7b416b81ae80cd4a0c74caf74daac35ca761885a44d71de4fe164dc4dbbc9a8ded78dc7566f11565c5358d88b35c4fcef32c6c6b93f7b9deab06b996173598893c2c8dc7446cab8ec8e0203de6ad732c6c06f20c6d0b6baae8223b1b3ec4de3a30e6b0b78842d1b9888b3dc53c6e8222d1b78cd5febf)))))
(br 142
(br 58
(br 86
(k 7 13 0xbb5faa41bd76ef10b46cd726cdeb31134b95669b1c4d9ae0935998f1b559a6548ef04bc4dde9b09f55b5e6a6109fc2d663fd8e2a4c72ce9e2a667310859df09558599df3518e7d20e63a6da70122e2ac3eb4d8ec11760c741a6e1e0ef48e123fd82bb4b85d8bb4792e11b77a4ce6ff12363a6c226935db5d56d1)
(k 7 12 0x187551869107730c9b9894444937412aa30d2224a61cc4a213661c6cab3fe82bf0559361af1751c6c8b1fec35fbc432d6e27cab1470b34c46522cb5f8913c4ab0bf489e2b7778c16387108b996e20e6bf34d169159826e4abf196f15483fd96bf065a470f13626ce71b5f98eab0abac84da2e4648c46d7e918384cd2785afc398aaaa6b30f6bacda29d))
(k 7 11 0x13e3c64a9d2b434cf14d93a5055d29ca32124baec7faac8a90142b4d5ac71562ab23808d326cab788109aa995255fa4442a4af14e884aec5dadc2acd3428559a645a2d04919234eda70156bbc26d0b1de7f8ff26e1ebb41832aed2e12e65454919559b820e6f55858bb77a4556d1))
(br 148
(k 7 11 0xbb43c85a1e7dabc32e1eff1223ecd34f976c30f2d71561ee912edf6244bb6983ed36b3878f21179baacd32c65dbec2acb38bc3c27cc39191751da617d3b7d8b345cfb879e461a0e30c9f8ba1e3ec7dc3d832d4aae45b820d4e91598c74947b8d383a16515f6955785392aab42c2162ecb7f88bc3d41045d064bc95971901652a96e372559bc5ae9d)
(k 7 12 0x4d9416b8495ae65a274161aac2ed3648986fb34c619ae7fbc44d8ff1766bc2d56244bb0f3017d84bc2da6b907dabc7d90b41aec6390b579ae0ce9bc2d76ab6890b48cd30fb61885bc461bed5e3ec85a0c975d8bb0fb8bb0c579770b55b45222eccb30d0b0af8b8972ed86ab0c345e16d30652169b80bed7295))))))
(br 86
(br 138
(br 88
(br 125
(k 7 10 0x29c94a36951661b58e4ad0b445de1df11688c718ea73bd379ac24919594b66a4d469ca5de2527f24621e6abb24697688779a72913f7789fa1e87230b34882ee872343cd58f131a65d94f4ba2e25d3e25c478fe4baec4d846cd52ed37788323423d76ef25a469773534d8eb913534d3e20da27789f12ed1236ef918b0ae45546c8dbbc2e52e4fb4e2eeb)
(br 121
(k 6 8 0xb912e2e5a6952cc84a462bb114244bae5a6ef2468c889a64a78789729da623495a26b7464236932334e12c7)
(br 131
(k 6 12 0x10f0d187835da28486f8d9fcc75086bccd095facc2130d236d150a8c2fdde284bf848a12fd3223b2d424252b7899aea168aec0734c91ac72b30d849720df0d3bc88acd36d3)
(k 7 11 0x4648ca6a53c8c4194ed312e23c9b1369755891d3542d12268b8a31aeab12e29c7d5187d69a6c1fc8ba8e360a71729c7d69bae462ec45e36ab1462acb78ea6aeb12b46d7675afd1929a46c7593795d1e3a234b926e6a1955588b4e12176d717217e126baaceb0915989bc25764cd3775afc3aca3a78eb0c14da5ca3999a3230970fabb6b91b758558cb3584c6616ef))))
(br 136
(br 125
(k 7 11 0x1cc650cac709963c247798eb91563bd72eb13731c63a6eca22f372e8b975c3c31cba1665358e9b18ed33485790739a6eb38589b15f0b34c3995663a644dcc7579753f3b08363842cd39bacc5db444db1c42d764b58eef848ef2ad1b758d324c9b0f29512628a16a9039b4d1e14536c70a23ca7d7275)
(k 7 11 0x5ba46eb0b777c2c5b92b638b931e46f30b911b96bac0eb2d9581ce3a938dc25de10935e6eef85aac5da167591b237272e48dc2484932eb77afc4dcc71a2bb83853b1de70f126479d621253a7cf22a49f3e8b331c849d62969bc24beef34863ae4eb45c6389bcb55526a9b9e5df093a80eb0763a6c5998e5389f80abc4fbac1d61275bbd32d3))
(br 142
(br 128
(k 7 9 0x59c6c5bb1c26566bf039a6566284992dd8ed3095add8e46cc791853932a920e15e9995b1da6f314e4c80e73769a6552eb0a18d849869318db097589917663bcc4266eeb2931b96863cad1b1263a91b2ad1ab904cb1e568da6c4cbada634d1b0f29b18eab07955a9e46ef)
(k 7 10 0x344236ab2f96e2349950875a36ab688912dc688bb3ad6f371469993268c8e16ef12b63a46425a62cc53b1e1ef30f344d8e346362cc2bd32bb9b8b316ec709498ebb5bb461e236a32ec4cacd7e2dc9318e8ba127512f54850add8e8d09b638b7988b331c9b90a65a707))
(br 148
(k 7 11 0x142859a7130c72ecaf9b97e256b72ec89a6e1e0f6c72423bd429b69c1c918af69890c1c63c4e1ef30a72555e142d13bc859de69acc90887b465a1f542c789bec4cc53d82b9698ab34e2624655b5e160c78ca1e9b0fa8b8de6397ea3050b1d5e5cb4e0e256c127c6ba26ef1a687b1de62e430626ef09713649abc91ae5829515912250cd55e3057228e9bcd49aa472189b1df68d)
(br 76
(k 7 9 0x212d30c769bec7dbac24268aac3c9de84c35d7231d684855a1aa1ac909918ef5bc2c2549f809133ad09778c73ac5d88d6389f849d7237d863c044258f231d65798e3bcc784b4c2027311b132bd8efb799230d175cdc9bbec3ee622a5228d13657a861735)
(k 6 9 0x3cae5d7011ae759730b1722e54ef30eb3cd3e4b58e4044dc9f859e61cc9b69b05df090ef7589527ca924427e62515c85798457a12a11094ed13b8a458efb))))))
(br 142
(br 66
(br 70
(k 7 10 0x42450ccdfeab182eb1d61ef358494e304ded30ff42ceb1013ad4ed35faa48595675824c9b308d30960a7c48c53b4d2248c75b4c8da12919feab5883791b84b4c48c933fe36ab123869fe123350e6ff84bad7eef06f1a7177b84dc8c37b4e0e091549bde614e9b04741a2e53aadfec7)
(br 88
(k 7 12 0x45c758f36387bafd67272465f9fe2ac5597eb37bcd42fca12ad3e45c2fca19bc25670b08da1663519663fd095d9d61d7090ff8d88bc2c4fc6ceb84d05562cc2ce12bb21a7f93e31bad7e4cc75956a791bbc639094f884a5ca731cb31d69f3684fbbd0b109aaa26f79a87599453877bae13551233ea861ad3)
(br 58
(k 7 11 0xd31aeb30ab7fb1caba4e2e67e698bf34c6baae36ef18e4c45597f211e4a17b8a90a148536c77f8bf0bf7fd0435cde7fa85df3307f9ef350df0b3bd560a37fc6c6bc2d7e879a7171a64f8790f24d50147b4c505de80aad6615569bbc9f0d755acc6993e599e4c26089f3bc55acd4309)
(k 7 10 0xab2128b94ed30a348e1612b8494eeb69afc939097b9112450185885bdd5645c85c261e2030969acc1ee7fa6e1e091a36a74dbfd560df0711144e668bbdda6c711748cb18eb9f8ff8da13415588bd944868b231fe888eb46e022c72390d041feeb5391124613555f909404a2937516131104fc05099dd05a6ef))))
(br 58
(br 104
(br 135
(k 6 8 0x4dde6b711a20d134b8971fc794dbfc50889aad1a03fc4e7eff4d954758d7559664da74599ae838d741cbe10eb39b8bb41c7f93631c9d39bcc9bbad0755)
(br 85
(k 6 10 0x4651f28a23c979acdc759761cc9712e49aee12ef07f1ce36274c1759391cc4188d39c8d8e1369b9de4ec8c2de43134b835e165b9de9925c425ae77a4c99a3d76ff)
(k 7 11 0x12e8da4cb30aa3fe8a42449bfdaebb1264250d3fd76eb01ce8af39387fa6684bcd2e23c85a4ef341ca694579bfc778ef3ce6a41cf3a2c25762ecf328a2ec979ac24499373bd2e26e95a7ebb41bfdd7190e626d8e305d63fc84a4ca28338daff4982abfd06a15d81375713f42536b75dbfc84bac4fe8a4e9211064d89b9f93a60d15fe4ad3784bcd2f23)))
(br 139
(k 6 9 0x1ae31d1b7fa8c7f896c6ddeab2cc63972d31522c5deeb0d37788d98eab7f8d35c877a8dae14177a5cab34c4dd464b93eb1305d735)
(br 132
(br 119
(k 7 11 0x24eb118e3ccb393a848d98e3ad1b39aac5888f28c8da4d5626a5508324e6e1d721a0d149a92b4ce432d50aec968b1a2a42999354cca32ac31aee1628b2f4ac5b86358cdc3fe42509633375831e565dcb51979a5c6389bc6c5ccacc7aa8f226c5198e5cd564e236b31119db1ce613695b1d2e2e49da670d2367317239cd48896250d1576d3)
(k 7 12 0x25c3ad42bb21a6097212f0b464d3a28d307325d56519a70b172f33ae6a9f20e1cc1ee80986469b55887850a426191a6c14956d372350c1d761359da0cbb24e5dc1c41a4e1f52f2b79839bdc90a929aa56f31370769b1c31c2367f6bd2c4d9ae9ac9cbb5084d49bc2ce6f7558434c74d9844e98f2721a42e42732ee1e2647ba168f24699a563c91e8390780a6da6b3))
(br 153
(k 7 10 0x136970a35f936a91364cacc559136991111169c4d36c726e34d7263bcc3acab26d2e2845dafc4d84ad26a15db5d5228c47d06bb1060e6b789aac47d761855643cab89a6d8eff13969a321a6758d35dc641769b3ae32a10932dc18537230d35d9beab21868d7176bf1365192f230b7309395149d508bb25d6319858a3145308309af2d9089b58a5c2ee4258afc4d8c7519d65d8bb6ba85feef)
(br 167
(k 7 10 0xa33cc2fdfebb20ed320eb320e7fb1c898bb859a631cd31febb96a4e0ff2ee4234d53458dbbc34d8e28c4b952d39f8a1176bf292d38d888aa65a2ec4b90d5dbbc9f0a320e7faed4244da6c71e6698a134e265daa68a7d13e25dde5487b8737faad8e5988389b7fb1c2fe423fe5aef5d90b18e77a4307091a6a9b63c05a699)
(br 119
(k 7 8 0x6f20e7fc9cba8471ccdf1b11b858c77f86b9845d9a6471a68d9ccdf210ff9392e5d8809ff2d39885d5c46ce6bb2372723685ce4df350c72ed42698a32ecbf25cd354893a3646ce735069c1eb62ec9785c845d8bb968a326e7e2fe3669aa4df45)
(k 7 11 0x3acf341c699d634cd72ecb9798a32ec4db4e0e3acb912644d36bb176bf7faa43980ff1b34d366b8d324e859a71b399be0e2ec4ec3de6b31012270f79887a469b1112aa3ec8d36d38392343c9728c51906f320e89a3ebb23e9593589aadfec7)))))))
(br 154
(br 42
(br 70
(k 6 10 0x84a72c10e642d0d0b151bfe721d6bf93bbc106a58ef4dce709758b7798ab13760badfed110d698d314eeb5faa40e6d38484daacd30ab8bc4dee07b1cedf09798358f6f322691a6c39a26a5aadfec7)
(k 7 12 0x1de54afc31d22d31a2638bb448c748aac3dcff3f90e1fcc72127baccbf13b778f763b4d22b10a5a6d8e2bd663fcef5d8b30899cdee52c55d432de46737fb1c0e7136392d77aed56176b30ff5d9d6a95f8a921626c737bacc1cde61cc9b7bb1da699))
(br 50
(br 76
(k 7 12 0xbb18e5d8ef0ef31cd15bbcceb4bcb45b96626d8e5d85d9d6b74bc8c1aef7599d63bd76bf05dbfda23dd6620c7326c20d2239bbc48d13399214dbfd8eab2164ec39ade0226c735990940444ce64dbdd8e2ac639769b0bb9d9cdded3)
(k 7 11 0x1de31cde910378d384bbd3621268a8d0e2cc8cbbc7fa17170d3598bf276d377c2522b10a31cc698ab34d629722e1ce1291185de1a7091566991789bdc4d86155bfc7fa12f36387fa16242f789ccc699d7175490b09155bfc63bcc39bada28d))
(k 7 11 0x910b348afc31ca748b4c26eb35789b638ff31c639b5762cc7f12239b1c1cddebb558435d67f2a47f9debb5f8ab08348b1c7369a640ab7fa26c73090b3fd52688d32e47b884bacd33dddeab14654bfc559ee213197991369b1eba0ef5598f0915701060bcc9b122ab63bfe5a8d)))
(br 162
(br 50
(br 104
(k 6 7 0x2dd2ef3176226b32ed43070b74b9d616f2310658c65761d7192461dc6999add56ff1763fd562dd2e28cbb2ac848ff75a5d62ef)
(k 7 12 0x91a6c7b92eab3acbb212d3212097a09f4698e64b89148577093483acd327d7527212970bb998eb2ecd384c3562ef1321deb151907142ff5d89779891a269b12344e3212141a656e242994dbfc84bbd56223330913992f0910790a65a6c726624e44d6e4dd23859a6f71765797e69c1d322c47bb4c4466f0b17626f7148962ef84acc1d6bf0b78393b0e6b780b4d32a9))
(k 7 11 0x91404a1053a26ff559112dca169b1c34d2250bbc3bca7073778ef5f9a709348af0e6d324e59889bfd5616e7369b1d3321176638699e453c64d2284142ff91b1d330d17e1febb3ac83a02d34caa43bc246995dc1c5dbfd420d2ef091348b74cbfd56d1))
(br 104
(k 7 11 0x87c1c7f966176ff3cdae10b46d2346a8c50aee0e5f08f2cc85b5de60fe5baacbb7f850aec50ace0f3709bc244bc3de60c72f8ab2ed6f2b1575d8ab2ed6f377f9190b739bcd0b132bb83a0c106c725de646d0b518977591b236ff0e70b55855c2d092329bbfd76ef)
(br 76
(k 7 10 0x42ceb1a634d0f79aa45f8d7878694bda615f0f79acc34e122ce1e8985baccbb08391a6c57936d383820d6ebb1135baac52490a0e4621e269b7fb1c39923434732a5d63ad2e12d91a6cb311b7fa12ab6383da84ab1febf5d850c1c39c25a6ef)
(k 7 10 0xff15f0717657c2c79a17270f3639530f1521528d285df1b18e31de642dde09b2eeb648556c77f8c72167fbbc7fc3562146a915669b1c63bcc63bfc42d2246c50bfd0d1524bc2d1a3fc5d92f0b43562ef37ccc2ecd35889111934cda49cd386ac56626c55a44d323269ac4257076990791855cadfe8d6389384ecece64bc444eee29108da761a2fcd325cdab11425c52230a35df09)))))))
(br 136
(br 105
(k 5 6 0x1723ed1475972f71723bdd71703c8b142ae5de1a49f2c5d6a7)
(k 7 14 0x49cff07d14f4558bac1d56214e30a54b712ab11d5234d8ff3bd7646616162b70d258a54999323e9d41d51f42e8a99c645896e3ac8dd69712d46dde7b88dbbc4a90af75c84cc6c3b9664cbddae4cc25cc7969a496ac50b7f82154e4cbbc2dc58a54754b8ef5dcb4348d1a2c65d6ab17616685bddae266bb7f891bbc1dcef41a4699096bbe861de8591a9c54ccdd6bf))
(br 88
(br 127
(k 7 10 0x25cf70ea6892b0f42ca321e1fc9531e5a12d424ea9726684a16464ce16ab26e91a3208f8b92d53a5c45d2e3bd0aab4a93729c91a6a8ca0da2eb13f43c8992b2d4c8c73bc5bcb66611e1f43ecdd0689cfda21073531e12bb)
(k 7 12 0x256b2a2c8c53a2ed309569ae4d704cd5659c2dae2ac216528bb4d7216eb312a87a6c25536ab172d3166559a70b45e26f726e266d78c84d6668bae5a634cd71566bc6c5183ed14954dc9e46ef12a6889aa0d138b93746425da6519068cc5ca289b07d4ea0ca3939354cd454b94914f4542c8ddeeb0ab34c96a32eb9a841acc2cd0a55536d30d328a8ca0cea42aeca28859a897215354fbae4709))
(br 148
(k 6 10 0x26668bfc26cab99899d7cd18792713655cb5de26ec721e9b22eab345ef1307fa8c772566668c2c44d82578a790b2ae2ec15cb4c24ec791a1e858ff558af2462fe1727598af35c95216ff3bd7699)
(k 7 11 0x34d5e6b9d7170eb7fb448b9fe34c91bad2d45e02b90d33ae02247131ded30c242bad822269bbada30913743d76284aaafd0f45dd60a1a2cde160953bd0b93acc4260e7f94585aec344a1a292aeb918a11d6bf07a368bb2a875a165593a37230bb779ff2d0a148e1617675a1701345ff4512380c266a99))))))
(br 134
(br 74
(br 88
(br 127
(k 7 10 0x32c4ad2e41d16c31276192999aec2525375a6695aac959762868a19d0735cbb998c320ebb93c8c44d235d875a56c34b830e56ab548cb3ac659d67d1864592eb94689715e4b93aab4dcb420e161068b6588ba0dd61d44593925745555d6836189388325dd6c35dc6434854c4c91b2cee0cb2ee5b590cb46ca6563ad2b25b431972314f134cd36106eb32e330f)
(br 131
(k 7 10 0x24f23266f108b92345a8499a2ef15c84ce468bbc5aeb313326691ae54235c2bcd73e8f14b5733341aec2670b45d5e10b117235dd3d175cb4c42ce6459275157623693c8d1a2bc85a2c28aaccde160e28b91aed42127acc2c9490bacce448e8a22cafaccac534aad661616517465a2ab27791aeda6c3)
(br 120
(k 7 11 0x3dd2304f9ccfb0b1ee17669d3d1785abc445ee1a65dd3c9b7792b26b1709b2ccd39593e1a75948d11175774f85ae48d9de3bcb38b877aac9b0fe87b2cbb91b5c5163e20e4e4649b136b99a85d9af451454da9e53d64a7973359183a94c692571525a8cd9423e57358b8bb195191766ba6ca8aaa9acae22eb)
(k 7 12 0x4a4ab2a29a855c4ccb0a6eb26689a6e5230ceb2ae232d09d9d61f6269b94c3c2572d8b8418ee4dcb4650ee4d96b95ae6529ab4c34e4e10ba2a0d861f50b197174d461c45d7191ae53dd629eb9156d70ab32bac468d74ba6e4629e5dae4aa8caeb2b275a469b6987d2664f9174d6725dbae32ef))))
(br 136
(k 7 13 0x15e5d986176759860de405d661a6cd240cb572970eb256ff348af24696b5c8b9d43de263bd236b9d6096c6dde7bb5e5e35d2385a6491a323de5a40532c35487ba374f216779e422ddf230ff958974dcb572ab04cc2d5e48d2f6b8bb75855d3c4fa172b41c4f9525588b4d9d41674f77a161bc8b4d9a572f1)
(br 148
(br 70
(k 7 11 0xff65abc0decb41d5e4fb0c6b9230de8335cfa20e834b465a1675c650f57b044ada6878c342ceb0ef6993f4f21e43cd37bcac22da707508c332c4195e4fa1eeb1a64f9af4f1a67fcac69c1c87a6d82b9)
(k 7 11 0x10f4644d9aeb30465d653dfe7d5d85d95441d767d5782a896a4e5534e0ebb61a8461a1e29da607faee32973eb044b55626e1e0f74dced0f21f1730da63bc4f9774f133859ee69cac59986699770750ae45792b24f0f0c37fa0ebb2a8c30c383aecfa99))
(k 7 11 0xaf859d67fa8422d862ad520c383a8577231ae759ff0f0af1fec3419ae788c3608539013c62eaf202c3ac87fabc2bc2aaedfe7bb0ca2b0502202ab0ff57896a4e5dbfcf761a8422f0b579ae246bb75bc5323fcc121648dd669a2e25c9b0eeeb216d361c04a79d64ce16216759dc07957915d72b8bbc48b9234b5fe0eb96b0cd380a057335))))
(br 142
(br 146
(br 120
(k 6 11 0x1ee77b2cd346ceb48c65a4654d232473f4cdd6b71d691899a7eeb5ba64136cb99893b2c4dc8dde2dc69a869989f93afdd7111260a67796eb11de498f75b9a5962dda739)
(k 7 11 0x4441a65fc4469ac5ee1a69b0d2bf2c5df551a6127aabad7e216bf13b5fb4dee688659670f10b59afc4ac89c4536d309b5f84cd1b49cde91a6da6ef589944e469a4c69adc9ba1e69d65ee1d6b726c4dafdde0759bc2cb734c439234dbbd62a1))
(br 58
(br 104
(k 5 9 0xab32dfe28b2343c84d543feaaa2c65d6b121615639cdc78a0dd62b2eb24eff65afcb3)
(k 7 13 0x17e69d545997e9924609777a6cab1724db4c7f90b3ac9b77afeab3316e55893c3d67091563bd7e1e4698651e57e2fcb38cd166711049e1f09aa88da4e8bd65390eb91c251a21345017dde6f9993384d5632b109b16e5fbac18d139c9f66632ceb07b93ace1212e5c9d7658ba8426e16116b91725f96ef73bda61dcef17e23c9b5ba2c2fdd61debf498cb2fcb10ef759bc45a6d6f55998d72dcbf2e62ef1))
(br 66
(k 7 12 0x51cff1564c91b2317259c3c0eb77c8c933fd32bf1a62657f111566988b13e459c51ac10eb8ba1226c5fbae8e1d689c3dfe1df3342646a116648dde698b9116eb35cd30eb5f9970f2132346884a2e758fa53d334249737116599a70f11699a13235090f1117ba1e7590f7fa2c22dff331d6938ff77c26aab113234cb30b38d8b391bbc5f88b5c9670ba78992c5111d62652755998699ae75d662ef1)
(br 50
(br 170
(k 7 11 0x2fcb316e59bc45f8699cc975b8aeafc978886bacc858cb87a66b778a2c3bd565fc243ac8b425421d665afda28d0b3918b38797e2acbf88855bfda23ac77a1610651afdd66f78a64638f73acef8c9231d6bf1670f3c53246cb30837592765bfda22372720e8d9d7473fc93c8e12b1)
(k 6 9 0x659d71916f2314254afcd305997e8b889a42fe223fda234646990d32866e9186384d9d66f77ccc4bc247f8ff75b4632b1))
(k 3 5 0x1a65fa326917e99)))))
(br 136
(k 7 11 0x2fdfe759728506975c9475878abcb31e2b93d83ad33552bcb32e6161e2851e325069a1689bde4b5558a0c5c8ab34c96afc5fbc41e492bc57e8575a7c2fda242e4a34c69bbe2621697136ab13385afdfe1a7554652d1de4d996f10f165936b712d24af1a392595877a644c8d325346aabf75854a4e75cb5552aad3266659a628e27e9b250bfa3d955575bc57275)
(br 148
(k 7 11 0x68a64b10cb2ce1e264b322dae69041bfc2e506eb46913266ff3aeca44c95ae44fbada64cc8d172999d7659185fbfc58bac0bf37ccd62b9aa8b91a31311769bac0d146a6e262c4bf759652c48b9a28d65bfe1e85035d62650eb87a85ef25)
(br 88
(br 178
(k 7 10 0x7892d659a6b92330925b1321e96a320fe77acde2d71e24ce32968f142bac699de898b3848ef1664dab232d72f16b84d90632a5c8512e5150aef1064d88b5cbc5d72321e4dc41c3e563aca2cae3232c6592e549d65a1d6972a422d3626d5216e9b4b9d435d566588375a1646ff)
(k 7 11 0x4246bd1443d4278aaa08345ae4d746a152509934509aa875c268a928aad3cd106526ea17bc96161d695a4f370cb93c3caa90919675936d1a2c8c7590965a272d7f896c962e7511924f558590f49ceb4243ae334591893a8491bc64b4d))
(k 6 8 0x7f8b36bc2c7f859b5e162ab0b75afc3fd963fdd70f166485de42dfe49e1211acb29cd124268afdd7231236b891c95d6f1))))))
(k 0 0 0x0)))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H2_R1_H4_R1.H1 :=
  fun r h108 hp hmid e1 h3 h15 =>
    OMA.W315FirstRed.closed_to 116 (by decide) [103] [] (by decide) OMA.W315FirstRed.r_bits116 OMA.W315FirstRed.b_bits116
      OMA.W315FirstRed.closed116 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e1)
      (fun q hq => by cases hq) h3 h15
