import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H2_R1_H3_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H2.R1.H3.R1.H1`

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

def rootR115 : Nat := 0x81000020000000000000000000000
def rootB115 : Nat := 0x200000000000000000000000007e000000000000000000000000000

lemma r_bits115 : ∀ x : Fin 218, Bit rootR115 x.val → x.val = 108 ∨ x.val = 115 ∨ x.val ∈ ([89] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits115 : ∀ x : Fin 218, Bit rootB115 x.val → (108 < x.val ∧ x.val < 115) ∨ x.val = 217 ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed115 : ClosedState 218 (rootR115, rootB115) :=
(br 106
(br 117
(br 134
(br 91
(k 7 12 0x10f949e44fc8427d212430f3ca7e13eb169c142f4b1338bd2a4b13a8bd2a4b18791356a2c8289f12e51a057a28c959074fa1e795c82ae227956890a0a9723aa350c9425290a3a8523aa9878892842f6420f60a2148b58c3c9f83a9c459724855225ca32429f9a68550856a2c459f441d3e4851987a1562ed083a7c25e4289c3d7213f4a49783a7c2e63212942a9c4a4deb983c3d6244c3cac55b09)
(br 93
(k 9 16 0x1db174ec76ca509a585e932792129510341ced9da1e87ac82f4b54f9264c9e48e9431db07a58fb41d033b6b28712daca1295a89c48fa4e41c8bae65a21c1556a96a8c57c167214682ae6324652d287358492d4e47d96b590f24953b51a0a28c794b4b524e2be4b05ac95428cbd3296a49e0a8c9f44667709b089b04ba658a13f175c9e441e963ed0341eb2871175ca129510b49d172a9724fa3ea310f968675ad439392d0bf271132505f93a4b592a89fc5c57d0d078ec16a28104a5354667efb0fb42d32ed23214342e969976c1d0e10e464cf3f14b83abd092b24ccb52a12742d326f0449564e9f51cc44d94e26d0b3e83ca7c873882795e8fa1d5a0be13ca743cfc4aabd520de53cfd1f20aaf1059f89f87d1e6970757a4c4a87dca5173c91949e0a9f5cc4429d0918a51925425368124a53a12955e919085c1c9b4ac948cc2440a9d7254884a0438a4c4d8c583dc41860e84a544da1ea7a1303216ed4cc843b4ce4e5291f676c667e27e4fbee5a41c2f8df0b3b421c3297e7e3c84fd449397e5afbac88720e8c99c0ea4ac649b7dcb66227c4ac9fc649b378794fbeced5c827a8c9f1466f2321473f85936671464994321e9dc653e4d9e4fa09720e9fa19c45ad538b887a5c83a7e771920e8fa6e12b1)
(k 9 15 0x22c208f282a3c3a87d136839c4a18e8a71bced87a1c21d424754610743a0b0f53a048f87114e8182a7c4b43ead48912737a640fa6f519449384ac1da685986621367d424a70194cf2737a644d8acc7da615f4785a56422648710687a9c538674d9bc3eca74290521d6a9f043d2d1583abce210b4ba7e5f12d4ba131f12e53c3c3a8e2428f234c9b848d31e4fa9f0c69388b4d96b41d09699bd6225d0910625cea25c953397c20e0aa384a99e6a34c8fd463a6f04b92ad38b91d858d342e0eaf2a24b92a53c3d02bd1214b8d32848fa5d0225d621e4b518c5ac1526204a12ac931f69a98c3e92e5791742c6442a6c42902d39c876a6c4fd52930ed8fa8c2a5361534915295c1d2613747519bc4156a26cb51bd46205a616a9395a3c28e9ca053616b394784dc4c85953074ad26af3a885a5c5194f3f0a725e0e28c589029784c7c4994241d5222e8fb4d0b519bc96a429e93b47e322a53d1da7d9052c62f1934e7225cb11529395a3c8991985a561bd0983abd0625c9aa2e255219d853c860a810d35391e4252eb114e4b9353b51eab26a1c5192a65282894aa60e9387844c7c5a94e76c1d030819e4e3350ce102555193d4156b271173ecf23ee5a4861241d5e4251749d1f51c6411193a06795aa6d3eb913d415064161e56837a1c931321e4df030defb24a9394724e1e5ad4341e3b05a892747d1d05ca5ca782ce44e60b1915912f05254ce5642ac15076114e9aa2e1d69612b2b20eb28e92724f4724e92c3cb58ce49d1729d1e29e8683c760b514089321e8725687a56620792be8e9512a549028b23a2a42e61e8182a9c20eb25744de0f6b8ea6642c5)))
(br 125
(k 9 14 0x2a4192a154c5c285931315a5c93a44d372515217689cf496ae45c89f5d89f23d8325938c122e5f0e2609495052b4e4bb40cbc2989cc5d3f3392b83860ce52b2ee5e6f62c148f9314a5920f258cad1f1765191328cce45cc6be0f2bd1165ecc458a6222ce2ad9a85f13da4a7c8f04fc957656cb64e11ead5490520a414de4b4798fa044b50222cde14b2d8fd058b151724f95a1624092b1f24b2f5d8ad6485697b25a891314b9f8ad97c966b0927a4e88f93e87568972ed7227a4ea245da541b47943ab49592b96ae4c6224951f4519163cab43895a19c5f4a89526b2f47c82cfe4abb0bb4a9624ac9787925656bb969dab94d8c922405fafcf67f31027cfd0ead1dab954c444cebea7a3e28e7e4142aa8c518a3479d447d46679c8ed95899a3f070ed1124a98e3ea34f8612058a4fc415270305c8faa340ce52b27a20e955891f51895a746d82a7d820a915b119f96b8fa1c47d0e444ed2f93e9524e2b4ed9f88b9f4ad18e3ea31074a8a32563e4b88fa5cbe55c3ea8cde28c998639fc1d3eb10408a358cfcfb0512a4b4da2e4c1136b1294953e89712588a1d5a2c49f8a5a4a1c9fa5a9576cbd76045c44c14ad144a84fac497a54db4d152a48a99f84acfcfb3d25e2c51e11335255461459fa1d52ad08f458a310e45ac62a292a3116b19c8812b533a884aa1419d2abb16d4386f4aaa4224aaa39fbb59319)
(br 131
(br 140
(k 9 15 0xb12547697110e819e89f8283890653c74c9b78768dec927d2a8515a29d624abc45895e204af4d844a1d4a11287538b94145cac53e24c9292f536120da4291dda870c23e9da9f29d2abb1163251d3788ec154e21cb114e438de9576aa428aabaa2812963a25f09798568ed588b140a5c9511f43a9443812d034f4aabd76151369528728454a3c9e93d4b5629712d5353d3792d47a559214e4aa144a9335ca5cf11622c57218c768e4a74aaed3f172661767d2b49da6f1526f4d5891724a99d044eca51d898b90c18896e5910e27e7679a2e81116878dea912945e22959ec0c5088b24d2f1e258a3d5a0fa974f982194951b44a9f4848c13ea4c3ba7aa51522052a4bc9727d62ed5d89e9bc255764b85554bb59223e5c6669740c84bcc368fa2c5dabb5cd245298a4a97227e9313f5da94b73244b976b93e9430a53ed05179e8b925497aec3cd4af19689f2830f3cd3b21)
(br 98
(k 8 12 0x1e4c924a4093d1032527aa78bd040c94ba1d125753210ec9548852644ba257b310bb13252c3e82264a6a7aa53c92564c842ec9fd75821772524a53c748ec5ea21124cd1cb717223aa724a96a1eb92985495492a267d0e6338f2b997a042263a24d72c1a08929775913243d3a1024b4a9f45566e1cd4f1d04ba065a0f2975e89325cfab990c149591726e8994f2b8a8a744d1f4fc4a8bb3cd02255922554b17968a713d34a7427a5d498c943aa44390f3793d43d2664a565224ca50af4aaec4f52ac9141899054a88124ca553c3e421a41f4694493a52d745290f3cd3a8114b2113b51cd24acf3408ae93a9ea4e520fa7964a564af1)
(br 92
(k 8 13 0x494698db5d25e4a8d32823c9b56234c3ed06434d1024289b25da627d6ebd0bb4d87543da625d6f2d28a496ba18d2945c698bb54ad67a0f224cea2bcb51e53f4b1364f92a732568ba5c4fa162d536bb96c444d90f6996e037a4e1ea921ed31259593f5761eb72e81bcb53a8af2d53f4b13e34d2a730ba5a8859bd2a972ee5a27d0b0938792eb712a4bb4cfa13e4dabc53a143c90f4086f58837b4cb790a5d7b05093445521d423d6e54cac94c3e26588a11764dcb52aed)
(br 146
(k 8 14 0x8112e871e4951e21e50227c4c92a40abe5681aec82af45792e25e97438ad3c8ed4449f4a8870ed4aa7c4a95aaf5dd442f5312855e15e5d85da1d834976a223060a1931145420425d1d5ebd90c2c4ed4a44d2f56882a1289284848bd3cab52e11d4bcbc9f25e20b4b95c3c5d12b43ce61f511243094b911819e2794e882a249f21e9d28582b72528ba0a4385315a6914a56cbc4cb04da0875ac44f130478a228284ec465e415828911197ab4a1ae850c542d4e3050a564bc4c1a483ea6443d6e1e4fa9d1e2a1908419bc9d26c448a0cbd5a975e81bd7b4732460c1494bc52ad3)
(k 9 14 0xd32dc34cb74b9364faf42ec7350cd397873898859a67790a644fa1632464a1d134d8bd21da6b52865b9a6889da2dcd38aac44b51d5a9525e982305da17b151365bbb65e25e76ad48e9dac12f4a9898c13c45e9522f56e1932f69c545a9521bcd32dc6996f415e8d32dd830513621c81295a61ac634156e2948754c467a8917a9490b45c45c8b859a64b9691719278ca5da45c859f442e5a204790f27d0de8b90af60a4b4ed23e2f6429b28ed38489b28e64b4c4a57a0c218516bd3265af110b96c448589b42d92ed9893b28e64ca487a2f0513654c449692d64bb67a9513d42c9ea3a43c524e71d5388ed24a494f213eade0a0a5a1da71d0fa2bcd38ed2421e795b91718c64a1da73d8a89f26c42aa489adca4c544ae2610f3f988a9216c104f38cbc57c4e922dca99ec75daa1057b4e2e227412922932f10f3d38d45318e869d0445ada5488b5b8a9abe1626445af445ac5a7310af21ea61da873887d079a2a2c1c50eed788b707969c7caf5090b2dcd322d63498a85263a7104b62ab7a4ac489a8625d6e16ebd45da73184849963310c68bcf48727a830d30f2b710ea94791757c4c3a90e8ba5622ad)))))
(k 9 14 0xce41cf52d16e204b16983e8a75ba3c466c620da66f0a7af9070f029e33392a502af9e858d24579465a9391cd4e811a695968a70a3699bcaf5ec14449176982ad12d326cda43e5a28c57a54579e69b5ec244b50626c5195e83848750b595a3e0616f294261eed0c91e519117311319ad062644c3c9928cc86063cc5d94f41c84083528fb4d9092515a53de68b1f4799be7b0309294f4d908832549ac94a79ec3c90879d152d8b890d044a90ea712a2553b2587c7c53cfa0ada7ce48aa5af3458ad11256cb62e23d298182747daea4b292574187c4de22dc4ec848e92a4eb045d9e63e93a15253954a0a9245c979bca7a8a763a8120693a2a4b457c56921528b2568c88b4dabe72274a9264b7136ad85513a7d152b99789d8ca068226c116f39688b9ea54892a44f4d23cd2baca7423d16578934e9f5e22069ca2c4a902a713a9960c4e0ac5))))
(br 92
(br 93
(br 125
(k 9 14 0x22241e16256327d24a10ea926e22ed11740905958a913e810a9b18e695292314a99fa1e0e4141d4799fc45368ccb4304fa4288fc650e0cf1f27c6f22e829824665b6725f5125e4ae0a5f40bf428e168c90d21a9b19e4fd0f0b06d25563199681f53e9513ea325ab123e97a1dfb3122e0815192a12b1758cb63223281bb425ea5c5ea24a52b4d4be31451aa49b3acb6224ad234bc4bcbe3aa6252ea21c4368ea9b58cb61a13e19d0295079a04dea30de0de85a8867a065ab1098c6428a3311ba88fd545112f3690b1923265a891712a4f23212b518b9965a877ed3c4fd0233c51cfe162552f8ca6a20a414cfa3ccd2f25e82cfc51a7f0b3e894a469b27f1908729e320b13adb5372f8694f4dd2347c254e61953613d332626543cbdfb0910552535439051f43f5e64fd2f82a048290a3cac43390941519799490b54994b094365e872f901425192128ca0a2c61a9310e4250d9795d43492a060a748790c72f58a5c42440c165a414b17e90510e3c9632f86a6c1d46543909465053f50d4090a3ea8cde4340eb092530d299e74b26a7992b86d64498c52994679c1484ba53f27)
(br 131
(k 9 16 0x1291d4f312f3b07d29ca9254ba2d434e4a7d29c958885ac2cc52a5262e2a2c85252131d4654a42ca976a1c4d94e29e4d959136ed9da052e0ed4d9fa54c0ca5b4d0e25c79a4c2c54948509998fd8187d23a5d266a5c443c8da39a95a68727cbc09f331fa6526c99a5a84896c5d097ea950e41499a1d4e22e5aa12a79369d8fc30a12b10c53e8c5266fd2e84cdfa849954140a22874bc7c4994e2c499a4c0fd033b4b8713143daa42a642f31094a9215284a92e66d328647541a78a53b6770343c3c3f4a907ea1292cbe06d34385aa9e43aa5261849d9522a3334edfa671e49987d0c32543b4d2a12b96bb45890a3cc2536cf2b276a222764ee127999c7996c1754e8498d021d276a0536212195da8110d486324858a41521859fa7d498ed0849da3f2d837184c642461398fd31484b4cce810ed3a890b14fd3e86142506424f21fb234ac629fb3333a4c34cfa4050d308d3848fd2a45665b0b76a1d2aaf0a21f4f296842606875a9da1d24b52a3cc24ed0f2b54d890bcc76ccc86a421f67b038c840a422060a25e2e53095809d26109ec3d2d40a9c909334860a7d628409131740c186322046196a544652d8ba56b1415fa9f)
(br 128
(k 9 18 0xa307793a4c7ea3234d194b8c52227e98a8ca1d3e2332113f9395f0521c629e5267d1a64d6321dc8fa1c9a90da89bd4610f0f18a5f49a143f43ce3e3ce7e17e8648c69c7d2fb18f350e4e7724e7e91769cf41e5412d4c68b92f9d90b0fac5276d382cac3ec652e10d93c1443bf48c8af0b61f4cf3f1560ac54f89387d8c8a77ecbc93a167e848ec69da7e7d8cc7c939197ea7d468122e24c878587d1b6322328762933019d0e51a06a317233097ea9445d8a698d3a69fa22f273f487a2e504f640b4e7a24c3f55e8118a69d04939a615f4d4358a7924e34cc52990b314d33ec165648545247091a73d1458b94584bf6329505a8da8733c6f858a5276a70da43445ebe99cf64e9f2a88f92f379354fc744f9358fcec9aa5f090de678550c12ed746d4fc9cc621c4a917425031912e4f94697945fa10ea710f43a55a6890da0f30d1026d9291d0f29521a4bd1f8ea161210d97a3e870de8910e27e1a8e9e42831f4bd03439b56a9b)
(k 8 14 0x4aa5f19032a5a872562e13f03102214614ed0f1714e99852a1e2f2f08110e4f9862e958cbf4939277e87ea04c18e89b1122e87d0fa5d40a5c378673ea7c25c7340a9e3f0512b34e4e34e2249d6242c5a94f2b9096310288abcd325628e46a704b6969da06a28895134c4b92b2d58c5c5884b62e814a8a3254255a6b191c25fa12a58c25da1a7210f269ac4699059fa42a89361e5632510b2a62228c95a893658bb4698871367934e2234e42b5079465624ec8c91d4a6869f33e421c4d32865a69e9b97c26070d04acd450d029b9182052e43cfcaf23b09858d30549ee4f2b212869630b8284864b0b24a50d254f6430f0e2859214dc25e610288c9425c9f9283cc4469c856b3d09f25ca64d888a1c9f5a93b0754dcbe130d0871d622136874ee4a9492384bb606e9))))
(br 105
(br 128
(k 9 14 0x44c8784a1486a7a5852b4f4f22230d1b512b51562148195843e272b0855b90f3b10a2e91336aad12a70774393b42c466168f3e84fcee9ed2c89a773949d0205dae9fa86c7c27b3393bbd121bc85a1d1323f3b0de22f3d4663a47cef99c9d0aa31123bd0e48c77c9c5ec7eb609ac5d0e90bbc415131f9d874c5d0523f3b105429053eadc8291f35af6562144fe427d13f83a1c829054484b48c8fa7eb73eaf495a0e28b078b91f84a06162dc5d1b44163e9d8699390e8555a5c5b85947cea1f52e0631d66653adc9e893c749f99f3d228af99f3d9aa1a7b0ee998771cd4eab4295919e41dde41cefa091d4f507ac90f33cad95b3d9573d4666a5d4390d0f635cf48799e5329621d2e3bc4ee331f519f40e642c66761ae56a723a95a0e43caf0d6cf9ead502a121e2565d9393d918232874b9752307ececc62169da5d7a1354f4ba8f5585d4d50e61998a5c1c2ed1490a468f885a3ccf81cec3da6a23e972ec9e4a1029aa142adde16122676818fa5c28b0b1ad02af0e61ecab338409cd5ecf8b82f632391355ed041fb194787ec655e41e3e818491326689c9c99a4e21f1319e82c9cf75b0cf3c925828894f4d74b28a849fa86c2c21f412d705ae88f11ebd93cacde950da2557a2247915e751b4939be4a2bc3c90acf12386a431f8491d2268fc346d07509a3a9e4899b51eab24240d13868858e837c9d0336a1d6a9b)
(k 9 14 0x12142c7513d2d64286867a565b2b2670f296958a18b94e26e131d12d4da1e16a9b8e8a126c2056b3b09da0489c456a8b9d44ee2e5a855ad49b90c743d88f29e7629d570f86bbc33c978b843a5cfa11e1d5371d5a887c948792b25e4a21e8f0d6875acf5d251c7d2f44dc761225c4ed0b4399ea123a878872c50b4bc9425e9b25e978ec243a84e622754d8679ec40a1d42b586c0c8993385a0644d0323f3b26690a4a96c2c41e5a3e9d68e2f42062ee91175887593927217210ea3e90ab1a7c344bcaf518754786f4dc4e7216a5382e9113aad5568f15e1f51e1532d10b399532149cde950a9379115aa6c45c8a378b7204fa29c409f506979588994f46616a32169726c3e89b3a8e911e57c4d0740d0453e1652c9b16e9783c84519072152ec18e90d14e222b555a3c558f6ac8671e473215024ad0b37a561f0500da3eac56e25d033b8f91f14e8bc343d9364bcb19dbbe7247d0b41483ccc3795e53d3b4bc5c29e9dac50541a9e562052f040a5c9b3ca0b1f09b518ab14a40cec9b97bbc4b93652c975b84da9685a1ea24c52f50c1e3a0ab42a9c206321338ca1cf2a50a513b2eadcab1ed0a4093543a84184439194c4de85999198b90d84a561efd))
(br 87
(br 133
(k 8 14 0x8ca9ea325680c1c474bd809845246d8e9079689b41e1a3a417a9595c04c32523a1ec328e9404c2879a843a84971e652e0e953787b29ef329ea31450cb1d4bc1c5192e7e85092f2b8691480a1a6140c5c7e851642a11e43c94295808a111f2720297828ca40480c150f0ea77945809e7218c8398833cd2f2120a958971ce03331178087590d2e0e7d081798652f42057a95748909f49526e03090ef3a50da78829f48287d79c9c9707980a0a8f9584048ebce969310e3cd029783936b5226748e99f87d2265189b195d2812863a20f4b21252667133a86546492ba61eed)
(k 9 15 0x2544249f27b0f7ec344993b408a33d93624c7b1023dcd44f8f74b26e1aef14b26cf21cca396c778b74b26d2b070ef9e9218c893c64934094227c9da5ca5a4c499ecf22762f632815190949c5ea7a83d2c466ae4f55da08408f5195eced2a494b50bd4ac253701054ced021d44b4ed576663be973b21e46602bd4a880cf5074993d2330918a8cc142f63301358ef2321850254a3c3e9522a59e2a50d8284f2a4ea930ca404ed8c8ed83a84f616a90c74425da750791d56a84c05371311382849d0249cfb3d80854c860e1c5078488cc04fd2330908174a330f2130701d602424c2955e93e212611195192e7d20eb54096e762126149ca910f44e7254d6c77952127218392149e0a3bd27808839c6134b3d844e4f252d444e4f094dbcc4d88ea058a2668124d527989311e27c97409274b4649296a9b25aae9213e84ccde539cc87a5d02c50f64089312a75378409754ea91021ec93298670f240bcc5093e7b37913434815a888c342235d47c4cfb278281f4bd9cc644992a4788f02060b3d434fa932ac9c4153e4b94e105aea42931e44855d499acfa1b4126798df053ed748bc349986f93af52ac51279296a9b8089ea0b3325e223338288125ca135933102939ad2b17081978a120e8182a9dfb2b))
(br 81
(br 125
(k 9 16 0x50a1c328ba52876c7cf6890ef999f447c8290e922b8ed20afd99a04849da88a9286a1621b038c9de4b52740d364fc9fa1a96c6499bbca905584a0a8ca1b2721a52ca996a4e9b3790d21a96a0496c444d9deed10d8c9365aa3ca2ac689919266ef266a9a790d938206932d4d9be72750829bd55998a79be7e4fe72435524ec8fa243d8814446f3289fc7eab4f7e89ca6b33276079544c19dc0c9accebe2729accc9dc0e9e8f2469ac7c40962538a923f39438852a4a7ce4df3f8ca0c42cfa205fa5e94d24f0d3bc3c8a2fd4482a92a7d09dcfca8aab2f40bf493a122547d214759faf6321d41d4df571ec3dbf425c2b9bd0242af53701101415195e90b49d3f25e1bca4a3e4e1be7ebd8491710247d0e53c9b37cfc304de4d5499d82ea1ca49bd43277ebcc49d0249cfa43488a1aef276fda793322286a5aef23efd063849337e94b86a0b274493b4fd2724f470c630a725264f1f0aa9683ad3dda54452cedfa0eab15ecce329f)
(k 9 14 0x49c1ac7b93a7c93c744d9d28cc242f53e27d1d77bf48fa7e779093f4bd58eb627cbd22e5ebf4efa590d1df170ef998d6bd938b74643c9272a9337e96a2f4fd8ca7e76494b504090abd978bd8fc2537010f68e88926cea1365b9d6124745b837c5e333310d3ac9e0a52c358f72708997adc475352f65f19037af6129b80c4c44e4e3bd1916a9b16a2f4ae47e3b278091320289c9c2157a9b08549d7b198489fa4f0945c15135d2e2eef7ebcc53e4e8ca9653e76276358754dc342de764dc065e1fa1847d0c34f8c886a033d08180a24308fa84c64b73b08ecee121d5da5aa6d1e4f44f676b73f49d8b7ad8fd35c34e907d186b621a61061ada9e7b16e7624f5b05d238892acecd7194f85b19c60929475da7b0f65a8754a51d76d1c89893c04fd3b421c899a90b1d3dccc2a3274f9addf0313f3b8ed2d4794790d3b4de29f0d0a7cfe1b053b67221b031d281a7eed074bb67e84d5453ced9f8fd3b4aa60ce5064b4c125aed2a23b67f0d06f3b67e0c23c8ea42d3e12e98e9091098eba5e60f249d333796b513042f51d93c244253693c7c8c8b0a324d9bcf33f808ed23c999bc86a5a4c54f76ce4f314d2f66701266233333c88ca1c9b0565353b4c2a11d50e4e4df4f9f82a4eaed96c75df0b))
(br 75
(br 121
(k 8 11 0x14b43c5ebec43d0b20685d164240d0f42d05938b7ab641e173f8eba48b91d5a89296b0b27aefa584851d5abbc5aa6e0611f36d744d9df3d1f6a8955505059faf40c2671e6824fe4a42e2f1d93c048788160842d0301464a5c7477c9e2e45cacc2c8fc154b232a48bdc2c82c7e7e2548160c9df6fd276a582dcbc91d2dfa4fe1617a40ab72f4d92716b0b27e97a4e91a6dd21353f6473f155494da3a66a1d25f0de589028fa4c9df6464408408debda3a6e0f09)
(br 125
(k 8 13 0x55c450d0ab24e072f12d88ba4409fa23262d1ca7a4e0653e661bc8124e4f0512786a3e29f11102fd24e9d957191430d1338c93388a1a879789b2a44b502c5102fd829d339266414bd0f284ac51e16282a3d078f86321c589d23f222464fd0e2889027d829d26727695c1e7e831fa81a1242462c164e4b50921274c9ed643511044c7d8b053a4ce16282ccd0313b8fa56fd0a0ced12232fd2772d40844667053eb160e9f09b9f9de4164e0a0a1cbd93c7c4364f0527e77ba4ce5644dba48cbbeae1a46d1e49995193a12bd12574a0a8147884c64ef276c52764ee568cbf421aef448fd2f63327043cfc794261a21c797e84299c42903095ea6e5f01)
(br 129
(k 8 14 0xbd20274c5c408caed29e809de8385ac360a3f476c34ef58886a148ba4a817490b26cb741c43bbc3e8ee42d0e0da3ebbcb725c3c74a7c4a89b368ee254873ec04633f10b4ad1e54492c342dc964dc1c3ebbe3a21c932ac22e4b40b145591d5052525ade1e0619dadd3e1562ad6f332765596e4dc9440c5e027920e26d1729907202ef17b2b18a6b11d9990da7aacc24350118b4f18b0710aef16e314b725cac53c77ceeea439acfa256a92dc9b136e913707043cec9b9484da1e3aef7699c8e8957e92b1337ecee0e0fac52de020b580cf48c8fafd252ed77b045ba164844dc1e3a2ace941c4ee0eb74f84bd0e40a6c3eade0309)
(k 9 12 0x74c3c589d3092125e82d8ed86c3e764dc1c4ee3e2f53e0ceef9ca3a16eef434608a72f50784d2c2553e23e95409633b87bf445cbd998bd84884af64e45c1ae12bda590f47c3cbbc4a96c55d414a8f29f0d60c7094aaf443d2135ade7642420612bd4dc0447e5a276c52de7e16f1f9983e96b1f0e21f58a5ba7e4e434a924a0f26f74adc49d261f56e4b622c5879334bd0511922f2d4a8b722e813c8b0a0440b051182c7ca584ee1eb15392752e2f0d7e8609cc87cec9fa1e416664b48fccd0f62858cc42c5db3b7e92c9fa4a5a9da9b83812ac11e62efd24a5a9fb3f018cf2fd20a3cb14b78fccc07333d058a5b8c52de770f17a2dcfa4d43ec14828c62dd571f999052f4ab9283398d6a2ae2f2780cac749de41c8390974d3c304ed4269286c7e9641c3b60f4b4842d60f0510a4096e50ba67e1d28f1fa8b8e941e6684858c1ce976cfd064149fa1276ba44c52d5a89fc75d2465daef8788f91e93a1e793045453f408e9304a59d2799ac5c475079f982b50bd7785ba3d0f23aef3c8778bf430beb7277079f89555c4acad83330f23f52a0e642748811443e92b195ec26030b))))
(br 129
(k 9 15 0x23a5e8ab4790f01202fd0be2031d43cfc232ab8097a284ab8e90127b197e99c5b90e18a674a9191413cc054a33ca52dc679ec4367e174ce87509f4878ee2f99e47880bf4c52943d99ea111e67aaccf171fa4050e4650d22286a33512328681d6a30d9590d809e51e2849b1fb332324dc04528fd4351955a3c82a1a931de4e5017eb3ccefb1363cd013e880a6d7a2dc97a6d078e8cf2545ba329312f4863a80a6e1b09129768fb0e921bb6a23ec4abb67e232fd1d23d957172724e542a888714588c15fafb04ad56223a4871e8a8913aa913a0a1c23c9b88ba4a21749550bb4cea91d24f60a768749dc8f27e1a2028ea1c3bd0ea121e6788ea1dde9311d434e24f5de8f21a41ce9434e241cb6cf5de9f222808da445018e89f86a6cf21dc77a1652a1c9f21644455c75de93082a053e5b9f876a3ca50ed4751e9b0e941ce24da7e12b516a4750a23a7e984ed23a76ad51e2ac3f49e9327a7ea4a3e91376adc8087d7e9da3b5de87508792047ea4c779017ea1d2a095308ef5acf483a331d23a94a321ee2e415f6fd3b53ec1)
(k 9 14 0x434434eb130b58f89b378609bcb5478c14fcac8691713e4ab0656fd22e2ac9f5a89f7ebbc8292f44d0d3a5051d24cca6a831f82cacce23cea3a440c144a8952060ac14fbec44c8fcacde1514a9426f9983ca54ab1dea18b8509bc8f7d91d23e67a6c37a54ab84840c344dd8c4f52b21d425593623f2ba899c09a875092b4f9367913e47537095a83790ea127c27c877e86f9ea55830114a499de3f4ef918c51faef79a6612aef2d4779e689a6685226a93d8951357e9daa111f938a523c74a7ddeb51de6286b1ed4a26a8716e7b50a14438612d4ed3daa6762122a56a76c4d562dcc5414809fb2709f2ac934cd0193ad4314b780849ade0a45c82ccdfa851da4bdfa0f66f2d4254f655ccc3a5074356a9382aa656102184f29f0fda5a5423cb7498f344c80a0b2b378829fa931013f50595a3e660a0c04b195d8c528aa415833b18313539071fa74a0f2344c4aa270d84a1489896c165612afd416661d3630f73b082a4e5b135393b44ddaa92d8892545093e4a9e44f92b092027692b3b0953c8958485a9e42a56b2d2325bc2676415013b50955c4c3e85092a7d8f85bc045bc14254dea8bf6663f458a0351538559054f9c56a3b47e8fd4b60b331fa82a9d532b23a809fa5a8e9769173b4b596880a333329a406a317202b53c89584c2ce70f)))))))
(br 87
(br 137
(br 77
(k 9 14 0x416c276a04325da2060b410c9869db31076a7475324ada5a7222ced54c445096a79a021f4b5264c941c8e83ec2d92ed0bd0fb3d33d325ac04e622c993b5532115a64a02434c916a4c93a5e89967c04e7090434ca7b4c8ad3a8a0a64fa434349f4a907d20a66421e424cf2b50f23e87d5186d1e59e998081e4fa45ab43a9e656a0240592991e65697a2b5323a89ec0592b53890d3a43ec0464aa4315e64650580af5022643a8e6134f27b21a1d63a475da810d657cc62b9e615d5a0e437a4676a64ce1cc2046f5190d67954ea7d50c543c85e9ad021e69d2b64a204bd458c925a95202bd0e23cab5322845e8f6711a56a76850c844e95a5aa4c5192a809e68110163a648086f217232c84904935c8d5abd13da490227ab590b24faf120a1d4a180840943059283cd02bd2029d202ad84856bc45697b092565ec145255a2044a9cd7a0f2ad1b6bb01252828508792864682d76030d4c899085c3592751d215a4ed16024061a7b0ea1930d404f2935a84e5432916b1115a8abc486942434eb053cc95a1a50491a125ac850d05b4c8cf2f4935dbe9154ad214341be82828a25ad74ea5042b8cf5d50c04fb27)
(br 69
(k 8 14 0x5eafcad22a56bcc808ed2b61220276a84a52f4e641456c06720a3809e67d1e680a9476a8450a02404e2ad8a8a518ead1e687af5e3192ae998ca1daa12f632254750953a992ed10d2f6962f6730119232696f15f9011da9928476a422565a2862ac10f11852abd838769352635d84a5a9c9848c8e23b543150a497a7d06fa9954a49c696f156c2c50a1e29506254ea07d60c55e6142ed0faf11324e47b50c35924e441d0f7692d4e61a610e209a1c9ed43154444c94a3d926f156bbc3cd060eb0717b0125af320e27b5d1265ed152d79bc52a3c5012225543ed160307262809e2f352852985110a5308a53cc04294f2f156b1478a0a4b438c7475838614b5e63c475568789e65d1e2ad3b476c3592a9)
(br 133
(k 9 15 0x22aa11923c5e6c51274a5e6e92aa64a730d142445159289322278a958a3cc5494a3c5214c9431d74864c55390c976c861a1f42549974af4a38999c9930d0a164bb6c26509520c8f698ae8c3011458e84caf5d2628bd4b52a50bc6ae1f433a5433a0299086a64b53a90592a4c3e90522e5aabb013a90592a3c4e9421e4652846f1d2f34c9ee4e284c12ba414a155e730199cac54942968f14e525203334e821d43334b4c28483bce73314a0cf99a053a50ce42f68af1454fa76c648489328ede3b511404828bd80ce44c942264a151c5450a7280899554c9769866621a50b245ec041db0d065769d5014c8c91d461509ee961d433992f10a12561a24d3a1ed7b0193afc5e91d496423a4c5494a48fa76a862a254c5968a3c84a3c552d69824ca1266631507d2f44cc76632118a1bd2b2da58cf1841da61444eb471d32b1dac90e64e97aaec06670722a848f322a30bb6624550d20c16b591bca54d62a76a1d4216aef266ed889350c333061aea6b3922e86a6a0631aceab526a79286bb278088f1428726296a724769e0f661aea649ca32949454e63a1753996c5c4c5498a8932668ab53b5e2ad)
(br 61
(k 8 17 0x19477ab43bd01648f33c50162a941b5923bcc5528ef1e6c52a4809e626b3bb790d26a86c9509a38f32baf122f01426b61359cc0666ad308434c2ad2a5da088a6b5b1555b2710156b4d6a26ab50f362a943cd8aa953a3c528f3404f122278bbc3a9e61d57e4059e7156878933494e2ad62882ccc74a1a62a9ced54a4c54a669c8ed8a9356088aa731934d9e41482a1a79d65352944d60229e1ac9061779a654bb50ea114b8383bd2740ba49ea4e715e92b3cc464e30914b699530767895a970528293892cade2f32722b64f0162a744cd21809e618612404752b4c9a59e21015f95b093cc82a1a4f50d22aa2a1aad2fe025521a79a023a9924355a4057e71938e94355243cad15ab0a121e2ad32697070649f45e48d3327a67d2e0e24f4956c05a641d0d192495153a4ed878752b49289ec85dac986d2c74bcdde99)
(k 9 16 0x2fd073989387541dde7d4c82fd07809073a9cd2a3c456c05050c54967a56bcc5498b0749849c1cad27a5a8f219256bbc9e95ac53e8cc4d66618d4e1323ecf5072b5270f0c9778f39e97e1e6c58384cbc47956c951e0a33ea027304067a839f4e69910920f0f1a62f6329ac04e69514a0fccf4090f4cd2a831353496a2b4ba1e4713b4435de69952c94c907083b14faf106162c054a23262c54218aef11153c5014367a99080c54f19ea0eb50e94545e12b193147e404ae6140a3e7608182a0279881295e283020e6f80b4cfa9920e4cd0641cde20ef153a545383cd8a7d0f13cd8a6152862985024c879c953b2b93526479b243c6b6406668131a3c9392f8792f3a894a830f7891907d47b14409063aaa60a52c414ea92c9de607d3aa4ac583a4e565b1a68c84cce50f132c91264a9322429cb25434f1264c92b3d77852992ef13a2473d4ab15e234c4e92ac511540c6425ec5409422046f4a932315272b828a5a2a87843926b599cd42b6b59f45f270814e95b4c8994ab4c24e0fda61067d1bca762a053a204a52f46f4a8d34c8828eac549cac1d4a51bd06315274393531526ad0619d8ad0c7409f5420c73e89ad6cde53a053a2b53d212bd4a92729d094cd2719808f113a4aa2a78c64c50ed326663b61e43de2ef12627499123809e29569cac4a932439494988094287202956983b53250b25de2744161e80a549362d2e0e6b)))))
(br 131
(br 132
(k 7 9 0x2555a5ec642562efd1218e8732034b15a5eaed362556f25c4aaee322fc80976957ec8ca589512aad5d93b14956896dbd2abb8c82b5d20815ec8490cfd2abb4dbcc3a5321013599f234d82550e4b1327b1214c86110e4b4accc4c840af52b235d8408f6bb04391f378e8992562e2649591c0696d3)
(br 157
(k 8 13 0x49440b144c48142cbb4abb4e90c9564e25450298c348c895465179691918a77c94929de8bcb6ae0c592a32bb0c994c2e7e1df25a5bc44f440a46529932b5399e8581948391a545653d4ad5d76fd1fa629470f2c91014ca4a814d8cf1d2a917653b14a4c65e62b37f106611923a6635324a74d5c142ed30692193710f61ed322b50eed98d2e17150c59f947778769ac4054e9515a40932508f24c52b0d9185d99e954044a86b25482b1603412d48aa5e4052a82a9e570f22a829051928a9238bc058a13d629174aaec9ec05fa4044b953491499e9d25252a2a474a947e86176a56c2bb8c8ad22a8ca048cbb55523246515a4d1c5fb248cc06162fd3d3a4284957692512b3d809d3611920bd9ec8c3c92b2580d2ddf33)
(br 142
(k 8 12 0x590d69b07b4c936bb2028ba923a94296949142e9137aea2e5156b0190d2c879fa16b4c96a60a5f0190c8c04f58a939fdad1633d362a44994ec5a581e58b155249296d3a4e280cfc7484ca6e03215dbcc284c5828a122dd25acb518b5d808e9968b52a445b148089b50b4e2a14ec514ea10995fc05fb2b082a96a1a49112569ba85d217e74cfc438e21c4a1a4d2e6227ebf15550c15fa3165a0fb4321a14a8b74a0269292629d22d53f80d1480b06430b)
(br 152
(k 9 15 0x38a54a9076a56327e8e9549654b22e88a4219280a64a19987b4d84a861528fa4ca1c7b0952cccd760a143c552f10f11a5b4c2657e908ad4051612a80bf45f92b2d203214d89511643cd3464fd4a9644b52a0d29990a6d762034321b510fa3d8ea22c7b192809ad321ac7b5ebbe9723242ab8ef9f849ba53624af115277c84629df15a58629528ca1c24a91a2e711f5e28ca548cba4a1a33215dbcc534649425acf60288a1a2d499255e222a5a9c4485154c96d3ec044465a78a553625467ba55208f22d5a52d213ec0422d4aa72829692945de295628990de8306f3c4d6908f14a9f5a64a424cdf2f037a5682255324bd4f237ecac9688b1f499908e9485a62b5010de952a68885697b0130afc17a6180c843b6a21da5eaed010c2ad45ba6661f44ca2c5d8de79a1c2ec5d9e28b17a379852a1ed421013798532bf25a86c841ec8b5697a76ba67e2922f60325444f122286cb4b89766488b1f5e61c4bd264e9a3c5429467a544a9847d26576175e61f5921f4bd80c86970b)
(k 9 12 0x18a54c45192534915a62a32254a512a3ea7e031725a454a9999364444a5e3171323ec8480a2240511b0ccd761e288ab492873092970fa4f5327990aec8ba2245e4a45e4301a5b4c45cbd9ea4219e5ea0c78ab51615af1485361494955af1a58950792529578d249ea322f58b215dc8c31519242ef0a990ded1624c8a89590b3d364b43c58b25152255df21a588cc8c9ea972524a97c54496928bcb44c936102952467d8c953215dbcc45a66314d3a08715a8d3143218291725e82c8602284a9142d33144aa522842cb1643232031719e4848ba52952b58a295a725788ad2a4205e23cb142d502928ea20542d38a8a1101408bf1aca73794b172529ec8dfb2b25a4452a80880a564a45496bc511406964048098494a56f145430830cad2a4caec8aa22496034b5f895a841be67194060a0a18accc56cac4ceb288ca5d23a4a7a2e9528e79bbc4a93a2557a3ed252527e4ec06430b)))))
(br 119
(br 133
(k 8 13 0x1354352d4a44a9da74a5b2506174c6486a4a2d4a1324a976869294b51525092a52bb4961930d17e95032b261a3264aed14d3b5425494d52c64c32122a88a42749011925ec9536184f10889d64b470fa4e87550ce4c94057e12b2d1e68b05ece4c95fa427d8c8464c3010a550c5421ce21233da2cf2147293ebc41ed155f9d21d48b496971156d143b5424c90d3b4bd4a8879934b3ccfa1ecf31f4bd43464bb4888993261a184995e8c1325db613284ca8c1f5473f0ed405325e9934b4d8768c251c84e98c89310ea128e2f602950fa272ed3a92380992995fcc44455a2651922a78ab4bd518b528469142ed0f251a6e4222ca52b418502bd7488b0a11f4654ca8c274a17696a4c84c97c4f4587d2848aa04409da9951cfc3d8a14e51551ccd7f1d)
(k 9 15 0x7b11d4d4f7331029a8ad88d2c26ab53ca4274a333b13b9293b5ac34406660ada2c06964b41e4812566a21d93013f6771710e475333d90d4044aaba10e4ac064e54cf45a9da53c84e99dc3c98a4a2b6499e4629ae7a4f5254a85fb14879465fcc4254bd51c643e88b6281aeb70f4a864c643592b0f9dcf5fa4f43597e4a96190cec484ea4ca2c3e9174b1279e85e9a653a544aa425b1ae761926ba5d0c29ced548792fcacd853117e64c85322fd427b111284fa4087b27d3216a5093347989278ea8e1a17e132811f67a2047da59ac5e9154ca6c3ea2e4346086717eb73d4c9ec3e92a1328b1ed7e4dcc431d328c84c94d19458792fca34d8790fa4c916a324ebfadc744c8bd4089b52cfa466420999e9366713253099609ecf226c8b1327b5f9410f226ccf6b21e0b73d93d0d2b3b80c8c12b3d28e329393d8b890c74a5c5c4667652cf63a4c90f2b54dc9e02254adcf410f31a5c54476b60f731a588ca9d479dba61ef3))
(br 128
(br 149
(br 147
(k 8 15 0xbf23b211330506f4c9594f94a3ccc90de64a652e4cc5293b252168e91d9092586a64474b2b5499e45693a2b4595a8868d73d276436162863b2128e28471acc1426c5e4749d2b4bd434bee91475656a9c95d86afd327b0c54e92a5f85ea54c228485a544e9ec2b325285d24abccde26ca109da2c148aa4a8684edc63a52a8ae928a6b2fca294a954c90528a6b126bf5aa0440a768b8f31269da2e79cf4f228a595599290f5febb0b16a4955d3cbce4212e4d926b50819e8408d2c5aea7437902a1145b2835a050d2f6c2ac8f31e71510d4e6173faea660a565115053b0c6b5c5c1cc9b1bccf0b09bb293ef34a9f45292a2943aab4c217b051e415c932da54fa0da869ec4a97e81294474f1416429306d9086d5fb253230440926a595947642791323a8a29050249c144c92652ba42648124e4a3aafd6a8f)
(k 9 13 0x13b2145429d7a4f53a811323c52b233248aa8e43cbf9a88aafc2b61f3d64db4535255745ac364218a22eaef38a8a0d853587d64576428a93d1364fd0f2da542170fac9ad020d70f21aa6a7aaec848793d57642959182ba6b87cf4b2a9a9e93daec85927d242486162724847978d343cc558a4f5faa51578c8ad3f62a22cb514d99a8e9fda456984cf858d31fb2f25e102d39e9e46987d27503051324eafc12f55cde737e8fd19e9f78a562f4521a368b54f4fa15a5a9c445c867d24643e17210c54589b314fd3ecbcd615a2d67a997488f28485a657e3f487d043ea1a7ea843f535879358bbc52b3113a5093219f0b34cc5908fd4848ba2a9e8f128485ad643570c53c62f4b14318cd39e90585cccd626cad0de9d2940e6f185a64a1748b513a3e98b5d3f44c96a3162f150a19a685c853219ea11f54a4e95af113e1ce17333c8ad0733c4de9d09d40a843c616b52657f1d))
(br 133
(k 8 13 0x1325a8e984c74274959ac9433d325ac840faa3256ae5e847d2c4c96a3ea8c435325aba6b7271494fcfa8285ec26431923a939273c52a19e93a22711a48ea4a494da476922135b50e6a869e4515093ca569623a8bbc4478fb271e20ea8f30d0c4a8aec9c324c309ab9a65ecdd464c5350799a87986c9c50949434f31d74ab49985092a879384cd1c266428bd2c264a130ccc508869a4c115b454cc9cf621a9912a39132408d22b68ae91324252a2465ac2502bd9b8ad4fc3d8ad2f4c34b4e498a322d63af1102475322648709945d3a817485aa057a126ad2848e97a23ca11c55ab52928b8ad1b6ba993dc9eb6bf)
(k 9 17 0xa50719ea645e85ec66869508ca1d4a4cce49e85ea56329f15a9787ec2535a1c3c5a85aa733333e8659c2b53d4c84090e4b4ad0d7623a16a64d9d37a2cf43dab6964dc5d8f76b07b28ece59c53c153db5c642b4f221d2a2ce9ec65033510e51b267612b4313d98a4f5b22e536424f66a436b73b87b4c0719aab49b1371d466125b4c53f45acd62a2131926e420539c68662d2c3dd6c2967a5689f3c89ea7d2abb8b88f14b478ad4996c74a4245e967b23a3a6921f467a64b590a6c26481748814a8ad43852c748bcf4ad3caee4ef317a255a67e8869f64e21a990d33e8fd3ca567622f0f4fc5ac842f4814c52a104e3350584fa52c5e76fd2b63c90213b4c94c1ed4635d6cfa0b67d205314ab4c4e92a13a591c4178d32f47928eb69b9f40bd325ea54b622e95176990de2ec6b4c96a8115b4c8ada653a7b27687a6e7d20c9e7a11538cd4d30bd3ec9c93927868bd9acbcad8d3316ba50c97c9e9212f2712e2ec7b4cd0e1a22e6a7928c3c4e293959425a695568fd13a274d2528fd454faa31638aa673d17a4e828d4f4d4f4fb21040af54145cad9419b9f67b272663586b978a49f48b51c745d8bd2b5169087d275460d293af47e8695eaed2b098c87d23a990f297ad4978bd4a86b24cbb3c839d1d470923a575fa28d1d8a89acbe125743a8fa3cad48eaba86840af66b0993d6c455099788122c939f6421d44c8695e9f44246b5e93a81518485e28ac741a5332715a4ec24f249c5e977094acdd365644a93a4c9a44e9361d5265a93b1d440af5164cc74629fb3113a0d230af66a2544a926ad27632265fb0905e9ad3a2f52a4990d204569ec8e8d63f51d4348ed6cf6754cc9d7f23)))
(k 9 14 0x27495a7c2c1e52f27a9587bcc4ad3b8ba467984ac8c79976938bb9dc5e7a07d409834917a8bcdc49cfa98a54608593cd1d40a9e5efd0faa38f31a479a9c9e9f5021e66f092bcd027d938a93042a3179989b9f64e818ec14829fa2542849599c16562544abf6462548aa841855a4a942ed07b9fa2e2849576bc616bf12a2561e2b490a6495918a1061569323254331019532c92d48ea868607d49532c90992ba7564a869f218591143c88a1f2b1022565dd642594351d1c1c4d31d908565323ea5426495b0a048e9252d6567112aa193c2e0a21691a6454c444392f4c81f64685d3d174252a7103ec8e9e1f62e12b2384a0425e5fb265622ca72527d4c64612b2785a85fb0d0ad848811ee9615b090a740c167612a266818ec1656287050955d840cee0ad316140a221c525256b212593a749da95591063892b3178cae1e43c8e88ea74de459372f61249ec28109593a8a21c8b204cf8ea84174a9256a58e9350435763a815e88e9e55a4a5312862069f1d4845e91556837cdc33d6e3b2b4c898c3c5ecacad29e95a8614245cfd4b9b8a52045dadc762e0e2bd10e3dab56af111e43d0e102a5061206329524a50e42995d840a74495215da642063aa15fbb616115152f18ecaca1a4a2552595c9c3882057a56aed362ee321c5198b83c9029b16a4e9c43d8812d87117a8114a5e95a795dd0e4f0907b14f3d0e3311269398b25a594729e762048712562a325b131475527bad89288b8ca0422d8a4c5533f036d0d32529194a953215dc3c84a2e8c90f9288ec5c8ea4a90a642f4ad5dc24b5a188b1174547445cfc8b96a2848192c9e564a438c7445cac548bd47532264e23c52b3112b4d502274bd3890f4252b1913a9894325a7c2de6e9)))))
(br 82
(br 128
(br 93
(k 9 13 0xf2c524a0f2cf27e769b13b3c86793f3b115a4a7e90c253627e3cced8a26c30b144bc958c89f33d3607e8727d8b3b36d341120df412d49b272a88acec8ac9c4964e33e767d4dcf449cda4d4953493b49c9a955121b445cd4953090b26c4dcd44549fc94da9a88321c9b67cec1594bd0f2536a6a4ac9cf2ad25617d253b89321d5a33c9f44833c8744ab49989dcfd46478c843967378872fcfc49d4643c7c9292128e2e1e48726eb3a8c44ba612cf8583ccfc8aa4e16b2f42d079fa076d13f2f92b24b3f3799e691469792ba5c7d3621c811179799c40d444c90221cc33f25e26c4ccbcde8b1212fa5e26c878f9573ccb59e71f0e72f379e58b1d0be27a4491f4bd8a870dea328247df62f88bc7c8bb3e7667b184392a810ce12f9dc5caa89a889dc3c4392acf13b6487d0fb314eca32f458892924393b519f416461a08618ca5612fd)
(br 99
(k 9 14 0xc46d21e4ae4242c95c850f45895c3cdb4d1f699887a46ef3ecf4858614589521cdaad2460cf4ac8e8247ca323e957dbf44393617c51a6e4640d0b0f32b398518a34c84da8d9f2325703a08204aa3689b4ec0e4a0f25190f5b1ac33e8703087a5a430b0c5a5cae2e1e4ef1de7305f9fddd631de2b48985a1e671d08728dfa21ca38e8439326f2867a1024c9544f4aa7309a22e99a867a850872655a6da88a592a979b4678f342cfb37a8e7e12a52d2f2564a24b4b43e6aad2a2a092b998a117e2e4fd1f5652f92c744ae828b9f6fd07b91887cac67c8e8240cf39295b4ae2e43cef999f73d3c8ab2563d9f6f30de2251f17077518774ae42994ec9c5b9277e91d3f421e164d07325f277e96e7d3b89d4852f1467e96e7d0da3ed237ea563212f93a742aa165bc744bce693bf5122169528c870f251c9d5a4548fa64cf14633ce70b24efb25f034dc24458f28a91f4bc408f245d13354e830a2c7908b36c54439122549b21cf22246143d1735568c526c67d048cc5c8ca5e2ae3f338e8379329d22e5593926715458cf7dc644c87967a6c45ade7b13)
(br 81
(k 7 11 0x26693a7e455274fd373d23211f1726616494990de4c935371d093954691e66a1e52aad084d9c97a3e4f53e47cec9f8574ce5e8b2cbf4425368190985828cbc8c95b4de069f1129293f49e1211293d253f3ec7e76b71514953b9e95a0ad2acec8b8c94b40d2722dde1134b24681a2ca092349e124f4958b8b3c66073b7e88e9fa890898e8fb19212424f2ad8586f08b37a274127f250fa56c2536cf)
(k 9 14 0x9b5110e4ac1e666ef9ecec90a844253644a7acf212b712b8e87933e7ab51564c889a7a57e56512ad6e9d085c269a3bc9593b14eab99ade7a2c7270a7979354ae7b3b425fa42d3d5a90944c999078485b53cec42512ab1e2338e611f171f490a664e89b153b0f04da1d09a684d42c9b3be3a21cb6cbdfa22f3d2130b11da09f63ee7aef0fa45c8bc9e7afd6793b4bd1324e4f6762ae2733121a6c256e1023cc9427d023cc5c3cbec3ba64276793e83ccecab84add3a2571d4f467c2c8e8799ebbc1f63a9b5ac0c15a8398ae92542b58a5bc4d1e44d3b3f426b1d8c95a83b1489ade5e0c3074f51d1212e92a5390e2b5076296f3b778569fa1e4c96282caac8988396676515bcbc0ba599082b676512ae26274ad2765d74890a26f12271962a3c21e6610f6b4ce5e21c9085174883a7a5915cf2b79dbbc9e8b391295cee1620e8c82a944b51e67b3b779234bc1e67a8ccedfacf8185ba16ad0b58aa2f3d0a221e2afd10b2dc67a6e9a2dd5a2474b7ec2491a064d495c84314de3bd9e5b9e49198a5bba6c62dccf19ee94d8325de5ac0d0b43c74218616292b0c2c5539210d2e90ae474fd279e56e26c8593677d34779371d1368cbf59f3b9f8c54d4ef3f41869a5b9fb2b25656c2c4a96e85c244f6062b5192673d7788cc0e0e42ca733cb795cec4d58a10399cf42b667355bc4e1e8b))))
(br 116
(k 9 15 0x9f3b078c75deab8594d3bcab4249593b56c1e668b09fbb4ef85a8c449da2ad3a21684a265108cac506788789b521424a33b1de78aad170f088bb4ad45828c269a112ed425564243990624b4144bb49c88f95919121779073d878b156a2e77031f64f51d4fc475e68599c4ee0e7991924f2578a761e4f422e9dc95e22664288a760621e8e9e4476664761e81c44369194e8f38ea049593f418a6cc41a46da6cee1e4fc98c3de622a7956bc516c510742c85ce52b08ca62ef85c7423295c55097d898ce52b0194a1a7bbccf1d85853e3b0b425e73f4588c84da332779c24485e64849fc4445bc63a45d0956c2d464ac41a56559171913a4c4f345c2c9991d4ca2e768adc7516a987b3c13967a0c5749d67cacad15b4dc45d3f55e568367c742f9214fcde205114851e4761eed859114842b59f1529a20e7a4555b31216538792862a878a114b175172143d9f1d83845e4a9d2b490bb44adda56c443b4ad50962909178c92b928b1495190b5a3c867b3b09f8b9320f73d4456a2b685c3c42e1e4fad44ca764b278191d2b43491243d6a43c9bc5d1367bb612d309ac54998ad3b67f197d91925f1529a9ec860e0f1a68d3769e66f10e8895a1622ca1ddb3f33e164ac53b4c1b69af13ce1e4fc9fa42ed045bc62a90a4acf0cf8ac1c58a4a8c94f4f6421a63cc953f031e2988ed8c8a7d353d3b6430f9d90f2225349bcf64217488962409b64b0327e8c8b192bee4e4649fbcc13267a0c67879a2e7f377886f4850f0992050f3f76c2c8789b90634d0b67a2ca790c1e3a1e681444268cb210cf3c962ad25e52495919238c88106540d250f40da610a5f13243cfd0f85bb612bb)
(br 119
(k 9 15 0x324fb22644cf608954a1c8f1e26b2667b9d88ccec4cd525acc6161e276c4c8ccec8eaac256630b39c3c1bc7d8c96a2d4f2222c54e9511e4448f16287d8ca74e62233d1f63ec644a9333ee324744cc858aa91121f6323c58a9d33c0c799f619279cc46295a1daa1316431d8590b41c7dc4c83a335510b25b1378a2aad1fac9098a331321ccf85c7666495211553cd9e64c6455921466764651156888ab59313226508cfa4888cbcb7a6713929214458a4ccc98c94148467c467b1d818819e73d27a24258ade333b090cf62a28325789474d5414ee3313216798612264b0ca44b25e248dfa10f0b88cc61e8b11d40d0ba688e91979bf48ca4a46517032324c5e65693122478c64ad8ec2d9ea30ed8c84eccf412a3250f655b14359564da849da8292a6719818a11da51a262ca24999db19858a0c5511222143138a92d4ed1d78c2c369134ecce495113cc0d5a4944cc2c43c44162fb8cbf5920f13b6767b23a92c4c3d8ed495565547ecf5199dc0c4667610f3309544c96630b8793129298c74459f7191313294208943cc4a19f88722428df6819694f0ca5094f8cc4d171579b1c3249b52c52e5a325e22b52f33e2b1311622b134dc760e3c422d8a9293d76c8497c549292593c440cf56d053589890d35259dc647888b25e9e99e79569214458a31c53d0720f2530a1c4290745b3d424f6331d8189e93d64c5c9ec3c0dab164c649189e9633b87cc44be324654227652531445172f62c75fad3)
(br 125
(k 9 15 0x10b051847ced63396384acb5771915219f138c82b626c7628518f285851aee4f251463cccf89c6418f3b438c73ce26c54087319e8b0c92b4f39d88b89b1d422172509b3ed244588b6788b23d8f1919e3ccad63c4c286924ec1f692f38cc9d6222c23e76679e6c70cf458a499c6d2a576324ad1429b2a58e87087638872b47d5d87d2b516b11e62a62e1f69227645ab66a1e69da6c8ca7c8c8ad859be7ea398c543248aa3ec79e863d058a0a72c59267cfc33d630328c2c4be4ab1e32292950f24aa82c50f363a844bc3cd8e5dac4be3ccbb4ac664e1462565604acfe4f0b79b1c4bd1222cfa22c8fa172d4aaee62fd0fd4b454a6a8ca173f5d8549fa96a544dc958e4fc9fc644a8bb2684ad2acf96aa44399e9b19e33d76fd45833ccc6495a2b4cf96b1c465254d98b0389c4498a4a2c55a0fa4acc4988f358c9458ab64e2c428cb13ecc4989925da542ac5db3e2210ec733d62ad85849de628c519627d25577317e8a31fb4117689823d5b13518bb4a9842ee5a25ebb7ea04a69fa2ecca2ed2a1b445a54819773556ac63309)
(k 9 16 0xc7232a88a922e630f09e8798ec4e422749503288f8ca2d56116ad3262f1388c0c092c9e0629e1e6d0f27d4b642043aecd38bc2c90c3e3e14b478de8b0de22d1ed315a79b1c5682b51f3b15b1792c0c15d56a2c44a329d92c3e26f120691a2e7984faecf39d923283270bb4f90329de687cee7a254a748c938c79dc5c98917176a740bce5e23c63827667409e34945d76871e27918e4b576184f10c33169a563efd25625eb7568fd42d2b67853cec474df0b12578bce7e52d3b04ca55fa3f5159da272b87892a3a9b3f44aaa44269a22a8ca134722a44e3292cce76b7242277257891788b14459fa44d1925552cf81892bc4fd47443dfa285218e931185212c4892b49584d349ea127e93178a64958c947478c4cdf1709f913a5a227b0d69b6490342e3a872068584b52af195a1e56888a627d2b4a18eb3da603f97a2c76a130f1e685879629372513d22e957e87d224956988b0e69da558aa721688a123ce3a9d91547499c65111e6424fd8193e5e212a4bf47ea5a9fc2c62a325653b78bce3e3cc8cced2140e1e871122264a4252a2128ba55fa424791fa890ce848f2958c88127e874841b461968ce9562a7c1de2e909312b49d96281a43194187ea2434e12ad1212c6124ce7719a48872c52142c7896295a429b242589064d90ed3928f13f433a2e81c6478839a6ca9969fa10f2d3f5a7314ab3d7707)))))
(br 77
(br 132
(br 128
(k 9 16 0x11f0e6918733793e8fd3497a3e4ee4e44e6a47da70d1a648c73638d33a57613747d764ee4f6b116639474709a3e8db2328825646fd18e4bc6f5d828c7ccf1bd467d20669895639b6821c44fa462ee864d21a7ea542769f24a6f5d92748d3b27673679f4f210d519034850a4d25423f21698d34286f0ce0ced390a7d763ed0749c8f11e37cbce67d64a6412a97408bb40c81092cbd02a308544ba44490abf288289ac4d1bc288b7819a640d1623c939f72f12b1f4b93512e4fc8c6f5da243ed371471350c6797e7393874946cf2de4613f91a8c970a24b87aa992a738fa0682214595027d1768990306d81a2d7e89069a6a6a958caf4256322ec8b4c8bb464e22644aa5ca3648c740c91d249191fa293f40e4a9506d4944799f272393e1323ac7c9f33e475d0daa1cd40eb376991d9384c8ea67c8c9f8d38f99f3bae89734c9aa5f032ee870d3cab42552f09591c7d2e2251e48c7309728e4639a0493a068937889a472706f3c9415552574947035b8752ac1d6469740d8e0d231a8cc7123ab9cc23c671bd122f64620489adc6f2ace7272169d88b4092616e895583ee3289051c8cde815ec0d7e9d10769925818908e95ed1c39c2c90a2624abd74dbe4e34c439d290c0c5da9634cbd50e422f4ad74c9d3e1bc41cde2f51daca1c5dc8485a06a328e1b66a37a46e99f91d26aad07d438ea585594cc344790e49cde22532bd07dc34ad1f50e435322257abb9789728c5e8debb0f251a46504ded30d386b263e08726891935324bc9dc0d130d27449c1be6b0344af57eb5)
(br 116
(k 8 13 0x48626ed09749c89a93034eadc918da1e61a48dda44c93a5f0348d3ac7092bed2e9390d51606bd1135198e69b3c2d60619f2369a7c4845564267a74bd91a171d14628c4945f9fa5c44d9e4bc9c8c9194852a2064b035ebcc409322652a4963a2774316250d324acbc3892b07868b12161d45f2a6679c6469913e16c9797a55da24e810514294f12397d94a1dfd025f06540c94205234b853d234ba04be4fa557abb13244c95135899e6221dc25d0e6906f459b448d2e48c6f5d832cbd23819d562ad)
(k 9 15 0x5198e938768fd91a557625440a74bd81c64192f34b8bf2c5211624a8955e8715693f4f8794859ef35d94969921246589234a622ad1412f65fd366e17abf9189f176bf9dc6416ac92b84fcdc2c511569e625d932f4ecd6498652d4c913b33a7e9f2fd772581c1c7e96a2fd135e8b53245e899a4a8cbf1925ec4c51976b13e86d176651f49d10258851bce26bd8c8811b440a627d0e2368fab52743cc43946bb40af4274e227cc92925e829d26babb3eac64a28c409629731c2633f4bbcc9f0bf63b244c525b68730ea674f839ac498a823d96941195fa0e6b1149464be815eaed2a21c639769544c518639764ba1c4967e9aa8c9534883c94f3110bd519254ba0633c1946f5ea6b2525576b1036a1cb1176959f89f8186f27ccf9a9c55afb0bb58992254b1768678deb13260e051a057a2052a1f49558aec58b246997e2d4c9032aed3349518bb0715d92ec94a84caed62ed918bf1931f193571621cd92d3898c71e437902a310263a544594667ac49f22625d6238ab4458b12b4955182fd3251d2b3163b245fad64a66e27e958381957e959188924eb6a644a865439c44a8955ea041f6da1f57a131b69d52517ccab197aedf629664a1d130995d879568872b49964cbc5d83d64a543249d8a39196197aed324744aaed7a8110206f27d92790ea649a4715a82ec9f3264e7d176714c8bb27c40b252b2116e2dd5a4f93f0f29f10750ccabf165254ca3ccbd760e32f26a1d47d949041d4de5f95c3c92f0764ac6070d)))
(br 147
(br 125
(br 128
(k 8 14 0x74a0a64a3c439d2ef2b2828a144e6b1f0869d4b52168e8f88726576bf18e8186f5650d8288f748afaed0e4d48f0deef5190d2f44347c48d32bb5f9543681a6ba9aa1ca325440d0e9a9b55a26b1f0559ec65055e8972ec95037d1ddea30a25a8518e6555085134afcaf85091255146695fc161b512325a82fcf66d6388921a5ea14979b44a90d2f50a434bd4499ca0a6a4365f255d8bd17ae90bd348de40a545663e874b864bf4ad2f4ef04c99cf6bf12a3e886b24bd3a9bd473f0992d68e5d834a54da5248a90592d7464cf4fa2ecc5159929b492a548f977355690b26b1f7e87d22b590bf292c918b599da5e176b59adb45664b05132629a61a790812f8de06f4095492a7a9a93d4d4de695e8a31052f9ec8f638692ac449bc28cde8124d7e9d)
(k 9 15 0x13b471355e9494ec2c17b25a389549576496564ec2057a5f44c95496062744eaf44e95c96931a69b5df1902550250d241bcbf4a8a39fcc6162c4bf4bc5f93f5897c285264bd0219cbf28d934912f408bb58a548f92664bbe32fd0bb4084ac7d252c64953b199587517613b5f4988fa3c66063a4508a0a058b1f13e1b4bd2f897a052b190a3a396b1564ad063f259fc144b8b15d889879956a18fcd4326de23c9f146bfa388116a50cd4f33263f4909aa8f315ebbca48a4a7cbf388c5262e92faeec625656992c70b1416d60f24c57e749c4ce1c45f495e6bb24a2057e1424d494de51ddea39f8ad1326297a8124a24abb74892aed5ab12163a4bf0ea92ac68f3196c542d60a32417e5ebb438bb3c89c879a3d84519f49f10e25546c92ae2fd462472d97aed0206d97aec4bd769728c4b946146754bd595dcb41f576795885f9dea3037b25473f06fa395a4f9e40ea7da385fa8d926750838ab4bb0de859260de47c14b128c2046f39946bfa38a3afcce1cc6724d3e20b6b5ddb44ad424f8715684aa04ab9c57759a884a9629715aa30b5a38264de7551afc2fe8e56b1c398bf12b3f51b2427d2a519252557e97aee630d))
(br 90
(k 8 14 0x4150312544606ef20a415250f2698934ec841e55a4ec460623c5dafe16e90bb85a2611f898bb27eb711698a11932119225ebbb19e450851d6d2588cfc88857e235b3d8909e48764b4e0628c33c4d0322648d033cb2447d3e988791d4ada1d92d377c34978f377a3e47d7647c4caed7e2fc5f9cc4490d474eaa323e5faecaa09a3a8da992844d57a8690b988c98e9c44bd7a4c61a4be3a89089398895d956a20ce64a5c3887123b3b428bf24a6f448873eaec3e8c93aa8e7e0de4790d0eb1d5fa8c4f49a1bcfa73081a1cbe21d7e21d05264f3378a8c8d030fa8ebcd3ebb3c84d433d645fc7512bd4e8871bc1788520a7d5da7cb5aa644e8e2ba3c324ea5e91d4c95621a8eb251143bbc2f51d478899ee6a20a7b0f2ab8891328d920a3b0a4b5305ec96967b37c7da701)
(br 146
(k 8 14 0xa311156a728e93b64b4c90a222c61a4e43e98e1328f69cae27051054844f8e612eb26490d888951327928cdf4b0c9564f21ec674a89951cec5ea6a888799dbbda70113a314e94b939475464749693b390de47cace628c74ac576254a325c4c92a5e9cc5d9b421a9adb47b8f91e28cbb5f9e4414de9d80c2c12a812247d80856c059213acf3bc4a97a5693a3e8bd4cc05461630504c9bc6297a4aa04c99f84fa64ad3cc0576f30e656c8591dada8c4c84fd14e244aecce264b10811bcbf5d9a45fc74da15a6d132408e958aec42d424c95aa32a85f3bd5b10d4452a828995f8997490d58aec5da8e7e3c5010aa266030d1620debb4c9b426b01434aa404d2ad06f5092f569014cc74959e65654180992222bb24e7e7d3c96f0f69dd6c10e58b2676bb698ef0b733afc42d1d3a95b2caaccad1d829014757a474c5799bd3b03)
(br 76
(k 9 14 0x2ee62fd1022f643051e23160b130f340dfaef23a02ecd26da6c860650c2f92b2b0da5ec4e0ae90a35083ece559589239881276b639463382fdac5fa55770b2529c8cf13828ad3246709795d8e4748e99d4723779130f2a885742d927311e25ebb28e7e284a32ecce24258943591427d1df1d3cd76070d1765183694639c2ea21232f951369314f55139b1c2fca89be0abb10e0eaa8942811f4dea32a8868c94a97aa317e544de0fb2143592bb3394327f1d0e74510d8996121a9fd66473d1238e90b48e1b513c92341477c75a620b1f44c28de6919a681c7431c36aeca32a891a071d3c91d23a6d69d0c7791327ae928caa1471da88fd1f4f222b3d12abd20a74c75a673a084f97f03176639b4749cc6797ea318a5f99210d5f9d47d5189daa2851126d0de7d5d99c56469868da2ed5a08aa107ac50bb36ab63a48c64a473b284fa7903a8dacf898b5c4e2a456761b44f8de7d82815a5b3c8299f4da9f20a749ce3a27c358aeef23acf91b4ebb01)
(k 8 15 0x11d3cddefd1e695c1409da388f69cae0b130958c83cdedde524953bd1374c0c5084accebd448674a844ccf47c9a2b9548e91d5095a7510295519510ce895d851a04248ce36a24518da95698a11fa9523a4aab4f22268fa0479a0b5910262d14a5a4679a071d4ec04828828c981cdc7e9035fa56320754e8ce2dd8b0589858919509e6fd0ea5254246677037785ea3ccf0bd5192aef04baf60a4a891af5473f2463781d546bd4089564b4c47882adcde9d09f2489f9d88f945055b9e44b8e651867a3f5f20aa5c76e244c698cf1f20b1d0e64e95eba2747319e7928e92a18090512182a229524604e9d65695829e6254c1a46bf81c641e77d285e2274670674e86769b160b1321619e2669879284957e84b8e67517ea181c340cea3869a634c67898bd11d43a848689d889d60679bbe9e7d)))))
(br 137
(k 9 16 0x12d12d9c8a3ce61a56bbc568ad0eda48a12c44797f3186b262afb4141da9564bc42f6de0d23aaf57e0f299678b53ec8a9e45ea763f0110d42d2f37890c041031576c3478a02bd4781d68e43593153c4459f65a91d4c9155ec057e1bc081284df15a3afc9ca3a2f616b777d5c2861a2fc8780915828c92b5e225501086bbd4315045a054256992f13e91d2b52d1312862a0a39192667326430d3c4968cf051418f855e170d4764225e8b8ac05321333108f33e22ad099808ad1f5422b592264a12b4c945838ab65b157db1c2d5922a454b26422c62a1928b1927d06f98a2264ad67219ee91de67c84379de4743cab59f158388f33d1d4e45884c99f2b40c560a27a37a3e1e46d27a8e9cd9e992be4d63eb509aa776f16b5f2820f33d4c86f1d56b4747851a6437ad63e292a114231e829967c5602192829bc406b6b7a3c2ba9980c7c4f52d64bbde2d30929db1d0f6c913a0fa37a748b2c845a044e874a1ab145adc4ec44ea15f4eadcce25f0d15245c7593832b88b31c6495622a8ea1ac93b6772f3066f13b8e93b64bbcd61db3b2fc1ed1f5f076ca4a09db1d9dbbc1ed119588f19c7b2b49ace4435163cb264a1da19d933b139495a6339ee3b4fad87719c63a5e5f0339d4fa4c88b13a4582865290cecceed5bbbc9d8c52f486ac4fa2028aaf5f6769321a6755aa3c45896274a334c5b942673d9be8e4bc3c93abf0f22d5054ea3c284f24e82d9e532c70c92b49d7d92f0ea42b25da314ef4c99d2703)
(br 142
(br 129
(k 9 15 0x82c946297a2f4fa0bea1a0819d1238a74a192afc205125689f2fd4227b1124288d3c5fbb4e22742fce250d445f8f243c464b0729e5f92f0fb4f908bf50951285110999084f8de5550d244853250bb49a264ed484439da5ac444c96a25f691deba21cbf4bddaa12f8a8a4288d3c4bd0eed388bd1c45ac445f8f251897a1c796985b9e50528cbfa8a864b0d091a770d90810ea176d2450a4288c3494aa288c965e08b25d24a0c6488c349dc957e2232f04c9e6f7232425a93548cb7788ad2d5db3b9e84e551adc8c9fc2c5ba174751bbc0de5b9e48727ea3256284893167ebf4593f4bc2fe569da5e1d4851546d25eaca7a792fca39fdb45197e9d5a83791e16f5f2876f55e7a790c99da1c4fddea31579d845933579186717a5ada51128e7ebfa095f2775713a204bda8cbcaf93bab96d5a67e27c1d53b266aeafade8fa593f1df5710236d465e792964f67e2f65e870ad9de7ea32ae2af2b1023697b2fa88bb28c38ad67e1e4a11c455a24814eafe4b01)
(k 9 14 0x3f4629762658f0517ea5888ad5760f29963c04504b5494ed082d1cde4163f3f4b9253b4325325a9da9f0814f5324056abf33d77071524b8cf518996394948476a42bb8382f57e31ca377c6431d7ec57e863c7c52e82116bfaebf41412aa8ec628cbb3c92f1a517151325ac841e5324545733d163a52e132695d84b976b517afd25e34c55473f80c8c74891c059e3a52e11f33e7f01518e90819f8e990c1c4948b2d66a264b590844902bd2b41bd9e991123889f1bcf2b59fc0576f30a177a02146ef4053292851d46ef21a4eafdda3f4839193157f2d13b50e03215d88690d778cf80c843799ee920277a8eae1e30110e47cde132e94052567886a64b55faec1db4983a1a3b5d292a029721a0da3cad69949602c7a594b3bcbb1dea321a77a0233d760a9454deef4054699069514de41d0d04e9dce23ccbee91522b4792862a232bf3a5e2efa78bf4343c4bee90ca518a15f9d2ef06d78c06ba8b04557e8b28dde25c3797ebb28e02b59fc2c0a637a82928b551c045050286a03058f8cf14262bf44ec75264cf3c88abbc264b58ac7ccf5193f455d290c064611f2119e992d41c501494de67cac4b90e203212044c96a92b249296b114792f3a4979ac828f31f37825d65111bd2567d2c484de25dde2032167c8e0ed3))
(br 105
(k 6 9 0x13eef1df0d07e92192a54379234ca8e3f011764799e33c6f51c8aa1ac910f11a58b1192992428a8d68f99e6f958ef15a809bc1dd3237b3e4707)
(k 9 16 0x1df0b3ec7d907404fd91858a3cef85a2c7e8ef23f2b838ef859472b5f72d05522e02445150c9406931f7d8ad3247893301202551fa8a90178a2c2b5f6265df2d85880c8c48e1a3262afbaba8c3f646264b5859e67d8f322afbab90b5148390785c843f4fb9789712332b3cbf83d2c48e0e3ee2a0a22fcbc132c5979626f12f7d8b191b3c9589991afdfb5745874bb50d41c5a88b1a464a146d4cc043a54b85a0ef11122556247c91c3532fda89011011330d7ec8c80bcc9585fc8dfa1da588ed5fcae2a3cc33d172390c1c2fe56116b1256461632b1944492abd8f95f2c49aafc16a71214899ac7c22d63378abeec623efd14f4cc3486878c7d0db7c2c95a460959ea64b54f832a2d9e1da9506945ac4b50e28586d91a657f0705fa2d6224c8fa1d5217e91c35322c487292bf388e92fd194489f33c9195795afc91c7d2afb96aec132bf7e8998084ac642a65a6492b7ec34254fa458fd19e77c853301918ef0f148602404c977a648a8999c99280c942657e03299d4739325deed858872849910e56932648bf508a11da64a65171512b3d91143915435113a4ea3b5152565dc3532435234455b2d7db1c2d48b808449bcb522c498869f59288aee0e282958bb28e3f01192929165dc1de622a86aec3cddea3126648e94050d5d8869fa8a9bcc951a64202bf3a576273154450151ad4434de454bd434fda78e93bc888debf5a8fd2570d4442fe0e2b5d277c56ba8b858256170d27719176679de1947b85c444459e6388fa02bd2c52e1bd46fd222858a114301222ad3258e564c933d16107388d3595d8b52b5d22843785e9c4ea8b132bb5f838a326d176970fa3aa32324d28b588bd15a549631117ec91398fa166f51c55f73f))))))
(br 132
(br 67
(br 105
(k 7 11 0x81176b1324ad8c9a1c3c978bba18bb27c5892ac9a58951625a977438784ab2626ed05dcbd2e0c9a7ced434dd3e0d6c913ba7a5ebb4ac0c2edda09576c3c4be1a43c4acbddabb5890d12187bb56ae90818593745d3e226b52659e2666f2049db244492b3587c044a9335ad164044c92ac9a5886a4a951d28692a8112ac94450f33d7707)
(br 133
(k 7 11 0x47481ab44aaec4fccf7988cac4992f44667e19519a797e955d8934d41be7e33cbf9a9c411cde06daaa334f9aac44b9771156bec2063a05aafc9b995324aaedda21e815e8bb2aa8cac43cc455ae912a448795ac3f51daaa04934c828c978ca057a0f28956847ccf1269a93d125fc7440af449ab21c4799aab56b01)
(k 9 15 0x9731ca695a4be1a3b4c9308ee3a62303262568ad8091d3b5d24a4a7ced2f86aec224ad18e5dba5e615b0f898bb3a440ad44bd76bd2545d8bb5ea245192e4dd2f5dab5f61124bd5a74bcc4a8cf5a8cf5694f1773f23ccf1925d95b2f868b574c0c3250f588a75a8c92fd2a22d5b1325a40cc7324bb86849a5f0325c99a5ebb56bece33504f993212045699250c7b4bd767186881d6c31ca340cec4bc56956062c4b52551d162ad79aedd226b0352c56a8256e6a2fc9aab5927b15a304bd2b6b22d4bd408bf146ad64cec56aac5e95a8684f855b5a5e892fc5a8f2ad8eaee022f47d17e4fba464c349ac044ee1a9aab45da54568ad436032f146264c92b58e8f102798bd1d2a4a1a995d886a6ab521a9aaf6021314cc35924353526ab121a9ac055a55192524bf3e8bb96863b241965ebb868499b50327697c344bcd55a717dc9c28dda4d50f5e8a356833d5aa312a56b1de6202bd2b456ac4459bc8685fc75824057a8111d6088b56a4c435621c55a277274ab26064749a89f2aaf4ad0ca3e95a4bd691852aed0a093e519f56226b0d4a86f2057a1269a88eb126a7156c0c4aa3a204b1324fa24d3556bcd7612e51a7c63bcc86aec2ed62113358093b4bc4492b3525e4aaed02bd28222c97499010e23cac66aad12f868819774d25f0d4a881a2d5ac97dc648388ca545ea260217697a6a64c5c2ee8727798bb24d0125297c344fc7d8c929464649767186ac44344bd03195d8a0c9d1980af44592e2031f6393717f272231f20f2f5da55f6fd)))
(br 57
(br 128
(k 8 15 0x21a38c9c3cc2cd33ea6413225ce32734e1ab50793261647da634e1a7ea5434e82bd13e2057a12eab28669a4e9f146815a834af43cadc4bd7a814e90b12f7da16810d33f682a1a5f2310b3eb2532770e993a264c451cd44cc9e162167dba493a629ac4ede17a92a1ae90f29526b1387885a8cbd14689a659e1a65b8ab86c4c4096ea32563e2048e82ed3255ad61b270cf5a9562acfb2ed7b350a23cbf49d89d55ade5e8912f42853c4c4bd0a3ea8d7a49d0f47ca326a87c4c899357dcbd3a10b47a1e8f8fb97d34fd14748d2fa692f9aaf52b190d35a83a4da52cbb3eb4c97bf53212f819039dadd3a46421ec9a6b4cfd4ac1c27d0a24e9f5a82ca04895e88cd350d232bd1f691bf52a52c5b86f204b751897aaf357dccc4ed338c9335bc0c26abd7d847a7c3193e812de76112b755c9d3abf)
(k 9 14 0xb70ed4ab242069f1f56227d7a1473349c096714f85baae3b034e864ccd27193031da91aed2b1916e7e89d34e4a0fa40e761f576b109f2fe7667a1e0b19db3e069d8c85360652577193f4a39925db4d2b070a385a6a7e97a16251c2cfd3e85e9473b899329472ed130b05253538afd3e2657664c9e4a324bb18c3257e9885fa7cbba4c9c2ee3e5269f0b26a25a8149e92fd4a840d2ac108f8992abd0816090311ec75888f28c47c0d7a0b181a759e83081afd054e840afcb1162bd3e92728f034aa7c5892d3f52a29ea312b2f5eaec1f56227693a5f4d4ab2632fb082408a7448890bb44c9c176a329d12810892054e4fb4c5592e20f214f9c56a40cbb0ca448c938838b24bb7dc9c48d3b4c54697bf5320614f88ca061ebd12f7daec4c4821769db4d0245d2f48d1340c5dbec69c1ce2c94a89d916c913218d2abb09727ca73895517ebb4abf44d61f1312e2147d4f8aa97664d3c2ee864ee3f1941d2ad32322dc839c425677194f89522c2553f3b64c0c53ccf419274f89529d9249c4acbd76fb58c345d8cf2ee4e8585dc1c50d2383c744f9b42430fa1a26ed6992d43434d9e5fa0c7da0669a7c2565a31dda52d3b86c3c2153e4353220e9f4aaed621330f14e4caec53cbf41ce29f5a881c652711d99a1e85a4ecf107a489f81add3a1f72709f81847c0c9f25e9aaedf719098963474799e87c2c44add7ae9))
(br 137
(k 8 13 0x10331c648bd3251e3257e2f42fccfa4c554687856c558e193451934151c23ccfa39933b81c640de3aa4a5551863a4c0993ac04de67a8cd64342b51e67c0c6797ea33d897a4c8095a8f0633cd1ec710d524de1d4c6a37dc9c2b57e0815ea3ccf292aeaaa56afd4624eae99e44bccc9404bf22aad63c2c0f69d8198e13a5ec04ad3241e55a8f296aec3c56afd1620c5ec0546b70bd4590f324ad86867d053b29ca3123678f2991325696b451464aa2e9dc3602d3)
(br 125
(k 8 12 0x274bebf103052463792f2073b40a8c28d4e9289f2ee92b12469d93f18f3b5893b5f8b18289729abb979c448d3b5191f4cd3f4bd766312a5d8a7a552e13b8aa8c99a969712a2f93312a51cc69ebba48b1254bf17e5892a5f1933b6383cd264aaec5897e4aa2c94a0a4aa5c46502888753788fa32819da8e7f0b0952c458b267e17f3f5192e1931f1192fd2a4bc8d8e4dc8fd2497c3576fd0bf4e92e518bf4a8534e225f4d4ac644a97e97cc451a5f012768289797c967e29aacc94464ad2fe4a7181895132a318e5d946b1262bf1922549725293265772f8689f06f8093b5052f5650218c4e8aa6f60a8c8ca5411ea3798a35d93eb10815184a98c518ce995dafe9327)
(k 9 14 0x4ec9da8c4fd0a8aa2c455da9f91522b3f5198f0b0fda195a5193e3b4fd4aaec5886b2ed3e2ed0b3791d2ec5da7d0242cbb33d2627c956489dc2d6f032064b89727d7625c79a2c4e92a23cbf33d162fccf9dc0c5f93e13eb12569e27c76a5676bb8c822c92d2c962c677035b84aa92bb7e84c9e521132b106f25a55a7070952c57628c9511651976b18c9311463251613d76b17e898ac44a923297171473b58bb5a627694a4e9519256cbc2dd4634d2a8105d96a7193a325b85da55a721276a189f324bb9384f9473b5b89da7da6b181c348c9378ba468f92321725ac891bf43b91f0b34e964644ab4c8fc2e422dc991fa06f91c1da625e91d3632950a5c7da67993150467b4cb714d8fc6646a3b1850cb7569ac69a168c81e67f0b3bc847e92385933699234bc618ca54be25d0313ebb103519024842f53e67a8e464849564c64ac89527ea391992fd2422f68e2d5022d456a3d930b0993c91f23c9f17a4fc652a246cf09612eb219c97918b540c7d46d309d90885cfd2f22a2f50a4bc7d46b79d89310d4ca5c79a7c69a3c9d97616eada5cad9dcd72f10d4c89d216993ba33210c934e1a8ca541ec4b2063e2051e1326717a2d5028f678bb0f3610633cab5194f886af4990ad16e96859d4aca664cc94de2769d232bd5ba8e4f01)))))
(br 137
(br 62
(br 105
(k 9 14 0x265112568ca4a9e93a5391142d1ef11278c89d9c8992728aa4e81a0895275e288c148aa0a24295035a1c7ba7a769793b1ed9ea181c3421c3db3d421ed3211e4ad9e9d8892b4550f8293d4942f55a64a3de307097c541ed431d19e50c943264a891214a915475333d03dbc63a4be2a0f6cf88ab4a0a8e9dc66063c45153378a2a50a145393343a2c2b62a2b6234b83864d244543dd6d43390338a31eceaa19c8a164a245192b3d1395191652d1ead86bbc4aca59115064e2749095ab5a3a667b282a3a662dc3aa0a5e95ed626290d1d333da2c40caf85f219e9498c8c922e562f45d266c9116b756cec4856a4c483c8527ae95f99c2d1e27491a648922e8683da169da3c91a66baad8f89915995a730520618c992f44c92b0595d044e90e2bb2b4644ca673d2ba86ab51e23cb753cee1e2d4a713b9e9195e95aa32541750e434a320e853d88ca8d02a11274ac5ece4de4092b49d1591a659f01)
(br 69
(k 9 14 0x14256c545265e304c908525af51e52521454bd3c57f3311e4cc935fc0ca399276c3c18f339783c96228d02bd4782054ebd3261e1f628449ac60b3319249c0d7e550abaf480992255833316240b1d1e3b4f11058a95d78b1c2f84e9d4c92785d2047521c1c9eccf335fc2c829e28198e40e5e40478a2240c14c715b0347825a9cc9204871053cd4e43a4e1e11199c14418ce6495a63bc441c5f49c0d7ec5101998938188287980ccc8095b034784569290ccc58c140c2889824f49c0d7e20a930bd808bd2c60aa724280a761eb71e6466162c5293ce2a224bf3ccada582c55a23a56a1cf350c54f163894ce4589d51d13d8394242d62ad1495557e569498c8bf2b442a4a94b25f622aad83bb456a3a46672126ad83bc66616ead3242756f3b0ad5b8f649ca42329d2c56e2b458c651e7507b4bd9287818a114192a62891e2285db071e276a1aad29ea3a771916e3d95b0f74b9490d41cf19d9074394b79cf61eef)
(k 9 14 0x1621bd330f2d45894249d32731264c825a3cb7958a123df6c71054064e404f614148e2aef22a828ad11e379d61b277da8c0f6c581a1e21eef19327202c54c8fb4ac405055bc3c33dde5bc0d4224ea15a82058a950fb7786f196169916e10da79acfb77a16a163886bec7d97e67c6478878afd325ac2c5a92140d153c5321ecfb5090d44515b1bbc23e7b4ed0b50add46671321ac8c98a5bcac23d265b8783ed0e5ba849518a99099314b7959f61c4ef314b6938185bc0443bc493079bec99c2d0e3cd2640d014156ea103c58a9ebcd269512721aef314b64050d7d9274848ebc61699638f313267c045ec644861a3ce4a404bda28992f6eb0b10e46437c35422b4f392bbc2f63a80add467905b97f2b82857e56b7808fb33c7d99f271da7899f0b22278bbc80add4602673d959ce02b70b740433926f195b14ef8783db3c82a2216d264459f272221473b409264ac279ec5567c649d9267d9290677d893a73193dc459eef08893d262227b20a934789920a93105a79de7b37b1423c50a4c671ce561114049e51944485dea13dade063151943c8cc0c8ca8295c9c85893146818c96e62ce49192f43d0225647c3d265bc058e9d03a96e8f8091526652519297318a8a7a33159cbbcf322a939178c823cea9c9e71577bec8f91e8592f8c96f01518264ca50bbc3bd19408814c942fb16e8fa5f016384c942ef3b49ec061e0c94393a5191e49c644f60293a327105fa8c8f25293258f6b70839e92951ca12662a21e64c953d76bbc3d92a4a5264cb1606c1)))
(br 105
(k 7 14 0x769ec2590376cec76c2c829059e97a0eab114e812a4548755aa242244177a861b3917a1c56a434414f1a78ef8ca0ee920a83b15521bc74bb53240cef2070750c744d68629e76838e91160963da856b0d81881053a061b59828a0a7a33e770376c3c24aed818ef1327b8384bdda45a84358f628516ef86b2416a4cc2c5aaad1e2b7410a7a188999cd49aa324cc47aaea79ecee1e13d41d42b52659f01)
(k 9 14 0x2844ccb482b04435422849960c047db243b4f69d956264951daa92ae5a2acf2314a91415a8ed3dbbc314c94c860bbca95a8ef76cecab33c3c558434ed509c42aaa7c7542ef1421daa13d8ad7d87b0ef56bed92a93388099256a325516a879925687b2ae3a710a18e99256bbcf24741012d66b3d509548096a5e85fa863a769c42aa92a85daef60c0c16a895490350854c0d5a2a59210d404aacf0a946464c9caa77beec61f6ad24f0d15abd10193a324045aab616cf10b8e8fb56bbcf24349d9f6e916a2d55264a24799e23bcf1858b17dab65a2f44494285bbd82a325e8f8318f2a15f86b2ac50c750d10d2ad8c858a131556791019e8c58eb04c22663c8a92544cde2ad96c2cde4351d23a2265af34043cab5324153d24f0d1114067a2a55a4649999ea93be06192a91929928253d92ad21a2a48fa9f3556a862a67192568713be064150d939e45892a3cc9ca2a814c9110d298ce4f354851ac4434df3111e3c94654c455b2d7db1c3cc86aa48e95a6497b1942c3c5e641e66c523a5683395a79c64c5639192a6065fa786495b031156386497a569551d99c6499a06a911123b0541c56c0666c5978339924551156c0c99c0423a7695aa19988ea84952b52719111475014e4ce63c2c4c95a25464a64809e2ad99b157e1190f697994ad64c0c9ea3a12f7dbb5921c492a328ea2aa12728aac44f60ef156ccc28479a56321d51132888bc4508e31556b1dde4043b6769a8bd238ab191e64ee323b60e568650f164a54ad9ebbc4c8bd2563229c93838f156b143cd071e2ad62aa61e8b)))
(br 133
(k 9 18 0xb522442912a3074a967980ab43c5d2a924234dd2a1089608a35a8f11e2791c55a3a48b1deb554925107428ca8b20e80a1a699827d27e69a062fe024fddeb550d6428d825a877a5ca3568ef0a24bc5c8b2d5520e916a4f9fa3e7789986781a2d7e51508c12d40f2b580ab474aa4297013a4a2a19a862a02c12d438a0278ab45aaa45f8ef5a9161d280ccc5697e83a2c80ad67e4050769899c0582a1ac9742d4a30e2ad18a74aa499a7e60a86e20e280ab48698aa9348c12d4a3146ad121868839df21628d31e33f74aa45f88b20286b1e7e41d82a10305173f34e0e779211b4d380899a2cd329e44cfdd240e1a99b58b528c0f2e980ab474aa490901a597e608a317e8b74a866a20283b04b528c38a0278ab43ea923bce92669f8d347c04da41d019092740e1a9915a4c58a40e1a4cca7bc5d2a92028684ccaaad1d34f0cebf41e7e60a86b26f07d49c809857a1df0d4056a40545464c162869c3469b14e954890b1481c34938ef011166988b9fba441cef6289fc0e1a2ec8b34e0222cd31e33f74d653222c1760277b1cd3508bd34d0317ae913f5ea330117aef51a0406f2fd173f8392727e0a1279dc9f98687038685a8a945d64617793322cbb16a4cdde264b59f93e020ef99a2dd29304951301608639b41c4de3e99c818de3e9e4a58f28b5688681744da7cfd33748ef6295a8b5489f8e30d10d2aaad9fbbc9fa661124f81c056b11050afc1c47da4a5c5faee0e50d3f17e2fe86444a12fe7f0386850a2c5495ac77784fd32bb34dd2ed)
(k 9 14 0x4f4a898289053c5d031982b142b4a978ba42f6322d57e2d4bd0aac14495a224bf112c126aad2e98a264b54645a8675e8ba2d4aa155828916a4c8891e546ad0995f95ac58fc04829d28686f29626aab2ee869f808e91030d87893a1e7b10da78b52a67aab11980ccc2d4a1939fa09993cf6024f61f3b778bb04ca2e7129d8a86a4a50850b3c5393250cfe034b83b4c4157622cbb4163214231c8b62bf5de0bb9fc9c6287798a4654f54d6d8e102c5276ef458ad0819fb14adaa5770f748970b59a8fd60a8c2b47ea262ec708926ab59784556b6315b3f8faec5091252cab4b867ced462d4ad15a205325a905772780897049cfd8a8b2325742667e81628812d552bb83bcc5e88b5687319c33aae8b5088b9da5acf45da76832961fb2f15b4b458f35d833d52ed9dd2525838a1242a894f495425511216d67bb542a9105546765ac7b9f8b7a7eb54946789e4fd76eda1876d0d4b19e19eeda8cee0e445215469e71038a7d6a2d49ebb5525bc6b0f75b26a50d2f4eddacf50b4e1a4fc79266c122c4ec4495abba187bad8bd06f51916ad27645a86325513356c27d0d1259e324cc22d435b5f93b83bf40db33495125e864a5c8b5689724ac10999757e67a2d4224ea1aed3212f5b2b72717a33cbb27d0d6a710ee1ee4e9d8a1264b59e8994642057a33d424c93f5acf6862973f83b4e022842850a2f52f5127ad30d393a7e31e661db510a151cfcd3ad9ec12c615095234d6a2f4b50ce6b408a107934e7ab59a84be662192ca89ad922b49907b2267aa908633cce1eda6a176cec21825afd3d4993924c43ad8a12b4c997901051c053d5adae6620535152568bf41d42ed0c2c99da2c459da5aaaddf03)))))))))
(br 98
(br 142
(br 134
(br 136
(k 8 12 0x48d0b24a689f34b14591cbc808bb918af85afc6492327f0b5ac8461a421729b30ca789bafc84344b2ad3254d98669cbcd65a4b51de5a65e11769a7aac35986991264c96e264b547d7e262644caa4b50b592a144ca2c55a74648ea45932911564cb0d7f0316a26cad9282d48b43b24a590ec3116ad93647c26ca28f0c63dafe96991454e69e4e6b62de9629c4dad51e29ea5b0d7eab898264a72e49b9fd6c5fc4c1ac8b1ec9b4c8b955d3c4bcbf558538bf3f4bcbf4cb0e063242449d28c949293a2fc8726ca79cc7a329929913e23c9f4397257ad616f7)
(br 131
(k 7 11 0xd31519e9695765f2327ea28d14c492d44989e69616a515867117138a9e7a13261a444ccc4d11a2a8a8b255f92511953a4a911c60aeb17a4ca8e1d411e9153a66a230ca73bcb99e89134429cb55c93f618792e5373197879126d127f311223ac9b3cd4445bbd7f03077a2e163bca710b8296a71579366184c926d130c689864ccdc5e90243d32a7759050933aad57321)
(k 9 17 0xa19a29590b5fc0442d5ea89a70514b82c3c5591f49c57d2d0e8997e404812460aeb1512249b89849d457e136ab2f4f224e13653a1d460b0313185a560f25a944405725d5584aca69120695c057a25c45c145e9e4a8ad502f71d6117012a2eb15180847d3695c0447ea2d1758770ee68bac47a6e0679a5868c0e2640442d2780bac809a21e4c948c0d7e0ee4d97eeb112244ee5f9370340454606d182875a563ae6217eeb4ae025d09b2fdd6958bf40c4dcae02817b891c9c7cc3c488a74069b0324248e02778c326e073f1314053630c9b81bde5e990af689237785590f4b2fc11f559e697434be021a32f1a31315b2ae26ef8787116a3cb44296796896a27e5788f91eab3cd2cbf92c05d6131404d1929e480cbc37a9e928b51e5a31308fa5849a3e262f4995fbac3457a25e7925f2324d32918187594b89c5c99324406072f0874b92210e4daac216872ea64f21a426c87288d2ab2656b257bab44152e20a99638c325f0109d6189d85c164e52d2f1a2265871309189bbc048d6e7256e875189c161e44d2f2fc404f2990f325097a26ad3cb442754eb9132344a7a693f9289b978d122e2629d251599f847d0ea2d1828859268b216991191e536d15fa442460a5f81dd23052fe7e414c9244648ca9945852c6f38c153ac38188124432921404ada460a4844fe0650e4f0544c1233f859374064ebfb5a644e8a6a730548a9c9097e296990e28929a9ca460ac317e21f5144c488992ad0b40e02bf3c88127f012460b257583c902970bd3c8eb4ae0a910d24092b7590b44c82c95228b21681a268091326280cad0b4890b44c92cac92c9dd699206899d6a704097cbf818a5ab73989b0deeb7)))
(br 92
(br 116
(k 8 14 0x2270525693c041ccc195a430b296579a7071de2149d79849d2e0f0f0b721e855e8811ee85a569aa3d5617a9710a3aa4c3be1e5b84acd3015ea7419c8f6993aa537ccc282812f5ee7e89b15e479414fcae024444ec3d053f44d93349e5701378f74fc88cf49aa7e3dece9b0bb2be1e829fa1030b7bd3ca0a222bc4f9dc7ba3e032b29c941521034142aac33a949f7b92b638612a440a449d5787e9ef2b0de5e8a7a0e7b94c42a5683b05030b4b82fa044ea95a71724644e0a2ede61215ec4cf37b8919e645e96f70c187c167a34c80c8cf33b94b2ec2d95e5dcee0ea710541c41d025ecb483cfd2e2969726deec3)
(k 9 14 0x27e57890cfe9e2bd3f43d6b0b28a44d4527d6a1f4b53a82ea328530c23da660ad5570317613aef818a5c3d0e89bcc25c854095214e5a952ab8f89f91e4f957198188f90bdc4652b93879819030ab4087d14d7b2b7b94b24695a072f13623d33958558ea8f81c4c81bde224bc43c442d50b2124a2f50a2968f214ba11f253cc0e0e0af95d2c92cbc4789d19c929e65f031562ae3223c854d84f893a051f2511e4f9742a2a5a3d025ea1656f77984bccc24aab3cc0c9992f81c4ca6c845592340c3ab0d3621447e662754f4d13e204bd47c9656f75b82bd2620e934285bc4cf74e9a4242af4993e7560c043dd0217a40a665764f2b8082bcd347d05011c50f27234c95cbcba38c860e19c9ca44710baa5a1e93a734112ba595d93c05e61394950297125409255ea441760290a756e0814b9594f8670ce3c97527170814f92e6f07915d2ea5c2e9cd02a712e41d3e29649e56af25d0349ad4378892e8b51bd265ba75830522e4d885a669731c33982bb8f8671a67b2adde27f0b8389f88f969831f27e609a707095d2502545315e8814c60e22ec723e1345d47a060279a5813d5239888aa4439f4ce4e869cc463c04f2a51564d81950733c5d7611969984559cc5299cd630c30cce650e624cce23f2b4bc64ba187074948fd24b2aba4ac57bccd3a48730ba97a8c643989b4ad2e6395f013ca044b95e3392229eef0379866740c66a225cd32be6225caf80af65e22e44aac2dd869b296215564fcc34dc045584bd2740d24215571779861a6e471916e11f01528b8aa31929649479ade8a45ca7a8c05032b7b8932dc53e9234d3f2064ad039fa9c95c5c4fcbe5bcce324ae0e811022ea4a8cb060afd))
(br 99
(br 82
(k 8 14 0xd14048bbdc48c143de0225701067878739395181b460a131899a2f92264ad1368c1489a064165649da30197a6408b89aadf21ee3cd34ab12d90a267b92b26cf29980889a029912b4ce0248899245a34d22739081a75024888b245a32582adc81879345f223c9911e459849125e2649b24e87a19e602ad27248882c4d19a88992b5033dc89c56624b4939ee774ac1e55a3de331712b7b882cae4f2580852e5a93c0443d27238994969e5448b2ec15a2f30f39b9333cc4ec0e4a27f0b48d1f09991a0699cbe0248cf317692c0d0b77852e670113299be41ae9ef3156275330389847a4b450514abb5c4e72406968b20211655d3d1f89a65ef112a2888328a2308993cd754f9887ba0440d24a0a2f378c8a0984414f78ca064a0c245c8c4469f2f77840c8c8b88ba4695c7cf34b2565464a4ae2f2f14b2a64652ca995bde02fd)
(k 9 16 0xf321e5f8f947b0442d822026f23268c2d528709d92813b2581a3ce968a6c7c8ef4ad0b7e9410ba74a0489b0445c45e648501222690fa813453a175113f4e934552af20277888c4c899a305082cacd1578755fc05820c189a0292abca7bbde624a45c3c8b9170122e6893b0574a44202850ea2ea22ad4b8f314c79b042e8cea91168549901222891848113a7495ad14daac40497568c12053a47c56c4d010e944d013aa2c1e4ea40cf74150140c941d4819e55ad14d875206809e7131e6e9102404eaf72baa484dc95023a4496064064e7568c1522b70a5d0d2522af32d83cc04406668fc44223133286f195e62226556a2c445f28282234f87bcdd21bd1148c44646bf80aec40a0a899de6893f1cc4964e3b90524f41b5974494ef2380819d7f014844b602d127eef88c2d0e23ef740c91ab68f8968a23cc8d5a3dc79959a249d2b5fc0468a028f9010e693c96570522a7b8bf1e60222a4d82a2c74a0682897c8c39cac2fafe02bb2027ba26223133dd5a44c5b91379a4b056883464b0512792c0440dde20603115fc2d2210392c143c97e1e5f2247117b88125ed182c7c48d2b7bba412da797c8f7b9391a72f495f28290323e0f51e5fbde231320a4de4648e5e44c1ce5b0b11189a56f74787e9e4102aebf4f32325e9296e91a22f78f90348c1e9022a5033a90b115fc053699))
(br 148
(br 126
(k 8 13 0x4c9e4810e629e92a049392eb7828bb5fa4427e8115ac1ac855a1e8b0a232aede6871164b8e6c312f9d820b4f38cfe161e4c9176bf15d9fc1656186a71861e537252fe0707025a4e9197825a4f035fbbc325221ccbb2923b2667997c3ba9d0216e9125679a4e57c4f9373f81a060a4ac1d523035fc644295e2f4879a699988e260822d178589f2be56931273aadd221169b30c8b9de2be564b2568590b6997642e1e7721661c9d02e9)
(k 9 14 0x27234c5ab44c197c4c81bbc0ab77c3e26f3262aa90f2ecafa78eb688b1cbe6e0bb2bde72f4854e15f0b77891204a79a23508f499925e875a9c174b553d0a60a5d026892e270713f4895e2ec93902af132264c124460a75261a24c8ea915b88522cbb26c32832c54bba4913466ba912bd030f7984dc2c9717a4ad3b4f502af13253aec4db4c9d89b4ee270f83ba44c82ed0e75a64c3388996898244cd1494898b568bcc30e0707113a485fa26b568b050244c45b44899a2ad49489a4230e07070d17593ec1a38af25d1517f033bc81c1c4b91654931484d15a90316a6725c389a28b5687148481b453a2b55e25c56a2c2fc8f8192f4ba1e7d13d47bacaf60c4d260a8c4ce29098285226a89514b861a65164e99460889d3d254d843de69961925759e56ef923e2268f99c8fa45a227425e3e9912244c4bb45332f4e56e43cbb102a492f7587157c4d1915281916d1798d14e42465e909a299085cfd21a790f4fda2718385e9c44fe1e4fc2ee7f5175a06810bb4084990f3ad6f3f4e83d840c3ceb5b96519ae82a93ab781a440974c9235d8784ba64b524606d192845a6c539a2af127aea5a52c734549768a642bd029d1862dc9a49c53dc53a16f1504ba7d0243c7325d275b935a2917483992e4f52557b448987368a6409ae94085516e49d031a62d92e9f4083aadce64d68a4492a3293a56819074951975a758305))
(br 155
(br 123
(k 9 16 0x26cbf2b413e57cae02fd09920442a1cbe5f8854f8bd2948157ba421d52274e25689f2fd3210e5f1369f13e55afd0b110c195845ba4ad156c12c895857a2e16e9156c19a8812ac8592342e7e872fc466169f42895c04439124885e902bf2ad16e90ab3ae3e991528088748ab42053e5589939b0421d1374895a45fa2fc611d67780840a4455b0c465029a91390a1e2285b58fc859564650e405d630c32c4ceb11106543ba67f0b2f913056c9602eb8f848936bd30c44ce961aac4ad0b48986405d64da657e1fa1370192cac889829289974c2d3e67080a2c5e95a4ca6e4615b017589294e2055f0195cbc22d4a6188b538ab1568b4389914eab156445014e89953a94465160ba4fe228b152a555a1c9e294992441dcc14c8eb22d4e23257602854da042f4405d6993ba74be21429d0a5aa1c4885b4650a5aa04b1a4e9d4fbcc1254dc0696205050bd25ea539a4e116bd579254dc06560b59793513255be64b01759054448c8eb52d5a5753626d2795c05e63044d95d56a3252df2f3055a2c99b48c2e9296136ab9084ca2c9b10a5aaadf311898ab26422e23190734c8af26aa545ba6168f)
(br 117
(k 8 12 0x2971706f8997e1333197b445e94a4c88b5bc8414f072de7211e49d6f194889fbcc4893a4e5279fade82155388774ccbe4220f390ef2110227527aec65830508722a798b9390d197c54c18f9313444593ab70792bda2ad08b275a2f3047a4d5a5f9a22ac932767ac189be42fd0a2d45d79830a2c855b8bf4bc5f92f3bad532304990baa925e2f4de2ea142656e494f33797f274e893b0443c9493adc8282ed050ef30b52b4c143c7c454ce27cbcbf55883a5e99093a669d5fadc5389d558d11dd32c13988fa169b22a549f2ad2fc2b2790ce878fa16d11134bd5a3057e20f132fd2f3ce562b460a4abf7cda48590513285afcce3cc5690b4ccb4d33049e7707cd655a799052fc0bad143b4e4a24c6897e9960c9d1f01)
(k 9 16 0x304fd2423f4b75f9d260c050503451f4b80868b060a27c6f344c174c2c4d986182fd9188288396e33ba50552d3c838c22d5198883a62267223073288899d56871fa82a6e1652c88ba460c142ad0e82bf5e63a48f9de11ec111e21d45af9571189be421c398c357608872fe4a1bc8f11e7725a3cab4918e6bf7491f4fc6192b39afe230106f19dd2609193a4c14794f1cd1347d6f050735ba222dcea4990241480ba54a2175719d0efd99a2c3a448b060a12b52ba495a644cb04266224ac4cafdd281808e92fc8b8ef96d0d2f2624ace63a4874099c4c88ca7d02c17e843cfcef13f4850e27e90a6536bf12d306ba908c119d3f40a7e0e3f44167e6090510ee996919232c145cef7ea05e6bb08f10e47a94ef838c11a3254cc2acbe438993053e10b68a1d1f4b1070ea9ac451f1309960c844ad3e41d0ee980819e5e99099a3e2677c442ad0ec109b47c1df242c9b3bc859830723e8388747d2c4793641d0f2f09f40891a648ca050e244a0a054ae97eb4c4f8ca1272f13e49d15024e8adafc42eb3072572f0bd5fa0a9799dfa1a44f88b5493a8106f4eaf47e8d18293b14a40a2e0e5d2561a25f13a4ad274cd03258582053e6115749d4a6f30e766774814a8b8ac1c97a4e88bf434893945f24fa755a455272ec74bf43469705047a587d5dc1c0d14660b0b17685c1d029f6090734c29535458bd24c4f511199868ba59114dc4c4462652d27828e944527809fa296a72c6a5a4e0f2b0d14d64a4ce265fa0a24ed11113297a8b7483a5a260c145aa2e445a301a5c2d1eaf)))
(br 162
(br 128
(br 85
(k 8 13 0x7997ca19434864e0b5a1ab6267ba3c44e863dde63464b1f29213da32f25e3448192afc0f69d0f2ad68856a22755a9033ac47a3ed304fa1502f74ca6c3a445975524e91f2fc8f408d12fc7c98447a3e5fa049597e5d4cb0c126852b4d24bc7bbcce90c2459a22b4d15ac4421679cfd1625eeb5aa4cea2fc4ce23192d43c8711e52e45ab43484596b3f88aa4ba3f4e917468ad502871d6398ce3dc959a32f0e6265ef1f3bd3a44c5d3bca5c7c968f32f242439d2464bb3f25e21e3e47bdd16a5)
(br 71
(k 8 13 0xa525e88c4c2fcd18fb0c4d93244c90cad864449123268a56c399a5c9589b89a1625ef326a90c4c24d7e74caec650489a5715486962231328695c2e66af10e9092b7491189b4c2896a2d642296990ea499329b102288ea52c33a6d32c33c92f41c2e96aad09b97a671189899116338512653ac315b4ae4a88a6d7f030d12b68642d2b44eae4852b8385a9834341c89bcd258f8a4ab427b44b3aaa2b55f1555c496d32b97bac34eb6858d315ac1758fd257253cc689f2429a743060b44e6579a687a5875d0e5e09360d0e4256c4ed5f2b74875d6c74a2e1ccaf3a9332b5fc9c89a06798612649aab4bfa5852c0cf315b134592747d2f7589947d134d85aa6c214c6214ea215e6b73243a8a252e2e79a9496927a0a6656f7)
(k 9 15 0x4badc5f94e339166995e471e67e9d24296ef71faa59255f881c4495bf4494b6f37b8a774a7c42a227e9d2464c92eaa4438f22ddee21cf78884595e7921cf77e8af22cbb74a94134f23384d9bcbf459a64bc7590f1f06722c7975afcba0bf8faec971d2d34f91f25eeb1495763e9b12f8f93f2b09b3ad0abf7ba644289327de615ed18890723ec312f958778392f5fbad32b513e10a40c44c15a843c444385d1d57efd3a5521345f9eeb709f3d93b5b8fa42a04298fa6898625c7ba6d6e754892510f11222484f7a6adc8184595f2f3de56fd0ef459ee4ad5ee952895a0e7ba7c3ad134d8556a3038394b95cbc7b92fa488744da31f4c9cc4f8792fd262dc3ae0e5fb0cba03a5e727578799bdd645a4c3ad4e45adcd20f25fc0c3460631c4430e5e7bbf453916e91d63ad031fa971d25fc9e76b725e899d226d2b7bbcd02444338ba7bbf47ba06b73a424a7b19dee20c8b2ebcd4a34c95bdc1ecbe3796b030be5f8d141cbf37bac25f072fe067c90368c448f95a4bda23ad7f2708f9e6f7528f71ef1f4bcbf759dd329d)))
(k 9 16 0x25e778d31a32f89c0c778a7abe26f31a2909022bceb40d4116f2153840c0cb3a82d117a4cc8626484859e68177c1c48d0b4095b42e6a4d63e4862641d254d4d144c9391f9abdde653c97a7aa70a7408a79875b27ea7a9dee0c34e9235b5fc64464d617dee2457e4fd2f2fda32509d49847a94933a8bf1074797f4b25e2769e528e66f26cd14c92f116619368f116bf55c4e0648d2725e93dac1d4ab819e685d3cb59762bde629ea581cf481c95df110792fd2f4c98216a2d5d71717e08f619369d3cc0e4a12791c45de097a656e3ade7510794cc845b83ccf33d4cb442be562ac8f0fa992767a13ab52bda2132eb5fb041560df033dd336b53c264ab978c9afcce7a26cbf929a311898ef0af2ee4617aaf95a9c264ef23da65555f1317e1863ccf52f53a4a26ca584da65695565e6f09d49afc29c93888b4de6a28f89c0e0ef924a12e1cda67924e20576872fc95bde9213a409ac9347c1f35597a96a703cd057a7c8af21ca89e503258392320711304524ea48d7a9127e2b68147d2779a462045e94a27caf40c94488af40a9e56f78c9071a6545115288b2ed232f122bf77bf44cd3f4595e1772349c4ac88d3d161bc8b57c2de6102959df2312734c8ba48c14ae4b0b7e89734caf09947890a65a64845e926d157c4c2468b90a7ea70bb4ed4e2049093ba0a9516ef8392b042ccd2740a6a90c4427e95a2eb622e925264b0b13a264e614a812451129ea7264525214c9851e222a557c4deee9))
(br 85
(br 190
(k 9 16 0x79224850ad809d47983f4e9a0c2c45bccea22cd2931524d469bbcf9428610799ef35429528b1134066a77ad4d13ac447988b25d5a226c14289744877c442228b74cfcf71d2809ded309fc7cef45bcd525d07cb052e3061e3048f7b844def113f47bba4899d28cb06162a48fa26b529e8f889a02b533bdc27254d3d4b8789ebbe7e8b79913404ef3048590ae93f5a681042bdcd33090206156c047ba26405133ac456a23e80bdd130f988b4c1e603034c88986779c3c82a1e89b4c3597e27f253cc0da29b0a92249d798ea3f4e911e346b2f3044bde6a152f73ce7e2329d81c44ba44c89d0444dee81cc50121e81b4474a0640da22fc8fbdc818bf7bc4df3114c823e6687c4c4948fc466693c04878878fbf4f31e64392e3cd1387842c4d7ef72028c84ec46270340b0c44de645c79a3292a0420632c18283c8e210a8f25e47a4c45adcd24c89ea3cbf0992d6a219da32f40c4c2b496494a8bcd031f7c90b40d270ba5ac7ca1a4e1d499204939763ef30f78f89d5fc94174f2175022642ea5aad27a2b2f80bac1ef010f74c8992ebcc404ce405eefd0ce405ee69ba55240480a645bce43dd32202992ebcc20ad12ac941035d3461e345018aba43e503688c218602ad1de1e602465024049d9a71f30bf51649447e0a990678c9defd1ee87ba43dc4ccbcef011e674b453aa5)
(k 9 14 0x1053f4f7152d30ea92916f3042af49ca5ef9899e634482c4c3464a45c2c45bccbb5911653d137b860bdc8b798999a63cdee750f78c97352d415a976021823dd5b13116f37ccd45a9133bd2e3e50b21ef345a4c0d189c14f96090f34d0111669c2c89bddd27e9351525abdc23335879de8b79a0434cb72d63e74874bcd036883a5e70f1ef0b40e4a0ad23df2b51029910f7ca06d18985a9e4851434bd5a748852747b9e64b3520668932b707b93b0392a06029b25e5f897bcc40b063221c4d5e6a708b1f2ad09ec143cbc4cafc11669176b21e4c1499334bd391165acf50214e4596af99aa3e260851e51e2149d608f31a2ad13ac19a8993cc53b0502f98f88b21cb58f721e4aa19e71f1335b8852764abf1e64cc5066b279285d26ab5a1a3c8a97a2b445a145ba649f2f80bac23c8528879a74855e87bba68e0e26887180bcc44deee99a9013f468a02f31167bba4a5a3e799012067bc4c9fa931fb59034068e992e889a3e47bccfd12e2066722d1e4957f011eee940b0c3a50e3cc7bbf43bba43086734c89a02f74c90168a3d5247c47c94495013be16494ef81adc345f280ab43460a44dee80ba43a5194091347da21ee53cbd3f80bcd1647c80bf487ba4798f33d91f3cd32a711f3bd020ee8b80add3aa5))
(k 9 15 0x9da174922e525417b97f5b22ea4cbcc140ca898281c1cef24a539ee5fc649784d9e461936bf8187bbacb89a260c3e3e7787989b69cbc4867b03838eb30c839e68148443d39ad939978ad81b4423ceb49b0626f91d681848c0dfa14e915b92529de610653a0440bad8224a810e2c30bf92885dc5fa79885d256e9108b5bb063e52cf342c9fa42eb83840ea32520699306270512622d6e1cd02113a4d2c79c9d322270546437d0452517a590f49de6914848790f79b454a24479a169da05213455e44c3cd032534536e924634440da25fc96962bcc35a85fd6e8210261a5c5f9ce5a3dc77cb457892a0536294b775cfc928619d6b75f95b33b48af1d2d322efd484eb22652e3e2f4f3918b730e5ef71a3331073793e1a4a51eebd4793b5fc0c9624763034af49991923a5a167314a1d3235ea6c99831a6499af65e4bee2eb3b881c952f3bc7ec7c41559928f77e89b749333ae5f5b0c32d6a2aaa427491982d0e4f01))))))))
(br 117
(br 134
(k 9 17 0xb53c4809e4f72560f34b87ca41d56a12a3ca4e5621cbf3dc10f59a1a76a5c7e02f91122549d5c8d24d52243d011165a94e81558ad85aa069f0f4041a53a57cad2705147488bfac85f8ea95976879224fd1f2fd0b809e498ad69a4ad3f43cbf1dc2457efb9486717ebb05fda6569cb4449e8e5dcc47b840ad4795fc05f217ebb19c711775148423e564d85a93b275fc04809a45f94f0c70f23cbf409269182a6447a1e8f887a86479e6960f25d7b90111f418ef475f8bf5ac7b8d122e3e4c45a93a699aaac11f1743d0e0cf0f0eaaf23c5791f2589a4df20c248c5c48b442ea640f28715f132fe62348438f31f2fcafac92325131309364896b17e3cd1d3210e910871e63e97122af68d0d7aad28e49832abc8f091439471d4914a97ec3409310f359262bf484488875d8989d443aec915fa43294c84e676949bc4eee294a0453931a581d4df313c52a514b9909250f23289578a2d7f4717e3c52a25c5fa66722bcbf24b1f4883b90f1f2bd764dd2556d657a3c49127287a4c4a90f4e94748848d64879bd860ea48abc2a4b93a9bc246c237925a5c3d267110f2eea243cbb2725dd6642585229982c1c448b93c9020eb292f4f709b5eafc18e1e5f94f1030f4bc15221122f5055ca5c82905879052fe029d378bd1ee690d241492af5121058797f254099c8297b010975e9d47cab42fe522fd7a82a451621e1d52305040d0e1ef712b7c838cac9182a7586214349055c85ea0b2b80a747b892a060a91538bf4c4378775fcac90a524ae0a752267ba0a41642348f72529d9e6630f262ad25a24295d34f22b32782c0494a267b8217033cd357e1cc9290f94a576915b52e1e819dc9da5292a724e69b2782a4532b7)
(br 130
(br 96
(k 7 11 0x2444892b1b50213941d015a9b51e0de7509595a3244d199e975729310f4991e44cb9408368ba4f23d12ab202102910d2399223d96a642e891408de1024197d0f2fd564bcf343c819bc8f49849e03592e44ca456e9d)
(br 91
(k 8 12 0x2b28926480a527d17a0f26f4081e60f0f0e21764240cac584a39be57013eae4226ab0baf1448bd4c9011254e67a81202898811e64af152a2c12792c4c93c6682b09614dcb99093f06f939e31324f197989294e5cc84949724a4a4c95e3138787d18692a823eae41e48192bc44842ec64afcad1e2057e465214ad139793b4bcaecae1e732c24c8f92f4acaba56ec32b92c9e029d1278a89a94c3c64b5b1732b8792b4565e4bc94c541036153c3c3c44f9483d2fcf11724f92cfe0e12540cfa4e9e36912b4cc9c1cd4eb98994d24e4a64aa69b48188193a763291)
(k 9 15 0xb906d52a44448a7408af52836a9523391174bd4a1e293a74af49cac504f1528f149c3c97a6ead92f56ca643d363dd278c97e2942761e9395c0495a724ac529753ea5abb908a09be26257214541be56486c27d0bf0aa4ace66f40af49090f486c25fcb490a76021c45592b4ec849c8830de2fec2679589b4ae1e4bcbf5da043991e1dcbf4e9611f45fa750214a73274815ea441bd024783393b0f0818791e4865f613b84ecbc9c93b0f25e87a3e564bc55c3c3ea3d365fc064a990ac89d5cc84de495392727515f788b990c3c929398789d90c0526454f112339115788819c85495f3980cac87a0227573215285d256566426f13a1e29548481b082548192c3e96254a5a74a9478b9254a92569d37a4c116f14a845bc53a1dc8748af4e22ec94c3ca89c44be723aa1e585768126e3e93a274815e8499f44bc9a810e292af6c2910ee4ac5ec94a697b15a9c04a98972ec5dd64a59681be2a8b25cbb5e854e02a9147b08de972ecfa1cd0f4053b214cc1c4fe4e08fadd852713b478af78cae2a04aa66522745296d49ae45da0461bc64b3f04e9bcaf23e969c8176da93295e22028f14e57a0429d1e57bc62b2b839154b427a4e525e32504595e8124445a94da294fb391e21232729ef1928a5156b5244af9c99c368f9525393e9254e84593aa75586f13a45a9d7a7127a2264a15329274ae93ab92f453aae8215d47cae0249c4793957cac8391295c95e25d08f1bc87a992d2764e9989891116a514a7d2069d102489392068b1232552857ce44595f5d3e849c9d034ea3c2a49d8089d256af4097632f3)))
(br 124
(k 9 15 0x10f21e55889a1f015b868c4de69d0f7274ab808ab14a2d557018f852cbc47a1c24c47a1d6a68bcc1e4c11a56a1e487688b598aae26ad1177d84d9565393a26278d3d2a3454af313979c5e3e29c3eb2425341879932f064a2d7b3909c9f4f1116ab98ab49781f61e9d5b956c10c21f6721f5e24c4814a456a52f1579820a7788f747957314294508f94d2c68c9c5bbc53af389cf4584bb8fa260733c9f4bd80868a3c1a50e5faac15f37688691e4ab80cbd5a0ce7d0c945af4ad10a2fcc94594d2b4f3015b840d0423caf95a52f1116204f21c4815593b44c950bd1747d45cf5e31f16a55897a567d0f2ad47c05e7150a694d504a64d9f452ab51e16a7b8f252ab5561bc814e8bf09d808bdaa9932f81832676798951065d94180a669a5d069a64a9a9a9793695a3e0222caf799f44bcb7398853cd56bd0f21e5a22fc795583e974a578ab62a25f2b2ec4eb0449c93cbd3a4e63e57bcc294f27b8934e9e2ad0ba2b2529765619caf254871e4f749de60ce871e55a64a3e2e324a52dc78bcc50460d4d024bd411e6649835347857a3c992dcc1948a522ec91164f55ef3789f42de5255af44c82ca42a584ca3e4f415a4f19594b49ca5a4ed111e2bc8fa5bc5e69d0b72653a4c4459c4438f2d111e23d26c15581f55e9321c3ca94388f2ab78ab62725)
(br 128
(k 9 14 0x39877a592f939753ad10689755b1508a1cc936887ba5e1ef0f2fea69125e54dee7d1ef4540cb41cd2a3dc5d6888f2ac1e51e7d12b97a76420d1a09743796e2e9ce2a2748fa1e90a5e73272932925f9ee90ade5b4d02bda3415687b921aca7468ab64a4947badc559393dd024e4f71cda29908778956ad96868cbd0f0e67bc7c4c96f2116e3cde247c458f32f558308da872542332f459751f151322332b4793f1564ecbc47bdda22741e516b70af30a3e4325a6a94429e614a8f11ef31e241d2b479769a3cd2f3c55a23c47a9447a5497847d352a1e21e4af34d1f4d909f4ad9288f116f31e62772b47ad447a949096a2432f7b885d7c1f6a70f4bce6990f21e7533696578ab65ac9026ce72f4c87bc7d137988714aab5692121ef72272f11648afd6e17eb728225c4acede30709578956f30959bd323250222d572f8a8bf28222cf72beb243c565932f1162dc8519d22bfa9a042dd2212f2fd6e73214d227e95bdc34afe8225f0747eb29d25e25d5a3dc45afd6eab07ba14af7984293a41d2f2f5bae64abd0579eea53693a6088b1e48f91f61a4a46423d2ac9ae9b408f9ca450234489a727ba3d4b2d16a47dee1754a9d798791222268b52cb43c9132fcf717e40e5e4740a756e1848b0da104ea21cf2b521e1dcf21ee910ea44cf736a2d1ea55688b12f8a82aceef78f84e9bca789bcc29d3a26c6f29d0a3dc92afd2243c87cbc3c522bf45add7b35)
(k 9 13 0x122a529a5ea260f2bd92a642951e4c4d155ab4326425f83caf45ecd45eca626b72c22f68232642504ab4a57e56bec23d924f52f4082066aab8f8a510fa9b245e919b8896a9e29e7a8cd4e828108b5ea6a17499116bda0aac2325a9f52d40ca626f325a3455a4845d974175a290a3e9a34447c8559096a650225e991a2ad9b85d21e48a1d1347d054a0bb3129b2127a81232a091798a4337648a2ab2793242c90fa989dcbcbf9b9538987953d057a15e932dc8c96a7d22f2d06f0dea399c793e94f3465a9912a4885ba469a96b242ecc94c8c92dcbf4883cc94968913cd8502bd94c1c9a94a226a5df44997448cd42766aa6a941f6528ba9ac98791949496a4b1322abd12d89a4ac95685fcd52942c90c3c6497a244bd94c4d6e14b0f0bd1364952ac99e92d85c7c81881cf66a52c6492a5a2767a4f4ba1a32d52845a4aad4f42b62f2d6484c52b45c557b137985d13351d3a5fc9438cb4538715791e29c879c5863cd6f3d1374869a23e912dcacbccaca26ad9688714543a434d92a944a913256420e34d22ead2562a242a52b45f9c48bc4c53cfa8ba565a2947d24414d033ea0452c8423e768b93d94a564ac9172504c321ea711653adc0df4f539c6522dc4e94f4a9c45150ead9682fd37371364b8f3244ad45c4c5b90f42a9c2e8a722ce245c37d3d0a958aaf60ef1)))))
(br 137
(br 134
(br 136
(k 9 17 0x778ef5696e1865cd6d1f2d11734a0a3a92e54a42788568f72d485921d4348a93acb492a2ef10de1d536c9ab878a4c3c6ae8717290a3c4895a2e5213a8871d5927ba5abc1a2b70ad4050e42d2299969172dc45aade2c71a23aa568095a224ad24592d31864153216e21c7324532c725e778991d55a20b4f5b8c342d1e979685ba6cab16b4d91f3d95685a645589b1375b2bf2ba883a9326b186559365c875264d75b42cef96a5cce2dcab2644ad862dd7297132734e89b16a68aada60eab530c4d8751a25a9ad26ad2963264a204753256a52d5b619ed5f27019cf66fa784e9174724c951326b9791e24d7e29cb55c88b14eb73247d8d69948813d229d1928b0b4a3e8e214bb90a994169e6761c0c5f94717f0117e913d8c33455f1d56e1d501136ad16a5c93656a3c7d986bf5589690685ce45150ead0ad4da3ca2a02042df6b2659cc7c215060b5a39d5014dafc85a4a968ad26d1e8f89b1ed7e914c89914b514a2a2e3e870751168756912af11e1179aa3f3926a8fd1444cb69e2647b5fa4592f7)
(k 9 13 0x20b392442acf182c3c78b2430e0a909353dea2415e32b07ca0a759ca564a4bd4161e30d223c5929b0c222caf408f7414f1a392120af19582047581b0d2264afc90a562457e3255124451cc9479473257e3de1f314d8f7272f941482c3da21314d86f809cc15d4dcc4d17c8a4a729b80c3c7c9a248a02c7145649590ce9b68a0215d49cce64a6e6248c0e5e99262689270695ac3c388ea34abc7b8973dc8b9a88b498b51a2794daadf249d0f1f6c73dc1161bcf33181893cc5f29b1f681a45321324bd313ca5c4b89945a6c4bcf247936af097779f64e5ee478acb4445eb33978a457a3dc3dcd69727297a2c878798185a9f72f809e29b1ee45c8b9f72f8091750ca2c95e2af64ab442901568693267248531192f1928819ef3108593c053221495a724161e8911624f0143cf299037a1e2fbe4f2ad688f71f2829924ca2c3c5033dd9282832a2d32971ee264f91a61e416029d6184e92ec32067ba9d7240c92bdc8795d3444acf32581ca422de28183ace4997bb244d9163dc98a72f168af44c927979031370f9294f4bcb488badc3cbf9cc1522b7))
(br 130
(br 94
(k 8 12 0x5f94b5106d2b651a0c3c26e1e938c322eb69126693a063461e26cd12fd2212f012465e991221228f4b89c8f638a455e1730111e91698a0a525d4948090248ce44390237a64274de12d53459c61f071011730f1274ca44e6244204f1404deb94b84b24516b708381916107590f2b94b9330df2720f015792d4a457954538a7be8afa39a4404de1bd5e45a944ac9b37ae61ee90992451e296ab0df533c516122389272731540d4c1be4eb924e95bc55ef3)
(br 78
(k 9 16 0x1272b34c0f69107c9ee56f357d2c0f695907a5a4c0f74b8396f79a955e088a451ea5265a61827494f88cac97c042a2a0a234b2a69ef308b498c12dd024c8b723d4b3963cb45f8813e51737869294b99a8b91f58e1825bafc3a6823a525789822bf3d8899e563c4e93049a8a595c45062bc88c645565e24c7b1bd5f072fe020e94454a4ca3cb716e49afcd322223c7ba5abc499325b92f23cbf9cb1d23330e24ade2488a530c4da9e8b8af959ee223ed252d4a530d2b27292be41f4a547b1de60488ce69c2abc574dea5748ab6095d224bf4ac41a5679cf5322e4f94ac7c8bf959cc257254e4fa4acdec75bc9c2fd6e1d2f130492a671114a4c986444c111e37bc69e978c32dc992057f39338b91113791147a95064bc61893ce5254454a4ca3c4996e31d32bf48c0c478f337956172673043ea564da3c2466a7cbcc95c1d262027d102914c939296489e32527292bcc4594e1be8226d2b92ba44ae4e5067a99529414041f48b6392578a944d916910fa398891f4d6404f137ae56f0f)
(br 150
(k 8 17 0x1a5d3350f394897479e225d726f29622491578a9296af34c446091e7986920268ba4c19a8b91a6639a6223cc9b1e7592e502ab0f12e60e31de62a51e60879a1ea91827521e7990f3391e6093657a046395e3c4c7748f647857a258269016a60abcce819c8af79d6443c79abca7b1cce272af3d8c760a44da15f4b3cc489e25c8f1459ec2c69b2023ad2d5e4953963a3cfa93116618fa5244ba1e93b45373c468b1d22186204fa970fac75cadc6992e3992220249a228763868b1c4bd22811164b98f112684452fa9a5cd325ec73ea643c55e22c458fb4f3458e2e4798af88bc4f615e6391645e0f39139409224ade3251164ad4b5792b6998f1147878a1e8b09b3e91622c9168b1d6e43c88a026889a3eb1d32a5)
(k 9 15 0x61974b718e57bcd39080a3cc73c5260ce57a4d52448af40ba49393949d0ec106722c40abc4ab1de615e63a4dd229c8b30d1e24d82690ca7891e08131d5ee91ecc14990f0bf92c0d37206f1116c7187275ba4443e0e43c5d799272830f26681a4f37256f17490715663b446391669bc64a31caf2de63a0687a2c9b91e63a446390331c8f43d16f19ca944a64e8a881ca43458f2f5b93343c998d187ca60e2530f2925798f1528257c9de624f4125643e0e79bc64a25278ccc69c9c94c0e2212222c9628f2b5cbc44ad0143cba3c64a43caf34c699ee73070479254e5e28b879251753963878c9478ce55ef3202404ba92897338c745adc9c901344f24bda699ae9f416e60c0e5e2225ba2cc15f92f45488a0f3315e6898278c9c2a622788892658215e8111e609a440916a5368b7207113c4fb39338c12ba18278c9e57252071118e31ea214a8f2dd1618e996995e265833941969544f11a21f43d97a6426502389e30712e2e4c7338a51f4f21f516b71261122eaae6a31d5e24c8729d72c1878558b96089a926692946194a5d1f5170f08aa2cc14a9324e5113454ac714b102389827cc9d1524a1a4f99c845a54baf1498c752abde73d))))
(br 150
(br 136
(k 8 15 0x2bf0120e80aa4f108f85c9c192f10b59ac06be52c4cbee9e0812ada3013ee5e10b56a0f4b77a5c7d83d91e7d78887809272a48bbc5e626e3bcf39487b19c8bbcde24520279cd4d23cc8123c809f6b93a8a5bec40c04ad94b53bcd8611eabc2c47c044892752ca947bcc5495af1648fb4048f11ead29645cf656bc47da6a8b8929170ba992b78bcd4aaf2564acd180895a3c52abde214f4b77b4c2b5de4cc3a9568b12b5fa644c94ad1808a799c216ef4cd5df642c488459ad4b4f0a5a7bbc22d26af79b1c2dc993cd8e0ad528f7177895b2ac8bcf49aa6c8bab44d8c98b9174d5e63ccad55d3d1e1174e9ec4d4f6f31e25c51722ef34788f31cf156a943d852cf5192251e56b255e2048bb242b51e5b9d4ab07d2462e90a657ef7)
(k 9 15 0x14aad41c0d163a955a0c748a6582fb0bd50460a828108ca92a7a2d032917a52aae1e29460a0464ca55e1f7350911f6829910298a958ef30f33dc455e64e52f3cdf7294090f24ef34a5321164b95e5cc1c4b95efb081172b7a0a6a91bdd7ae90ab156c756837a574511f2fe4e2fdee3a4ad272d187d4c95953879398f97e97b1d322729d15e3458e7bbcc3788f4dba411ef72bcc7798999848b2ac3cb1d5aa59a87b95ef324e8397e9589b2fea699116b29ee5147d5aab5921025b94aab15e1d2af9da5e2466b37132878917b8e91e6f74583eadce90faad4bd4c5b897275d2b95ec04838c7186af79857891478d333c1c18eab9cadc639ee23ed19cbcc8b8c28387ba2de614b42e2e9da0e79a45a211621da29120e89143639e682ad5281c53d579254acef45da707122b708ba3dee5243ea24a92955ef304591245578af25cfa2bc79a2d4aad649390812949d244d322e727b0913255e459c438848bde72b7038a2cb71168f7b88f11f391167157bcc4b88f7b8809e68157ba44790e5b9a60c29b244488f2a557891091c1cde7d4b8838af799e4910de17179abd4a6145ab57af1))
(br 138
(k 9 14 0x3a4f3244245017490115f1979cd45ba0e21dd215e46516c779a94818672be0e5b98222cc716aae8baaf79879bec79d0532304b70f269982496ba991e2608f14588f16a813c55e2258ef37c9413e480a83072dc8398e698f2990f15782eabc3c53132a2d8ef3529f42328b2bc4598257b1de618ef34c8acadc993ed07262f35281768ef118e3e9413381e5a26797a64505323eadc4c831d062dc5d33a64fac1182102789f51622c1f532c1638c10baf157bcdf22dcfb41c57bcc839e6f164cf4479563058e5781f65279a4cba2d4459a663d047c89731c4b91663a1e825d4c90112e45a1c9490147abc2255e2d48b438872ebc59234c819f226b315048c99301479413443cc055641c83b4ca0c3de28b08b1e661478f90c33b1f2f378abc6988757855be47cce480cbc78a02f345b1d4aad1e623d22398025d1cfa8f2d9570f08f48c0c5b89147a5e5155930c9105d789f60e973c901078ab5f24be027d856bc60f33094ab4f22dd07252ad8c8b7cbd93031f283891232812ade641c6492f4e6328f25eab8092950429cfaf378c3d1623c9495647c942b662689f32f14a4d8f14389b1f52e3c4c947c1da60717891f070ba22c71a98811c5270e22731940d4d1e07d4a92b45975e2f31f62027d47894d3c26cfa48d16f378ab55ebd)
(br 158
(br 124
(k 9 15 0xfb33a64839830f1ee63916f312a54b248890f8398212a45bc5e611ea964abc7b9163dd0f15f3717e57d15022bc4ca2d1e10f83aa5e2c31322dcf39b8888c2af1393cd166515230b251e43cf363a948795622d6e3dde622f071e2f35784797e4455f2b0ca0d3292ade3390d21a60f0f2969389a9a61e0f6af7bbcd8613341484a58cb1108343d3279b454a9d04e879478710d28578c1c4dade1e504b74188f2dc34d3685648f713a78abde6bd13221c989021ed8299329e220707444b715e47a9426d1e5f9274ccde990baf1169978c15f92117af1444c157966563c44b98e7b916b71322eb041ee659c945819e3114181bd363599c989292754790822d7a49a15e30707a6388b0e29d94adc919295b926c1878a0982af13213a994e6530f22252cc798bdc4e8934e516639ee0f69d0893d96b388ba932f55ef17990f1e688bdd3724222caf34c47bde234501eb4c69a160e18c878888b2bde6f1649f44c49922dee3dd039b8c10a23cabc3cc54cbe82609a30f40e521a44cd0f40ca27d10368a22991113eadd3a262689e43452e45a1c3ca955626cab1a23cd2f2dc6f98a22991163ca958e2ac3446f3ca6c1c45e9e51668abc4e92e21cf34583d9145d0baf357971125579175b648975e9f5e2ad)
(k 8 16 0x18e4199232666fb3cc264ab9091f23e2e26a8bd6cfb08522d1e5faad06117a5a94549a29926aab5688f47c8bce445d314788b1ed5f4b79851642a99cc90a2e8f64bdc5f84d87d32a6423cba98aac61cacce1a2274d337a64b91164ea95062748f13ab705f1bd3a9916e559329b11e5598ea556c0c87861c3d6e0b32b1164d8712dd3a2e82c9c4fb0f8390f31c4e88b2eabde62870f0871bca711e9d2bc95a5c9b0a73ea2e1f070f212e579f457b4440c7183a2e52ad1162b55ef35e8214b790c1c2b55ef308f3cc579a7073ec95921e69d10640cce799f41e661abe5606761ca4ab819a422d2a3495a3dcfac915e1f5926187b22d0e09557cade65597622f1))
(br 146
(k 9 14 0xd126e07292b25ca94819323454152a74798f31ef0f4d879506561ee57a063243cf71eef368af4909ee32464ca6061ee157192fe06831214d5ef472072b2964acd14664ef34e818eaf79c9c68a6af71324798e55c0d5b110c1a5a4e41c4595e7bafc478a240a6e8a948f326c4cafd8e2aaa3aa663c84c1ae893b44265a21322654ad11e8c15ace445cab938f749e8a3dc93d0449cceb524279b6cac889a20a288a6cd193bcd3a514478f75593b2708f8397f3112b2fd0628a8f64c8493a72959e6d15e89d14aab222c70d1444c1638c144556f715e608f32dc994e843a5d562bcc163c9c1e4a5558c1948a563c0d5af912211657c1c6395ef3057a4e56296af3dde71110624e56126af79be43cc8f959365f8af28ed383b2457836cacf9444c947887a2c7cabaaf79a94fa2573320e7996f0f1394ee0e5bc0ca38931145c9765649de71107d1a6721a4ab24c5d95847a72f749de6f908fa0a7623c3dd1f2b8b9563e5e6a54e82b6af40d2621d56f90fa26e06093adabc4dc0df2c908b941324fa8b308f95747caba8b44922293410de4cd16f93ca955af1)
(k 8 14 0x918c87ba067dc654ae927249de629646672f35292f4e4c114a40452b45ee404c13464ef37c837c0c8b8811a4a5559039599c5c88f52a0c57c8cc5dee46606910697b85d2d4b7296be2b6c32962e49d1f186348e6bf55c04619a25a86f2d4c35788fce447d2c6196a68c9deef388a743dd035282326145a3c4592222cf2c708b7b87bd14f34bd6ac98085598e87244a513a22ca55598efb14132455ad6020a2a4d6aaf79c9c47a9e488c71568b52c0c478d15b845a3d4a31c8f4388f26c45a9556f7888751ee98a142d4ce7b9a47b92f93a067912779992af2522d51e6385aa5c999e4344b59999cf70f23dd3338a2d56871a2459013ca95f2ad1033dd3329d3a4cd3945845aad5a2bc47bdde60f3031033ca5c406664650181a2c9b91924280a2d1ef70d17ba4280abdd2bd)))))))
(br 97
(br 123
(k 9 14 0x10507792c041328b17e9d808b982adce9272808f92dc9796e8b28a7b1013da5eab8f850502bd12305102c98cbf42bc9d808e921e85264b70bf809ae963a4429a48120264a1c7e9014ea648289d4cadd1640480922399194053b4529e5fbc4f62fc7ea3f3943c9797f0155c44748a2a631f272172915e993197e8a6a2f1912d48ba4928b97e94ba2c7e2209d92a64e913196a9a4eadc274b98bbf603230e98ca1a21a91326223243262274d3cbe0bd90a22e940428e7524501116c94c96f0d97891c0455922649014cc4443532435014dadc8897ae95fc0c0f6af9384293a4597c80abe2e8788b2744d84f559172f13655c3c25f5b3dabe3210a3ba6c20269aca2c22cee111b5a2d0eab8fbcc48490c7c4eafe4a25f0124339828808a919c911cd932f86852903391235ea2e868a582a4449e2e9190d26d1997c045162e8c848cbe1ac97e84d60317123a2c65d226c852fc4d90b2f23e4365f0123e831729b9374be1a9126e215722151747d0647c9a9fa86cbc8bcb5221230d64d3c40e7e4dd175789510a991323da457e1cc971ee3e09d28c0428935434ca910e6c997d1622fb)
(br 87
(k 9 17 0x24e406972b03492652c16570f0f940445a1f0595848c8c86be449657051054ea1b013d90d2742462e97d15f711064bc5013d9052036106f829c48287cd16027b9990d252404a7a6bc4127053c4e24f52d4553f12a8094f632028accec220a789c4df5914a5e94d808f11e36327b337cd165622c43d397c9391be0a789c4516024950525aa2c06668a9e27b9d882a224e475909c5f70722e808814056b83883a2c9294eada0e86a027b918549223c46540887245930d17a4f54a8293d64c649e891254d64049127ac953c1e7614a40d4d294443e5114e94a4acf4869454a440c34df2f0957c97a8883da4592bf12288a52b09e3059589d2c2868b29114a405114e849cbd022fd054899c2fc953a97a21a9164a0a4ac54cfe22717dbf49d93b9c847cdcf195840ce4408f152cadfa2fc9b8bd78cae022028b08ca2aa548a033b1114ec8b9b8a5204bd80cae0e0918294a5ecdc1ec9344523291179a92d8883da46524057a817dba48a9158384a97632455d2152fd4050724f1124f190bb15a2840a22205fa1960a4448174a4495949172771543c10e57271278892b80d2d1e27a813e440c650124f1114b95a1e93c153a41c8741412269829022e889528a55eba5e2f3)
(br 135
(k 9 12 0x4643892b073cc4592e4c8459ad6e1ad1f798792546b81a6c4164a405058891f7e89a91988d3e0614f1947de6ab1e67889182a023f48f2dc3593153d0e1a16ef916f050957ca46fd8fd2c4e8958389b0f14a6628b7e8f141c82905a791198bf498956994b89912a82bf47c97a838bd428fd434ab4ccc54e12d22d9217623211f29a9013f592791114b8a72231f3991145a5422e3e49a6a4b44da748b88c151e26294bf420ca72e5fa0f28329df33d2523f57286cbc809f3211223c916948992461a44458603274e82945d39a74975cc156f2b2020c986bc4535324ea5f01202224992e49186a3f055b81851545a0b1f798378995b9ac96a9c21d22c90d62f4a53254f1905b9932b97c044d95622cc94796e294c99e89182c7dfa0a794c54a9972fd4347886b7c88b21c409929723d2a2f5721ac4296d4f3d12a3497223ca75295d1e2d1434b95bc160f3b)
(br 129
(br 95
(k 8 13 0x5ea52fd43474a1ab50e6a9232829317ea1a8b136222854c886a655243482c9440c64b6a6eadc453a67034c450a444e22756e1cc5e9f28ca0a4a5fa24e1a8b3a89b10a9908b99911adaa486a32464f11e3059283e8e34f2aa82d66229d33cac465fa23cb78684ec9492c344356e74cd5024543ee52fd4353221b0721b25246fd5e874cd49309d8ca1ab7828fd27e256a30d07134902435329d88a4424486a2e22435321024ca2d7a125acaf42056a3cbe43496f352aa536b21cc33a068b114ec0409526c93a6c450a1230d5b849a45fa24afd1220ce174551965e6b45c3532c9)
(k 9 14 0x25dd213321414e933ce4889fac93cc24e0a214817484bba4ea648e9798339e73d20e79a229501ee32917e86721a91889e7051164b8a53f522e90f60d192a336741d163a50595adc9f3f01d4ca9133886b24ab458ab4b94e1fa32622fb20a5e8973a9e6e90ca829473a8971328b64c341e4ce58474932fb4bc04be2547ea2a88a0299091325322567da9ccb2922a8889526602ab0bd9084899e22b920a4ad0788888c1e029d0974c84b93267429222029924453d32c9458914ec349f2f0ce828671d4c91e3057e875276c98388b26a829d488a0a26d7a677488b116810674d916f11119293d8ca75e64a51116f050a52f5d2344f110d448714ec4438ce60a6712974a0a753244f5d24a62a26c9d92bce7e2028b20288a54445fa3a57a810c9445052f51633cdc445053a4da455113e9fa19d7b2922215983a94bd446029d20a24d473a8bd8084da5c5ba2d930d979bc3cc9122e488751760297a8849cac3f6525ea0a9aa4495bcc9a9f3013c83d93c8cbcc529215e8bd9a925485f288c053a1023a8e95e8b9829055292f1f25ec847cc153b2b1378ca1a14a4cbf4bd7482e65680a4cf29b172585324850d1475eba50aab338914043cd014458b2034b9b90522a8c9fa869853d9d886934246b233c94951e25a8f3019595c4947ec64ea1e5221334d2f4f94d51180ccd168f))
(k 9 14 0x12f202bf222276912232b8284eadc4153b118089d0914053b3b2224460b2b7ec7c97894a0b1f7e9d2fb2228284aa3323192828f64156f1f7e9471521bde29ba4a1bd2b2b83895c44254992062a145929bde3070957e91582c7de60c988c7c23cf174848c944eadd118fc1412264cfe3211f198b90517f3920a88cac4457e5b84f47a4447b263efd0aca049d5f8770ee8ca3c415352f5d2325fa88afe2e1923dbf43b92f5fa643f4c21a325b791117a2e9fb595149e8f0734c8bf4eade3f0117e444265054457f3728a2fe73253389292afd273053a92f47c3ca3c4c97a8283c6572d27622bf4883ccbc8897abf1024e8b51e51f1f13b1d54a7ca0a204952757a6f80c1e668b0fd2322e54555a7695c065e20a74cac3f6564ae034b064bf632415d24ac3192b25d2c2056a102412e4bb3580ccd1e21af909ec6495ba67e4ad0d97bf44ea1a5cc06464cc2ec4434696888ab4ce5e992dc99a962968f2ad0d276225bbe493a66889114c9274cd4b2964ea52869732b5bc149da566492b8289dcf444657059389ca0223d928b2ac82cae6620a3ca4451531919055b90588cac5e85d88c04438f2c9a5bf63e254f132453923050b98f925255172b0ea1bc7cd16023e50519c2f65f011722e63247d2a5b9d89512aa2c7e57338388892d1e5fb1f079275fa2665b2f129414b9748fd8f894c6448c150d1d24cc065f271029083a9232f86a0a2045e8ea48c341d4e248c160e12a810ce5d14541922a8a662217aa0a5282a232b0ea4c82e4cf5988a0b391325e90288a0a917e9591073ad143a902912221760ab974cfdf697)))))
(br 92
(br 94
(k 9 16 0x1e4a710b0f32b29bdc38a8225caf42e420a27d48c1440ca640c37c9e321bd364be5701121579a6878793eca7818d32bd3b1254a8979dcb60240c256c6a793643b4c95a16af0a7436470f2064b95f3b7883c676af0811be769712287b4e0b0710b43de249c92a669713a2047d4bc86020733792548c3c3c8fa99a4a1f616978289d93b256731ed3aa72423c8912760b2581882c6453c343ec05eeb727a7b8af13695bde0240d270f792a44929190df253ee4eaf82bcc7b9019691f42c2dd2e4f92b23247599891941d2b083a564697c0495c3cde4155908182ab3610359464646652acd4441eb33112f9d87726d07acc064a10237ca43783ccad394052f4b081a891980cbc4ae3220673052a229e971850280bdc23e7b4883388748b4cf79c9e680d662e10578a744ba041e679a589da5e5e4adee8553812eaf959e68120612e57cacf340d448b8f78f857a1cf7918972bd029109baca5a25f3b8cc05f6fd1ee25292c3c2574192bdd2a3ed365390b3dc2142d9ec8353c0c083214b73b53921256f1257272424153d78a033b37c3d3a1bc2c8631bcf243c831e4c29512156421ef792d04c242d0f45de24c4a0c9445de33580a1429f25958fb42e0214192a5a82d3e1e814b8fb1bc43861419353c8f322e87cac99c1cde950973790f20f21404c253a055ee9)
(br 82
(k 9 12 0x43cf313b5dc1c13ab73ce1e34c4aa42bb83c9420693bcd3a2ecb79684dadcf312a3c9e6bb26a90a764b010f14053a0799faecd38387d24f010792764af17988f24e538fa9d5bc149e86f3ee5a21c42cde8f3687b25a78a0a4f5e6675d88ba0b4d20a45e067bcf434cfa7d92b10e87ccd1710b879f51f2d548909ef4d0c734cf717206495eef31e6818639edf61f64f054ec4443d1792905069c14dea92422ed0e791115d88f6990f1e2bb929b69a41445e2282aa488a0abb9e88093b53de325023e1e9ecacfb93c153ae90794642ee66519885da5733232fb0bb8cc5e0243d173a5e2177230c780c7c9ca66405f63cd0192c2c31c9c99d0218f39788c78095134c30cb47893b9699d7717ac8639cc33aa43d88bceccebb25a25749255270f25dcee4af182895a170f40cf72ec54a0612737c1657332565da9c3d8c72ecda2067b2ad2b119a7aeccf170c73d91f4bc96a734f33bee22fd)
(br 130
(br 147
(k 8 14 0xb50511a6569d2bc23e5611e9d81c4495bf44e8bb4ae32c11398b8af0f25794c6f0f2b52e85ac0c5764a23e1f2b4eba44e87eabcaea764a2bb193e87927495c056af30f615e813389d2bdd229e95a6a8cabde605f2ea5c90a5a4fdfaaf60bec0fb33a05fa0ceb57985a9f66710f40a5d821826725c6092f2512b3cd012e90d3aad51eab05a9753a1f495ad49d10d5a9034e9ee2224d112225d25624b2b8c87b19df6817e85d1bc4bc5cfb2d41bcf64790b12aaecacfb2ea75d23f43d87ecacce0ba9729c5c1ee56256fd276166f03da7656b50e624cce102af1022e9ccf6fb6087db0453cde3f5f63eabc7d8fa9110219cfab5111288de0fb2b5a9f69d79a7c4b83ac3522256971e6222306825195a74de2062237195880c96ba9d216464174b71f95a5cfab7)
(k 9 15 0x3f5830b29641cc199bec928ea41c83ccc92bf616444fd304839d260d2c8ca428894b60ccdf679abca59e6c714b9282ea22e9958fd276170f1e6123197e8465fb3f27e9d88843cf248bf49d7481225f8cbf45a9f69d60c0c5a8a92d6221033334d0322f2d111204ba4448196c3dd240cf779879a1f3d21e699f72d60aac7da1642cfb21707a587db0485c1e663a4f320e79a963f43dc4490c1e66fb0ea99925436970b578e94d40e68f4ea5a7ec4474c2c83a4a8fbce1e3cce91d29713f7ea44799d223cf30e67b88a74929f6174758cb06069f0fa9fa666389d19c4eb1c1d5224e93c3ea5c3f49db895673879190fa3a9036114f0d7b8e947c4ec94f731de60faf7095a74de3dd3f484fa9785adc29e1e43ca70755aa3da6102fd09fcad0f40b052e2447899c839cc608c13a507399073cde2af07183890a3e1f689959744adfa8160a5c7e9e6275d24953d3ec29cba40c65830321a3c4ba408910ce817e88f9748f99de624a817491729c7e9126f60aed3e3c47899c4e9cc3e8879cd4f0331c25689204de48487cad033ea5d6f3b))
(k 9 16 0x10b232799d23a65b0120629d6f0d1f683a5a20629e0f3d1f72d408859f69d903484eb0710f3c94eb78686731c5dbbc4b9195d97c3c8fa4ad4e4bce97dabc42d4b8b94b3a69f0f0978b9f653aac43a5a2ed3d8ca7c43cf227c97378fa53addfb2904aabcfa2be1a18f033cc7d8de5aa54e94e8970af2ec675ac3449d5e1f4428cefb4392afd408af07d2d602296af2ee0e0bb52e9eaf7dcb42bdf62bd6b0d3a83f69f2b3ec7896abb1524289ea1a853f52f3f083cf50a3f52ec112a24f2b2ecde1e73d5a9031fb4f7d99c5a92b31d031fa83c3c2d606f3a787b4ac958e9799bcb593a747792b789192332b7e8fd0fda7ce4bb7d878a545a93b351e33d2327dbf5e6af2e85796a9515e7d20623c819ed2a40c8b9e72774879c9dee9d1fa3f4304e645d764bcb49a19c973e8873a47bc9c819e67bc64da1ee9e9b47bc356a810f3939ee484fa095839f74b12b809d327053d83217d8fb74aec3e96a7dbde5a2d52116af7869d47ba063ecce204e6183410faf15d8c1232811fa3f582951f52e3cc5d8f195c5c7e895799bc7ebec3ce7a3ce8a7e9f55e20c7b22e1d327799bca70f3a7bed3a4d490a6b4d12b839ee45e0620619d774f79cf56a5d4f8e927af724e9734c34ca7c3c47bdd0d428814bc9421a7ea4aa7a052efb0e64b81ef192ed8c176067ba1b4f42a9c34dde799f67b8fb3cd2b2e8819eef309f8190323ef7799767a3bd013ee5a3dc9f206699ee811a67b9d61ab555863848dde90d3e1e939ac25cda4b5224eba4244813690b3e8ab53bdd6f11))))
(br 87
(br 162
(br 94
(k 8 11 0x8bbe4f742c7d9e245c2462eef24a49616f73ee1aad0713c4175f6818abcc688bb3cd022328b28e529032585ba4246f78c92b24a53c8e1a8590d495191ef2b0e2488713cd164652b37d4e2e3a64e1c43d93a910bb1ef2b8ba1a8a8e93de32817dbf47e82ece2952461a1ed3a344a394f2b42c8abcd1e242e90e99592f3a67229c33bed76fd1221f65b1e5761e5e715408aca469128e4ec91a2d762968b85cdc48cfaef246858f33f4e9a08f32ed1642c30aee2e9509595895a3c8b79a9de307)
(br 82
(k 8 13 0x95486030b0ef85877c8c77c2c273177b90efb3dc448889d7c83ca7602079a690f2122e1e50f4b789014543a91180d2d1f0720e0cad17d8344c72450efb0871ec837dbde2225e445177b90ec780841cf34b1a2f778ab48391741d022ec9d83da057717699113dc3dbbc568f95dc1e4625f0725e49def17958f7858454f30108754c4432a4424a87aca5e3dcf6817dbf42574d4ee0e081aca6b15081a0a6b1925e27667117d83da0f3b15a87073288811950efb15a8b85ba41f2f1928fb1d3258589e9de810f2f91ef0125656a0ef18b8e9095a6a6af78c9010d29110e61122c710e4a9d2f1119194797ea062a095839d34f1764a9197bc5c96a46fb1e24f5f23dc9d40c9622f3)
(k 9 14 0xf34343ccad779d23a5f62ecf327479974758387dce4918babb1d32b232f317641e5e757eca43c48687b77bf421aad78c1e4641d2513a691d477a427d0f61747583a2c2b5de80ad61604f569950d2742ed07388f6254ce8126a8691721e72434815d9745496a4e4a921a56d2cca0e30719d02757d9352043aaa44e8b5408ea2e8a5c5c78cfe0e9513585a4ee979c441fb0d1025dc1e46296175827ec5c7894b478fd4092145d294ec1e564cc99c1cc17d8fb4ac3ccf493c443ecbb150952ec1de6f90ad1f43d8fa9d0fa2167d9ccf120ef34a93a5d0e675889073cc789077e9e660a5479a0e9d7c82462ef71ee9d0b59ea325d12990851344789bc85a52b538c1c2553d3dcfa37bf45aa5a1bdfac10de6890b41d114d5f6e902dad5262d46f52e165d90e25afb74911184b57bbcd029f101858f90ba216ef404fb3eaa43e90b3dcfb86a462223280a227b9f48a9525d798fb20286a32205f68705d459193e8eabf1de12f3dcea65205f61ec651167d9d61a917e8fd123116f342dde152657dc443e90b3ac048587bc5e02f112e4985d4588b25e91a4a9dbed0e21cf2222ef217013ec8592ef73ac355ac9)))
(br 152
(k 9 15 0x17697bf480877c9e1a454ef21afd2e8c743486a5efd3a88bd8c3ec9d4b24e8a9fb291d24ab1de711107434879763d8bb2e8eafd21a78ab6461079e9fa8f0712560ef111778c365631cf179be42171120e7eca52a15a3f52a7b96b1186879974839f445ce2ad1e67ea55e29f216246859ef0d216435ee8f88848c3453a4af11527c9e221d2529cb5869c4539214b477cf4fa10f714bd6a8f838f92228ad4c8aca483bc5e63dd073e50124e95843d2cbf4be0245c8bc2def0d0fa3c93d838439c4798687d1e4448f30dadbc55ac91073f65649d4b3dde63cca59ef113a4fd8590720e7ecac749fb0b24a5394b454a9458f9444fa30bcec22027bc2c8388cc2e9ae920226b0b7bab499a7691a16fd9b87b9010f6f736c44a59f222c8780ab4808958c83cab64af32024650b3ea4a1e516fd63892a5a4854ba6c1c52d2785ba4928f7969253ebcc85a0e8a8f7928f73a6b68cab47c891c1c4ac2eb24ed0b74bf5e2a521624f0d0691851786c0450e1a436b68cbc55a194a5a5685a3c2fd228c829e96379c52af1839012570714b485279ac2dd243d232562961655c9b91a2ca72663c50d958255e271919bdfa52d1549c9396352e2b531d2184713f445e5ae94abc5e6bd)
(br 147
(br 82
(k 8 11 0x93829ef2b1a30b03e9a3059590185895c04ef3dc4417e4695840cf5de4ac538092f3dc19ec30512a82cdcc77dbf42ee324f47ec04ef8b88122a88a245311f2b17651cf795c664a404c77dbcc8aa32888809a2f74789123c455f68c87980a1d8e4ed0b2028aa4b4b1a23e64af778ab40f3254e8a6c5535495e24ac92bcc3c95a7e8f33f64af129892caca0cdc4ad02fd40453cad8592595bc4409e2f337880a4b412030513b24a9ac2d0533cddf63dc95c148a93782a4b0b1059bbeda2e9)
(k 9 16 0x3047dba4276024056af31de859230faf33a45dbbdfa0bf85bf61a3f468ba44bdfa752168aa32f37dca44bc3dbbc3f58f01102349230d918fd40656434e921a4dca23ac06160ef25725aca544ae2e1b49d9284e9a56ae979c441fa889ed011fa97c364621a7521b1795834c34c17d84ebede6f905a954809f4689a492a1f113f414c8f87ba44098ec1958fd13a4a8479b495a74d2e926e95a0211f2b405a2c1858910ce3da049493ae9102c17d87d2d49a9f23c657250712569ea585d29e714ebede7051177487dba44f4e946502fd94892bc4388d30d10d91a56fd305f240480a1a871014950d43d652126ef709d80a5649616e98887893b2b07d409220f6817dbf4449220f6694e92b0cefb13a4a8f66f34502e906f2d4d105db08f6fb40b060a46427b057d9d28cca480a228ca1625685c45d27b9193ee0a9d10b3a5053de56f179a7c80a1a8586d4b47ba443de5a7d1174896b0d8887894cac9bc779f41c61afb1f63bcfbac88f21cfaa91f69787da1c7b23d7e3edee917e9193c480a6c5488caa4fa4056a8f1157da4a8ca45e61f7290ef8886d1a4751ee7d80a3c5aa2245c751f68780c344ed0e435123c87b404faf156b242c32b26e020d32b42da2203590ce48cf6911054bc48903593384e902913dbec0f6fb8285dbed01979010714a89540beeb26f7e87dca4ac9018b9594bdf621da20f63cd65230d085cb515464fa3dc8748bc4808f742da28f5682036126af18ba1f2b0c2495a30b12a9486f4e90b4ad012ed02fb7486f23280a3c809f6404de9d0ad3ea2e45dd28cbc5e6bd))
(k 9 17 0x7dc341e29512578cf60e2327dc55e620e798de7da32957e8d13edd21f6e921e3a616f39aa0420ef13e912408f12050e9085322e7d99cc1252869e3073cd2af91f625478a244a93a69244859a28b9f68174878a2491122174448e26f4ad644ad1c928e21bc713a52a1f632818389a8baf12165da05e620e41cde5a9a20e70b7da05830510509640c061625b0112e1c481246725dc14968919cc344091f1510b4789125296a2e9538bc60e22af940434ab23ed230d24652cf22457e9ebc55a1bc828bb97a047d917b587dc14839f72f40db47da46911538b90143499c1e46434811cc40503157dd65fa464fd4154720a810d1859f76d24a94917969298790b45de26922f59749254642ec54244818aa3c29cfb9694b92a7495a461f632f179af48590d296aca5e2fd2f47c044ad2386a1e85bc55a25b0110280c5425b61409230d25a9e8bb92bc60e05d4089194c5483bc5e611ea9c5d073ec8aa2e4349994f0708f3890317ac8813c4fb3d0e24360212e6f22e79a2cfb0ba5ea9c549f5020d643d4cfb48cbdfac91058588094b82a2a8f25a92bc60e4144951f011254098f1512d83a321770792bc5e64043ed8f1524a4b5254650ef15693731c8f13a153194551e9122e10533c55f62548aa4b5312b618389ed049593329e725d9e7058ca0449515aca5f0120e5652a2552582bc5fa46480c944ae0b0f141103398b82a4bba0a0632103394064afd16f0cf0b404a97dc84b886740a42415a220521232839f6d115b019bc542032b45915688a5c2cd31194e5fa5262b538b91792bc5d2a5))))
(br 82
(br 147
(br 99
(k 8 11 0x2465af316e7992542d5956bc4455e656a4af9079a4297c953a1e72f9687907cc94f34b122969353ccbd5b010f39f8ef69877cbd5a4953a25f010f392bbe5b110999892f8c88720479aa67e04f5489939a1c2051e4ca565a2032f4e88fa32ad12352ca65ba5f0f1e298bcc43cef298f697ab3013cbf44acbb7e90147cfd0d339923250918f89d809ed2f4c901123250da48b44438f637bede61e43ea746887327602990f6915b9113f525464889e62464ad112b4ec051f05)
(br 78
(k 8 14 0x495ef1741437892c1448a02f74f92f3dc4960a7d25e25725829bc9794142c4fc5dee2454182beccefd09e7b8fb2162d9bc4192544b44ba3443e64a80cbc7dc14495013e9a2f733bcc9e82063278a7e4a2f4f3414798e63ccce9f7d919077448f333c95a23cc4488927901399a67b040c0d7a2232579892bc501106818299cdee9082ba4be2165f4bc749f2829a288bce4a4b5254141cd572f809013f4f70f679c163e1e65b2ae1e0818290590a226899c88bcc43e5668c04de9925e46439913250d30182892a2249602691de92a25d222e4450179bdc88a321a45192a03053e90544490a22e90b68590595c05324bc92bdc3cc912264ae968a3c82a3e26f058c92b2570f21e95c0c40bce4a24a416668180905095d05fa88c642892b829e7251fa9292b82c04fa3dc7320a90a22e921623c7395c0532b7)
(k 9 14 0x2b43795ae915a22a7eba468c14ce5b882c9482ba479932232f75bcb47b915415323dd6ebd20a7496e4f90f3bc74a0a9f3388c97c9592b3ee329f7bbf5021055ea64e91d2829eeb71f626485a0afb9692b7bbf4e63dc798677e95a2b433bf5d3170f38c89f958f3969057e8f756c9474896c14f75b87721d5ad17890b1d25b0954165a3a50569c946992a25b114049695b2522efd7b984748fd2f60a2f5ee9902dc05ee2174d2b5d224a16e9a6d2c21b64abd82b451e9112d809053dc4ae0ad323e778ef3d9511de4ad1982b4cf747d34809de4ae0a7bcb6220b633c142ac9e25a7d106d147bdde61a69bc14828f31a68b9a26d47869847cae2e689b5e34d20682a1f3d7483a5e26f11e1de95a64fb39cb4438f910f3b9e9013bcfb978959e7193ee0a45c8bcad0b3edd26704caac9e2f92b47bddfaa91de2f64a4bd057e8fd7492d3f52f23e874c87da02990de4393ef317ae913efd12d80a223edd221dfa73a28328de992b48086f8288fc162256888d6437c15fa1bdd26710e224de3a53e1bd324650532bce6ebb)))
(br 157
(br 99
(k 7 12 0x1254bcd134c4895afb24a7dbcc5b9e623287a1d5af10bb2068f929e622a8b1e27956be42ee3e2728199c912ecd12569c9228f929190e697c7c1cd3985a07255b92522b1979c142f92a92a2e4e4bb48d0fa082885dd64ca8712b43e6217d25789e4aca543992578c163e20b393cc4acf63395b417d853e62a0c3ddefd)
(br 93
(k 8 11 0x4148a92f96c044563e80a3292bcc9e837c3d7ae910121d322032f27c4aa0b1f3bccefd11f809d23bc438cf1f7e8f93be0e2028cbcc4393f0710341d7ae909f4a91f20e8f99d0e4648ca574174bf5034525e839e6105799bd323f55a48480c54194837493f0323e8c8ca11974903829bc82a7d02fd33cdc255054f88fb4d050618fa1c514958fa0a677e83cc552d0de8b29641e0b257981e62a96a4aa2a32875686721e8b119485258192115b1985941879bdd2f1)
(k 9 14 0x16f1f25e0ce56a02fd8f97c4bdf6204958388120e9d809bc82919555d241e028f1f27e8ad41e02ef08cc2e9e778fd2de3e47cef83bc48290110546502809bdfa15aab2028c91923e8cc0556fd308fd0833cd0137d4c3a4ad7daae2a19cc92b48fbcc42ddeb710b4156e41d0b339921e55a41d0b12a82c7de66f78cfc5b915465e64f515748992dc5b96c4c8c25499c80a2dfa21673073829d25b096398fd3a4b6a92324be02404fd4a91f41d01828fd41482c55d2404fd1fae912b05b0a2d1e2b482adc8aba447cef404c2fd03a6168f99dfaa9558e919c4060a20a6f74aa4979f240507828ab4bd197e88cbf480c15d2734e921414688dee916e345d273099a2a6f748e9202839bc7d8299c7991f405fa202b73cd07829014c5191123c8d315415d28b78c3c7e9d21fa7499e6e3a4fd788734f47490ca6a0a41e7a7e917265d2674789f119a8a3c14efd3c9cc979253edd28299d2245468c9447c642b5017488cc064b6f1de3cc8599d2f242ef378650fd4a94d4d53d74c650547cdc928913462a0f264c5464c96023264212a5bdd28f8cd14798338f2bd1b5d2828ef11e339b47d2b64a256e921f311d31920b257ebc5164d5210f32520a7e88bbc519415d227c3cadc1a5d28f0e9788e94bc798099e4a4b1017e9321012da7dd2484cefb232465a23a6433d4ec0c2560640e0a3e48fc15325688bcbd050c278a1eef0813c4a719cf21e430c644c6b2f14a9150e6913c60b1f7e84652b3694d2b62b0b09d928f1117789b4ad9a8d1495194867b031e243c5753f95bc4da465254ea7b050f228891d050245d25207194891948d251de4f9394acdf1778bf5d2d3)))
(br 99
(k 8 10 0x8bc0d0b1f24952d80a64535e27c81e5327d80adc8089bd363221c43ddf4f8a9013e496c564af31ee3dcf31e6ef9e895c040ca44a1e16ef10b54a96f796c44799031a292bde2256492bdde2495f224643e5e79087c8cf2870f992a6af780ab478879bc4f234d593e4c24444ac7c87bbe9e42c809df230c20f30f3de032ba090b15a5da0279d64f992895a54f7141879e487976ef10143d2b2ee460ca872229585c7d32fd)
(k 9 15 0x1033e5110f37bcb469a1681c54859ee6992f818f740de64bc77d0576fd1fa7b953838fd29677c1da63dc699ee5dbf6463f45b9334b818f70fd2f4cee9206990e981ade164044bc5e9de79819eeb7081a434d8093d7cc1c3e5766993d819ef111013c8a29e97ae920225497a2e064adee69821d325110e4a985760c228d3495d051148bf68a731fa79a164ad0b488731366716374a460640c7ecac68c2c79a56859faa97b887be49eba4749ee3dd0f42d0f1124a29681c952d8887b0c30b7ea45a62df03192d30c97ca16466072124a43de62668192e0e42d3340e2221707122d37ea543f5a67989aa2f1922a9aa2e88996064dc32d3c37cccd343e16e9119818e93f5019586d444fd8588090b52e235579bdd168f0fd8795a25a819a64b5ef1112d7bbcc9eba499899266a099e1e265eefd5490f1f27ea032b1de8090f7ec2c444cabb875404ad446964949ec4480ba4464c23cab66b031fa8aa221d2651e474a7b198194f1528ad8d4b8782b52d88d3c548c2877bbcd16ab1178195953445af4254f94957669a1c2f51669a3e0e43c1e69a5ec0ca6bdd6e40c929599fa1e42d0fa5a2c9c91943e9a08722eb3152e83e60f4b92aec1b69a45e5a52c9192bdde61033e64a771e66f083a1e79458f349545465768722e3e64af7568f3117175043ce1613f031e695bde2f352b41a29aa2c890de7785d9de1e792e845c0ca5c2c1ddef1709b8784d9767781c94db4d079859761e606bd748e9079cfc4397669c7e1622c809a6ef0ef458f30391d641df234ae0e2ed014ae162ac9508b548933cba61f4117621e468f92387be5faf1))))
(br 77
(br 152
(br 76
(k 9 13 0x2072521e83be440c7ba567a1165dbcc799a2f796c441570f2ede62b485992bd81c5448469d4ce620643e4679638f9568735e8bd8a8d33dc95a6e47ea673222ab2162fd1f918951d52b88b1e5b010953990343d1f42d1643c94c7da64a57629a94c0c639770b18e94c3d263dca0c04f3116639ef0b125748733cc0d6e176699f281cdc2449f43ce6458551444397e655d90f69ca48f8b78795312b87d0602c7918f72542fc9563dac0eabf3dd5231ca9d052b0188bf43f5074a94d1932f808fd4043c86b3986b45c3c978f9879015fb1c50c3ccbe0221c950ea32afd2f7ea0ebb91888a2c8891e4057ec717e3c84b4eabf7ea0ebb858b716e17c9cafc4296a39a7e230b7b8793dc4fcf755e22bf12a194755f8f217e27deeb588895116bf16e796492448c1ad7e87a4c5d9bc56a0287adcf2254569e495afcf75a92764d36070d)
(k 9 14 0x10724b0324a1a2932de5e494b75fc34495261257490322d7e915bbf44fd0d0bf85a572d8084ad048b7e845976e97989515ae929e344b73f67e45afe0615a79cd5032170d15a86b45ee24a699170117645bcc31c68ab5d219c8b2d52a0ce45c357f0326a68903344e640d0b3443dad61a514c7116215a30d5b88186787ad556f734c44078bcdee819a7253e87bc45072de1a13e7d0ce7991440d0f49a46889d5fa06734a1c24a68a14b534bdca59ee4364e1a61e8190f559e55af90953cc8589583bc65a09ea560ef1445011f280890c1de3253e8f121c40df234d0f808f9789e55a0f2ad0f25f85fc0d1234d2a1e55b251a64792f2067956ad61ac91e634c9583891a169712a74c3c569d2bb20e7eb4e823f50d1fa749bc5fa447497e48cfd3a50e5b8b72b4de6116e4542fc3479bc5012fd0a0958cc0d0b43dd269458690bf4294440d7e91081afd6e7492d8681ad0b0334d56619290f3e4f3042922b75f92574c0da2bd))
(br 146
(k 9 14 0x3448909d13a6719273448d326e86bdd0a5117a64886af45eb4d0a21af74c9840a6bb969ee4ea045689d408951029d7c8956484b4f73090a2d10ba09f22b47ba070d889d4909a24290d30d3532144d112a429843992e3cdee4b576815ed1480885a1e5da05fa2430da685115986a4221a7968a64368e65d93a818287321abb09f2fe1a79a06f734c448f340a75f22ec73276a69e6f11014c856602995d9a70d649542f93e5f9562b45f903a88f22ac88bcdee8516e47a74b62f480a22ab0f25f9ef0d3c43de224461a3cde2b50819be027886f88a74ce2643eea211e4fc34bd7ba141bd7a2f56e9d398815d8853a4ad2647b8f24ea3da66920a7c8f9309413e44b93b05408f916e275030590882b4c2d5e6f720a79a7622274c718e4ec3c4b879398f34153a6f0f739a7c438b2be439c14f24148185b79be4bd7ba3e021e71141479b25e27d1d27b93a869e6206bf10b5bbdc534dae9095cb5d2750f123c9d7482da7deef38885b91f0d3c49507381afd923f43ccbc88bdc405114098ebf3a42fcf7a6c35320ce952028c92d1461af710b7b9190cf0b81afd7a27c4f926671e2399a6639ec1461a408fa688513457a8f1ee52c738587b96de642ca1bdc2f87d478752057f5b81adc0512fe5a7b9f4fd4084d688815e8932fcd12165da9a4d86a660a91)
(k 9 16 0x105176f33f42ede67ec6442e924ad2ae912b96875255fa5e843dd2bd2dd3a21c7956c0482915415e63e481325fa414f750479a562211117ec97e888a3c16d1ef3122b782cdc1e72d889fa958c91145464bf488c16027d115415e64149588843a0a0d29f7b833a1c34d0e5f89f7ba148f9b825667349ed2b11868c90f21e592ad0fa4b50d0f73aaacc264c460212a80c4478a030574ad488879c55f2252911ef117e8fd4442d8815dbce0a4451517b0512242e82fd7484392d5f92b110bb3caa288be488a170502fadc39c4616f72a24dd2f90a2229f111ee829495fa469b03868ad2f43ceba244979cd7b05222454794fcf7a0bf4828ea5e8551e473409410e70b4468a256810be39b1d222a69bc14f70f7959ccc73ecb497a223dd0517639c2ca1aa296c8ed6515593e505aec3602991f28aa0a888f9445058f89910a48ade1a454f922ae9a490f40c79c1440d05adc6442e9e0f27ba72b74bd11adc3479c7cbe1f2f706782842a7def110bf818a6a460ab7049a166782905445197bbce6e3dd051ee4887baf50ab7079d760a25f055e87d2f4979e705969054be1a990f92f65e4d5eead033c352d34d0e4b50d7b92d2757e1b44de5a7d82c4602d107b92a73242bb272a2a5aa4c061a25f015686f22abd3248ca0a5117a4c9260e6bf64a4421cf7a48991e5053dcbe0f697ca5050bb3dd3f414aa048a9235052f5657a2fc7964c05fa1031540419e6f05799210949b5031522b4913a2053e232bd09d409232931cbe9517a82c05d2fb)))
(br 130
(k 9 16 0x7da74338194be67275f6fd0c7494a6689f614cfb7e8fb4eba4878bef313ac1053494d1748819a7253d87d345e63ecd13f4c10fa1f4f7113982899cf310123325289ed3a02dc34d2434a3251f4d147867232446022ee4a7b182749197e9194b49fbf447c364a530ce298537487b12a53609e6fb1197e88f1ee2223e4a7d1d260b45029f2565061668819d02fb7e89f79af440de26382dcad0b25e1a2761ecc7adc0c4953a27e6e233254e58f2b3e886cac4365685a7da2b716e274930c114e16b7b0892a7432a16b77483eb1c9597e42d6e9d8093756c959154b55d3e93b611fa24a533cd2f25e4be5a7d0be4f97e9db0bec2ed5bb09fa4b5254eba43b97e95814e7f2d2c24e6b75d25aaecacfa1dcbf4bd3b01408c71f6809f474bf552494496c280a040b76195add7a24c9292ba1a5e7996e4d25685894d7429cb5e6979f44bd0216d6ebd6893912e0a761346b681a046393a931f72f2c29ca064e616b725a4e89d81c461a99)
(k 9 15 0xe93ed265bbf43cc74bee2a868ef464e91d24a9de531f4748e97788cba53efb7e8e9404276fb1f71774cb49d0d15bc366a8109d879deaca5e4b4ad275d218e9d5f8f310286a1c788d34790234e1a25a7512e5dc5cf34ad2c2057681afc4d6662b7190f70d8b8819ed0b1024ebce4af70e61d51e4093a23c810f69d8bba53e42c42e4b030f685bdc206859e66d2764ae95bc44878d185856b442050e2ddee5fa5f2d8084fd2b809df2d888a0c043e95af315aa58c75f856ca5d2fb8a92f3a4bf10b3bca4bee526517e87a74aaa6e4a5d277a03231d22fcf726294ba616b70ef2fcf754c44a7825e92809e6963ed0197895c05ee21687d3dd2817e8fb3f412e797ed2cbf0977dcbca592d858819ac96aee5e5f839c2def1103bc0d7e2ddee3eca597e56cbb3ee5f2321e9797e931ee85adcf34d86a647d92f2fcf78885fc95e23ec1edde7d8973cd2c1ecbb779f72f1f65d91e789193ece6bf2327dbddfa21c81afc7b8ce3dd0b47c5c5f87b27d4d7bbec7d87d9de79a5843aec39bee5e17c6540d7e4ad0b3edee9986b24496021de7dc5dfa404408e6fb8a92517669839bf5f687868fb3cc87bc5011013ee4a5bc341cc4c9f6973c87d9ec8f4abf696404fb1f6fd0737e90b5b90b47c0d7e4044cc34808d3869ec8089986aec8c87b1ce1afb9783ce6a2568f1324796e3da764b011177d91780840bee32fd24a8185bb443d93e47c5e563f5252de161ed2f7dc35eebd))))))))))
(br 118
(br 116
(br 137
(br 135
(k 8 12 0x1363bca4a525a94a824ed4790aac2ad4a2870d48adc5890e2756e10ad33bc819294b5dea9a4556c10a0a963224426cee9994869c94b124a8ca953a21494c54a1c9426653058691514b214a525152545224ad2552c1556d12321bc971dd364842748552c944ee132d559254143bdb43b905215a2608c3599492b08b5bced2f0af92a434386894a5aef14ab702da149da2d4a578e71928e21497a5a84a5eb69ba9af42ad0a4853a4ec55a4439a763210a5b077389224ed43429cc5690d3dabd362ac2868550c343990d42a75a6465214b490a3a82a7482aad0d54b3cac925a8a924352d475521dc652942749194a5b050ef250ea86a4a2a47325c9182cad6e1074aca51d20f2d778972bc39aa23db3d36b9)
(br 123
(k 8 12 0x870913b90e28a7134d2e3f056a1da224d8226d86672429687321c99136bda292b4d61a13669d2e527b07348adc4894a1d49921ca55a8ab25656c2cd32dd822e42889b466de294b9959d4ad5ea3c29506345221293db4494af55aaf03dab42b536a30ad9aa44c224426a9b48d0c578d315735489ee9626c8314b1d22e9aa44e6122a114271146244ada188ea574147a6c32a82137354ac50d370d50b4d0a4d49aa5a9110d9aab4558852951e3dcac4ad414854a428869eca33ac7552cf)
(k 9 14 0x26c60c2c7e838755bd3c569aeef0bd4785ec25214b5de2b426a94add224a55a6bbbc2465a1232d828d7244ad84b3e96a30b715abd30d1e47437a12d7979de073155859d48cab57a8f09d5b90e0e6832b57a10e6541d72ef12244919233099d84ea442752305424f6cf51855a1630cb9548755bd3c489722dd868f084b5d1d458b97dcbc4895a35d7a1ae8e99572ef4bccc58d228e822c9954c1dae14b1d216d79093b434fb42c608fb26d9f631226b8949ed5b4b8a81857aad17ad7112408f617aef6b95b4b8481ecfb6789d688d72b57b1906bc24fb5ebbc8c8cf8aa0a7daa429492a75a212e30ab4d75e86baf5730b99abc8a9254746f13a40abc95a928f0a2a969e2951e57c842951e2655f158586895f471568b9a29111e67cac688a96788f152cf958d16bcb43452f4d529a38295a32f6b83394b4f4bc8f33e57158286f23ca4a429a9cc4799e9b0a5232859ce8e8316e53d56678cf8b867d14ab77a1a910ab5ab5c67899122cf4791729f3555867cbe1aad84b4c959220cf2b4d89599c4acced1548ad4ada606761aa419e569b0f6d3378973ec3ee8e1735116ec134eaa9109b2dcd32889b2dcd3339525155116ed12e45cb05272b13a169a2b44d386ab65e2d495af4a3a9e24e56c12a45292222d6a0a325e8e752b57a9b14a41852a2c9d304ea144a94895ab709ba39374ed4f51d22294ab95855932912955ad3478891366f1825aa3c838a5a3a0c455250a32e4ab32cd582910932750d9790d94ab5df03)))
(br 132
(br 133
(k 8 12 0x2049ac5d1d14a28d6b2105dd1429576b98e8a316a7b8bd879cca293f5caee46274ab28a6510a1d58220576a12de55a8ab590d0c1d5354edde2bd2a2bcef5e82b666bd4784cd6250502bd4e81ccd799af4d355c6477949a78266428bbdc2f68e9dc0ca7858b04bf2f68eaaccd1e2c46115ac12fc214ad2469ed31a6d75584aaec91176750da3aa7c6bc5d73310d75f856a1e7e2fc19d5b1709f5e97f2381843c74bd2fdee0ca52c745ec65155788ca3a8f08e9d4ad608735aa2e9f2bda617e770e69f0aaa1e7e2fcaf27d3f8e93f8cd0c8c8bd29495409435fc8ca2b613299d7737)
(k 9 16 0x232af1378c842c649bc75ee07b77ae4569194ab1c8ca92204732e5df075dccc8e99e1cc9b244ad4765e2d486cbc2d5572d099244ab3a92a429773314e378ce48490d4d1e16b21558398c2956392186cee1e10263ccc14e731de87a1686ab05abbcae9990f53839a9448ab59f3b086cd52d4dd3e4355a4de3a2adaf4b8bb4c7b9461cd8e17ef717ea3a58aa8cac12e435cca3b88b6797ea10b94fad49d8b9a598e6a2744559ea325c9f97a2b49d5f8a52759e8b13a10eb156b1e3231c4eede7328a9aa1443d1697153399074e90f4c487c1d734b7e9492049793f374344cb1c4dd4a56b3da6286ad89743d2aa4a0419f4b25e929d17a33d4615acf6994934ccf87c34454cf56b1c638a3a58cf3990f4bae536484988a7a7cd43a9434cd245bd3fa189f132538ef0f17b19a9a040e735b796f1ae1950f3fa1a0e232a52649512a811264fd4a2ab534c994cf371434d9fa09f3b936759aae44652a25499135a1a455ac7075508ca21d6a4fd2f0b53b9c66a41c5c92297cd4254b9b78b52161f434d875143a8ac418562ad102bd13e21e7e958c856b3c4a90ab169c35772312a5c917828c12ecbf5085fa7d6a13f1717721a185dc8461922568c72e490c35772f0912f85eae5499793e5f8c72e50d9ac8d3608f4360e284a52b66f154856e51d3b276a793f211374fc5c4dd3f231114884aa655a2050d5dcbda61d4bb26a294b5264aba3a6624449ab44caee5f15156294ab26cea4f8a55dc85df03))
(br 107
(k 9 13 0x12311569c148bbf41ac7b919292e4488815db4c5e9024894a24c952449ca05732b7e89d50c529761c48124572fd049a4572b710a868ab2ee860ab3396f5b2ee56d382c3c2228ca528b07ed265244572bb998bb4cc435362a30d54c3e461167323a9d11d12e5d99f4538a044ba1e4357622c86aed9e9512620a4abf52e24ccf5dae657070ef13ab904ec1c0c2ab338671949d5bcdd7e8b99858a430d1525e9321bcef5292a810e65c8bf2e5fa90d44132815f93377a2d7622c92a424e5a22149712548b46a21a3250b7a9cad16ab2322c64a294a1db642464a1c743d88515355ce4cf2568a7425e4a4151d0ee95c953ab987890a641ed02a513348532bf08aa054a2671d48440933254eb449884e94b338c861344819284099c27507432967b90af441d06408f6b95782756f4f08522298ad62a22e9d2d6429f1064494a4c90251cf6af09d9ec92add3a494338ee2456f2b55c3da70b)
(br 142
(k 8 13 0x43c508d34d8c787c8c31c232ab4894221d82d38b83be66136ab132c7a1b4e1e17737274b90aaaa68298982c791bf453d371524dd0a8726ea50a588b0e662a4fd43e4626ca52e4698cf0cf50c95365cc3656f702eca93ad24ef3f45ca1b0f9185ca5c5293629572bb95c1c55855b054210f459a6d15488b152f74d8a2a6ad31a6d12d2c14884da2cf72ecd313e4dd0e4948755b050a1de91132af15e34cc1a2a3d0d1363451148aad5a564c121e19672d11a29b132495a2af4e89128a9ba644fd22ab292779493bd024649f9dc77a7f119baec4188bc3e4a4fc4e9170f34d5610f3f34caf9bb454a1824adee75295730b)
(br 97
(k 8 12 0x95a5c4a99ec718f1925e20aa93f5199f91957854c444d9050eb2d54c5419ea94ac658efb232959160a98aa324fd222931526f199c91195a2e660819dbf420d3752840a452b1957c1c91894cbdf648cfb0b72a67e9188a1af70b74b93622d4a0fd4294505498b55f888ae442d15521fa435254d9214355285085a28b79ba943f4929429b21a4168aa9428ab2145c956a952cacce24a9b16ec1136b52e4339fa5ba94093a2cde42a9047ca61a284284ce9b1a2a98a898d253790d1c25c8b1425c99d362856e10aa1295fa434a50d12062a9093756e1b4521ab954cacea172fd26c8887586aa44a4ab2e5fa4ac869733f5b93c44495c9486956a21451626cce60a3d2303)
(br 92
(k 9 14 0x17697bbe22082a6a9196d8c32a0e41535a7ce62efb0678eb2d54824dfac78b886aee0e27292a5afd1225496ea89425ac35ef2b096875a2aa44d952f78882ed365489777cb60e8693b177077ec8c5195e5d8959829724aaf27e6095ebb99911434959392445052f2ba7c95317bc2c5e8ea9481de4fd44eb0d4a6462dd0b26e4a1367516a19ceabb88845e6a75176a50657e90777857622674da566248d2941d2b092add222a49b43cbc1430d94bbc20a5acae1a1832b92a2e8f9d84f9059cc5c0eb052d672144a1a885e8a13ad46470d0ea21c339d577111353f49b42e72162c7216c195827e164d9d57725a7c0c1fa50537258182be825644ed06068b88111f3350693258584a5de7ed2ca197a9b20ea19fabb0a0c0c60d264b0b91855a449322250e0a7ba6c86a0aa9049ca4ea0934e9c43d8e69113a488e6549d60ab720a2ee4b0b0525029596a4a20a50a5652fd9582c52b2d16e778fd3bd2a5aca448d369592a5ac3494a5a1394e92239bf448adca942cbb95c16770f)
(br 87
(k 8 12 0x12910245529a492977c1c4149cbf6764550533ca587b4c27317779fa22a32ab46798e5ea54a58c8549df111359b8a93be6715a2852c548b8a98c8a58aa444a44cb1e2aad24a568fd10319232d152ce676fb24a908408d339017cab3940c65250958789541977215e88b907256a62edde9bc642057668c949ca1e5dc854a132b50675da94a7a922ee872114a04da0576655ec968a22a8bab4bd091224cea51225da642f52a2ed322ecd1529cc8a93751dee2b4991474e5a2a50899c95abd99a3e630b)
(k 9 14 0x18f23222f7063a56322ecc78abec48d4652458e2b295dc1c16abf7bc2c4c8995e8455a2ad2d492af51e1a232ab4bd1ee69ad6525446897e673dc5ab4d562b58f0320a8ca1651a06464ab8790f4949292b48d259cbf41cd3999a1f1940847a7f0b1250a2674d96f0315385c3e4222a8cbed0712b9fc2c465f623e16a305591ea98a82aa3c4ea6c42d16b79294728654cae430313d959498a90b908478bf0b8cc3da213999c650727291bf47ec3d9e42c77c1c958678aa0690cdc8c86f33d0f3bd169f90341c91bf453cbf0b242ef33a057616e47cac8aa7e4ae1f190de47c94a7841adc6723e572126e272d19286f19d370efa2a6e4b21e5dcf64303117928a18a8592545085dd35226d20632fd068c9447cae168b8b08835b93d47cae1f056985b9de9119ef710b6899e8b10ed3077819198388b34d3f1326785aec67a0622283bbd0b5d8cf7b90342da61a269c0c33e2b0716e77877c0da7111a6242bb3dcd3a79df0ba29cc05eaa7197da168b99885c8422d6e22e16d18189c92268c652b40c0e6752648745d0640e4b0b7b90310ea7a0621c43d3dee5248ab46df0b69a3c19e9fc64ef7d8455a33f859197b885922d1818732148885f85a2e9169aae62a5))))))))
(br 131
(br 117
(br 91
(k 8 14 0x10529482b045888f14e6560cc4948e621f294753aa126e4eab412e9d304db251825291513b1d1133aa7b2950845afd5a3243ab04608ad45860db50abf9886d92c0c7883c49d8caa6da1625fa0b199b8f123aa110b3113a4150b195384ec14948a5788bf4e9b64b3f0653c662262f1568505314589928d82650e29d92af413e9d3a817f254e9c41d57ead4584e9c42fceaad478a930456905549833714a828a192a7452bc51212f2d4241854a5495a2fd628b1458ea5292b0450982465629d3ed244e929444fa28cea23ca3528bd12e10fa497b2f4e9745ea8e4a4b487a744cce62792e2749387cac28d121f4750ea5e9dd233f82ae45e848af54645445cad620a1246772921e22c78a743b926912167f250584ee912148b24e7f2b8292908b56cdc568851f5324489d50c957f0d)
(br 133
(k 9 17 0x98c5498a724f9414c57f2508ab24c12f42be2a95988c98c8af09f23d2ac91465150ec1272bd929251766bcb4588c117aaf82ce573170b18a8bb8c852a064a28a9c88f0bd92a3a818a8ad78afd164745e97ea2c953a17e294b99cc651d1722757f25a884083e90ef11928f98c5499c64132bf9ba8b1d28a4e91e5cc955e23c5791e2647112a615fcdc5e9255dd142f4bb3252af113e27d4647ae65a143450da3a8873289f2f4873889f0ca9921cab2560d2412b3196931888812763a3242760a4c56d4aafe320ee4f8dea3305733f0d70e3554fc5f8a521563398c889a965fcde3a2c49917227de22c51e0b19ca3c992aa965a10abf13f2d08123d465fce64a23c5897f373c448cb42c51e0aa995fa2c28d024c49914b98ab5e247abe2ad10bb5897e4fc5e973451625e8852d67f398f8af0852d50f3f296d11514e5374cafe3a2551527e2548757d2c8aac422a999b91541845c552abf988871a25ea8c17a8757d2c2bd7b051424e8ad15b3914757c5532345315eafe4b0d)
(br 140
(k 8 12 0xb141452a8c828af4a90f14642cfcaf52843cfd0f5884a90aa12e53ebb27e4288556878cfc2165282ccd3a2048f274ad13e5690d5da544a9371ae5da733b86a1562bf1622c54a2c53a1630f4a89d21e958682fd52751625fa0a9d0a925e1e953889d14e812a44a61e9513f8e84acf61e9cc350ac310a45d2a2549ecfc4292b179b89124a7d27e850ce28caa1232d8b8a9122a3102859fa5652123252b4928e2525255188f5f915899d44f6129fa14338a909333a167e20448a3e1295a9b2417e49aa4ea2fca34e82831557c4c9f56889a4c9f13e6ba1e9d42842c4c9fa769790a8fa8d4a2744594625c8b56c549c9395195aa504ed367e5062a879379ca1562d1)
(k 9 14 0x20a7721a8704e975053b886ad442a845e9a286a450e214b5538fc5e84aa6441ac54e1054b57a993b93711fa48a19fca44467ef11768e84acfd098fc350e4f0a4a8442976954383c52a68a64bd51afc68885255055884e96a956189564a3c96a1a12b2d2d6224363a12b2d3244350aa10bd86847cc57e2867ab5949114a494c360a9f1492e50f24a2865278838ad4a1869729f10d4cabd7612ab52924a4f14a94920498a4af1508a38ea5dcdd252561a990ce435764eac57e24a4ad449292b2d12a7892703125252a13a88f3c55a2256a4b422a71338bb28cab294ad25922128a89bd24f19690f22a87d265295252255e3311e2ad0e2b910f959398f84c4e2b521f0594c3448953458a2d4d5e5053b255ea6c7897289a2e2b44990561ae452aaa47e8ad188878ab4478998f18fafd1657d2429445d051e4cc5fcade2d18a842a92544e64ea84ad0a54793ad18e8930e2c30aac904aa2d3f2748561a8461ae48a8993a848a1f850a22450f78db50ad1948c312ab109cc3d87051514a830a6506bf0ea4293d5a8d151868a657f1d0955f86ba54d15885892a7161c7c17e855088728cbf5a8b90e21d4de2850b3f1770f82ca61aa9))))
(br 93
(br 92
(k 7 11 0x28c872c45187ea5c65438a32849f58c94859522bc4fd252b7ec142bd2626ca943946244a928cc1829d44092610919d3e712a50eb513e184a943840bf49b2c420c97995fa8733854cfcef27d46a513e528f14392b5886513f2b40819d022d50939a7d462c695a772d25a87216414b52a8b553e5a9f15220a597e9034edde671fa77c24f695)
(k 9 16 0x3bd4907d1956252c9492882a7cb10ce57a95fa4acef5262a2932384a841e8bf85936304b1778e235ca5182af328525ae57c5451a7a2164da64fda4c743be6691c245888b4d8cf2fdae1acbf57c9542811de3f52d67919206fd3bc8a9de2fe069b9892f21c264a14dafe3a27cbf26cfd13d4f99e21445ce6955fc644f84f96a811cd7eef84899041515a49f532a1142285329517a528634c8990ef27ab5262b4fd4650e652c216d094a9423bd821324f9f482a12a11fa84a54ce8157cdcab945b1895d8e2a16abf3bc9f8185fa6c4293b518a92b4649525696a429c50e2b50f27cef06750afd37038e85e9524c532609f4778fd92a2a829252fd053aa84525fa77936ad1237ea66142999da555e4945a9422a450bf52b610e22857e2a41959efd4a9649695e5fa1f2315a5090f0cf5096abf388bf43c4db3d2b2b6b8bd0714d9fa77a844182feaaf9389dead27e1cc88a1d7e2853e17e4fc0d3648dfa22b311475540dde9584ca45a9234ad2a256956784ca557e4650f24a8cb3c4650e2553e0faa31367ea559f31528a2cf4569323f662952928c942569314ac2d5e264b111621c54a54b19fc3c1f5463f52acf152418ad2d6929288aaa48bbf52abf24a4652516a52d2419e92956795f2315a38856afe4a1263dafc458f6cf4acadaef124a4a99e5f89f12abf3be0619e97a3277d8e2a09b9ed44978b50ea5a90aa9438a324ab6a1cbf4dc0e3a43c3c52aa90a987c8d0b6b8912a441616a104abc6462631585a64244a18a92378ab55e25e870855fa6c26e5e17f3b8e93b26e52ef0878794b4f899162ad17e58cdc589c432a55362142fec6958cc8e130d))
(br 129
(br 77
(k 7 11 0x339ac8e8713a8ce6f0de43858c3452bc49d2e4cf0f13a5a9724390d0674ec95628f037a8c4ba54b1a3898a2a254b186d1cae1bcef27cd6bd06f4a90e1e2ad15a2050b2516f24e4a95a89314552510e51873898bdc4d2b293c4439465892b0d339234542da6f4a93e77ca4388754a9df0d84b2448d1d2b91d17aa32d495a3a495928506792a3a9d35926bf)
(k 9 16 0x4797e67cc45f95567ca4429822853a34450b3cc94894b244c121a8521ab543c744f93b5f90d64c2417a910cf329429da296ab91a24accf3449da831507b64856867509ed9e28467d15a3298986713aa2b4468c545f913116bf688c92148799e379ed2b29048d46462548510a5f92b3b948bf256570d618b516a0cecfa2c446199f0d5c856a1a1d4a5688b55c96c19d86344678d1286525c99c2e4cfa0aaa9d898d10b96799d0e33d467b0e2898439d4a56897e0a2d12843ac359e8b8eaa428c5ea5309294b92589797f6b1ece623a8b24a3a89724c8b5888b5fcad8612691126c12529d1292749e4789d879ec9497a24ebe5f85695f92d1442ca4a21bc5eabe8f2530f266bf3292978a2e2605b13d4ec324ab911e45845a3cba54529454274f645cbc9e0e61ec8b1cc9e2eca61f1308323c9624a513c516b115548a3a6490d2e67e1f4dea3266bf9dadc678c913acf51832456b3e7729438479e3310ada29e2cf528b117e45422d7f1da4894cbd4ea113a6089dbc4c9588bd2c419c755fa74e213a57e532f0ea22d0a8708543a76b1116bf50c949590f2b2914e850c3c50a465295618a3274679942c67e608b14e97b25146a50a194a5572fd097c24b9a791d21b092e50e514b92228e91192a762608797c251d183134591310d988ad15b154365f090cf3dae6965144b95f33916284ad60860974fa0bac113acf488cf304928554ab24e7290854359228a91091284a9338a145a1d9f1d13d1424ad54ad15a64856afeab0d94887142bf8ec249292567a9491891256521ec878eae676ef))
(br 135
(br 149
(k 8 12 0x3c4d133c4a89b2a439adc2f4a52da9e0ab91425281cce2539ae5e0d67322d2a22c78838ce551869ad625244b95239ca45b9ac4b4e6a7136b982888a0a9d19c24cce4ba6c07b82ae4ce398cf45aa49289d358b91170d5889d1424953b291170d09d39ae60ab7acb0c15281948b52b4a57882759f0509d324b535a0b6d3884593ab7081344d682db64a22c730e65ebf4a92528699c389925ea5c0dea945b3d2a2a425c9382bf449add72d7126214b92759e0fa9d2e413d4e4953a2663eb46528b172735b84b57278c1515172344b9538b94983d99d510b69d67ca55313)
(k 9 14 0x8c8bd92a7a8292b6d094db5a24a894a2aa9a4905344fd92d648cc24789154752914b3d1e25643f60a7d94d25422c458cfc4e8ea52a7a1f447a9563498c82a485538a9214e32f25a8aac42a65305688b527482aa45ba843eac42c56e415528316e5493d2dca942a9c2d67a29ccf978855891f829c61a4b42a693192128a84b94e8523e335307bb08399527b7e90a16a972927338ca425d3647d2954838a5d152a49ea16330d4a8b50732a4f695037aa4fd9984b96c5b9fa738fc15733b13d86a124f44b9168717b6b8b943612950676197243612b14d92535c5461a5cc7450e925ca1b09a584aae4549df0d1fa778955c9e2584851e29550c64bbc29d8667d461b3d0675c854a548586ac677230bd2dca9978a79e82f4b72a6932f0bd30e93299991d08ba48af3049d77c96964b41ac7322da206b3ea5c454fa8ba4adc569295869219f297c961324b914ed1252b0b3cb613a78b4516a9025cc90e2cf4a94b7525278ab69319095214bd8c8bd1428527a16d7a9594972ef9d8478bd4e9722922b4a1ae9049594d1c326526b24a93085409724e825652992b55e4947124a4aa648539b3d3713))
(br 87
(k 9 16 0xfd2a446525285fa22b49549ec8a832539a4ccc5250d9ca2a788912849d318a520ca7549ee322443e64a1e2a9a49f4829259ea84957ecec3c4b97e9de27b45549090ada2aa4678a733ef6fd3bd163c4a93f45f92a8c9de33dfb6313a284d19292a5c9fa524952e5524f4bf17e5977cce761925e99ea30d649afc679327e89384a553633d252e433de2951724aaa417b45929452e65aefa5c8c1ce6684a2a78856b447895abd459093c5151a25c95a526c3339d8ad2528cd8456d2c56a2c2963294a0a224b93465a4a52d788d18a9ed521933b09dd54458bd3dd1cc9b0ccd1515a6494722aad32667090f62e522569934b778454ea9909948865454f156af4a5891519322751556b3c5a92596840d262a2b52578b25371319e8a85cc445c9a32d10568c55524ed150c93448e989395ccce3212f334549d9051933b2732510260c56674909d204b98c9292062b3f27233ec7177ebec4ee2a5151d969371a2a4cb43450e4ac96b20d1193199b864d4d4992c543463a6b8929e27d64cb62628b2d21a788648c978c56b3310ca5c9462050d2757f1d9f94928b314645142fe726b99255a4c9423e62a291189964568d74093a495824dd926f17a68992326b222a4b46530af492b26260c2bd1155ed1c1d5325e93b39132d724ac95fd8412ebda38a3416726bae6660e65e860972aa9ae6495692262bd0659cb04c977c943e8ca2f51713b499292a22692a75a22f46897a7b13ec15ccb4688c910ed1569820fac1132d139818c8eb066ed109cd4e76a2c9502344112c9518308ed5a1cc328e6c94ccc61b15089b465a27cc91925e9ec64a6421e2aad98bc6970b)
(br 81
(k 8 14 0x2330917e464a9678b923e5f9293c59f190b98f99efd99cec193095f90d2134967a6c4b5ae2fe12192bf0f1a4b3d36067bc65ad7474b9548a726284a5452a3b252e5fa0eab977d2c3bcbf4d85e89b64a3c425f2bf9d89797e1e3150cfa49a3294b55205c9be52b08bf78d24b3aaf178ccee663244b6de35e66bf0a9689334252d40896a6d3acf05ccc5253782dccf4ec94b94895aefa5c4c5e90d648fd464d15285e953331d45ea4452ce420b4f999fa9f5cbec47883495a21e2d117e77a6e6234430693454363a0a5d0583254c4f1192326972d056af4c9479552b57e3044793abd77cce2624a4960a4fd7a2c4bd488eb331223acb496a4a43a62233333c69e9f1494ee5a23c8324ad14e8750ea9f6093b9fce44b45aa7e969fc75730b)
(k 9 17 0x294fb1222165396e78b454b3b040a1b1d85a1c5fb5c389fa4650d47d523c4a50e23c64a9d5b871254fd13ab795b0c479a2778fd3bd9e16f1f4bc8f3bc5bb44cf9d91984827a44ad2a43449eb716e42d7a8f05b9f5060cf0b2de563c494a2e42ca92de927d56afc568b12dc8760bbe260d1479535f99e9d10689a949504e9d57e4710a7889d9c9c420452d24aaa73253e85559e1e29c9bcbf33e4a9d38878c9443c7d2f2fd422452b4abf49782e96b3f47c9e20a892843aa54de4a54512b4296a6710a830718c9a2755f833d244acce488ea710ea48a559ea92528287d0d15893f82a95062c48c9a3054891324a9d1a2a93aadd864f49547c13a71618655bcbc1c5865b81c692c3979bc14271438a13f52acf071508bd33d3a33c8aa32444aac64e2c35489313a5492950b0dfa2648c8992f64a9d858215e2a91e29924a9d5bafdaf33082ae4e22555247dfa23f052c56e2a4b71fb1f4582f5fad716e7eb0c7e8b10fb055bae6564649589d9cbf421cb125433983057eae5f6182b9858d74241423e9cd8268d142b495849ae9d10b6ba130d09d8296a25648cb41f57b254156e495051deb560ae6963242a44b4c164c2cb73ea3c648a92dcfa48cbc21522568915e8488fb2964bbc4a97a255fa5b8ad2f425652c977c243892b345527ea16d708925e8f9c4549f4ba3f4a913a714a8952c49d09ea91629c92f255aefd1053a962b7458fd14592ac494a544156e7ec7e56c306ba1dfa77894974b15b8b72c5391fa85b5d2b0872c5fa44d2b5baf64a3f43465ab72569d216256677e8831f56ebd8286baa4ef5a92b122959868f4aae66697)))))))
(br 134
(br 91
(br 117
(k 8 12 0x829429f17a5cd3c548b9489164650b3f24abf15f95a6e2c49ca4a22c2fa4e57059f93f4ad375fc0c4f83de4a90af4163398ca422b4912864ad3a7937287214767e1428528e9f88b9ca87491398ca3b3715a4c93a21543255fc2c1d4ad2446fa78911e288ab51e2743c512548f14c83ec948550c74888f7509d43e912d713a4291e45ab57f13276948a729e71908415ee7110a489053e88550a9cb9958f7414ad0711f48990922bd069a9c349c50a5fcfab112b82ae6722c4f7105538a72e5ef2b474224b694e851f60b21a19210711f53a4c8f12f522508913c573051124c9212f4ad3883eda522508a15cbde4b0f)
(k 9 14 0x1624bcb1a9853a167a415730f21e7b94b2770f0852c6771f84851bc45489cbc50a1e305449234b1230f6bb4c4e98e35e7e698428fab109329e7e4593b0510a2db2f3893d2c54e264b1244388ee9d82b5c2764a2c672b98781a6912864b1d0d12c4a192951464a14c4ea5153982ae5ef2b08ba58bf7b877c8426d5626d32f78e809f39d0c9cd3e4a4e41d4b1a79ce56f75c84ec85af0b2764ed464adee2fc5fd449797ef70ef5189909d9290aa15fc75364ed370ea42a3a32643431421f49d9367564cbe12154588a35e93b4ec9426e724493b4e894a4a9ccecfb0509b5184dcbc979432b7b92b1a33b829d5724fc20b254a51d9fd6c3a92222d9337097c14bf549621d48550875a8842a4c17e0a979f8b10e2c9459115543aa525ca849fa8a4e57288c153b2b61c0c324d790a2a32612474d732435d0a1ae48c953af1455090c98aa1297a584e9175f01f6beaba2d26bf2862b51d27645b26ae544c9a3bbc2e52610aa14d93a136c98491515b6928ab4b25172f818489093c55b571235f09192d3c8a897a5c7c142989f62a116ad84cbda60855fcc4244bfa5ca49ac7c14752ceb559494598c44398752b491a584b9e34f4794515a8ed2e3e2567340cf1099284ea56d2d7f257b8424d342cf43a90b1d484216d33522a292b128469916d1ae8a1116d1b4cbc78858a6cb9a4a4250ed250d47a8849a441cd2212cb94bbdc279493984db0cb94ba74244b13466a8ba5c961f13))
(br 136
(k 9 15 0x6984da763a579ae6504ad52c37dc148e9ae61891bbca5c2d5e35d7609b38c7495c4c51b5da6b51726193f6b93f52c912e49fb5c22cb59e94ba8c745d88b172b55488b2bd37459194b136af898a314b8eabcbb31e1610e4e95b1d35d1369bc48e861cbc61aa46795e4f8ce47856b3e5e9b7d9252e42b55e5c96b310ad2658e52c9b5fc761613654afc98b3c859522e44ed16aa83244429725483391f374c56b1d1526885450a9b2a59e26ecf69ab626f71ee288ca34d6a25e77b1c27e42c2c9fa5eef56955215521c445bbc38b4d6a8717e1325f428bf2755b3bcea25e7bab49d928d33bd6a9b8e8931eea92569b105548851d44accf054db443d9562d49d7792f4ad52cf16267b4e2642c67a744ec14549de4da544bd130f763a3ca3aa833a6e0a751763dceab55c848882a74cf4f4bc48848a568533aa5870317616a82ca55229e2a55ed1075a3952bf34e262731934e2e2d40ca852567f2128a34d6a9fcc42bcbb13abfa1c96162d4b122ca1a743c50554a333f34c9f8bf58869a753ead0ce50e7e688672a57e9917e4658669a3e5613f85875494a5a55362d47527e9554afc274a93a89928a9d3294542b444ea322868324552c313a5596228cab5ab4e3eeb)
(br 86
(br 151
(k 8 14 0xa19a7031a667bdc7b829298d0ce2872624c64a9b142ef81c746989b34c3eb3c0cf8a9f5425a5a248ca44d9a731819351166885b67aa45e99e22c9d68a6c67b4e1f130912c5760fab1698a92273587b5c050c553654c4e1e7babc989425fa1e8190f898bd2ec2bd92638c931e062d42f995769b1466385aa1d7671a18a4a8cc712aaf0e258aee32122116c933d4258c0dde2444793650b3c50b244890a45ac5a709)
(br 161
(k 9 13 0xa797e7b0311e4f99ef70a34d8a32ec2eea30f175338a324477a16a21df3d9fc0d0f1d17a43848af4ab1568f6988f1526899e6734e1e091699527b05ea44ee43d2c92842afe630b10f688429e27723d7a1428567a6dee0cfa8c745f99f310a32150e154a9274853e9232981c4c2c4b62fc4dd2d46638f71235e992a38985589b4f962851561dd6291698324e234d4248ca45fc760610f17e46b12fc9f97e81a1e875dc24a59768782567a25696f103aa5697099188eafca32548ed2c928552441ed326198bde16262610c29b252a91530f0a124696324c3090d63da161f487262929ee96194929f536f189abc4944ca4a65859254c442d0aab2c62644d2525478962658f8992c65621cb15d841a4a8f122772ac42ac485a3e92a569f0fa13ce247cca5795255c4d5ee654288ea3e78a32552146548a1da20eaf72c48faada628c78abc1855e18471519224c50b251232b10e4192a42939488852454578c7d7aeb)
(k 9 15 0x10b1ef2b1ee9d85d91651a1c43bde16071a7868aa50bada1c8785f1c69e9b3be071d1f64645a830afca38acc47b8c251c7616af0b19d94b8ba1e958af34e16d703893248cfd0e10b3f5889fa3e873dc42ac4514ea4c8654388558cdc4fd372ff1f4388522d6210e65465ee519c41233f4dd0e5188ca6b2b7b828cfb1958a0da247c7bcd40ce45ac4a38fc2d7a22b0b47c53e168fa568311585953375f8f72ac51848c7deebd12225c9f42ac5a6eb10343867c0c48c3e266b9d643cc619c8b1512be96649e29523ea32c4578c9789d653c8f81a1f1317a4c5f681a5651c146a2a2af45450acf89bdd362266ba2c489a264942af09fa895e5d939688612857eeb29e28cbf8e94b1519bafdd703226544917591d2bd8e272eb29731688af0c250bad7ef785891b5d0f40c14752d16c98789db3e0713778eb156914c4f10a1579ae2469db25e22f5d6a31164890343d7a28531276f16499f1311d4d848af44db3e2623e97083689429f2add6f70912627d8988543cf16bac5a725)))
(br 81
(k 9 16 0x8e9af4b19f3b172fb1624d4b15c87ba15a22bd7a0835ed3da6eb14b4d87b6ba762642450ad12e458b4c4d4e224438972754d8811f4911233b69af5d71f05aa1e3a75867d0c2d63aa90672769e5fa6e770307ba3ce277899324b58e898b249091598af44c512b517a8316a5ebbd5e11568a64a787d20da2b10d338ad41c4838b8811c48353e421d49120c34d3e718faf5d6274b51d468a328faf5730b0bd7590309d81ae4d744c689555ebac4753b8188f1eecf898bd23c9f75d0ce257cbf53c5f83255f4b2a303a7c8c454328a2bd33c91a38bf33e3a2429522caf64c4c48c5ea76967b848af5d71f4d92319e15f478ac4c47627037783255f3b35ceb1366b9d71f0d778c8c5e9931369875b44b918e1155788545536a15f9a299172b10f745475a6321a3851dd751aa832abcb915e10241abe9e34e3e2057eeb9caf422d36194a111250c855ec985c944884a8e309648c98e9ae232d709b8e9af21136324cf3897e324bba191d35c1d52ac91423aaee3212a16a8738b244a962d769c26462bcd30d36b8d364c2626324bb17264bddf653c6499f13109488cf8e992244875dd0c3894e5c88b89aa417b47212cf3a9228e9095dbbc1d68e9c8f78e8a19df095d889a2c1d52b0964a6e072f)
(k 9 16 0xfb42c82882ce551619353bc275629b89c3c5e885589720e28525430d0ab11864157a68a444aae6a2136bd07d4d986b14591320a58a16b9089d7d3719f4fa8b0c1446558a6d3b031052557224c90a1ec34ebac3bc9b899f6758d12f4c985abc899d64aceba18d1226cf13ab11472930f24626bd048944ea0a2d13c4b14eae536136b1162c734424626bd28a0eb55a885e8f42f5224e945059cae616f70cf4e89585187c4caf1ee82a457a24448a5592d3226344bb758344bf7bc4c5db5c192652fe62688bf34451cea184d16b976650ea51576a10ea3287d2ab26422fcd17babc5783e9230523e579957a2429d15ea15f8bf23ca589121672f768bae1621ea58fb90abc484cad722a87a0615ec944c4c2748b898649772157afdde44d030bf42bacc71e250aec2461e758bf33d0f154a99f6675d98f5117e48c85a1f574388723e87c1435d0abf2569a58a2c89a1e42d2321f13358bb18430c5478a2a30c4d233ed7e4aabc19616042afd430b12313a38c727cbf33e56344a3c4e1e8ebdd36424f731c84923030652d612bb0fb25481a1f1335ec22d4af35e4221f1320aaf35da2a9033b5c1bda233917138791322c346269899e0644cc70ea3296a4aaec649225dc0e120ca5a92b4321243cc98ac4c64976fb579310bf033edee9b12e639761931304858e7b2ecfa4dc7433cea48845a54b56489107db4a6d770981bbe5e99)))))
(br 104
(br 146
(br 133
(k 9 16 0x10f28c5fa26608a551abc5197eeb1ee4cc5556999a2ef714669ced4a21e1ce66132559ca2b4f5784c86543ab4039a7ce49cced464ed0ea5758588a7ccd3b51a9451a0a5fabc2768ba95462657eeba9a3c58850b5d7e1aeb16985897f318187309cc0d4a8f7b85295a8f3dc22a8b21532bf759530bf9c97ac11eead2728aa3d5f3723a0a13a95a870cebf7588f91e5fbac43d5ad71d647dae8991f43e0a43a9516022e970f6bc148fc4d22ab11e0de32a3d464e521578f71ee95a949113256abe260de294913ba64a30d627dee2449f519cc4868e87a145fa1f037592d43d39484ad6b881afc26606a38ea743a91f146af22a9692b9088728cb19ca3d4a10e909eea51323dd4a7509932821d1752932655188ba94992bdee91139439622bdeead9889923cad1824c95b4b206a313abf8eb1c7b84b4f747a958e43ceb27d8220a49b045ea3d5e304818e658a3d3a2440aa8f4193ea5058ccd034e5064fa7546b9)
(k 9 14 0x9090ed74749090eeb1434889b528a1a6d3219c4cd4a8b5bc4c1aed3999d61aed38a88e8a34755e296a36b86b21c27daea375b4e2e26c1cd3242b4c6984890ad35294328c8b2bc35d4752b4e96f11d65796e4acd769c544e9e2274af5a66a22d6e4bc4eabda73389be4242295e2d769850d3b52bc62e9583992eb71224d8639732b5b852d6ea529618eb799a16b2c31324296e69b5e1e14ad32bc3c5a72d1e25c891558cf95ccc2aca1bc5366994325c8534d820e6912964baac4bae4f15bc3e27052221eca7ade1e445a61a71122331918c121eb795834e8e1a74556c4434c9925ea1dbd3a1332b94852a3d730f7589b52c4b8af4a457cd6969d2528bbc451536758319ec9b5782dd424c93a755f87352c3d94639a6d9f4713669941a28b7949e226d7e1368567cac3393534cf64d6de1326709ba58d326d0a7b2de525c8992dde30f89bdc51a3a1e232a1ca319f134889128c3d97a44d2658a75721229da642fd3a48aadd61547526ea7a5e852f6ad88595d7c4c95a5190b4314a3c50a56abe8b0ea6392220a754788ea954643d0a0d651c751356d44569624451d5f8ad0a31d51a744acce4acf64ae5e4797ef74d8bf3dc9793f9da94b913b9c85d414b12fe5687b0c0ae5ccbc55afe562e44595733116a787c4c2ae1e25e912e93b5197f1d5b8ab4741565f43e269109935885439629b10a21ca713d0f1e2639bd3231d5a1571311658ced6e4149da1cf747a95a703))
(br 136
(k 9 15 0x21669a644b946b91ae2add6ad2168e9196190b40dd69d07bc4d035b835d324e90356c4c75c7da7450d395a06858a97d82c51e7d1ae710a3859955b1511f75a3a17f0b9890308b569525ca1c6395e0e2fb42dd6156eb81afc23df6988b975bdeaa04cb4dd71f0a0aa48b274d3818b70b732ab5ef1311357916569723dcbf4e8bf21d52fba29d4819a67b8276ca43ccc25621d5b659ba530317e6795af716e4d84ec0c32bdd5b45898fb0c77d8a9252b781cac7d9193edee832568cc3d860bad06568f227534a444d3613afb5491f69d144e50fa9c65d63ac8b04be27454dd62d31a70b6ba145ca26172fb3adee4ac3dcd7a9a0c51ae4579624c5ef3714b28d5f138591317225aa299e26eb12d28df685b1c08728a14be44c21ca337459134ec0c2f9730f051b3e82232b692f47c81cdd1e752b50f28bdd36067d04cf1321e3ae7e958a38c92d89c2c4196220d46fb0ea8785c95e47bed1341bdd52157131134598e51c2c4be27030b985a3e89bdd6e0eb7bc64274ab31cd658cac7b94f1f2067bcdc968af9b9333dd03a2c4da6a50548fa2a4eafb09b304e64b8aacfd2d54cad7212e548a916e8b5285496f0343c54b1d0b2b6182de1e215a72b6b8d30ea2fccf95ccc2a460adcd395c0e2705)
(k 9 16 0x75923031f64147cc555e7b88f10b13878852460663a6c4a5f61f695a1f3b44e0aa91158789ed15158990f7b89b03d9ec4e064acd727a4f6531382b4c4163e3ee3245445c143e6668aa07478988ac4d038e84d66634e2b13227056b88fbe5031d63ad0613ea55c8a99e28313f52ae6b6274852948e9c43dd4ab9a781bd4af123a7114a32ae63f0b09d579174551913e41a3285759195c88aaa431cb9988839dc2c4186720c655cc654afb9ca8c26eeb8fa2e7b878bac6b8f73c5d72b8791581851963157d86528c98ac51d85835c47bad630b262579d6fb2b6418871d66e10e52cddd6f78c83c63a8cc3c488ce6395e5183acf141a8c2bd062753775bde330b23b03145789297b84ecd61e2530302ba6e52f767894bdc52bc55f13a19132270f1d68992b44d3715232f7094cce268cbec34e2a31e3a276270397ab44ccd70b94b8b963cac489292ac42bc5aed3828489524ba332b7b8474d769d0c7bc6441586414ab6b9055ccae1e4145154a415872118e54a622c4bf29b0561c5418e5c9765e5fc76060be4fd8f2147c242d34fe9a2c6731918e7b84297c8310334cc7a6ac4a31324669af752cc431d471d13f47d46091a7c65eeb91052e61e11682aada6d785855b4cf71e2819eebf12223a9aa5a91558912428578c3c698518654587d69c55f22c3152e61e0fa4543ec15221f49132ca433ae6072f89adc87a2644e0630d13828619d695c3c87c4c244ad43e26f72564cc245025c9570f89c166a048b0e3f050b995c3c48505619730310a2147d8aa0a2525ccbe0651535257297b87d2443aaacb987c4d6e40c11e94bdd1f87bac8a89aa2b2f22b0f7c9454d5ee25e87a460b13698eb44c568a13ac748ea6289c544ad7289c1616c1)))
(br 119
(br 129
(k 9 15 0x58a43250bb2de422252f7e863aee4a1a6c78885d98e518c95bc8497c5497bf491848532c9458bb69c94458b169c45373118e31cb529662030b4c8963a945197e9d92826e525189d2ad7efd10e5189da6d7f255092910ec70a5065a8a1d8ea315663afc4795663cf55b1d13d8e91547450c856e28f314a498a7b21608bb17633d933104ca44bb98c551d9782566f294bc97cf45296a4dd291b4fa28ec74acc62309073558a19489d2ac48ca55a4841234755cc41569121cbf5095b29608ad15b1504dadd424555b4512a2fc9b50845afc4ca6d924555b299782747b67a52ad12b31888d327455b04305236126cbf0ab6789d5fc7415665225830f129999261228f0d348aac0f66748a759ead1365689da969107d45afc39a6cad94b264b131822465e7e90f06560c4e5251c438932ecea0ea329ecbb67cbc19d0e67c8c14689a6eaa4a8cb29888b71564bd133a87b216a33296b11028943494c54a0ce4ecbca332bf63ab9)
(br 133
(k 8 14 0x63cc4b90af28cc72ee121226bc551d9cab426d7e4ba1e2329d51819642a52c4ad14658c658e31c8ca3aa35cadc44e2a454bb43e1244c9a8a4ccc5890f378a9458fc255a2bc872fc439948498e1928f31d5e890bfa2a2a7d98899a3ea344d72c123a31e4614ac71f44b58e9515e558a52558f3f9891d44d0f8c891c3c29697898a9518bb4acb573111926b8244ad89d2d4644d1507d64c84194bf325322f54619289132a3922649958256d2d5e226a315a2626551abc6b8d7458652428f2b55ec910e5187b3256113a2057aa3142ad57afc1cd46648652fc438655197f3957b066616264b5e1e2bc60ac4bf0994a9467312a58860abd7e51a0576324ad2729081f53321648b11772d1772152cec4b4bb2bcc94a890932af4e4c9448c95f8bb32537311465fc758f25)
(k 9 16 0x4f5192b42fd4256972c115af926e2b69235e7a474408e70935e3229432a7a8ca5572fd1722e6870f111988952967a1af4b9289da9426d471d12a51b5c5d84aced5e23256b3ca521ca38e8255773310e2ed2b3b15a147612b64a9ed2daf177e8fd304888891f4649766560cc4448c94acf412abb01cd02bb4acedfb1914b94956ad12f6b87b1ae39aae862ac7309f325fa51a6c255fad7156ada5856ac4224b5569fa959dc7e122128f12d5d92d4851d35d574309ea1d8225447cbb4acf48fa7a8cac5fb3b87b4c4c672928c12b4509af258a8c1878d326256b1e2208b56942bf1113ecf49e91952cec528c78ccc46982b6c69b63829632c7518af1cc9d132c75fc744652228caf4f8c728e3a50c9dcf61eb97ec8c608d3888d715e69b264a1a72f056b054645856d2d5e1374735da7258a864d853d2dc196c2c10c1276274f6d30c9b0a2cca474c944c944953a24a5d94ab66623aad0ca4555ac1878b9296a30b58fa52ad07b52d5e12943956a1225a64f4b98788f2ad295682acca5fa8448a1e892e4adabb042f4991d68e569ae1ec569ae4f5928b1ae64a5e66244c92b456d144a95b2969cbc949322e55e262912b69615689252ad69c4613130c77e8fd31d1f8aa2212b25444fd28c51aec8c92d88b1d4a18250c9492a6e91ab463a529bcc4272ad12afd9dc640fabb90a4a28c3eb04ad9c85fd15fb1717648d5a1d4a52d49598c455e14b4fa7212b4f5dbf45da7212a9127c97aedfb1914a4a92f5d81d58e8717695176a396c457212290894b062aa32422b4c992a22af22a5c9470a92155594ab494b265e19f192fcad0c117abf51d1ca58e64295ec992cce26fb)))
(br 107
(br 126
(k 8 13 0xaf12f4294a2760a122509e33b051d84e2584ad489422b5e34b92b4c5293310254ccf4ececb9978872544a4b95dcbc5589d2ae66d392c3c4893a25e9d4b87b2dd1625445a84a1a5e71116b7998a34bd431113c5175320aab14997a0b5b0654a8f1828f113a78add473b27e4f5258b90512e9513a78902a3a4d2da71f06f2fd7627d2f6985bafc9512a828712557f3f20a97a5c263459785292319829314ab4e3e1e2ad2941c502496532f071929490fb293c4bb50c141ed562747325c67a993d50505286521ede2950a51765e17a9125c1ece64b81c9ede29d828931e25d9ed2ab987cac116699c64a5d8972ed7247c48c9425e973126ebb176b94a92b2842857669c944b97657ae60a4dcaf1424caed7f0b)
(k 9 14 0x12b2569b0a94a97226e4a2c6331109b928951372546576ad08b9da4a495d64844ea432589adc1e2eb28cb78f84a95abb34c5b9d71f88833cce78aec8a895ccceb9eaa48889598832ade3c5769928e4ad38b8ad2dc1429594854a562213aa15b8ab274f156cae1e3ac8795ead19e5f92f568bf3c50f078a757eeba19c4b0a7a4c842a262227464bc55aa91322429992a22d309d4a65e2fd4608b2862b2f6982f4e64e8a11f6532f09d4489d2b47d45afdd613aa12b61eb789be4918d38f871252d38988519e9d2e6322ec9893191a6c5a92a1f3139e89489539ad662d34c889cd44ec645e9162f652d314647e962be260ee43c4c55c7dd60573dca48fa26ab69852e47295dd0d5a3acbb26c5a95ad388842bac2ada71f042bad7e215358785e93a56a2c1ccea8a89d42bae5f135bc242530f4d8256bb87a6e4a4a443d033d495a604b52a92c3e569b464d38880a527e72b975c651f26a8c9a713518a3121a59e28c8f144b4c1131f4bda628ebf292122b927cbdd71314228450aac75a261de569d3c64a44c3b8f639cac89a4a52d390f67395a75730f5bc140bd256c2a7bad0f8b85fccd0f95852a8a812ac1f57e9da48771c4a10bb528afa2a04ab17e9d9084aaec264ce75afcb98883797ebb0de266675fa2cd30fa45abc4252e4589c89c99dd68b5f8952c5a6ab092bad7e9d56856aac09e7192a744953a123055cc3c2753e243258782a5568b2322164a9d5fbac2c4a9264a6a84e62431f24a82c3d5625a82a42416731920a58a43254eb4d6f0b))
(br 125
(br 126
(k 9 14 0x28cb133c15e06bd2924aaae978952c66ebb19e4cb1c5689128e3240d9e033a050e519632512a58cac4a86f58ab58e40ca3206465eecf0674be6ebb15a48d7623f495195d2b52b7b8ad58833a5b2b2ed2ac798a9425f19409194895a0914ac5448c659e6088cce460ab58e45c328eb190c751c559242d1724a8a8918b8651d622ad1052fe2a0eac98ba868a2fcf709563c4463c64639335fc5662af048d2cc73de3e2c458cc4256c79f95e950678195ea18a8b129448a5695888914c4275299fabc8fa5e4c67ef71620fb394ad3a4ad4a23d2b4ab1e32c323e4dd3f88851cfc9fcee3245d1122e8fc1482c6491a3e17d03888f70f7339473f8cd55221ee51c944662233d0248c1451ac422e5c6234f8294f498f74158658a744141958ef7276a333a96721f488a2457a6c48e16888af28e2e4451747e0b4f26698c653e2c40cf4f99a7f050ce9540c528a58284ea3d62c717a244e6295063e84f9cc5ea5d0209cc151f1711f19a7a62f79586510e58c950529e21c8133a541bcca28c43cbd0533a9576b9)
(k 9 16 0xb975c1451cc9999477bc4c3acb982c0c64a72081ca593130949c57a12b2964bae4a4e42f4ca44c9572a3115758318aa948cf7b92981c9626ad2468f9720e2519631556851b24bb4c4146bb90c14324ad758c92b607139785dbac508a9c7d1657898a2cafafc54b7867275264dd2f48d767bc0c23e57a8c7ba3d7a678a317eeb3de8e2bcf733d5a45445873a8bac0ae39d165f0307390a2aaf64c4e4a44c5da544a8f7afcc43e68e95977250f72bd8ead25a4b65617c9f23e06b988a6c5685789eb25d71741448881ca593132e40b581c4e52ad97841a945da5467857b3d3a63ab4528bb5a9411370520b2bb691f48d3f13f19e5f0308f4acaeaab988aa42c4a56393126e98abd5a5c856890c5662af0819cae58204d95ead15e9f9ee96a558f31051cc54f9fa56b9888bb31cf708f27d467b9764b5213dc28d0525496ac52147ced8ea5096a7258b1d1e6094913f335188ba568f7bae45d99213260ce415642c94489da8a75274bb0fac95f8bf45d35568952fca33dd214dabc4ccf747899a3cf7a388f13347a25823dd7e2fc3dd1ebd5688f28c998ad8aabd931392c2c489628aa4214b21638c72c463a94af998294b112335a399333149a3bde2613ebf2e448b25d6226113ae9d5734712d5caec3acca4fe52c927e4feaa6485f9ee8ad1c90a2ac9898c975c946493a2958e2769d27c4389d99d8ea55cce54631c92a2aaf4c41224ecbe667bc4c589762c49d2ad7eeb568f70a94aaca4e60a28c4b8914ad525da565a12a8ba3deeb917252858946a51565c98e95968ad09563a943aae5ef3144c2ad5a2c6564ad8627eb95dbae2319))
(br 137
(br 92
(k 8 11 0x40c91216579d6292f18794910b4b9e32b7b843d3a7ba6e0625b0b3dd03057c2e667bd1d472503dc414f69599d52cf81c44a5a122a49287d82a5e1e09f2f12533c3e060ea9b7b8f72072b24a78c3ca310f92a5c87a5e4cceb43cf72a27bc0e4a915eadc4961e43c4756a8f81933156eb43c57a1e97c24414b5478a11269d2d61f039a844c752b8584bccc4891eeb0ea95bdc3a9254d505093959127597c0c2791d4d44ec141ec9e44c96062247d4bc3d6ec1)
(k 9 14 0x42a6c8493a7d137032529890610a7b64bdc2a49d3e8754491d0ce23e127bb250aeb12b7584ca845195f157c8f94d61233c22c264859499c9d50c745496e4a546c981cbc5b85b88585a3c75aac0a3a2bdd6e859f6622bc50d5621535649c48e9930b0857595529642d15153eadd42c10414f1459eea94291d5a9550eb0cf0354cad2a1d4852d44da16959882a2852a49d95cccf78cc44859f24d5d6163494d5ee2de061f4af0f942d7a4cbac4a9350fb215153af722a42e661f321217155784eaf433aad053e5d630455a84a5be414361bec84304a139d25ee75a390b045a7412d3a7d5b95709dad99d37031422af034153a5e932eb05ba74854d8c12148596e9d3e89b0995b9367d1361cc9b3aa868a14b38a74c107d3aa86522529b78bde561f4759f215e399d4857b851a6c55ade06136f978a849985253685d141c4a15bd2dee788eb4d444951266a5aa2f1388752ad42b7112444e23dca350a6e069d8e860bacaf1462855e23dd70b13626d460fab74587d60c0d93250b72230b3e878af546116a9049a2d6e444f1549f6063c45ec64a497b0b116b72a5ee10a8722c18d061d48b5b911495329d0c65488718d622a53222ca90c6855ba3c5b97a495323e48519c92a2d0ef1033a0d3a4d4874290b2dd16ab7591908f30a2a78c2c78aa55ead))
(k 7 11 0x48d0b3dc08763c8d2b7e8c70a97ba6e171d098bf6463251d4445ea8c7b9e28aab616af1232bdfa23b1111d4e956fd48deec309d13b0b5b82ed2b237e863c8c2ee870b56c24568b72b51109588c7d2b7b91128664a8c3e91d3250a4753ab72722149d99a7e4fc78ce6da27442aae8211f4f16f378aab616eb)))))))))
(br 94
(br 134
(br 91
(br 132
(k 8 15 0x4eafc4e9324f9ac52cf274c3c3a61e8b1271734b35a5c8a93b17e9bab8911d4c9a588ad1e4ea3202648c911f568ad64a5e9635d013248fa5c64a8e4e4d5250f28587892ca42b4c9a797e87cd5ef130ae1e4a38f897a3e97359130ad6888f17d1347d2f48d2deed3040bdc850e67ba4424b0197a4651b49352871d1ee74d1c5f9d33b8c94b4ecad1ee53c741227d2e4ad11e4dd3e7792e7610ab9244f64dd134588f112ef15a5f55d1c29cf645b5cf2204a28a7929f4458f2ad64c0c4dd7e23b3f4dcf22b415a79a3afe262149123a6b9bc90a7c4090a48afe0e44c52e4af726a4c50a14f4b929e61eeb)
(br 104
(k 8 14 0x1be0241a8c2b869cbcd64163e7ba5c42c82b4de22fc97a4b0528e0640d05125829ef2b14b4bc21c16b611f2b7b96c17d257ba0b0b1039797e58496c960aab9391540c92a6af71ef2d2062ae4e4b55187c1447e8a21672f189a4424f013c6461015fa8e160b691214244bf0b7b8e93dc37a8c49d0a9b91d9288524b1d80afe0640d0f10af110f78a2c40546244ad4b90587cb40ea972fa1e244755fbde269b1032072f20669c4c8792581894c95a705136f74888113e1e63e91519050f3254b889a5c4fe02a313653c3c2188353c0c3590151b4ca5a068989795a16f742ae44f9054c896afc794152226c89a0a9187810242a9e270f4589b29c3c97e9114e29e1e3797e8b8192f24a96c4c93c1482a7da6d7)
(br 146
(k 9 13 0x1ee69a1412cc953a2c56a420ae8b3dd02970bf418eaa321e819ee0e72740d3a1ee90a2480a6251101749ee814b8a8a431317f3145864a025123a4760264a04779c5469b09943c53c0cd342841ce2852053a43cd321e5fc0d16d70fa448892b4f2265074287d10f29a26420de414f787a2c29c9f28e0e853887d10a710bf8ea242253a42a66021d4d740442a9e5f07d828f27bc3c8e88b275ae13602bf40bac14ef7408799884bcb4839e4204792989d1cc164226c229024acfa970d23dc39a072f44a7482a1602b91d63ad0b9890f27cef228ea34c879a681ae527116959a6819e65e25a87bbc43eb7038989b13e779c440ceab922a144ea7d5192328d2707d2b92785c0c5691240cfaeb5f87122c8790a15e5a7d21e0abadc3dd68194e0a26c9585f85d3c5154b5465653cbf8585f4bc1e53fa8cae071d20628b1d95a16105214b72b42d33271514e69e4754353e1e2fe4e15c1aa4e42a6656eb0a24c9453ec4dee91)
(k 9 13 0x25a970d680a8cf7039cadee52d033de261ef2b20a414e70b93a4448a5a4592721493c2d137b8c94048a9345f9df0b0bf3beae939ef1351a6c4ad0b93895a2e06d70d70be85202489af059f885a0f213dd3e15a6ba3a650fa48c144063a90a62855fbaca8a4278871988f71ee4e61ef189878c747bc4d2234d0b6b90b242829214e5ef0f1231306f9da17077587bc2c8790f44d1624f0b44dee3bd2344d469b12b42ce645b5c1968a22cf14b4569e62a3c5312250a15545242d72460aeb4c89722a41672a310a44ceb518a31ee9740d840b99fc2cd321e4f89f6bbae0a2e482a1e3abad137bc847790b75cc41a72f1a7137c885a8d0f7797110ba5ce4939274b5d7618288c95ca6a73274a52f0e675a27617ba44fb4f14620cc945895bdc3c8e63dc0ca32264ed130f22dd3e1e404838192b7ba15720959cd3a4f47ea0b2b45c3c3c8399ed3a4f50f45c0dae20e44a744d61e8b22657d3f53e564f52b242989e34f87837c3c9f83a15d6a7))))
(br 126
(br 132
(k 9 14 0x40442ab29a92b0f05dc3c4b5224dbde6a4050f2ec9492f969850220491648c90ca588814aaed0110a2ed2b0f2b264c7e760c997c1c7b8955d9921025da55ae80c5c58895489012c4de2ed0135d02245931fa5b4c52cbb3dc28cf7b197664ca66e28e760e759193290afac8a35d8912c4ada93017bcd64e1626f1623784adc502bb0513782bed32540c043a90248b265efb2c62beae8785389badc3d0a091ad9ec42a6c4ec9b4296c7307580abc4f8b14d88727caf4ab4ede25f0155c4bcd64ee3ed312a4d88badc3d2e43caf1332f3a44d55a4d6026b12f42946cf9389507958922ad3244bab65fc0434d2225d5a2b50151858522952e2b9839014cc7c8393e80992a7a584c922ad1314065e890835890a14512154854c9254d54540ba44493213287136e9171a2936a34099430935408589d439984ada9eb0a065a8c86105f2bec28132a557723)
(br 97
(k 8 14 0x819c441ce2614592757a545792b20e81d651633c830ca972be46991625c81628fa5a5e7bcd4938958792549d2f81d6429c6f2bd2b2338a74256b116278ae483a5691a2e7e1e29d25c789d2388b13c5726793820f594bcce712e42e4cf2b0719ab5e060ab38a1c98a5411707ac86f19d72b1879ee8525e7b8af748af4a874ced292032fb693519419d624a857d6dd32b1d2831164ba06d7a28819c447d2e1159dc1d5e93a0c3892a21465254830f206d709b2ac06b225a339ee975ca04456b2564f19a855d6455cbcf73889fa969711e97c0c1ce3f0f3dd722568f9ee5fcd5230bf23e4e7b95e4bcb491c652a91)
(k 9 15 0x4b485bdc0aa3a92b6196992154852b2957892d3c51956451b252322c5c1dd2b3895a990bba58bbac9494d45f9ec53535a4a3dee42cb1a320a33580bdce612b2d464c994becac8c948891a485899c809632d17664a02a3159809e28510264a45323dd2f2daac92264ca425ebb408f7204c948d244d6964bcf7aa935a48f7acc05f6207253ec308f14585f944657dcd443ce243ccf2fcea43e4a33c4bccabb7d925254850875d99533230519852a2ec679768b38833a2cbb44880a8c28ccabb4c9be629b04aa5e3c5473b8b9172025f840d15eec91d27bcd6564a4c917e8b494a2a6a515931785878cc54512285afc2646598cbc929322548b2031712280c94d60de95494225369922a78a2d9e43cc94054e14e4c99456d144492240cbc29ce24c902955dd66464bd2751456aa35928a7b8c912a97aeeb2810f74be4e1bc9aa5e4a88725676710a32567681acc040af598a88cb253517759a284d4f6f70f75926a4aca64e9125e2545d996469a8378ba891c40de57569e45d996b3317dabc808d33dd519592a2b29112a47d232312285ce434d62205ef2ba287325caf28ce952ca5c2c3c69ed312e2bdd297cae6a4d4878838192f2c4f795a154e2b2910f22449b51cd47b8f74f951466aa42cf795895cb602952aa95a02857d8acd5494a72b110f40c9acad0b14657c8e9f511032972387cc42249d2893b408f72bcd31a6770a29bacc064ab922e0ce8ba449acc65e205d222caf5f90f25e256b31f107a593197c945d90e978378d65da5464a4697176984ad255d84ca064ee91764b935325a60951e4c94fb4cbb8b8409931f2fd16325334b8593156495cd498a4e94a6495a329aa52a7081326522466a0f7352621e4a64da0f3bacc9606d7)))
(br 116
(br 133
(k 8 13 0x4b90151c9c56bdc7b88b9f95749c42cfe46116f13466b1d05aa3ccf7b842a0a928a32ee8a99146d10ce4051e5fad64e1773f3dd251357b8f14067e8b116d18ea6c5464e928690f23dd156a24e691391cc75a25148b45d2524e9cb45023c445de28b23a4495ad11a278a02b59aabc2be0e19c8b9325ac064e20422c964d4c21ec67939a42fd165a9a36d1325aa4b4581b5c7b9015790329e8ebdca60859abc440bde2eb9)
(br 145
(k 8 13 0x172a32ec2ee122e4c3788b981cd430de229c53b0e060bf41945839470310a4a96240aee131905a9eca39d8971466f0f62fad873212a3678ad0f6d723af113284986132555ac04d61014cb5c5ac25772724e53e06212970ceb5878a325c5ac9c8486f4ca0f03a385f92f4b1e33f109073acad6032706bd65094a8d79297235d272b70980c0cd610942943879cc87a2c42602a367893a3a3c68a9906bd6602b54942560e4bc429035b051429121dd034380c25769b07b8790f8e81ed4f0f1015a94f0314b35a5dae28c97087bc50aa75c896c94a8844d660278ad536ef)
(k 9 16 0x12723a80a0eaf08ca6af157878a027309516a4a9c6b212a719aabe4e414d70b53c457c164e2e4951a30540480c9537598784aabc5ca6e0e2d492c744768e49eb222d253443dad66aaf08f214814da2eb97bcac879ee1034b579014241a60284abc2d60228cea2bcc6f79a88095a8f0aca529ad6d5e4bd2e2bd466b0992d4c347cac849ee16a37a749939837a749957856b3d467b93880a3c475e256d1e67a8c26a8f33d2f80c9c309352d61256abc0d14252e3c55e45a042d9beb66784c96a68c1509a3c3c12e4a9684b5a8f18e8af10a424d151b3c5aa3e6af74d84d8ada5a5c3a95a4252947536a31022b51d78abc8e8a79489296a8f0814d9253dabe8f0f77c4c21c81518814e90930d2a30d091bd32163351a253b5c5392ac38c94349ca311e808cec309f9a8992749f93b5c6194eb93885528a7924a8ca5e2c41cd6b019ac249a94eb924a494a72d66a94b5dde11669058cbceb091099d875404bb97a5281035a14b5af847a7b5f82838ad4c3344215a2848bb5acee4e3445bd5f80cee4a49442b44b59489296b012ee5f59047a158623c6f097ad97d1368a1227c1ee4b28d2738a3c4ea126f5ad1c5450192838913015a89722c448f14299d86176812c45656b0184cd53703)))
(br 131
(br 105
(k 8 14 0x67c8c6f1761c592b519291c9428d0e43d3148438ad5254dc745a8f1918cf958246f14895a495926ba584ac5ca5a47255d9051934b85abca5a163c62e52d2b42da219f0392ae448d160c997c0d234d92f12b231365790f435d91d1dead1de57aec5684f6c2812452ac9a5c2443d095d91f12a92aee560de246b2712b32113a4a90a2bce2f9a593f4a487c8e0685b5c24aaf43ede24a978f82572557a1e8fd64ba43c1535a9c4d64753985abd020e27512a87a7f830d74164a8ea536f04aca51d53559b191da5c7cdeeb)
(k 9 15 0xc943c0c82946146d129e06b930c51c87c8ca2cede2af08197642ca442a8a1e52b1fac90f252af40877067a79a25aa7cafa3bac25d0f959157d8474ae35a0492a3ac924347818122995fa05d625c5b15e3aed69909564ad4c30ca2656a40c57aee6e2074720487c8c81b252a5cc26861e30f12e4955e33e1e4957678cac42894a5b474b93106597a53095dbec4a97e58887c8487cb52524b1d10a5d92f294093925cf137bac5bcbb1bc84b265e564c98e8fb2d45ab265212937a8cb1a3c0eda9b14757a1e5164622b470256ae53cee2aa32762b4b94da5caf1235792f84aedf630d1d05fa1445a56625954d9ba7a19e5fa2e8b2304dd5eca2562a2557e25453a14459f62e54e84d5d459ecee07190b923a6b8fb4952d5cd2d2e27ec947455c4fd2e5a53caba7de2b95184f95767a6cd75d8bf28e78c14a3aae3267f211aea39315164664d2d5e2ecd72728e8d19694b15e5fc5662264d10711fa2e425845fcc41f4a24c853348732192d1c9fa5a90a965c68a1e226e72496c3054843590f4b5784aad4d12a6a5a8f255fa05d70b04c4d6af25c57bc696098abe96a787898d2c23e8e5ca3aa3136bb1e25f8f119331a5abe164ec92a441ed2310b3b28e64a46b527f2598a6c2d8f653ae44da4a8ea522af2927b199dc2606ef))
(br 86
(br 146
(k 8 16 0x10a6915e2bd7e519ee20d2a61206759765195e7b9c4458ce6b95e758a33e8ac91485488a31d6f7688699ef1327e69b5d620f7ac9c47bb444a8f7aca447b551d61f5361314da8a754b8d7030c7503514ea9b459225445f99c4da2cd31d62b2d14dbdd0a51136425621e8d10f7589a23dce359a2828d36439c46b90ed11ee6988720e121de976bac50a6524621f35758438fa48c9df63dc75c0c7592257a1f270eb7ba0743388988eb35ea30328af78590f1221bc9f6bc0c488a1a5c9f75bdda61ae57d44478a34391f43cbb51e120a6976bac43eeb2176574aa45de7925e6b90148851e4efb9891f2469b3bc5968e37c9df23ec5d9c491a6c3ac914bdeed31133ed3b48d22a8bbeb32d20622a93bec4d9a685c0e6212a2552e212989d5469b0bf229274c5093aabe02c9)
(k 9 16 0x3bd0b0f722e1745217150e28c8819c5134d8f115e475ef4732616474f723a9dbc5a605f9471d81a161eca389bc448946b1778eb1d6f70910de718ec0c41a3a174c92c5e23ad1d7bc2c40cf14d8c928a8ebc61623af169c4d163bd0b324174c985d14859df154cd3c3c5a6778de42c58922d3033da75932626f71a63255eefa28ef8a8579230b4aceb16248c4ca5a265890b44d22ef4066b172068984d91d699bed63ac75ac4f721713a38a29553c50b270f7a28f7276f142b4eb2087898872be857595e15d22f79ab442ad22578fb31a1e2031340caabee4e21257bee3204d65b1368864cd44d5931384c04f726a28c8b2ecde2030964c0c96837ac48ca0693cc52a49d2d89896cd602fb4d89b42444da23251d84c0da626c5db5c819a64d9ae215351f64d87d5d9be12b110384c0489a06918bb7ca769177cbc859a627ce23e50328af1898f1778971deaf0bb91d1457a543bd2e21c75a5478d15776b4c8d328c7b9a69710b4b90b5197687042c045dbbe4e12d137b9230d35d6629512734e774578a445d9ee809e23bd013c696404619aabe2e1eeaf12e7509dc7de247caf91d145664e514cf8991f27dd61f3273c646850919684b923137bcd5a20f34748c1e52da38d39199295193451921ee5f3bd221de791d5623260225ab11d7310951d6e264c04c2226eb226f768cd61343))
(br 81
(br 146
(k 9 15 0x7bae44054f5c9dc8e9d65799448afc3dcd22e51d48e06d117e898652fdf67b91347dd63e49132440a02b089f6897eeb0c9328f75fbee4e1f4eb2e5010fa298c932d841f480a05d64055ebf14744d277b8428bf40bad2780b4616631031d7431d67bc2e9e324a8c7449cdeeb2728e992af32893a448e99248c4c85ae437bacee1231324e808917bc2c5c923030de42d5e0d72742d1f10af74fbada27129e3ed5e23a8723a5dc2485abcca1f481a267da16912027da16af5fbbc57848c7dd6324af4769e0c938a1c91992911f42460a4e5d649ceb80ae4ee2bc30bac7595f392631d324ca4e44ec741a50b010d29189f47c962ea45a2d30a240e46226f749d03258af25a42d137ba5c1852a269a2bf14502144909844799e2d55e4a4de7114532a5ab10fa5ca128107d2465b25e5a3dceb49e0a4c48f91eb928a468e0e2f91625ccd447dd68589dd65358199c5647a288bf2be0a919c84a8fa6124484a04379c5760515c8f740ce351051194b581cc482b463a134b91c457932951234acb40bf75935023890b24efb34c141f49511f699ee57d64c21c532b50754d61215cf78184c9024d1f5f6518088110265202819c481a4217e911c662204710ae6980a55929b)
(br 151
(k 8 13 0x13b4dc0c0e2f991a071d1a6919ee1092d5371316b23778a79c484bbc848715aa6e062267d037c9e32b910958871b08711be629b7d9d448d5e11338a1cb907522e467dabe6a212bf2125a8b5215a343109a39eefb9382fe4efb7791512d4cc9c968b53ac246884c9bd6b0310a255050e27537902fb084a662a4252a428712656a0a3092d4eb234dc0421612689134589934435c264648d033ec8ba127d9d4808d389a2c7d8fbada2b3b409170d61f4f69d8d345d3c93a02fb12d82a6ad12ea44818ef489271277d98c4092239bbe124ec426027cc8c1bdde9889508137bbd0184bed36bb0b0a62993286f2fd2a1094abee3224f1311e9124616b277dabce2244f76989509a9d61222a991324ac26270129e404264de9584c0c808e227e849095f95d2a203095dbed36c9)
(k 9 14 0x68dad3b0b523a9ab4536a5868bc6771f1725783c69eb90d6afa58cf1731f9dc5c0e277a043269e9114f2fcef409f4d18e87d264b5344648c9679c5013bd3632481102bf1df170514c25aa04ca086813ed3c475029ab455e3dc69c143b9358cc5c9ab45730b085688710ded129e68a463a3dca7345724fcbf3bc475312691d778e25cd3c5f91d37b4537030fa18c459c48bad6d311e3de9f0b3b8859054b6b74f1f31f3bc3de16105a7a0c7569875779f442d5b408ea3c592af32858502989943de1642dde7d5f8cf2fc6f3241f5222067d3a90364d3c308e21c47d808779c4ea64ad5362068107d5aa2a9ac046997d42a2a9aa0c3e5e29168c4c3e8e25381c63ab5408409273ead68e9a9031bc9f24e4dafc5aa161bcb53883a9bd371fb58418de851612aa04244818593622705699f420ad33eae45793e379c69e0de65216530719a8f12e4710deb115e8fa05a7458b8550b5a38d3379f47cab29a8bf1a66f418699ee714fa14214551766a9123e26af7b889a96a8ac7c4d616afad9158193ba2a05a2eb)))
(br 76
(k 9 17 0x296af3dcbb08ea0696274b52ee3eeb0cf899d70315e3297e17efb1126891d1a47d5fbacce2ecc93d8fb47895c161e2c280cac7ba546522419dd6d139875afc894c495c04416269588113e5fd1dd6d1a189f2bc5d95e7b2565a8ca4e99c488fb57a3c51e0b0f20a7b8af04395a3cba43d1f33caf40901649cc448ee3dd21959a23ac68d6cf72ee963acbb8f9634338c9c6897e82891899d6415ae2ec414e727122f709f7bbac15e5fa972db287d1d693a460a5da387d20a9120a75a062fdef1d409150bf6bc0e464042fdaf03202af64c2c22d2a5f8852d5ee2bc2555e42c04d707d5fa4421caf32aed0216c49dd6670ce8b226405f6af0674396282aecde22aaf43ca29014a832cb562bb0bf85c0e4621cbf1169508aa8aaf5f88b4abec22d2a22d0e5fc0d929b09b8991316c9b879133ed0b4b885afc35ec2325371310b4f87d489238087b26dae14cd764d2d5e19498a12952c5761613cb5d092622b233b5ec2652268907d48afc2ee12324ce9b81bbc15e61d2e1e7ba062bd762b73b0d1488771ce026b9ac35c9132439c062624439c0646404650de71819ec206aa2d5921c4178b53b86344c042bcaac939bec2a8e22d4848e2898085f53e060ca631cdf6bb9389517f050918290a510e2b5162989944261e819ee3dd2245880c4c2550580bed5e15efb5da0487a06458fb57832a0afb5d9bc2ecbe254b5808af1bdf2212852bcbb0ce5dad61e19e2d8cf0f2bc5a9f2bba1c8c0e70f0e7275a8b557898a4f235d8af2ec5a89539c9df62ec50d76872fe06c94d819e35cb4674dc8cfb06bd2e467da5c849364249b338b56488a9ad230309b1ce121ec911629b81aeddf2f)
(k 9 16 0x58a6c245f680c2c244c989bbc77a263bc9b7d8b09a315193218584ad0132536fb0c989bbc8e8d1488698090164c2e96af2269584096280923477d8fb20ab14d9de24501416162964dc4d2b061d44830e24896349a3bec68c2ce62b64dc4d2b1352060264bec648bf256021a60b0b57c9c13a77388a8a6258d6d3626dde13553c16570f040a6d3557935137518e8af16a405518e8e64e14784a6c51e924ad0157c9df6123352528ea8e2bc919a9c44096a2d68e9a87d2d63a9b899492443e8aa851a3d25231309129e9740a8eb910217468a0522af16a0f335488299175140c7616f716a13a9dae5a220a8e8c3aca74f79385ca9ccf3dc3c90e89067619966a3444b8792fcf79ac7425c79299a2b9858b099443a2689778415635b0ce4051db795d0b2b297a6a123054d44ba04ae116818ebdd3703103414f712a8b488f741602034d464f053dda20fb1309d68ae4299a2af2e87d21c4ae02b910e9b3784dbbc4ac0592d3))))))))
(br 126
(br 92
(br 125
(k 8 14 0x579470b4149196227e8182c6440c85a29231498ba0f2d1ef194a81e6c3179a92911f94d854905f4ed03198289a9234d65b0b23f0524719aaa4428c81c1e468f82c52b2d4d62e244b1828a5255058c898c8d1f23e91c1c52a0b19b883a66b0b41491c66aa9f13e47a0623dee26a8f127515ef170f24093547cb52e20440a5c82c9d5e1278fa670524652902f733cac84a0a565059390b26b17a586f174811029524f05578b0aa29899485a3e9b11f93c6546f310a9595944828e3f559a88156555136449464a1cc51d2c48c9da052a9725e91a7e9594b9ac9e5a13f9da8c9fbdca6a7693cbe3301)
(k 9 15 0x23b031464b9254760649492c75a74b21e92887c7e462df2581a6c47d464b95e12a5b08199a5d864642c6732521e28cb19cccc43cf25398692ca6073b27254d1d9291d8bc2c19e0648cb726c91b0d2e12c9b6982c2a740c149557cac4a42553f312773983a324663a254b106f2dd2c4a9ee1e07981c7448d3b4be32f3252439630f5389da973943c9a94b196724bd278cbcc558439633b9ca1e2ad3b8eb4e2e45d3525f1d1630f14b8b93587a4ef384bbc91847cee2e2132340c8ba130b1032be7707418529074ac8c92c2d3e21707085cfd0b31216f18e9311372512a2c49cbc53a2052e19e7bc9537232624c64b0b8791d43c41563251234bb0c2761e23dee1ef4f49d2e2055f1795ba40d337c153a216a24d443a945c4849a7351a7594ba14968ab4ed2b33841cd483d650a95988a52120df1710b096995e9523e8ca4a4ccb643c61c7d5623e53d0c8299e564261697408494f34b15542a6a41d2b92cbcaa85d96a5435ade858af40cd38b8534d4b78492b47c81a1e5d61c1522d7084a2ea348849e5aa34084be325d2b24507bd648a8915e3a495bdd2e51a044d4a225e839034d946b29d9287ba241bc610c32540a8d4a12e51c74a742423b3f4bd02acc943deb228c91a3a531a64e9466f9990f23b033dd4f5506f9aa3a4754e5651d257358bbc44253329e5e2caa6c249f88195c75ef1942869c94061acc5e6af118630ee220f3330c26d07b8c25032d12740909a6c652b01))
(br 128
(br 120
(k 7 11 0x409231509ac5eb248a541b461568911768126a614aa9448d32246955780d630c8e82ad0bb1cc37a2cc29552cc417e9128c9d99857a951515e954c89aafc9512a4d5d2a517e7492aaf8bc9c2ad1622d368c8911c445a155a204912b4a52324d8699855a855184da1440a95d22649a96e9108781a157f1d13a2fd22132bf8a94ac3)
(br 85
(k 8 12 0x4092f2fe6a5ba244b5414650295112429194084a984890894652a8184a1c12e69986621c4811863a565317d8850519a96e8910a25d2a8184a6c4b916425022fd6e11695798812b2206129569b5c3892a47d0f23c11e9784a5502c3112568892b6b2204b724e959278c9765e42c5bccc4d6665bc9c45d2f61a3a5664f035f85fc944de6b09137258812dcc31d1095b82fd86555f7353a8f3282fb4ae4b277b88ad0424e259d493896611ae3de4e5da0cd442497c9e5a49dee25c8fa0a32810d3a0d652a91033a54e98793f1223099c9d818871193a91230a5428ba51623e93bcc1446184a4efb4adeea5)
(br 78
(k 8 11 0xdec39a8af20ed730e4b5915e619361bc999bc74476aa5b54a1ec81164899a852a24519ee1d57e919288ba464acbf93a452b411864bd4a17f1f1d30f6b89292a7325e1214a2249b186bf9adbe3a12f7d9873549497a942fd86206129593cb481897b4897a99252264e49cc335cba2bc929f62147384a6d460e657cbd2b1e6619f64266e9b7b88ed546ba13350919384dc0e3a4be122b2716bc957e511390fb28d35ee474c32dc81aa851ced2724e519eea51465f9ef1d92848d23274252b19)
(k 9 14 0x5195c51adca0a5a8ca1c519194ad766f012a558aa6525ac8f74bc952652221cf728c9512d4aa6426d46959bc51c654b271ee46516245594bb0c2965a49d4324f5b4be6a3dca38c85da6c8712e4dba429a3241c4d97a8e4a0ad9be47410de2249b4bcb497a4aaec652b092724251f9a88b4be4a212978cb5c26c4dc94e23a4f70c137cbcb72128aa6457a067b97e9b448d322c98a3a9b20685903459a6d70c99ac250a4bc8c9354ae3a4d612f70ee4d9098ca8c4da5626c8b81afd2210a28c819767da132f3dd22590ce2bd0397897945d27ba254a4d5592129acb4988891854a4889a97f2384d04a0a4e84c652a505191772d1768aabc7b8f74894a2655f270a54491515f254da32d715e20d0e2ec8b2bdd2294a726caf7b86f3bc4386f2bcef4dd6d2f2ba92c65471d0a0a5a8c8d54a28c8912f518a35ba6e6a21ce915e4dbdcad94b978858ca8e4a123bad052d4652b0940cdc4ce2e8f845a541d4958babc45d464647357a967645c9dc7d25848852b291122a50aa28d4a849bc4894a256734ab0e4e22a92a33030fb51915818d340d3731146216876984d94b2b7bc740eb4b5184ac2da67bc2451922608609cc1d53626e76a33784ab0533271279592745d157d8e92fc9585abe6e217174cca3085454739989587a2c34d37311362953327102928911275192549dd29b3a8f71cc74a6c87428f71d251c941b522ad5292d4652b090fb398e90e6954b8e92fc9545b0ea68f))))
(br 116
(br 82
(k 8 16 0x26444a3c44aac25692d4d1e0ca8b23c4595e0ce655da266e22d5611232cdc49d197da5687a0643d0385a3c43d0b45aae625113991891c1d2b8ea3243d4512b46473246bb49d062edde2567349c91aed2a19e57a1f0b92d4c8ea566b8775dcdc5195e28caf8e9ae3bca72761e58d0924e8ca4aaf5ddbe821279a9ae2acd719673171095da73232564ed2b48d762571748e7319b0a049585da570b43e622569b8a3ad9de658e93949d2328222caf9acac9cc642bc6f3bc5f1a8218de831765f3bccb1d4081bd1748e32ad1278ca630f13e8795f2b07790cca4c54156c74f2f1)
(k 9 15 0x49d0b12b23055cdd4f204c185c74a99254c6170f112224514de654c92a29c77a8c9540aec28c60a824088b78cd6160cb37146a2a04a7a3256bc64619493bec49d5a3063a49df65dcd424ebb7d9bc5d89acdc264955dd4ce723216879352474519e97a1f535da0612871054c90342e4a0bb40c6411e81a2c2df60f191a2c91bec2ee4648e530724a3796e3c6470f24e929161cc45bc6462656f0b989291452acc3411454592517cefa0a044090b48d3242d0f264e277bc63a4952708192c2c4a93a24b0f125a9aed032384a6c8ca4a7884cc152593a6242c4ccae8a585092128bbeeb222e93cac4a52b4b8e62b52b938895dbecde19442d8242ce29512b42e6e899a8a9c3d0710f2ed3247483a0cbb45c2c9388cd1485c9d76fb24e13245c2e8a0654b97693d1485ab6f18ecad02af23287a0e24e4cd2757c5c5bc3e5649531131848e227d820bba0c24c130867d5d1735092c3d16b716d47509878732ec92a2d9e2829922d5e818590b14e8b89f85cdc304614a9332915960a7494a4a20849e6f414d5292a919a2a0606d711651491d5441e8b2b4b81e323819ee9b1e23088358a5ca7428958833292b78c8d322471941c30491cc52e57cac8bb5d2a1af170a725497a46a0d54aa48e8b19424459234b9ee41d2b57c7502c3))
(br 140
(k 9 16 0x7893ad3081295051054e9c448a5586818af47c4ab3c99a732f91a2c4bccf47e462c4a381a6c52881848af426668190991aec578811e3175d90f2542052a52d4c578f187b3d860a537a8c5292acf186b181cec9193b96879a76af4262e15f1727f030f629577330f18ec8d4642440a469b588732ed311766999e51c7419353699e7090bb4a4df2797bbc49e821829d3790f34d6e22491648929c44b995021374594449d56912054a24ec112e53a04939179d8f340e6e40d4e89093a069d3788b29d027182b5c514f34e89d5785064e9d2ad220c14ad14c34242ee532f084a5489608af38c149898684ac4de3ccbb2440e68a954919d895414f7a2abc579274fd6249e5e7bb0c7992f5dc250212225491a29cc8492ba2a04aaa8a8492524e33a55229d91899d15092132f0a2a464e84bdd9211298944419de2ad5a23c33aad2a911ee2ecca29371177414aa054afb0939bd3a4a8f11af3312a379925bc9c64abc16e918e95ef7958398ab1229d93dac24e7148b25f6192fb1293896e64a6c1ccb7489371d0714d873488714eb5c4ab0e061acb12243dc7dccd2295a544891d2aa4764ac3389454243ee4e914aa7646bf)
(br 86
(k 8 13 0x8b19e9b21caf3047ca3a91cc4849224941bcb748ccb314d85d92e51b055f29122578b72951629458a6cde8f1765188ba1691d155e564a308b9192337a542564648cdeaf1060de791852aa598bc43c469aac2ae6a91c9d2226481c9451c75362acf152893a64256765dc5d5e1941e52258b4c28e9292bce12ef10ba09254a52221ca314681a4f255294122e555258aa3c8a89192ca55e48d2d4a491d142eea61e46f48e522c66a244b1799932584843935579e4948a512a40d469b2be46652b226caf9a88aabd0328d4a8f10e4d94aab98bec22e8fa552f20685afd162ed034389922c910bba7a5453d2a1c4c1928612b25ba6b4f989965210e9124a26a8984a5c4ce5e8f9314ae1e42d7e8b0710ea5291713f1fac9852a47c30a94b73cb4d56d7)
(br 146
(k 9 14 0xa5424f30e640833ab29115731aa8b12928179a6c49c30cc522bf13b49d225054b2b0999895e0672be2a87a6d223cd0f5292d1950f26af384bbc5d840982976195e48d0f8485057681528848c357a0481a7452ab28f48c1c39a122ad4a29e65216731365faae6215ea5105b0c25024ac47cdf071a68595952e0f096090550481156a54d42c9029b13a30c6140c1c4ad0b40cbabf48b5c2ee1225c8b2752226687a2d032ec23e62d352881c750911f314d93115347a4497a0485b055e206a50c15794a29697bcd232709b4790f55cc42544dcbde7091571d77847a4457a82a51365054a3243ccbf5591f4148c9c4d95e4397e195762949b2bde7311534090e2444aa6c93abde7097da2447a46648a5976c140d0e10337a47314d8acd1515102bb578af21e8509667c0d8628cab0ab3c9925f8bf93a4481837b4d0321e69c8e6248c5f947038ea6c256765dabdde24ea2abc79b0c49e6aa892764a52186731e664a3cabaca442bea64de069a89195e655d9e7317d879a064dd444cd0a4ed84204c99485fc5d0341eb3451324e87995905206874d8af40d7e275831d14e399561764588b37995322ecaf2ac4d97e734acc47c9495860a13b072feb25644e92755c166a40c878bf81a167364a45ae71)
(k 9 14 0x730de8b25cbb34c5d9a684a244b8d337a129b2fc82915b590f20b4506787a4e919a833a054b2b0f18a899a172d0deacca4958f19dc555e22c6f22a81103296b90f2669725299a57156191f84c1c47d46244a38a83de56799355dc5c6090223c8148840a468b155792b45d1f0e64ae2aaf22ef7618f7252bb25a4895e15b7b97e919a94b0b141acc564e25a17f7182a44bb49e12fb25e818874bdf640d0b6b8d71aea710e40d7e9b29697a94ca0b7a0ab31529428315a5a5eef10e97bec8195ebf47869c2485a1eac9099797ed708b5fbed5626626e0679c543287b2ede2559370f0bb8fa1e79c244d452c7c32c8e1226cb114b4b15ebf8587914a9a9553ceb2958c32bd7e8f2b22fcf2732b25faae2afb02bd0f15ebb91ca4ca10f61d6419c7548a951e1166f0ba37abcaca1e3e63ea51221166f3086f3c8bb1bc878de8b4d8a722c959bd5f2378c1c564f20de9a8bb2932895c7c5ae830329695c3c22e6b0b39893c54849170b1130f55b5d2b31)))))))
(br 130
(br 91
(br 92
(k 9 16 0xeb195029713b3ae0e6b90f4fcd33dc8a9121e41d014b841a572712f0f8984fe568fc9c4050a40a8c56d2e4ec3de61af2f29695c1da64042149797c4c25690a5d1225cf25b50b07758206bb2743c93a1f13081485014bcac4e8e24ae4280b4c20f4148501448974090aeb92878a1f394bc4eba46994628b2b4bc1c4493941d2f42c044e92e4fbae666f0399453e20e911ad4634d2d2044ad192ea443c90248a430710b9f90f4bc93d94a3a5e9fa836195c052e7d0f343d024952210392a45ae205d3092567b87b818959cd030e6eb4486bc0cf721e41cdeeb42880a1546a7049de681518671cc3d8f749c894f89fa3e87d0c81cbd56711ee16e4e44d1f5183d8e633c7c9aa5b0f3cd2f559744faea106a30ce9f87369a5aab2ec95224ad1f44c959e64f9f495a0e24e1ae972b3ce3e0d72f24ea5c7e27610f244895bdc55a568932c952e12f3b42c9b09fbcd461bd2e6b0d32e89798d2e4da248790f84a7e0e72b7ba9d0ad1)
(br 104
(k 9 15 0x55a244953e852c2428809e6a325e267d0e93cc79bdd2e404f35182abcc7d22d322c29744943494f324e87c4c79c250a9b13e43d034bcf3558575190b26c8fcbd0711f78bcd3243d032529b8d49ba024d6090f06d94c0e4a4dd1f10f3984d4086d47879a1e4de066d55c961243c55b4c971a6770978f87b1cd035fa8e2613f3b2565b2269b0be25c5b4790178bcc89cbc42d2b40cba21673206579bc948ca5e0c62bd0d2f3882791f434bd821c4f120ec21c417e73ae93440cd3479065d08fb79b64aab93a4474a4a3a5259e86720d320caab27ea5a07374494526e8128a4ed4e1bd128f14393a26f14289b9e29923e40cf337a05463dc3b8da8f28a929cc8fa0e89bc44bd1349cba0db4b1cc2e8db0310639c9e4aab48a9442e4e26c9924492895c9522ab8787321622cae53cdc4c92548ca6062649f0911cd33290879cd2748aada6d7)
(k 8 14 0x8b40ceb13634d4a305d70723e93a269b86f424a72728b4093760b5c408e23ad032c3274891d1a699a1f13242274e21f50212e812752260bae0e081ca4ae910ab458a72ad0a252572ad2224f1d2453a716bc944894a1f67e29491698848e29b13e519f4496121ee573ea457e14a4f88b4953a53c0c4f93ad36bc644fd46878699ee42e6691216731e651a67371e6f18e895a9485a562c32b489373c5369912e69a6e7d9392f28c970fad314a26d2b4c8fb2743e2649c55c3c4588b55b4dae495272669086f9388e9cc44a9439a464b6f0be9789d102854bcde2642264a9d0e6915fcdc1cd22538891c516ab0a72648b4090a22d22f175c0487a0610323af145a641553f519274e8f343e1245a04426c2894d81cd3b0f0892053b0310b8793f2fd0f81a2dae1252d8e6809e30f127379e303102a310f40d0243e0278a2d4ae9)))
(br 116
(br 147
(k 9 15 0x952143c52a25c9f23c33de247a6d0a691464f92b26d2a23d3a710714e95b1c4ada6d1e8913a47879224d711e1c53a9b5a88968842ac481aa68f8484a8cf4291e690e67d9a210a8f5a98c6b879578af2a69598ce6991cd1c4e9326888f28a389e29911ed1579724e40e68f0e6834c9194a9544e9395455e71b584391e41a6496a546795e4acd18798c4e8fb11f2b256f3579c6b25d11e11e6310e5ca8c33a129b2129f4282d4d1425368f449012c48098278ad44ad1e4055ec326e19d63094acd4518b14e92a2025ca145c9062e51e9d1766b87b578830f65f39a64899f68c8879ccaf95a54aa0a3adc4c33e96f32ec7991f2b0bb39972fb31827d0a3c87b4ec0c67172a30f14c9293c52a3ed2b4eabce22bc732ec11e697896240ce29d1620f713788e2952124b93a894d9bc35c9b28d9e5f8bf7d84499c731e633abc1cc3dc0dae19c7b57a747d92f3cd76970b9799762e4af7da8c4b8399ed5e5d9130ae5dbed469b378af35c9b0bf614044d95e4fd016bc7445d5e256af39835e2e555695656195abcb0aecbe5a44d92b579775987954a9a6e3cc4dd5e2faec9eb5ec3094c8879aeaf25c53d5e4ed2539a8c3992e518a1a5f0f35d5e9b68a044c8b578a0258551688585328116af1282929f65ac046bb443ed1e0fb398fb519bd0228da3192388f13b11e5196c2b9ec39becbb379431cd0f28a9ed8532810fb8b90f3b90f2bc57a3e570121e186af328ee1cc5a99c8f12a47932af95bc41cd0a4190f438834dd1ed12a854e1e850cf8793e2d49d809cc40aec809014786f3459ea317254c9d2e6026890b7899d36a5)
(k 9 13 0x4ade226e8913268a0696af13a559e25cc3c13b254a5ae29d73031f61e2c335cb98b8970d75399e224d1b7a12af08357895abcc7331af0389cd43ed760a340c748ec244a92ec313a1f67325d02af11e4ac57ce50268a942a6818494a57aee6608f090973393779b0c9f92e4f93f4eb5c4093768a9607190974767e5d8f1959f64660e212cf25c2e4f180abe2613baf909a38ab1ae819fc65138183690237a5c5299c54d0a16a71479533c54a12f431168f4090c84858c264a15192d4c68ca62681d1c788af214738988b95b3c9491d78aee1e9b17220333899ae13384c645c9493042151ed184c9430612688f14cc768e11353d1e255e2a2abca2b5c9f95eb907327d0a44873176b14a8c110ad192a2f099a826e7f1d0695151668abc4fe3a5b51d0832ed1745578972bd7333045afdaf031254a5ae5c868d0e3b0f13f27f371535dcce3250d4914657cde3a3ccd72bb3711e5f95f470d1a4c3e4b0940937204f10d1928f18ed2c12b53d3945bc63b3f23a53cbe1cc651a48b21267478789a31d2ed9e2048eb450157ccc3463211ed192c0c3c4d18e82bc8ba7a050121222d56d192850676f195c3d4b0b))
(br 131
(k 9 17 0x78cac689862e54e5b28c5665623a90dad59a594b4ec87cade2af0a740ab215eb99c89d2e48142857c850f78bac388bb40887a044090f37bc41f4ce3d8de40840aed323c4e3494a85dcb4af2da5dcfc44ea70f1021773f94bae4a2bc758eb45d4c87a3c9f9d687a7447e7689887cac45c85d6f18089f8de972bc3794792bac379870f5ca6c4b97217345579ae40525758d7242eb23a6b94b274f157890bc5d7011226b88f3c55ed11ae23c9d5789d75c944793e9f89f75896c952e4955eb9a3812b493450199a3a23d72a324a35d1d8092d0fb3f5ca5cbb14524a7625b3b476021f57223b4b6894b0c73392abc4c9218097252490a735392890a3b014957eeb408cf10f3f19e1946947835cec874f9494949f4e55540666272b99fa8c405e2bb242789618086bd2c6bd85a20d74b92abc5c8f1405255793eeb52c2ca39f6276438a86bc857608b3455e5cc2c2ed5e61972fb9f89113927e85a3ae458e76a51863ec42c2d7297058a3ca5404918989ca026f272a561a2c206724e49f404deaf15ebb99c64b08bb4c8e20fb391c6320e32b6881c5a3451a3298e89115f0108b8c9a345123291a280847d2caf9c9012785791e81174809bd2f2d1a225457b46524051f15095346530f25623caf808af68bc62634492a5425cbb4a8978089512b298a8bb87a0422d258f92e1ed5e8796b51d2b12d4a87192a034b37a75ae1e21334390f379c440a6692950e22bc97182389bd3b250af10a6f4e86f78c05d612a4bb5c8bce49684bcacba9c8f638895a03332328bce50b67085959331bceb8089d214976b9241bcd142c3c999364cd3985885958914051d0f6d7a583918c3b92e5d2949088538a026f75c9572d3)
(br 121
(br 140
(k 7 13 0x7da5f1510940aec3786f47d3626d4626d5e5d84d95ed7908618cf3eabe565054515f2b7d837d949f14a596d6a368c9c4ad5d30e4e25e9bc254508f27c9795c9da2f70de1c423a145c9434894b254799e13a6f0a55ca7c4583d916714eb3daf03)
(br 104
(k 8 11 0x5c9af032262e52e28e7e30dee47d1387cd45c840c951f4b9e223e9706722e3ef187821572972568fbc5ee26e9f909ad88f7bc96069b1e223d3f5192587842c25ee1094ed1f2581c2c0de2167947c960609b42922771729f091219254acb68f7b84191f0b0ee47a649f12b4dd2548aac2ad254890a9b338137256789b37a0444d1f48936f10de4fae40e23d4ec3cc2e3e4ed0b26e4a1724895df68f518f120442ae44488f3e8f7408892064a42a6d2f27)
(k 9 14 0x78abc578af4dc3c848af959090c638abe4aeb0eb878fa25d86274af92a13270ce2e8e22bc97408eb22a8fa6c4ca12589096088130513279e840bac25caf32c2c75840abe4e81a6c57a4e15e811364893eab0ee42a4e9d759511369d819c64a3ad0315e10a38c95d681cd412f2581857c95d70b1413e98625c9d2be4a10b2584c9d72d70bb4d87122a90a6c8495f0b4a8579362bd872113752e162ed37099284dc9442d2e57c85722c4c126e58502389828925e224489c53a2ee6e55c944b95e4d525848b0a5cb0a4aaf90ae64efb0af3dd866b85ca5caf898b530d257584e9e2af3dc95a261dd3913e853c686eb3884865eaf02e68eaf959152d52597bac959f68a845bc63a16a971e2bb8fcfc4ddd68f822e7ef18ebdd364746b88989a3b4b242958a58ecfc8e8789029990a4aeb85825506550697da3c758fa61bc4b9057a056a619f69f8852adf24113a4f852a7c4c96a8f7b84790221572634b8418e21a4714787d5c8991bc4aad503610712092af157cac5293a245f66189128c973e88f3c438a7532771f630caf3889712e8f2e4759869d31a244892e5d8b528cbb2a85f14a9f23c2e68e8f9766f338449bc44ad53a23cf130c23ce2b51e216d1e997b83ea3c812e42556a134954c8faf157a6e4f01)))
(br 96
(k 9 13 0x7587b1be4e1bc37a65a620c7b226630ce5ab4e86212d344b5c23d1251cac95f2b244e2256912be160d32c30b849944a93e15d224ac50c7b69a56759dd3a716bc9408f93d1d2215ebb0ba40a465e27c91224819454b994212654b90353a04939a61ecb5cf6069d6bc644c95e232912e89f25559186919a851c9cde42c2662693a448ca169a9130895ac9ec2af095938de244959ab0d1e12b93b0c8793eeb0d36b89f758619a4919a86198c7588f619c47587b6bb4eb24b10fac89a1a6d730e7a5d0f6232475132761851c9cd34bdd66f4e9131a6890a1a7d0a43c9f4bd12eb093d64accd512c308b3ee8e10f1ec8f44c9c9c887a3e8992b4eb211ec39aa45570118689895c3d13318851ee81a46324aca32568f12b4890347aae4e23c0e709429233511e5188ea8d5e8185839a44849228f11f44d0911f2748aada6122fb06725d22ab12e35d020be89a05231909155848a044baae263dc8aabe573524a8988124a8f22644e4eab488976bb4e5e35c9109f24556244d79491f123290d34490f1a71f48aac18e5615f2b40ce28f25d644ad224ad1e2bc57a3e164a4f621299a1e8189f0e280a4a8f93a45574707325c89a1f590c669c251225c9f428f74ed251570f48cd411f1d09755c3d0e21f1312e4d4890f6b835d2c87a4f2b11d35e970b57a0686d1)
(br 146
(br 71
(k 9 14 0x2bd2723a49e56f709161a128ec0c2bc95a6a71488af0e6544e2919388315138a4606107272bc711a68188393a1f4124e85a3269986911194ae6681828a4484a0e4e87ac5731311944e664649b819ee4647b93a9f17e81a464e1230923217e449518ca4626466133323285a6af70b9849617cc9e8e2324dc0cf72824866e42d4728ef7b0c9e56fb266938ab8785cc3cf71615a65a579195844d8c6b97bc9e562bcf715f3b2a287c748e857c769656dee2b7470731e90b352a6a587c2484909ad957278582bcd21565d48c9c0e46f87c244892b43d0ab90df1d0919da3a24296ced1d426167b9532e61e2a69b4ad0b2ae4ea56986990a49cda910f734d722b252bdcd393cac34d7293c3c4096f52c7606d115e99a1e42c7d96785ccc5ca3ed39d8d32570b3de3a1369d2bca98f72bc7ba6cbf2b15b688add4d2b9693a2555f0b0c33491748a5a0732ea44b92953a45ca512b31ae4a5a6dee1029a9c440a6d5efb1564ca6a1a2b92e89b37b4e4f01)
(k 9 12 0x19cbb16238b5c93b444d8e249d0b1d681a4e716b8eb3dc7ba6c75c2c1bccf2780903689cc588fb06f81b5ce220639a4437c75a3292166988914b0b1d6579aed38085d1bce29d1d652d5e2246bd84759f697c04d11c64e24f1f1a24acd16bc3c4a92b345aeaf0d7459d657afe164044590b57b5c5f87b936022064d68a443786f2bdf61bdaebb4da042891d4084ec4c94c74e20ba34a5449d474ac643993a714886526c2ed021f56226ceb388389dc9f12a38afd2347103899d649c9b9b85fa453b557d88f97f273ac42e5a8e90b0af4dbee4e1372f2bcbf75cdc2164d1f67157a3a42c4d92226d4afb9392f42d2775a760242c84a07372268490b4cc40c0e3b29689554e42c5a66f2bd1d0ee57a443dcaf4893e2449fa3bec8f93349e2627e163dd2742d03aa9752075d8eb444ec9b8f89f2be1642dd64643795e9b7dc0572a3))
(k 8 12 0x4ec8f2bc123134588f204fa23caf5cc641365f9a55b4664e116770af93a6cad95b48893a171734afc3494a5c94e458af3ec6627011212444aa4ebb7d8759ccbb26c2ed02d324e44c21ebb40a55a73d6b826cd39599c8f89b34cfb1a71f479033dcd349d1340a44938939bc8169b5da223a75d2c7b90f3dd1e4dc75a1f5340a6c50cbf75a263e44dd4d1e58439d547ca7f3d4ec9e022e45dbec0fa45a462624e712e4bb7dc64a39024c91f3ec40c4c9dae522d124e49df64545cccc4e97256ea213699a989d7cc9e2624f3d24e77081578ad873b5aa71337a6c9aa4ebf75c05472f)))))))
(br 138
(br 120
(k 8 14 0x1d70113b3ad2a4863e898af2149126c7595e7115e47dd6959a91f44ceb5ba32226972bc518af899664ef313179a264047d2d48b758cf21f1f2ee7605fccd162028b87c4c22d5aeb5b9472947588b89a760bb579744ca945d9d6c998a542bca29f42952a2be8a8ba485b8a5abcbf45d1445a5662ad2262973b15b135788b2fc389069f75b461604b89b5d95e952de630b0a5cc61e2173356c4dde0874ca54ad26c95abc1f501b58ad4069615ead346521f4af85c4c5063e15a3357bada62630b09b948af34c57b442fe668b85c4c44cfa22ca59984b95e7d61857afc57a1f1368cee3307)
(br 85
(k 8 15 0x2164d9de970fb489a280c9c77c3c3c91684c0c52b4c3be2e245a234d0b465163bcd3096bed0993889a5dde405a75920244d2726df642dd74710f85936779a6a59290340481a03470913ae025d0916888b80a965ead11934e061871913e49447c4d2f277d8910918988784a2484ab5de22477a2669a1cc324e77a329180b0426c40d7e9192903424d721e22697858a3a3b0981bbd12206911227cb5c4b830c2606ef5685552544c84176061165d75cbc206a9c244cc9e8b97c4c4592d20675c9489a3e8b0c30948afe020d73c97f2b44c8ea4e69852a2c9724627011093c884a457e2fe270368adc9384da5c93a5e4be4a89a3eeb6b84be130311344a321e55a4b536174816ba5dde0954da96971365bc9c8ea124d9870309b8f89b97bae02f3)
(br 71
(br 128
(k 8 14 0x9b0ef2dd17998f309b77c0e5f0914b69a56504c17d94b2bc5a9637d8fba5a8de7270579832734d6a8c8b734c5195f27a0857bce6a24e732bd2b2064b9464d55e9b16e9a8a38ca2e5f1316e212ef26c22d3b8cc4d461352dca6a4b19459833b232c316e0952fe9b3b8cc2606424c19388ca6a93c4c3bc9b92bed5e2268ecac2df6b89a2c89913b5a6c8fa4b3b69cdc849860fb77c244db0c9c937134b826c8b8cc4d462544db0c28264a2d6e2b4c116b2f9a8c329cc108653a2e331387889cbc959094d83e96b2d4245aa6d46f3256c19395920f3123e83c25a753)
(k 9 15 0x2dc568af92c9c12cad5b845c4cc342633030d31622dd7f279587d2fc4256e4c509858a569c944de9a9c90992c6606d112e22c7d07d89a5e164ec92a630b5789b27719878ad4945f93d898259f4f2b703dc4ca521c9b9e91367b4c459474d885254671379e88b424c1899f44d96ebf9dc660707093bce1249d315782bde6890929f683070b1305413eab6261830334c798a789abcf6425073cd030ad28e5a4c92d10216d2258d049785ba3c64fa1c56b134d91d1360fb4b57cc4a4a623ce3211926d474792c240ba792bc948c192a6299a5cfa3056b1385bbc77a326195e2329127a2b6b24b12a519866f15ec99389e94795a54892b4a3b44a49a30b27a448af56bbc26693d053b4090930c3bc473ac4e8e2bd9319ab833c0caf15740e7695933a3c645193398845d54c951e260bf2c693478492b15a38b255f0b1418984dcc44d8c156c4eaa26c60c4e8eef1222576196a12243550bfb0cacc9579554ac3181f6c279254b13989151d1cc960c9e4a24b031092be66525039dc64529554ac8ca62c957c2e0e15a3ec4c859de9727624a90a630ba5abc1c4ad2436f2629295b0b5794b1474d62677d8c2455a3ea8c4093d566de52e16afb0c9de6fb))
(br 64
(k 9 15 0x1095dbbc77b04819deb7052d2f132bddef306ba2c975b8a5699df0710b7d9de3be5e10b4d442d5f53a4bec84bbde62b2a0a1ed33bc25ceb2be1643da74983a548795e35c45afe064fc64abdf612a4497e4d8af38bee4e117030e2d721e1f6064b445a247175c1d6e1ae84b3c26df62973b44c4a8e2eb08bd05214a8e34583abc07145d144aa45d628c1c68b0757a12bf8590b03ed2e170712af31417dc9c4f60685936d70b74b9462fcf221707225825641f489a5d04839372957c4c859ae25489a388979c25df2512f5d8c1898519827d24b09858899095fadc8497ea38193f2bcc917e77d1c9f91377895a54a35789728c951df53095a9abeaec17d90904b9f46f4dc4c28d373e91394c0c2568a94bec6ba270b12e518c1578304de7d146bf81cee0e26caf0a75192e3395e951161bc89a4eef51877a552e254a30822e8ab21579f45da4e0fa4ab0c45c4e1e3047107d9ca8c7d9165d57d4de7190698bf5bc4c4261617ed74256f2527228cbf92c6606216af7d93b0a341bec518a35fadc0cea375889d854b57c2c4b887a644195ea375b4e0ed102fd2a67939133acc92b6aac9cef9791324f2511991a762123ac8e4e49e2649dd72f519133ac89a77193bc999d6d3838972128992f75cd45dc6425c9528cde28d9f2714628c9726e4eef798a31a64bd2351c249797f2712f2fe4e22e1f1321e978c92457eeb5b8a0c9c75976579df2f1d65d91615f134ee327791d69c1c1a6b52472f496120af45c64d38991934e7616a77cbe3a93a8c13675afd22136529bc4dafd164752744c40e5e245095fcec4257eeb51ade6f01)
(k 9 15 0x20efb04daecc94c8a316eeb2167dabd232510b1225dbbe4a2fcb542c5dbbc48c660e3bc4bc65820eb5fa4444dde975b9f43264a46432536fb518fb29eef1f71960947262c942c61a2719176ef83a546090b465355189388369d1d3212f0754dafe06915bb44041a44975dccc3d92e4dc4c44d6f0b778af1363255f2541df6ad1122261613e5d992954d857c2c57c9ce20cf2726284b4e0214ad3405036887126280a5489778c949c4897680bbe5e20719345012628c898a330977885245193be032f0fa2029b648f23ed0b968ef3450b3ed01578859de2fe32912c4d11038cc061325518326569512b4ab4c5191369b4469a168c9a30316a2559242513326321ac51aee4e1769f69c041bc89345324b93e4f52515f574a87d4045367a95122d15189f12591992af8589087264a55298cbec48d3d3e8534f52a80912202232a384ccd7608cd1d470917680a4e99a46af28f137d8952248987d51c6616ef60848be44263303103928913e875a9d12d709b8983c9f489119226129b8188c9194b9193c9f48985bbc1ae792fe5689851afe06d12264ae6693845c4d31424122bf2b94f3b8189f6992f122bf75c056e73)))))
(br 146
(br 128
(br 92
(k 9 15 0x12f11ef70fb40d1e9d2bc23ca7818ab3edee8524e2bd2f9d881ced277da8c2152e518850e64ba3ca38489511984a147491e9d0d22753ea314690abc8f0b2123ed464ad5e1471f75847d2c8fa8c27d46eb256af8582e92f3dd0a97274950ee95ba43ed129592f3dda28f0eb42cee1d72f68a8e4e10a49d2a972424aabc9592b79bdc93a76859277da8e326309712e57a5448bdde623a52bdd1e07b37a75d21232dc3d033ac7491fac9414666a4090f91a5c75903aca3a476824251d8cbdd0a0a3094744a87528c7c3490a3ecea8f039cbcea3ed1f41d2a6f06f3aabd469b09b439313ad4110fa0d652a12b350d19388194cd19d97441d2a6f478308de22e91a4eaf47d2b7d51b4c12b39aac3aa6dee3dc4bc8f8e6f722a248125a4b6424bcd623b2b3adee7d4b8859d64fe33211199991984cbc4763247682f7428591273ac4523285379a449ceb40e5e7b9453a0613e8754893a9f13626cd1adc7c10b3b8190775cbd46b7)
(br 85
(k 9 16 0xd73ad273bcd313a215412d4f72764e275de698c123c19e0687889215ee9b08f8488960bbc448f756b4c182699ee911e93a43c8fac234cf74dd550a4756a7125d64164eb35c5fa6d0a1a5094a8f71278cafd221c4478eb79a547991ef721ee911ebf2592710b459a6d71e6eb0ad3ce5a3ac369df27a087bc9e32912ed1c3046d2449d122950eb979273adf685aa849d1e9113a23a93a3d2275254939ae758ad8ea16821ef1d21e2264297899d6def098c8d73ac4486734d37310b244c251d5acd48e90b12eef8489b1d71f27e818aca55d625cb59397c17d2eef79825d865a9ef2720626def1d1124649b7b96b0947a043cd2b7b92743c2d4ce45a3e160ee43a142d5ee8f4d82d6124ec0ddea513a21293bdc4260640cf72670993afd220e70f3dc04f44cbce627a9d9dc0c3dd0a4ec9d4a49d0f109274855fc0c95bdd3643c87a2cd36b843cbb2f21ef713a1cd220a33345afdd6b7)
(br 78
(k 9 15 0xa192a5a9c48788f81a6c9991926e0612d4a9a441c85cb69628e729157899adc77abc8c96e41d36a31213a4a35b847a8d370352cec799a652ce92fd3d818e9206bf859331de4d8e2af25cd30e92fc969ec0e7623e83b4c5f8d383ccd0f0d126cbf25a7b03acb5c408770d33b9edae1bc71205364d4811bc4292ad7096408deaf0de5797e2329547b0cd21369505d479465bafc4096e464bb2f2328bbdc4a8b722d6522112ef044c0d2b37adc7b9d2205469b1467bc654b270514289b2dd024bc97bdd125549526683a14e22dc4c8ba2fcf75ba247514125f594485fda4e285254d24d45d20e953dc57a8c83a16bf1467b97eb7488429469b1073de1e20f2f37add4aeb0bf3489717f0b3bcb796a322468191c519375fc2cef1ee215469b1368397e40c8e3d912b728828c15f3756d367dbdcb21acbf1f6f7448814ac64224a20af2ca8d02b59a8811ee5f9a4a99de511273bc7782899c7b4dcbd121e7273bd02b5acc2428ce93dcb23888b34903408f73a44296ebf15b26dee2dd7f19228759bc1e66f48e7e9b2dc3ae7e26e07551867587338849cce3d94451964714dad44d9e71997848d0b579d651c245b9d23bcb75f94733296318854bd366995d8cbdc7b8b75f88a4f4f78cc9e6f1d)
(br 71
(k 8 14 0x26c968c399a066990b0bf85ccc1c5f72157cec30c5f84b324ea4aabc853492d2144dad4fa55442d05192172d488852b697ad54b2721604d4d9defb3cc5ac0e5e09785a3e465f7211a649d0b34d2aef16e8c9595ac0e77091864c51d2169989b26b0babc25460e984c2c959f60b59ac26174b1094761733579314742567625617096987dcd469c75ee216609a73b2164dcc44654a5b9192d66a3dc7b944b5acc26060cf2dcec6995e5051d7bcac5f9035188ecacf340dee9b135848c1254f715a4da8e3efb0d19a97e74c2e4f37085a8e5a10725e174b2173334e624cd0f6183bdf62de7325e17331f64d841d1f258e64da5dde28c258e64da5e174b0e92548785c3c859223993642d0ed3848d128c465a291232379329b12ec325eb51e643e5685cb434616c12764d895484e985c2447d2125616488a34db4e4f53)
(k 9 14 0x13f4b487b0c3a5764cd0f45b5c4392a5197e0debb2d65e9f8bf3a52f96c9c2de5e42d7e4bc872561eeb099be8eb2ee5e2650e13b4fd2f4dda52d748731d66714e33aec969e63be0e974a8b524e8f9df7d2ca21527238eb3989b918ef5acbd47092123392711d42a6dee19cb72fc42d32b52127ba15d624f2d1325299c4c895338c94649b428955ac257614b1917f0b2dc5b90a9b45840e760fab54381be07233dd3709474849ee7dc9c4da5e3ec5da072f378914252f5fbad46254e91de85a4e4da647590b3bc9b30a7293a8d5e424d740c9393669c845a91268a1cf715e3acaf4251242c84bbcd329837c7d094da54778eb40c81a12953dd372f19e77a5e4bcee49cef9e893abe565fba404797a254e3a4872453e192891f5322252b4b491a6a18c9facad46f3243261293c652ac111f90a5e748912069b5fadc57896a069b9890b9388c936750fab58484aafdd64249d9094dc0c2a66f4d97eeb978ef09f939dc4247d3795e9b7da8ce737)))))
(br 116
(br 129
(k 8 14 0x1df3943c8792b15b94c3e26204b756513a28b748c87ca433aae629b0e2515294d9590674dd1656464409569b79b0c565314c92b4a90b4f825c5ba2cca2dcf242c9b5a9a44d89b30cc6522d48b1e426477a5c5ba2c7994994214ce3c90b459cc9fa068a2047110b9387125d142fe165b86f4d8ac9967a09bb7d0559939a53ad7037a8a4fd569b799232b29acdc26e469d6bc244d8655b85b937411de22d6f371de4d96eab2890f21e2753628d6f4140851a9a4c53bbea3c478de1026f0d28f17c292be59a29569b0da51adda2a5047a7a56274e225c9d5b83cd0f40a5c4390f484c2408f7186828527536b9)
(k 9 13 0x812742756eab0ce4e85599c9dad99e5da6c2951e0d34140abc5b89d102af4dae48e94a4e4bb4755e2bc9712f196b89b29455cc51d878af0b93c89b3444da5d3a274b90c28157c9c49d31529730f79c2c9b902136a32bcd743e26464bf26c3098240abc4088157b5d1d03299e6e54d4540aec0e7435588f10343a9c3e16194d12e45ba1677a5c77a16af0af25d3612e9b91cfcbb11657936408d12bc9b4e8b52144ba6d5626d730f2b216d0b16a429469b478b1136d14ea6e19485d3cb4a6d732779c243cd365ba3a2322e56e4745cc3d37231563455b318ab2e56e1a35b1a240a870f17323173274dbce123452b252938ab9a9c4a292b9488f55c64514d152972b72468e956243415c94148d1da288f4750f4ae529b89937253130cf49d364acf357d14a29459088b409a2a5121524d1478ab232734f9438793726f3579c24a29452acc2274971168f1370f26a8babcbf40840912872bd831d0975885198421f4f4b94d0214647d062e141a1a6c87d3e422bc8516e16f4f29a5e56b985bdc778b99383ce42a51864ad5f451473cd4a294294a2609473dd0341a2c9e322bca3ccc256f75c8812955f4505cd1e67311e6294b9958b94f88926ca2cad5e5157f278592d26b3349c8c8ef939ef4705ca5cb7abe4ef38985bce65fc2c1cd6260c64ef09728e621467558a6c9b88926d4740aec42cefa5828e8e679769b9f8b993bce12fb))
(br 124
(k 9 15 0x28af71d61e4c1275af030c1274c9819215142fb045fa75d6515ef130f3688f313b47325f654c959ae1229d7995b591462bc60bed1e22475b453b4711ec9898f32ec5a479a572dacb44174759bd3ad71aec91ae7b88f11e6f608d15f53a64c0c5590a1e612273a39e428d8257b268a1ae0e63d8ded732df53b1338c9c215e69188fbacf348da24dc64cbc2ed63477d83dca368bcc7993764a8efb938bb13a4f97ed71454596a2d612d1818af193090913cd3a3ccc98495eeb14a37993030ea48879d15a2f71ee5792b244af95ef34ec9e262268f23a9d11e972bcbb2525bd1e17e4bc6bd2cdf6f4ec0e0e9b1d63dcf3688790ab3cc243c89d5fb5e06136974cc6bc0e0e25e99344bf10a26675a2cc13dccb291332fd168f20675a126084f2fd16245eeab2424886ba147988b6b994e29d89adc2544c996462bd232946f176c18b86f27e062564f484a6693d84cb2f256af89847d6d2907947dbc2bcd6295d6146af4741ad32d7b79ef1704da3dee1e63a6bc243795e146652d6521466f08351abd3a55c4da219287136cf10e6b93635c58a6ccb290689bd4a1bccf4d94b297394ad1d5781c52f99933b79bc38abdae9d29643891116959f62652d2b5794b21d368f83b4c34dae276a5a74ab3ec4e95e5dbce4e4ec5153157cce0e2bc34b0451e0e12ec132d146095e3c8c132ca41ed467da728e9ae9d0c951d8234c4495b4b15e60bec9b478913053a34ca555c9e260e642d1cc90afa3a24399566116e17e7323e8e1f5929115a3e94724ef31a6d72eccab11ae2d4399968e194584923ecb273648b534cfb0cad7107478e6c93e857becbb56b0612ef)
(br 119
(k 8 13 0xf25197e1e4a3cdc879e6ab44825b475196e7316eab30cc428633965194a91d2ecf3448a314751aec1cd2ac935c226b2f3b0a045fa320f28f2ad5a11e44cbf5b94428855adc8f3cd65123245192a255364497e7307d839128f0f321e81add12ab988f32b23397e8cd1c34d0b47b243ceb28915651e52adb0a441edae34cafa38564fa8f1cd9219425cfac923232b5cd6216d72170f0ca25d5ac943841c65464b53ed1c21ccaad51929102bb2170f135564cad707dd665a176818c8811cd6b4716a276674394b42dae205224ec8594cb09947da171939b252ac10673a88120649e8e87a3cfa04742a3c23c5f4faac51d571956869d6535136bb136699774717685c3c4dbcc4da628cb5ccab1)
(br 104
(k 8 13 0x4d52944d232530b1a644d6e18cb711ed33d83695f234d8519829d0e626c730f2afae857146af9acdc0967947ae61747039d26165c90b2164dad6530f1464dca37b8f7878ad4d83c922a307955ab447c6f27e8e6ba1e856989d1ee9f2b420c8517e81a3a3aa385bac42c6797f236b85b9e4608d326d1e51ad43c9455189d5fc663b03085519034584f947351ee51a944891647946810a34890f33d164f8f709f4b143a7a770349d1e398594b13b0f29685bdc859ee93a8c4e8b943d2e1a491518b94fbacc60b92065eeb25f0312e43d0345ac423d3a4590a23d6a43c40e86ada3d2ef71224652d4090aa34d8b92ac6b09155972790855ca8c478795cbdd6ef3)
(k 9 13 0x42d1d0ab2063b0309b2dc8f0b756afc246fa5b8ad5fbae8e0b794c0d928788596e484812c4cb7d24f1979c4c489022ecc9908a388164cbea621f5327ea3a5cbb798810bb97d64c98184dd4c40aec4ede68ec0e3225c51cfca5c3c4be2628c489e4bf9d937030894093a28c7993e879e572eb5b891b3c8e9925dcbc8ea525cbada70710f2fd2a568204614aa64ad4d8992b4569294ab05a6324c106155ab6160f25f9ccad13a4fae56e099a795a5fc2cd313256a6c1729f3c8912b57eb781826e7e97296af21626d5f270954d96e53e16eb0b726c954093a2dd730379b5c9da5e28c428e6f7147272ee8e79828c5a8ca8f2fe93470b9a3976f32a260895588a32c43eb06ca28f27798bb64c647b97e648652e5462c447a455a2e45ca8cbb79cd4c6146650bf9aab4172a34f84bc4c8ca6aa32c4f74789aa457f4709f2be4ef315a8987d9087327d2a5197ec98582052a2c4ca990ca37a8c48962ad11e2452a232915f89a9848111f4b91e5fa4546194991761f4b93aa8c2eccaad58d1c11e39afcfa568912052ac9097a3962518815d9212c44e95e51d1ea393bcd36fb))))))
(br 142
(br 116
(br 82
(k 8 13 0x90dbc4eb4428a990cb179088b28da250457a633377c2c28ca2aec8523e161964249cbb464514e693976ef408a368c2453a1626c45c2ca5c254642d5e344b987877a057707232879352dd1989853a5611e5189d14466468988b85cde824dd2b0c34dc4e42f71ee26d2b938f728c1af0ba084cc9c5b9df33aaa74abb78a0aab331762ee66ef2dd279bc0423d365b836a645ba5630c8b4da049593669808f7276a32bc7b95e9f8a3ad8f74fcafa2a645188111e6957b443b8f719c1a4793bcfcbe4cc2595af747832a04691e55e0ca4fd0669146799e59e8b858b717222eb70b10a4dbbc8b9a279a67191368c9414cddf130bb1e67b4c90e29d0a4dd0e1ef1)
(k 9 14 0x2dc459e6136811133bd4357a64a38de5ba75e30f0b76889b2de4222c972ec909a29d87c1c204b716ef14c820c8178abda215a40bdcf305f40bc5170b26e12ed71a29b5686f1aec1136d14e88b212a32ec26e529712f01212ef1164d89b61bdd024dc3098243da2ad13622d463bc7bca52e8121e4064e99839adc80a6d1641da29daa9d48c96e3cca1a33238481de614da8c1a3193bccaaf045a05367796e2dc89a6cef3aa5c2bcef40aee0e42490a643a878a6d17230694fcbf458653c532b721228caf4c8af2fd161df0922cea2dca312f0926451a2cca8185d144d90f93880c9c5dbbcde24f0127e5dc1c799e30f10943de689bbc7797e4789b1199ca5cbe11e5fa8c9722c459764b97ed70b21e89901939138c941273655155585bdd0241c4dc4c839ef2b05cc3e26ef12e35d321df4584c2e8e42478c3c80c9d1926e0e65f17e8ba28a325d721369927e43a2de30b24e13b5542e6612e4e94eb914ef187bbe46850af40a6e4795626f23102558a0a157228cbb9bbce12226974ccf70bf51912568a724f4142cdc2134142ae44d9174ccf722d0af18083bcc29722c0a377a061244cad2268145d142154693881304a0a2def370a79e54614f42c243bd0a794b95eb9136344574ca8b578519ee610f74fd368b42bc61735))
(br 128
(k 9 15 0x48c26e46f328cb709ec0cf7799465ba944cd6e79840cf368987553a8eb26c40e7af313d81c1d6a71107859de1bd6e25e631e6839c56a9912f68853916618909d5a3554666a565351bc699076186f75d54448c338cf56ac123241e821e683d043cd2f9ac66da2074120e4266b199e8990b775a9c818f341e7e9993397a2eaa85042d0e6a26d43528d32274308f21e068f88f89a5f356092113381afc8fbdd430539a35581cbd6e4bd2744c819ac52848987353888f4d91f5bbdde6ab1e65b8378c36f518186dea352893a661ae129712f3589b8396f03097c6612a320ed312f8cbdc0d35bcceaa21c69a8c79bde82103799ad1328c26a9784cbc4f5e697bde336f42ae46092d568a32dc4093a71112839a2c1aa893adc96bcc0a368d553ac112747ab66a3cc8ca164b53377a8cb717628e162edde0e6a35b8f393a6428e4e3dc8b55ab54a286eb14b97c1c5d89b7b94645bcc205e652c9b3be5e9908f4e86342d27448fac15a89d2ac4bd461aca7758815dc844d53f3cd0b518735d8b74d45fc2dd620e872aea369c249e85197eb7a68b728cada1ccc4f91e1f3594868648484a8de72711e0b59abae5e28226d6b350ab5ac9d1979bdd0b37048a1ca352851a943ad4e851467b8359ef3f42c909ef3314e2fe670342d356e1ac61bdc4d96e45d467b89b1f451b45320f7368ee35a443e9166156a9422cc32bcac9f4458fa9b38ad409b2f9ae428989d2968b51919296a8c9ca0a7eb72829b7ba15e6f1)
(k 9 14 0x26e5bc1c3ce823ce6eef137838ab28c34d569177ab425e3cc6512740ca379d067a85778a507b8193640dde69a160eb90b94890720e4bca377879a8cf72a32f5ca043de6e77972914294517eab568854bca2a8cf760c64147195296a051c0e8b190eb40e8a7956851c6469a0eb560b4441e4241e6e133778b734e2652caf34e0f374a6623047599453d33aa8855bca44296e2454aab5687921e16f2981d543064e69899819032dc52d46d38385ba6627450a369aaa41c83a1c83a8e5aa513a4789b7991351889b4d82b568be45696e2de06464b706f4291952848dee8508f7ba95e6206855bae428cafa18915bab62640d0b089c3d035cadc1f50b216720c31328c40cfb3da1ab5de0a54d87d69c4d0308b0b1460df13a28a31225195e2be871352ab42961681891264ad21ea589adc909353c90323f0b518eb16b0f89bcda2f1)))
(br 154
(br 128
(br 120
(k 7 14 0x10348c34da28c97f1747c8fab7273ac4283dda3274881466f9994e34d2768a1572116d11a2a33dd4a43c4093342c85d6b706195e759c469204479024588b68a943453629cd15c9d685909374652345d2704175c7d462563463f277b96322c9b2bd3b14e2d63eeb22e5ac9d2af317e4c52785851a145ca5442cee22caf95a962ee9)
(br 92
(k 8 14 0x2468b94c9b2b6d12ce89c6444ca73ecd1aa893bec319371303a90a6389a3eeb21257c8e8244e5a44e332f10325caf1277d9a2a31f668a16aa274af1224e502a315e26d467515e9511748d46939178191347dd685a0909272af243038cbcc1a6d18992e2666f20675a9d3a1a283204849a2915191328c6f22675a9c97b4447d4643e262671326653c3d0997d049993f5393f34da22664984c650ab708f34848d1311f27a09552d4092a4b52e11396a555e21691cfc45d13818fb1be4e4f493a469b84d050ae9)
(br 85
(k 8 15 0x1d2c3479825ba5c8b0e984a0421d2e45ab4425a2618c31a5097996e9d11668a1249d7e1a6d142626425ee3ac939d7133dde63458291061978911852e45844e5b0922dd21ee33a4419d02971098ca2de695090a3eeb16ed712f45c4e6621e8fbac47a1e9790f3ad6f135387bc4cf37d88fa264b1ae89ba475927779033acf74dbcc75a4e4be121eea722c97c2626b7a089cbdc5fa5f3343cd72427ba862269bbdde63ccfb4ce5f098ca14759ee1b50e43d194291629c33bac6194ef72328b7988b74913212f721243ceb1d689bdd4e8503ba1439a254e9d25a4bcf78c9394be268f889cbd3987a2d6ea525e2250e21d2f75889618d744c6089b42c24479ee338c326d2f2723eeb798a52073113f4bd13091ae778d738c5c99a0626dee97c4dd2b5)
(br 78
(k 8 15 0x3449b2bc2949b5a9a3271222fc1a491b7abe471320626d0a3ee4e04d9be4f5b8982e8e6bf1274091f38ad41cc851d6268f9bdd72f11921644c6892b0b27a4aa7ede22e5e42dde738492748c698d185c8443e863dc4c1ee472f16a956b83ba2c34a9c87a5e24e9f1de96d11463465e6f112b5758689552d082389121c6b2b546586c11ae899d644cd73ae6625f1322687bac4ce4297a2640d7ed74589ca071303dcf606d72261cc7787bad4e3ac1ee6675cbc1465fc2c9ec0e334d27a44b0612b706b9d72124e30dee49dd71f0c393a7229cc37bc4eaa35d133ac41c24245a20de9b4a87525420e12852cc9e821a34b4bd213dc2be7257e962bc831bd393064e4bc4c84a565a09790a129cabc25e12f71099ec0e323049e92b4a8d768a044d87bb0ceb31a243ada249d034d8d72bceb1d70349c823dceb40d27ac9c56af3)
(k 9 15 0x3ad271a28c88b3dd7f131238488b89884a5b1375cbc6b9d653a1256468a44a59c90924f1308584bae5eb71866ba2616a858482d5094aa5c8496a33d1f68a8e4e16a216132f7591f116cf7bbcc0a337c9cf789833e474112e3bd2a50d4956c954dcb612e90af91a2644c7bc24b57588b1d693a8d6e0854dbdc4296aeb136bb10a4fd035b9133dd363ad4e8b226938cf0ee858486f75a8de615ea728c3dd0a5da95d24c41bdf65abac4a90b091d62ba8b29e069394d0d653a1612b709ec253e4bcb744922232a745c8cb0c35cc342e0675a4eb51923bd2f8cc252ac112f2dd12215464f849e628490b57a252b4a8512d54ae939cdc5aa5a28e6624246673175791722f3322e8cc0d8616ad310a4b88512297448a334c8b2be72254852946f22ce6304af1c4d3154a55accc3ed2b5389cd6d163056af708527255246828c8d31025526d6b03898a525c85244081a0955361367da8d4a6f21642e8242e5ad10e92552d4b8adc4d5e1549560b0c3a4f3304822a8852041cd368952ad64e15e69c4c3a4c1899133ed5e69c8442c85d2d5e69c244d9f6116f33a4c189bdc8ca2e98851c6612465861176f2dea73de27030f71f66896a84a8de630c7b88985ad5d3279b93343d3109587b0c7d8fb97856d0d2f87890c2ca68ada1c3c799f72f3de330925a848911a4e94e52e4bc6196ac18792b2d4fb2324e6b68b7bc4c52936224ad26e123ccc14bda212b74a5cc16184abcce91372f186c15ac9ea68f)))))
(br 132
(br 116
(k 8 15 0xf3232fb03995f478cc2c2b6962b5ef131de262f389c9c26e263be167d87bc644b5197bc4ca489ba7c9de6136af25c89a2dae49c9192f90becef5da045d90342e6240d0ba19471de731768110251d3f41c0c68cce3212e9b35ca1a9ebb29e4a9ae5d9ce465bc5bce68315e33c40a3deef335c58982ad89d141069529c9f06785a3c479ae2330b4f9ce0611ef310ead0639388539a7dee3ec1ae569852a4f91f0b578fb0ea4a90b0b19e49dee10e6585ab47d8857b91981d1c34502f3518f711e5f95f0b35c7b96e102a585bcd1605319d12fb10e5794a21d466515e3991291a0577371e6266fb2330b45c35cad77a67134b89bc2c90bec9bbcc7995b137b85fd0d4f4dd1711e4194f1855b130854f96f50c9b99e8e3bd4f79c6606ab081d3e261cd4f938954f83bd0a976b8a7a3c9b2469390b8ba8c1852aaf09b91a5de6b9)
(k 9 13 0xfb262ef10a5dc643bc93a32fba3ae4d1097a628ca15ae10b1377887842bae5f131468184ba1f4389bbd7221f1368adc40a924f512485721164bc4da22424abecef2424ac647792f43c978cae449df63de32d1a69211277d94177a2422493bed1e3ed13226ef255573112a27b27779f643c37bae26b912181a1e7b890c0cf736890c0d0f41c6449df62de2626ef78c82d5025cc4eea24efb0b987c647589d87c4d06d142bcc25f3d44825eeb398eb3ccca95988658c87319464a2e87a273d1139882ad6b271e7139ea241cca3858a37984ece66bc0cf39ea2697c65de19426e27ca285244817bc642ac3da761e2765e4bc18d3b0f79c4da2c1077a3289cbc1dd4645bce9e3ee46116d17b8ef3ec77d5c899de68d0e52112ef11948962fb15b4ddee7db451e3ccfb162608d3a4bbc58982a489125e8b25da23acd343c971315bcbcf3449ef131a643cd3428fb4bc50e9f134b8c144e067bc6556ad))
(k 8 13 0x22cab26c67bcc5c9e689bec33e2619f1317657d0de649c5295e5ca7c9fa4e4fd2757bcc5294557aedf70b0fb12b312df134d88f25c9b2fc673cd8627cbf6b835c834f29eab16f37528479465509b428ca6713e795cc0c242af12f3f12e116339cd4a5155f33040abe8abb7d8811c495256fb30c3cd0a3992e29c2054a8b47853916f32b55e2949b28d9f137b8fb0c156a8c3ddf653d1345a6c4dc55c4e4229cbb1e53f1569f91e8b9897144d02a50de5385f1bcbf45b5ca28f323e2e204714dcce2b69b5fb0e07190b940e321731903cc84296333b49d3185b456e26293a8c52a32f73ac5c9d6263213de330f79853c9f5c84f9774f50d372111729c9fa9e8b5284294a6714e4b916f361c64818f39f93f22d2a2d64e0bb4596a95579435c85da2cd10be6795f4309fa0cf32ed162bda31952c2dd2f1)))
(br 128
(br 82
(k 8 14 0x3442568268c1c2aeca2ae9af3156ad15e45976344fb518f115e51c9cbb7990956c649d976139899f73b518f1568bb7983ae422be265188b4ac1c899a24abcca5857c4de2ad8588c9192767cb4672a313a1a2a317695408951eed147bcc2bca347ab64e5507886ba5c1cf3579073cd2f5d90923256c9d46ef08499ceb272254f778a2cbb7987525468ce54607a30a8c37aec1f437a565e7323c3e9074abc5323c478a8cbb56a6c344eb898eb212ab7b9391332724eeb14d84932f74e86b84f43e77214bcf71ee43d5389ce40d630ab626f14589d204b912f9da262048393b44399722e45b309f546b7)
(k 9 15 0x2b45b9d24248ca0e7d51a045b5862261248887b0c9790f4bea70925f270a31365ba5ec2a9a5f133e87dc9c7d87d26d171356a3c205869884badc8184884add22ab16e578811bc8c90b839f4fb51ae44e9025c85b9d2d73ad1314d5b9d2b99991349c4d95ef3226c13a5f63a44e9366f1d279a04939372361d54898f144e32282b29564e17693a0e1630447c1da623c9d2269dbc4838ef49dd2b91194d85789b51bcc89cbe4e69dacde44c266270b4ec25e2612b5cc4d09938b942676e927615e4bc4d27a0bcc8c9d6464ef848978989faa64cd964f2f4091f05ca5cf18c8b987cec5ca1e4dcb93c63e85bac698998584d9a6978f8b987cc46990f778818590f466cb09153608fb97919425e674c9e8e424993a444c8b30d27488e984a7493a0e12737a8c4da5dd2b91d249de615f6722d3b1a685c4e0ef1918f109722de61cd827d11e136f31470778cc44bd0b39837a8cf31de69a161cd0b22e328fa98bb25e739bc25929511335ea630464cbd1224e979bc8f87b2264f474e9475590b44d071d689bcc5d9de44e4f2f40885b044492a8f10f74aae620f69511e585e66092728eef74a2449d2344a6477a0e3bd27798f31df2f15393976954ca061225489a7249e5ea31e62558220547370c198961306124bca9d0469936c98984abcd2f192c193a3cfab5))
(br 132
(k 9 16 0xef1f677ae45d99252c64d1112176a34a8975ca320957584abad2e2e696a323da625c4bcec326274b102bb77c1c09789a6d1224e85bec5dc1d2a204a5584b0a55317783dd22c91ee810973e826d2e5d9f7212c52b4d8c88585191eb593d854d68bcc077d96327d1d67b8ef51ae4ea2c33d2327d20e77ae43cec23de9ad152adc41cb7a28b734cef4c4899414c5deb5448d33bd27102bb077a06c2c91a63ce2624ef37d840aecd383d2447869a3e0f314aa643e8972ec4bddf658c8418a377c64688b12063345328a3992ef2166986b9e73d77a247d881859a6d15a8fb0ca7dc2c40993192623e67a0df3d328872048f83b4c83873648bb09d9f6494b8fb30977591a67d977470814b9762ece6c99e84b90239b2632ef4ab0449cde1626095d619482bd82752c51e558859deaf2165bbdc918d73ee166987ba4489a2d6e28c64abddf4b136699de1629b34cb70c960bbcea34cef3dd2332a5c1bcca91aee8a29693956910519ef274788722d56d152ab4a292a254de3cc7da5cbb4088116240c8c688d131ad64e09587a4f470bb49df649de6097adc3e266f21e2557644c5792e9579a0443d2e5da4f234d88912ac10b54492aa089560d1c5d8a325cbb988fb2ed826f24e8789712aaf7989b514a0a557681778ad1025c95a21eef12f13b29d56ee9)
(k 9 17 0x5dc1c43c91bce261025c9844a9722e54540a5cbb83a6c3ce1e35cb983adc9895e253137b895277391134da5c29d02bb83844d314d8a3a6297619d45d8b1348ab98a5449c39ceed6254c3a3903457dc643256e45c5b95f23568951365bab5d22bc8f8b752b45e616e2dd5a79c4c5b94515e51c4d5aef1025b9131ee2be26ad23e89adc519ee89bcd4ad185875ca50b0ad89cecb72263be7719089ab5a620c345d6f32441bcd3899d6ad458eb5d88117212cb938a4468a64388c29eab55e1724b974710af26d02e905da6cb7748d32dda29912e4588b4389f976994d8b77586f1325d48d5ead32d145c4a4d14ef116519a642d5f1356851adc9b8a3418569be26d36884fa8d724ec858bb79c8422e162be77138ca94519a644c56c8cf342d5e48c85a46af5d917758858a310ebb25e469b14669ae4a5a561df3191abc5190b4b95f1313242e2eebb3847972a30fa5ca5c5392b35835c4e16af22e25cbf2bc9f85bac9226d0b10b57976ef267191de2c2a532617179d913294799bd2313b7989dcce27190af3acba1854152a470b216918c215a6f8986f75b4d169583bc46095a2b4579c5e62b498bcdae1e6552d479a95a235da605d9e6d760cf42bca32ede7312b5de262b72b46996e5a92f52b449e85db0498bcd2aef87834d2ad712e485234a8b7246d368d144c6433709b4b976568b734da32918615ed1a2877ab4d1528d311f132bb91a6c778a0a2f2b48da6af4abc60ef9))))))))))
(br 90
(br 134
(br 100
(br 86
(k 9 15 0x4590f1315efb043cd443ca6266bc0c89bdc3a8ae21d2f779a640e87091f681a168a9a625f033dcbe35d2a34c22a871d53669cbcab9a74389893a1e7d883a867928d2f81a6cd724e7d843aa49b818a97b9a713288a349c8587521e4eaf12e28c431ad3642d1328dae6784333d0f0324e6984babe86f738cc4579ae8994b44c4db4c8991357be64e1258ea5e9b35c779363bd1626da7138184793549c6791ea943c4c44c7185abdef111dea19a624c97152515a68f898979c52712f81bbc81d0c939273bd4381c74889529387ba1c4d0e0f610c57439c43089f1bc87819e48989740d0e7d0d3478974391f5191189881a2b3126b091464ba0745979d53644cf729644e8b2709923c87a587551c944791d1ad0c3ee4e2644ba4e8a9d5372f57c043d9174988fd147bc0c7b9171343843e266728c4ca2d3640c91a5689a5ca31de8b6b87b865899ec870aa891134d9de859f48593e3d86b3dd32439c55ef1)
(k 9 15 0x44d528b24c53a24348fa40cf7619036ba5444d5b47da657a6c52d5e699521e46990e448f3254d91143c672a50b34d2a27c9e8819bd3d3e86f3ca6c9e9123aa5c87897206699769b9786986b29d5f311a6d714326c97a6c251da5a1c3793e43903618d36b8378d33d90f4d84a54e3070a4a6c26e032d4264e44e1e42cef224711f6871de202754d9e55e11f4dbbc4ec753c887a6d0e4ac05a643c77a16af2128eb4e0e44cc3026cea77c4e5a3cc9c7d8791ec871367589849d453ac4c3a9e616af08fa6e4e2bc8fa6e26d30ea152fb4390b57bde228f10f3dc8ec0cbb4390f3dd862972b3c4f757884ced590fb57a134d2031d0afa58af899ef110448ca553d9095d85da1caf212737dcbe4e20f1d09e23e714392a1f72f7bb0c45b5d5223aa2c45070929e606d78585da544799441e1e819f61951687206859112230342d16d710b908adc4cfbb0a123ec6b20f0ba5abdde0e7012fb3115e81c44788f11cc8b8797622301112f157a066b0f14491f388ca224978671e8aa711957645a1c195de196060af40cbb97936027920e2637d97a2226288c0e9a954da6493867c4c5dc243291240d090cf819ef1338cd43891344838b3e76213035d9097dc9c1033c5079dc74e2a90893d86545b4d0e2221f739495024c99448de27ba1629cf71ef2742df6839c4899f63c68652d3b3ee4e1e33919f110e34b85835d2d0169a255e49ca924e888af78c4c22d9e4264e54c0c88b4dae224950894c8893ac0411238a1c889d44be2a99809e31f07580845a129fa530338878c4c45c0d2a6f0f211f9da3a8923e79439452ae859152c7277dcc5093aa3c0f1269ed3253489a167da642de85cc5f64542bc9e027544abd36a3))
(br 76
(br 97
(k 7 11 0x29687c8c3ae3a811ee33c441ee5fc750243d0147509498753dd051293abed01978499d50117ed7748af3ac57cac7b95e711d6958e2670ced788c9c908f79891d80843a0a711ae9583891d35597493147445a4e7b99c45b5e22a92229185f9d4d78188f06b9191340526678781d57e87a4c47cbf80c45ee9b)
(br 93
(k 8 15 0x1273bc78952938a98194524b03859230f997c9e12870de414e94bd2625e74c149faae40dd311a28fb27ea89de81c44585119f86f3c92f7d87977d3492a2274c16b24bd031074be46f9257110fb48eae53d0f4bc952fe574d98837a53031f2454e9a6c8e1249c499253793f55e230b0de21cbf4993f88c0c8fc8e3a9b0828bf8ea0546a18815648ea0a25af90dea6a3abf56495c14ab2720a0ca875fc2c5f844afd0528cde415269b9288724c43c7442d02bf0aa54937058389f0954fa6c839079fa3e87018eb3438f85ac633cd65059397c49d5743844c04954dafe22eb0cf458f623a4041950e71aca0b251278192185ba52f379254bca93bc83c2d0221249d0b8189b78d34496031d91923207590e31d1594764647d174add7511057587b1e6072705f9fbbc4394f3be423bdd20ce9b5fc2e22d7)
(k 9 14 0x10b49d03222444ea113889d489a471d127889114764701519273a416cea9311d8591d89c45ee05b49a4623b3f3de227527e069b054a4f235189b42e06d70553d9114064615a930553dd1d11959f620e80d1d11222fb101a3880cbd261d62313203234d8931164dc8c49bedde35c3aa026bc147b9013c6964964f1d1ae9887515b313086f48d421dead78d34788ad475ee28e4e0f230ab4a29d6971185abc404794d8a942d1640481a3e23b1f0ab479390185c948e9521434d4151d85c1cde2971d1054764a552a4829072a280c963b0b4086b9046950c6b256a5a871f3dc1d62627c2bb5d2a131abc4d1f49c47cae029b1167b92a0c33180aa48e895278d71d51d32c2e22eb101979037781127b40cf788c047bab47cc3ca69df091118188b9192524e81c8c819ee45c46171d4383c6469d89329a6f44657270de0e2432026f88c2d5e0f703088c0d16a913b22e06ef11181c2daecf)))
(br 64
(k 9 14 0x3dc579d70b12b7b8f775875579def90a5a1cf72fdd65782555e55425863ad035ccd43455e758f716993a06d15cc1475815759545d6790af15f5975a1da22bd7f1d1a24d6025c88eaece23edde3ac389734f2fc2e66a8eb461647d0b6987705c9dcaabb1d66b8fabf1354151d85b464a216414fb391053ec04809763e45d90339cd64b091398983e67739698202d12266b3985abc40e0a4050949493c4c9da4b039ab5d9ea31d630ceb0eb28ce2d75485fbae16698c37c90b34cef075aed4630d0e718e8a917252d5e6b84fdb5d70b172d382c1c5d8af679864051d09f6897eeb12e4f85d99d2ad70e24ab0c0be9325eae254979594eb94287ba1c3ed0b7bae419e4ec32567da1661abc27a672bd0e7b8956197eeb478bb0f78ba0eeb12568c2c9390185a2649d13117036bb3d461277bb3c42da22270b67abc19e9527e4e85b5c2ac4ec05ee4ab0c51867c9d055d9275787981ae4f60a3808ea959f451abc47ae4759726b849e0247d278ebac3dcce1ef2706d93d6c93a3eeb3aae51eab0a36b91f3ddd68e84790e51bac47cbef7688eb1ec8fa1647dd6a33ea7da711)
(br 58
(br 136
(k 8 14 0x8191d7ba6c81b5ceb1d64d8909c4fabb0af3a44d95f2b42e4e7b85150a42d1e7911ebf216abbddd6d10f74d8af3e87d6b8568e2f720a4b5277b9f5d62d641216d71277ba163de3eeb216afa281e60223d1f42da238d2d211d64dbde3ad30f747ae426dee44c2da6e06145bda4e0fa61a5a3c42cef30ab55e15a74a6ceb5d83ec4c5f93144dee9b1ee898793dd1eeb0f749d134d8f71ec8f85abda2226eb3dc75a4e858f6af04141dd2bb5ca4c49c3d91f0311e47e26eb688979de871ee6b8857588fbacd72b685a1e8a3de3a9f0939e5367588711f3c9ee9b8e91d44c414f7ad8f7a6c9c3dc7993bad728f69aac56e061df2128cf78590312647bdc47b4c3dcd30e27b51a1e261de89a8c4f8549df3f22d47036b90b2ec4ec0c4ac4ae26ab47b4c24d0af75c87bc2c44b4c1127b89a5685c9d5ecf)
(k 9 14 0x479d2d120e26ca174b0c518ef478549ed2b8292b07d23d47137cb3c678bf4f8ab3e45f99f1d56905748f942449da31d2e4ab1ee1ce4ecf0e274a3a7cb0d1e3917e33d5a3acef1730b34c51e06cf5190b12138b0c81b3e0e217071a70320e74b0e5240d0b12f2734c679a6a32561c5d652ceb33e1669c1c5c90361ba60a49ceb34c89b3cc37c9bc4bd9e1c449e0281a12cf51867bbe0e28c5f88513e7190c1c6189f5cba65228cc37cc8c308eb40d051eecf388794bc5cc1467bdcbf8090b25e1572782b4c5590e5fbacf7688b911d27313439256b89ca255ecf51850dd642da74b1d63ada6f71d6bf20210eeb4bc4592f1368aac579033dc21e7b9ca87131f72f43b3d5a35d092e468aac8083da8501819eec374cd43e8af4497242c85abc5c9370311d3c9eeeb688b9105619d65caa43455e5c9d70b1f2ef8382a5ee40c57be626cf1d64595e2be5e424f97b9034bc34abc57be51d89b4440e261855ebf5691330c53d76b9176899865cc15d293))
(k 9 15 0x41d1122247ae440d46d720e49489cd46f519012ecd788a1c41c81a4ee9378710f69d0f7809ae9b256a988b0c3e90a378851a66f928857482e5d3271ae1e4715cc2c839d29ba38759ae5cc945cba66a3acd71ae759c435ceb699f43c83dc9cfab988a7c4da220f3251255cbdd0f3ad1e0ce9b136d110f4d9f50a1769b30cb974a4c3450e30c9b34cf643cbb3bcd383889976875189a9de8721443a255a1ef1d0bf7588726deef11a6618bf75c0414b49e3a7975b4444c5d9e44fb4e4e24e8fa1d1375849d8626da71d136345d69f7b889c9cf71ee89b4c7ba260f35f8091f3dd138e8791a67d4fbad1e405132ec4da3af70f74d8cf89b4cf711136619a7070d33e93b2771343834dd6791de699f53ea30bb0f767c4d0e49cf71e4bb4d8939e49324eab75ab4a2f921e6987d069c95a29f5189312b93b3c7595e2468724e4e495134db455a35c33cd3389e268a7c959d60d1a59d69f859a60eb858d73ace29fa38c32bd0f3ad27071274f9862fc9589b6bb0de224d0f09393a7c6990f55b5da2e9828a72745c9a20ce7d274e29f21626e0642a4c918de34cd12e4714fa8c24c7ba06cf1364fb4e621d681a1c81a4da2ad8e87b0853db3cab1727595e136d35587b9a7131a6b91a625616af678fb3ac26ca99f9d6414e92fe4f2b6199c42caf40d2a40d165192740d8612a4bc9cd33ad56d72064fdd67b90b49d5e3dc42e4eaf5f95624c28e068735c93abd9ead0f74d8ad0634164e7ba3e85a55d624b0b07981b5caf67885a8caf216f70859a8f7a192585bac7bc9da221ce91d67da16a309b1e30b57a4e819ed7223e2adee415ae0bef775a1449da2428fa8769a7e2269)))))
(br 142
(br 128
(br 120
(k 7 11 0x871d640d0e57b2428d02688bf3dca39a92b1ee51cd45195ad1938264ab8fbad2320a5f9ef2b133034d8a3206bf77c9449cde4992b344ba214345372552849d1e57b0c92845a7f5910f5138b450215a8727e9b15ec312b3892144b3d32f3)
(br 92
(k 8 13 0xd11767b92b81bcc4b890a7e49aa479bbd76698d381c1c14741294205df3d4ac9b7987799ebb1df091df0334e0e85266112f334447cae4e4d52b40c8193349d0351b4616103689d428da2a54d8ab69c94518ce3c8fa04dcfd0ebb40cf7368ef41c319a72b1a6939ef1f0a3859a6d1408549a73f1a7030d381cf434e07070c6549a72b1a64964e2a4d381b44ba147273dd03156d31a64be4e23e06d13ac443a87b2ac55cae4e10e4b93e5d08f27e065183469693579d6161d5a6c1)
(br 85
(k 7 12 0x9e974cf07126c9389b81a3d8669903067438f2eb34da32514381a6a30e7a958d34d8819eecf448d3137031d64d92740c93b4d0e8f68c444d85d20493c7c959d681a4e8f38847a94a924e819274fe229b0814ba0620443975d67168bcc30c449a2eb31823c9675174e223e9e88f68bac445a28769b043c8e20f28f698444e2d14388a8c28192e750f744c9988b4d36ad)
(br 155
(k 9 14 0x43d8d3349cd30a12e9924f88727ceb34d0b07092a951233c9f4250a0ba649c43e64a893450ea324e28d92216854fb045d98249507699074f46790e2ec90b3cba8b3890b0de6791135d5e1bd832724685bbd129905d8d43b91295895c9d7f250eb549df2f4c8eb2ecd325e9aa4e779a73d10b92afc92b454613e519f60e09f5288943853a245f75aec75a4ed179a048598633cc13cc9b2123466633cc114ad1abc2d4649485a8c85b064e137130994da4f2b1254457e56da21d4c9265830b578f315293cac9b7b89b21c81216495114d99e751098393656a65a6264548e24ca5668c1cf324e648995f9a6295a3250d34c87ca6a54a1c979529964ab415785a4e754993b64932c175a3c265ae5789da2e1c5e73515e28caf27c2cd3a589f1868f28cc11a699398931f24093211f2b34eb66bc943e6e22fcea30d33111866bbcc619322aeeb49b064e9d)
(k 9 15 0x5f9a22fe06345af251aef302c8e273759aec112f24e4da8e4aa524e8189b8384498c50d029ea0e710e29b7986f23d82c3023d13276190b057d764a97c9d7e41cad69a6493a168fa5e216eb92879c9c79bbcd31e70514349cd3519e6eb9e8eb2bca1cbc57bce56265111de38c957e0674f9f4a913e713bc3ae16bf152c334e0e444839e67168885081174e2990bf33cd3428e234c2e9c533072069a9a3110873c8ea42932c10ef24f2b17f0317e95bad024acbf3bc9b10ed3146597c8811d4a568c940815da7cc333e0e1a29b20e68a7ccf519827d3981c5114db0ca50f6568939f58293071839e6344bf9283a9e6619c622810bf0c383c84e2994e8c913ac10d3838d395937251114959221cbf2a434e0f214c8619d4994e86497eeb20ec32e9c44e902528711a64d90e5fc94ead11a2345e634ca91a6850a1b44ea409c60e10769936f992881136f91a6a91523ae86939a6d1888499d4c9609f49a95234ccf26ac10a5c9d0ed13a95d4d434ceb3eaa5924cab51f45)))))
(br 104
(k 9 13 0x40c3c97e2943c9d6070909b34e06f9055c3c57c9e16295a642d271269b14ad381c1434c759a68f7c8cf136ab0d392d1442c3ca6c3ab4e4a8f81c441f3394463e1f3394444393acf8990b216871a624e9d84a0a416169f1366990385a964aa32168f869c7ce610993843a3e161028f69aae0644c4dc75a7443aae4b2703aa1e4a89b4df213e49ae455c4c81a4e205a73d099a1e93c2d022068587325e4e815585c89bc9d5f0b49c960ac10ab3489d23c47b3c13711928d32229b89aae06788579d7372ac95a6e92c9c1571f7592795a062ae269b7cab47881c67f054b905939d60ba60ae44daac47a942a516cf8190522282c9c8589ed1622eb11155972788ab01c5d68155bc67a3060b0f8f89792f0943c4bd26eb0978488787a0642484a22ab759c421e1e28c47d2dd61bc52a3c84a1e070b1117594f12f2f4fe0612eab87a6c829059f8794bca34e8b7ae5370b63392eab84c9e4a0de67a8c8884094b1f78bac7899e2a49b55c3e26f30eb4f88f22c75a4c22ceb9b8a35ca9552294415114394a5ca8ca5abceb85851a2c87095a97055ca3da707)
(k 9 16 0xc11d7492672509b578a975be44d622f726a22cf754893265114dc0c40e221f29b92857a069956bc45789b7b88f1d469b3e0624a79d049eb060a444f378ae488a7a8b840b069210255d253592840c9460a74132a16095a92ca40d39fa1c85a7c3db3e22b9818a111328d0367ab450902204ab88c9481a12b9798a33cc26d433d10b0af95c9de64ad3d60ae43882bca49d2e54249c712e5822069597f0b1725fa572740c960a1731127a4fc44abc93c15035cbcc2fd134c90364ab444532408bf93848d0f0f4145fc0d36222872fc27606a39ac95e2d70c340881b0d36859a61a6a71f3131a62a521898d353cf433da62e8d31cd326094e20a67a74991095d9a661a04e34913d8989326692ad21652450be5a725a2854cc413669c4cc260ab46192633d52858cf6994e51c9342cd392a8481952698cf8589f20690a64c3a395549502649c652292eb0933255e759769b13633d165d93f75aa42bd25828bf24b0575c2c84a162973115e67a85f2d39b84dc844d95211ecf69c0ca49024d88723ccf69c242a440b4e8234d8234c389a7498789b1532b34c388ba52c28caf3acfedb0b90c1573070f39b95608b81c45e20a388c2c27f0b34cfb072ac7cbc66242484a16788f167a8c177099bbcc38839a16aa2ecd39b93b07508559c4979465fa8450be449df2409272ad122ac55cd48138c443e4bf8993d28c4cafe06f19289917e9322285a1c26d0b88a3c1369350a229d089c45a6ab081a1d7e1ae8795e81c4d92f15690908926e424854a2153d40bcc818815dc1c878a31e4d3818a3176214a385d3c9baa8519e70326c879a64fe06ab10343de6bb9ec4572ef)))
(br 130
(br 78
(k 9 15 0xc34da8a216cf6b8714ac1c79a22608c124ef37d80f72b93bccc16b94926d0b83ae424ec195a1e0c193cd5e613e95b04389371124ef37d92b04bc3d869b838a31023dbcc408f6c107b61a6daf3d103257274783da572742d9e24d8249c348fb3920699a4f2b5f8b918675a125c9c4304bf89a130b0f761a6c1649b1ee727992130657277d8c312b999d70b83850a56811ec5253540cf68397e5653519ea3c9e56710eb838995fc2c1c47b61a6daf2521635c9324e0df2757893c2dae995f8959cc49c9c4cb5c1d526b96088f1ec88a6a7108fa0889304f30e63891131a3e5611e57a24f72710f478f69b61c0424e0d23ac9d26b935d82424d713249c9d7ee9111528a51d62428f33d727512b899d70f83824e9ca054644d3260cf451932264e260c95ae03ec9e22eb35c60aac399455785160e6f6ba6602404d710f6baac9f295d2d3)
(br 62
(k 9 13 0x71204f110b49d3990bec49c87a6d8669c0412768c4dae2a4cf8082859f1317649d0b67893a05a7019c87dce4bb19e69c042e4813c64e4d9a6d792a8c4adae30d2b809a24ad1309f6bc945c88f28d030134435e4a809a271939130716bc9501047c9e5689b453644c4ad7289b4495a7a44d9e61c055213e6ba5689b44479030111e4acd7256d152ae5a71125630cbb1772724eb97d893bc415f2b93881a0616cf2563ac7b27e57cae4e2be16b96b84d8af93b0c859522be4e5da04494cf8fa5630e4ef11129ea56b980840d1e47d1378a6c173214b54aa90b99095d94a5b0b0cea6a7a27c9327842ebb0144e8244eda0a54793ef725e572768bcca38579ed2b12aeb8886bcac53baccf408eb13ebb1e287b0d3644c80819d0ebb5c88b1170f68a94788f35c8445172b998f3758f11d6b987888c3ceb80b0d52101679a2af12e0f72d4ed761cc691746f57ae41e6af4059e68c4c2bd725db5c4a52d5c94192a02eb8584092b47c4c4aae440889c94d14787b21435e165da1c52e7287a568f5ca95a707)
(br 150
(k 9 14 0x3444ab0423d3e222b94d8c3187372e51251055b4536186b918288aad120ce3a4e61cc674dc452a6911e558cf09b37b0cc12ac4dd16027489b5c9d43ac43b4d1e49c80a6cd388a644d9a624e8f0bb4da260234d110d744a8c444ea8f5c8a33cc34d72798d71cd468968a9427d82202bb30532222e9346521e660a4a891e652c04609e6d14089b3ac4db0c991366191549d5e75a4c75a04929d23cda35909f3cdf634dd268c24495a2a54792512593b0449622d718252c044244bc9de66b892a3c54a4ef352b45566d1866b8446565d8c379bec578d37598707071304e644556d74a897bac34dd661a3c75986ab17e698d325c5fc9cbb758951a6996b8950e64b9c4a961d1454a96021a6af1a634d3255b5c3c89738a4e27eab54b0dd2152f3060a053eaf35c5591ea56888f08195a7c970bb4ad020af60a232b4a88723c9738cd4409174a913404e99a8932548f9588f68c9c1cda234546345823ac4792a7325c4aaee0f0b11e20e7b20441e02872ed2ad306888f95c062221f01177117484a901438ead343c43a76bb83aa5725d)
(br 158
(k 9 15 0x2bc849cc9b112b924e378b99a88988a1c508388f26f44536c30f25144cda309429094784d9e5729f13628c3c536c318288aad1226c889e683bc52a690d31c55e6b84ac9c47b4cde0f14aa6cd388a6444874a25a2444a10de3990b0110141d0ab9146256b942b45360822cae42266b9bc5c99e22890ce2e50ad169a9427cc3127749a293478e9788d32bceb35d0224c68a3c35d2780927499131e2d737a64879e6609a6578c175899305ae812a8eb44c43d034db5cf113260860b5cc617ef14da243984cb5c4db0de2e91ae2ad36d1349113a430511559d30f15e939d226d2768bcc688e930499398d1558c1284d134d02d7848ab0d347ba44da84549a6749e626cd326f2747b454a6d1d2305115c92b30ceb405134a88f27da213eaf3ac559e247b0c4f9e644e1eb912a47902102d110278a84176f340982952a895a03335c98e6a0c13cdf66ba8424a79a04f1305ae9515e798f32bd0f60840bccc16bae45c92f4c855294b95187baa3354fde645d352ac4292ab960c042e6ba256b92966ae914647956172f34f92652b464e43c67c0433e0224e8f68a94eb0f143e0e1e32b749453c4ab80b0c8788fccd2712b49c3cce40442ba475c1e7e405eeb95490f157011d268abc23cab80bac4a9324089955b5c8888f68a9410f26ad7889a2a54383454a345572b1570f12755c051e20f014aae5a65d)
(k 9 14 0x25417f27508bf38a0e0e2ab3c5af251e2549a634d5e1532b206f36193542cd36b88725412a38cad8669a3c54bc64ee90af2a4d308f958f179c9d4a3c4ab6bb443b92734d0b1de4a42cd327c970f695958859219394c9092160a232b7d899c5c34e4b0f10b3ee9e42cef2703c98257c9d2634d1e0c193a1e7b4acadd24fd33256f71ae95b4c7da562568f24e4b276888f25c8793b5d9d6a911f9f86babe430b12b4792ad383ae4688ba4284db45e61265598721608c312661a3cf174813669cae2279c046ba2226cd779b44698c134d5e4d8a1305d6205af2525226c44932af30d1e30de2e9ac8f118278a243055e3cd361e6ab6bb44618c3398c324a89a6de2e934878a6c6991349ca19b8bb78ba4699e68892b49dd22ac8f1ee3391e9b12747b4e4ad152878bccfb11e78c1c88982224849c51e1c4c1558c311eeb3c60e24e81c24264e2ab3c5af25212495562ac47abc4292547a965612555c24819ee93a95e62adaed11036b89f84a4e294c32562be6f271e687885c0d279bc251e49c19e5649de6c320643e4a264a595a4ed778ba69a6d)))))
(br 138
(br 86
(k 8 13 0x344609a215ed1306269309b3ed0968aac839f67787934cf124cab7588727cab6b857a4c4a8d149994779366b9d669aacd20d1499945798226ceb6999e1e5a28f1d6404ef979d2ab3ac440d2d17595e3047dc2496bac89abe4e44d521560f2ab34b453611e55c2455c4ddef9087758949e2874d8bb09541d1385abd9e1e28b424a38bda16a988bac809f6222fb28a88c1c74a0ef1859deaf5f84792937a461de793a6229b1014451eaf69a6421e062228712643abdf60ea9b21e0e26c4c4e24d8439c55efb2226088798b5e5226c4d89b57bec2a4d3758d3578751f29a9e53701478a93ac83a6c42e0eaf12a2553627e8754b5de2c9)
(br 62
(k 8 13 0xf33ec83aa4798eb44e0e424af3064b0b1ae147253ccc17d8813049314290a6ca9839a275041cd785c94d1948d73bde21a7251a67d9df3113ed118630d1f012e869a5e4957e8f24e6bc84a909b42cd347b44ea212ef1a6d10a3698af34d2d93c041ae75c05a61e70920679b5ddf3d40c443ccc17d8a368851d8d2d10247abcc180879b0cd14d83cd87015481751e4450301698d3226cf3ccc177be4838cf929a23c48f146bb27288b453609baed1183cc4839e635d2719f3d88c049c90b5360e40435d473788b455240c79a2c3c51685a8c8387324a813c54679aedde1f2a309baa73d7793768c4427b114083aa1f410d13aa1f1147c1da6a5)
(k 9 14 0x20e95052b5caf858d777875c1da7251322adae222a961878aec95a0ed352ba4759ae49441d16a934d4ad1129928a521669b244c5524d93169ca60e0f152a8501798891f6778d7558ab4acc434d562aeb30126252b46222bcd709b34b0c2ed36698af30e2299107699a29b842cf643aec879de85a2de2a57484c94aa11111def1348994461252c9488890a5e92a3d4ad10d742454b0e223ecf12bcc342532284d10a968a3c9f8c335d16f152ba69a6d0af15ec31a509798a90c37d9e234479b5d573519e55bbc758d16b8d384a0498880b0c45b5d520ab79b5dde35ceb699762241c549a701212ef13661c4461a134d1127491198888bbc80b4e126d0d321e79bbd5e2a5865d4c8f308979bc4535e24fd5221da707137888c193911549374dbec1d679a2335479e241c424e293bcd11368c11169fa0e88aa488a0ed32ec0592222445f6d12065d8fb68ba42fa768788f19e47956850cf479564c97516222ab9fc045591e5088f2ae0228da22acbb156d136a6c519162c8809cc815dbbc3444790f55ba6060eb43a3c4de22e9282a183b4d4b3d04fc45290d7344e988aacd24c488c04e93a84d9d68f4a523080b0d53114c894c1c4bc88cc50947c05924c4839de3bd471111228cef2a51e55c0422546d15290112f80b24809a2f90fb4a9d3592221c64a445d234c712a5a269107648d121695152688ef4aa3c77aae23310ab23d5268a94ba077cbe029910b7785da54d17d92711e55cc60311101649314262294c1ca093d88909294ab80bcc2bd0930c7d8d384cde223ecd194ba4db2d)))
(br 150
(br 124
(k 8 13 0x92a63271363064f091531104489f1f68f3ec46621925d9e6892fc52d5e26c4dbce4f1113e6497606593c45e709928af08760c255aef1095683ce129dbbc1934b2ee12d39284da7cbb1de549a67d1f62a66669cde630710f75a124952b4450f08f95abc2b5f70912b3ce4a15687569564e24ef3257112570f4d92b41da6d121e1ee5f8752ac99325371f097a6ea61ef119b9f44ad1e4e8a33ccfaa593847a5e7d1117ba5f0f26f1f75852a8c7dc4507222a9a3c30cd388aae6234c69c94a5a66978d38393756d4393c468b01)
(br 136
(k 9 16 0xd7212569132950944c944492b311f62ee0eb91352254a15a5fcd68a11344cd5730117234892a27092e502405134dd4ad11d20bb9bc249594675976b97d82e4c37dd160225c80abc809a224d72eb1a2f7898399768989f2ed72fb35c988ad2fe8a19e892272b5cc0484a266b90157840c9449c4dd6d185879b5c7b867c4d2579b4430cbb79ba42049bab7353468a2272b3e8479b468847d7e565d1139aa56755cc064e6308130df695a264ac9abae86858f317f0b4d43acfa5cb467241d211732b1d642495bad3ed12261d6f368861bcdd280cd42bceb5f89f68c2e963ece90e641d0140bac42c6d39b5c83ae57612b44da2344bb74bcc3cdd2f70b0cd4d1a283cd2b2b344fb01939c41e697202f72030f6189f242989d2809d480a657e26eaea424ac1d01648e91577da02749cc74ae5760e69f15aab0a31ec9aa568a6c688d1226a5a4ee97b9252b4b9344899ae5dba60e15b7bc9d1335c1362e9b557311279a9a21a3272ed03450cf3a902b980b4c618c9898d106f61ba5e634435cc3a2ba60e26c5f99f131e67bb0df634cd10ea9b05d34d56d730d3108f649027d08f268fa2ada2a5808bb1d4518da408ea21f3d10b9f9dc43c1c2559e23d572b344bb01202f70d133cba3dc438bf3f33cce3a8cf5dbed72a924e52e266794b699092953a44d0929444c89c2d9269a3c80a262ee1281a98d72ec679772715e67976fb065988bb84c2c2247d9381f5924f95b4b2ee12d39b8c927e69aa442513678929d2809cc4f69844c9b47b252e27cc957d2c26de72712a40aee8a212c10892b612d35594b26d133ec52d5e4b9470b13655b4c3a5f685aed72ef)
(k 9 14 0x3dcfb41c61a26879130ea79b0ca3854b4cbb91b5e0e99071608c15c883ae4839e6d11e660cd50221e799ae5da246b8e63ecd7939769529a38ab44d88bcc541939a6e90e63ce4e4b9762ed2640bbd3220eef0ef839074f9e74b1e7270a377a0ebb146838a393892c9de6d1528731214d9a7070a59079da16956092540890907989f49e93b83a551e56bbd93090eb44ea65493a558c33ad13408e949461926ab98885a74ab4fc7492779d4c40bbe122041cd2a549032ba292b3bd0b0bb2a49a992164d9527791324b0b68a8ca29367793b1768744c89a46516169da8d53075282252b61893db509113b6bada2f305d4eccf9c91f49c40c4c5d79a966a4bc97a8c4be264ae16c12169dc1c759454265e51875d15091272a6c2959f5e683a049391349489bcc89c1e820ef485830f44c77c1e7649c89aa4758ad89a429b3be5e2564d90938bcc84b04879458987984ab66a42475a54a325660c4c44cfa5289295aa34dd4c2be564d8af1f55b4585a3d9301)))
(br 86
(k 8 13 0x2849ab044b9ee81b44156952869a2bceb256023ac43b5c44d03939debf78a644a9294c66a1df35608af3ac93a13352560212ad71df0312b011464a9df0707da4877a2c43916554ac4de2c92a626cef1033a932d3a287593634ccf2655f454e9e21aeab1f4264ab69cc440cef206d34c8eb09368779369917664c243293a559a52a274ab1ee2bdf63dcae10eeb26caf478d755cc41c592274ab34c266a4c426cf242c9b98840d5679849d424cca1d64bbcc4dc0d566968c4489913758fb15e75b46123040fa8f2ad831312b8b8f189abc7d9a3091827b8d11a2479e2af8ba121264ca7421d82ab3c626559384e98255c9cf111144e4e78abc5098309778f110324f093a881aacf224e81aacd2d103cc9d1e78b2536f9)
(br 78
(k 9 15 0xc32849ab047b90349b445c9aee9081b46167883cdd62fdae61c04689ae1a3291aecf51889345e7099aa04839de14790d35ae147909e2d774a0207190d36129907d0fb2b3ce261d4f312a33d12688ef348cf3ec9c4f9e6809a3455790142c1f53ebf09980b4c55a8ad1758f326b0161875b442657e3ada29f1de1d5a30f09b68bce121212560f4d4d479986498689c50b49d3e5d24e6783dceba5a064ccaf93b4526755cc44405d62bc79bae263ce124ac2657e0bf3aa134760bec4f9e657a12d117e578af23cbf61c049588f132bf28ec17d881688af11e5fb0e02559383ccead12ac47b0d360e63ee4e79c249b2bdde227391332b27c5792775c05a6f908923c47a6d863c50b10b51bbd9e28c81276959d68f1e6424f7478579030151881a3d41225d30b11e225d251a6da24ac51b44449721d48968c4485a0625727889271130368ba5a6a5)
(br 62
(k 8 12 0xbb30485a04f129a41c146812ee7aef26e0229aef78a940ef83a54e225582584ef408a6b04535de8f10747902f39092125442cef15f2779a041d6874092b41d2a2bc83bbd0b26cd390a3e02137010f39092b070af4ec57c4e0eef78b2430ceb808c906bc86bea54d8b9485a60fb40c29696f384cdc908cf3ce07451ae89bc5de20e6b9de873dca50ba26d2711eef64a54849ae5c88f3c493a1683ae493b0ce321a68c1256af3dc95bcc95a522fd314068b0b1e22ec479e29f5f98664a6c18257d151e35d1378bbc27c77a94c9478818eb83a9572d3aec447b95e60864b05f62be0215e8f19ea30933ab048ba134d2a889a0e819d483a7c7bb0c8395e101939e51e78b25364cc99a2c41d9249de70911311e93bcd92af15ec1778a33050119267c1c89830a9484b260e4450780a3da6f9)
(k 9 15 0xbf26d312e4f13a443d0334d0b74ca4284d114278cd5d2a50d1558e978869936d10eb30df621eeb35e0279d4c44a023acd726cf368aaeb21362ecd1859a72909b61889699a2ab988f11e6d152868a567b92b79c9c3a8bb3dd4a9b09b0ea7ba028f5588723d4ad35cc443bcd71d6579aebf1df074a855bacd71a6a5688eb49cd13dc95bec909a7075c8bf127798b91a2f37bc445f9a26b8bb34caf3dd7234c298eebb3454b0b1a261845899699cdaf031ae5cc3dd23bc69c1c818d383a84d17c9271c45fa0eef78894c0c5c9ae35d3223cb952c2c478a55cc3c6b85dba4d1528e9879212fc52bbe0ef1142688e91d2918aba3a7c77c3c55b5d3234cb928426de6d152c2495936838af30c4795709448f71de3393e1ccab6bc24e21e2d71ae84b4c26de626daec37488192779aada2224950bb34d0e7489f7ba6c4b93e4a9747508f69936a55cc44db4d1a24492a484950c3749e26b887a3e134d4c883bc4445019a9354ac259226aa1344699de2acd368c44689de28303445a6e91464292119e33d1335478f73bd5701528b91a21d6f313f033dd729b156ef212212ef8890121e6b85f90e8980850b0de709075b5e1215602b99aa0461a266ba0244c81b0cd778861a26f10e678ba4d21a64dc6baaddf111567d8d3879af4d84a642e5e66887ba065d887a3da6b98888f0d15585da1d729b3be0234c7790369cdc11f0369ae5d2a536824268b4d4b031ae08723d7255b4d4b0f2063a46ba64389de692e61e2be0ef11d6544635c8d74c9922e48f15647bbd4b011023caee89852cc989881759a4558ab7592e25de65d93eb9388af35ca5778a5081b5cbb4390f4051eb969c44bb3d)))))))))
(br 86
(br 134
(br 100
(br 87
(k 9 16 0x9bbf43ac04ef1fa9b8a29d6032b09ba03455f9ef0b0757b81d68afd3be462651528a989d6168b113778a37e89ac4d0b7b8a29ec438f744d2f3a8fd3de8a7d1de42dee42dfa8b5093508b264e285bde621454c8f7459944b5454da96958f785945899d6224ec8723a42ca1c4e8a8aa65e34f0d64190e42d2b4987ecbc809df57458f711e49916f132885a96ef4049593185bdcea285112869594389bdc42d4288bbc20c896994552d2723e57019a878a032b106d3083d65e30b8ac5c1d5424bca352d15389590eb5b456024d49aa6ca287b9a8a33ad0e26195152024bd427569c249a8a2a849dc04f17e9de4d880cd4efa593b4bc518f235d2da64045155950a22516032f1fa93afe5622a9b256114f628537271363d9265154288bbc4768a24c77a65ae1367b24c4da66b6f189889c44fd145a58a32fe4f0185c94548a19c821d42651e4711015fa5e75a28989d44e627350ca3889930832a1c831ed4245c8c9849aa5e4f3ad15ee464ef18477d2e1208750a7745043a86533526252cf74be6aaa89ca853109326e5f01a29d45190e4d96f56d0b50871988bf0eaa30aa8780c964e21c41a4a4962642d27add64328ea8cd150922e1d6162970b83a4b3109dd65457ec062afb)
(k 9 14 0x1fa5ba2c3aa5c1d516fb12f3dd2e25eef45c0c47875458754bb4c2655240c934589925e3be068b084cbd39ba8ef96a5cea50c69a3c40d3247aa44469e8ba129722e1a72f1ee819a7113aa2e8a1a68f1de699e23bcb781a2c93a1640d6e3c511778f12c2889d5a69792c4c4ca4a3c516115a5a5ca32322b74b25dfa8b8494f117251464d4ef459948c93549c51d0ce21ec8b77c26061acaba2a77a5c0ab3584a8c284ea4ca2ea912e9ca2a43d2f818389547d2229526280a2275549030f7394bca5c45de8b898c719e4bd524a52f77c0c63947273dc478da0f79793d1615c652327ea4e7551c25f687092a6486a5899226849d4c243c438f6ef4be06495e20431e31f9da52514eb2519e3ac25a6145339a67d063d3cfb2aa1c3a86731df695548a2a5a69c4c1d50e28a989d5624a8753c8952c43be267569c94a5947818758984be06899d62a2c48990715e5e7569c252e23c6125a476063c62641d13699bc3788a9e51efb0613a90719457378899d51e12a3ac063e44d9f0951851894a8cb11ace2154f215cf14a9bc4bd570f3152a91f4a87da265732a1c1f72f2aa2a21c989e3133292a9910f91a164e5f642d0f4be0647c1865e87c8cfb0ef97c0e123bc80c5453cde77c0d0f2c24d4a7d1481d865f09899d5169b1264a8998189b0de54a55a64bc992ae88881c9d0b988751e562788791f458945889d5a7250b181a262c4a58b1979d5a7094b8d312a43c94438714ac2546226ef12b45d0ba5bf48b8ef89c24a293f84c0c42cb744ca3216bf81cc46992b42d1381c444743be3a9dc96064ed1769bc516d7))
(br 88
(br 107
(k 7 11 0x2dd0b1354450eeb13a4d89f2760621c9b51b3c4e883c8c93c4d2e49d0744d461f48525b1141dd61366f44c1bccfa29c442cca4450b3cc9606d1126206714da160ea9b1bc93778751e52725b0b3bd324650b1267110e953be2e1370342c1e606ef9292f41c8ca529ac0ceb84aec9287d1bd360f2ef3c483a5f094b892a7c915b8971033ad2e4fa15a2d3)
(br 117
(k 7 10 0x87a2c859174261e8f9350bf1126b0f2231f43aec88889becc61151ca22991594d62a0e6228b8583ea3c9ba268b5bafc4790b4983892741a7e8e23c5164e8724e859a685ac94544c4290620d1e2150f439a84e54543c7c3aa7c1d53e42d1e8328b1324e4652728a9ac7d1342cd37b97e22d1)
(k 9 13 0x85a3c4953a93125859f6870831e64aab10b4ee4ab708355899217255bbdc2a325818bf3c6163bcacc95f6c70bf819fa7d8831254d52e7977aec8b8096979dbbcab276b792b4c24aa3678ef0be4a9de99122444fa34eb32506f77bed761d47b97c51cdc4adee81c95a222b372072533c0df033283b26497a1e8b3a92a206794b4819964a454cf25e67c9467a55f6bb116929a2d398a6c4599e3ec819ee7d9c4678cf7b9e30b1f651516ef638fb0f7ac888c0e8a711ef0b68851b3c928798a8a1262793ab45363dd0316e81d1445947151ee2dd16bf09b7ba062071551b3c4b49d938f722af18587912537a7497a2dde2648f2748b5bb1c989173bcf1ac851936cf88b4cfa16f030ab9288b5bbdc8b9e27d88ba22f185899157250c62bbec78a2dde12c990a28b5bb1c45877cecab9288fbc62e22d6ed348c4c458a322d0e4d843bf4b75f99e16ca30977ea2d8e28648be4388ea3e922fd075978757e8cf83a6d7649448cd44bd436392f679c422a74a8d9e9b11622deeb71294bc4591543cd58eef898ef3dcd133c778fa49d0e1294d64e33e46877eb1c91927929198389112532a6c32a1e5ebb7d947276b71365bc8c7796e439154da84258de5b8add14ad8879bc549591c644386f17693778ef3453626ca15bca45f8937796e25e3f1bd363bcbf33c50d2f32aed0f35818a327c8b27691877b1e6a4ed6e9119e0f222c79accec3cca4de2527533e461dc7910f459d4cf9aa6da709)))
(br 76
(br 74
(k 7 12 0x81bf50b45b5c88843c4552eb10b424939fa859be621e602789451d685d8493a166f2b298a8b4b88abc6b9360f29b1bd5ecf079079a6c8c3ca2698c45364c48590191d347da5649e4622e171157b1c404f10f243c9d5e5447ec44f16b87925b11758791ae17e677595e2bc9b3cc468a21c93a167eb5c3cabc21cf9328633ca6e6209b2bcf34d25a40cf932a4c7c87113679a6c8e12bb)
(br 138
(k 7 10 0x17e97c9d0917eeb0ef49e4a43d559787922d095bc4c3c9227883c68b0b1a278c9d5e206b73be1228e22d6ebf75d348190e3c8bb0ef74a167da464e1f72724ed1107495f73157826c8781bbe1225eaf12f57b3c9687d1d542c708b2bd4296b462729)
(br 146
(k 9 15 0x33c49e167db1c23e914068a49d2d88aec939034d89740dae4452342d5e50c47c2c85c45d649c8f8ea9b216af6386bbbc2fa6ca1a1677a5c6f15e6b9ed763ac9b49c81c2c8f9274751185b1cad9ae4768a88aed0f4b093abd9e116872bc30a6d2b6381e5370124643bf4ef49d762c3014a42ee4e9118e678fd49d115da1c3c98e1e4875da6e072f09d2be4e52d2721e75c75e213b1181888c0caf678f140c81ca48494793be42ae4e28b1f78a071163c4c4d92742d5e1dd11898a3927272864dc4488c2dd610b309f69b0a2abe165d1034da1711089a07114dadd8e26c9d1f695a16af67bdc5d94711f4ec45d60917c881bc5015463b6b1f678a3a59475d85f34710175d644991da88eb98857a4d4778d0caa31cbb0af80c9c49d2257bdc488f749c7252e22eb1d66b89348d221e49188c0e164242ee46af21681b5dfa3c4872069117685abdde42d130932167748c0c223036ba2c809e21947d28e859dd2245bad6ebf)
(k 9 14 0x42d432dd2f47c7b82fe2ef1579ae7596f2b2063a4c778c8c14357b3cb77b9f63dceb2bc9f95ec778c9c54501344a249d07206b716f433c90322c48e4eaf20675aed4222cd12ec938bb85ba422c912a279b5a9eb717631ed649a465bd0de31d10f49dde44d277d89135c67c4e061765fc1e12424eb21e84c4df2216af17f0309731caf439d22bd7f273ac8183da17273ad5e6792719e85cb58f13888ef44d273ac89a4e44ce9ad8e96bbc450d2f1171143951444cf899115fc0c3bd43438ef5f9d3098e8f73ad0349ccf15e42c9b89b1c8985fabcc78586798f0b7b8d726e067597c8b2164d9ae31d0313645bde2675adc54511345d62dca1226d1544418e22de271181885a851154481a26b77b85fc2c89a16e915244d8f111765ac85c44a895f236396b1d657c44935fd0c6b9363dd1348adde31da299424ea1a48d1226a19482a57e35cbf5dc465a2067dc9c49d5e75afc879515752d9384d9e607131d649d0b31d5e0f3112dd36f798830d7468a742ddae20327578aec450134536791364bd5e2fcb775a863a2bcfd49d032065785793d1163c4c8e8bb84911345aee9045b5c89bac77abe2250afeaa1ee75cc44d96ed14047595ea10eb2bd4268857a86031d1037485f9d240e275532852dd657afc57b1cbb96889b5c7e84785abc819769b3cc468a75))))
(br 124
(k 8 13 0xfb3ac458718487557a5448cfbab94b8383ac268623a6f42484bee5e87084a4e3b8ca915d8750ba911254acfb93957779a55ebf25e4be4e44dee7589a9a489a6a8a9c47557b440fb277587d8fb4ad5e6bcd40f2af3de57271277b95e9b0a59467bc964e10e519c4879e66a49434a1424f6b7b9d686eb68a7c7b9277589ac2477a2cfb6390f08fa5cf32712f93bec1c52e4892743c56535a1c7cf2eb24e13b278892f498eb25f2709135c3e6b1368aac424d7948879ee1e4f793b44d79584d956c7093428c73dd2206942a6cab4bb446b8f743ca255a2e26424929f48b75adc5d92510ad17b8d112a92aedae24f1724f2524ed157834497a862ac7068ce53654bdc2749b68c3c424d1085929f5ee2ad8e4d48aa6c2864a496127b5187924aa157c9e26226c7152849358aabdf6cf)
(br 136
(k 9 14 0xeb8b97c55a2c5790e1a7174881c526af21c55a44cb350bb6b95e489d67d86baad169509f2add6254971de55a2c796b8689c49f33d5e3bc518bb4b8bb459c479438f1194bf24e898ef5faad2325085bdc44d0b03678af33cc734c89bdceb8b854bdcaf3ac42cef89b1c2a2f72a303898a92555ecf7d8651d6850931ee9732903216899d6f74297da23ac6ba2693a062144dc4deed15b8eb44c75bdc4b8f20a34f90eeb1a6899d6f742b442dd0b818912ddee47d0b216ab2ddd652c85c9d5ebf1a6226857b8d3226ef0ab26e2628caf21616f793869c4cd781b3e4a691164b869a5c7ba068b5b881a747b9a6a3678d142cf70713dc799291668c0c7b88525cc710acf388cf116c77795313438818d37bc94514f2979d223d0b34deed111696881b44f20ca3cc0e5e344679a30b13e16d9efb7bcc43c9de1a2790f32f81867c2d037bc7422cfb6387d8faf76788f99ef72067968c4d3613a4494b28a77994c2bf10b7bb449f246959f64b4fb898a926c2a66e97a26fb0f220cc30b7bb3d5e21689a4eef3f44a8b79284de8ad1748bf34493a8ecf89c0dae2ec548655788723ca2a7cf247caf8984f0caaf23c45eae11e6922e8fd15a69f7bb442f8fa7d88b5588b5bafdd675)
(k 9 16 0x15e16ec7898bb6b9c41035bc4cfaa108b6b889bed5e26d8e1f72f2fd7608b3c9ee9b116d75bcc42dcf22ecc225ebb1eeb738826d6ec72ed4309098c0e5e748932dc40e4a4955f317b92f09b24cd2f704dcbd2626c7d5bc0e261265bcbc24cb750c4c2bc9b4996ef784b4442849bdc49aa250cf780d147ba03358b943103498f71d6bf5ba449a8b742c06123dc7ba45010f740c3dc819d75193aac75add2249d033ae02bf0857ba0642c34d0b0398a02cf9290112e24a794f926eb1462dc97a2665a285b9266506549a5ca31e64b0368867a8c40d9f13042c959ef7044d7e8b0ca3cc960631c92b3ca7a4ab77bcc45c6067b8a88b789857afccf859d626da6f716e75885b1d0e31d370392857bdceb8b86f1a72984a84758cf4d9a62fc3ae12b712f84b3cf234c95bdc63937033ac4d55f174254301097758a98190354475c24a8a87013c927049a6e4a80c0e5e0a94999e284795bc0e2674b44eb1d))))))
(br 142
(br 120
(k 9 16 0x1150efaec945b8bb7788a87d15e4e8b7459c45b9e64abf6b893c9422a9189adda2f910e899132225bc0d7e26cd77485fb5cef21642ddee92385fc0ca78a99ec4c79a4616e4395f3717e4d95f2b858ae952c789ba42fd53011010df1381b468a10e7b914898c72ee06ef07ccf576d72263ad566b8ef13a7ba4c759aeb78185b9dd11ae8eb1de5bc4c7ea4e5bc0df2bf21e2de064050f938af2470f045955ae4dc0e7a35c81a6caf1365b9a67789b464a0c72fdfa6992344c5d2fd53011239e97e89bbc579361debb16ec721c4ad1348d8e9b368858bb879543b916579366554ba415f0b74b462a9922e1f5f22dc43aa6062a48b8fdadc540728554d15258094540ca2abc89a6c28755496068777913045c0eaa651fb1508787a567792b44d318193310e8b7ca2e8527e7e83f5168728e061e6ba1c44293352ce28b1273eabc989e5f3256bb24256e93bd762dcf721c51a26ef638929e481a8d130578df0b2868cc3d76e9226748892ed46efae8d710f40e6292827a3ec780d2c26d8ef71de6994312555a32ef63c4c21e85cfcef5dba4da28c792ec4ce26ef7c82029bbce168b216af101a5a322ad4b85a444d90e43d0b0f6b7106d34886f18485c7c5bc3c4d9a65bc944ee1ef3458459855f130464df3f459274655e216328da8b24e8ca461ee91a623d3642cd348a8da2a5)
(br 99
(br 82
(k 8 14 0x21c1acc28b14244e822de6645dee850f647903439032ec9591e3227e81a1d138587924687117a5bddfa48ca0a4b2b40d366d22a81a82454a1c9cfd8b89ba4e97bcc97c0d2384d2499a2248c43c0e4a425e648cb195ef3238a118457a25fa44d6e48d364cc84a2efd24681c96ee52d0310e18557331fa23e071717681a4709a1cd499a2e928ab5b936f90c22de2a28c91a1e4e21d137c9090a3849842450e42d47277988f2164da1c2dcd397a26910aa4da8e06d11038892340e021ec8aa2c264f6214bb459234d9e65e3f51504c9e4f64f08667bcd0b202678889e67b034391f26c3f515919e68b0debb0f633cce206794388737c2d4612f50a831544626ef)
(k 9 14 0x20268be48a8f374888c25de3448525715809a442444612ef0de84c04d244481c05f249ca90ba91c042a953031352a936f968a1c2230b439234d843a8511978a09f49b898a9112af125426168706192a129b80877c249b74854a168727493a168f0f27ca6da2751423f4ef3a8ba88935226ef1061d309889a4456026888b496225d488f921625eef81c243a9f20793ac4606d14daac80879689033ccf91e7018985d1ee74855ba6124bc418ef133a5a2694891322644c30bde02143132067968901424d1749d4808a1c04e9848e91e5a2694dadc858a10873796f550a18489155850c260725149488bf21d4315087aa92f2170392c45de42491bf489a227524626ef388a27450fd98877bce221366d50c55d204f49cf2af26c2dc5d2292d54d1415e52e4e4dcbcab1222ed0e4dc0cda49c4dc0df3250d34acf348d13969431580885c44928b789be49292524a79939272de5a4b62b0104bd3701494f221725438b726e270368a6481854be62615e4d90343a844590344d3685c45de21525112224f6495154cabc1e4f64ca6c369151532313235937032a845bdc3e9172342a1e02c9))
(br 85
(k 8 13 0xfd14a489137bba49aa7e215230122642c4dc041c5224dc4dee4949942489bbca58184d612792023be12851114ca4447a95a6cf11f8ba124793342434def25759254244249e450ba8b4388b117351a66974b0407543c461621cfd9992724f0b16e42c4dee404ef101428e22f906450ba8b126889134056e990930eb1145a1e06404f911580911819f28b202889134056e9908540cd22dd330975afc899134b9a60b74552e2de1f137c89121e8b12628a87888889d5361d56e9779827a4e8ac043691620327488714ba1c809f20d23aa7e6a09f8fd162222b012e9e47c9398f89abe61f13758888bb0149428e794d94b3d1361269b1e45d9284d9e6032f10129f2549891528459c622870cf464e269830a44935b89d28e794dc4e06d1)
(br 78
(k 8 14 0x10308f7bc0442cfb133a4eb09aa4af93f65e43e2674b5c7b9130fa3e516910e225637c1d16d78192b24f0b57afc195357c93349caf40ceb037a6e067591157c4ce93ab4444426a8534c25d623309103378f91d27584b5d8215e6b9d27568a7c404d23acd73a87d0ee3783a92c3a96cfb030ea8b1f2276429a6121d516eb5fadc244af4981ee8a428a32fe4a690e9509d61207b92681a864af90eaaaa4a40c69a06ef2a68b113e8d71f2711d215ed71af037ca8434d038995e4dc44de0579af35278a34ae4ef91261af133ac0da2cf1d25160234caf2270309181bbcd7222e9679391268596f4b282d711388a02f70a949e5644616af1458090154bac555256ba8244c77a27552dea5a132548a223ac48d1603035f815f25ad9aea2925819e480cbc928a934e8b131ae79ba5a299)
(br 71
(k 9 13 0x1e52d4244264ef325a3a4abc06130b2568591324b2b80bdc458917b90b25685a655e1f2848751e48580addd6bf1d63e4f7988f94acef8888aa16a33dc1846d52a2aaf06d5292f8a9353e50aeb80b243aa56264a57485b9d492885649b4a90b73ad24648eb358087ea133b77b4c42c85abc0a275809f2eb4990b10aeb64b045290b27c4664e1851549e16a5518519d30b5785b9323ac05a627a60952930af439011e75b47c328c28c8d30b51a95d6d11ee819033dd9e699921faaf10acf324a2136cf324c242c51d32cf1d23dd035fadd220ea7ca4cc960883ba484a072520e74c54749d5a32902a606cf10b51a26ef2fc85a262be561a6cf77ba6823a4206995bafc3a5323bce952b3d221134960e0eabf8cc0c819a6ef888912fc51922cf3243a94b350554c992a98089345d351d610195a16af202eb499d480b258247c84bcc6989375c1c0f393a954616e3513e1d7274c9547592734e96753cc040de4333c3aadcf2136a551c0da345)
(k 9 15 0x133070a37e850a949908784bcdd213252c250b778873bc9eabe0ebb1163e4f71221df714d622af2167ea0ebb4987bc2d3d1fa2a5ee759dc7ca163dd2384c9c7c857a2d53114cafc7b869bf44cd16f96b8d3142af212eb8390b22cd377b24528853787e9f29b2770927e96a130b4390725afd1fa97a0e23285a6ae9126ef79c25763bc3b937076990925e6b9d2fd57852c43c2e1242ca94cba5eecf087528a334c69a16af08724e5e24d5eeb83849d4aa33ade622c67a8df2d10f96b93d779070deef7487bd1c368af549bd7e3e485ba5a22849b2b2871520f6a9346b21073b0af2ee0e7ca067b9ee8e99678d71f21dc7ccf60e871fa3cd0ba493342ddee90f3579071fa77ba57644c87176067b8a92442870743aedf2cf0d742cef458715787ea170717685bbd22bf10b4589122ca98195ed149845b5c4588b49a4422daed301f49145be6261e69174b456e24a0b75fa2ca32a606d71a62a4d721c37a6e070728222d42ef64887109a38285de7e9b4a9176f91e685b44de9910b579823cc57be5a241c85bbc22aef74bcc839def95da4c3cd0b4cc79a26976887ba45a6b71ae8c90b12f2b929ee77b24af29))))))
(br 126
(br 82
(k 9 13 0x8b043bbc43b5d1621d4628477c455ec90836993b42c4abed5e20c9d8e985a1d46cf122508848af8ba46b233caf19e57bec1be2ed7142e90ea419d251bbe82bb091748911177dbdcd30f34d9019d8e924f0185a8d9e3dc779ee8b1352026d7d9eeaf0b0cd5f680a8d928f11622dae0677dbdc3cc0cd367aac6b91948dd22072506d439470110e58bbc5264a23e8b4383cc9546d7648953a441ce9a09f3311d2112e9379013a50f3b095c3e828891510f0f47e7628ca58878fa562ed75dbc4859230da3cc443ca6b252062261643e47419886d254a1a57411594aa6b2505f9f92b57c5e4e1771749c5da4f0b24e5dc8e1250445c444d6be57d8488a06566ba9acc4439464d4aea2b599884d63e873dd4222c678de8723d632510349c8711198bdcda214610a230a8c448da8719e799ac04ac8308f359808459bd6242c8f216af0de33b3e820eb312be22957d92307b7987b919417dc9c4bc3dc9de649df7090b18489511e2ed16b18cceddec7)
(br 107
(k 8 13 0x4fcd4748953a57642caf20ebb40d7e93081afd16b70b7103458bf548cf4acdcca266bf55c4424cb72571145eca0a393c5c678bf4996f03929111570f9a8871bc254f15d8bb2759e22f035fa4cb72ac8a0bf49ca42fd2667a74ab3abe45053a19432c947529e2ba56522ede245c7492b291252561e8bbc45da06cf129958af25278aee2e252bb8587893b411074593b2981afd262170307992b4d6e1a681cc44397f55081d557e750af40d7e5da56229912624a88a645190b5f9d51628d0343849cacd328ca5a5685a2c2bd264391f4f5193bc184a12ca6b25459965223e8bd1447c5fcae228ba151517e10a4588751c5e8a17e453ec95e2c9)
(k 9 15 0x12511445e565d95626b177485b2acbb779254d5f6b1087328e96792548cb73e46516eaa8b7929157e991f6889f233d623dc3a652bb12a749113cb1d3231c639e492a8c4b962494f2ef07963bed921f6c70c77dc44f912a34c8f8385db3df6b11ee698871f26f252755d8455d2b712a255f71163a66629b182678935d831d0ef37791f4452307d9d26522d14229427cc9421d76954c82ac8a7ca143bd5663aba7cc945598e950c745d23748bf26c5d87912e939b58e877dcd562065438711f48b4502c4fa45ae9f3252144381c4a13293342a1df62147921e03356490128c88bdcaeac4aa9def905599ca3938ef2ad2e21632a8d9e25c8b146fb64891bec74c9c91a5d8e182651d2c75da1c48d462469711ea3648c969851b252725d8e3bc9499474b1d769b3ac242fcc1498988f342e8b013bcaa8679948f31e622fc548f2cf27e8afb889230bf49bbdf23a4f907da0e654a9d3293c47991545df6cf1f68aa2e1f74549e1642cfb84afc4e9016395231cf14a831d2afb12ae9949f26f27a06594a55f68092941d0167892a63292757e5c4a9254ef22a4ac058f2328a2a515639152a66e2ecc74a9274f5de22a1d68ac780c453249443becef22b370ca8a8a33aa3c46451c55f6c71018aa4af10f125685b1e024f4bf7788acdc8aca44387d9e90b456b2c77dc9c3a81f48a3ad74f992893bec1d58f019ac24958551ee450aa791f48590b639ee7580845994751e424d16bf7781ec2aa1d8e710552b9e43bcb21ec9924c8a54a6a6513549dee48d1912faec449e0b29aafe2a2fd52757dd1592af)))
(br 138
(br 82
(k 9 15 0x2167d86f21d4669885bed5ec91de838ef7d8fb15f071073aa2eefa08e99aaec43897a1dd641d031a65bc4ce92168745885a1d46216fb57b44858d38393510eaf7db3c1038ccec89a6c46612226ef96c2d461f6b14044c6264c5115188b58c2c2c5163e5469b64833a130308358bac74a44232753ac3a9034b4df3b5884ee176f74a2c47d2f758fb40e763ee4e40d36494338d28385a8c1d2fb8c8e985abda21de611de565d31114620f6f74b45a68f206226f92165bc0c1b50eeb226979d244ce9859135ba2da240cef345a6ab20e22e9206f5190145a6d0b1172660ed3649070f3379b4879f47906da6c6443c6f256af74c2c57a0ed31aeef5d90b21669a8c838af7cc4c36ba5a2f105592f4d96f137c913233091134291ed38189512a7cc945886f244b14a8f389c644c52a12a689633b2ba9ac4d1e0ca50a1d9e1a2a328288a551357c2c928613454633d2a11696ce6269b7d84a9f2f324689cbc1e69191e124be4e3ce271909528df6426069188b4b430a12689332f89a6c978264de8b89ade02246fb10f0b0f3808f324b0b40e221bd4622d622847d9e74f0de8943c24919f61766f1ede7270854d83e9951e264509f50e1e6fb378992ac7ccbc4d52d2f8def345c4ddec7)
(br 100
(k 9 13 0x18efb1f7271033ccfb63c647d8c742480a068b18efb8c90927279a2c63a72fb9a8fb22d53132064c90f40e2613331789038492b34c4ca1313113b2a9af12069384ac8e124249989b1e0222c22cde4fe52404f947a8caf8954c8a3133134799ec77da6c7889b4650b2168f15269a16f18390951456d2b79895916f34be2649d0991b1c6991754bc60221d3744d250e241a26928a349c9b2a5359b9944d61628c794d8809b5528f1064591e0ea8f5f84d471449ec3e64e45e169a9d5460ab27143192722859e99aa50ec77dabc4e4af7d8af838889254dcc3072622a54588962fb2628487513284a1c51a1e69a987909f9a9a4549a65d26a75a2c051e02ec7de7010954cc1de2eb06f24c444ea8b1468781843a8c84a2df226a8ca168b10e10e4f1bc4e6270f1528596ebf45c0e521463c90b2520e9298426d2b4b8895792b699bc5b8b787837aa4b779a2de2d7)
(br 88
(k 9 15 0x1e6e90ab18ebb79bbc15cab0968f609251f220c6d1764b2d0ae2e8f931b058efb1762828c8f255b46062ec94b4e0e26ebb7d85d9a6ef3444a576fb93a6c5d94633c9b0cf518e95da1e6a2dcd319e85a4e9abec508ca29e43ccd27aabbc28d077db46521df0b0964b89aa52d151bec535351a30ba7837c65352de763bd0b4388c9d537034783abbcd1232858bf77a2c4d8d133c21e6abf8c88777c0cd3558e9106fb106ef1de3ecef1de7dd3c7dc8e9a7d222465351e6445f6efa793542d1991a1d8f091223c49a96f03458ab26a3bd230307d4da5a4d612a367843a8c2dd164d49b4b83e9bc43936cf51ca49a916ab6887dbe481a531942c23e8e918baef01e5de9145a1335609a63bd0b16577d6442ceb2314f7d8ab22e5e0ea36a2e7335041a2cba42455a2e6a9116e246a32465ba2cea106911a6a30ef949f23bde68b2e8fb2dc79bbd2d34eca7d63c4c4d4f15d841e17474442ad16849f7350851e51e1e475226f145add7e11113589cbd2eab2164989b42e22424459d4799aa3da2eb135848931bc4d54687818eb13543a8df230424c8748c0cd306f4d90e41d26bb1223bd3543a8c4257668a5c1368751877be576579483e52ed15588c9debb34de2d7)
(br 76
(k 9 18 0x33c2de0e77afc89b4469854becef3455f1111675be412a9b7d8ef5f885ba493bec3a64eef5d9a612e3ed5e69c4da209549dde7488712aaf7daec5483bd073eeca91a6d76698b28bb07152fb57b3c40e2684854beca5a12ef57afc25a9722cd38990b22674bed5ed132ca42dd0b81854c447c9414460e80addd651d111f72728288c2d5e2a59e1df412830115e75c45a621e819a69b20249df669a16af25e49869cbe22eb68a3c2dd7e34da234468c453644c77c0c85a4e49d135bb4485a262de062ddd6bf48aac02ea560e34d2b42dd277abceb5d913107898a5c1d1185abc8896eeb5f8d33ac69a4e42e0eaf15f3d08b24eaf7c85d15f2983c4c57893a449b2be52e968bc4979d21ed7e2027dc8cbf3a45f9d2979765a24622e229516e40d2788a46e94d8f9404ef1368086f1371177a5477afc508ef34c9b88ba6123e4799a61372791c04a5ab28595242ca95f9414452afb2162228793bbc959273bdf63ee522a5273bcd388ba55e34c3e9d4939de69939859bc87a4e859de69c8c939253ce1619caf22dde699743e936b71427882a5e6754e68e3c478d1cba08b77bce463a4a93456f2915e458af22cba2bc8b9188b5bbe626c7)
(k 9 16 0x1a26b821d0963a84c13466aab0953894235c7dabd7e2bcab6088995efb1ae4dc0da293045aa445b46261d2d14d82fcc2389a28b6badc2a59e5b8819d669b4468b3cb7a28689965221cb76383cb45562dc344b734e1257849b45d68f1de57a123a56ec710e3c869b5dd26892aaba686527c93a126087968aac808f21e5d2b79a87d0ab809df0f1562addf2510b34e0e42dde2165489f77d15f63a4ef78abc858f212e3cd5e45a4cca2ecd3788f334d56d7093689e222cd134d56eb2e89b0fb579522bda20d12a516d75b89b09381b5c33df6af9b99428d0e0f2d14d8bf5782bd0e3cb45d68f1a234c40cd33cb45362fc22d0e34cf2d1758ef3cdaeab1de1f7310fb74c25364044abed5ec73ac449498e4f9564f56e2dc679a28f127609a2ab1de7db1e9a35c305df0911363bec9492344d6e4f88744c759e556d19a83ecd167c4c68bac9bb5c44cd767aa42bda26093e404d167c9c799767d85dca4f16b8cf89bbc1f4948f33ea2e267583c4f6910d1949e28b6badcba17e6092f44da3290a3679273bd821367968a3c57a12136af89b1c68825d36d122e26345d66b8346273518eef84aaceaf9)))))
(br 120
(k 9 16 0x113779a75d1229518e9e9ee5f8a5b1cbf938bf758c714181afe262fc5d9a729445ae17ed71a65bc4c5f9d62fdaf4d1d63bcc70fad3898bf6bc46ba31c9b21e83abc0f30343d76d7069c1d5e14391aecd36bca5114a883a0649e1f4128a83a1e81a1c246d787cf457a4ef70b732881cf5272a8551224d9de531368a643de4e819de2be0e24f171114d9debb2065b8eb45c5b9270393afdae3447595649afc1bc932ada21549d15e932ad7f270932ada29b12a5598eef11611663955362668b6b89b3ac2acce7bb4499a2d22b789be4819f24d91134dde033a2d223eb1c3bd1631cf709377a2cfa3e419d16ef116b748afe2646448adcd306334d22244f2222991bd0e21c9321e9b3bcd33eaedaeb108522dae226af2268b7c8639161de8b43c4c83bac4290343d16d74a8579030a334cde954dc1c49cd38181bd2ad383891d2e1ed720625c8b15e891e69249c9b34d2a24e6f22c93abdf31398895087898a30e28b1e48508bb4cd622d26956bc0d01a2840c58c3dae40c69b5e0e8996493913779136991412ed79390744d3635ddef93eb2420289a2c3e63ea34d889abc818f989a2dde51527276818994ec45aae26ef6386bac440c91c3dae10f0f83a6c163039dbbd76088d6c379acbb6bc0c47a9a255134c8af1be2f076990743d0326c69a8c5b9a62dcd3488b722caf7cc4c8b8a3c4d177cbdda2a5)
(br 124
(k 9 15 0x40d0ed12667ba061ee81afccf4e9035598f1313a47c68c4556eb055c4e6696855a5c55bacbb84867ca42fccf49a7606d71d613a559af3388a0633cf70931aeab48ccc6095e195222c448b3d3a6388b1a49155ce40d248bec348ab4895ed19998e262ac6797e52cbb57bec4de0691b5c4b8aba5b442bcd791a2631cbb3adf66384cd43ae02899139c8c72eceb18e5dc4507968f7156639929724663aee1212f5591ed121289b1e069b26618f117b89b8187bbcc4bda30384855ccc55bdc2fe521eebf55c0c48b1e2608b5f88b4ec0dae07baad7f1375adc638c7579ae41c1229d3d99212cc960845cbc64b058f13998af25c57bec6796f47d2e1931357d2c648b132583332267d91f4cd2ec71423c86bcccca4cd2f63aee12ef05f99ea38489b0a380cb509202af12226d46cf1d6132b74895ebf0eb2be2215f2b3ae2e8490981b44405d67d8429f626778eb1f6b11d644d5e932ab051e44d1727c7d91345daeb10fa127133ae923ad0644c38bed5e44caf0de889414996f03222eb4cafc9587b26dde0713dc4c3dc0daecf13e1ae57c5d132a8af16249a6e1224d22d14e8424eb3dd22bf12d4b88896f4f27cf235ceb2453ad1226226ef17f033dd222265fce50175b055615e346123bd56f31822be2e304bf0c6608bf55d6612fb12260a1303132489361329b3ee1226d5318d2f5798211309272c155c4d8f27)
(br 132
(br 100
(k 7 11 0x23269a1677ab35d25422cae3ed0657cd42bc5f94657bee6a10baea968b2baaf7785fc8e061df4b26a6125caf29085abca5a76d321c3aac6ba4a8ef1620c2a34fbec4fc066a8f0af26e6a3bd2e4fd5329f359389dbbc77c2c42ddef315efb075808af21c9b7dc8eba2647d26c4a94f9aa1e06c7)
(k 9 16 0xb709aa4695329c463a841af3550b0424e2625d034390b2bc8189350a6deed109a92abf33d3a3bc5fcd469b449547894c0caf0f74295ed11de8188568b3cca1de6d17f3526a652069512ed155855b451319e63a8c12e69a068f31da2f72543ed5626d8e2970b77cb44b8f75788990ed15589d09b30a8d9e650af21d8e1d64ea7c4faada2793ac441157e4a8bf245014785fa4c3dceb40d7eb755871244a10e250bbc48cda4b52b01638b73bcd319422a442de0631c54d2691aed2a7102de06f736a86520ca4e8ef6391449cef40d9e10343bbd8e6d1de5797642cef2bc81a6d8e9588a643c94256425dde81ca4ca35c4bbbd034e9030ca50bbd563ec55bbd036390314d4a606d723210e6d85936fb03132929444ea194ac8d394a851922bbeba3cc2284732bbc858d78191e20669bbcd755843bbd8f4da486551d2318e77d647797e5d877a1d8f111de638bb31cd3968bf31e334d4a89731c559ae4f12e63db449d466392e6509d1a64bca536f724e8c88f33e1623d36275296bc0da21291d4cf4eb5c4eccf4ea524ec876392752d0b40c67b4d5634d3eef18e6792931d7efb15633d2922685a1da222693afdf6f79aac49a935678799ef351e643d65a21357b9a61df5d5253551b3c1a48ca14888f3ac9954634c79d6479a166988381d34859e7357b90319562d1478123357bb3c4388745b45562029520240da33d2022850177cbcae84dc04d181bdc7d8d377ac4509223c81b63291202791c86d1a67511f3b33c7d9de8758cd448858bcdde1a30b4d4458f6ef0a1778f368d74c21363d956ef3ec36c064e4d4fb0f23793b0c2f33dbbd775908b3089b7d83d4b43087b93a066509e2ae4e42e066d23e85a4e819767977c458ea5))
(k 9 15 0x3ecf763c2c40c1ed8ef768adc42a0683b4cef1f6878a5b1c34ca5c2d1e63b45ee177071a64e88f7bb46069b1f64d4d17b8a5c2cf30bb4aa66fb1177d89b68bde8aaf1e6146a509d4da5f031378595e27447b4d36f76889b2ec67aac5d8bbac8cf2ecafa5bcddf271de3bc64a5d5e19eef1de971deafa59a625cf30cfa5bed8e0c7aed1d2b998638c7275a2f3938998bfa58fb47893a453a2fd5735135a589baeb1c4b94b2bcca47ccf2bd3a21ca5099a2a6d8ed17b89126c779a65d3dc679a68f19e4c8679a65bd74fa4da74988872652252936c70895944d57ef71a65d488f74d8d31eec752aae07130f327a8988b28d92216b16093f6899e42cb75f8a30deb14f48596ebf9bc0cca55b5c1d582648c97d83a90e4ca55355f87ba4c21c4d9a6f7a29d44d9a69913628af769a95a213ec10fa5b932bf15e4f932d14e87da0613a6908722e6641a466abf13a42c9b3c93342e06d155bac34d566384a9333dceb45578951a2698689e536751a25f93e5ba744d95e5b90ec705f9752a19e9534536ab938d13cc60a4cb721c6887bb468a7507d4f96e9d0c12fcea368914a9a2ab758ab25e5fb1d111ee5f914a5a5e7bb441e5a25589522291bdc97c0c4a89588c9d8e9b127688d14795d34495216939bc3de8a2564f1163abc116b75f885afcda42cbb34d2a0d325f272ed0455c45a2eb4c849e8aaf3ad3513234a5448e1e81879132959394508f21c899ac9d5ec764893bdc9aa8c4ab2428d032be76256f7216a39388b21ca6a229abdc20cd2a375b447b8871d68b68aac77a1626a8728ca597681a54b72a63de6a4be069b9886892a552324bca2509b44a879d2d3d4bcda794fc42e9697cb43bcf679a16af93b1d4b01))))))))
(br 82
(br 126
(br 116
(br 93
(k 8 17 0x2824c944b105145828bbe1242c67c1da6910911d4659a89f2bd2aa119e49e0a244a1a288ecad2397880d04a1257054a92b8c9352644651d4591957aa44d4a24ccc467a5e839f6518a6475094ca44578ee14c7799cdea132cdc4ce0e4bd277d86f4bc9f8192f2bc92a7e562931d49d2513e4155f2b8592b91892a475912384cd40cb0ba4a5677c747da56838999f6ef40c57caf064659e40e761a69f2bccf85a474119e4253e266585f66757c166e1f71948c9389f2be5629e6b99c33abe4b0b1414c8a70f0a180a3242e4e91c26a681123496a23ecce29d25698851498e9719a893a1e7327e0a8184ae4564998590f99a3219f0b8e819e9e57a1e8b2665634ca70de95a64338f64dcde8799e8b918a0a3b0f13267c8e4af1)
(k 9 15 0x22e92a0b2b28c4ed0592939495358bc0c22dae9893b277038c84fcdc9ea9e4610b9bd3d1929685c1e3a2173b29e8c8ab509e31d43c2761681b5e4a4dc42e772519e5625687c8c6ba1f25212999090daa750a6278c744f525878f18ea56214428358de859ca04778def16bc5d72d311e53c584f147c5c9791f070be5590778cfd1622c5f12b4065e7325697aac35d0ab91161dca74894f2f8def12565446748892ce52b1e30145a3e064649fc75177b91727245e03071274788129e0f3b023e2e819c89ac9d1780bec40849e8281a988ec1e8b2b24e0caabc5c47c9e56f157b0c8ea662668b08378abe2e4651d7b9172749ac24359362dc3c1de964dbdc938496126b2024a9be96424273194e86578c5c92cfe761e3014da8c245de0a0aa63a659b880a135327345409194e89ca3b332728ca3a80cfd0f78a2e4643cd726b31213231ae5050980c9c2e662506024dc4fd1731116f1044d6e13019a82bcca994241a93132a2e931d27215e93c066a2ac9127e93c04558a322eb6f18ec5c545394896222602a0848bdc8b11e408caa3102af9a881246932585832c5442d15465319fce419d570110991a32272c38bbdc1962a102734f8418be92a067245e02af7d923109918a1a6f3b8bd8c1132585a46089928818ccee2f3908bd0e7698c3c194ab2e66214f3999485c1c39c652229f0b2331778c75a6cf))
(br 128
(br 74
(k 8 14 0x19ca30f73990f3dc3c95703338733c55e2328f0f28caac40d23a091748eb2f1458f1494918914567685c5c4de4e24e6178a064ed2785d0546cf2067b8e619eab4595e0610df038ca2caf47b0c519322654224461132a1a285f0aa519cc22eef33e8296a326708cc5cf34f95e5b0993993533a850219d094649acb433a85722768115e879074111547e0e4dd65e2bb1027890928c7b3c85d4ad4226d1915e4ccac878224f6fb1332b8fcc4478266df233997709a68a59e47d8bb95cb48b93f4dd1f7dd14a2a5b278889b4652b077c8c4fe2287cae5a40d0b21f2b55cc421c9b1ee4645c87c8d7709047cae9640d239ec9e8245d2326c8495e89206919361cd270cf23408849173d1569b308672bd6744d0448d36f12069393622e48d9f41518fb42d233c5033384f1371f3d9e6b2c7)
(br 123
(k 7 13 0x771ec6727a55cd409b52e1293b3d0245d3a5c877139216b68ca2c4bd5b3ba324c4b7c24af449ec424cf2866a9b63c8c49493c267e29c928c791a4f0923ec39a8af15e2867a8cb1c9a94b47b262ef315791a3e1232fb1c33b3e7e4952744461c7e6a2329ed1423d93278bbec8b93957941988a29dc57d0452de655c94a2a82a5c5e3a28a47847c5c9963c7447c9d932b)
(br 81
(k 8 12 0x23e7793e8113e77bc49aa1647884a0685d0502297250d6338c23cd05e2cf1e23c48f9ab249293f7d89fc948cc5e3a0a29ac94479de57bee4e2ec28c9e12c706f3bc4eca29f408ef7883c9e2395049d8721845b8a84d9bc4d9845ba0a048ba8245d412daa59e47d1d45c29885a47412891748d1d2062eccf91d04b681075a0833e47412daa58e7d22e9393584a762468a12d9ac7cef10928a7c2a9366f4092742c849634d67693909506a6812068f6789f2bc84b3c57d148b845a134b8593313d93d6d6352df68f64833e832709fa3f4d7da2e21727a0d249193f49df685abc9fa962475b8cc758e5927e3ec41e8a4ee7b17b88fb27f175491913b3ce4a7d8554fc3ecce511e46f8bdb49f92579a2e7b408789ee6ab9)
(k 9 15 0xc9102bb2da4d64ac71253ed8e5d9333ed2533849536c73cae4578c945833bc4815d83cd8414c673ca6d8e7d17248850912c939878b2516514811ae3ebc4428f6b95d86d07da6cda39cb42264a552c24da2d8e3bcc333c4e9565c867987712ace70f23a928f16498610a8909998c1d9f0321e3cde243d862070767a2c8b89b4c88bbc51d21e8f8fa9929844d5d2b7988fcac779258fa6cb3a3e77a24f6c73cd2c19e061ccaf40c1cd5efb0a28b67811250c9df6736488925a429371448ba469da0c6bd4cce811098bae57619250c5c93bec50c0d2363903282cf3241030f61a74648512059e8b1456489d28a8161abc8c859a294124e2b1414ca129b409250ab1722e674b5095caec93893d04a1819115051795b1cd624e8bd140e681a74ab87839c5c11e4e9d57b0c48d2719d0255b3c5c559445358792310b1727e99a2e61c453581ae48ba4621f31a582661f3181891a644395667a6a4ae2e9194cf31ec91ade4ec73ccf4165224ac1666707458af15e6b06745d4d0247873204b717426cce5b9e4408a22dcf27d4e9561524dd1487a064595e22caf439533ca0481a3cab67845a7a13caf959374510f549492a5163ed5e8f648992629d97444a1c5485d21cb24d5434509b2d867289535154226ca9c643e9450e815d88ba6a95c3c8e9522894233cf3031124d8511132d284ba1450ebb5c85dc64459773d282928bb8489347ccf3ca6c9392730cee17655d0455a84799e83cc95370321230d093b893c24adc5e7a49cc324e5dc2632f3024c6b87d066205db195f171324d95f258e80a31d4997422e62474af47e8a6b61cad8f2f))))
(br 107
(k 9 14 0x1a681c444de074108b34d56a98d39bcbc1b5222ed03052064ecbb8b881928cf19e8b41881b3cbb77a8c2a63240ca98882df255bd253a1768728d05116578875d947410bb88937978bb438d30cebb828bb34d47194093b0c945976698b0be54134cf2504f951845b0cbb34e0b25789f481887858358f6d3558bb23ea3788bb11683266ef1a65d8ab2054e34ddf2f26e4454e29d03058c88faec28d76ef20aa0a74ab20a45ea245c5bc0e82177174acf340e23379ea2421d1657840e0a67117928ab9ea5e13f43e4af182a2d86116409572f10255cf5a650531081a2cce0ce8921e4ad5f39409e3055da8428d1f45d3121615e678bd057622a9ea4aa334c8a91f4ae0a23e672bc8aa3e1ee2ed39e9055064abb40867a2cd35591f10792c0c565354163e0d3acc7e6223f3b297172574122f352570592aede295111416560a988a5e3c60b2b338a1222792744a898c75113c8812760a5b12b889250798b9ec92ceeb210ac38299e062622ae2289156494f6870f69d24a4d5111113cc5e7a4ec6b24a2862e7b2ae5e8293d41c55a7699c64509e32543a15a61541862ed3087a888ca1da68512d4962e45c92c1d0e44410f33a888769c5e7a20f2523283ccc88943179793b2844e5e3258299d761a7193c51116e4391947e773311f699e61449f81c9421dde0f74b0d73b4fc5d46b9)
(br 119
(k 9 15 0x2234f06791c1c8fa2289988495199d9f70328c78936d34f88ccbc91891c66b62831949536a38e88a994424ca4269619437a6e4ea30989968a4ee330379b3c1169283c516cf51c66460fb3146428ede1372fa8c96061ec9eaac186625891f9ecec4653d9383dd3e6252e4b0304a9ee6292c8e1e09ec3d15a7cc493a4a889230612c4d74f98a548aaa2888ada7b0f4451598a2498a4a8488b8e9318aa843ee4622a8b9793d10e35916b19dc65e6c70b1292f125e818914bd1e40d8e4ede2899292f053a6725979cc4be4ac75084ed8f4144454da649cf34ed8f2f11621422c8f9d9f58eb18cb24184813e89d99c79cdc79b1d121434507327898974df370fa21542448a12eb1e5e1026711963a14464c7232f1339f56219c46502639e26f1027898e891192a2a0881b1e6278a24ce464de655184888cd8e8250a222868a730cea0893d04a9a772d418af23e8ba12673285456133994a192858ccf418ca0433e6223f2546676f12764c5099a86724efba0942c74aaec27655c0c4ee06c72069984391e42d750397b4c2675169a8e3a424438873d9365581e66b3d2c676d38788ea321ec8ccbd27849197db1de60de2c5023e99c44a5e4a9ec1bca1979628513e22f513388537a8d76b9)
(br 125
(k 9 15 0xb12551f1f13a17cce19d1f0312529c5f9cbdc97a0a7b91112b3ce5e7bcc4813e88150848a3d2aaf2067b8670e67b91f41ccf314a8f712aaf4f8b10b19d88b2bcf7a2c65310af438873de62899c8652544951940abde6cf2229284250e8b3dcaf509114947bc645790949caf4396214f197ba84e614658c944592f579625254645def1947b242bd095084aabd09a090b40c81a5e51d0433947359892f15e143498490b4d662950fa2bd0550941244a14ad14e65242860a4d52a6720a22f254665a46495414a4a655f270670cf050be5794133a548fa8e930940aec8c91542d1f23e8998893a3e875085d9e642d11454bb21688bcd13311923786757a866e3dcb10c240864a3cf35883ca2c30a1c7ba3c4e60a7ba04cb19176324bb3dd0a42cbb7991f2165da3f05272f733a84be4143e9122ca56649774117679cc4799464acc947ac43de565d8b16488fa1d053dcce1bcaf79a864a19c98c2cf70be4c4ce47c7c0de899888cc448ca2b3167bcc19e622f99ebb4ab1c27c88ab24460a678188b99c9f4adee51832a1c8ba22f7414414f61f4f7338f747cac24719ad86f23e162328767bcd8e20b3946451cc421c6f32cb4195470910745d11ac883a32874c5112865e47c8c97d2525711119a2a12a18299d76b9)
(k 9 14 0x2460ac323ad30919db2427a6743a0a10684b3d46bb0a71a65dcdcc230cd3146bb40887a064dd773b589e229c95d04f90b14194e8f19e5dcdc959768792b2ed0fa090f2ed03ac9f2f198949184a0a3a34cbb30cc48798610e51a0b615da048cab264a0a30cbb408c97cac44ee927c93b82bc64a7d2068487c9843251e54e927ca444ad035da064a276c934c409094ee9281aee3225e81aec69a3e622ed034642ed03a08bb7ccc5e28914e20ca78188329d5e6992512f92be5495d88b0d6af34c2c64a4154ebb4088527aaf25e57b4c0ce814f88ba573d57aee6e13b92ac461a4b0578a842774923e91cc6c61499dbc61e40d0f2bc57a068788fa2caf95a3d8619c33b3c33abc19cb69f20a47c2c4cecf27c2c9062d942af8b857ccd2548df210550502af959cc20a674f85050540cf55e67cdc23e4dc551913e6795f259d88fc2d2340c4c90367d04266464ee3ef998bc576950254b6c39da564e51926292a2f5914b67c76065190b43c97936285514c69645e171d131a6a3a3c60b2b698a70b1a7a7627c7713f19b1c5c82a169592f27ca38bcb45390ed30a38bc2441666475059d9194951d81925958196b295887999a71f10550a7c5652a58a76cf8b99d76b9))))))
(br 142
(br 116
(br 120
(k 8 15 0x87a028c89f9bc8b549de24b019a877a029922d254d8f724b2724b0f7993f2bc4d952f79586728caf08ca74e67b95e465471721e5185f4dc47936418bf2b7b88957a648793f26f4b8b9373be6628c911332f99c9fbccefa78832575b0a6419e61e66554cdc4d4ce99bbeba8b85b3c4fd16017676891962e8986595aa519579192dccf19f232028ca2ef315f137bb0c27e4dc064624a9b464ef87833a24871de9ba574153c3d89bd3de68b14f9f8cf958a79373fa2a6616bb12553e2e45e56465137b8458de44e429a833aac538bd3c6789ba9e8b9fa2f19055d06cf338991ee8b47cae16d315e256af938a0c4da615b17c8ca6e770cecf9fa2c4593aa32b6938328d33744d46d322609aa327327106cfad93f8cabe1650c8c90622c47abeb70b2b656cce54943277194e93146516f316e548a91369d2668b3bc4e1ed1)
(k 9 18 0x2930541c8c907699de8589b1170b90b3c8c9a6858a349c4d9524f6330f79b4417c298cecf8591319f0b9988595216e4e6168b274a979b461e4bc2a48f8984969e8999c8f85b3dee43c67a4487a7ad13bca7a269588b23d9ef769aac415525ba7e938a91525f7b8849ee93c64839eea95790b06579a668b2b624ef3a59279d884a3c9d194ef41d1985a8ca5a5680a0e232a385abc95a3228250d7445cd6160ee42ce6ab1166554bdd9e0af99aa51349c4596e8cc1c51a4ef308acfd1621265465461276bc155f0b688a9465072929591250a330b033ca337ccc8cc2616ef24e1e66f2bd5227e6f27c4cabe162130b3cdde810cf3bcaf4fe16464a4abb0b12257bbe12655d93d4646795e6545c23e164852b4ca12f7256a590b2154b8a857aec4591f4b84c1da7371222174f44d2b7b8888a9909bd09838ef4d4a90a334c91a168b24e79778f32870b9a8ef54c44ae8f71a6859ef4f4c94e44c77c2c69a1707a08d342e1321216484d2216733c953012166995242cef3dc77ccd163bcd353880c2c85a66ef20ed384a446995e3bd07458d30cef755a859e0f341e7e8b24e20e6554abc4fe324d96ef7618838ef84a4477a85210cf8086988b85c860e133288510ca792459f0b779cc5389b4fcd33795e29d3e4ed0b3cdde2a44fa7e57c2c83b4cef26a05764cc51a4ef313b51867aa55e22d2b1133594f4b69c1da34520a4ea12274a9879462148f26ca9067a1536c37b89999d63082a029b13695a9f0b3bcde53cfc428a78859fd16161428577c25762660f28723c81a0c1443842aad4b53bdca5a568594e42e2f07102518858ce8726cf221c9b368a142c25a6b9))
(br 104
(br 81
(k 9 14 0x5349920693c9493a164705192a6c808caf91e68281944d83a66920cf9dc1d0606f839f24547382a647c8cf47de711898b724e4e8e6991524d96f1180881d0449d5e3d1a68f0af1e9cc46437a6d024649b34cb29d24e5b847be5a66592d1449cca89883cb447995a64544d9cc93a749d937138084dc5533828444caa923eb726c4ed9f2779909405073cc849e71f759051024ec04445255766696a129c8929cd394ec661737054cb49d919178592f1368f8181ed544e8b79fc444ec64186324661709798890fa34cec9d96e6997440e7e849a72582ae448d1792a2647c0bb3b8f91589cbc42e6693c960a2e467c4c156a233e1242c28a6d3b258192742c9da16adc648599f137988b11649d0392c2c40e4a9b0cf8192f2bd1f23e990facf9191349de65b19e4566e496b6818b72a5277988b8989fbccb3c4493c96166f80b1c4050b4ca9a4649da6f0110167a3e9919e8f91f5b91347d318593b2174d8c975e615dada330b23e1f48bc2d5f139c9672a247d16b707a40c514ea6c82b4e4af1)
(k 9 14 0x2a50b34c699530315269d1469ae42bd0308781b4e8a1a70310f0163c44a68a941e2241c4063240c96c05520eaf969cbcba42cd315e40d5241da71110975881c261626c426070b6390b578216c73c6066d69c950e34c8190993885c2481881246175163881c2d1649d0b5786924e6d2062ae4e9169c960a8f0af25647b1e0a18f0197837a742be0b373c4818adc3d0349e0a88b1e16415453c433a260da33cbe0ac74d848e5b0126e226775590144d8f0514180c4420289abd033ae8a2bceb9bc1d5244c494e7053c40479cd8f0592c9c285f20cec70479b58f2582cf447e0e2be6e2270363c45a6990ada166778905464788ab23e0b0b8188c9948f10eab2168ca26f1759131e23c5d681897c948f26478a325d939541126b33a6d3a25e47184f113b78c3d0313a27e95c7ccf78a6c1849c8bb7d55887226eb9b93f43de30b45821d9f250789751649c439165d2ac64464a59322e9550e4952b256471374ed3f489165d82a270b639110cf4cc0433843ceec74cc4c2e4ab216c7888268fa9978a1c43cc7969138c880c8463a1f137897443cc7203274c89b93767a2c4790e49b1cbb0554bcc1e30f1e2d389833bc47325692c0c3c4bad31dc398734ad4b2da161d48323e7355c9e0a1a68f2644cc4c40556113137897420669a3cba3c469a3c730eaab4cc15523e4f30654f69705202404f33586589a0b450ba47d0f89889cbd4d4942e84136cf60aab2024960a43e26f1458f30ab80a072f05d26603211360e68923e9155887bcc929e6f145c4c3b91623c8b2e88b1dc6f122459765e2449911e23e731ed22459769a20434cda8f21e78a2c3da4e42cee9192c158eb7))
(br 128
(br 91
(k 7 12 0x7920640e4a99a8c3e52b8fa4e23c2e89d4ccbe0620a8f13b2f758a2c7deec32463de5644c3d91685a24a6a4a9b0f7a6abf2b3a93325623f2b99d344ae6725829131130b0799192185a6c9692f828f20f29b50cad3227f0b2268b11f2b7991323f2b222a1d04113138f84ccf65f331ee225330925699a064152f93c9556c7)
(k 9 15 0x2ec37ae477a32c707ba155b2ed3b9e9134ee331710377a32324b942c244e91e638c74492d11ec90c99ea567d548c92ec84a66c7778679cc7ba3cab1039588fc8c7bcaed684b1d369922e848a93bd2119e77c250a3bca1152779f5321de5d13e77a149920685b3c4cb0e8a1349f4dc579de9930d023ac4db0c81b3d1e1524dc0d3a13f8b8a796a12bb0ef42c0d73070bb778bb1215dae4819378593d27e97a6e8977b1e121e2bb1524bcf78cb1e2e40c9b1127baa5862ec3c5764f52b20693c658f1724e54b0cba176ef01bea217542b95d86f23d3d24e7bcac939ef1963c5c5c85d9eeb967c250a136f111e4d88f9ee772bd52c31e2cf1129581bed72b0ce43a2e84a26164dd3f0fb2b549090f33d77b1d32f31ee5193228caf3dc7ba668b4787bd059e4d4ef13279a057626c7baa5862ecc310b137139a9de81d048c93d1347d54cce8a0cf939bc21cab54ccc5da9cc35c895aa423f233dc9a9b09b77a2685a5627aef81d041ed5225e8fa648f4db0c958ab8c89fa5e6f25a2c912ab54ccd8f1126e4e8c347847c0cf3638bb31c8f18ef33b8f11e6c744881274f1082b3de6c723e56274f111e79b1c5d98e811e6a11464091e4e881d6d2b6396475a0e518f38b867bde564fd339a91e324ac23ccf4388151c0c3cc8fa59575646399e3bd2d1951cd6163c42ae0651b3c8184ce16a38c903206ab9eb1c6394520679b1e7a1f463a2546bb7785d98f3f1726793a40cf14585ca1478a6576639ac23dd64597648d0363a1c40d865c8f3265760fa99639e4265034ad8e0c72ae56856790318f2b47bdc5c98e8181be7ebb31d024f4f333e6a7ca8d3725))
(k 9 15 0x2dcf3445252be79a0b1916e285a649ca32de0a1466579cdc3e64a8ca74679a65b8b77c9e6ab08b2bde621e81adc33e06f39890344e322dc67a8c44d053e5a67d21e8989b2de0aa192bc47c9158887990f7ca658e78828d32b718ef30f342d0363c44848994cd0940d6e21e8a92184b1de6176f388cf5121157ca12c7084cbd36b71091318aa134f63bcd424bc5090af310b21e8b6391378881a8c2ae06a71e22474581a2cca12781d14f13ec463243c3e8c92c923079a893a8963c0c93be440cf397881adc26d429907b63bccf2206cf34c42d1e79b1d0e216cf2ec42cf340d124cd0b8cb1d47090bb8182ad8e891039da6e26f192bbc9099e122a0c0e4a122cf8c869c4429c9ebbd1388833e071132c64579a619c775d875adc4d9debb34ce6a1a2869c445195e5d9a731084b3d4642d5e7589f42c67aa4ef5da2442cef5d8b7758399853d33da6a10a3849174fdd7199bc1c495a6509390d381c96824649b34c87a72b710f53d8ef306d4d96e2568f69c95e218ef3242f711929cc3478d367c0e2227ed31462ad035bbc46989f93b03206a334d6f0516e549114951751bcdae2ec84adc639464857642bcc31cbb28e161ed0b21679aecfa34cbb53893976f340d0b08732a8c81cf6131177882aa4549df3b06761a6c549362dc9b84c0c48696a324a539218289b09e51bbe12bb0873e94e9289b10ebb52e1211e40d052182b4e0eb9))))
(br 130
(br 78
(k 9 14 0x2dc87c1c1be2628d9e811136993754841aa5f71106bac59e11e51b3cc74d90f162d75b8b13c4eb24258b5da642cb710f4be26d31364259efb44c9479881c44f36191109147c9493bcd8e2731313924666c3226d30f361bae0e28c81b0c758c393861a4a53cfc9f81addaf190853cd1116e4d88b16e6f2c8a93ece6264ac2464afb0b73ba644788f379642dca99c9f64e26444a3c18e8f9ca4f190c73d91e9b03e9ede64caa487a3e7c844d13333ad2b259352a6224cceb3dc54c3e7a0ce890e68f1127b93add87010de4ad86404b18c895a32b14061631cb14d86f3c5a61864787db1cf69b0fa61a0223df6a90de3d86f20c7547b4e22216939370135c26a3c69220cb339379aed3519210831ed86849f7270f19a9093ee430b26c1bd867daa5e606761833b0d530f23285952eb12b43d1e23d4e35c43e2258cf4ded383893c9447ce421e95c9499ce4deb13c430cf39a88f1be57110737592b69c1c9992b3e844cd4758e72b61c04788eb908538df35186538df2142b5d6eb924e44d2b0d7b79e3251024fd2b4cc9c49e227894eb9698af2173f21289952465394ae173310985c3ca28959be26d3044c2c9b11f2b37c9d9ee9)
(br 62
(k 9 17 0x10110163927424c733d464047b8cac747c947d9013c59e1ee855c893a429cbec93c058e07891f3b90a2da2f31764799e27675aee7e3ec99b3c6bb455f0707b8e6495e2851134fe92a36787326e80bdc479e68b0f179a8da228c1330139d1480a5e7994649d9e4fcdc80883bacd792bc5761ee44e032f14225b2780c958e9b25a2e45ccbc588bb31cb990bcc5da325b573117d8f111657a1ecf0afa29e2bb0bb968bb33ae60e079ced7687a4f6314628cf35d98f3f0e65198e264a33cd772d132af095c45075da0c9d8a0974991734d1733d9f93b96899578b93c5864ac87c4c79c9d9e2272f3cd8e5b8093b44c95a1e31cf780a6440483458834055e2e61f070419ce8a4043ddf68311e57cae6e1ec7b8a396bec47cad731112b81a1e93863c867e21e8f3c5167b88b116939eef123c9da1ec796bcda2a9078c94a486f8bce5464f52b8882664af111f51ae5ae1ae95a2699095a0ea647e8a898a323c8f9ed2b5cc45a223268d1468a3c92895c4c95b5da2f10872726f5183ae5687aa51e26687b450ab983b4c22e0222e6e0b199a028b478eb11140d15a61068b13e7b93349d0747d0123f131a634e4e7bcace745256858678193347c96c2d464fc278b632d2d17376884265e49c738f87912d85b453ea304cda68988a020ca34cde8968aa40ced79086b1648968a157228439a3c2e55d4f4f79588f9039da4e5ccae9a44d2b79b444cc45cad862572d9383c91696cbd3989c058eb7)
(br 150
(k 9 15 0xbb34e0e811a65b91354c44798bb0a9a4bcc2ed53117d8c32ec88aa4b0b4c3acd75d84caed36226cf30d5223cf169d260e950f11e2bb4d96e3c5a61275dc2df62c4d71ae638d741d770b1e24ad8e18efb35d769b34d2b251f63eca9478d31865d8878f66f69aa60e22661aa56e136d30752173937c1cd70bb2c33941e1623ebb4d9074e51154bed46b90c7799253ed46102bb31d324acc718e8f22692a8c5d91363bcc67977078581b52563a3c7b10b44cde0de3d9292f4fcc77da8c1cc4d1024a9b57649c88a5f1363a653644c89c450720e88ccc8b11363a64978bb31de618f1388bec176222be0e2acc779b0d521e21e2891f29126972c324e0b28b26626c75bc043ed3244c63cac31e568f28e4a31c4193292a8de643caf31c9d8af1ce4e8f24e49e02a31135195e6bc1c7b880a5689a4a6d638ab226f14593b44d2751bce161138892b929b4929ae9791e79a2c445251e9ae79a8d361ae43cd74cc4c6b91e89c4418f2b24f0f35d323c447de2d75190b4ad0f15687a572747c94122f11ce8a5c80d62bd134b3dbc5af0769892a040d635c9e39ae46b89d9753ef144885c0437bcc85a7d02a3039aac6bbc51243c799bd0235d153c4419ae992ea2c28cc73b961494e60ee51d843b8e651c94ca20c859dc5598e789eca68532ae4a732686990f34d564ed8e47d13789ec2991f43d56732ea449b9e20ee995341cd27559e32548888cac88a5f1313344e1e9588f22de725639b56e0f747c444bcd232a641bd531473788a24418c779a9a20e979e6654c91322647d4c5788f399ef37889b441e262243d927479171141e568792720e88c4e0212644cdc93c045598f137997552d1)
(br 158
(k 9 16 0x28cf35d98efb15e4c946d72727984ac7b40b1e4a31d33011724dc47ae66a33c4c87337aed02e9039ba463bcd0a3cc63c943ccdf3b51b44478995d81bd7663a648f45889b3cc72e48aa4e33cc792c04939ae79b45460ce6ba0ea12e4928cf31df631d33011ee3cc8b18e673debe3dcc74cb450a9b01bde61cd12d1519010732066f40b451641c1bd72d7089a569912f89ccd8f011e68793e4adee514e64ac6f5c913404f34ad8ed142adc10339444de2ac1bd0ab96b88a97639a0440a5442ae60e22458a1440e2a8794395a4e2e62e8174828c9997873888a322c7374a04879ae4f8833992b5c9114ad8e8568b4c24ee935cbb9b843e0ea91a65b9e5723ad3918e85067a2d0f2ed2a448bb7490f5caa4748d721e6f1133ac6b9d73542a9d72d3888bb31c63bcce90b979c6421e6bd04a0cd57263add4223c28cf39aae4979e6c718667845c4c93bec93bcd8f1926a6189963adc6389922d1e30c995589523c43e569fae493a26c737aa60228c4591e0834ad1eaf10679a8e4e55089518899ae9945adc2e5465786720cd74cb4c4491325f27808559728987aa4266879a73b1633de6f2747927257032570f083818b795cfc8790679a56f713b87837c9dae23e56d35c897c4d0f16f2b0d695b4c5ba4ef363a15a25d2022ed4243cbb34dd24ccaf3dc9b0d788897c3dd2d3688c334c2a666879ee22297a4b0f69b451e222d719e5ba8423d9f0122225ed321eb745b455611e9b1d2a9127808f747927749e6cf1ae758e93ce4ebb1ee2568f9287ba6e222a4959af277488cbdd2779b4422dd222d0368ade6e2848cc4493bcc44e5e34d279291388889cbc19d6e2147b23da72587892a56b711e49a572779b4409b4ccbcf389847c94929a2f393c058e6d)
(br 54
(k 9 14 0x9b798898f1a4a6e0e3c4c75ba842c5119592b6b891444f1838c72c46ba26f14d907699070d74599e35d7663a6c63add4325048a551e4dd765b91124ef363c646b92744d256792730cd347893b3c85a324ad1993aee6e09b81b0cbb25644e4ad378ba490a3225689b1c95863d0626999788596e8b0d785abcd3838f7127639277bc65e625687c4c9bc9c9bc5499a4e22caf9bc65d22bc8b26ca91aed312b89b1e224ac424e62ad03339ee4dcab23d165789da3c4763c2c399ee4dc798cef123d160f70f4ad8e9b20640d0f4fd0919d224dc9dbc51626687a2c48c24f721251e266763adc2456e4c91e35d3b7884b4444294747c9d8e0f16ba4e9921497a764ad8556e4e8fa9b4e4ad10f3858c74d879b1e326ba0e43ceb09b92bc44d8c779bec2175549492b5de3075083cde2bb0ab4a936c331e024cd0323295c9c49d8669a3c929a66192b256d36b839b0cd393bc5d24cd033dc95c9c93adc9990981811c9b79c65ee4ae4e216af34c859a6f72567992b418d392c9ea68f0b7256a98190b2dd161af1f4ac11f27489af2569aac8a9079088b3dcd39588b90745daed3928d310679cad2593bc480a4e40423e4f2b88848c7d2b5b92713793c65e61365b9a73b1a685a0642de7090d3a38b723e565454f4ade72792b1da34d)
(k 9 13 0x2dc5d952953ec5bb5c3cd42858b734e0e16f0f3ad2734cf16bc944add65d9464ac95c95a63ad3f1d651adc378eb61aa48fa4a889e221c8f29c95a16759be42d383879c8428e7e7bc2df6b91a675833a3caf33df634dae12279a558e4dd2b14269ce53f3dd2748573190f36387d91cc3758485e33b35c49576eb8593b3ac3ae0e79b0d523ac879eec312b61b1d6f01085a2caf2162be572767857c9c40cf145adc57a063cd2b93aa58635c789732b4948aa56a904aabe561532b5cc9d764ac81a568f2ac41d2b88ae48ba0e2e4839594f4ae4af169ba442a2a215ee28c79906912567da164e1ae93a4449d06a314b40d1e6ba2c6babc31c456328b2be766b833cace90d757c964e4785893d1d01202444e92f9732b1869da4ef3549330b985a8c859e619c8b95b1c4bd3f9d9af0312b5cbdc9ba3e146839f8b9122ab3388f256837bc9d6e24f1941d1f1194951f9d892a3c8393d1c40d159d88520c41a4a8f93cac458855c92b106439164890b2578b5da6d1))))))
(br 62
(k 9 15 0xa133d8f2511e78a9a5d89f95ea163bcc1e53e1755e2ec5d9e478a822635daca2c3c4baaf67c1c8988319e8b242a5a26af83b4422c80a8d9e117111ae4799e37a8da2404a304cc04e745132404cf51a0f371e627e0ef15d850c044a91f2512d4fe726889933e02a363a6c2764ee7e4ee5ac77d8c7282cf8088999d3f3ec18e410e68301688639a22ed32344c711396a64b7019782bd7667bec9b8519942c51e837db445190249ccf47c06220651632d63cc463a9b1911e16d8e45de301798af2329695ecf11ed115e19ea34089dc045194189b3d1e5b25a8c8af398b147a0c28d06344cf2ee6e344cf899948795e534a3688af35c8599d9e47d0f33caf5dbc60ea9032aa6060b141a3cf3458f322c79a6c92a2279c2cf15192f216a30cef320281a4a4ce0e2062279d14a0a5e10325518cf83837a8c859ce233713144616f15d93110981aec8493301132879763789b50c9496a321595264ab10af92c8492933313294f1172f29f3150bcd8eef044da30304cc4da2f997843d8e788c73c54621e613c51e5dbbe4a2621af375167aef08f95a3e9bb46220cf39d142655e67cdc20da28f095b3d0633d7621c68a4b176bbc60ed32067983a9e68b8388f11e8b8090143c33a1303206879ae8090632a2c35e061ce02a3688959ae8992f23e6e7cb4420d322268b28ceb076994d3e484a1e1ac8b79bbca688b79c058eb7)
(br 150
(k 9 16 0x3cc4bd1379cd47882bde71926d864dcf15d88886779bbd8e44444de3076983be6e78aecd3226928f377b1d4631c4ca4aa35b83cd8efb22279bbc5d9a70712f4ca0e4d4c91de85b1de63c56f130f18389292298a22c77d8989e6c72eddea326869a3cab1f63be22c71de2a60e89bc4ba89085a3228d36fb17620448b1cf15187dcf51947bbe4a0c798885cc55231ccf4dbec35c5d844d2d8f318584c68e5db1df6ef88819ddebb23cab19ef117622616548b18c892a32814c498a7a48e9f1177b1de611385916cf34c46475ac69a6489b2a4ef88cdc45d4669879c94a344576177333cca5c2d2b35c98a333b67bc60e951562ec92bc4ab798733cd2f03ca05769b1e2558734aaa44bcfb3cd76ef4c8256324db0c175164d9332664c9344ee665d54b251e4649b2a44d9528f152f104dbac92c9c9bced023bde2bb11e7893d1e29b9189b89b3d46257113cc9b3bc79c244bd323ed4610efb4ad1979c9c26b395193579c4d8e226c725e22e264bc939e6a344d8e4d5bc044058e2a4d324e6991942cd34396325479010d37c9f73d44c2a52780cbd320b144d1657c2c9796289aa47891ed383880cbc27301559014cc4cb15b87dcdc7d93b83a0c4ee7313132679399dc04276d349df3250f1838d31d72747df231d377d892a7727276a92de025d0b749e021f7119b893c058e283077893546d1)
(br 158
(k 9 18 0x799dec713177a544255944502e90815d89b3bcb763c0451936549a64256ed11f23bcd38882bddef341c77c452a16e77a045b9a711748c331ca949c63bbcb780d542edde41da6345015b8809769920277893a2701679a624f0168a8c68a02b79b8d325467c051e55d044d9525b9de9a9f21def341ee24d6621e6f99085b9df251df07a083cd8ea38883be83250efa0c1c2ed3631ddef31ae3395231ddf114a85b9deb0a0440cd469c45d2651e60cec72ec5dc1cf34d8e941da61a66b1ccab202c75ba8421e75c05526988892144546fb1d6549a70711f019b8a1444a91324293f425370163b242ee021a7073ccb7508bb34d0930dd2405a2344c91a2405170f0a9649a2eb11968abc3ae0ed3478d1192698d350c1c509a23bd2780a64193074452a152c980941445a28f08b2bd9e6893b1f7275d89dc0d0769ba427683b4dd24eda2b79b9012222648f80b3cd334556464b7424d311187bbc1929588bec4a9424252792877cc623010958c9198084ac6488995def3639b441d114a9d21a7593e5422dcef1debb33cc98085920288ba4464d383a5440632d11076996ea12823a5f62dcd37c8a916e77d060e34e22659b8b72022bde7190ca8c879a031945b3c40cfb8cb442bdf67588b808fb11145c0552c9111504c9839a2d3478f3405192a4818a980b3c1d25bc6516d11a2d35592b28288c3c44e1ef90c927657bce3254bec15e45995e6ef079c6445ade2693c058e5d)
(k 9 16 0x1111567898ef308b2bcd347a6e78c1c1de8f9282a49b63becef888ab3c44ae164c5de8cb1de64c5191314ccdc678cf44576495a6f183a544956e3c41174f465dec7799314660ea124a15f0b2a4b734e0e3aca931e22d105b9a7254c62233cf39a8cf34488b4d1e2eccf9b8791a26199c678f342e7e87a2c839e622c994ee16bb19e9aa0e88b4de2e91e21e6ef292116c790bed421865d98e473bc64912a9186b780869a842c6328f103619a6ab15e3cd2b45976698f361bc5d23ed0341c888d711657bae0e1ae8b0e678abdd30b1078c9e2a9078a2e0e35e06b725635e0635e0ed3688ef41c7da0e1af0778b443c6c63c4d79f84ae0ef1459de344a35bc043bd16579a621e672ec3796e77a168b25633cd185abc35e0ed378ba49a28501176e9090b0c80b1d123ed3b3ac5598ef3508af74c642859e2bd8f0b20e80a7e63adc5d9ae57bbc509113c5d220683a848990b4c578eb2be1622c6713f9dc056e20eeb35da6d19282be162172b92bec4ad42e9404859de69869b251f071467da0e7987da0e54a028b2bd9e1d27988f83a2caf61907698a315ef363c652a0bb31e164dbec778fb958c74dc941a6c947c1c31de627667a3e0f19136778c77996e3ac69a32f183a8483a56b19d641e7631c75c1c559e263bce3235dde30cbb31d37010b758841d018cc84818a926e032f479112428f20234e072f2dd56424fb4058e1d635da70778b441a280abcd39d9032bcd384a4e22c22d6e4db0cd30d33ed03aab4440da3194786ba7695c3c4649b678b76192b4cd0f6ba2c8593620d522a519679236baec9592b93a0ed378ba4db4d)))))))
(br 78
(br 130
(br 97
(br 91
(k 9 15 0x1454744dd2593cac2247d928e2910678c89326c88a2e062672b03dccccf0f0ce4cc87a5e4f3dc0c1bc8f958a5c3cd614920693d064a9c9d536c75cc4c958f34589108fd152f2b9992f3049592b1ce7aa1226566572511f526761ce56b9878879418ecf48e92260c949fc641ce561bc7387ae5d70724e1cc53a273d1591f439ca6572503389e7b9d8539ce56b987893cac43e56b927e87a273d07b24ca79fc644ac11785329374b8787b04f32a2c9b9f8935fc9606d722622e0627f0344cf644c23cf7270f6b93a8eb0214bf3f49c0c389033e8b128471a29252c4a11c64e1bd211d681a85727595893a842e48917244c0de225f4b47ce2224819ed425d1e299093d45713892709fc0e532b2067b509d63a0e23d0714994f030ea40c671d54249e4252481c9513589f497a071d0f62e8eab89712b25d9085d788751272b58ae61e0b99d8712c4b995c3c2df3749d7e4ad3b1734b878891ec279c4b19fc0dae31cf729616e761ce570f136478e613c8fae48916c27a84f7272569ba7e9784dc947bab7395c88f11e7b9392f0e23dcfe230311e0f50387bad230d23e9390f0914dc9e2606f839493e6d24d6221be7a8b9989ea2d2709b938755c886a645d9ec3e7623290c1c9aa432f01ccbaa7a1c3c56d1e5fc9dd657d1f23ec71215155257d2f4bbac899615a55d9dac6272c1acc3c638e631c97126eb1ceff279591f2572731cf7159959214347889ed7242c19dc3cf701)
(br 136
(k 8 13 0x12b40c419e6fb04ac3d363ac4ac3d5307099cd58e4d60619ef313624d564e23ec73ad0323e95bf49a92b7ed55f63ac54c3e0eb91d689a4e49c950f34adf7353890320693cad0f24e7ba06f34dc941968a2c4fa3ec7b5c8589f43dd3f7d9d6b94186708523cb22c4ce7d0ceb9958591f422cce479949993381847cae4f250eb39a4e81a55223dd0349de719206465517d9160fa44c4cb93d849c8b389a48ca4e7d12792ae65631c466573f3dc9f93f95bac758b995c9d0649c93bac47c0c389034d8adcae4f251038ca2d230d1d623c7b348a29d66921e478894ad5e43e722250710daccad2f433895d23f4517e8fbdc9589797bae3231c97a3ef743d360fa7115ea29ec3d9745fa563ea655223c7b23e3ad1e57c6431cf647a6cbf04da3ea611e6d92cae4f01)
(br 154
(k 8 12 0x13924f2b43c43cd2f1093a66bf20675becd22e471194ea9124e4cca7c0d279ca1e2bb0343d331f686c9e56b124e43d27758b93a93343c87bac5f9369ec9cd301139638711ee1e24a671274ae4a71465ae1a43dc4bc3ceb5390f49cf68946447e66639d64e61e93cae02c110f40e4a1ce3e2563aa84aa97240d2792a44256b947ac5f6fd14b26e1e25d2740dae47c92abc1759ec77d8eb40cf78c94b3ac304d32724f3928a9394549e3ef711e3ad27978f78f97602f3)
(k 9 17 0xc13cc7ba147bce448942609e703057bcd06434b92551f2707b7b95e41cb94b8eb3dc7bce4999ee75a5c79c0e320f64f2bc972a695a427ca1a8f939c422c579d71d4060e22de6a906ba3b498f89f89793949504bf81b5c6ba67079283de724b89e9733f33cbf81d24a0aa479a5632fd182798a93f460823e4f0179a0e7e944f6435011ae11f2780b046b91f11f2780bcc879d619f0f4dc1cd23048fc1c7c90790bcc448e24051e0f701608d711f0179c9c2e4ce79aa4388718f892cee0efd2ed6447d2e3ce1e3ce0611713474eb43cb121ef11d699c8443cf70107b99880ccd3f10dacc3e767d9d75114247e02f35484ad8f0d0da41bec56e57010893690915495ae50640d2b6b88980b0426dae0e25747df623f2b26c1edf295a2602f393893c849cac501206c11019991d75c1c908cf81bcc4ad1d4064e0a980ccc8ea02eb8392740de612aeb2424a9c5836b8c887a564ac92a332781b5ca2ab2b595321f3d21eb99d93395c1c25e93c6672798a747e56fb7e9bc50c87c9ce249ca9808869945797e7114b5785cc3458bec5ae565fc043ecca31c8199caf959c64e1f72705cd3d2795a3b033ae322beadc0cc74da3e4a4ac1bc7da3c7b1c67a1bc80a3c338de7195c9c90875508479d46f2c881a5e6f4a86f1d663a3ce319608af1528cccc8989bacc3c4750a10a6f54bae0e26c9386fa79ec81a1f2b25612727b3fb5b5e071914547657072065162e24a5cc0c81d564e49d0395bedfa93))))
(br 92
(br 88
(k 8 13 0x1d617d0a9325675c445253524cb7928cf8885ba1693915d240ceb216f324e85ba479a061ce1675addaf0923293a16464d33ad0b5190b1ee81c65e642ceb34e0e4ac8510b89a3d2634e2211f2b18e95d749cd2444e5634e9f0d0ef0712b42cee4f842bad26d75b9f4485e642946464934d420693a7347446327d47bec8793921eb749c4ee7319232939fa097135bcac9ca1b0b146fb63885c1cb76b92f12f0710d3ae0e8513b29f0b3ad06a30869f4eb42adda66f)
(br 91
(k 8 14 0x4d43d9d665079cd52b939354ae1f3d0a4cad074653d3c90f26a95b5d12511d479a26858f1405a6285ae23c8928875c1c4ad8e69a3ceb2511e4051247460c3c909832b26a5664a1ad2b27e97bac9a9ee7b012e88ca57550c71ce164052b75a3ceb332328382dc352219c7310d484723893d421af4111f1fb2ba790199dc48ca564e49cb1e263ad2b83d7421f254e62634ceb0e70f1d681c9481d05af4914b12280b1e56838a14469f0d289f4609030e6a7cd5493a9d249d0f3cc1d2929ee7f0321e81c2c2b925a4badaf0912b39869caceb4792b3ad123d86b8e70f3dc2d8f70329627f1f40c39c3e761653d27b012248f0e69195b4c4293e214de4ad1e2a50324a94a42851ae7387bacbaa7)
(k 9 16 0x1250df5921e7990d3ce723c64b471fa1e2894e5e73523210349e3245ae93d55493a0725206fb9a95554869a0e1b1120e7494e34ca73ec788e68e20e79c843ce4e859a6f1378a943c8798e81a4ef3889a4509e24e50f4ae221532b2266395e44d0b56da68314b93bcc878a5a572593b5cde1af03538fd1e7352a42a6568c8a9a7b1c2a6227ec0df65d09b2329390d69a127b88890a72a11528cd1c79cd4464a93dc45f64652734ca0a7240e32f31a70711e2a50d3dc44fa3a4639a68f07169c1c9cbccde750fd4aceb3387599ccf1d64b97d0a0be751d677608465ae3a519adc0c67b1c4ad0b419113c4caaf3d8eb42cfd19e57bcc4d5e626acf88983133a6123cc79cad0712e8514b3cd5e639ec1114965727464b63a92b4051941d0d28a3cfa1ac4d61e7b26cad8e924f0144d07a5936f31d2798af11189ccd0f9aa3214f87b5dfa31c1d5257996c3c533879ee4e4dcac41d5e226f363c2c858e210b0b8390110b192170760bacde0eaa91faf711353e2253dfb0311e232eb37b05f69314b40d3546474c9e5617535858fd2229aabc8894f7ec0df642c53bcc1e65557878bf6067b1198192775a8c83a2e41c6f9290353a12716b895a5c859d674c24176427ea3240e6aa712b3ae4e1d32b7ea163ae323f50b839bc4b83d8ce1c65693939117e9210ba958cbed829f)))
(br 103
(k 9 14 0x12b92c341ee5642d2b928f34dba434d0f83875174937490d20e7524c8b093cae8e49c948588b27ea3799bd371d25653d258587b3cc4cce32b0fa1f4951c4a137c2c34e9695a171d8392b4747984ad64339a6564ae8a2863a6f29dd2232509632233338c1c153338cbf488ba48cbcdf6af1a628cf393869ba61e7d893c34449422a50f106a738c1c42d061bceaa33cc50a224986f3ec1be4e833cc69a4e3494f0f40ba55e494a313993ba434d56a71e63cc9ca3d8e44606fb48849cea9118e81ac449d0351d1d9290b1367b9ca8c46495a730b9992d16339698710d3b09ee1f073cc466666982c24d9d4f70d9390d2a4d381c44fb1322628e712c4639357ba0691125389371124a8cbf40e34b57bcdf63f47da2639c642be6e206670b22685c9dd30910f07b37c9dd22bd0f03ece48cc94f64241c4f66f74c9e2606774c9c1c4819292b50dd30f85892bf47ea7ea32964da5685abc74a324ad3d464fa464e98487d1c49b136a392c9de64351924e142389ee3325216388959c43289ca2e570b9281947d95c94a71439294e718cbcc42c7b4893f1dcbf38837c9c8b8cbf606d7)
(br 95
(br 117
(k 8 12 0x256871928642c378fb274792742d4725206958869f64f11042cce3285c1c19d2f458a10719aa4f2523a48c650125e51e4efb60aac3ece2435194290d27e93a571988927045a452b4ac6582b1206584b098c89147219c64e40e162a4ac8b08e68e2461725153118689790d88c9e029913d14349838a0b5d2b2664ccfa84a86262831d22c8e92f6b9230910a88842a225f12b42a2313b29f63244d11226a4a2c474d732a5649d2299869271cca2a3b4114d446ba1534510aa6c76823c5228b23a93a5649d22998081c53e49e026bd642267e40d2795871284cb1d4249388124e509d6561d5418e9615053e2065864e811c4938e6a16b9f484ade999ee44de24cd6f0ae212573bcfe0616c9b5841c4869993a464ab7)
(k 9 16 0x1033c486a4a1628f24ab7959f45888f49bec6094623ca34340db259d937496562072586adcfa16f2b16f0b25643616e916e85c05320fd4aa4a8f11e2053551a7c494fd33aac3a5029924df6910b79998e2ddee2648fade4e2649c9e28b0b22de328085bc650151cccf7272c71d228e1b2785849c947d24ab71325bc360624a7ebdc459467b8a393c2c86847a4cb792c0d371d1461253acad6e222ab24ca30929cca4a6a4f3c516b748848ccc16249a2c9948851c2d193ece58e49495a8e8892624b0b4ad3242d2b5b9f4609265596e2dc710e301435329193893222257272a53212593a324da3d260ce9b1268b5b9f46095649893aa2714c8496668b5ba4607131823dd6e2dd4610220522c128692885a7e6eb781911156730aac65828889ac9c93c0e4a91899113f4a3c94102c13f6322073f10249ccc9ac9c5864f4792a45f649c93c2c1032548838c949da17274fc0dd3091063a5073890b3ed1e1fa54874a029393cac24e4e54bec0f64a245d224e030b4cabc0e2939585ba2e7e2dd1342e4e0fa9301c64a8c9bd6249b04858671bd6249ba4939fa286939c50d28693ba6169906b9d932a30fd3e9324dd16464e98493b4fd6f56c1bd5b93c2c930ca4fce28b2b622d2649e167d92ade06d7))
(br 99
(k 8 13 0x993f41334f93bcc9c895a3285a3e4a11f27465e63cd2621a4ae032734c4ae4a79c2d32257390a11a6b1a794f9792b92c356f1312b40d6e16f2b80895b4dd24e5038c8465f7038490b4644ce5e87adc8f8992dd1e87d2c8c9a65b8d34665e26442cfa45add1e87ce45b87769a33038983dc244783d847c2c7b92c356e7d2162046d9592b7481dd6f0b86a643b946264e913cf61d24b2326321a9947bee4e9107b47df64248f49881c95012722864b1310243e268b4256e9b093a3cf380837cadd22567da1688c34798f33d9f62a4498f72795ba43d9f628aa928b2795c0532af)
(k 9 15 0xafa3e4ad5b87c04444ea809012c61f0d02e8e2a723e7d8696f4fd0743dd241d1f3c6020dc259033bc3e263e52b11f2c64b0d07785a564ae029993a448790f0fa1cd232f92a3214946521a79f41c63a56cfa43c56e967d48c9424656474409f49187a9e1a20e7b9250ea7d2664e8f28a99a1613292dfe4e9f0ee24a7741c1de4e839f4de10a7d2fcfc39927488b8d7493a4b5b3ec3e02eb1d24491d928494e24f0b244925389bd160731dd232506bad92b8983ba464a1de92e91123b86b9ec053221f2b1124b28c104f2448e9225033d5388110b9ca068994f1925a90a7293c04246828093b5887106b2a8ae992169d93eb1b0c942054e42c2c6735b29c1f8de71a78288ea912c64b0d3eb5c859fa51e324653e16e495274fc0dd21a687c9424ab745a5642cd38bba45185b9ce661cda67bc0440e3242d1743d0374c244bc8ca3c3a5625ba8c2ae325b9ce6607723edf2d11f39699014949a96f4b87869853ca5255bba447c66071313e84869a7c99808b120450a4c4ca3c9f7dc9d22122246a2859a72524a1bc9f8c8959ea142dd1e46495adcde4f9cc15491928b111e911272b22251a0e9f8cbec8c8799bc8f93922558d33ec8c9a650d0739a9d3e142852240df2f39a2c17cba174e6a75b8d34ac0e72169a253301759091d681a2c95845c0ceb8ccfc8092f41d163a6130f27a1554220f253892a6f1263a51984869c9495a1669ba484c644949569c1cdeb1119819d640525699033ad0b8490327ad30aaf341cde46503106d353a7c6990b34e029914e424378f6a750889a2c89c24819034fdd6a78c8a73cc43d172b14e49e130374875a1ea71f290a6602205010818ea124896495881a566f3b8959be0e711264286f3aa8422d226592addaec1))))))
(br 126
(br 97
(k 9 16 0x88cacf306526e4ad728a9a93701222445e624b0343e0e10392be5ae10940cd60215e87a06869aef913935d0192887c1cd742a046b8889961a80a64d73d1f6838ea5c8858c82de529aa84992064a4ad032644963a752463acd6024645bc1c5bc343990781a4f010af4e48540e0e285354461a0ce5b9d53580a04838a2cad07808654051186a64d640492a02256a186cd49289f850d46072583a3224ac74650780c74808489961b112ecbc055c2479a6e6a81264a29354d9d60240440a47290a140503351459ca03117dbdc35d07498fb4366a24b079192b3cd0d0e6d715e0b66f818d74ad2f0711f4ace645d097d92b3cc43d1f1bce67b8092b256a186cd5024650d11f43cf70121a43cf38c92b466025d8891726b0f09acace62ec7c2567535ce24086548893cad0f50c341bccf6b95e496062473d87c1df29521a2560240d072060e3036bc94175230d7c91f41c83a0640daf25103498959c4679196f191430d21af90a1928549c42ad2b93a863252c95c9c23ce691a4f0380c74ea207413c424729819e240df2711e220e230d24a3ac0532bf1ee8ba464e60640c8896f279585553945ccc9193612e959dc3c4a9722e4958c867ced0f92c0ca292a26681d164a255732b8387b97cbf33c3792b4bcbc8486f81c1c4ad2a12295ae66a8f1728488f63bcdf617292c0c206b73e9d48f91993a0e49e4649d077da0c4192a9289d9f483c24b927c3c2fe4a5c92a9112a204b73a88798e8315b9299c23c6737a465b9d4fa25325255224b4418eaa14668a2a294c94950ce855ccae1ab1)
(br 107
(k 8 12 0x4042dd8267cbc5ba8c49e3292a1646438943251270181afc3051624f4934c60cacdee9086a4abf9a81be06e9045c1e06bf49886925305d28b08690d81c957e7d5bca43a919404959e2e98e90d4066a1465125e49d035189740dd31960820e8cc0d47250e620e798190378a545192b3567a045f8bf43c67c1d1f4a83ec3c2058224d43174267a34e1a1a627e06c106509132a5606cf09f2dc3e8e245a4e06bf92be420678afe1a23ad322e555278e92785afe0240c99a0693c2c94a4ecf23ad3748b5ab25b86b404f210728add467d1c4e921a282b77c99441d1d45a1606fb59266b282ac8718ea2c1c5018eab21f6830b81afe4a99)
(k 9 15 0x1254044ca7e95ba452d035183a9cc51c0e021d5d2c114640ca5a06a383828cfa758c891a65d2cf1257c8a5a2c2de56999ccea405254c8f907d8ca4a809d480a6606bf132779d21d28126455632b17d881c9458c6442d32e9678c128c4985bc956210d5bcad0b3a9f423d62fb23aaaa02103b29944068aaa9d61a2b2651c4196069314985ade4a995fc9c808524eabf21acf3e8b19288111eb17d85fbbc6792b40d7e1f503193a48c845afe02205d341093142b733cea404e940c963a9b1e640480a7d323cd6243d233dccf3a84fac42c61acf428f93dc9516e4cb1d2e264ef162fb2165b886a02a34c8fb58b1c2c5decf0fb4fa3abf938b11624ca8c809d30f1f6f71622229199532bf162475d2cf1017b8e93bc40bed4624ae9678b124a995fc9d222c4405023a92ec71e62050acf4d826696f93a50142c445defb09f5549abed62bf23274893a1eb186a161259abddf6cf39c243bc3dceb01a29d2404e993874c5d523ec88c34e91457d91295c05323e423e4e7510da28f19290d07d1c5272548a022230d404ea995f842d4725276859f29504d62e819d8812649b918814449985c348581968b0b4cba4245323a45149594a6a732a5022334525622fb67abc434a2c652b4993e2571727ccf3789f5392f2549327c799264fd15f60419be1a8509da5719a6a54839074acdf331034ae0e4a89dd6450ca61a2532b9ac94698773a450c1e1634c7306f69d3d3b49e571721e839d248a1649d1979c244a61a429194b5555352a26d2b9abed62b9)))
(br 136
(br 97
(k 8 15 0x12f44cf7122224c6b71ee788f19a838cae4e17e912067bc753612299122515b87d224939ec9b0f1349121f4894cadc8b25078c4cf61d62ca5181d5481c644964e144992accf819d6f195828d3478a067bb3cab1d607126e9ea3a7ef1466062aa8cc0d137b99e3a27eeb49cf7246759ee11e67cacbf93bc51941a148088f759ee18c7ba0eb1aa893a3c3ed8e44dee3e64e7b968f7206918ca542f8e27d8266b70326a5fbde262c455607591627d9587db1c78cfca2bac7cc9ca18fb3dbdd0624e8193575a3c3ad32b74882327b819eecf0baab1d6548f7939033dceb5ba663a65)
(k 9 15 0x750574959e7d20211f03404809f4ead117e2c45bafcfa42c958754052585afd3291065539033c64a2dcab0655ba2c7ba064ad0b93a657e1d232a658e0eacf0ea67a2c18c7ba06755b95649cf767c948188a40cead14dc748e8512c44b4bf5b9d5160eabf33df62151d28a8e9d5a21628508f19d623dd034cafcb29033de3a405a6b712b7c8f969869a0c92c75ee55606cf1271325196ef740d7e6884dbbcf734c95c0d9e753e895c9447d56a71160ef96903aa99532c714610649916ef4c9273dd03156991e232a2d6ebf48c4c4798e494938fa44cfba2a3a75689251d53e1d52310193cacfb14b49e4a105013ac2c1ee7554875203232032b939251d616d121647696938ca3ec93a3aa2c2ceac74c9231371312578cac4c9a23de4b0b0759c939a2bed9eaf1e28192b3ec68c0cce226fb3c468c0d06257173ed2512b8b9037d885495a25d4992740ca32542be567d9ee81903938f749d0385c953e29c95c956e0cf78c951712585a06d122e2159e89bed621ee2dcb1699f42de564d9de839bc3dc8cc0d9efb0b133e0633c7d92785a3deed13aae4256a725693a0e4f8f79fc956e2dc5ba2c3ea16558652247d5bc947b84da14a9a3bec5b92240d0649d03404ea1f49494742d65938b79597d0a1068e9968a4747d1a41cc2c44865488652f8fab792a657e27c1e51e2e53e5582fc9d0b4cc9411eb10fa17eaac9e8a99418a1a7ea2a663a6511e55456eaa8ccad622a53211f69d14959a67d4fa14589572e50a1f51d1521cc5f93d15323dc81a64b14d43dcbf2c64f45479d5a2eb))
(br 76
(k 9 18 0xef21677ca442dae84861c0cd783848c0c7dc9cef97d94909de24685c8452d2637bc5d235d0383c7419430e5a713464e2427d47552194bf7786bc2cef8391340d09206d77492f48c41c95a4293a5e7d424de4bd2610b6bc845bce990c9d0991d34979d2152fb22693bbc939d624606653a57e40c38c1d863eceb0e96b9d63a64f0368ca493921406062fdde3443be07218394b31d0f0d16bc9c93c25d31daa9d43450197877b3e12758eb49d0b07b9390377a16cf14d54a16d16b87dd545f8a6a523deb2d197aa586850c333e3a3dceb7c8f9474ca30c759876b15e89a0693297233a8fb1227b9f62c4d724471075244d789b45f280cbc44dee81ba64e0eb033e501206257036b95e2fd1d75c1c40daee9548cf2fd0724e6b95e67ba617452264ad5e7599e1632b33d8648d0344c639eec3123a591d789eeaf0f18f8acc7696eb688619ae488fb65112486562c4915f8aac0da222e7bcac9351de34d212534aa24435d2f68954ba33c75a5648b44bf408eb286a98d1a6cad261f709a3be4404f13de562fc68d660608fa8946d12b231afdd71d938d1093a6afc7bc4c3dd27a6abc1ef4d489474057eeb01947d33c0d7e40da2d7093a06bf808acc9d0368c761644c24e2693a06912bc848a340daecf20631d03127274895ebf77c94226a321622e26f723a9da270315623a4764aaaacb032dc9d22226a3217036b87d103a4a027523a94a56850d724652244f18e9949092740d2223b2740e022071d78c95d610185c4c40d27958ee2071d49cca916385fbac928eb2d03893c49afe0620675afe03550809ae48d351d92bc47b8eb3dd223dd03252eb5892313942a971d7899586b7)
(br 88
(k 9 14 0xcf34463a44207653e8752458e67c4c5f9273ed03679a3092167da0678ae493a1e31c39c9df643de23c606c30d11ce124d9722e5221f27d42469b45ae44c378eab91a2d703c616b935e2e7d8d72e5a3359c8cf34c68c2432a448590368ae467a6c4d90368b5e4aa31f60e6d133e0643c8c8714acfb67c0c43e46ac8ded35c89b4ac84a4a465a30342c4ad0b68b4dae29a94bec8b0852567695c3c4d81c677654a63303618d11458fcec516566bc5c8bd94908851a6958f91795d343a92a5654734d0b2975c1c33dae5c8d725687a5a1a72578ae62e458899d487a06d76896525e8cc0c8c8cf4dc8e12e9041dd74d1ae4a5d765429395347792f7bd94ea0fa67244969d43abad1640cf926c4887525e81d94fb13256819e283ae434c94a17033eb5e4a2469da066bc946ba147598e758481f52295c9441e1e6b90795a143ace60d33525365428428d792d94fa494734899483847ae4a18189b0e28b7b9d586b7)
(k 9 15 0x40d09284f19dc94928c649676244d73ae2ed1042da253ce4f157881c961240daecf1de788892864a3ac44b5d4e157258490f3dceb1427561adc929256893935c85bdc849af03678eb0bf4dc0c6192e1aecf81a544d89f7590f61a160e125579aecf345d2186854956e24493206c305ca4deed128c5f840e5ed12fd2651c7d89575c8475afd87070b9928b935e2e09393a45a2e9113779ee17eeb0fb130e97b9ae75d3d160ca911726f1ee8182fe2703509f64a206c7848508412862612755194a15fc0ca5a0643dd6f761adceb290c32fe4a17ec342868cec75a1642da32551845a14156f785c94d17485fa7a40cf151cec3ae12538f73ad86632064594eab5b829c8b909e2cf0b9498195172167c1c11678b3cca1566794e84c84aac0453a2ef142ba4464f10ee32aad160b99a891328f72ad0ad3538e921612b70ef3285b9957e19f1328c5b912bfa881dd6ed30b74bd12bf8081dd6ed308f499562ad6ebf14674b3de325349133dcbf2447b97f0117ed117e136a167a8c5f9a2344bf498484e25087168c0d9e207212fd87072023ad0350921226f717e4e49795f81ca54280c94fa464495394899516050a6e06c7848bf1d693c04256a1908a1898652857f0313989bdd86b71173785ba1ed72451633e1214b38b5da2e93ac743c57e0753cbada231cd1498f16785d2fc80a5586091939d6fb1f64d4579aed323e2464eeb92b444d86ba4b271433989b3d4621ecf09587b0cd3838508a345226758d36ba2c43e2643dae26b0f75a9c9a90b090f79587ba442adee63a84f1898f749c49cf148c4c78b5da644c89a4ebf75c94758c72730f8997e43c1234b31a53137bb0d6ef9))))))
(br 74
(br 126
(br 88
(k 9 14 0x25abb040aedde25c8f7db0424a675591e3dc4465719182fb39afc4899e19c749f619c9986cb57634c2566781855a45ee45afc8c87d86791afce619c3acb61abb98a6c79883ba425e83194091e42d174644b9a7073ece6086bece69f116338fb39a457e232fb48c8690d9ea330f14f1271977bcd8e41c7dafc50bbc3a6463ece9465074fa047d89f3e60e26b235f9cc56529409179a843cbdf64bc6726d1910f4b93f070cebf91c344994f464388cebf438fb2fce6c75dc24869ee436463dc4291f197d899a468b838ab29ccf2fc40d168f1021eefb5589722cf786825b0d4bbed1f55488ab23c4b437b064e7321a20f332ad0d5f90347a2c47896cc5164a54560a5c96891cc5d20e647c7df6c7959315650911984d0c45a3c4b92b3986f23c5663e4999f0d45c1e1e4fc67b1de6c30ba1ee73478ce1028719da621e23e56731199da56676392327c40cac45c45e6b2d959e65d256849ee8f2462046f9599d2e43c498de79b1c2ad3b879e624e56671e687c247d8fb8c89395bdc4b9194386f418ab06b42e9e8ca0e87276859be1e14f4ee4a8ba5c8b9be56d342884a5a811079697418c87848319092fa5c83a1da6850ba88895c1e662570d465052570792877d5c8f93f2b1072e90243b4e2e2474d415358499d76b9)
(br 76
(k 9 15 0x3c51128a88c04458754057e1ef010ae889266712d91a22756388b2222fe472d5dcc40fb112024453186c8d76247010ae78a02bf11514e7395a1622294c552727df65354580b04de252bb08ad2652c109eca576ef405e642c93123446167ba1a751d277c3c143298a95985a0a8890f445def31f695a169192d888fb4ac95c2e8a2571193c058eaf10b6387d9cc39a0abb4092641d4d3e64613e731f294aec438e65d894cc53d79bbc939763ccbb5791f5bc83a7c88a92bb39bec9685fb1e470160c24458fb63886a228fb1c57898ba50d639d6564a41314269b2350c361e23c8899ec779863a4c4c58f2309b4ad8f4121a3cc9b47e8a48d2f26d2b63c4602c311f98845c950d23f317ca0aa08609ccf143485a4f4112ba2a1b4d145609e305060c9c60ca60669df4de24f091832524e8fa1a3050992be411f2ea8576beca4338e660c150221e2a90f263294348284a2caf1e226e524c61a4a50b84aed2607385a1b3117e5dbc49ea4a41d1fa288f9766e25b490bb3194b06b22fc8597655cc48197620665256739886f80b0622d7)
(br 64
(k 9 13 0x1053eaec2ae6a82882a7d770935c4261e213356b884cd58e4252e4d4799755ec31d27d882cac82c2cbb3bce911988a0afb5781d25b5dabc2ee7a48d0b749297d92983a323ee0a9f8488796cbb21695976af11215f17416564152983a7dae16c94cac4ad2ed725635d2b94ba4798f394bed86c112619d561ec67678ca29f8f2560b69f33d7679c8e323ecc34943a4fb328fb8c861cec591be0e8320e29ebb35e2e0cebb7d8879e68523d871fbe8a12562860e43d2b8cccc50c944ae322565d99c3732943170c2284655d9197989395becba28b1728afb182c328a9e87b6793d32867256f333eaa27f5549c6797619cf779d1632451867d90d4ac7d20295b0cfb9683d95695c5c24e8afb0e64bb0e325d888ef292fb2c28bba4448cfa7a3e54474c2647550c62bc9f30de61cc9f5589f3cd0f1f701679e427701308a7c34e91d32b8b89718430aedf629e959cc99a3e9761971406132d2123789f298d710ac725d86a19a885c9427ca64d4d342e9f171498bcac9592513e9dc5d770720e958972bc6f92839a062bd7669d25118b89ac2e12d712b41c894f8af498c72bd9e33c398ce9f5dbee0ab9)
(k 9 17 0xab98b0cef26219cbb4998619d56d71ae23e730de39c1d86c11f61e29f0c760a4d5e156910bf558f363a8463b058609743cf761d24959e7194a4619f649461c3e0f5911743d2b29e95bed07a492b3ce3294a848b8937d879c6586c114f4b62e92a5683bc57224c43d1657aec15c9345b0c4ddd294b04509e241ca13c64a15650d24f11e260d662e097a492daca44c161ae5ae2acaf08b6788b55b5c80880a32915598e25b0135e1ac315e09195a7dae31d86c120a78a3235e6652c809e66b9ec77a3e4351f41aec43cbb3395e25c3eaed3f2b2ae2e1e695995190571e6938cd147997633cbb4f8bb49d3df62a4c710f3992e3ed2b63cb447ce64bb0479bdd86b98890d12b1234ade2bb8392b86abc5d93e0de8b6791f41d2b24d82d708f95a1e305ae35c9121ea186b0df25d045b5caf9898e0674888b222fb98885a2daebf55815f0d889f455aaa10745936617ccc445cfb088b5c9e8b3287d99c8b55a459e2527140421a717ccc47c8ab4a50d9a88cca6469161848e12731ae9326a1ef355595e2adaebf31c2a42ad0d3dafdee1235fbdce64b90d252fb578959d32963b0d42464bf142532bc42cc237b5c44523a7a3283c2484a3c3ed5e2bd8e9311f95893478fb6389991f077c8930e645d2b74cd4839d32394b0d8275))))
(br 134
(br 116
(k 8 13 0x12313053b3d0231c9395985aed32af133090af49d320c71ccaa57c9e0ac30cf2ed5e488ea24501618911d448b0e220d7889e359101939276b95e26caf638d72bd764450161d1532a910b3be5242e221870334d0b8292742cd302ac164e859a6532523c62243c9ac9c2a6232d82c5c4158e2a606c39584450529d0c88a0b2b10240e22789113c60b4f424206023aa0ac34d8c344461c160eb90a8cd55969a2e132bb4d89122e459532b26e2625a4caecd36b92b25b2741c5489145c0c41922f76190b10e5db4c5d905939ee3de1612e530cf418f74bc5c20de26f69cac5d8ce61a6d075c848976d309dbbd8e2448369976650ca96a6c9689b2ecd391c1c81a464fd8640d235dc6612b1)
(br 131
(k 9 16 0x82aec7cb3c67852ce70b5da642044f9def91de995d9a7091022ee0a04f19d770b4cbac1d4af7587541632c31ae578751473aabc444eaeb20675b5c1d57e23e8710643afdd619453662909e288afdae51c32a4d232623ec455ebb4c8398aebb176879d45d8d23a8879bd32af12b40e227c895bc50f117034cb5d9e126379c44ad21758ac9749387c144161ef927e22e0675c4422e06106bf7587557a6586a923e1870f12e43aed0a929231748498775494ea0efa5936bb17657a4c21606cf20675b0e2227f0b126eb19efb1d6c31e2d382ae46798628e6b923091de54936678187d936c34b8cf21e81b0d16042c3e320de8b54b0c548a9619f684afdd609b4ccb48b24a0a7c8d328baa50b6b972222991194fc5dd66710e4b44c9953629a858c865465df095d86b8aca1d2384aec21d76495171bdae75835d2e43aee128569ac4ab9223d8cf6992d1df0342c438de5d99ed3928751bc8aaec13f47b6c0df617e67a8c3c8e63eedabb4c854837aa4ab036189728c4b94703256264c381aa50b0979c51f42cfa4ad4b42cded36b8a325cbb40c4b819e5efb5d8a6a53254ec379d6069b0a6cee07191199d8aacee52ef0971bc8747d360873594e7123e961ec875db4e12c9)
(br 136
(k 9 15 0x3ac85936f71d61f6910c6eb7ba148990b75a2c819ee45b3c48b0c3bd274889161b1c45dd64c477a1619d7ed70675fbad32bb11380a567d83a93180a6c95abd322067b9d6fb1ae75a2c4592b24445a56eb47ac47589b2bceba3898a6ceb2be564c60248d2b42ceb217036ba657e2bcb11361f55e1d53125a579f57e995d8a33dc404bb4cc9c969010fa6793a062647d7bc4c8097695abc5797642d1644d4610b4ac7da799c8b81b5d9e3dc4058e819162fc83245ee7b2aa9687bafd066ba6586a91de54833c7b23c5393cac53ca695c2c1ed3720685a8f4f4aca69b9285d8f6f1112969e27bc4c828a996935545e32b23254bae2e2ecf71463d921338f296bbc3a8f7859211e52d7794c758f74b6165492d77a248589333d532b0f69b1767593f819ef197d86391f2d3dd86b92160f775147ba99d3f22c998187520685c95171032172d9295d103a2cfc85a572d4ca6e4e48425a6f0de5fd5d36a31de3be42265e2c7099494a797f453c8f1136ef96c9c4c877952fb1329b3389b3bd170328a4f51e67848cd5272524a4fb0b2a69e3ec22e167d5fbde2612351c9c28cf213699338a93bc9b42d17036b8971f6c740c81a2c4588b206a93dbdd86c9)
(k 9 15 0x26caf35c3dd031a70914d93a12fb4891340c3ac242b85737bed3645d01425aec90c74d921578af2629b136cf1133ed3657afc57881d34819f72954b0c4a457c853154cacea227053dd09136cf1ee82b0e1e2124db1c639164d8a957afc9390554b0e021f280aa5ae40c5fbec3bcf9328f3311524da4649c9b7dabc54a4e77b5c818a14564e4d84dc0ddf095d9030875dc24206c73d9f621d77270f798a424ed272267da9b4517f3180aa42068b14e39aee12ef094a8a1c61303b0884a8afb9091324e5dbec93c0e6211f44e2a93dac81a4efb206939768ac26029b64a649490b34e0a2a3290723c4a62ada705958c3085a458e42586650916390b5c9872b093a067ba4616bf5890b43c95a5c3ed2261a12c71de8b0f148b4d9233c2fd019aa4e2074334c40ec31309e4793f27216bf48869d84bf6b84b9a48120278c7c1d45748a0221257409e2bf33c40d0238867a04712b93b789bd36c9518c343c57aec61a1e2bd763acbb42ca76110f63857c9d862bc85bad774f09f7590b49c45b3c45b1d5e18e57c9d872b15e3ad3e808af95827cc6eb2bd761eeeb146af85887176af77afc93a067b9865f85fa6d161874743d2b6393109348cced712691c2576b1212176671e451976552067d97709938d78588b1161cd770935dde28c4252728e067108b28cbb42df681c8444df68591549cef1470338cc43c83899ca9a4e795d9162772742d4701246f14db253325))))
(br 62
(k 9 16 0x751ae809746f2043a833afc5564ebb7d92734dae2ec89a4ec780a641022bd272b256fb27a4b55d95c064e4acbf858812bb2b2664855d93d1c93c06326990b2325b22c4263225ac793bec8489193afd6235c2aa168ca7d460815d9016385db1cf15fc9c638bb2bcc75fc2c9b34d332509f409277d9130af409e2d76788f6190b13f2be572712b54a16fb12654963196393d15f2b13f9e863cfcf72be56550af95c2c95aa497a4e1634d908489634da28eb2bcf72a6bb195cbcc2fe4e4d84fcf742afcbb8c8338f257cac2ee8a2bcf7aec657230d132e42ecf3a28de61963190af678b961c05531115e2641ce66b175842e8a99216d71322fd62136f14fbad764cd2d43cd71e254abd9e3ac8f02e963333ae3222ceb43caf549cd8633cb1698bb0855dccc27d76eb02ed15215788507b4f90e57d167e28c972ee5b0b0bb2bd9ea92024b502175e22566f58b4d7307)
(br 150
(k 9 13 0x44cfb4442edf66b849df69147c9493a162ed366bbcc1d6bf30d164b8995d9a7070c7388898f33ee9ec72ec14d232b938cf1f6bb4d8a1c3c67c4c48cad0769ba444e2243c38abcc383861bcc2ecf32e85d61c1c19f2b43e0e79c4e921f63cd114cc9c41cba4c8cf0de4cb1e231320e798639a622c3808fb1f6910f149932af2564d901222912c59f13057cace612b2ea5ccf5591353c58a232b63b0dd2a926e8988f1ccc395a0224ad73ec48c042991224656e99388ba2695ba4162d73ad4e3a6121cc9761d0c12759958e98b91384895ba501618572c4937dc9ce23acd7102914244cc061640448c4d09202eb1624c8e994b5da6c10a988926216549a68f304a337874a0e5330c42d82931d20e652e0f0b34d826f06f958a34d851bed53113a825e4b0b34ca321669b0414e561277d94d3645c6f1ada6e94083ec4b9466f8586f69c1c7da564ae4e44cfb4dc4442cde61902c10bb9594f0de408c72b9391707329a046f69ba49a1a725127256d38bba4859a7070c1938c112f07859a641ce9405526f24e41e163a5072564495e83c4552fb0e9444c193911202e954b0cbab9)
(br 54
(k 8 13 0x17e31a32839d25d069a1ecf30e0e244578c748c0622244c374aa47986722c63b4c3386788a4463c25d2b10d374a0218ee984a6444c979e6eb425623ad59162910f38c9d309858992121049123309a99f650cf393cdc9292774927122eb8cca4c626474ca484b1da6c10c711ec3888eb30d070d72bcc379a8429c759ae93948c363b04ba0d342c1c3ac9b458c784bcc3acc335c8240c8cbad279b98e1c493cdcc784b0562182699f631e02af0c780b0c69a4e4da1e30cc134cc7808c779c4c3064e69b5c7d9af094ccf48388b26693abd09748bb4c903232eb2327dc2527608eb132c1478d7222799ae80b0c35d32bf55826c79c6448cadd22c4c17dc9c304f3939361f72726c455525664f2b74a02c311926dd218288a4458d1c4664ef37dc258f4d)
(k 9 15 0xeb1e6d7424c310ab126684ae435d014c909031a046f4c96255928a1204b11ae80a64619095c98de61ae6f0e635cdeb11f6265ae8160c9c58a6c0de4c85f4bd02d760837ac4811624cd144cd0f37ae60ed31d2305f618274d148f08cbcc49cadd27db1d5e232c10d380a648f2add622c8518e9111657893ba4f363901399544ad198090120249c658ec107bbce0228a75c060e46507404f315e33d561ed8f2b74aa58630442d16ab6b83d8e6553dcaf34c959a61832b34e028c83dc9dd28393334c399a6e915e69c1ca717107959d619ea99f8e957895c9c74a030b46582699bc75a422aa7e1ee3cd5e24d832185941060a4e5721939633ac4b8e642bdc1e69360c9e32fb18e3988525ca99f8749f695c9c939d719609eec35c841514a18bb9794635ceb30d19838af35cc350d191762ed5f27799541f6af3ac8794580b0e223ac80a1ec383aa43cd1612f3ce4efb5788107353a7dd60734cc9c51532d36b88b2026b9cc4be02c761b048ca4e69875c1c75a3254c4483b0480982d38b8a921e93a6675954799d73f1e6af2322032b93b04d33793f3dc93a32c161ae67a5d))))))
(br 92
(br 88
(k 8 13 0x1054ac3caaaef05f20e9e24e56fb156959762665f0639f8be37a0df719087d56629ea5622f3d1771977853da70b1272b12e49aee0f711e28c8445de95d5469bc44ada7194b88ca4a5d1766f509b443d4224b0f2731722e37cae0a2ab4f0f33d7789cd3c929272b7d89db4cbb1095dbee321a7394ac4960b0f12e50aee0e810bb848d30de67aee160d378a44831a72b8b845de29127655c3cbb778832ec5d9272b7dcd434d5640cd39d88199cf7276d31239e8ee48e33554181f7559fa969740cf723ea79174954f788ab14f3b8cb4d2234c81d2c48e7a8c94f9acec465861dda6ab878499e41426b24d8667126f7094c9443cef175089dc5d2e2524b10637cecab53b4e5619cd342433a1269c643389dc95176988398e1219d0937a85770d)
(k 9 15 0x25e6f3ecce5f55143cf27ba4c338f23edeec30d36b886b4c28b2f69b5d4e7d887a5e671e4f761aac94a323ec30e7e69c1ec25484fdf7619a8a90fbb0cd5423a50749445d256bcd5e215649cac19ec67ba7efb88c14838ba544b0bde4a20f394ac67aeeca1266743cf33c8a72dc79a1ec35085dcf4699f69597692cbcf78c8a2bec6b933202f335e8a7927a1ad332ec7934e5e7b853d7c6b9773328c3ee72809e6f7a2c6453a1247d2719cd34250e51891a3e97bedef55889070d383951125a8c1d013cd2c4062e17751929194ad076190109329ea3253c8bb848a746453d55a72f0a713b809be7e77a8c6189f97d0f3bd074aee280ba4b8a564ae02f78e92f21ca3212ef06743946fb3a46992543501a5884c04d79e88bd450121a80c265e1ae33b0dd2a112f434b0ba6564361e798d333e02799a8a74949592b69c5c8ba1f0909328cd38b93f34d4e47612d7063976849ee9997d2567bec87ac69f8a769c1e0a81))
(br 88
(k 8 13 0x4351917f3f21a434c97dbdc1ccf75f976e917e838818c864c64e641cfb3e48f3e8ab05dbe60e324bf7d9cd42122812ac53e469393d8b9cc39afcbb74824e73aa90787b3c3dd9efb1220e68341dd2245f6bb2c616f1f48eaa2333b8788312e43c1d76d386c240fa8b54892c0c388f1205432b232516563e8f9106f1205428b8384266b2518e7d12e32606204c97b91f3dd8ea17d90f2769599c41a2cf72321239f909939ee83aa88ca9e1e12e465266728a4c5458ca2e56711ee9188b19cf79c84d6631526284a9e1e43c9f903ad99c41887a7e5d204ce8b95a861a41cf749c8698f2314e419232468ca1af7aaa444b9252460614f032a8ab29e91a0683cecce24681a0e6713b8ba4683458ab3ed19435ef391258192e31caa2073548c1c6a292a4cce26b3145cadd2c3)
(br 100
(k 8 12 0xd722a8ea12204c78f884cde0e47c5fc745fc25de20ec31357dc2445e8a1a71f9bb5e7aa11072a32f1aea308ed44f14266abf4888198ec34244265eef0a8cbe3a1032f84c1c34c7313645a050e47d46d7212bf50c940ce84afc7dbdce6479023bc8ea127323ac70bf6b9b46ba7a2cb09979ee815089ea1cbf0873f13324dae12b21afe3a8b186f754c6431e4669a06204a98c8264a163c8c63c0d7e83828e7e1f4f2991162a497942814cc75362844ca6c8f097cdc97d15427384899a6f0342c4384d284ba519a68123a23a8b54bc5af01)
(k 9 14 0x202c70fb499014caec3a59e2645b90d4cc9d7e91101246e94ca6c4c90e519d228ce967886a657ed717e24ca78c9312447d1c4872fe1a0f182c0c67b1dd2c31224d9ae26cd76788ca1a415d3036198e3a48735c4343a50185bc53226d56bf049a6536c71ae20a938c91121cbf8689920467b1dd2c333cfc50451194f14159e3a41d280bc59e206f12ad7e878e8b72aca321c8eba43c662206f180a1a475d2cf15621c21e66ab888e940532bf6b897a0a1d57f190e24190e5fc349aa0a27ef18eba5868b0995f83ed22ab21a74a029914180b3e4e19e63ba463c063a053a44837dc648eba488c3586f720a7c91d35c4ed0574c250206f8e9cc9ac157e1167da043a902205f69b21a6ba3a35c122fb93a3a6b9d66abf5583e6463a505409235fc244063a40477a031d6381def998a3ac721abf91a6c8e9a6379f2212a8c14339058f8e9378bf450df5340b5d320fa24f0d1ee77a02c74ca6c1f30d69c2442e0626495be5a6d75b83a4bf9aaacc71ee83a3248cb71ef359293574884d2c4acde91ba4bf3de1b29074a3ec7ae8a754845aa4de4ac83ca4f131d6e18ee912284c9415691929766b051e28289ea4af12adae11684d2cf786be47c8f9868c73e4418a787c36461099797e7bc356e9913f4264a3cdf643e1a1af0f10f84be491ca453886c3e13359e9034650911d92c1c24b458ea6ad725284c365e4acd720e0d6c718f232fc75d243417e8afb7ba0586a1)))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1 :=
  fun r h108 hp hmid e1 h3 h15 =>
    OMA.W315FirstRed.closed_to 115 (by decide) [89] [] (by decide) OMA.W315FirstRed.r_bits115 OMA.W315FirstRed.b_bits115
      OMA.W315FirstRed.closed115 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e1)
      (fun q hq => by cases hq) h3 h15
