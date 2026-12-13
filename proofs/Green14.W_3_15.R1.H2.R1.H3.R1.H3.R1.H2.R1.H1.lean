import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H3_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1`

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

def rootR118 : Nat := 0x401800000000000000000000000000
def rootB118 : Nat := 0x20000000000000000000000003fe000000000000000000000000000

lemma r_bits118 : ∀ x : Fin 218, Bit rootR118 x.val → x.val = 108 ∨ x.val = 118 ∨ x.val ∈ ([107] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits118 : ∀ x : Fin 218, Bit rootB118 x.val → (108 < x.val ∧ x.val < 118) ∨ x.val = 217 ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed118 : ClosedState 218 (rootR118, rootB118) :=
(br 121
(br 104
(br 105
(br 91
(k 7 11 0x1331d3fc23cabb2c444c9630502e93e792455a52ca32227fac51a46c8dc4427e6f0b236ff4289291e53a64a12c4db310f590851c6dfa48616484870ca4ad314f50aa38889fcac49cf14cc7e0a8911612d90cad1e4844fac44f889ad906a38d8872355612747a3f210469fc9f8dac61646c8ea1cb10a59ac3b3f9161ad3d41c85fe47c4edff2124a1fc9fa0e9629aaccad2542c6c23c834fc9c8fbc60aa5)
(br 94
(br 85
(k 6 9 0x11f0a590c64929310f7174abf4484b1256624854b0b24213e4492f453c892a5d624854b112469394f05f38cfe562449712a8b8f89fa4447d3f3da964b05)
(k 7 12 0x88a0a7f9192430b444859130547a947e87b2c47f9eea58c852c8452bdcb188896a429392542a960a9b1fa14b21292f77f847c847fa8ab18284c8f3450f761a94418e640ac62297131225fa0f6fd242fb8b92147c90a3696c9490a2490a944a962909253ccc6164c420d3a8d9ec7fa5ca58c875294792149283dbdcb112e3d9e68a7307b3ca3e222572327e2964e8f24647e42ff0492151224a8552c6e0a9f))
(br 97
(br 82
(k 7 12 0xfea3d24830f190835963398e8a6c8426e6e41bde32ff2364ad1f9089723c8920c95a3625e3f61249210977f88955c7c7fa3e8d9ee93c669a24e7bc650a46c8fa5c2b29f8da1497a7e8dbc4418f142c9e4b0515623282a7d0a24a96a4e9ca5493c149ca4f2147c2c478a33dd3e4dd2517ca78f82fa249b89f92a3c47a0e7f11)
(k 7 10 0x3fd0b1fe226169d1fa13f3692f1f8287acb42ecc6169509512a6d8d88fa5e0a88a9c2430b10b11448ff4452ea910597a3e147111461fc854ac167e4449d4944454653a14959888e91f42c447f91fa2c152eb1))
(br 88
(k 7 10 0x974294b1912a5283294aef8e88da1456a9632ff07b2964a494fe12b3115aa54fc2c9882f8f68dbbe8a494514be8d28a92a5d5a0f64cd1b2fa7cef1314f4be92cfd0a13e851fc42a9d4b1109f3e8a75284fc9df61b49713e3fa949f97e5621442a964b05)
(br 85
(k 6 10 0x8977a7f1b45c778ea1d55222c9ea34928ea975693f10e90bbd4b11096a429595a4a25662262951ea894fc2c48d2a48ca5a784fa552b9fc141531b7a88907990ab49598848ab632ff)
(k 7 11 0x14e7fc8c8b9218582aa7e228907588a5c519214451242d2a24b112429b87ba4287929214ac2d1ea5085a3cf64452e10b111174690a565173ccc452c4aa4b1b3f9117b931859ec4ce22974f84852e45bfc0d685519ef111197b892a32f7478954fc2d4aad))))))
(br 99
(br 85
(br 119
(k 7 9 0x4d4a50a0a24a98dbf48c858945392a636ff03dd14aa11b2325d5a484ea53436cfc412465523696cc52a4848723496a367b52c444c495c952a12b25a58254df378d8951322652b311314aa24548c244a96430b)
(br 127
(k 5 10 0x2b6627a92b789527ec743ed3178c5c12b393351a7e9531b11b4866a828ad29d4b19)
(k 7 9 0x1190898bbf495a4e48e3b110a5909374c59a25aa54c52b0b27a66a3249c4b52a66aa62214b2782d3c3891a4dc95a4b278888d16246c9e0a4ad1b11b1724a95c75fb3f0f6485128c844c5dfa2b456c942a642669d41cd272a8971ed9a9588891a367ea4e95828a59e44692745cf2ad098cb52a7b0ea7a8a5cb5274aa26169f)))
(br 125
(br 88
(k 7 10 0xef4bc849c8e620f516693e4bcb41ec32a9507479194bb0c8d9524c521243059384ed4a8f12747885afade5f8c9230be85236a5445dea30e28884c53b194851b42890a3696c452a4b51b485ea2471b2365067f274b60a83)
(k 7 9 0x9d1547511b42dfa9513f95a4e8dc1451843a244b86b44a8d3ea912a90911485162228ca5c4d4953fa167b4fab490a365c91921677c844e6228ca0ab94584693f2709f5cc644686b4faa4a6a8e46e22ef51a942544bc153e46d462249709f51c1d524842153f0512146d1e9524e49d478ca8d4ac3))
(br 130
(k 7 11 0x25c469074964e49c53c6c9bbde3223e16a518648d4e0cd8da7e7b12b7e92b93a5c8ca1693c1d3e4650b49d4ab91724bcfd10b0b4c9192422665b0b52acc8d92b48d1b46a1629412b2fa4a85a5bdc4f83ea0d0b1b8c93f48c96c1c24a6b839e44b65624d2d35a5c9f92d4fe768da0e4eb1)
(br 120
(k 7 9 0x2b427cad3d967172622b45694e295732b8e8a92b422e9622e420f74b1732b7ba9632ff07b8d6a5255521eead02da4d52950b63de46a5948ad17256c9c30ca5358a3254b6a9928a9296ad06725e8b518458f74b7ba963307)
(br 140
(k 7 11 0x5994b2c41ee97357f82e53e58d2e0e9d09f5489f3fc4eced1b58a145c95a215622367bd541c48520c7b7bbfe46106b115a8583a340b183a764a1fe4bdfab92b44465a92ac4ca2749893ab142a5c2e4a79ca7a2b6964382173747b0c4ea5a935882fc1d4610a3dd2ca9a8e9ba9e22dff1b1724c66f0b4adee0d6969170713a45bfd2ea5)
(k 6 9 0x1271d14612aa92c527070f68da56256a377c443d854435c9d62494cd2542c49f929ad532d83854cfc1e526ef0a92563dac52a2a4ef52cb62297))))))
(br 123
(br 130
(br 89
(k 6 9 0x9e458a53fd2c27e368513ecd14158c679966e4f5412de3ed45598d8a9cdc3fca44fc6d9aa113230cbd2c4999b8132fd8fd150223e95bf572972421369f91833e6e9b0aca7d0b358d8992963ef1)
(br 92
(k 6 10 0x24a8320e7305b2e85b2a91a4a5253894e9121614b419d4e24694e2168f52a2c4ae4e445fa1163ed2e329704bcee3e92897958a58c92b27695a5dfaa3)
(k 7 10 0x4ba544189bc449fc94ca097a693742c65fe10a3f8a1c85372578a945294616d3720d0a1ccff4b87f42c5263e46e4a9b66ac42374b2365b1ff2319f374f94e136c314a1ce4683a7c91a9cde2c447d21465fe9f0f6459193f656a70f64091e10b217fa6d2ebd)))
(br 120
(k 7 10 0x4f84fa2d53071074f849a749f67897a9b2b20c9792f4795a1b469a6a2ca352c64504fe2a5321fd4a194a528a52ca452953250cf4589fa5c660eb308519ea92e48d8f64dd0aa58c88b09d5c94a22d53258382a64298a142a5163f84baa67f2525a25a4b529ba9fc924850a1fd3f92a9626c3)
(br 140
(br 92
(k 6 8 0x5f48d0712b4987145b3c2b516a50cf4e94627ccf928cf2a4a5a7cea1528b19ca352a0c7f933458fd95856d2d2b92899a968b4ad4a97)
(k 7 10 0x3fe5614e6945889d4cf64dc34962ff4daf410ab19889d83846aa59e4dd29274328ea42bfd2e4dc9bc4457d4e851163d8ff4da5c4b8ff42a84a799e7f8f628e44ea69d2968dbfd0a8352b0c1fc8b9b8cf27e3622c9d19e274589955a7fa58489d5522746190e4fcdc589864fc6d0a09f0e23db3d3b4b0659b84fd2d3b0b29e13b6f4fc6d0617a58cdc810b198a752eb3))
(k 7 11 0x539074fa22b928a9a9662a642172a992a0e26ca924e54ae622294bd2ccb11cc16c7e9ec8b619669d0bd398bd47c442758659c1e5a972164d822d3b1342c9894b1b054a2e2685cdd86263355043f63e26e852a59e1ecb1294528b15690b373fc4d07030ad3259bc2d66a1))))
(br 141
(br 89
(k 7 11 0xb127c588853f5474f12f25e6710a52d373fac433b36164d4929379ac4ca3335faa115225aa0b352221689896c2d4166c7d16ab10a4962633c2b4852da7d46122ab27d9af111209f9fa0d461625293e83284fe19e8b19e670cf1ec9f209fc0fe41508674c9bc4f8a12949f3f89932a0d0a156910a12ae3e8b09f41a8d9a33ca52642de7e2ae3e67a44132fd2de3e47d3767a2ca7a3ea313e2dd51529fde305)
(br 97
(br 125
(k 6 8 0x54bfc58a3c9f13e54b3c2aca9218ae6799c52846cd485295e22ba8c2566233d52106b128c54a554a7f)
(k 7 12 0x99a947eb3c3d83fd3c53cfeff52a0c163312961633ca514a857f9197ea84465fe47dfa42d114483f5165194485a4f2d1fe67988a93f67e2551328d4aab26a528274bb35988539eccf296328993f11328d3b3117254946cf7ebc4509560e6952143f48d55cfcf628c7352c2dcde41a144188388c9c5cbc5124948523e4de168b28c1bcda2150629f254dde27f5284666e22d729f2844590aa529c78a8d9f05))
(br 91
(br 130
(k 6 12 0x11102bcdc6f45907594fa160cda6cac559473fa0a244f50a53d3f88883589218589b91a8b28c92bc4a7a6e9fa0d3ea513651851a154228d1acf)
(k 7 11 0x146cf1165189f06551d3c58c2c42a72ff41a943a9ea1eb314650a11942ac54a4d842cc4e60ca42bf546a114b44d1610b31226a54189f23ea319a4fe4a6d2aa9aa244d946cf7ebc4469355050b488cd217253d445a4b3f3683ca268b1de889eaa3448225463fd171d0cd7f8a388a3466c2d4aab))
(br 94
(k 7 11 0x368f652a9c9f14f3fd06398fe33d1622c233376790b464f67914a834f873334834dc14678a533d1612a73334834dbec26d1f3bc779369f3d84abbd121feb12542960a911367ea16cd3389894b1929666bf48fc2d16ab)
(br 92
(k 7 11 0x730f152a2c8b83cc1447dfaf13d83a9e41d4f2fb0a57f9faf108933cea3e90b5291b0545a7c08a4acc5e210735255f627e838290558841bec82bc54aa31522a63e7793e0d68fa343351a2352aa92821b51a2324fde2fd3da44ce06541522cd0f69515277a95462548299a751fa77a163fc6746cc43a878bf4f61d53e4e49f46cfc4e51a85a9516ab)
(k 5 6 0x2467da0a9b13e4fc85cc47fc8cceab0f57d95149e0aa3))))))
(br 147
(br 81
(k 7 11 0x41c1444c8382d147da7488a0aab20e508a525d298c895c1e0a33d0525707788892955646478c1c3fc4df6c3041c16524c4cf4142d8839dc1de205f9fa2425a7744a9556b7097296324c492c1de24ed2b13f632533f8291913f3292a52c4452c15562631322e89ca42f92e52c649fc15f6b9)
(br 75
(k 7 13 0x9b0714962282aac8ca0e1632b888a74dc838289d7d9110cf054d91308158c450555af44651127e41c14d6415f644c494953c8204beb129495494cd9fc4446c1556b922612a1e64aab0ab89cb6221e32b839190ff137d9371cc7da3c52bc4b923e78aae0ac3)
(k 7 11 0x9b11e4e89326e0abd2524fc3ca0acf9b90b2971913f9ba53054188396c27e0a4fd5327e0e41e768378adc33c5b91ea58284e90547a95f644d0578b0c48616888b78284da0c85986a13c4514b94f986fb033a5616898c34eaae623bc7da7e462c49541482962c31e282ade0e44d070bd2e53f050bd82a6d9e73)))
(br 153
(br 75
(k 7 9 0xf258b0c3f5562b495a74cd9a8ad2a4ef52ae42f432ae59e1debd03cb3cca13b2f52ae5f719061c955209f92ae6330711f4ad7247ccf4d8c3067d052ab95492d172fb7e8bd0a352ae413f5392ac63311)
(k 7 11 0x20e7fa7c44519232794fbec7d867a0e52c64839078cbc53eb917233d5220d4a19ea950854b3cff41de2c30b920d4a67a0e14aff29666c1de2b702563f310953095266cfc47d1a8ca962227e161733110e66a95feab1e233e321de4fc8c27e72a57d9190ca8f923929234a91952aac29572fb8887d9e2a907d906a55cc648c867a0c8c8cf27e4b4b78ade0ea3))
(br 81
(br 159
(k 6 8 0x9548c7a986fb16f0516223cab549139a9de08952aad6f2d117113135584c5731326b177d885334b719aab0ab25e3e25d2b88ae60afd)
(k 7 11 0x1111235896f053ec44c9b2cd2f2922630df69d222918b78fa26ab2222de0a7d882c7d57210a3a5ea52e6325452d0cf9dc660e2e42ae3eb782bc45b91394859c1cfb4e956186fb25f059091313e52ae495a270507b27cfe14a92c659e13f195c88bcb41fca9b3cd24fc956f077885985992eb997c64678ab2e5df130895c84953ef159c5dfb4b))
(br 75
(k 7 12 0x549de116a58cbfc2c5fe38859cdd2b3fc1452a261ccab82a0f2d26e13a13e79275732f1663ca0b370f23a90a2e60aff8c87f17a61bfcef09d5e89d5cb3e26fd0b9828bd14a58b0c829e2b33f84a844c4d1155962c314a9a91f82ae51a3d44aa4a4792578c1c25491c9557111fe55a5a2cc92b0de313549de292acaac329e261c7433495157058f8cd41657110b9558852f4992ad6613243accab44c4dfb3f)
(k 7 11 0x10726e7fc4c549fac326e3f5410612a52a0e32d5059b2b888a923afd1fb410a944cb626ab1218984fbf4b988bec4697a335662f4cd2355627ca52ad6e142b312a5e99aab13252ade4216613ccd55c4c4f9571f7ec145c85d9b855846aac9f5c89f5bc7e0a2dc549053356f258380f6a53f95223a992adfab31725088d5594a2249297552c30ea329525694a52cab279217fade26f1)))))))))
(br 99
(br 140
(br 82
(br 86
(k 7 11 0x5954d21c309233d26693a2a4bac43f6965450af710e266ef5191b34d62244b79849ba56f12569ba15ee45058a1451a45a6185161a445985ee4cca1a66f71113c9ee6107921e66911333cac4b35d01ac8b9782aeca8d27e967978899a4e7934d6349042bde224dc8b9acf748af43fcf250c658f64dccb4fdc4c234c9734825e9a6909722dff2f15e17cef4591e4392f0b288f11e4d325d6321)
(br 92
(k 7 13 0x889e452d273ca0404fa16819ca2e0a1ed0e4447791e4fa054621c8f58bec368f71b4a9888cb1ec8b4089323d628d24e7e93a1ec49b2c4459733196fd3c92b4bd1511165ccd16971462c4aa2567da8cce2967b08a3ecc6a33c92b4ed3313e21dff4b0691e6ba4e4db2f4594b4adeef1)
(br 68
(k 7 11 0x519ee51051a5828d2cf7b8964778f2bd1522ac5e952d39c90a9110e454ef519ee21ca33dec28113346d0a1ae7223693bbd4615645cdc9c916cb7bc449b895bdd4e3ecff17c40d2c459032fa4bc4524cb0f6ab14ef17f8d317ccb3be161a657ce44d10aa732ca593b42e92a6bbdf721)
(br 62
(k 7 12 0x1164f90e34cb31279294e7b8284bc947ebbd464dc69cadee8110221549534f22932b14995a76ff14792861a49df0b4b92f2bca4bfc17eef0b29715698511864f9346197c8bc943ca9cef7dc842a65e49418c5b1ad0216c6b54967495189f3fe427bbc42f878a3e764e829cef90a92790daa489329e76d342883bc4195463dbec28f0b8ab4e4ab1)
(br 50
(k 7 11 0x2428bce4f710546c82c2e727bcdc3697a4e4f740a43253bc40840a42f1928f19b9deb3036a44819c8b18a88d24c8b3ede21a68da766b3ec8b4791124e8aa724ba047ba42f12423692eb13da9c4bcf74e5224e5334149c933aebde224f52f223274e44ae72aebdc8291749caf9e9eefd4088d2cc46a9c3ba4c871337da3d6245445abe42cb)
(k 5 8 0x81216af2c4588b1485f646c32d5f2782a3c20642589271bcab34c82a4258bec82a7156b3))))))
(br 86
(br 138
(k 6 9 0xf12ea7c69af4848914bd168711a156519a869a7d52a30b3a248f6982f4ab28a24711f517211de236aa46d1eb1)
(br 122
(k 5 7 0x28c98ccc54c6c97c248da120bf5d989664bac42869f2c66321)
(br 146
(k 5 8 0x46d270fb213c4999ef232424ced25490b2f49f3ea5c6489155acc2a53e5897b07)
(k 7 12 0x1629d2875d12ebd058a751b14658b4c9bbdcbe27c6b28c389e287262f71ee38af498c85161fa871de54a8c4f97a792629196683bdc7dc8412e47af5217da0eb1a884d1e47f9531b2462c60f3308fa6a461634983bdc25d6248cb36495721baa149194b166a98d88d1c4918483fd56914c5ee215090cb2ac9784c8c13c87a1cc64335))))
(br 94
(br 138
(k 6 7 0x14e5ca5c3e8e2d304d4489f2bc4fb4cfb2114e245722829f0e2a73ec1427d064b8b91f6aa4ed1b25d1eb1)
(k 7 12 0x274889e4f71063fd1148d074991e4bac44c5233884ba249d32cd45c8f79183ee4e7eae52e4bc358913cd2c9ca5ab13de0f250be91a0e25c8392e8f2ac3ec7f9e4fd98a9cca4c4911fe7dc848d931909ef354487b8f29f1f6a720eb13ea145c89309d24ce2a709f275062c47b49ae415e7b10ab14992e162854f9f64612645d2c1f53e4e89357c9e0f05))
(br 78
(br 88
(k 6 9 0x3d483c947a972970e23ea1432a4a13d27172970f5419664ba04419a6a938d5424ef5216622a60e25ac31ed2e8f)
(k 7 11 0xfd2a4928ca7eae43d95e5c9253d5567907b4b92532d5e12f355c8fd5987aa04699c5532f10aae884cc47a8ca9111a30df6559c66a14e779ea891667140a8c288e2555392a4559c49c8e2479966a928ab4c4712050af7047ce493c9522106599f5020ff27e46ab18655acce3051123887d918ef598af2627aaacf21c457cc51f21))
(br 88
(br 66
(k 6 9 0x1f49f12eef11b3ddfe46ca32463da9c97778f74f9344c54e4b8e2242419ec977a85f41cfa7911b8a8fb8392e8f)
(k 7 12 0x106a70e693389b429cda426bb2341c4ae12971090beb99192783c149c91e23657ce48f5c91b424e31512e11e5d292718abd427df64bc49906af1069f23e0a52c837a84993e2569da4c9f38c147dc964612755599051264fa461e69627c9da668f7d857a5b3b41c960e13948946ef4ec34d264ac834f817d3b519c51b55276788afa8e5f1473b7d91b2433b41a3e2a7d))
(br 84
(k 6 10 0x173231465cc54f51664b90710b1ac8a974f89721d9228cb37a921242d3236a3242c38a9f48396641cb3a88f11672133923224b38d847c542ad468969827c7eaad123e92483c95ee85)
(k 7 11 0x224b307b57877a05667d1124ba2a29c32bdc29c3da0cca22a7aa0512a357a34828973c505456921de974084ba2aa720e8aa8d8648c3cc1ca5a567da167ea5c20c9740c1414681a4c553e4d483c151522b0b26a48e0a8aa9c918aa41c1c46b49a5e0a08b38c14878aa7d1ab9)))))))
(br 122
(br 130
(k 7 11 0xb31562cd023fc9fa0eaf1358da16b348b249292e8390b59a748582c9033912585d464e12a34d0b40ce42c9274e48540d463649c4bec25d67292b4e42a50858d9379089512f4946e165349fc944944993ecb20c25c839290a9583d042569b0909f92c864eb1)
(br 125
(br 138
(k 7 10 0x2347124442d2a5384099a8d57b24245314a840a928d14940b4d4690a941a68591b315052a90ab459d3b336721c499a2e4b48d9fa8ccdb0a42a912a254e2a08951f48da4a361fc4b9461fc9f41c9c25ca3a4927a0a342348541a42a99f8a5127419f4478ba9512d8ba622bf3fa0a355eb1)
(k 7 10 0xb115656cd456b4ca90a527c5be82a4ac64e54c1c4299a3366a548a50f7514a46685f1ed63319381c59aab294a91319388d10647c1c234b27ba8ac65a2b4a909f3891254aac3dac493952a590c5c4f9315587952962254cd292b10ab6691758cc64e294cd13e1ed5e1eccb47ac65b0b))
(br 105
(k 7 10 0x242a52a4ad1314854a585215485192b4112b314855b150955584acc55a0e32d54c6c24e955588d57851c9ca0cbca0c8490aac4c52a25c7b97b255b0924a2b6622a50e24a8ad845695f4115f5594b14b5f2368ad655a57cc52a23ca492aaf0a592a2aa92628aab65f0b)
(br 100
(br 133
(k 6 8 0x25a970794a9deab19aaf077a459a5ad2ab31414c65e22a57613314aab44bd6624e979289512a972ce5a25423d2a73988634bcaf29239a3e2ab1)
(k 7 9 0x54cb4152a72addf1b15a4c5622ae8654c544552a0f68d578a095f155688bcb43dc9c2149522e9da369315588588e32d1862548558c544ac979aea22a26b58c9553070f65995623646cf6af46849ddeab1deb34a8812347d102711272f8ef29b272489738a55622546112a51a5e711414aac55b09))
(k 7 12 0x83a16b32940a34f9867183a16a921216446d24a90f6950f67183895a544ad2616b1066c5d1a534669c4ad938ad4551b14d58c9dde4cd1512245d6214f1b778449ac6754858c54e32d7f81c65aa0a5424662cd162336822c4494851c4ad989e66e9f162448b15052aaf038cb5414a852cb515a591558bbe16ab)))))
(br 86
(br 120
(br 131
(k 6 9 0xa4aaa75254a1a4ea525650d2b49eaa2544aa367b1112a2cd6249d2f57897a868d45c54324b1a481ecb14b87d4fd24b7a564e27d5325)
(k 7 11 0x484296ba90cc49884a8955283fd2d67257e84dd4b2112734e43310951a6a1c84f7257dc5ca1921255a627f274bc13f4b8ba5f2513e51a5f2b7e92125424a7f4fb2c4aa42ab13e4a946af095c5dfa48495a1a2c2b8953d9215291a4853e4844ac9562d37dc541a7159993d9193d9088aa2d5114ad322a9e82f8fe4fa56ab3f958f72c493a544c9564fe4e27c99699271323cb4d4b212a64b11))
(br 100
(k 7 11 0x1172561edf6989318b893a560f291663f62e2cc93cc6161513dc9e0f250d344898b4c9ebbdfe23c77a4a9714977a4ab31f625c4292b71afcc6172107b9384acf6421463dc8c4c92ab30e23ea5e5624f55838859ccaea8a9aa4f4324f1798c2492834d1e23d3f7dc96422569549469d256222442c7f34d2a254a728d1241146979a6859443fd3f4a8ff5195557e5e712128d88d14e951fe9769ac66315)
(br 105
(br 138
(k 6 9 0x92d045ecc44690ba088587338a3662950c27da4a8885b98898a349f38a8c52d4352925a0c842aa731fd2a0f695292852aa714b941555310e285d251ab1)
(br 136
(k 6 10 0x2c42fcf49b9239e86507b58d0d1798d14ae8b13dd7a54d5458822cad3746c9bcce7a2875d7b87990a94588792c57a54825d7ab1939ee27e972964325)
(k 7 11 0xadc847ba6690cc4485f656c7f21662224a51463fcc456662857ec6c2949894b250fe4494b217d9fb1723a12e52cae42282912c4a492a9796228a1acfb5f4be429707990a964a2c5213dc90c9c9096252d7c7b91e5794425f4b7e92f8d8a51e6422432593d6497a431798c2c58927448739192f49c3ecad2e27c93a9e7b2c42366a2467baea4f4326a4ac5e6309)))
(br 125
(br 144
(k 6 9 0x42c85c942253e4b84a912ef55d0426497319314551e15e4c9ec974567e24f1742d4a650a53f8a57791742e6245d0b49cef0ef85a5c85a964a79)
(k 7 10 0x1270f652c5c24e953d94b1b058a6327859512a42c6a22c49fa0c9e0e26a939ee3725252a089ad66625462e2965664f3185bf48584acf51a5489fcad317e89ebf4ef2a637111419f9160ca46c445591b3109155d052a282ab27c46caf88ac298a354611aa0cfd6315))
(k 7 11 0x41cff222ef24e1edde7d2a477a5641d111492bddf15163092929aa86f73d90709593c451565a3446dfe4c525263099392524b2711d7fa7f2b7e9254c498a7e162122c4a1c44ff98a4a712127b9092127bbfe628d9188d9ee8d2432726a25d1a93c248e8899f88d9ef314fbf493a127b92547509224aa9412f4f3314fc2e6e4450914984c9c456b31b23690a2b0b0978490985cdc909212434388c8ddeab)))))
(br 92
(br 120
(k 7 11 0x152295fb2b1f61664f94b2b13e52c95fb1724e9ac144688d38897a55fa45d2f928712342567e13f3f45bf6564fd332a445a944fa5427d1657a8c46ac5f71506d2564e5485894b23495f645452895294df5f14e2951f4f116a8a7c2352e2a51e414793347b11a2da553f3f95c4411e4b92ab12669f294b88a5a49254aa4e4e4f44a905256824ce8a27d2b9ec444452a58c551a25451c546194a49c955307)
(br 130
(k 7 10 0x15f2748c0cb358dd847e89f2be4f4f1864f91b85885a05fa12f414464f250974893a44425e7e719384b8a527d17158589d27e8493a97097b0a0427d2a1162b52c45fa4d44467e918718ad7c29c9f918a727e2a5724608b4f9c49fac62b4946cac16195c561624b0b12b92a4e4f07)
(br 125
(k 7 10 0x9a9864ad2a5854b1b14a4ac1c4ae1642c27ea21e56242e832783c9452852ca420e9666cc6364d52524f3185bf4528a946c98bf52a0fd61a5477a95462351b588b166c442353e1ec8b5291150488a349895e654a854d0432b0c3bccaa55199a0e3273bc8d1df1b07b46abd6315)
(k 6 8 0x41c4ad5214a9377c4465a6b0923627b398e8b18a8b09ec2e8e229cf72b8487bca424cf70983883abc9f27e77a56930cd578b1779eca39634993d99b2e228d))))
(br 146
(br 74
(br 131
(k 6 8 0x4faf47d99225a7b4b92d27506b11967884f9fdf6af1495892d14a37ce60a12eb113258abdf61ecb364c2c1bcb12965a30df6244598ae49ac44fd2341648b1264a514ab6a4de2a9)
(br 149
(k 7 11 0xb17d8fd78c5c78864c84969213288f64ac4f17dc548d9fa2acbd2464bac458a42a569890cfe4f05292ac9054b6c220a96a3c7925aa5908972ce8220a195059cac4da29429642ab77c2c78a423c66693816d4b6f0a5b7c2c55a9eb7aa4b7c9c24eab2a54aef968f112e1c55727156ef12e55aa67f11)
(br 158
(k 5 8 0x1410a59083db4d627ec5c93852a44f12464e54a9fac5a67ec144b5df11)
(k 7 12 0xf114a1a6f191c14788cb14a9faae4e49ddf111e264c549f8fe2a891c15a6778cd45dfa2bc77a2aab1629704b99331336aa7eacc2bcef55a0a4855369a9616454a0a4705052b2c38aae4e4b491c55df11a7994a08f11522633f58bee2a27e52c6c969e323121a6a7e52c9e0a153331964fd57278893109894b21af8d357d1c52455962d3af8b157c9c829932f0b11e5f65593164bbe1677))))
(br 56
(br 131
(k 6 9 0x9932482af412f0b15141c9e0a0fa9325d9227c3c99a4287d4097a8f7dac428cb13365a13ea3335f64b4b10fa66d45920b61f4d72f3dde2a9)
(br 149
(k 6 9 0xab1a68295648d1553af491869a4cab27e2a2167d3352ea90f24288ab4cc93e83dbec8ab243da5d1eb10992c65a5544e96266cb55615690a7490a64b1828a9789050b196c2d92b3)
(k 7 11 0x4543bd571127e93c142c4b3af9df0b20a3bd5622a85a5d5213f3f9de83589052754e2ac9fc14f111b52e16c9598998b191d7c91a3685bbc2c62a2acfb88a0b3f2172f3b84c9864fd569d13153af4908a70e69323d7a42cef66ac4cb6116634e368a82c4f75489f3dd7a66aae222ac49d6227e7e7b26b230de3face0b4f)))
(br 131
(k 7 11 0x3c4b30cb3ecb2a4ac4324f13ed5e0fb57d057a065d7c8ef13249caa2115e264a0c13f41544b232692fb58c9c2c4bd163498288299aaf272478f2b17d849ac5930b25a2c5f6106b164841ac44fa8c41bdde2a9)
(br 133
(k 7 10 0x141166548992955f211f6649a6b11f664bbc18521455a620a7d95f69c854a1a69754897242c95983d93efb3244fb4d632b081528a514a657d93725b2f4b84bd2e57af4a514a4baa4528938aac5a64bc489324bacd9361)
(k 7 11 0x4c9ec69a944faf44faa4524aa3f95269a5627e52b4ec2b114a505523242cd52f18bbf428d2f13ea9788a52f4485864faa447906484ef32851a1c95a7da6b17dc54216369192116ba8a422c4b33f938817e8af242a51214f94abd095c854a584599f93f13db1a9f4991ac5a705)))))
(br 152
(br 74
(br 138
(k 7 12 0x444712c46693f5883bd0b88a449fac4b5a7e7196aac195412367e1c69e42c77a17110cefd52885c44fd1c57a1fc778e2652342351eaf1de8bc6d2d58bec61a1610b4690b3298672195fa15e69184715e8329c4468fb0f6ff32ce43b84399c7b3291a4be176158b4c4bdfaf110b55966588ab2cc69ac50a156ff2350b1563fd3f58b4e72c9)
(br 136
(k 7 12 0x32c1967faf95e77ac42f4b196a5c9693726eaaa5a71938af0be57ac44f9414de7e2bc2aa829bcfecacd468772251b4adfa25acd095c9e5a9ba7ca1abe1614193d0c49d6285a4c9ecb5deab1fa468c23bcfd4b8fd5e885cb56211a7ea16ab0fe85abd9afb)
(k 7 12 0x96a7242b4c5799a4b55629c61215a6fd1a67892719af11921eca5328711fcd344c84b17dc5ca1a2e93c1c6492345d5669891aacd3308469a6b107fb4cef55962c93981ed62d314e58b24aa8ea264b12faae4e4b859b24235325046146dfa4fce2ab66c2426479558b169859a659225ed314a5787126444a7caf55c9dfa23ca51327914a3cbec698efa58ab6683bac35f4bcb458b26430b)))
(k 7 11 0x28d0a2be172110b15155133213291d42cfd2429710baca2f279a8559932142a741f6485e29920e266168ab255ecd156455f6445a622a85a22ab19afb0f788b4cb24543c62afda4869bfc938c3699defb0ef7d9a70b90a947d915295a64b6163bc4f4be77b4c7da7cab358712151110ba5bf4f23ed9abd))
(br 74
(br 158
(k 7 12 0x4fde2648b3829fc2960a8493f88a3484b4c236ff4fd564454afd0b193848a8258c9c2960a90b4cfd8d83c8fe0caa569c862e4fc6691b4cd4a8d15646d3f52bf622fb12d559fa13758aac25d62d30939ed561b49758966c9848ab46c25d4afb11b5894b2388bbc648b1788af22296a12b1468af4264f07)
(br 131
(k 6 7 0x85af4829927124e848c98aa0a8121225a970af85a342ab262ab124e14a7f59864c55621622cc5b52cb43251a58c5552f1)
(k 7 12 0x52963171e249d631502a99aab294af11a61aa453e665364eb18aa16770cd2950b9080ba872f68264d64cd1e2a58aa2496852bc5fa0c2968aaa50b169c8e0a0a92ad1234c794b52e5992d4154b21859050d3828cd64a0469854cfd932125a4b48d325059f93f126469fc9f69ac45291a4f8939a65f4ed62f18a82051a234e27eaac8a92e698fd55af44fd566992d4bac6132b)))
(k 5 9 0x3f521334908ef88af47e834e2efb908ab051ce51a7e88577bec9b8c327c6f9588577b4e22a5))))))))
(br 94
(br 92
(br 130
(br 87
(k 7 12 0x25c5ba249d1259396e45507859848d939938b31264b9752503d3188f24cab398c9534bdfa24c5990731a5c4b9ec117358a92e8f85a048f88fd05394d6c24e67a13b2ece5358c893a365d1fb532833f92a4441e721f5251562d93b398c87b52616b120e49e7f11)
(k 7 10 0x4acf29f2ac9d16e539665585591f59a447ea329d4185ba9c4acf29f2ac8339c6c1232b4988c8713f65685a4cf255bdc2de569a87e9415bcac67cd48241855a3c4652567a0e717b84e511a19c413e8310238aaec288bf42ae8226f1f4ad2520d3eb79fa2c3ed2b0f62dc1e4e49c95bde3220f2729247bde16217492329123295c45fa97))
(br 125
(br 87
(k 7 10 0x1948d83294627311fa24f0b3f55a83c949fa3699c447781167e8324d9a1de9fc4c3be82cd1deb1478ef0a683954f6222989e55b152aa2b62a929250fd499765e19f1b49c15b4177c562649d2507b77c556319)
(k 7 10 0x4943cc5489892a765f1912a4789d5394119e7925f194f8a712aab33c6c888a0aac9f8a866aac45511464f29f998a0aa46793efd25f198da2c4be16888b18c84fc1c5292b92c664e4bc9293f15a5198c4d111de8995197c65fa232859fa42e5679141a5a2c29b274ccf2ef0cd2c6aa3f4ef3c866aa4efa0cfe2a97))
(br 85
(br 140
(k 6 9 0x22c49616af1de971fe88cf43fd16216ef0a724ddf274b9232171557c4c4555e49436c552eb109724675aa8409626d1fb2b9294af7)
(k 7 10 0x22c793dc46d25a890b98bf43dc85a2c97a2a6b09162224e61533f7b8cd46cf71864fcfd1642ca93bd2f11054c453e15588a2b273bd63230972bd1b3de164c55512e95c2c2bd12b71233aa4aa91555784aabe36ef8893522695c2c44d12b711b49d5e4bbbe122a4b7116579139ac2c1e52e2c49557bbe2b41))
(k 7 10 0x4f52715229c8f27ce633a6b1b085c96961267b0bab31273da748ac2e264951558abc257099a91513f1154893c45de1ec6b2169386b42e672f1fa42e2a93c4c11cf6244d61fa5bdde7b3c8859fb252ed2c49e4a0ce6d2b62ab10811fb2b9288152bde3297))))
(br 86
(br 105
(br 138
(k 6 10 0x12f1923cc844bac42c331978fb586428f0ef1c49b2be5e588af4ac6c989414c52a9088558aac25ec925e7198931293199089b25d62ff)
(k 7 12 0xa52823dd2e5291b12f2798c2c8d8a525e4a4bc2ac9fa5c6e62fd0fb4c5fe47c8fd245152e52c94329923ccc6172102bcf71b484f7a6a46266859887ba454b191564b945918912c5de8c89722e5f2423fcbf3524e8da2e194c99aa5663091ee1942c4ca4dcef3ccf417d6331a289392eb10ab8fa6ef7aa855855ccd2eb11454b94b2112e528ab9fbde4b11))
(br 85
(k 7 11 0x89d443bd4e4f9e458c244aaa23be12911364a93e494b748c6c48e4288a4a535232963226b1948bdc8f92123f41ba83f52a3f50b2fcc4a51fe1c64242d2b159991312a26288a828989bf4278be4f9c67e222fd42c5992252c65ee8b22a84a4223f4127c77a32b124e7bc2ebe0f2fd3dc7bc2c44dfa3de16506126110a3c8851e612b1a484a9eefd26e6697)
(br 100
(k 7 12 0xf70cf3988b8d9ef51109454e626e374108acfc5792f331131e55f274782be2697c55093984be2a8b7f81c50a29e9626ca78aa2c7f0f289abe373112b84925859f6216af33e2622c679fc848cf899ce6e12f0b11657becf7478578ff4b089a4a7b2255e679cc4da14a98d88aadc8da6dff21)
(k 7 11 0x111257090b11ce2226e133724258936ff1ee9987ec9535398588f72725e90963331334dd36f74788b162f77fc641eea229cf212167a6e360f2a70a53ca7d1613233cef999cc9fa3c46642ff4b8792628aa4f132263cc8444d0b4665e49cca1ecf222a732a49b90a3c15ca74589f8aa77c4d211fa535de793dc6d5efb))))
(br 140
(br 56
(br 123
(k 6 9 0x16a69244275a65a9567b0b50eeff4d95646cab1563bbfd3f232a70709b27c9d5a89f55acc6487b22c8f05b47a7d6acf)
(br 105
(k 5 7 0x4bc5ac844e96ab110b310b10daa4c15363fc49c153f230b14d92f46c97bfd3e4c55715)
(br 141
(k 7 11 0x30c9b20ab31664d9b41629b3baa6162a77793e27c9d59a0c2d5362acfb16753bfe4206f59a6c59aac67966a78289b2acb35899c97a268291327305a988293c4793e852a64222a42cc47d0ff348894fa0d4e8b2422d4f62c4419f644d56850b7a5cd6624152f20a2c34789cd427e96ef8a8979629b29c9f91853952c913e792d59e73)
(k 6 7 0x33c8a99f210b5838fb67cbc4793619f059b907123054e882cdc7da0a9d22a44d054888598aace727))))
(br 62
(br 141
(k 6 9 0x12520c89902a50a7648a7ce48541acc49592081539cca97db3c828f74164a898fb111459e4c953cac92a4641485599391a641aa48552c8444e222bd024552210b232cc5054d4189f69c5562ef)
(k 7 11 0x22c2e893a7305494a53dabc829ee9712e22b212c6664550529a8acbda61bc52b4c99a5e95a5dee0de4189b1ed2f270af7d921419214bcccf725e7b8f752b4ea68f0b37b90b3de4a25c88b4c90bdd4a19f2724667bde0b371218a8914292329497a4227d63156984f9372333c82a5c4e642a524258a15eeff))
(br 68
(br 72
(k 5 8 0x5349b89734ddf2f3dc216ca11ba0bbe2a9ac4c34d1b3dd0b3d09bce6a62166b05)
(br 136
(k 5 8 0x1133dcb541446d0a0a74dea7398291b8993734c42aadeea5)
(k 7 12 0x10a4e9a4415fa1de9b25645a36a71deab42c24556a67781df09559fe29cef8da167a2bcd315e519788aabc93a14459535795528bf627310d225e269c86b1e69a4548ad3446c8d93c7998845a9cab26e128513a8a93d428aba6a94a2274a69345a833c6c55bdd0b3d20c8445433c143bd2e46cf71ed4eb534889c548a92e7ec148a88fa6ad61222cf72bc77b4c699ee8b9ec90841abc7ea9e0a7b99d4a81)))
(k 7 11 0x2885198a7415e8f25e4211efb25c3f6273114a4e53133d1f214e8b325c98a429b11b98a9d0a6914a52ca514e859884dd2ea5889e422d4e3dc8b1393dcf6af14e854d88b2662d64e1acf712f57a2e4f9ca3d4a4ccd32bcf7294539fa3bca733927094ba042bd364785d4e5254e826d1e41cf76f4b5314252e4c4b30f7539669323c2ccd3b78ff9885abbc576565f84a5d0ab1))))
(br 146
(br 56
(br 105
(k 6 11 0x12185a0ab7115958909627bcb479247053690b14c42d054e9dcf69f10b7ba0a42c7b4552aab0b188a0a484952c62a9b)
(k 7 10 0x9f19e83c9c4e8cf2ce6ef713e91837d4c488de77598a767c6c4d8a727c7799e9b8d8a713f82a7d16fb2623f8cf4fd16116a712a4cacc42d9a5460a9b8db244b54f27c89bbe6226e2a54d2112aef242828f69f29e2c5054863e3ed059f99e3627d1f23e8accc3d9056193f3f4584b6221b60b3f09b2449e4facc4fc8deeab))
(br 74
(br 85
(k 6 10 0x8512e8f033d84c240922fd1118f82963e679388f99e36214919edee57a6c988a5309174150b488772147b58b4c1ee628d90b49d3f0c248cb52e4b48f57861245a6ef)
(k 7 13 0x328ef858b14e89120e41e5685ac51f2d1161fa88a1683d4c85cdd2e3bc9b578fd262ef0f667a6e36fb27e4fe4e485ee2ce364853f24e8f46e5a2cc489fc7b87b33e3693a429b4e82bc97b0a04a0ab2b0a45fb0524e8d93f2171b59b248d91546c8dbf41dd3f0b988af11e8da949d4564225c7b2168f275221949721682a743dc6d62d3))
(br 141
(k 6 9 0x48acc58a42d3121504c95483dabc9f505de69936fb09b67893b3e565045056e2c4415793f519f8b34fe4305)
(k 7 13 0x614453e579630b48cc912e919238881e53e4dac62ad312e53897242d31e53e57bec1de9fa5c67a7e8b13626ccaaf7d857c9e0a20a85a5c9fa2c26d9a44d0ba2abd928112241d9249c85bdc3f96f3f828971533f49c5491541d36af7d848a430b1ee3de7f11455a68f099a4e7ba5c295863dc794f962d3888a5a5cd33de1642d273dc584fe5bcfe0b37))))
(br 152
(br 74
(br 105
(k 6 8 0xbe5292eff25b0b14b8dbf4479163fc7eaacbf0909f2be3615f1b162388c3615592d02fa7ce279325ff15)
(k 7 13 0x7f911938ff445de2740e5628f8583dc4dfb2d099c452e444fd5784da2c979b9157f89f26c753348b136af8dbec1ecea19c714dcbe1ed1724e4d9fa53e163f50b6699e3623e8aa362268fd4cc322b419fbf48fc2d16444244617ea166711f859de185fb2d4b8b11fb4111377a167ecb43ca3c7e94f8599d5eab13793a362171b5987fc5477c248d9614bc2d56c9))
(br 105
(k 5 8 0x5593efd1567fc54a2a133d0af8d8af848a52be2b2f1329a81842893e72ff42d4a2ac26bfe2b21)
(k 7 11 0x732129d3fc9392185915778514cb137ecb43c8cd8d89b1063f4f29f29d1642cef3f52e11566a6c8999aef11549cab9dea99ce2623d0b11f132264185777c6d9afd57bec2cab77f8af858ff8ab2447cff0f2ef5b85f28285a9e4b63eb72263cbbe4e2dcfd16e13e172111f7e8b72a6a0bf67f1345854d0b89bf43f511454f214bafd050b89bbd2e05d85c84859155ba2222b417ec4d5eab)))
(br 74
(br 164
(k 7 11 0x22682a2a22a9fc4e12ab08b558f764915698f74556a710cd584ff8a8ab2c28396154e5630d0b9bad61247cf742485c560a8107d9ca3e968ab3fe2a15eab25a97107a9a6eb50bed384ac46496a828fb27e7ba4e4b9a72b479094166e22684a2b2726c82a12d31051e54b0b558f714a8a8977db4dff21)
(k 7 12 0x89cb5271671b23739025dde69ad5050b38dd05022bca0aac854889734d630904b966c984891a7eb51164bb2455c9c5a9fe2627e8bc9c9b34df7211093356a1ef3715eab20b1b4d8ab2bc579565ac6ddf11))
(br 136
(k 7 10 0x579eeb512e5a90557a367ba6c1bc838d9332bc8994e41a6f1b5a89fa2c89abd56b702d4a555cb55e21442a721e4e6b58dbbc27e5623cab2f91747c5793f1b418b55045588552b0c4790a9f9b88529455ad5ded3)
(k 7 12 0xa72451f7ba376123696d045aa0a488af25cab12b4296a55c9c9a81fd2753ad4ab34e5616e66ad5df1ba0c245b9a62acd30d3a9a82b5849177d89aa5c214995a9fc22cad9cd6a14b9fa2caf55ade2721))))))))
(br 119
(br 105
(br 90
(k 7 11 0x29a8129b1b52c6414af58e8893d41b52a529133d9089b2ac4f9372327a9693b51d4d90a9632ff159515565288da4ea58c8a31564fc855b112924467a5051114da0c84a0c9d57091ea50a22236297197fa849511e4463608741485fead23697941485fef54f85054220c9b7fc65621464a91d90ab42c613191022068290bd55715)
(br 100
(k 6 10 0x131121569622c6631923226c979096209512b3d3d9631b13d4ac8556ff2325795afd1274a95e2556212b2f49d5a1ec852bc42ac66212aab13d4ad2ab129a8c94590ab52f09)
(k 7 11 0x1254549d2944454b212129513e4252e465151418a89f25693aae13490a58ca12157418a89f97964f24fd2325c506529fa4c7f93a3d5153ca7c24d2e27cf2ab04fbfcf2a5909212422ae831511749cf64b9418ac252aad052a76324c53f254a57f86524ea5889274bc4acc6122328525e0f2779fa4c9b12a3c89542aae2ab1)))
(br 100
(br 141
(br 89
(k 6 11 0x9519a4ad3c9b9569b2b64a2aa618c9194c5eb0b26a9e94f2d69646497a62f51321fd2b3d4287a90aa1040cf4ce9566c24a592554919428a92859afd)
(br 87
(k 6 9 0xe666a86625f07d06541ac63246542335ea6d0fd9e90b989138c9ea891ea15e2614256d2d0b296aba7efb908650fb253d5623d45742d9a7b)
(k 7 11 0x1ea8ca249189548424a4f9092a7367ab448c7f3dac4548831627b3f824ad4e633d16a70214cd2ca246d2a5061b49b86d41a2490b3ce64c48c9ea988695067a89232848897eb3d16b704acc48a0da4acc4ae1646d21296a54f612b31858a5aae7b27242e962970b42cc41448fd64a92bcfd16ab)))
(br 87
(k 7 9 0x12115649d31479234c5631919afd1190b1a6bd454cab7acc64f09131495624c525668ad2cc11ea1226c2a2cc6430b16648c91c64fa0ba750ea9fc943f6aa4864a6509a9d663195081ec98c2ec242d3321232fd448fd26b091265989d1f6a5a47453dc855b13)
(k 7 12 0x3f4b326a2154b24257b28952b489a0aac2ad2a5095a085b2a82ab89c2414585a256e232b567ccc8496221295212b149867c25361ec84913465f6735380f69598c242749598c4d572725e10afd4b5fe2d4588894656a33d3f56c848c87356856d0556fd8988c9eaab0774c557214ce16053cf62693a16952cc50833cf52a7aac4589027aa32b52429fa4e1c4909f49399ab61297)))
(br 92
(br 125
(br 138
(k 7 10 0x1e455c6c9992b293274ccf229236aac11acd498f6cf9fa5c9584fd2d578d889aac33656cf9f8a50e24c6caa0b3c3895a43a7e668b1029893f4984add440d24f64cc3295b3f292aba0893941999e51b4f83c8794acfb4906566a0562a312a28c2b68298a543293910361a0a62cd4982fa8d3e24c8f24e446629c9ed62af)
(k 7 12 0x2748b28c4aabca515b130f61d4952bcaa9b55628d4a22d9f1b2729a94a33c28caf3294544cc6260a5b0ca42acda57cc636fd15219e6d4b95e4fd462d467a543692a4f99e73146a98dc4457a56978979474b5288b0a50874593b6d4bcbc4bac427e469893152a8e6624c58a5ca6a62752d43c9622c48151a964e16a9f0da54aac51a9445b3e3719))
(br 90
(k 7 11 0x19e8b0aba0c6c8dc2c2a5165191b85c648c84be328bb08a3089a06c28ca2c55c2e83151164392e13f4b4dc4fccd2fb089f508cf12e559468225c8a92e237371464bcae965364eab0cd52d164bb3d03091235781ad566790e9724695a8c95a2e7e1464ace5150e645946a98d825d2aab13e55a8e4f11)
(br 85
(br 87
(k 6 7 0x5d32a2b131110f63bce62ab121649d115188aa251948e267511b8891b49e1232c891de2a4564695)
(k 7 10 0x3a92a464da255531b13dab88992b57a090b13953a166da58b3294792566e0f31d0f24552a1ec8989d067e8b2264c52b26295a2e2a44d2b84895a2709113254ada0c567e1370f355464db114264e9708da5622226939d495848652928923e9523ea4ab62a1499fc548dc4646237351629ac549392752ca49ec54a7e2a7522246d2740a9632a3))
(br 140
(k 7 10 0x46c9989fa593352d9e4cd4b5291303c9c53e53d2e2a8b12789a96918b18aabc598e61faa507132e97154588aac55e296919666524675049d04b13ec5546a12664cc8a40838d2c32dfb336793358849c266a21741282ad28289a34504fa0e23ea2d9f4b0f656ac62a0f665d2c2628ba5c54888f665c9c5199685ccd4a97)
(k 5 7 0x42c8ea36fd04aa5e562cc4d52658a5ccb091461466b2963dc552e196af0cb93a5e2323)))))
(br 102
(br 90
(k 7 10 0x1169925c7d869458fb40a8dff21047a664240c2427dfe1668184a544cd1b7fa2a12e67a64b10ca28ccf95a061245426d2ba992733e6f09a4a8428c9fa471b9091b8588d94345996ff8a893a568f27e6792f3727a9bc6e12f5)
(k 7 11 0xf52bc7aa462749f599629704b947157f87f25e6e4dc7a9622c6969728c42cb13394667c6d6646ca5236294f69948d5ea10a55087fa36a18a850a264e86528636a39289295398bf424a6549893284af210a592c2c14a6592a63172662c4af1b08f5289fa36a158c555efb))
(br 101
(br 87
(k 7 10 0x222a522284ad499a2e8a85a9431784d2c4a55a2671942c42d564fbed3a11eb713f1e512ab5a9233ec7d9334ee330b52c848596a919f62753e23d233ed4a28f1548d1f246a5c5c90c2d569509522af55a8ab91923295158c9174444cd4b1909555c55f6b1)
(k 7 12 0x7da4c8aaac67ad427df633d6a13750c24fb589fc5991922afb56867c2447c549e867a161288a2b3f5aa2c3293a46509222116a290e9384cdc8490e33cf24a9cc8490b90a744fd0e455114252a44449c250b90aad5a4644854b0b2429ea4f110879b8f59692121c968ea439032f6789549d0b55c256a97))
(br 90
(k 7 10 0x3fd3349c1ea8ca5dfe13f2725a9784d2c4ce32fb27a8c84acf452a13193facc264818491b8881a637114a91512f52e570950899c744dd4b97c25ea3fc710e225d427dccc55ce68a85d1c6964bd531b8ca2c22c4e85140d2c4e850d2d032b081266971b84856a331b888f51031923e8ca2c2863a4766642440c66972b23a56921204ad2567a8cc6dfea3)
(k 5 6 0x54a2c54906a302daa546a11020f7134e88992f10b378dc2542b3)))))))
(br 89
(br 123
(br 92
(k 7 12 0x2d483aa447e0afd08b25e97416961534b196a12acea224711d426e979c696815ac648c8af22d42558954b92f5ac2c22e0a7889f5a878c95070f14583bc9557115482ba3a4faac19aab8fc15fb3f2325480b64167e712fa4c4991654b3c9f50854b3c9f5a885a3242cfd82cbcb11057e9451c6169f4b91d1fb1f27d572b)
(br 100
(k 7 12 0x1fb2b4b484cd4549619aca44d5079488fb360a224b6cad0b0cf95c4c50e53074ad2446e0a848429e31f425073f8282858da85fb3d0cf48e12226839c4fd22644e36a9226f19491342e42ad094c24fe1c42b65255c266a85cc4b192b4be12296cf8985a90b091f452d425a90a4d52233d16659b8cb4ac568fa989234b94867cdc4189167c4ca78d95719)
(br 103
(k 7 12 0x2274b4ec6441cb08e254c4c54c653a50d354644acfe4db34a9948cd2a29aa330903090a7f6586690a7f2dc4e6e05be6a7ba5c64214ff371359289bcd59b058da8466840a373d4295a0fe3dc4e8641420c871fca59ed4221ca89ed5b139a90744d1b5488d98415a7f508a1274e34b2362db1b43916a98cad42544d63690a840e3354e92b5289ac6d2b50c960a1372316d92cae0ef1)
(br 102
(k 7 10 0x89aacf11e2222b51faab222f14acf4282fd1fb1f27d5644de3310e227e6527c95ac52e1c42c4fe4fcac58d25357891142ca488293e7e7155c948ea5217caf1624a54a7f89a1626a7f21761156851375895671849355260a23a5593e52cdca49498fc15fa1dc7890b4f9575107710a9b4fc6c20e899ede255d243f9519795146d3f2b0589fde2558ab1de0a83cfe4aa1)
(br 97
(k 7 11 0xcaa52745291b5481d4fe4fd4d3b191623f48593683c95194ea5c4f882a6cfd14b1924a26a718caa63eab13f8383baa44e94a7f89bc43f9212868125240d252a47c7f1944463e979434f9c632b514b8d93a2752e214a9196978f84d4ca3b9c48fa36fd42c4d54997c64be244318f146cb68525d3ea1)
(k 7 11 0xb142c7c2c53b191194e9329712e8c88ea16215627f9b9193f49793297948972c53aa127a425139aa1610290c654ab512b22688cfcfe44d1f4d5322b48ea84888a1a890748549afc944e90b1958bc47e9054644653a5688550bf63eab))))))
(br 141
(br 100
(br 126
(k 6 8 0x9ab34788cd23e3fa15433d1226689913fa0aa4fa2a2a095ecd50c943f92f51c648993d22d0e152573c546ad)
(k 7 11 0x50885569ea22a42a84ad3d56e334ad10a4a95b3d19a33d0a4bd2a56cc42392f91bd66a28c91121509227d2d44595ead0fe858cc24285ea0f54896250cfd215b8788f1224a142cf45650a3c52266c944fd1f4bd220fe8550bd66a146811c4b12843e8da9aa44a9946858cc1425505335218f866a431f458a125517484fe3d5311428324266c955f0b))
(br 103
(k 7 11 0xa50e213e329d15eb912110e4590a66cd66e4563215f3526b192564d86d9ea14428e20b657c9536cd82a844ad3719b3d27b059a8b954838a2c33a04b6a1335227212a632b523226cb70959284f9876d23e9bd654222d73358282a4ff3714a4e89d5c87b4a93d2dcfdfaf1)
(br 102
(k 6 9 0xb11c42dd62f51352756e23eaf4fae47e8672be1642d6242d3ea113eb504963f054d882ae56e224a523e9f7ebc42e4a12567e2dca94d4fd2b690941a9c2e3e1e3471fa5f1faa08abc855385c7d16ab)
(k 7 11 0x4e9526f1425acbc55cfc42d4242d6a2dca99f85291954aad050a92ea8485a321ea889bd52b58fa2c4dd4f274255624653a838284fe4aa920a9d232a578854c6490bd56a7f13f47d56255e213582bc53a25e8fc656a4fc89c7d2f54861854d1d565bcfc55a325aa0a294b778c7d164d51916ea12d44d63e25416e3f354fbc54626b1f23282c2d5eb9))))
(br 87
(br 120
(k 6 10 0x27f050cd0954d95321888378f6fd12a9b09f7ecfe0b1f0cd7ec5c3d8204897ea959a6589f91256bf59313050d24f609f65a4aa12b6a22b4954d895548cf44e3307)
(br 92
(k 5 6 0x22b193f4a5c2c8c897cd53f82a4c829158c9facf)
(k 7 11 0x1964c90567a844a932b51969f8a9a5b2466848c144cad484a4266a2aa16784d926ad2449092f1ee2a66a844da967ea42996499425d425a9052848a9ea0bb4b8cad59e212a10cf89a0e8590b7aad426cfd2268fa4292d4d4305668a912f42d2e2862b0525e859132332f7e90b909748a8f55aa8c24305455422428aa864a4a523455eacd64a04a592e2a4b546449519a5c159e24b051133da859a9d)))
(br 81
(br 159
(k 6 10 0x389eb0513aa1252b51127a90909d4a66a5bc15424ac9e93b133d56acf1ea3f952495fa2a484a0f514d45095afd94b245a841adc4fbf60ab9)
(k 7 12 0x4a59e5cc8c5ca5c2927aa3323679095cad49190940b242e4cf959230fe4f99f2b83bc4284b53f8b54f88ba264960e7f788848a7c1494c26563c60e0af532c62e7f0fd1225495a5a9031994cbd924bc9790995a0e8ba7d7244d15232fd26a7ea3309212959098991997ca4838b5848f524325829fa42535486329d25625b154951983bc59f4b))
(br 75
(br 159
(k 7 10 0x5b2262b622284ad3d612cb091bd43f8b938c7e0a13d84a049d2ac38ae62735066c9478ae6222e45cbc60ea912f13e61a547899247556cd0a16199a27d730595866c7482b0c564cd78a5a82a7e3e3c4ab11d55ae42255678b248e9925051d55b2c789725587f65b0e26fd)
(k 6 9 0x4dc3352661c242da0461a7495a262acb98586f83d7c46612475fa4661683a7c4c612549298c845a1281274b985884cac4249d5cc65fb2f))
(br 120
(k 7 11 0x12b14b5c92a66c5c156712a466adc264ab156959ebf63e32d252e4cd256571112a9297230ce2324b930dfa0ab3d9c46790e2ac992b85595d12fd2de3f05087278b9548ab5b8264a521cab8f93c24d965f7e84e95a50b2ca515ab715252b0cff130a90b6b7278a514a56adcff07)
(k 7 12 0x30c52b3c5bae42e4c3829056784994a1ee0a9bb34fe54849b34cb47c669fdfaa11866787b30c84a228ab3cfe30ccf2e552b5256848a1505fa4250594866a84a940b241c612888b93f4718288915a4495e264ac0aecd95bf4be2dc6196f0527296992668cd82bf63eab)))))))
(br 84
(br 92
(br 159
(br 125
(k 7 10 0x13916d8dca48b89150467ab62630c51a7e0f25051a7cc35a8914689f30d4244c89d244f98759788cd11e4fa8c449464a8cf2359a6726a53d079ca4a8713e43ab6831516aa0a2650546235416685791651c6c4acaeaa28d133364b11)
(br 120
(k 6 9 0x9f4ae2a0d2954be4afd0ad45855c952b110a592a8b8a88b92c1c2bc8ba28894aeaa2d42795e898e855a2c9712655abe2a2dc4bb0c3ba56ab92c4c61a0e24b138e9551064585292a7755c9622f7)
(k 7 9 0x11144c88a832b0977fa2a88a3445a364965691a8413f550cd44ec28d8885292946bf4468954aeab119b892c4c3a846a252a92c449288989c5682ab20e1c4ad3fd078e8839074b87145d2c22e0f418a89f08b95cdc41895d7d0341146568892b62695d5622b5)))
(br 149
(br 123
(k 6 9 0x9741ca50a58cb3c25d4aa31192952e24acf509074651d78a4c7e81134d5a94b1914b1d7f94146616ab)
(k 7 11 0x107113336a22264ab0d3a9705a9c4a18a88f47cff33c5b9564b8b53ed9ecd99a2c789193ee664448c9115a94d0b64fd2de2a51115a9e3071115a94227de3154587d2d478a95231257889f23d6b07a8a8c30de25a8a32555611b1913efb1860b6a34fbc62a16a78a2c4aaac5a94d16de2a352866a2d9f1b))
(k 7 11 0xf11163c52351867912f18dbfc4ba2b0b044aae4e8dc4c93a16116cf8d8f11466695b618abec1161174b3a95aa32be2a4bc33e5efb998f11e2ff147b0897d8d13a0c552325e89b3e37192167d95609f509e3258d8f141d1946d1627ca514b19284839074654ab524a29632ab0b54fbed463c4174cd2551549bec668894aaad5f17)))
(br 122
(br 102
(k 6 9 0x92abc96a4248e36ff0af4ad2f0b09fb264a27caf2dc2568f3fe92b196c1c94892a862e4e428c8b5a9f7619f8154e2468fab1a4a4315)
(k 7 10 0x8e850a7e2b3f041a94ab26e9f7fc844fe3685a2a4553f26f5b90adc8d8ff12b0b4b8951fe8aa0ea32668d84a8e32d4bac6561631d12e509627dc1cb089550963159f834c4ac6d4a46499b4e2a4b4a126eb59fbfe42c322e46c8cbfe4612a95c2d2e15e9fa3c292a37fcb42be5e49d47298392b0c3235464adc410affa4ac62ac9))
(br 140
(br 103
(k 6 9 0x46c1c5474b15a97bec8dc4c8d9861871b89bdc49d1b898b507d9694b8dbfd4622645ad5ef2b24a3a8495926956814f2b7f86989a8c7d8618d2717fa2d6a44d4b21)
(k 7 11 0x1152da89222a51469087fc85112c490a2248616895294f3fe2ab7057bec69a360ad95a8cab7bbfe461ff6d256918aa0ec9090b4e16256a3485fe7b83ec944ccf7508fd42cf7a69d4b54b844e569108544d2b48a2425e521165190c9778a427d8aa0e1134dd168d23e97b4c3c546971f64193a4092f3dde21bcd3226971478da96837fc841fe263fc7fc543fd074d90a254ac3))
(br 146
(br 100
(k 6 12 0x1e221455b35424ad2a0e7213c55b1515a078a825d9f9dd2b2b6260953b88f4d95b211a72b85a5c4862a89b3c28d3309b2de734e8a333de327958b0a3c61a75293c67f07)
(k 7 13 0x12e4b55619efb1f6505569513e1031555a855ecd1567887714a9fcacad0e65591e52c2da6b709d4b8f1678f18389d24e8d8979fbec52a7e46e2ad3113528d38a843294cf34c9091151a26979585b29e832263b85d95a5e7e25c4592f3f83bc4fa4449d09741d3a8dbec25e16d314a8f8a09de7eab4a8276169706f25e9f958912527d9fc547db3c938fb9fc1d42c3))
(br 86
(k 6 11 0x8aadc46d071ee9fa371311e7fa372b5ab3c46d9e33d1712e67c4c3deab079481a50b89a5c89b3e424ac11669d05fe1464993647d169595c8d78d262ac9)
(k 7 12 0x21683b245a85d61d045593f34cab0972ae272d618c327e6999aab5a91533d9321097648acaacff8aac412f132265b5f71541d92f1089a0f29192255865a8c367c8430d2a11361bc50b15ac89487fc4e42c3044cfb9fbfc439463fe26f161c54fa28cd30ea8a93f3dd3734d0ac32d63a2544a4ab57c545193eb56688ec2d15046e82fd9f88acfec22dcc333e571323a186f18ac1eaaa1))))))
(br 79
(br 139
(br 92
(k 7 12 0x465230f24ebec919e27dc6c41ca58c87ea22a52571541ccd789318d866a34a12d409f2f469153cbec41cfb97ab266bc67e8b0797d81d4a5a5a0c52ceaab8c88b2631b274568ea4aaac98a4a49515a492a797888aa472b3ec95c9c41e6648ca593c656aa30631968d9189fc941ee4afd16f077888aa348abf42c62b0b7d885c9420d47351463dad632af)
(br 102
(k 6 7 0x254cb1124abc41ed233c55ea108aa4aaf50850a46af7aaac90a22a490707f3dcf5422353724295285eab5)
(k 7 11 0xff58a15421628556cc422dfe22de24ea2410ab1508b14855b151463c62215a8b7f89d85a9416f2fc56561f7214267a22b2b1f73d508918ff52a86324244465715242426327d9ed5ab50a1568a111a508a5a96328110646a743d642589424552aab578454f2a12744653a2ad422752aaf1254a9151567fa154212750a147fa9632b1098a42797f890a167b4542c4f685559312c5214eab5a6cb)))
(br 144
(br 90
(k 7 13 0x91a2ad333466a6c668d37f93f84cf47d9153ed361173f2132720af722ad3958a5334d319f099ea843ecf63ee2a1472b3ed9ead12748ccf848812154a28691a2ad333ce219f4356c642731b528979fa2a2470909b9188da0e7f054559a4144d9093fd1b4a94e236952f943230c220672a528aa0a7eaca87156991949c95a4f0507f22e2a8cbed9ef5)
(br 97
(k 7 12 0xd342e5a950fa1c50b95c9433e0a69bd47a94d4492e67c648da2a7b9253d45bc55a64592ea127a929ea28df628c4a9ea448c2d325e5a069a749534c942de7e4e6364e5a6f5828d326c897892f3fd1b1e23dcd3a1a24272698282fb4c9720dfe3fe2a46cff3c481a69f6322331b42c78a2a828ff3de3285a2c9734d42a5)
(br 91
(k 6 8 0x11252c144f51256bc48a95ea122a4548a9d5424c482bd47aa253a1fe939e2891e27fc555a3c4449eb050838d996ff09d93c2d4ad3)
(k 7 11 0x25a132f582925415e224b0542d4226c25e0af50fe1fcaf4d92585a8562cd0957894224a4a9fc8ca75a6284f11f678a2c8c95678a5c1ea8a9e5564548a9fc47e2a797f9194e8ff24b110feac8fa1e5631578b4d5a0f2ad28450893c94f582a328106d508771e43cc7d3f4aaac4c6164960a1ea79296329d24e2b63249c56c7e2219f2582bc55ecb))))
(br 154
(br 92
(br 75
(k 6 9 0x20a85a2b2b09fbee2a4ac4ec7e0a1234122aa12d493c16175911a2168ca132f2e94627e5d12538a760a1099590b929759a93)
(br 87
(k 6 8 0xb597c6433e36fd16a8cc2c85a2a23633e672f8cbec8aa3622a9324f0b236cf7d92310650b3e4a4548927e67a2a44d648ad0e3f05)
(k 7 10 0x13b0b4244ec148291914b95a331533ede19aa12d4255e2fd3ec47e2a67c16b31b119679190718c95a873362a23e4ad1f8a90567dbc50875788cf4556a1d60b598d8a12d47fa2af122afb24a8fc167e8b0ea4a88cbfd053f53a23f0513af146506204751c482a2b6f1224490538d65562564163e8c9ec7890238c556aa3)))
(br 90
(k 6 10 0x84ac278cac426576712b409e2cd115416c24d9157d93319b2734c67bdc858cf84d56564750519f099ea84284f68a90967ab41ee84b3ce210e7bb4c84b3d4319)
(k 7 11 0x27682d312e7108b43a84789252849894309454f14a8952244a64e8a9e2a1829051e28915678a547890b4147ea37158f836c150b92855c150b46deaa166abc4c497389314a931465120ff1b3dc44b4d4e0859b5154ab4c4fe0a8b112f707142a4e7b88d90936a2a8569a9d42c31462244555ea1828893c59ab7)))
(br 92
(br 123
(k 7 9 0x11d4248485b0b616d167182d0c78a1215cf141e0b270cf5a8811b4b5146a57f89d23438d7438a044492e2ba8b2d59f4982c64146a58c881081a4a5ca582bf48c82dc1e0a5a882d656f0a2d9e0a934b9595bd570b)
(br 81
(k 6 12 0x2defd2364ec9c8a9155b9fa20e5b9391511b98a228abf5277d8a492b271c48a94afd789e4788718287d8c9053c471335fa970957e84b9164648aad38aac25438a064eb5)
(br 75
(k 7 10 0x20b3f49c82a670b0fa499222550578a349f8a5c54f258909213271e2a4cfe0a7113f88a124260aa88454fa5ac25338c8b1858929e446a54294c6b11260d73f38996838accfc9d78c164e3105d12711469054ce161168487b9fc15facd)
(k 7 11 0x10720f514244a962828f1988f14160e9d1f6255fa104f1828751fa959886d204958ac6c4687e96c8d7896a3c430a2a3f5e33f13139a2a78c6c2b51a253150d62d49e453896e4547da3278a95fb4b3c85096b153c457e2a8d2dc8aa22445e2fd1fa2956e78c6e0a3f48d11af11157ea84ab2d59a8b))))
(br 90
(k 7 11 0x58c547ba86cf0a334d025890733c8ab4ce249cd31c4b14d8414e2d353bd44462a3dc274e2a367ab420a7bc65160f69b9fd0b2929ba6d9a49c9710a2e8e28b6190b424979631569a84b3942097939ec3c51193a8d9e27a49d4309142b0c54a1c459a213230a194909b0c55a695)
(br 97
(k 7 10 0x9794633e0b1908120a6d38c9428d0298bd41a685cc556951113c60a4a888c14f1458950fa525124452a8d5183c60a519f4954b8891f4205113e91144a8c1a5e30509147a55a6a522a8386d29b158d92e2346586382a95164547ea2a21612859e49893185931848a6a52738aa55a6a1)
(k 7 12 0x9734c4451578883a2a455119fbc5163c52e09784a229eaac9d3c5a6791e2424f169a540fa4ac945b78841d15789f54227485212829b478c54a5698f112ef504de16852d8e64b92532cfea166ac424f07119589b4a52260a5088b1cc84a233d13aa3119494da46e2a52ac4274da465122748f52c15a6b7)))))))
(br 74
(br 139
(br 105
(k 6 9 0x52a9c4254e559094b5157fac41072952885c9485cc556af05f1ff159889d3fca5a165f909e21f68aa9d621317fac43c94f8ac2d56c9084a04aba48fb4267ab5)
(br 100
(k 5 8 0x8b24ea711549e62909e2484f1204409e28d5aa8c224b193893a373106f3c91b47c5616ab)
(k 7 11 0x49c78d244a64ef512742e562367a485eaab0f11f68d51846df678a2d323c52654cfd1ea98c2c9e8b6a2b11989ea8d55abc46885c6ce61ec889e29fa350b458559e214278a4c989e2a57dc9c8894227292a95e2fd5190b08d7d87dc55e2931fa4c46d224989f647c551a85aad5eb90b12d51e1f6b92d51642c42df6a516a4546350ac44c4ae589fa26237a2b2d85aac7da46968f548cfb1eb4b8aa355ecb)))
(br 144
(br 97
(br 105
(k 6 10 0x12b47c2ad2e274ab9f94b2523e2d67ef511e4c65f091565291f0b11f55c54529f64247d2967a2852d9888aad49ca95eaff)
(k 7 11 0x42c27e975889796849d46a53cbec4b8ff1274ba3d4a0fe9b3d49758c14136859e6621c67e27ef725a975890b52aac4f4f59a8518e72b9389709d4bcae16a10fb46d2b3f9314564e28c974d88f91f0b26d5624e732629f9fc1de164da5d62c910242c84c9e564d9110fe93c4c49c7f9fc267a19e3fd0deab5))
(br 100
(k 7 10 0x1a64dc151342c8989f9ec9784cf48aa629287fa5d3624b050f698bfc98c25a64953112f1347c69a3e16ab092a632b4f64e2ac978589712e8f98c4bcfda625d36b113f13169bfe2a24ca309fa8e4e63898d32264d6627b25e124c515156a9a5e16ad)
(br 90
(k 7 9 0x34c69a8caf25e7f8ff5189b18d5f231fe5787b2bd963fda73f13649caf4267a7a93d69ac493a7e154f5b387126d0b6688fd253d1fe3fe468abd5a6ab2864151349e9244440855334fe93c4e7a454af1963dc9deacf)
(k 7 10 0x5089b559257883c67e7f26df612d52aac50a6616cd1322829b212d312d98c2d563ed0512f82b4c1dd1e2046f24a7755c2d4a19e328a53cbec5050b4baac558ab858ab8ab4c1fcd34983f9a67b4cbc55a4c5151e24fd314ebdc4188aa873f7892b3dc8acfd427f1e23688352abc4fcfe454a557b4d62cb))))
(br 92
(k 7 11 0x1f67e88da12a193b0c10b9ba84b561a2c33dee33d16931ee398733dc788728b7e847a2cf78586d19c731317f88899c3c6725f9fa2d1aab24e3dc47cce162ac82b0dfa3dd0919c2db37999054dd2757e7f1110545511559274559ef10ceb146a5c3ed861e2a51f6c315655938a146caac44528575592f49c1452bc5faa3)
(br 97
(br 105
(k 6 8 0x4c4a514996a4e1b637050975594a98c2d0902735947a96621dc8da3e9f97c5be5e18eb28f5096315)
(br 75
(k 6 11 0x217253f494c551129626e4ec2e6693a7e2d47fac4ab84d644454a4e9f44ce22399353f41c96a58c2c7ecfd27478b50ba2fa8493ac53a06f0e25f84a175f11a7ecfc85c7d562927ec4dff2d)
(k 7 10 0x4dd1b10793ad4285fa10998a2aa193a9c3fdfa1bd314564eab1156488d22a8db256226282c6d4a5a9fc11f155088aa16a14456a21688d348fa373123f152128891a7ecfd568b111529274554246d094559222b5f2128ad2d6a4451514e3f8af1b7d931084d7cbe8d49c2f92d52bf556a3)))
(br 90
(k 7 11 0x83a128d91b888cd78a6c389ea69a8c454f7539154789b69ac49ca528483991569a9c9722a41d15b7a8d020e669a9c9b25d6250c9f89b9ec151578b24a191593936858ff42c4a5ef676593f48d0b4247aa1658c55a64250b2c3154459aab14e088bc64e7b4b878c5511459153c482a2b3520aa0a22444f778c9d46cf)
(br 88
(k 6 9 0x10b55bdc8d9367f20a848789fe2ad3055c26b226e5a4150969a5c4790526255943091e255c95ee4dc8abc4988f13d8f183bdcfe14b0542478c55a6cb)
(k 7 11 0x2369fc4c4bc244c4f71527f4308dcc612525313c47b8ac9c4252e9b24698a828a94184b4c7ba4e2c248cb52e988a4c9cd38ac2c3dc8fa7e97559314242355715698fd07f49c1c1fe7f1112646c55e24248592784d748dc544a51b0733d8ab2f92f0927e69a3715989c4a1a4a56498a352f8abc592ad)))))))
(br 139
(br 69
(br 92
(k 7 12 0x57c2c711312d43ca94cd46c1e48d9ea9689847cf59b3f55cdc2be960c21968127a9667191fa5793523433556334af49bf67e3f48d8dbec3fd4628ccd1e48d578a583cd75497ea8d4a19b352968999b3f2971915a1b54afd22666a355623e9fa9457a7f2513a4e5250ffa5a7f65529a4379128a93f52c7483a2666a356ef1)
(br 100
(k 6 13 0x15ef50cd7a866c2d563d466a855e3c55b3116a0fba685ab4e7b2116e69cc44856b193f498a32f5a98fd97827a26ab19aaf85a24234ab508af2dc57c2dea1e298a34988aba4c2d5b15)
(k 7 10 0x3ecf124a1fca4a35f6292a5495e2a12327d87fa7e4bcff8aa4ca56988ca9466a355ecb242528af0ff3d508ab7a85095a7acfc4ce32a565888a9490a22ab28448556ad1124e440a24a152c65a6b509d266a58c865bfc9fc449fa96ad0cd45642f5267195a9e21b45aa7e276624c4d285a249ca2a559e21471f24b3f112f17ea161f4988d289242ad7fa95a6b7)))
(br 92
(k 6 8 0xfb19aab1567324624b2725e52bf5f61d4b526623e4ea58ca8c2364632d0b8c832a4c8aa35f60cd3d9625505da5c2c91a6a5a8cd8aa3556af)
(br 90
(k 7 9 0xaf28d270a57d8a329e2284b4c525462bd963ec589472b1f684cf5a6a11562ad5e52c9e927a6a254614a44942af65853c8c51956890a349ca9cf51253a95a71915e2c55645489518484e2a32ad9a29a3191a8594d8cabd96f5)
(k 7 13 0x3c47aa4aa1093c552550923455eaab0f14484c91afb7a8788f5495f67b11aab50abc508a56988d0264b193bd4aa7e91afb13a588a7163330de418f74b52c6450858a9632d357b2c1fcd3538a11496691af5233075183d52538a32455a6b142d5619a8aa85190fa335432507f46562456164a519109a2a925d20f6146bd55ec9))))
(br 86
(k 7 11 0x14b44a7e47e2aab11f3fe2a42d4ab713f7da32455197892f4fc4ee629f93f8abfda62227fb4c7fbc47f9a678c556e34c2abc4a592e07b88d0de33f4c81f71569bfd4acb03ec65fe848cb25f093fc4d4aa5bc4c9795e42869c952f0b9889bc244f56f139f87b0afa2c2c1d45569a26196d3989318cbfe2ac9)
(br 90
(br 122
(k 6 8 0x25e8f9a7051365ba3269bfc30e86698894149bbfd6f3f13b8c8ff7dc5441686296ff5b86911e41a04509025d14340ce4a5881999c632cf)
(k 7 11 0x47c8fd345bb3c11ecb2ae873f16e698a767c244c8fe30ca54d8cb5b9a6ff16e50c559e2b79fc4c698d342d4a21669a7f2b47d864ac959fd9e3344dc750927f139ea848589d3c48f9d9fe25c47a26da2964b9932f848296a37f9a62a2167fce4851e27fa73150697f943409e250d354a12f092948497414b4b25c7fbc69a3fd439ca24528baa12da3fc4edb4d21cc97849c59f19))
(br 91
(k 6 10 0x2163c59a334f59fa24cf1923fda678a7e10b649e269cc469a7ef5449193247ac159e9d10b3fda614ef14f51246c698836189d996d334bfd0b8c828d2cab23ed3415eaa5)
(k 7 12 0xaa8590b29da68921669a8452878a24a5052c4cfe4d8a526616a16684150b44c4d91385c959aa164abc3d5123d5152154213b05136f111e78b4c2391b26f059c9137b82491c41ce489bddff191a64e455a15153c48a841bc69a1f67220d0aff8ca2420e3213720e33614e5a61fc8fb4d3f296cf82bd4215fe3fc25a49215fef78c91b23e161eeff69a854ac3)))))))))))))
(br 101
(br 119
(br 105
(br 88
(br 134
(br 145
(k 6 8 0x10f3309128a2e494fb4b13e45c51499614650e13f774c5198da145593e28b1110b4d49c9c137493e8851264d9f47ca368b15)
(k 7 14 0x7b2cc1e47d4f93107d3690a3cd352652c3e4b326cca4ad644d9f47da4d0f2f0a5cbd0eff23e14636ab05dcde362d495454a8acc32be66613e2d52a46c54648858cacc4291a4a85da54a332be697170b0a325f499614650e1c49b23690936959884e9948524e19642953d83dd26650ca92a6c957c89d11732a55673b))
(k 7 12 0xab15b3b1319084854aad88849cfc638714ecc49d95a50a96321318dc5e2afb0954ce2e12345e4a8731c4aaae2af9166085a4a328109543c6c4ab1e5e12b50a32812631b8b84890aad2568da2e9555c249889a944429b4a58c824c7f91ab45193650ad49515aa509b5a89da4d4a4aaee42142850da953e61209356d241dd2b3112a195421c4a18ca1c1e485569314aaae2aff))
(br 85
(br 123
(k 5 7 0xea971bea71f1925a95a88cec5288916b313e6132b)
(br 144
(k 5 7 0x23e8bc2424e470d0f64553e5067623a939195b47e36ff0ff45d4af9)
(br 74
(k 6 9 0x98a82fd09eacca57e898cb5f3170af92a62389431524e8d91f8b9270d142286622b5512868246c431431f4f850c7cf627aa5c5df309)
(k 7 11 0x92909509ea86c6c4364627c8d1b4578d84f8b931143153e4296325088fa2f4956bf449498c6d3a2356a2455b0d127509415a87b2934156c24f34b0b50817ea96320d71b0815ac35097a845dfa3e622a5088d4d4184ad51242448c355b3d112131505fa889f2895291914144c24f523a46c356a508711129f24697246499dd5aa3))))
(br 86
(br 79
(k 6 12 0x25c8a91b45d157e91b8491b425157fa22869e47f89d3fc9192e1fd670d38a22a32127f9090b39cc351538a543f8f28d93a1e43cc8e1a2654d2943fc8c3f94d3cc55ff21)
(k 7 13 0x18f0906f59c5c8487a9ee42ff04bca61212f218684ac86468b9237fb243ecf748c7bb1cf628c51bee2e1bc9522a8b282a307b3c89d9bc7b15d1651c85fea524e8a9092230d4b90d1ea86cbcff1774d25e7fcfc4bc8c97a2e7fc5642115212748b82fc9d1523a7791c340ce3bd0e2a4548a9de46ff519094444bc349f8b4a5e525926e2c8aa8be3fcfe1b3b7b9210f709434aa91a908ffa0c552a93))
(br 90
(k 6 9 0xb30e62bcc5327da1b171ee4451514b197d8f745e122749b86a1c2253605dc6d217a9b425f3184a42894c85dcc51d263151365190f1929a4cc854aff)
(k 7 11 0x1114345092a6482067a909ed4b1713a3d4a10aea52429d3c83e9129d5188121a9d4aa7c256127e8f50e3193f53a1cc854444c65e47c578bc253221c9f2647ea127ba8423694cbd1784891a2f614f48da46f586a5592044a8c858a84564a658bbe4f7276224194899ea1c44a8c9ea562efd52acc8b9fe455210ff8aa55264bc7e8fa1e54227afd3e52b171ea3c84cbd44c9f427a86424551b4abfd4abb)))))
(br 145
(br 141
(k 7 12 0x13e43accab42855a545c4c62ce6731d0e55ac62a14ab331ca7abd9b0b1725892716315579562c431d4a1fd628708d2c4d6ab1229390a2e4b18aa7d46fb15e3f851a1cab3283fa1c64a7c8baad22324ab2789f2b628aaccf938ab156ad08751a3246956b1146b5428912aab18ac34255725887f19c33ad4b14d84342d562ac55ac45c8f55a9627f0955ab3d46ff)
(br 147
(k 6 11 0x518334b15cd262a126b91622c546ab31e32fb22a0971e642ad12eb9242af3d81e53e49957150fe579ed6219e9728c7d17258a4e5e242245464aab45592ab12d6230d)
(br 153
(k 7 10 0xaf15a588ad2be522b58f1512e27d4657a4a28cce13a58972a3498a32d4b12bc51962b9162c78abec408874e84e8f2875c84f932cd5789726c5c96259a1c588795ca4d8f0b08758843ac5f6468b133d6a0830ce8d1e50eb124d8e0c28aa7d5e09f4eaccb52e490c544f8b925ead49a452f0d)
(br 99
(k 6 9 0x10b1731115a42d0d143a2a3aad5590d2b466c64955890b4447dc654b210ab5784ba947d88746ac45195a4a89358aae7f15)
(k 7 13 0x21a6327cab0952e6232d0a6ae53e0b93d52b2d55c54204ab578494f557aae2a19f210b9968589fcf3157f8b52ac97a5caf12e57c561b4b0b92ae2a2b4ab2e62216b61156568cf5ac861a1f3112728cbfc2ad5a5896b0d15a234b50b52347943ac61a2c24aa342559eb52c5fe0d24b942932c572234f92c4a49f31d55c554643486aad5f3f)))))
(br 125
(br 86
(k 7 11 0xbb1163fcab638cf5dd0c22497216f94c8a1c852715344c6c46ea6f75589548454e36f725cbb679cc45858c54a892f45a7f215d88aa54b19389733c22e5f1912e22c7325e5f1114b0b7ba4c7f88da4e9f21a93978bb24e2ea327625d154f93b3e49fc65154988c93b86a5c9f24213a48bde328aa4d9e043b1e4af913e498c743c561733)
(br 140
(br 92
(k 6 9 0x5593e66c6cbb1cc5290e4f84bbdd9f331165d92e588bb2668b668679d4a57ba4c4bd33498b1558754f8b108b3c91499a054aa3)
(k 7 12 0x2a71b31c245922154252bdc52a8c28c7fb34cf5096342c41c84a589397841bfd9aa152aec45d3e48493bdca355abc4390b2368717651bfd4a0a15d92f5314a23c875092f4bccd9e484f728d56b52362ac3fd424e8915590b3fd4a5145d0621e663fc8aaad17518cd214939fc93a66a322a9faed26b1))
(br 92
(k 7 12 0x1150cf8d8cf2962e146752d4a588867a173324ca38a867c6d1709f2aca33a94a5ac443a89322c87528cd2c51b15b094c7e858ce62a3dd1b456221631507bc2e5a8d8cf46d3f97c46aa45c4bc4455926998932ad466688745d6315b09948b8334cb6118e8da66a589f5192a66cc62a1cc36cb52f2ba368f746d154acc62289)
(br 134
(k 6 10 0x1eec92ec4f9562626d3e47b64abc46a4a1f50a11a649dd2a0af4687d3c9de2a2b2ab0ee5d8fe931ecf92b29cac31532ac445497858bb28dfe3dc8aa8c97439311471525d5604a9ce37534cd9eb5)
(br 80
(k 6 9 0x90a5aa5a4f170e62ecaf3ec543f4da2692d45d1b22e8dd34fd4acc43dd33858a38b8932bcb18a9945783dc9e2e2ae2a3dc8ba2aaf1328aad66289)
(br 68
(k 6 8 0x46d8e31e4242d117bcc4326373d1114555609929643318580f72152cf48dcc62eaf1fe1567fcc6160b0d6662ab8a9154f622b5)
(k 7 13 0x1112168bc854a1ec9ea7d5e42d172373d589f4588f264841a9441992b12bc8da22ab19e43956b514a57846d0b639e4c9559154456a4451545d623fd112670b45ca98cf55c6e9e779882edfea516acf16a588b126290a9576242a53e55f1712d46cc75d96a14b1b58c467a95)))))))
(br 100
(br 89
(k 7 11 0x12f99c2425e99254af25e670d1fa255f252d5f17042b3ca592f2f848488914ba4e1af701d52a979988ca044c8638ccdc489324bc34ab7bc2c678c655891122b10e695a985794b2aaa5ced16990cf1fc9e54ce6952762dc9f2aea691868917e8589ee831fc3d49548ce42ad2218c56d552a730953793e3dd56484f731a16171b)
(br 87
(k 6 10 0x236f715646d6f0924e1b6362de670d0f5436624cdf31727224b337c85acc4f99080a1399d6c29ccc4f925def0b)
(br 88
(k 5 8 0x42c98bfe367f0f612a42be6161279dc344edf30b4983d69a989f28324d56f7)
(br 90
(k 6 9 0xff2ac55936265ea1cc9b2ace22ad2b310631e490a5a958d91b156f785a24236734e9090a99ce361ce670d4784ac6cf755b3c15b33678cf25e67cce1a3de1697)
(k 7 10 0x4351754ccf1224e92a42d122249567c6c4265685a5c20c9e4b81f273a9c26561135309539b3e3610a216c225673313e4254e69785bdc8693a3f509436662744499e8b090a84f5368f5484fd2430b44848bf498a32ff4359e738dadc09b2ad9f1b39833e369f24cfe07ac5d0d99be51642c256cf84867cce1a85a4dee0cf49849cbccf99c2490c347bc2d2ead)))))
(br 140
(br 153
(br 103
(k 7 10 0xb32ecb91665ba749792f4b92f508752c219c73a9a0546b51224b90e25d26ad1215997225d5a274970d21948b9c502a35ac342b4f204548ab4a59e859a94ad51bf4529421d4a55c8a9a5c2447e9652e93569532c3414b56af7)
(k 7 12 0x1177e9152cd093dd628722a5296654d2e2ccaf25e5a29457ace2e9f10eaf842944b3a9a5e8b845d4b3d12222e6552b35fa16b31454b386adc8b858cc4b34549786859972cd7e81230d4a55a5ca5dee931ee668cd5a8b5215623344394c63976930f74299a5da0d4a18e878a84990e398dea10bb588bb2bd9a24c42a95ee83598219447502e5ee9099b5f2887b99ab32b4ea9327c568b5454a55ca1d2f0b))
(br 133
(br 123
(k 6 12 0x83075448429442d4c29c851428a139d4e6254d2eab061215562634f51d3741a945897225d5a156591b52152a4c21d420c2a125e974993710ab526e8da0d4a14a8725d56b3)
(k 7 11 0xb1b3415652986c721097b18ad28493106a59084252145542930837fa959a2cd09063b1c5562bb0cd27490a95264551a14b2155b1c0a1a69b5532ace653ca7a942ed4a53e2ab129a53ec6a9b350619a2e50ea115366a0c90aad671b))
(br 141
(k 7 11 0x295673b089294b3a9a7c113533985299afd434335123f54b5341833a94a159adc3354a39946142b719a334ce28c675a845204a6c8576a513129676b141bfc2c58e274b15987316f53d3f41a8dfe1cc39cf484966b126a08afd52a8c449115289d59bdea6ab176979ee27a7baace6122ab1eea1598a0a5ea9ad546cf)
(k 7 10 0x7b2aca692e9333e4f0d10629452a4c4bccd5089320d4b2d5d8931628363bfc2b42aec62ed66438af126c73ca967a2cca1185328ff2bcb350a959afd1ee2c57618e4ba42142a6d4deeab399091ff210a51fea15d8a125d72cd0ab63976b119e1cc4bb3d56f749852bfc5895a455424252e9327c3fd5a1219fa96ff2127fa056acf0a694b217f93f29240d2dfa4549722a9309356b3e1225ccf7baad472b))))
(br 90
(br 133
(k 7 10 0x1157a8892b458a62f5a18ab2aa52a1d671b12a45427a2b316684191e43c55633323a9889788bdc5096e2bd56121579eeab4487aa62f71127aabcbb528ab4b8872ad6741222508bb16699294b9a4921334a0bdc7b9dcb1a669b0955d9ef2b9894111bac99a7bcc5eb2d)
(br 127
(k 6 10 0x66a2b4324295aec84a2a424425214759e55cb6562ac8ab3e96a3098aec7f418cf09598d4cab398cf518a14844a946256a731968a12c42e57690a945690e4a85b47546cf0cf4a8cf51aae831b)
(br 134
(k 5 8 0x12719e33cab59c6c2c62f330519672f146b1439534cd6e2a71b45d574b)
(k 7 11 0x8325e7620c4c64f1b558254b9a0d0d9f1109bd0dee8d94b26f31296b3262b18b82255f1f2ed2b282988a99cd424555b33106c18b14bcc629689a9c6d6e1471f49ca992e7b87b91e4bd4d472b0e659931a594b8bc6d5615640a8c1334ba9966284812ac4cd2d471b081102a30ea40a868214247d0341b588312f39a3c970a13d502a3a9ccd9f09))))
(br 85
(br 150
(k 7 12 0x1fa85a5448a1725216f515e42c57923112cdee3f4f95185798f119e888a168ab1c8b92788a2a85abc974a91b45d151ef0b7aa9485a4e7b90942c20c73a9bdd5e51a848592b4250b4b93d21285a555e42511089399662552b4bc2dee4548aa133529425d154fa5546b9)
(br 160
(k 7 11 0x7bc44454af15e63c263e15efd4264f4302b5faa388822546b912e1e4891127551ab4638f95192e9507c99ea3569628584cac3c8488f2ad84858c55215783992e2850b1d484b1967257bc2c1cca3678a3528b1146a10b93a95a914845299e95ac87ecf41cd5e518451642ce172542a845191557ae439946ad288ad10b41abc7f99ea3121859723fd0b1fecf569ce871b)
(k 7 11 0x468951e48d4759e13a951e6171b09395a169721646ec63f50ba9841a951510b278e6890b185bd686af23e4f45694b218e9114351a2b5f2425155889ca128aa542ce368aac616c712725e2254e562c489294cf8d88ed4c528864c4f93992e930ad2950e4bace16f7)))
(br 80
(br 155
(k 7 13 0x1335788bcccaf8abe42ccb78d85dd2c296a2cd8bbf456976ff17659899a4e7bab44ccca95ae48ba5ebb4983f92ead2e48aaa6af4f92f3fc5dc5d621cc8aabcbb5b87bae4498c6ad25ebb10e7bacd9f0925a8a90945576254495155dac422a929bd7657b366626c89106a519a18c8358c545d8892b4c210e655cace361668dc747c866ac4b3b4c95ef0b)
(k 7 11 0x5854a4cc2c4ae2e7e84ae2e9333e12242f911a4aa3c20d4b1b8584dcc412b533992651cadfebb0fd42ce60a585c855e3fc92cbc20d4b215dadc8d91b448b0c2c7e93b85c94cab3095b087fa2a858cf8fd84ca254cd28c85bde56b9))
(k 5 6 0x9333caf2cc8492b88ae418ea55d891274995985294452a1d730b)))))))))
(br 139
(br 105
(br 127
(br 86
(k 6 11 0x10d4692644a8c9525284a1a8ca445253ea1046d8464a6f498aac450e2a25637311462945d9ed2a22a794f827a7ba5aa74d2725dcfd150a1b0a951721)
(k 7 12 0x1f33d4854a8904ccb48d98a541428522a954f9f2c913e4850d11242cc53a13e4c5f2895289f50adc5194a86921084a72a340c644ccc5125088688d98aad2ab5036c56c21dd2a4249f3e49194a7ca567a11b42a7c8a8939e8ab24cee9598939868b5214a58cac49884996127e988f67ccf50e95588988812c47c962879ea554a23246e7a2436145a944c6c29ea32932dd42bb))
(br 125
(br 87
(k 6 9 0x13144a647709122a7ca55623e5320d68ca04a4a7a98a554a6f1420899e889286328115a1e512c7528485428115ac74c9ec3e91220c4e6a6a79ee169f)
(k 7 11 0x2ec7c8da4650293a9c538ad2ed3218c7b1f21b41b52abb9fa1d624f08153843a9c10b3f86a4d625f10d31d6212152b1c9314a97a2d5a6f10a31c92a628ca74f621b2721a8c91992cfc9292a1431b42cc4da7c90d1253e92ac78a85325446d0aa1529110939fa2b2106f6393a3ccc46393a7b1212b9112c52163a955a9f))
(br 133
(br 79
(k 7 10 0x8d21424a79245569521a8c9122247115e959889559a7414e424c512204c74aa9410285598894655e2b29548556a12424a92114a214be3dcc5153cab414b2b4a8958ee959892731c958ee952864a1e50586850a14795689ca748529632b1)
(br 87
(k 6 9 0x3ba64911624e9230d123191212054a274b5296628913107359c853248ab4558a50e69959890a2490c6502a115a3b863cc47cac4a53793114a6522492913989dd5695)
(k 7 11 0xad15695928495569598a322cc8109595a6292aac4e5630d24a4ad624c55ac7af9bc027ac432a952abb11229632b314ac7438869024aac4ad232c749cbc2245691252b1c5283dcc4a52792d4853937a55564844a963392a628495264b13988996291274be2649537dbd671f)))
(k 7 11 0x950812249557c9c8f88ca04955788b0b186956850c926516b525e6496255a566250d4b0852b5624ccbc0df2f15a7b4cabd670915e14b3dc7caf598870b742a741ed5e810a1465024aaae7efd0955892952899a55561434527a86cce5e21abb21ab714a2668527aae7e11a4c9f4468a59ea8452a2455a555ef9))))
(br 99
(br 125
(br 88
(k 7 10 0x13f1b4fc10b15b9a461e686711563d931194ad13e3dbd4e20f53ca7c8f31c9c23e5aa1c2c2742fa167e1954a194a51224e94b5396852a8d430a54fc8e4f190f623cc623caf3981b6a22fc6c9d2bd06464ad26293a2a96bd5468d)
(k 7 10 0x46a16af12a19449d0b3d9e642ad1062344187951d2c1ed0245623055c92150c90c8c46a8d5a9f112829192327a9c50b90890d0d231cc0d6894fa8d5a1222627ca45ea710733d8ca7aa559aab1279192711a5d85dcf5213c99b432362ecf246e0a9088966d4cc627c408d24fc644fbf48c92222435ab6622b48988a3546a5))
(br 130
(k 6 9 0x123559669d0b3859273f50b4a9218c91b49d217aa944e91a13983a7c8da950288ae42e64646c91a1b3946a320635192d49a360e10a9f23c7313e4551e0dea541ea69311b37ace16b1)
(k 7 10 0x46c5890a5d89f66abf0713a494f51fe8558883ac441d62ad4d458bd4a1a462227933447ac52651a951b1908d4a879588f56684acc4a9c94235621c59af596852c8438b36324c446bd44c50d3891b46c8ca5a424855a4fd6211a716692152c65feab)))
(br 93
(br 125
(k 7 11 0x12ab927e4648d7f8f937ab4469f23e4de3e51ea120e11eb511aa13690b4b5f29922a408af41d2a04f3fd2a870de7fa4caf3690b235f2b10933b90e25b6f46cde090d4d17197f8469bd5ea51ea5095a9a854d16a58c8951534592aa52b5fa12a54d4345a94ad1054592aa10b948902508734aabd1acf)
(br 130
(k 7 10 0x1ea4aad44a9ea992367f8419615251a95216939fb1940a9446d4a29457a3622b904790646a4c8c972a5408215261eb0b4c9bd6611eb511e46d517f95e8d4aac44b4fd46e4a1fa67a47139e94b4547f8cf2cedf2d16667c26563fd153f51b8387fd2c7fc84598811d59f0949e32a1)
(br 90
(k 6 10 0x12338a327b0953dac4b711e0e2814cb3c21e325b92311646c64b767c1c2944392d4caccde2551f0b226256461c4812a257d2398a551a48490cc5135b8cd48452c4c6794a146cf84a0632ff)
(k 7 10 0x5195f07058a565a9f8f58dbfc21665216b924240bfd4a10745ab4839eab115344dfe3fd0b3f502a546c648da169288f12a51bfe5616e67cccb3838a52167eacc58616295fa3f50b83a562614afd0cf3f626ff0af4a8af59c2e6e3e48d91b46bfe463fccf12144dfea51626790b3f54a8119a0decd5299e2126f58ace32a1))))
(br 87
(br 133
(k 7 11 0x125163319692582d4c1f6ad98c4c55937a1844a045888955a54e6224a50f55862ab11624c4f554d2b2d0f552840962254a5b0ce60e8ac15064b43794ab5324409430559c6c7a9132d4f59891322b4920ea688aa56c33196898a34308b0cc4e71322a3e5eab10ab235eacd9b90710241a944f88352acc46b363333)
(br 125
(k 7 9 0x2969f041a753e0734eb3d0321065294b14087b2c55648c35a8c5ca0d3f2719e15348b3d2a24e66a944f49539b3d0220c2e4ab488a540a8d3efd0e60f7313e5152b8335273dc4ca35388da968a974298e67910639a559e8d)
(k 7 11 0x41467a5a99d2c9c99b2320a20e964b4c999adcfd29619e5891a5bad4194834ea9667191426499a13b4b4cd0515a5ac26322accd1167cccc245167cd2d6e232325f33346840ad49524a4a9119189567c164e12aab0f99ba8450992559cc469562ad42cd0cf464c940c9dfb13)))
(br 81
(br 147
(k 5 8 0x932ac91a2ab104f23d120b17da3d4a811f62791e9516a4ab3c4d5725689d1f48da95629f)
(br 140
(k 7 12 0xcf0a52c49e2cc54ca999d6a816793f0707fa4c56972485fea5458529564f0b544a0e3f54aff409662cc5587f9ea8493d6a81678b310ab121a7fa12ad0ea2054a1d4a53c87555ae53f4b052a1c9312646bfc4399eb526a21d4ab94591d15621d4ab90ff2127faad123d4ff5299eb50633fd4ab1408cf598ff0be2e51224ab152bed3f3f)
(br 126
(k 5 8 0x4995620e814fd2d73050f92cd422a250d2d5ac90b92367e222ad0894194b3cae53efb)
(k 7 11 0x19eff27e12956bfcf5a5b2426309455fe163157ac8c4e5727aa370522a162a714e49c567e15cb127e36fb091a84a5ad5fe44d1b829151564fc6c558b14993f3f7d8c919a8abec5589f2c4a195c225315a962997dc6cc73510719ef50cf7a912810ff44907296f567a556a1f252a056214991cfd330cf4a89ac8cfb4fc6d5a8d))))
(br 69
(br 153
(k 6 10 0x234569375cbf40cd7ea9542274a55b8279137ea95722948d56c643e56e1fa6f59b2414b19234de678a594a4ec1d6eb5)
(k 7 11 0xb53242ce9641c645a931648934f449b36334314a5c95a07b7ea942f99a93508850c65bb356a184598ff5ba15931304f319434f89f4987b33c33532528cd5398d6a33c41a7c285fa8a82fa859a935cbec0a1296869f7d84553f4364820df620e0a9f5c80c6fb7f831bed9f435a8ff1eac94156e33d671b))
(k 7 12 0x15a4547d97d623ed4e4556f2f1725a9622d413afb3dac52a8f15a5a88925556cf1562c4829f6a50c658a9c7d8fb4154a678b11ea8d91aad022c431a9c4cc8623cff33d2319f5331891294a7c54ff41aad2a2166f33d660cf4aad44aac4102b567962a72dc256167f846a043f6a646a559eab09cc16164de5e67acce71b)))))))
(br 99
(br 127
(br 85
(br 86
(k 7 11 0xa6cac0c7419a9fa4ac388d6234cf3b8ca8c23f1523e8ac251ba093d2ba9aa92a322ab18c91d1f31f78d0c454859a8858584f52258cd48fc6458c2cce1623c90c84a8e87232324552198828cb198c543dc8442c667611335486362c5214350b918730ea9d9ec1d4f69f048cecf6245494854a6727a909313c4b1468f14897e3ed3)
(br 74
(k 6 10 0x34d4d28669cc485c8c90a4698a1434e6220a86a62849b6461eb43262d38aac48ab347e8614691f455a64c51548616a5)
(br 122
(k 6 8 0x4542428da1434ca33998a744690a4b5f225a8da362ab122a909399594642d1546e862433b46da6a5)
(k 7 11 0x11da5a73351948523a3f4d3a590b34dee42cd390a7aa510a8a915328853351522a4559a42cfc2773f42846927231464549a9b5273f669c5622470521442a2490a72554cd2167e654e89120521276524819e91b4adee4e48590a254b192469d921a583dc850a1c6722150b13b3e50a711318ca2a8d2464fd3b38b4d630d))))
(br 88
(k 7 14 0x10d57c86a1c99146498a306d38a2a939d838a8d0e24c8d2729d013d46499c4f59da148741c641473b8c891c650b90827e8751cee2a26aa320c9ac8c998dbec50e2a83915468a324c2b6468708d1952628d5b3b8cbc44364621a2566b233f91525a13949ae66a436a323469152941728d9c90a29ce3230851c646938cc148fa7a2771598852e5e5864687414584cb3b868711313c93b9fa14a58c93b27d5ad3)
(br 92
(k 6 10 0x48c8a8329c646f11358ca0a9d22a33446c563246c919064a947157d91513591a1c757891541c78a332382a7c21e46103193f60a42c51c65f6a5)
(k 7 10 0x990f5829f60f29b09120672205fa658ca943189dd2d46254a312a9ac6e4648ca32329ac6c3c85142d4a4cc85f60f2a348c91a3a99788909ed3122c308ce9087bc651522b21459492921e662570f23ec8546a525e9487aca6820f329266624a4999091f0fb2378a7da6ad))))
(br 133
(br 85
(br 143
(k 6 9 0x59b34a58c99458848b3632710a590a245556241521528b32132366a543ca82505316984890e4ac25275887914b4146642ad)
(k 7 12 0x1193d448d2baaa543e499589551e5093f52a1e6427bab43f5394b52a34e424cc4aa4a7aa32931122b64ad37ba944864a24632123197ab3444893ab4cd3c8668f29506149cf2ad918b112144a7490962ad298b10f2ad31890a247aa544a9622c521564f2ad69a7c274a51330d3288112746ac4917a84654b21448d348c58c548924669a952aaf))
(br 105
(k 7 10 0x9f1253dacc8c88f103057a88cc85124a9211ea8ccbc8292a90c7c4644e4c2f597a1d66a512157852521979bd2e1cc262929e6429707990abd325052121293909aea1a2964279075264f6954fab40f6ad4887d2b53247d2f4e887155979bd2a08a9f48aa566e7f0a595a332f49827499929f495579191058688ac96567d0b69508ad74c64cab53eb1)
(br 125
(k 6 10 0x266a515a15a99255627f01ed2a730855298d628f0939ee46079196664444acc65a90a4e9939abc24e7958896ac4a69f)
(br 130
(k 7 10 0x4cacc58d1f9086116681167219288116649c8632102af24cb37aa9413a974f8a524d021ee938b3959094563227c7f13e97a5c6f83a4e82b909fa98a513e97c1d2627c4fa5e939190722a7307b57c8c49d23af91547a5e934688f41c4a9cc4c8b19f53e4252b2311b4aacc295234566e4ee0e1ee84dcd2358cb1a475197a4cdeb1)
(k 7 11 0x52466d4d4a11ea545562630cd14af75c92f20e23d4b5f58a4c1bc22a634fae48d9273cab449c5d31abe5e13eb96687f10d2e47d31abc1bebe9358c8c6692a9788724221c3c9f65f235684394c14d0ea509d97a4d723345c93b2f2656697)))))
(br 125
(br 85
(k 7 11 0x2c4892b44fe2a8d8ad27f15a19c41e3238689fa67238893f2be2a1314fe7266d4c56a1a66c8e368d0ad4f95e494f5828af2b29f86c9c8a93f54e36fd13e9f87aabd1a534909ef3115357e427bcfc48a63234e8489bc9f56857a343c8e29d29e1967e9166851a24a79bc484f744abd4b19)
(br 79
(k 7 11 0x1c4792b8b631a8c1e6321e2958aa22d311b4cd0e4a8611543aa2a710f2635191582ae449d151c54610d4164e793191146d0520b1522af5465060fa4a95b15465a6b10a515ad34ce228c88cac4b906356972890c669a96360b92c5071b4ce0f5312a3e883a54a1a4e7d5890726a93a32a32c5055c88da2a8d4d490c9c455463cd0c5443dc9e1a909f55b23)
(k 6 8 0x8c97d46b1087254254ff2156853e326f5282ed0f3f10e7f14a4c905464a7af9bd6223429e4e468ad0cab13f9ed5f23)))
(br 123
(k 7 11 0x21a8ca0b4b14a2655a1324f58b4c78a0a24a12a3ed861a8cac5a621ab1414d39da1c34e1a828af9fcf1839055c8cd2e441d1a232a537c1420e8d86883996325cbc49292b86a32d397a4c14b1934c4450d69a335f3784ad4ca52244c62286a333357888a1a435f3330fd1d47eb352a222d3569052944894acd8cd4c4da6a7e8671122b47e7b69cee3eab)
(br 145
(k 7 10 0x7978ab41f53e2e4b1275260634f8711629d49ae65a8d15e24c3c55a3c5729f09f24c9578ac4fe1fc6f0952e59aaf07d56895335729f03e9fd623c4b11e2955ca4d1b511765790d0f24eae44157211a488cb5f589fd261725692a1327986bc43e8635c95a8d0b186973054fc9c4e91a1bd4a4f813f273ca943895f2126f32ac52719)
(k 7 12 0x162f146478d4cb30954157246421506388ca10d2d829e35f58882ae4afa32b137852962828b178d2c46572970a4ac6326f97a4c3c5199980fb25465624a4635681f69b255cbc43e8939f56223efd49c379071b5cc16a69f))))))
(br 124
(br 123
(br 86
(k 6 9 0xff24c0ea7f67a16b310a214ce8992647c7fcace6122fd33d66ab0930e6cf89a1644c8ea3efd42d5622ca37f8989633542e1ac902aa551a1272f1273b3fd363fc4392f49c4686f1)
(br 88
(k 7 11 0x42c4c4a89a8ff69c750a23a71aaa8434d0a4dc7fb247fb4c88885cb55e42d0aab4acc426c9695e42c2d560933f8b339c2c42d2aab69813c639da6cd31334da542ada7132bf0778c944688d4289c9944acfe95648959fc4ae8a9aa3410f3b4bcca0ff3b4aa6de209b979f44468a9c86d42d2f9289cd151a651253289faacee0c6932ae56850779292f95a55a70d)
(br 85
(k 7 11 0x8987ec4c7e9a71115f0b1fa69cf54a894343f63e3f4d389857ce4978582be17111671f0fd9ec4d9a0e3130216c33b3fe26d32c29cc2d929511f0fd34d0b2b84826e85b0cd412aa330857d4ce61be964f4b0a63370cf4142bf4478857fb4e26085b0c4c5050b2b49616a1)
(k 7 10 0x1131134ab247ea163f47fc2d42a503192d4ca84c98591308d89b259eaf1a634c4ba4c8fb0c2c2429fe26cf1a60cb259bc2d424341619ac4cea30c87102cf42a8420ec38fa264be1a8583990b1367a5592b3))))
(br 125
(br 105
(k 6 8 0xa5132a98ef0b27c4861625f0b4992f42c89bfd4abb08724c9f9b93b2771544de2485157f84a9253ecbc4993f334561ab1)
(br 133
(k 6 11 0x8aa434f4bc9f0c64b5323fd5a12d43bfd4a24351266791ff2d58aec4c9560f5378e6b13347acb456c86a655c3a88d4c957333b84094f55ccd3eaf)
(br 70
(k 6 10 0xb10f13f8637faecaf12225cbb2bc5197657bc6470d25e16256cbd262bcad6793f5589515f4578c4c969769f855a94ad2c667110894aa1a5855a19ebb031bfc9f518ff45ab68715)
(k 7 13 0x11322a21b159fa8c86aec27ea35590d22af5588434ab9f894c55357f886cd53ea310d3c65e485157f93e8b56883a84979fead11113556c4d0d9787aa1b3f919fe9921a4b5feb108ad0d5acf5d9c41ea990ff4999ea15d889b3d5e4fd2512589c852d26e7f9ea9ac556227f1327f230933fc7fb3e2721246868baa7f2927eff27ef1a1c555a7f))))
(br 133
(br 105
(k 7 11 0x2050d4aacc7a91aaf1334b52145438a43394aaac4865609ebb16f2b22a4565e256427316621d6e651154aa42ab928af0af4caccb71157faae26a1095958fd254444fd4e48555a2662143610af47956599292525f2d455eaa508a9ccab9588aa436113e454ff2b50895a668513955a56621fc28493264fa4552a7314f4aaae4a09332cbc9787d9bc561ab1)
(k 7 11 0x8f4dd0d11e4f84ab269eab25a21b2f255923d59ab31371563b95159d7cde9790d4fab44364623d231253991399a2b375085093958c94f511331a34ad0ee245662b499a8a8aa86267564890a26a1224669122263e4cd23a7a5466bd556af11e7f8a2a12a11630d0c62565a19d5750bfe46bb))
(br 127
(br 105
(k 6 11 0x4b4850671ae4689a542163a14b157aa1a2943fa8626b71ea4741ec8bb0890a2e7b1350aec177234aa3a010285b09fe7ea107f9ea54778992309b97c561ab1)
(k 7 12 0xb711364915126215155bc4de2ad0f12856212f47d09a191d7ed2c27c932344393e79a5bc4279433f884d0c50cd6ae286c99fc8d5a2429fa82ad142969e21eb1d45478c4c4a90956c7e867111589a3ea5a7e8d098cfe2627e3efd55a8c2c60e7aa2a4ac4fc674266b2350858c4c95a0e514b73f626a10b73f4958988b8aab5e2bb))
(br 131
(k 7 9 0x5ba5ea11432917621aad17657a36a32316224acf578b74ce1ac912a4ad23589294aca5c8d5a21a4aac4ad4684fcccb107f9199ebb09567a46af4d892b2461a844993ead7e898a4b3f024e4aad45ccd6ef1)
(br 105
(k 7 11 0xe67893cbb2bc4cd15978509ed5ec91159784565f295d8891ed5ea5024a9578cf5661e3619f8789bc3babc43cfe4615e7b21a4cd154fec29ea1e5eb108aa354e245624c857cfe6525e9b9e24788f2be7f31a15424bcaea2a8f4a54ab72de2255e0b68f162774ec256b26b1153c92e42a9e7eab)
(br 120
(k 7 11 0xab2ec28cbb439324fd2655ab45795a095a8c8d6212356cfd26619fc0cb0d255155882aa5445c555a2551557a34569262858612aaf1124a8955695f3f55bf42661a449422be57c4f9fa2cafaec4cabd5ab7)
(k 7 11 0x569fc28d5a2b57657a340ff3f2bc9ac25021fa9712624d5a61a2c2059e1cd6eaf9ba8427e950911c67ead7e8631438f935498fd0cf7eab6833f5181dd15469377ea54b09377ea848957aac3f5665b8af96f0d569612c2ad22a8d15656bf52e4542bf619a93584a2a712342855656bf5462dc50bf4679fa8aa3486ab55ec9))))))))
(br 134
(br 123
(br 89
(k 7 14 0xb578a36c312b78b3c2044be96715a8959c4b182830ccf38a2c40895a5ce2489d59207167c6c67cade33503da459215a5c8274912e6665f38a5d262d4948713aa369d618244973ac7d56126ad0e24093578a759f190ad9b827ad43249a97978b5122c957c2c3d88758821e5eb185812e75a9c7d56d3)
(br 103
(k 7 11 0x1192327133a044e87149d2ac903bbc51a233213c42c89b4a8fa814eabc9a9352628d7d895825ce29d99a4e3211a1fc8d49bec49e6290b252aad1f682846a549d7884993a758cae428d0a1471b4ade24b8f112b7888da56712b50b5146838a5c25438a2c63186778d93795bc66a4cc6111a102459c53a20546f111199a5e321ec4b89aa127151cac3d90620cab33a564eb5)
(br 75
(k 7 11 0xd31164748d4bd6a5ca1c568899dd6a1d4952d4414753babd930b1a634cde0bf190bed39781d4e246cbcee5ca4c648715a92b5c844e8eaf57c5ccfcee23ed31ec8d42d2aab0955383d51940a9d3a0ee592c2889942f8d21bc9d4d4654593f1ed0271069204872793b37a556a2543b9074adb44aa4572c3)
(br 131
(k 7 10 0x58bed3b51a1c5a87313949e0a64a0c829926357c2c11a7f12f459bdf664822cdf2f788fb27e5f25e6f192474639d8c93c67e7f588235164abec4ad630525ef15ca4c7894621c4890a7719282a556222c950772fa8c184f137a6d6ac3)
(br 61
(k 7 11 0x1f69d192af1160de9378822cde3fa4df644c458fe9364ab4a694d4644ad2d920ff4b535e242d2b829312a72f0c393a323fcfdf6b10a6c2d063ec7dcc62626d86b5113579137f92b24e8cd4e3e29678cd4a9986a3c9d199faac25e1dc7f9fa4d5a5353f26d623fd1f0777fcfd56d3)
(k 7 12 0xff42caf30c3c4c934d5a930ad25eb5438f111ac925e3c676d311ab9498b561a2c12ac9558c957885255622ad721fe9793c61811b4b7f9dd57130e24c95355a3d6a1322650eb507f9fc3f842ac2652f8eed349ac410e650cac90fef1588f10ca7ab254e5ab0c47de21626193c8f9392b468b926a42ac454cceb58c88eab2b50eeb169aae7e6d))))))
(br 131
(br 120
(br 91
(k 5 6 0x24e7e8b1395668e30c4893ab39dc6c22ca222d2733)
(k 7 11 0x19f5319e28d3e4ed632b1536783cd4d3f1b2968dc8c9d89f33e5613b514faaf17657b3e460ad2c52661cfca5a8ebe8d0af33e762bccfa894bafa6c1d5724ed3f4bc9f56820546cf5a96d01fd226559ced631912f4b9235783fa541fd2ab90be4fd233fac5264bd862d44e88348d2aaf678919fc1ee464b8630fa7951ab41e54612a82c8cfeb914591abd3f27))
(br 130
(k 7 11 0x4e9633b0cf5b81326f5793f0b4081f5065babc9f58ce433d5e5a84e4638596eaf27d6351051b3d6a2729f5c8af0eeb5a889f246af14d95ad62213b2f0a893a3cd7d265b9fc4bcf65babc28caf275063ca7d6327)
(br 100
(k 7 11 0x12ab509d1ea8d5789521297186a309fa1232a8e33615aa043d87d4fa1642d662bd6e9113a2455e21699598972bc49a8c518fe42d273c8a338a7c3a8a338acd5a2bc9710e61a8c4b932b35a89793e48d9f2742c61a1648d0b33ad4b34acc44d9273989f2dc13a36d7d265b93f273f887274b5235464ec9198d5eb1)
(br 125
(k 7 12 0x3ea7ccf04ba1ca59e53e27d461bc7f21693a7ccf2352ab921642d5e4a91607fa89948d2a29f9dca89158ca2d2624c95678ac9166328c45a4c25ca338d45114fab43fd1a93a162559e102a361ad44fc9f3f8618fe49e5e7f9dc454f29f5192f3fd7627c4aa764cc2d5eb1)
(k 7 10 0x97c2c4a937090569732f499862b4b9172794fc9c2bcee4f8af85833d77518d84aae44fab44f99eaf0fe18d5eb193a340a34b5b8975997222c9f13345a4ca327a1d4b32228b9793e9756848a3421d1b150ee18d068558c644ce5e1dc7fa04458849c502cf51846d33439dd622ec57ccc5dc6c33d2a4bcef27919230e2ff15f49e623fea2510a37f8a343ac43883b9e53328839d4d3358ade96b5)))))
(br 127
(br 105
(k 7 10 0x6d0775ba7482839b25054aac4519361454d4e53a2acb1106399767b4aad4498794f89f192288f27b458649052aad2621364aad43bac44992a0f2854fab647090a32ac55a556a11b4b4fc1d59246851b2482950514993146a2c97a621e6429f568ab0833b0ab9f9dc55a7d6315)
(k 7 11 0x3ec44d6ec910689986b51927d92b52e3216b5115a5a90b1907fa5aae4653e16a7716a8528c2646243231928ccfd9e0b191871244b17dcd42c67e48d4b4f8fb45c662aa3067bed5a41482a556244ccf0a9d2cfb90a640e2cf518849c532812168493f24667425620f75167a556abb))
(br 125
(br 103
(k 7 10 0x2ec2a661ad6433f0ad4f9871b09cabe662273328f1ba8a348d91b4093f25f331731514a93eadacc6ce24f45ccbc9ea55e335082a35720591c516a712f40a5d6a0b27ac845a9722055f2f4e897a669724c99a7d5b19)
(br 79
(k 6 9 0x13ab11314eae48b10b4e91a3eabc58b4c2472757856c9c1f5623c55b2f699ec46d625c9160b1a6c9c859f55e2747d2544c526ac93f4bcfab1699b4579154157242c4ca667124ef121697b4d5a97)
(br 159
(k 7 11 0xd397abc4588b5695e991a6b108b468fe5688d5d878a347b1a72f146ad648388a2a312a25676d358a1c5c83d9fd5a2ec24e78d7e467f0be1fc3290a5f9db4d629315e2bcf617caf58889a5ca311599abd1aab04aaac10c873892ab52e52e25c5a9dc955189d254b913a5192ab5051a38959d8954386dafac4fec3)
(k 7 10 0xb11a65d92f0b24ec30ab2c6668d84b8b18abd66e15661962631de4e8f1277a8559872734cee4582b4b149c9e475f0f61de164548d12a1635f3bc9d56af057ab44aac5a62b4f5236579dc8d8f6699268b9892710e4c926bb07b93abe4615a4992761a74af34d2f2f))))
(br 133
(br 105
(k 7 10 0x12e1233948566950ab0fa1dd2a9f578774c56e4850525eb72ad669d11e2cd3a0feb31317a893a3e71186b2ab4aad4156972456648498a42794f93924493d4427e6eaf89f97cc4acc852aad25e9385690a9f2566210f332142669397aec10a3cab53f27918578af97a541e47d9ba7e2a4bc4890a9f2aa82a74569395455932a5566b1)
(br 87
(k 6 10 0x1191224e89d264829629b3ec8c2e60a2d6429712e8287a9f64695089c9c4ba2b33648978286483dc9d327d919dc319194150620b27456469f232828b54c898a429924592b3)
(k 7 10 0x44c671727937d7c90a7c8c9722cd214ecbc4bd9282836a46b52424c52358b2491c14fe1394ab2430d1e102954ead4b925e2ad2a4fab52f270f527e6e91823d6255a549f8a89d2443265e7316a255922760a7f59c6c599218c8972ce0a1630522a4bad51e0939192e7924659c6e5ebb)))
(br 120
(br 91
(k 6 9 0x27a2749913a7b3295b3f13b4bd5b150d34e932558ab3d9251763f95f472bf2f988ab4be2a771a613fb09953a1328b26e4febe9113b48b4d5ab3)
(k 7 11 0x4fc9fc8c4fe46b10b92b4b19fa4c98a6e4ba362d492a74b19fb0c57897a2caf988af28a98ccd2e08555986972bc499868b9f85868f3107757c8c48d0e15b3b498b52c58625caf55cfea28d15e2be5e0889dd62569fc4bcbd26162776189523ead147579dd57272462556612e979ed5a12b3f10e8acbc4fd6657891254de0fb3f43c8d622c49d2b29504ed22b38fab556d3))
(k 7 11 0xb92c4ad4d5272ac5858667a529792f4d52791ad415a61a2ca325ce2262991625a9c4ad93897abca5a2a8b5bb242456e2b4c910a4aac64628ac912a4f50eb197b4ca889bd459e4442bea288c8c88b3e4f05)))))))
(br 89
(br 133
(br 105
(br 144
(k 6 9 0x11f4640fa5aa84494fa56a64e74515a4c92a52899399254c5771b0a5a78892563e4baac5789f2c69e495194163e47d5f898894e54a9d)
(br 164
(k 6 9 0x5b90e21562a110e950af848551ee751c47da2a647e913849094a87ba84a58c8a57aa04a793e25a89414b121296a72958faac8c8b1928954144c8ef1307f95a323bac65a44d057e82fac5ee9d)
(k 7 10 0x589fc64891255624c9cc2949f8c9053dd457aa044f89f2c4ee9d1ee0ee85589390c639d4d2aab12a4e92f3dd1b4c8992629d288f5408f72545b8f79ca74ad4883da74456629507f4a87f4e87f1dd224cab56222a43d644386d4fa9e8fac457a3f133dc4b8f64394d21c9939cbd4335)))
(br 123
(k 6 10 0x87278a4cdce664843a6e4f5a828586732049d2e52f2f142648c324d0630c95a4d2e4e531142a0cb44b9432526289c86be7f1062d4974c83da84912921ce627aa6592af)
(br 141
(k 6 8 0x41482bd5192d227caf5ccdc8cab24659a2a71982c7c9b8de1ea98a655e5dcbc29eab4b43bc164a14f50c8e622b4a9976a127421d7629e8357a963321)
(k 7 11 0x264b525e2662666a842648189b24969928984cb264a8cc8490866a435112a66c269e142cd16f8489596aacb92429d4f94926ab925a8c9254666a90a765e0ea9712f3aa8441a42a51421cc486926f5aa641424cd262690b255f330b54153220b2526690a12a14650221c56895414cd509627f162528ad4c88299afd0cb2d13309509bc4cabe6e082c24fea120a4d59a9712a424254ff2d50ac496a9572bb))))
(br 123
(br 103
(k 7 11 0x2132b0a12556b1324288929504a0a6ea5ad4c989d0c2ae5646e0a14b38ad4214714a88556b2424a7fa5831957414dd0aa189cd413a48c6c282734e90b1355894a3aad64bf49a9725a8932455a0e2751ec8107e9d49399a0c22491278e6ab3c53a1854b20c4e922ab5283ac242965626e7f89d744184f3d89122c45a1ce254c931ecff4b3c54319)
(br 97
(k 7 11 0x44d1141447e0a1c62735025c4f38ccc2d49d7889f139f84e90aa1043a849da1ad45ca52979784b9c51b1925a882c2543438fc644942752e42c6507192274b94b957139f84eaacc914994aa64b5059aa842337757e661d6a6978fbf44153a6489d5a9358d8b924a495624953af12325c9194e95f4aad6267f)
(k 7 13 0x26e5a992889215260a0a131c166a15a4294aa123694b24972527b0be648771d45c9c44e92b5c97d2e938c8a527494a0a88a1da72f0fd8987ea429ac4c398738c8736988c9fa9d2324151934cfd50a14828cd7e9a6951fa9aa44ce15a82a22d3071224952b4ea2459afd4bd4e3eab)))
(br 131
(br 126
(k 7 13 0x19e3c55e0b93c526649fd1f1e264b3e973b16e09794d4d3e12af13259e3c45c92a9761ccc25291329024e97227d9a27cc34b89f2dc44d2ec35092910e4fc6d9210e9309d1ecfeb727c5c9424293ac378cfc9d84ab0d2e102b91864fa860a12e9f30de228d932b)
(k 7 12 0x13f088cfde2931538da7c494b5324f195a36cf19e16acf17258cb43ea0a2565aabbc6932308d972a517278ac45ccbd0e13a970b9439627f4985c9d466ca51b4f88b0ba89a5d862d452ccc19b3350ca44cc67ad4973889330c4269699b3d429d16a9693b8a8368b5408a13a91c30d6a7199ae4274b12a861ad57266bc6931904f78a6641454cfec91424ed536484e9644a6a67f78cfe36b7))
(br 126
(k 7 12 0xbb142698ad2856e7f2bc55992cf12a508952848254d3b475121562ada71d5685596e61a84509a7319ac7c205a6204f1648c93c4145e27f0fe9749811522ad2769d284c90a17889dd2c3dbc53ad35b88554c9db4c2b63a6989d2b6bea9a5d5622cc9043a2d421fd3b4ebc4ab156256be4f51943a5d8614148b259f3f)
(br 130
(k 6 9 0x48c8ab3c2859e8caec2bc2843fabec2cf9ba3f4b22a0f113d3dd8513498f92d4565ed319e34e5e2bc5b953559871f13a1c52a54d42cf186678de69cbe6b1b)
(k 7 12 0x2bc1fcc92d4976195323297559611763fd0d350ea43956ab8872aec31991cfc61956116c92ad6e15aab69c7c2bc1fd42bb9b8569326494255cd52308ac6647614467ecf0af132b519e91a5a719a8c95b861a5c5a92e8733e3213d4650a569314ccd41cc9e95b374cd25a72f))))))
(br 79
(br 144
(br 127
(k 6 8 0xc315a5ba245895b2323214b1b5b8fb24d5a8b0f52b66a2c4a519255ab632a303c8db314a8f51ea9d0faa55b89ea6295295623c5352548da46f50f2a50f1b0a9a3ee5255c555ad3)
(k 7 10 0x4555a710ad6793f9192333e367f15a578af55891bd60b2713756a0a2b65ed3162156266af67bd53a34c8f18658a74a792d97c6d4a25ea5274f12ac4ea36cf56c6424a794e93148e362b44a95aab4b89d2ac4e852a0492a760a2849555a0c5295663578262929e5569509598a324c49792a745b8894655ea50794e8972b27955ab5a70b))
(br 154
(br 125
(k 7 11 0x7a97327092a5e666992f2c42bd730593c2c24e7e1425ccbcb1968429e33f172971724595ecf99c644a8af508578f169a556222d051467515e44a5572146459c4a12c55b150af2c5ea2bd4228f195c8ff0854568e4567e2e5ff4315e585413c5732d448ab0d350abc44a32b92c29ea32b13686322a7895a7f2bd9f1b)
(br 133
(k 7 11 0x2e559246b1142cd09d588835cc144a9150db23589234560b1b04ab0d5625a55a548715699b35055ca5c9694218e5e284ab5887aaad190de48d193691931a859a1621d45d18c6d50d35151432382abc1dc6d4a9055b905142955784ba84955686324a46c55c9e628aa5442ab562d3)
(k 6 11 0x66c6419a2260a835c90561878a0a892622c6331515a41563233fc6c46d235c91a2361d646b9418f1038ce4853c63689078cc5198dc549692d8fc8d56a320a23e8ca15424fc95588a12c55ad3)))
(br 127
(k 6 9 0xf10ad2e4f266c6423278ab478ae4ab31829696789e42854b0520a7f61c6c14b058c91a2b5921e2b92d85cd4478c66461e4569d47111d7e8f18ca2556a3)
(k 7 12 0x5ca84c908d2845b1bd235cc14ab4cc14cc35585658666aac61c15729720a569154c498a2b594155614a9d22aab58b4c2c5024142b546c925d3a146c9187058d89748c4594609da9c9d2f055c8a324625d2624e7e9d42f8823e98d46ad24a25505468cf1533cc164e146632a649ebf057eae5e307))))
(br 74
(br 144
(br 133
(k 7 13 0x1233246995e2acd3156699772b3ee9a212ab4b89d2acff918939a657aacff8a847d56971febb2468291e2247755abd4b491762ad2e15e8f20a69c6c4b869d3c7757aad4a1a657aae2b25156508b12ad6a46c8d9a61dd5eab09369976ff9185ad3c43a7423d4f7b8891dd5eab0bb69bfdf62ecaf0995a95623d6257bdc8dc7c5a9a68d91b5dbfe5a2644bab447ac48d9397b89c9dda64baad9331)
(br 127
(k 7 12 0x33c7b10544d233d9312d59ebb16ac307dc6e622ee46b126e1e33f48ccf07da056a2ade25098e7a06938b0c3bac439976992844c976f1989057acd4325864edee41467cac84931a8aaf235d82ad9e91cf4f50b12656a6489978cc6369b0f64c4978733da64ab5a87b264a514a3daac8a9e29356844cf6990c244d1b33a957644c91a2a52d249194b3d0da56821d6abb4d9133bcc562d3)
(br 125
(k 7 10 0x1ef5f22b3f4bc7ba365db3c8a99e2b5159892333d157a9c415f159d95f618af918f597c9c44c78c55264556224c569ec3ea627aac646112c922a9ea627aad4b16187b2629e9eac32ec4cabc8887b506268dab59e7f15a1fcaf589253d65ed3)
(k 7 11 0x44943586635f15f9fb0c0ff619f95f231056985a98cd32268895a445633b438c93c4649e2829a6b1498a53d49da4b1127e34ea7092761ed6215f64cd6a64d43d962d39fc4d562d44492e326870915625cab9fc4c2964a46deb05618f123695842ad52b7ac1454c6930e6e968a5a0c4d9ef7))))
(br 127
(k 7 11 0x6795c78a122adfa7719e264cf24cc3919fc1e255bf6273f04c496c1d1af11422830552bf6260679cc143f8f628527090f62a2a0a34b1338a6a84858f6991053dac44c8f546b3cff2d91aec2c4e65195685855bf626f720e18d4a67837a5a9933d6a20e67d45921fb078284ccc48913651c1ccf7894133c9911a28d9ef10ce39962619b5571b)
(br 133
(k 7 11 0x97649a6ad0a9a6e7f93837a4c8f7b87f69ac41fe6e26ec34b89709734ea7311631547ad4528499fe6e4c5152d4b147aec2d505478933f9ee0a1589fc58a3d76414c34bae40712192d072732225c90cdf334b89322649a3dee54c8ad3c52a2a8f0de4bc7da6ab)
(k 7 11 0x49c619fc91d7d3f4bc99a364464ecf2be9f8d397c249f88f4fd564149f946ab61bf4498fd0fd988fd1fb479fc4d0913b82c7d5606778aaca30ab2d66a92c4d9ef70f74da460a1324f1afa467f1bd262366f1333f6524a56a414fd5ca5d860499fc3fa8d92ad07f49ae419c4091a7f51ad448d728d851a349b78aed9f07))))
(br 127
(br 86
(k 6 8 0xa514b192264cad48a9324551b237135bbc45b9314fc89c5632c911527e9315f15ca2a58cbec1456e2532f25228cfc8aced264bca59f6899ed321bc510de99194a08a27d1e54ad3)
(br 90
(k 7 13 0xa3294991869b2dcd30cf3f8a54d9a6a1078d358667932af8999a8c344d6e29499698a508d94536c30d38ea65433114e4e89f9a6694485394689648a128d0561863194810cd2c86330d0aa1528a72845da72a510234a8c3c636c367c646788db0d3627f371874b0a5a5c6d6e0c640a94c30a39db3e321318ea65a6f5)
(k 7 11 0x46d36a13d4535051e2cf8dc641ec4d51966a4ccf508a10969649344d422826329a5bd9e9fd4d07190b0c4d428c8b0a724ccedead352aec7a88cb24416324e53156dead34e91b4148c9611334b7ab4d4ab7)))
(k 7 10 0xd33c67eb70a15a94ac31a627a7acec44676ad438f110969cbd261ea3c632b56789d1424da14972268cbc482a32a561bdc2323fcfc454fe93568569c4d327e9892621c24edb4d2373152c665e2a71914abb1057a93b10231a5a999613c6872f8cad59efb))))))))))
(br 141
(br 89
(br 133
(br 119
(br 100
(k 7 11 0x435253d4b08cd2c5ea851ea868b1aaab4589311eaf72553213558bd50b6921a5664a9883d96e379564fa156223298a7c4fab486a62997b839a443d96e378734fa159b531254891616290c949c8a1b0bd50a3dd214c890bdc42ac55a61)
(k 7 11 0x26466d845899af505293f53668b113a4fb357b1904965b211ea96a55321bc37975621eca521c39a7d9a5ca84439193d53e254872629f5e95a3d415e6e9503990f4b4be62bd4cad42b48ca15ee2aa4594ab75c85296221e8621c6f54a14aa8ca449554b52a9922a4e9220de8b3086f42ab58eab))
(br 134
(br 105
(k 6 8 0x17d5ab11113d90f2f15658858d4c8f9dd6e9d09120a9d13ab15b85acbc3eac468c150a2c55a9f1ea52d05b0aa20fe4fa5eb5989210b13795e4fd4c379564f9855a95)
(k 7 12 0x122a91629d13a1d5725ea7c4a93a2bc7f1cc5ece4589a2854f932136b115342972951729d0af22c732ec8568a64df0509d688ce4dd17172f74f82162268d6490c65058faac0fe9b27c378fe9542890a6490a22950953f8a89cd3e7129697cc57a27c7b5c8951114c65e995dad4585025889990845a645ba4452d3331b48b116a56a7c90a64a9099418e292a444fa421fe6295a99391364fab490a64c2c9))
(br 144
(br 146
(k 6 9 0xc913ea7c641bcab3687734507050651dcd141c3c34c588c2652854a10aa52a442a85a2b721e6490f688559a71f2965655368c3d8e9914155931648956985eabc64a661ead)
(k 7 10 0x32425a9929556698565335b82b442744e556a512f4cceea114f4bcae999c45289daa70f47c5094b4f42a0edb191a21071934d4a28465324a7a5f234650a2d45296ad33242d5a64bd76a125ad14c8bb48ca7a32ab2d4c90fe44b4d5a48cd31a65dcb52b31))
(br 139
(br 152
(k 6 10 0x2c5a225e992c57666a845597a4f93256ad44a9622bd9b2d0915892a66b24528d12b42b4d19baa69f24b4f588ad2142b6b2a79852a214a79865ed3)
(k 7 10 0x4b42dc409be730516282a5a09587cd612f520a192ad15669a0a64d3d62162ab06558b4cc929e254b94894f408e305b084cb4ccd6885899a2c4cd96a844892a66b24a787327d4f5892ad30ee5c942194c92852a286730a9acd3d630f2862649519aa11a8d13d6a62bc9cd4ca7b4d433bc16a325))
(br 154
(br 143
(k 6 12 0xb6c644d95a7a9fa1ea568fd5caacb52850e15a68aaca132468b4cf558d64265425a8b5324de2f4991ea9569cbc284d1a0841db6321a2ab3256e7eb34b6ab2c08b6c650a5059b05)
(br 152
(k 6 11 0xa1254b11593345e9fcacb4cc22dd729f19aaf0c92ac132a12d4ab30cdd6f4f864a655ef70b9a684f93a4ab4d7a32430b4d332f)
(br 140
(k 6 9 0x9d156ad15a42a844f8a11be5e4ce1e7113e579ee1424eb361e8320a5893e578af7b8b1043a850acd87c94176a1588b1688d15b8d11564fa14ad30cdc2760a4153e87a5eb9)
(k 7 10 0x15f05192f7068a64b7418614ac3c2c495698d13d5378287ac14accdc4de0a7f15a415a27aab2d31a21c4f52b5563442ad0acd50bdd3e2b499579531625a5a3430a17b8ad588f72a7057a8b91c431976a115682b46b35115715955d4ec24d85ea14b76888756d061f25))))
(br 169
(br 104
(k 6 10 0x378a134e9aa517241d5420e62f50fe2850a2ad532513e4c92d50bdc57873274854f88ca961e2952550841c6498a5b1f3d421e915bc9556cd13b92a5a0a51d4f72509f92a168305)
(k 7 9 0xa52644c519495624ab4c4c4e22664a4ab248c8cd2a43d4de95928989c52525a98a563eab25a8385559a82a0c5b89f55ae63252cb10b53255ea785ba0c254ceab8fb36622acc903f699564fac5050af27d9243c9f55b364abd))
(k 6 11 0x4b43f9765490a285ee6684fd1d4f4dc3f87f4fd0e0b2544449497c16a229f331732f06f1fe9f3baa93b2774f14269cbe9b1913a4f87f3344f932f729a4ccbd425594f4bda731)))))))
(br 119
(br 85
(br 123
(k 6 8 0x2140957ecb4e69f099215060dafd12339214f6c729621d0a2665a31d53230ad4894b458ad3f448d4d4f3d8b5222912153ecf)
(br 126
(k 6 10 0x85152449424ee3288972224852b67a87282678d3172429528b9d8a123e2ba449d282a9a9c4c1228b9ce5a2632d34c54a5ac7a989ecb4d34f8732b4852a68295)
(k 7 12 0x1194849ea427b27a90c7431d0ab1042c85136794b0b7264ad898992b52a730c91ae7a4d531899a685a99374c45696a34d0f42cf62f091224e95a9c8992b49da467b54e9633c69c4c874289d21562029d2335878ad69d4ca98f6275633b116cfac887a5454e7243cd342cf42686b1bd2c69ac62e22c912644c8c733d0b1d2c5530d)))
(br 100
(br 126
(k 6 10 0x66d84e32510a040b3e827d549294bc3dcec1cc655b93f5305b3e838d54ea32b3d23190f74f8cfa8a82ad276153534ee267ba5e45c4fd4d9aa1)
(k 7 12 0x2b43d41ea8ea64ad9ea1e468b8cd2c56f0f15a2c50a66842cf439a7cad99a4288569a967b9793d3d4328a989131a567a54c637aa14b0a7aad8b891035d4ce6855b842a843f90aad67c249793e27ea62a59e48c4ab3e42255624e49789f2b2a5cbe736112f27e973125e91c85320659e873a9a449091648aa56f0d))
(br 105
(k 7 10 0xfd2ecb126a4c52a0cebb849ea9910a5d8bb4648cbf50d33af406b1fcaf3daf61b2304acc6122554a0d67b27a98896cf4f6955e8988a386994a158c5c4edfa28d6225f093d53225efd434329333d0854d933115ea1c9e95a8c9554661a262957e84f4ad8b895a9c2451861568a338c356a9f)
(br 90
(k 6 8 0x21a6537a6421a9937af45c84365e39a657a8712345d022159a43488a643de1a715ea7c27a98a162223220696a3131a5a645190ead84897aa6a312a4f8875688b4ccdc54c8e1acf)
(k 7 11 0xc70bd869eb2314a58858c353d5ec5c29512869eab719a638853dccd2f64654c38af53e2a48b28c7ecec488e65352951d4c48af56f1923221e992c62e22efd0f53dcf643946b10f742a7d9a25e43d193d93efd2dd7252c4399a1d52f15b358cc259ea1)))))
(br 123
(br 85
(br 103
(k 6 9 0xa913a495528cc844ea32215530d163928acc960a152f1868509de2604d78c35134c85052238c95317e81cce250a7428a142ba455b35)
(br 79
(k 5 8 0x4850d24a12331a15ea0e35386cd519262232989c4952e6a6fd)
(k 7 11 0x4349c9524151942cd478905429053888529cb926a989c632504869ea995489520c2847e7720a8c99c244e24495a4d5424a95dfb5328221c6744e6a4f450c95fa3d4a11ea9518e9915a15a67869c41c55a1c4a726b1342c648c9ea648ee4658e3d532a91064a9192e4ee15b134ac335423352a5ccf4389731933bf6a615a1e266d8cce5049954c96470f)))
(br 103
(br 100
(k 5 9 0x464a188b54a332b1528cc84878438fd3dcf4438f6ad89a628ccd42d49554878cdc4cc3e6b0d)
(br 90
(k 6 8 0x21af1105958f190d0c2154b336264dd0f26e43ce2f186cd41ed1243a962da712e5e266c644666a264a31fc8b9585466b0f08545cde1aa9)
(k 7 12 0x9510a2635338d0c86a6c24a7b4e94b1913335172464408f7354e868a154a5b10f2530515a544f67894147505429fc1ec851c60a9b0eaa915b19958f1123a19054da14428eaa9909470f74b10f3707b29691c94564c73742c14408c344d0e5651d3195a4c91919b252961fcaf24485336a7133dc3e6aa1)))
(br 97
(k 7 13 0xce439294e6a70f10d2da7c4344e63353878f12d6227b20a294958793e2525160b3550992fd0c92d66a1fc4d56a6493720e331f1e26490d5a9429f0f63fa464d6ee2d44f66aa143c3ee224b4113a5293f190632961e53cfe2953e29535434d12dbc498a327a87b86ad47eb269a14b1913e4ac357a4f52126e97c3441942284ee344a13c67b3524629c7f878fd26b1f12a7f2822849e9f41d4e0a85)
(k 7 14 0x4c4a946418e1f350a964c344666a32519868c97e8325fb2b43519879ec4da6a324bd8ca5e0992f66b253d61e4650f1ea3d61f3543c8c346461facd04298c7b8288513a7b8c80aa7b5297142c643999a4f50b05a993513a1f50b1991b450608582882d4dfacd0a99364bd5348cc685829fad15089aaa221632711e2434e2b911942b356a15382d0c18e7a7aa1b3515a42c64a9bf5929f))))
(br 131
(br 103
(br 134
(k 5 7 0xa31529524a4ab244e96a13a85aca7a15937d441be7aa94abc453d4754e7305)
(k 7 10 0x21442a047124a4ab24b5092c4d422860ad12261eca94a84a9fc94a82a95a8951594c52a7f648cd2e452edb2507ba5929504de95788689c49b042a84b9a0ade0a2548999a1ecb55452b291361427b5bc161f2b0a94a96e2a646254a59c49eaa56a2a27ec948aaa2956493103fb44a9a5c9492b343d81ee975192a629578896a72b91513f52b3d0a13da462856e2453d7ec960b17))
(br 91
(k 7 13 0x2c4713441a27f5293ab90a368a2621c549fd72a1086c7c295a27f13f45cf6a1a590522f250feb92d94f47c8b1fcdef109f152a30a9508388fa32d2d227f92b2422cde21a415a2a34f9130750d252bc4c9a98f1324a19da8ca3868a1a6327f6b10b53a6a763c62eb10a5286822e4bd4f868a1a7d29563053fa0c9583f9844396282ae50d9d94d2652922c4a6262449d589fea70f)
(br 97
(k 6 9 0x7e95221e66a3a0c7e895549366f27c5a9922c6321c48582c7c41858cccce12b3316282c7cde2a454c350f0f)
(br 79
(k 7 12 0x4b4f141496a0a4b4f74b50c9b13f928a116c6f5c8af4343ecfd07191721d4d12f4cd4191952ccd5a94d2652978883286951325ec959226c1f64b1919a20c669bc9e464fd57c7c2e5426487110a38d64389f4de50438af5067f82d4c4145aa0a245921727b78d44fe414c93c5fb170d149499ae6325450d21ab92f4ff23)
(k 7 12 0x2d4cd2f4c92e451972294a128d631914228d92418b987bf4648c9a0919146c958aa4a88c9548832e6330d15e3f8de20b191bda20fe37ac45cc646486f58aa61b230829e2fd578246bb3da54b50d1518b91727b4abc4349513dc14bd0bb91868d460a494a8ae5e2b1162508635189eaa2b14ab24ff17)))))
(br 135
(br 91
(br 169
(br 122
(k 6 7 0x999799b39242265621569166c94294a93596266a0c284d1978a90baa12664224450a15622459aa7)
(k 7 10 0xa51a2852a52f0fe5044c9433539841a449aa84d14294154c4c4492507332aac8fa0d22cd0a14e9135688966894a6b13334ea055c4d1219f1350cf49097a14f139ac6435a2658c350b09034aa50a21a4d5a28513a4c8d325232194a192a96424643290b0d22f255893f4f421557410a53fcec52ca62614a8911944a745c822cd6324d64a135295566768a459af1))
(br 151
(k 6 11 0x358a153cac50cd4aa9139ab4442829d125c889a15433d1224e90b199ac244f5425c8a0aa29ea15a30526a42a0b0d21a688d1a8832a44a13454ef5)
(br 139
(k 6 10 0xf10bd33512488f14e87a97487508495e29d29467a86ca7b1e250a429e99b1d056bc64a172912761a20c9ea9deab1)
(k 7 11 0x3c4a514b05122226734490a414cd3a9138eaac11327aacf148905172f14e91312542c149abc5427b2822a49aa850e2a4a1484429ea52ac69a27490a96520a139c7c689124e9fe0ac31fa3460a2ab1d899752265899b558c8d12b489cf5652950590905554c32c44f542449a256c4c2449d6689d5cc666a4d49ec849ea9dea22c912a453a0a8515af110578ae442b3e1b3b))))
(br 103
(br 126
(k 7 13 0x11727a68d4c45895429192559a1dd523341233d39a548907b48ae450522ad9a84ad462e13a2833548c4d0568aac8c8ad2a4990e215e4cd4cca9192b242567a12b3d4d4f6187351433dc5c274a5828529952a2449566d4e4a33632f1)
(k 7 13 0x226a125686a6c0413daa631c4d4286838c34a14c83da5e082a124499a9c4d5b350879ac64344a121a4112a494d1a18950639ea866a4d9b50b0516a4a8a713582a3aa10d24d4f695095a1861a866a27f3d0d321549372513a4748ec8461d65530d07b1a4a5909592960ad14289b0e22a73d4ad2a4f5a2a924a9a9367b0a99e93d92c7532f1))
(br 97
(br 126
(k 7 12 0x464295e229475548bd1d5251a3353886113cf13d87f4287d34453a4478a7492a829aa84bb131221e29d245720df1f25ea750842a85a30517a5497227a8510b3550a1c54d358f8a11cc859e941133378ff539282e8e6ab06fbba5e45a865695)
(k 7 11 0xf147d190898835899c4ed165f0e229632255526f24a4fe32868a17aa1e661521ec8b9d97c8c9526f1368ca6a878f92f2227113b3790ea9538a9c650d2545a9621623f18d2a2550ef509b3689541c140d152cee261956213b0d3460a43bc4fe85))
(br 85
(br 139
(k 6 8 0x1612850ab11a229e4a2c61a49686710b1265eaa90cd4f4f65643c4ba4f4a7399ed1d92bf458a4a2161ad3)
(br 145
(k 5 6 0x26aa18b934552f115b4d9a6214b154c3466925162954d8909629954939485a6f5)
(br 169
(br 55
(k 6 10 0x254a14298c5690b1912523e9539a6c494d12e60a898b931d2a13d39a559afd18e1a2f54c8689723c52a457eaa4494f54c912414b1428731fa852a52ad3)
(k 7 11 0x20cad89d19a91254832649ebc63e67132770f5465061c46b15a1c4a1429324f3b8ad16268a64428e3190a54299a9b1924caa4428e24ab4c2e4cd08a95398b9254bafd33ddc42932162856984a8d17895266bf42a5a29907127a955e88c9159a85338f5048962f542c94929c43da558e3f))
(k 5 9 0x1558ea6afd1367e9a6416824d50558c7c78c648f94e8e9622a48590bd4788d3428852c5530d))))
(br 61
(br 139
(k 6 10 0x494f5344b92f449542495e2b10952f492942b13fd0c789425e8a1aed33351427881957668a0c66a8466bc64afd053e0ab14a8589fc5293258aee4ad3)
(k 7 11 0x1353f44d67a5cc4c52935295e31912130bd45d9e2309730d13fa8a6a545a253d43345357884f52a25576d31e335868649fc5d8bb4c993352421a35b9c84aa6576d37ac8c7aa1a2f4d17e8f5435a615ec91ea132d120b0d42b4cd628519142fd09586b4d76223190c9099296569aa867a8c89968bf54f2f))
(br 67
(k 7 10 0x2ec3f632265ea176b534e1a630f156869aed32474b1151569514cc3456932f531c5c829428c8b1868b17a93d13654c3469869c8576f54c864bc55a5051d7ecec265621725daa5e234cbd1e2ad08eaa576998689cb2426b214c962bb04f577214cb4deb23)
(k 7 11 0x1fca74746695a3350aa51ea0ca20dea7f4a8d3508911224a9fd5ab116a698d3978699ae3a2ecd358a643252a434f5588952c55a2f47aac4632b45d9511634d31a666a254b116256932f55489929c9512b0d495a614a9527aa8cbc8ec95fa20a3454a5ea14549a282a64215622ec5da6ca94cc345884e5a2d34cbd6466f)))))))
(br 126
(k 7 12 0x5e99269cfc2f90e2b94e44aa60de2b8ce4153539d4e3eab069ab6ca56ca7448be414a13c4d33f820de27fa9878d4e3eb708cced06558ab1e2b91569da0aa1b289d2662fa2c7f2ea3ec31352828ecdd3f55856cdc569133f64b3c508ad0a137cf5196487b4ac56cd41ed5a8caf428d0a10a993db45a72f)
(br 130
(br 91
(k 7 11 0x9a9eca08ff3707b398d18a8893459a28eada149ebc61b1f0ce37844cd50d07b42b45a72f1565dcf6619199d8ab222890caa0c95190f6d113a4c9a234d630d42891504b0ae48ca84a0b462a0c9b09a2a0a259a1fd474ede33f)
(k 7 11 0x3f9a70d08969a333f1129e9a2868719a9a626a714644ed0ad39faac4651f23e16c5292a4ea0e7e7f42b0c8c89fcf50d2a2aaa6a9ea1a29499689eda72f12a26a4fe3268d2d4627a68d0c68942208910fea136cd50acf))
(k 7 12 0x30cab19210f3f61956a9156d324a8a93a1a33b4282b6aaaccee3eb7031cd59e30c2b54b4de6acf5a838842b3d5b356484c95a264ad67cd5560b9284ada0aac0e2918694222d5ac95b8bd30cab26a9b8aaa6a7122a9a96aada3b3c5ecbe320bd2666a86cbda709))))))))
(br 97
(br 104
(br 81
(k 7 10 0x34c9faaccf25ef119e34e7e78c1482a46f713b8282360a9f08582b3e470714a4a895295720ca50a543fa9652295562a30520aa11569d226a52528294f4fd56952b84ecd48545434cbea57884a68e8f25282a7e0efb)
(br 91
(br 130
(k 7 10 0x20e449d48d29c46936b10891ecce4549bcace61073f08327e7b2e87a975126722a839cd0a455074fd76a10ce27c89698539066729a85b4d2220c2e61e4f09b20e1e6f0de41a7c78a25163c52b1131309fa5a0cfea5)
(k 7 11 0x2329aa2aa926a9d8ff3d69aa11122143a841d350aff0ea92c2d4234d0f52c842248334c8d548f134c8952841bfc20dfed31fe4ecbabb50c4c539152167f84f9d8c685113b8890d4e82496b275509e426ca587852c3d1a1cd3743c4fc41c1e76a6aed42235a6b1))
(br 71
(br 88
(k 6 8 0xab4bc50957152941fc7382bfc50d762153952c3c3f87f1ccf62144a9fe2a2727f52bec5d84e94a838c85da0e0a20a7320abb7d93b415434661f07)
(k 7 12 0x6f5ca7469a9c53a8417ad343c5dbee5e79087a9d3a07f9f6d342d76752154234c69c2c41a730f52c84449a655889538459f467a1675234a708b2ecea46aad7222c46a9c468e6bb508d314ec70823b8d320c9e7f06f20d1642c9169a7c8952c149b9074dc3d91a4f94a83829392ed56286bb157390f542e72a514a5dc1e1e2e45cb3cc70c7529fc3f53555aedf61566d0ff5d9ed1522a244619ca95a695))
(br 66
(br 83
(k 7 10 0xf102894a838c8f778bfc48dee21b234fe1f3b1232961ebd1e23c4fd87b3c7f99e234d3288711fe7f14248bf49aa3452b4ede33c4fbdc9199f0f2464d4b6ffa188908d3dcfc3893646b3c234d363a96b305)
(br 79
(k 7 10 0x3c4d344817dfe83d35425d2465060e3c69af70a17db3c2349ba4af123292a84318f1505193aa0dee34d0711a6997c28483370d34d943250fe52dee8382a9433c89112839bc83828679e4837d8951e492c15a6bd)
(k 7 10 0x5f69a0a8309541aa418dfe9fa8410f1bcba6323542106f720b0b13b33dee82a354a1eeff14b0f2341bca267a8427877224ba3fdee24a5d10d494def767bc5528b1761d4cf548a11fe8310b33e47051e21fe6e43c67a864a1fc8ca0aff41bdd4a9b)))
(k 7 12 0x788f154a2c929525e92a234bd82a7c19e8d55867a354e1367520e4d59e8d548754149faad4213f33d571319ef74e8ab1524153f071053c64a0f3558c8ab27e7e3ecf19ab3ce2fd08d539361fc8b52833e1e1fdf7434a87b91aa528450aee0e0754883c60acf2ed1aab29c4694e1744d5ff055da8433d563992f27f1378a744c55621e7faace629ca0aae2a1fe87a84879feab5da55fa7b)))))
(br 134
(br 84
(k 7 14 0x1f66493b789615456af710f324b54dac464a54445f65595119e91a1eab222a8bec4d912d3288a7468908cfa8bdc872c448ccf90a2218c8aa0e872ad62955a8fb163151ee891ee58c1e321f4a70a787c8c89c5443c1c2acba890ba26d0e26deecf78a143b9ea8a91321d1243cb183adc3c5f63eca3a9e97bc62a2ae4613f43bec4fc8e0e2d4ab3c59ea3)
(br 81
(k 7 10 0x3892ac941497bc497b4c2f93e6788ca249f33d56f709f33e47070f193a9e34cbb1fc4494e4a95e7e0e24687d3fcfe4623361445511125652a572322d48da8c1c41c89478b53b8b94fbc68e16b4d1d4214b5a6898ad4b93abc65efb)
(br 91
(k 5 10 0x9a5122471113055a9629b0f190a264388923478ae60a9d242244279e248c1e0a9f)
(br 71
(k 7 11 0x9512a9109548aac82873245f66990f3ed4e0d344a1489a0a9155af478891828c77d844a32fb3c4489e3055384aaec8292a8b55ae4485056392a107053ecd35e90f25efb2168cc1482bc5729d1a64e8891c4225564e8d34f9060a2047726c9d1a69f4387122cbb1fc98b4c33c6d388c3594aad418e3fbec3f89b1fe9b0f3d88cc2c4668efb8a863c643398e6f2722ee8efb43e0eb1)
(br 66
(k 7 10 0x20ac7254279054f92a712046793ef11364a84ab3ce244aac4148334d3e06f38bec83538ac9ec4d94434eb28955af43dd3e0fe4fbdc41ce2874d8d313e3fa1e9b1a64d9122ec7f34cc238d652ab511a1f53a0dad3043d575963a354e2acfb2628aab2d310f34d0e43d2742c7f10ed3acad49fa1629da634c833ec152ab1)
(k 6 9 0x3c4b52550510521c955aa6c78a0a5e96a9f16a4e89d2ed36b114e11b052ad7231cab26c4891b055881cc7fa8bed2a47c9b2556a1768d23293a744a93a5aa6e0e7b))))))
(br 144
(br 122
(k 7 11 0x48c1434fa6d0aa51319689512b2d698ab2629fa0e322b651a8529152ab918699073f48c4fec242a72a582bfc494834d87f4796e08342a7441a945da84284b542a545892a508875a8a720d6ea99f8a1a7a9591c3c29dfe4fd2312aff2b8bb12b311059ca951e29491a1c91aac639234ac150afb)
(br 140
(k 7 11 0x50a144fad43fd371f6285fe2a4bea742c8c5a8c74e8bd18e9d3e8b5509ec5197a2a4ea82855b1c3ea7c4fa845594ebd2caa942855a14a32f4a95aa244e8fb5e8a11567da268f5ab3c2268b2a56e18ea72cb132263ecff9e9e50a3fc7fc4d462143fcf72870542a2d4234c833c444c837fa0ab7226a32763c441c2c7894e27d06ff07f4fbee9a5e87dc953729c1fd3e8382a14faa5)
(br 146
(k 6 11 0x3c43c69a528a167c3c0952849b3dd3450a961e156950e24d952a167bec4e9421f6411dc9b4a85893a7d0da952867e34cb721e9b1469516ea152829536a167c1434d05528952845588582a94ef0b)
(br 152
(k 6 9 0x3c44f98e8510abd1a634df678a9452c9a8a2f17fa165ead414a9b7fa1616ea511eb509b2ddfe48e16854fa8448d2d34dfe176d328c3f936857d92323e1695)
(k 7 11 0x559f678a143ecab1e50abd13644d461fe7d8ab20626a354ad44d855a8d520a955d050f21eb734dfe146a9146d37da9428cb723a849756a5290921e7d8837fa6cb71137b9f60a255a252322653b3dfea942a8423c4da161e09b2a50b0f294548a967c4dee2d4c948c96aac54b4c69a3c3f8632accf548792d4c94da15fe0a53f8a569a3c535fe48ca52ba8c0f29b3d912918b52a4a167a15f695)))))
(br 149
(br 74
(br 131
(k 6 8 0x4b45a99341272216830509f398575184a4e246a3d7626d9efb142152a1428cf388278de7116a854d839bf51f0f)
(br 125
(k 7 12 0x3fd34891faa50aca865288c54cf087942a721e7f9fcf61ee7e0fe8f222a0a8d4a4a5118a8889fd9f7521e7fa7e4488f0fe30a8d4a494f58a87f67a62571621a67e8fd34d428f1ea719492f3fc94cfccfa8a22252fd44442bfc538fd5dcbe626d)
(k 7 12 0x17ab5324ab25ed324e69c144bda6fd25a8287516b2933d0520a8507b1b60afda58848a57ed052d0a3214fda087ecc65b3320a4c65a6d55bfc7e91e2147f094aed3936a3ca19fa7b9f89c8d35da3c8891144a140b955942737e9ea3247ea84558f250d2c6496a88a15393693550c50bf5767ba680f7431fc9b82a159f0f)))
(br 94
(k 7 10 0x2749b29ccf0f2a50a727c47ac5f6244b182853bec42a2b058c9f43ed059b8464f30f538a90f27f09d47b4e268907d9567b9f905678fb41482b3c82c1e4a3ee627114e1fb0f41c52a2a67a0e6f828588733ca3df622682a2d56b9)
(br 84
(k 6 11 0x879fb4d33c678a1225562d4f133cfe2e4979e31513d78a2487c1d171314e4d956b115627ea12d4f1294cf08c9e25f4482fad4a55caadfe8393f02fd1de315125a38b994c1df6a3)
(k 7 10 0xfb33c21475a595623c857d8fb839e429da63f83fa24ad9723fa95fe2e48b83c1433ce23e9123ec5aaad72a3112538890f69794624a6d82a9d3a1127b112851a67da8c3fe327ac154a0fafb3d4518855391f052ad6214f0f16251bec8a94a3f48d83c1572c7))))
(br 154
(br 84
(k 7 12 0xfb1e2fd21ef5021d424dc3e4a8c87b963197a88cbfd47230a3b0842a4451ae63315020c4ca6bde322168744d6e0789d4ab8cbfc1192faadff1315678bed46890105f622deea192878ae5fa1fea10717fc6546cf)
(br 94
(k 6 10 0x2267baacfb2c49199f051025887db3ce3190fb2d59e26c2c60a215f73d4c4f695105b08cf3ec83116ab47ae43ed0e1571589871829090ab48c643ee264acc50a89)
(k 7 12 0x22451a54448cf286898c8ab0da44c14810e3317aa7410a38cc52ab509522c7d86d69ad51e4156e21c7aa550512a3d60aff1a6fb143918633f66267bdd0aa113d46467a32fb1193aa2d1e113055b8b50711d686ab112fb51ae444838a152a0da8aa554e1595589b829c44acc42ace319262f508555a253a43d0504794e5f4289d38c641ed0af52629e87b7aa556246458c3c4e91a41c148296251bed72c7)))
(br 159
(br 84
(k 7 12 0x4649ea242840da5b43a9ccf92a14438b15bbd40ab92d8442cf5e28c919283252561efd0859e828547297a82154e2d572a344c838cbfc338fe2e9154950e4a8a8a72918a110e77a0c94f51560b6a743c650a2d492aac4aca546fb19244e3212a5b2ec8992a8b878a3a1c51e52a37d85dd851f10b132543d4955dac50707)
(br 94
(k 7 11 0x43c1c64b0521e106b982892bec9ca4b0538d0c2260a4953127a98a4a8f1c5f607141c145dbee0f2720a43c98becab4a88341d0f08f21d8e274cefb5cbf410a95828ff3f6621627d09f829c64ad314e2744493aa73d84ea0c82ce4bb29aaa9132c6c315478a71068994e8913e539f50a44c7908f4eac48989d58c94b507b33ea29cc14e319)
(k 7 10 0xa346a9c416324651210a7928c7ac154e9d069a1512464f582892a0546a50711fe17e0a7d2863ecff3ea063250c4191540c65eab11071624ea0e322961e20c41c1e0a13a8711e43ac44f8b30528df6b911a3ed057e9a61b4bb1fc83c9c41e1e2e5f6fd1fa3fcfd989ead3ac9050ee3ee0f27058cf4f582b4c699417dbf4fa3ec2ec7f7dc452322a42bfe8695)))
(br 94
(k 7 12 0x2e4224b95294e4d90f3ed2a274b92267d8bb92a62957e89b839ec4d8b14e905136fb246528b183c64fa42489c4453a27190f289cc51220f0534c67a0f2516a7d9a7314aa1443e0e7d87dcbc83ac47da0e95a69194951320a7d895929138ca447d9a73120e989078cac53a8f12d20f297d907829053ec82c1e4a1f67b9ec7fc8c8296acf13e42952414b19cc1e3216a2c49569bfc5ac1c254ea92bee6271)
(k 7 11 0x3d441c6420e330523298bf4324d398851b4dea0a742d342a50a838c8f527241c660aff0f5589724a88529cb9254a944a461ec0df193d54e851ea8f52c3c7b962494b92327a973712a44e4853da56ea0814e9725884f2152a7b0a942a25064a4f51514acf5250fda79ff3136bec7da32829059292a2556220a8d0a540c65275c87128c9b1624aa0d5307))))))))
(br 105
(br 91
(br 104
(br 82
(k 6 9 0x4bd21415eb0f0fe3d50a23c6b105429eeb615242cf5052c50689bfc8b854c964211f258289f22e4fa0d630b)
(br 138
(k 5 7 0x58905106b142a7c1e55a3fc6b54a0a8f0834f91354a249787327c3ea0d622b72f106b17fa26a1)
(k 7 10 0x569628523c2164a7aa84911ea56bfc44cee284993f90520a5d4351e23a2ea8482a34b141891284429eaff0f150923133dcfc9fa5e08f92ab49a9ea8d09f979252649f58a16162348512242d6c4c9628328a42c4dff3120a7a90510690cc482bd5fe4dcf524282939869eb5b10b318589fa5e7fd147ecd44cc162689)))
(br 94
(k 7 11 0x11398a7447a942451547c341059fa4632275158692f3fe627124a27cf62329f8a92142d19529f444d1e24a8992544cf28f226913d8ff42c90c4d4aad21a9889ed052f1ccab11735c2e6e4c5192321ad5b8687356c8b9ae630b414e213e4854b1913e214a527dff314350621b5b4547fa5f31262289614454182897cc5217fcfe2689)
(k 7 11 0x7144c89a3ca322e82946b121692a26ad0e21c444d6d3185a269d0a12266a9092112144cc429643193d506163313d47ac86b60a12b563312b62260a464ad58cd4445313c891829310fb1558c3414a838ca1a92a622b489adc86169f1197f93d4bc439332125290bfdea27a8cbfd0b088a435b85c341067fcfe42f544886c2c0b1504fb3f8c8b0c65eaff8a919090bfd0b8ca2420cad906ff90bd54aa9)))
(br 94
(br 79
(br 133
(k 7 12 0xa514ad10a79eca5455071907d11197a727126a9ca545466a9ca0cf64e5130d15a448e2418ad2652a344ad1c452a56a3311a25692a58842a9e939a4389212c55b451274aa447d23e59d2145e9f313d87d368ad3454b25)
(k 7 11 0x3da54589198aab4a0a32454853ca2458895085889e5122c458c45170fa3fc8c88cbcf70d10e4c5174a8d14c65efd10a369121f46d2265e1f4a51313ca0a892b84aa24a5085448ad2154b2f9983aab5190923a93ad10853e8b1a6a2b250e2163510e359929b44a879569a2a50ea12475888718ca268efb121449215688920aa568852b44b120c369c6322b4369c44c871418db6754662ff))
(br 85
(k 7 13 0x3d90a1ece29b26210d46539879c43ba1e10efd9f95f13119277317ebbcf61c49ebbc3d9314f6831342a24a0a160de8942884cf4d110a413da540f26f4487719c589bc47ca53fcce2c4de410df334a83d94b0f3fc571414aa26535626f48ab444889294b2a1a27f4744c4cef2b84a8e2bb1764553fa3c4c1c576ef3d83464a86c1454c86168f)
(br 87
(k 7 10 0x9992c5c4c43e92b254c890c9452a6263478a52249556c2c2449d7784883bb44fb4cc942b4893c962ef8b82266a2449d86864a3c9d9fc4e5e4c50d14f226628ca1a832424e90548921344ad4cc96167b)
(k 7 11 0x548f72f24a98a1b0b0833d83da472510b4acc4d14c8872643fd0b8aa3d522168f13244cef42d1e7b568439f421d320fe653da5485ab54abb0610f70d779194c41c5130d1114488acce329888986bbc3f509435de7b9782c4f6ef9192f2c45895c979622252b35262163314c95b210a58f8838c856c8438ac4294de9598d4c989a29e8892952a465314391558bbdfe9b))))
(br 99
(br 84
(k 7 10 0x2469da1cab08508552cbcab87bd4162639f9193d4464f543a2451a968e27c2c62aa78bbec528a54489f5689923e9f2ada21a3152b4b09124a52d4854aa37a8ab20c4fab42c4fa2245897d0a52a8e32ff095558b126489112ad4f84fc544864a8ca951f0b)
(br 88
(k 7 10 0xfa1ed2a1566d20a4961615e65256727b68a641068d86898a2a8d3888abfd2524621e2b0d3e88bbeda2a314e494e229427e326d3e84fa9c5188cc2d3e7d86898c550d086d449a45e7f054a8fb29c3e9177d9fe14b512a27d82a7da28504898e2e45c17e76ff518a3bec3cc5c92a653e0ee42c8c38ab677a4a428854a9ec42c5556ad)
(br 86
(k 7 11 0x9526c570ff5198c53895479bc9091e145214d9461052a7b1124843fa54f6992461462552153bee2e4849512a8f858950ff2112aa37fa9426a68a8c8aa568e484429e493a2a4ca56161e49097c68a42712663a87b4ca55fe18c5b11a445213ca945f0f27b8ba7c08ebfd0b688ef86d2cf24d4ef518792162967289908850de9108537939214f64122b332652aab)
(k 7 13 0x518f5468988fa7b4e8a344b2490851cc5124a8fb1253dc2da29911e3d9de12a255a3177d890a2490a3c9585a9407b82b45321323d946d121686868a6b317e9ea890ff51ce482c9c43512854e84c90aef29c3c90e9087fbbd4689528989b51504c62b337fa8c42cee3384e5a31f21725217313da641128abd53164a152aab))))
(br 93
(br 82
(k 7 11 0x3ecfd12387a5e25b3d0ce96cc5fe858632ac7f1ed5a21c7b21642e621fe7b9ea64162633f87f3dab62e1fcab95a5425412a58506ff90bd532a90a10653da54ad8b8ad0f69555890a844ca54256629090af512a90ab5feef)
(br 88
(k 7 11 0x7f956ef216455fed15086311720886a630b419ec3bceeab032c947dcc62e1dd0527e1b62e6586a1d2a850da54890cf5252167fcc422eff98909779ed2a0ff4acc523226929de7b68a644d94d137157788d2647fa6da21ec988ee2faad2aad)
(br 85
(k 7 10 0x485ea6d77a3c869138aaa44c88f46b441ed324851e0e63d8eeef3451a3bd0aa111e485157787910d3ca3c3da343da45a2ad0ad42cbe1fa345ff312630b36884c3cff1dcacc34879fed145c509a2344da4cbbcf695)
(k 7 10 0x2a44d94ed10fa484ef7a8f13d421c859fc8f7fcc52a42c928ff42e63170f57fbbd421eb2313647bfd0b689b44f4f52627aad433ab4568ff98c5d2a194f52b5de1e43fd0b988ff7aa55131de8988f4aab4929de89abda27b))))
(br 100
(br 79
(k 7 13 0x20a7fad51e25546254958a12567a8cac50a5f1190a9b0aa2f512f38cc47a9154aaad1e1569528450bd532284256a158cc458c649f956f5429b4508fb4a885c94156ff42e629590a1a10a869fe952bc4aac5de7b06f1ec5f4e90a28c9b9de9957a244a877a42ff2421e5564c62f0b2f89511e104f14a98c1e48577aac2552590a64f64843c90b592643ca86ab2424d5151e29598c5d12ad)
(k 7 13 0x51a245584bd6a872ad1751c343d9fe5887b3fd5a45c8bbfc7fad54606f56c5d4e4352b4fc3d6a68b9329c90b0f27a98a2eff08f869318bc2d56950874a890bfd23569621131748d4e45d5e10b2310a479b4434fda98fda0a244c92121d424e90a2155a4241cc859ebfd2a7b55bbc8b932579561eb0f15f0b14627aef4dbfe46495191e30d11ead14650bd62aa9))
(br 79
(br 86
(k 5 11 0x792543d646142a0bbd354fc9acc498a55217f97c86838ce6422652a7b)
(br 80
(k 6 10 0x8ba148b9b515021e6335087989eaef26317428612627a9b532ff1314289490a4ccc442932f53683fcc4f53d898a154afb099484a7c5e628c9eb0b)
(k 7 11 0x54c8484bbc4c4f2589054788f22e6d2167b38c340c2a30872ac82852666221a4bddf6114642d450220b614c5512b27b21a9f9de5f388ac97c51932a990bd482a1242d5142445617592c21c6a3178685f11577d8551485ea4541feab2f9843fd0b3889cbfd0b30a3c3d8da27eff2f8a7a7eb14ac4fcda4fcbe418ba147d8249cc429edfe53cf585a666295)))
(br 85
(k 7 11 0x2f853d1f0b38a262168f40c34869217aaa42431f7fa1621759869174ad0d848814ad217a8908af8bc2c8bbfe62951154a9410859ed4d12255fe1e4952351d12ab128ca9a3e1a2768d1199190d98d4ca8a6290c75ea235151413c946892824ca555aef)
(k 7 10 0x8b8af1eb39908fb3fd0b98a5426dea1ea8112f90909136ff98a551210e255fe9b36bbc485eaa913213f43a554e262951ed361fea908aa1cff77a84246ef438718bc3546b107fa8c3fd46f554919143171122a536ff085438a37fbd5dea5))))))))
(br 81
(br 103
(br 85
(k 7 12 0x712048caa448662504712a478a36569523224a8c9c4ad4f9194955249478992712a61a24e54c34988a964cad2af70a098c82c34938cd46cad2a10a23656951eea110d5ba255212b0568c4c4a91e504a15b84ad0486a7d6a17c7b27d32022e8254cf50d5aa24a11124793ead3463aef)
(br 145
(k 6 10 0x21a4f84360e955690754b24508a1549a2011471b0a362f074aaec4f90d56ca75490d21a3fe2f314aad45853d4c454c65fe254a74561aef)
(br 165
(k 7 11 0x1215b838a856a8b15a9f08bc1c50c148b83fbfe56f15d931485076484c4feff27a505514c657075aa543f4b50956496a78cf45a8ad0e23aa84ae4ade3197f8c923ab53c43c64b1783aa4828a191a7b14246c5c414891c51a2a6959ed42b783b4416e4cbfd4217c4096c5093e40c256aef)
(k 7 11 0x86ad486a7c5d9423dd6a2b592435e2a9095c1e0a2ede214198a2f074356a41d051e254c35929514a508a52360a7893f41d76d11424250d5abbc43450bbc78942a910750b456e434b72b441d5aa964853c34434e28123256a7c448b29c63283a1aa907550884a0431cc440a84ada088727c8125f338cbbd6a5b))))
(br 85
(br 119
(k 7 12 0x44bf4a50d1119b38ea890614aa95fa466121530d3de46254a916228683a0c7dfec728221a75254f64a454d054a2a6462047dcd50d14144ad427d4144a555e2947fd04869ef238eae48e95329aff1425694d4a9fa2e4ad255ff4111a4c917262ff4acb4f61c4952842a5ff193447fa2ef515a689eb1d8a8b92544a9ea831dd4abb)
(br 127
(k 7 12 0x26ab916f2122e5ca041c5922448945c811021227898cea233153c4b52b4e3355ca7c4484e9624d51a44c6446bd50609d26acd41c648a912f513599ab4e2c7192638c727c17d7648d4128333262f15c98e6a1e29f13126252d0656bb28298b1dfa14a7aa62c746a542952a475123c48a912908899fa0e3245489295ea233152333f0811d54b2b1198aa7c95c7572a9)
(br 123
(k 5 8 0x4795e8b254a912a3f5129f0a5548a94f8a986ae44f9354667210d3aa7d52c7)
(br 125
(k 7 12 0x2e4d69f53c23315336661a24a97d762ecb111a5897c9f54cfc1925cc3458b442361a4a84ed04b11628d6897c388ee44875234b12faa67e2949a8719faa45891b0d162d1478952b48912a56841aa512c71153895a4ab44788752f83acd512b94fd1c3d91a58857234549a2b12f88d038b44a98aac51e594b10aefd2355e0be44b1c3f47144b242b44735ae53f17)
(k 5 8 0x44aa50d21a54c528b15062b4768abc14b056891586c7c4a85154e1a345fa1130d3460b3f)))))
(br 91
(br 104
(k 7 11 0xfd0f52f9068991b0706521441c55fa23414a429fcaf28a0e0f191418a94a1948d0ee52d124ed5312d496971741a9420cfe54d418f9174fa160ef10af4fe960e33f4184fd1f46ceca089f2c458a14f22567b5093b46d2c5b13f3f95e0f7474fa0e0f05)
(br 84
(k 7 12 0xc92d47a8f5465fea13c4928f15c8f18684a5415367eff252a0bbe32465173bdea8303bd538ca0dea3c572a5029642242a51d682ff41942282ff5a9e2890f53244a5fea9941234b19dc64649e31719278c350621a753c5723fc46c5ca0cfd4307)
(k 7 11 0x1062c60f050755cbc4b51ea5ca6a14e0999eb348ca9506ff908f11e2c986a2c325123d5354850d4188690d41c1420e6a86bc5729f22a176214c6a114a54c4854aff66a0e32454a12245083aa0e32ff0ff90bd441c356aef)))
(br 79
(br 100
(k 7 9 0x1f6a9081549628302fbd5255888b85f54bd42f8f70d5a9c42f91a66a249193543a522262e21a1c5530710d38bec2f91317ad842aa49fa8efb92ab448e7a2a2ff98898c9d517a838d0d0d262a8c5e0e123389e263242224e278c5d5a95)
(br 90
(k 7 14 0xef7fa0c0c31577a0e9512a14383d2c83bed0214b38d0d278b878c8c91c641e2691c481a6a0a3aa2f27869234c4cd262f1263151e23c4befb9a8fb48c8694d4a9031511140a95de21a8311f0eb197f9f678c541846317c5b7f83ad85f6a50ea4fe528bc1d52b9)
(br 92
(br 65
(k 7 11 0x7b866cd5ff2926a52a1c8a9fe4561a2a66a751353a87ec1e2ef126a14ad14d652274a543844a33353a9fe1630d1193acd64603f44895295a26b1fe2efb23218444b4410e4a41d9a49d353aa04aa274fe1ec9d21a9a9d4e305)
(k 6 10 0x2543aaa4d1075318e254c3451cea7fcd428291c9ca1c660e2c473043984fe1eca577d2c57a0e91c9c688d1a58d158c55f62545452b1727a1d6621d63225475a8c34a69158b89582b45e279))
(k 6 9 0x25477a0c4aa343bd06b10832560e1c4455522a50e838c88310646a541f506b18287e91b170633e87d0c6853887b41ac4a5947938951c51aad11268889246d12f91748c5f0ea8941aa5f6c7))))
(br 127
(br 100
(k 6 8 0x8cc84083a8bd62e81081388854855ac72467a917838853c6621333126317a191522a713c55a95094c1d2a568a727e8316b07282a6c56322a254d3f4192b0728695939545199f97deaa9)
(br 99
(k 6 9 0x12b310a79a95226a712a4454e28741c648c8831c4538e226a9f9c50719588835cc142e45d8ca46bbd4a2348aa62919c41327114e8d9a9de7b0f5419234c4e2455314d57277a1d62fb)
(k 7 10 0x3bca11def51f63ee7e2a60e1de5f91a54549de3bca98ca943d51977838a1c8cbd552b10a50a58ca05de4c5071de1eb35919ec22e8da89fa77a952a20ef11215abd43e88d0e220cbeb57aac48c84aa34b57aa9552bb1f67887da04f13f62e12ba0ad495bc5520a943ad5de2467dbbd62b9)))
(br 67
(k 7 12 0xf73ed5ac91722d4225eac92ec828b141df6b940c5c26c815882b4c7195c84488329e32b514e389153c55a8b64c348b897a2e1c67eb17d93f246234b59f8b53c62f0708d20e7e2962e97bed762d4fb45d7225e2fbec1633f1eb177dc54466762b4839f871284ad8bc1d92a920a64a46548a78b12351f177db1c5a8b52e5f63ecb98b8b111a569620fa4191ab1869eec7066a2ab17dae646ef)
(br 61
(k 7 10 0x68ac44a98ec909531d92473bd4b1de5c89ac3486a0495648b968bec3f8689fcfd3be5a2e45f1765c9fcaf8285d9727f1a2af788c705f4aad42bd8e5a87f5c9dea50a12e5de21a5f0a746abd8e2347f3bda2b17dc5c5c857b261a2ecb921ac94a93f4bc11aa77d9eeaf6382e5f72f2324dabda234468ac429df64e5eec70b17dae5df23)
(k 6 9 0xa541d053c45492ac911a77c8c4bd764bd6a31cb93bd2f529922ec2fb24c74685497c52cbc649a25c9fc344ae78881344a983a3c4cbbd62fb))))))))
(br 93
(br 145
(br 76
(br 104
(k 6 9 0x2547b11a2355a2c4e22347b4aaac7a8f57fa9c9f8713d61e1f623663351eaa97fa0c7d99e26b313d5fe9b1252b4712555615c495426326e929bd3643c98bfd070b)
(br 99
(k 6 10 0x27e87c943f95220e49ccab12a506539370d0f221c9b1ed1a55854c3c90a62ff41a544d90d41c95468ff7d87f9ed56ad)
(br 84
(k 6 8 0x10720e78c943c536254f183c3478895468436ae7fa1c43521ab9fe7f5aab443887256c2588ab2d642f5)
(k 7 10 0x1fc1fd4238c94858e30d1fe0679abfc9792d7fc2e620ff1ed43357a8cf42c7d868b11ec86a628d16233d1a5390f3dd0c98850cc67a2d55a284469427b7acd5278ba5449cfa50d3549d2a24efb56898c849aa1b2f26a1461ab1083494cf7d9317fd4d3641c98a4a26e5e3fc6f58bece22d47fa0e16bd))))
(br 86
(k 7 12 0x33cb924467a6c7d843a42fb5289b9728710d4d50eb14688d1629155b1c27aab488b14d8ff10f3fc879ff3551556b1136cf46b444387da1a9fa1d1aa92160b1244de9b0916794a877d837a4556bd14a25e90d459e12545563437892145cbd1f6cf3c89fa1aa950d355a88704f1fcf7170b18ba9486b3d1a3fd0b19e9aa4f1719e3d61e78d0d5695)
(k 7 12 0x878684a9fe2eb12328692a11b0d2f486a2e9511a5462ea10b9256a2a5839ec31d2211927ef558a0c2c5068d548b14847a8c78c9f54a294bd538c71fe43af4cf4d83fc94a919ed1508989eab52843d90f31a0c419315aaf47a8f57faac5087755b3d2a85)))
(br 137
(br 103
(br 119
(k 6 9 0x2b42648f065b0a327b7fa84569322832747ad4a992f065464e35347bec13e9612a7bb79419390d12a469dc8ca8238a3e7eab)
(br 169
(k 7 11 0xad2644c8fb56af44c91e3ecb9435194688f5a8b95581751efb50aa41dc4766a73558ad2bcab488558fefb4c85d50b445a8af8287e8e67f87838a428f1fc3c96a4d4d1469cdf61ec484ee4861e939cd5695)
(k 7 11 0x50d4b16a829f6254a955d1d2f1424aa8f214343ecfe424fb4157a3ed522f48c92108f1fe42ad465fea95a8fb132b50a94792aab0811c6a268a361b3f11a4a9324790f2648785ba324768a84f61728d10546b444151a952a5572b)))
(br 85
(br 82
(k 5 8 0x13f4ad21276ef1195045ccadfa428ef1df2156bfcb5)
(k 7 12 0xad254bd3bc8c97a4852ab5022cd4714853b87a0a2dde30d20a4854244572414f14864a2e45cc656a4d45cd445c99c48962468d18eaa42dc71a8a4e77a6b59869b45792117a869c53b9f82457a4a9c43985abed2d464e26d4edde2d4ad1fa952f49ab442649590846a3b2d11a58c64e2ef7fcc4a387ed1da21e34786887232712828caa53b9f9de11d50516d10d14c4da506ae9fbbdff15))
(br 91
(k 7 12 0x2d61ead0ad7fa945694a878a52b56a106a51dc3fe5a4a632879b542ef1e241c77a7ea991a7d8c883a34b55689d9ff1541d42a91525288ca961e4660a2a4a55aaf42355a588da1c477ab4a92656a828a92b5e30d15a3c5522a51a1cd0f0eaf114f0548931107074c84fcff4ed53418f65d1fea99cd42d1)
(k 7 12 0xd1434bd1fa4691938c3c8690f458f1414b515b0d4d4a9153199f85ecd44c56a4c51a3c5530d97a1c4c52b3f8874166a255a2464d154919778ad0509ee0e2569aad662952a44c5f62844acc56aef1317da0ad14c88aa62a708f21506a90ef7dab42c51e4aad57a3f49d90e50a14485195eab43bd425cad54aff))))
(br 65
(br 82
(br 119
(k 6 10 0x121132952162dd36a14644cbd41217ac3cf61bc992428c9ee1610afb12142c65fe2655612132c6458a42a10a958bd56f4f08cbfc992dd420997fc8442ac5eab5)
(k 7 14 0x2c5eab71ea214b18cbfc5b9fe232ff21e98a330ba9af45582a6a6f55b9f653d0f4c45b61ea7c661612b310854d95254d6ef50a92f6a60585652b8de41286a68b2a50b197fc84264a19e90b3ee623f50b2161e365a1c3c2870f85d3e4a09550cb4fb2730529658bc60e20ab7254588b590aa5eb17))
(br 131
(k 7 9 0x4c9314e562ff0b18c9e282adc2d519548b14644a9628caa5fe26450962d1119438b558aa56f3f23243cf14655208758c649da730585842d7a68a643c50ea90ee464f12d48d54ac56f0d1522a482a856e16b2d0a94abc443bec9cc15321fc2d6a32d27298a86fb24a2dd439cc144e61a92bc56317)
(br 61
(k 7 11 0x13d271a27a90d3d60b170a1c162eaf2426890d5a8d12f6334f038c351923343558f58b88caf448942d15b8a78a13bc2c5ec648c96f0d10b4a98ef5a6c3c31d534a8f1688d111ac77a8b114258b4632ff07aa669a1eab18c848af44891a429eab11eaa18989a343a089196a5556255211254c5567725a87b4421563190b18c92d4fe1e12d98d4d4355bd542ef)
(br 138
(k 7 10 0x45c988718cbfc54c2c3be2e21a68a2e77a3e164c4f54642a632857fac421658c5d1e2170d21717a7882963439f8d11fa68cc4f527f197f842a543c8954890ab177aac8b917a79193d4d17f8cd10d3d56a8cac5deb7)
(k 7 10 0x871528c9de21d1a3bd192450aab2322c61a2a4a17a8cd152489630d77854942f50911a6a658c65feb70fd558992856e04aaae6ed11425893225556ef85850962ef31cd113258a55fe42c859feb11622c5de10e8d2c5fe1de850ef0bad1aca428f85aac2c61a7e8bd19a58a44a1858b5284b17fadcdb31)))))
(br 57
(br 103
(br 119
(k 6 10 0xad0a9a35524bc9993295282979e44bcc68d0a0a352a3cd4d5afb1321195043390a3d5a4344c5324851156aa6fb4aad4244995685711a505fb4321a7ed4d2aab)
(br 169
(k 7 11 0x2b45aa55190a938897a6a712e495868f115a50d2aab92c3c34552568bd2a4ad92856cbc568b54cc84cd388ad23d722bc4c521569d4991367907f4cad44d4e2548d17eaac9aa1a9889b0aa98cd5a226b3138a352afb)
(k 7 10 0xa9465433fc1728d4bd52156950b94c52a82a35a2fb132548996895a15231956fb4ac843b89516e9926c5a91aa945c34389522a4fa2648d68846aa57243c9091aa1bed5a0afa1bec7910d4c5323dad44c66a8d1f69987b2628da1aad2b17)))
(br 131
(k 5 8 0x3da54b121eb7434788955a895509fe5781c65a988c6a1ac5f717)
(br 138
(k 6 9 0x25f19232ff08b7fbec85c352b26e52d375aa0a788af3fd562a4af2ac8d0fe5791eb1163437dc5c5a8cd0f266ad497a856e2bc564da57a5556ef)
(br 152
(k 7 11 0x26f1716a50adc26ed126f1705f4b532ef5084cc344ca54bd3bd6b0b04cbbcd1255423440f75323a55e23bca5962952f56aff031a863bea69915eb18b854ea29aa54d13bcbd2c5fefb2162648d22e9557842cbe957f89911a4ccf42d5332110a42d5317d323da55deab)
(k 7 9 0x6f12ab522ea129eab2323449507120a954cd4e56ff1259088b958ad2c4998687d1c4a70f2ad5e89a9fb2b4a89517ab724a256430b0957ac5e870f12a4c95319a7acb44bea6b7508a115a9925aa1a5556ef)))))
(br 153
(br 49
(br 85
(k 5 8 0x19a2a521b286d17c3ed0acf2ea84244be4854a67ab4b910b2f88567842b3cee95)
(k 7 12 0xa112a5bc3c568b52848b9ff31217074c828ab56e242ad1dea12e4951724ace4b5528a52e44696a9505d42a859e8b06f7796e2d5fe2de2a8384abfc2dd42264855abbd4a0fb56a543eddecd1f7210f23c48d4ac359e9b098bfde23fd6a2a4ad26aff2329aa4233e1b2f7d8a913242a949b0cf5aa54528a94d50d67ab61e87))
(k 7 10 0x43c7d8d12e456962ef4789097a58bec8a94aef4dbfc369625e8436168bac62a0b577a6d4a6f0a526446a85162aeef19a2a642fb0a99099b37478779e477b3536cf0b94888d3b8568cf38c8433cff50972cd4592111a7ea173110b2a5631511766b3d1eab))
(br 161
(br 49
(br 85
(k 6 10 0x99509724aabc121569215092b4d3d8ad0f69552c3c5a8a12664242d171dc4ed0b96a827b4a8569424ad04429dd62ef242668a12e60a10a77159879ed2acf)
(k 7 12 0x5abbccf08d2c47aad62e8599f370ef091284f6162f552d4d6e2d477a8490a9616132f51427a8ad254b527a929eaa1a69ec5095a1e4a1929217aa962e1fa88a548724acd12a45d4268c152109548542569a292d651d67c3c8384ad4c56c3cb2bbd4a43c56a0e7f588711364a88d50a149093643ab59efb))
(k 7 12 0x10f4c94a7910f52c14859de1de991de90a941434d4c88d1727924a90a854b17879ec132469fc345427b172415428b125a9a6e1e08b26cd24b23426c8f6684d9c643537db3c679de2e4569a258bbd1a1a22a8d1244e246c3c2ea4258bbcf615a508e25c9179f87ac152152c3c415425cb3c56856ad4f2ef458b924a43cfb4157281484bd10b8a88d9cb445a9ea58aa42d6424c51558bbd1eab))
(br 103
(k 6 8 0x1de6f0fd4aaac26e1a26cad2864a2b492a844366a9ca6ce20f1b6c950d4ac3c4a8ab26c953887d2542ea849b42921254256427f0952ba6d5afb)
(k 7 13 0x4c848a9ca15bc3cab0f54cbec7f8a71fea1379563bc2d532ff2adf7311de265fe29c4891aad07d8690d3bd5a7aa6495284244995692a1ea955a87a87d2dedb2b50d361e07186a324f69a5b6562dcfdadc3c48932264a15892aef559ec55837bfcab8c9e2242f51df1927f258784c58e7797a4aa42ad214997d8829bcab12a92921255ea1eaa78cc3c42bee7214e77bd4215dea12e56aa5))))))))
(br 85
(br 137
(br 103
(k 7 11 0xcd9a98c18c8d49ccf2b22a4291a4156e445512b29593c343b8852d90d10a5ba845aa544791ab9338a125489132775788911a21682774850d0b74492110b414ad4ce6a90ad1fa7b488a90ee7346857a2439a343d95339a456ed111e1ed419395b0c92344ad05ff4b0ad345ff432625ca3e214ad1929993d4ce6ef)
(br 82
(k 6 11 0x90a542dc8f16e47cfd520a99d8f7a08f78ea2ddeb90f62455a43cff2d8ff2225caa44968254e62fd0ffb2827cfd0f3fd127bc6516254779523d96e8957af42bd6ed1)
(br 138
(k 6 11 0x13521b1f28e2624aaf4ba7e850922b76894786abc504a23f6b246541548c92c28ca3cfd5785057a68bf6773f282ef2325e88e91da0ae5de254a0a445ca3a112b7a0a2da2ff)
(br 152
(k 7 12 0x3451f13515f41a5bbc23e57b45fa435ee1ee7ed2c8577cec255ee1925e96e8919a8f0f1869a2679f87eaf4d18f8992550d11e5b82de4e897eaf41cc78a25fad1578852e45b8c94785b9dc6b20d1227444b24f6af04a9ed7a5c8224da4aa659229c96c7d6e7377d4c8c92a13273214b97797a4d42de82891cda2ff)
(br 159
(k 7 11 0xb724a4288b2155a184af5cbbc9a88577a4e5c99a950ad1c4b94595ebd0f14582357268abc77a6a429e28bac893b24b733c341e2b98697a0cecd27af14aad4152c94a93d24254b35423ecf15c822d9b19222b95a9273c4a9344a88b778a22b9869b45c97a569e2429521c4889a2fd3bcb716e7e8bd309e2232bd4294423c5ea14f1a9d0c5c91d0eb415baa5162a4324af5315347106938d17887554add5e89)
(k 6 8 0x16f21434a0bbc444f62be82bd13da9a6a7895325aef8892b4d4efa0ae43d8579ed7a3fd354143fe829aa0a8b2bd6ed1))))))
(br 145
(br 86
(k 7 10 0xbd3bd171095ed0c77bdc5e9a24f5213ddde484bd3447aa7a90bbe862c44f9633519e8d49c86a7a90bbe2e730879fec90ae46b3d2a688a52823fd627ba162c50b99a457a6710b45d3e1414e6172587842cc5197f8f714e2b8ee56d0b43d0ddec7)
(br 76
(br 99
(k 7 9 0x811b4a921ea7b3449ca78b9530d13a50d0b286ef42877a6b317ba2442e4e1ed0b26d9a548779ff311f6879fecd2a506951fe778ef858a514546ac436a56724150b938955489292b0b3fc3fd064abed9ad1)
(k 7 10 0x7792acf092a7d4222e9f242a97a84fa2f313d446a16af4a9253d47f99c859374953642d2aaf68b3449d0b868cf143879fe7b42d2a19a41bd485a555227a286427b87a95d2a7314244abdde1c4a11fe77921a1a2e95112af27a54bdd3ec9))
(br 66
(k 7 11 0x2544f8f54ab34439310ff58c5d2a19f251ff193d5522a5172327abdd3e2429ea4a8c9ea730f554bdddec921e7793e162831de9b3290b27c2c4a30d2165893f25388879de730ef9ebdd12217254c45449ec453177c5c9286741d0d2abd21a43e4a3dca9778779ff194354e1df3d26e538a52a5df2111954bdd124a86f27cf743c334f78cbfc2c54e494a97bbbd06c7)
(k 5 7 0x19ad110b68a2f310af4fd7a335a3192170d12a7b89b2255e1ccaf5c8a52628aa4ea1a558eef))))
(br 65
(br 99
(k 7 11 0x11522abd3348a99a77a544e89fa2b190f74ecc4e24f49a97b314487b0ff334f233cc52a1e47f99c9d2a5a2fd2420aa32a761a4a8cd6890d1fe66b447e8fd3fe5a66a5662275129921a3fccd8c848b247d9feb19887fcc477c34488ef3fe62950ff335222444158bd4f61229524a86a327aac62a1ef312324d9df2107fcc48248af43fe628c8917ab24908f78c93da0aa51285)
(br 104
(k 7 11 0x26445dfe77adc16ef12a4cd16ea5878b72f61610b4aa0a4e53f4d59a58d0c3ed4190963337f99c42d1e22a85a3d7a11252c3c14b0b8c9eaff3bd6e8b11923a3dcd4a93bc3292ab1478bd335fa294ef5b898b3424572669ec829055e9628f0a9296422960a66ade16af)
(br 94
(k 7 12 0xb185cc44893e588b106542c2e631909f2c67eb909b7da164a8b18690b1dd72122669c485962b98cc549f898a563e1373d16f0d2e5198789d13a48c3424616b9579ec66848a3c7ea16674a885a2d72a509ec3d0a2a70f3fc4f4f2ef5b9052125293d4345061e7f93f1942c8285090c650d20b3d879feb7458ef1de14b2185add5e89)
(br 92
(k 6 9 0xfd086ff3ec3fd152167fadc468894abf5533521629443eb2a5a0b0b9285784abf623052c5f71710b2a53d0ce8a9531947882a356f0d)
(k 7 10 0x58bec989427a8ff455533512513e54c667e9889552c843fe32454456164c4897ba7e6a0ff9fc647f89f2561731909252164f90b4acc4369274a90a44842ac62af58b89f1528f0f1478894c64e8c952f714b49e628ac2e1a434f515e7b0b757cfc579ee278b513e2252a993987f921859ccf742cc5dec9)))))
(br 57
(br 103
(br 119
(k 6 10 0x2d4c94b66a2b4958ba7c8b8b79aa34488b54491a2a495429212555b410852d67a68a420ad2146e27c5cfd192ff4ad0c988d17e81e51240ad456b267a26264c34fd4a8ad2e5ef53)
(k 7 11 0x415373dc3dd1219afd5c8f73fcfb3f52aa905acf512568fb5c9434c41c48d11acd989533267afb4ac5c2329d2d4a94495a19b3d4947fcc52b2111a3f52a2360a4d5057d93d48490bfd055bb449aa6620b3520b391522d54e235724acf6a620b3513ea94cc538a94a9925cd4df62e5ef0d))
(br 138
(k 6 10 0x15228695436b282a7c50d3e3f55f1726e4de322b3318b8acd3e1b0b1195e8cd688f5287318bbfc858955e8689fe2627934616bd15e0a2ad85ae696ef)
(br 152
(k 7 11 0xb97b90d3f44c96a42cf4953dddf5324286836d4c36a7c4aabd7a484b1254a7a3ecd688ac90a4cd2d4f1ef5314b3c92a90d0ddf0b0d1668d1132af968688f62f4b936a7c3351aaf7d829c64d4df73d485df1722e9084ca55de245a21b57aff)
(br 68
(br 166
(k 7 10 0x242bd21e7f9163fe561fafb8b88795f173be867b0d17fd04a78254de57af456ae5ee254f509584af4255fa4f56eb9878d12827922268cf45cbdddf5320a232714dc90a1a950f2689eeef5e8f741456a55730b)
(k 7 9 0x344ef1e2953d89ec5c85c348ea22a0bbd5ab92428b90b8695350442d5b2177b244350a4854142d5a47c9ec3c88bbc77abcf6bd10d282ef438c93d51728288bbcff9e93d434f521a793464222f0f3fe0ab7))
(k 7 12 0xd104ab463e7fa2c96a7c3fe7a7dc844f8b985c3416f3d7fcac7aa1a928bd335f653c95c3caf5cc5c4d53e2e521858954d4d17f89ea849515abd15ed121e57ae62e12abd12ab977d0c27cd15694234490962ad19aa19287ba7ce219a1c57b0f1ee9f5388299a8b20a3aa457214185d3c5e9731f2167e9253d495bf4de50d4e32486af5370f4a8b94f456bdc8497264a55df53)))))
(br 153
(br 41
(k 7 11 0xd111956b1c508812a4d147b34484cd0a990a1af76793d3d4cd8b866bd4d10a9449630d85cdc334bd31e6209f90af41f68590b1c4f97a2173163bdd122c4cd8a854bdccd679c42959a678a51634733df67b886cdd4f45463a96172527a7b867a2d9a11b3d2c45e88911acf86bdc2329f234da8a99ecd0a59e99a16acf7baa51e2444550e7ba2d5ab9)
(br 49
(k 7 12 0x8942b1c4950a789e4638b567a165045f2627a9c5ff2107fa168f28e7fa16ad5c89ca95155e90b13e859b485a259215333bec324b53391aff67a5498857c2e2ab112a5ca4a8ca622dc7fa3e2a2843fd6e47b45252554a1c4a116e47ae47e95e9567b342e495a9a167f85c96af113e639595ea14ad97256d8ea9448c7119215124aaf4b95285c99a4d4cd5a886ae48c96d4761ab554a3c8693164a159ef7)
(k 7 13 0x344bd22e9512af10955ea14cd0b13897226cad08598a2a712e57a688f510f3d14a67c84b1548b13f47fa6c679fea914a53e2b0b4a99c1345f07956ae67a11247aa4b719e719085ebf4a92627fa1f0b4a84a8715cbfd3f66a2c336165490b44936294891c44a9631556b1c6690d5c98e27c952e42327142af438b1c2f51ea9448b915a4652b47af456b1d4a2547e8e28b27c22c8f7d8952e656a926d9ef7)))
(br 161
(br 49
(br 103
(k 7 12 0x1425caa41730548b44505fe2b59227a98beca0bfd6a95085192f126a429fe7e8b54f4d178d652a14a892849512a2556afb908388f1449424ab24689e2b9828a1254b50f18bae4139a0a3b2b5ca32ff66a2c5092aaf)
(br 133
(k 6 9 0x4795eb92628ab24bd11798857cd5173be2ab11155ca2e2945cc557a455a305125464a9a688924a4aaf4b552a63211ea929252554a8aa62cd)
(br 127
(k 6 8 0x3c44c8b9324da788f1a0a5411f4abc5721c4b95e850572f12831568c14689422848eb44e22824f90d1f4a91f5c845ae4368a13dcf51914a8ab454ecd)
(k 7 12 0x1210957ebbc6394e2f4c72b8a72e4c74f8fd0ad21562c7778a12548c9422f5215692a12acda69eca692529c95909eaa516e1eb2163a261f530bd829156693e63d1c23c9f3bc1e3253d9214f5130fad86499b3f19c2b53ec73bc5694a788d166c3d4f17))))
(br 103
(k 5 8 0x3bcd10b57dc845a9a211aaf1fa3891a78a2d730514222d72cd)
(br 99
(k 6 9 0x27442d4a990d18588f93f0b928cd4c51538a6c7f8e268a9c14b712f50a3f50e3d4345df0b90a2423aff2630ba58ff1c4ef42d0e3bc9894b0b9084890a7b45562ad)
(k 7 11 0x2a4c908929616bd0b9548ad2e45715a5ca94479726d5e90f45d0b172ff6899c224ad14256c944f9c4a708598bbd92224ad15b250897ea9c929a23fc82a7cda715e856a1d0533410f153c4cd7f87977a9c3f5173bd0e2f4d18299b0b5ca2c23c895e9a25c85ea24d147ddeaf))))
(br 103
(k 6 10 0x414cd254429520e25caa59a1dd2afb20a92942538e24a8712545094e388a94ab24828fd66ae5f68b24a4aabc50a1a2d4e2214b5778549de7eadb3d435314a9051530d3f572f7)
(br 82
(k 6 9 0x5c96a66a3c689ea3d64a3d4f13354e4ac3c4292aef232272c7929252e60a4a9252559b0b09914e77a258e4657a16a54a3d72f7)
(br 68
(k 6 10 0x4aa444c5de852a45490a208952155b48af42d51eb917a32416f39adc3ce2465353c54e216c92f52a3dc78a9d728b0a9908853dce2539dec7)
(br 61
(k 7 10 0x254b920a5859a90c950d14e5cc6463bbc639724f463c659aa283f4ef64cf6b2fb122415724a9ea2c5051ea4abde4e2e5e215a50c94ef19295429193d44c942a711e5793f252e49f93e1fab6cad253d61e9566d34578af8b84fac5218f831cc99e9199099b3f7d8c7778950854f8857792ac931def31)
(k 6 10 0x4950d24a869943252a3ed425ccf4389423354e5cc64478af23e2e2e4958f84794f3f7d9de091778e2c919aa708564a8464a54254b547ae5ef31)))))))))))
(br 77
(br 133
(br 94
(br 100
(k 6 7 0xe22561b1519a27e4a4c89556c8c3364a8693933632a0c1c908990fead0e69f4a84cabc9f49c5b95e4fd4d9b31)
(k 7 12 0x163510cd3dd043894b21066a964ad104f9a28508942a96421ed155880ce32a2d1248adc879de710895293e8566c6427d41a9a422dc7113e858c87348c42c65a227caf86c149091f2bcef668851de83a46991ed2a2428891177a242c6622a71f43cef669c63220d1541c891215468b230efa5a6e91cc61ab5))
(br 99
(k 5 7 0x66b46469912152ab410e4ac8d5a8d0f64c50d4c90713323549152424ac8d5ac9)
(br 100
(k 7 10 0x11519a48d314c92310b1582a7c2dc991329f15a58a56632109f3c9239084e60e44abcb5828829eca903e9ed5e6320a9f58831a62b126291ab52b0d15e133312bc1ce62b74483a8a2ad1213355e5452154a6646ef)
(k 7 10 0x284a69424c8a190962731628314a8a91539c144c8992c4b723298ad53e12ab50b752c645896e52c964220a2847991a6448d314cac443d0622b0539adda22944dd0f48d5e4c56a9916a23426662b53987a8a58c9a34d0732aa658ccc48c9a31541adddecd))))
(br 103
(k 7 11 0x1210e64392590aa4988a990a5491891c84e6ef0cd4850d344954c892a7d5aaf056d0463998ef506462bc828ad4a9cea62a6af13254d5a7321e0e7419287353a14428631cce2cd3284a89f4348ca635338a2c4953256abc1ed4e335053892a868a72869590931132a719a87c9495a9953254cd779cd92bd)
(br 145
(k 7 10 0x264d15889089568a655e77b34578ff4a88718d5221a7d2a53e0fa2c48728ab4a977b241eccd4c89521c909ee9f548af14f43bbc909214abfc25521648f29f56b1c14e7b19a549be5e13529344ad14e7b5787122a42a542558ea77f853906c70a73d9cd3e21439a642a55a27d0b331279e9629799aa71278cbdddebd)
(k 7 13 0x32452a62bd0b12bd9a648538a7989cd7a7b012b43399ec8acd50d6488b06f2d4f6735e9152958e97857b24bd31c5ea245a9621cd7a97cc45e98ea518e192c75ec1ea69f056a0e50e62952325689598c8498bbd9221499242a18a54552199ab58e1193460a4c52a58d0c4f93190a2a2632131ccc29642295078c88b1cc9092a8598d4d7aff))))
(br 69
(br 103
(k 7 12 0x2862d9c41cc85389e4464f21c4ca1e466994c6a71de41d193887118d422868c9ec38a33532322ca4fd0c9c95266d4d1e6353ad421d051decd3d9534bca1c14234e2478593bcbd4d4f6cd31882d0d53079a99cc20a8d2d6c29a98c1e2751c4815a9423ca3c415421ccf27b4fae45085cbf48d3987ea24a1131484d1a9a5532af)
(br 79
(k 7 12 0x284c93fc6496a5e883c14f75cd1c2245ca965f330b52f47bae4da8a91751c5099228e715ad0cf6730bd7fa2e831fe3d94321515638ad1c56a2b436a2a839c4a1a2441b452f06d224e2ff5e8f72870520b1714382bfc52cbd72630468f2ad638484c6ad29c5a94e6d225920f642c64294f2ad34441a244c5193693144a0e715e86d296791122d60e52bdc3d93983c157353)
(k 7 11 0x3fc8a85691e63789deb90ff3d83bdfe7b56b243d8a6a628c935214cd899ec7ea6a6695263979530a9b08899a95a637faf4469fa1fabd8985e9ee2eaf0569e4f6469062a646a2aad318b926613252c86a64cc633090a11b338aab5fec7)))
(br 79
(br 99
(k 7 12 0x1fc951ea9d0e26d20e8c9a217dea4c9192a691d460a3d62e851058384ec1d151b51e51ca73dae420e44c9d3a22258c64fd24a71369070fb192250abd2bc494f55887ad4dee1ee852f911214a7a0e21e32710f738bd4da0c67ba1512a9)
(k 6 11 0xda4e93141c82c649abd50a20f311323da0f0d0e242a631911986a2ef55a95ec911220a7f21af783953107a9bdd1e3dae48b9fe4f519346d610a713f4ef2a6a69195ebd))
(k 7 11 0x8aa0ea90c683899aa62a1de9399a9d3dac4132b110e3d96266af5de31c77af4b903dac58e3bca95ecf46390f5ea2463bd62e3bc58aa49e91227ea9962858caf42257a4cb1dfea719a0ff05589925e8588fd14eef5e9ee2eaf))))))))))
(br 125
(br 126
(br 104
(br 138
(br 97
(k 6 10 0x27c4aa8c1430507d5490b50afcb99599c3c44aaacb9938a4a849513e51ae6567913108f5fcad42d3097508c7558675484ed727d20a55a55473f)
(br 79
(k 6 9 0xad1a69520a34d1e24f0555af43c927256939f60a1e52a14b3cd1c3cc5d46b918e1e5460a12f4b9a3ccc4ce8e1c59e5ccfd162f478a55a6bf)
(k 7 11 0x1a6ad08f2627b85abc5e8b2cfcaf5c8a315ad315a4aa7e93abe2e11ebb2fc8babc57ae616930bf54893226bb569334144fcf71357b3c1c4795688915b4505d1e48989cc44595e19d7a9111e49d7e87832a8433a555e4cc9319ca39fb3682286af1cca327f310e619b3f51cacf623ca094166c3c339332670f45afc5092a48893c151e3dabe16ab)))
(br 103
(k 7 10 0x5ccd4a0937ac8b930e76951521ed725e9374a8713bd370b2b997c445d8ab12aa92ecce2bcab3d8ad2acaf28e9baee621355ca5caf17257aee5f130b97b8a5ae65e17f3314ba98a978cbcea116a5ae60b190bf5583da0d5e4d457cbc4891a4a8954ccb57717)
(br 131
(k 6 10 0x30cb9186c725e0c74acb5870f176578c72ecafa28c72ec31cb918e8d828bb2e4ca176f113eb931d2aa396c5c5e89f30cea284bb2b4bd428c714b97ae60b19)
(br 152
(k 7 11 0x4bcf73a8be66d5417d3f3731c4e89d418ab13abd7792f5cc647b8bd2645cab46397e5d9d457976559729b98e95aa88d26e5ccbe8b112762be166195615337aac4c90e2fca3126af44cbc7bb0e8a04ca4d3abf2ec5793abd13b3291ab913ac30979faae6b13)
(br 75
(k 7 10 0x4acb6a6ab07ba565a3de6ac302eea6ab30e5a15e5ca4cc30bd2e5268997c4c5c95644e0a2acc34a95734d334fe5603daf49557a048f2aaa2a0ab997c445c97a25e51ae58655861a4e99afc3c5263c5872f156cd3a8c32f50a31cab27e4ee4e524af97ae60b19)
(br 68
(k 7 10 0x20c5ca4c5798eab10b5797a1594acb53555c3c146935f87b12f9fa4d5e07b37cb53555c4c9a834caf82cb45198e19a7b2f55e69cd6922bc4aaac9acfe731714544d564ad8e2ac1955f455e855abca32733f0a34ad357311)
(k 7 11 0x3355e9320ab288ba33532198eab22688b0c3dc579732f8c83366aaf17257956c7078a84955f97ad38b855cb52f0c72ac66ae6562b4a32bcb997c447885ca8caf97c4ca3a769790a2e60b1904aafda62e5463c5051727898e95968f19ac5e7e7b)))))))
(br 99
(br 97
(k 7 11 0x2f49d08192833a054ea517a42a0a27c83a629d2a64a711054e8f120427de228cf740c954a41c64a049f9ef4120ef114a4393f518a0c1def19549f48a87b2950b45452c1d0227f0f41ce213f95a96224443891f0b17b0798a54102a3416320ca52a8c4fd2b111471504bcfe23059589f25c8f858a725c9d254254f647a961e4c4f74149488f9da8e0eb9)
(br 133
(k 7 9 0x14ab94946697e7bcc456a5a928cd3de624b5310cd5288b838cd98c96a6630a920ea0a564a21c496b2953dd5a0f241d1a9f5c85590ead15b4b3dc57b3662730bf98895528955792b22b25092a657e7bcc55ad3)
(br 139
(br 120
(k 6 9 0x2ac2a492ab57e2aca56698c4c93e2b495559cc5c9074aa0c2555ad314a3491946856abcbf3d8ad0fa4aae44a97252d4792a953ea3)
(k 7 11 0x559a6495193348cd34f60bb92a64569729f838a90f6ad1474f95669afc5cc1411abf559154fc2253a56972574fa8ec2710a333427ca528ec3055c84fc1c518b92960b61928a9294952267a27a1727b51c94a59a651a944e97a27d7234d4b058ca041ec82a7c82946a55c8a514aad2267a14e5ca963311))
(k 7 11 0x10f20cd328c8294a20aa39582e54669cae2222c224955e8954dd5ad38a8989ccd3131112f79bc4492c1ea69f0ef22451cfe5612b2b988669413c52b4304ab35319f892a93414c444abe4ea38a8952b43da245064a27a899dd0c4ac6694b3d4a929568cd2964b538785064ea350c5f8a551a0a6682955a44a8e574721f5319a3350651cee32ab))))
(br 94
(br 92
(br 97
(k 6 9 0x4ecc4498f614e52cbcbf3391526aa9b3ce70f1021573f48bdc2fd3a3c8c21e622255224fc32bdd0297)
(br 69
(k 7 10 0xf7192329105513a7182865416521547b91e44cf6811535f93e4cd9e718cd844653f3d87317f174659e4bd444f8a58c89f8a89f9ed5327f2f8985fccc2b57f4b85cc42fd0e3d915498bf23c95c2c4567e7b219190e30514a858f665b089793e3dd4cdf11)
(k 7 10 0x15367a5c4ba7c2449d3d88ba7e7b67a164fabc4bd0b25e6719e73878a513f0725e4fb3dee2672f112ad0f2489027b4b8ef1052546544c443c8aa1560a9125e858cd3da055e930cda984d4f70f39888a24a57b9132228ca7e1ce1f532164fccd2e12f5323c48931449ed5eab)))
(br 86
(br 85
(k 6 10 0x4ce228b9154961f59042a2b3f1133345afc2228c8298f62bcfe62894591517f3139c4c949478ca22f7)
(k 7 10 0x2274144422e273115e21d764b871445ee0f6af10ebb09f30a2ca79ee912bca444d1928b1115f0b4b91742e2a15e515a68ca272f13e57c2e6243d13176465eeef177172528b93189a3353679ccaa8792fc69a0f2f42c398f3139891924abf0cf399131328b1110b6997e4fd5389cc4a245c448e72f44cf734d228f))
(br 140
(k 7 9 0x2ac1e6629d1113d91ea51364795633d4e16c4bbdc8752a04539de27f3b45e26245314e882a0c57c4c2bcd352bbea620a89a44214ef54e273155a24456522151e2ecf720b295384fd164152f6990733c42d4dee8f4f89da5f550f767c9467a7f054e8cd20a429251ed9b3f1054899b1513f8acc55671)
(k 7 11 0x3da2a67882a7c4fbdcbb83d841eeab66887a9c9f67d442ae262fe1683cc45f99a2fc5794569cbe222168f2ae2a116a70f6af15e11ea99473dcfd16ab89a2425c489365fb3ea219c7b4acbf25625cafa9c1e8222a33aac679c46694a1544b976a582a069254c3c87b4dce61e51e2bc5f9e557151569f92e4bd7627d534bd5f1109b9b9274e9570b0bb2bea6274ab3b89d0f6ab448578e6ab5fc4e6295))))
(br 119
(br 92
(k 7 11 0x932529aaac9a92a585122559e52c5cb0897224ab12e5db3e6a2944987b5599e65097a2d4a4aa6a8998c4c979564cd2f67949534899eea14c453502a352c6446857a4cab28cca16424dee6f4a8a30da9722651aed4b1111328c22e2651d1d560cdb1aecaf24ca495ea38b9130675d89f45ccd9f15)
(k 7 9 0x46450c5c2b53d495564f4cf8b88babc33e4aab89855cfccf8cb244dc4a95c50a328152856c4466a531919a1954b174988aa2e9524e8ba8c4d5418a941283254b54a1c663135587d226a53349ba224f62e89a548b92f889631575189ab59ebb))
(br 139
(br 92
(br 81
(k 6 11 0x33450834d94fe1157f4b0ca812a432915789429508117e953daac5492f7892f40a945f8ad2fe7e4493f125c19274b8384ac147926af18a85514b789e54a9f)
(br 93
(k 5 7 0x17f6315e9307fa5c1c23556234af4088aa355219446a3cad4ab3c4586f12acf4bccea5)
(k 7 12 0x7b4fa4c4e9564f9cc0a19ed2a73558cd0fe950cd33aa5270f1137888d20c3dafd9e50c3d91b050869ab349a913135586919f2f22a8d20a66aa68999c5fab46797e7b4990503cd0eb24e5158298c830f24557e934f89304abc526cf2864aaac2347b678f149afe1e8b046a04954193e33c5fa2735102cd255560fa4fd1a24af14555a8b22666aa4455e2952268292a66a0526af)))
(br 93
(k 7 9 0x9521642d2646a84ad15228502949e22bc9507f78d2d270708728d02146f115e51a04fa10313031a0692cd5088744d5a14329292812ac28e92f14aa941027d5287891a7d548b1bc411aa9295e3491233d4a95acf)
(br 95
(k 7 14 0x1cc1ed427f14354d2a1ee4eab126af1561ede212538b3c2851e50c4ab3d561564c8fe67d0de2631564e87b5b5e29311215af13dc4e7e2b4a11e29921c7b09aa4b4385aac12578d0d52cf15a509e29387a2c9382aca9a4a868a03d9f52aa1948932ac2b4e29f13f4f88d55aa6c224c4a9ec1f64a4aa4e9f78a8c1ec4f926f125227de315568f122a4aa4c948752147d78a7d42d3)
(k 6 9 0x51a567a92a049292af11464f51955a8433e3227d4227a87a2ca344840a4a7d2248988b27e0a66946a1579071e28933d5ac9))))
(br 84
(br 159
(br 97
(k 6 10 0xc928ec2813c489a0e41de27111155a547b878a5c92bde26252a7252f7878ab3c5298aa84244ea42894a743f85d4bbc4fa28d4b19083d864a2743e8bf4d51a451eea533850c549529546b9)
(k 7 10 0x142ab14622aad4993e678a155b241127898d530e288a8d3e2a61f49531bc59e08989d14a0b3556bf0889e2692352f498f14a41165252c64419471514628d4b114f878c55114648a9534bc8d8c91978a2293679134649f22a89a3556b9))
(k 7 10 0x5cc4c6197230e4a334b930e1e2e4bf25e879eec389a5c4a95a33456a44c39288d17ec35c8b90bb56d0626cf0ab6692a33d5a234f15cc5425586254f728d7212a2fd72ab42cc321e2fd56156bf858bf4fa2e2a2fcbb1764bd729303ec957e4a5729f17e5193914987ca4e2147451464ec95422752a2fca35cb0e0f2b))
(br 79
(k 7 11 0x8b3dca322aad11920ef14e91549483a2a444789a71598a555a15639bdc78a5c42c3ed1e2a92a2c8ab4d42bf09d4b8a51c49551842a168aa84519424aa95a6c30fe17e4fe5e54e0a9330d2e0639fcbc41e6624e7ebf27f0545855a0a52c6411739829570b7b83c48152c64b088b7887994c55110954890288c1546b91861a7315f8a6a63275c809598b4d7ea10955fab40ad29a2d1a2554278ae62b35)
(k 7 11 0xa342c41d153c55a5089d85a4c2a9114fd156691542e62ab06352887c1c52c2d264548aafc52c3d56bb09d1430b14abb28d2627e7b444536a70f0f747c2d56b915621e719487f12e4e5a68f03fd8e52a352855c3c51c1d3a13a9709d4b9768f1312862a88a8d72c3))))))))
(br 131
(br 97
(br 81
(br 147
(k 6 10 0x21a68cbc3460a12b0d3e443562d10f24eb1ebe2c49d10ad197a3c18da22a44abe4d1afafc929a27889d8695b60d8e9f)
(k 7 11 0xf934495c5468cb45492d2a5f205fd0e232d4651568d5c3fd4a2e4a9a288d1d485a888d8a89da3c9f246a1bfe5ac71524ecff344c78c8c73442248f17d8e4aa347f87d94ab2a98acfc928b696392ae65224b5f07d8ca8691a7d8e18e8d2a45f92954c44528f142c65a20a9afca45fa4b3b1524fcbe1af7))
(br 123
(br 56
(k 7 12 0x1191e25ccb47aca4b0887250914f89d12f93a7e9758827d37291364fc9d6a0439493e4d90e4f0949d6aa92a45530d091828ea1d53a27493a329758824653554b552d10a94989d06f93c35364fd4549c4a64e4296d3ebd0bd50c5ecfd3ec7)
(k 7 10 0x11906f2fd2b2723293936b52324352593af429632d131c688a9868c710546952d19184d88d12e63589522f53f0d93897cfc2c4a93ed24548a968a0e321dc4a98cc7048a7cc64daf451d3f419424aaa64a85))
(br 99
(k 6 9 0x96a4e3ca94a9071939725d94a1921be5a7154a543897649c8592738a7d7224e85a3d4b0501bcff969c52e24b0f454a1a3285cb482a9a9d879af9514b616048d461b054ec9d1eb1)
(br 93
(k 6 9 0x3fc25d622548754c3428443aa65e2570f4fcff4352a4b562710812f4955a8f911ad15090524e9fc344abe44b4e22a91ad103c9c67e96af5628f)
(k 7 11 0x25296a4aa917a54a7a454b52157e454d12f4a9589271921a6890d3460a5f9622c4bd34486a4aa92185f962714987ca7495ae42c6a2414b14ec36163447c9a2a121ab5141829a27c849a1482a761ab117ea909d415725a868c14e22fd0542a7ce72709d4992e12e4aad4b18687125a93ac44aa95f210aa1294b16884e92f191c48693a9b5e8bf254b53d424e564e6a69fc9439849c34ce283254ea15530f)))))
(br 81
(br 79
(br 99
(k 5 8 0x27e27f29a1c551914b8c9522bc5c5443e92327ad8939527518e665142b6a2afa35192a5ef23)
(k 7 11 0x23d6a22e45e1ab53891243478c5d2a2548a9e286a527110d3dc955ac91524344693ad10b5274e20fa6354cfc8c92354bdec21532524e469530d24a9905ac64f649c5e96455254fc9fc5c468f754c344ca2e3de46d142afc54868ccc9187d1532595bdc16b15a1a32294752d5533fb08b54552512f869d468c14495e24649396c5e964542f9274193b051063ca9562b9))
(br 73
(br 92
(k 6 9 0x11512d3f852bc6334b22a78c343aa2e812562849d3fa542fa76458bf8b8bf4bcb1319234bd1715a8bc5493c14e2454b0a97412c44567e4b6964b563173fb444fd2322affa082fd2e5ea9)
(k 7 11 0x1fc434d1254a99f8950e2d12a4bf2f27e4952da58a1cfd1f17102285522a42fd452aff15e2c4ad8684292532a3c92ab4af7c92a2552345c5f23d52c90f1a588d8681c6971740838d0d277c88aca497bc4ff1e293be4939233fea30d03fbc697174a8712148d11a194f538a740fe9390e5278a55a2bf))
(br 67
(k 7 10 0x326768f193292e4588b18abfc5c88caec589fd022e43c562bb54c5c5493f589722d4b12049f9ee4683dce2b558aa5930d04fd5325648651627124aad5dbe44fc96a7f2f48d760fa32c544b529465173fa9572d1)
(k 7 13 0x45d0d1174a51a8cb1c5f9722e562106b163cec9992d08d4a9733363c8c5c976264a517e8d63863a1a5ccfd6221a7cafc2551a284957caec549f24a83e91349638c75ca944366628315548989e29556b25fe6321a24ebf7c8bf6887babc938c97bafd8e02b49b3bb245cac64f0d127649275fbe446a32d197858c34f922a1ae32c77f858c543c57e344f158d442e5a231cd158c662e7b))))
(br 73
(br 93
(br 139
(k 4 7 0x2a32b2569c92f4e52578a5b4b1e33f)
(br 159
(k 5 7 0x2f48c9533915a23471588ad0e2b18c9530d0a98aa32ff)
(br 149
(k 6 9 0x10ab10b17a9a21fca950d242b57e3fd0d589c4116bf569275090d58953251152b5a254ae45b61e5350b115468caad5c88599f518685b14b979c5e24b5fe95)
(k 7 10 0xb11fe951627112f968ad524ee217332228ca932f459151ff1949d23b3b443c52a0ea3f8e329569250ca789ff2d319230e2928f14acbc56b3cee2872f42d16f913348ea24bd5e25e85ccc42e67513187912358d44ee0bf85ccc2be1654cbd170d))))
(br 92
(br 87
(k 6 13 0x2049faf456a7c688ad1054554b86a7c8ba045362abd2ac64a9a4654c8ca4e8aceda2414b125b4b8b9fc8a92a4f91652e2e8d11ea99152b48f868954151568a2f0b1ee4549fd052aa9)
(k 7 12 0x68bdc7314d2750b13b0d45d2a25293a2e9d689fc5e9a29711a1a29d3890b56a2c5dd2fa184e9fd0d2f4a98788caf44653a4648d56b444ae4aa97bb3c22a719982fc792c63282a5c22a715f87182a2e7e254b14143c8bd5892382a5c5fa96588d1829ce4e0f19597aad17a3a83c69a9499f2b2f64a1848b25ca99cc3c9a34b829c5ee9f))
(br 94
(k 7 11 0x33c4e96c3890d9282dc9d3a0e31143438c944fc650a2b50d49552f70858c894995191ee9f389528b13e5689f15a638c9273dc4495a63859529723221a6121b1515a2b62b190814c61a4a95b272a9362b552af)
(br 95
(k 7 11 0x15a8b1424955a970f1568a5a055f1714b3c5324e84693a4297d255888b56c3425c8b9fe7e5450b5796d3d61e09d50d143193ef54964ef9042a3d621fc4e9ee852163fa64be13a972228cbdce2d1021a15ee21b273dc8b93693a74e61e2f70f195c9ca99e23dd3f86a2eb110d2569d939312632b7b9179fab4fe1fc9922a7aa4a49515989c422e7c9c4ca4687f78ab51645c78a64a89f28bab55e95)
(k 6 12 0x2a4f94383fcc44fa1e43d3f3fbc52a43486a55ee4350f1e286a1e7f07f86bdd620f14e50692d4c4665f3f45c24f0d7aa4af9093c94fa56a7c56aa55ec9)))))
(br 65
(br 99
(k 6 8 0x1eeaf09554925454318f691cb56317152464bb58bfc246f7549053dd7249c26662888e3335e91750d2724e7bc8c1c57a4cccd629f)
(br 93
(k 6 10 0x10d4c94a31c2c4650b96a669192d48d3331bfc5490d27eff5888b8a99fac51e22eff1ff33085be5177fcb50f1ff3f4ca1ca0846a85a226691a361a2944c9a44aa362e285f2cf)
(k 7 11 0x7887f6496a4cd2743d7a9b0fe435ee21a7f094aa61af733d6a0ff3f0b138ccc13b0d85c9c2174786aa6233539f8d13070d0ea829295a94367db4e2f75c9530b938a7b33232163338585cc2e4e975ea7c48c5e91b1713634632136bd34686cf13e4e5927c92d6892d49d7a0b98aa72b125b4b8bc2cf6af)))
(br 93
(br 145
(k 7 10 0x3fa640954ccb4fe17e5e962712662f49996a5536ff1722c57e5452d7f90d0c74cafc4b5323892aff4d856ac45092a993f98c3f8952f4256670d4db3c33ec610b2a6ce59cc6671f2689e433cb1278957c8a92c5a3519982c5fe78a54d117a589c65a87)
(br 153
(k 7 10 0x5e9f24451968858db61a630a9318a98abfc1c48d2a51623d251c53639842ab4b090aa90a1548a942a2c8683ca555a1e4e29b31b3c0bf9598e4792f45a64ae43486ac50e3e4b9434ff136438c7125255363d5170d4cafcc70b)
(k 6 10 0x12d17e630992565a9592d31bfc438c73fe5a4b48ba1d630b152cf00e24aa64b17898e2e2f4c74ac5ccb6161c4d1102478a91367178d242a51eb925a7c9158b9cc50936428b95698d9f43)))
(br 77
(br 74
(k 7 10 0x648c92fe1a2f652871154a57a2658eff15ecf17e5690d3c4ad578969fd0b4cd8e49caf3dc3db1c872303dde2a95f88b3dd7a630536567b9ec9f5f81630d85c9d0f6490b15aff094a2b4356a7d8e2b59e73)
(br 56
(k 7 12 0x43487be43f8f966ac427e1ab5129495ee45410a8f204c6918e7255490f7cafc7b866b2448e5a7ba7d52c71254657e3296a33e1e33492891cb5334fafd8e058d264a23d2931e322a4652d61b3325263c8deebd)
(k 7 13 0x294b12d45891540af45494a3c56a58ce427ca15f96a851fe286526385495e5a963331522d4bf2c64f2386a642564fb2456b1e16678cf0bd67c3ea60c92f65f0d3e46482a53258c357e6390d23caf2224c4cabf5ec2c508af64845a3d7a54d8e9f04292b54d1ea95f8f7435195eb3e660855f9f22bd7b330a95f9455ebdc3dd5e4143cbdd3e0f6bd0fa995fb1e4725)))
(br 153
(br 133
(k 6 8 0x15a635f8712b43c9d456a1d729f092ab58e1a286c4463a1b255fa64434d14388525cb54f87931c6390a1c4b92155256afcc6bd)
(k 7 11 0xbd5498c436a20e2bd8ccec4a5528abfc389528c9114a42d65288850afcbd92aa42fcea5ec66a606f5492f8caf42fa4a3c4e2496a65b4bd979157fafc465154957e2fc92a332f5687fc547538ae4c69f17a0f29f5c96a434b52bcb94689d1422f4b54f9c6322645f96a710e33b54c455252542864a852a6715f98d52cf))
(k 7 12 0x33c57c2c7fa1631c0e3055cbdd3e15f190b594a4aa96780e29f7bae42e53e4a5197b821552cf87afc1c47897f2556972c731d4c20a7f20a635c8bd222b97b88745c9f12d10e5e14254bc49d2e59f0f17a28494aa59e2e519153294fbdd7e344bd1729f1425c932cf578b92b442c79529ec2e54a63096c2d7e4650b7ba7d8f43))))))))
(br 136
(br 81
(br 97
(k 7 10 0x18e869a34753c869a32f0711f552688d112ea929572173514acfc2d4b9a88d18c84f9a263a94b5699042576f12abfa3a9e3443463269a9440ad4959f95c5f93e22b2b27c454855492b5aafe8e1c463ae69e14b214365ef1)
(br 85
(k 7 12 0x31c968959fb44344c75fa7e7b18e4fda2b10ad2558e9f0ad3367ef91f24aa1a2b495638b10a599b1da28d1722c4818b98e10ab12d4b9869a31904ab1d1218e9f18e6697ef93884695495295a24ac9f5caa44ac3b8bf3f51d175d81d45515e658aa5b612c57222b5f25a2c4a97bc8d8eef)
(br 79
(k 7 10 0xb5388fa1e2715694d26486cfc6889997a2ed33dd0abf1ee454972468baa67e1a3239987922a7d0551e63277a9562b9075294951ee5a34e2a12a991d49297263998b917289294a787b9f9ac8c9a6548f91a6a57888d34e2b478b856c949523254ae48c9533323254bde46c7)
(br 73
(k 6 10 0xf13444a9a2af0ad344959f92b1526892b3f3be5e2948acfe2ebb085688869e28b1e2f9569153c48d1e2854aafc8688aa333f8b88a9c42ab3f3289752c65a23c5525dcb12ee58bdd174bddeb9)
(k 7 11 0x27ebf2ecc70ef2b4955d92f5c98ea518e698c7434b99fac45a8d122e4bbbd722bc2bdeeef638d11e22558e07163d0cd368afc86ad532434d11deb91199f95e265de1a28ccfc46abe2ec7589ec8b9de868f925f0d45c4be0a42b45762b456bbd8e204c70fed10d197aa497bbd723e4d122ef125e9f96b0d052c65a2455deb929e2e67e262f777b1d6287)))))
(br 86
(br 105
(k 7 11 0x5ea242f48b5d858a42a763a9452952869a217e9722a4bd2122abf31a3d7a25c58c547ba6ea563c2c23cf14357e4942664b17639470992455f171214b921514e657cbd7a7b25e3bd6212599cbc294974564b212c426f2f3bd2ef75e84c8f138a2c8a90a25e7338af57e9311e5f8a70c73763878dac78cbd2e0e64958e78c5c78cbcf61377bb1d4a9f)
(br 93
(br 103
(k 6 9 0x3443ca54ef09bbbce6344955c9154851e6910f95a7e11e9b15e47aa6422872144ddf4124243443926b91528f9f89b57cbc8688507990bbd56f9)
(br 82
(k 6 7 0xbd3bc4a9deb924245d2a1d4a19e5f2f11210ff4331887d643cc86162426f4fe46c71594861e485deab)
(k 7 10 0x21cb521a4296b51057d1526751568b89585885a2c9524d7e1e2930797787985aae421df634fd63150639985ed46460635eccc18e1a63a661648c2c667193bd0b5588ca17332bc45bc5269710e44d338588522a999552625f0b86890d0d3324b1748d8e16317125a1a5e24646872b2b6a4de243c4a916bf22a8d12a4cc9587c2c4aa2a928752147990bbd56f9)))
(br 99
(br 85
(k 7 12 0x494f126e92c8445d3e485de4de1e2b30f2167cc8498bdea673112529f278877d1455224f9296428a8908f2a79fd0ca8877c86c69f8674fc9f3bcbf7bc8c296162166f11abfab885c548aa4af912aa53388a94a3e515acc3c5fd7d474fe8733)
(k 7 10 0x3dc8a879908a52467b7bc2c43e1622a9dc3e660a97bbbe46870a1c8452cccf248dee9f0bf998294c75307f3d890a94c7438b84b9f30f4540f3213de86a514390a644b97e4c9213dd4b33859212427bd4c47ccc468909f2733cd0d3e8b))
(br 123
(k 7 10 0x22c9f5588b2a49749c344bd26575452ae46ef0329e293116ab9090b08b85c4e1abf09749b444a90a42cefa2892984899568525e733d90b4bc992164dccd2e2171321625dde8ca4d4a2149b2e426c4d92e57bbe8a7313e85aae46bd2264352a24d522a497a6d7a2a49b688934f9232ac3990a4ca4ddecf)
(br 87
(k 6 10 0x89a5e7b1321cc2bc4d7b0b1335e9729f0288cb2122a955e89567a6c92a264aa1e25c9b2a6428a885c34bd3443a8baa9267130438aa557226478c4c4562eb9216bd10b8aa557e93)
(br 135
(k 7 10 0x3292e42ce6bd33c26d0b5e81e2554c9ec78972875fa2c25d7a22d7e17a852d42157a5c84342d7e8ba185fdb45452e7cd649b8afaf4cf9ed8c496b217e67db45e9a267d664343398cf3e44da3249616bd34666ab0679cc9712e55cfc8b5e8bd2544ce7ea922d721fc2e52e42d4407b3e4e343465e25ca2d7e93)
(k 7 10 0x49bc45e878d6449cbc55c4d7211e5597278d0c558ab78c4ca19320aca8b173dd0de2935fa2c5ca320a95eb3c8697abfa884fc645cc2d56097c9495a8af4cf4d842d564647912f2f4faf49f852cbd3eb908d559474f8872265e11f1585afd1733)))))))
(br 61
(br 105
(k 6 11 0x45d2f39a1a4bd154493107d31e8f17242264897bcbd3ebd07d077a26977bb4463a257a112bd31c638d6d161a9445de212e4f9c452b458e2433b22f3f0429f67f2f86ac44f89e88f98af51227e1ab5)
(br 123
(k 7 10 0x4aad461c942869b4fe4a226ab27e2bd4e414b538d4e32bd2762c495232a5618a9cc61613f53c652527e5fa5646c712323248d2ab1638971cc97a244b8e7252464fe27195ebbc5f98613f4a5df1312661cbd7a46497a630b5ac343983f98ec352877a6477a955e4bca19dea9a3c42c3491b1d62d1)
(br 135
(br 92
(k 6 10 0x1fc408733357a2958e295a31907317e8b2562e2c4715e895295a229d8f431564ad7a0e68aaaca56898f0b126ef)
(k 7 11 0x5ead4ef12bb18a99ccb12d6a21cc90aacc725e67bc68612e39af5de9518e52962286732fca1b0c42d8eb14a877a175307163d0c77890d0d534d85f93743389cd7b2516a778b10a7a18b161a958e25c63a149ea5e7315663b357b1904aa3c4c92ac758842d06af31c4ab0d4a1d48ab3431e8677839b361695057b368661a9556d1))
(br 99
(k 6 9 0xef2621c62b47559cc25452ae69e163199fb0c0feb9a7853d0c66c667e77c8c1fd2a5c82253d53cfe8627eb125aa58cc5c5c96250d7e14b212c5df0b)
(k 7 11 0x7f6199e5a97b0d2e45e8a5689e319172ef16a5c8cf2f44aad4369e2b9a18334f1538f189ad45f99a8991378ae63244dde8b04fae6461a25e99a9cc662e3e45cc34434b9859254daf485b44efab85c9fc5c9a2116b946d0c3697a295a216481435e3193be7eaf)))))
(br 71
(br 105
(k 7 12 0x216af09f92a2a21cc72fd0aa91f23de164f8f920ac720ad161a947c92643616214a911934616f7529370e69f9de93578d11c42150d345f25292f4cd37448d18adfc428bf8acc53ebd13e0e2bd9894a3bd0b30d1230c98a7e1ab5)
(br 97
(k 7 11 0x10c78c6448496aa32b4a838cb5155e9a20e2bd216957c846a54d116a4ad45199faec12a2557b2d58a9e22abd2e44b9f28aac4a59b9434667ec70b9162a5638b914b195e83f97663d0c1598aae65663c2d2a22ab10ab3e6169510b638953fa95a30f)
(br 73
(k 7 11 0x1f2b15f9192a41c632cd10a5496c54962735e8a95cc3c5f852aa5722333f13ecf1199fb3452aa57af70cd7c9a22a57a1fc8d17aa99f88a9fc4aa345e8d18aaa62e454859528aaf5deaf17a2566217b0d344859565492d11a7895562957c8952e44292aa96782c662952e454962d117225552cf2aea18d199c2c3e48d2bc46aa4b1a1c5e2abb)
(br 85
(br 153
(k 7 11 0xf910d11a58c667f3b1f243466c94d14d85aa5c89294448e2f954858ae4928b5989c633530bd434d158838c648d27ea95d8a913f668e31945919092cfe32bd23233d530d7bd1c5c88999a38c644f9f2a94593f3e4835d8449627caa47c8b986a355f5f12a4557e4644bc3457627315e92b0f72fe630d5c8a51762fd1657c55a30b)
(k 7 11 0x1728ca2c2557a5f91966c3c4a61a555295ca624fe32f70bf7caa62fcbd2e62e12a6898c859f2430855e9725fa2e1e578b123458bbc3a8dab95dd0c8c8d145d0b579372c717143a7a7a3bc8ad0da28ccfd764951927e8ba32b91f23362a22d4ad1878b933dee8311715277a333f5790b0897c8bd2e4af3f45833e2f2d12b210b14a9725a8ef86a333f5d95317b3f3bc2e4bd85a2def13))
(br 65
(k 6 8 0x9558b1c5787cac5762f48aac58f17090d3d19162d15dc2c5e97213f8c8a568ae5ee50d534cd8e9f12e27e6627d725a976cf)
(br 93
(k 5 10 0x22e8704abe50e0752d6670d254d14c87344d7b0b16a17f430a62d49519ccc968b59fc4d52cf)
(k 7 11 0xb52f431cc6a516a529150b95498e635ec2c12f5a98cf7a188cad42d4ba4659a4a8bd1034110a4a9a57ea999b3c17a5cafcb5318bf2d45ad0dee17f4342d8e0cf3caf4378f2b919ebf21a2fe625cad6669f0bd7b98e31e662d4999a2b1242579258784c56a710e72599877a94977baf6162f4bf3dc5eb1d3e4cc5f92e13f337baf59e9b)))))))
(br 76
(br 104
(k 7 10 0x930794aa6c25a9585aac55ac422d3e25aef5784a906734d885abc9f2144fa5da6bd15e20536216af2a516216af11a85a2d5669afc578bf4d9432a5062a4a569887a6ca93bc4a99a52d0c1cc4699ebe514a551e873313148d2a3354b0b55b1c3e91a19e97a43453a8549a67d2428326d0a1a72182867cdc46ca417e46c70be58aad2abb)
(br 134
(k 6 9 0x3bc26d5e2bca926e6612e67a4c9b7baf49f845c4dee2ac85a2c9b99afc8ba16418a8a8af19190b09538aa666c72da0fb23a88cf48d0b2469fcbe421365fc8ccf13626ce32f15e5f88b97c2e66bb)
(br 146
(k 7 11 0x42d2e3bd263dcaf4d827d2e7369af43e5361524fbe5a6bf067a6d0b5e89597f2342c91bc48ba56cf5492d484cf77aec2bd7a21655cac78a6d762c49f2470b6389b2a463c2d7e9507caa466ac58e1d47d0a93e8c72059a4acac7c99e9b5d8650bb5393f2b24631df23dd9e9b5e8b119aab08b19ebb7898e3e4953355618ef969aa57e71)
(k 7 12 0x18ea50e6559e2cf0af2fcbb78be416acf136cd0cf4daee6e33cbb11acd55866be5e214b2363de45d98e2eccf07957976f94d87333c52b1c559f267aedde4117e28a5a9cd7a2958e890999ccc75e8bd1163bce6af1335ea6cbb4a43355e7b976ab0b2a350b998ab27c91bbc3bce70b96b1d2b31))))
(br 104
(k 6 10 0x4bd173331c99b4c86a8af718ea5176618c317ecf39843b0c699ee9f63aa425cf20fe4bb0c778fe43576939f85fa4c4a93f4994a4bb0dee1330e241cfe1a9ba4c2f9f29f26e979378a92f99a5da6b1)
(br 134
(k 7 12 0x27e67bdc6195667aec4f9f22acc39fb1c4a91208b99bc59ebf186638795d84c526bf27e4fe5ec37b87cce44650561a768b84f9f4bf97cfc5fccda6b12464bccf5da7e4953728b2f7b869a4c4d97e67aa4378895faac97a7e66bd119618cf4590b30ccf28b2f5d89b27cbb2fc45b3e6627cab09f41b3c466625165ec37b931225a6b5)
(br 140
(k 6 8 0x1c438cfd7a224a517e66cfe1e3bc4fe464947199af5eeab22e17e9ecfd52f11ee1a66d13f69a5d6243c4d93f335e89ea25523dd4ac7)
(br 146
(k 7 11 0xbd2a45489327d62731621ee21da6c30c367afd52f10c720469be5622fc4fcd33dd865fbc5522a45faac95a9c9f22a5d8bf27e66879a67ba6d7a7105393e3dd36bd27e7bb0cbb9b82a5eec32ec858f77790f3dd36bd334bf55898aac26d3e831ee2a67ec363867afde295)
(k 6 10 0x15719d2f18e55d0c18ef79199e7ca6c3dd7a5d8ab63bbc1214fd7ecf78aa41de79638ab5a8f73bc4fb4d7a30c7baac55b1c4f8d361bc5528917a1626517a9b1161f34342e667baac58b1d2b31))))))))))
(br 86
(br 146
(br 103
(k 7 11 0x89a642e5524d9de2a4bd27e33330a8a82bf3252a274154e64e9335ca4d52122631c4a926d7b0f17a3f8909d55248536af093a8a425487126d7a2f4a93be264dc485373344c9da262a4ef99a4e1a2429f2a4bd8cbdc9a9f2778655453186843aa4bd8c88b9de691df41142f98a94128250abc194e25497a86d461e0e7410e72f15686cfcaf9419fa5e1428f8b99c499533fabe42bb)
(br 61
(br 94
(k 7 11 0x11925c1ce2ec712363c5413f63264e72710a18c7112e39a6e5e1cc38a4e2e484456c7410e75185c3c859191215458f0ba190b49a2615627c8563c2d1991bdc246f74dabc85a2e42d17639318692f42dee2161e0f28f216c72168ba5e732164650d97a5e4228f0b45e2ad3)
(br 99
(k 7 12 0x21e579472432743d330b1564c96243c5c07929c2c52c64f18b91726a9cc2e1f5322a8789ac3c4aa6af7052bbd560cb3918454cf2734cc86164c4b109955c8429bc62f430af9d8bf2be2ea30649633b12743e42998589092a9914657a943c8989fde29f8bb4c9f8216a29cc2def23)
(br 100
(k 6 9 0xd377ced0b15e5190d69cbc698d39fc5442d3a5584be9b2109f4ccc61b27116398954365e85c3c1a645ced2f909137c92f14d97b4e1af1)
(k 7 12 0x12742cd308bbc41548bb4de29921e4e67e7ba16ab908d342cab1e442caa9986a2c5195e3193542d16f90e21c5564c5211fcd34c8ab34d62264b11c486a2ed378a544b8ab9f9ee435176988b34d3212e39947270558bb4de29f21e788f186887a4eab156b121a8bbc52a2bc5195f2712786839947278bbc53eb9))))
(br 82
(k 7 11 0x8ba5e85c8485956788ab908588b169bc62e951561fe2649e2e85be490a5248556ef13e21f4121ef116278c5d2ab92162830b0f169c5c9194669c552a21cb124f171223c9630b7c9532333b0651e6661e4aba188f69c2c2ed4331946265a71790b1c2adde859a64563242d132170f1de69c568224f0b44c8bc56621565d90b6398c879167ba6c47b4e42bd)
(br 75
(br 79
(k 6 10 0x930f131886c9ce6d32a6919a654d2334de221463bd63234e2a8594c8c8bd998b92f52643439af5a72f21a7898e45572a3)
(k 7 10 0xf72ec698d33190f11e5f94d3e65f335e845aec5f86924576485a6634cc2c31e1618f0b5d8bf17ef93bcc75892f24497936b15ea1c86848c34f17c886cbdde0af4fc8aa95c92f13245c3485be57e2bcd33bc7bc8c90a1f5315f0b28a514ca5c90f23321a9cbd7a930bd85838c4d274667e18e5ea44b91726397b0b878712c43ca444850b63a65deab))
(br 124
(br 93
(k 6 8 0x639572127e23c9b3cac44c92649d3f55a84f102a5e28724e260a99fc8e2a50d4715697c844991e57c9e1643)
(k 7 12 0x11342e668aa2c908918aabc498ef27c7955893226ab4e8fe24c789571308f1be1642d564fccd163c44fd57131627892798c34939e3175184bd166f27c3e839c84f13aa4d5ec92268a9437889357878a6a9327c1c67eab51822ef14e95e932ae4ebf14627cab99851cce4627c458a348aad238a8a1aac548ab27e4ea38b88722a26421c9927e871790a2c4f9de5faae16c7))
(k 7 10 0x13f31c26d7a26ca358c8c57858b267e5e93f91a4c2fd0f2433f3bcae31cef18e51cfd62ab0af2fc6995e45b261a1a645afcaf5e8c92acb111ed3638b12acc72f5df0b22e5e85caa4bd0d3174988b2f451b1c638c722d7b41558bd28cc734d622acbf1925e97e8b34c3bd265eabc4d92124343459a6c7858ef15e5f992a915622a9357af4779ee5f9362acb151b1e4651))))))
(br 151
(br 134
(br 105
(k 5 7 0x9f12a4593ec909590a62bd17e4f96248490ccd7a970bd12ac9908ae57864a55e27b)
(br 81
(k 5 8 0xf90e277cfcb92fc3c5355ca7c9f972b10552344f9c5123c5f204d9d4ee4fc9cf6c9)
(br 93
(k 6 9 0x10e2e5273f13222caf3790e48c5ccccc64fc8b2bd26971de3beaa244b1262999abe421e7e9888997333689193be42cf)
(k 7 12 0x8795ec915e7baf4579eecf09f3d9f20bf2f50a54cfc67a761e2e43bd7a5f9733f1729d4b864a24971925cb3dee13e5ec9c912322a5932112af13455e9307b878f14855e1193db243daf5ee2f45e9733f3191911978ae42a4ef909e2c92fd261df2117a5ca5cf9998f913f54bc44a5529ac3e268b))))
(br 140
(k 7 11 0x937b8d199b3c25cb54f99e9d17aff05db3d524cd3f5e89d68c4c3264234d3e324cf5488b2ed292bd7aa71761cdee34d271a649bdcae17a9748ca50f7275265db3e66ef13e0a52c52733778b533d5212ef72bc52a2d7a0f64b83abdcbb67d5451a95a214645a24970755db3c678af5e9a224d170f9aae4908a70ea8bae53e54852ae5a2f1)
(br 144
(k 7 11 0x54abc0714994f439fa2c3bd2654d4331aec0e2935f9925da8c9f9125287b98b4c3d5f23d99e17a8b19e52aecc64d464aa4f5498b513f3e44d97639b3edb3519ef5a187b295a70f04baecefb0864bdcaf2ec2d4e24ab4e630b)
(k 7 11 0x147172269386788b7fa4f1309d2bc8b14e5799e736489d22d7e226ff5dc3e6af91465d9a61a6a5146699ee4e1de7cccc3996b278981a3534d9a73d24e345a6a50f667ad4699525e8bf2ec488bf2ece2737c89b2ecd368d561f29))))
(br 156
(br 138
(br 105
(k 6 9 0x1174aa42c712ad106f1ed2a2547b90b241ff412352a48495648955fa4cb39464cd0b908951fe949c57e234b53262e9f21628dfe2869318ea318e7b8b89507f25d2aff31e76b1)
(br 87
(k 5 8 0x1cc932525c98e4dcc77cc8c3d868ae5273b24639846a7d46234c949c5c2352acf)
(br 69
(k 7 11 0x26a7c9a34310b878649c50d173357f9df332b250d4a4996a469929509310b38aad7627c27e86ab6389564c84484952e4484f95593f4f9c6864fd264d4559270b0a28d28e9f99afca3a7648541234f92824f8c97c91b337f8b932446b1e2ea3)
(br 159
(k 7 10 0x9731c234f967a2e294ab12a8d1feb12c2aabe646bb0a96497e4b891d048ba46b122e55646f95da4c8b8a9232b0c86462527a8b9484aaa54a97fc8ece2329ab1cd112646aa6764a50d3fcab2fc77b1c38b25f2a3)
(k 7 11 0x7f2ce7ca7d922ac9f5fa8c8b8d13bc8d1a277ac6ce2fc6f0c68ba1c679fdf2bb012abf55d0c8ba76a3638c90859092aab19293878ab3242448d25556c7093296424aaec25556bf064be5fea39987f9de8ba8c77a2e33cab236ce2ac8d7caeec667)))))
(br 140
(k 7 12 0x1924857e8b0f69f05fa5d0a42d3b7ab1c6393e27cf14b845afc2fdeac7344f74d13e3fcf14b85f98f353d4b53dcfc3253e68c8c5f9eecf0a99353d94471648c933d521ec8bb4ccf4f86516285156f5162a563a9c2a526144a545868aaca516a52a7d462d57e1a2a57b89a94ac72469a94ad158ae49d818eb13450a7b2269a21cab10a9aa4e7e18f2112e63ac4f71352c5722ad8ea3919213dd9eef)
(br 134
(br 103
(k 5 7 0xa89a27ba43531514861e26b2b7ba4c254f795a4333)
(k 7 11 0x117698c92fd263bd57530c9458ff1e3175191769a7c3dcaf498b512aadb25161c49569c2c2fc5fa4c879de46aaea610f3b3fd6211669bfd3e3dc5fc9c5ac8616971161170b45c95a2e45e1f5339885b2445d3f2148b4aafd264ad2745d4642c638b13c52a77cec3c52a77c5da67b1fe42c2352aff95a4e8b92745d3322ea36388b28d1749d923c57ef9))
(br 139
(k 6 10 0x16a9a92a689eca533c5d926518c72d498b25122545388b3889569b1c4589f69ad4f628c194fe85aec458a763b4d4a24caf16abb67c843c66217678cc52a0ca78aed4af9)
(k 7 15 0xb11eabf93be448cf9648a568945294a294a4a994c91564f916b598c8432464ac4bf958256a6ab26a9315334d8e2acd368a9463a6a27b534a9a27b1fe638715fbe43d846cd5527c95368b3e520553d5169f9925298d0b071ac94a7aaac22df28593f1eaf9295574327e3d4955f889276f964a4c4c8f5498adbfcf631d4ad31353d6a62742d4e2aba1b3e430f)))))
(br 138
(br 87
(k 6 9 0x39af485a2e42d7a7b10f42d163467e254bd42dde4c5211524a9a2f18ba4c28c95639729f0bd34626283374a52a25642cf)
(br 105
(k 6 7 0x2fcef0751ed8e1ee529f17e9b98e27c779ee5278c5c9a9318b9de1ec9f2c58e688d1117312c57aff)
(br 69
(k 7 11 0x1351f22ecc7488bf50ca42fe2e11abf6393f310872ac7f9ed8e2344a9ee2e7cbc4559173da163253f212163e5fe1f2ff3d8ff0c63dafd7a324bb2e44a9415cafd261e29517277a8c4d4f98992a42d72bf5593128477c853e3522e779763c5170f7210e278be57e1c49aa2eb94f9171f2ff5e93c28c87639265e913226b91f285aec7f92177b1d561e53ed1)
(br 159
(k 7 9 0x2e59e6719e2557e7f2427c8534cc43a458eab1f211b29252f96787c87f5898c468f92c5e2938b8950954859e7f0d2469623c5f287242589f278a4e46bb26a7c9a2157612c32991921173611313a9427cca62e27cc70c998a54a93e5fea3)
(br 60
(k 6 10 0x7c9a2909595052139c3c3c52a33e427c9a29b0bf242c94a8ff2fdf227da2a316285894be50e4a517484bd34494be4ef558ef2f434c8423cd2d13e59ebb)
(k 7 10 0x11715617a4aaae1e731fc4399e12a73558bf31aec2ad2a549352fc7cb253e2ada2a317a4a8bd3445052187a55562ac31b3d76193173fc244714a9a2ab5182f53617a915597f0f17e64a8c7ca46859de284f18b8a10e28d4a59ebb12a3248d2ed0e5f87fb2546234389a29512a9155b1eea67))))))
(br 140
(k 7 13 0xd12f49f31cf11214f97a688f76389f9eec72b9e27b0ab5e84f97b315f8f54fc9acc58e892663d64217b297bb3c1eca59085da4c23d76cf548cf688ab1359fa3caf0e657976cf2baa55ec4c3dcb109167cd61e93867ad422e6231cd3352964214ac778a9cae8b11173fe9658d753e2958e33d522957a0f79199f550f745946a568843b3c3d8d167c3e6ab9)
(br 144
(br 133
(k 6 8 0xc97ba7c3dc9d45afc498f654898b24bd39abc87aac262ab7c94abb0c6398e2295314a8c9294bb073b6a8a52aaddec7)
(br 139
(k 7 10 0x21c930bd31cd3a98bd31c63b4d3e8903fac5762c49f69a94ba8bb5281e58e1e5776d7abe4398735595e11e691eaf95db3c22caf34d7a1268b12a7f34c89abd7e27c4fb4ccf5a8328f2a763853b1de27b)
(k 7 11 0xb13d4a517ef908b7ca1c4e98e789ec4d4aa7a8a695427f6d2ad4cf53d9351541c576f57c8bb52aac3d4e64e8bb1f2689cd56cf17e518af1f30f3dd260737ca7e6313f3d9357c9c464976ef558bf152af2ac558a9649a2a30febb918f70657b9cc7f2bc39aac24ce23e5413f94177aed9f13)))
(k 6 12 0x18e2ad7667c3c18e5fbc62e10aab28cc933cbf2ed2717e5dbc627310a32fd3d9fa9618e2c97a4a9ecf9938689df2724e7b1eea526a778a90e6ef7bb3c5fa6693be62729)))))))
(br 81
(br 146
(br 139
(br 82
(k 5 8 0x2543c4fe194ab77aec162631ec9f3e89f4ab1c58927464952a5e2b9)
(br 124
(k 6 9 0x4292aab07f3bd263bd56a10ca50ac410b27558f127562c904faa4b13e8ca27493ac43a8faa97ab1c52d2707d788f149b4d421e263a643ea7c4aaad5231cf11425593f271424fb4d3abf)
(k 7 9 0x63973610b163bd44bd32558d34993ebf1e3231425c8b9324d23245fae53e2a481176639a68521a5c8d3638af34de27d58c5428502788a15784fa54af1ea214af538af21ad33eac58e18e78a644c956a15f8a11946393e40c644fafd727b)))
(br 134
(k 7 11 0x152ab12354a7c4e9233293b48cfab11f21e44bd0e7d58aec559522c4ab4e8ab4ab244a8939e32b26d3a1c4f734c9d09b544ca276afcfd2f699f5623e4511d49512e4bde27d54b0c0aa8acc4f14a869cbcab30c9f48c1a44f9f5e2f94e878a469f09dbc4fac354afc58923a89e248d3113e1d47d61bc57eb9)
(br 138
(k 7 12 0x13f3334c254a9558a934d8625464a5aa9162d34fcac648d31624a9fd860fac32c53e2a434d86a15fbe47c9210a90755fa85e2f931d86484f910a63afc63abd5657c2fdf3474fc9c49863a54a0c84f918e31d2a54b35560a169be4c70b93faa58612b5c9fd3e2e4953e4c70ab2e6322e42c556cdb0aa6473f050962ab5d98eef)
(br 137
(k 6 9 0x4bd2311e2325fb0d7230cb155cfc57d862fc2a57ef79dc84589292ad76ef1263bd23558ab649272c33f6189f93f31a844c9f478a54938f149d8655a757ef9)
(k 7 10 0x2e5ee9f038cd5eec709f31e4e2765f211275c9474ed8e7792f908102b19db1c589729f9f887152932ac5c8789d552c30c730cfa5881fcfd2b5ca7d2e17e9d2c43eae42fdee13eb92ae7ea90bf7b84ecfab110a3eaa67ec73be461debb0789f53ec32761ec91a7caf93ec33e8cac712b548792a48163ae54b19)))))
(br 151
(br 134
(br 88
(k 6 9 0x9d29290cfc3dd861ee69b0d0a5aa5c53972173270a79fc64d3346767b0f53e8773453a1ee69b0d0a5a97cf9)
(k 7 12 0x12a689021e26897d3e9d27e69aa446a2648d3f5488d4ea643453f4caec2629f98c939ed7e12734d2abf4fad4409a28c952055a6c9c3ac64ef4f8b513a2753ef19aae44d8894e89b22e4fa251a2a49d2342a64278a557e34c9188144a1c4a8e291a7c13f27988d326e4249de27b5ab2427c4fc9d3a4c4d14867e0ea4e92a5ac8454bc5a627ea9254770d344a7c0fad34f92134468a42a99f97deec3))
(br 140
(k 7 13 0xb91727b172a50a57885aa942d4be53b26428b0fa2fc3d512c9294b52c6921352fa74b107b25d7eb53887514ab10f13aa7e99cd5729f02965aff5a852a4d762d4a514ab109fa1e67355cbbc21d6a16b290c3325ea5abfc1d66ab99f85d96af12e6460c32ee42ff3c4b952aa43d94a4147ba96524d4850812151361a95e220ab113b350ca58a9572d1)
(k 7 12 0x12a5ca7c5cb4434c295fe9b4a8a53344993ebf16a5288929438d252ac37a8a514b2968c84254a52e5de21c992945cc1452ca5a21a693bc45dca43189993cd5f3130c92d4bb9f8a58d169c843d4d1939a76f4e8c9142485317aad407166cfc9894234c6568c9d26bf1a252aee8a1426892a087277aafc4a8318ae9552aec509eab59497225452ae434cf67c94ad10854d64e69cc5e317)))
(br 139
(br 124
(k 6 9 0xa518e4294b310bb2fe621fe55aecbf3267a9512a2c62b0d15e2342955ed31c58e25252de2955f88d21455a5576d1)
(br 88
(k 6 11 0x9892320417d0648c7b53b1cca484a907b63c14fa31c6552c649fa622bc328fad38ac343289d1960a1962a52ae49a8c72e54a4b4699962ad1)
(br 79
(k 6 10 0x2744b5a2952bca912aa512a0aa952bd12c905710a469c5122a438a3449a14989a29d2f82f95c8aa4e9f9a6934aafc4c47b4aad482a2a4153a3c52a274711ed6a1e268a334b2d54ab9)
(k 7 12 0x31e32515a244c8d150951128cabd8e24278a557e25478a24869c56a17c66abc3c52abf688832d4789a28c9944a902ab5c9ec909e214a296895ac867a2d4bf14ac70bb2fd562ecbf7f8bf7888d63a566231ca92d47f97617d8ea58c8652acbb13a559323d91abf0f619446a555617d4ac76887d2749524ea59319f9944aaac1ff4b8ca957365))))
(br 138
(k 7 11 0x58d3f4ccc312931da616a8b34cc619ad14344f88d5fa2d574717e1a72b31e9e186d318e2e5631915614e8514e4a9727f61d7e7f3b12d6896377863c6466b4430c9fb096218f199dae4f59fc8c16b2145869c852a4845ca7f41549f22333f232a9588674fd2d162d36396309aa54a94b69357054d8572292a97a8a727c5c962ef2a6333f918ef0a5324b9ba99c2357e5a9728b1ea5f88d27d6a58b4e66ff)
(br 140
(br 145
(k 6 10 0x13f27e9aae4aba7eff0a53e8893d4ff648853fc9d5f8a52c5355ca7c788a54d572d11ee2955e5f8a52e4a79f83e972bb27ea77fb1c2c58e162655c96aef)
(k 7 10 0x1274fc2968220b2761d7c5a8a52d4c64360a31d0d61905295564c452a62632ae67471865494d4c45ca95a24594d4c42f95ea5638c72e4548b96898eb11522e5a229d8ec39fcec0935f9569d2e45593e40ad46197663972a5a688b27ea91564c53f588b952b1e76ff))
(k 7 11 0x30cb11ea4d5729f2925cb1c9d9fe3fd279187fcfd237ac841fe5dbe6663fc61cee4227e7ccec5ca6257e7ec32627cbfe562c431d129f8bf3d8710cad12e5622fc5fd7df2ab1f22fc58bdc828fa3e57e9da3a7c4fe762d5e220b5f51c5fab69fced121fcbf3d89d214957cb0e4f0d))))))
(br 76
(br 146
(br 95
(br 105
(k 6 8 0x58a1c3ec5c8ba7c274c7858c73c62f3125e89890cbc8f31e169712a4f83ec5c4ac2d8e22e4c616c75e9ec979314bc4e87d63c9e1616222c9338a74438fac71424c52a0c6498f7613ebc62ef9)
(br 137
(k 6 9 0x1427f216389429710b4aabc5490b3e5428b085a850233c589fc8722e934a9163e4cf54aec3d90d2a4f933885a54a957849a54a95d8f71ee859ec9fbe516ab)
(br 73
(k 6 9 0x121129a699e3c41ed17539097b0f0e22861e1f2631f2369c5765792b1424a9ecff1717625cbb1564e3f8af2ed370d10d1eea13f8a1458194db1722d5e3e4bd06332c352e21a7c9947ccad770b)
(k 7 11 0x8b12d1f616c7216bb0f70f0679e28b19ebb8b8559ec2a5e255b3e1e0e2c71ef31176f9858c72ac1fcc78ba1e31e168b11742cda42df2bb31d0c2ecab26d9e26c9f09b98aaccf868f72f43692ac708b2eccb0d10e319769785ccc4a5ee13185bdd8e0e299b1c668c74ac7b85bdd5643463cb57723))))
(br 93
(br 133
(k 6 8 0x31d4a7d047b4df2a11213e91e14aef1a6f950994294fa0c752c852a2952314590be5432b1429187919448c4fa2a85f20de8131d4a9b1314a9522c5f2f5)
(k 7 10 0x1a72f48c34d4238890bbcca1e2a93e4ef4867b130fa329231532f33e5625ef948ccf4dc3458832a1c972965e1a44d52a5e953531432f67c3c34cfa1fcd35085299eef1f2d332832a05212c45886590a54294cf3e4fe69a867a12f50a944a8b13892750be4255e21fd42cf958989432ad5390962952a4548ab93be5eb17))
(br 94
(k 7 9 0xaf29c4b9176390bb0877abd267d192858ef9e88b95a5427d1610632b1ec2711054f9212c43dd2139d841ee2e1ef6148616c73e857be4a54ab4c3de4615e6585867ccc57c9cf7868d342ca50951c465a88a590b3e1e9b)
(k 7 10 0x1364b84baad5226c77a842a62ef5226284f12ae2e3d49b242ab85a555ecd0f60f73f458399ee1e26cf519aa11264f99e1234dc3490bbcf67d57b24558aba99a626e4627c95aac26c9555ccd238681eca54ad4e1e12aab0b12567a2c4ca830af3e92a2944867af953b4e2e0af2c4fa4ab4c29656ab09894a9555a6e16c7))))
(br 93
(br 134
(k 6 9 0x44ca2923330b5389624d5e2136b52547d9091368dd4539314a9a2194d138a4e24dde2da870d143a3448d0eb554cfc9b8a99083eb449899616af)
(k 7 11 0x2524a6564d9295f84b5fef95892b26cb50ff9199ebf90849e467cac489bc67a22ef117e85c866295052ca5318b9de0c638d151343d0b7c90b14ad326cef22c42e5633d7e950c669845d14ff85cc642a10ef2a471498f96986794c630877cb4e1e3e6164d52909578cb6260d34bc8490c8e0ad1))
(br 105
(k 7 10 0x1214c4243314481e54b21243314a882a7c4a64eaf2269768af44845e92b4d87898af495579313d47a9ed3eb50ada5da225dea28af909598c861615b689eb2112b290612a52a284a97abe61e252a12247d0a9688b5989c4949e2958b894b453545c2a4d178cfd3128a9abe626bf)
(br 69
(k 7 12 0x42d129f21686a1e9b1318685ea1b4d8793e0e30f2670d67ad4254a13d4d1878a12a62e2a61a45d213450d8590b89abc13578cfe2e8681e295284f50f523c9d66c167f43908f1284a91595b4f590a5b4324e1e4a50b16d3d6430d9993f21b331f286c3e26bf)
(k 7 11 0x7325cc933c9e9a286821b2187a9cce10d879eea73987d224d14baf438962bf05fc35022630d5e8bd2fd2a6887aa04bd17a66a54d1858d154abc21abd2941957af91214357a2f5f2679ce1e4150d2d4688cf86af5ee24268c8c67c3d0b12699853c9d3391c355e9b)))))
(br 97
(br 105
(k 6 8 0x8aa544f9f29d0858db274553ebd13e4a89ca5522a50594d6420dabf24249d7f0b13fb097f137c83cc553ea1)
(br 99
(k 6 9 0x9520a9d08c9c54e232794faf482ae48c92a90a0aa5032a447f9f8388fe9517a7ca465a194aa3c9194850f49d3ab1)
(k 7 11 0x4e9630d4d51914a296422944eac5f20bf4293ab18685fc8458a262fe16f90b198cbabd1622f53b0d4b84f9f2a121a82ae42761a7cac44b562232714eaf4e72704d54e1572b85a5c0fd622c4a5af9fd2a454a50864d897d252b85a5c25d15589cd7b0f01de7eb17c895887bd4e2a10e21c47f968aab14a92b25ab12324b4f94fd561e5627126d7abb)))
(br 105
(k 7 10 0x10b7c92aa122a42df2a90f950afc9490e42d1528e85be43e6168aa857e9f13e12143aa616a50f943854a4c85a5e7b57b243e552215152a5260f6af1f2a92965e122af1218a8717caa47ba96161e4a912b3112d3dd2785a449fa6242df25850b8a9c53ebd)
(br 73
(br 93
(k 6 9 0x509525e9b43be82588549a4b18b8bd0af90aa4a111757ac617150f14a875508870aa42aac4fd2d32c5d622c254936712c57af90951754225552cf)
(k 7 10 0x45c3e53abf2e4589523e53abd1720afbc563175f9fc29552152ab6497209d589730d10b8aa557e217152944293a1b4a55496c8a915589cd7b0f17e5c93f242a55e84ad52b910a66952bd67bdc4a9f25e99a548951fc9ea327aaa67e254cd2e42e5024a9fc9ea327aaa62e204a922ab117a54b248c8658bb35deaf))
(br 137
(k 7 12 0x2962eb93244651745af4324bd3dabc1bd5242d92bf10d9f9195cb3c54a1642c7ca1d62174378d2a967aec19d762546d5785e972971de2c50b54abc2c4e22f616548a12c5debb1762a59a1c57a22b192a49fbbd923248aaf6168b2e8b117b6124e49e162546d54afe1a13f4d4da54afc2a28ca8258d1e7ebd3bccf17a5fc2deeab)
(br 153
(br 133
(k 6 9 0x5487ca1cab58aec8c8ab95ae415315558af25d62bf17e588ab4a84eac4ab2bdf2c9162908b92c4c60afa4ac5218a832c854a2c5f22747948493afe62bd)
(k 7 10 0x3d55245562c70f75e98e9b2ec7c8bd17a63a96328aa7c4f8bd4d89f3e5522edde2e43c4515f8f74d976a9868668fa27d36a913eb905d27d161c438a6deebd152bb8cb3c5e8bd2a5624f857d7df22c454d4e1e2f44297ab127e323dcbf0bf42ac61aab))
(br 161
(k 7 12 0xa533c50a7c589926397a31cf74f99e9b0a167aec858cf43d165790b3e445502b15daac2f5ee1f2a92958e324bd5582857ecf22eab19233d7e9f43c4fb1c4f91967bdd166317a3dd175887cac50e0e24daf4f63dd3e2ed9e730bd2ecc709f2c58f278b917878f731c31cf74fcfc66a43151725ea94cf8c8af0f92a5562a455be562bb1624fb1dea83)
(k 7 11 0x45c2ed6226c655ec2ccf21a878874145d8feb18ba1621f3517a58c5c45d62ef17b0b32a7a45c85a2e52a2b4715e63cec2c62e176b13dd564fcfe3233ca927c2c5771713ec77aa0c504b1545522edde19b174bc4b94ab18c82fd7a52962c7162bb8585497e2a57a8b156af2168bb1c5e95667aee42156970cd5e9567b0f59ca961f53)))))))))))))
(br 133
(br 91
(br 105
(br 134
(br 138
(k 6 8 0x89113448f2ad0a9a5c84468b54f8930f29f5691923321549c45593e4655513e795684bcd31954b442567d2a44e4fad103c9f69a774983e8f3370f29bc5d3eb1)
(br 147
(k 6 8 0x20b3928b111224e87758858d555a4443c89d82c84d144d342b5a245d3e0aa912749789f2757e852d57b31089a45115483ca26911c53a1e4bf13a65091a5c944fa2697a157a1f43b9a28545d62f9)
(k 7 11 0x11115a46917444ca9294d0bf9ca256a05f5e8514e95abf2c50b3124a444d19789d25ea9898830ca429f562f913e2757e2a49d2465eb313a52d5a0f2ad24a9d25eb598945113a595b54ad41dd3aadc151225ea923282a756721)))
(br 104
(br 127
(k 6 9 0x4c9394c63e13252d433589bf447e9a98841a268b2a54b210ad05142a866252d379c85fcde9a0852850e2a51e4f17a9f0ad2966e89a2e5f15)
(br 85
(k 6 9 0x21e52c94579258fd2c8a85f5288f2a4a12644791643a964b210b34c893c954b0514b25b5749e3f13)
(k 7 12 0x757ea84a51328325e45562214509fd7e9311552827cbcbf4ca2c22c4f4c8f9455422731722d4a2bb39444a110a9959a1c4c5fa1312fa7e2a284b3438af8989f1b492be4b329a4383ec5d2645d3f15589cc528a5928a12a57e24297cc4909155fa0b2b2423e52143d2d17b15978a12a57e2960b25b092525a3e61e0bb3b1d48707998af62b2f0851b54222d3254afe6e8f)))
(br 89
(br 78
(k 7 12 0x11914b210f552cbc14a655566255458a963217deb390bf50a62fd1318f93355e5f1314256e4241487ac6de525333f452c84284717c85f9c4a12c6922664345a5858943330bf50bf50a0e2bf14b210ca95ac672226770a590a2d5325)
(k 7 10 0x7e8d6872629910e9121e2b57e8b0872c54a454fd509fc2453e4c8a1438a12b62622e851094550aa124456a656216254933253d42652f8989126562ad24289a5ea1a29cc52848c1452c863e1432548448c161eab))
(br 124
(br 122
(k 5 7 0x4794299050cbe2a11f2f92a1c11f374955208f388ef274953abf)
(k 7 11 0x1214bc95a6a97c4c51436aad7a1fa9799493cd53a4bc4cc4d0a2acbd45c87528554da99058a5f2742d34aa8ff3bbf5433116227cb090a8f2fd7a2432d2fd3a2b2b106f5484de2e9f588b14c9cc2f4875494a4ca3c3884396471586421dcbf1943b97e99da5374b5629d3e8b096227c4fa9e770ca95cdd0a7310e52a3c5f8ee1dd0e52c498fe6d2be2e9d121a7aad4325))
(br 94
(k 7 11 0x14128b1128b2122247e434d11390a942feaa89c5438848c252144820e9b214454a0ff3ec849089f3e9c62b190479e491568e228aa911e7d1264295647ab62a11e7d11ead52c949ca2227c90a3c4953abf388fd0b584a2a93cbca68659cc849389aa56517ea2313027a2cca4f842a4e6b4eafd121fe4795e2e9273ccbc24cca8c9253cc8423cff28a2f13028a2dfe1e48547afd5b31)
(br 84
(k 6 9 0x44d11123193d423e9e959211feb1242898c9eaa51ea45e4a1eb2f2c5139b88ccd48cc851e13b52cfa52c64f57f87aa2492a855715)
(k 7 11 0x1129d23292ab515122a525e2757f310894c92505a93d1344cc53a0e23ccc4892c2465137fc555a20c23e4a7d22489ab54b210284dabf2c69a4c8a52260a2644c88550afc4cac5059a852c7c7f8aba3c479fea5a6c644ccc41e55a2b4a5478ad1333120aa54ec96421422864b1512f4954256cc48ca4a2b48998a762e9f)))))))
(br 93
(br 85
(k 7 12 0xad244485dea11dea18bd29ed13be4a344bd4384ccb4b59081e64ebd1a2af3fc68942a5bbe2666cc41952211148af488aa4e20ba3aa4e916888d1fe87a2c89a448891e3b8ef43d16795692144c57a42a9083578f248b4543151ea226bd07990bbd5a25b1350a9498a1a929314950e284ad908af3bcff8988791a4cb459af9)
(br 134
(k 5 10 0x121115569e441e668aac454899a1cb10511de6641915779e53641d32b520f05)
(br 127
(k 6 8 0x2a4d11623bcbd5294d41d52831f26885ec64d13c845bd5070f0bd162ef4d9527a8ef2a55ab525a4ec9909320e434d778834b5524dc8a9e5a2a1)
(k 7 12 0xa929aef15a989ea26ca177ad5050b50daa177836a85a22d57a16aef2f43eaa4418b14db44468a95aab454913415a2a106d778b12b449a85a2658a88311641bbc98af54b37162898ea2b531162f55a88a9bc58aa624245d62af998b1b7a0e322f44b60e8ab460a344bd0da2c552414b55e90568c566e15a58bbcbd1a2828af2a5621deaf22ec3150b1a49434ad21778b17abe61e8f))))
(br 135
(br 89
(br 92
(k 5 7 0x1d65a84a449d13a244a54195922a52ac44b49da4c15427f0a54387124452b460a8b)
(k 7 10 0x1552b47ea8433499418b141542d1099688b141458a0a73488b1244a120aa53f839a444154a509fe5a2b4a510552932d1459944394a6685fab4f52850a4141c63254dea4b5a2cd48899284a912d68a0a9103ab44f51eb2d48b34e6485051323d5521c55abf14a54ab224a99296422a57e50e0ad145aac928cd5587f4944d549929c57e2fd4209155c954a07f5fa0aa10bf50c95fa9d))
(br 124
(k 6 10 0x3ec54a55540bf2c69238a4e5677ab47f8cd2f4e661896a948aa6b4b2fc1ce56cd55b44669063995522a96bfc5fa741fd7e1c65e8f498876185493abf1223889168b3556f5)
(br 82
(k 6 10 0x2f4d13bc2e4d10eea92d8ad2e4791a3054851624abd24ad133666ab066b44414cd68abc8b55a0c928832e5521733b045692b945c15a2c3)
(br 138
(k 7 11 0x3344864a1ce57632bc3d62e2ae564accd5ca4c5cb0c7f95a4d889122ad5587912b48aad72bd0af509195052203cb34e72b4d85ccad86d1068b348f9983cae5260f34b48556ef0a92b4d19b841c84d17f891464893d45fa42ad0915e95ad15582f57ead22e959deab10e5faa42fd0555b45728b)
(k 6 11 0xb91252b5562fcab5caf424d72ef17a4b5111a30548556418b93bcf5499210b9958b9336327aaa45c921334bf24c90aac48556838caf466bbe9a89)))))
(br 87
(br 85
(k 7 12 0x1173bc8ab443bd7298a32869a34d21a5c942265a32525a50a4a8685acc5150caa58c8bd106a568c8445846686895e92745493a95a3051ea2357222ca5265a2cd222508ef1dc3bec3155c8a52af158c87797b312632111677c542f662fd17a54a4f114489126492a2aa11618a9050ba7ec54ea891224b533459061333b8cca0a5b1144a95a313)
(k 7 11 0xb50ef264ee334eac91a2778752d69a2d4c94c88912566a42c95e9212f50d3460a7319a588d18297a2f4ca2c50586a0c3a99a23c655e83aa7c89af4a5c5d723bd17468b91ea44935435729f10d2e60ebd1159b883c9e1a20f2d49ca4c5572d18288ba4ef515a3ec942f4ef4495b311525e9de8f15a9d0ef25e8988966af6622f5178a9153d492af5f33722644d220ea4c97b31456420b28d1b47d58c359293))
(br 147
(k 7 10 0xb94347ccdc24b175899ac910d83c1413b17265f224aa11628f1630d2e5a21729d5eafc869922757e2e50d14ad182b0c68889b466e2f49bb460a41444e8a2b61b4b1055e9054fcdd9227cd116abd21a68c15364dc4fa1ab50b54f9d427e1a20e9f68c158634444d7a68c7d5673)
(br 95
(k 7 12 0x90a230d24a3295a6892b13abd4dd173fce25c93751555186b513255a0c3389e7e94788c4c66ae5133111e224a91525115b313461a17b3134468c35fe112a911221ab55623446aac222a09457a86ab43a8752891aa95cc545e925232714e9fe22aff688aac94838682799a9d2b4a95cc1c4c84dd5532a6488aa61a24a38925345324f45c1c49e33cdd564845149432a5a496aa8c9c53ab3)
(k 7 10 0x19a9f115295732f3fc2e62a52bbc295de7fa0c61838a23378c95a41c890a254b0e1ab509f4bcff3bd12136711fe106bd4fa24ad8a856a1aef21a5692f92af5f24349b8a5c4d2186bbd66c910629ade15253898f922ad11072122a90c352b1a2345317c87cab4b922ad17ec4dfeab)))))))
(br 131
(br 93
(br 150
(k 7 12 0x4cacc50aa450be42d5525e89912e5fac458c5c21d7ea9105418b15fb444baf6c28f1ea0634ca352a4657a20c710b138932950954ca85f2ff24aa48b11c43fe4695468b107158d2458a552e24a4452a68a6449526468599ed2ab15fb1c5bcb7ac57e14b50a5e57d256617e4b9054aac482a958e24c59a84954bcaf20c58afe2e24c1fd7e95688599a254a4c25d8e68ac4e22544aaa4c31a22fc974aac51eb9)
(br 95
(k 7 11 0x3d95f4b0b9434c7630c731c9c4b9361e4465558699d0f33098c4d2b7f8d11a3254c58e18f3106363c95110b3419170ceb322d0e4c545544688653d5635531c366612f31c34c793a642bd3223cff24a154793887f4ab1c4ccf257c35623fd421f2ff1664592b0d569051154092b1715b0d34492aa23cb1d7293)
(k 7 10 0x2347986cbc0ce8d1e61aff2bc25e79638af15f2f86c9c31ca10b986a5e5e5785ec4c4bac51e3fc285fed131c4b9063c89729699a0d630d8ac642a55a7a9175c9fe4c44ba472f1334b0e247899a46675450619d2ab186ad4509a22728f5c8d12964b91eb9978a12e4d1149509732b052943495cc95fa11eb924a11f415cb1ca0b44578afa8c364f05)))
(br 97
(br 99
(k 7 10 0xb93dc47ac43ac8c465525e92d5c8b93c8549c4524b338cb52a21a929c48ac644a8f5254e32d58a5c389ee1c52a3dc955982be7137a4c4aa5c4952d456be8f58b241493e9a2a50deb304a9bd264bac50a12e254deb31264bac44e5729f3889c94116339b7cac2c4de2c52f2f0a8ac61a295a24ad395cc9d1f05)
(br 123
(k 7 10 0x284b52f40e72521542f912e4f94351d335f849d7e715e92d25a49e4abf465a21a32d17e91a4f3112e918715fc95f29d12e25e0a5a845afd7a17f25415a2b924e1d42a666b58c92f0de4fc9e0a0bfa8a9ea4ccc1633993c150b0d)
(br 147
(k 6 9 0x4aaa4b5064be4d147ac44f8a8ac61a68c1482931283257c97a27cbd0a15893113eafc957ef9a282a4952f65a5060b2b5c84ea544ea46b108f4e8cebf0b1a8c161a97)
(k 7 11 0x1c48f21ab50bd97a1b19023e2a92a84b995949464b95e8b090a9d22aff2e5a23442f50b1986afc4952d4653a2d5721848ca04b12e57a4b4ff26292a227f972bf9589f05ecb5628f3fdf22462e632464b588cbc4bcff9188f4be32b111942afe1a97))))
(br 89
(br 123
(k 7 12 0x999d53a86b44b924a91c142748cc357a4b4651624fc15729720a275a21624fc95055ca844657a86972b51138ca3a0e29326495639334c48292b3986b244e63a17a50c968a24af91254c492b453369131071a5c95f251c4b5254cd2e929592c8e9394ce3224cb116a9998d4d3a4c4aaa33334ae1a2c44950a1c53a184854aa4c3892a4cd4b92a658ebf)
(br 99
(k 7 12 0xb92c408197dec4a9033948cf642a943892d68a6413ab98292d5892d0e3054ca5c0ca714e8971269d12d3da5562272d12562149d22e97312220cb69102544fa45d564b330589f64a4a9a32d4cafc5450a4c8b1568ad2c4911315fa664a17f331233917e495fb5124a98cb4e24548bce55107125cb52ac9)
(k 7 9 0xbd1162fd3afd13a27cb15ccb44b6264e52d668a116b0d16a50ae486ab43453a2f5721a29d4ccb696af192274b913b0d9785ccb49d4f843aa30d2757e26486ad4971bc86868c350e12e9d12b0d49afd162fc648935fab45a9920de554c70d5fa655f33)))
(br 77
(br 99
(k 7 10 0xf725646ad246334955ea5c48d5f0512a2465a4cc2649f92b344ca555212382d24266472557891a9679093c8e629556b244950a22ce223c3197a7b07d9292a995787518ca48e20fa6392af40e2639292a9924a1634ce5a6338a7d52bf)
(br 94
(k 7 11 0x17e82c3417eb149a74435194456a3fc8f21c47a1a9f5fa2c8288693b274192d9189d434bf1628f21aa4a6296bfe669708fa484acc5190b13352e4c5928286523d7f25a98c92d4952325aac43e92618d323dafd0586abc516465a91913a1c68b255f88cad49391999afe1af7)
(k 7 10 0x4b5ea57be441466aa42b53a959393349c99a4eb17c824695568ad2726724a9d58c9c4a96a11e31a5d63338684e91f2504ccc4f222a6358a0b0d57b2452495496660e2a115325255ee2bc2be4a54d1e24d3b2728a4a89d9888f2764af77c84c84aac4872724a938b149bdc8ca4a116b54289192a92abc8b4ccce1abf)))
(br 99
(br 95
(k 7 11 0x98a5412e62711a22664a1fc994aabc7a88568842b444e90a651332983d986467d92882b451925af52a6998f749d333685edde4725454e2274611b4850619ca2a36927454867f0aa49d153690a7b4aac44b87993857d0e2a52d057e84a8c23f93b3912596a0b274551e4148d1e497096a2abd3fac434429af64a82a74e2b9)
(k 7 11 0xd11f47122ab91724ac8c2749294a795c85e9947158a5c928f73892a2a2955495e21457d4b48cfb250fa711153f91e8ba5562c90714f88f1f52306f3e91f2503c9fc6f3e86f479c49c9154e51a49d2d45452ce4de95588929f49ca4a8aa4e91a555e4b43f6732b49c37cbc3ca7caf0fe1fc6f4e896d25394f9c4283272d89d37a3d7305))
(br 95
(br 87
(k 6 9 0xd14341ed724ce1a8b095328f648c3d89da0c9df24cc32ce5276893329682c9d7b5305ec167216268a3c812e62a185159992d4569717)
(br 123
(k 6 9 0xb91024153a4e5055ca54568a292b3124622e97254ebe4588854e859d2b92a7572d124a2b431ac49f93865998952b50595c342b50d2a89c88599c34fa0fa38c94ada28a0962569fc9c95a8b25d72bd)
(k 7 10 0x959cac48115158c3458a1a5e9a2b90b112aa11b6569d09d2b5727c9a22a2ad2761a6f1424355a454ad5ca2c4e9055c87d2b456ae57a13113f253d53b277c8790ad2e6a2204b14ec9c4955a5ccce1a97)))
(k 7 10 0xfe4152e21b057bac42843fc164e115869e45694ab14152e18c43632509d4434a5b44e3057bae44a9628291621ac97b8891f4ad1ee3c962b94baf44eaa68690d4b892d4c9d23c93a730d8288687ba9c8c8ac648694924f5345d7a455a247c157208347c5c15b257c931297255ed4cb0a722652252cf79888f58c3592af)))))))
(br 126
(br 152
(br 105
(br 94
(k 7 9 0x47aec47c545995a15a559e4a612b1f3dd2c195321948f448428e3254e8ff274c723d2a116ff12e4f8a5c7cf6c712528a3d5abf0bf9b9fe47c56bfcbf298bf47cf615a732221ddfe2fe8e8947c4c2889d24a85688711164993e891a244da46a2b4439266508b5693eff0954f89f56b1cc218f550b32bcca56d16232f)
(br 99
(k 6 8 0x4c86755a545988523e7b55a742f8870c2994aa941e4f72554a13ef70ce955595d14a92d2c92bdc92afc30a5532ad)
(k 7 12 0xc32ecab14a2149523d2b2b57e9f0855092a23d4a032bfe26a11fe55a55762544c99421d429d5fbe40bf3295b374c94a1064490a32a653a55acc09513e43a15fe21443c551ea12757e284ad039a849523e6e44dfe995d827d0a4bcca9908525e654ca75660f74b0b339913130ff5da5556d1)))
(br 95
(br 99
(k 6 9 0x2644c8e21c55aab1555d871224ad15a44d0d566309b9949390a9d6889d388959b457c547b4a88d2f4af27572930754a830a5442a755612542b44ad0872266e2a6f992842cdda2652aaa5a5532b3)
(br 94
(k 6 12 0x2b456bfc9d2e4278a4aba4f1a2569725322a8f156679b9fe3fc9d2e48f4bccc5c93a55c9c4c8a9a4d1e4e9720ba7922556af)
(br 104
(k 6 10 0x17223d5609e9923c679b9157fa2c24c7fb0d425c88b26c494854eacd32f713a06549967374c85749e66a2b3349d56af1425c861234a15589524eab05f2cccb3722645bfd32bb)
(k 7 11 0x29af7172bb30c7fa64141899edee19c939ed76ab1425c89d26ab94b8568c350d43357ba7c2ecf74c8a10955099a24a3d93733a850af7558c327c994cc10a514993e19d5619532f74eacc1ee9399d561257ba4e714e850e8a25e4af709d2ae4a132652752f4b156bb17623c9d499860ea4aabd57275088b0a5aa6654ca5caf09da5accab1fe55aed5af9))))
(br 85
(k 7 11 0x25c7faecc70c32ecc7968cf271725d8af12d15f274aaeda22b447ccea1a558f59029bfd164b976224ad0ffa1a54448f63fe867963d2c2f51e2f4b97f847af52e2e4d111ebd938bd3455e3e4bd09957b45771313e2855e2bc5304da558e6718e57850abcced19bb345786761972224952b58ef7)
(k 6 9 0xbb31c23d2abd14a4a97ab917252ccd2e41333768972f7598971f268c9cf761889a6417d2f335134cb447f8993fe962ccd189cb576a1))))
(br 146
(br 124
(k 7 11 0x18e03fa5a747b95a31d7b555f89d6983895a9734caf2fd93611a62bd925f8d30c248aac55afd2a56d042acd315aaf89855d2c55b4c55bdd8609947b4c2be26ab5d87b9a630c934e9f415eab1a68f3a8579ee699d45d4ed157ea10578995da3cc70997ba9693a757e264bf2f448942264bd57a3cc7047a640cb694caccaa48a75a615a2fd3a2ed2a551a6579764e95b591a62ecafa99590cf4193a4556d1)
(br 89
(br 104
(k 7 9 0x2747ba645c9224dcc74cc145052226f5166a84565322658e1d49327cbd1521567242a653abf091334669cc5651d5fa0a8b8785fa649d63aac508ab4e8ab4882fe9297a755325f3710e3990a9cb1d32d3)
(br 160
(k 6 8 0xa50c92fe56a90a56393b490654086997e5599cc29509da797e33455c766a156d343e56a11a6438699852a156a11857ead)
(br 168
(k 7 11 0x54cb921e26ca998e6553e0a649728122e34d0f2fea62e45e9730f34c274a226ac74cafeaa2e4bd17e999684e92c4e9dc87d4c4cb1e0a44c48c142ad0a4b98ebf12e63b35927110217ec34e9565c836afc5ca54cd9584a97ebb12a5fc3c4ab4e2e156cd2e66aa1)
(k 7 11 0xd32e4699ee2bcf7408879365fb0d3a3dcd35589d2bcf75ca844b956698b9829921565f9a71720b350e454b24e21947baacc90f7a7c1502274b9172ab2f45cc142b4a95598ec905da9422cf6b98287d64a04a294a21e7b5ca869361))))
(br 138
(k 5 8 0xbf19269c5c1a6c7a08bf17eb950d245088f31cb95f84aafccd1734906766d055618ead285a6d1)
(k 7 11 0xc315661aa4408ab488612a691569515caf4968ada0aa22e5860e230ab5a6c70c22a455986952a2b9408b950da42ad2a61887a84ab41572156b91221070f27241c150214fa8ac2950774ad4fa8a0542bb8b810681829a76110f177054095a5cd44558ab3391e34d5b415e882a048288f30d2a56d0430b4d8ea5))))
(br 137
(br 104
(k 6 9 0x4d55eab15613abf24eab9abe43fcc35083fd16a12bd7e285a623a20a8b5cd243ba4f4155c544d51526a999b89910a9d5f95625a9925aaf8289aa74968854466e992ada6b3)
(br 92
(k 5 7 0x222ab10595888cb57a9708f96a92a520a50c5450956828f6b3)
(br 86
(k 6 10 0x111504454f955aec4a839a6566505114557ad315611ebd698bd8a888a82bd2644ca747baad6650493c542ed57357cafc34cab9aa2a25caf09722e6aab7c88b25e0a9459be6e7311f2fd164baad66c9)
(k 7 12 0x34c84aac829a655b0c6995620457aaceebb09d1eeab38afc13abf17e97cad661a6ab22aaf1a6c3256bb2568aa6abf7c9150417caac209ee6995e3dd0a414fab301173555be4b33b88f3fc8b34e56c31f22048f2acee295150ab69be656bb0c32ad524a855aa62a455f21eeab59afe92a1))))
(br 143
(br 104
(k 7 11 0xbf2ac5fb4c5f97a1591ed2a829cc579592558f43558bd1424fafda6890c75f80f2adacb1cbf2722be6acd558ab2fd86f903ad64c7116cd55822d562ad3b0f06547532c75fa0a04590ac74c93abf415a6b3)
(k 7 13 0xc317ad317e82acc810bf7c84b56634e5e82b0c1127c95f43558976181dc8719d570f599a6bfa4a84444a59357ca22ab63992272f95f844556c73249a9422acc788afd662227917a444a159afc9569ab439935294afa190f22c5eabc973d9056190f21e63c140e705879ed66b9))
(br 92
(k 7 10 0x1eeb30f747aac7bcb4454cd3dd260a166a4c7b598a6a2b2f619113dc8a92e4e4f6cd55c3c25d26618499ee9a344a14e44cd17118aafc515662f4b308b3dd03619c8c32ccf711525d56618559427b59c3c46902455425990f52aee9305)
(br 104
(k 6 10 0x126bf17eab1a64cc9334c639ed7e335574d20a12661a3cc75f866c455617e9f2ada71507b92ad35e8cd5d887b35562849d08b3361e0ea991163da548d5daad7ef91ee668992acc710a9d5fa0ab3)
(br 86
(k 7 10 0x166c71115e98ed3282166972ac59b1cbb87941455a69521e639a634c55be42933587acd92f708b0f95d98d5625c45c544dcfe455164dd534b9491ff5550576f9498bd223156994515163b249a8aba4a8455d045e9324e88b5589963d5566bf)
(k 7 12 0x7d0bd2fcf95596709069a060aa51ee82840a6e55acd9a08b558714eacc3a8d38abe57e0ab66a12bf1f28491ec32a2a0a12bb4a87c855a1566f70f759c14c3212454a52ce0abb23a9a869976f9a286330cd30a0a6ef755acd0a22e55933094a84a8ab59c3e0a1a68f8aafe92a1))))))))
(br 86
(br 105
(br 151
(br 99
(br 79
(k 6 10 0x4950914b212422947b258528f72593d3429485318e63d90d3aa4b2324e8494d266b22244c9ed7e8bcc41f4731d66e2fc8b116971ece22fcb19292b15)
(k 7 10 0x2629917a2cd321159295cab9bd4a8b15b3184a90488af62a2924a9bd4a8f13249498a1a92d7c9894a58d2490a624864a99379331622c54b4912198a4a9931a5c8492186a4a2b8c92946494ab30bf93a5c46a4e30a3e9214a46d25255795524e9547c18527a5a1e91c95327b))
(br 89
(k 6 12 0x4440bd264b19ac251527d1139cdc68a421ed6210ad14fa74445224b89d244975888b64911464c92d53f0d)
(br 79
(k 6 8 0x26a86c544ea1b2713a455310f2b186a5c4964221a9bc562ec91173dad4455119b8d14451e484648f331465fe0f2b1345214443ccc61abd)
(k 7 10 0x4ca3eff05dac4c70d11e49cad17095a5d92133234542fa2abb49aa412b15262991fea55d8ff2750d262584ff90a657e8b24623cf624e2ad1051222792f87fc547b5f8446565f22a21a6342afd2612a734344c5263dc5d5e2233726218e4e516230d0c6ff4b8630a28b10d31c9c556b6988790f3558ac451ebd))))
(br 136
(br 99
(k 6 9 0x24f312431f09f5897f2b11595890d363e17abf988aacc515bf9c4215155592e4f89894a9f7b89723c3aa2a9f5fcdc4c899a15154f9334552e12ebd22a9f2657e1670d7b8992cd1525c3ca964325)
(k 7 9 0x2c42a51ebf0ab13e5da3e4b211265152e44c90c7c7bcdce644d212430f1ee90a7d564dd253dd2124aaa94a98c4d1ebd0b3459264553e23489a2d56494f747b44589455f89f25e4228abd2d4515555ec4c4fac41ec8f5e9264fafe4e2f45eafc999319ba7c10a9f9bacdef0d))
(br 146
(br 71
(k 6 9 0xa094190c9c544a1938558a193d7e4217f273dd21a6a5c429213dd8ea51765fa267b8a12ee42176951929f34442af45e8734cb1e4f31141288c2508c7133a7a1e7718f27908c7255a315)
(br 61
(k 7 10 0x10d0bd2653ec704cd2d8e53d31a9c8412a58b1e8e13f0da7c545993e13f4f8a89327e4247c599170f1ee9f5591504ccc6969cbdc4b93321639844369e23ea7d0445e9231c9d4c95f4b9084ea7c63afdee274a0aa6c7879dc648bf4a845556c94f8af27c57aab0d23e8793eab5e89121e9526458a429712a9084c94d629f242af12e4cafd8f27)
(br 51
(k 6 9 0x17a68a4c578bd4b8bd11f90a64b1599cc458bf4b8b317e37a5d620de9764855562bb325270d132265662647ba9516c70c72ccde1164bc863e2f4c72551518ea5095458952950a1cc8548ace1eab)
(br 41
(k 6 8 0xc752a2c15cfe2f4993bacc8f97e31cde9708b2f8de4b88b264973baac4b8b37b84ba2a529fc9aa1a6897a855888522c86a5d7e9f)
(k 7 10 0x45d37263274f89d4345fcdd265f13e162735e864d7c9f2fe1a63a5c2557a589322fc428e6f74facca4aa251d3550642544b12a2a094958c9c5d83e9e51f63c869a2ac931bc9f1ee3f9184f8dec7528af0ee1dcbeab0fa3dd0a9f1594a8acc3d627b84c93e7d908fd6757)))))
(br 74
(k 6 8 0x63acac911e2963e32455ad6632118e7fa2e7a887a3e5645c3391e6122e8d9bc544551a2cc7b071186b2ab5a827e2f310e25898c8f649512b2b1246ab0d)
(br 95
(k 6 10 0x1fc4ca2c0be9b98d0a45a7c25d7a484f54c99c29a9f2f4b18c8b1868b331cbd11a498854f97a5f98dac4853e2ab3113f193d58e11ab1869ec90ab68a85ecde628f)
(br 123
(k 6 10 0x2428b2a498a7c25e1a48c28a9632bd099448f62627a93444d555624298a248ca467b4f8266df31479194854ac70771ee1e10ac90abb7c653eb3)
(k 7 12 0x1152d444ab6455925f1768aa3227d6a71132264c66894a478992684658ea50d2bd324be2d4e26b1232ab315d898a344c4be3da44856388510a7b4f842a7c4650abd2aa43531acb1d2e2434511948cd4379194fa1e855981ed2e465174fb1d4a26e5f17a1dd769325c63a362ab1)))))))
(br 89
(br 99
(br 100
(k 6 9 0x7aa544ad445fa2c48532af132f7031a6b214c884a43534ad0c25498a657e9096325132296993d8de0df5f24298a64ef2f)
(k 7 12 0x4ea12b1212222872aa7b4a93a1434be8a4acc50d12a7ca432523a4c64a44612222309ee1f554cafc2aaa0a54ce2951902649539ac6ab098f87b9ec245621c5ee4a99c7b8851dc4a9ee61338ada966154cf7250f64ac42cdc90c949533c44214424e691588a5213554a890abb1143d0e1e3dd59091bdcc325087d652145a127bc44186964951548516254e622d0f437782691528661aaa2caaa757eab))
(br 85
(k 7 11 0x9544caa8711de8633afc16290a12c9aba5c4892e2c492a329133895485164661225509039ac50a6724aa8a129722d920aa43a2da210e9527426915186aa8b5fc3c14b254661e1cdde22c4fa15920ce850f618426aab3933a2d7ef7)
(br 78
(k 5 10 0x97a422bc9799a1e1c52128539257437ba4c999ee9f07799a1e7bac443d62d1)
(br 134
(k 6 9 0x2bc909627bc645783bd2f33ac632bb1de9794b90ad42428b242afa58671268b2be660ca9312e9f2aaa59edeebf16217e4bcdf3345822725aba5f21578aacbdeec9)
(k 7 10 0x92aec7f24a88c3c5d94a648ef24a88afe6621c88a651d87a2c264bd4b8b52fd2f5dc2445511899353465e26a93222bd5fabc324bd458fe2bc7f0febf3445f8aac452ebd498d143bdca98aac5622424af25ef7a29130a2cbe12b11627bb454244d375a9091633343c4fbdc0f6486af13579432c52f999137bd159273)))))
(br 93
(br 145
(k 7 14 0x2fc58cbcaf0ff98a1a272bf4be9292843d623c97eab3bbe443d720674ae72f925709263217f8ff24c98a2290aa2bf8681dcb0c26870f3fc3087b3c86333afd56950ee4a94210d43ad532a90871fe674687fa6c869fe993c9511e4a79fe675595ed1057c34ff4b892c3cff55af42c51a19cde7f8a1c25258784a9314250e8d0fa979789512aab256a1863494953da657ec7)
(br 138
(br 137
(k 5 6 0x17e77aac55868a2e6e77d0c9b8d1a08d12f6332f)
(k 7 13 0x1fe77aac212c71dcde1453643cbf4384365e634b8ff0c6975e92f19c2e4ff3c94d4a3fca79ff570775897e8f55ccc5c858c3d1a26e47ac5425a85ca54c75f8aba3c45c3c2456222c734a9373cbbc18d2a43d372e516bf55d0c2e48d588ff2e49b972af87937212b15088b1723ba1c5548d38a5429f43338a79df4384ac5561dc8495e951fe3fcab5090d5ca2d7e93))
(br 124
(k 6 10 0x4ac9d2124f132568982ae832590855c4ca0a4e4ebf2427a8b11de24d2b5317e2562222d090eeb12fc909e686ab3fe570f)
(br 152
(k 7 10 0xff44ccea188b49d0947847c442fa4b2714389c2682ab17a44c478beb199a431904bd33214587b4aad424e960992fc347f875558652d53321458630f2909559597c24b13a59ed2a09929ccc9cd0d8ebf)
(k 7 11 0x77c8490a1ab510d31e4e18f2552e42bf0b59788f24e4319090c643cc945f92a48516445213ccaea62f4ef2549aa4a22c7942642ab099558993cb1c5aae6870f10f5897e496420f2ab05fc46562fe4a9090d9798e662aa8cc3458af41ec8558bbd269711155a3245c3bcc72f64a889e463ac495878a1b1c63c6477aae42a5)))))
(br 85
(br 99
(br 161
(k 7 11 0xee9d1e43387cdd5161a2774ece429516294294954493f3111d4261ea5c8cf2611212694a48cf227c4fac4bf31a1458858a352284887254234c6bf45c544c5154690f425154a8d105592a2a95125879e69611d919f30f0953d891235f30912a46a13155891924a791f31f1594252b0f079688794cbbe4273)
(k 7 12 0x232f719c1324a9547993c944352593a567ca63111224e5f24b91910a4bc964222c855f921494448ef11177a130f3dd348f93f3123e77a4af939d4c439223c912445257c8871e54a24af91114891b15294ce4652b494495f24262a9f3feaf3310f3de4a4dd1f22a7bc96ae24495222272f792c3cff47cce234951253c9ed7f23))
(br 123
(k 6 8 0x12f0d1239cbbc7c89f2549a22eaa47b242541ee469f428a5a227b3e516bf24223c48a4f5586885244a58c848a5c77a94f910a48c8e4a26e87c95192324cd4592c8e22bd)
(br 135
(k 7 11 0x8ad0d163c962ef0ef8a88b1e64a4548abbe229524248dde10ab14e5f2454f521290a2b4322a91c952ac922a45b445464a10a3c917415462250d251a28728223292a2c77a19e696465259088aa320cf234564a912322a6671e64a1e57284a5d62bd0f63390919d7a4e842d34f9266242b0954f5474b9a1c5516bf)
(k 7 11 0xb9079a185cc54f9aba7c7ca2a90885456268f22a90864be626ff014c673097e6223c26a9097ede33d0e2abf0be254d13795722eac9ed3f270e689a4645666163354f87922e1a77842ac4588e29524255c8f0c29f99848531504f2f90ce544e29593c959224284d5c3391e162671e509a4c9c4253e19dfe244510f2b147ccd7a97))))
(br 73
(br 95
(k 7 10 0x6494d4f97af71ee9d04ca2e7b4a88aae5272aa91bdd7a4dc4ec9c5ebddf27f13a7b87bc34ff25e9d7c84e9d45c8714ed353e1ff092e57a9711547865505154a8751f430c5c4b87b30d4d7aaf29a4e4428ffa1ccca19133dbde621ec2e57a86a432f4b90d3fd3721e9b89d97a5df25547cc4c9bc345553799a26a1bfc0afa1a5e5198a8288ae62a8b)
(k 6 9 0x3be26af1ff0f1eea4a664355f191ee44cf72555e1df132c45ebdc5e90d57cbd2eb903fa564e11e5ebe61e163271f21fc8b8ac5c1fd2abd1f2f74f886a4b21091c84a5a4f31454831309f98bdd5ec9))
(br 100
(k 7 11 0x48487c9490a5e49c87d4e4a730739392752d8e1a47118e5ea43254bc348e292ccd2f3125622c93c961a0ce9516231e432524a86cbe662c5373fcc7a1c5493a1e2c6721c5212c41e4b193c952f39871484b112a0f28f9083ca5d632521a4864b2f998ff242c71630fa1be427e5e4843b93e2658f2f3c92721e6392e7112f50e63214a96323)
(k 6 9 0xb1a99494944556243c666628a65097bbe6657c34849eeff91af439911496467c87b21d4a10f1514b0f099978794383d9cdee4ac8d1a4cc29299cbcf32310e4aaf52ec7)))))))
(br 136
(br 71
(br 105
(k 7 10 0x7cb1cb52da388715f94589af431cbf54859123610bf4f9c57b2507ba958e262bf44c54d4af75ec64234aa2fd0a1128512e42d7c4890a9f10aa91193e91232abd7a0e3312256b0d092a62854f85e977254c915548f730c27cf792b1d4ad1)
(br 95
(k 7 11 0x3449598bdc92c3c92a1a16a952f663270d14c96a43496cc52abb089abc855e8755c855a1552266bd30d6a891624c498ccd7a0b599c3418e66bd61a5c2870f9084998699a5454c944988b61ae6561570f31c4ad62bb21e30cafaac9f99a2caf68c545d8d10c6579f5624955224f0d0e293cc49387d7bc957a2a6af2acc32a689926f743c54d2689aed2af9)
(br 90
(k 6 8 0x2262ad2b2b0bb4a8f72edde1c42acaf89a257b3107bd4d7a226bb43cf777c642249b7b899bde330d)
(br 85
(k 7 12 0x8cc34212933b9154c65695159163314ab4425e1a212974a89552887a54bb68b0c10b31898854e5154a81e5139892b334b90d3440ab31a0a5a955d86528296a552121a2a513135794f4645894ad1878ef3e44bc3452c65eebd0f7369312a8af262bb3a896cc495a5a974a88b09777bdd4a21f2b3be2ab9)
(k 7 9 0x2ec4a895589720cab15eb0c5e97612ea5638215625ea5c5e98ea599852ae4bd7bc64255622958663879186975e82c4f752b1c4b94abd8c8589f2bb14ac36892525412a5eac6560af3ca4ddf15295730f)))))
(br 61
(br 92
(k 7 12 0x4b4d143455bbc25cb52acbf4a92d68a1a09596a5c96aaddebb09346477cb52e17a935fb1c5f8ab2fd7a2d4bf0e6ab958a296a29eaf5fc8e1b2712a1d54a4645f99b255e847d2aab295a22944a97a2f54a932cc0e52a25c4a9bcda3448b15939a54aeab95855966952728aac5df0f)
(br 134
(k 6 8 0xc72ec226af5ec9d190aaac4aa97aaf93893d55eebf24e7b97649cf75fad418e9325cca429274e427e4e97d157a27d6ad3)
(br 99
(k 7 10 0xbd17a1eeef52c64528b11ee2657ebd38c9417f3b4991a07587d5455bbc87c953219aab24ad352b4426c8d918b12ce1e132bb24a98a4c98acd7e21f2b47c9594da992d43d15a196691c9454d433be5a4b4f75992791cc55695)
(k 7 11 0x12559912d30bb15e4b8f2bd878b1264bd5f84957e7baf63213252c3da2810d35e824ef95f9debb17ef74a848af47b891878f743d9a3dd7e3bcbf5da564a3bc778cd8792d7baf6322c4992944c8ef4aaec8fb4ca98bd1d48d19aa511695a08bf2c51529445a567624a4a9e44aaec528bb2fd2a8b14aafa1c3da2ab))))
(br 76
(br 104
(k 7 13 0x6397659c3c5d9664cd39139459966e15f2714d4595f33166f786857c8cbb24c43d0ab363afc3c857c942b298b1cf2458891314a9e46557cde6617e6703ca54899b91391abe4e254a5091a56735526ea1c961e26255cf966a5463a965aab23e5589f2ec32afc97ace6e16621d4b370ee21e8559c958ed3)
(br 134
(k 6 11 0xc70af32890aad8e484af4bd7723091a5576b50514ca5aacc33a240f26533cc4338f224d2e578955dc8e661f24bd4455526af2ee4e112ab17a930ea4a8ca5aacdeebf)
(k 7 12 0x1a634cb539af47b97ec71765a97e4ac33afc4b46795aed5613747cce96aac4997659afd8e951665d84daf44aaec5dace1e1f457995a615e4baf42ed2e7c966815f8cd255562cc48d9a5eafc10f3392d43d21a1a94b348d565fa558f25)))
(br 134
(k 7 13 0xbd2ec3cb1c4bc55c9d860ce3ca5d7a19c559e58e4852f5dc8c2cd631905e962791524d9565992e670b35e9528b9984ac8e4ebf18619d7e4bc4c66ebf458c3938b325576b50796397a4c49caa2b35f94d2cca2cc56a4c49984e57ed19ba5eb38cbdc2cd674f89727c44966a95f84496745978b51264bac45aa5e9f1264b8bd4fafe4e2ac9f0973c91a53632b111246a32a91564fad5eed3)
(br 104
(k 6 8 0x43cd3166bf17e938bf5d845acca5878c3272b32fdee2fca91625ea7ca0a9aa569cdc2951a24c58acd7e24aa908759a95a6c7)
(k 7 11 0xbd1cc34cbf5eaac5f94ac717e2f56a2fd8e4545dc24f723e2cd7e6755a542f66630cbd7b98e30c3c8799baf4c7878b12a4bd31da62c4a90931eeb332af45497a4ab1d7e2c4a90793de6e91a1ebd13750e1e1764322cf717a6397e5d99e82334f29555c942fd022cc9f2fd564957a156b324abd3be1e156ef7b8cd4bc59912bf0cd2c56652c3c4d912126bf2ad66574ef52bdd8f19))))))
(br 76
(br 146
(br 89
(br 99
(br 104
(k 5 7 0x1214b4a5096c863e2c61eab0e64289121ce220aaf47d0f3bb4c3b84f2a445aecea25e87da50abf)
(br 95
(k 6 10 0x1311eeb1484ac836ce485184bb98a543dd332eec213969a1c93139369ed624145498cbb909f434c7b3e9514e521b683393a368338f72d486a67dac9492927ccb4f74868a18496aec752766271)
(k 7 10 0x1dd2b25c90b24484b1b086f95b4c9699254e0a4bca8a421d6b30f959050f796992829d4ee32536711a643d5664936951218f84aa42c94d8b125e87d4521958672bcef4bc588b14acb42eca58299218ca569c8469bdc4aa42acc3ec265)))
(br 104
(k 6 9 0x55afc127335fabc2d2a9ccd2d5faec9695625a9d97b4c475594be6e4bc589ed3a0ce39a745fa2c399165f55c3c1952d09fa588396dbd7e4b52f69832d6531102328e7699b81ee9652ed282afe1af7)
(br 93
(k 6 8 0x10f21f05142bf12d50832cbda65fd14829422c477cb443c3d2f328a112f286a2989957f370655fa0b0d)
(k 7 13 0x13132a5c4e94532b4c5e95e1dd2b3d5a60ef45a5440a1b2f99a1e2bcd343c34ca5abeaf3ba571390b242f46596850c855e2746713b2f21a37943558a89c5312866e4365e8b0fa5e9614c52132942af998b15442a4ce4596157a04255520e25545aac38a761e096dace21f65e9d69858913389572d0714e92186c143d95112e63287134999418e6e55a85eebf))))
(br 93
(br 80
(k 7 11 0x12d48ca524e43e4751095968818784a8d344cdb2d9889521e8152c5cb484ad461e2266d2561ee629596bbc3bce63689b97d270ba368791cc7b32cb6624dc968571be1f5391b440e72d156336a70f3d88b34c2fea68b8ab77cb66243c77a1e3bd0f95a9eab52c84938af4bd459186d2ac3991745699452425faae5af9)
(br 150
(k 6 9 0x25498af47305fa544baf5628f122588cd38931484294c3611064acf6b14aaac25cfa2949748cca242a525d23959360cb21152712c57ec717e1a7313e51e2fd8e48c1cea693be42a9ec3db3556d1)
(k 7 13 0x20c4ad314a9a24c4d193a46ab1a249c93b46aa262c70bed118e6882fb443db1e627cc9d213c87b48c98a46c73e463a6e3d8da7ca46d132afc4a9561a35512768da51e0f652a5447af447be4919f2d132b4c1c4f21f4654b8909f490a554a1a2ab1a2c791c3c688bd246c73d4a8962953461e34463a964305)))
(br 105
(br 99
(k 7 11 0x2a42bd621c44b8ad9054b21053194f67cac6c227ca92c6567d2621627b296c295a543d8f906dad9ed62036d6d627b4a87b0da56c537c92e0da530db5b3dac4a938afc1274a8ee7b91f31368951dc3baac478eeaf3d8af23c9ca4ebf7c90f23d4ad1)
(k 6 9 0xa91214aaac2bcfa4a93a3283e8ca38d851e139b0a3c3da7da2bd1315e89cc8da225c8b2c5f206d68abc15f277c92ea11217caa51e06558be4f515216247cb5f2712463dc388cb39107277cb453abf))
(br 85
(k 7 10 0xa934445d21509214a891d5c7b68abc2855e43e464bb242a466b46463450f4590d13e95c8c9192b669167b11345be5ee143329b489be5230da919ed5ebf099cc5235f89891f91b347c8cd1b4f61ee46bf3881e6873114323e7b9ee63230674993148539a193191a952a1947b0e6338f66694a9b067528f63353191a54528f643e664c6464b50fa19dda2c7)
(k 7 11 0x194cd324d119232848e0ab13e852c14c94a8af68b1c2565ea74fe194bd4b8bd28697c8c184caf925c328c21f4da254aa7b63831cfa7b0633e92abd12e368c7919955e1ee7f22c9750afc3687b153689df23579236482be46c95e8688cb0d21e7b85e9a353579ec3dd0286c8c2be4e2bc8b2a5eef95f92343c2bca991b242a6a1a666d988bd17aa97c85e8d13dabc25763389a2a991afd8e9b)))))
(br 134
(k 7 9 0xc92d4bf1f33316a192a9638f94855f23091b1c639a2af8289089b98abd9231c918d14c64e48e42af5fa4c4b8b1cc56a3e5315f83ed252712a3ec8646bb2925f96a648bf0bf57976b53246898e1f57705909eeb3)
(br 122
(k 6 9 0xaf324b51f23e55e45afc3255e1318b92768abd7e9316a2845152d49d42f925a93b457ed312d68a8ab3)
(br 104
(k 6 9 0x1422ed275f92b21f3744da7354b41669d3fc3da6291966c75f896a748fa62c723eff69c849b88fc858f05)
(br 152
(k 7 12 0x31da7271a6214655f8ef2ccd35a829691aedf3451767f85fb4c59aee6f35137a48ff0bbb4cde6ab55080cabb0af2fcca47b4e6b373fc24cbb2cd7e2cd922c4b369b1d2b09166166c90732ce8a7fad696176ff12ac7918a10ff5a9c417eb57f84ad4a7963a55a721)
(k 7 10 0x12b044da6af18eb32ee0b610d39b846aec5fb4dfe2fcbb34c4257eb363ac45d859c14c9639a634e3f2101cd673714559b244b8b3578ff4587f92a5ac252169afc4a859c266e256f92ce8a42452a47217faee92a1))))))
(br 105
(br 94
(k 6 10 0x274a52a44e83cc9d152ed2b310fa5120a25cf93e893cac2d9dd2a911769398e10aab17e9f98890aa62a2fd2113a54d85f2710f94c50a4b5222455657890a4f314e88520a7b9654ad1)
(k 7 11 0xf92ac1f35331d5e0db27454454babb1ea988822627cc9d22c955a5464a7422a955592707993be5156192134490be44bdf22a6959752a930959088aa55a27caad764548ab44f91156883ac9df2c311542a7d7ea10a27c8f913a689458e3e43e8da07e7d3d5f2bf4f85d3e556276f90f54aaad92a90a17ca424e56949da2255211f29124e4e55ed1061159146d2d143aa58ea5))
(br 97
(br 135
(k 5 8 0xb15a4b948458b1c58972bd0b16898e2845652ab195a43151165e98e2574f4e5a253d4349e42a5)
(k 7 11 0x2949ba84c9137429138aaac2f4b92862abf1422f56243458af6d2156c917b1917b2d3b92d17f0d17e4b562bd5ca5c25d62102488f938af44b57a4aac48a92d4aae5560ef2112f4862ad13e542bb0de3e5156484b52aa520ab92663c9334e8951c46596ac52ec71565f8bf4b62a324bf17e31cbb1cd632d7c8c75290d31c414bf5e98e2fd0586d442fd2a2c57a63a74292b1638b15e8bf256b17ccb52f27))
(br 93
(k 7 12 0x2fcb92a498a2a7c82a4bb2d4aa841a290cc468a43153e5423e5524852d25c49e6ea0921226ef0860e4bad196cc43b8a13464e204d15cc5449e8296be52aab0ab233638a92e7c8879175fc54fa17e82d8c4bd448287755abc3452b45cab8a8833d8bf2adf24bcb52ab110f58806b198a9f23dac48caa5064b9451633107958a0a89a4556bd)
(br 85
(k 7 11 0x21e8b2bcb11161a3273e51557a84879ee5792a7caa4488a922cf9122974288b25d2ac924e43486abe2a266939ef3110d57c5418e56974a887a2c54bdd4ab90b98a86899d4a12289a4258ccd2e26337485132fc41495529730f458689749519436afd051624d953211152e90586c4d5e14a7cccc5054a7cc4deebd)
(k 7 12 0x9d2e464af45ebdc8c9a23bd052a65c9630f5e8a90fabd64abc272a58284aaa42147d195f28aac592c70b12848ac3cfe3e5ee2747ca2ab16385897a4ac545e9b55ebf012e9d90a0aaf15e3e53ab164845592a91527c8f74993ea109f8a8f77c93ab15f90f4850516248432ac6a6484f72c6669718e2be4e878288ca38b1d0f1f2f7a188a8daaf498144b13ec549799afd7a9b)))))))))))
(br 137
(br 126
(br 85
(br 68
(br 124
(k 7 12 0x1350ea4fd332231d09fafd4652c5f9cd164bcd55b55067aa727a081ef1d42b24bf5093b78d247b91134d6e2557e64cf424f418a8552466a22caf14b32a763ad119e22ca32bc28b4d6e51425c8b2bd274114b4595f5514352a8aaab4d7a0e6f71e25743dd2dee8b23e7b953938cf9fa8c45a7e1b455a9abd7f31)
(br 104
(k 7 12 0x4e9a6a991a26b0f8ed24459a7111a68e88eabd7e990e65051528e7fd2c3abc44f63e9aa5a8ec3d1625a98af5a62f55e7b08a3d95350493a7e50a349aa829d5fa8c13d270cb3f519a620a32a2cd32628aabd7a23a8b135a986f4d68243c54a2b378eabcacb4ceab7)
(br 94
(k 7 12 0x1192964bcb6c24fe2217eb722c972be63531354b6c24652d888a9a2cd32be627b043d3f499095fcad275693f123158c8bf3bc2fc6152c854567e8b1579f9de47a5c0f65f10a8f9f88577b4caaa2a4fd279aabe6341)
(br 89
(k 7 10 0x1118ea82f7042afe822e41cdee52516bf8ed5c2128533e8221467a763a1dec928227f5f45e3abf4594169d0c26a9da0a3a47c4463abf0a09dd7e27cfca0c3d1621f4169adc4b4cf398bf098cd696cf7b85bcfc504f15bc3c7bafd1623f3b45da67b)
(k 7 11 0x1ee878f64c4f1444458eb4151afc1ee961e2b952852ae4c913d466bb112c28ca92f19f857ae5023c5110f63c546b94ac5ca0875465613c5112aa9e90f3de56214519d67f415f878c54951e288a9572a902963296d8428cc44aa33115c887cd44750aa14645693542d0592ef)))))
(br 123
(br 124
(k 7 10 0x2f4bf0cd9ea4a988a319ca9a09350ce51d051115f0673095538d4d9b315fa5498842a4a67b08a32943390e59a167a1619a9d40af099ea15921354953a6512752e629524a57ca5863518e7539887352e3a755fa845e82a695989e40e73532a8422e96938a5cc53711735399c57e4d47523a852a29a9c592ad)
(br 89
(k 7 10 0x17e7314123a85af9dc2b63aa0a1c17e858e9861cea609139ab42763a244979a9c4285198e84a942bfa0a16d63f050b0e6a15a5fd7c42b3e3a0652be855fa845f99e95a0842a85314441d4a5215424ad042fe82334c32fd423255b35a999c9f91d4d69623e87a2c6699c215424c4cd4aafea6274ad28296a559e7b)
(k 7 10 0x54e624c410543413dafc8e9728ca222e52e222b952819abfa0a54b967aa410a7b5091d19f355684099e369949511e51a9572ef11938972478952e4ad4b8506328f2228cab54a1539fc64a0a92952329da6a88ab4f6bd)))
(br 57
(br 124
(br 104
(k 6 9 0x9bc76964dd2737d14a08651e6629514249e83150a9c7de21e48b274d3a5927a0c94266ff49e82698d32be6e17e6692b5317f6b0b3459a64ed0c4885546ade1f35)
(k 7 10 0x9d2f4bf13343caf6687fa2ecd5d8929313caaa711ed7a1e249d4b989e4519842a74b98887a366a715fa540ff51933299d492a7a85648ef1dc33cac38d4c2be4a9ec5c9591669bfd761948e91d424ca8d14621cce7514b98a12955fa8448891599311c4a0a457a2548ea561d4719ac3c4ec9d7e07722cf2f108b4990a3aa845463a5864a5866a7164845a444a91678935879c576ad))
(br 89
(k 6 9 0x11d068c7ccf8e91d8bccc45dde0aba75a31d8fb4c245a21a2912559e50c2449567d042456f35a99351358f89567d4cf64649aab434d2da4a6ad133c3466a284d196d4e3b0f)
(br 103
(k 7 10 0x19e82952e40f646ae5025453741448cb52b1700f74b4acb5762b4b993bbc264911e55a4152d079a5a1e54e5a7b14749d46338f7414a91d4c52d25b1f0a0a1e67b1aa22e49196cd51a4d493c5c93d4d3ad1)
(br 138
(k 6 9 0x7b5044a8a11a7614c4ee28499a1f614c5173526aa08a095e69cd4ee4d49a9eca4c7498a6e3bd0516d1149476be2fe8f2b1728c8bd6983da84d12b4b72f682ef)
(k 7 11 0x32421f4156af421e8b6888b9a90f9591f2bc82a6b0fa99deb91fe1b4939ed7e15a5797f4107b25e3e5f95f535e87b0f7530af116751ff2ba091fa9d148ea822fc4ec7ea7250afb19a62fc3dbfe9693cd5a206d5087b4aaec688e21ed2abd11a4aae5df31)))))
(br 178
(br 104
(br 154
(k 5 6 0x552f45064a9d0c238ab44b9411559e8d19e5d9374b89d7c84b96667a468265)
(k 7 11 0x9115a246831513a48887a7ef14593f5195122d762752f250f15062a0971b67f054565641465968a115a4e9c467a1e9f9574fe829110f4fe0aa0a064b6112d32896cfccf82848d0448af438941488f2ad8a84592f3f122bd1a61ed16ad0bf7c8d343d664b8a325d9e9d92d2c5692d32a0a21eb30bba5a4ef910f49d3acf9292b293372933b15a48d062a6f))
(br 86
(k 7 9 0x325f2a30429c5f2bb27469acc69af45c9765e90f21eafccd664d438af62a14285132488bb5099487a965d8ff999c5f28b11d328771e54a2449b8f99996195a2e2a065508c277142309227b0bbb09c66a31)
(br 92
(k 6 10 0x26e811b457b3ca912eb3096a6a7b458bb67836c555212e8ac65de8d1615467e4555e4baf48b96e525fe478f116f4b9f92e19e204f7173bd761fe813bd46a5)
(k 7 11 0x5d93a64bbc34d4a4eacc40af433477b3c2fd3ab311634e7ebda88c919aa9053cfd1669af42fd66679f29db089d2a4548cf4eacc488d359af6327108b328a74083290b1d15ecd424da2346d17685176ef8a846502bb176ef528bf1861ed9a5fcfc8e9870f10ad359832c949282cd22d30ae53c267a5da1422cd36185b5da95f2a1))))
(br 46
(br 104
(k 6 9 0x8b34e962bcd3928d349e6b31141489414d53a47d3f2821e29d8ec3d161e29d245a6b31354e95e41492a7482a5a955188d25a955db3c4a92225491618a18e8a907fa2d9aa125451a468315)
(k 7 12 0x59a4481102bd22a17b31152f10d35e859a2cc35487b152c34ed864a711414745dbbe2a23a6711f618c354d4113b1d5f99a8b23aa0b4d66a115224497598af25d7a2bca93bd1ab90aa848f117f41928b333e7a4b4cf0ce4bacd7230c57afc57ae43d92ea0af66295))
(k 7 10 0x64bbcbd1deb322a1a68ebbc67c5c276c22757ef9929c42ee2e15236aedde598c928caf1fed315e779febb0ca3aafdf2a102ec973d946a5277197790513345946a58bae461972598bd24e9d7c89924482a34a5a4e49e4a9d6791d1a6abcec508bd4092748d062ad1))))))
(br 93
(br 57
(br 103
(k 5 10 0xbd3460a96d4d2a4ca0c4a95a46552147511263d8a9a9cb5a28d12a0e2f92cd5a4b552bf)
(br 91
(k 6 9 0x235527d0f1235523c5374cb448a8f926ed18784c93146b44116993291af9788bd455a6ad095a6aff688d37ca6ea1)
(k 7 10 0x78ab4829e2878b32b5a67b02865e6f59892bc5f2414f11a278b4cf71725a34df209568bc4d398bfc4183dab5a6bd13282952285de5e8bf0b22b50e4cbc5f212aa90f1b18bf45ab441e569b8ef9691541c4d52a9941516a17f882a84a2bc4425436f05489550cb4ff4b0a14a8af68afc78be62e93)))
(br 46
(k 7 13 0x3c4549f447a6e505317f89378a549890514e8d34d022a4a734dfe0b721c938aaa45495e9527a92a629978b4459845cc5fe1a298cdc1bda27cbc42ce6e2ce5a2cc5262a98cdd173b1e22fc8f838f17cc5c9884b10537339311c516ff4983ea62d15b8979f2f13fc7c9c586a1043e772b143178392e1432d43c4a8af8bbc45bd0f3da5f0559841e5ad16185992a255a2af2a59eb9)
(br 35
(br 92
(k 5 8 0x166255df3b1671708d68b0c5487b4ab3c3fccf1bca31fe7b8b90f1463dc65dea5)
(k 7 12 0x951425293267accbd0af4996e2dd9ed101f5dea52f438aa6324c52a1323e51aa720e33aa5a22a43da543d9524c498c65de4cc4993246cdda27c99c5b8f94c9173db4c529322344aa64e28b50bfc6194a4a84a8caa55981673b5291d3aa844c5fe957c81fc6f52c6407ba5a94fe2a2995fc962e1f4549d4379fe8d0f69522a50b0c549051d542b70f98ea5a22f69928ff98a65a2f1))
(br 178
(br 24
(k 7 10 0x24d4256accbd16e5999ed120a234bd8c8f921e8cacd3750a04549a22328b344bf34d5a277151a30522ea550bfc4c91a0bf38a4c8d1a29956892be51724a7c966ad52bc45f902688ef8a83d9f56661856a4c54a359e4dc4b5258bbc54ab9)
(k 7 13 0x17e7120a813c48a99e1c57a0f651a041eca3408a359841bfdde5e9954b1907ca3cff5f8b3698195662454b17071998651c64af978ab45999e20a69a65022a5fe2344991a19532ad78b44099b4995262cc7fb460e26e22dfe5113728adcc38a865215f23bcf91fe1b5e2232699ed027cc5d4aa111a408ad235a215a3eb44ef8a966618bf1528d67840a34a113752c41bfc6f8bbc54ab9))
(br 127
(k 6 11 0x67067a551a1424aa34bf33a8c7790224499688bf34d2a7b0bf2b8a13784aa34a133a4c22a52cdc27c3d1a508528f6ad285a65f8a137a2c5ea2e2fdf241425683151f2678d33dcd5a287)
(k 7 11 0x9543c59a8467c644386f2bcbf498d15b8950834ab448167cdc438a18b8a32fc87167051a2778831c47b59ced174990f6184a94a832fc5462e779a28d67ae4116ad7c8993795e12587b456e0a545c3d861ec931bc13243439262fcd33d91537b443d86f4586f498ad43be65e4b4f915192a962ef1))))))
(br 97
(br 123
(k 7 13 0x166a13445096664a33532c25fa6243cd30e2bf4a85fbe48397eb35088b2a6b32f6322628cd1c10b31a28a9085a2d7cbd33e4b410a996cec7c92e21e755999e34d0f3dcd5a29d12a1ec8b509195497a4c4a72a5a2ff12a8ca22464a125d665e8bf27725255a2b9)
(br 46
(br 69
(k 7 10 0x2cde2071a9ace324a813f4cebf2559bc5a29d043bc49d6886321df212e42a0a9d21e43d3f4393f43e0af159a843e94228aa120ed14e8456927ca848ac64d17f88ac645fa968787d9fc94598772147d8ab45e2a9)
(k 7 13 0xb91f259a843c56668a7424e56a914e0853c50e53b453a1e24ea1c93548f1296495e29d5996c538bf3c5521f32b1a2679f20f74b24af159c3d3a7f13a12b13b4b5fa85f213ab95e93f256508cf4d5726724a4aa755219c9689da867ef12e4204965ca75669720a2757e03192b5f5fa85f22e47fa0e67cb4508a17f9733f548b917e9d09d5fbc5a2a309d27e879fe274875fa85f207b43a849d6897ad3))
(br 35
(br 69
(k 7 12 0x710bf3391938aa53a25c68c6468afd722a450552672ddfe2fd2f0ce5bbfde33313a13b2f788a57fb4c2f57e344f98f850be47b2ddff4b13a34572788a14d5f22e4f12a60e1e29d2e4a10fa1f27d3aaa47c8a195a94ce2748aae45094af13d87d1e25ca9478a756f0f)
(k 7 10 0x7ca8c5eb4c19ea32ce6625c68bc45e8976885b1ed66b90f61665b548f92cde29d878bd1e24eb45a73b0f10f69d878977f82f4f69728ea61ec255a27ca8cee1ed674b0fe4b94669859a84a52a44694aa37887f19238a5dfe3c4a91fc338f69734c4aa8d3b2b))
(br 178
(br 104
(k 6 9 0x14222d3f33d52ff27e508a946bc4235164b8afa0abf51ae449c9392e659685524e4b9966a21ccf0a237902711e26997e67a8c8799e4b89fcede27b928d317e69c9459c650a9d)
(k 7 10 0xbd0a964a0434cbf7c85ed4432a5a82d84e29d0bf3e53a3e552f1033e1e9d598599c57b190ff3c62a12f998f19fa2c4ed054e91d23b3b78c3d6634cff0652fe4a9d27e4593d8792b69a144588b69a95f2a11193c62a678f152841452bc67e8b25d6620a2a57e8b25d7ab9))
(k 7 11 0xa9296549e29d059bc53a7b17222a8d1d4a55499c2fcb717e677f94b16ef10b6ff13a275e2bf9f85c9a2b714b5d2c27fc543e8ea528f9388d15baa42ce4a3d8d15bbc61e8b0f13fd4225478a2d4a3c53ad31fe6784e9733f14a7cbfccf2d92f3fda62843aaa48d2742e4f667a557ea3)))))
(br 105
(br 91
(br 104
(k 6 9 0x1312bcf695d1c284f71f0832589929ce60e642a6517370439ed4208598a2432a6a42be532ff0851d4f62cc5989fc5cffa59ac7c91259a2d321ec4cacd5af1)
(k 7 11 0x2b49d08956bc47f8a4ab48978a945694229499244a11424c9ce6e55c989428523aa08f74b4e822c7f112569ee773f044cfcf71778acc0a21e26752cc51213a4b13723d0a6310e07fa5c962e7b50be4222a50854c8854e830994ff52cc5123fc428518aa3c3d932489cd5abd))
(k 7 9 0x13a4287b39851c749fa3e7b78c5c4293a9bcbc1f2f13d88b2747c8969eda2f18b845b449a916f97fafc0ff4bbbd5a204f126e3dcbc142854094b399e31759b2459834516b30ad346227b978af25e274f6b38b825f314bab5febd))
(br 89
(br 103
(k 6 10 0x274f74b2a63d89d13ad10d18eae67614154d474b1724e9ee0a102a51264894ab914654cf639a7632830f624d3abf099244e62c32515251c6502c9)
(br 91
(k 7 10 0x1de2e67e82937648992a49d5f8689f31f2fc9d852a24833f89d2657f3f78a2c9f88fbc4c9a58b93c50610af12757ea32763f8ad4644cb451654ce64e8a9a0c1fcf6a15c83464b412829fc742664b530f6464d18ecede30f)
(br 139
(k 6 10 0x14ab9508339bde21e26764878a4d7e324bf126334bf3dbc67e8b1e25f8f164a8c5f992668e64952d4fd3b788968bf9fbc4f6af)
(br 151
(k 7 11 0x204b94b9473b1925fa6e2f5728b19a5c89d142b92d866a66334d12da0468a74388bab94b82e52e64ced5e2ba8ac3c6691964942810bd3452e54a748ca1e828974150f38ae5169317e1cc8b2bc9d09350ae61e7b)
(k 7 9 0x1371164baf4474f940b2443d1622451ab592f114643c78a8e3a28c45c3cf6b91163f8c925dde324f11fc334b933a0e979f8668815ca5c3dc14c927ef1578f90cd508bd8ca049d15a4659af10651553299c5d8e91523af13dae61e93)))))
(br 95
(k 7 13 0xcf22e23a7cc5da2930c61d5521f298bfd322747f972a93456e3c45095a770b09e3073e62e5443c4613a93331296f97fa54255e22557245d3ad149cac3e43ddf23e662997f83e5174cd12f10fab92756e1a3073e48ba568aae441c92be62ef1117a59ee7cbfd268b0cd52d7252de21325694b50bfc508654cbc5f21ff051e31713178a6438b3d2a33d17132f122e5bae5a27b)
(k 7 11 0x28424da22962ef10a98c8f97894229705045c7d054687923e8b42bc5a2b70a2495158c9173fe9629681254d1828a5a54d145de225ed122a96bbd2e344224ca68bc4a120d6e1027788354c6488c1411d1524acb5ff4b8bbc54ab90a1225020635ba844e9157f925087a5c75e2ad7c842bfc25dfe1c47578ab552c9)))))))
(br 131
(br 93
(br 120
(br 91
(k 6 8 0xad24a277195a85aa84a5ab5258baa494931262a556857d17a5ab64af908d54932115422623e47b92d2c92c3d5ad1)
(br 84
(k 6 11 0x12aa5264949174bf062b4991c449532471749fad6760cf4543c8b9a32d91a1c3a856d1468c54afc94ba43c95bfca2925a5c5ce60b1969fc2565aff43caf91a4c7f817e4a752d4e2c3)
(k 7 13 0x98be4d122e12b31222ad7c9a29330c22e7cab50e3e491acc48ea2a5c5cf6142569022967b4ac5cd10e22b49543be53245cb28d17f8b33e64652e2f5149892be492a5b171112464fe2f25a8a5ab3589fc4b4f612f3fd0f91d45264a4509494acb5318b9452b4569624c90e957c9454a4255332d12d21d330568a343d9234993b588a12b43d8ad0afb29ee96a508192ac62e1d450b0c8d2b5a319)))
(br 127
(k 6 9 0x5aca44657a2a4b38ad2154b45a7f1968c54132a52354222ea11c4b11174c8e3514a9195e82e8b538ae430c932dcba30c9338a8438c65532d)
(br 92
(k 7 11 0xcf126679fc48d26618671ed9e8d12f21f234988c8875acfd0f6192d23c50a4d9ea90b521e4b96b494392327697c6448cfe879c52621ea8a8519109509c59eb320a12ead25456a350e4b4af11a38afc4b97f2f0af96c8d2643d862bca911aad67b44596322967b2c4b082c52a7b88a345292624b4b3dc6449aa4344a9499c65a1ec711024aafcb5091a068a5a8969ed2a8d4661317)
(br 148
(br 132
(k 6 9 0x5aa54aa838be5175f87cd56465aab46787b48cc34696e1c48d2de2e123a1a4ccf1c44999e8d2ddf2a1)
(k 7 12 0x12d12a5455a544e2509a30f17e8c8d18a85ac5c284998292a399432dccad19682dd172b142f904399f514c96ed187d84346322d5525b854a325bb465a1f268ade1e1265b986779390c3882b51a54a4c87b3c87adcba096c5d4293142b7399270d1a89515692538c3e4619e61a541ed9e6196ea12b56a59))
(k 7 11 0x3e4bd0cf5faa445ccf3f887a2a96ac51a19ebf54a545e953192124b6a2549f208184c645452b2d8ba8433d525e9092632d8bad42a57e152bf3e859952bf1532356884a044999e24ccf3facc5b9864948f67aa411b0991be54224e46afd2322e11b2d49e0a24d7e23527919cda345)))))
(br 89
(br 91
(k 6 8 0x33e961e2429ed7ea327e828a58a54189f3f7882789d2b5e33f1414e8c378ccd7e8b2762e49d9584ecace6454730b09c57e9d0a541ae49da4a94bc5170f)
(br 84
(k 7 11 0x37a5cbf2bccf1273f15a42c3c2e52643d154b59f4b0c94086f30d3a43e520df3b45c52926d130de26b07bca5921bcc378887a4c24a9d87b3cb72b10e3c4b94992d3c46f111999eebf16a92c3c87887cec57e4a8778a15868b)
(br 140
(k 7 9 0x4bc97c5509094a857ef717a4981bd3a852525c9e254d3a7161a2c3dc57bc64607b5ccb53324a14a7b96bc62e0af3dae4348938ea823dd3122f2d3da759f4b10a097a4ccd0f948970cd67ccc24ea667c3d3a16a9706f33ce33343c524e3155c83dab442b44b927e87a949fa1e5fac40e2979f88587b0de33b)
(k 7 11 0x9387cec33dee879ec4be1e3dc870c24a93ac324d7e8b1264ec5f8ad78a4d1652d2333c5c8955e99eb52de9fbc44b59f0f15a2c4cf509294aafcf6334f743c45da21ed72f10d61eea13c50f12abf3dac4274f13890a3c55a3c4f7688970e2f15ca4ca58a39694b4adee4942e63a9490b3b0e2568a0c950b2b87b3ea27f))))
(br 97
(br 69
(k 7 12 0x10f4146121468bc43890f4146125cf120a8568a344548f2154a25c854e84ccf742a843c64a42a74879ee518f742a95a3191e268adc5f82d6c23893a584717fcb4494e24950af19f85a871215e33b16a7892f2f1bc1c65aff1193c50a1a292cb51938afe661064b52e78cfc408ea4292538afdee0d12e62a5ad843ec945a953929c44e92578a161ea9)
(k 7 9 0x34449aa4528bd4e8855496c24d3a548469533b428bd14a4eb44f6f71195e88c9eda21a28d1275896a719583ac94952d52d27e5b54a5c1733b0fa4a972324d72b5487fb2493afc2a49d5fbc5f249d3f1e25f142cf16e4687b9ee762548d21478a5a7124e9d95afda2a3))
(br 104
(k 7 14 0x12d3dac4438f697878c5cfe2764b9fd261254ad3b829fd62b92528c9274a4b982820d4aaf78adc0e2f13d83fa32b926496a4f0545485082a5b292aef1389173fa548d256216764ae2e9d4984687b4aca4938857ba042352795a759e2249908b1ed727d23478a156ebf)
(br 124
(k 6 10 0x15e78b34b708ea7a85508711e2632a55a1514ed4b78cc52a19f2792b2452d9e27693256cf7b8ff0e27b324a5894a6295a8a4e9313ab77892908d50d148b89394a5612bf)
(br 84
(k 6 8 0x4996eb922a2d65a8cbfc4b5194fe7617f2d3c51624af11e24ec937fcb6971717e648b92fcc931852a5ca13252632445afd6e0e22dafc93a2a969eec92d59f2b)
(k 7 11 0x11e933fc324f6b524e1fd26b91327f9153c4429e35149d26bf07bd45275f87b235275ab3c3c56e2dd6a2d4833c43c54a07b96a4af15bd2d7218c7b0e25c89d24ab9a589d2e66678adc9990a2869624b4b78a4d7e19e4ed4b2157f1917e6494b5aa330924a52e32f140867ad498afc2fcae3c4a5ad4bf3d9fc2fcc984a352b17)))))))
(br 136
(br 123
(br 85
(br 119
(k 6 9 0x8f43446a24ad1415ab3c4f6468c889256822c4f9568a09633f3e51e5052327f191124acb4f6bd24649c9fc649dcb51e2c546b9)
(k 7 12 0x254adafafc5c97f0d08f1ed7a254ad2fd257c847a24ad13f5cbc49fafe1b2727e5f8bf8687108f669873d19e3e59abf4a93b1e29fa2cf923c5fa8c4296b0d4484b5412ccfc8fa8d72a917a2cc8f8684fe7a3d91ebd08f9f95f86ad5122cc25d62bd56b4c3d82c68ea9a3d5207b2c55347cfd7b19))
(k 7 10 0x2e45eb4c5397e3bd662e4d15185e8995fb4c699e2b33dc8c21a7c9a2bf9da4c255a2549411ed6a214a91194fd7e7b59b3c2fcb52a4f134e762942fde2a94584eda71f25221ab5254a99dafccf51852b445f9a614ad368a328109dac4b569c348c93b8690d5a91952bc4f6c3))
(br 132
(br 92
(k 6 10 0x1562467b5da3426f5555c9c9396e918bf3d92d1cccd49d5625a829eccf5dc5c4b956bd0b52ae865bacc2551f4ac256ab270ca3a8a99ed2b2d558a0aad6aef)
(k 7 13 0x90902485560cad32d45b8656996aab16e5589720a5a90aab69cf57a8916a4a57e2fcef5988b0b52f64e9728d8625c46c14aaad42cd263dafd762d496afc9897e0a3669775f9f82fcaf98b34bb8b9f28d282aa8bf38a6f2725a16b314b576ef55a545984aa35761165dd144fcb7599f3555f867acc9e92abb5a825e46bd17a59adda63bc34d6634d7a166d377d14b5077aed2a25cbb7cd5556ad))
(br 124
(br 120
(k 7 11 0x186850b32ad9a23423d0e55aa57695020c872ad52955d852b4c5494b3f61821cc3549f4156a99fa4e955fc945d82ae7e85618519867d2557e18628da66507d69a149558c349fa4e2dc494aa5bccc16f250e3552acfd76ad)
(br 105
(k 7 10 0x2ae8a26e4dd5727528c32dc1bd4a1bd0aab0a952c867a891625e9320b739af51e2f55725186234855b9450ab939944aebe55a668558855d14a2ccd7b0d08525d665d9865b95e224af55826577452822248da2aae4ed1)
(k 7 10 0x2b4618d10d1a2c35772714a4aa4a246bb5685496f650b7449a3450a92dd122dd5a68d066615a68d94448af68d1417b0d3468b2312a568ad928b728da34193aac2a52a56a4a14155a1a9504c91aab68d1455c964ebf)))
(br 130
(br 147
(k 7 10 0xbb2ad252e45f97227eb933e569515634c3d96e47aec3d8899faae3215eab5caf4678cf2fcaf558775da6e1c4b92fd519f855afc1a657aad12bd044aacb60a39faace277a2c3428e8a25cd319ea39585153251c8c499869733d7623458a64a091a58a8d56d1)
(k 7 10 0xb30af5b8ab69af45192e1628d5da544a97a25557250bda18b315ebd5bae45d8af28c1ed1abba18b92942ae7ecd2ed6e0a59faada6d1069cfc2c28b9fae62e0f617e7b1c686698895bcfd6605dac67f5105ca2e7eb70859fb4e1af1))
(k 7 13 0x7b2c5572708d5a9625eb4c59933045a34b1a8cfc9fc9d562ac588ab54acd7e45c9fc8c4fd5a9322eb124615a592c67e8d15615b3f918b124d66a95d8a8ccc4687f5896a54cfd27618a322caf0ab458b52b5773f02b57e8b9982fd0a8b9facd6e097cfd0ac317e389662347544adc1d4552167e2444ed5ba2a24b35bab4568972ccca16e55cfcb342ac5a6f1)))))
(br 146
(br 123
(br 85
(k 7 12 0x3e47b334508f9938599f2f11c552bf17e9a9de6988ca82bd09fd064e8cae43c51936afe8e2a454afd9e8f0952a4548a94ab3d8623ea95c90d19e9524ef91f22159ea95fa8c678b31f3275f821491598913d9f2bd09aa2c953d9277c819ebe8b21566bf12a1ec732149159b3ce212eb12329133dde1ec4bac5a6ad)
(k 7 11 0x9315a5f84e9e2930d134cd69917e698a12fc4eb4d3234c4fda699789ed6621c13ad149afc4acbf54ae547232965f93210a13b19a5a8442932bf3d821b3f10ab33d9354647ca832725240aa656bf51b3c22de24b87722c9523ea908bafa521171f1fe76d16999e344952a44a4f1509ecaf8a13e5e254a2d7ec3))
(br 124
(br 120
(br 91
(k 6 9 0xab22c2ad42d31a622d32d10e250871284ee09fc5ec2d332838a2d7e9d06d5d8af28c45cf6d31a6a591f99a7e8b0c222cdaab68a942449d27e8b5588b22e19479afd2cafa5e8b9bc9faad76ad)
(k 7 11 0xb330cbf1fc2b5926180f67f8bd2d7ea30992b67e05b2fd2655ab4e2bb15e558952b546146ab5f9861c44ca2e9785fa3d0e55a541bd26ad5daa424d7e0e22aab498a8245d26bf5589d61c9c5582ea84a561917324b12ac478a92757ec3518af0ca4f52a4bd4b1bda2bb07b9783ed1493d94a2a7e1ee97618bafd32d3))
(br 105
(k 7 10 0x1292c4c917e9392786a52c3192ab25224ebf3453a24e57e42bb55a642ed0e194c9435562949d176a148450c542f4ba86c9d868f04ed8529436be0712851ebb9795f0bbafa3c5483bd7c3dc5e969d2ae420a9294a147a53470a9295162851f2f8a89d2d21eed62eebe732ac478d1488bf4ec364eb7)
(br 100
(k 7 11 0xa9282b716e5592e5783a92a56aa4b751c84459266796e13ab76182b5533b24cc3152cf2dd462433519e47aa42bebeb755ccc057a4e97170f65049d95b3d4615b0d15e679cc4c55a5790d518bf13aad39d7c2fcad39d055727)
(k 7 10 0x15eb70b7146bb33e96ef16e569df210cf5b9533f08e2849d2b45e95a4eadce727156152bb152c32ad47231522ad5a2b45599e9d2a54613aa35b83fa84ad2a45693ab7a0856aec2ad4256a8c204cf2ad46a9146b78a83dabc5d94639d4c4c96f0d16e679869d12a1ccf2578a316e734eaac33d762868a4e854d46952b49d55d064ebf))))
(br 130
(br 120
(k 7 11 0xd11a2b322e688931518b9ec8b9a2875d8294f74b599867f22e45d56618ab30da32705d97f174a84ab24b18684ad3f4aa65662944fd7e1ed669968b4c2149d1b61a0ab3da44a10ae9911621e9f9ed0ea568868b4c11749afc3c1fda614ac345cfd66b7)
(k 7 11 0x5facd512a2d10b31729534546479fc598a1558b32f5722e5a22ccd1668d15dadc2dcbd4aca8963174e89fa2e95558a5265a2d312f3890d5d92948da619b231a2669c4d35583f8e269af49fc351e2e44297667c345599e52b44149adcbd2b39830d175fa58912759ab35bc3c2fcbb2aea219ebf19f2b4a9410bba9957515e85ba7458afe1a19ea319f0d0a551ae433ca5518714caada327))
(br 134
(br 120
(br 91
(k 7 10 0x12245ab49d0bb34d525897217ed34e9b45c93223cbf156774e8d32ec5d92f699ed5b310a95d89f8eaa92b5161a67b10ebb15256a2e5e344ad9dc5434cca5f869116996884ed17b099445afd3a17e9fa2d0f13a48b4d5ab3)
(k 7 10 0xbb176b113f8ba4c4eb0c8b8b90993dafc3dc5d5628c9d61c9c1471715a51a1d66097c8cde995d8b915ab322e97aed26455232ccb1085a8c75564bcbf61aa41bc28e767b5681eca4aa2b38bab56227ead27e9da2e7b04291f3f56c7456ac5560d197a8d86d3))
(k 6 8 0x5e962ab34cc9055af4b1698af25d0f2cc55b4d93611561227b1175dac4ab698b104b984cf9dc8592ad))
(k 7 10 0x5bc849196e2649fadc4ac8d561773f61aa491891284a92656e48cbb23a91a64a0a7e52add562a4a129586d108ca865d1cea6618344bb56d0c19d436889924d5aa9919512bf3f09d15a2b4d128a2ebe1a29155d0448916334a5a4ca56eb3)))))
(br 151
(br 93
(br 86
(br 132
(k 6 11 0xb90953e57e17335878b71eda65d2324d61e0f9499c48d33d7e2cc599155157a7b699cc4a8d3598d35ec8c49e464d61e2c4b769c343d87b4a871598ef4356e3bc4cacd9eb5)
(k 7 10 0xa56988b2333f0d13db4e1e34cb0a82a916e69b44ef2f62aff22a293279185b843a2e6aff0b739ca4488e254a4e2bc795bc361ef912a4555251424c915bc55a245498a2ab703da2d6ed38689322a8d093aaa2aa906f4594a0de878aaddf2f1))
(br 76
(k 7 14 0x1091eccad316a195a7511a65aac67a988f94c5e24b50910938d44a4a127cac4f1213315fa5433cd3212714a92d425de4d445d14aaa8a3a92a717c85fc24ef13d84b4d66a1038c9e468285ad861e163272a57e4f5452dde30d21e91808769be66b0f7f81be474525a957881f5a6ff4b43fe47514a43796e22c971ec6f21da6f18289ac3d053c61ad1)
(k 7 11 0x3fc5c9ff191024a8ef7fa1ab512a6890d254d146c14f10f15852a68868a1acf7791938a5c7c8f9434d14385852a68a360a4250d67c8c1c438ae5021f28d1c52a6887ca84b334438a544aaa59ebf0a90e2bd17a549cc1de5ea9ca938ad63234c53ad4699e2a9077879a6b186894c1429e1e69bfc54bc4789a70d689091fea922a1ce1e1cc7b6994a22ed342be420a8a9f6c23c5372e93742b4542b7)))
(br 81
(br 132
(k 7 10 0x930b32056acf30cc934c67a463bd2e28af94357e698ef21b2325cbf21ad3ad9ec8ca0a3356a43592214cd16e7ca1b15af88d2b486a147cb347ca1b155f82b62b454a45a9930d69a2c91a328285ca1b5f48d194167e2dc86b0da72b)
(br 124
(k 6 10 0x2b6aa9a8b7145b0d7e1a9390d8ab249a8ad0cfb0a84d18aafc4389da1d9222d6e1ee4e5850d0875896ed18ab4c5888aab5920d31c68a9924e935f8d10f622516d32fd6ef1)
(k 7 10 0x67c9cd318625d23455522fd6e1ee4e52491d144ec58a1e8b1569bc44ee7e9182333f9daa4ef4b90d5f84561abda2d3b69bfc464f1408f14ad2a1a7491724d633155981a68593bc61a34c2fd6eb90b7465724ae53152a32724e30da6454a55bbc5a305)))
(br 105
(br 86
(k 6 9 0x3242771545adde30d0a725cb3959161668b5b84ca52b33bc45652a2af4a28b1a4c34f70912e3bcd13d90d2f4bf14a999e22f4d18aadd16ff)
(br 76
(k 6 12 0x1093c44257e9e859a5b053e509b08ff588f978a544ac4f4f695ace1212e789ec8b2ddf2a105fbe5e222c9baccbd0e62f51eb525613311162cc8587a4e12e59ca60a082a2516b77f88b1ec45adde2d1)
(k 7 11 0xd12cc454e62a51f2b13d868ff434f1449a21a28d23e566b13a52894d6d42275662949d5e885142f1689ec1f2a52a4913c452a2a84cc5123fcf18c8a914f311529108954842cfd3af1868598513c62aa9085225fe20a8978a95a28b)))
(k 7 12 0x1f33312b1c4ef4bc2468833ce64ed250d12ed1389530f1337c838afc77a5caf848679c46484996d9ea923210d4999f2b9ac261ead086ccd92435335f8852e448c341ed429d1157ca1a1924249d50a9e56730992a454a757e2b4549230d64a2e1eb72564ad660f1429eda234478c345fcfc788d152889112f154c3d16c3))))
(br 86
(br 85
(br 124
(br 93
(k 6 8 0x5b99449cf6552147926a8ea627124e67884d7c8b243538792728321779cc0733ca130f0d143cfd1a49c476a284c3caacfce323)
(k 7 11 0x9121523064a149d4483b90e4eb24bd9196c429e22dc71999338a94b0e264a145bbc42dcef1544a2c5949fa4e6326a5262a7164893a2aa1234751e449cf1454c649caa892125964e255e226a8948e2a715fa8c12a712357e18d9217a64bfccf998a0a471513a42a92a8c742567b210aa848bf0a7afb25162dc714ecd61e59477c564e73))
(k 7 10 0x4651d2465051d29515458b759c848e9418ab44294789a31d998d14d48ecfe2a475193c447d72ef51833e328eb461e4cc295a2f117b1569bfc449233d89fa8e7b45869a2422d7e698bf5d9ee2e1e4910f2b11764590f0bf23465227b2a645491c3c8aa2cd3a0a257a283151a64568289779410e64d6470f1298f91f3be8258b4d6709))
(br 93
(k 6 8 0x456433b15268a3a2a643230ef1a6bd5b8bf34c6996ab38b87b16234d32b314569af6470913b8788733c84a2b295f8bf43c9313f2d97f1722e87adc879155253d9fc8de2f9)
(br 105
(k 6 9 0x22c0d13c54a2f4d18abfd0945adc2ccbf9492345c8f22e5bca6122cde22fc953bc4a5e28ab45fe7b)
(k 7 11 0xb933c22f093fcf14a95233c45de25b1e24fd157fc8df2c908abe5fe3e4f622c7fc5c45e4e3fe2a45de2f949849d15254f6f967afc22c67a761e0a3516460f74b8b96ebf087518b5459172dce6c98482742fcb5a5ca4f7232428c94b94b3dee1168721e7ba4c0e264c8dee1162dcee1e7b15f1173b87adde2b3))))
(br 93
(k 6 9 0x115778a521469995f214a34d0f42be67aa1087a7ea75a94a5497b190175225888550c540ff3750b3e0a26b0f3c5f2d1)
(br 85
(br 104
(k 6 9 0x23aa5091296831526a3993f23aa523b1545850c548969bfc19666938cd9aa2a11f44a8c225fe878ff47de28aa2d4af91354b448ca4f6244578ea8908fa2ca32bd12a5a093f0e651b3d1b05)
(br 92
(k 6 8 0x8d0ef2ce1278a245e9de5997426b0f399462fc87a7f1909e5ea2516711fe415531e282d967e294a93bd464fd154155e07317682b33be1f61)
(k 7 11 0x3bcbd1412157b0909ad2cd33c5325288b28c479337fb4d0af9021682bd848a5109a0a15f214a14b0f22ca342be6422a45ac8442be5e33d20a0a7459a6ff123051615ec25124fd212a469af45f9a687acce319087b3d1523b3f7f87308584b4d667788510a7310aa3065296c24c498d84879ff3d42b4df2a1)))
(br 69
(k 7 12 0x90890b4d1e1f3417f9213e5e213abf34c4c851a1592264a5215a62949978be49f9172f47ca65a6ff98a244e93f8293b7885ec5449cfdff1909f97b157f9154257e4561e2ce0a2631710587acde2b911d529414ee2a0a58ab4c8ac3c4fd0f47d4af17c8a50429462a26a42be532454832254ad37f861c7d3f25b0f14ba0a522953f96bc4538751f572488892828552c560ad1)
(k 6 8 0x4190ca322e3c566d303fb447889da853ab387878c5c7c966414f168a0c285f227f0568afd464a49d3c4449174a542f914a4eaf4948850b38fa95e210af110f1510aa57fb45a67b))))))))))
(br 105
(br 127
(br 126
(br 140
(k 7 10 0xd1051aad5a2b54ac7115389124555a2b54a0e256c54a54d956bd13a5095a1ec418834fadd4a29452956ad63856b24bb7782157e5d9151d4855ba844dc6b5bab5a2194d11534492268adc4fd314553e7126248a92ad5ed2c5b9767784bcea5950a4dd5ab768889146ad6385bd4d051494dcbd7b3b)
(k 7 12 0x5db445e8955dc5c25ed15ec544e877cd45fa1542344c75694a296a1142ef15ac710e2ecab4a95ad112a056a2e862de96794f98697af62b3114256844aac50adc27d5a2967b50afe2e7780f6f14c52aa513b988bf17c715248aa55e2ad638ad0674aa5e22c45add7f315e88ad25312b44148aa6d3ebd10522a98a558e4e44a9ed86ab1564581fcf33b2634ba48509ec8badadda31f))
(br 91
(br 161
(k 7 12 0x4644a543150f61e2ad1e215a939f8f152c644cd1256cc5171722a23b0f455ea29515038a4d1655cfe32a915a4549f94a918c9090e241c6414a8b2ad121167956c5662bd10a3c4a5112858b852943151564597e13238a2e5f0f7abe455a3a17f1747c214f65495a52c65e229452c661e09f3cab452442a1cc2a50f221c3da165e2157ea10514590e0ea8b5faa421c9320e761c4873dac62ad1)
(br 157
(k 7 10 0x4c47887b106a59cc6456d5a2743dab4e20699ca950721041a8d6a4e87156c342b7217a8f529241cfc2c506a58c83d4b590a261a4854128258ce486cbe2aa922a4861a121a695e321315fc6456c834494b21a98bb1315da3c98a2a9315a47c9a4c4e28b97af48c9199f92198921436b6116ad8a852c6447cea828a952c84978852b4a52a68315a68711ed210f646a1cbf22a52ac672d1)
(br 153
(k 7 10 0x90a94292909c51650c54558a48a938c5516d117642a2e4541ad565dc5e73311a21acbb2f8f9252aac54e2121ada241f49d2a8a32c49d328b10d641c5d0af91a21f56227c589dc58a34aaa8ce3159c8224ad8a96b210832ad1256a44558515483c97d5ad11533e49f3c85ad843caaad1979152d642274b5519c69b0d)
(br 151
(k 6 9 0x7aa1a4650d15b294153e2ed1f1054f90d27d6da27b1ea43519548935e893689ac14b193d452b44fa14b3756835cdc68c7c4c4d18ad6c9a1ac909a22f6628ac7c908ad8ad6ce28b)
(k 7 10 0x296cf2d4d53d5b50d1091526894af18c8f12843fb462b37212244a18ba1a4a498a7a79106a59091568c7c948a58e8890fe21d062f4d6a58c852c849f2f458a42a90fe1746518526d18a84891ad129a2d5121fc7b152689ac32a0d4b198b89494b2129a8ac348a86b2c54b17156295162c4a53db463f39)))))
(br 86
(br 161
(br 138
(k 7 11 0x17a52871263171d4344f2bd4f85eafd268b0712558e5ea6c263174f95d4d549639de4c4b13c52a689ec779a25e89f1ec63a352a3bc9512ac91de1123394461a492a254e2c7518711cc7912a5ea1562ab)
(k 7 10 0x14a3c5563dca452d315584fc5ca0aad12263172baa48a09cd2a45e62c70c98fbbcf70915608563aae460f28b2ad4a263171e27aa62c7344ef3dc743c69a2f66226c2253e4994a8b162ab9b89313e499568918e7b2969319))
(br 151
(br 157
(k 6 9 0x1494b8f64fe52324931268925e4298c345e94a5a4a517649cfe92295e3191928690d4a952126b1688d14c42ba6cbb5e8951c58f15)
(br 165
(k 7 10 0x176931e222e42c90f13d88cb1d4a21abb498a92630d08b378f6464eb2164d347aa9227c9352632324a51927b77ca4909de2629f2a4c73463a9913f498ef24d76242754d8908938ac3490a62345218ac7c38c6516bd)
(k 7 12 0x5e8bd31a5c9321a4750d455de8f8a5264bd0ea388a5378be9f14a4c85147d7a6317a93ada2c4a4756497a4854a47caac362a9b028a4cb11215e9629786aec18d7a498c927c9318e688934a9de993d8c90a93bd923bd8e7507543d8e99066879213aaf5361264cb444b8b149af57723)))
(br 157
(k 6 12 0x193210bd344c72f8e24aa2f310fa448e2348c25f8a931d471905e9930d908a32fe335323e3be33410c7344958a82f87b4a8bd38c566256c4291a23463d54e22347b4ac561a31e320953dc85deb1)
(br 145
(k 6 10 0x3448fb1e924c51f4a9de24d6743eb67b02897b15b3a1e9b1491c58e4988d1ec98922b18baac5e83dc84b16892abb)
(k 7 10 0x12929b19242548ab2951668c751513623451a7d163451529431cd18e962515585597c9092a6496a2657e8b3dc7c23f15295462950d47cef3dc5c246529090d3d4869217ad6e3a45d21449215281c5160a28b0e2ab2fc7452976242a5458bf17988ab08558c3c24c9f0ee8f9097e11a64984989444351a7151a2e2b33)))))
(br 81
(br 156
(br 90
(k 6 10 0x243310a5c5d3b4189dc84e319099a3e712962a6768390bd43891f41858a0e762c44195538c54389068999c34485ea4fc52d5599c561a52c99c343d9571798a5499a964d94348d56ef)
(br 95
(k 5 8 0x46c3461c644093e4c91af521a45d214349598838d24959182562f31435f29d)
(k 7 11 0x1193d42fa9422e456666b0ca7b52a549e88d8688ad2d690e32d7a8891f4448faa58caa423519a586510b199d8aabe51514322a839dc64fab1020d8e6521632106b111558a361a07142aa5ea2623e61a434f97aaad2ac92862327da585ac31ca34b52a2418e512063254905589f692153191313e6670d389230aba1a63152431f11599c352ac3)))
(k 7 11 0x297211630d3e486835d2e32a902757ef99888abe45f94b5ac85ea152c71525896b218c8c33249d936b111e2a536b5869c4358a54d89d9f4a15890d21b4d4147a95286dac27ce22a4bf4b618f917ca113ba686b91aa57f490c97aa1a3d50d22a86dac243157aa1b4b6190d143155f9214356a9516222b4352c21b3343a6d6aef))
(k 6 10 0x1361ed3e95242a109b5e9215fb445d9a284bbc0e2f93bd765f8ef5a8a56885da84950bb909deb584cc425e427c887b45215484ed4b17f5b459314dc856af5)))))
(br 119
(br 126
(br 139
(k 6 8 0xab7c86b1424f50a8759b244aca59ed3e12b3b0d63dd2d66344245a34b13e7c8f69555af41a2a129e5e1ec295263d994811f23daad2abb)
(k 7 10 0x3dd4e96bd8f81e6a67baf6569f05dcf52a222bd7b863acd0f3b23232488a658e4443dcf6a51538cb25662557645427c931a852a4ea7192326895b115ecbc2346498e7ba3915212955dd1da19090e6344ef43a987b9d8496a6951a20ee95a9cf45691f688ad2543090a899e93d23aad7bcee1e4648ad0c5295a255762b5933d08f424a9c657a2b51964bdc2b68217d1a8ea8e56ab))
(br 136
(br 134
(k 6 8 0x7ba14484f755ab4568f742ac45887ca6cab136569edeebd044bdcad1128f55ad42d5462d562156ad0ab51ad64323)
(br 123
(k 7 11 0x2d42c4ad63859cbc344e69f5e9ec09f25e8abd1a22cd5ac73d84fa4e948ad1ee8abd2d45488ca4a68aa5263db1d362f4518f62d4e31907b5e8a35aa245e926ad55c8c2a512136a96887b1213daad5a295451372508f1ed4ad112631cf60ae7b55ab57a2ad312b56b3b)
(k 6 11 0x2a65a2475d2a48587a9452a8abd0a55ecc4639621372f2c57a23cfb251235297625e8f0f2ab5e8812ac20e76c758b442ad6a2d66222e979ec9ea42ab4ad5b09)))
(br 86
(br 132
(k 7 11 0x4551e49d152ce529f1125982f697293dc5c143291e4858f84a9e48593941079a096b214491f45d6624f4128421692b18aaac17b15256972cd3e2f45890d4baed2628a9498f691153d6522f4b186d2cf72f)
(k 7 10 0x7b89b18e7b91a2e2472111d1ee464ed239cbdd570f0939ec558f6f748447caac9cf6b19d8b31eca322ab18b8598f717242588b1484f659cec245514a94629624c9b8a9f55158c8e4a45c4ba7c9317b1514b3d926f707b5ea4452d233d8b516b4b4f8952ed27210794d9762f54b1364b9673b3dac65f0d))
(k 6 9 0x5597b2b1924bd7a5d89b9dc34a9c3c688bd12d48556bb929170c77b96323878b51133d10a31c3daed2a24e5da3d6b310b35abd612990ab0b192c8d090b1978b191c358e11f0922e97c356aa3))))
(br 123
(br 136
(br 157
(k 7 12 0x2f4c70ab5e98ead05755aa563cc45493f152bf7c8559c49fab57a0f942ac4a92b58f2508f92847c952e2c57e07b40ac4a90f6a561842a9452849a9c8342ac43dab42964aa963b445f9865687d2b418cc73295a24cc3415a25fa1418e65aa8d12fe0a7b5895b1625691e9711ef924e829ed7a4c4ad9ec2aeb653a256b0d)
(br 145
(k 6 8 0xbd34428ad14c6b62f4a2b44639e2f9929ec28a78c95f217b2563852ca41d5021329f39d1498a8a538a52a64ac768a6c988a92f64a1529f0e253cfe3226e92b1c4faf55aab)
(br 153
(k 7 11 0x2b70d09b5e95b59c9492a4c2b57e15b254657a5a9314948c95b8685ebe64b2f4da7c3454621444aa4b508942a940fa6897d2552a8d1610e4650d4957a8528d36c32622d61a11f0d0a913c9f4290d2d51e890b15e98e4fab66e16b310ad2f6be23a98d7d6b0d262152b59fc64e207ca157a651523e57a7110a27e37a5c9f5eab64aab)
(k 6 8 0xa99192b4d12b67b8fa7c27d6a15a44a7d7a4845ebe5362b452932b32d4ada3215ac792af4f72f1f25a9253e4c752919495520f652c65255e8829ec4faf4a9146494833da95a2c3))))
(br 126
(k 7 12 0x11d0d15997a2ccbd17a1a3055991612a68c1657534f89db1c84af55614ac72f4d161c7c59a762f53b4945095a2ccce478bd31e772b558a13442154b2561c3c252ad2857e1ec4aea69f1224faad6630cab2b44be962ae56a56385f95359a7cc3689330ab95d1c528d1b4cbc2966e1562453eb338d4d7b19)
(br 86
(br 134
(k 7 9 0x94cac116c91670fa991d09f99ace4aab0692c52a22c956497a2fe4a1c42457a639ec5898f2555cec9592b5491611695a5d7a56c9b0b51d4bd45d2c25cb3948ea5ecad3e494789a2754a494a4aa4af44d863b24bdadcecf72f)
(k 7 9 0x16624a8cd0d8e2ccc7919ec5f92a549295ea4c255194758e1c5195e9239084758f2392aac24f474a53e1ecb3126bd0b31ece69f0f6c79184ad92952561ed6a9f252b3119133233db1c48e568caf65f09))
(br 146
(k 7 13 0x14a588a55e92952d672f17e688194d12fcf6b12958e5ecec58a5e25ca5146b34bd3e2f4b155cac294b1638f1688bd07d2ccbf3d93617eb19db1c17e7b4ed8e78b4533231622a54a26d7a59956619292ac4d8f68eb1e470f1263da765f8a94ed7a2ac3e552415553c4d12a676c32562a4d10fac79dac5470d)
(br 81
(k 7 11 0x25f493c64695344528b32d65e27cb317e5ac84d191bd44a9217a8b330da31f24627e563443895c599623d56b4997c644a5662156a63c245ac17ebf5b618f9558ab958c92fcb115b4fe3ec39d84ad3eb31362a676c307d4165610aa71f676b10f612a5f618b34fad65f0d)
(k 6 10 0x2d6429498e9512a50cf4d1166f50b39582cd0278a567a23ebd14b3da56b3688525024a5a290acdeb0518e2ce569e84aacc4f92959ad6622cdeb09))))))
(br 91
(br 149
(br 124
(k 6 9 0x1533729c42aac4786f55a9458a424557e22a9310a52a3e5ea10b13f8a7398bf9489aa64a547956d10913465e0e2930fa4891746a9d630d24229c50d3490a665ef5)
(k 7 10 0x4a423cab68c14f50b15d90a54c3454854a3da2588f5508a72a4b1284db151a21524ca2cab268279213465ef50ab68a1b05388175172f12f7ac850553a249797a0a7a9c85ea22492af423556d182a94529124ca821a6425fa0a2a66b10a54d3aa79790d27562b3))
(br 157
(k 7 10 0x4649eacc4de32bd1564566ed104c9124891aab68c14689621c54d3d8d1448b159c34829224e456e7289454b0906a59093f43436afc4e62a4e51252c85522ac4846d86cfc50c54116a747956a5688459a2a924482921a494eab12f53a7566f5)
(k 7 13 0xf9b58bda9a3c3e5ea9d121569a27ca0a5adea132f5132f9328f53e51e1f21cca92a75b908f938bd53a8b03e6a7217a8f59baec928f53e67a2ccf90f9a9bd64222ed182aac7c84eac61a46468c950d458a53e414d41ac5f30d5d87ca2e3e49a92cf55733)))
(br 126
(br 149
(k 6 9 0x52aec102a55d992a709d2565e31acc1097c94a955d822f097ca848aab57e9311aa09f22b4a50a0d0d8e5da567a0b329682952da48b460aab0a18a8bf15654d1e23cab9ea55f21f4a12554ac3)
(k 7 12 0xc72ec2b49b4657a4658e9313a1a325639ec2fd26274c73d82950f375dc5c538c752976c31a21a3259e83db0c45683254a8d1282389a32582aac5d8bd3464a2962e295861f2599a33d0c392a5557330d14a8953460a0a13da54d16188508763a945d8c9598ad2958e689150bea55ecbe333b))
(br 86
(k 6 8 0x12b5345d2f12144556890631eca1aee2e55acc4855612a7b2ad8e242ab959491c4a7156649629586c8c21a1935b63cbcf62544aaecbf49951245412869d8a528622672b3a98b32829591c8556f5)
(br 136
(k 6 9 0x4ad1755ad410ac352be42b6ab5ec1427e715ec95190b34c8a726d622c54a619562acb10ab9f92591842ced4359a6410aa79592392a960ad1)
(k 7 12 0xbb15ec92f4a507b296a6ab0bb9f868a862a484952730552b0c2a2849f281212b114a296da7c9233e4b384d252a176f95088f31d293e5a22d42749b918d13d8af274a97cafc3d87b4eacdea31cb3345171a2ab0d1529672b18e1c57a18eb14a8ab09bb1a14bb68c8c3d91d598bf2ce5e2cc1ed56d191bd64a99))))))))
(br 97
(br 131
(br 149
(br 135
(br 74
(k 7 12 0x13a551162c4bb4ba342db1f4ba6c5985d8e7295093a4a4bd12268c1572fd0634b8fd26ca94e8fd26ca9639052d61a851361bd6616254a4ce626d7613c509525f16a549bd1615f4fe52a695f9c87d426931f4cc86a52bb4b9c42d49d2a8a10e65d84b93b554950d93ac45ead4e225cb52ed1a424b92945ca75fa8f)
(br 92
(k 6 8 0x5f8bf33e4a829c4548bf41516b725e5f8bb166730e69ca2e0afd17a5293a24f053885893982b1cd14692f2fc5997a68c15fa22d6e7b)
(k 7 11 0x9d1a2a52a45a9ea4a5a24a57e4a60a711e2294a9073948fd7883c60a7d424e2b3508bf215152941f5422dd4b056890554c2356226e0ac77ad2425d7a0e2bf17efd116b74e8489a3050fa79528711a238a3c5989d5ea6cb7588f13f4b71fa5bb454211635cbc1f592b10854d8cf45afd5325)))
(br 95
(br 81
(k 7 13 0x1e2710e2f92064a4961a9d2d43a92792a8478845d25428684089b789f48592aa4a48be1cd1a4550a92885549273f4429c47ec953ad106327e93a3f05274b51d53e4545ba4f0507192a75a22d47554ae44e9720f3298a8318e32984886a34a913a5ca52fd9f9254350921aff2a24da13291ff2d506660791549d1ce4a82d4c82c364e95)
(k 7 10 0x57d3ad109dafa545346892b5f4153a93152b711d494f127242c36be2760a9f23e2e45ca8442a751a22a495e2a1139829e2b97e827a756e5045ccb4f1548b7054b3e4a711fe2e6232d504495425a97221552f199a2c436be589723c55223c9d14254bc482ae5fa24a4b622a9071319fe9b28e7fbf6660e2930e29f10d2e63e3388f16a7139d7e4e97))
(br 75
(br 130
(k 6 9 0x254718fcb51525e7fa3e3fd769b0d12230d4a85da3c6f27e4a0f68d5c91121a92ce4e3270a578922388911c52a14a95508b3689572db3f1619fc55272ec508e294c7d72fd)
(k 7 10 0xb52a478bf42854a5e8fd1c572790f53454a2049f5a87887a9d65a7d12d7fa6d5225afd2a454a94b55ca8c3d4d1286b626ca9344a1a4864a5a8f13a5ea6ca99283c52d9dabe8d5c9230f9344cb2d38ac4938b12669b0e2a9125a99154958e86c9d929189d2761c6bec71527eae48fbfe5a95))
(br 145
(k 6 8 0x11a5497c548b53c4ea82a7c78952cf0d12551a28d523fccf4daec26ca96489305f51c7c7faed1a0b9499768d26c51aa5e2c7)
(br 55
(k 6 8 0x2542a52ab53c457d622d52a0fa509729f13a9582c9c589520d6a91252e52647ac5e24541c6bf2714a27c9d5cbf60ac7)
(k 7 12 0x67aec4a89f3c50538b1c1524aad44ab246892b058f838bc493c153e2d493c14548e2f167a8c255767f8bb5c8d1176b9272b118e5d9fa93a2a790a38aa4e23cd15da860a1728290d2a67ea31724aaec86c9d6a2845c8c75296a58a3c829c45245497c7eae62a2964aa37887f9e2bb0b327cf11670538b1c55c4551a64b1cbe3c4b52ae93c153e3c4869e32767a8c8f5f))))))
(br 157
(br 99
(br 81
(k 5 10 0xaf97c7148c08f58c3447b4468a551b0511ef112ac90bb2f93f1e4aecb65e97)
(br 71
(k 6 7 0x12a49e0ab9232345e24a89553e0aa512e1e5264e48ad7c6892b2714a49d3b193588c9c43392e4aa3576b1)
(k 7 12 0x2944954a549f44e8f7275161948349ae425493c1572274955982dc14f148c2791f4aa5c7b9193f69e6f1051e6921e5722228d3f52b0f528b92541e4554992e4e5274ec6425ec65da35627b095598f11e478bdc524fa68c154a2545990719235621bc8925464a6c5892a7ba0d52850f7097b0c15723245c8fd4ec1495598c925c95136f75488321e49cde9323e5da5d6271)))
(br 134
(br 123
(k 6 8 0x930b538a5c5fa8c25d6a588b151a3413d0f2fc28e4af1588710f69510a43ce28b5aa6c116b52161e2459249c23c95e2a9)
(br 135
(k 7 10 0x176a90a938a5c2d5362c4255625cd452e431362fc952ed525509b59859a6d6a0e29b588b121552670b12a4d61c5361ec9b5984a9c4589727b4b8d11733f2ccb69d09b2556a2dc8c96f391a2414e2971a2853c53a3c4911615aab271215528b)
(k 7 11 0x45bc428d922fc68a8c5d946b18c85faa4bb1522fcb18ca5de33f0b1388a9518b71a2a8a8d7e33c5fd46461462fedaa912f1524e972bf45add5178821d52b516a42afc4292f33d3613f4199d62bb0b52150e215625fa5c454fa2c43eaa48b2f8549d44692e8516d54ad4e22d572a38cccc2fea22c67e414bf3c4d12c53a20b3f5d89f93ccf23c495525c9115452a4eafd4727)))
(br 104
(br 69
(k 7 10 0x23c7e8b93891e9727e2e52e51c643dc5b8bf3f47d7216f3f47c149c9528a9192dca99f8a92dc4e973199988d2a5eebf14a2951e2dc719495d25c850e2a94e915415730f0bf99a7e25e5fccc2da855fcfe3225e2a57f334fc3890af7929292caaa8855fc661ef1)
(k 7 11 0x713c4b929252a1443aa42328543a7410a5b4990e1fa9d3dbdc415723c49d42887ae4b120a5f8b958c6443d72fd3da5c478812748f4692316d421f4810be4663eb923d2e4cc5f23c52b3de22dca9096a7e9588a4b6111a4a93b1f11e789194ea157ea31421c52e1732d51896a5d0f4790f318b90f123d6ea128a23572b117278aa67ebb))
(br 124
(k 7 10 0x1ef231527ec949387bc75256484f471525431d87d4c96847c952350892bdc92c9d7f451669688f1c61e14638a74a95f8f750c9290f3dce2a949c0b352cf61efd50ca45085fbdc25d6251c9c33d46fd1467b83aa8c7ba154227e93afc22c8ef738aa64af1)
(br 94
(k 7 10 0x1fa8ccccf75144085acccf743d2738ca47e9524a6333f24e1ef114957e49e0a129a4a561e136bf2c42fe66878bf54838afe728b0fd4091e2c53a978cd4c2d9ee43cfd20a8ac645faa516464a923282bf52eb9)
(br 89
(k 7 9 0x464f109d8c919495e2bf12554aa22e632274b93c5fa970a93392e294b52565246450bf45492f294e89710538a2c455167b5c842c5529465e30f05fc644e9e3492e4ce41454afc9520a4aae52e2fcb913a2749e7114a4a9055088741572fd12a284b59789d3c57ea909d5fadd173f)
(k 7 10 0x1467ba844aad451afc43cc93e9120e292a8cf750835a8c8b5fa041ea4ac3d0e564b1282f74192e464a0afc338e2a145a748a8712c44b88545afe3225cb13dcbf92bc4454752d50e4a8717b8a10711d4beb5518a32c28fa2d7eb9)))))))
(br 145
(br 93
(k 6 10 0x12af908d589464d86754c34468a121aa1a54e217a714d88725aa35493c08d2d6130d9790d679dc0f24b91ab92554a2c4792550a17cff5187fa8c5eac4e2c7)
(br 77
(k 7 11 0x2cd0e21d2a2f50d5f87fac4f91625facce3332a62547a9294a93df21c414938ccef64f8692524a4aa14a4933869c5670f17b33d3a274b513e67a15e212a38a757a0a938ca44aa6292a744fbc5f2f71524a8ff3b8bf33e4e2fdf2a30a52a4bd7b8bd24aa58295b4954620a7fa8c5ea0a85094b25525e9c52ac7)
(k 6 10 0x9f0bd4f89d3c552f710d17ed1938bf1e2d11230d54a8c12ab5274a37b8956382fd517bb443fd0f3dea2c7468bd346322d4b128cbf3e438af45c85ca1b2fadb1e4e7b)))
(br 93
(k 7 9 0xf52e4bd1f2688ff2e4bd5a8fd4bcb47c854ae58e6884bcbe1af1088ac67e344869a25eac68e28d9e2e45898e6889b5ea5e5f190acaa50e23c2d4a126e52714a888a1c868f12e50d9f87163d35621370d21a68adc2d4a1a6a3c22d09869a22a58e5e9c65f0f)
(br 77
(k 7 10 0x42a044969a21e71678bf94a742d4e2f111942858a5d1e25abf16a09f535fc64466a70f38af4063518e32f3fd2e1252569a5ea144bd525e9c61ec7152928ff4b863c7c4bc959212e67c95e210a38a84f52561ef90714b884a5d46204b14957e534cf4945896b111255fcbde21d4b512e5fa14830b5379062532f4b9c63205aa54e3291625b895428b697b4938cbe1f0d)
(br 69
(br 140
(k 7 11 0x3dcbf5ed4c0a9b6a145ea7c6f0e2cf7b8cf1524e9391c56b6d4541f50a38af57f47172868b91c59e2e45a9c57b2f172418859e9415f9290e25ca1eda3dc8747c4a52f2f33c216922864a2d49d38afd662fccf47c8568842aa49d0713a99e1c50eb5868bf23c5a952710be9289d4f50620cbf38a157b6b)
(br 135
(k 6 11 0x14d54ca4a1a24a710e25bae4c74345a9e250aa69a12a851c59e3f4a95ecbc2d450a151a294a17e85097315253251ea789425b56a711598aa4a85548f917f0d3456f6b)
(k 7 10 0xb71fa3d49554888aa56a23e979fea93f52f2d1473fe2a142a9928b794868c442dda315a08b705aec2b99faa47e87154af415311b5925456ee8fb465abf0a9434b9888bb90ad143431d735917268a1b2f8a92f2fc5fadc4192f3796d1f4752d2855faa64af1)))
(k 5 7 0x16e0de41b1d52c912f869a2f11ea5e894a8da2bf)))))))
(br 123
(br 126
(k 7 12 0x5c89555c443461e3442fd164da842f4b332ae421d661f259a847eab388c94b5471f09b5e8ab0cf29598b968c942853a5c8a5558b91c57a33c4b99eb96889d14ab926c32aac47529929293a9c4a987155a1567190a18a53d8a4a7af95097229cb968c3c4458e146b968c163f3b)
(br 81
(br 145
(k 6 9 0x2627ace42927717238aad5263c641ee864d492aad3e49519638f110a78c95a30513e63c2447d2555a423c4ab7c9252e455a558e47d25465a311)
(k 7 11 0xf51eaab26c8cc247892e3c4c9136bf17eab9c82e4e254936f192c3425e324356a33de21528b21a255a29b12a5ab3d7e21a71494b92545cc655711068bc4c792855a545cb44c78f8549a255842aa57f250d11a2b95f8c73460b1f888b92544ac452509522471af846a24f52be6505f2fc7fafa5672c912e88a5e93c1493927888bf928a997bc61b3b))
(br 61
(k 6 10 0xc725463cc42acf17c98e528bf24eab5ec94136b112ab582893936b578c342fe86d11a29884a9fc9b92852b1cbd3463323)
(k 7 11 0x1e2a916a468a52f6324dd0d1671921a8cbc5528b0678d15eafe6e4363214a5eb1e1e16b0d78a6c9889b2a50f3c64a19c33bc61a2253124a4c53f38ace32ab1521a2813c45497ac74d9311532518e548714957b1955c8c4a82a5569592a6211ab12a4b516a54bc493c161a50ca1ac4a52a5a33b))))
(br 127
(br 126
(br 149
(k 7 10 0x2fcb90f95194b4ba843458f0504c666bf075215f2a3508bf68865295731d18e0ea5ed2e620d13d8a951d2d2e14e414a35cb1c409425384b956a35cd2d4a2942e4a951aac1765e172a52a546142b929cbd3460a979fc645088f096aed427b4a84ec141fcf6955c8a120aa70d182ae423d2e2e4f6959f8a11e23ca0ab905c9399ed34f695528bf3443f885a18a6cf51e54c17663509573d3da55f30f)
(k 4 7 0x345150e23e5464c4a1324bf345171f))
(br 91
(k 7 9 0x9ccc41c4a790d345fbe47c8c943519549050e2c92d5173f0a95a94d50aec5c88d285a22d4895485caa429cce45b454a294b916a2fd1252aa69a0f564ce46488550d35f30f23a908a6cad424ad7229b211922ed42f9988bb0b95fc550f688b105ca2e2a15251a6afc5fa4238962b50831c67227491a6b261b33)
(br 156
(k 7 10 0xf938cc4525eb150ab2fd171f1362a49b5f854a547164c342e58e7c8c7988f9156a97a82947d908a72e4ab9faa42ecfa53972c78cc8c909314fc5552a5cafc5b6963e6bec94161a13f448b12a4fa5f0c68291f2ed56678ab9f9c41450563952a714a2a4815aae6332b)
(k 7 9 0x4d5211218abd44a54d2a5925fc342a696829052fca4a5e3216a8292f3f8484c42a5734da5c65e32b1024f98e4a90d4acbb144e20ea95192c74d83c5763267f19548649720f15cd2ce29f14e389195cb1c90a560b23))))
(br 126
(br 149
(br 74
(k 7 12 0x82a744b8f2c70e616673a1aac2ac94957574bd2e54d11276a9a23432232f5981fa752905f8fce6ab7c9c40f248902a512e535761f491424e6a1948a53458e25c93a853a2ec48a125d0e248ce4b6922849cd562234d0f24887350ca44baf4252a1274ae13a469cc4e974d1a4c143992e5daad727b14d45438a9b3955845a125d1097c8b91d69a7350850d354a1434d25c68be53a8f)
(k 7 11 0xa72922cce22a4c73c54f2f17a1e27d54afc5e8a525e94aa4fa0829527d246a6b338c948a84b9f57e0739489da485d78c1454e923c6da84afd660eabf7ca841f5424893a414c724a82bc67e1e2a4a862a13abf7cb448a94a534b32967a2948aa34528e67924a5d9784ba2aa92f57e2349d29278a942ac9748af44bb4412e713c53a488d10f6f112f493eace0ab9))
(br 157
(k 7 10 0x7110231e7a7b13d1054eace9214c5593aaa9ed3d7ca84284794a949829055549ad84ca1ee7ab90952e67a1e4954f422c975cc169222caaa74558ab2e4f6959cb444588b5989d638852dc2e5a25e9ee7e1723eb44c73c8b329452ae49c8bd2a4d1b6aab3f0b34287d52d265e06b0f34963a967b19)
(k 7 10 0xa49f2a1344b90f95082fe6a4d5114aaada217f355c9c422d72b7052ae57a0e2cf25f156895f19cb715338a925ccbd67190ab157619f83888f1c573515e878cd46717248942b7091286325f89d205372f598ab4545ba3a2e65eb308b5493622c9b4e89555b3da325)))
(br 91
(br 149
(k 7 12 0xa6a74a524258aa42e4ce26e5cc151614b2ee0a8d2a43da8422e0aa59f84dd4a29573058ab444887f22e6e398b13261a252a12525fd4d3a1162c53a50c1572b30f514285296a62750daf8f526ea14349da6a52f9)
(k 7 10 0x1773f1155a9722253a225530d0a92862a52b444e821d0a4ea6c43a2de2b31164e8a6ac61af909d7a9151722e69a9d8681451145a242269b0d27e4548986bd5521ea44aa4a10a1318a12e67e1e2a945c5420e7e414f13f90545a95a2116b92745cc341a2b0a2d5229d3af513a116a9284328e25ca74a58cbc5673b))
(br 136
(k 7 11 0x156212ab4a97268d0c49e760f2a52d45598e9512ad127e45a12b9a19ec2f4a19c468a6ca991c9421497a958f190a99b94e8ca4a688792d4a1c15253452a29d1914ed109b5e94b252a22acc7a19279282ed574368a542c63292bc42cd2a15c4ac9e0a0a53facde2b93d892972bd13f456869527e2772750e2ad14242e45ca958ef10a52ad2a4dc7168be51f2b)
(k 6 12 0x14252a2cab16250aec2c4bd4ba2a52a6c509625c8b12e4c9789ea116a10aab10aab9274f51724ebc4f6162f14f41ec6d78ae67e4e49cc14639a2f152a2b2b)))))))
(br 93
(br 145
(br 131
(br 147
(k 6 9 0x67b4431be415aa527a9515e5fbd5f32928a67ae448a622f612a884be12933b884ac4a694d84cbcaf2fcc6544518bd4d92a4698d9f0d1724a8718789912b5f3f8b95f84ac3d2f2fcf6c7)
(br 140
(k 6 10 0x10e5ecbc2e50e31d26bf2bc388b29c57226c568e28d86b3c928b516aa36781fe579ee97170ce2e4f2c75285c95aa6c5cb50af8bc9562f10b52f40c63b97d0a1c56ab18698f09)
(br 84
(k 7 11 0xbf19e7f8cf3fd0d5a90d5fd445f90d67846d25fe2fc94a1acf05ca361affa899caf172264bf2d48d8695f0f12a68a7a28c4acf6222d457d161a33c6716221e5e0a195cbd9f512be4af10b9438a149852a5420d4ab9162f57f878a543aa8446b459e1617893d7fa54948b17fbd4928bf7a8f13d52ad14c8ff2f4b117e2e56a870f1929ea4aa4ce32d)
(br 168
(br 70
(k 7 13 0xe278be41ec38d255ac70ada48b1418b138c342660a18e7d0bfa29feb1284949e2a2ab692265062b48ea8ab138b44388b1868ad2958e68ae418eb0a62f118f115288bcb45d62f095093944445dfe88a1d6218e84afc18ccd4256140942ff050d862e68a1acf5190d262f15687b19a2a8a12c65a84bfc26e56cf0f13fe2e868f13fda2874c87f9f43fe5acd1fe78a5b3117e63a1a16b317fc24e295)
(br 77
(k 6 8 0x21e67bc4ff1e292929162f1a4accc7098a65e27f815526f156be4474f94c8af2fc568e30f3fd630d)
(k 7 13 0x12f18ebf43c63972b117e2e61e9333c868428995ac3484858bc566a118e2c5e2ada48294b178acc58b1c58c364a16a58c345186521ea558acc52b1d722049329495a6424ccf95d048ba1a6391731e5a789095f8424b5b3cadfe4ad0d879ec869fe265e2f922e4258e4261a29e7b29e8778895a2eb97fac52a7f)))
(k 7 11 0x4999e58bc478acc2c5febd2522b496a55e24252d7fbe456926c70cf4b5e24b5097f9091e24b5097fa562e43d4512d4abc44b5095095a4b52aff7c858cb5a21fc2c4e2931724a8e2254b99694584bfd8e8d18e142f93447c9a32916668ae42c432a65a2295721ed2ac79683da04bd4a445d2a59ae42fc8d569721ed2ac784882a963e4d1a29e47c98e4bd4f4a9a22cc51b459f2d22e68abde343)))))
(br 127
(k 7 11 0x2573f0c726258be4d1469529a99c097234d65f96267b18874846897ab19fc644a952254c798883106c72c62349b15683b3aa6320a4be52b2d12b051722e58e54c6656a321282895988b12a61a0e253972c714aa98c85f9634fd094997b351a25497b195691d12b094c487a1212b09988d143d0986cd4234b586aa5332f)
(k 7 11 0x939ec2958e59909234849093fd45274aae442b443c4255e3433dc943da5e2ae123c54220b116889ac261a7a9431a4a1ac4389ec26d8e26d66549a31d26a688b154bd64a992525444568679789435542865f3584858acc27e87a19433da54d12a64a4744d6132f86909121a1a1295435eaad)))
(br 149
(br 127
(br 81
(k 7 11 0x9ccb433e724e67f190f15692120f2d0fd328eb0921542f9038ad4a58c8f941c8ea12fd5093941c52bf572810a52e60a41c5ca95e22b452ae4710715ca4d2e0e2b95f8ad55b1ca091d41de23f5072e483bd65a1f41f672cf8caa43e5fa5aa0a20a9ace4839f2fd788cf292f91522a3494c4afd851b0708d8394a7cbf65a9095116b4b4161a95)
(br 73
(k 7 10 0x7c95aab20aa121a8785ecfcbf8c88cac4ab4156f390e256a322fcf114b19416422fd194161226aa10f950a544667e84ab4142717cade1f2f14b43d4225aa13c44251e3c4a13dc3d2a2aca514aa16684a95a7b10f1171d12b095087156be57e12a5cd3421e7b4aa960afd15f52c1fe96474a8b10a5abf4996a55e2142fd829172135f212a12b49b15a5cbf57f07)
(k 7 11 0x10910da69357cc3c90a123e4a58791943e72ad1215a8ad1c497a841c69a7987adc78a328297e4b8f9b189715a508bf334e24abe44aa961efd07ebc52d0fd50c250d7c8b120ab720a2929596a1a8d838a121e9915a7e85096b4b5bcc47897e272ad15a508a12f52afd15a7a8e23c87950ade1ef9a99cc43478be4ce458ab21ab51565a9434d5b9172545592ecd12e55afdfa4b50d18e0f33)))
(br 131
(br 103
(br 95
(k 7 11 0xb9a1a2d425490d1c536630b50e292a85023c4a09e24965b3b11a63548990f6850e28d68899ca482c341fc9b9d8c62a2713dbc52aa30f14a8714941fde29550895568952b572930545429b1e240aa64a4945aca44c96af13890f2a30d1020ff513dbc52ab3)
(k 7 11 0x5d14b3d8bab90b9968a1254b3af83dae696b503d91b49509a25c95f2e65a2e64f0510da88a3255524942a4959791b15af83f85f4c897c9497c54e2932867ba5bc44a97219a6322e66414792550d1424abc42347f4a952b94990d2e4a8bc5670f))
(br 91
(k 5 7 0x23c0e68f68a1b0525257d1e86ad4509a20f27194838a4e1b0f)
(br 73
(br 95
(k 7 10 0xad494948b1638ad789c4a18c73c44696315af911436a293a5412b2d43e86436a212ab131e4eb92225c8114ae9511e56ae4879c51a2853625278ab445a12a105d4aae5fb2f1e22b438a84b97e8ad284b946871234b91511c51ab16392d0e22b4a1928b1434f14a90912a575cd2cff17)
(br 135
(k 6 9 0x5cc149f8b932942434f223d1a9518e789518690d5cac42a4be2a64a3c48d24aa12c4509e4e2116651e47ea12a10713b91e8d4a886a34a8a12fd1422eaa5732f)
(k 7 12 0x2be8f05daf87f8bae457d72970b64b92907f4ab1c518be47ae6be2855f096a728dafa3e2e344b91424bbf65f052723f96215246ac67e12558d7c234b1afa3e2e15c0bd2a5c8e2671525f2a22e4951720875f4aa3c5fb1a7e5b0ee12a7121aa92fd2c7ea5e5ef1)))
(k 6 9 0x1053c43c532bf0a128c788a17eace962cc2ce96995f8bf43c5181cd2a5cc3e868d12e78951424b3878b35fbf65e7b))))
(br 119
(br 135
(k 7 11 0x1113f4498b9a182b4a13d526f94793d14a508f35321246911494b93cd0cf71711e0731e52d3dd34a51a2255fa1ccb11e55af9a98f54fca54544c9a27e8488e254ce69510ab12428a8e67956be686ab0f68a9292ad4a1eb5314329143284d13caadf2b7)
(k 7 10 0x22e888b728d150959089596c4556f901f2a396c5d421265ba8c499152951a09b99d4a9350b363225a8a92d8ba546892a5d63246452c5d1d96a8d56fd0cf19e2b526973f63219e1271533e332f16efd5082848f8aadccf5a84fd464690aa11f2ad2aa28d7212e3d851d7df3411463dcb52b110b92b5464c4afa2ef94abf55709))
(br 91
(k 7 11 0x1423cbe4829f361105458ad284bd27ed13d8cd1e5f2ab11e558f223cd166ccc4587cd4e5214a14b2156a2c66a45563e5338698c569428a8b10f2710b1468713cb441c51a29c428f6713cab42b458a36a6f5085848f2a17c9cc559421431533e6e2864a1ed1521acf1427a8b186be4e293)
(br 103
(k 6 8 0x2ac2cd2a2cd727b078d0ca61f4a10be95498f91092fcbc7b59a644a82aaad0d7c929434f59f933173433c80bb35498b559cbe12ad)
(br 85
(br 161
(k 6 10 0x264ad0ad318ad255ea15a63222909c5e22e4957e9ed3f15a58511b29114685cc44ad58c54548e21c5a22da0e30939a55fa12a552344890a6305f29e12254aa2551a730c6469e43b93b2f9c55af9)
(k 7 9 0xad3f45694c3f5f28f22211a95569097e8a6234b10cd2c62b5f1faf947ccc318cd2e5fa12a96a44b925a444ad12afd319ee9a12b1109531ab44abf54a2347a95471152569a3111a2334e20f6734abf5f353))
(br 73
(br 151
(k 6 11 0x7ca3c99078a5452ae42ea85fa285323c4952fd5a8b11a8c9533f14a4aab22da957e8f11e20ab6d39a55f35112e254b94356626a95435f309)
(k 7 11 0xf12e450de2950155153fa55e2b10aa598557c8b945afc22af15688f11b050bfaa8f99ebc52a2cca90f695415731111a50859ae60a66bf47e932568992b54a17e712227ea55f218e5c9e2b31e31512a2b5e2f9a18b3066bf542116f156925589c43c4aa3c55a079a1bc48d8888d10994a84a8bc5fa95095788f156878942952fdfab93d83c5625512a790f3150e211b11142fd4abe51f17))
(k 7 10 0x14d3e51617ef9a8a12630a17e9e23c62a15a509ccf17c8f19f84cbe6134305097e8b7e81cd425aa1a9984acc478b19988b26566166ad0651164a962f156a94534713d5f259a64c613956871889faf916249d32204f12c47ea4e9931d34a88f222292d45e28a846d453914246d848abc5f34316250d191e225542fd5293517efd4caccf717))))))))
(br 131
(br 91
(k 7 9 0x24af934423483948589c4549628386c64465525e89792fa59c454ac61ab51f220da22f4f919ad19493b4f468cbc9d8792d69ab186c3c2b42c9633f548ad15b257c8991223c916ad08d2a8979c516a90f2b1868a10a5c5e8a8d296ad1254cb35a2f1)
(br 103
(k 7 12 0x20cb51190718cad4bf9787d2e6820fd4ad05e2b30952e61e10ea92544a91aa3789672ce9911aa110e1a43a8cc8ca3516a91294cacd7ed122a849095a8992a4fd96849afd4b12afd2a428d06a5a35e22e451a0c2048d5a9c633171e25f85a8f30f0ad8c86722d5222d36bf978d11a2a8c3c568e3191522c936f146c34254569524ac361e264a92844d9fa54a55e2f9)
(br 127
(k 6 8 0x63868a92f154845b45fb151265456a264b09c45ca7aa4aa44f54950bf65a52c4b6c22c692a90a5a4bf5e317)
(br 139
(k 6 7 0x8693c578b5549fb2d1629782a5628347bc4a5847ac507190c73c4c6132832328758896a3478bf43ac6526bf)
(br 73
(k 7 10 0x464f127e8f232af1662c67e3c5f23e48d0718c966b18685c8e25763c3c8c9196888c95d8e234a88ad21632b186afc2ccf93454216de249c78bf42e5a2638b9172589c61b194b93f2825ed24509554abe43897284a4e1e6db0d87828c715cb1c1c62a88a329c8fd2eb448cc357f2f)
(k 7 10 0x1074f041a1ab110d49562f15484b85c9c48f41ac6333f0b9968c6458a908358c667e0ad1c6a29fbc4b959c3c588b1688464c6b1868690a94661ab159afc5c88cd24b5292bf598b55e856c3c92bc5f24650f0b958966bf3c5a2162bf3c478858db57ea905a90b6d2e50958c661b2f))))))
(br 127
(k 7 10 0x1150633be2a2d486afeea6721a22a8ba366277a2c8aa6211abf869dea312e5a88b212972fc7ca6a21c714cc3e1b2f24268942136ef0f17c97aad090bc62e8ab46621064bce222d2f6891558c3c909214bca33886d58ad61ab708b688d18a8b923a8aa85defd)
(br 135
(br 91
(k 6 9 0x9f97a3c5a3152943c50e66b3c1633f7897a10ecf68c943354a28494b45f2ef0cf0f948d367a3c4d122a679f233e12719789115a3ec548a8ca42be5630d)
(br 151
(k 6 9 0x21c8510943863d2566ad22a2a4ad679c42cd42688a9345e32501e5622c612870f9488a6c25624fde29333d5a095438e2f1425330d)
(k 7 11 0x24cf51fa2accf56c6467c344c95a7e84195c69334bf67c947e9113f62e4443c97ead3f55613256846932d17eafc929facd6794c454e256915688ad1c6327a87320df23f47c84a98c58a4c788c6875288724d66ad8b8ad1e24d63b2507caad5af567d0c454869eaf98b83d62f1515a869eaf949846a5c929ea22dfb153e5568f)))
(k 5 7 0x4565f1921a3f612cf25e7e8fd9b8b72cccf4356a19f390a567bf63317))))))
(br 89
(br 145
(br 131
(br 77
(br 146
(k 7 11 0x25233d3a63c645f85fa759e9498e86d446699e2f4cf4e89363cb452c63a4c4eb3ebe0c7a5a4c4ea1a8eb3ea30f094d244a656cf508cf09957e927cd14a29f295ca57e2658ef70a52c6924cd0f2bd920af4aa4d8e274f72149909d294ae34a8d9ef1)
(br 74
(k 6 11 0x1091315e99e9d12daba66071a49f2bf2d5ee1a4f92935187ca42fcb5a8a1212667d7d5187c346485490ac949b1c334f919249b1e7a0e32d0f6428e305a483dcec3395ea8cf61a25ac90e24cb3e62f1)
(k 7 12 0x1f3554c413a857a833a5ac910af13e851184b13c55a41509162285034513256ca428d3242c34c71625299ef12681e32d6497e67a8c6792f332524bcb14161b0f19e33c33d42bfa28bf25cb5949e2f707f64864c14bf49b1ce349)))
(br 84
(k 6 9 0x93334a3126494b93c59f4b15e0deaf998f109558c361e33c8109724da29d15e1a35187c3486a4a6899ef1a59ac968b133c2c64a4a9729387878b3def2b)
(br 140
(k 7 11 0x274f1a4bdc519622e52519e5fd95410a55563e5fac6673b1625e9a23c54a1d4a513e8518e7b9ec3c5a228c85294fa3c55a3b13a78a12274c73c5ee71a485e99e9d31cf7049a958e2bc9f24da214aa367bc64a09f2f4678754fb44b6711ed734b)
(br 161
(k 7 11 0x508f7a4878a4c9f4a9725b15a31cf1449453c54252c649e2c7050c263ef71e30f4a84eeae41696f10f152c3d727b0f66783465a84c7c2e4f13d9fccfa584c9e2255927b1e25fa4d8e4249d21c439fca5a4ccf8785ca7c2d53e498949729f2dcac4aa9217f493468a989edee71)
(k 7 10 0xf131c4aa1aa49730f1923253e4f50d438205314a94af16785ca7c5ca4ccf2dd2c33ce22fd0f0f17b946cf928c931cbf43c4c5e2cf4a9732b087d4d293c54217ea338850b34c90cd50afe4a1e2c71eebf43d2a3c43c52a58c3d727b)))))
(br 123
(br 136
(k 6 10 0x1722e56aef092a6271a18f18c9de7b17a2327110b371457cc9498a557e4a56a14b2578a6c7ca62928952e525548970859ea4a2e63a2b68b6b18e7b7793127c1659a5fc745eab49f97e779ee32ab)
(k 7 12 0xf52521ed8e2c51d558c7345e32509b9e9a27a831cf13d957631c40e6d131cf1b1a6e4b052627ac247a8e233d362e63226cf54ae72215511729719e6397258ce4f1928989c49b1731984a8c4a43daacf1929ea3d52f1e3258e89b4642527b5f8959cd4b64d0e12ad))
(br 119
(k 6 9 0x28c639471518e9f82c55abd3242ad5a58c564b0d0ab1ec31c7355d0d5b0f1469f896a5c96aad8e31e1f11)
(br 86
(k 6 12 0x254a94d424471255564e93d475e284d0c5593a255e24bca4d0ca1d553584cac4da130d242a493a12a4ea134355bd416267275563443463a3da1c648f6952c5e325)
(k 7 10 0x156848f6952e4d114e1ed2a688f11e27f5ccac558f626ca91514a9367b78c9416a5798e9b2a52a50ca1c15a2274c7424578e64ebd4a58af425365252154c365e17f1d4ac6389d344e64b9e27125621da2324d12adeaa9068aad0d3c4ce1ed1d639052fc9557a6e4a99)))))
(br 123
(br 103
(k 7 10 0x1e30d078cd4f632454ad65f0f21a4e4f117c78d26321054ac34414f186c957ea30548ff378681ec9b979944d4b53da74ab8790d0f65a97e9d07b48aae32ad0928f15c953ab84aafcf1a3d44fe0a125652868850ae714eafc252a0db64af14d90d52c43445ca56b0f23a92afd5307)
(br 85
(k 5 8 0x5fa0b251728c823a8538c657e4b5191722e50238943058f8671ee1efd)
(k 7 11 0x5ec64b509928e1aa1a32244a17eb244c99a5e98e2f56a21a949c4489425398efd64c3c6697219a5c9a2fd828bd274228ca82a12b92b6324642545f94b3443d057eae5420978c9c456890c350f4caa42b5192fbf5929317e1470592821536bf8388cafc5461a1c632ad41c1c5376491928d072e52e12a732757efda98cd2e428ce22525b4ddfac914ba1ad41c60a1f6321721d4fb190e22e5a3057ea5e5e9f)))
(br 135
(br 91
(br 92
(k 5 7 0x97a828b07ba09629d0a0c15121ec3dc1522ab13a2823da4439a760a27562a1)
(br 85
(k 6 10 0xbf07348b342fc2154248c141cd22cd22d044293a488e22154e2849d244da11219f05425428522c38a76927b0f5908a92757e3459af9)
(k 7 10 0x9333a147f0995f852932d182a2c50932335221a299294ad45ca425959424c629e5e2fe2234466bf450c26a62a49b2649128652730d12c458c957e0b1499fc910915390538a2d930d2421ece2589293f49093f58c94416524bcb1aa9c57e1fc499c43ec947c9360bb2f3e4b624a4f3db3d429d)))
(br 103
(k 7 13 0xab05499d2a92bc45587f5c8b52e5e27b1e268845bc47b9286496a50a2e5e991925a87f2150932833a14915585589293cf72125455afd3aad152949e221a788ad1ed3a9b1022fde23353aa99281bd16a927278a52a1aa22b68221a857c878d0c5090278d44f67f4a892a528120b0d16a92a0a6687f09cca6a67ca2d2af120a4be4a6884abc4a994a74e20ca37a5295544829c57307)
(br 85
(k 7 11 0x1430e24da2e7b232ab8f61eb531eab10ce4e9ee4a17e58d25250ce848afaa6674da542c5173b8f9426a671a1ab42b454a328558819ca94aa1421536ad345f222ca74649b3dc44a18669c4ad344335029512ab93384ad0e822b4d1254bf10a4e4ce245a2cd7c8254e71f1224292a254a134433889112f145ae60a12a5399d9b3b0d64f4b953c5cf6fd)
(br 139
(k 7 9 0x4c963113f422d5a4c8a92149d17a649728b7ecbc2159a648f12b5621cd3263125789432a532252bf324f15686697e335e2f9151204c76485b22d432f7ea4c92a8613a7f07fa1bc55a151789fc58c662231cb934431d32bf19a5ca845f97266932173050cecd52bc5fa7b)
(br 151
(k 7 12 0x16abd11663b2417efd458e663a64122c9639ac4c8c9274c72e5faa705ec45fa222fd4c8425fa9705e92b6d7ea2e5217c67232548cd7e8e2971925fa2d0225cbf0714b8ad45b261a25ccd1554a4e27eafd3a414414c938c1c3250538a64444e24abf58e41c20a669c45d4b85d50bf57293)
(k 6 9 0x1435fbc4828ad19a952e5e31109563972192789425c9ee0a1727f1ec789425c99d9afd0c92fc5f93d2a4dec74a8fd1fb052c57307))))))
(br 92
(k 6 9 0x11f1fd6ea325c1fd3e67ad413e4999e71a596e24cb727c6f13e977ec14519620952c6be9f9fd264f99ef1)
(br 74
(k 7 9 0x45de29f12ebd00e329a1a7d46c91264b9179987b324416523c5fa9f51afc64a0aa5a5a0d63d8a1aa27b3fd2de219c1bd7e1bde28b99b3c829e26492d14b0517e294b137bc4c98b82d854d7cdef10fec92223f9367eafd26c7)
(br 146
(k 6 9 0x6789f33d9aa1094cfc49b1dfb0510d4a5464a50d0817ea7d2e20a58a4d8ec90de24cfe28d3e0651c6a21febea367bc427cb70a978b3c3c59f57519299f845adc45b3e660b13e9a2274b138a4d8ebf)
(k 7 15 0x5a8b7829e23c57e8b13e970649e2fd4f8c914294afd6e324bf0b53dbc59ea31626484cafcf649b1c4145aaaa829e2bf45843592b710d64a7c435928294b78b3c4e9f24095227d5a2649d68afd464bc9f4b8b110d3db2482888b457e936388ea2a3f50927f1d4a494c56aa0ea9d96afc94b242fcf64f93352d9eb51024e9299fc144552d5f99282b1c2fd260f6a36784ea8d054fbc69271)))))))
(br 136
(br 119
(k 7 10 0xf6970489ed2a5853d569a30f0b93dabc2c4a647d52254b149889344ada18b10f321162484f3434b4f6c718e126c793889344ad47df2a309f518531ec329124aa8c428e6ad6391928b252b49394a2b68a4965a7b5e87323e58a8d72f7)
(k 7 11 0xbd31c589f24c8c73da542129563ab4b914a66a0ad11431ed2a242c72f44f5e284a555a334a96888d2a5732b05687b4ab1cbd3453654c942b58e11b3d7c8aaae5522b446a54638ad19a93a557ef9988ad1722fce27caa64a2e456a4e4f853c9cf6bd131474ad9b94e92b1e32f7))
(br 86
(br 123
(k 5 8 0x31c932fcef0c727c93190bd31e6a12335959ea3d5df0f17a23a9b6388eb1ddf25)
(br 135
(k 7 11 0x17ef94acef17ef501ed2ac74d8c931ddf25085254913184ea54bd4987c9363e4b138a543e522bd3448623a84c7ca718c12a929ed224752724af13c90d8e13aef1ea78a54b9212bd1f23c8789e54a2c47924af18ea12c72d848be4ff125638c977c745fa42f526aaaa3e17e957ac24e743)
(k 6 11 0x1474363c5463c340d12f6333f338bd17a235a2b14989509f3e63e95cd49fc647c8f984a7f433bd4611f4691d4ae6a29e32672328aa7e0be4c5f2b184d0d8eff)))
(br 81
(k 7 12 0x956498e2a498a557e5cbdc54a627787ba0c4f8b5548f7639de89162468c74e96a669c6322fc713e45f8cd2d4e2a93bdea294cd14a66d24668bf7cc7d31152f518eef4a8952568caa4ef5cbfc2fe6a7c98e54886b1ddf25)
(k 6 11 0xee716386698f352a57ef70d14894a6497e286c709b78a54a93459a3bcd17a8c919abf0cd5fb444d8cd38b1cef3d85fd44f11515fb463a24477952f547448a3ac71a254b35630f))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 :=
  fun r h108 hp hmid e1 h3 h15 =>
    OMA.W315FirstRed.closed_to 118 (by decide) [107] [] (by decide) OMA.W315FirstRed.r_bits118 OMA.W315FirstRed.b_bits118
      OMA.W315FirstRed.closed118 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e1)
      (fun q hq => by cases hq) h3 h15
