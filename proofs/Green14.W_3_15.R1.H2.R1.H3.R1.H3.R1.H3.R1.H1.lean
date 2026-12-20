import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H3_R1_H3_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H3.R1.H3.R1.H1`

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

def rootR119 : Nat := 0x801400000000000000000000000000
def rootB119 : Nat := 0x20000000000000000000000007fe000000000000000000000000000

lemma r_bits119 : ∀ x : Fin 218, Bit rootR119 x.val → x.val = 108 ∨ x.val = 119 ∨ x.val ∈ ([106] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits119 : ∀ x : Fin 218, Bit rootB119 x.val → (108 < x.val ∧ x.val < 119) ∨ x.val = 217 ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed119 : ClosedState 218 (rootR119, rootB119) :=
(br 105
(br 127
(br 125
(br 138
(k 9 15 0x21cbd23222e62b52c44656a58a8451b142fcfa26ca32c4bf4b63208da0d8421d365f9621fcc151d25195c9d44d8a1438631333da6d820fa49a8c44932145114d898ab30d1f542875a83eb044c936b50f631a264cca3c4ccea15f80ea8750c345f88318e8bc354227e874d9f56244c408813ea8c26ca14389b25d1a25d02bf11a96a9a9ba2e1364654681232a9439d5733907143898ab287509825e88693d3eb2c86a856228e99aa44494a3ea8d8a0448fa509e68e49c9c938c54c68f335fa7c26c508989c4651b499a4e8dcf41e46d93d6536875a850a5c1b50d2f493d6536875c89b1023f92699a1c4d8a69ec633eb04409175361ab90d23e89f9f4b5935365caf5462e5310872688d98c6c24d6a5c95950637272a6284f625cf22d486a850e1e4a125ca35cccd7f010974f4f225ac509ec9e325647d4f602b51274b87dacae50e08780ad4bd03e9dc974db0422582c52324657ab9518439f43eb2ca4a844392eb958bcc2fe2e28cbf17e571dc4d5465fc5c3991e19c771bc6351c9c97b1899a4e9f07923602868693c57aa30939389722d721e4fabfa68bf09724d7f4529b334b44f92e498fa2c53645cf4e229a9ac049ac445293645cf419d4a4990d1a4a52e4bd31a8c4467a4f6829cac66ead)
(k 9 14 0xc52f48ba26bf27e31d4aad18a1128710eb513ebd1224fafe624f44fafc9e97f2d8b843a6cb5136bd1557888727672bf17f3589be42e433e72ad4a8c11822f4b93052e2b48963d35462fc9a8ad2fe7b278b9390f943ad4438f90f943cc53abf2b42f54645cc75f8952e4ad18ebf9cd345e85f89b43a24cf5a88933d5b3d8dc0415ac79c85ecf64e13b29aa563ab46788733e7ab1067cb42069a7d509621ec9724c7d56afc29e39a6d068093e23c9325d5abd78c64449522d4bd4d9311314ec057e62867ce55a31448ae4ad99ead9a85f84dad4bf2a4bf3115a5e98a890833150ea533e7a17e5ec645e8bf9a843aa67ac509da963e25e5e25e9b98d3b25d3f9eab5e22d4bd32cbf0835a97a5f8a32a49f2963216a5ea0e7a890bd3054614743cfd5220c9f52b149899e2a4ea4e4a325ca948ae444ca3528931d53b12ebd9f89b2fd9ead96c444398e2de5498224ccf1125099e875a8755cce44b9422e4c12f51751952910bf7c8bf9889160a7c31cbd9f99ead968b132cad03aac4ad4b90c16a9b4384b9229b5895c609722e4b13a818d2f591633555539488a128e026b17a2735b439f2304f99d856cf456afe9a1829f324adce44e53e64be65f3316a4bcea25d3f17ef99d880a2428e02f90b92b66e975e8adce45c95b2246d5ac050e2d45a97a9f142ada6a4e4f0d))
(br 90
(br 101
(k 8 13 0x47c649ea2410e8f8c972a52ab071068e87d225933107d98a3221d42464ea10f2d1728d1f6724f416936aba873ecc63a28290a1c45cf449d1e50c65e64448fc8499111285219fa4d5b1508d1f41f53b90a3683112c998be493a6a26a998a84792727133159e83f8ee9911a15c774ca6c4c9e69da3c91a7693908752651751846d27aa89d98a349923611c7793a4d7e4ec44881838da7cc6c1f51224e0e474db272624788f468a18e9213e4fa26c9936c550f01142478791015fa347508acdd3f4e4ea9dac5364547749d1751817d42570f95193b4d9fd0e14d36c9c56a032324293cec3a9370da879dde5270d)
(br 77
(k 9 13 0x88cb4609f32106f8f890cc6665ac4b89c544e4a99091d0bfa69219cc36662bc47858a7ed7338acdc60889cb6624751b4860212660cec89cb444e62215833386d5c2595b47c1d602869f3333793d434752fcb14f8792c5272708d47933296b5c9e9a234a59d9014c9190da60c05e605e9f663151e622a7d5ec64b5931306ae93c356221a8523280a1a4d262609f3555f95c0ae8d289234c864c34f927a5111b80a64f247d464c43e9431524e81a470d58825cc4c11f28ad1e267710148cbf2c4ae3e4649270d14a324ad46927212fe9a11e50933869e450a1abf14b4ce1ab13a9313e447643014c9112228aa33472631d263015e81667a58c549ea324744788d3e93e032179c1c475722146d18224d326524e8386d8d9c6021e63a91d88ae45c9126086d2f51d38c648c86d909338e89eccc3a8db4b8ac051e24e20c9f11328b25f24e4aec749f8acc45e983190bd1b4f99386d3e6361b4c127a49e3a51909331b4acaf4575333cca321236f98ac04fa1018da26f90f93ec54529152a6631d50838893a27339c8388db338e93b80cc4388f920e83aa9335ac3fd9e722d71506d226c32780d2c9d9277c87d6091283b261a87)
(k 8 13 0x24f0d4650e21aa12b6422b55e183192b53e21a21aa13a886a86028709d989f22759e831114668e4050d2da7c1f47cd5531889034be1a8ca4d7f3b08ea1d4641d5e4f89f555f23cd2d5363221c51a7490c7602264107153ca7c41e429322280a8d5a0670cf9ec1c773c883c750143a4c4990ea35c8224cf88cf428c932b49f3e8ad50c642257a2c93e8ecc46099e285f355093a291d5088720e6217a9f28c7ca0e8324e930bd4993a132651c66250a1eab015fc6c438338ef215082b974b121c3382b9e62aad4f8770ee8ca1c1462aad22a48ca512645cff158e82fa1e66b9518919cd0310f1514b4ee4210f4344e2b4710e19d0714287868878accc48d433b90e83a4c263114551927699c36728e89ed2d1580b3d7e8b)))
(br 139
(br 101
(k 8 13 0x44ae4ad2c4870a31458a9e4a0879908a2a6a90a7a4f4ae7988a955a3f531127569197ea94504793e8792955a2b5431558a7c2421f47b2967a792c4264a18a899285f2232a152a1cae25b0725b3113141e43013f44f696f912150a864dc1e58b3da5c568e5845c92b3d4649ea871d18a98a1a8c891264a59eb245092241d194f53a5853d4cc04d64849dcc44e5fb231faa5286a98a12642b4f28da5c563eaf0e64390655d3e3e523142a1c742862b0135852d0750a6301142f90a13cc54a1bf68ebf)
(br 95
(k 8 14 0x12109894313a399f3913d33e87271318e850da6727e8a32bca18092178ccc35943679153f456c35011312860219f3921c97869014c5e36b99a2c8690d122a156850bf450c3672115534eb0d286020fd8c9f457b143f626a1a38a30faad122a16787d284285fa142569f4b98a83d9833986a03331722c4fa50b3d1620f0d0a17e8a1868a167ce42449d2655e41c7b5085e93a6919e3ca44b951c04d74b1e213e730af7ca0c43a2c8c91993a5a15b4d4c5e27ba384f4f701116535315c44fb04f70d998ad22c404ad3da5d9f3b27a55d339880fb1550d2428cb11bcc433e233d9c85c4cf3cc555a13e4c8214d74950c5478cc4cf8e9310a1428df3333c10e9d2655e2648d2f49d51945509ae031b)
(k 9 13 0x475013ccad45ae4505114055b3b18a2851f276c556879a668b15b3b5cc844a97a122a9192a562888a1ac90f6c5568534f70128650850c54fd464d6f30a5459213dab5734b1197e88cce4c9869425688abcc4855a7b1e64355a8b5cac45888694ac123627a532631b2daf52a46c514f21e4b145a364f48b52b255a152608b64f63628aa93da1c16d7a9562a7c404809f4912031b2b57a1193ec0448c3422d1b2f8993ba858249d230ca56ccc1fd5a41848a031f3b90135d2c27a87998d61318abcc98c04ff1b6287708a909ac474fe99a2c4b8872988f9ecee1123d9dc80a5cd74b1494c53d484d6484fe405432869894d0f1b5ca8c1ad2e435314044b272809adf22031b5691b14d4b50da59ac4b852cf636ad648185153fc6c4b897286e28c89715a3fa44762b44ba44a67b04f603234894b4b9ad720652b50620c4aa7c8725ca73b27a21cae5253109f8acf4ff1b20e328a156830a7ca92442e994456668fab50628e8fd2cee4ec7909f404ad9dc84ae9e31315a469113c54a202f14e90d48d2ca67b064cf63643496a7a2461ac9029a56c25160f01a59ad8aaf)))
(br 76
(br 138
(k 8 12 0xbf07d27d7e890fa09aa35e8c71237cb2d5e2bd315fc04519362923ce4307658fd0c75b6927d58879a029b29418c77519f5822669b0672ace43da36b6a7d314044295e44cfd282a4935371d09719e722273950e3a18d3e27e627d5fa8403fa853628597212781d457a48a19a8f1404da22c3f8aea190b2cf20798f9429b22d621333da843d9967d5fab4236422a49f988bf28e020bf3ea7c1f547017c92107b4051d5fa1c227491972156a9542c5)
(k 9 14 0x13115e2bc5fa0c9f326629528431cbf89ab4192af2fe622fd422943e94b554f55b212420bd0c7b5afd2d98ce45f84faf4bf4a8988fabf5089f62d5636142bf3142fd0648cf626f923e2544e57e2fcc1aaa84c517e315222bc44af4448f93e942bf9ccc6262549aa84296a260a82c518a1f2bf418872c4bf4f8589dc8731de7318dbf4799925f8af15e952fe5a8f81373d57b24c51271433951b049689f988f99cafe361ecbf17e56cd45798a6090733d7f2d8983fbcc4be5ac515d4d9464fb0415f473a9064fafc4ed2e0fe579170765849c97adc8c498f645c1ccf5fab642f517e1262f495359e299abe7a0d6398bf27a9b9193f51d2365abc9984593733a6a7aad9085695e951825ea9665a8c276cb5783dd34cf56c863e2629cafcad04daf54652cf117a4aa157e21c2bd2a2f44a942c1519311a57ec79c8871dcaf06d98a66bf19e3bab6434d18e6592a21d55146b5a557a5541c4895e92b315f94356cf637010a4abb515f8bd15da8afde219ea306b13e4231d4624e8728c93a361fc6b91c8596af24e4c66610a6b10b318dafe020d63e8eacb12e6784d9d55ebf7a9431e27d20278a3e9b0fa5897ecb07b26d8e1e27b5f836afd967517e25f33788c72c478afe8626d1e8b568a50ad2a4ea7b13e41c7b5fc6ccb6289b31d13121639e489a4226d8e65abc7eac4429162160e2677111678a4e49d0b5b3d9331ac4ccf619cd75b4b88b67afd431d))
(br 69
(br 153
(k 8 13 0x3cc2857f01172418c12e5e6142b98087a9e2c72fd5b2112e838ad192b1638c10d231cbf3eac47a8c931cfaad2a4468ea25e022c55ab990c34609075c84db04b94393126347262870ad78c1d7e14a56bd45895b0d03aa0f2d56bc58f130508cf86a6d620751b47b294c2242792c52e2947b2c47578b1d5a0a54da1c43962cf27a14a58d75364f4679e7212432f7a8b156a5d7210ab9284b108563c8c589424398e7b1425897297142cf5fc745089094a2854658ab58e14658bcd0d4046390e3cd4aa1608b109f3e91d27d0143a8431cc6ad5f8cf17e0ce79cc53687060a8d0e6797f3713656a0210ea0a6de7070ca3e91a9ba3a21e022fd212c55a25ea5a830779a5d7315)
(br 160
(k 8 14 0x1ea4a8f3255461ea7ec4d211fb1907d79c5542c119e11b214b489bf480c543594348d2667c7542bf089a1e9627cf38a88ab3c4f92667afe32043cc626fd0ea4e59e79c652a1e6679f5311159893b22af38cbf542b125a2c63a8ca222aa8e9ea52964a1077499071b4fe7d908519373cd34484faf38a88e937889fc9b95c79d1c976488ac1d47121aaa4d7e287112264be228ebc478a8e0b2f1adc842fe9a1f44694aa190c558ead22248e3a44c9da271196843a7667cf43a8758e8a17987523d5af59087d4b41651a3ece448d9e226671d6b60b27d1b4753fa071d17e48d3621d470120650e9aad12f8392f439434fd2f4bbce2ab9)
(k 9 14 0x3387b242933b83fc350123af10ff21648752aa869bc3c4fe7b63ab4465fa10e9f25e1a435193c4455e64751543a84475e28aab58e48478c749d90e4c4a114a957ec643e8f35095b1565ac45894645501131162519f50e1dc3ea1de719435362944b9ec9f232276423ce2a8750b043c6761ec878988c848cbd1d50a1cd648c40e3290ced26bf107146f219e764b51541cea3cc79ac4a324628d213a9e6933b889ce5151ac3ba4c306423065a24e2a755f8514b83f5e680860cb4eb1915b86a032122681c74968759c943292a1485318e9438089379c550eb91194552128d820fb192470d1e20679da0e329521a50d238ea856212248cce8ea848ca2a4e61a48e3ab15f8339523ac648689780c8450e722860279c54484f250d0e5f89b25d631d5cb3c32490bd490a5489a2a4aa8d821e7151fa8aa6c3e8678e2750c92b90e679f5370d1e23261a9558867b0424c9da46cf86ac57e2030d1631d20f11246978f19bc544de2a184575281f4fef383c848092f88a3a13e3bc8c9729642c920e41d15a386349afc4f4a58891314a3dd0e3a23a89bc41fd4b119695511d91a770d0a28392e3d9f42c23ceab2f4f53b30a96422427d2c458a42a58ab1d5a20680c344e5fb13025cae36d565f1112f263135285f9f555588aac4486ac6071d0c10f2b191a22147238086544d013ce63150fa3686d043c4d4b3cd467d2aaad328799f44d92e6d0fe2bab4f23cd0d1364bc049dc451b2109b41c6d8884d9d61a1d46d2963a4849da271156cb5735d)))
(br 62
(br 153
(k 8 14 0x56a5c5897a9f16c4754214ac749890a3a8ab1c93a2a8757880992871d4f32f52e1151930743abca31013250e2fcea2e5e61e7154057a97a59ac2b452dea56abd9212f2113d8ea2a0594392e5390abd8a1279e9215690d1431583abc8395a975c8976090d11d4851557b14276979085f51ab58e226fd1eb2129691a26234a1556430d13e568ea2b49f50c544892e5089f25ca1adc757e7b09f9890a28c5fa7de22fc8aabe0e284ad3e4305465795af5080b14a0ab54620c9317e56982a350c558f1b0f32467c95c974093e274971e55a24289cc4a68ea9cbd44f647011430d45486a42528f60cea33aab58e20f0d1fa1e62a10e7986b3d6226220e911e61ab11ea869024fa857e44c98c544e4a246c3414434a5d464ac044749f988a32542892f3d80bc57a12efd272f5404285e680c541625099e7217a43a8e0264c35829b)
(br 160
(k 9 14 0x23c248f22ca6c3d5199c8fd4887ec645254262c55e6a3296536362456f0eb47292cf60921119a6bd44fc543a92246d3efd09f4284ba1c936392344d3646c9b67c7542bf1364c52247c88c9d1b0ea7ca772113e809e7150ea9da458a3e4fd4052a102308c9359078da76c522220a0e475eacb52883a330129af524e56e431d12e1f3139cbf41e68d2948ca1d8e1d57f1550abc2948da8e3a49c9713b46e7aaf0878da8e0217ea120279a5c3a91f10ef350abc80abe46c2cb2d0e1dc80a32873a83b12e6b79a8e2ab90b94c498cf50e4f6762729b679e2196a319679a4c3cd969f09f3ce629b0a51eccf358be338b698a862a14214a8aa0e67dc53621d3b3cccf4ac646789f439e65093d9dcc5fab123656c5196289a6c51b2c78c6e3a40d1b11f491b6322ba36cec49eba36b3e2227c931ec9b0a32fe9236d345347565cde2a24c26e0e4ba2a752064d90365a375f1260c679ad94b56e3f4d13d6584f926cb7abcc56dea9ecee42ad)
(k 8 14 0x26d0d05889fa8c0e1b230d63d936918950ee4399e9b14632536c109f5084db3d62bf2e5fa19eb10d667afc359715154d4daf5e319058bf4a5498bd4b89cab44bae4bf3d89cac45893f5e8c789bc45897e25d7b034d8bf262b140c58bc5971d09cafd4231d375184bc8d313d83b98e930933b98ea30679ba7c404a15c8b49433158a1d964dc8e9e6304bd80c8c304bd8ca1b2f4c537150b12f45ebc6621465fd34ee162cf16331162938388a9f3390f94dcc46b0f38aa02931822c527074383da6c3d672a314b14a1154315988b128e728715953672102a18a8752947721d36cf17a528f3455629363c6c46d464d97e1dc3db1c3da5c31e362b49f91d34a227c931464b9ac89856d5a979f9ec588975fa6cea0a52c53e67136970f649b1e7625c51b042862a2fca31829b86ac44b8cb51ae50f21)))
(k 9 15 0x98a54295ea26ca34ab04bf067c6444d1b43cc5fab1122529133e421e7b1113e21de71547552c511e32c589531b498809e66b4b94b03a9ad1f3b90f1b2468ab2d462444551a33c8736c0448cdb1d1ea8e88d8abcc4767254a4e0da351523f9362a754dae462a3e485194051fa692124f01798499365923c4b8b14dc7d9e22a90bcc5c9272fb3c24693c1d9e9b24291a3ecbb385192349a3ecb07f8399e4792333c978fa6ceaad0435825ea5c898a386b1c1923d63a975489721ac751b141eb1d4048abcd2eb9146bf35851b1c970a96285f5697e5cd3456972f31625f85f56886a5d72cf3d828de2bf0ad5fc1c54a021eaa35f95ac78d9152268a85ebc6ae672027c91e2a6623d5014c63a4c62a8717a3d5018e901304b947c4f8c12f513318ac9c989013d63a2c4c122a12a90bce02b9202bd8fa5c7aa0213d8095b1515a4057321478adaa8b11e680ae4809f2bd98c1c548b1152bd0f2c10eac90a928d7af917a91938b10917a90146ae44ab044049160af52e55456952c983c35360a92c52e5f857af4518811928757b15f22946397e8d18c4758e5fa4c3cd018a8bf2bcc117e60a261a534fd4347ac76b687509ac5c97e49d0731d5a152c512647ae421a9723cd2ad3a821d3e64aa4a515b46abdf221a8eb14b121abf152448fd4360e2455a1317ec4d151230d5fdc449d075794b2c5214b9153f57f5b12e4f85cc549cc357ec1509ec202a35f95e1464ab14bf4f824d5a50afc3d962af8388e90156a8c7a84aa8cad809d4f92027a88324c87a68ad3d63aa163c6c17e8331e362bcc78989724c8312d17234a5e427b27a4f6029c87b0f72390c9c499062b4f6c786cecc333)))))))
(br 122
(br 121
(br 135
(k 8 12 0x156c713953b0429e3ab90c17c8fd9c9419283695f4d06b22d4ec18c8a6b241be9aa3b1c24e439ac8b53b06624d46598e272a760cb4a0943250e2309922bc36aa58e60cc6b29502952acb57835a644c8990e693a2682c51924c58e95558a507324556c920e7c95b46cd6c504d53937d3d273589dc9d0ec1538ab2bc35a9d733d1263f93e12a1854b252b649c95a3a655e32c50aaca920e52ab4a3a76a76382764ea760841eba8b20e60a9d7321)
(k 9 15 0x141324af0712842865e815386d2544b99e12f23b0a04a199ae4282979994126723518a4a9c99a5e5e266b9266a0a544a90e25e6b40a9e96c114b21546578b92be66262c14c931172890a4b14b93990a2e45250ec5a5a941023792325d3d3b27697a6a87a592f25a98a1c952929a92b7939b054f1b053d2e460aabf573233066612aad93867a46ad90829c870a340a5d73331732715a19ead638509029712e8b29d73218e9272acc109b37ae43d84ba466f5c8ae895a6c8c539333560a8c5383cd7583218f8af0ab5095ac72664cb149e8954cc49e469951b041850eb91921934d4489eae4c591851b15f229a1214f50f3b2edac32943591313692a9eb245352a909499ec8d82a78dc04638a68997eb2429532c5559190639935192a52a0cbc8ca0247e82951374b89b9fe4629492b3d8f2156826ebb211214593d48532ab608568529b6bb2112e4fd0f1d5cc0c2e52e26c609ad4e196955792915e53cf64e0ada0ca60601b5325254a52502a7609ac57982959685c94e81cf4117515697253cbe3a2949503d916c70b2cb3c880a3d2aad087648950fe8765abe4a164498fe5548d1e5414b9f42944391ab3a54c21fd314c9473eabc4e92a508cb5485051a52cf65d24e6f0f618516a556b1c4f5165081fcfb5d4cd36091cb53d5281ec8d3a6b052a6c8b9188ba59651cc4086b4cc8eaaa09f40967d5290ea153b044d823cdf5d4f66650c8f23aa1458a153ae64307))
(br 145
(br 83
(k 8 13 0xe71b16c89913489ac5fa6c358961cc951ad4a314bf468b9305374d0bf315223150d56ca424501359012453643d4b039bdd134861f2b62848c1c959363e6370143d829923683a5e4a9017b8a3202879ac83a845190f2b6430d5c8a31164dc1c7c842a64db1b5f92f28c122649aeb63c52f486570706bbba6a4050b1b62a4c1cd2a7b91b4bc87bdd8a1cd3b2369d8b6435369521ef7608869cc144e71b0534bce60a27342a2c86a6d7e9f12a4084297e5c9826717e1fb414e582912b62627cad8689099c2cd2a49d7e9094c59982a380821542b90914d89145afc4c5223f602c183b3c09e8b10d64a54b1a9687bdc3dd2149e0232442b162612f211124289548c9e1a1232718a8587daca61871fe722464f13192968f92864e2b6430d97887a02649226b1671e34f3fc8486a5636ab)
(br 76
(k 8 13 0x771faa10ee95079838ab89942af26a1371f4a8809ec9f2adee2acaf89ab487895127238971dcfb215686b12193c3c35c1d5ecb1464dc35bdc3de021e5213dce6775580e6631ee6f56c8448837c855b0724248557014b8ab14ca34fb145183baac9f628a309f4aa6afd5086f0eeab202cf27d36c104aa7c45b3cce20687a7c2b46789b3e4e0ea2b536cf8391f23a649ac35a420cb379f5470119624f0135c1d2eb30c18988ec9c4b8088b24e7b59859c043d92659c855a44c3b86f45ab5221b44b8da7b27c9c92256d2c83a26819bc9ca62853e8a38fe1dd070ab2725eb67b5789b9ee93c0433a4e7bc4d030809d5661d46750c1d36bf)
(br 69
(k 8 14 0x20eb31dc2b4b92ba5c8384a522ad08533a868e24447676a113b8092989ab5eebf12e284714bca3324838ee4852ecb5690329a17e527723a8095a975c8a30979d90740e52a129a3dc979d897318bbc1e52ad5fa4c3b92e315ee304bf21a87a02b92023389b3aacc8682560e61a09e280ab69a2ccbf22686a0eb90f789a1a4b4ada9f454ce0ead949bc7b894c84a365894c84a31039dbdd8a608672021854297050d6e1e81bdd7e9f03ca27472b85cc844a9821e58a21f4325573473b85990d4858a5d1fa81880b16427921a954b8a10b250ae490a02878f189889a8682c57baac2954241d3621a27e3a17c40a6e0ea15f852c1d66404468da7e8a52863b0343423abf50895598751ee854dc1d72cf)
(k 9 14 0x49d4632c50afc5fa455e7b048a84ad5f83d8d6b92fd5e930d62e4ad6599e15ec52fc9dae454a84ad3da5c8d87bb14b31272fafcf612b0f13b4a64f0d2523a9648565a7c518912949f28d8a25c4050d4bb2d5a0d665a02975c89f24ea35f83dc9c975989ec0486a0e80d3486ca44357275097868ad83b3d3628c9b2fc4b913518cf25a8e9d448c1d014dae4519074d92e5f883d9d9628c4860e9762ab432d3e49c65c1d2a4a4cf1075c9d536205291d52eb30975985accb3de1e896290f60844944914044ac3d72aba09bc565498e8c18c8ad306422b55d15a50c74ae92afda084babc60a7a25e1a9b146598cb4f92617e3aa5cf74faf89f3dc65a1aa31464aabc1464ac9d3e4bacc5990151b0410f3d93f315090f6090315b0743e82bfa689709715cf75095a242a0ab526bf079659ee1e495599415fa7e76136a30a135936bf09b9383aa6e0eb3679f45292a107b3964519f55a24c9f25e4aa5c528f226e26af0ee4baad9221e7944c6599e9509d26c953f89b67c1c4f90155a5d6633c9f13e67a26a30a33ea8427d4a0ee9d1ee6d55a6c4f8ab4bacd8228c9f06f4993e9d0fa25c4a92f0159ab44d91b26d264b4ad1f24a9f4f646c9b4fa857f25))))
(br 151
(br 137
(k 8 15 0x9b1722fdf24652d0753f47daaa5aa113356dfb4159828cba8b2647d1d583390a55389ca4ea7608408a294a829ca9d726385b14e8b5fa442e60e2e54a4e44b53394896d6e72a159c745488b27293b054e4e49992c54a724e582a0cf421a7d4dc9d66c91664e54e08129566c7096a79da562b48525a7304b4887356c9c5393226435a9d03394db3c4946498299132cf938c52cc93b2481b050e035ab741529f2599bc96a7278a2d8e33c67ab449d9e24ea53e496b3d8e4b4fd2aa7ca83274e582910919c9e212a910927ca826d93b254eab)
(k 9 15 0x133192609732b0b3439263c47899287998bf0c959a1d321224fa14608544da8764d2c2046d62bc54f1b059ca5321673919f418f89f18ead07d4f95ab313e3e93ac1166568b92cc8d1669d45b3e4233c67acc2b4b92ad2e52887598b92859e12ebf33de28b0bf4b8a132cc5528a1598b367a663a33c325371f0c9a885fcfc63a94cf78c764b0308b598b94d8cf958bf1732b26ccb136cf5685f8cf59d1c60cac6589b67ab45689b20654e96b343b264a56c9b18a29d8e5ccac90b2c4589b166cb81a1c40d164da56cf8ec1c5f8cf5685089635a1ccf59893053e4293568a9242b9126ad32676a5bdc41cc133e4303458874a53f41cf908764864a1ccf8c88b1f29308b2cdf28733e72a1155464659bd8e21d9220e22d9ea15f8a11429f10ec95984ba4ccf56d84569729f9668385ca2d9f2108c93550ce50e49d92465391bc8b4fb066618a33d729304b8da93549431d2762ab3394883ae4c50ca7c86b0d76b9cb050e2e4368bac155a444a5223889112e715599ead18a26c0e73940cec9396b9cc6d829f0730e6953de7646c7bced261c42eb04a106d4a94b2ea4556127489b4890d696a96c512a5492750acc2934b2764dad7398d8ab26e4ec143b254f0d))
(br 124
(k 8 13 0x998c9538b329e031b236050c969721a38a921a25acca79c88da9d931313551d7e27b47267271329992c31e668b5994f0f054b14bf908bf32e1e2a48d88749cc729e1ebf9da4c908954854e5f9330c15fa9d27868bf32c5fa2d332422654721ca749d6649c9090ea76089315d270c19aa9d7f3b87a7c4e4954854e2764a46e1a18e9112786b262618e8b0c5938c53ba648d91ba989a99313254879da9e1eab17e27d822432b14b90a4ebf09990a4e2434799ace0e14e0f72750afc93a422744e8faa19cacc938a0c9d465592b283274841f542aaa833953b0626cf)
(br 142
(k 9 14 0x127b5a36a709724e7b50afc206971eea54588f2954eb909640d322b70f29eadc0e4249c5293254c3c4954a4cc0e7a29cafabb210c94c94b411520a9b4b1d4af10aaabaadb1cc222ca75c94f2d63dd75352a6d2a189acc2b5965f90f40cf61970f40d4a40e0e29c5294eb90a76298e22ca75cc8432d5a29572f709724e7b9ed4224e7b25d5a53afe769315a4f43c5019dbdd92294116a587849d4ea58da1ca31333da564c47b12ead29ca59dbdd8a51c46c42c3d034c90143cf33d2069dc8493a8d660993dc3c43d273d91b0fa405332759d4c132b39388ca861a2cc4f50b318788b132b381ced7e9f0c52ccf212e795689cc4d722b4b948889b2480a7a7bb2c9ea26b3929214ac59c0c47942484a13c5671317259a1e14ab931e420f1285668714259b1e26284c90714b94ac52e5ef3b45850bdc909464c5eecb12e4c4a14854ac52269392eb34c921098c3e4225c47a95ef3b27a90c6c284b9ae8a12e50a789213c4458fe42a85671353aac5394212b3794f210a192a66f70a54d957135692724307078a667a14a175428b266430306152883c0d32274a527699908c729d07139ae87f1ee434750c4d66107459030f7134c9135690344d435b13289903498a120689a666b3b5f87b93989848a6e666f1337b852d0e0e10aa12427ba96068b24e95a0e89a9d72cf)
(k 8 12 0x4ce1a53afc8690d4b94eb9029d430d9c903a3acc31e2644e8ea514e285030f19ec4c4cca750c3566c914117f258188b29e1a40d334960e930b30c959a64a78d8bf28292ace062767b9933386a7c8d847cdf410ad64c960629e1a31c46d2d53a445c9ee5384ad1d8ead10346ed2938919e94196b2449c3c516c756853a844593253bc592b389aac488831ec81a272520e23e26869bc86a9d5a22683a74838918988b2669f86a844367649c50c4d073dab57e435132269908750896c4c7e93b034c90720689d1d4a8321a81a7c31c3dc9e26255252660626e0ead598a703dcce1a89a8489cac911134366641d1353ab572cf))))))
(br 92
(br 128
(br 139
(k 9 15 0x7b1023d9153050743a849090e2626f2767b0793d92149cda83b3c3f46f8c8a2dad411e942874aacc1ed0e2fc874882cd02630da204a159a1d2aaf11a4ecfb3cc36b2ca5a77114388d284f621c953785d234ad0f7274ac939eefb040c84f7338a62b4f73b319111e7354dc658539dc84459f60b399cd5968714b9a91d2464f69b3b99887938ad15a69909ec4354d508cb2c25341c65cf566813c85fa97350fb4a90e7ba051d043a866b4f0cf1ed2a4cd1129735439ef3b7ea5c458a6afca6bdc45c84c629af77e87b98c4584ba4f4b0534bcecc721468429ac46a2c9d9f613bb4a233d8d98c3ed4b9aa662cc7d966899dbf50ea70af25d0225c8ed8caf13d59c9cc6454659f69723a93acc25d3153e9a59af4de4754f2bcb329e8c927a5c84f622c2ccf74b13d4c49640a231b040cf51922666cb3ed0ea310e2455e28b1f26a918de6b26a379facf4a8439413ccd425c95222877ecec4453546d1a568454d437a55fb4521aa296b9ac9e9606b4291a4ad3423a7f8694f35cdc4d511a186f24ea5cd5118694346d3b2bf6b98a1c4292ab39e92b0ee214913790f6b246a312ecb7b84b9e4a115a0f34d36a5423e776099e4b85334a3642ab)
(br 121
(k 9 14 0xab2bc4d63249e2a9706f4d9564b91b4cc4d95737278939165aa6cab12333d022ac7d19e8122a9cd73d057937330408f66785f37d652efb8f89b2ac3e8daaf8d89ec9c4d95657d3d3313349d2efb8ca54918609be669387dbf42f66b278f8ad4f49ec8c3b94f4d8d8a09f47e87956cd453dfa49cfa810fb24e6f42902505193eaf62a46c116772fcdc3e8ab5a8df2722aa70de53a5e3aa3036d64b3a9efb9988d282ac9f4a0a6a26d033d939371fa9eccc25426ed6a3a76819ec9e322046d3f457a833d10a2bd2a1bcda2bca329d034d8d83e8852c8aac9e6a5a50725d033d0999169127e9ba66a1328ea2443ba84ba26f5d3e84341c97408ab26c93a9cdb598ea1c9d89ba4d47958b3a6e9791850a4e0e18245a6c1f51d26d0ea31020f35d455262329321cc2af09b32e6aa6a761f4a12063a979988720e4b907439f42e90725cfa36a0427907458da1ac93cd5234ed2e8d5388d1f48111f46903350da918679e46d234819ac9c23d5b5919e33eba33e7b3b056b3d074993741d0e2bca329c4994f0740c756b21)
(k 9 14 0x1f4fb44a1cbd0b53eca75f9ee2bc8b3ec4346d4dad41b64e3f50d1b636a743cec8d842922bd1b64e4ad160ba8d1e44ad274f51a1e55b3526293c3423e4e46d27439ee6d5a81226d9389d9b636873dd4eab0bd2b64e95a363e92b4585f91b439ee9b7d87ba4eab21a56a4d6a23643502bf13b9388549c6d57c36cee368753b3c81853ace4e29d7e0f3351a481908a712e98a6dee0ea5ecaccb22a7b89bd76428197b0724e819ec2fcf62427b9f4a74bced263dd1b12e10f47818977ba2c4790328647c54b33c859cf488bdd0ab5059c9c59c6e7a908b5cedeea75591b27a14195a4dee7d1213de56126a11eeab81a2c558f711e3eab481a4e9d8f7959218da8526b510e4ac42c6d7e90a9d9f1d1075793b2852e15c970f635abd2653caf17a9733c1dd4641d5e4b83ba8cb242a4cfa24ea30c61466b5ea5c25d7a3aa6c878a326c7ba5e3a2cc5557a1e49567a6c8ea7aab93d041034d25625d2735af54612e6b12f0d4d91516b22c9d574f37841d42bf28c9717e569464ba4c4d89b25e3a1464bd34839d69e6f14f3b94f4b92a1dd467baac3de3a12e7bcec26def1d41eba2ac6728633a5d07a7b3d160ce3b8bf2bebe2fcf79da4c4d4ad49b3c1e4ae21a35cf52123aa33b91d7baad6a53429b2b46cc69da4c46e9e9384b8d68d04bcf4ba819091924e8d29a9ea1a815fb3c4291a0da8d9082163a537baad4f23)))
(br 136
(br 139
(k 7 11 0x28d152332d08b2628d53881225462333b4b886aac86a8ceb39029d17139689da9ca325df614e8b4edfb2b15618287538a72329ea1d4a938f798c3c2ad4e5187f29caf46829e970750cfb1ee52cec83c4d1647d432c6fb49c3dcdb3b4bab4516c24ed139ea1a21a8718aa32ad821faa706d7eaad9e44e0e46c9ca7aa2bdd0f1ee22d3b89cb66291)
(br 125
(k 7 12 0x1372f988a529c208e26295a9712eb114e4bafcaa94a26cbf98bde7693059d1426e633910d44a6291978b34c421a36a6ca99f92d599d43295253a449697e8cc3e768714e548436727ba6cea4b65628a3deaabd05fd554e0cb7d0ca36d5536fd05d5397a5491336cb5221e44992ebf25ef713653c4c4992e7ba5a12f2d36ced5acf)
(k 9 15 0x8ea5c55c3c43955a3c4c25d2655cac4b88789c340ad8ea5d2628e7715a97558a51554363a976788690f90cec9ca8e11a9b2946daacbc869732fc9baac750f0308d9192333cea0db2f28689c8d5a13155cee1e15b4b99f3b24652c4c918bf9dcc63af70f715abf918914750e3dc791452c92f51eeebf21d26194794b59f0712e17e3b92e57d7c578bf2bc7958af44b9ef3b4992f12e7bced0e24c56a5d9e2be15a973de76931392465e1371d27a4c536f79da1c4695a3683b91f478e93b23a36c4deeab25a41cfa3687b41c2b69b91a76f78eb3d1612256a572f09726d7b2324e24e912b696121a5a4e9b91a56cf0bd4b53d4889728c98a7aab2624c63a9b9189b28c2630723d36cf0bd1b52222e3aab89bdcdf4125635a262053621e8d94839cac46ce72308d908fd43483a575d38ca4448b17e9234354325f317bced2611622eb68d94b46c36a2d232f0da52886cfc98bdc961828ca624b878868da890ca36b05233b4386d0da8686d7ba142c516428f736c3c4591a0db1d4350a5913b7e9162c85d2361a2352d226439635523aaabdd0d36a4449d2e1cc972c64625c45cfc2cc8c44e7e556766d7bab55622ca088b96cac466768e81b6769756c34123aaa163a0da574cb554b522fd67a9c538a326cea474ad1ee24f238690d839d42261a2948ecc5ef3b4985550d3a881a2d1b32c9885f2cc6d86a6e3b2f10d3a89b136b31eea509b7bcc63a1664b1668b87ced0e21c91c3491a62f727a23e98cedef0f1558e9557b91f56c43acc4796691c761a7515f8690dad92114f0d91a2a4348922c49d033de7e8aa3cdaad55849cac4990d559d40f27baac3e8cea54591e214479e47d434428eaa949c740f736aad1e083212fcf749ab59eb5)))
(br 126
(br 121
(k 8 13 0x21cb125e9194795a63151622ae7b0f058a6c8aa36a33b87b24d5e1e449abca322a40e3287a2d0f4f11913737479475791b43c87983194391d4c41b4a2a56522769520583194bccc26a26e62878d8a3262970a3a784594287d1e62878a8498854d92f51a1c98a5e1029521c4a97a4085d36ac676978cbec3043e90a5190f31328814c51a21cb111da4a05420fa368cf42d542534f4eca5cc50e65234318ee4090ea18d8458db310a5304d73d0dab1878a514a6088738d245290e22c97589b411733a3a462cf231432fa792f8e8458fb4bac45084f7da1e76818ca9ca489729caf95829e968db08b4a5ca721c91abe7a0af518fb22d4e3ed2e810af58982958c86b21c3dabc0da81294d65886b43a9e9e0a152a9c95a329709752ac63b17)
(k 9 18 0x21b3b0b3899338ca2a4651549840a9c45ac59f2f11999842ac4679199da054f2313333c7da767f2bc3de769711644c4bbde76a715ea7a26a34084a9164ed2f19589131673b1968729e9d8a7ace267b50c5c2522f66315292539f719979560de4c49333a2c508813793144d3b319292ca9e4611aaf276971422851aa714e6f0a151858afc60a9d16598bcac3ee625587d91693126a7116539f6879d8af1bc2c59617e58cc60e7ba4cab14f4ed263dcb14ec448a71355a9e4629c25566579ec7da1c21caf29cab9e8ab7bcee2f0f21e2630f263074990f21ea75599e47c3390e53c6c29d562aca7438a73ee622accf9cc4e5e4c441d29ae89b2ace64a6069ca2c4c50d948839bd7a20e9b6795e4bccc2c6629ca7615d83a1a939495d43421e5d3dcb1989b55608b98c1d1367a9e46040d3e964bcb433e9f350a325d02a38970791ad56cf9ad2448e561bc7b21e9f291429d96189846a9cab67ce62e910a325cf61dd3b4992f14a499ef3b438976784b9ec50e523de76931039790344cf79da1c3dd4a0fa338b2a558b3c558a324c12d3b4399e49956850f710f1328a96622ad2221cab03932a4c43a267ba95422143c9b47d555635d4584b9ec0debda3a6e233234bd2e7ba4ca893b98a328714a58845ac4914db3e6620e1cca52b695a5e5e2628c98e469da4c3dc369074654a8b26d1b978a4a62a5096b326c12d6636c6676870da899ee1854a58842cd5422b2589b522ab08997e859888b5891b22d3b48b3d4e116a7166a312b7ba5c40d44544f2294978cac49a88716242a2c2333b4acc6975283ed2489c6502a12a267a462f1d))
(br 134
(br 142
(k 8 13 0xada8c971464852e7b12e51a768733c67a7633cf293103978ab102873dc4ba4e7620f5143c3c9424bc8646162508973dd5703678f733c6f20e2fe7615a9733d0781a4c2fcb18187990c8eba8b1ee49cf725d262cc8ca529092149a5e5e49c5eaba979188f22c3d916970791d4de9b232569361f5429367ccc8d9362cc8c88c92d673b4391b2529da5d2621421ce35148445ac44992e3e8b142a859e0e2465628512e2c4da91232a155a9c29c59a8c25a6aa111b98a6c10d664c66b3b4393b24293c8c285314865f07499230939bd6622c9391c8423cda42cc55626a8723c50a2c47aac2b4799088d9d5429367ad42acb3429315192227b333dcb14b8b34c48b27a9717ebe92e83a44de52427a89a8ca1598f74bce44f56683933196f74bd450216250acccf0a18dcc48dd466b17)
(k 9 16 0x8995a87a9c4d487dad4e4e44ccfb9ccd43eca712c7d94e5d9c850afca787dad0e0bf9c87156a5cb5cc5273b24e898932fe760f29b4ec9da9c25d62fb56b3c5a9f61f6a326cb33f91b26c8b136b510250beeb61124dbedee24e9da5c4096250acc9d936c1998a12c45892c3e821542877d94e5d0a15993b458fb4b9132325fced4e81678458d67da5c5a94e46542cf262892629b49817d0f4f22407f49d035b4cd0eb3136284ba266a12cc8f22c9b4084da8526cf3a860afc49983290a793cc429c539565144824eb7330a7ca50efb4b81acbaa72ad83394889491283a4c1744b9bd5641c32cde9714e1656acf49c844b94e4989b0f29767ac55b2f097c9e66162ab53883a2c55a5aa715117b3137ccec622ca74cd29071a787193893dad07b1d4425e6629f1508e338de4bccd1649c9dac71923693d554eb129e50d4fae94f4ee9a22c975888b0bf46a9c49ad6b226c4b9bc7b33cab44c5396a99a525ad9e55c9eaa2d44999e55a9c26d26559a41fd264594e464794bac6c7215683d8cb4989355c9c5791637845ca527072523785324e4297442ac556a787c8c4d56b60a468393550c9adad07a896b20e631bc7baae622c443a8ca70a142962b31427507f5597e538b4a9f294ba446082acc6899452228ccb226b329c751339898291b59bc8da4e29e97acccf268fb075225673b318f71661fd4653c6c5fa333b0a3228a71d69a3050e4f47559c9ed622ca733c3aace268129e9da5e8985188753956c148cd6721bd0719e3d8f755a761569193d445452e8cac55a2662455ebf0b1539bc4c5f69d9394d686263358d898afed6870fe5393548e7a7baae1f17))
(k 9 15 0x1165a8fa7507d58ab4a092b90a631d256569414c4a123c50a6290a4c49cac3a94e9b22e3acf14b4c4cf24d366585a8cf24d1665cc63a162935682048d4587350a9cb50b52f6629395cbc32e8a9889722cbf2c429517215689097e58a2ccb1431b8e897a84bf116b11633195c5c4b90e474b323c95a5d9e16290c752f25e8ed05265744acce234eb2f10f12f2baea7b231562c526ad067a47495884392eab33d5d9092351d4341c2155667cf6831d4587716d3a89356cbc485564859e14a49b3e0e4850f1d5ac0c2c55a2fcb15e9134ac58ab59e06f29e819ca5656a8c4b92b3e97a56ac428ea33a8a78795abf8bbec4794f3b93d4748ea2c7d43848656a1c743ed052e25c2948ea0516a70b5959969308d9891e9b0a5116814b837ccc3ab3d360faa150432cfb21499e426649a5c2347d27a9d16284936593127b1909a1648f9ed05368712e32d264d86d2b45051953d4e7d45ac60e2bc23e82ab14e6b12629493aad1e23c9357846aac8b53c840db5927aaca2d4e4c4ac88da0cf5568714e1f4a7498a745ac61e14293a5c49ec229e82252a5988989f6b287141126a1306922c949565025694f24ea7d05315ea8c28c6d438812148b5394d2b4bd4bac5f6f3)))))
(br 87
(br 139
(br 101
(k 8 16 0x18a5095a3ed34792fd2107d59cf42366a64850a1c95598951ec96a5e470d0c51c47d0e248a567a4e562fd2421c4c50c9294a67d9e97e5593313d43d1d2af927a2ce2b56735097568694694b484fb150d648cfa2b49d28e219f5673d8093d12a489ac464f2405393250e52c48cf4b13dcce1b2714712e242c54692b0f74750c560e464244819eb15fa242a5244908b31ae7a950fa51e4aa112a1c51a4452125490a34fac57c91518a50be443acc4b8d2488a5c551b352860e28d0f2ad27697110fd1e43491a4ecfb214bb242849eda53a20e9d5a8599f33d41cfa8180d14315fa244a120eb1869331ad210998aa8c21c8150afe031d1622943d90f4783a22284952569990c294fa4b52a5903ba7a7d9092af37c9114d491ac424562c98681f53248c48ceec94e91b210fa4e91aa087d91a8c4c93a46afe0331)
(br 85
(k 6 10 0x1014341a603310fd8fa5c404d6f912243a847888a9f2a12950e2952e11f3bcc4a54a8a1294970ca8d0d623f313ba54c214a7913a52a1c1a6969088990f3138a340e34591846c06627c88752a54a6c5)
(k 9 15 0x3c58a633e50d1457cce492a8a629e21454f54a5153ac5285f286b248897a4096b4384edac6299228d6a63a2c043c94321aad1fa7c8f2c5056a5ca5264f2b39e847d5a2b542628a1264ad59c0462be6421fa2cc837ccf49e94c404fd4b9f221d66bd4a90d5ac635f89f203310ce0ce954facc5ae7a5fbe4b73b28a1f2c59e8ad2842362a7c94ac5518a1588fd1f29883bbe58a4b4a880a34ad20228df2a107d8996244d5a41cb150b245187d11a40a8446cc54ebf0fd528fd4b83c68a77262a2a5ca3918255024f4a346be440a5e72c53194b202a3284418fac5246406627c89ebf5013e58a954fcac989454c60286966435014ad425684055b2114a41ca5539673d142b16489ea624f63a7f2028aa73451394068a98a558a28a792c44366a58ccc5098a2955a7f14a5987cce666954f8c517e62c045f9014a9b4284818e93164c1c4e58a2fe022fe2228ac528592f91924a88ec1d4220c6b1f25343d1d62a949e895538c941c50afc3f5014acf4d6b3438ad1f2326027d2024acc464a8448e02256a37cb15e71b13a4c5014c91152c80a8c3c60f13568972c421b334bab4388f13f4fa4044a5133fc355a911f287a3a3e95a2cc6b80a64204f93f67207f86a333b4c61e1fb6b4d63a4d6020ba468faf909b013f68ea15f91320323127a19474e626f123a272809ac8a95333a2850c54613c4ff1b1f24f491c06423f4f13e626266975fcec96a4a8a945888a6a27398691127aa509d2864a9ed1c469433924a9e8a62068af37c850922bf1e4434f32711a4e911204fb4580d2d8a7b)))
(br 121
(k 9 15 0x62aaca085094b2524eb527a999083ea6562cb1965098a2b4a112626cada2a3ab5131a3b2e4226ccb1194d9f44c63aa1588294a13db141fc5296542cb43c1c3e87d494b5508a70a62864a958819ec9d8a21c5e94f1dd96951274c58a32d2b3d8792d04dc8d7a6590f3114b21e62196959688793c9449cfa4a9420a13eb24142612a499a3b2e632183be432e628d8a13162a24741254c98c858a84954c828e2b2b46c8cb2495850a829545636c553bf42655a1272ba65961967d29c5154e8d0fa9924614e4b9f6761f68aad6491911a408fb2720f4520f1d5a88f26493a843e89ac9c3ea472156b24908649f68a15a611230db598aa6464a467d93b2c41e4a8ab147ca2a1424dc8c56942204ab4793649c54f99389328f454760eb53c82ae3a8ca84c50478fa992862acb0f649d3365c1c649421f236d658b1b43829e362ae56a12b49386156af48d88d8aa3a24d233e94ec5102204a39f64e8e92b49df226ca791ad54646d071563e453cc47ed05258d92583b148c8778d87ca647d93af52b01)
(br 145
(k 9 16 0x14e6712a5697e16d4f4307d2d4a3568c7263074a8992d44aa8b075f8589155f9c44a98a8112a589464860e7d53cac9e92183883c3c6298f014a84ac1d5a41cc75f81b4b7430e23ed6d4f1b0e23e8811627d6490d07d93c043ec1d2a1014ca9c9716a4c97a2c963075f90729a94a9d8a6b0990f2b533849d6a53c3449cdb0112a264bd80be6363f456ca41923fa697a7d17ab507d98a660e9b1f208d2ac9c2fe52914c51d8685fa345fa44499224bab48ca86022fc41d8a41d42568771c57e910a9284ad65a5c41cc74e85897ec70e262c1c4055a4058b474893315d2e539294721b272aa1a44894eb253eba506b71d113555477cd14588778990d21b1d25c988979ed3eb626c9734888a2b4731c9ebf68b5f147839194c5fa2b4a12c61a4842b58ea380d348c87ea6cce26c57938bf4b858c358f3b078c1d014d9260a380a1b5b1f3453c5222fd2ebd3e84959256c1c5f887cc4fa50be4588c75f942fd166195962844f64ecb13d93accf2284b326c83a4ecb1471e55b59b1e4218e9b18e93acd4649c56d6650c743691a328657ecc57f014c9ec2b4952989559898c343cc0596314b332c869969510d4a94e4a24c314b3519627b0ce5897a9b23a0fda39dc97af898bf50124f0da687921ab11fa86a5676cb3e8f93f459936659464ac053213b8ca047d162a123a9394686ab48aa4e49d629b5aa7c4050d489016598a5090d0775e98f014a90109b1dc6b80b2c80a5431df24760207798b1dfaa14c83cc043cc343f90d3bb2d6aab)
(k 9 16 0x27a4f63689a32fd12eac8a149462966a72d66a25cb34947d2d48c966a764c341673d26abf93c0419659c9e4a5a919294b353c442fe029285a99253868509ec31642530e2628fa2555229e4f3d0f6bf8788f14cbf14214d3d628a15f9ee2656487a9414cfe53b244d5113f94ebf8dbe42fe1e0fb1d838bf999074d9151258ac0498a220e6bf8ec1c908bd8887d3162af99588c92a62bf4262b5909313157e12ebf88c042fe663244dac5113e887d6c5fc64975388da4e6d5ac341f642203214d887cf4a762895a9c87a36bd4a8713147d4341f8f70f0b586853966031b5fbe676930196b13ec75fa13665a633309b999336586d27ab38dc761a4c4bd0fb2512759ad62222afd24e99a570121e9590e4ad7a22b4b4ae4a454b35ac4452d8a888cb8791595be68e3f42ccf2127599e6430109a8a12b4cb5341e55ab364986669296b0d0cb2ccf2439621672792843acd6b1124a9e8434facb21aa126cf214c29c3c3fc6d0e4042993693c3421e724f45393c3d2af99da7c2371d23a88d4c3284892a484954bc7ca73b8689d2369ec76020a73b22b2b18a5092a4dc6c3a9224349d64c4df212afd10f65be4638c912790b2e3b014c9314748aa364847993c0449e02f923a4c51d809017cb2d6aab))))
(br 82
(br 142
(k 9 14 0xc732443ad46496a58a9c10eb588962cb206788a4c4d2f7eacc3f8c74293d41d1945881a7c839ee7eb3d3621c18e43d75fa20e878acc59621c65c5ccf0cb24e81a6cda98a33115a9033c42c52f26dfa08b67c560f3108733e0610f2f2269794f43ced17206588c2cf7e92345d0344de319599f42567d588f345c5888b5ab3e0e1965996a46cb12d59f079880cf4f59c0c2652581b1de252422cca44e928cb1c8c8a71f5310c31997acc8cac5faa10799092118e67a26a10fa4588b81ac69213e31ccb31d7c4f92e63824d92a7495ef3b18e11664a9c65c95eeab0b13ea7653831e7655c0c1f676f792b3e2244c51c8fa7cce7b87d25f1f4bc0c3d92f4848f942f755b1de2ad089a844c8c225cc79ec860648498cbd1707f27a8b21e62f38384990e2aca0ad73b7ba9c7b95325888f744c51d248b8612050e21d8e2372f44cf753d3c4787d122509cc81538ab899414c5ef2b1029898e2cc1dfac5)
(br 137
(k 9 15 0x5981e2c51e2b356a2d8e0c5878f1489ac9b53c8c638fd62822de2a727a96893cf5f240dfab315227b277c9fa78a6d9229cf7081ad4c5888c17c8c57ed1c3dcfd6298e910c527ab315b59b1df30f12d1337ccf42267a8cbf56627a7e9947c8897e99d3622c7ed2c7c9fa7353b26768715a2b43c68a485279ea5a5bdfac95988b3ec508fd1f645bc58a910f94648cbf4fa3f54224af95a8f9222a0bf445bc58b2b1e2ad12127af7a5a4e49c93d143ee4f3d7c825b494d5427329221c8922e334b7e82758a6b3ec52d8a56a2de2c953c5c5a862be54e63863853538c5a0bf42d6624a8fd509214c460cf44adfa9ed058af9878fd12d4a942c748896a7a89116c525af10f192843a9d8a2749514ec59ebe407353c454146512509115058afd6487bc44f10f153b243f8f77884886f44c94a718a8b88b1d5aab0a17da564842529b839f6b356841cb459a244d9667d14e4d8911f6891f690a3d8e24b031173f88923d8efb59ab62225426e324ab044aa45facf)
(br 157
(k 9 14 0x92ab44fb144f9921fd5a2565ab312a5349f5898f190ad31642484484b13392e7b98ead92859906b131e33030b508793947909ef5d18a9d92859a544a8c950844a1c3fa5567259683ec7da7c3e9f6a74ab0418592b32564f92118592c59e8aecc47bb144ac9518e7ba26632d0b324ec14a8c71419688798acd120ab3c9213fd744c52130902730873c88139c9ca962cf61ef910621e5a0f9b692b2564f89f21d929baec944387b7b9625a87bb04b1538872c59643d0359cf4fa16af71f62d463aa5ef2d0fb96c64324b5ae8f14e8a39f687969ef250fb0c97ba9d8e21e8706732d061966364bdd6a106fb46d0313e3ed5d43c3d673d44935494a2db454a3687a073d1121948ba4a89b6844bee5a43c87bee7a8725a1572d44841992971528727c64aac4b4c210e59194e6a79ebdd8a19e4583db1c63b3e4b0325a326ba25cc710f64a7ccf3c8f112f0358bec5152f638cb3267a0e6c924cab5393526b1f14b25d8b3d8b85919252eaa8f8978bcd4628979cd9267cf42253e6598e67cb5f62ac146d29f32c30889399163db1c4184491e7363b3e4af756c448b88fb241e62221e1e45c3f9071164acc14130c3d665890f13e53c5d82959e89592b589667d053b04c779c6c1cd2a21d66255821f4a158c3e62142c91f63e8478fa8753942c103c9f6e221e1e0b2184da8764acc5992b117b9a7c25df63ec6d4cd4ef360a54438ce0dac95980fcdb4b2154e205421f67f1e74b40cf11333ede6974aac6322823c90e0ab39cc5ef0f0f3639310c34f0c33d4394910f310c2504e73d53c6c5067a3dc3c4c295b0c5c5393e649413ec4f94e3252f177b88bd84a094b8b89752df73d43c458afd)
(br 147
(k 8 14 0x15a51cf74f89f29d93170c5282aaab6428ca4b0309b978c9232ad91c1c9781f4a13154f4b4ac6096a9b12e43b2de627c87089284c54f95b1708ca856a628a113ec5608a126221d4d8c9f4ad58bcdf63ec4f94f1748c4f44f54e56ac5f6315561629f2428f65bce1f150cf838fa8c833c64aad3a8913665a2e679f64a2ac55d046588955c94225ef1762883b3c7ba1ea745c3dd5626d2b67c955b1116625ec928e9f0c959c5cf39285590e3ce4ab531c22f2512543cb53d64acd1220e8bcb52520f3d079c1d179eb052a12b8b8f38a9173ce4a7d22e1e683a2e87a490706b438f71792cb54245444451c5e8a45ca78a879d144f9e7153edb43ed0e798c927e2e2ae1e83d744862e88a6a22e9f156c93ce4a9d1e608760bce2a3ecab878fb256799ac7b192ab8bcf58af9)
(k 9 13 0x45c59891a2e9162853c8d1764c1c8b867cbd17958588b39ec5df621d17878439967d24243b1c26cfa11b2121d42c10229ae0e2ad0743b15e7150c595992359624391721e5a48e1e22e6789ec54a3cb50f43a2445c879e8599629f4ae2a22eb116687879f5f620ecb0c167a6c2ad8e1570f3256a8924624b4b439568bb15ef1112b90a36978c9919e646cf718aa5a5a8da1c3dd9295aae2221c959cc8518a9d1e691d7455891956f744854acd2b2d18a0f665c8d6629d2b3cc6394f2355cf61e0438df4f4a9132d1133d13e12a44cb442cf592b30c2196f721d1250ad4908f1a28cb1eec943cf3ae832aa4879867ac58bbe41852a508952841cd2aa77989b32c46d0fa083f8f345d2c79a5e329507d21cf363a856209b9191929de67d23251d9e1f695c644fc6e5e10737cad0f918438a739c6d0f79a5443a462324da7e5e1ac9521e1cc618da1de6a16083e9437104ab1e470f5994727b0f3e44ae831113e0731f54e9f95cbc4f8953de1f2318e4387321d4e4f61e06d97a9c97a1e878abcd8afd)))))
(br 137
(br 67
(br 85
(k 8 11 0x97a2e5d21a62a2e6f08ba258b11125316228a9197ed1c53e1a304b516aac92c6f7cc3c9290d5a90d53827b0d444e2b55988b508a9274a7a858b1d21a789f225f0d1f2a16388b08927a93dae1a1648988a9d829109d1b5126289531489788448daa714259c5dfa4fc5aa2e6b56c8bbdc489661b4948eea16089ccbcadabe2446da5c4512a7868953145098b352de53c94fd14e2d6b645def0d10a1352a254c54ecf5f2c9)
(br 157
(k 9 13 0x1f6a91f6222fb2ab0d5e9112733109d9c90d54b3c9c93986b05623e4a39552631d7bc456a10d60ac4869f2b564a6c083889f53a4d9110cf4ac35624c40967f988b7a67356099f0d13943eb20ff0f9a8929f68ef950afc8688cb24c58889b464c52fcc99890d27286a1eb521ac944886ac48ead59e554c9111a5888a46aa8786114b3ecf457d4b44c45930d119a391148a1e4353d464435123ec4592fd60854b14b52aa9cb0486a7a5fa44314b521a9eb066b0f24a4851b399255b4fd2ab0d9c952c97ca9c3f50f98887cf5821fafb508cf2a48ea8e67a848ca7a8b12a3c5521fa56e1b3943d42fb2e9194f49b10d7cbed0218e5387ec5c86b1e663f4f9b7ce50f1e2b4aaa2866a40ed71d0bd4f6528e90f0f1929f487af5f34725844aa44363a1f67251ca3c756a9b88838cf422e7a4f498c35f6952663f50d309f6a1044cf5fa992223e4f19ea5a8e84c9175b4cdfa1163ecfac786a6c43e86979f645a9d92b3)
(k 9 16 0x262ada24f91127cb14b1136b51624c51528ef950afc45936c10d64d9167d8963ecc64445098f0d3f6d6b30fb40a224cc960aad6e1ab330515b58b30b17ea6c59878c95f2fba39d462845c34f96390710d32893c34fdb5b054e29ca1112285f2fb0e678a06b5a2d7e910b5435363f662284c58a84457a5aa6e0e31d1b2b631ed68b050b1c9688a6d671d02a60e43582b110d54ad53622507045ce52786b043c52746f06f9538b5a2c7e952434fd9c90d93a069b10db5c6c9e8a74ce1a264a17ebed66c9052e727edad823e4a5b058a47483b147d9f283b2421b3909ec945b054e0fe8b0a39fd427b1423e522fb5f93323278ce48688cce5fa325e28b092a7af93d87b9c9934b1e20fb479c89ec9cfd64bed67170995987cacd2a17e224bf97c345fbe5421197e8b586a04436724b25e22aa1136285f725a3be44e946153251f686ce537113a8a112a50c3416afb9a8284f74b16afba3be45394b07d4ece537114184954f1112746d4e3eca15fbe522284509ec5390d50c6c929112c4fa2a4b18690d50a6e3acf)))
(br 77
(k 9 13 0x754a494ac49915a434ea4cad428cee1e27f83848a23252b5eebd0ad5e90704895b115ebde4a304bcaf4839257bafcfa3c4509825997af927a4e662fd4c9ec488ad64848bdcc13241d4c94488695d22c724e3b8afc45233e5ee3e5926f9287eb24284ad2b8ee284ad3fb1d32123869f27711147bdd6a2442461aad04450b1d869f2b5048d112c8db0d48b04255222629d3f439c3512c953aac5646f56850d1c37a8ead948a7a863a28ead7d91914e910fa13253cc523232331d7e850a5f3913926693dacde97a6a1f4a791ab46394f1d868bd1423790d408548a95057b250faa1a39d453863a8ca76097a831355587d27239a9ca15f87b284368fb256084b0a9a09bd7a917c84f552bd24ead0f75e9275895a7d20e2a483ab6421d4ad20e91938b12a47d0fe8691e514faad7bc942b58e1319cac44793b4952d3dab5eefb0bf0838ca1ac1408a3244a958a9e22cf)
(k 9 15 0xb635a654e0bd29df23c5ef2b518c12f45086715d6651c7ea3a90bdd46bf3dc8c1fd2b6083f68ec12b4f62b4c5379662c63eeae2b6967f1173310651bdc958ad7d9bc508474cc42bdd4628d5a7b5f8c52d4991824e4ad8892b2b646b10b3338fd95a3a811492bf45338f9116c1aba0ec920e4944c56a21492a8af162be656325f66f53c5c4e91e2b51148c8ea46c745c5fbf48e8ad88bdc9597a4ad821bc631324192c9c9ed7ef95193344449df22862b470f94344cbf62e48c50be58e1177e8817ca6445e1a7ca84cf391314453a4c9431d132508418f6a186893a7493a3e22ad59850c74fb08145e722163b0d0812c6728ebf45a96311142468c71bc814c8b530656182fb4ad06f953b3c1e286ab42b47ba84f6bf17a49c2f499bcbdd7e1fa7c9e2bd0f75eab4a39257bafc7bb14dea30b635a9e461ec6330441d5a51895131789fa9996b7ba8ca3a3aa121a3c60ead3dafc3264a3edf241c28e4652e0ec51f27e8256c2c9032d853d64ac61ac131a9e2e28c5f946ad29c28d7e1633b53bf4142c124a9eaf5464f4c1538258f69509622f31494f67d27293a9ca15fbe59e3e47cb24cf24a48e1ac707cc959247478a2d8ea122e4951e1659e24667a3f25246f11114492591c358ead0369130d21a4ebe58e065869b4868959ebe47c93d7e893a725d24e9586a2592142fd05d948713264e4a527a7912162651767b0d60a9d5691)))
(br 142
(br 77
(br 134
(k 8 12 0x53b1c4bca75591b4cd9ead09137885244fabd2369988b29e764cd9e13353e4eae9f646b10a763891ccd7a2326d1226513b48ccf1e9f562246499f54331088bde76918ad246b115a5e99f33378851eead1665fa84b13e9ec4849ec465e444a72ac872ce7641e464cc2ad0a548872ae7f1b2661cca990c8e62b51521bca75895621c097d750eb341cf24ed22b13e857d3b3e8f32107925ebab1568930f29f0794fcecab0988f4e211b49d0397a76b33ea1d6ac9)
(k 9 15 0x284598c791cf49da471926a499662cd2f64897b1cf791c9431e4222c97588f31ed4212721166b10b5498bf1f4f6a11625a8cf3cc3e96a9350cc60f1500db3baeac4b57b8588bf4f56b038c84b87d3d99e2c4b52a6622d439aba3daf45896a5757a7d91bdc1ac8f24697a76b33882cebab10dab51225aaf4fb039289097b2333c1ec97a7cab3c8bd24ab358c0c4f56a1ec3eb3c9dc0c2f4fa5144fcf75d2cc8e4af756c444c89959867cec8a9b56212648d9ebf2f44b8f129f033eac63208b10e63a665eb30fab113e2652626646bf50bf4539423dd1f285322149d648a33dd1f28455921246f767b1c23ca190b255a494ab19e13f33908cf51ab42a8cf51a42a10670da874f86b18f2128e4699598930d62142149b2359a646784facc49e7619485919ec7ba46cf4ca857e33cab13e870f64b932378912659e0ee4b8973d99e7d0653d99e99155939be46a306f9193e26566bf09f4881ed1f4733c4e8d628e3f233781ee471f4c93b13e56cf7230a391b3cfaf75e847c8f55bdc851ef230873e92b47a3f15132265263cd1b43c1c27caba3a0e46d0743acc21e2a54cf341c558794fc8ca209f21cfa4793faac84166aabf1265589f2ae46f73689397e9f2ac93a1d677f1322b699498853dd3e4cd1b4391b0e28dc843890af755cc44f927558b343821ca27d20e1f5667990b256b01))
(br 67
(k 9 18 0x41c8dc3453e1a80a3246e0ec908dc1ccf8691523645c1d022770123246d9e83c34e21199dcfd1511b86b3c3cd17073ead41c4888fd9891b4960e7d0f61dd1936a0f0d588868ab809038c9b480c54574fb075ab2c83832a7b0341e4a0971f562fd045ced63038c87144481081539462369f236a33e93d29c9f38ad44be0e8c888b241ead67aa922e4b94e4cd03458ab2368ba8ca73283ca7c8ba32a33eac61a0e33d2042ac9f9e88da7c8da8cfab5103a3a0e9980acc888b12d63241c2c6222d73b8cc0c0db3158bf4fa26427636a7071838d646c4c9c662b5132b380848a7c4093eb52625991146d9e0da42c6d4e1b5074992eb186afc599038a93125eb37e8428fab10c93eacc1ac4b59ad61a22ac722a1ec9733e1ab11314062a22d9eb510f4ed331931b0b533e4e8b9518da6773869fa5252528e4565e5659f4f81accca1033daac2ae2ac708dc062ab5024e02b52c636cf3b8938817e87b878b333c459ee06b12667ecbe3232c2e90222de68d99633d26b50cf40d1652555658cf8dace0e43d074cd030f18b927999ec97d6c80a2e83a06cb10d979312cd35166818bc6c2364b167278087b24e99a5c25ace1b3b1039d85d24c29e1b358db3d7ea11175594e599173cd1b2b31524e8b9ee7b3b81032f59bf45a4c95483d92ea928ca748887a36ab25c8b9ee7b50c345392713a90c6d5701a78155522a4ab22eb329d0b0d9e8971ed5b07b50859c9e033b1425389959c6d7e1ec539668b050a04c953c6c53bce0ec5)
(k 9 13 0x3d9162f52e23e2ca1ac755ab4629563154e6b1560c986b1d4e4350714f86aad4209754893c1d4e6b6282861aab21a55b2c2f52e435567956cbc12e53b15fa11f5599667ab4c512e12f4f4ae4649cf156af602196558f7270f71b18a6397a31ca78d8a793c8e1aa3142142ab6397a45c41e469d9ec3daa437a9c2476b56c5e94f3b9e89795a7d8a1165ec8c17a970f145b1e467b2569d93b65a4c4ba2e6583d8e72363aac1ee76558c780b3d5af727e8384fbf66222e7741e1a33c91a765593b20e7d64c354e4ec2caac5592ebd02caae4a53b3c31c8fa5e06f115683927918ab4bc355ab10519d449e02990d6bd9190d4c481a1a97206938539ce8f0714224f014c82fcad1b5ec8c7b8f79890d2b4a7368a1a5e4b32d2f3b49891b143c50d3f4fab1080a1b3f9d8bd4050d919078bab44ed1745a84f6314a156c4cd1b80894ad651252a18692b46d2f7ecc41c64a2f58a236314a193d6d038090f46c53c9d03868a14045eb15fb234f8a113b9284ecfabd1655b113f45395a29c8b50c059ebf)))
(br 77
(br 152
(br 136
(k 8 12 0xbd1622f4b148d8c7dce4c911a29cbd19e55837a8d7a912344990e3dd569d2cc0429c5ebec3250eb5428c9468cf24aab192b148994588ab324bf2c54e0ab7ba745f962bd928b32fc4393ebd0cf4193e64ac5f62f47ba7c08f36a7deeab28e21ac997836c9c36c6ea612d574daf746e76875a9c44f8bf9d9250651b582a7192fb4385393ec12759e10e3049d7bc9421d8264a9d562ac64a8e3265e4e4a99da1d6a21c43a8e80c945f90143ad427d7e2370151d0efb5ea244f8b11264fbde761535a9629f0b14f82d61a7cc6d932f086abab57b860a9c86ad6373b43843b04246fd3deba86ac59e1dc4fcdc42a728704399c9f5a92f0da9f92c9c8089f5a89f9289f7dc557a7d)
(k 9 15 0x2fc4fa5ebd25e2f52b166c99182857e5a91b5ea4c48b3c5a97a132bf2f523230f649897ad50ec93cdf3071625e8b2132bf2f44aac5221272b256998bf2f4b17dd1c498b12f53f2f0975897af316213ec10deb14a8952257b238c839cbc5f9625ec8c1657a29d82143354384994f2f48d7e588379fc6097e73216e29f053cd49397cac6097af38dbf43f68e1c656256112508fabf0fab14fbf65e27e7e9f4588a32c5f62345068eac9f5fac11461f562bd79c54678b52349da7449af4508cf378bd499934d8d91b12a46e7a4d51b4554626533064a76aaa790b042b31b4a93912737c6ca3c5546bd7989d9e655a744ccf792ad6aad74909ee236a3484f76089f1bd1b0f637a8c83c856611ba99b45092a8d5fd343052a9098e9389d30419e854cacc4cad60f3d1460df3349e0e41c3ba0e63d3463c9636bd0995988d1a4575ee1dc8d14e654aa658233c2560e995f9071075f837c7d46995ebf647011333f57a2fcb12f52649d235593349c7bcbc2fcce9685a9cca990853afcb17e865d345396b2f14e3e8ab5adae4f2326654d6b939277c8b51f639cd47d96a9314e2464e7b9be5f714f93b0cf8d9bc9da4c16a3e54f1b3ecde236b53ed272f9c92711a5093b5ac6c29d6a31d7a0faa1156b5908c729c9bad6362f4b517a67dae4e29dfb238088daac2566729054a1e373b0fb938fb2767ca9c2a50eb58dcbc1627d3d83eac53e29cb555c8d930d))
(br 134
(k 8 13 0x1110b121e22b518264a9c162609226f998589b6229f0c14f926305923054e0fac10daa713e23c8727cdab5888c11f44f926fb29c4fad44a8a72d4a5ccd0ec97ccec88a761f3333786d404ad53858cec2f4c180be4facf0bd0f2b1095378a72ab0438857368e637ad4285f27d4f87914e5aaaccf16a931267d568f90bd3794ec117e3ed7a930c17b838b054eab488b516a7d95c3e9f62c56a931629da525590ea71127c83e99c5a4f9339e53e1d4f9244de0821e8aab30aac1182b5033b04fa430552d702f943ccd932f0d22aabd4889f0fc3793ebd13e979d4cf12119e60d46d65252197a9b333e837ca458aac245629f2b460c044a9624f956c9538ab157010fa9f156266794fb256b23)
(k 9 13 0x4997b2f1259783ed253d27b1991c0c2b41f64ac9978ad32647070cf1432b3244856af392be414293978a17d85496a1f5432517e5587d0faa167cac1e45a9f64a16a7d50a7df216a58c942d4b15ec6490962ad15a5ae327d0faa10fa5e9822d542f9081518975895928421e8eb15a858c64a6cf582fb79c5447cb35a87d29c3696683ad6aa0bd3e95b418c83693a1f2c93ea1c182f7a3811e3ebdd3f4b97af427d2b244da2243aad47ba457a24448992894e823c597bcfd152cd5aab0da4f87116215c6d5e9f5220faf75687d95b3c7b83dbdeaa1f27bad51e5989f8f83d99e60bdc5e96a59be4fb3b92c449289daa7258d8bd10e235825f8875ea7cacaac2cd32508991f57acf8a848af4ad1f48f83eb06aaa71ee3e8bd54c7d4f95955859d147d1b676b51224ed6a304b53e843cec1e6967baad3a2aca33dd5a0b323d135923eaaa4481887609f57b25888244de5aaf45916aa10bd2b62a33c99af4b50e23c8792aa667ab30f2908b52f44f99eb39e9f6461153eb04b52b40fb1551af45e91541d6a0b2c1182b513b609f6aa12a8caf48aad4a3b05f73d0a74e8c95689913aa714e7d6089d2349f2caac9b421cda7d5ac85e701)))
(k 9 14 0x13abf98a7e67c947da4b030cb97a470724a9e892a9c92a85823c4a32ad2d0f3254f57a4b44a4deb5cc41bed6a3c94b59333d5f85ea54bf14e5fcf61e2843593d4958233d7ea783be44b49d5387cafd073e8a745c678cf53d555a2a4ad06fa2a5ebd10e9da9c98c5d8a087609b41ee8955a747d13a5eafc1b49d558facb13b539523dc9f28d7ac507b9da2e4fd56257070939d9433d956f767ab64b1122e79a4613253a755648d110a14ec5cab04ee2287ae835a1c7baad3a18c9d27cab22e9d8ba879ea9d8245c8b8a19aa3448d1753cf4a3a222228724e769189f246798ba757e3dca31174bb2c7999e2851f55b1c8b99ebf5688ba46a322e16c4723cf14f94122ef155a548b91e558ab7b83eb3d2351ab40d72333d462b731246c53ed3e28e7e49451c8eaabf5ec045f98232ca7888871bcf90f9368879f26d22592a75585e95a58beca70a7558bf14cfb29d0f3f064bed3e558444968710eab53b0454956538a75fbe6762b4cb2fc55676a718a5e97e64bec58864bed823ed7a5fa7c2a4b1358f99d8b1658509accb9993f324bd2c4bf7d8bf20ec50811436b35b054e870cb328a64495a32cc17b8451c42aa6db585d44b04a48a79948936b254eab978525464faf44a4bd1bd2e1ec359bd462f4a1146c52fccb4fccc1c4d6256761ac64a54b155a9e4626aa10c95487b568ad58a5c304c5228c1318c5378c543a8c9192f266955e895589331f6f7314a16085b0b6f75fa7c0a6c932deeab18a324da2ae467c836aad820c9306d6fb192ab9493d2c49e9515253d8d9561b5f6c131a9e2f0d)))))))))
(br 101
(br 122
(br 139
(br 135
(k 9 17 0x1352dc2a6a2808af58d342c51e4f5014858aa505495b3b90a7af90ad2dd0b4b83dac4a508525d4ab77b8a912a9720290a944b8b154cc55e3dc2c4be8b132468cd989270f26152abcc625c3dd4aad2fc324c60f55b3d88088323662f71e5212554aaf13a2295a2426b08e5044d4a3694192146bdd4ab70973c95e25c4aabd32ab39d0c2b4f606f52ac51e534202a55c852cd55a7b17221a73569bd2e1314aa333b13a14ea3274f8a8a629516266a7c7c8b19890d4c4a610255ad94b8c9ed5f330a92756e2c456b3490a825047a2992a674f89155854c84b114f90962b712a26495308b727d0abf458a52b4559e44869e486b6484d24aa2c9a8bf334a59887b90a742566253e42255335bd5ba0cb52e0bf9a84c922409ae7b0112a18d7e5888d66cc4468f251cab08d1e67a96d6cf64b4258ce41cf4cb210cd1564ad2e4b4157c8c4c4e62e4ab26252ac51e0b145d3c559333cc9d3e4b4792423eab4486a2b94b84e94b4756c92a32204f99e94756e42790f925e823e55b90897106a598a54486464654a20cc998ac456c8d9087d24a8fa08990c647a3662cd57bcc45a762ac861ee662c61616285095a0b3427699a14a0b34f2674f8a9274429524ec844ed16b13356e06140a54c91413099a23c9d10295339e55e2147d282fd0d7210de64899a7c969bd029509d4b56e4b45cd0502cd2321bea24953d4d60248d3590899a7cab2666fa09e52eb3)
(k 9 17 0x4649e8b14d4f3a0a32fd095484cd79829535489030b51cb43f6024059e13b91c04f30a0c8c2a2795c96735809e61525f90e8b091559e592fd25610eb3648b379cb52e54ca3314a3ac32306495df2204a09856621d8af312356820e7b23808336468d0ae972ade72157d2c588cd46858a7c876488e992b12461be0ead5f8cf21d4615a798ad8c97e15a6f3cd92732321666f283358e859c66021f4b979880ab418682b364a1c9aa3a167198083f682b312a1ae5e5fa7d933b4b879254cd19b010f24a99af326a8e88f799353ce4697242a593146880d2d2f190ae4c50e25e3a4c4469648180afc06d80a34809850e11a4894a79a1e7a12e875f84fc1c3ea9562c957ccc6494313a8733d56122ab2757e19ead24667aac1231d4059ebf519414650d24633d33a0899d04aeace4f6c3239ac04204a5a0a322b479a95935123291a74598c9919e72d4b94b2329728651de6ab097799660531cc635296687a5962c90809ee66bf0f65054b12ebf13eb16489ebf5e64853150490a97350f227532275224688d324fa2cc7d40cf6032357c9c5343356e57cf60209152a8c418529f2914853139966262a551cb44f498a7aa380c8d5628c39a4652df2ad4744f53191c057e10a54a7c5b9661f298a45567316e5684fc8ca5589662dd528b07321cb315c4c9226ba5898a449f29562af64c6c0df1d2b66642d2b518a533c294cf4889114a7398d4c4d4a548a8c20d8a14b01a9d0556202992b531091558834e95a50546cf0a32b66a4096e975f848aac36abc37aa44c49155a2458883579014f448a02988c64053139d4d56a5296202ad2be6615a87296b7a1a5d92f7))
(br 76
(br 135
(k 8 14 0x25c53def1d1335f8932cd035893324df3470b13f845ac57e2b4b34b81e566971627f4f85f962909f27f242484f29713149bdd573b03da74a08f6793f8b1458932ac5b1628b3b84f96c4f97e8b15a589fe0e1229f13e27479559fe4e3248d1e266a4e79266a383e8d7071e27721ab1ad86b3f9eca390d1ae4eab5788b27455abc505665695f2106f5995e405411673d485567915e4fafc49d5a56d5ecd4bc8c578af15657afcae26a98ac42445ba3afc398b191abcee2bc57b352e2bc9fa44a7bc425d52123635596218d5f317bc2c9693a59896d04f24c52d28298abd2a1254b52f41125a087126a91a3662af66827557315887b41c4597c49c8e24cfaad0379ac934bacc4c52741cfe506b649c4aa34aba3abe42f3)
(k 9 16 0x58849eb72357bc457a4ebf10f1b0b399a4e5781472357c9cf755848d2f33091abeab275f8af15f27156f764859ccc59cfc2ccbf4ec9c95893a8f2191abc4fd5a57956f7788f91562acb3979fec90b31b5562b65e7fbc45264f238dc0492878acc2cde215b2f3fd7ecf022cae9f18a558da7f9b8be8be569e49d22cee13e569e41ed5a17ccd4fa764e2cc2fab456a2c2fa752f23908a30514ec848092751e42a0aac0ff2725e461ee45d0445d559ebf0ab6787b2f2cf588919fd473dd5a48d4724e43b3d66f10b34388b1b4975f8ab7bb263b0303ce62cd57824d673b166f30cd1553ca5b21568809e43c879909a5664852705379ccd5f234b84fc844bcff908aec94979fe91c84faad11b7f87d14b809ae46af15a25ca3abe46b3788f714b40d1b3f92e7bab44b52eb311b7f87f52c6b9188779abd9247438c848da3a3c64a909f42b51d45ac41210d72da5a667b91abd7f072068d83bc0c55abc404f25787981a5e462bc929318ebdc8e89791c0c4748ecc66eaac6d7e4bcaf17f0346c15e55cc63af76482a49548e662ce4b61097598c9578f7558af12aa35fcc65a06d33637310b399cb48190325caf9f859cfc919671ba7a672915a578871fcaf588871fc972bd7e1668725d4653c18eba7d26e8f1565784d54cc5ef1d78c2c9789aab4b39da160f6af12259921568792c3334855e9791898bdcaf4b4519030ad5892327484f249d5f23048e427993a067bdad5628e2bdff27103979ff2103cc0d629884f95a7990c8c4b94619ea39384592f2315d0b242cf8191d7bdac163291165195e244ad4bc8ec241c4f95acf13e56c8e4225663335f8972cc818f72bc972ce664cc2ad2e59cbcff9388b12297266af91d847b95622d6648d3357cc5930d))
(br 146
(k 9 15 0xb38c8bf2dcab4bde24fd4b12f3346e469d0b3276326492713a36c6d56a51e26487cb2497a46f13e86495727267232471b59ab41e2b72ae3a27ebf0b12de7ef12a278b265e2fc8e82ca6b1d58bc48ec659e16259c64c979867adc6b0809e2a0a5d5a588cf5b9f4195414bace47032764c4b37994b1e62b6033316e59c0e4616e988913ea7440e46a39038eac440d6248541bcab57e2674713a2dd524ad62097499f55b2f19a2544eb356607b669f466acd5a06733ec7030cf1b5891b0f74b57c8de21fcaf16254923579ac96cc44f94a5492e1fc974aacc12f78ab440cf1a4ac4fe2b421e9649de6b32dd2e4ccb723699c8cf3579f5930719a2ccaf15a59c0d190a5308f94888f2cd032d4b8551627912258c6c98bdc2887ca8cf748cb5564c451a4480a6219e913ea743eab4998c281ac57e2fc3f9531b16e529660fb514bc0c58abd930b1625fa8627b4340d6e4c4b340d435589f04a8faf14fac4282793382546f073facc499624fafc5f8ad2a4ea9713a52854d346eb70f21e49d668a51d4a627cfe3c4974aabc3b96e15e9527a794baae462cc5496225d933116657931588b118e4baccde2b4b311eb112aaf30d7c33552528612052a4647958d34808a7bdd2258851404b13baae1610249b342a49d28a4252c1ad2b3d48aac3c8a928ea5908c749c4b92d2a25c79102a92759ab31225052a4fc971e59a1852790ab42949d0fe913c89d0f29f2059a1574119a3ea052aaf04aabd0624c66a3cf21954132450642793e91950481aba7915ec945ac5e70f)
(br 69
(br 153
(k 8 13 0x29ab12fc873e481ca4474ea10d83afe524351d4650e9320e2327520f2949878c748ec0c2c5930d0ad90c1d1943cbc43c97a5c25d07568f71e30758afd2621f074f859bc4c925c4a60ebf43cec325622c49f1ed7e163412324aabcae1bc8ca1a4369a40d0d94a7e6e2345895a2bcf6bf1bc7897ea09459d8b12fcaf94a7e0e15a579729f1665c95a6f18a9d929579ed2f230f15988692f2346483a328ea1abf5c813e13eaa48c8e0e48d5586881c363240e3abf08781a0ef158b3c5685695f070a0c1d015690757a5e46648fd404b18c87915a5c85757a548cac61ef3)
(k 9 14 0x13b5f9073fde32125e50d035f8ff3dd036493f1465893fa1bfc33e863dcb195c0de31d0ffa69e625c78c1e964050d9f82fd6e4bd244bc74588c9809e34d3cc588be2ddfecf81c8c2071da3921064a4dee5f8c93c5631d9d931262af0bf254b157d34788bf27e8e2fe0e484bf2c56f3b9182be7b2d12b312c44f906378a53283dab4b13cc85e70f078b3e06206bf206c92567f84ba7c7b21c58b3e06f18e8ff16e27c872dd925fcee3609780cfca5c1c2c4f14056e4a60e20f29489070bf3369ab77fc6c19ef18e85f92eb926aad808b92ce43039193f10680a06a5121202cd5bc8c3f562cf1e63f646819ac79a460fd41ac451afdff3124648e06b38c85363a81d1c5492a5f82a662b12885f85132563313ac8c5f92e2fc278ae974981e5732112ebf24641ac53e484b1286bf106f7243235bcec3c857cc52a47498c6562f387d3c25e5a788973f4f1a59298196348c184b94bbcc1f4bf5889713ebf5c8ff3cc79c8d5b03908f71233cd2f0717e2b4b150d2378bfc0fa5916ea3ab5e225691ac5923fccf0eb235fc0e3a2b4cd0a5ac65691bf45c851242669855a4dcd6478cf12f2359c0e3228681adc568f72fcb18e85cafcb14f890d6cf75bcec489723c497578b12545292b4f17cafa68bf27c4f92a9717e58a42b79dc8c2429f5c8950be3997217cc3215688c9e49557919122578be83232c958bce1f41))
(br 62
(k 9 14 0x4f8f6af03dc855a1ec9f3cd5e9709ec05315983dc8d0b262f35791d12b3158c3c439464f8436ab2948849ca5514c5214e849ca494d4491c855a42c1275594c1c87929859ec1ecce1ed5f23206cf58afc2544a53e4759e9d5992117e498a34f90343c74858379275583ca55a091d269a18f07aaca44095d2cc7562f11015689f21c43aae975989f2544793e915891d4a4588b14fc8c4a68b0b21687bcd5ec9066cc5014855e20e7ecc452d5f0112983a07214b9231213e458aab318dbfc2b4b18ea43030668cdaaa46364ccf794824d2240a747ba06b18ec2d7e2c49740c98abd0b27221c7f1629124685abe6209183a7c589649594c6c598975694a21d5e24e7f24eaf40d631d648ff1074f89f978a37fc6c2531b40ca35883f92f0759846e53071ed5f230b32fd3a13e43c0c9fbfd5a24667c0c51bfd631d26225c872cc43abc43902a313a33d46b18e8a32cc59256530b7894713f3b0b72bcb329aae8c94aac6630b03392eb313a4badc3fac4529221d52a58abe6225d3b90c8c2054a4ee4224cb77b89d1e290ab57e0f68316e9117e64883578fe9f2769358c748e8c90ce63992b3192af98bce1f4f17e588f20f64fccd27296f15795b0ad79c8c5796e2c50640caf4f8bf48d5a12ead2bde70790867a8d0320628dfe33c5364667c0d62f110e2bd03588b12ddeec9103568f10fd488ff2721433d230358afe3a0af5b8b32b6772103fa0d625f9265b92115abf0ce3fac4f79dc744b84bacc42adc4fac4ce3c94d57c8c25d2149d2a0794b927215683fcfcc91e56233491a4e4fac49557bce1f41)
(k 9 16 0x5488d5694a97087aa4b1478bf15256c8c3dcc75490d56ced2e7b10f58873252b128d7e2e44a61aad15a5cacd2e29485a768ea32a917e9490f2fe76b163a4c58887992a9192b1478909012332152ae44aa42ad4bbcc2b57e5984751e3dd06b12b4bf518b921686ab52ecf079b350f93946091a8d5a8d162c910a4888524652bf3383ccbc3ac8c3c90f96cec8514a1e572f34ba7c21b192fd7232462992975988ca8e2ce3af128ebf32562871f24365212a38a341ae8279282831062fd2243507242839651a0eb614b9ee4625c8f059a4675b0a5425e624c529a28cd8c9ec8ca1e1642c25c8383c8c85b2490c6423c8d668835888d20f2d4652b0f79abc3cca3232c70ab8ebde560f383a5c4052f3f918671e5371ff3f19a19c83966679e55b211ee478a52b44288f48ac67f1d15a07f569e426ece672c8d629567238182c68f030fe2b52e1fcb70b92b4f26692a97a68970c54b9e55723025a544bae5662543cae491558cd25a12e5f1ce427956bce1e25c2cd2f4f066a5e16730ce7b92e9b0f75494611e51c2c936389794a58a3c9b21e9f05c95af73361615acd91a5ca34d0a325c7ba4e3a4665e23cb31f2a315a4b566971464ba6e1619ca315a59a5e4675083a4c8c8b3648ad2cde30b39891c1c2e4ad2cd2f0ba785f99c3397f0710b5fbdc1230d5ca5d372910f12a90c658e27cb190f47a5d7225d5af316616256afdee4350b4dc5fbdd46242ad4bb3c2cc59ab5e22fcc986907206cf2032f3ce423c42b5e30b8d8ad14a59b2456bc459a5e3a40ca3166971622cd5ac78ca1e666f))))))
(br 127
(br 125
(k 9 14 0x49c45191233cd9a5890f1505696a58a4e321632314d368b121a4e1a1622e4c69f0ad66962930873355a5a850cfc9e9e562f38a9154344344e9b6024651578a3c4650d455424653a27526bf39c9c33ce60f94062f234588b1d480c5c2fcce2e4b13f94c8323222c939fd5a634f9154048aa027f1e25555a2b60245501939dc3c55a2b67a2b59a670b92c6722960212d4e5357cd555a8749c6c172634f9190a58ca232d2ae2d4c529aad9bc5448849bc55a5353180c6c56856d363248e1a0f29f2b62a13a9980c9cee17256a4c2e53e51123b091f4f85f92d56be45cc54de7526e3c5190ad7cc6c3c5394069a2b4c5b8c56ae524f19398cce22b5746c2fe025698c4b62a8d8809ae4e9f8b846e02b52e42b6322d45c95b3f8893d4d4b923e9aab602892361268fc9e02a51060f3358083cc342c93e7d588b1d24a38a227d127f28f195c8831e4a118a1e5e2591110aa3cc05199aa941663e859455b1521a8085565b1f22a969fd3f46d5af943a8c4a99a14acd8c84550e6698e360de4547b3f8a52bb3646455620998ac8c22a735091b49d5a875f84667f0b48c93a4680878c2c8fa955a6308a9f2ad8f850e5aad85a1d46c7)
(br 90
(br 129
(k 7 10 0x33c6783e91e899ec742866e21cb78f8774dca0a6e875c883116f328290ab67b1523a0a367d555a16e2250ead15acf9ec442fc8728d9e52851a1c2c53643ade3e27451a434d0cf58c7433d0679cf4cd4788933c66c55431922226d621d53914d90ab62a1dc4d8cd48516b7918458879fc645bc8d9f0d)
(k 9 15 0x792c45bb340b32119af195a4c21cf18885b90ef18e856cde2b4303ea4c8694a3eb3d6f230a5c1e2af328640519798f34d90733c3699e79cdc28501436c72349867a3c90a4ca19e6870873cc80b3d1f4b0aaa747949afce7270a13987321c9941891b3d160b111f80b354a83079508cd528a1439cc808fa4c5012b6861f433602a591a2d6e2dc8707c8da872c43e6aabf338b121cff5307715d6e2fcb1338b13fc8d361f45897e590f25f90e66c046690ead19e6690e2aaad238de2023e5421655b555f9cc2433f56962404f2439fc19b0119b1950850a1cb19883e542872c4cdaa99d271b21a27b1d10ead8a94a434a111a438fead7c843c2d4b2fc7ca2a1c4a1142ad438ad14aa16697f533991710c21c5498a1a21e028a9b48095a4848750be48c94252ccd80a95064350109aa7b4b27acd80a945f845e97012b4bf318a541c5686234990a10a6ad1dd327f0b12dca550a0c22a8d5f880c54f2435629b052d6d6e22a7921ab1142cd2ba2e461fd3d20e8714acd039d6d4a0409f67b4b8395b1fe472123e5c88b9e8cd21d230a53c99a4d52743d2e02286331579abc48cfe2467f0b28f67847527371272703ac645499a5362b379f8f9435011123ac66af0b2328086398a4f1b0a6c567e24e4f2308fc64809e31bab8789f440afc86a021f5e28ec8e4ecf3385348a9f2752667e4650dabc2c48d373f8454f19bd5e166317e3c66e55ebe43498a3286964909e2ada685c93f3ec54554b28697c4c4fa893a932933b91f1194069640636cf8b83e63e4559f4b22215b378acfc8aa3a56881808cf86c9c22b37113199fc2c5c87d9e91d98a32454cf56881809312b5017cc6d0ea3))
(br 139
(k 8 15 0xbf09e99b014f8ad19a5c95b014584f91723508ad2c44186b398892b516b76488a9fa80c8c5688b509cd7f1b0f948515a5a3610d4659a3e515a5a84a5b24bf14b5091b52d92274955f9cc3e515a5a3683a9824f013f54ac915b8aafe8629715106a5c6414b3d4c6427eb25e63e49e9394d53d80c849094223ead286720f266a3603150fd6493d296668bf8aa7b5b80c6c2b7013d8bf2dec93bc9e46af090b3d5a578cf48e32454f948c1226f56b3d4249d4b286406466b07d2786f8d8999389515a4e923492af1d1228d12a991bb3d7ea3)
(br 76
(k 8 12 0x24516ad15a4a9218a89528e1a0da3bc9ca380abc3e99a1172386840d1b4f9fc3cb1c80a1a19b23207378aa2d5a2865190118f4991c5446c96c8df250ca599af307f63c8e2b4157a84484fe4589ec9c575e649e472157826e4639a0645ab493a4690abe1ac90a1588871f2a313d7ca548aa3aa120e4f54b456865186b2429aa7a790eea391c055e48c4d9271b09b8d9cc8ec0c438878d91d81a2c2428ad2d1f31883a2b4b398909e4cd25646af1554053d90a5a21e2a20d238eb1d5af11079088933e3a11d31abc1de36a398885b1c51c84988adaac6df21235790b1432363c8415f238ec9c28d4298a7a5063a0ee3e58ea3aac6e0225ac7286142c791a068b03ab1d4280a8c518a1ab50131abe2a28eab83cad72333e4ea31163c8b7c8d27b5b1c42cc625646af0a331cf245a2a67c0e1abf)
(br 69
(k 9 14 0x15af91e64855b15042a2a4f59b1b5bc046695a2e4d62e66214ab70cd58d5458cc507191238a8798a343bf63241c571f29b8a38ca1d5a23a91bf491c549188751a0679c65721bc8ca1c4ed233ce32b163a847e9035681ae37235bb2419e8ca5467a856215c509bc81a7c1ee861ee46c7206875694306b9e99a8c89d8095b235bbc41267721c15a589dc3f13d260fc6713ccf91ade362466f0de93126876386721c58942cf81afc242ad8a84fae44885190ab61a41c9fade022232b0b92c52d8ea228ad0c2b48aac58f2322a4364667c0d7e276a1c44a193f91c348892386c0d9218e56c448e87d09341eaaad88cac6392d569012b63a26ead8ad0c9ea628094318e3ca7e7d56c8c5b8cf5891110f1d56c0de35d0b7318f12fca1498c92dcb90faad2325c91556a847888731d075083e8b92cadc66b1d7e938d89ec6c41c44a6a7e83c66763f44a95a5ccb43fc7417ec797c54638b778992284ad2557f1ba185f90115af157c1c5799a2b4fa528bf5cadc15cbf50850c54f156b1c839195b850bf4f14658f3b17241d622a480a956ecf9187ec648c92f48d4315798ad1474f55b1d1428ebf42dd5a5c90e67c447995a2e4ad5f891a6f4950c54aa91e14b3751ccf26e8750c660741)
(k 9 15 0x6799c8748c398bf4185c96278942674991f0a156b3c499dd464383fa7c39afc5c95a454a950a4e0f1b0a519e52a1ccd8c843bf5420ce67a857e4851d4544388ccfe8e67d5490919438799ba841e50e08759d2150c54cf1f56c0c4652195a468d96214b1948d462aaad1231231b49a857ec720619a51c042b4fe63947212065189363a86462c49f21c39add036485bc8c554cf5b9cc8aa8c918cf88850bf4439e62b03050c75fa8ab1d7e20663ac44d93e4389b27c878198ead11548cea2b4b13b9236388dc550e2c59ea378867121569fcc728c3360233466bce2aaf1f21631d7e8ad206b723633a7c3ce92c709b919e6af8aa84819fa1f29f569035b95350ca5a4f0114d8dbe4fd57b240f29f84ecf29f24c878d9fcc724621e3645443be4f2a35691b475152776313d88a3a8a8c998d4d430959e8ada6c8d5ef10b922a7919e9199d46475156391148c3cc545694219d46cf818146cf888cd7cd5488a2a79146588f925542fd8d88dbe4a1c448da46fd10f1557afe827d))))))
(br 102
(br 120
(br 133
(k 8 12 0x874a448d5f0115e59cc4498c7439465b8c70de972324663a1be024aa1d6621c6f18e2850f19589214a44996e612022ccf924294c1eaa1b4b3256326f56ccc4ba0e236a30fa4aabe622472d266a38973789749d555a992622cc21eaaad9689328c639262550eb31234b93b49863cfd0ead18eb18cbec5988724cda21c932664208732acc21e0f215089ca3a2661e4f07d49cae620872055f2116e225261950e4cd574fd2f1d808af13f36c741651224d420da9356d345088744cd632b5)
(k 9 15 0x2b4b34ad274649387331e667dc3c28d5e43e6620e2263aad252b38190323699c1c5091b80a071da9a7c23ab37e94716a59a060226659d1cf9838878f90fa92c1d5e830ad4bccc2bcc22530727b0f3eacd3e2b4225eeb52031b1fa7dc642847c9f4fb56863cccfb598a1224ad3e56b0f49cec808205124bc050313324b034fc1d4209f3e943075891d1122066f4d9463dd2f0108927e9780a4d6a29a9fc05033e499a070720e81a7c2433f80a4d5b2f049ac483a06b58c84cd232513f0323687be4274b5879334f44ec96071d4488925c3d87b45a7481a3621e669da448d840c953a22440a5d6b2f809032421664b070b381840d16592ce0f2913b8f9334ee1e244a19ec2ca3e892ce071d2364a61ef956adc43c43e0e93a8480a74f640444a022767a92c3d2624e7b5053e1361fd3f07464839333ee3243c43cfe4fc1e4aa158894a7683a4eb31f64d966c707d879f6971258790f4ba4c87a0e2027da2ca36390141d0f4b9bc9384a66e67283278187927a9727b27878929fc4852d49542599ec4ca4b2b83a7d5a26c80a1e9320287880cfd26975a8989079e9f501079509073ecac2b61e80d0449e0212f3d15a9918e4bc961e4a54b15a8b21ea5c9492a6299839ed5e41c4ec3c275225acf48789d23e9b81c9481c64408449ec9b4589d23e9b488970b29b5ac048191b43e8624c972068b5988325c318de918fab56f23))
(br 128
(br 90
(k 9 17 0xea9715e5191a5286f1d52f0b11b0cf0bab9ee3ee4e24f1d12e7bcbc4fd2f2313f4bc2cea167270b39399c2fe3a7cbdc979da4c4ae3a40cf79793354c23a8adc4aa9650d4d92f2f1554d92f0b48cea1129b29497126a9889112a531c7431be45285f4b8975790d13f4f606632668d95e819653723af844a469b24620506a50e21d502979dadc1c4895b84ce326524e7b93f8dd0676089a0a771b455f226649a5c90a668ea8c818a52054623efb279542ce4e43515819e43ee664fd07456068b1164cca09f69351c6c25e1a9290d7d91ba0bde5e2bc97464fb85a1c2bc8f0893188b2bd66875088148c99902b74b93321611333439cc3dd1e5798c4791621d5eb352840c6d2712340abc8da666f23614b41466668751c5c45d1552cfb45843a4f034790713703083a05424d8fb22b2349c9cfe09dc1d1799a04555024994a91ac6670878a92328291c551d10f1799a2c49d2612637a24a11c48ea06b224c6f91cfd2e2468d20e52d3f15b32a0f554ba04a38738aa2e2668391a955ef3)
(br 125
(k 8 11 0x9323686933858a38b89731d3b45c63d7e46a123220699a1c9312f235f89321a85a2e8751ae4224932052e1179ea049da4e934e8409073d10e23c30a1e325910e41833a1cde89528439654928a2823ddce4a810b24bd17a4c6542b312345892a4ef313f93c8d2e22c8b93d79a5d4a1e6c724493a3e9722a45d0d1b64a5d10b92a3e978f93cd0b999bc3c912a5438799cd4f10d3e50b3ce668da1c919e72721e1b64e7bced26ad)
(k 9 15 0x458678da7c4f9368188a89d296369fd3d3b0fa98a6d16b710745a2e484faaf107459073f893a4c19d163fa7d5a2b50759849acd8e0fa8108b98d1a45c8b408811f53e49cf75b13e3d87b9d8c749d07799fd5ea10579ecb188d99adc9d93b99a4e9f3e899d7c9f29eb1a76b745856d755f378af2cc3c879a0ab4ea1665c8b19e53f49d5b4115d569210d35d5cccc5995f257989dccc7e93d79c9e2e9716624c8d266a0a84c22845b8932ce5e58e474118e1cd2e2b4ea2cd1d14259c2d0f333792b4cc5bc0c498935c9335b93b59cbc5b972598a7d3457a0f3b50c8d160b350a2ca32461bd1f5696e15a4eadd66970a5598b712ea59989723646af8bc64126ad9d858cc7415356e2dc49cf29f11aaf13e5996e2855f250974f8930f29f56833a7c4fa5d6625c318fe234a69f5789f274af0ea975b9f44f92e2956e294a112f63598971434f569be462bc4badc4c56e6392f3316625c9d5b95f258589f06f4bab4a783ca74e653d2eb711e294815081f502434b88118c2cccc1ec6332c8c5346abc4e93e478af5089dadc6f4bace2f0f0c7498af28e1628caf9189d10e3cab43dcc74986331d0ea19282de827cc6c5192681cbd0b206518a163c8c3dd724f95a53542518c743cccde0b97b90f3320610f6b99adc8dbe44cd6e499f33b20620f334f886ccd6e16e63c6d272f12e4ce0e1ec936385347599a374f4ec99a6286a6d6f234589713e1427b21c9f2e8af2850213a595b81ece643a849f37ccc9989d22d2e20450a355f2310251d332466b4f891c6d3337a8e2ebf)))
(br 124
(k 9 15 0x2cc9197e3cdf71516e5fc5c5f8a1d3d635b84ed1752d05670f17e48d6613e972fc4b97eaf8b84b879d8c7dcecce04179d05173cacc204b09853e20521159309034179abe1e950c75b8715784c9fa968913ce672309996c2c96c5d2e1bc37a2e3eadc14b4125d12184974aacc1e63cce28d4aabe1e051d3b33a2f0f21f4f4a825a6f5292f0f44acdf626451a248b84cc2d1757a557e42c55e722de571714a48cde25d6e1bd3506b4d4ed270f21e309f56b3113199a2e16e919184ed174aacc4cabcb78787b161328874e487cf52ab37d8612044092d98a648b849bed1751a457e0b258c4bcecca810fb315ac347d843beec68b8992261e3ed0d21686a2e5f8b1a770d237557dcb43ee1a0af1e533358793353c3cbee2b613890d099b1c5486a2f2d0f33796e1bd270f2162661e1334f8a89986a2ebf0388b30b968f345c799270f9e87b21c9da4e1afb488b50b50995ac1c3cc933bc3ec610f859de9f550691f471919070fa3cd234cc3ec62fc4c8fb0f9dcf642ad)
(br 126
(k 9 16 0x24c81a7c46d3e43499ae56ebf276998b79588b15f33a3c645987d26ea140cb3a0857a7c8681651b312cd72b799c3c15548ae57e131999bc81a768b50817e50a4e5681a2c12f314f8a52c4a1438b15bcce331d131839318688ea52b92848dcc4989624a4a950c6415e8d46c588469d6b294c3e627da78b108cca4f2b924ea322c51afc2862a41cf6af0b92bcf6554790515ca2caf4f9292ccde970a8d5494d857286a324648d116579ec5f4a246a4662b79985990f4acf44a8b32c4fa57895284bf8dcc4166650dea1548a109f599852b19a08a32c4b3146bf13b9ca5c3a83daa450ac506c77dc8c4f4555430391849d42b32c44c52eb97d824ccf31142b1044cc42c66f4acf6824f4294a13392f317dacc1e53e262fb4bae494a829e88d28662af87bcc08132becbf0a7acd02a19c90f948910f340922fb145579393ccb37d87b21c6f27d7ea1a48a0922971625b8955784b90d670f10f12ef359bec48ca348afe7a0914bc3c4e56658becbf07b21d7ea1868549124aacd5110e22d3e25ca322d7e43c4ba7d66a116645946b116250abe3317)
(br 134
(br 145
(k 8 13 0x2643a8b12dd5a8b0673796e9b0fe3396e63a4c133a4ab31f50a7c81a7616f3b56899a0693ad4a12663a25c938793c22ea15f8a325d6a45d5e43d272fc50a5c2cd4254b1d2624c9708cced16a9242ac95148676b55b851d1d5aa6c21e7f31e7694a4d62651423a82b542c725d320fa9f13394a4e4e19c589429092e99b1c5481863cce762bc99938c7137034c43ecbf63cec2773350abc5097f27a384955f4b1f73f08b908af071aab1c9799cec7da2e5442d8e361143214cc9d5a40c4b89750933338e8792852125b310f24b917508971e4a14cabe1e7b0713d8a149841d429f27694a2e975c81958efb588930de3db1c4ec93ca4f62652949a5d5a28c9b13363133859ec63a4c8d91b0cf039b89299ec69f5f89b4ed6e91)
(k 9 14 0x2b50f206bf1425fa1e81d748197e87c944650f49d3e4656e09720e0f190b783afc59c3e773308da66ad59a0e0a194a633315a50a661e2a445ac4971664990e3da86322b456903458a8cfc43d3e5bcc666912842147b50a657e1026526621d310659fa5c25e1eb39da4c4d92698a0e204714badd6b1d038adcadb0a428c8b12cc40e0e4b966ad12225d5a931338a9038392e4cd669f50831a0651926990932dd2240d3e4855b250879f8ad2dc45a7e0e8accd7e4fd1b3dc5920e19471b08b7588b724e62752425b8651f52149ab56a4c44ba444ed2e59ab4599622c52224c48a5cb356a1df72f09b379072cd0e23a87998ad4c8a3a1c9316621e666f15a992764ccde26aacab5329796815ea1a3a1c9305998ea1438ad4b9be322bc9111548ab43dd2631d1b40d0ea115e146755c94224c612855a0c74d9ec63a4c4c536b721d23331460c32d20f55568ad50a657e232931273110e98ab3151314dc1c57c56a8d0e49acc578af999ee968813dca8ccc99c86aa23290d549894240ce4ab88732c767e975a856acc3b97f3113b4b98e25c4ba1e67190933a85fcc5324cd3f43c55f70b2864750f10f27d43192b47b95e21e4893e4393da666518a12fd498a8a8a5a27e33338381466541d6b4925a1d4ad7d8a3a3a815ad4423e1eb123224f198e9198783cc653e22c8756a85663ec51a1eb51f61330f5acf44cd2d5096b0721e13ea125c459be67190c62bcf7a989f2dc4f9be6651afe6317))
(k 9 13 0x9f25c90abc939414bc7c2d6c2b926a2bd6390cf4504da0af3f87f44d0449a85522bc4b8a39fd436390c943e9422856225c44a856627ca12b6975c83ea5c8d2855f312a65b88c88cabe8f33098c650f99ade52045a7e3333978b32924b663338b82955f2126222ea3cc449eb22be8f4950cb499a4a28f259093308d2655f4798c3de70717e4668e2fcb5233295b89924a8703696eada0ad45691d5093e5bafe5e0f69b14259d3cb1cdcbf1665094f58e6e9f236c709fb192524a5ac7d36b791816749494fe53d2533a84c71254793f0f20e4782cc6d3c9174143ad5e70325a48d371bd42285320df615c8a11264c8af50c864a4fd1b10e4697141abc5a9532d13216f595a9172dc45d1a4cabe86166892fe8e16e37a5c599e66707d4b91a4cabe9f0f98812f4fb89bc9886f50ca456a1c50c9421d6624c6321d420c63adc662b58cc2ca3a72b18a14e493ab69a28425cc749ec2ad4c8b910eb11324fd0ea11264b942588509633f43c642fcc74c90f087518b34bcfc2cc37a8e7ec7b8cc61643c2ba8a93ab53927228d234914751a1f318b8b92c4b1a9ea115217459851439e4b09b4599164fd26a9568975cd0425d6a598975c87f31d621669702cad4b33fc9c93b1d434911e22d6214a890971fd12a15988b112975ccc5e6fb))))))
(br 92
(br 125
(br 134
(k 7 12 0xa3a39339d824d233fcbe4e7512745d630f0874594652d2e22c979d82e9034b07b454f2b193a7c99a1e12949b3dee52d33122f74b8ab1268727c9492f9a9264055191a5e4ead12e126f725c51d46919232534799e2cbe24c9728c7baace612f23b193f46d3343843ccd0f29687a66971265588b24d9e24d2ef79d8558734393f470ab27cda27c934bcbc7b94717156a6c8e4ebf)
(k 9 14 0x43c24d2e81a3419f2f8194b9dab44489f5f825d5625d3e43c0c48bdd1a33c1fd474bc8da5ecf43c0c4b99ef756d1443898c5c5999e33d319ca1e3651d1714a5990b9fa6287315461ccb32fe1e0da9da44ad25e67a2e2b49f9dd2c5fc3d2e08b43ab42ac1b52256a1d2f5b2773f33c4497f317bcb445eba4491717e5925e5f9ee3cd2e81468459155a21cbf12725e85a5cf249d034387340c3688b4fa5d7e8d0ce8b86d20687a16794b9034387f27c871e42ad2e4f917439b64ead9a91f17f0f22f1b0a38bbde9b0114a4790133c52bcd2e1e74f49d3e1164bc5c1fc974f95b110794b8a545bcc27d1a3ccfa46d0b116f3368b3917351e66d56d650e4e48ba7c88a6347101438894f9f44f91621cb227d52ad51949065a4d3c22d3e6d0fe21d461bd16ad5888892d8b893ab50191d740c645a84ab1164ba7d1a23451a674f49c4fc3c8b56cd41174727d1a48c5193f473ed248589f1034fa5d27919b57f1502a48ba3c552246ca3c653e2fc588977bcec8c97e9f166ab8790f103a391b43a7c4ba8e9b8957b90f21ef798aac21e3621e0640d2e1231b7bb3c87827d674b4b839aac937bcee2224e4ba7c4ba4440d274fac42ac4a69e9f4b8ab27e4ea31464b89327cab93afe4646d0f2c4478b34588093eb34bd2c559164bafc52d0ea789f4064ea3067a44e64ba8640546f78b88c8674fc3c21e2a8b88bac4878ca2c8a917297154392a276798ca5de6fd))
(br 90
(k 9 16 0x399671733c97a4c5684bc8d1d5584bc8c22c87a0c759f030754741d6b32d43e622bd1943e430b142156499e422e0687a090325d0f20e8ea2c4690eaf90bcc939ee0f754cb4ea1666f1554d53d9da4c3deba968a92ce7aab878cf21e9fa4c438755195e8da1f0b08f25d5622d0f0310b5193d4c52681bde3a10e9733c25d560da9733d0e19ef749d0c40d0e51955499f451c7d5b1122e22c8aa1c49e2ea309398a2a67afc939ee1037124f514c6ae1465fab3318ad1cea2ac4f4f755c5e1e24c1fc975590e4851149ced5a25f191ef0714240afc4792e23d9e12ebf2764b99ef7498e44b8f74cd034388b25d9e4fcaf3dd560bf9dc3c4c61e85bdc438ea4fd9f334993c23d9e3dc7bcc5215587520440d4487cc43195667c8527578ec3440a2a22e8fa045fa0f2126687855b3e062428b4b95f350bf29679b189b459233cd5f1514a2fd0245d2f8a8818fe4b9172f08b99a0615f17a5a1c8b89785afe6b6d4688710e909eeab1174450e499f41118ad2d0e48d7e7b85990a36ba4842288d1f6434508d21e3f3556895c45170fa46c8c4b9562b5261e46b4c50e4521e99a069388f11a6bb192724e99c5d0f3513b45c9f2114143887448f219d1b1e4ba484fab30d61239fa5c8ba46a33e88733d1722ef34788728c5d59a067a33c25cb38b9350f31155d2d0f055d662b238686d25c24d42cf10215f2715f3340d1b438ab10f175188da4c49b3d7e10e5599e41ccf49c9c4392b559334ad275d0b23699f037bd043cc874b879a064e22e071923651aba1de2a1de061567f19ca32be4e13f2ebcccf27eab4bc8e3b01)
(br 139
(k 9 16 0xa113e0f29f9189f799670f1425452d558a12ad7e142bf0917ea1a0db4180aae360f28f2cc3c96679aae1e7320210f3110191cee662cd2311d8c8e64650e41d199dccd420a13990e11aa109f0d9dccd7e294951195892aa113e14c732cd6e27c91966b7a79e48ea665b9334fafe1e8b2023f5019983ce32fd2230d24662c064e2b491c04f317e17e7b3cce627cad475013cd0e25e59a4243c06773304f9e66b9e85bccd7e90c3d1626b014ec4064659891247019dbf48ca8a4663a52c8cbf48ca47019dccc247211413c8fab3808889031948e1b2721a4edfa528fd2770d4a8a6c051d9089f05d4f90d7e4f44d48159bf44d6024653d7e93d2fe1b3b0b380a1b273cc3ea2087cf54b7ea16b325698a3a4d4b0bf6773313ba5a4e4f50d87c8e5a9717721dfa466022325fc345fc06624b48c92d4b97f331565fc6e3a0bf8dbf50ba7848d2d4fa5c4853ebf12386a02ab93a8c244959189f8a84aa7d664854b12b0f24ea5a424ac8d1a195070b743d238aac48792380c8483a0228f0786d2d4213efd3cca189f598812dc8a9fa8ccd666406461fb1943de73d12d8890f2b41e53e8791156cee1a1f415d027921e034b085cd5190b0cd4f3238091979c852e52ca0a1ea5d0c0ea918aa8c43e2a7ebcc4851a2c4388d73d488774a94723558a39cca390f7ea17430810a6910ad9aa5cf6434fd4050f330913d9164bc8ca35fabc073228db5380931091558a4c752b4bbf451c465a09167912732bc67a2c5ba5ca35f8808af8e829ade77330a9294a7a3a9710d99cc56e559ce1ef7)
(br 69
(k 9 14 0x23693083cee1b3340c98bcc1e6808ae5bd3e2a27c9b53e0627c80adcd64ac8c4ee1a049ab5ef3b8893310e4759f038c898ccde640c81a7c7ebccb195e9d86f33e9f012068690d569e633d3b809e4569e69591a5c26f1d7e903206cf20283cbcf38a90786867c742c66e4bbf5014348692a3f56307918cf1fb231fa81a7c8ec048e84389558ccdfaf38ca844cd260e6a7d7d1d15e4ccb3a7ca56e25ca0adc952c51d1215b8fd0eaa6c04f2252fd285624ad3e4641c4aa5c4a9623c9ee1e5213dd2e930534652e41c4ce32973c8a158a7c80a1a216329095b1a5ee434529533d464f7468aec4480a1a1ce235b464f2b79d84f52e6b1e4b11193c8a7ca450c652a464a158bf5e70f04654594c566620e7bcac0bf079490f3349811b3398bf50d2071128657c43dae66505335ae071d5b824e3699c050720e435114396f03978404809fb4f49c6c86d0c4651d7e91d86ccc86a524366a1f54f8889f2863b03679330854995d99c7443d2627c871029ab3c8392e932324b51929ade670d1ee43e0ea1c467615e11586ccd0f33d1c2444f99dfa81cdc498514f881a7d9e97098d3481c7602575fa4cc9186c1ca7856c050d9d9012027ecc4476670d4dade46bf)
(k 9 15 0x651670710b4a56715081a2a9f3f91557840c050750894c850345433d2295a3afd0f25187967c052f2324640c9728c51abe1625caf28c5552667bdc4389767c0e222071d16e67c4419f558886796f1b98c8dfabf10a4b9219e9317e880d362a2bc97456161eefd8e87ba5c579d44689f24c733c8b352d2f3b888af27c90a5c7ea5425e7e41e367ba4c838b73c890adc9f4bace520e6af1623cc55e70f1e625ca124633d6ebf818588f2f3878af87925e770f12e578cf7b89f21c4fb3e06bf888ae9e4a307991c3e0223a4759f1b07979c3c8781b662ab33def1101667ea39183cc8e1e1571d7b91d4bd238dc04df411e65796e465293cd3e21e80a331d276798951e53e3dd6e28d0efd0f64f92651d0e21c9f24e0f0d5084663eb72427bceccf0938692d21a794f90d6796f291018ccbc8ca1e96c2c8687b1e4a213f0d9490d67c8c369238093f102797ebcd2e2b44b93e6d27a13e6da6c044996e4f8874a89327c7b91bf4a3a5e1ee4624d0b0ea2bcf7239884b8974f94c7312e939dc357e1944365279c1c4f9460f7072355e23afd15b0d40413f5d80bcd2f230949e56e1e53e11eb71423ca7cf357898a024f4f786cec4aca48abcd2f0f28e97a461661621f2928e978cf91c9c48893589431d0af25ca6498b733ce73b86851a7caac744fa5225d9f237eafcfa4a44dc8c2de3220ecf5f9cc4050b439155fa8c86a3a43467c750b5fbdc8ca5a4a4873ce0e4749ca3b23232f37e9232331d86887232f380a5c42d2e42d1d3a8f71cc2cc935892a7bd3e521531927c9779c3cdf33)))))
(br 87
(br 121
(k 8 14 0x464508a394b4b5056a4c422e62a18cc1c5295a475424641f68248cf45294256c84f2284286627d58c3c2553d91895098a55432596852e8e1f5924ce47319085acb428b251075094a4ccc65b2185895314294c948e43318b8c58a89512e6292b3d046d353d139a7a0f2d4acc61ef90950b14acf61e4f63203bcc5620f246a82959ec3cfa059a5455992c51f64f3d8bbf455893a96322949907d4ea056a2646d14a4c9f415cfaad0ee52cfa45e8a9d88f2467d93a7592464fd0c2a5919ab92f2109d2b44ba2ec99086494a3e4af1711752c548ba2a8ccce974523250c3facc7d91852c6416b591f4b699c8e4241d150e648cf7330ee8c8a12962b47a5c9cf228b1706152c545090747d3327a1b6b240c9d6b410b59a8b540899a7a6152c6445e4247c98c5d199991922f4b20eac9311f67b4193b250f01)
(br 139
(br 142
(k 7 9 0x5fc6c28562142bf96c2c2fe630f0a35f9ee1415292ef7628b18cbf499907284999ef312c59220491266f7142bf0c998ac61e2c52708151a7a58cce330d17eae9213dc85ccd2e46d331aca312ef72fe824ce3301)
(br 152
(k 8 13 0x574fac9a983eb243d84ad74c70fa1bdc17f4799a562c4bf4b616234b12fe1f150f72368a4e4c943eba2dca9a66c9a690f3267a0a395a0e5fa84478ab25d4a9596be48c88c97f334b491c9d15a393d2fc99c66720ab489325a92b3d286f707b4cd2350afc5aa6691ac61e0ee9ebdc1d47d1cc3a8fa6350afc48cbe244dab164c348da66266f7156a32fe8226b3d0739aa66f72fe1e26b210c6bf13e55a8e4701)
(k 9 15 0x4aa965ac549456a4a49432506c5106ad52bdc29a56891a44a3a965a9592899a4223cb3968b387a5443d668fab448556485336488d1e61ec59ebe4222a0a5af7628558388872d4bb167afd123b083e499c1ee34ba48b7095102b51f61f3da88a1142f7142952c47cafe7248d2d0c97ca4659d2e22111a59119694b445930722218c8364be488879446a32348c344d5211673d12ebf87886a6a9eccc9eacc4ccb39ea96964cc908b39ec8c0f2b39e81cc9759cf6430fad8a5a9487d0c29491a5c8d57012a69989511186a034b59852e6707297230a140696b32a90f27b332cc56a7a2ce1f0d3f4d2133a594d4f6430123e58bf54b190ad286977b8b10a1166ad5a97f078a8a3a56b532452d3348cb39ea5452cfa968a9a462fe974712da59ef2b92a849b84ad468d918909f490a3592c57c84ad465fa845594212ef764b14152b199c65fa1ef434cc2fe674113d99c644b89e98d4a2ac31a9592284f9156a55184f4ad43ad456b25660f2c913d4099252a1c5f9ee674b80d14928c510f5283ed06465992d43ca0c8c59a46c962cf5197e82fe670f464a188c90c87cd4c999a5c87c544b96a6490f10ead0f250a7c1436d43b2696b310f2b4c93490f27cad324fa54494d1cc948c8e1a26b33090d1e8627b0f2fe67152967b90f2ace607b398c929d2d0f9985951a944664225c43ad443b267a1ec5b56a64a1e96b321a9a90d1f44bacc1f5325293a6b9e84e91a6912ea50439e9f6421dc972457e27cab51c8e0327)))
(br 133
(k 9 14 0x8ca8c649563dd2ea910e1cd2ea5146435ee5fa44908a32fd22ad17e2c48725a8aaac7cd16b27b88321e42a115a21cab9689597f2d7c848cb49ca8f3186a54409662cd1e254e648c8eb25191423261af70a2a3542bf1422849186ac4f648d2d464f7142b15b91d2c32d2fc58c650f331ee999394cc31bddf28a8518c32145451a428aa344a64297919014944bc741433158c561e163314940c6a192be4205425888148e670d14228563155f921263114047ba4258a031d243252421233dac6670d6490725cbf2c439bdc919664a95c5994687789f478a0286a4a324f1399013c4879e264c85661ee5fc3d23063afe4652cb487a5b1517ea38bf17f4796a470d0ea3e92d4abc49192178863c8d7f01031afe1ac9988aca42a117e486464ccf7485930d17f0116656a622fd2180bc63a9901b632871f252aad0614a7cc84e617e7bbe480a32a53188cc8566242f90c715121445153ec945f92d2364319121788bf2dc878aab4518975f8439f4ad20e7ca364301a28ad12341c9f011370d0f12866e16556a3132bf1239c9e28aac44b9e2f715a41c9e41c47d06972943c6b290accca2862a878e8bf10f0710e59887419462dc87998c928699a0dee4f0f74785b9eeab418b718cfb2b11928f0f908995f81f63b372bb0f58c5662b5)
(br 145
(k 9 17 0x27af91315092e1632948c34508bf488bf46c04549624053a18b0731d222a52e17e911529730c943253a3252210c2c84315d5a64d2c2861a80cce4221a9109490d22ad2857e1e3073f44d9430d589f43c96221ab13b86495b212fd2e142792fc2c5e34783856a34bf3c58e8b0568d628562f18792d4c492a62f18390f4853316224559a583c956672726687cc458a431d868c9266a58869673d939e499a8e3486bad8ff2118e4c49894e9641c5721ac799afe029911541d3d7c89147494cc61a28c8c9e6022c478a544ba44628ad3c8ad518a15888d9e30743d2b1e225e1a914a9864a142b11e456a2a27ac5465fa4561b37071284ad909453ca5c2a491284d62448ca9456d14f2285630745880933868952c4798793d7ea2a53d3d4a4809e4fd78d1c4f5e23c5fa4ce1a8acdc868a2514f252e424450d4aa5c5367a22b3d7e87980a1b272665343264a80a2286cee9643d2121a80a1e90d2d2e1fb2950486a03339384a9633d4949293d40525a69e49ebf48da4f2978c1cfa0b1929f4a12b49527a8abe49883e92b254c5e3071273ba0e9e87f49cf251c04455426492e25c1eeb24889199c9cf30d4ca7c1ae7628b25789f2868fd0fb0143486c647cd14548c512f015287d4e9ae7a11b0118a0cb0d549012b62368ac552901435190e31d5155a8b0c22746199901514ae2848321ac9359f480a1a4369a4050d9dad6421e3070fafd0fa1e4c94588aa6d6b0d58adc589014e92e1950148898c352a25c7ca1aa1142911f286a54c2254f90ee49cf224e6b9087731d275f8c71dd47010a65649193a628e92d4c51d92c353213a468a54c67a28e3b010f24c91a4bc356aab)
(k 9 15 0xf14648d84bb24f17b8a525cbf93c0464a4a464bf3266615ac92fcda4cd2e464a127ab524ec959c34495338685d51de22670d648bf17e592c63b07099b2456c063e324ad2fe3614164c6cac8b552a8e64c960ef91662b44bb24bfa09432cd163c425ec60d76378c1c78bdc839662cd922cd2e5fc9e4a15b1f0fa56bdc56d041671f4b9194054a655ac44a594643493b248ec3e86232fd058c3cc9466630d19287a331d0969860e64a1ef9999193c51d11b789923263afd02c593279988da66c98ec34939e292c46a612564c3452d9278c1c49d9249e1f4323e2027cd06365048ca3e9787887929445e27d25a2b49528e3f9f5e32583a0c4851112e10de33d878789933d22280ab421a9707a082855b0d24f013c519030d2d426492e1e4951f5e307928a10f93cc3cc920283bc532b30a592ef983847cc293c047cab70d1f307649078c8954652713d255f30787cce769f21a43452c063a434912a4a514a95888529931b4adf21230154c274a58084baa488a54969929186ceca6475151352861ef90a38ec0449d0f46cc98e93514c73326770d4c9113e48886d25e3a1b4f925e770d2568890d1b68e1b47bbe67626420d4a591c63b015aaac7ca3a8d90f41e7620e868a541e3b3b7b8f729e53e63110b5558c6f91ef2b1019e9621e3252d5ee15a324fb4112e55c9452a6283ad41acf7a087bc04ad5a9073de4a8388ceec61e26b4ac20e7d13a50ad4d71b24a5ac7c7ca1a88856c450d5abdea62b515236909e30124a25d6b0d18a25d5a2770f28aad458f743cfa21a710a5418c67d0f74bab56b11a193126262a32fd1928c9079dc3441c9ec3ca2948b52850e2a71b4568af90a1589211425aac61a21e021930107b25e1b0f7bc7666b7)))))
(br 82
(br 142
(k 8 11 0x10796b1428e629094181aac2167d98ad458a4225f2d24337838a4c8e06a107991683ac6622248b0c51f5e73124679c867b0f13e31a7643c33e7b038c84fab4870f756b3d2e40cf712e7bcec7b92581a1d924f51918af712f4fc9f9860621f0b40def255590f49c9ec0c95a242ba85bdd03928f7989f56b1115625cfa508ab2a2652c63232455a8c284975b956f762bf44588b908a3484b74b90325d2f12ea38c84eb1c9728c1b6072511793c6421e364fd1b5184c8c3037bd055640c19e3681a1c55a2e1659ea30972ae4e18606f71464b8a39393d81c6481a4e22c50902979788a8b781a2c93a5e4224ecf51c8d6a10f3308543c6c21cab39c9c4f9562ae424bc5aaad0f031034ce5e0db3315703438b54cd1790a5c4ed2e21c9da4d6a2d43ba148b8ee7325c4c96b0355bdd9301)
(br 147
(k 8 13 0x1e45a8f2b11423e95a3cc8467a5e13f0f0fa5689f50a5de70714210e58acc56a8e2e9185092e63a1cb179bec64867a5cc915a7baae4a3262e0fac95ac4446523b19ee27a98c3cc93e9191627bd1c4f993230b1988a13162a2c632f37d8326933d0a359963190434b9ee51b162efd1f66384fc8cfb518465e691a2f210ce8704393efb9a925057299f735368f31e71748e42793dd2e2769f0a34f9155050efb08763a8423c879eb25662b49d2427b8f24393a6d10a242793dd5a43d2321eb5cd487c953a990a318a973c8a38d8974e9ef1714618e32d267a46c9d979177bbed5622a8733c59c5cf32828a8c922a9aa1eda8d10f9a9173ceae2973595a74519f6558814b899a424ea8c478ce51ace2e102979189779cf56b01)
(br 157
(k 9 15 0xc99ec5c56917908a12168b9f650ab65a97125242ad96a0ec70c916b2d858ad25ac98bbdc24492b249f31e5a31c489cd5b1b0fb568a11124acc65a12ead13e1e58eb30954b8ad2258eab9ec3c56895314629f6ad96824e0f2d07dab4c596a5e7e4b4558971cd5afb6393d50517192b58d96d12b5d1f6ad0c725d2b2d1264f96e2568216e59a26ba2dc973e96a12ec52ce2e45c9f0e6c712a62a5df73d878ab3244192d1435bcf61e4f5928921e649f43ecc9398a90ca9741b140d23c8dafb22d2e25d260c29722f0f1174bb246389aa5a6d4bbece6ad7bc442969ec5c5b9355155a15ab39ec666633c3250a13e968711942adc4f50a6716a55849b24b516aab43890c656e738d8116b745e9b210854f845d339aa42730fa35a156f3d8784e8a29e55b4b4bc3ee3210eb52b62f3d07d1166b9ec3c16b17a59252d44f667178c8a5c5e464f49ea9b1787c852e22ca28fb36a5c29b3329a838badc56e6a10f4b25e8a20c81296639ead44285aa0c9e4b8a9c5cfb39aadef0120216e4f98eb38c90f31c97628c92ac2a53e214a95bc3c232831070f5ba2c43d8a971f6559e6c71010fb1f5b85b9cc8b1e6c75998a799e917065286971925cc72325059255c6d0e13f0f1668b25c24cab87931465e6c74a895464061a5a2e32a158864a24559f62c4b72ae1f310c95462e2acc988b148b91755c05eefd)
(k 9 13 0x12a9728c859f6c70a91227331df71b0a991a2e18eb312e63aad2a58c3c5a9f62acfb4888bd0c5b87355d8e1e1cc9724c7d98a44aad92f712246c8d9ef17a28ab22eb53247d96b1b43eda28d0745c3261683c850f11764a1ef7ae845e67233ec7bb242cd63a087a4851a2ccab64c3e7a20c54a34c910b107177b90eb51ee51aac8b88bbde564d84ba1cf783a843992e28ca959a565af915d4b5424ad6a18a9f4ad2e464488ab315472d8588ba7c63855cb53d1f547477d9170fa58c2e1e4b4638c758bec9aa4258c3de7150f743c48c6ce622ef74b91b43e2a1565a9924f0f77da1e731322acd2974e8870a5c6d155aa8c4e899a57175a92b55bdeda18e45d334b993211177d84f28e471b24a8b88d2ae9f0f11a3ed1755bde9a1cd3325c8a92e4890a831334bc8c236877d88b64acc1f68ba761e11251c5cc78d91b45cfb7baac3dd121ee991f67b8ab87a266a43d2390ad67b010735092e28d0f3dc56cf75b95667c6c19e1e28c958dc8c8791b43df2798a325e473337895c644cd6f0f0b187bcc404b142952469422552f23459473cc20cb34cd6e79c3c469424bc8cfa202ab09587bcc33916639463cd0eb311627cf343cfa50ac5f6fd))))
(br 77
(br 142
(k 9 14 0x31d3243881a65eeab1252023ea5cab1330fb0343b253a18e276068707db499ef750adc405423261a246a1126f120e91b24fa19303236798ab819fc50b1c64a2c45a5d0e12ecf51824e0285a064b9033dbc5eead13354a0613303282f75588da4cf324f231254fcfd91c0c9d22a9190d67a8c7ea068aa2d421f4918919f6367f2468b07d9183ed052583c0d9240c40c81c7cda2670b494b2ad0de45c6491a064e94645a85e2b121a2024ce62b74943256e7d4e81470b8acc5010c7328cf51c35320a0c56627d1322aa6d3e92724e99bdd034893340d170d58839c6d03244a30c72aa0618d03428cf51a649192367a2c85923217318a85ba8f497e90324e81c8c9733c7b9ee1a7d50afc48cf3938b7998b72760642cf310179c9c45ccc869e24c4a18ac6c8392e4491f43593034383c5158dc2c24e3693c1c20e1de7ea98d92393c343ba2a3692383c0d6224a7d2362de068382cd545b92649e466580a8442d2381c343c53f8d84396f0143667315f89925c8a9330b20622616875191143478c049e85bbc6028913340d6e55a5c214a9498b781c1c85a220c6b72ae037f16e4ad568594644480cad1b15278d8d262dd0b99cc5eeb5)
(k 9 15 0x455013cc368cf2ad3a56c442b62367056c05e71f17e5589741d930d2468392f3ce2a2fc3dc7950ab6020e649a06ab25e4fa0248afcc9202154c728c324a13f946325013cd76b22b4a32c4bf48c8e1a99049cbc92c45e225d924050d19e4f9e4a391886c8c48e1ac919e97867c962240d154f646f15892f41cfd25e91c5511049a452358831cbc33c8d430d5f9f483a2a1b5154d4c924c47aae023261a4ec9320256a1aab8890143425e1aab918059559fcf225d0f0179ad478932063c053a09731e5b1109764c352a7bc9486886a558e405ee9955864c043ea8478a0264942871e250bdd6e13348e02b722280c9448dfa889f42342468b80a747ca1a7d5bb24455014358e42d46990519bc8aa2d1a4e93346d2322dfa0ea992c6a994691c94398de4286f3acce1a42c8da4685be49486385c54a3a367ca46fd25e859299992f91c34faa15f8f70bf3ec543f94633cb7458915591b233330fe13d17235f942fd17e24e9151e4628c8b5088b8c91b22d930d58891c1c2799295851cfd1b17e51cb62b0b2668d9ee5093346c95bdcfa3dca124224dee7d83be4519ee2dc8742cf73886d3e4fb1110b8a846d598ac2e7223645ac44ccfa4f64c342dd0d999ee436362367ba247b9c6221558da4d5328e5e28d3346e1649c99a3693afca391c056b31))
(br 142
(br 67
(br 90
(k 9 15 0x101202f11e2ad10140d7e4cd2740e32a120e484a385839a8679c064e464379e64f6621e69728e7f010a18cc36661625095a445122860e9321a83a2283106225270b0ad8693122603337b897a66112b713aab9fc0416e67cf4b19fc6442d333de9a599194f450d559e12e7d24a9ea24a10de8f8daad9fbc6064f2021e6436664ceb6672068b037da6aaf74b85464e8dc348d917035988cc3486a032721a80c6c4f55588a0249d214cd5d86bdc8c8aad1c4c9433508f3d78c0d9e097b1a4c733cd1b08096250d5526f740e0e464495324f5194b85d51d430327a3dd039285991f038cc44589422c5922accf42e6e27a50963038cc344b86340d4223645a4d9240e32116992842990650d269778c067e651121f4ad1ee898883cccf270f3339173312e518b318d424fd17030fa509273195928e7f1b11e3e88f4488941d42f780d040db0b4cd1b0ce8da0e7d9893f46d0327e98c1d4221681a848d9173d568a112e9999c8196b3ce668b46c8dbc60315)
(k 9 15 0x28cb12748c8995984488b38c655a9720e7e851c2c6793346d6649c51b3c48a5d5a46e0f0d16644a0efd9b91740d2f24e1bc8b81ac632a108933c4b8f763985255088091303096ccd3f46e1646499a869fa8e6581a856606f67c0c42d0332a8485867a8607195887ba36638451b63e37c040628f88e9797a8e1bc4ba2d6f031225193f12f553e83fa4d330b56bc4185ee8192e46c46cfa8ba66f703bc04fb034e89340c1ccf149e0246d2783a069d0f19fa068b1eea186d436662668fadc45cbe06975688b3f49888b86bdc8dc1c2744e9169f3da0f035891b14303096ced1b9b8de7f099284ad8da068b20e13db693da0cee4e11733917012329ec36664be069759b24284f7818ad202a18d878c0c588b35091248c6c46e029d21aa090378bde4a2029d1924d5471b04bb2541a9946f78baac8594324c92d8d8e2022661b631cc86d0e4e20c678da4546d33d1663a4c4355a509ce3631c58942fd1430118e9399e122ad2852f0d998b108b4b886aaa6f22d22ad1163c4fa48a7421b35569929925e4547ea244ca5ea62672f9387f2449d67a8606bf))
(k 9 13 0x63c3cf121ec92ac62a5a4354278907648973c55a21a80a06a13244f606f15b901434508d6284ad7893a225924cc0d572f11e4b8973d99e285260f145cf667a5c8794278a4d5a2669708941d424cd2f0f2524ce7625e2ec913d4c49d448399074f5084b9063dced5af15b8650c98b9c467a84285318d9538b9112568dbc64a8919e4b9e2ad0224599f99f2578889286830355bdc7890d50842d26970ea4cc8d8a25d5a13a891155054f37a8431c5937ab556a31159892333de24c5922466516f072ac8389ecc493c8c81c1cfac986881c347b9234547b639413faacaa8ab48c55d54b2f156ac4358fa2ac5b9569d0fd518aebf4a090b87c55627d9889d21e81bc481903789f64a5542acd615665aaa660210ba8a03552ac25d07499566527e1f646127070aba8c8cca574498fa2cc9eaab1162558b13eb261a45c94a8288893789f4a0a221ede3430939eccf2c87b1b45978d544ba462ba938387b246ab288b724c91aac3d95651aac355a06721a06639f43dcc749849c6d333989f1eeab33e0622ac733d466f1233d92340d3e4550718e83ced264050367a2d42bf))
(k 9 15 0x78a222661a933cc4bd174b94679886cbc86a8d26434fd4f47e9e2a34fb143cd173d8533ec3ec5386a233b45c3f83fbee2af3439116788ba1c80b3d4625c455f6871297da8c9b9117884b8db0d7dbdd26ad15a86824c3ba7e470d09327cfa24cca56c55f625445526ad78925444149839fd26495314f9f420e7d4f83f9f5270d64ac4508a12c62e2022b6222b4a186cec3f562455424449bc555a86ca42b62a808c728c3ba6ead86a65261270d2028a8b5cbd474ce1a888738b90d22afb49ab497a2ea14384a43dc5e661f50d45e46432529320e20f0da9a470322e4ca8d3e41d150fa8bbf44cc045895b1167afc1b453869017992d0cf96a7e7bab47894e220bf48d3b0125a6489791c3480b3c7ea1a51bde2e17ea122456a920873de6aad36c049493148e8e51d23a8891994324e33d0f691afe922475b24d470ca5697ef736c348b8a1919e62fcdb1527a4a95a978a14049512b3d2b646f17d82353d38863cd53b010e30d067c948fcd60243d1f3ee2a31c971fc9386ab532ab)))))))))
(br 89
(br 125
(br 102
(br 121
(k 8 13 0xad46c5055b0f10f4a94156cb48b84494a7f44e4e226362720827fa7a5464a7a504c99a89d25ca596a261f311515c849d1289a374950843d2e25cca58ae40ff498ba8672282959e84f4ff2727a44b1c4b8aa56c4a92e5094b1f33c3c33883284a09950e0f61948943d6d8f1b98bf4106a51944bad50225e8225c652d49398e4b9c42c8cab11620fea944d064a1274792658d055a12f491234ba4f611464bd05721593fc9491a3e93a4b4118e4b84dc6c6392f27b889fa8c43b1c97ad94b4fd270a596a4f6f3fd254209328cca7d14a1ecbd0caa51ba244bae421d46458651f52e112528dcfea198c544fd2e8b81b64a7f1493fced4126292a7b17939310ce4393f4bc7c1fc97b1c8c3f92e2d4a19f8973cc9e2a19cc716a5086f32493278f62e4a12d62a2543c8daada0a1e3701)
(br 139
(k 9 15 0x8123c8aab427afd40c043c458e2a78a045250d4096243519439d6725045069eb1c5421d1358e4af1568f152c37831ce50f6380a8c4f4c6102952748ca84f62850e2628ca549d3a8a113ab128a96a4af1568a4a627e9f3630a778d45921579c892a54aba948fa0a936312a2047b508c953d445393d574f69d808b79d47890d3c562ad0a5ac66348cdf014b87ea04750a5449030124a438f60b325808969fd5af151c9c28e2a33e1a12a50b3ca73388733d5a21a870379cd124590ea7648cf1924c54a28aa49bc7b93a7aa728aa088998a7a53a1e031b2769884ea048ca4a9ea62a53f8814b8811195aa944c67624b414c6c6c94788ca368525a9aa6293a368908ca4b414d531b1a5a4e9fc3f53533a5ca0a7a96a62a3892a624d52d8cd8c369e32753a3cde0e627ac94d47929aa5c9898a6aa6a827f51ec6671192194e8f14f1b4394742c98a9c4789d5396c9a8652854a13b274ed4e670f21be5a26a92a62f14e9fcf70f)
(k 9 14 0x89c9c2d93133c3c0ae7f4b43d91e3386723e728786a2626b2d0ceb1a5a8787cec898ad8a84492a6710ea0ab4256629bc0636cf2620de49c6450845a9c9f84f8da4e878cb25fa28ea119e81162585310f245ac68e7512e6790e21d424e562ad2c29889399ca79d93340c3f8cf2746d0ec9868a312f3315143c0c6790e998a72f453a1e4f0d04ba1e662f4a7125a8a7e8793c6419ca7678a349c15a5d508892b4de24ca76493c286da5e96756d7331aa64999d0f1b80cbc28c56a0253c6d8e3f45396349d63192725855b15136988c729ec701a690d2828ac0486a2ab13a94724e0fd44c6d3f11942913275385393b272c63acfd2f015e89d8ea8b12f3325e2b5014b88c915a697a5b33c9c4ed273f8a3cec7533c0d1b498465e33b28d331454569a53450c36770308c8a8c34164af0181cec254b28ad34ff2727620244d928b28e7e326361463f8b7013264ea72321d68e29a9dc6672163150951fea258c34f15691916298c3592294954c52780b1cf640c8dcdc8da9c86a2a26e022028b0ea80a6e36c767c8c2763a99e5711978867a85318a99c8a9192328aab427a330199a1d160a14c62a3c6ae671159f8a3c648ca0c8aab50199a1d4625b0d3c443927192ae969f278a2aad1f2465e20ea43cfe2a0ce6322a8c9d6af392ae55e67014b824a790e72d3da1c972028ca4a51c970899ba8e879899e1e27287993311578ca263a89da2d922b47596c3421c759894a588b15682067e6333c8750c542b65a988a10f70f28aa6ab632f103d90f33929190f725a2850a1ca51927b98c058f0b)))
(br 92
(br 128
(k 7 10 0x25e93a1c93a8c4d5fa7906da6897a5d7a25c5052e8710e4fa8ca228c10d1b26a6743c356a5348a93b88bf49bc34f28924e8a91ba684aa5c2047537a8d7a46c338f28dcbc25d472304ba16aa55caba2b373cc45fa48d2708b46d0e1bc8751cc61a9b0a3254fa7e9034cc5e89721c797ed2c9f97d99cbe762f45162e9195597bf64f19)
(k 9 14 0xe69f2f413e6dae81e52e9f5ec0c5894f0ce3ca5d7b0f1460da8911b4399e9529e46626810a9a1e3645c87519d67251d1725ea9a76970cf29e971b4f84112e548ca449b40de7f9c87f3995242d2e9587cb440c40a228b43a2622d621bc1033385a228751843881519627d1178da2645c5250e8b9d5472d9c83ea84b50ce9711124f47a59e48d8fa4bac4938c58b881a38b546458a22793e8795ea8d3e1ec9f21693a62585312631142eb2872622f632b144e1e28298a1d1312eb10459474f16260c9e92102a353d13293278c8872c4a3989f44b9414c51951af5e715222ac94633e262232f19f1349917117a79278ccbc97a2ea322e67c4d02207112228c91132cbd174384a64e9522e4550e4be0648ca4a33172332f939fc254ce2242da9699c665e972662c693c7d338c912a34f894d4c899562c4794f832d85192331143cec9a8f626b4f46696465631787843a8450aa49389544ccf0f12621d154659e07150c646553a2c23287ad89399c32a32878f8a11273d90e4d5026553a8c4a531878a4c9d318a8a5cc53b09527697a0583278ca5de6fd0cf14287ac843ceccf11317898cf116449114290220542932665a933379364649b50a1e5e4bc4453633e9f3722294a2a8706f1429397c9c284fe458871bd471722625497a1c4dac6661428725e1e43dd2c499572f8c83ccbd367f93850ca458cbc26cf3118186f027a84b14c65e4ce1688a1d47473a9372731722e97a5c4bccc30479948a32c6461e4c197c0c0cf4f9b81fe974f8bc6c28e4626aa4a324d6e228e8f17a5855451d363279588a114f1b17a790818c91219d36c197c9d3e25c44d426714c4f88f58c6494a722a24b9171958c5e1f0d))
(br 82
(k 9 14 0x3c5331294b50e4467b0f06788c0c21efd0f251c56820873c946ad788790873cab6032707cc3cada0881ab62221e890a0be512ad78c4c4a8852a531203279e8f13f6264f49e8a797c9c79c4e3621e0623c9525e28e678791793a1c87a4e791334394f1b39880cd5291fb1918b3d29a9ecc4979114650f0346c9e94d2b5e212a9aa8aad4f6023153d4041b50e28563197ec9cfe46c8193d98c049e93d9d891a2f3d8d856a1e0711065368a745c446768ba1cfa4955af122e2c54e444a5a664be7f194393d14e4bd0f1989bf516c90f1445152ab193cc78a2b014587f1cc32a2af30874d88b9ec05138d81e6221458cc46266715a27f1980a1e06cf08f9962223c7b8c91b1ed564644a9633185845ac4a112589be494892ca67644e4612b1916196a531385bc481a3627f0b33e5a1e33f1e28b1e2818f140cf679079399e32d9dc455a2b489c9456a7af911b9e8f12065754578ced5b11019d0f199da46fd648a321c51a6c8da473d0ab91c9e020891f6630f1421f6631321e4d626194894f50f1131398894a473106da6c9c4c4ca1fd433b8cbf48d91993c042856253d0e46d2d938ab162989944c482a485d4590aa189c55e6c7)
(br 137
(br 62
(k 8 12 0x3fbcc21ac9998fe8187f9395c569fa1468f1827f93c5c2647b3cd8243d2764899c2d7e223036799c5a838b249928e64a84b5338952062b6369315a3cd1b49a84fe15af1444418f156af54628449ab47895ac51e6434f14a90d5093324a7ea1b0346cf349b25168719e878fd79898a930d648cf1468da0c7cc3c1fcde304ca5a9411bc60995fa1830f7cbcc399115a8f9444fd3c516c99e8cf19e5ea0d0f045a05825e840b05faf307b60850962fd45b2632a705d325e27c84e532a391829f0d4650656ca44ea36f9678284ea5695764c3456bc40cac10c14fccea19c8a156c561649460cf46086558847916b156941305322bb4f464ad50c549c8c9103238c8449bd2398bf5e6c7)
(k 9 15 0x146bd2ba4a44a5435d938b14a6063e5298ac348184b488cfd7b0b5189f89933ceccf08f28e7a4561b4763a0c254a346d8e112a921ab10bf3f91663a547e90231ca388b142fca3a169db1e1a7ea84ea0c7988c744a6444aa43798e31d7e9508bbf68231ca32a6221125fa55e2c510b788a3a9ec725e859274ce8ebf869177ea84cf3917a4f4bd788b12861a4f445ac28dc35f30f18e6280baa16388962cb462cf62a112465314a8652771926b3150b1c12a4122420cf682c57ebcc97895445e20cf0f31c8b7c88799d1b4f41cc49ec2673286713ca744ad44cd3f9db1c262955f94b4e497a230332a2e1a232a109333a7a28632a911979b1c6286550a2dfac91164e5624a43292794d65422c40833579a862a0ab412661e655938551762a127b0cd432ce61a46c999418d9564aa17c8794552d1473e517929473e67a969548d9294f62a18e22cc79fc2e5b5925a8b8590ce459c47994d15e210b51cfc27e59224711e68a0699fc2ccf96b1c45867c967e2c2aaa7b3f97c0c23e9ca0654d565e67c6e22ad20642cf318299a07473392f48c1ec810ca5095cfef39384a62a93a070d11633ce4f32b481916c94381954287102889235089d1430da39d444499679410799aa84f11e2368f13cc450e1fd56ad11b5587c83cd162287569572ac87869237eb258e9b))
(k 9 14 0xb5c64ad146a10649fca3192795887b28d4260c341e45eb04938a96b24e1af910e182c98c8bf2c4a130458982c912d3d8bf33827cfec960be61b3b1554f5fa1273d80860b249e83edb43ed55fb018c84ce724fa844bac458af45097b010ce19d2909fdcd8343d244a67e573fb244fb061b2f1fa4f4ad8a81623c9f53e56c542f4c14f992fd8c851d852f17a60a7c50962ad0813c9420ae7f588730f667156154f67f60b261a1a486aab2f0bd264d22f4fb3d04c93c519ee1a3062a28c975ed66032327a25c8728c1fe7b1b808609fc60a5ca4a8e320fe58946c18abcc3cd9e4f91558879c6c8aac4fea384f50d8db24a310d45666abafcce21679a668b28c1fd3e809e63c4f94f50d64c6d0e0ea64c3486be480a323251b13e64b061b2f0bf4f60213efd2f63227c5fc04c986c8c19258b04fe1bd46f393893a16558bd43c041131f42d7af34b851891a657e7b2228712d25a50c3450c568e4364625a9528c9d889d4888bf564f1858ab28c304f6bf91c048892342cfa2247d21655a548786b258f31)))))
(br 133
(br 122
(br 153
(k 9 14 0x51c22c6fa8ab51d23a97066abe0e1952f2328e8b99e23a6115a8b146339bd0e1264591c4bd0e2b6266f63889d1c23c7ba3946873342c6aecf41866ce455d631d19aabc052f1908c99aaf8b86f45d2e25c5899a57a4c464c27b1bd8e162609e46099aa118e58ab250c7b6692c495194758e4b58226a46eb2a1669848ea5a33632b943c3c609160ce8b2be8e28caf8b8aaa028b2be0e0a130a1c931bd8e1bccf28c18e0e8babc67102378a149b1c72095808c21f47550a4c5091d80a648ea8eb1278b108b3ad1c60943391264953143c3c508c725d631d32887a148b9138390e8b28c26d424cabc5692ac73dafc5192d8992e15a8b25c56a8d0e4a44a9cc8b15aa315725946976684e99c3da0e8b90f4050e8b0c29728d7e4e4aba2f1d6786695b190871ec6f56ca43d88937cb41bc87ac9625f8bf89c758ef102bd5c52e27174586722e8b5f83087b4cd1c60c1c47933175781e5364784a9ee1e24c4d9ed7e7d05f88e7b9d85711c3dafe528b1162c51e3c5132bd26610286ceabca6266f6386f18c4aa5e669624b0de2646f4bc961f4af3093d2ec9)
(k 9 15 0x51adc438a35ba845bafc5bb243263a4ec4b97f398cc0c3266210f3912e43ab4c9948ab99c8725e3af105bac63a14a872dc9798c3c4fc9aa1b032630f91858c8c818cf0ad5f952879fbc4438a1276b121e630f8e8a32fc3a95a648cf9fc8c15b4b10f3f78c4c2fd4216f3130c3e5a4749d94b1e7459aa731923a0cd41ade3216256add7e2c44a4c2b764c6c536624d632142bf040953519da6a164a998ac63b0f2724e50f32662516522fc9721c52adc58946a98ebc69e8b2aa8e929475922028ea7232a5e46057cc60ebf8d9391066494f56ca53109717e8b9f8878d8bf81c75e24d4aecc44e5315fc761e20ebf11d2b57e8728c2fc8728e7e3ccc9a5a5c1857e60abc5fc3e5a9916e4046396f4b202cd8c8a147441e77010612058f395f8b11622c4c2ad0c72be672bea630b35924e443c044e696404654bc8ca7939a58a12c4296ceabc04c19dc64529513c8a8ac63a31c589855a2dc1e6bec766b2606304611579c9e6a31424b9924e450d1cf3132c9a5abc7989dc1cb764c6c5f8c1204a19c95a285e6116a112ac10f68164b1e5a17e66d1c53cbe258cd32895096b10decdaba5ca58be156950f6cd39881116499945f9ed5ec70a7d356266adc3067239952668ac99b472b34319a3047936d2c96534509631d0bf57d743cb34a3cb4c28787c94949354a69612ecd0814d4b7508f34b91d78a8c1ed0615ea105d57bc55a28443a5caf798508e6af64d2e5a4045f951474f350cb49688b28c98931a7afe3a19b3180bc445896984fe57898c34cd32b26364641528b58d4466897296af1cea32514f5894353d7e4042bd3b19a594b55cabbc59b350cd8ccb418562264635f86513a7b66cc61f17))
(br 102
(br 90
(k 8 15 0x2064aa1087b8c64aca1e51479d650f5789fd35458cc841f4891c487a850e4989713f3ad1c33c3eb33112e4852641d422062251951a1cbd12da889326ca3909715666275a38379445192e811260caa34088946542830a2194894088733c8bc6c6795f575099e721bc44a8c2e4891c50e9b15799a5c25c87328812257aaba4c8190319ccaaba863a22a870619086150a4d5a26c4dd5757a4c90a5d930d2ae13944d461a12e498c27d2663263687a2662f919e1950e4fcce55c499963a4755a10f7ca24a1112a524cbd14a49b2662032a8e8e9aa1c8e88787a9412cd221caf30a4e32f10abd66422369b9888da4c9dd9421d7e568711e537599289dc0d1b04f4389b579574bccc466a226eb2ae9595755a10e9b24eab3f8e840a5c2c92540857d2df36d286908af2ba7ca1e66232878193c4d8a56793f4b8810c29357d5e8b01)
(br 146
(k 8 11 0x15b2d2be9b83ea8f0741a3a1fd2f40d5aa110220d2a2071d50830c844987f3da855abf1624a6c24b51b98824cc35f90b24909622bd2d3cd2e4e490ab57e4b4485264babe1e0af2b31b33ce4584a994907252a9aca42ad08157c3c96bcd43150595293a4a97a10e798785ec650f4b89d2541c53a4492b1909a1c4814e8811c4614ad544ed2a795f85d51c27d644aa94b693baba4c4863246caf5fa1e7b13648e0e22c6f5fa054212e4597c8b9cc22d8e4b9e69b2373b0f624d5a52abd9301)
(br 139
(k 7 13 0x11b15a33ce50110e21d5f150ad86cb49995f1923214699c663a14aaf09d254dea35687f2bc2ea1ca52044ce3aa29e426273999be02f1080c6d164053346d46236a125443ab44e5030157afc4cc8694252abd16c9033ce50178a5a162569930d4069621a8cc74ad1191e56e37c048ca62ab90db6b2666970256af351422dc7b4e8a12254b4d8c8a580850a1c439cc4e9fc9a94a4e9352952aaf25e630f)
(k 9 16 0x87cc49f90e2b4c9948a39ecbd43cc998bc4a38de10e9528ebda2c645c49fc8632147419e6a112f0f98c5421ccf508a32bc973a8b10c240a548d8cf919558ca85062fc9713f9088733e7294a855a2430315f1b64c34152b725c9c8cf4195aa11422855abf162b489f99c5730b261a2fc91867ce5299ba8412eb119ea19c843a8d5b198a91d23a64cc49f8cf2dd062dd038ec6490a3a4a68aad789214c4242612b57e10656cb48ec0d422853140c30c85930d1238e8bf284c990c0490a528e92d4742dcb32956850ce51d3266248456c7602f1aea2c43d72043a2c6f56d854212f0f25a41d0687a866221e64d848789564cc5f20a51be530743c3288731cc253cdf1d1139681869f210c21ed171d0c21ec43995161ec45adc87061839bce72daaab43e8892992d25c8b3268a22c9743c4bb252b317883ea84b12f4549627508b25d6250ce422c639bc9ad3ee2ad18e5bc3c43a7228c9716e8b10e5b9ceaa4ed4556a1e16e4392f6b146678c3578ebc6321578ca6ea109708b28e8e955f9d407d5b90eb15188b2526f548439852a28c955f8b717a7d4b857cdc8ca1c51a5c4eeab0750a0c5195e126615f8b14b8839ec930fa872329b88725e9e899bd42ad05887127694995528b5b845aa43da855e27657a4c9b12a1bd428b6392911637d5d2ec98685fd54509555f93b78c845552e5f8a5274897888da1c6f1ed43310bf284c998c34273555f9920f637a56334518e466ae31cbf3d8bf438af31cc210aa325cab9cc4ba6c8737c760333))))
(br 92
(k 8 12 0x10d1431d23b150a125e3b231473e8978e9e7190a92dc7908b1e56e978e8508f31d0935b9422dd2e7d8ac3c8ca020b75195f0d43c4dd0e1cc8ca8d6f1d13683c054216337163191622c2acadd0f0f21a4663a4757b014bccc4762a23b338c91d9691d4055611d8cc052e09736c853117b352631587c5c5488725e1e46c32c3c51c6454a3621e1e21e062430f4b851a5eaf558e888a5e8729f1729a96d1c1f632f329a98c3c908899472d2b30f98c762a099c654690c760222690ccd030ae2bca38b87f2bd1d83837911a586f999118193c485315668f15439d425c4bd1b4c696874dc061ab5)
(br 87
(br 95
(k 8 12 0x435151424e9314abc428b4b83a5c80899a4d5a2724d43ad661a4950d2ea1d4228a4ce6232a1c34a8a45d3398af52a6108e9750e04b32a1d2a515110e29310e5158e7b56a2c43cc998850ce4c94864a102bd06190ab4c10f64087b64a861a21c9752c87c9487d76221ec870ba5151d409931710e28ea13dd3de21193c526ad13612563d650e28d0f19d02a18a9f452c8ca02f14e92e26c975e8838ce889f4ad0c23c4ca2b34b21e56a3b358aa850e10e4b91d839f5010c2ad49ad456a4a789212968dc96024844099230c6c13d26258c29503d9f592c18688a8c7869d48a9e2ad1e2c98983eb1c86a2a43515a39d47887d8ac3c388bd4ac0403d3d994609f61ac998886a028121a80a4c809a4989e280d6e3a99)
(k 9 16 0x21a8095a8cad4a29192b63af121e265e24b53711d2471540b1cb509963bc5460ad638f341d2f2d0ca56c3c8e98a1f49956bc432ad50f5925a92947142ad182c986860c96022d5258889953d17788bd29632284ad1425ac350112d56bc4508c20c2a19a94b190a52b64a5ac450e435112030f21a80a843e94b1917af14a888af44667279a02569393ccad5ea5c9c8a39f4ad8aa02a10955ea0222c51d7a52c5d5af102bc455ac905ec64ad8b856c45013c8a11115ec65012b50eb5a283c5323c4975ea548c8f310188c1d2e265e24345d232c7508bd465075aa1e634b0c28a90621c919f496a46991233e82ba94874583ecc51d4cb1d422325d0ca9924c62a4b114b887a1c56a2c4090f528a556c5c5287b56932c778845e3a652b48691d5283dc351d508509eca291e4b9e55a6121a8e8aea8aa123aa2ab4c2496227d265924051923280d144ccc498c34476021851d3e883a4c972661a2655ac95ac844557a48c79cb426646c75086324c446322942ea8475232f32b696875a892c451d2ae63c3457c8b8ae3dd2e1b332664c96a63a0e8bcb5920b545d7a8314231e331d3244a60e2b90e31c874594b48d325a894a5b4b8bab5e313))
(br 137
(k 8 13 0x3e96e15b2d438bf07d5bb245f95b5d20e43ad622284bf1828690798ad410f393e8b556c662a2b456cb4438ad5bc75e215b190ad43883030d14de41ab56ef111d4368e225192b62e078ab6969b5bb245b8fa20d1d326d21261265bab62a869f4c2bf99a2c2b50e16e14b40a1cb760c54fa33c56a5a8709b96a32b750886a5a8cc5c445338c88690d4492d222bd8ca0c8cbccada5a1d6a13986a2a9945c2aa8c983334fcfab75f93117b550ce5ece443a732d26229eb755e331d0a58b93343ab5e2a308395b153787d08b37ab63221a56a3a9927256a3b1591825b1156a2c3062a22a88ab65b25558a5a5a6512d9ca3a2655b1503ac348ac75329b15511656d2e1a15b4b15b198a9f57e08b56860d2cfa2965b2509b86ccd9225ac901f532bf98a331d03c8e311439564b5322fc23c95948fa28d0e6f99ab5e2c7)
(br 142
(k 9 16 0x4c50141c2658e246399e2c722e55adc80a925d45ab45694262d3c8394222e7f1e28b568abcce320f145adc3f8a145b3e9eb116e5a8894041956e63c64ad78a8c9984c62aa11310ea65224a12b546b59f8a12d63617a972d444a0ea112ec52b65a1670b14192f7551ccc59e664e53f4953358c0e3213f22e9f3108cab4bd3169e5464a5ac461e19450913314044ccca31c8b3e93351c6425d0326ec7258aea2cb5888790974de66c751ab5e20ba7d22a87ad487a069916a46d03509fc4cb1c28b3f78a2a2de064d4aca6a2ea859e1951588a2c2de661173f29e2de7f03258b522a8b24a19d6a15b4345c3c2d67e496870388a5d7e8725a5a856d3cb57884458e22d9f233c480a1a43622c912eb5908649e31b16f031928b0c945898adcc999a5d624b496a2b370cf5b98f230de31e469bbc4b524a16e5ecc6665aa5a9751851a642d54621441cde2c56e4f06f3396ef12631545cfc429e20f1454fb314369e4dd075aa4b1b16e21c8a93ab74583dd1c3c53a5eadd461925328c589925eadd2e0ce51a8480a1a9963ccc8892e49492a658e4cd255bc0d7e9b)
(k 9 13 0x17e2856ea31155fb1c444a322d0e142a322d6e23ca32228a97ab74b8bf21a4b62aa1638b722b3748c5ebc45ead45e8b72f67e97132455119f8c72de364348697b1599afccf3911b2655612a44c949921a24c6f4e8975eccd7e48c2764b1b0a39190d5fccd421334b4cc8ddb421e36bd5a8639f428d6e9d2f5e30122a2ae36f327e25e663c4f963ada0c722e229596815cb745cfcc718e4bccc2a58f1b86b249992d5192d2233f121788cf8cccc1f56f1baa8c7798a12d4484a3a6bc6024cd1b4b41e35d3e888a565ac76486745c3d9168c91224aaea5a9539b1ca791958adc1f4284b53e9843ec46ba1869a2bb114665a87878c910e96c3c969564ce1e4cc90c9592c70b74585750345ab5561175d8788b49492b1d9225ac95ac448185bc6d174ce3245e1e22e8b11b8b9fd924949d5ac046294f41c5ac66aa25222e42c529b314661e18b2d6489d22e90d360245c4790e222909e4b15ba2c08988a2e5a46666c756bc676a5)))))))
(br 141
(br 139
(br 122
(k 8 14 0xcd2b4f329b011e653c9f5c8a928d6e27c949bc8166cb4539212c49ec04fe1832716e609cca996aac8e830c84b12a294a855a12b3d2629ec8e02bf2024cd254b452e4b350511949a9e50a2e4e654cf6a24b4a1cd4adaae296abab641538a59683050695264a53283fd5d5b3ccf6422fc29ca2264ca2949939841add533d1822a56e5097e61142cd98c3c3fa664cc7f56866d251d7e9214945a696a8a873519b31879214945b8952649d5f99b3180bc44f89f095266b6ab3995e13d31a544f61e41a7c3792a4f9ac44942ab3f8a5953692526119a255533d4593114a30533491427e99b510c1a4a62256a33d3282264e5d151939294b50da5a1c0dea59cea64364e9510d3f4fe1f516b10526968749cfe4589957898a02a526480a54e6255533d095284af4391245b354ec9)
(k 9 15 0xa115664dbc649565fc9c2a67b0f0b5648c94c861202c95099c27a43d4ec94f92d455412040fd4ec9509fc195922d50f3267a8b16a78a8c15a505127f5599215a7f5e5277891d1e232542fd1424555af9a487887fa5a42f99283161e2228964bf67a12178c3c4e88996be45a9e264c1e622774b1565a9932f11d9083258a2e9fccfa5c1c21e793c4a128ac93f946ad02ca2c3f916cf558591f4895a8939fd41089254fe45a9d933d80a943295a21c959e880a1b4b3c886975422b498a54438ad27642519074ab15e24348699452d3f072b48889f86a033d5a87cd24839f3250ad92a8b0110f0d20288c84548875283c903414f9333d6489926a44486cd52a17418682c910d93cd542875fabc9ea024a88ecf480a253e3f50d0979e7497e9944863a80c1d42095226969ec3444c049e8fd44501449fc79a028b55887444879074f83aa265e43c40a7e7b0d11d4351210ea304dd4b2edad029f2ac1760ea59ec056ab914209553c942b65a3264b0778817e9f3cc93b254349141879933d7e81166f96bc427d120de52a256a5f8892a69564cc5f215a4c52abf0659c93e1466f27e6229c40a8cad07d40a7ea2b502da14894f840a5eada7cada48226b64aa7cada885d13e33cce811be72a109f22eae22c9513d98a254ec98693d2622564a0de7b29ca4a94954489f21cb71bd5af10874494e21419ed683a053e2142cc1c4394e29cce8952ad420537a289526f458388748ca5137a29bd5aa10438a13da1448ce6519be66103270e69f2dc579ec57a1eb62aeb1a4ea312a8b67afc578953993d4588722443a849e95a19d129f0ce4953d3991695a088b25421cb71bce68953b2602cd))
(br 90
(br 121
(k 7 9 0xcd07d2964e898cd5682f4ada0c4e4af927a5791915f3d5c89d2b4a4a8315147252921267921d5f3d9389ea9c55d27519279ed045c90e30cde3a33c4f8429bd4626c9357c9ca09234de7a48d574dd366722a5dc2e9f337a0a1d9b01)
(k 9 19 0x24e53c34539362fd0e504bf93c049ec1c538bd938868b943e7aa70793eaf50f112064c4a897a53a04c98689ed04bd29e020539370193d6429d068795b35202a50cd2b6822254ec97c8476029ea3f412f41cd06a78895126f3114f2127a81bc449d033c443cde7a29d9a5fc042fe1a40cf19e93d80c444da428989b5f8a2c059af9499032e2a8a6229e430d053dccabcde7a26cad41d9a5fc048093721e7a2e526136bd8f8a50e6b953c443ea1a8395a21c794d97e4043cab54566be53f3b10d405725f866c345c89da259b01538455724e5154d855d37016699ca705b05ec04b267498cd53c9d3e4f51511d9b8a3262a9a6ca114251a045ec4417b39bba4e933a8814453e5693d29d930d2269886727cc9868cd56be4454a7458a52e49bc74fe4548acdcce0febf52d152f48ca9c8aa7b4193c050f2f0fe3e51507d5799abd4f8a52bc86ae47ca02cd498bf2944067278a2aaf13b9eb34ae2640ff014daf43355e4bccd33a4c8ca7a7c93d80a2a19b011f57a9f9385e8af908af5fa4c9ea423357a9f8387d13eb929a40676a5172404296033d9d97a5d28c202895e8909430d10a4ed13014987d0a12da153ecd53c8c5293b27d720f25290d405727f938892e54e43456a1a4f6031d11256be4868897c91d8095b3b09f2b4c986889464388f242cf4ad80cbc4f8b94054a7327a569728b43aac21b113e50e434f9938a7053a259af93390720e0cea1869f2cd093205238690d88ae53e21c242f943926cd5684953d78c9c29e4617a873366f0d1263364650452cc62b078e833a4cafaa66f23a1f48923a9d9667aa523a29c8741d1d9eae4204932d8a745831887a99bca50ce938e87922451a04937c83388551c9d0713d4289329512a791b3602cf))
(br 83
(br 100
(k 9 14 0x79b042de7679a2c2a6761fb1912a3e8cb3d458a122c6290f86aa63a871e2888f3969019e8873c63a27afd2429ec044f6027ea22732224f5497ed2e760f337a96225568724688a0295938951fc3fc9d8e4044388ec04fd559cc4f6020f643cedfb4b3c516a515244d1222d2a0f11e691c9d2a7f0c278a2d4a25e1b5e6c70957993e7f2461ec58ade760c33d79a2cfa2ac55cec879fa5267af314f54cdea59572f0fa328c28b438872ac439522adf294d4c4f5132566aa5cec2ac9f4ac8c1bd4b43a769189ede5572f39bd4485525cc509528352d0f438932641526d1f52721918498a141917131523f5425d2027e93d87a1de6af0284b1aaa92526032311649901505126114248d2a4489f224a353af92f14a3e9124ac8e9a3d47d2847aa565222c8908b19c732298e9515244adc4aa7c1fa869b58e1c4a5578f543501232614f516939d82567b3b21a808a52861f5322c50abd0ecd)
(k 9 14 0x2dcaf294871823e6a621e76304306764cc84b191843cc458b1c8995e4c69e43b05e6f5050501449853d9d901a986991b344396e798a91e69d57888a2d4a163231025496221cb10c28160bcdea3f4f510d3f6aa0b230cec2bec6bd80c8d9b191ea2dd063d4cd4f854a7697bf48388389bd63a081a7abc7ea94f5798f520c17293cbdfa1cd9a9f1729395f4ec87535ea1bd9b0125a2e52729af5808af294b97ebce3226af5474b923a6688744d6f5310e3353e464c15bcec5794a0dec77a8fd5cbce1e40480a6293bf4202a33dabc1e6a32c5fa41e1ab9085338e64a4949cd462bd821746529a949e6855cbd47ea329c8fd25f0d8e83b20e734f89524c6f27e1e13f3b33c4a93b8cd7e02cd91a8422de62863a4749e9f30f04acc43fa852163bcc4392aa08515067a165278cc054a22428301449fc4361e79897a7b4180a1440452bcd0e58a2d722430f1124593a0f4daf325e1a46d91c044e92a4390128573390ff271133f5e63f5019189ac4c8716e439733b26254d3b48e7b4f87a145c9424f521284c1418c12853e10a368ba4ac8e02737aaac4a59a474a53d55643c4494280c74898898ea9431887a03534384e9a55627c7eaa68394bd45e94a1c53a3e512cd5b880c7480b359e49d1d0955eabc5196243e9e28ce621e809aca362bd4475fa1ea224959e9ccaf878732bc5092b5f24ecf093cf50a4f52abd80b3646f1))
(br 146
(k 9 15 0x10714a17e93324a58390f9893943c4994aad3244e952b78988733cb743c5b99f0766bc48c8ad20e9f142b778840d62155e2ad4f413e79589525092acd64bd48997e66a660ca50993393356232450afccd9882bea70fa890316e2dd570f7a8cd27aab27a24d9ac919e17a8726e0609daad4d5f3993b0e244af450b3d9abf8083f95f558ab5bc3c5f99b010cd4f8bf4388755830a4d6e14244b359f0378c7424cc115af126a4f8ad26cc749afc9095e6397e14a610fe7d4f94b2fc609f4528809e4fb271425494a6143b267628ca51e264c4c1f49d2b57e304a964bd56e31c80c9c56a944ebd42f49d9c99224ea10ff4114af156c4d56485452acf1202bf1272b57f1367be478a1a0953693a5eafe024345189d2f67b018e88ea1e52e0ef119256be49dc054a17f0d17a8a8bf49c04869315647f8090149b1c3c67a5f93e2a4f149c1d5e07b24d5e4f4fec90ca3dafc4588b28cca2c526b77a88a97a9f13a51854a24c22031940c64aa516b704dabc6f17a9f838f117b015b8afc058f331019d97a16c6122d6e09bafc058e93086b1d07509e23c4a180b3d9b231568788f9ecf927a5059b016485e8c966c066e44ccd0feab09eabc57b3602c99385295e43c044750e153193255e4554a20290a271915f3eb24a7c3dea21ef509564c059a9314a66b3d8ef3)
(br 153
(k 9 17 0x11d1925fa1e404bf17b0f8ea1c4d8c9564e6578f12bd0f66c1c2e5fa18a3c4a1186625cbf42e4a35097e64c343355a4d97f018e8a321e26d9313146cd7c8a344c64b34629722fe6226c26de23357e5980a1b1d13144de28cca6d619b072625ca1efd1e2649013c4c966be42fdfa3343990e4dbc44dafe023250f86c76a6b71137c8fd21b1d5f8cd475e2cf063bd50d1fb195087ca1ac70853360e9f1fa2160283863b34992028398e6141a1c4350166add9233c2b4c9459068711945adde20857ca1c284b17a861668434c22959af943b1c21b134f50a668f140489c64c1232cd30913294b945ade1e08b66c1c83bd4868b780c757f3b21a31dea15a871eb0d3f4669eb018c83f5013e49e872264d87366adc3352621c7ac4cdec76491d2724e63b0d18e43c0415739c056e4058ecd1014390d404808ca8763bd57f2f19e27d7233d9a19d36099648c91e53e9b578f117f010854fb2467a941cd3ef52e44d8de678734fb344f8c927d36af8393909d2f57e50c049ea1ac926286851a84bd80c74aa95a8ea1e1371d4ee02a505499c7321a80a8d42b902f4fa9f2029d0c93ea6ce61638cbf48ec3426d7b015188321aad3244da770145b356e455011f28688ac76029b1528a90d404f6af064cc5f2243555453b33e1a2bc9b58d5f80b358f23)
(br 160
(br 62
(k 8 14 0x79b0483af451a945b9e7130fd40646cd0f34a9262dd4a8987f8e87ea028ca4c40502956693d1014f54a89bf51d1014f90149b34f30f1e63ce328388abcd1d23249d3656cbc43926679e633e46cd8089f4bcf32dc8e879c55031e727639013cd9a811e61e7271e6c78ca0e957e848d5a79a2680c5489bf5f2a116e16e50d4e3a4752f48e06554ad4762248c336470f19a9f16250c75fa09524c9f62a634509f98bf456c5456b35f2bf23a5351d16e439e6a590a2164f3d04abce7acd80898a4e66d35f2102a4b150110e57a266696f2266695e9393c642c8c1a49033d7eb249890e93931838af1fc3f97e5727a5f8fd475112233d9b93d2fe4e4a60e9f1fa8ea223251d4467a879d89f15e6695c8aa62809031325ec067b27121a6825526af9ec1e4627d1d20e9393d8e93766c059ef1)
(k 9 16 0xb12a454a2443dfa3f63243e7a9512f0adc658ef37ea844f478db482a28aa55ab42a512152932ad5a29e8397efd27e9b8cf2ae4f0150c74649e62dd5a2248ca547c8f37ea843e4a91e59267ab41e55a5ec064e0519d5faa116260896b255295192324f3609528998854a243cab4988a97e8a380a863a9b25243843a4e7f5582929393a1c49cfeab9784f46b43b252309ebf59223a892553d8095aab6388ea1e4f60256d6c5690198c7d6e23a9ec0440556ad67a945895243c78cf487c651218487bf418662f112330c652a12a48e06f10f2a4be55a33c56d195564629ec779bf542136a50671cd4a89093308734489b3cab43265e798c749e469509321e5e9191d6789b79a8602cd20e47449d573d33602b91e615e32456abc7ea02cd19ab99da4c90a7a5caacf39b85fabcb905fa4d5e5cc8e0e142f324c9b12652d1555a94142c93e501498a179b358e44d1d2e46695a19af919afd648cd80cbc192fd5098a8ca02192a99e9722e5012b43c6ef3d88cec474b9558b9509014f592f34388eab456a6c2629ea25198792f4f6022ad5b56a944493d3e55a464ad80b34b95b850c745091d80a9480ae43a9e60cea180b359e8b0938787ea85e60659ebf5924555a2845fc047ea035b14280c0e3a3e51516da4a7afd079bf5424555b130fd50c748e9f22ac4fafc49a85fb310bf324790e6ab9e8c91fb23988648c755cf4a319e5593e2ae46bf8ec0536262950957ea84509925f85fcc52b015784065e57b2415af94063e43cc923a36c0526c70a12ae0256b3d4a99))
(br 167
(br 76
(k 7 10 0x49c64a1c3cd2337956c714a325e62be4657083439562bd3e15e9f919e641c83cf41ed0e83bd45463a94a7afd10e48d5f0d649ac2424f6482b50e8b5f84d9e6c95792d192508a198bf51525e918a18e9216492387c358e9321a19d7e3e497a4648e3b0d509e2cf)
(k 9 15 0x2fca120487a951105294261444fec908eae4c750856a1cc75f857d0f27a1c11d9ac764a4c668f54de3a56895284ad5f84f648b91ea9bc74ad1ea3a95abf23a7a90352886cf59ac949cbc63a2a3d83259ac749c8c5c87cc3c5cc74ad21a21ef54367ac923a6491d56c450e474a509342bd58eab25e8ea522fcf1152c914b0f9d90f456464ec64864c36323d4b96095723b7888bc4ab1563d5e31d1e288ab50f0657a936c9ad8ad162558b164bd464b3443556b949adc3d4cd64a6e172ab1f25b5fa8aa842567a7c9fac94392d2531943cf910a66bf450c558ef30f9668f121aa18e9e6cf12624d6e21cb7888bd0a55b98e6697b559181eab149b1de62dc5bdbc7f04f63a4c5b8b7334bd4f88533526798787b2a66087f5e9119d92f4aa1c3e676918f5ada7c0b18e9fcad4ed0e4750f1d58e930f94d87aa74a31f29b3585893d26b71f24f89d2c63a56b3d7e3d4fd22a569654553f0d0fd4566e2b6b787c747a85fa7dfa87ca4879492765265f194c5297ea2af323a465294c5fa57c5798e7533e1a5262b2309327ca9a1d7e2728a8aef31e68724d8e18487d4d6e44d9ef9508a1204a51fa9ec4441e5219c7f9da7c4543caf53f2308aa9491b353e8eb3de223a9ea1c97a429493b86a848e93b869233ce7a9b20e48cf3938b74595e475194353d63a4c4ed0e26d6e1fb297989ec44889847e9194a5ea4ee1ab1252a14993c3f65213e4dadc94a4e5e2dc63a4e764a4f929a24c9b28652fd79d5c5b8f32b8309426712ac72bcd622c83abc3f5e6c7499ed927d))
(k 7 11 0x10163a948a9354c5fa86a3aa124e47480a958e33c7e84993e1a8ea2ac750c8c7e9138688398f231239ec9c24e46af80891cc50d24e5790f018e8872ae9f20e9307b3389383c8deabf08712a9f98a024c489a632909f80c74499564d53ef55f99ef113d83857cf44d98e5790f1d808a498a4be031d0fa52cf5fa027a4d8e9b23a87868af41c1ed7e55d3e6726a3c6523da1deac9))))))))
(br 121
(br 135
(br 122
(k 9 15 0x4e531264324979887925e7b1727a44c879ca9c21d826387f21d9227cc73c91f48d2f4107d29c2ea1e72818fd10a57c757215f4145d9a2644299b173c84c532871523f95ea76498e7b09d2655b5781f46d438a12eabd4e12545d42cd1195382ed44af92b24fe0f6af23c6f117506b697066c1caf9284aabe2e7f2d86f09d988a12764a18a6f938a127a9aa762e7f1822853aa70509fd828724e1e4c12590e9735d2c3390e0f7316390713e6712764a1c2b2875092a2427949b1c3589697a08648876099c21e823f47d60a5d3231cc10fe1ad8ea115221cfec912625a5d4f3b0c71f8192508f341498ff434381e58250a54574a992ac5211253ca1e8e24cc720e638fc649194b69e486bb4712e2b341284c9232909e6f232552879d8c714e7b0c7a38c1285175392c8ba4aa08c7a78a3b1e266f0fd9895d9086b132c992a1e968b0fe162908859e9fe2e1532a34b304de7f2963146da3a2d0e55d412c432899a0b048b86da0ae52e25c851e42168e8b08b1e54258c958e0aa60a14919ac4e53114260cd45cc850a5d0a5304fe459944b9164b58207fb1cf490c9d134e9a421e6290887609b54eab)
(k 9 15 0xa50b1b1a9e53d0eb920e6394e4fc94d3d0f130c756a329891729d7215b130fab92828bb354218e43c4ca50935390e4bae44ba7a5054f25e62cd35d6c2d4999e95a264a1116a73e94a05b3f9e45394a3c96a50c4c50cc55e27c28516870a145a9c98a5d724fca087f929e450ab60b6a13fabd9b4b18a6393d2b5163163a25a3c9fc8b142c7528538a7c746d43a2c5e8da242588e23ccf63a975caac262c1464a11bcc9539394c5196393506b62ac23267a3263246517410a12c63262c750e08b64a2f19045a858f31528a1226504979ecec89a329ea2d5e4a5310a12266207937a567b4145d9a08732a4c21d174f04e6266546542a72529c9398ca7b175cbf4458c54f445cc5fa1e48b5688ad05554c46489929d833d3e845ab49ab1445e433d18e4f5933152907226c524289a4ead08b3c864c848b916715687916c8b4acf418676506964b99241d43315784b4209e4af4ad041ee82ad0c244a2e2bc9d3ecc59af9))
(br 129
(k 8 12 0x14115664c946087964ad44656a0fe67c1e4a157252d64ea5246466825748ca423c91948d2735cf56ab90c712eb926e4612f3b1572724ea38c822e0e4bae48392e9b1274fe82875ac7431d375064a09b27e9dc1cfe45c959222c41d3d45c8419f3b83c9483841a1e831d5ab3409b80c8e3a294b921c9da467d060c9d37418cbf425d4f1564752f4114f3e92f48d4f9e89fd063ab55c8c71369f90712fa5a1d16b566c548ea3e49c9094f939291163fd060ea111da09394d49ec847ed0582979181568713697a0c7c544a8d74fa0c27f12f1f5683fc1d9b2564891906a5cec8b0fd508795698228ca59e49db1c58b2491a4e7eb04fa25d2345d0425cc79d93b93c9632f5)
(br 126
(k 8 12 0x137370979f94193c8c29e4664c7c314328f2336833d1414f64f0191c5411687294f56383e9fc9395ea70ca98b1e465048b0894f68224731529417ab1d562ae5389b93abc668fa9aa5a5067a143417ab1d931315e12691a8450b258e22691b1d16123a5a5c22c509927d8988744deac70c791abc4387930536246a13244bb04fa57c9e822e42e646a312327683326262ad4b4ed2344d4ac713b8988b91abc2869652cc925e76505572753c64139919398ca2d5e1194f4f5294feab938a10b6c9043ae43fb3542a31829393d6692f4f464ca52d13a60c9c877aa5e9717)
(br 138
(k 8 14 0x3348e8795c8815047966c0457936262892b59b2d14b8389b296261032514a40a2d9a31c306932715a26e3a49cad26d9b0191a8483831d4a57d2c305254da5e4e2bcc712f63a2e2719019a8ecfd2380982a313f1e68227f0191a5a58ca307d5ea5c3fc8d832723e4649793a2625c80c9e46af4d889a46af2465060f3f45851887459f4a512f41d4f44d16b914620f2d4b84b90f0104b92ec6a7c1d1345b3466a8a15e460971751e0e21e2628e5744ca2c5c28499a3c1c3fc9cb6afa5ad44385aa6ca59382d64e9b0f2b94b896a958eab)
(k 9 15 0x33cc71415683dabd1713a57a9e46a1282ab08b90e53a854614ea1036d2c8b53b255e52c32696a719a8b14e45aad8f2d0b615e4ca6e464648cd1c4ea5b29a5891a6c53d2d9214ec12822144e9fd4ec755c9c8993652d5e2527f14ea0a5e4e29c66a2c6688b1ee96af116c7045c968156466c8e963367624a8148d36979693d2472907f4bea2a0c9431e7654453b1c6689635a5c51d172ea46afa5cb593070afa58cd31c4a99a16a7fa5abe4621c5ab347a99ac707b16a7fa5abe42136669eb2324a26d4b96a84484fa5387f4b41fd36529e4a5abe4ac912152e4ab5938a584bd2e5af50205217aa5e96cd25a3d448c50975eb2da5abc1aca12d4c9a58c9246649fca555c9e2e0ad15b3d64abc4f4ad64b1c24ab54d85256a9b918c907f2be4ab5a58c107f5693ac755c9e26f916a8385c88b26d9ab527a24645d933d6691729d734b4b8a5ad51909e3d93653c8d4628b1709752e2e9dc645aa0e8b91766b244b8b522d9a278f61163dd2d4f2357919297070af8e99b236385c99a6b14ea0cec9b1723ea4aa59414dc644759a4960e3355a4d921274ad3351d919414951d8ca842827d2bccd3f8cd21c5694b4f5ea3e92566a5c25d9a284995796e7616ca08669fc56abe4b4b3d857ab44b912919f420e972be4acd4db2421c49b352e19a97358af12e15b4157b34b607f1e59a1fd5e5b14a669ae961f4cd23e4ee428ecdc66a0e8ed045e9824855e0fb3d64c6417a7f2be7a0feaf8ec8d36b51412d5365046093b171824ea9dea5289291d5aa6c23f413c982f51414490a3cae52e2848ca4a1e682f524aa563aae4f01)))))
(br 129
(br 145
(br 102
(k 8 13 0x5b96d3e24cb716e9f3d9e43594f0f24ec9cf60f24ec9c4ec1c80912b74d8519ac93927949194057a7b12f28e4e284ce2256e9ba09bc808a39f89da4c9f16e9b3c837a6c4f6028c9ed3a41c6707919d3e9b0ce2758e7ba78809ea3d6d63d501a69fa5525e26d6e7909f9d8bd4d99e827d19e6396e09da5a7f7718f4f3d8b7126c71fc4996e671273f0b71ede29d9d8a30de19c7f4fc1c1e59249b1c224810de499e5e21267964add372509fa6cae1367f2027983ad42b8948ae9ee7747338650a19d9ee0e2761d4cb0767854d048095abf13d8e8a58082e8f649ced5af11694d8f554b256e8b)
(k 9 14 0x94956c12328089d30666bd1fa4f60213e64d661a990649e58e30486a02bd378f64f9f42ac37af6024f87964ad4518ce2c60e102a32c4ab4b883cec7b2ac3ca7c9764880c9c24e77072ad7e1ecab17e51827a4cf299638b10b14f676142a33a8bf5eccc5597b411621d4ab3c875102bd51c956f1d0cf3389f0674f95a54602cf838498ff071326799c569927b638418f27d1013cc9456a02589012b48095cf28b5b94d3f51103db1d5a64c64569fa2acb59ec064e0d631d4631c9f28d346396f3b07b26cf251a6441c839ae7625ea12dc58c1d16cf080cbe4e2427b07992cbd8e4949ea2d6eab8ea944f8935085bcec4f96ebd4b8b70b78ca9e1ee0ea116e276949ad3e27d7a973e883a52a12accf156b72525b9569745883cec97aac9708b83b3c609073ca7d6ab90c93f87f0dea39389f1fe0e28c3a95a64a2d6e22c62a5c26e0ebf10725e96305366f06489b60a5e5eab13b23a80a2e0e274ab93b3c4d912275261834b26c3e8eb3b45adc9e22c3f916bf2763387545a5c459826f24e4baac8e86722e8ecf04dcfcc11828b92adcca13b2741c83907a7a4a7f0b19d8a392adcf61572f0cf338fe519832713b4f92f2e52655a5c26cfe4ecb1a6cce07f4993f3b13e37a6c9db3cf228e80a3acf4589b27d8307142378ce19d2e5187312f3b2ac3ea6d822c4b91cc41956a517e5895a648ea9b45ade82f5))
(br 151
(k 9 15 0x1264553e50602cd10145ae421c96668874443ec740fe39c9602cd24a1827d23a2d8ce99aa92519a56c8682f59d8b71154455a87088ab467a850f1d19e33c4c94256a1cb7aa85bab682f506767880a84ad438ad5bb35162033b2024b23b1110199adc5090a3c84ca82f560a7c3c93a0a180c9480d04fe2849d2658e934dafc568c114125a1c934d84399eb9a593b116cd26d3713e2b49f66d2e1a21a24ccf5c9d4868c15ca7c43936ad888cd19e115a5b351d43a2c4dc2d916bf6693e0a53f917076784f1ac8395a8b43cec9d927608b192d4b2233b438792fd3749a6e02b504a50f0d10f1d0b4c356e4350f133d443a3a20256a1d4b1145886a268eda443c9c44d1d43c44475139987aa3a970cdb09bc88a6f7b1eb4bc192c86a3a93a224850d4948ea2351169379326724a496027aa1a79bda4d364045057f270fa5a91635c444b9252d4fe25c6099e669f11623b0143536b718a2bf1d808afc94a8abf1d7a845afd5f4de1a26c5f92e7d045ab4fd9ba9622939db24438b99b91306506588ab50f1d3d59223b55203372265284b8ff3f11254d4488a027906543a2e3a49deac99282bb1ca512ef54c9111fa6491556c4c4555a80a94b912e0f3275348fb04de2e52145bd68223ab911d929134755a475731112e24ec9438755cc34475364f54a1130d0f33d5cc056aab)
(br 142
(br 85
(k 7 10 0x9398e7b12e8f050a14a91e68eb70978fa4e0b73ca94879f93f1625e8b7529e4c3250b1214792764e4b8329e43d8f29b63a649087913b219392e11115b410cac93ca7f4328e59c78a8288ad7479fa3d0eb51722e51e4b8b927a5fd0c90d1c504f1a3c4c548f134921505724843c541449e4a09754b3b5b93f127430b928367a18c93dcec3d856c4593471265be862825495a939d8ad0cb41a3add0e8b)
(k 9 18 0x78d444c9e49d16a1ed929b19244de231e1e1bd36056ad4f1326be87a1d169327e0cf1399841a1d133242f62643bc6d6193474941eebf334d89319249ccc7894164d1c9f899afe2644c89afcea12ef112ec915abf43dad16b704996cfa13a669ecde5a8508b74e932669ede25f8872d4f110e5bafd16cf0b68989f19a930f68730866b3d1619c9f0a3a64b129445b34cecf0652b51622c8e8704c99d9ec706519a2dab516b77889f08b83b3c23a1d6a33466a7c4993645adc223192b516876490713e3d445b356e31d110ce31cf66143b2418ecf116b7898a505299d9e6388b5b9f56215a54942c72d50e2c4a12d452858d5d415ba2d9b1911e19a52b3cce6388f1ecc719d0e3345899a8b5bbc506324458bd3c9625aae42d5729f14190845a6c45ae562b70671165e88b58c1c5051699ade3219c59e66b77886122c80c8592874b88f11f071166725c4c8a893a4f23cfac716a3c8f5908b95899a9f0f2638c73e9325a93d16b47a18b512e5aa4e0e31ca8c1c8399cd631c7d07963992993d8195734327b0745a1c4b88ca7a2d9e526334ad8f7134f6661eaf1052d05eb21087176833d0f1505ea5067ab145ade1e1168116a509749aad64b1164dc4426cfa45932c90e641cf24e84ea644d9f4ce9f0b518e7d2d9161f8bb90e9719a4b93e43c9ca62827d2025461a9909b80ad45050e8b83a4c4384f1fc8b83927286879a89f22c9d88b3c26d3a13a5b17a4ea6cfa26a1c526ad0279f5264dac433d118c8695b5e29d45add7f3b))
(k 9 15 0x2d7131929b19a7a8c93c6268b078c9cf60facd1eac94da7c2664e13221d17478992703ca7b473791741495eaab0789928b1e22c5929b66836cfc568c93ec7c8fc95ea1564d9e49d0f13c9825598450992325367d1ea57d7e16b41d1e321f452ab50d878b10ca3e8e30d648cd21e9d15f998734e68ead78a2e26b70ad7a856b3449d33aa843a0e93142b7a0bd57e24e9f16e27ef549c50c4cf644d2755ab4559160f64ec4e67478c84953ecd08fa7f7751d064cd3ef578b3c3c4c97a9550fa43b261a27a8b1555253d45bc40f2933eab26485cd545ca84c945c36ba2aa64bd4aaa927abc4aa8b7334b98789b3d421e7ecd64c346797a669ea19e5cdd61a20c9743cc97e84994a5b9e44195420c7b66cfcc1308f5334fd1722c4a166c3517199983ecf45285b94b0f07d5887d2859ac98cbf49c9554e526528a115a8b5b820d62fd14230a26cd64bd682304a1324cd030ab49fb3592f520e33d3a4e4c99fbc64b3b0b555901494b59d89296aab10621d9210f9ec844389ea0d9e5bc65162dc56bc416e8b80aac56abac99295d1073d5aced4a2944989d6796e7d28e4388b4956ef108b438569268b5b82d9f59ebf15a928ad15aa545aac92a1a0aba3a1d0633c8756ad40c13e96a2fd173b43845a1b47559255bb262603ca533d466769716e21c50676b74b8a7c3d41465568b21e8087521b3b49880cf43ac3556276794f84fc852767ad57311))))
(br 137
(br 135
(k 9 15 0x9ec849ecc418f434e5171d1172916a4588bab898be494bc60e2e4cd2bc9690a3255e5b1928b53847a0f330fa20e479f6825396c838ce8b6386714e306667b13115b9ca6278c76868b0f645ddc328653590d478c114a671ea5292a4792cfa1f2650ca8f4c94345b1c1855e458ae916f194a3b0743cec22d8e33a0e05ecf53a45c1cde49c459475788b3fc1c2bcf560961225073d4b90fa5c9eac150929262bd788a91eac1132af22d92a73dc8c3c9824e8a124c94a9eb629d411f294ccc5292d50850cb54e2b4891e4a14e9ccf6232fd02670d42a84ce3c93a21aa1609f43d54239a9e760326b73d98d7c56ebf1d10dad9192b6ad14a3e95b569727b24ebf291f2788692e4ea294b994c8c9c9522e4a908390bd4d23f453bd5820f299bf6321ea6914b1978ced16b711e0fe3c983252d44e68e1e27ad1e868b4389928e8b11687638afa2c8e8f113af9529734305b648f5609727b0fe608f557d168f5392511f5091225aa12249d9289d539cc569210a98ebc442b05ea112f10bca75291d5ca2d6eab)
(br 100
(k 8 15 0x45c9b14e7b10e53aac5b8a72dcfa4bca5953114395f4ed9a4bd237a897a1cad8cd1f526b72725299a438a555a9dfa086d7d4e932760c29e9bcbf97a1c294cdb58cd2586743c5ca58712c59a2bea5994ad54865224c51627d7e8a919aad7cade668b08b136bf266a5899505335fced0e10d4ca6c1f52d0fb3f2d8bf99cec66894b365e0b2388ca871f4cd5f833a523ab36468b4994b07e984338fd609f5426b2469b091ce54b1f2cd3c55a8b5b8fd25af511254a5a608f3250f2505fa990e6a721a232a57e89ccbc97cb43c8da8ebc5ea8b55b1c10d30ccd062657e1ec4353d2b4f6f927a96c1e96265331e28b16a9b1710cd55ca790d7d2d869337c9fa31d0778ced2620e21b2993a6c142cd53a2c436963f4a5c364e991e22654e8387ea1a99638991329b93a4e462648f107a594b45a1e2eaf)
(br 86
(k 8 14 0x21e96af31c5ba2c33cc7116b730866ccd62f525e4bc49b361a0ad9bd4663b3cb77a88b13645ca41ee2e63837a6aa30dec76796ef58c81ee4f1708b9fc573dabc83946cf2dc1367d2648b869f2c791a8441ca3678af9d892a2e7f19e8ba8c41d2648c3d64f3552d32af3d88b9ec57a4c9c92f8aa228707521d2699add16bf09d95f074992741d9e12d52d4290c34f94450eb523a16a9b246a096af90a14bcdef50f29684cbd53a739384c9172d116f925a4b6824b516f563aac4ce7631d6e24cb78882827b92a5b4b0a596cce2e126af31e464cc8b264cd126126af31e467d0c79188b5b9571515e0fa9321c3ca94fe4a83cb1d57257c89318eab2dc22cafa38ab6396f1d055d064e20e939327b5796f2307fa58ada967b578296afa39295152dad9ecab9383da8c43844dacde8b99c5deaf1)
(k 9 16 0x1171366f22efd0def506f45dfb191f2b5094add1737bc415ea745c997e83d99e3f533277a96a45ca72dc4cb1de32318e999161fa7aa66464a499a2d6e21d3355c1f5e296933a0b1cb79d8509327b67afc57a2a1f449d369183fb3c87a5ad46393a6683dabcc507ba5c964e8aafdf2504274ab2864f291363d95633667191234e88ba467d2741163f19c7b4ab357e27557217a8ab25288a4e157299088ba227b2de96bf16a1ecab15f29ae8b52862a07b5794363a648b2d643238692f45c4d9bc37a2f190af8bd2c49caf7a8c77ec8c92a9691843cbd1722f4b86ad433c57947172d857a845195e7d08bd2d5e993d87f28c266b75198e579f49195e63a64b54d83347d49b1c9d899a565e88a1d1713a4990d99add16bf1365c9ea16a4ccb49d304e62e51613245bf50d116f563aae72751e28b9171177ac64f199878c5d23578a714657c5c63b3c5eaae63adc578a331d9e5b0f517acd9190e4e62e4fd2d1ea3eb056e0a19497aa721a788a19cc5d5e7ba585f8a5c1d0e13f8396d260fa52e2ef12967ec64f6af0a766923464f13e87d2650e3d42c49d47a0f19678a92856ec79d863c8c5887d246cd518cd548f507d336ab1952add160b77ab1d56832325a8b7788a72de461ed070f19da1c588754eadd7e10e5cbf5562d45bc64f10871ee2e5bafe662dc67837d6d6ef52d445d42142cf998b722e57c835bccdfb191372315b4ce2e2af5b4cd6ebf22e4c4516bf19136adbd56ef15187eaf44662ea120eb50f58bbc44984ccf6a12662ebf20f235787d29ca92748b1ea20cfd8c90d232fd91a844ed2620d6e91bc4096a14382dcec589428b49897bf491c34f14cafc26d42629418ca1a5045093b5725a4ea9c12d42589e28b7aaad8f1d))))
(br 87
(br 61
(k 8 13 0x8b18e93274a5893bd582404ad63a6483a2e2329d6392128ccd53a0c4f9110f5a5c5d0756845d3b4b49e0205b83a64a70f34b0ad4064ea35e8a50a345ab4808809e55a99638a507d838f587838a9d1780a7487a0e22e2ead66bc4869ea29c26cfb279090d07d7ac05460ba41cfb21202a35c88095d2724a51519406670710145906a72969c8f58794b80c5d9aa110124e7ac353214a7914a8e883995ea35a667a28463a2ca593626e4e26e0e639f450a9c56cc18095b3061a99908434fa9b24c8b14e6393645aa480a9486a029390d538a783a859ac915a49d0722d425ec869ea3d53180d2c49e02691fa7a86724ec986a02c122e3f498a3b0163d6d32bf)
(k 9 14 0x12aa51ea93a047aa6499ac641c25cf13360f633584ca54cd2dcec4a9324b87e21a80c9c12e6b878264d64ad0602f5a187aa4278c044b932c9838504a77ac05474b04064e6b14e5b9d8b51925aa9c974593621e93d844a8f21e495334b635cec5aa6cce29c282fd4050f2dcec3d6028784cafc66b258e8ba1822ca78cbf45e8a71922558e8b7ec446496a668992b8cd5385a93257938bf1925fa658f01b58265925a96378a6c3c4f249d7e20c93afc87bc52b3b83a4c254cd41e82418670334c28399927073c8790ce29a548fb3424d334ac1c14c78c1d2a0c29566af424eada18a6518929e29528a5c9e4bd83d2cb64347ea1b4f1925a9e33d3d43e4fda783ea2f11266a5a4f019e9273f63245deb410f2335424f5195a84c9e47d4b8a7c5c5a8fa4cc9e971505ac369e1f4790fa80ad4f19e8b58caf41a9014c53d4369612a3e9073d25a2567a3ed2e8249d331333c96a78d2d7b073582d4cf270cd7e8bd78a66284793362a0cec92641f47980ad64f6b1925a9e24cd4b16b273c68219ab55ec1d369f))
(br 122
(k 9 14 0x10d19f0121ab70a0bf4a08fe53bc6031719214f2d868c915b2183939282c97e8315326f2ac2054e2ac8ba0bf60297282459414b851c7451a0c66b254e083162c945adc8e8b764a5c4b850b350612a5899a8b64a9e1a142a70aececf619e9b4ed6e33c5092a66ced4e8b132a093b53a5e033f21a8b83d86faa9d43dab43dc060e23a80a848313b8092f868cd2c4f68bb254e45c53c34aa8eb0767886a0d1d404b1c5d464ec9b4bc4fa8c474c953c340dea34be8253c040c73b27a676493b28e031706fa590124c60a7e764dc1d2f3313e4855a648519ec306ca3792b4125e3052e51ccc6793e8e992a705b2ad93177e87f19c5884caaca190c74398f653a7c0fe66a85213dab44b8fe1625b0feab5387f3db261a4ec7b2baa4a64255fa2fca38ed042d956a712e1fc97a184e96c6b3382dd2d463345f94b3f946c13dc5e021829da7ccf192a705b58c7d52d3ba094e7f058a7e764da5e0f2722e13d8b9cd6e0994b94e1325b839bc4b89d39ade9619d4312e53a4c8b9411621fd9aa783a7c4b9634b49d3994129cb614e5b1213ea5d82b79d90720e6f14f2fcb1a692130498a7a296835b8b8f1484bf2c45c93a3254ec19dadd1629cb724e142789fc39afe2e304c9254b113acd538fd09d6697e735bd6c4596e13a73539075341e53b173fd2c668675f8c95389d16c5897e8b5b89d0e645afca74a89399cb7116243392da9d820b9aec1c2759a3349564a9cba8da78c5cff3b3d8117410da789ecff170c53c8650f260d04304cb17a1a5c22cb9304f6a707b29c734e84b916b99088b5fadd570f)
(br 102
(br 135
(k 7 10 0x24c6714e8bd0c274e6b71333c8b0c365a404988a79ebc53a7b03fc960e5ba7e20e6f20e9f2dc3f9ecf24f5310de0c707538f70124e14e7b3989f2dc4f64ea72dbc53b4b03ca5d264f893338a731cf60fa971173599c27489359cc4b93a5b5b863a4c2d8a783a7c8b98e0cea1539ed2a50c930b629cb583a7c50879262f18b9ecff3b)
(k 9 14 0x27c1f47f4d9163dab449c799ea4a2b453a565ac91279889726693b267a08b99a4f3118e3264e27cad326673d038b25213c52a22c6f5549ec843fa7af1568c92669598cb60e16138ab62af9272aa8831e29f3267a29d3329699a2e6249ca31333c86741d549f8939bca745ccf390a0c9d3f5389799c742c4da4fd52c91171d67216250cfc25cb150553338e8328f65baa5928b8cbf4538a79685e94f2d4b85ba6c12ead47536a39f8b7106a709b20e5bcee5a3ca5e6622ea122ec91424986b4f936b514233c9f5aa8c64a763262e4757a97938554f68316250c744d8f6ad053ced261f4b10fa9b22498a42953db258e152aaadc29d62465424ab3c6796e2dcbf19eb5a39d45ae7e33c98aa27599c743d84bcfd262c56ead0ce4b94e29e664ed8e29e4eebe9fa9c4ab1cf627ea5aa41f67ab15bb25170d0fe1bcbb9ed4e2f4318ea8b97a6f2769f4b85e9255ba6c25cb54da8cb18b716ecf4d892c667625d3b16e9b3aa2e7e2dca74fc5b94e9d58c9b22a5ea9613f0713a2dade760f24eadd36971073d92624d2e13f64cec9da4d4e58caf8ea9b0598cced6e8b998cf14a4a93a7b141b183da62512329e94f63af8733a8a167a2c22a932d88baf9413a845a859e9b6389d936b522a792743389f274a317a973585e9bcb54d85faf451c5cf6412668b9921bd174b851a6d6a751466487f5088114e7f5a84bc5c2249b5ead421676a73384ac5ca0b3cf229d174e96e4f01))
(br 92
(k 8 14 0x8ec9c2dd46459565a88aa5c4bccc4b4795e897c650726d425587928d6b274f851a9c970a74593b2f52f330f22f4a12d4cf278ec344cd7a14e8bc65420f241d427f28c17b3b99a5d3e4cc99a5c99a2c0f3334b916b1053c6542a38ebf42acbd20f3b4b85bc549b136a31369712a484b74bcee7e20e8e89352d7a2f5364f44f94d0710a3ca42b79da5e66182ab13e55936b51823c9075084f9ac9b0a797aad6a7f16aa313e8b84d99d7a304a09e5569793c041bcb5938509ec45912ab8b9174f88b957212c54e0bd3ca4c42a424a880b14f2ab0bd4999c45d561e53f434b860cecab1572127a19c7322c504d629a5e763051129690c369e7913b3391627b5b1952eb15b8791621fd2b3b12e4a8a11bc9758a2e0f0f)
(k 9 16 0x4046482d582ab80a5c3260e050add47473261a16ea320e112bd3056e9780ccc4467225a90c359216e8b0a350895649f45fa42126bf2adfa78a6602c70fd5ba0e22aa097ab74b8bf33c4057a9723e67add46146b716e97050a8d6e2f52f0d0ad17aa35b828cea2057ab74bc06662b4a11012430d3f5427d22c4861a10a45afca30e64cc9e485e27980a658f1d05563b197ea0e27cad3043dc74c986825d2a5f946bd808ad2631111d8cbf48ec1c28c895e8bf28e3b01a0931192f11626088150992fd0c15f897d1d4219c79305930d1923067625d7a67c0464a228aa02284c13261af93e901434679830719e8683a9bccf80a8c474578391d2b4398f2c9868a312f8e96b2f9e4c180b1d324bca315b151925f8ce4c43cb265e51c345f84fc84bf3389912eab06b27c9333af65e0fabd51c045e8794984047f3cd04bd4fc1d6b2723a1745b9e45ba6c4647ea554e5bcee0223264bf456c1c9d93b3c56f01998cf1068e88ebc602b75182d60e80b3c2d53e3e55a1ec8bbe49ebf59214eab16acf1fa9ec5e027f13e6796aa393893898a029e93f3b22c3167aab1ee2e1165acee0e7f1123f8ab458559fc55a2d8aa70e6358509ac739d890963310f33b4588915a4ecf28b55ade1e1273cc4478c1c14255c65fb1d1197e8794ec8ea4e1e2959d9ee0ec90b7458c90892655a7912578a54f61ec9ea4a791fa9555c3c43ca34869a142957ea7a1e450a2a78a2c3c4f29b242ab8e83c9eccf09d5387ea3a9e9e682ab93c058ea5)))))))))))
(br 95
(br 125
(br 77
(br 128
(k 8 13 0x877ec651b10397a568dc450b09dcccce5392e7bc8c858a32a72b3de2228e2a54cc72a71109f1bc9328d4f2f8d83f4ce5392e63ccc22ca69cebe63c6c09d2569b5f8dbde4731099c6424d4f1b97863cce1614612e7b99897cc636a704aa9cf6c73de46cd18e8a863c344598222c46b04c625c873cc56664cc19d6faaa9c91b1e36ff0989f293183190c16489fc0d0f0d97849c6c60a37152d6438f93c9830d7f84c97a9c9bc9aa7a17a66d253d8a9c419c7f8699ac917a2ae7a9aa764727)
(br 100
(k 7 12 0x89a17311310abc4e62919e33d8da07110899793d91a224bd2389889305238cbf49382ad4d98a4a9d33636f91233047f8671fec150b1e6608b1cd4e63cc453a46cd8da061f297a467f0ff9893b2adf246c6791a443f87f4ca6631c7319c7f20b064f0d)
(br 79
(k 6 9 0x4bc3fe5f0d2467fc542627f9cd4f1b40c2364bd1b60a9ce625e435ff33232244c1869199cc8c6090d91c0ccf2721a48c9ccc622f7)
(k 9 14 0x1270e691bf449ccd9792791c64988c73dce646491ca47bcc50a0a3316687b8b5284cf4d18e8793c341fb31639230e64350b317bc444588b33842cff33a858e1426f3fc63c2d471518e4e83dc8c7b87b63c2c4bbfd4642cf94544bbfc465fef14456a123939fc8b19e9191148e62f725d623dc919fe9710e9390d7b9647f9137ca2a86a0455a1691915435fec750822d0f1507f22d0e33d577bc35721f28ab04509f23362a99182509313c4f94c899132c115f4fd8ea18ac2c226625ca2244c6343498be54222691b1d274cd82226f926315063aaf1398c3532ff1727f8a9c6c284c18accc8cc8e9a1333e9334ab0498a1a495313c52a991eea1859ec319473fd115c9131353fe666340d428733ce47b8fd45498c458e33c8899a445fea31623fd427b4b83fe36459231f2ff51a9c19aa3859567fb1cf72c8639ef2318e7b8f766c2c7c851af63288bfccf2b1fe1ef293fe261ef318595518f0b11b5388dbfcab639631ec932ae4f137c849cbccf037c9e6224e5bdef31aac8c399266781566d26672f791c4dfa1ec919f2ab33c893fc818bd57dee78c941eca75192d25abd4b8a78d87b236ab6382c4ae256bf13095a3abf237bcc43dd7a15c9199ef717a979692325e25cf791af47baac89b3dfab9888ab1fe0dea385863aad133110b33cfa3699a58c8918e715ec94339162ad8ea11032048b469fa42ccf6685340c8da06ab3687f99c975eae62a2f497a464cdfeb917a55855d1e6224e7631dfe5924629cc73de269393349dfe28c33ccd27156c73de8e4524e3dd265b14e13333af64e49c0ff1b63c8d5763045666a3339334b8ab1234cdfea3638899eca37bc2e1a91))))
(br 102
(k 9 14 0x10d3a923808714cad4404c6455194059e119919197fcac4ee467fc0425646c93d87f9933343a9c04d4cc2e2633c9957cfd9187b21691c548ba46fd95867c54679fa8690b8aa1c99a4645e267b4884ccde438f73148c21a7b91bf592087859157fccc67c0c678f731d0231cf7379333dcf72380a844650b45cf9379171153e626236f9919bc4b51b7ca1a14e2aff4c915277330f17bc4d1722a29e368990d14f1599bfc9c8a6c567e22a8ca02c79987fa9e367bc8cf62370113f99a07194348dbe48594328280ccdff1543ab44644094798c347cc3c4fe5f015a91b1237e91b7c93f22c67c6e2a1f3714be1a911fa8ca1a43c43c6df2c90f71173f3d89fa5c8b9792f24f233fe3701539253f5154348ac3c48e1ac907b9ed2fbb9234bcdf0150913494226e3190aba5d0343c91c9cc65dd2742c93c8c1174d8ca4b3b9fc049786d25d0b9f88da9d2726693a5e460fea12370167c347fa16504da285419ac544551345a1e1e24310db5a265b93838d5636f956a4c89880c9c8ca265364e890ea5ea1a97127868ad89be65e13b272368985095b1546431cbea7c069a7b0bd44d4e122bd26480a754d938869d486a44ad17a2569b01639be46454b5be42b4a4c063723086a04ea568818098ca7a263c52d44eae4b64e202fd8d9ee2e2c627f158991333d1c0ea6353e5e4b6ee9745c40496a669f9ec998991d68e9f9bcbe1326f89b1e1607ba6c644893349e470d133919330f71ba6c043c55a2c727868a4c351b80be421a5ca043d93231a867211618d26a15681eee313489230c73380c55fea3)
(br 92
(br 81
(k 8 14 0x27e42e8aad23648deebd0ff2da172d0919fea3a2f493a917408304ea48d2449964246929f0ff45eda813e88924488922595687d214811632fa457b150999edfe49cf722aa6c5c339317bd1cea28f233047b92e9312945d827b24e7baad220f69490b45c37c8ea291247115689745c6088124c4498347a48a69545469a793066727262f74fc3491a2e14d256727b3385ea4c25d2791a2e7b22e1bdeeab4886b0f2951224bd2398a227d13591a2e88a253efd1564fc4fe6b231ff155e90b48cffa685e91ba6cbca6c8d0b3feea49c10b635e94fa6c8d0b0758689729e9a4c5155ebfe6701)
(k 9 15 0x40d3e27d1a48d5b5f21648c43a2e9733e6a21d1727ca7a691153448e67355690f40c998f791d34db011337f86f18e2e2164cdfe8d1f50e246cf3fd0f4052e45c89c8c1ec8098e66ff53899d1cb1c5c4686d12f33a7c8c2c26399bfd3e45ca7a27230874bc2c29e3699bfd5b152364bc7bd1c5890f98cd497a0511a192f10f0b1033b9988725e445299db3e0628e8745c7bc2e2619e971133da9c97ccc53c6d039184b8694bd4eabccdff0d2068986344e2e3dc7b91891a267b25e88a1d4e43c915888da1e7bd0ca3a5f3340c29c9799a062bb457bc8d3efd12d4a4428e73117b15878ff0ad8a9c456d364e22c87a37152068db3c4590f8aac41fc488ff3f46c8b8aab50e21497a1e48ccf8d9cc7ea2a19e7fc6e9210e89bf43d99f0d1ff1599a2d4e4351142c7e94d80c8c86a228921a88b3dee0be38a7c8087d4f87d1c55a5325221b3367891c9c85c3d7a7b1338c93b0af03888406668b2672d20256cfe1b2f4ba4cad86d6795b4383f50d2e95a36a4480a154e28e8ba4498c344c535b1c041b68f1520258d232312faca8e2026d43646c19394754c9ac5d118786d08696692234db27139a4a2280a1a234db1b3f9154452344c4e6268aa1c4452f24d2315a97c4d4e445238bc6c36c3d1648c878181b6632310f46e522631b91bf496a628587322d6b94c341fc44a2e264c467a627139c45eeab))
(br 127
(k 9 15 0x5acb45a9e49d14e4e96a3e55a89880a84f31b0809e62a4645565a3cc364e9715a8a834b049128448ab489bc4284ad898266df3991c558e1f245ca77889aab62b4318e53c4c5398e27c912b62a2bea731e032315a80a2a4391353a4e36021eaaa70f64390ac78dc040b53ad1c53b26620d2c791c341f56a14da4a350d1f5423a9474f8a721aa148843ad429c8746a1aa180821d8e530635392e638388f3351650f4556c56668b1193062a98880ccc99a7e461199589d80a0429ac14c61a51480b062b33318c72874d1313061a143713062a1830d28a60c569b3314d5092a56a9cf62742764e8dd34a70f297498abc5d1346c2f43da069b191318dc44286c61327527ea260891d44c12273199c34898a1264672262653331b06721334598c319e55a1e53f153e8c129af12aa62be4788bd8ca2221b5f21a78d341f5f23061a999c99c2666217a2553b3178a2217af18c93126625b314cce61a752b4266c64e8c527a998d8bd275e212f18f4d91c345398f1b99c04d21314f62e4f62685be41e62f010892b4c5969318dc443d98231e465ac7924763938932268b9ec566aab1c8c1ed8e4bc2e5b0d1475e886a7a790a7498f713b892346e8a315314348698a9f1571de267b60c5522a3)
(br 137
(k 9 14 0x8a9f30f19256a1e730cf3e515569fc1f29d93a1e43c78962ad15a878ad8da06593f93f0f9509547c9e49d0ff1b63aaca08b17e94742de214e3c55b113d82c52a50ce478c3c275e286b266215b4709fa86723c4a11433956c2e2a09d2b68f254545091556b1c97c6c143319dc3df28b0a16495a63a2e45c339ee8ba84324fd7ba2ea73d8a7078be5029d0cea10f17ca2a3e622ad13a3e54227e7cce4f153b250e274459117b89d9cad47cc3c9c9e23f49d5085b2468b58b243e5e23de222072f46cf73f8f94e8f111b94a7697a9cf71f28aa1d16ad498949330b06f0dec7858f78b82662b0b48c7ba4c609ee2d93f4cc78bde167ba39d48b8de45c9f8f17bc2cf6285111f2f149ab5467d0c73de4619cc7858fd3c5033e5152627ccec889f23e531788ad8ac2d0e1e2950fd435ee1750e8ba8442cce3c5ee43a2ead3d87ea1a45a1c8199e7721af707f46cf73287f22c86bdcfab110333cee3e4cf4389f91267c44f17bab48792f459ee8da9d261ee49c0c45542454f9568609f36325f1b40e1a7f0f13e53a6083e54f5f33e3626af987a061830d3c41ec4eb3d2a2cc45ee7315a8b8afc6d4e28a733f43250b9cc3436bc5ee81a2c8da8e439031f31b37885a2248d0b7cce5153c51627f0d3c5153e48a9f28728e8b29851d163c9834327625b3188d5ce6c755893927a394e3f5ef230f94552963c2c9384c97afd7b860aae93d1c869fa78bde2e19d1710a4b4854e62278bde167b0a749df23de468588ad5c4ec9c435325ecfc7ea1a78bde8e9310b8b88ad1d0b638890f66f7baad4691)
(k 8 12 0x5ac2f602183618a841266359d61a3f5014ec8c1827ca762e09d78c5c7cc36d63f515404358eb0d1f280a76469f2468b9ec4bd171fa86a2b4721ac91353dc9a9e4a4bf62f633991b4042370d37b1c86901436927f06d7e836bf6028a91b3261a739186b0f7918f78b9bc9186f1ae2e9d51886b0480a1b2381aac2a331869438a85b28d151515ad432d9470d7c8f91f30d9d8fd113013e43f8ad4b836902286073f2d9930d978fd405150e68dc364693))))))
(br 129
(br 69
(br 127
(k 9 13 0x27626b1b2333bad90d2422bf2186b05159988eccc8cced9e46499a16869fb23222869197eb04488c67ec566e670d64561649846d34752648c9372831b8aa4ccfab9dc978679b92f4e4444cf376091d67a1c56982534cf18267c4419a5c9234156c5686282f529a7e8ad88a32891194850b7ab043d546464f54eb3cb2464465fa5126685949464db151418a831927418c9194aca0a331d88a244453a85a66c12222c63a8cb3cfa242144910eab1aec8c85c54c12869db3c4855191890ab5398a9212c59e3249f22a9160cce1ab71ea5c84ac64f523a485eaad1fa888852063ab9aa8568ad5cc545b8b17a885c44f156881505731da19154448cad442e42465217890b24e22ad05c95b159999e2ab1185adcfa4551d1ea8ca3a8a88eccdfa675084f65e9da7c91a4c9db3c56a3a5c91d44ccc24288ab44cb265e338a1ddd6b5bc2e1a97)
(br 122
(k 9 13 0x20f430f73a86d25d0f3f20e434504fa86a1e7f2910e5b864a1c436ae9f2dd2e2b29f1414f94156a4cb7838a0adc174c943941193574f8328e293282f75ba5c4f85696250d0526163415bc1e3b3b0ad438f15056e4748ed352e25c872422e50f3360901474b5ab45055599a7cb724a78865246aa27d01226ada0a4e0f2f0931226f11d4a52287568915b92f21c92add2e13a36c943261a1b69b1960c2c405424e501858336829f19b01909338c84c8b25c9433921691043dae5e495419da7e520b2f1264b92c453e1625d072de777f3f63acf1253b93d4956e4951d24b017b8558fc7ba0e6f1ee83b3c1f6764dadc9e1014c98267a8c498de3351d67a847baac5ca4ab7328678d76711b9ba0e5bc3428b02ae8cf9fc741565bd9e7a4f436d549fd263a2dcf79ac04475ee4ec3eb3d6f390a19290799ca52215627ccf3719e97a5c51bdc1f50f475621bd5a2526f1ee9f23acf50c1c06d9da44569cc219ee9b2c89319258bdccf3eade8323)
(br 102
(k 8 12 0x192f74fa248e8f14753f0704750d3fc1d15438ad14d3ba251549cbc8ca02404918690d12719448a7cdc56a1e2b0b15a5093e2b499a849f8384fcec378a14fc75ef2311d5689dc06464047d27c23a9d966029d04ecb32978ab60e29a9da7b1d3f519405122e458e82ad246859367d8a85ca048a89b918899dc044d9124ee0e8a89b4ee469186adc3ea1a43a0e435ee4347ba7d6a53d4623a44a756e22a6722a910ce7b8acca52383a7c3dd271d216919070ba87978873dc8ea4b079dc0542cf)
(k 9 15 0x33c7704f9562ac9f9dc06460fb25404a167bdc55411e7741276a12c52627a4cc8d3b4f8a167c1c58886c1c62c56524351528686a2556274b11495461a6d1e2a0992899d8591f59eb70f785891bdcad9ef074f889102589227d1930d5ba6c8ca028690b10d48adcee1945a9f497a845bcf4858adadc452e25f3d28343285018a96b50d2f0b128526282ad284ba435225049188cee0e13a589f50d3f59e8722a7b85895524aa0aaa4f577ae9f55b110ea3c511568ad285232f83860a2b2f142568ad23a56c4677074388a982873dd563f50d1e286c74788f18e93b1f4f713b3e98b5b88a242327d588466227d4e888a458a05994a447b9210b35d49c455b0707d56a3a97c548c98a1f4fd43666c15bc4c2b6422b6162dcb3cf6462dc9f33c48d3e7d12333cb24f8aaa7d1a4ac9115d9199e9f3e93525c89a8b3f29ea2c8d5b5f0b255d4b574913ea262347d282ada2c1e224bd23107ae8872de668d2724a6564f9f424e5e85a461627d5bab497c4c2ac93978ab9184455a878586d2ce50a345651195a727d67d3e2a2031544c8cca45b99e19f4fafc4483a9f237e8cf0ab608938a8ab67cbc3a95667c8c809155688748c2c4a56e3065f1316e33cb716f0143c67a0e9f1ee5baaeda41c99adcaab3c9e16ec141c8cb3eae1b4c148c88a530748cee1a48491d0435c044d69ea094f50ebb112028896248c343dd072529da5d262bef725d074f9562c491a7cab1ee284ee2852e93678abaaaa8c342cc04524faa192386894a5ccfaad756f7f10b4bc4b95d0b34183ced261270720e97a5d0e20f2311283ced3e0da44cec1c501112912c6775d1134994344cc6918b19dd056e16f1516f235591c25d074f90e558589f55510f335b8ab67bf63ab9))))
(br 85
(k 7 13 0xa13045550188a4467943131014f5125689fc0448ccfaaab5222031b2dc4dc8c46e931533d431d050c9d9e14279122c13de46f521a31622454cf89844a7427512870da14286a16c73de4667a463a2746099ea17a8cf1823dd231330c94809425661a07f50b1e3a23b0118ead24e7b91512723638c756c35220919ba4f1b0ee504da8d9fc93a8c36bdc1e49d939eecf21646ca391b05ea99)
(br 77
(k 9 15 0x11d7aac42dd22588cd4ac34608f528ece182f55b9193d48cc743c8bd518bd489234e983559995324a41cc17aac46087ac8deea3358b728c94a2a2de4683a447a9fec11465895f4a5222f4c9448cd4ac961a1e44351d3a9231fa86c1e52912328e8679192383a743fd2f12323939eac10c146902a30f54687b8cf236688acbc8a982ff2aa7aa6b237ed0444d1d86831cbd0b48d3a3249f66c95426f1159291d809ea0cab111d4064e3d51d85867224c17fa8e1a22a28e1b591467e89f86bd43f94621c9f42c748e885648854fb3542991254352249c7abdc8e9eb0b11210d4c99d824bbfd464650d24e7b8cf230ff86a4b150da3f90e193254365e192674f90d49492a82f591c1c21b3b648f591a162766721dfec15887ab244c8992bbfc6091d7f9928722a48d2f13c5783a4c28cea42c8ea1a4e582ff1fb2333886b0491c1d9263146274978e89764a043dd0739915091ac886ca52f4ed930724e839ef2333a7d4211da4bf448a228ecf42d86d3392e6088525cc12b9271912e19d3f919237b91960bd4535fe3067a292a17e9138c891242a88c960bfc4a583134761b3313a649224bc0c927a74f7839831189848af464c363a1928ea8489a7e94a45eb255b9f48887917292a32630e25cd563a4f8b920e2256f192c878c7424de227c27deebd88c947fa23193e89f09f66c5478c75420c14298c7911183838c74cd1eeb99198224c17b078e8f766c8c4ee4610e3ab72cd5427c4b912b78e88766a86020751e63248e4248e231d18291c0497a4641e769f2226090b3fe7241cc13dd3e246cd80d2e1ab5)
(br 81
(k 9 15 0x115172971412d466a65131b11d23b273584d583278d933115305727a9ae5e9f05ed04998d8379d424cfa37af449a6424e6b378f74fa763a25d5146c7bcac1f4b535a7d7231c2026b8dc9d9a3dc971324893ec124a1229f4c89924a9f60c6deb231159984b8967d2d45a9131b8e84997c8ea259a7a8afa2497a52c189adc8881667e7b8f14ecac3e93292c6e3a444914ac4bcfab7222f78994153c80a5647501252284898ea6af18dc9c475018da56b76687bc8c90a465bd2deacf22a13e8925c455224fb04d667812d261f49935a5c4dcd7231337eb049396ecf95863d047e9ea8aa642d49944a4c3f5199382cad56ecf8dbfc4948693f80a64be2d5720f14056e4ca4a5f668679832523a4dd439297dea19e9719e78bdc4b982204f767bd45eae4cda782a2bd3c9829723a54467c84c18683eb062b331063b92eb522a7a9214e51d86a65ff0b)
(k 9 17 0x1ccc725cb520e3998e14d2e792467fa74489553146b4e8915684bbd486a45624fc485ea8095586bdc17a86bdd222b5ea2b467a859b253089d214b1058bd63a8c8ad88d043dd5a4e98e58c943c9412b5ee1072467e7bab4b26387f21a6d5892c7b93a4298e1b5626b3e88399e7f25c7a8f786d843f93a4b9437bcd47a8244ca971b61ab121a3e9070fa977a89731e3a66a853220f0d18c67a0e88887809e421cb98389e2e52e434a12267d1078eae4b73f1fe9d08396e3a47491c059a13f1103ed060f1d5cbdd6b3b18e13b118396e18f074565e1074ec459e2527ea2a15a4e9f6231315a33d423dcb12aaa08f778ab43b98e67a843f682b73e878ab5331d4888890a4a4cf222bd4b9f425e5e25e7625d073dd9eb55c85aa24939eecf48c9b98f2f15a112ad5a8fab766856c75190b767c4425cfa4cbf5ff2b2328e8b13c82862a8710e9d9feb721a7abdc455fec71ea2b5723ea5e662dc5ec8c14d2e870b10c2a14bbd43dd5a48d1550b364a3dc971553c6868722a86bfcaa9e250b34065246528ed0d2f4bbd532044c457a974544489d98c8aa1d2eb924278850cfe02cd08c9e49e4bbfd6b0b11122319449272f4c7918a110eb131e2a49cf767848ab4439224a4cf66a842e4e63f51d4546d588899727f22a9156894d24c713e6392afd509f6822449d2521e2489f50d378913d66aad11d44c91bd4ea42d0e10c37a6a5f94856c4c9d3349aa459ea111d4391522a91c352248deab1928434da27a44899fc7acd43d4fe63a847a90d36ac5324fc569434115a50d548c8cfaabfc33d152d867d54e6cd19e568731e53eb908e95b418a856b3e222250778c4d6b1b)))))
(br 85
(br 137
(br 134
(k 9 13 0x12145448e1e8aa4c5bc2cf7272428b98aac44bd8e31c90d5d3f16f0f498b731e16122c118291a2ab1a382de77313e5ef5d0cf9096220cc96081fe728ebdca38ea8e992c74d94724c91923a39d4c95787b85320d8ead24e7b8f724cc942d8e6548a643f82aa2aa11e4c163830a54a14581e46d4cb1d3612630592991f298a5428f233a992a15790f14787a1c30464a16892b516b708949a8e85a2ac749c0ca4abe4c11e86f1f24490b9ca2caa36a5af748c94a583249160d2e5a15a165227f25acf9384e5223243da45834b2a66499f2d7bc5c8da1e7b8348da9b112509cd8e1728d0ad88a24992c448e3aa13f8591ea992245c90f0f112c9608c10c94767e4ed4787a1c1626d8795ab94588b23645c5418ec9418852b4e6891ee49d3945636454952b48d45be42c86391545a0cca1155d49485174e6c11823e6364551631c8b589b522a7)
(br 98
(k 7 10 0x36a9c3e54e3e64e879cc7c8a7879fc7c9113f456992f99f8f987a2c7c86d1431515af921ec14582855af992b1c789f2509113e52a1b4c108d7cbdc8a8f14a91d50b1d16274953c4fd1064e5112c992f98babc1eea1a085f142af90894a72a111a4e92714e7356c85f214242a2c41a6582f5)
(k 9 15 0x29e2464a7115e648fd3e5229503a992ae9c438a451655c2be47274c8458f731c8b36a454ef508b3a836bd457516fd48ae446df2255ee0f73f3dc56bc45b8b1505ee27582f512118e7ba455af94587b304f108da455af9539642c98e29c45dfa4ea2d22053a832333d22fd11629c8b48be52a3c46487892a38a74bd48be64a4548a91d44423a8b85cfd1548bc4539161e33d14e8a8a745d413c67a5948be55a21e14e8ba2d22fd5c878a7464a5463a4433e42789213c55e2b5473264f170b787856c8471245f21fa91214aaa5a9d60a2c1de7278894a5a71938579d4913248e997ad0c11d1b532474789f26d25abd488bd3e47cbc53b2538893a1e731fcc70c94e846d3a8323a7c964c9539329b2367b89d1b496af64a0daf78b878a741ce1e7b9b43693ac75385056efd0f18eb24325f224b4b57473888352ba7ccf4a378a75169144867bdc4e9178589d1ec6d7bbc42bd7a24492bc53af90a33a92251cf7459320b145a454efd4a89691a8ebdc8eaae24d6e7b88b2470f0651b5169153bf5733110e5b94626525579256388911796cc42b617152aa0ea2ecc6ba4c6431d78853c3c4c95f272422b490c74f6f713ac10ad2664e15a8e9bc997bb3dea504116f591ce43de468ecc4318c16391625ac18b87b09648992894563b49045c749621f473dd2210b4164cd43d8911227b91a55fa1d457c3c539169121ef525664891122a79a90f7a8289bc379d4c992a744888b64848ce6aa15e9922ca798bf44591555445c95222430f24b1b133277aab5f2a1)))
(br 145
(br 122
(k 9 14 0x10d48adc26afd80c5c9c886d1e9620296d2e2eaf0a7a2d6e29e7f04ed5602304a1245fa929554369e73538c927b011225689164931809cc2ce9d8e73d80a162f1b099085a084f3aa2c7b3b83997213d228b5b848aba4f0373fa142824da39214c6b6738b84893c1a516850a2509222144c5558da444e52128a74827353c3c9889914d4f50a214951b442cec9b538a69b64b1b808af26c244ada593128673258582bcf65bcc45795b39d0442a762dce6a727a57662992c6578a139c961e2bc1ec57cf44e9432580d2c9882e6bb019da142549d8089d146913592550981989ce2ef7050bde020c55093a8513a3698a18b0157a344e99e2626d7b94657a543f8f7398733dc7b8d71b28cde51c6b262f729a462e4f5312ba4d94148c048d8a1c5cc67f21e8687f1ae2eaf22e2461a274fd1215255d329431d80a8d3210b0106397a367f0954e9011429f4290d4bd1b489cd4f27)
(br 92
(k 8 11 0x11b23a36c9c0e71d88bdc4e5151155791d87d1cee11d80a1b3f2622ca1b0f5b9554c41b6762163b0110f98a3afd7ba2c4350116386a027f8d8a3c3425546a582c9fc6b8dc055e2442be8e246c70d11b1fcda2549157c064e4d53d14298d349ebf49494d5766222c73a8c361e4ecaecc435a629ec049ebf5ef170bd4750a475fa202851fa86a464e1b42aa368587890c041b446964f70f23a2b46d4761a1366d80c6cfe4050d11d8088586cfc4c4b786a3b0f4580e70f36cc48ea63110e62f50a5547ecc4da2365b9cc858ec05eea7)
(k 9 14 0x4062a8b03989e8b5b8733f459d5f39c354f1b0988b286a2d6e0e70d53c3c27f158081cea30f86b1c13301428fd20250d052539bdc45d314f5f214e4ccc4a17e96b0c7378e6164fe554a13886b1cd3aa745c3c9ee3f4299c429a762e14c978fd8d8aa94d3a73538531ad33678087f32432a64a786c9c929325b84ec050d06d2f49d80a1a7ecc42161a989fd4e2647c899244c12742763a592364453b3180a1aa793812b4198bf412aa79891d92c4453942244852aa92a74992863a01656e9daea9d410da4ec9663017b84a93b31036c04fd988c924419602b19018dcc48d96b93c761a992023f45e8da7e93a1b6370198839a8e1648da4265809933124e8dc761aa763a6c23b1514258d1cee284809215761a611f2285fa8091da0ce4245422863b156384ab1480a3a4e5faa118a475435d7b88aa0243d1586d1c9ca2b370489b49d476020c2952849186a2ac7262274bd13b3113a50c7602274bd2aa9588bde4a1430f262fd11d50c547b8a19389d16baea9a6d3f6623dc50c5450c9e3b011371dc474cac7aea2a1473ad764f0d4c90d06b8091162a1a691f214e0286a4428469469324a9012850d48c9c6294212ac57e892a84889fac57bd1449eb651e1a43d3949d35808f913b017bcc62eaf)))
(br 133
(k 8 13 0x10d48adc7b8b7b1a2a930f7578f77a972a323a869ea4557223b1122a934389121e245e2f52e56f43056c46862868715a86adc4c5e28ab1ca1c3d222727b898d0e1f1d7a86292a50a8ca390d3c443e628ec558f4357d74808499473f868f71268eb1d3628c86b248095d4561a935791b1313bc3c8ea528dbddea990a1aa68aa0ca1c3cf716e9a9eea3488f13243e460c369678a0c98aa64d531a1c3c9893148bdc8d9ee17c4b59e9178a8dea3dca78c112da4a3b15b1a8d7220cb189164c6c909e28a9151312ebc66a3d50d64d0c52e2a3dd4b083608a12462b639aa8d5f170456a68eb1c33d118ebdd362849d24431d22a32367b94f8793ca189598943397a8f710d6491b50d064049151d2c509221f2934cce44358244493325f224486d0c46ca34aa0e626113248c555f25)
(k 9 16 0x24d152023de1a912bc1271d808a350e224bc67c461ab925224e7624e5ef51424c5012b4a1488499ef5f578b7222f75c8911faa12020a31ce92fd405431d12714293d4c2f6022244fa85277ed8d220fdb18cf2dea6734dcc4aaa622f46d24f1d80ae4df410379271d8089fce424ccb27868f720286b1d361f280a1a9357851c9cf723a948a3b5cc4c109e93be5ea990fd117115c87ca1b53101435364344e901434db31455231d18254e620de63d3df2f5419013d426301435367a8595ca147a880b3d728b09fc34fd4499e434fd234ad7c931404f5064cfe3a49df30d36a45262629b33d0d10d4d9eaf947486c4421af57c8b9889341b58267a1a4c4cf8e8c133e2225456bd5f3552222ddf27aca47e8aac34fd4457210a48b0426a9136be5ea1ea9d2e4509ec888c9869317ea25150fd48b3e3b790892566224efd488892849883f5435f8a99e918e9734139a9c0daf10730c735a4cdb011625086d4fd22404cf938cf39c363a4d5531273b5ac5089d98836cc61a9b142a98919a92664abc54d3af57cc94172a733d163255e3f5014344e9431d1827ca62f515b33d224050d5c885234917aadc5e57286a631123a2855e28448be5ea98b247c9ea32602404b93d4d6101adc74525fac14547abe5422dd353266219e60a633512a4d5394c522c986d8c7c8c91e61a325ea1eb3521a7ab25fb4339886a024062a9108d628d6192f9305317babc21ac13e6964c498a7a86b050a1324ecc5e2f541898bdc809facf0be4c50d378509bc7c9ad3b27059888f79aabc1638aa447ea24d6404fe7bae4939e2405313d87ba4501609277cbd54717))))
(br 133
(br 81
(br 139
(k 7 11 0x17a80bc43de9e1824b86312e2a8112d8aadec6b92024e50108ecc5e31ba785f1fc96a5ec6cd1ee46cf7a79334d52d4c47c8f14b59f6d1e2969940de5bcc5e296a46c6f5182316427883d96ef19989687d7c87d98bc5ef1302b62a8d9a8f9305023e4f1098bc5ee27292c4e9747091406962333321b2d0c3392ca043dde22b501a5cd4f6af)
(br 153
(k 9 13 0x11326cff202465139c8ff44cc225ac117b198a913789ec4d9393c5157f8f526c3062aff37cdc5c99a678632f8751eccf0fa814d91d121678c70d0f2304b6498c7377fa5c51e6219f55898aaa1420536978e84e49137cc4216aa9c9ec97272c1091206aa8e8a11ec919cb3dea44c256629b12e23b4f3d91d67bd5e2f702668e7b1bd9a182f517a37b36c64c440c750117a48982475314c9ed362f460a04931474fe2a6f8987d2049309921a7aa44adaf8c1314a6ab4bd21a99a39ed5e53496a3a5ecc498bd44e6aa91c04099aac869a918bd25a99988911ec48a65830d18a18339474bd98857ce4918687b56c55fec70c180a1a21aff304fa22480a74c14d8894059a20260851869d572335312e4c54044498af12e244c9b94c35222032305ac34a1b8c543e972c110d405fe668755cd347f90d66b3d021373126248b344d9231d25267c4c9ca3a535313a9214c4a13059eff1fe8e9316693118230bfcb92aacda6c047f99a5352998848c74cd67bc4b20cd409230d31429a98985fe1859b01202b912348949293718aa325c46945519989f57ab7)
(br 146
(k 7 10 0x4bbdc5b8915e8c73dd320bd4bbde3a9b16e4558e2442f5557cce5ef1315a57e722bec7182b78d8970ca968634d49520543397bbd43da5a9b8931224c9ed8e26523304afa8ef90f5918a39ee626092b4dc3ea5a5ed1df2617b94b4dc488bd40932c78aabc2050d4844095a48c5501a592d15f15638264de67cdc246bec717a8eade36cd)
(k 9 18 0x12e754754d12e608c116f3f3dc342db39272bd19b0d29a16652f503daf50b1d5bc6c284672456e4dcb24a48dd249fcc423663115e87519c46d3f30692b91830d15e9fa271940c543d99ef10cf4c6aa4c63a4a498a3b3786931142489031d123297a890a52989ec8e9eacf78bdc3b89d3048eae4cd04c5365cd3602305ea86a3a66c6c2327d60875475722458b150912628966bc56e26267d5467ce48e9ea8514d3d99ef17b8a68899dceb4727f370c1418f5434c545462bc52221acd1eac1122c59fadc86856bfd138a84e9424a522f922526334f53fc4884ad43554c34556abcf6c71114c6be4c4949ede24d850911569841ed5af15787b33deaf7aea2c9b866cc5014358e0fb3112acd23b01226136899ed9a12f4b7fc364223a4a51d48e72f57b91d23b01044b347d63cc4475eef57883361a25dea4c62b3f077418f50ef0d4887fc86034b2621123ecc5e28a8898617f9d41fe899965a918687fc86023c48aa84c54050d2263ac72465790d898f18e92314278c75eaf7ae91d12f0d46c8e98a86897a590d315319bc548e91b9888dc760246deaf123a1431d7a91d23af578bde9e990989fe4fd9a18d5f37338b911589b348dbfcaf3b8474c681046531406ef3f25b349b15596bfd2e23286841d2cfaff1e2475313c4b222478964ea5ea6c3c5121e2898c88927ea5a061a19e8122441a3b3f80b356e4853121a18e629b13178abc25e3a86ae5eeb5))))
(br 77
(br 153
(k 9 14 0xcd162609f43e99b1915e48883a2cb2b92265c8339228b4689722667244fa2459a8ea8441d16142c749819e72637f896c1c3a9324598e5ec4e8e16abd16a971193a91d94a2d6f31089116591f43e8b72cad632224379265bad6625353133c3fcce4c60f2b116910f667a32466631d50bc41e24ba74cdaa84f3368e2344a52ecd64828e6493ccd83abc4299caaa3a64a5e4624448933313044bae419e6e4b87d63a86721624b5350cd37ca4cf48d5498d1c3d97257543390f125d62509721ed9f1d7bbd41725ba2e460ce5bc8d075a88d26eb90b74ba0eb516aa6a462d60f553586693a5eadc498bd25ea6b51162655e5aa3406f2dd168da69372dc978e897116b7aaae66219cb70f121512c725ca9a74378f6cd10745a3543010f64c83d9f433a65422249924d6a4743e98250ca42463a98af56e2f448a62992d4409821f4bd48adc6a262b704f1ff153360eaf0ff4387d3d87d2d494af4c15ba5ea625c8b0751227d638673dd16a1031c1c304c66714251d827b3e88398c31cf7609ed32af0b228e51989396093180ad51a214455625ba2c5556e3a858942b78ea5d9e0f6cd2141fe8719a8aadd167516e2dd2f0104a4a6f737a45730d)
(k 9 14 0x3394b3dabc58e622531386bdc15548af56e24def1b0a699f314356e25c3367e8a8cd45636b791886adc5bbde262c4b1adc20286c1d1a1ee83a3542454f75893f1eaf75bc8c509621f49fcc50d5bc4eba8b0f51230d8d8f519f0d7b91346c33bdc2730d3349ca7f1d3192624c22c6798a3b230673ac4ebac7508c741c8d8f621a98b1cf741cc7231ea1f66219d0750a1b130f14560e4c54f8da4d5e9902f4c186add069184b9ec6725a58d478ac1d5e48d0d485394542665a44e2aa1638c9404f52bcb731c48e622dcaf86a0c6796e2475f63ce498c545b942cd8d92323a368b74e99b31106263394892e2c452ccfa4a45ea51c9715d41d2e227d16eb19260c15bd2e270d2467c83199ed267a85ef25086a62aaadd0680889c1c8aa1c4c50d89adc3384397b3141c0d2bd98add0691a5e7e091cdcc6b199c55531419153c52707579152f507066a62bd33adc57a4c9295511d839f3012c880b361a41cb72648710e1a56ebd05eadea73f0f1369f35598a0e3612e2259b3124a18e6311095a4e62f1131898cd4c5064fd318ec35eeb5))
(br 87
(k 8 14 0x22cf512d3261a7a9e3317b88731cf718e4c5eef53690d1552d9f471099328fa38c743eb2456886994714c8815a9773e8ad2e4dc2e4fa38925434c52b4da870b5ad8712b68a971629989192932c78ad0c7c8da3e53f4550e3d494933311317a9b42cbe5ee0d62564a255326d63c6c2f6663e87d4c9330c538a2c4ed314feee7d1434c50d32857388fa994b94d4c498bd45e95b250f54c4e20b35556a2c9d97a3d50d2442cab4bd2c6527d1ea0cb2d86a65ee0f54050d30ccc334e3250649e29112199a36527d262329154950d3ea658e7b0f1488a1a1aaa9855a454869198a9f48c9ea809194c47fc861a61998ad1224ba2a7d10d5892b25b472623e68b554057a43488d555a61928ad121aac047ba5af52423d65a31e62f14543e8693295d4ac35325550d1f46b0fa430fab12023e501309214c62a46531789656b07)
(br 90
(k 7 11 0x3f97a329b4890a19f87f22e6315286224a11f4659f8891f4652630f88a5c1f4a12b50e998f9262f17bc4c214f1aa88aa1a7d21e661a47d4bbfc508a1568ad9989fab636879313c498be5ee2353543c7c9e212e62f7043d0c98a3286a032f0d2b725cfd2ecd20e4555a21ca1a025698d2eb9)
(k 9 16 0x4316f631239b96f1b08610e1e972627c83aa525e9fe1a4a5eaf716e2e4589850e2aa9ca44cd131488ad4c59af103ea74915095a475314a562f57b8ad15af517a56ae47d4b83fe1a4388aa459a611fe24626359f4164c93e898bd49dc35224e50d43ac58f3321e639ee43cf74b82f55a4e93948bdc4e5f28a91558b1e2621e7f0615887f24542f70c29c92d7c962c706199a1e2c43ea85ee977a87d0fe7b87d4bab4438fe4b898a47297b91563a859b2519a438c93e8c51c47d489074cc5cc3cc71073e5ee638448f6f731d0725c5b3b20e7b8c93e864b1c86bdd9a40572630fa0c2c966972226c719a78bdd232928699a1e8da0e4e4f17c85d0432ece62a4052e8750878bd4508da4e5153c4fb1d08ebd6ba9c87d8a88ebd5e2591e24347d7ab245561a27f0d3c4989ea4561b293e972915889d93394984789fe41cb74cc20ef1a287ef7899f430888c75e21e28ac743c5ef1394a448c93f4ce7218d2e44c50d0d94a334f8aae4948a69298aadc9799889a52770965ca5c4a4ee4ec8eb79f850ca494c34f9226f17bb343e59a41cf9788b94b848942cd111969e250c744b5199fc4c8cae62a8756a2c3f92e4343f92f1d438970f24bb1cfa07b3f92f0f0f64b87b25deac9668f710e8d850bd4869f2cd226f17b9fc509e213f41e1a61454f148836c550e46c184ee43cfc7c9e250a1af766a2c86a2a78a4213f3de1acd13394a4a96bd6c23fc388dacd1eef59aa5d5a0faa123a56bc4898c77f879555230d0ad99a361ee1e17c7b3c5ee4cd0f4bbd56299)))))
(br 81
(br 137
(br 103
(k 8 14 0x7529c3eadcaf96f1b060a367d2854e11b306627d2856f1503354f3144816f314e898add82593e92745c2664e8b9d498b352afd1153e99a26c3ecae4e4e44699a912b44e4fab72c7278d8929d44c8a192a44495113eab450c5c107250731ed2241cc4fa50ade960cd90cfc3e89c9f4cd4895a2be7d5bc6eaaf918293888d548895a8ea9c8eade360a130666b729d370d0fa5094e8b8b722f334fc9c8a1aac9cf62449fadc86a9d36f515a1ed2a508451f288893a72f9a096c7ea3a4291d272f92f311aa9ecfa5551d7a8990ea7d0fa98a1a509bd36f7)
(br 91
(k 8 15 0x15b4fcf725f331262e49d284c553a667bcac3da2a3dd131d126284c53d4ff3de824bc8aa4c86d1cf745860a1b2f22aff999d414b44bf51553926998f14555b1fe86ccc16a853c6b6f78e9153347c9337e964830de409163343e98afd0889ed23a3c348a3f450be6c63c43ea4af90fb114ea44a222d2b0b945c54315163e9eb5b13f7ed1c8e90d454c17fccc51e2228298a14f18ebdceb5f1423061a0a3d2cfaf94e88dbe5eb291e24ad4e4b4f1ad8a718a284c57ea1b47a586330443662435827b998853d4789ea911827ccac8b7bc5cab8f97b83ea145c98a46c42bdcfa91229310fa62c544c4faf9b193abd)
(k 9 14 0x264bd9f89b538245ea999388a8fd4359a8b6387aa2c39a6dee265211fa436434b21a7a8754343fbd533270af9f895a3b3f49c8a2b51d15e3e99a56be6424fd277aa9c12afd4c8c51f57a2b4bd3e49898afd228c52b450abe7d2664210a8ea6442abb5f7abdcf7231fa7b878a65114484fe3afd262f73d90d8a8265ef6b0914c9213c478bde528b0f79487d335323dd4118a3dcfaf15ecadf221a8945418f1baabe65e252a70cd454ea48b1c5690a9cbdc0754cbd64e2b45095b213d5ee7b1fa264bd3e54e638a2a42275219cbe5ef2b91a4c22cf7918538789f5ef2b22df22b62b69699a2c49ca77c8504faf93c5ef2b3187ed1ca714f271823061b33145788a726a4d583477e94756e4e3050d999143e99a56c848ebd47c91dada5a28af923b31788938379f6ba5118a98bc4508f13ea148a1e27d474ad909eaf73dc5c11d8ac6d2609b318f14549cb04f73333893099306424c4c124275266967b1214ccf60c1456667b3a84c666fd3c5154c99e8e3047ca4c8a91599af422df28a89cbe515304961128698e66225269963818b3d90935485834b0631ede260cce2e3f521031ccd1bafa2e2970d4c87b4584ca2451cce7b50cc44b4afa595f458bd8dc544acc64c8673db0422f394865663935454bd12b2b4f75f8dbe54eff)))
(br 127
(k 9 16 0x3f6628aa467d3a8406463eadcc7a697a31cb724e1f56e639d4182b7b7d36821dc3d4fd989239e8fd3e51540683274c87ca2b491159e85e93d2cd4e633908eae3494f5018a92d7c8225e23798e0e2e6b0378fd1e4b34da0aae2242cae47d2f41f4eb412aab55b8cd22515202334ea455014cd058e932023d66215a629ed3178901525315c62a315310f140478bf49e7b1324891a7a9723f5153c4fa5088a9e237989be2e28523304164bd42cc4628bd98bc4628b93167a30571a4a6315060d55164089ec5c60972668cd30d34b24557b015b931304534bd9c850c8d9b0110126c558f331327e833d4d6b0e63392c931422cc0449a3afda68a1102b714d469321f57a4092c48a4e2a24448a049960856d04a2a9298dac95bf45a88d288468fb394c88d1f57b557c9494f4335f35527a304a1204bd8c9494c5f27ace4a0a42ad1325e8a31d17a4c96e264de264bd1b840944990a2bdaac06462654d0d2952b460859474ad8a8c14545098a56bc69a4d03c4c1284b34d958a18ebf4f6a72929e9018c9019883e96a731223ebc49ab36aa1024c8a11649537878a544aa64cf411554c4de5553133ad64e4749122a90ab4474b24895b3d16b1bcc4508918f1b5aa63798c062e40450c64a6cc53d0ce1f4d6398dc3c67a8c95a4d3f42b42da46de25519122a12b44699b01c389523280b3480a864f555388ebc47c9e28e9fa23afd3ecc44acfb1914e3ea623c6aa8ca84989422f4cd2631d0815e96b3d2cc056ecf)
(br 103
(k 8 12 0x2b4a14951522e9891792be43e6c6525123c52afd2aa29e92789324444cc8e6f010592f6031d1fa3f6aa50a1a49486a9c2850d91a66024452b15348d331f45b92748cdf637ea445e8b797a222849514ebd26647019883ebf49928480a1abd8ea6c989713e45927c27c5998a3a8946424e9bcc522957e9534bc40c5c9b8992064e8ba7c50ab44c91250c761a0e65b85940ad424ce6a726e2d6aa28b3155682f914f5ba6e93848902b74dcaac9c832326224481102a1a48a6cc5e3171422f45948c7602cd)
(br 139
(k 8 13 0x53c4c60286d8ca485b2469d809422029917af19885396c96a466b86c9c8a9824557ab9262475fa24f2380848cc50d2b5017cb348089ea92a6c06464058229666d8c8095a40533277cbd46697249e0248c93be5ea55c3e53a3e5ea4047cbd6b7273587ad8e662e4b19e2f521a7e8a4bc5234e91d5c923305eb277ba7c98a2a2033147486a027bd3c183497ed8d722e4f912298c3486a622148d2c68935c059a58c6b3dc80c8c0dec6f9296c17aadc40572988fd8e81fdfab93369e26280d6c5cd364e404a6888cad1d2284091b01909644761b35578f12b51d2660af2cc8e7a98c05ea7b)
(k 9 14 0x157172304e6f721a809ea0f17e9f44ca25158ea23271727a85c99b013d6b645666504b556e4e2c67719a3361a31c4cc9dfa8919a283275cc547a87729d2731d9af949cbcb3a9e2627a8a78ed9c4750153d3ca7c9c7e07ace51d4d8f54748e8fd5ea715e4359a8eb1c8e9eaf7af866be4f51f24c45ed55fa18f6386894bf5ea9124e7aab449cc7868bd7ec743dcc729e9a334b95e82765f272bcf54cc0526272a7272f727217b018a89cbdd371d0bd9b8812f54e474fd405eeb90999b92929e4da654e4c43a933017bbd47e9f223afd1325ec344a97b01538b1c345ec058ecd1ea86a0240480d069221b4d21a2d54180af63a3d448c34204954d8957ac0533273785c9ea2027e9ad9b370d67ea223e501a096a19a7a9ad3327202314999393949d724c4c107ba6933017abdd3f23182091c053a5a94491a227513b292c90d091a9cb52cc047d5e8fd4050d4a43eaf421a755a9420fa229ed7a9b8e9234c49992f48e9e0f63b0d2c6535292f69e25729122bd998a74563afd123a68758e8a0a443da157b015c84bd293e4fa448915cbf448c5ac74ea2457b0d131b596a1665e436460515396455502b9a692f0594dc8cf95ec059a3e48e90d40525919d48eca5eab7)))))
(br 134
(k 8 13 0x14e63c8c63a4e21c29d5e7b9ec4445c4a23acc5297bade97471f2276a39828b3dd6e2dcc72bdfe2622dd8267cec53cbc63bfe5b3947446d265b8b1978b7444f631c48c9e463dc7b90e5ba5f1b7c91b1fc5087d3f90af7678ff1eeb70c74399e1ea8b1eaf75ba0c7b9337f91b08a94ccc92a52f75ba4583550339827d6391658863982ff578272c199a2d6e11a12332a0532af1128b1f244a444587faaa651feaa9f67221e4e236b739b054ec9)
(br 80
(k 8 11 0x95cbd232631d0af31e7231caf22d1a968af31d1b8ebfc11691978b78e92d2631d7fbc42648b46894c1ccf22d3a24e7bc8ccf668814855d3e8a08b74edef0709cd6def2333e3af50ff998c62828725e19c97d2682633e8649fe8745898c8c32493978c722dff4922a608c1aa9397a86598cd532fd0af4c8f7458338eab512b3a92264c953a1fc8b0eaaa83f9d662997e8af3dc7b98c24cfe39b1c7ba8e1ee639c99c24d8e911258d8f54964e7eb24faf9)
(br 152
(k 9 14 0x3343f95e992c47c9e29d25abd928b75a9c46693a264da1fd7a13af964853af418d3a60bdc2751d324c6274f19d8ea8b5b92b4e45b8f7ae97b1d5aa24458b7276669168d3385ba2cea4cca71155ba2d22b915e2674733a4e3f4b11feaf8398e4ec1bc75a0a4b2333dee3fc911e224e8db35f2c953a548d9ee1d4b93f8ff998ff21ca395f4ed417b89d3f666b74582f5fe6796e9d17a4693b5525e22dfe1ee8d8885e99f5548dfab917a3c53a27592222bd324c1328c110e46c9dbdd6e9d1f2bd9ea245e85ebfde22f48733dfa555413c5f295538932dcf717a78bfc498f75bbe56a590b24952a5e85bc762a1932f788952f55d18e57bc42d63a6391628e7557c55fe4bc0e678abcea21d16ff24e2bd332333c21d16b77e8c728a33682789391ceab1b0979ce36b7093c8c92a82aad1d2646d4b18ef17fabc57833ade3621e4eb57c8889f33b0931ed39476ba264b57c95d2ba997ec8ccf09cd7622274b57caddee7d)
(k 8 13 0x1cd4e5ac1c53bdc22294a9cb583bc42dd1621cbd33d4efd1393c478a42cd5396af90ff21cb7458c746c6499a8ec1c4760e2be466099efd5396b190a7304cf7b8cf3049199f3919e45c45fab90b1a088728e283237badd16f507fc5497a46fd0cf8d8cf7bc444bd223de5664be67a11d7bc4483a5ef11063a9152361cdee51489e264be64a48c7bd1c39a46c90cda09fe91c843c65e132f791ce4a09024e5414896278c75ea07eccd6e8b1928892b16f397fc6c29c9dc1d2641ca77fabc5e90e4ecbd7fb1e32253073f48d95e7bc4433dee57be4938730e2931227b296b733dee25f077886796f1b01cd6e915e96af716af17cc9433cf17f87fbc45b916b13042dcc139b3dfb191024c992253233e4cf48919608f9127a09274cc8c99a72ff578489831b12948982f75b89787591c9cf158bd6aa7d)))))))))
(br 103
(br 125
(br 92
(k 9 14 0x11109314f23889238cbf448cf358853c8cf366c5454c8ad8cc633466c042996297aac254f28094597a6e4645488a1b2f1018c880bfe2acd498569624ac7b13129a2c9894991a6d9b157988ca2a9b1177ea2a7313129b2b8abce969713b79859de6870ad4dac4568871ec9b09ba49e5e6cd8a81e562ad86858a7c4a96251d0ef30f34b94714729d644d9475b632f3439195889109b438b394d2ef366c544a8ea0978cac53f0d45ccc142568fd3cd532f1e67fb34ce2ae2e22c9c9e68095a931e63fa6d0e07ecbea273079c650e58a2c04dcbe02933992b3f50d464919197fc0516cd53c6c10d979154d59a21b2944626933388685aab6222b6529343901058c8dfb1945456a4697c345e88b2b84fa2cdb114bc0c535262629b9194d2ae2e09b49cc50148d2944c94a465251355c5dfa136bd0794a92612a794dab4288f23289da627344d564984bd1baaa4491c0536fd226048d55371336cb622202ab10120a4c4989893d015593e892263985ac4526ad088c6d2699894ab53989a6e1af7)
(br 102
(k 8 12 0x48a1a435f291a6c7ea2a86a3224c45438c351963a0c63839c8c2ae71224e6938dc054ebd1e624b0126a40503154351941833ce48ca2b2b2ef010971fe2af34991b237010e234a0c2862a86846e46671fe838c81c6473f1fe49a471b80a2d4eb51e60f222d8f150ef0d4650631c8aa1a20e328b538fd04fde6a14b8f348cff1504ba0e9e9c91b91c649189722cf741c3536b109fa6a7fa5e2a12386871434f91b62a970a0cfc8ccd62a14f2386838923157cb1d0611936a5c4cd2e8d9ef0d2728aa32808a0c552d46df246e46c74d810e631de1aa11ee8dc0526ad)
(k 9 15 0x46e46953dc51e6646c7ebde46a90a78d98e25c4b9bd2a48deec1032a554e3cca94b89563af4919e614748e670d11146506fd21a3ccfb1545899a4679bf44cceb0d4b891a36fd435eeb111b35901439ee3f4a103f8e69b29e366b053c6ce64ccfd4ba5442d114a95623691c4536f76087ea5c7ebdc3ccfe4ba6c106799f62a7ea2d6226c91a2c8aa229110b48d36254f755c044652a58bcd8e1257bc5cfd041a2e7e2c44f95a79a5e66106b18198f1912e638b13dcc74d89fa067ba0c818973dd0341b044d89155b1d2a40c39b1d5b1104aa5d031234dbdd83019da940c12d5e6568cea78d8ad0875088788ad4a3aae0603da0d825ea6c16c3ead526152bd4dab4569562a4c12f488ab5370d024662b14dbf5ee0fd2767a8cac424a911b50e868a1245f21e4186aab0a4622ad1f27995a3ce322b5113e522a706d256222b446d2a46d5b111125095af948aac55888c6d524184d636f9157114889fa37151474d62a4d636f911e23e5a4fc9cd3e371156a6d8f130a72d48c87d8a93386ac51620cf313f52d06ad21a8a8834ce7a20211ead88a322b62a833ce96bd0f34cd2ac1232868a1106ad8aac52e202455e643a6c5a8ad4044ab048890eb539880ad42d67a79ac516a78d9151194550d58888cb443c555a0ce79c4c48ac54e8312a4643cd4315435628b088a668dab4f2111969398d91543666ad439114351b4a81c5115694c284f94455b1b89a6d8eff)))
(br 85
(br 92
(k 9 13 0x474953f48a94f0d05b94e9f0b0917e94f16a45cbe020a758c74908f24ac042c54e80a3b0d9f91715ab585a5c45dfa2d45888539a9e1a484954fc4b8e62d46d35b0418449ad4fe5052e79809172d429d0d568ea7389c9c48e2e12689c3445d273187749c056a036c064eb505d1b5218088586a9c7e9238092386c5ce6474368798ec04fd09340458c74ee5b94f0d45c6c5aa2e0b2369cc938e88e9161531d2b56a93889fa0ad49ad61a1ce164449e8a92dc8b8e8a69b45ba371d80d04476620d62cc7602b514d4f53180c5e461b496bd43991e8dc74122735b91f1708e95a932828f88ad626f70792c63a1631d508b18691d4363212a592027aa347a9b42c8a19088f7b8772228f58c768210d474f221b4f47642475118992143486c451dab9dc2b49f88835cbc79808479e44f91ec190c9c22c86b065e90a5c90a3a47427cd647cf62286bdd6b03)
(k 9 14 0x7ca02a129c7ca02ad053b04ad80c8c919fa49622494a178c0c42c51a83033dc4960624a5d1463ccac8d87981d3e02c75090b13228cb1a0c0c1467b8f3232373763c055b1d2366389294ec74a853be54218f0b081a5ac711ef79288f8b94f1108a63be55b131011314894eb7398538fd23b012028ec3532c7498c723af72661624ab7080cc50d53c6c0e699809632721a4050d4c88ec34f21014cc3440637314ab1c88a02263014c814d3b11404888a180c764af79183049121aad5bc6c0b250a74b13064a4cbdc4e92a275121830d5382b5f27ec7c7ca8458d1d91c3532c789a6c50a222551342c858b53f626f740d06085cb6229521631d038aa85220f740d6e1658e891ee24b0b1330363a863a28263c0c7b92e07f4892d3dd132529d8f115687eb0422ca38ecfc3f5154863ac712a4da762b49b8ebdc4854e4a95a3dd432718e28cc790c2c638639ac4ed1d2cc854e10a4858f1d50836c9d2a24ec756c6c24a4cb1e3a4a941142a0932c756c0e02a520243453b064e143177b82dde2a3056a964ac713216ef18b92d9282dd372591bde16304b715a0913c93aad51917264a760c9c48962609422865a2b4a11432d8b9323048eac682f70ada0a5a4b44b55a47543413780e69196cbd4ec7898c12748ebc45bc8c0b148954639e55b41122305428b15a60a6606f5))
(br 121
(br 90
(k 8 12 0xa33fe5a8e88ed2452d1396c654a22749227193e8459952b41d9aa12560a143a8e1624c49a8636ad0cd286362569ea0f4b2c23369e9ea0f410fa2166b2869e7fc6516b911b498454faa124223687a0ab54622644eab2166be49da16458a78d84ae4e21e369322c9585e9025563aa78da8dfe1264b89745c7458e4e22e36a752895c9c8390e4bc0c21ce64f4cf1b23625e878a95d9086b1347d9e91b40e3a8b5c8409428b087818ad28636930839f91545a5c46d122831d2574910e8b1644ae2a8150a8d9b01)
(k 9 14 0x45ae4136c131e6226ca722d72fd04fc0d16f513614e9b14eff5199a24e51a6d8229c4f60e53a2d730124222d62116b12b4b98189b206b97e84dab447d361fe819ac7d45ae62a29c9b12753b049392b4ee7e3c936ad14e4fd0345ae602254f50f5858cd8aab65a9714e28d5a14eff0a751a6d7a266a31161bc8751a6d8229cc10a73e86721ca713f0335a2d7214ea31ea116a751a06b111326ef5519362c47aa8d4ec108b5882769658bfc1f562f553840dea8f13a7d56b1d0614a4d4a57a9fead24e1ae9627536bd12522ca721dea29dfe29c8b5287ea2d36b10a09f5ea116fd529270fa14a95204bd7eccd361023ec9c9da02a50b123e817ebd49da4e1f696ff53b0445823d16ff2a280c9c23c7d45c0e8222cb39164c5370b11622cc14dbf666b94bc64519154650e6687fa1d1333421cfa56d03464dea356845b349b040a8c8b3ec6483a168c9134664e474639170714713908a323a8b0a33e87d275171981bd562040e9ea53fe9b011319684585d53cb522235361fe89d25193e91326c465217fa2d4b15049e4731464fa40c7d2066f232a74e8a724f072670b44e5af56089329c1f527030a78e99a29e028aa5c4859a8e840d9b2146c81c760229e7d2071d3362a10f150ff8a9f51d8ca2d72a1))
(br 129
(k 9 14 0x9092b7b8f546ab41f52eb912b6687d5b87d5ca84335425b97a44c7a89743a26b73355a0f24b9f573191425e91d5bbc48d83ec462611b89c448dc85fe484a088dd051301668a0c6c504fb1322a8ca1aff119404fa0b33b20e7b92f2b46e3aa52562d9ee24e7b96e36cd5082b50e83c6d192568d91b12f0f31da0c1cf72dd7c9703f9e60e4b9117bc8d72b51e23fc80b3466c644051966bc57a0d6f50ff3e8fd528c70faa0a5deb19608ff3d4488e6939ea2430d7fa5c7f8294cd30ccca8830bd4f28dd0525638870fac70697a94a9758c64859414462611b43c45fe10f1b66ad55a16f1d21aff10d4058ecd1825bbd48e8c1041cce16304be6f7a86f11d438c2b16688da34505ea7fa26b710d205eab11fec13ec640639ef2b7a9f40fa679588dc963acd588913fcf55bbc415285a1e3a45519435fe2330b0de2b50143c6d9ab550a8c12f195288cbfc8cbd5620f14663aa511d8ca1aff041e57257888710e3ea7e32cd0cd9591948d3e1f4a19742ac6451921959fea0c8e3af51fe7ab04809191e28c9763a4650d7f84560e9f24648d3bbf93ba5c059ab55090d2944054ab720e7ba7c1631d404a7a7cd64061a9722a8088dae99a237013d5078e87741e1aa107d1ad3e47433b3486a3a1f59a9f508b14ac0cf4f1b5631d29f01053a7aae9f4bc6416443c06be41c80bde4621c48d9b0721a88a3af74f8870f729a7c868fa36a3b014bad5728b)
(br 81
(br 133
(k 9 15 0x12510d4056e434609ee96c94205824c5015e9f52f2308ab044192ebd3e91d0fa839282f662b74ac9c92e25d825e9313356e8313925d631d99c641f4475eef5588808890ca9198a2d6e2367b9f57af121a8c87fcb5e2202869ea26cff27295a2e99bd65a9712e8091312ef59cc6582102cd3fc80c8c7f99b190997f92d4d59af15ea544ad193788cc4c3ea3a86bfc464f19c9153c63a4b9ee9b26e13737868869f63219495a9f2929f1d0fb1978b3495a3a9192b476324748ec8dee2ab3304dcce5729475e2f558863c55012471322a4b5324550d99bfc4ac91ce666495174cc9996bd5822444663a475223c48bcb5ea61099c663a45492a9f1d48913475367a9bca4a3a12e664ccf523313409f56e1ee4553940c4c41a32232837fa3a8706f8b82050757338813fd2e20d0ecd5aa8431dea2368a9bd9a7f9252865a1010fb1d5ea5cf721a2864ac79184b8c750c945088720c669ea9758ccd178c84851143c4c2a50eff0a943b356aad)
(k 9 14 0x434304378cd3eadca74d95a26cbd4cc047e8cd8085bc04952b480a9dff1911d44a022241659b014d87d0f73ea6d62066c65fe7d08510e8d2a22d9f5fe1648d66c041ff313e89191a3fd02a709a990918e9fe454f729e467d80a6c2032b4f4de405314d86745c80a9dfe3f48cbfc4f4de22e6f9bc059a955ebc486895cc495c65fe2250d8e8214b2449231bc8ca569e96cfaff11a21d12cd8090d22280bfc43843c0512cd56ad440523639015b856c35010a4b05f280a464e0635a89ba1c9b5bc04a795a2dd234dc363a06f91c743dab41bc8ea1c37a5e91a056b016691d23a6526c8e9373118e5aab42458298aaa5a8b556be48e895a3b555a96ef11e218256d345bc76470115a27256c554d3e92b40443ab59b197fa847b982434f55390d1317ea1a505eab71fa86b05365683abf4f51eaad0a0b1cb712d5e93aa7a58638b73354f4b14e2dcfa9b7e866ac4c17aa0e323046693656c3456c41ce441d2d6e296ff45d82f51365686396e9b86927256f727ea583ebdcd64dadc4cb05eb231393e83ece54e29666a4eb12dc1f6561f672c17ac65424c48dc6412792cacfaf9434868a98e852c9d95be50d3e90d66a844387d95814254a1df341485118dab56b13))
(k 8 13 0xc114116f317ebdc2b61ac70fe2b430466a74ad8396e8363c646090d23b078d857682266425bc8dee16c8348c1e55a9963a8431cc1564792c44b98ecd1ea86a3af799830506b72b420d6e56c947aa622b61b3318e4591392866a2cf92250d16ef799a865a2969722c63a37250b101bd628366add162b58e16e2dceb392422dd9b2b10d668b17aab4435631d4bcce322dc0ee83ae486a024059ab7459ee63a344c8b92c45c96307459072ddee3353322c1fd5a9963a84999ee4cd5a16280a2c569f65e0ea41a2ca585265eb3bd5ef2511d86ccd6e979188e919669010598e9229d2022669198b3516b707ac8d162848ebd5ee41cb725c475420b32b475eaf799ac5e30b))))))
(br 99
(br 125
(br 127
(k 9 13 0x236a719a2c54f1507b22a8fa328754919435155890d23e96c443490e1ed9b190cd96c555a3cc7caf433856be63617a451c4a179c4c489158dac44b49fc54ce4050d2769fa47193d8f90a227a895ec0636cd53a0c898a5324f3538f32952a0f350c542862b0d58913038b3636f9066cf6370125b0d03da4489a943c68687968a521e371114a668613363619d1348de31916218d4d1d450a8299202f3668286033322614e673943c555a8b17a2024d49fcb6224451b7ca1a4450d21a88be67aad3c84444e49b154650d41aa44051543666ad4391925a2f5071114d48d5a3c51b5ec044b6464c53999c352a3244c93312a8ca1a50ce4c943aa4bd2228ca1a91821e5af15291b7c84c9fc5e93d4c9c428a1e2aad89a6c9ea32868a39230d12e49d3f4cd0f015e83197b191390fa7b48c34a694a5e933016082648d98a24a68c620d7a1f5e7190b14186348c34435320de85204464de16cc67d5ec054e17b11464a688c9bd7b011325e89960c352a4647ccb4799194b48cb350f1510f0d0cd8aa1ab11e64e5f28683ec5480c3532c15094d3e433a5a6094108da4b05e71503db043da475148c348a8919a885a465a2f47595c44a693a2672349e1a4341f69b150d21a45148cd57b01628398ef15122222789f27925d4a43450be4f144478c651a6314d42e2a4cd0b4b9f242d4a6f2228ca1a8a8f93c48dc4488a7499a5a8ac2ee279919083308f24fd3346ca30122a8cbc69a7b01e58b0d4664e08ab1622232aad1de32d858f91398dc050d1223e8912daa7944a63c4a11468a2c50134c566615f52e3651e5b152724449aa73013494727244d2ca6f98fa1d5aa3)
(br 102
(k 8 13 0xce8d853e36ad45886a3210d1980af458a843e92a32a02106518ca9ca68eaad5191913b012a410d466aa7113186b25529b119959154344da771941858c35196489b49e02a71453990121a8a9c5454d9012324fe034d21a7522a86a669e2654d29aa39384fd2db0871a8c3676ad3dc8c8a85293b21e6719454bbac7232320f1368a2999cc4d5a404f110e58a843d9133792d4645894315232f143ab54627264c3464c648721a8c91978a02bd2723c4f9455323c501528f9195154388a9cca322a8cccc808f1a2c8cf6ad4dc2c2a66280858cc5011024383e90e46d02a322d63155094d1165b055495521746d9aa1c8da5a5062af914124ef98ac055af3)
(br 137
(k 9 15 0x27a2a6333113356be41e2a50fef956a2c418fd435925e8a53e55a9b11649d3951c5098a4aa6448af44e97aad51c8c648a158848ce45152d52c44f914a27e91a4458555ae92aa596bc4589431433943c555a10e75112911e24894a4a4de29478be445a5a465399fc550ead518913244e62aa9122bd22291809936d865a94a32f1528f17c83f95c7893950a1e2aad4dc2c568712b47d538a114aa7142b11622850ead45823582c52b4524813ea845095a26a8d2958a3f1422858a569bca394b4fe16628a3ca5414d55a875192351c8c89cd1ca198ac4608a2c6646106b198a9c226621031558a1c98946a57e88919460a8c60a8444a7a4554a494929dc891833d3ea9c49e6a928a31228b8aab5f2f3111505194a95a2748b23679a326d286621e68d0a2ad28e56a1628ea9c64568be5579a862a2b44d662a08ad2862af328e14d1b28e7f114486f4d4f111b9cc4479992a110b3782aa866a64a22ad7c91148d472624e92351ca68da0c9186d8a93f46df2ad27e3e4f24e8fd1e48527582304f98db2536182305ee91a6c60a5a4e97a4b49d2f64a25a78993119ea2492a4698844cf5e2951f20ca8d8aa84444ca0bac9448a79b488a252a30442df2650c991a168950923236c92af474dc349182c66d92c8de23c48da5a54e4a6d13fa19472388a2a1e26f24e9ca7e4e63641445f2ad488f91424aa444467a7eb244a98a2332d135a4bf542f321649d157c88b28c734b51b40e22465151474ed163e4f24edef250da4652b2d78ab54aab)
(k 9 13 0x9d22a254ad29d6b15a5094f61869bc870a38084c58243a8e2af31e6588f322a86a8d42053dad1b91c352a454f910f7ca2af31510a3b0ab21fea24186c8d5aab1191930d445521f30d569470ad244c98684b93abd80a54a693aa3065808736488dbf49d3255240451dfaa97b888a1b47101165834d17a9d51cc64621a7b90ea921a0914692e7b6089140480d2d7aa38590328e1230d3c446cd20db1bacc052b2315242d1148c29e471b4a820e228dd4c9687b4ea37239e82a6371122251e0209d80d7e37237bcc5569b162324f74d895518b10dea312a519ee9b858870e691bdca32162870f25aa1c2ce642d46222f74b51b91a555646d1543cb1162a112346c53c73224d70f7ea55e612a3144ac043e4dead5190115aa30fd80a55572327a28428662a4a9d0f7e93d8094d2c4a31565087f56a1e2a2b495284a2a932315651d1c254db4d8cbce4e10388a332b222ad23225536c922278a3214594bc44a8c7114655a0ad78a54252ad78bdd370b11956878a3240e22ad4da1c5098a568f94644495a62c467a2168cbc43f4b1c3c1ed3185cb4e681c452a21ef11031cd2a629031cd5b117baac96860cf61e113317e858a9c52d628b8cbce76a5))))
(br 85
(br 83
(k 9 14 0x10d3e48093b112c986a2b1d0f74189112a6d49a6c49e02405ee49d3ba19012031521526a5091878f94186d0da911232708952a1526f5039a5602254b1868c940424f1b86ac42b622214f15451b80bde3a4043053256c344f43dc95318885910a4c9254ecc602f704e91b2764b31808c9193312461a954d9190c52864f010ad7c89d23a5d80c842361ecc5fa1168dbf47ec9e029507b4ee1e193318882ca6e023f4568ad16537110e64dc063af752c8c8084c6368ea32fd2424c54f8d84aa33633252106f1acb29d93c044aa430f528274304a139896fd978c13f64f1919252d275283692c8549dfb1b12e4f5314294b39821662952c69e2424f5f23f49d50490d1e624193c3deaf31e2509354ed41325f213a50912f3112c960886a14950a0a231b41a24476624761a9924620e229d0f5246f14450d368f17cab42265a4eb2455c9aa231b4188927592c14d87113b9898291c44224ad8e9237bbc44b582f525e888c926e628a82774b88b25120e264ca422593116093f22d2d11549ed6c191c3487a462370f42853e1e53d930d192f5368a13d51a4e8a0c6c78bdc8d9055af948892c8ca1c748e95a224ad649294756b78bdc50829c8e1e2928928592fd0898784ea2592484c956be424652505213c63a244359428522ed624527216364b44b523273c65ef51ea474a4bf43d4e72d50887be442bf6623151925af56088e98247542f590bcd4b13)
(br 76
(k 9 14 0x10145453d6b91c342a32386ac480a1a15191c356248def1d22a1047bc7df208258c8e1b1312344d1d3ba563f428e468ac74ca28c39bcd1a42c7ebcc23f3d27a28e57317e839c3e1a1fb3180c8c869234c6026d4aabc42e5a7e91b40d3d3f602123484858fd91cc51d3bc3c4b62a12b317ebcc0f29d9392f3dc1e647218ec058a3cc9d92b3ce6232626fd2027e880a361e6074f0e72b90839cad4f8987312b44c7a777bc75422370120290c0c8190b7ccec809019092340def1d08aa8541143217c91f0f2a178c4d5aa524e1037bc063a23a64a24952468a9237cab626246fd23a2369508dc74a0bf4ee9ebde47010f17b92b0b0fd3e475325123f52b139890142c8ec0c7e8fd48e3a791f27e88dbf66240c7ea37238ebdc8a83f8f2ad7c8831d44ad1da0d241d6628ed54a4b25fb135083692f7ca3a931270b23b030913065e305931312d3065e2026495a1ee3b2127890c4c1d65ea7ad7272021ee431d3c9512363dc8501193314ac8e1a9b)
(br 146
(k 9 14 0x78ab26d21a3c50d3690d3c513311e60daf740d0d25a0e25336bc626911e68991342cf3216799b66240496a370d3c448901436626d91abc24681c3cc9ae889a4698c2e5a4b5e24f602a510f79a161b485cb54a0db01a6825b4787bcc4e99296c2e62f5042e271506f85bd4f9968f91dc891f26521f152061827c994116c92ea26269113b89a1622a8d984a31de46af86844df2912bc8598242d137cbd53a1470b3cd1325645881a8d2b48c8ca090d3d4818a98da1eb240e5e42d0348dee43cf53c626890a8c0e5e1cd2340dee89a963aa114244512304f945460cf49c9e687a3a898986d1c49590e45a8480a741b6624c54591a555e25b111131d24693a3a3c6270f3cc04f3ba56794ec054ac5222788a11428b8a82abc5f220278a24939e33f206978e85ae2af327e4bc78a1ab123e85a8c9d8e6f791c748891d4bde23dd0d0a17bbc64640ca147d0d42e2a3dd4123e7bbc5f3134885190ba1a3e50d3428e1689be5ea24440dee593143f9033c885cbcf748a844ad4328e163dcf14ee4679a2c458593c880d1d1f42d4622e4247d2a07391c44f14edee61062a02f3a3a3e476165314218a533c8794a8819ee96c447ca3ef1285121eeaa87b8ed426f23e5348891454612221e4115f28978b1442d218a8f9789eea145c4d4aad11f3dd1d80a1a1ee36a628ed8c98a3b538591d10d98a544442cc063a4044ec4662f79189125448a5aa09e264a243a82f52d39a44753251d44cc48a8b5c8cf17b9ea2f49d2b5f25910e2952a4ac78c74c94490b25b2f489ac1e55a48d314a9233255260891a5f2d48c36269b)
(k 9 15 0x22aa110114f8dc5542f340c1fa7bcc52a254ad2d68ea258a0ba32a247e95b153e543132264c6228083cd0346cf780c7542285551e64f6071d22a7ca923e6aa50c4d5a9120246626404fd2470f98880c7447646818c989bf54214244c7487a3b1362880c8d031422258b1356a948c8908f2a12561e3dc6b2b42dd2f52982a18191d3dc79a5f2d18a9792f968a17ba941e55af989bd4516461b66244519404326168090f42de2404f37ecc54a435312626d13188a1a891fa1fb3178a96264bc52c4c2ca62f32270b7a82de23231f242cf188d0c919e642c3c923233c6aa14a43c2c518f2454f14890f01a189721691a461b1d22a7ca2225af1529152464b51d789f28aa442167bd76228aa94b2454a5a728aaba9186c4c296261f313aa90f1413991d295e31325a14b1d78c2e8644e1af5568f321e79a3479bf443de27ecec21a8ad0ca385846c54fd79846cc5151944c5fb2b1454c5fb4120286d3e46af12b42d4628d1242c53d0e2ebce2a3dc42d0d2fa8c464baaf918f31fa792324bd218097491bdd4b1d11b10a50ce70f7984494b1d85bd42b5f22424292f78a94c13e5ea1f2f78683293a56be452a62fd26248c349591225ea556bc49590d32878a450d448a556c744854a609f2f5ae83295af910e2148e99592fd0ba528fd609f2f5a0c4d422b48aa845042862b4f2f9823e51556c4c5761a256618892b1071322698bce2a42d134ade242c2ec8c79a468e9952b509410d3312024ae626d4aabc29f018a91d0f23c52a7bc3c4563b019191d1e2ad8590f3f50126221e9f15798ad282fd444a09845094156c5425a792255af189a944281e6830f79850c76161f2a10a53e5434125a3f682c1096ab54af189bd58a8b))))
(br 121
(br 80
(k 9 15 0x1bc8990e2659aad22a3e99a25c7d7aac45890e2028ea2a476324b9993321cfaaf23a7f9ea1822ec6c609ae262bd62a7087a5b13254e614ef511d89a449388dbf4c2871127e81ae9e6f4962acd5488a9f4cd24a538793ea956293092c551923313a39152671944c0c13ebfe323e4c189d2cd644c5392389bf491c041f4a77f88d2055e1fe8d2046f24deb1912d6684b57c56561624090e474cd37d0466a64304fa1fec1379ac19b2554a4c2bccd8091548dff3304190315578c17a860abe32244af91a9e3609721c5f92bd47a9332d131305ea4564b1985a8c529314549b92e83bd56242d072363fccd90c047aa26f91437fa2715568b12027c907474f50be4dd235754aad909fa611631520e809fa52c2cab456c8e2acd3f844caf9899a4052952bf4838874b90f4b54af54a87aa348729689933908a7c4e2aa515752d4f5262a4550e0fb157f87f90e977a8a7a14a7bf4899fea7c554ab10fd91a0e26690984a6a5b4b5292310f31123504a5a5aaea3a9f138aabe3221c7e8878abfc4551a4543f515879dc7e8fb1943abc4b5f221c53e32ff24687a5b138a93143ca7c6452d0f152328ac4dfaa50ae9f441ce72d23289bf54a1f52d232a0bf49d43bd5828b)
(br 100
(k 8 12 0x4f6028b1294890f46c85a0e41c7b66c9662a90833e90f45ac449e42668ff24292b34af24e8f8083ea5c1fe0e46525878b185a3dea11b66c0489a36f5419191630b44ca0a330f22666be47f9ea0c32146d9b0145ab490835cf61e46c8b89822d82164b11ac7d7f8938fab157849916b152c65fa0953dc9c8da42ff2be0249c35cb449dfe1ac25e5e25c8b95a4eb17ec64297313f56209160d2ca935c6c1821a6633b3d9164943ecc56211a499174f25a8c846a7b5f98cecd70f2361831b4192d294f9304d63e41765a7e8fac145c4deaa7)
(k 9 14 0x2b4c515a539171314157812d32a315e8b14a57c6e6208b89cc54efd0af2268b15e489213ea8d5a1fea30af2d8c12b5171362c543f43fd17150f645c054e49ccd24e116a51e4fb0103ebfd17155685492530616f51fe41deaa728629445b3429cf6242511c516f5838cd3d6163348e99a8f8aab65a970f51fe7d608ff0de92bd5523fc98982f525d62096b0666975282d9f48b0fa45a0d5e15f335040fab3bd64a972663d51a23cde1ea7fa5cfaa3107475133d51e48cff3ea0c30885bd4ff4b8ff8aa2d5a1163ebfc90946458f6af242a50ff9892152bd4809fa4ac93a569dbf5ea304ad1f4458959892b4ecd64ad3b22cfb797fa5c6090108d9f562fd579214ec2c85e9549d358bd2c662116b1274fb4b2f29894d15b793493116323163153ec6dfe11b58bf490962ff44dea8353c645891b6694a1412d9f55e2951622c25e4a10b98a427b37aa41f4176828b41ac42671b418834e516af7a8f5116a5127234fa3e515236f54188aa347925516af6288e896a5d9a57890a82cd7c88ea5a8cccca896290c9499a8e25eb7417a9ec8987925dea0c3414a8a58ca2d5a15a9289da56628c92146a9426315465622551aaf0c5458a59ac7cc6c469628b41c4c4a962938c122e961ec609626b9d8c12960fac19dc847c94b51d83131218398229e851f662b1418f91f2a0c4c45a54a3a832146bd54f0f)))
(br 129
(k 9 13 0x1e2ff0c94a60ef51194351211b41c3646cd0919f6323d47d7883ebd592b11e280a1e1ac7d64a943e8f154892bc54ac512266915438873364a22644e52913341fa5d44a2a8737889a770725d6207ba44878ec948987944d121e52e7d5b91919b2510e6f1f54aa111542d9a1832f0c192c2dea23ab725622a60a848dab682ff23a0875095af54764b0b8c901434859431d15a3048d62a944695a15a6f50b344ad1d6283cc355a2927ea1a7d12b60a6542ff918ada16890dea519a2b495a85ff232163d442d5affa6885ab54a07b56c745694262a3aff919e456a26225ea216ad52bdde2a326e8f8ad0f2a516e49b265e14a60b2616324a92b4bd1e29497acd9192321a8cbfc9190b48e02282fd3d485c952364a947f88d25e4678af45292f42d92284c922b410a5534f2f17f85199a6498c276f17b84e8cec9669ee46ad086bfd1d3364624d0b2268eccc368ce3c86715d83418c91312e60a1c8089098333869e44ce0e448a9c050d91b3592b73e90d2b40c62bc8d82a11232471d80848cf67f242a986b24548a523aff0cd318f72356bc5329b)
(br 133
(br 77
(k 9 14 0x19c669431915af119a44866be4c19c818d5e3cd2ccd86b2478839a9460ade321ccad0c139add929703cc0464aab0d7f90d4659a28c50992af0a15199ab712e7892a66af66212e50a8e3b2315a45487226a55088d44495c85920a398a345182965a94d2e26ad14a56adde2334af066a8451cc50d57886bfc8ad155a8d078a2aa156a943eaaa808c93c662324cd86ade462628ca1a8d2844a4aec90fa66850c54cd4688d33592af1f29184b9e43ca854a2850e48c97454455193e88750bc51aad21a8c8a50f246ab5e248c91b359215a869e4872328087198a1acd4bade668b2025687d19a8ec3515918ad96866a04a50c6498b75188122a6094a4bc863222666c56467d508752942b59a7b2422b59a6324c6096e0c689b05213ecec1830d99ca59325262244ad868750ff8999b153e4c10a5c4e2a66ab48e8c1519273722a809158e99a2ba8ac4ccd56915435310319f5470160c8d422b51d182908c18987b6687344ccd56846c7b4acc4144cb2154c35923341fcae9f4955797b3117a8ec04398ff476661925b898cd47d0191ab5e299)
(k 9 15 0x19aaf15257a347a99a5895e43d332654af10995288b1f5ea49499668f529562c9021d5252cb52e14b2187846abd3378b144890e6694d10e48c3443c74cd309133d48710ecd9291d1198eccc8991312e6b999f56e1138a9f41324b3252ecd08b21e3a4959a3ea9562a121a2252b62933568ad8c92d10d405ff331154ad017fa3a474f596b14669ea4b5fe464794b64aad4b8f533494c4c91abc96a1c2dc6f21e3a7a90d1eb29475155789595a3e4c17a9be5a9188998c1be2729115304de89a1e333305698d9a2055e4b45babc2bcad31b369a257234665215a7ad0c668ad899eb2d22a89c650f2504ae2b2d8992d7f895abe3a2571566a654208a9f562a112b57a267ab14297150bf230f2a531895a26a53794728eaf9ff2b15fa29ff433d91350d0ead0bd4b6620beaf50a647aa3a3d491b356244d1d5b891cb43fe62bd4a91325aff3d58a21cf50f63790ecd12b9083c9bca6ff12d3e4df1356ccde2a3))
(k 9 16 0x284568f99dbc42a53b92a8253b24264a77884caa444a9d92931422f5e22644ca9d92ff0f95699213b45bc494899dc5f2c95b8ad1f4a708aa1d5a3e932a10bd3a8bd488a71f48a9f31f0fa4ca855af1133318c143a7624298a3e9998c8715e4cd6e43cecfa5392d3f50d4cb25ff4b1f25e8f9549823e50751d260fa5397b1909cbe55a21a9954b24538ad2f4fa12d83a2aad4cbc5fe4a4bd18298a1a8b0cd21df26087fc5507306327d5ba0c2b51a528ad192a53e8c9538ad15a7d3a878a9d7a3c44e5e24b4fd64c7c1127ccf5e24c5fa8a9f49092164c346090d4555aa14c87cb245e8c91e2bd5396464c3464893b2464bc60e20ef15e9f4a1498c92f47899a7b87899246b366219ac986a2c242734684e9554364329508fd649f56f2321a18a650fd3ea1a9baa8ff9c90d3fd5a444295ea56cbc4195a80c8c254832b68250463144bd0dead29a5359a5ea0d4eff8c8cd2022670d4062a7c8f560a1c7c830be55e4a5257a83ea2480c563ab710d8e91d4d93945461578993f50166c8c98982122a74cdf23062a1274111260a9e3222a1834d80ccc4c672aaa3a8c83e99b4d80a9e46ff5084e62a609fa7acbc3794e454c14cbfc8e8872f65e1832f7a8a71428714ebd7fc643e4b64ac7c96c7c9be5e08945b144bd169b5b92b1153e49643a0c459bc4494a284c52b5f34b7fbc44a98a508c513aa15b845c3495bdcde254c50c6a71bc448ff4abc44593624e56a14c8ad29c3e8fd3c52a1f55a0f737bc58b2b14e1f56e9b5ec8e26a3))))))
(br 129
(br 90
(k 9 13 0x25d2b0e71b12f0b1e2a08696496c9fa468a89d3dd2eab202788a2389128b036c4515558889f5171324646e2a2789d4b91148457e2278d14889e31d2227d22a1c52e8745bfc46ce64ec9e27723237152d81d4a3210e2289130108ea3d12f145b344b8b6226161cc5b8da564750723715899192331d11b8cc550d7f919043a263b131198e841c2e1aff51a8488a321cc790b2909f60215b154345687bc94fa30460b261b11899110792433d56c541e4875687928d21a683cab4599e8713057b190792233f306aa2c41b5633f30672464225833912e60c85930d7f81b4fab1256712b4389238c88992bc46496242d3b48e430d14a839378aa161f49e96492a7aa0af42261a5ed64166aa86cee470166821c348c92386c448aa0e52c0486a42789a486ac48392e71123506021259fa7aa0a9a5978a244fd42496222ba9097a7d164a1808a3112cd227112c6321c4a10692c8da8978dfc3c849cec878387d4b88fc046696997a230d44b263a9b)
(br 69
(br 98
(k 6 10 0x1564861e3c4495e2f720214d90ab5e2799da944ba1e4ed1d55ae4146c1404f19190f1eec98e85299452bc642f52522259224a88a529122294a95e313)
(br 92
(k 8 12 0x12958c7314a8714a94c4c2422b6bb119e8ad294898e88f7e844a7caeab61b3b21aa08869e486a1d1387856d9caea027ed5456936ae9ff0d1eaf72aa4f9014db36468d15a0899da7ca5865282619091d3fc90cee6685ab4f2405ee434388daad5887d43456a028eccc1c46d568fa4761b0f43a5c8aa1a4365288a3a21b292871d8789591d809ea594364640450cca2ca347a9b49d9ea4451589ab448cb2554568cb43238f747c7682ab)
(k 9 14 0x4343d4a0b34669f6025761a8d091b36de2751d3361621ca3334891e43fcfa7ab044ed8348d5b51cfab1a0890c051310d5891acd101529631d99c644ea3213a52c764a3dc8ed75417aa020f79dc1c9713b8392e9d296aa2c418e5e1e45b9db351ef119a808cd92844bf48d335ea1eac1aa866a74575eab113a97226246b17ab043c99a893e8b111a970b14891a0ffaeac4fac10af8eb13474aec44f266a261ac92429a810e433d06d55c949193d87d762229b2116290a3de22767927a555ee1b562f127a7baac8c9212c61e2c5e24bd213dd56a50b18c9e264a6c0f6712c632156a3a773d8787b2e6a1943368b14b91de21ec9764a1e3a4542461b0f111529113ec6492a1ac91458393624b1110687ca42acf644c752223d4af1898792c4909630d0933ec648e9211631d24258cce1ac927a8c8a59084bcf63af17f90f2ac909631914349897a3d43286617bbc42c8b13eb245884ee4251878486465155897c94185ee58c7430c85e223af70fab164d741f4a59088d0b247bc4c92ae260b29143894a3a91bc4751f563417a891a774742c45523af886ac46194a773308992836986824ec8948e022d3232261ac913f3693b83925036a4479a4ca51d14b21a1891c8451d374eeab29107aaa329083dd5444cf63b3323a27e7b13baac1e5291c94b2495190c32127e4fca1a7f5b318751b69a20e771d14a2d69dc1d3f219ef2947bc59aad)))
(br 146
(k 9 14 0x3ea5c3dcb19dbc4c931458a764ecc2a107d42d2e6490b185428721e2b5e264883a2a911f5431303096de26487d4b83d1747b887549214bab49d1f542f51e24347d64b34c5aee52a267888744c2475d3e93f0bf234e94d4fca6c8e3af550a8c5687b912a10a33dd1206191bdd5a911468588728cc2445413c5eea58e8a115a910738f8f17ba962612f1f3dc569234ea85eaab1e286a223c441d3a86b265e91a163248f04f4ea844bde228646f7156789921b65228cb191c7c4e8db0b7a8274b22ac7b50bc44eb245096251c8c6493f788b117aa391c7cb3c2c164a1918276f67b48de2f78e89fa462766648dee479238fbc44ce0e27512c9668f51630d0c1b391d47c6416c56a5e761291b522cd06d9fa46ad0899fa0e476469d2c93f23a66c8e3ef10894e8972469d3063e334c186b24a628c79226c1028bd49e518f23dd7a2f4c18ca5c484a37a91d44e322c47aa8e46a11624393a4b891982b17a907274c189899a530713a435232366b24fa9b)
(k 9 14 0x11f3dcc17aaac7e88714621d13a392b7baae3a4ac608a37baadeaa102bbf54224452923011928923ead15a649faa18e88ca0264c7d9a182592855b12348983472428e88d91942f70891b55b48cce28e7e2acadc8d4b7b9831f7aa6c5092e3fc8ec647f8baa27190c72b8e87eabb39404a6aba534c72b23e56e7e7ba571d7aa854623a66c046692ef508ec8e9280851c7451983217a8f544c7fd2451a05faa1090a850a2f4b127244833bd51d91a85464b89328f4b1474496249bf4f21ea7fa2644cb19c99c89a0d83190913d8cd1e5124b889c64f560b25367d276216a14387b898a17f8c96684717c8f10b23a5c7ea85722749721450886a333b3fcb6b13e8419cd13106ff3c48c88ec64fab92324ad1911295a325f232878e8949ee264747d4adfea1519014650d2927ea2a80850c8d0b8cd1497c4c56a028694211350962671e49d8c8a114a8f8f7adc051915a1653a44cf5e225c8964c744a5fa2b4cd4753d23a9ebf47f9218ec34668bd146a18ec06465244863b010b14a501484f248494c4d830d6483c93acd475138c9f53733))))
(br 85
(br 137
(br 69
(k 8 13 0x7ca4452c64889e23e44ebdc8e9fa888bb310f14e8bb3d48a246088722a711121967227a6522289a5b25230d14a6490f6095d0c132ce4f111e86d2d22f521a78a2a20df27a93a2bc43d0af5608f1449210c30f1064861f4b24315106f152b141ee897890f3dce20b236bc438be438c550e18a30c848d89fa465952def110f223cc544bc54a3e5153c47b8f77a90f555f248c5063b3f3e5e2590f1859ea8f0f987a2b0d48ab48a8a5cb460c6dea12256cb61a444917e848bf41c6524f48998a424a5830d87856c44fd122569fa245417a9419fa626d1fa576222232d86a2487911504598e91156a95eeb9)
(k 9 15 0xf91f3251061ea50bc63a14244a0cc96087c8f944b253a164434da2c8dc989827c8bb570a1a08c17a8c18687e95af1505f24f48a9c8f94e568aaa3a64a6cad86ad42a542284912764a5a88914210dafcc4f98da142b5f22626d2963a96a443c63a52a623f4f5919314e5354f5f29d53c3c21ca52e4918ba4a24485538ad5a891314b92b49b142569372506d15398bc52214a6b24d0aa78d815b111c53a42922a72d460862a62893050e4d9721fa869f34914e378f5479b47a91256bc522530ea6484364a9b21a434da0db0d38a9d2263a5824698c4512b91faa11425c9ea9b11d18542122535685ea44c11113e523489bd37250473088523489246608fd43512915c84b4f14894d5b1707e94b4e61ac94487895a4c592894e8c12e4bd1e288a1a4c5233c63a594288ea1a6513a711747c8ad788898689d2963a59088c951d2c94b4e63e23a7ea24b998860a634b2765e6a739869b522a739bdc0c13e5ef4b488c223c9d629422742986141a343b90da58f930a84478f746922b98b9190c13c8e30d5aabc4195e7a82a5eefd488f58e84d4349d4764a3e43e5e23d65b5715e7a8fd435234b0764748ea44f52384891d5211d23a44c6f78b8a12141f259418f1ab8449d47c97a83a59393c5ef170875091d44c958a14af71ee3dd0a1d512112f748c5d72a3))
(br 141
(k 9 15 0x518a57bc74ad0f739a6c518852448926d017bae442c91bde3a1469d7a87ba44f556858d237b9cd36112a50f996a3aa12b4c3250e63dd4628c44bdd224744ecc639906f752832c84f70ef351f23e64a86d2d5e1ccf710a42c78952f748a8c20dee20d5e47546457a844a8c1e28951bd414130c7546a507a8c2835093a46abd8a1ea529cc294e641bdd5a12d85891225237b889359cc2632d5063a8092b2831d246a0c050a50475405124745f48a8d7317083121859467757841bc47c93a71304897a83d488c7439c04b27722a225e2835287b454aaa8686a44809437894320e76a50439ee7338891bdd2220d4378bd55a29f0b24c49842c049151890c0686475ca2c4587ca1a80cc51d23a791153cabc43498c050a1131d2b50178bdd36b5172488f5438a502164301529ea5d0da8745860a144742f58252c050a22c80a1486a44bb2f0aca7b3187832cc459808fd43c97c05723f4a497a294b3011130d8e87c9824350f36d4dea8723a2b4a17a886a14ad5c85c8b250c3c1863a1653a56c054b213989106b9d8912b44c4b3014dc8c215122629b3d4da93080a950a13731474429e2f5368a545a0c489014e8ad3f490c044489d80cc54a1ec4dc8c276621654286a241133188923808ad78a963a0a142a94c12027ea1a8915a7e88921603235c82ea448b13187898a45924d5e26d05d52522458db237a9cdeea7)
(br 133
(k 8 13 0x9d5350d041a369a2461aaf21e7bbd451a427bc74879ee48830c84f7528f77aab41e515484f74681b6ab213de3a1e4f75683ca33213de1ab91467ba7620c4550d989945494a7757832a5a78a8cf78e8a31e2f77a816622872221ef118ea947bbd55b5d1ea45490a2aad5c8f518a5686295b435288ed0d7321878a121a629ea831722358b215787aa1aad21ab91f28694d4c5ea837b8913d42f8ee2448aaf14a0ee41a62f15792d7ab1457a324747ad8e5ab951c5c56852b15461424dcb48c9ea4da2b4b1432157943152a10ad7ad2c52c861e2949b14251bd4988a17ac3c09d98a6e228e84886d60a6ca17ac8def2512e7b811a5990abc1666286bdd36b5)
(k 9 13 0xc513b8095a2770162a944ee02b921a628792032147d4a4d90d0f3015c886a6c6295af515ab9a5a5c9298a4054a22ec57a88bbf501282a7cfd72a308d62972508a11fa80ae47ed8c45d423261b4b3c88b27445a344350630a84b95184ec050d2024058a235431720286ad642af05369f0d5c9ea18aa523aaf3d42be2e4351653ae43984bb154a578a9165726b9e8a12b45091d22c98a343ca0d8a25d5aa511a5295a5088b1427353bd425e2e4594e434f224c8d25cd6b990c3c448a941845a0ca129c80a24e62b49894262bf462890a2d5b1114e458b24f643019d88084ed746d13a5998c453616b010838ba84a2a625291a2350629516c557829e8a1173b9e8a91b45998c44214590b28bae8a6a7b175057a9093d57445bf663015c80e6a7505fb31494ad4f45698a3145ea245e8b2a72d67a27629ce68926e62314528e6ad15d2ca6e4b1124a5a94e314ad2e5162445aa257a2b4a70b2a5116b912e508852ca6e7e06152a9e43018e8a722c53c842e4a139838a82c545a4a06d2790b3b1162968b9aa42274892e491369cd4f0f1722b4a14f43f4a641a3445ae6762249d24480ae4ad10653a84e623448ae4a157c5deaf7))))
(br 81
(br 133
(k 9 17 0x4944687a87d46c3e931334b33380a369a434f594880a624051a7d5ec8c6693a262c14697a19a8329b211831522a4b982bd3e866a2d31434295314688d6696486a3a3aa527d09740982bd998cd274528816092e7d0fabd92c64408989ea44a74b25e83aa248094a489133145bc403ad2e2b31464f93e8754943acc51211243a0d1d14747511449d61a22443512758083ac35013b860c34f140486a02511013c512752c88a904f104d3eb057ab509117b01999012c63d63b2d8bae4449ea0af2025946d349c8f59595d435232926292911404fabd918892f41dd5e899017ac5c4194f57a2625296a94897aa2de2c512d434b24b498c662626c9490f198e84da330d5c9135b54d11295a332d25621d128cc74c24a513474f51133d65a8e9864a15f1522a92c64ae83acfe9a4e491122af94c8c4ba2a9191522b194393326701454a7cfe9a813e83bc552d3c5194c48690d8ca5ab90972253178a331d1e294bd425a8ecc4f978c4e2e1d48bc4c809e21d53621a4b9d419d1986a5a8741bfc4391528a95be502af1361f49b21d1221c9b4bc756aa1)
(br 137
(k 8 12 0xfd98a427d434f50fa869eaa714e9487abde2e455115e841be50d454f545b144cd177e9ea3f4f5538591f5331525ea2a2f5fa7aa9d071911298917608871bca745dfa4a51d14eff8a8ff0a5c5eb68922ec17a8454de29dfe14f3f10254cce3a3062efd23a8b853c767e60bd63252cf70f73da9c58e2a7bc947a854bd5ef2912d11995a72fda5818b397ecacf57bc5e46a12628c87d7b84c6567d7c860a0d1d86931464f707d13b25af9315ebe41833922347a594b486470d4d88d891c84874dc34418a5a7656f950ad49891d24443a0d1220c91106897a84e96a8907bd054a47c5991bd53645d1d23a8ba53311fe94a3b1509b28eaf25291a5891272a2bd49b7bc8c4390624b1b48936f950889246449d42251648cb25ea447a9f2224a54591b5ea0d8af1)
(k 9 15 0x101434334334b34d80a2c3d4cdaaa728e83dd4a60d34334a260af6027d1fe6688ba45ea26ccd1314daf602a72e47ea2a8095e5ca3a3e5214048aa027d45ca77f890982809f4a710b177ab1466a1a7a87d7f83ebfe722f51f164336468b25e7f8f5334bd919f6025c87fcad015383f50191ccc48dfa80901669297a8a690ea90a2bd7fa9d071908116498af602224449f25914a1d52244cc5163fccd1fe8e8fd66a2404dd3646594e891b3413685274d3315ec048ea0244bd54e202a5155404c208aaf602692454eff14e8bbd58af121a8091d20c9590620d13311123ec64554b205b5ec8cfb017f844c64f91128ec347c91301668f91151f295a3a899887d2f4598cbfc112f94bd23989232263b0d0c12252345891a24449827c9f50d318cd19a7f8898ea46752c97b014dad4869234ad552ab417e92380929121a69fa86c8c91be4fa247013e49cc356a203232571746413695c55f27e94d45e03455780fb3945d23a7c3448e9e48ec64a51795bf453647015c8c14a480c8cf9182919f294a9c91c947c92d95842cdc98bc603177a8fd0f995cb410649bf44e4b6a59074da0a663f480d36467d08a9f3494c52b404d717122808913c43d983192d8aa9eb2d0fb19418f5465552328ba9b3929b0191a9c8a8f99892d8c89d80ad5fe4b4f11fa7f84dbfe9b231014369a3d6e2a290dad8adbd42bcee4d9eb4d91880a474f4955b789ec7ea2e4068a20298bc4adcdc3ac8e5e89123a4a624c5497e89ba468180c563aa1)))
(br 133
(br 77
(k 9 15 0x192cd1064a5924847911acd919cc226588bd66a0e3219b1b52d9252c66c6c8c92950c5646af3dc3992191a5c1e48c8489666286b34e625aa14348e95a98bc5ee13123b0d9494c5c8f2669cc3aa052e21a808593a90d948c14c5011ee66a357b232023343aa524a582af25e1ac90c96694b44c36b3466af55e484c133460af52f193eccc1cd9a2c55e242733dc8c8899de46af508909cc94b341ce969099aaf64866d4d1111d999117b852cc4f596921334b18c9b47b83ea059abd4bc94419310cd56c36662b4358f24059a8d17243499827cc6424c59b0146d3488972568ad3d466cc50d46ca64615a793342e41459a8da68ad94c8d1314a0fa86c556229486ac59a8315a43562294b1668b1304588b14059b6915ab94b87d405312630d3351b338c92320c4351a48d5a2b65aaf12991a273f0cd41a471b2aa9899a7c9691824c52e8d3361b33648a2ab50115b7920244d5b550892459a33647311ee668a548d1d7a93f8089fc4c4a51d9fc8c8f56d74089dfd9b2d47545aa8b129a8aa8a8e9e51e47441d232cab63256521336022949d11248b36633378a2c98a3a23b1b23a98cccaf90931475621c4892b59a4348acac7f99aad2886095b4b237370c1578cd45a0c669062346d99a5e7648c6d0da73226405113c962465010718acc4998ef0d66a2c78a2252cf12028ca6286b360e1624c4a28b8a8daaf2224c5e2f721a469232c62236a5cea11a8315a16260c344360256a36668b056a028d99a5c56889d2c8d8693113e2278bdd0e07198a0c4bcbc3a9071311b1c66278857ccc989231cd131b80b3486bdd7ab5)
(k 8 14 0x4350e5ea5cc511a1ee91334af789922f52ead1225c87cc3c9743a844b9926294232457a5c25af77aa84c325142335927b8592c5190f72c962c9578f72152e05957c84929f27abdccd2c61e7d0cd1eb0faa857bdd1333487968cd2c6321eaf744d1a3dccd21cb110e66963550f544dee5890e59788af2c49fa7694b359221cf51e20f1a2ab642af19278c4d8a0cd578239d6662b4af0cda7ca646129a7c54f787a343ea024a432a1d5a975ca2c3a8fa10f3dd121852f1d4389712f212bc78bdd130fa226763c5012030d3ab34369155491250a1d5ab5))
(k 9 15 0x15a4c4609f507192324664aa088348cfaa10244ad97cccde1ea912b54ef1099c1cf93787aa1a8948d071fa86b0427545336bef93e90748cf907d4c5129d21a7cb34c153b2415b1515af117b197f8833241a6bead7c94b3261ab5094bc54e294f93047cb24fa4550d1e219263afbe56a335192722bef966b2419b5f7cad447cda2c9714a55f7cbc4de9199c7aa1a7e90d8aa369991b4cd5f0ea4455b4b48c60848cfb1558891ac59a838c88c91d98bfc1ae37110fa9895af91391113ad1e970d5a8f519b0d13a669ea7e9392e288d2cb0ae21d662cd86a241ea3ed2dfa4e4445293291a445293ed2e1ac10ad434cdaf886d7e3627a8699b5f99be5921eb5b2b75523c38913311926b12f57df28c93b27739262c94751220e7cd5483a3d5b332be9195b9d9830c75f1073baa8b1831be5928ed7c41cee6257d3b47cfde28b0839827cb26963c4a14183263f4b17b6391848d9ab12b486931434cd91a340f35b56bc45891a568ad7c88d60b251615a19d2ca5a844e5155899a8329613cc12f4cd4694b3f53910d4a696b1c55432307cccd06918c148e722520d73b4a5830d0929cc63afbe69648cf966b24fa4450d192f922a889f34b21a7c91a498f931907454ea5ea0ca587d2894b9d8f14548ac34ea1f57b235aabc928a75c95a2b456ca4bd7c85e90eb97e866d05ea8687a8fd3d4fa3e64b2350856be42b6464290d2f4869d427ab697115a87a94229c2cad66f11e8b56ca4928929655b110599fa6241894a94a0a8a9fa7a4f6635f37c74929ea5084ebd4a19c93b2f63a3d53d29cb54945a8b25ec7ca156c8de2f7)))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H3_R1_H3_R1.H1 :=
  fun r h108 hp hmid e1 h3 h15 =>
    OMA.W315FirstRed.closed_to 119 (by decide) [106] [] (by decide) OMA.W315FirstRed.r_bits119 OMA.W315FirstRed.b_bits119
      OMA.W315FirstRed.closed119 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e1)
      (fun q hq => by cases hq) h3 h15
