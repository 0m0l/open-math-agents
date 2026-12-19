import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H2_R1_H3_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H2.R1.H3.R1.H2`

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

def rootR115 : Nat := 0x81800000000000000000000000000
def rootB115 : Nat := 0x200000000000000000000000007e000020000000000000000000000

lemma r_bits115 : ∀ x : Fin 218, Bit rootR115 x.val → x.val = 108 ∨ x.val = 115 ∨ x.val ∈ ([107] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits115 : ∀ x : Fin 218, Bit rootB115 x.val → (108 < x.val ∧ x.val < 115) ∨ x.val = 217 ∨ x.val ∈ ([89] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed115 : ClosedState 218 (rootR115, rootB115) :=
(br 134
(br 105
(br 91
(br 90
(k 9 13 0x13f08d1d516a928c8d9151ee169f088a0a5111a409ec57bad46101484eb1d1921dd634d0a25892b4bc759073dd8442e0f3940c153a076146172345474881829ec85bad3e7d09d3a53e4443ace2ed262c94586b0f2748ab89c444f9c43da0ed146ab440d1a13f039189f1da8b20680a362a08d22cf2235d258c0c485119588d9ac8b68c14da23495a044161e8b75a9c2b4a2688773883887b24e9f3cb24428513caf43885b2ac7b3c8d68d988404ca20a0446903290e2548f2bd15a80b24549312892b17c4138bb62a1d4c91052f4e29d2a60e102a59e42066a8ea5288c4c296774ace242c1de7293a567140c15d68f20268889ce5022a4a329c459d63dd7c5194e63152519d444dfeab88889a8c53c0d016492f1595591329a7728cc44e946539532126f11768ff2b3011768595989aa435883a9b2134a757a1034948440851205462054e7d0da209011c44097d3a44d464ad4d1027d53d660a89)
(br 94
(k 8 13 0x10742c54a0c9ea5e1d4a5a7685c56422460a8912f38ab45687588b44c85524153e7d0855693e41c1a60e8b24280ae53a053a59e513095ae4777589d83c152325089a455a1d6b90eb48ab49a90144e2a42a25564853f0911547828ab49f4284fa151220a89908908f94551ea90f282a7c415129d3889d2b4af11b49e8a929e43bc4c4487775c1522ed0f6899273c9278283dcbd1307b41c9ec54f28f56893a2a792348a9128b0f98988982a45561157f9f27910a8dc153ed1)
(k 9 16 0x111089539560d63ca9c53912a3648a708955b443b986256eb1b54e297073e5a2b182a34788929e453c4ca34887723282a7c4153ed1131688ee8d0f93ad4648885c54f9256eb4991b42ceb049cadd7054f9f5623ac3ae26519d28d09d96319234fb151e21453b2ae261f4289dc4bca271518d11f562850e91d2831f62a7591328ce948511449d552ed1f23e4a210190b2475ac4ea10b4ec7695a048f8eb85a7c939d695a167782842880a266a511f2ab129839d4389e21f4712269247c75c2e030512f1f4ea4e49107d40a260b5d4589f2e4829dc759f24160e8b083c8501648517c90729af958893a2695a447513e95a0e5120e7cac60a7d9288112541e4280b24b124aa6be445c1422e0e44d057ca3c58952b902ea2e0a89618939dc89be48987182bac3b87720a6d9f92112790c15d64ac517c9f421489cd556564511c51382a25da0f1a69b4eb3e4488eb2a8759c49132ca4368d640a523c5927684bd171327242cadf25106b408851f24f45aac81887cadf246d2b758ab2269594d8fa5e8b44c154e9d1a2789514c44c52b3b9174d13e45c95da08f22ca3313c59210328c96520a28b11ad11da648b929d37888d114eed428a78a9e67a1e2ed0713b47fb266248a2278a2c47926459e21ec2965145c55dad19789d244a74244793a488eb54bb43b522d12223b492b2662234ed24a979e2c98a9d68b8983dbb4f11db11222455da4d51a1e4a912645cdd133ab45d22ec9d29c538ed3b881cac28a15a2931261d64ede25b1e26342a7d62ad)))
(br 86
(br 88
(k 8 11 0x10aa720e0fe8575a8c3b90929a9db450a2ad2a276a6bc64a9711b4a8369fd3e4544a64a4ac1d3626c9f5184abc44abb43f93a3c8774a8eb2525e1dd37094bb240a22f9d6854f86f1d64960e7f4d88510aed06b849db2f0ab77a0624eed85c9452c9b3ae1224a6b68c1d2ebd03b4c6839fd221b4848f1769173690945e0e7f4a83bc542547784a4b071b53612533c541dcce5f1de78a2e3e9b418e128bc1d2649c4c6fa3cc0c9da9af123e91923838ef97c244269278bb52ebb)
(k 9 15 0x2ecb93444298a172f11e2a33a4eb1d05d9765e22eeb519d3110e23b9de548ef748f14abb4518ea23675a8ce98886112a519c41d51f117698a9f1fe68849bc4689a63a29cd124a3a4eabb0929a29789b14448eab5888714c444c44498ef4b877ba52212e714c4913c52abb76aac2a4951223ad0aab8b8918489710aa9538f13ac3caac0f34d4ed0a976892f06951ce43dca476d4448d35818ab1fc5742dfe46d2f76cc4919fe75a0ed10a7818d6978ab2be263bd0341dd2112ef41ceb51c456a14e38a2c459ac78a224445ac1cee22b2f41d16790ed389e2955d88b071206a7689ac11731296a8ab2d18e9e4538713c4914bd11458eb29c97a229768c4d8a8d2d627c9b919fe255252362562efd3feb2255da494fd3ac449bc92c8ceda88710f69790b83a55171124a4f225e8525444c2f9d69546cd4c3091134288f29a85a5cf20fe5d9c45592e759852b2507197a264bd253c844d5e794abb6622ac494dec526a92845aecc53c9312626f116ff3b4d72f1d6769254b8eb25d571320e1d7090deaf5c91e1ec5d3fc3cbb556954887fa34b9076ab325a59e412eab26dff2f1564bc4da2bd12612a9f12a9b12d425397fa8cf644925424c525a7e9253b68a849d52e1e51b1c41de9625e4e9ca370b1da12a9b5a92f44d16ff13e538970767b46d074aa2703988549172f28c479164bc4e221167b27c928ed919258e98c22e2a628a59e64b4d0fa48c26dda25d172fa29d40a37e8a39cc7d1625c12f2f8fa268b27c4ba5448d1f4fa8e4a12f4b9471f11328ceaa90fe9576cec25446d2a45a354e236954f92641c8951c5de2c9))
(br 81
(k 8 15 0x11a45493be4faed0851d65e8f9397faa4769f2950ed415121a2f191a0e22e7f23cff7ca745487b224710899dce51b11b57bf51a14e4fabcb14e91b41d2ac9075962773453a1d649509559872922e22ea5c1d2641d87054aae41fcfa21d4e46cee1a28d3589390a772a5360819abbc0af4b4ee72a6bfc0ee9b388b174bb414b9ca3735409350874dc8cff5889b4059223c46cee9b7690e2a25465085204ed3263e2371f2468dd6d3e7f9dc324ff3ba6c44c4690b1b82b44f61d3010ff3be7281236273013466a7f93940c149c897c2477ce5024ed1348ca79088d98bb449eb62bd3f3be468dc444e5fec9448ff12ac92b7231931b8388dd6d1f101346724fd1f8891d4a51183a348f95eb10630ef1bad911254778fa7dd6b5)
(br 116
(k 8 15 0x156ed12e4d915414fa4fd2320a839f422b5932a0aed24683c252ab104689742bb49592b81a7e292972126d9786d8d891cb496a8b2f1762f9294b90f3f83a5562c305794e4bcd4838774bc151a20a932c53a1b430d62970b1368f623e85aacb14b9dc3c60a45d0930d63074aae414ed124707029e46b903dd7c8fac891d5e1289809a33546829a3627cf73f13f80853a25a33510129caf202c344a0e6f8289f8d29b11b4fd12ab07b3a93f3486928a753ea7c91a3626e4e23691cf60683853937031372713695a3626e07599fa362209f919c40a289558712a53f2129a8da4e29e7ea2c45da5b47d07f21c7781d644d93e7789527697a6cde08d77a6c424da959a84ed2b4beb284a55db150875d8d114d4e1f468c6c3e94d3e0a7030a64552733bbd372313a2ed2a0ee71246954dc1d62b5)
(br 126
(k 8 13 0xf90f94aaac488559771730ca7408a78888babc618bb24e2eab049a5656a77cb1412e916289d31429d0945d032f57b24428ab0c35594ec520e9aa550214e40884986ab29cd62aca743cd4424c35589e9b54e8522e1030930d569546ae44f91f4dd2545d5627c85a0f2d217011564fc5c4d9170f644c6d56224714fd650e1bd0930c42d2e1ed772d2170120e3dc5c37a126186f3fca8cd65a42e020813daac3da7e2f4b11b47c8fd3c3e4e230a6d079291b8490f47d1b41d862368911f5593e7b15f078bd652a20ec342441e4a41d862be2e2134d3e507b8a442b25d3fd5657cc65ebd)
(br 131
(k 8 14 0x20a5e9a24a4d1254bd41586b91925e8bb12b498629c516c32e822cf93889b3aa2abd172272979c45ccc57a85236a588fad9722ec8b38b150e30c4b586f909361b252aa90a92551647838a1d7610ea2c448297a64d241857a64c9495222829052551a4152310e4abfd7a21d2f25298a5592714dad48ba0a4a8950954145c8df4b38c5c4491e52ce24fd4b82b458a20ab90933892ac51054aad51a314b5648d12049b0b5909a29d14b82a443264a8496a205a28f0f697a4249425c5cb54a885ce44dab34b829c57aaf0834e88b96aaf05a92cfe43aed2a20a9d019d1a352125f5da5526274848bb61a552e1bd0312a274615ec943b99309095548954b86f4eb0c21d522628d21c7fa467f5e87f0fe309bc874a911414ff3bad5360aca125aa2e7f2da82a1d2abb10f95882a55769317a3c57284818d2b2b618eb68a5d0ab1)
(br 136
(k 8 12 0x14e2acee25da2b908730d0a20b2b2ad1b0fabb58bb4494d15788918668a355612e5788754b44c32263c4f940e568da9d1e29c8daac46d4e46d572f08d53861a3c9712ea755c4c4da2630c2f9dea78da1d0ac50bb4393f3ac8955844bbc5893f43c0c22e7eeb5383ca343baac8d8ef919d6874d85892b9ea0b0309e9b45f4396282c6c9fa7a58853c6e0aeb4f8d127e7724e97a7e56e6a8fa244153d20b5b3ea7c828871d60640e4a416029b3d854c4d030510a224a36b31b26a97a0b272364164e49cf74d0891e59226c891ec0a944bbe3610e9b81d9c8da5627e065f46cc454a5613f0593bad1eb5)
(k 9 16 0x1f29d15ec9049cacd13254e1dc789f32b55b148e885a5ceb15675cac559dcd182ae44f875cd4ea64ad49389b8190f1571342d0398877ab71340c649db0b4b86f32485bb62a26d3b44df2bd15b548439b42fa0c43aa5761da872ec828773bc82b451ab520a1ed2a254713bd0ebd4d8813b5052067886d7785d1ac36a1e6a10eb576a0a3aced415a28d16a5c90568882cac369e33d4aac54e26b0f10f14f3f8b90f077618715a94f3fac90f75c149294e628a74bd86f114e4084dad462962a745e6aef0256c2bd2c4f18f8952261e2f4b0aa298ad43bac5deed55931344ed21c4c5da950eb4a8fa688951f4824acdab10389b67e75c144aa3ac527a13725426061e495246b1778893ae0a1c4d10953d9124116282a0ddabd4f868a34c3043984f12054e3c58668b1414662688ab2c268c54eb40ad46281be621e5a28d2056b1d055b44c329d8a1a2893ad721864f9bc14e4fce5d6815ac1416a9f8185adbcefa68428815abbc68c15121025aa5eef8aaf410940d842128e9c5d7514844a8e22aca3315a82be5f3907998c9c2b64f3bd5e8926e9da5f155ebb442d7a585214c56a2f55e548890ed579525383c9533d2249b5acc5de2a443897b169aa778b251f1b))))))))
(br 129
(br 81
(br 103
(k 8 13 0x40a742231b4aaa43251a0fa996689d9929aa2c448fa8111ad14e84c93592bac1fd331b276236368b4aafc1f5024c91b08d619329554aec949318e9a2888a742592ad083a04d19491125288a2c2163a64a231b54892a233f0b29d0d18e881828acd859251d1356e231b2928ea4b0993891c748d8448ca99204759f8bb0eb1b22d0b11778458398e3310e244bc6368d089cc44497ef18d88b2b6a3c6e227513a468654a81fe36a956912c91164fe22928a71c4aca5465152aca24bf8da066ab51259f856cd43cc464e425519188ca46939f4ad5d88296b3f07120c8ca9e7f1175919515151a35113b391354ec9676424c32ae939117786554ad49da4ad11de21d526691aa71de105a29d4cd93a72928a4aa5199d9f49294e68ab636b1)
(br 100
(k 8 14 0x162cd1629d16d2233549d12b50b59aa544491a4a9193f4d653ab446d075a93a49c4a93656cecf646d3714d45cd4a5a333b4484acec8a9128b11283a7509af8b516a950764653598a22ad1624e8988b238a029b5a94426d6a569014aa5c98a2280a267e7f19a4e96a41d2a1f65aa12710f24ec9449a555a9f0895a853ab426d3a22516b59c93f8888aca5faff12a1f645a449924a83a74ad288932775d12ac30954da649fa469d9019abed12bf)
(br 88
(k 7 12 0x1592dc4fc8c24a9d328f24688148cb75aca41e67e494cd848b719b358d89f3bc4f853b34b577c6c46c9ac256ae90b74f9df259191b564494feb71767d8b75a85d2de77290cd2d53f238394421429b2777aecd156853ca5251361d57668c256a9719a23d6a54888b344451eb568884ae53eeb)
(k 9 16 0x92d449f8e991c24a278b343ad7e61a7427f612fd5f9287b0f62fd13713c636b520e928569defb1df095d87da4d7e20e929169d5b82fe0e9d619073a4ff0e27fa7c20e8b26e4238add6a0655bc94a905192ae4495075c98695186277073ad7e9d1164e8b7928928e2b783ad503290ea42952494a724a839d441d26bf10222ceab712317f0740b0d3a24ab917e68878c94ea935684eae41c4fe53adc4d4ef919fe12cff618711eca6a256e75071448f62fcd19295b4fceb9c8b783a056b1d0225f6b930d2a2fc8c8cb3f1727b16e54972516681d5725fd44145721457f3f24a3ed729f5689acfc8b045cd4d63fa7c1ed4e1ecfe17e77c6c8b44adc8d95f24f299f91b57c87428eb46c448b9224bfafa533f9aa04428eb1ee6a3ac891ed6e755ac4426cd15a861a74889a2b922268ad67e444cd18629cc35ba749a9fe889271d55b2233f5bad5122d52e04ec953eb90792764eb509ba7e919285fc953a1c49f97e815aaddd70504a9099bab4949f63ad169d13b4a53ad15f9294449487588a544393f46d4e21df6a95d83e94e4452aa90f644a0e9d6187107b4ece4e91121eec21c4579888978c6c344f11ee37051e244cef9895b51ce2808479c438ce5a31d20e38838c1d022743f9028b0e6388f6b768ca49ba469389a9374724629e53619f8eb1ed1623a98a247b8dc456a8d089068a1622829459a29c274a24b9fcff61895085288ff4a9decd5d93749435a7448d3b4185ba764a277292a3234ac1c6693a4a91a0d18ecfe0a890a896f2527f116687f2dd3aeb5f87b3ac9387f3fd6e77a24889de4c5237fa6c3b8652560e25494995d62dc404d72744afd6a99))))
(br 91
(br 69
(k 9 17 0x5fb14cd0a29d13a5399a5fad410b5a9457e8d16a2d4d21e4bf4684d94eb518a29d6a813185ac85130a929292a029d3f89d49a16bf07183b34eb1d19a6289b29d6a314b540892952cd079a6abeb52b4a217e4dc7499b3f4c536b51a2a926e4d5314fd37669d24de26ad3ac44194752a59a2228117e7517e8d628858a288937688e275122849a28d5685113b8385fd76327515d4257e8d4e89b2a43ca9c9d15a3a64251d374fe2226c5faa5a23a4e2750f27489bc2d7e8d0714f8bf4e87953a056b2918a5a9132fd5a0a756b343c53a56afe7e19a898ee9d11aa70f124b114c59a89ab4f6494a9234b511a4f9365fb141d52529ca244ccd38ab62a15a6289b5a98c4ae425fd345389b2b49d2589d574b529ea73b19a569d512c91257489b1dc71668d15f85a9e41d91e23da238b3492925568cabf988e91d34920c2759a4457e90c944ae427499a71839210bf62cc42d6434d2b2216bf98c445688566888b258a5ac7512088ab446b14fe49616bf25226278c764a1c622cd75a641e58a568a7688e2202539367d13671262ad09eced4d53b44a2122808fa38a7c89ab4336765bd1e4f89f9f9354761ea73d868a0c3e89d6684e9fd7e90c94669d27183843d4f2144c0e33f92b34194fe2a72585afdd64ac7490b5fce4536772128ea9aca43c7ebfeb22d69b3115148656485519d8852d66244cbf9cc7474871668bf334e95a93784cd4a688344e424089ba6da223ab5808830f31d53cf512bd0916289f29d6a26ed11c53217f5124a8ebc53a1f45e96a710e29d1a21c4d19fa9cf6264a7132c52742467288a361e3398ed6c5a8992d495a22a7389119b8a723b494ecfd120a7389224cb14539325e8713c56b394449b853ad4bd264244ee9d9fc95d705)
(br 93
(k 7 13 0x2127d2122c44687758c2526ad2a44497a5a8bd74820a7746ad4f20bd92c3c2257aef669050f2ad30c56c243cad5629b091828c52d50219a3c906895e94d2f4408da1ecf30546a9c448959e61e256839f4ad20a5aa244c4f23348924aad316a22c67e8494cfe0ef9f912cd314ad49832a7a5f17a8913f5ec1d060c63686d3cc3c5e879318ce36bfc44bbd3699)
(k 9 18 0x2129f16a10329257052f64a9d09bb34fa335122748f62a642d4c527652315324dc43d3b2b8292b2257aa72225e8792d509478b54f8771f5090f2b54e8889e488b3451d3b4acf24e92b9fc142761e9faf54e7b0b9668916293f588bf3344ae7eb15694d192750ea206c214563291d7054e8a5a565b13eeb1052d8c5335d751162668cd82cfd4e494669633f192288e69d1de5fa624acad1d2bf369130b0f21e4ee0ee7966bad321ff2b066cad62790ad949321b56282d44828ad588f2338ad3d9052dcfda22269d0c983a2627494ab4b74b3ae129308d11a42922c5538850fe4797f1b4c88dafc2fe36b5548316527b17e4494e49aa44992b0e293258b641d13414f66d4eb0c6697e1626697e9929d220bf4290d6a2fe122d53a131a6a22b54246290f23a8889d94a0b3f21c94f214e8891592ac456821b4466c257a8513b928669625ea0b250bf62b0c82b46a25bcef2fe3615c5f96282a4ca71d25897ec320ad19fa12912de7797e52c7487d58d1e1217e589f67e20a8521653a345891a8f3cad4a6a4a204bd838414ee5ec95d62c475414da9d2d8c52f45fb4468875cde4acd0b55889f02256b315e932ef66923246b53457f1b0828434c962cd132c59284ad374fb34c5538c5262cd688ef13e77c2c879de55c95d1d374fa9d6a790ea5892364a0a54d0b378589b4349dc80af56a414bd53a748396248d7e3a47fac4bf5a8e95e93748d9b093983a4b161a123a4b11e5a2ff162424589925ec959aef132264b19293710a1347d48c957a4fc2f50a48adf370c52466f0b68afcce9b)))
(br 86
(k 9 14 0x1354445c85cc459a9f17a3163a2f66a2e4cd88a9c144289c57a4c4f1648bd9e9d226478b244dd1f116688d0fd1e2cd4f87d13566944f60519acc4f12369b8cd9fc450ec9071262519a8649543ccc58a1ff1321e3abd5384c91a26b6b4ec632f9ac1bd325e88d9a88d9259fa6e99888f126b31649fc235222552517a4691b64cde62224eb88c2d7e8b0e2538948eb88a64a3883d964646e6a24a6d3ae22b16689908b24ad14c9e41bd230a3114cb358a043389a2870f64b9d69508f48832c95074bac421297589a2e95e88dcc491bc478a627911b41e6248de225c7b88a548a87f274f6254a4a627f83b348aa0e0cf254252eb164a6c7da121e228c963a1d484a365229cd11137d94f510952167a66cfe223449944c5448b4fe22cd6291d12b2467f112224448ebc50b4ca1220f29445f67f1159b91d4d5119f91d12298ca511ab91d4460e8b5f8971514fe52788f127e650caeb88b340a64ae0e6d3fafd621fc0f7253ecfe4bcfc1f6cf6699c41e6241d6244cb14bc248999a26a88d5d7e8b20e78a7592930513c5260f29517e494fb4265226e38972cd1071d972e988a4cea14e308b57889b90e8b88cf422d5d4266e4452a44572bf4689105f858b53167a49c919267fc2d7f31145a89def10749952212691c949192651dfb0798ca406f62d450b98892d44ef78c744a8ef45892a3a66d44fd3bde218a7797d511de8b1164aafc5a89b4a916cd0a7c8d27a2ba477114c8a8bac1329529e633d3a57a10e37a6c9328a0cf454aa644d5119f8f212b51839514445fcd636fb15194a6a1de36a6c33a5cf25344bbbde3251353293548dd28d92383c2562bb)
(br 116
(k 9 15 0x4453e252a709d46ce24951547ac424a9fc4532cd4dad41e49d92a1248d4eb924241ce28087ea329fa048cbfc44cd54e2144f94e3be3673106495327f19c459a28492326b1b5392123c77c6d6a8910a4e925345093f8aca027f5a9ec3391e3d93f16aef4048219c7b41a5c5ac1d36bd20e27c995a89a9fd0b54858ad42f4fe85a0c8a81fd6ab12f6472516a48d7b014d84eac526bf0a79a28d2544c93f48d0a4baf54e0e2236a746a148a8da7f11a25656255369758846d1b3520e2253f8da544d8854485319d2e26c8b83af55223c93a6423e6a9387b26b09a39093fa5c4fe364ad2e44516a90fe22d1e48d118388f2fc9f92a7f8da6d6ac31521d56a334253235361612a44909a69fc7b25e4e1134d77ad5320fa2366d929de46d0938a6c970a88b5acc6c673692e955890725c48e029913626e0e12784a0d2eb11064d923838c32d512a91199f92e4489991a9d7abb)
(br 126
(k 8 12 0x4d4c9439029d254498958899219a7b25d32c513205198a659a1074ca6c4ca164a51b67a2d7e222850c5a4a02bf20e0be22d9f118da5586a911a4c845a368511a4ca543a843bec67a0e8b4692b49c88c6d32bf54aec17efb10e5fb0d1a186c52544aa365217e6793efb10ec310a2150e24ccf66a9e22b9112565312254e195072522a662496029b29e205354d8cac30539c4898a89b41cb94284488b67a9ccb594393109b83ca46740425c7b33c895391b25d0713a339ed37594a87da6c4c9169f0f64c898a4b594d4e2a76682164a9b18a448fe6790126a7fcc6168b10154b0d7ebd)
(br 131
(k 9 13 0x8b1163fa6c418e3190fe45b14bb05957b1910e8d61868ca5260fb424eb191f6c54fae4888d14463a2fe52335212424c8e2c917e12a38b34bf9fc442f4e2254cda38f1484950f24a99a7164db5362fc9092a5fb0c9f07925536c917e2fceb1c6529891d9084acfc8b88a658ab51064a526668bb33cf14a93b18649cac4988f618972ecc34ad451a13a61cec0ea8324cc34e9c424cbb9185da0e76858c8b516a4d2229dc949296a0dabb222b54aa6430cc94a87da757a0eb1107f64c959a444a389fca5936d5a9c536b11365e8d112afb948d1314b58e8952d6224ec91af420c9558d342d6622d6431d17e5893f4386199f2b4ac450a2f43790294a226486f324b55ea1c618cf30e22236c364a542d57acd1157d9a22558646d6ab1388bd106bf3346197e2fd9a1c4655ed142f4b1334e2b52b6c509b0cebb46c4993620c8d1957751918c33ee521867da6c8b1929395a5532a9)
(br 136
(k 9 13 0x1d6b113e1d65f53ae4264192cf7d88b3accf4cafc19e998db0d520a8cfd8617e7f2ed9f1b1766799d623ac851ec44867a3cbb24d7efb30d7295075255325d8a71d60e67d3da7d7214e932ec82a6c4f931514388d141cfd320f32b49d1eeb132464a953976cf58b343ed7213efb344c31162fd762544db345dafe464ba6552234511164ba3c4b90a468324aa9b4a9ec54466cfc77c6e460aa7f214cd3d93f4ba654ec50975d9360734fa6cf2256cf0872fe622a50b6790b33d3e534584a94ebb14e29d3e42cef67a2c2fd1a4fa6e360f23be7e4b90ebb10e6682ee626d3acf29fa6c5d9365f90b6796b26f0b29a2c1c495224875d8bf0895dbbd1627cbf3bd371b4c92719a3acf226e77cc6369b13624f3133e36c30cf408ea3bc5fc2d328b478c508b44aec9a98a3150b45a5c89a0a4a8956690544ccd4598aa703ec2cc545a7c46d3f4391b4a8f223c8d8f29f1fc344ff3f66a6cf6b5)
(k 9 14 0x22c7b1d72b14cbf1d63da6cbb1764acd12469b5e89b276bb778103059f93b1d73f53d2b3c94c7593f1e4f69b13f82891a9a8ebac7b3cb458aa71764992e2ed0b6786697a9b136ef0f30b91ac4459861ed7627c4b8f645aed8a2ec8b5f885bacc948c1fd921e4de7b4dad44d53a0a223ad13ca644b9d705628c50f29f078b3e3a10b4d53eeb33e0a9d5c878a7c678cf82a5242467a766a750cf29c8598a9f45a0442d1622d362168b40a656a4ec4254e18a970e2cf4eb0c62a164c4970e2cf9aa2c4b89dd662a9b5e85a8799da6d0b04c4cabd4d8fb17a4ea6d869712761b3d628f09fa1cbf618b92a4a72fd9e314b933c53c4c5ca1c5a972bf468bb2fc5f8b562a7c29ca95a9315db3c21ccf2fd522053ac38e8bf13a5f8f1274a79fb0c1ed6a9f0c353b3e0a08761867a2d7ea912a2d5de48d7e9b0f6103514c4d19f93513723778a91529aa2d9ea70fa44890a0acf3887122a2fe46734d92145421cc4224e29d41a7d7a4149f17e1b67e2559e06d3fcfc46b3d4ec305f90ecf4aaed6216a4158a0ea4d502b567867aa4244718a9124947167a7c314ba408819a838cd59ea75ea2c41468a356a4ed35335621c4ef1defb1ec3ed099ba4a42ddf155ea6c5344aa8ecf4e91d4143faf54e28ecf58b0d1e2f444a9c2257a6288d112c542d7e8b0b79ec66a7d4e58891b344f9dec95a87f2d45aac4cd2de9f9de7b19a5aa257a1133b2630b1523fc8d7e9b112988b54784aaa44dac413ea2a79f822d1a7f5f8b1116a949d9ec311220a588bf270a92c646314bd41503519f88ea173115225563235f90b162956794d0da3d99f7d0de588894dd64a6ab30b18a9099b1d77aed331b))))))))
(br 97
(br 141
(br 130
(k 8 14 0x4a8e3595b536b5122b10715a89b58ba488a644d89b2c522345324eadc6297e24438ad4b9264ee25e774ac9b22248afd2a25e8fa345ca15a22e44dad4688a3388bb29d728d14655a442fd2249cbb88a542564e990914aa767e7b16a2d495519e2265761467722c953d8ab2649d2e49595895275222554e146b75bc2b2b6a15162152751c7c26d6a254b95196e7f1462f4953fa9c9a8c52e8b55b8b5254b988aee7e17b3549cb70c52dd236124e4286f2dd23511274c9721fc4caed8b110fe4590a51b442d54628da227eb51465ba7516f1ada248f976276322758a47c87aed364ec2751613d465dcfd6f0705ccd5621168f08d78a8d6a26d7a16b514851109a98c7f42ac52a2c44793671085a8a4e9509bd44accd4e21c53578a2d3acf)
(br 126
(k 7 12 0x4e86d33c788bf17ccf98aa43d83ba1c959897e4f4bf67ae51b3510e5f92a2744ea1c4da543fba40c28524556bf3d8a98382fe62a912f39a9d9ebd17e5388d5196122a21d8af154b245c93117e53b3c4650e5f946b942899262262a99fa1cbf6293f27a2a67e6d0a35c9ec194691369954b3d2b11)
(k 9 14 0x5da551d13621c9b22d52bd067ba51a47842af54e2c420512b516ab95181d9071910245a253a16a8519ea32c45eba53626c9e9367b225594a84a9629b11a173198f91e67a8c10a8326d622771f33d461173b11643cfc68aa2cf7492aa983bb4152bd10aab5f84e9628fb7842a322655262cbd4e2342566ab517e8ca6a9d032a9c874289521ca74caa59e17ebd1324dad44beb62d49d67aac5650e21e5e5f897a7e8767aa4ce33c29c871bc5f9789526d9e8518a314be19c8717e5e21c9b67a657617e2fc4ab3d022a495888b509b2559ea97685fd345ac5ccf58a1422e955396a08acd52acf58a3c4084aac6462a5922c464a6c1c495a8ad40f7459fb1622993f87d2e4a72349d2542d4ee54877255765387b27cbc44517449173d93545c4a953239f9fc3b93516246993178aa0e8f2224093a444571173d9fd2abf51bec518a35c8455467d2156209d9f547150895b92f33d467522a4fd159d95613c8726ca30879b9069114643a9e9a2b68b29c9b1368714ea367a15523b51d19276838a6e3a474b9b29d40faa9588b720456d9ea98e8812a4d10aaaca3b6576a14768bf8e86d939362fd6f2506932445d475b4487b9f83ad6ca79188f21cbf28cb167cd53a3a4ad9168f11e2fd6e9d1625fa6441d1e5f83fa3c46b3c5bafd1623cbf22a7f3ba8c4c8e2519d25f84ccfc38cbcee9b0871fdd24c8873a488932bf458651127f1024cafc4753532b3d46193491464ccdc749c536a95a8ab0b52aca723d02872fc548bf08526eb33f55c444e94e54b258af1)))
(br 135
(k 8 13 0xc91565dc9c2d4ce9b16a4aaa44985da5d317f85d9372380b1420a53a5d1595882cac4d98b234cc942665ea68b5264a911635a74b1090a2e9a5365f0129b059d94b1f254844d2d3a8b8989aa74b50b929e7f2f13254d34488e268c14628c54153a29e9af995adc4d90953d76274a926c4e8875496c588864ea5c96854bb4b79faec3b56a2ed3d133055b867cbd3d1da9554a2e7648505045a756e58c9476a0a2dd62b91161c52e127515d85da4c76a2d529595c1c4c57a64853b247ca74d610b59042d657a6f1195ea04565364e9525ccd453b250e5644e9166f1f29f93a810ca4d8b93d88b47cd52a1227889aaa4bd98cbc5e8974c66a19438a3652153551952d7ca5656fd)
(br 93
(k 9 14 0xfd1542de0b3f1d27e96e8b1024d4789f2815184892af91f2814d5fb1723e22d9e3a4b112a6297478a042c63254bb446946b79fc1c7e9d212d4a8f14b56282c444abf45c92a969fa4fdfee9b58fd1e219dfb6314e5ccfe5e3f496c9d3f25a2d67eff5b8679dc12a8b5497c07d1c516a97f99e6713662a5c264956287125493549251c43ba553631454936b55bcfe0f2b1352665e4bc5ea13350b14a9da4b47b5ed45d225ac55b8f124262a64908c578c445a92a8c833cb5215485cc858b0715213241d632d4252a1633526c588ea4caa56a19c4c90e3aaa29acb44bd37095eba6c619ee903a96e7784cbe4e2652518a78c4478848a9c9962adc4a84aac4995a89aa32a8bfd7ae99fc8c2a4ce1364858b3f33c4a98a908950cec55467f1112d10f3f54891cb58a93cbd3233c84cbdfa2132f095a5dfe2569b67d8c4c9195889524cac87194a1d520ceff4dcfe0e2a454ad48d20e9515225d2a2a48d152b512e9527cbc8b8b549453c467e7f0c6204132b533aa488a0e959fbfd46fb)
(br 147
(k 8 14 0x2d49d4796f2b11e0f94ea3e4a2a49d7ebec4e84ad3a84be4cf588fb19e4dad53226d131f32b888a97e825536b522a19e462559eb112b4daa5d218a5aa64a92263e6569d5b9fc2ae2618aa90c527ad4b17d92b2ac5a9624ebec4156a3ed6299928952c5134ae222a43baf42053a957e8ad8fe7b0fe2c59e9b0f71315211e4ac15625acadd2972a24e8fd3b4b59f83d9122559f3527e3f62a679f24ea04c98b95b33cf91114156a445054acb4679f29d03ad6dda2564a19eed74c26261e23c4ea4053267cbc4283b9ed6a3e52b110a95a92ae99189125c7b10a4ebe47696a4a8752c491a665a1326486b408813aad61213d3b2f0815a88127464a54f984c944689d4093264bf5f6a3)
(k 9 15 0x2a496b147d91f4acfe4d92d23d8b2509489b4057b2d26a2c4bd4dc26461632d0b690d444d56a7111684a34a989ba47d87fa3d2f95bf41fb15458fd26a7ec54f98b854931a8916b51f29d097454f93f84ebe56f251094b876a2e2ae989857e4a979dc7ca2a7ec5df63fc3449f2f1fe13e5f3503f929264eeb51fe95748f192d4646a31d225ea97e96e3f4b78f82fd3a4f0ed78ad47492a11a953a4be26c8547d7ea98385a953113f45aba52f13611a3296a4297c712555307090a153213d3a1c552b79584abf4444e91d24abf5ff2b04c8f64dbc62217a7b256b107b3fad495aa45a97a9b74c8c62829e42c59784cb1429d8b2188821d7a254c588cbdfafb10e4aa0a5888513cb1a3a3e2549b12ac5115314ba389d21c52aa9136b1086162631eeb618e3e2c50549ae6562f5051364448162ad44452924d0e9092aa905a90c8cc24e2b17dc1d2e1353e50264bf44d481325fb170fd0d6b715240ae495279155fc1c74826d2b4d15294ba5fe445f3230a4a4a38ad4ee10a1f47127a7438871468feb54081c49e3fa748d6892544483a228d0ae5397e9b2227f4a853c843fca4c556b391fe649da4ac1c5a92b115484e97281222a908194a22957ebed473f)))))
(br 81
(br 117
(br 91
(k 7 9 0xed11240646b5212928ee222890ee911f43ba75dab90a78da462d60e29d2514e653f8b90889f60f252d53ecd0b976851e268b10548c94898813ea659a1f4494d69f1098d947899dc334f18da268b4e8814953713a44647011163bc4d6abf)
(br 90
(k 9 13 0x1052c4a92262fe3683a344f82563692a7cd23c4938cf89c94ea3c50120253a26d11315f9e21eca711ef168c6d1a2a44690ad111a42ce563351524f8d119ef14693233c9f29d621d49992c8c8e92983838ca51d22e8fd7e7220f1d0b983ca55219e7120a5520a4147133cfc23c772fe0b2523a23cbf33e0b1b938953444aa128511e3453e578f14259e710b9c7e02539724fc82c6d1719a4047bb9c7c4f95efb3891f33c8789ce44dc87318bb47c9f2c268b3ce3259aa0433ce25c88b8f951938af27c204565e2719a84f5e2959393d54b3e3612a8d23a21e7694aa60eed22e89a3e247452c44a97f1fa884ac8c3b9163367f1f4d91347d2323f3946c14e71458ee1293893d0129d0f3f548650b978d8c09f5c9eca7b1c5c3288d4a87b5c882d4d4f1b2a633cafa3c4e6a2c53f0d1589012657e6786325a6b4fd5c11471679944fe028d846afccf899ee4f11)
(k 9 14 0x22e8da044d9a29d26a45c89c45f2ad0fa7681d4992367f1119e1f49541e7eed54891a0e8d111469627f20e78a22559631f1271114a92738c5df2cf56aec9283ee22ab2228d222991068992aed5487c92544e2249ddaab0ea49d2a4d64a9f26a88a269ba355a2049abecd11a2851a3271a2f111b071320d69f938814dc953abf24e2b49d2884a9ecfe5784d57f25444ad1353b8a6c9d2a11b9a8bf93a3e6313f47cee712a4eaed55892a553526a928fb3a9354ac4492a2246d259a89ac953b0524e9a9354a93582878a0b271e25693b359291920aa5c9c8ca0a46de3353abb53e13a56a7c42b4562b92227c9224a89540888a559e13f4da0483a553224b290fb5587d3453f111261fd024949a9194d623174fc157222d2522612a6393935446323ed52ab11f46d162e5a24d64a9f102888419544464a639391b11b4ac45234d89554a657e0d115238c5ccaf9085689f64b4f18bcd48989fa05f68bc144190a25a9abc4fb3a8d13ed1714e7dcfcca44d1782c443ecd13193654c6c4f9f68b91968c1d62cd)))
(br 141
(br 103
(k 8 15 0x204fe4d992588c926453936b16688144454936c94a9114748d0e21f4714f9a20cb614452b270caa6931648691f6228eaa4204651929510271ac8d10e24a912c9988718e864a24205127166cd56af11092066a2b45366eada543299a2fd2a9929e2242453bc478a74cd2b592fd040afd3a26d1704dc95027d29cd1588d1224952728d26e9c9c468895888a2a4b5717e545127b40c9c214816685fa052a38959102cd448af3c5a3355ac14136429c5522a52a22498ab59229c9aaa2710e29f0f153a2c98a4e07198882f19aa54569121a52a4f54ea95abb466911569da33476a22954c827ea791c744c4f14687121266a2419515b090466bc5033524298a2a328892b63a262954cbb49aa629e87d2b4893491d27af110e993294f115a87d27a4453532ad4196b22062e0fa42a9e462d49b29e6acd22e24b2311b35a4ab562ef)
(br 61
(k 8 14 0x11141427e6a8123e444fe8d056c9d3e2ac5aa655ecd0ed5683fad502424b53b43c5115aa349fa3e3fa652a2b49977aec82a22408689db4d8f91123268c141fbb67e3455e222750eaed778b509a9d5e21d5df1d12a6696b111e288a3219b5b494fb27ab53466b051de2743c9e2951e2b5a8a4a4442d697310631fe6af13abb53eb915a4452a27e48b34ad2548e414256228291d3e1fc6892a9b3f53210589a2c2d49988a54d146afc688888ada7ed182b348289f1e2773abb57247453c14ed4e8a71c48d13e5fc74adc44ed077448e2224839f5022350725f5b10a66cfda3055aadc3b6764c8895a86522415efb9a8f17eab43f4f156afd162d438ab53e3c478ad47d932bf0bf7d8bf78cd52ac9)
(k 9 15 0x2e46688d5d8a915275132cd97829d6abb2e4fe2048d2657e2453efb04f538c92e5da688775a83eb34d113ab924aad1d2b54fbc44e8ea5a8438d620d4eb166bbc2c2ef2b2f15a8ad1e2b5468fb16a2d66a2b62eef3444795e0ea29d0f2345ddecd5884d51a5bbc44c4a24088358cfc5893f41bbcd176871254ad0bf6689b5a88723d5a2d4ad2fc86fb3f426d6a21c8b5684dad43aab486f164c545c8a95a8bf4c89b16aa9588a96487720cb91956e3f4768ed2d4d182adc5496e4793eb116a4f8ed2d552c91285bc148b8cd2de0a2dd6ab11525ab24b216b052345a868a357e54a6411b05a38a9236b291ac4162469fd761058c9529f5cbb449491205fa3b552c92768e8b5276d18293b4c5dab71a91d11a5d9725ac14aca46b107f5d972ed13e3b4b554b249d89f9fc68a771f7694713f68d643b4d19fcee0ab728c1c8ea0a0fb3460a553f43aaa57e0cd849a27dcd43ed2b110eaed1a23a99b055c8fb1dead0aa7e952bf1115681ac6388bed2ab90f18f91e5788f102af93952445deb513b1d572ed558b6cd51113f3f91ee91e2a71de0fe53a048e8ea88bbd6a3c477c743ac4552bb262424fb2d5022d622415a2bf46877ad45a826e7e8f99c889fd2a0c674c45debb1fa4d882b451abf4c8ef19a991354e99b09344b6838a066a888af4bcbf8e9350ca53c7498c45deb514e1dca75a8b53351168c144e8ea2148d68bb56e2768ba349d334584a4bc4e253ad42dd4e8b1da245f616e8d2b62a9f0fe4f97e7885fcc41fd6af193a559289)))
(br 125
(br 100
(k 8 12 0x458ee9d25e9da46cd0eeb51325fa5448d3b4ec642560ea9066a2c7cd2c66cfe5e13f928bf4aa6c66c660f090898b857ac59a0e244a2c389133f276af5a857d169f95e715693f9283febea6a2e2545491b5f466533f08118d360ff3154a333b83c544067e20e2033b8aa34cd5791156bf43b8fd8a84d92f3bad44693f213254aafc0af2598ab4f61d4cd27c89a024fd2abf2b43ba72b544935255390b126cbf4e92b2524a27c630fe4f9ecaf9892558ab5f327)
(k 9 15 0x91a3491ac49a9152be5210b3549e5e83a0426b2daba7f112221d5f2829564c91541511222995a92513f2195e26cef92c5424b274bc68c8e5a09198eaea5cbe120ee31cbd119fa5c45e5a081328b238c164e25b3524f05978a89d622f924620ad18c9364b53f21d520ff3f31c1d62cd10241d524252731852cf67f2be2e26aed1da88d5dde0a93aca45492a4299b113b44a9a3059f8891115482d65b1177d5c8488947889578ed77c9c569a2102b5214ad2552e414ed0eb1144cfd564d488a0a2a44ece66a84cfc76a0b2724a7ea0f4b4f92710a2155a9710a216330758ae448e7e274fd4964e15a48d3b273589f8cd2b49d939ac98a2a3f4a99f90520492bb64f47559234a44959a1fc574aa6c48e42a90ee3593994c9cfd4c8b52a47d224839fa4093f88a5413af99ca23132227ea9a535233e53b014683e51546c4c19b514d4c72322e45d1a22aa6c5dfb4b1fa4688acd48d22294bf6e6335351731991cfc4f8ee9fa9a11b354154d4483abb49991a2a2b48092a4c8592569292a75f32749afc469294092724b3f76821cfd25588b5254a919a814144fcea41c4449e0a25aef88a65122c6630ea55a52ef1260eeef5584ac843183ba4c9098ddf3f1193f48d279de1624ccfcc709b9cbd2e1533f24a4957e77c9c264ca488ef968ad256132f7c92f0cc5b458c645891b739f98c0ff17a585cc667e9383895222cd1da7cab4a922241d02136955690754a344267e3f93f10ea97fac43350227e9b4252a4855293a6646bb))
(k 9 14 0x132cd08d2c6121c4b976a4a53ab4b50ea5b9620e25ca4ab1568b15a9dc3fcfa212755c92545c93a65092a2f1668ed3c48d10980972424cf38a4b35223272023e94eb75aa048b94e4c83a87d8a99c20cb93ad453f7688f8fe4b59f5b0fe3fd629b5aaa441e528893549dda7c8789d49a96a813b59e40484be47cbc4426a3072a293c451a20f2125af14243fce241e4233de241e13511da7c8f91ee2274c9d32951154583b62b353bd560f9345633b17e689ec66a2c6487b455095fa343256a545da1feb52fd56193153e516a90891ee462d62a2ad520894e9ecab7c8415128acec44aac2459a4156a7b68888a0a90a128919af90a74a5f2345da425931545adc3e516252b73d8769ec5aaad72efab8970a89ff1d5acc47fc5468be42659a5abbc20a769ed353f87b454f95b8b1265df2526a2e49aa52ef4b81dd725bbfc4cbbe463362ae9a58b124c58ba48a9f22531548dd233c9920a7c9de194ad3459eb1132688813459eb50897789758ae4264b54089d3b89aa2b1f4bc712bda2b7ad9ac568cd2dc66ae43e8ca20b3944512b50cf8bafd023b4b909e3263e3f91167ad424a7f33e2ebf4a85ab248489d7696ab7296bf3b88b9dab9779ec5797e77888ae4889dabf1dab74481c64b1f3bd2e4962a15ecd0631dd26bf7c90514521335a9be5391da58d5b8bc445a93a4a97e569a32516aef67aae4f13))))
(br 137
(br 117
(k 9 14 0x2f51d24e15e710ab2be2ef115657b458af90af689477dcd419e815a92b5c98a2ad7e2d42ae4e51e16bf1a2116ab5fb153231462abc1c4952768e49b3c49c5fa3ec57c845afddaab24e85898be58a9907f3152e26aa3a455e25c3ca45563153542d16bd56c9433d5657a3a2fccd19a2357e9907696acf55c9c40932c5828a911eb109ba3516ad0b18291f43d7a10b531ed9ea71473dabc2e4b16788b5f87721e5fa2d5a24ecf47aae6b1b15e152b11172d64e8faad9a12b47d7c85abe2b47b8faac958f622e3aa4d5aaf5c85499a1ed2a24d5ab911e5694522f3d51d2b4aac451c47c9d5612b4712f273dad59e2c46692742d2a46aac4591ea915f468775588d45ab455e8a0f6af13985a2e8e995fc441324e9de4e0e75325a8498c8bab88b132459da7faf82e48d48af447aac54a4c8a95228f5d2bf153c58a8b5789ec153504ed2e6b2520a4c95645929476aea5838be6a73987851e4a9d0bd489ec8489d76932ab21621690aa41bc4f448ca3ba649da3a2d7eb7)
(k 9 15 0x11277c6c5e9928d8c91ee22af24a1123bd5ac909acc65ebd1113fa8ebf8d8752f4889ec4458a2627564898c6d155eab4548a9a99214e6763bcf685a655e8b03e485265623ec4ebe55abf0ed5fade4e87849dda82c94689de515db112b6e94542557e4953241466a662245c649f288933570c918af992d2d5afb57a4c7f9de42cc515a62bbe4a57d1f3fcef74856c4ab3e5a90c4444a2a3b59ee910b928cd8885ea2515748895b8769f2b71dae90b92fd2a62c44b23bc77cc4f91d3155887cade135718a449a22fc859de62a3c3458a5cade4a3bd6917a89455d34b578c5162cf1de13268b15f22d59f110f984a3e24c9d5fadc829da4557a256bd588bd315f24247c99eb106d3b4f933d63254c8ed4549ca244c9da265a2f95b9351de2c5db3119a62be4cf88abc5a98a18af90f967868d8d272f5690b18a990f93b4e24d4ed24d3a85ab64a2b4c519a62a6449572ed19e3be5a4ad5eb53462297938a993aa70af44ad452ce657b445395309f5b448f92258a68a2c276ef344b62f424df2c545ab4939099a8d122d8a334b51f280b1532212539cc62827a9ce24ea2d6f2f11d78871314cf828ad77c94117395e894d448eaa4ef4ba2a544a967ba61e3145496e2a57a62a2c7793516b1196952af045cbcaf2fe6a2a453adde22bdda2d4ed29c428519aa22c510a0e6b721512bd77cc417aef9a8af3bddb15147829da274950ce4e90a5795339a344284792a675a95e639a823d6a68c164e54c8f1dd522d55377b3e36ab))
(br 145
(br 93
(br 91
(k 7 10 0x83488e940536bd15a498cd2b466ac4bd4dc9416277568215026688174a6d7b090b110144af536b50ad335f24091a2042063a33506892357aa718a668da0de9b0ea832d4668913296a3e5013cb150214ee92d55215a19ab544925314b5359fc31896cace62b490994d6a70a22a8ce1bc6718d9a2d455214d69b13d87ace3a4f921effa98484be659fa0d7a99)
(br 76
(k 9 15 0xcd0ad334c7070e21018ea256a8119aa2a12808328ce9b9286795efb8daf41d60e213554b57e20eaf0c6ad3c8a6d15594248da124052d2a9cc444f6aba36635a884c6c15f31425455890615eb131c1d1a0e6650d64b5072231b3995407f96a1f2b8392d8d95c8f9fe24e569f99c8887f99eae2fc1aabe0e8d98d369515a2d5023a441a154506f1fd36b55e833a6c31abc18d365893176c6ca2a03113a52b27088a36895a85acb4e946c96c957a0f241d5f212ae3d9d3272221622c5ff5752e0f2d46d2b0b25e748418c67d4289b25ea720e74a0cca21cbf2a2e9083748835f9d45389fd15063ea15da0be38a1c6517e3c5d2755688d9fc41d7e2aebf4392d19536630f9a28af329cc9305f5f9d28d92d46d215160e834a82fa542fd074a87f9c55a870953390713474944fe1b497a366343a6d6aa90792d67e87a5a20254cb6222630f24363222908bf26e033f1214057b2d978a8c3c888755497b2d8391149c438fe2fd64ac90e4dcbc4dafe36c5)
(k 9 13 0x54a349799ebd05f0cacf2fd2ab11621067726d1954bb419d199f8a92c42d552cf16aed90876aa4b52c64e17e2556226d9efb8d8cd314a72d4f71103ed1ac509b38af55e12a5ea6d6a23684a169510e3b4c649892af4ed0eeb54d896beced25ab54248dc2d2a71588fb12ab543d1b22e254b110ebd7d8b1255da136b1136875a9c5530708c842d44a267bb5525a89b1264ba140ee714dad4929da18ca28fa83a1d6a41e12955890941c848635aa5ca920e80a4a256120a27176901525075aa6c449368ca9d7ae9038a55da2222a5da9b09b7d9da953a8f946c84c1c3c6362e60f3d2fc2e4717688729d522127118aa77ccbc8385a9db3125e83c24e23b5e23e622954687693542e4a21572770c6a4a4a0c72f0c7073ba5c1de12768849dce20cf329e27792a6c26d0b4388ba124fdda6711796a130746cfe45c8dbeced23697a0f0931a55622547ccbc438fb3b52b510308ec30c952e1c438a1d36107319852a4bd1b53cc491216468953f89aa17254b8951c432c95361094b8ed425363ba487dcb51983ac57a0e31749441e9241c525db2f38a4a6329a6790e5f909122ed748a5a1f07589dc1ddda3ec979d6ed4395174aa441e2e234f90852365e83ac6121f28899d077d87111a78ae493cc43291b0976a5526ad)))
(k 9 15 0x41c4c84eba4bf76c9c6299a3b55a5ba0e3bd32af1625e92d569d22dd075785f9db1117e80ba64e1925e89957bb4334995b92d4c56a2d52d4c57a262bd3f8cd9bbbe369b18a3164a12abd2c458a4d5a2d4b9126c58882d5329b938c53342a249617576692f12a97a4acd4da4e99092a659a49e5e44484cbc5497e4a99b5749d26ad039a5483b182c59a5e8cd4ca6c7b0ea24d9e5e8a94cd5e4284c1d5e1625c9fc335dea70f6af18a5f8bf46962075579ec4f87f77ab59216a5897f270c93f94ea90ef338a757b35323bc779ccaf13e5fd1c7795ea75e84a8af66a645795266ab42fc4fd657a8567a6e36fb26a8598a5450b3157a0e21c4911852abd4d8cd49826e96bd3344dafc5fc2c5a8953354e5fb153216283172629624d4c55e99ea70cf2fd7a9b10b24e7314e9b5a89520d6249d0b5ea7c2f57e3c43c572ed24ebd4f8cd33c4392abd19eb14dab420d5262842b4493af4b54f95e12abd09567ac44f99ecd4d86696a628769b8cd9292a9b20d7e998d819d064da545685490a57ab4939e27b4aae44c885548831ec4d88da0d52994a89556afc56856a7d720ad4f9367514e8558b344f94e2fc4fc9d0b3d8cd12a2349fa6602bf4dad6220bf80a646299a4057aa709b26602b516213f4d5f842c8427ce64dafd7b091f21cd7a15a5aa7c992029d13a244855ea6d7e66c956eeb))
(br 73
(br 117
(k 9 13 0x22ef962a1c22e7108b994e2689e2c57cb348b92745c636687f6893eb104a99b293b48589d3ba57055c8a712aaf10f23d5645d2b53a658a2a6c524e545313c5da4c972953355b250b112b338f69516249c78cad2aad5d92d4fc4aabc588f14b52a2348582c5c58a4282c9d0b5c87f33c8f26a4d5059c8a91c4389523fd4e8a29c4d55a6707f1e5727b9fc5c56871588f15cc9d0b66c44314cd0da958c63349d3bc1532334315324ec164a09f1e23ba760ab97689491d82a4b3f20aa6a4a3b43b69ab909d82c94ef4b14e1c4a70af40ae60b2b0669c5f27693d484b1a6a4b53878af4949922c1dc9f93bb616b70a91519f962ad076cfcaf54856e533f45c8b9325350f76caea22be16955d81d525769e4b11627692922e76cad1a3b5524b61695042cfe324b616162429f4ed5bc15721e42656e579522eca94a8955cca468917344e292c74039d2cee995b8713c49f8e25c95392a049557c158b07)
(br 125
(k 9 14 0x10583ae4c50852b488bf5075c8243459799aab2e43f5de83d4d8a0b6bbd5653b1442afc64832993312557ead45cfc4c855b14bf0bf468bf94ae5fa2c4cd12abf25d5b2707ea2e5e264948ca254bf46992ad0cd64bf64e17e9519a9925297a2ead22f07a58cd1926899a4ac9ca919a334b92565ead05fcfe520e6952fccd9a8cd25e911354fd9a7125f0164bf445e9653462ca67f07b988924af933ca68266427e9d6627c8fd67cbc568f98889941e424d51132425e22cd7ecac4c8cd568fd1354164a7e86588b34ce1fa54a6468916ad978b14148b83cfc0f9669532f4c8f94255a20b2183d2ea6af10554e7e222cd222c509fc458a4459a670574aa4e7782fa55524b58b2f4c862ca4314afabc448d2145f85cc459a5317221d8a2052912f4aeaf114a9116699c6285166a65fa5cd532e4257574fe22cd054cff3f778ee4b53f36ac49f93125b114a89fc459a6722293a12444872e44fc8aa6bbc4fcaf9c9c6e62bc10f112c52e1fe43c44b19f99e1c477a45f32d1327c96309a9cbd5a0af95a2f4b12152e5e2fccf18a7eaa34b959292435115b19242c59fdce0ebb)
(k 9 13 0xa92bc7b1274a98a9924ea5925968af78ab419e5e2227ca6acd5783e64aad254b95fbf42555262a4a25e4abe55a748928e2315724aca44a99b3519a22c994abe5fa162ed4956f0f15a4452a224334b15698a712e495a7838b34ad3145353f33a55322b4e92dddaff0b1568a9768a5c5c58bb4e22a2b19290521e4854daea6525057be5052c68a2be97170acc3ea2ed4a8fd20aa5c5c4a89554bb5730705c8b93160f211a276c540fd92cad2e4860f5322a45e0f4b121889d219b4f17e668c92362b177e9314b52b0c54167296c5e0f635789b8fda7a2c4adfa990ad8abb44b92d3f4928ff5bd2e635312d88a0a4b5321074aa64ed1734f9590712a668995fbf62f635d85fc44e91764e95e928bb2fccd22b2917ec98b85dd2ce91114c55ecd2fd32fd058ab57215aaf5d8b15b8b71ed150f6bb22a3dabd7e22497455d2ed11e5b8891729774c164f0b)))
(br 65
(br 117
(k 8 13 0x22eaf212689daab0ed5ca7c769a2b10ed5588f97eab27d7a23c68afc68a7d628518a27d7a4150b5fa648595227e995d876aac9f5c8829c51f45d0b17e3459b1b58c4408d42846ced32a95f84caa57627495414334ea4a89cc2e0a9f5c93f09f8c9522ed1b3b15e8b8b9132cd4fc2d621da4c90aa9057d1e622be730b5ec1c5f99a2e60a415da414952fc29e6acd588bf1565390b26268cd53e4257ebd14e5f8d14f53eb1428539051dcd12753ebd31482afd3204aa5299252ed54afc3b552bb0d15f8cd2544abb4858ff054fae4344b94e885ae417d32bb4a868a7d9a09da157f1f1154acc5dab113e4140ca9920a71b6ca536194185627117e855489934468ad65d1059ca042fd059c8bf2c4b998bb616bd8391742c4fd1f45d2abb04fa360a46d171624fc1d2ab9068aac9f5c91f1574fc6c27e0f3f58b362363)
(k 9 14 0x8f99c48952b71da228c545a14264d19f93fad8993b63e3b5472122f5da18af168d6d5e7b16e8e8d1889da334fd15eedad8ef22d4f311093b63e7797e1fa27cbf4296ebd1de78a0ac545909344ed20a76a134757a243c58a669625e9db1526283882a25074584a903059f9de264204915e9633584895136bd0b7215224d92ab126474a0e3a62aa976877af477c245f895414bf469055e96317093c5d7e4448977a64838e9578b1455deedb188d22f1141492ac42453158bb4829174257a445054ca26a6bb0e93f51668883c94d1a99070ed90ba4a7a2efdb19110af6697efd0cf588d11ed5ee91154f95eb72227e96e45c5bb445bbb55eab9388941c2f60f2515ed10b1648589fc39a7c3a4f6af1d2ef5ebb413e579debd2b282b149a89182afe2e6888aaf42255eb976aae363bc8b13141d5790a4e3be36992623a64e26eaf3be36ed11a588b15b917265122c4994b8e908d5c97a4cbf59f531de17e4aa34bd45907048cd4814abf62e4448a8bf93ba412ab198c1dda2429488d416724164f4d33c7e8ef8dcc43292d4a8ed0ae3b4be9554c1d33635dc2c9ba4219e44cdd762ec851ee7e2e496a7e5643259b159dabc4b68e162a9094c548558c667ebb838871565c97a33d5e26433cbd9aa224099d075da549aa3215ec993b35fa2e49932412abb83ac455a3c538b93fa7c3354e2acbd2c4995dbbc2c444c4505c19563dabe3631483af483a5c88921838c517a951195e99288b35faaf27e33d36112998893719f177eaec668b92ac9f176b14289fb345dac4c99885c99a5ecc466976991324f84fcd5315ea15121725ea7c64a0aaf83c6ea6fb))
(br 57
(br 169
(br 117
(k 8 14 0x938344ba76a7e163346512a6f4daf48586f4dad43f8959370587b143453224e9f5c8829d480a656a8f22e938b529ebb4c8bf14e8ba4e85ad449d0b4fae51f1102c4bd9ac3d4e2e49526c9aa9d9e14eb512a4e53538af53e44488bec929f7055f83b5055c8ed5aa7c33c955a98a5ca343895245da233cbf4a8b517e95a4ac51e14e38b34d12161da9567ad43892a344829c44c53695a553e26ca953af482b15331b09b588992c4389294c6169f5a92b55c5a8b52760a715c8b927cb15fc1c3f9212c47696a4953abf9384298af916266cd61e425113b63622c4e9fc264ed909628f1da669215ea7e16b7)
(k 9 15 0x111234bd2dc994c422e95495fa24a629c4978abbf52733a54a898aa74c8993b5250f296a9d6ef91de768ed1da62bbcd63bd4e3b45e97e850ed8f94e779525fadc5ba643bca75ba2276cc51210a4aac4748f13f466ba502215633514e5a89d74c145392a4c972ed6788d2c458bb4388ed4aa64408b588a0a425052128bbbd7a14e47d2a255df4d4ca242d4ed549053f4e93b52a3b53612afd3bc4f52a4dbb532cf5dc6c5e84aa4b074b47499a92bf55e1d2bd18a1d2ed5e96f4d1fa5bcc44157a7e8812c5d2cf93877cc44164a98c1c58b3e361df1b08b932af3be363bcaf5ba241faaf3beae971fa1059ca045896a68cd636cf558579df1b2dc335fa748bd5b84399a4acc5328904097a95335fa1629b236957487edad594cb3d770b20e7e8908e2bd2c446c44958cf4d87cb36221f29b14ea9242cf97a646799242d3284c1c98a0e678bd26a649c433e6a97a043a9564cc46aefd578449f2908f9136cf928cf09b7ccb477c265e991322f4994489912a97af59efd5d82e49aafd56850e23252a68a645c9de2554e4be12234539fa42af4c9076af4c9335de9998a245f937071392a277cc453cf62e23c85828c913658a3c4c5da4096285071b0962989fa778ef1c498a5536999789d1029519a710549c4d15e87158a3c11a5ed64e2409a256562859ab3e36fb))
(k 9 14 0xf91565388f9feab4a9ec668a71f3174a89522eb94688ba5453b357afd1154aba429e3e255fe3fd12988629c466a9c7fa5e4b622957ca6412b173b55226c76a5562224c516a629c48f831aa5fe3f88898d5e954cc1c5aa2282874aa5da0e23da545aa6c889daa9469053f4ef33caf1daa91fa77a9d7a0da1db518399e9510733dd29b58895224889db310e23b5174a8fe57c1c3b52a8bb3c8899e25489a6bbd321a3353c45c9a3050b53463f1112a5cbb44c8992bcef888af3bdda890efac8fd29e6a16aef8885e932ef76cc45e853bf4628855ebbe6a3bce976c5445d622fce91e27e895335d2810a742ac66a2e48ba54265facd12a265deb58889bd442550a38ad4d1828565314aad474ae5dacf55c6c9384aa4295abdd245dfa19e4d5deb53444a9315cbb42e53e2e59e2e4c57794e360ef4792d83883a5656af05ea55fa0eda6af4cf74c9c3b57a3b56a2c4b5a49312d498bb52a262b577c6d360ed5c912ab10e5888b3b4b574aa42252b4c4a7b3e2245dfa16b354add2256b183a544a97a3a5621df4f67a6c4a9394484abf4ed3be6245cef6783ed245a98a7105d444ff9687fd16569583a65770b22e29e569b8629eccf4de420898b94f958cf90a657617a62aac55afc112bd33d2a5f9174ad9aaf17e22aa946833a540a33556662cd5e84452b314c9174dd9ebb7e81626692a5c9932b85abc10aa94684ad2a715884ac5c57cad32bb838132b12fcbd29d3e162bf5ddac27cef4d85e94d4cbbd76630bf1fd3e578c92f54e7b12a8a9122157e27a4451295778ef5391510abfa3aac1df3108b4a9df3d88866d4453cf45599aef12a828951c4896697e8b9a905137114d66e2232d20b390bb2e60a5888926c54a2c776697f35a3b3e36fb))
(br 117
(k 8 13 0x1f68bd6462be535033a156249d7eed09b5e837a6d6a2ad8a0cf0b49d7e2f4f90ea43cd4338f15fbb55a1daad1322060ab522e938ed48462c14bf85aad1f250fe5f95e8591749cce17f2742eae49c335571747c444797a2b55e33c679dc4f4894295a214cf7da7c2e4c52c4cd1356698b05ad858b3c1c66acd7da3d562d4256222660a0e2fb58b3482b142bd023790f7684abb55a19a82c944f99e9542af5371b18a15b25132955f89f216af2a57a1294ad5242a5458b34c524a0e2af408de4ac82c6ddabd4dc1c2e59a6285e95abf1e2cd92a12236f14056a2e5212c424a8b83afddab7)
(k 9 15 0x20e9f1015495abf29c2b58a33d6a33d7a2f419b316497aad53c6c4785fbb4b5b188f0ce2d4ed47a5ccf24a90c1d5e20f1f3bc5a99e8b05e99266c960e2b4d167abe3617a67cbd070cf97892af60e8b13e324bd478a9152712159e1deb5324bd33c6df69b14e678a733cbf4584ad2e8f3a4fd19f571115a905929da57c9e162b44d95a71222c52e43b51e23d163f4ed57cc42a57a3c5052558a8911657866ad5022e43350242ad60a2549aa3caf5888b2bc57ae5dacf8daac8f9fe5147493276c84fd1194d55a7e9355655f0f9787cd65350ad7cbb6ae1fe8910f53a4af95b84dc44ad3f4749fa1fa88cc5328923e0af92bf4939fb4daba5c495d226a812f5facf858ab26e9f9372ad2127e4ad2e7cc96ae18a4dcfc4d92e449f32d4265e990f99289ba7f5988829c8725d325c8ef2fd5711ab8588c588d65459784cadf2f84ab48ba6e4dc88caeae55c5a52e67cb44bc265efd7d88d2c4991722654e2652b3d1727d94f1913258ab45aa4a828b5779f69b111468b712b114c84dbbd6229cb9255db3116a14ead4683a5deb545c3151afb88a0a1fa20c2498a7e77bed7a2d4ad937050b54d90e71222950b74dbbc82a9d328915a2d458beced548bd1f63ee8eb122e7d96a8116a2c5f73515aed4a85eba48517a3ed62ad04a9c55aed4db3e36bb)))))))))))
(br 94
(br 85
(br 121
(br 87
(k 9 14 0x84909456824fe0a4250511315ac8749229b093c24e68916a8f1128b5b889115478eb4a9135908f2264eb708984a0224a809ee7e46444d124ac062a22dd735b795c16b2b8a8fd8d8779ee2608996be50112a389131519afd8b8449de69974811725a89526cc244c30ba5133584d6c8da324664a48475c4c6291238c644a9d2b527e20c9b1367175c960a465211155ac9c4552145c4e0245525464329721752a404ef44c9c2549b92a331b1d616e8945844c55df1384d1c6289398b5912b35389314f41c52a62a4b157c9251128abec8a8952e59b2b465fa2628c93574a3447b4cb7848408ea8f16e89115b09c43293f45cce1171538a544d62ee980ccc8a96a22cb5388e912a449844aad43898a4c5214a90544a2cba20a8ea4a9723a53c9b92bac22d8a928425128b8cc55021ec3da6c8299a74a0c2ea2424572418973ad2a4d87b17512611d23a51e204eb4a875c04e944ad448832a9f01152c53a51e234e225c38bad2a1cd128b9a89b13654c8abbd130911e44ad44192b44a2d6e48480c14e9099ba501328829574cdd28b8ca0c308a79a5169505f4588b478c53da254b0b)
(br 117
(k 7 10 0x9f11213d0a314d34a854c7d4a4bc6294b1f8a84e91622d4b1f89be446d2f4866a4bc97ab49aa562a89885a7c25d5a1752a4dcbe4b091726284a88326e4f3f18a51c5d204e32f10b1c4ba9f92c141225ac167e41442d2a82c9c24282c2e4e5d4f84096a45c149508b388c5116714094a4f1165498a5d9783bcd4225164d54e2049b929a32104f45c4c93a7e908a59694d8a8a712ed12d45a91a8b9aa563f01)
(br 105
(k 8 14 0x46498a4258c9490a4a98a544a94a254ef14b258abe446d0b9889f92892c2c95a4aa095998c54564f9b08efa0c5d2a09b254ad2247198c544495b17131504ba5291540c665efd22ea39155b92f484959a889214812c5210979aa2b2f8c816a79255a290a3c569594d52a9f09e4584bd4c6892a56a2cbb2f9289eab25895c10b3db5a966b26a20535288951159ea26b31b09535c5c0b5a393d1e56d2f2f77c244293a2762e20412e278bb354563e0bb354fa242d64e8f9085ac5417c9f99c5c409319ac2c988fd1334bc945ac56b31f4ac048ca4a27f258d84793e17cd19fc0427df250e7f25938a50d152a2b199789f97c93a2a97a3c2ea7e56116112429dc8b3688522c9aa7cf62fcfc2f916a5048572809758624e90a549fa42b99292d485a29718a3892a80c563f05)
(k 9 15 0x2545ba24494ef4a8ef44c249ea4a969594bdfa2552512b3513e8584cc424a9b3898a17d2a0e25f2dd13150ef4a96ef916e27cf62e4c525477a25fa0cd7ec7c53bbc5048d144a99aa7cb7988a72571f18a4aa7c62881212b74492aef8a846a0cb925466bf456e4b050cd4151a4892afb1fa0da8d244959a895455022554b2f1257e84aad452b460b1f0ba4be2a494c3344b552a3ccf1b28e2954e18b053f5158f8a742d4d4c43ed35a3a5f15478fd1fb5919a42d1f9891f29e2b354f8fd09e5496f0113e18a5d2f90ba79018fcc44951d4792f47dfa2a45f2168ea5e42e9e8f93e02a508c9c4b74488ca24928c580cbcba232929c447dfa8596ead04b478bec53c99a23c3f63e5f4ac542563e5498a314fd5296ef999901062c1444bf5018f94c99874c050520a44bf63e833ec629fa0e98088382c7e6a9f115a391d3349a8892b5fa3ed8b159993520ac520a66bf63e5f9fa2c4055221301495fa1748111256c55de15277c565604e9a253cd612ef898b52629ac2427d5b250ad92bbe162d45d4844250140c74224ad77a4a26e03150952b5458acac7788eba5218085aa6e0a22dfb1f9f83b8774fc9e10ca9c251e424175f64fe12fd2fd1c4d8fb3450122698a030946844c55010859a880d2d535acbb09779ac48472568734d8736184d913015a9012b5a31f25a7d9254056a15a9f84c2e4e4548c9024666b0928e4f49523ee99ac04455213a602a9119405252988094d16256b5af93f0b0ad4665e6684d4ba4fc950b1497da5698a03152031f4abf66697))))
(br 116
(k 9 15 0xac9da234a97fcccac8b57fc3c47935469174acd14a89aa3626af0ff43c186870b14385cad2abb10f95963109a1aec768b7242eda1c3e162350f8987e97419e3e7795eed0bb829350af9a9022bddafd0717690305a18fd61cfe367b1099a9fa76853a15fe21442ccc8ea1298c4c2d56e76895bfcb7989ce1e1ff330639a91947499cd5fe829331414d6135b2a62a5061fea999cc5fb1b1358091d4d5fe20333424a913580a0ab7adc4c90a56988b7a987f9db318d85563aff08f98bb53599c2d1626aef1353b4e6fd4143493584a3a16aed121a5a373598c2c769099a89688d9ac26b7135788da6684933968a78ebfc2a44fc8b8fcd49aade66476170111b4ac57d4c2bc87a3eb7a9a6b334594efd1fa5b8632de7f055da244749a96f0122e8fa32fd101203690a677478485019a9ddff0b9988f41447bf48c87729ca254bfc47a0a23e47a0cc37e8ed2d4c3106d17f99e36112a914e2e4ce8508f85a0223dfa24b0b4041dc67428a740516fd29ccc7e952262fd3391714390bb440b449c9522250a8b85a0c2dca945c4e1e153226173344c89889112102ed8cd4cd185a0d5e404ef1dc90a8292921769414949fa4277bb63683054cc5217f9192248da1f41205fa116890b74590a47cce8380ccc465fe47d1b7eb0d76a50224b93191b35808c37e8a9bf61e404fd23a90b0dfe12161bfc8f9fa87c165642490a56ed125ab895d5d0f31d4c3c89b578a6494928852348929cd612425215ad0c4785352880a3caf9a921464204b147c95da0ed98c845292a5ccadff338592126a54ccc426c640487c151a25a47c05528592d25b0977d6c4d602153217f89ac25de24a768ed84d2c769ff3385cc62697)
(br 126
(br 105
(k 8 12 0x21e30c61ae476a26373117221e8538c94194898bc048b844c6e6210a612e48b922719282e4f644c5e024548ad2494ae417c978fb145286117d5a6291b0a31544cc45c8611c55b253cd2c4953311f2b87876cc442a6b2513592c0616262c324a98bb6362147b8b931176226670f0448f6bba1c5c5da2a928c3186631b0bb454f61767b25e8629489456371fac880a4b0b27e7794a44c6c1addf170be8d9014c4a52043bbb4f71fa5a548b84495b518f8c345e565444d86156d064a0c34250369042cfd22408ad2054b531225292eb98c887a3e8b1725682e9852a44c248f9368ca56c398cbc3391538881629722047b22a7122e61b1461ae63e2248b97c91122b922e718c8a52544d972911c64b05)
(br 97
(k 7 11 0x105122459f24fcbb8c92f2fe62711761f2718f8972ec8791f2fcf6739587317e911c64a12b5d92e4acbf4597443e864b65646d7e7398a5425cf22757e214792a4429466246c4a94b2b21e294958dcc4c23e487cc4e212eb8ac31f25efb1491c65f2b0a79fc6502c51229894a8782fe3687cc4e63ecb0c7c99a0b190f282cad2eb922e938bb4cc3dd2e3e233331094bc9c8caee5e26e1e4cd7f01)
(k 9 15 0x426931f282849df191353be8217f35849db31202424ed98c2c2fd1238898cd4ff4a8b98b94e22498a54b976cac4a4a4cd63695a4e24e7115e5fa54a0902c524f018a8579df1b256cd2fe62fb11f5d9179390f2ed0121276cc6c647c9f99b19084abc8f27d9a4257f31084d263e424ef8c89ad050919a77bb663638d85dc5c8299b2718aaa8a515e89a48cd98c6c9f99b197da0c3b47387a2e4048790f76a3e23c731025392a0297202a524ea5cc616494928cd76c642b44f8e6bf929db3123e506563b632424ed98a2492a3298a963619a4c4e6af1de4650997aec19b35988a4d650925f31449254c54b1b7dd4c2260a66853a2e769cd2a43c1e54a5d887a94811e52e530a587c5c4495e5d8ff203354bc245d92b4961eed858ed212538b976d4448a8212a4257291504ba29d0246446522b9769ec46535849daa0a24a89da9288cc3caf3be82a510a4894a27ca5308cd3fe120419a9cc959debb26a52b354e1de8715e9511e4f95ecd76cc63619b3f2fc7797e9890914d84cbd05939cc8c84393a5c2b8861ce16af106425de1130997aedf74308b4557e668532c315928a52fe0223c43ca6a5256ff296668af5fbb4458893999a5fade624951917e8f8858ca2492a32a511fb08bf47e92253619289119a718cc545295a448a54a8309175911239adc95bfd7e0e2215726d172512959b318d889464ad0c5224adacc7cff24a8c8a6a2a8980cbc38b344c417cc6774acba0613391f38be4e650c80cbc98c6c98a030944a55764542b4898484a9dc47a24116719fab62b5912a46d721c632cd11511545d1cba4644492a22ce31576889203159aafca4a3223256cfc8984cbdf733)))
(br 91
(k 9 16 0x44c4c4bf44d5a122cd44da21729894a8ab36322448b25622e661a2a53aea6cd1d6bf115698d31ce4e75c4e4a2628a9c4146628914ad1039a6c2fdd69d38c9642ed066a270f226d327e3351336c6e32194a5344a68898e7311073d8d931295a68990868c6c345161170b98ccc29268c6d122324cd39a49219ea2438ab45fb45171312125e4cd499ccc5122628b5688923da2d38abfc4cd4385943042cd51544a0cb98d8ad1152fa24b96985fa96a1cc490a7ad3039a9e7b1b22b132e444d22ad7694315b25097a7a8939906344ad27a89a1c6c215122262a2c2894555f1377853c6cb090a2167b1322a0f2919288522c45a4626ad11349522b975c2418b5387887a133d45487a2aad11f8ab1525999d6345a608545c74a0c5445516ad14e2143897f3945b144691548838ce516d107145871488714ec9626f90a515e5fcfe3646c20cbf424ed12252b4637191a27ccaec62bcbb0419a26d176899f8d152c6c26d0248bae8625650e328911e4492b234913889192b441d69192889295a2b9698d12728b0d1699591a32d45a94504914488b6288b24e9168c5462a4a2448b68be42265e39887a5e893b8bf2241066ac545bae27050458d689978968617fa26424cc5dc942d68692cc45797645a674d2fc21f4352c161643c425124d91721031c3e870509ca2e66bf758535434488b2a48aad51f211225c891928772248fa1c15a60ee27b4c879f2759cc75abc4cd5e43c8a8857cccd16266b50ef090ae2fe668b75cbc4e9d611eb5345a6112b53455e2a6adc3c3e62a09b152966b3321e2255e4cd7eeb45ce62701)
(br 86
(k 9 13 0x26275c2cf908b2ee5e858898d91b2172575c244661e10b0b7590b5d87f9db0f7c89290b1b14b85a5c3be8e1df25aca6a245dabb26a929593b487a4b3531bae13431194d6362367dcd468b1446e930b7f91522a1c632fb26e8da320f34b2fc2462a19c98a92794bac64b0b76875d15154d49ac9436886759548aa6a8d25e9f86d25c899a90b4d5fe46dda3b5357598e120bb38d0c496125288498ddb270d1529fec57cccc769f23b4f94242790e91758c53bc8ad8c3bddb0b1ff2d26a44875976a6244b12868977c252e23285838c6e6aff0eb11f15859198dbb444c240f2a562be517132324541e53f4b11f1312eb19292f25e8b11611f2f3cb4410a3cc6e2aed7f89aa249aa3e89a5c4bd1b589a3150b11d686448a1cd6622c4d11df1b8abfc3d8914487b12289a1bb44d65e12b5912aed8f88b26a89898610f2d126a9192bae12d3)
(k 9 15 0xcd087157d9c47ca0ac50ed9886924481122ed8a8c552c2c30c90ccdf622d093bcc589884d0c93c4c2c521848a520495808952e4b176cce169709ac06668988b424414ce50d538491735021642532d48b808339175382a944892e45bb6170f2864566620a25dda52d4c296022c5db3385871212988c58a9747cce4b589abc848f989901415353b4a587890cd424ed152c14214e2295a2ed85b4c225190959aa7c45e8244e6abf282ef7d830e6a77cc461889cd5f7197f88913e7789f3be1622cd3255ff3113e7789f1d69526e172513e77838a7c5dbbdf6286a70ce4d68ea194d4f67e837fc65da1224093126b2575a548c858cd51a3bcf675ae408244ca25fcd4ed989152425fcd6323bd591a677d0426cd33be82612a2519ea2612224758bf09fb093554cb7a8f215fbace3250d317f15389432fd13190d3448d3528a7106bf75ae60a17412748974859a9ff311279a8d342a244a88b2bc23271429b66221444d0b0926321449194849c99a2a642ff12590c2d4aed10b315164ada62448b214b5119116c534d0248ce54b051057693355d477da4a1c4899f6a92268295238c650b226af2128ca92425de3fe62d34490b3bcd34a8458e3053fd8a272af1f68b1fe7dccc31516c320a3fd055a87fbbcf2d368c551f1b))))))
(br 93
(br 127
(br 86
(k 8 12 0x85a36fd0a798983192370911a448fd3150b11558bbd2e42cfd262b72163f582e945915107439555854997a44314fd43862d34879e88b25c8774cc48a9074394997896a3a9774b04c73312a53832cd5194390b464c54b92d0c248c253618a972923888cac4c11c4768727e21e365ba9c8614e4dc548aa128ca447693584cc45252e4a94ec131c8c3f6621098cc556221c8dac67a304a72468dc2442d168d894a1c9aa2d82fd74c0c23683a5612295da22a8c877cbe12c14c41df2f84a2ab14b8264fe33a5441e1276ac5364548fa329125e2134983a32c11153c87197846bf5154acc516d3)
(br 116
(k 9 15 0x266215070723a5a91d9aa2441c7f2de8a829050b73be5ab54488513d99a0685994428cb2323699a470720a8941a6480905464c1485014590b4653340d0e40c619fc3f8ce378c32fa028b4486926489242651165553f524ce8120a98a022249a9da65908c33b4619db3118676a063353133a690e1fc3b4a2a9266b790933808a93bc99add033d41a942f87f42e024b5de2025ac2c81bbcfa4850b1de7eccc85a33231de85ac5069720e18d2e116225075352884b0485a5d2b41d629502953f298ef18d123be7b2f1614f5162d512b79995108ea666344cd519112b79192313d5bc8414a8b5bc660629491887988ef52cf496a6a3f535989352a4ef9ea24528a99028344c6636a713f8d80a27696b4d90a13351fa19e13314ac7696a27a9ac251252c6ea62433f08327ea72564227ea4c1c8ea24e31b6192916220e6238c649dc841c5864d6131b819094fc8c91b19e4210a4acc612ed1019f836bb636102b784cd4809019a9534ac6720299a887d10653a02895bcb6469b)
(k 9 15 0xc52166292a2561276cc421d52528894c4224c590944811c54f190f927b094152a988919a71d243056283e46294c4498e5a18e3b3330c549361372d62c8e02254c512182a26369911262846d233ee4319419314852a48cd34ce0220a89216246f92430569a54485f2c525e82a4642d234263a4cd0b12d859a662c8e43014c822ad34aac4419214588aa0d0ea90fe339864051d455a69b38c1c97866a1253a24718c8674ad070ce46d4f314a8c3252a88a9a1e62992a21c65a8da9d8afd01a70784cb483c55054a877c0430cfe34d0e20ed345a554a3f49a8ef8a865225fb310a63be5f01236978812148982c654ec108945906224305a6808989350144a2c82876c86a62028b3b67a835293d414829f44b6024b4fd099a466b96c04cdaa9015a9514060a8920a3c90541b15322a63360619b2346c64485f28291ac50d611a45cbc359173d99c043f90627b153c895c8445643196684ee330382a254e46c80a132311981c1536b7)))
(br 141
(br 116
(k 8 15 0x20e8267bf4409db070fd4d58240c9abf440c1512a71378287f819377e87d0ce328ae838584320a7ea0c9fc0d0e475030ff053f4505faef44a94109414a27fa19039386541e1633ca5778fd283051c4ef448a51fa9b9de65569070654160eb107e9966242cfd2c2ef4090b90a95063bc92c0d0510344bf54e990a5769353b6121fc92bbe0610257a24a533c419434ad5ec182822d82af2943b912837e8ed41490c2c81906fd83a542964a3bd234c5da29c9aa2477b3e121da732624ae828913141986a5186a49251c6a61cddecf7e8b12049f90289102a5162cf8288924aa524b3f1354492552bbe0648cb52066196a951865a9da710a53b4fe57a0e0e9b)
(k 9 15 0x20c2c49541ccc4f4fe9a8c314b2519aa78c84a99b352d49ba7b41282acc95de2b4859de9567c0c9aa4e48e32232c15791967841d045794ec12b5defb0c15384d8c153c544c923253e89902627366bbd6e0cd5bbbd0a9b16e8e88516eef8aa6aa74489928669c1c7b29292a7a538418e6ef57b052a494b111ac11de34cba570ba496466556c241c44854a3bc52a46654dc2c4dc1e4a13648adc244b13ea145382c4cd77c552333d074d9c6324853133c4c6127b28685c1d2a4544d90ecf15f232628795e455df0b24a50e628cc1c778a9cc4ba26b31466470956bb48c8c5399371c51209929e62c52e85394b190d352b145386552a240cf30489acd4d3531a06ad43838c644d932538a9adca7294ca115a0a6ca72963289668613b44c4ca5d26a14a61a0935505024d4ca89077d65356093133c29e6a97ab2c1579cd2afd1325b8f6122d38399e10ed320483ac321528b7106a5039a456e42a6c428a560a9e3226e41adc2a2415ba6c438c32de6ea510a5b8b760a9c0de4fe12b74d8833ecc3528fd214c153c65122dc4956e9b08d5ba9c42c87484f640d6ea520e065b0ce48952a658a294539ec67a0e85084a0512504b1102a3c860e2428952a642be4e30e6a1fcaf21e866985794a4715e7392b052b05))
(br 148
(k 9 15 0x3f4538814dadcc122a5880f2654ca9c4096a4390758a6e4a710b1389055b98226c4b94ec110548840b3481c1536b71432dd0b82a664a7d212828f91d70526240c264a0be71256819ec33d0233ce2af7e8fb246f91434be63094141cdfa3f509213614c4ca3f50595882cd481bbe7aa7084995064250b3ec8a9fa82cace63e50991abd822466310960a0c40b4c698e22e90242646b1071619a6b583a54a3a46828af838a90ca991074c92a710de911198aa0e817e905122a7a824164a9b11aa7071485f23ad0782a656ec50b1032c2d5e3e90553a052e20e611c482a0e49606b120a4ba46678831c60e814d891c2c92c0c2467120cca1c56b071039f87d20e0f054c90b25630617051629593703206919053b686859fb074aba43ed0742d09a182dcf28b18e6607b305df093f5076989712a7b2168b24681a1c99a069187eb4c74c0c49612425db23989849294f21dfa45d0f41dda7120624b093f477ba52e3f50912584c8d2ac104b93725849257cac4caad)
(br 64
(k 9 15 0x20ac10b58aa0b072568fbf4859de40d6e76a1230477c24fd4a8af194b538c947d85d4e60e19483a57417eb148290b242fb41582247214160e7ec6484a0a2432b2333324323838991de97071496869b0e69524e50d638f9de49d214959e8319f23859692953f41d2381ba41d69527290b160a8083cc2c3154a256c526dd70542421d0ba089b32a0a5ac064a14a56d233ae5e3ac75cbe4a247219ec056e46414f1932c949285794a83206a78cc158214a60c944854a91bb44fe3248c8b2833f0a53281bd06a58cb047992c0c233354960609b8ccd525859454d52591c244ce3e30e468483d04d9b54a6592c0413725466060c6af12ac1083338a6a5212cf85c15d220b2b47c47d2b82b1443e568fba452c040ca7167895608329070b52c944389b25dd2112a582c65fb532028293d4061242c81a7e26dd70507798aa53395f0109b7599f099290324afb119539254ac244ac418c681cf52a29d13056084ac045384a99d5f15132298891069510541b14cea525e29b3c448a74ab05fa42d0323a57a6485a0a8186199c3f94d1227a1be3241493c2ec26714d06a52121066752892c2d5e9520a7ea4681a9dd226a8ca4a4f62b0324a449d3090a714a8974bf4858449fc8aa4a8ccfe07051324254e4da2a3f51d23ab545505448a726dd64cc8ea168348d0352c056f37)
(k 9 15 0x4ac25050c57c92342c7d84c942be4a77a12264c57ca0ab714e3ec928a72362af912f98a4a3bd4e57c25054ab043892f62895b0438982af4abf42dd2384a0a0cf41a6467a6c679829585ba44498a928eb33e1616a891d6951d63ec96128287599eb51bd2f24b2380882a5480a0a448a19f709405054aabc4d5238092b829f6a7609230a991c05050894c92b4ac2dd226467982950894388974aa4959f6a77e8ef48ceb256fd1d62449922a8926e47014141de3a6567d31482a253211277b35370b5b82be6258c2c2bdd7052470919e33cde26cd3918ef0ce45a6d4b010eb48e02136eb828cf4c44dbac92c8e132f0eb858b12472f06375d0e12ad19a3ac62a3292c0e0a20675a47214bd0580adc978a79a9599284aabc25e890c6959aa9c20690a4e839a90b96a96022949a95e20d4a9526a496865b9038ca9e0ac123e106a527e99918ef48e128292533c41c9c4d58233d330985895264504950de8392a0a21c8322e6aa581ba4a09174251d80845d03bbd0421e063ed0701528d32168fd4c3f8fb41936ef40e6214c8bd0c20e2efb10643ccd9e45c5ba649aab4819177da9c40d16438e946506a560bf4cb37)))))
(br 105
(br 77
(k 9 16 0x42462bf48493134445ab62a0c2ad7e93410aad465fa4c4d18a9c47e8a9bf5158386f54e13251fe7e8d184bbc34484a2aad26876a061a2b584c6c84bcdde18481a12d19292341c4cc96033d20e2666e2d4e21f30742447c0e4a2a707246f380c8487a120a547c0e4a26210b3177bb492c0c2256b098d840d1f1520c2664230c942d62a929c44784c96b3f48dff0183830902c51fe71405fa8721240d014264a2627fc54928688c29f42c2636131345ff15075a0731329ff0956890c04389028dc549189f9b9024f531496370979856bfc32c9496a4af94044087146dff1583824b593fc3c4c5fe40c54496b2a089f3d91226229298a4b59a09854b1b13e099329848152c7dfa9518a688629a2f33f490a1e43e3699a48f322b1b388f313233899ac9d652c6d2a2945a94a42c6c0718ad2440c852a6291b68bcc30d8afd8f89cbcc48902fd11f799fa830c37ea2a718c9410fa6191638c64c502d4e315a4a520614ca06821ec3fcc2991c642958391f2a6485ff07809071079092168a9452a0f61242809220a9d2e0e759bce29d09d489a241d033ace3291324d4f64e4b583890a648515e4f9c5d6484439619098442b454b1b92c142d62a988c38c848cfe5aca481a764a48c12339c962a345252060a717984ac244c612ed20e3e5a305212838737cc953212326a929841964b033f8ff4bc242122bc6cff3fc555ab1)
(br 91
(k 9 15 0x10911b5293156972fd2625c8f968c749594a4ada208b989a28f56c541955a132733e9090a2fd3e51e13afd5cc948ca4a20f257c8989a29f266121fe89344a51313451ead8a811629a5168a962aff22af91a2225254cc248ea4e9188ca3b3348d274ec04d73d0d11f27ecac9a9f243e565b47898a329295a911fa7ca947ca74f64548fcdc8a9c41c60e3e95b254582da3c848b97e9f27b07f9f54a137acbf456e2aff56a2cf222aff04b51f2583a2af90a5a9846e6f3144842cc46156972fd1254cc24d72f14a1829d21641a66022aa8a91541d6b010f94c8f94ec94e21ff073ac7ca2a8f11e3fdda1828f92a9422ab580a4a9f1d62366b10142dd67392a64fa3fd0110647a942961642d2580a65a2264a5425351194c616106a50a598ad5feed06b276837f8ff9bc543a96a5489d9a89f8ac05125cc841bc28a2e6223c8387d2b4aca62897fa2d5211222c7b47c0c2b44495a68cf516ff5289a91ead2661223c9d0894c88f2455b0914a116a5988a58abfdda1d64dcff45aa423d6a3fe3a991071dc8b40e3a112b522e6a9d808988a58aa249ba668ac04515323fd4ad10d11c5294c8992951e1953b257cc4c4091e4ac95bac494f63fcfd7246c478839d71b3ec94939ff0111e8d88f11e7385896a2692d2c1558257c9c85242959f2733587343d2122692c0d16d14c88f0818c9f48d88b7fa243fd1227f1b3fd06464a4cac938858dc951ed12421127f2168225a90a2420c6ba0a15a2b9528d11a3291193e9121c420d827368c6c46da23453b8c88acee02ff20656e4e424ed344adc9636958abc641e47160c950185a3d3e4acf941c45c64266163d9170114a1ac8b08130627599e927246028920e759219584f122771232ba0ae53b05)
(br 87
(k 9 15 0x84d2c4f5f31343c2c27d89a0b2b068a960a54c82b45db0b24a988ef849253b4b5344389a31582c6c224d15286b256734a895848689d7138284492b090eb4a91368c16362131b1019192b7c9cc39a548289e87db0c4df2808c984a3e4a990d69c8c28a86b4152222f2d49461257154a837a44929a29d4189512a4b9ad321948a89cc6d2982a04629a222492b160a4b53d10544e5b6f80a743152580896a4a9ca44486ce92a5e0ab93d87b242474d74b22690c2c84a66a99532427ba586b0ba6498e56f91252d4d18d892d1c9cd4e161ac3e9326898e562427ba5c151f071137686523c3da2b1b1158d9133dbbc495158d89524a975cbae12ad0e24a89540a362427d12ab54789524a9d2560a72507db0cad1f1508392895c952147c1df222a20e992448dac64a7d1199aa2a46e7a8913e4891ead05d9a858a5c9192ae48390b46e620eba3a6b0b46e4a958488f11eb92161bd3a4d5255ca5602173212421ee4e48617011153e90b84c6483953858258de7120d3a41d3f12a42d224ebad723ad3f8dc9423689a48e21cc7f42d2a07c974a5b0a3d1b92875c950b5ccae0af311595898c56364ec988718ac6eb246c5b25673109495727b1158d9ae5e46d0b2768dc6420eb9489611bce325048c958a0d66f4a86b1cc975ccae0afd)
(br 79
(k 9 15 0x3cb44ad92a32ed1122c4e25652b030fa2c55a13dadc55123acc11a27b4ac24184a5ab2c14abf4688fa44925112d13b4e21dd3d0f242b4468c949283fbae566314a1fe565b4ac14254f6416564250575901414ed85880c2c42d06d10d1a592345ca1a031f7588abe4abc165640482cacd185a558231445531286c195a55fa1d691a567f47c8ca569ac2c4d6173779858c9420dda2143ad0a60a0e1224a49506c182b444c4997ea0ac508512542ac62a4653d24258c9612256eb829f4415a224a98bb468a7b0913d4ae4b0575847ceefd11f6895992c1492a7a5248368c2582958d9cc1054495a5350d8210e4acc5197e8d116349042c55a33d09ec251256905455a31f132212c14a91222a85305a22555b31112569061c48376841a15a3198dbfc1ecee1d65d41868c95193fc928c522533058d82562ed12664191222492a0e424952d4ac0411780a327b46d1222f01071ac8df254ac15821a29e96f92c5c419124b4b54ac044a98a22e3247c37c9e02071ac9744a8e26f2964b057982567182b144660a892368591224437b0656957ea749d845c75159984f64a4f45b21cee06243014140799ec960656e1248602161adc960a7b938f33f5034165613176bfc8c9a210e624c4d18a8956083cc5513090f2266c14abf442438bb4d18c8d115b378d152b064b058d9093f43cc95011fa76931304d18a8c180a548c927988ed928a9a4ec180c8445492a02c19a9da0fa68c94288fb1952c16168f)
(k 9 19 0x82a0e35a36c11054056a990d61ad3227a9522444c6c6b608809fab93b4f69d1078daa48390160905405321e6839fa81107688f33f58a415129d18227b150de2247d42c4e0eff52862a2a80c1c40642f354a2c98a4a828c11474cd170780892c143fd1d6091d83c0421f01a68506067b83ae53a22a7ea0a90c6c2d49e24489a747f819ec09d97c4c4eccd4b27aa603460b25adc9d3781907243053f4a2a6f0324f15959ac89843da32520b19b4892c3c81a0f2120b19a984549a454a2890f38aa047ca0ac19ea2d4a8f2427e8214d6f324a83a3c929ee02484fd089a476740cf7016188f0651464a7b688609f48aa0ad1314609fa950c36090768868c1cfd62a747e9194ae0a24a4664e7b1ae064143067af9898409ec408331bd828b4ac4582c8c1249bd053f4d68c8829ae43538386292a8b24e7b85a3c2628cbf43e933070fa41d2ac11058390560b44d61827d182951058390560b4516ff24242ceb12590885c86ce9f9ee0e13f3ae4b21345e610742e632511947cf695b0dfab952823cc580885a2e2b0711911f012e642f354860c2c79835c1532d120a4550512f2068b09798c322683c947fc55051077fa170960a54415e6b958892c256342c252c13460610760b25fa4bd13324244ba7b1e641e6689a2e1222b314949544e168f113769a28584ac24fd4641fb3342582c9262454ed58a270b3591f22b314f498a3e8ccbc2132f41e3e9512f1559cc2e2b1345bfc2e8de42c91a6aeb3189551497cd5253d87b0d64512b0b7eae55a97)))))
(br 97
(br 141
(k 9 17 0x829fa9d1074c5faa913d0929cd3d9ac150760874ad53210a0da2e9edfab90e681a253a3ec475d276c1c748855c98afd54a1c748670e94658240c8aa32fb1499ac159e73105678a4cd62a7f5887b0ed139a9a0719314fd838829c4fd6799c3b4f63448924e3f62e0715f9a32546606cf20ac1259fc959a28c9124641fe4a8cc14fd608fd20719135829da495fa8cbed9e734e8749fa6299c7e8ff3f5d21953723321829fd4a8f060a54899a84a91268c143460a4150374cd43a5059c9134162a81c641327f09f1f0ca41c3c8f82b1474931257415ed2afd528f30838ca0eed17e2fd8afd17e474a57f91d8387120dfae954a2c2a4b5388874284dd7e3a54a1d33f7f8bf22ab127ee9b795c2c6622fe4a2127fad47eaa5d241c7ecc42d4e2e91235fc94875b3388f2fc3a51e7fa1e570a94c8890aeb542c7c828fd3a552cf45818532a51fa81a1c829194c5fabf0838c9a240e4a38ac484852a660a7ea545a8b11a2a5828a57e82d5355496271255fe27e0dab19194b2581ba4fe9b10e478c61fac11da829fa85044b049ea6292a159e10a6f7fc0cb611e7fb04849fa8c9093fe461fa7fa1662424388d142c148cbf59e1fe9aa33051d24abf583510e9449a24565622632490c58a9194d4b7bf5824163e4644d4ca8bbf59f2512b76a0a33c95cc5fb0f3981376f4fe4a2328523e2b030857689540d3f74bfc27e8576842cc51908d46489429494aba66a40e4a8ac243fea2274749a26d10a899f88c93c613447fa3e9fc854a8a88bcf439b449e89d2594a7fd0c3448941cd42767f1960c14628a574931328e94da320b9a59e440a626094a9595bf4fea7)
(br 129
(k 9 16 0x953452713f1e4358f69d53b1440a6c295363e4f206f6286b4da95160daa514b05a894d18a4da0aa51619583dcd4e2cf0e229536344a562be53a4dd2704e96b5b9395b9b9fc9b84a3c2c49d43858a544aa352e4044960b2724a4252a23435a26156b69d80cd4399159887192a32b12028ca951e4c438c944a91232c0425c9d23e76959f71953b042763a24a9d29632548a52329d1729714a8f628389bcac90291afc3888b2750992a028f4dc1c0ca7f0cac552952414c52553a13a9511d4943dc659eb94b93726f2553c95b3d4e4142953a409214552a49481589fd364742c53662c945296a11b174751949d3a13a45c5d2a4649b2d643010b59ea4a484959a8b14dc2429cb1b0c548ca4e19e9d95a6f0547bcc47852a3e2e22c9b5044d8713051eb59082256a5ca5c46a9c91a6e12136a909b40982a529e3225c4bac45451e5ca949a88f8ca9c54452a2d0947a529b9284d9254654f3f2323fe26971624654ec10fe4d89b08b9b9fda260a960ae91d2232714057e3149292547ba422d1e7fa554a0e647929183154acc44084159e9d3882d8e69560c951913b013a54e21c3f87f3d8ce3c91ea52a225e7e46525065accc4f2a712567a0e489254753580a7572fd)
(br 135
(k 7 11 0x9b2452152c150120a26e022950192a647692b26c99a2d1e2d4a99484bcac405528b20a4aa4258a029b4e83da74a9256975cc1c0713fc16564048ca95163444a8959c64b0513b3d94b25d17014e87134491be65220b2b25623e268b7fb0445898b1453c644bc22d2aa5a9c0480a329fa2e2333f2dae6761fea7098bfd4ec508b7f9314a54e9514a2752e1e50553ae656fd)
(k 9 15 0x1624ebccd74b115415f32b13a20a92be44668ec158bed1e06798305109928958991541656f95883e64a808fd4066b170c1829fb2b4e8f93f50114b35bcc4e982194f71320b2b52a3c1dd2b79a6cff2709d47e0a4651f7e8a92947ea047ea760e1521292faa57f0725e83bfe562127ea04839fa8492582a75e63a5010c180cd474a0222a957e847c044b51919602f311f2f8de4551f0711547bf58aa50a52424bc9a99e3aff748e91febf7e9013a5e63f4628a580a7462ca498a0274bfe0ea999a2c47e0247e0a3cc3f9126887f9fe02c11fee98985498af909b74bfc8f8ee116e95493662c0447e564d98b0590854bcc8090146b062a48c255827992374a349b848fb3fc2e4e97fa2b2b0e9254b995c7dfa424fd41c8a862a331583892bee127ea04304f3828f38487dc65fa224c52560e9d0f3849191d2a93160e41c8fcac83a32fb7eae450c9b748e90e98cbf43160f219588ca4307305f6ff9f92b3ec8aa3280a127ea047e8fb609d32920282ac641513968653f5821831518305242a9c043ee9290aa7095a913415093ed628f0c5828838c87da276f8082549b92c14fb9faa63e4fd12a18b6192c16569d20a7d89d42467c15e6425d2232fb4adfab9938e922a84bccc1101465e61fb2f4fe0f3b152628c1898c583852972e97e87cc1c90ba4fd7fcac4a88fc1d8a3fc47983012356a3f44cc1cf320e44d1d485fee954a2e6697))))
(br 77
(br 129
(br 116
(k 8 15 0x12714a53c843454b194a42fd4f9188325465528b5838d11c6334508b13ea79fea711e1ff314587fcc636b59089f8e28b1162067e3bd3f8da9e3216b311de9fc6498c9c409197fc8ca8a7e8c93fa187b0a74296a569626d2243a9124398c6e133524e4c5070c240d0652224a541c29e6a224de52cc63620c8b0819da52a78cbf49f8a54fe7a50c979484ed6c2d4d1426b743938d11124b94a95959093447108b4ee7ea78cc1421ea54592ea283fc8c27d16204513fa96360d240a95234e9091274b8692054a43e469d2ae0a2409a27f52c6ef6163352dc8da943f93b2316e1fc85276462831b529144a6624d4b7204f6163352052e1fc730ef2fd6b1b12e3fa04589a29d919010a0a74b2d113a8da7e276468152df48725)
(br 146
(k 9 13 0x49d1f5351443e0b290992c4ca334bf2c4e62951e07f9b994589cc0fb155894a8fba99c2fd6e2dd6a246529927f328971d63ce2a7f40cfc0f94f97f37398992b46697eb7949073cc5fadd02202a514a40cf43454a7cc149d91585afc1c62acd47a2c4c96e5a885264ad0feb132864a469919a5fadce617eb74084d531a9c9c195f3370b5194ad9a96f0b47c24334b14545aa94589163996b6f479575bcb78e25b0714296f1f471459244c523456ae0f731456de734f85a885d2d22acc54439625bd9aac9b42c522670654a8a5aa73148c1f56eacc559a737782de7691a17150fa628e22b92321c1c9d840c16a69186749e166d5f8d120f2114b0515a194b538a1c45505103093d94a9520e3686d48d598aac48a90748d155aafcff1b07f5a847a951659d572776f378715382dcd3010bf5b94e1ecde812448292a2d57e7124247a127cb44389073e51eb1be8fd0a5808a568a14404d2489ec5f862afd22b7228ef2fc52a3df69d)
(k 9 14 0x7fc750910e23d63150ce344a78c8c522ad122b3127213784d36de11533cde17191378a891a748ca2b37a6c057e425154c426f0907377c569ad108934471a6c659ab726e49d3b4de024dc8493aa73bc47842c75234ec067a42429cb580c8498c552a5888ea630926315668c527ed114a23e2b1982bcc94a12809018e8c52547123c3ed8a8cca62b070ef25477a16719884a90a56cc477c64335125692a112b7102855f8cd4dddf3da0877ab4c517e66c65317d842bbca0a545aac44f5de3bd1ecd1fe429375bafda2504c527ed122a9f9a3191374794a9fbee0a0f6568a38859ad0521204455deb744cf44566ed122a26f15a686d20cef22a91a9d0a56c64504a5c2e2a2540aebf4492a8512a58ab66b3184c6c949414a52a2fc9541cfb628a71c45047f8da243985be826f296364551b7fa543994a22a8f09f4fc8abbe831b44b344751b3788da2c959a88b7f8a0a256ebf9882266e38a2cfb0e2a71167dafc13728d05123ed2238b36322548e8b793afe02fd)))
(br 121
(br 141
(k 8 14 0x8ccd51d14b250b1929de22c15e67d64e24f549a093598a546795eb1095a4a629293138b35f715232988ada08812442147311239c56b33129298898a2439b3c2dc56b3414a941077a26827dcc433e8212b5538c959afd23298885496421847314e224d177a144499240c567a2b42b62a48ccf39c956219c778ce3f9ec4fe4aeb4a81fcaf9893f232cfb7cd40815790a4eb3e8e16b3548e7f2574812a67abc2bc73a0902ef44cf44de6a27eb59eb444fccf9eba427e5ba24cf310b15a9932566c24334ce1472064aaf0b7204fa628a8c95d21fda26d07f938e99c99a899f83fa041fd3f92c843f90a66b454a08f99c71a4a547db14a494e38c662a29cd133449ea725127215a21849f2c64a7f27221471538a54fa2c1c6321c5d20e3470fb3f92abd9e50428e716789f0e3392c2a8c9ccd9fc95d705)
(k 9 16 0x4244056a6892384a748299e15c7f408cf4ea2c41e428a882c648390941c9fc150321a99013f474a032125e91c243f63290d8c23b6f80a0a7d8e9496133f4e9053f497a47092324a90774c8412a7139c542630b0717492b079093b48d2f8ad8c8289784a2b3fa2abc80a0a2c6122c56326480a0ad12d45896b09478d14fd0940909344254e980a0ab54e8858e92c5154150b3bc74c065a224b584a3c3be32425d22d4b192892c25a234477ad6029d4b8fd41438c5484a0b530f9454fa4c884d3492c556a8f20a8090b7d919404e929f258492541484ba5015aa755e40484a033d13a54e13210718a9253e612952128aac492953276022d498cd425ccfa9c9612e9153929458a86f23eb77c8af10257d4c9f67c14e72720a25f2584896a7a49d2a1175d3452590c048ea4219c67a2d3f92c141fd0a33c7f39c266e15f2513f2bd2b0118a1fe024049fc95164955f052024164b094082a27192c14204d192c249ba7e9e9539792724f2d4f49f8851ee1293c952a4852782c053aeb))
(br 117
(k 8 14 0x1253ec20e824841c44190d4e4b05121928959892317f3568c244c6121ccc58286348c82d4e024250b18c206134521329057a050187839bb61643d0b84d4c8593f54e020c29512a8116a57996132392848464a564b0912b0e72109f318e75392c1636990c5828f942662091214813189f2fce70517e7ca1353213239284ec8d0509d91afe02b7123848fb09f48d0a8ac2636ad141484859ea628084852a62c148d94994bb501a19010858486f2060a46d2908533637257698ea707)
(br 125
(k 8 13 0x109929fa4852583d4c1bcff23e0e2132356840cfdfa971235692517e82bf4e72723223e4220a669c42060a66bf506216426a72512f8c92b8a88133616fd399072b646af0ce0cd4556a570954295223ccf66a2cc627c2b99c66abd064fcef19eaf91823e6b09232fd1de255fa769ec318f626485a996f29dda1bc4a99aed7ecc451ec7151de2fe8e2154f23242828829a24a98e6a20b49a3a6e18e861de84a164613242a4b0910b051313892afda9b3ce71b)
(k 9 17 0xe949492a123bd0c5689d28a7fc25d32320e748e9808e92b48f92d4cef12109792c1490a4ae9a9a4612183d4d162469911566a0ab719afd29a67ba4e609094532426a72524a90ba4455df23a5905054c38a2c61265025bc160e3b5d32103ebbd9a56a0f1514f41e524c9dafdb1abc67921414e9479253f440ba55e19a82bf42bd0254d3ae941a4619e25ddb253f433e4b05067c14edb188f1db4d092a3dda2d56f31102cfa9a46e939c9c3bd9a424ed254b1568ed48c335da11ea582d4e4a14162852d4e4b05335fa50c731315ba472912ba1a46ff23216a4ad3523909394a5fa3b4a5828cf48c45a964b5374c3c919163f915414e60858cc2433662ed344528651ce62e9039bb662106ed8cd8c8293130830cc6125a8e919f056882bdd2894c5db430ad46612334ad7685a9a2ff74c8e6a22b090734a97efd24648ce614b413463a505097ea4ae90fe57a7227c6320cc28a8a1902cf39c16924c48e85ac8e6a92ba450d9e83c1448dd22ca91a9a838c8a592a62ed90822c7368cd43a4da3a5130926226307a087492b3184bf47488167a0e20d4b050ce578a58f9398389cc1c0ea89294716690a19caf74a0e320b1334ce3f85a8ca991b4e67113e579622bd9a830ce20cfe578e69598bb42bc9f2c5da1fc8352831bf59e4143366233672ed83a463b5231facf39c96a615a7f2128aa54768ad8aac4848737684c66b09455a248d159288948c3e9a27308948cce4c52339a1632cd112578a9cc5060ff0a2eda9cc4e60cf194741fecf2591ba5df1b)))))
(br 117
(br 57
(k 9 13 0x2d52a6889580892c2572f321282afc2127f42d2a404a1c14e242da2494418f2d122afb04d506d12629e87f92a550b0907d2547f1c64b058d9054042d60224a9a9dc9acf6122872582a549292a10a83143496169aa56124951d2aea18a33580b458229f0524e38a167d1177c92582885a6b314f6129506f2d52b0124a496124ae0ab928a12b354961248438a54b980b45e69f1014153a2872b344fe13b01257056284d4e2cf45450d0b091324d5433898b058d92523a4dd539ac049589f33e6a80c1449686227437c91348e0249501829fd8240c9689d92c0495c1426f2144e02236cf2569f82cd480a12828a2a4b6f9a90126f05a887cc5c3e60b2baf9fc44e02a9113455f244e0246d2b82b15e6a71f241442983094e95757d2b53876a6481a36a79890313f0543c829054eafc2c2416567f4c881a174121684a0b614853e7d9292524b052261bc959fe0a9909d7c843e569d82a9d8a27c1ee56194de505214953e0f32b20643e569d27d4f0524a2254e0bf48c953f095c8a74f453c942fd1608b82a25321948b2268953cdc4153eb90ee90a7a4cd234f52f3589e8ef2f898458ef138290316a84c8d135fa7602b7)
(br 65
(k 8 13 0x992a46090f4fe36a70a95f8f30aca0a18e122170994d752ac15783fb042791624b033fbcc848c582c6d4e651e620ea95f833d16f33054e2347120e92a02f308d4a92582b055e810e26287db450505fcd5a3098d868c9482905939214f607011258290581a9d8244c44da23898b250579c64b050d192c241c4954f95f0179885a54389db2511a76b4492adf0183a74829055f89d2a44161638abc768e29f8385792153cd44f95f2513e11aaf27e6b092420c51c68ea7a7eaf10b2e8e29f92c15e6b9)
(br 69
(k 9 15 0x92c3c92c2c2a4ca0e2af2a503070958392527e0a216131b1f280860a36120bf29c961642c3451a2fe17098d901202c515e2050124aed5fc2e0e42c92c241c64a2062a84c1c9293a11d495024eafe17015bccc1fd824251f2130f8d884ab49a897cd4c2c121624a2a73982a2b0b31503070ad4166a316724d62a54c6d5e2a44e8a9c04ed54c1c20f0b3090b5a952991f2849098dab57e1da3160a22a892b6131b2163160a264a917e3fcddf217f394be026518a26e8911b4de72c582a124d482a5f3780a045f9015499a9d5bc4c8598a5690527d8240480aa4c58389d4dcad2428a93782b1531044a753726e65909371338ea757f01043c82b090f95a9d021055f9c53a13f3fa1ea72b4a98c211d014eafccb255bc0c899138081bcc2a58287f40c8ec4c90a270111b090fe67c154e4949289f42935495318ac2429d2a29d8a2bc9f0e2a792c163611209ecdd4b056287f80adc809054058a40512af12584826b3732c844d66f138091b44d2b0fe67cde0aa74092544c44da3090719298b0514e20a894fc053af3)
(k 8 13 0x24aaf105799034264aa70c525c28671929a2995793e3144ab054e2449f5bca44255a42489a956e525253cc426864266b1309122448b160b390f31493ea05231557879b4430484b44c6425e6954f889c14a18d146889a256f093cd4f1b216304b7495f249612494c124eb780862abc3f98a24af995a9c448a762ade26135809074aa7c1c4c592a9c8098a101426c33d44ade061124a893c04e29f2bc40c8d9ea4a62881a24c50e32582a1240e02a779a7444c89a9c53bce6a44c90a4689ade5a48d0309d4f95ef3929432b425c9f85c9427caf25de627c9192389a5d5b35042d0d0313a56c4e6a27c9d92ade1217ea1a270b16ea1c1c2455a4b9135bc25da10b1db435793f07122125488fe9f3189ccaca529c95a762613b2581adc4244893b254f91b4844893b255791b2432b53bce0ab9))))
(br 121
(br 69
(br 141
(k 8 13 0x82c6435a4a3f4294929de57053fcfc2960b1f042d4a837492b3a433d53193890b14ae914a54882d262b193e9152958a212612a438a4a2cb194d62715569153f4959f7050cd416567d9c4988a98c9f6831824d62b134492511360c246793d60c141c59afd15a388fd42d83154aabc989a2216ad3464a504c110622ab71133535c267a226423459a2332526b090c12366b0b7488f24a712327d14ac526e4de124dccf7da249b9822247d1c67e11ea54d59ed182a7c8c919232d11fa8ca26124d42142dd0a899ac244a95997bf66213a4664305262fd52813e419ac24449d247da214a20dbcaf8cc1497a0a47d2afd6085a97462a327925416f3d465834d102988989e55a465314492ac9105a492f8c92f989c62a3a434612137ac9c60a74cd4a9115849d2275371c60b191128cbf59ea7)
(br 78
(k 7 12 0xa942cfd08926a314ba38a0d3e4951f12582cad6f3f24a8c8c51a2448e3213353e3e4e927a5b47ed64a58f8c54de3b014244d5f63067a909d319538e918a425d241e4a41e323a53d809ad6f3309ecd6024053d9093d08d2de7b018e8c51c47e98a38a9c41d1e328e2b71226890538b3e4a3042253e67c84e90a76092b67c163303)
(k 9 17 0xa9152b71822f84a8e33367a9c4652b819191c4c5346669f074a3321304fa4948a9f31324b4f18a53cad193891319e60d3d3d26238a4242d832b4aabc125529fe06405059f8cf40d4e1f49ec051916ed13144f642928fa62a1695a33034fcdc41840667074fc8aaa41be663f51526f054067ea55b90549489a244ce321764a26ae941642831c4494e90a9c2c8ad1e4299c64fa3a44b974839c507455790142433e430504ce33093f58242481c659e243191058c9c450592c58ad1467cdd4e812027e94d4c497a8f079092f0d53d3ee2a4148bbe50129a988b72a5f23a4a91f6405530b83c8485883c4d6f0912a262796295a4ad07388b7314898f30bb0c548591544c8aa270154a5e96254d13a4fd2d4a90ad7ea7a152a54d6423f4d166a7c3f51551656464c51c60e53d2b41d1910992a324d5193150b1f29a9c62b61b48c59e90b3e4fd2167ec2490935295d319a9854c84a78808e361afc5441e4297c65f6af13d3e4fd8b89720240bf612404fd25efb8c931204710a9466422d4e3618aa9c4844dd4ae98594f5be2a1013e49e668e98c885d862b4f13d3364a8a9534f6436f83ade664c5194943fd7c8393b4ce323a53d80a4b6f14a908ad1d282a9633372b2808c51c62e9b866a7b4f99874d3e162329ec04998a585c947ccdede9f2324056a549015bd3ecf090a0b190874f9da568b919232a52428ccc4f99ba9e068f)))
(br 61
(k 9 14 0x84a249e87d0de952e4828c9cc4ad2a244790e2b5478c51c442e4e67a7b6111d4d60292820a54893167a8cdbd3a20a912469d14a795cc0c749722e6622d527314ef9ea324ac858e262d6e4a0e977a24950779ad124aa74fe344c524a918d12d66a710c548ca2379f47da56415a29539c6c97a8e0a23293d3cbbece26aef135b0a7a8ccbd47b7895a7c84a2aefab84163e9f4ac4aa12ef1257ec5cfe50c98a7a92c6c2e69e77cac0aa8d22f3d5bd3a234accf498a3295d1cadc5e8a4ac8ca574745e367f81a9c9091a1e50981899424b593877a06a70d12d52a2128abbd03539cc2e8d15a90353a3e8a29c53c0453ba47e8fe95101425033f91ad14e849e6b091f653893cd612fd0849753e5398c53a3572972027ea328a93d3ee424562e405091de85c543f8b538c8696046c5c40cae2a7d0711964a82a6484a2a80ad64e0a7266026525a399019399a3351a8926a49e0a49e3249e4a7112782b144c96a4188f20dd23a48b9de9fc04ca26a4120ae920f2514f19388fd1f727629014fcef45c426028d20a5a9c48b92d7db15136f4e88f22682a42a71f64154e244fd3e64a71091778e24843894748c16327d20e8594b8487d1c43292b3ec2e4ee92267e81f522811228f8ab141466248ab68a4943ee6a4d5d301092cad9e9fc14156024ac85c1c7dcfe0b2113548c82a4481319051d266cd51b090ba495274ad3f8299afd5c925113335f7152628c9f62259afd1359e9358c8cd958b926b19315f6314cf0e23ecfe4b0513a4c92223c3e95a32a649297256a44c6194ad26a8aa0a4d505a8a24fe4144495a793a4cd46c2636af)
(k 9 15 0x216464d114b0b26a3b89ab3cc168891a6a4d642acccc82c2c82ab2c17d9cd3f2723a1fe2e9188ea4a9d4f8991823bd3a23c9d3fa9c5c921405254645b4ea7e7614a8f1d2ef26a454c1b0a32478a91e5724ea7e170309aa7e1616cfb42d020b185bbc486762c617031a3274784053244d0168cec4cc2c4659e4d4a54fc2e94b274fbed3a3f420b1f465fb3b04fcd61249e0a33c9f8c9fafb0f227d3a0ba9f84c2d729724e8390141e664944660f332d9212323a5199ac242c64a8090182892b3c8b8c3313295345d132722a2028ad851941e420e325668890fb1941dd3338584ecb485a772148c4e99f3f0651728985c9c7ea025147ea469519b35496120ba38a048f8a8b126a92a2b218cccdf6af0fd669054c9330ff253454a24a74a7aef11e2127e9d36713584d4c4d5822de628ad5dde7322a11f193047498268a9489b79153f63e1fa8ad5dde7f53854ae48ca74449a23454a7f27a4d632426460e3671319e9052c633578a91f20a84cf482a12e92131909ecd4958493d2df3782b4582734f874a94929093f662650a77792a6291512ac18493f3060b3d1317ea0a0cd9aa2b310cd2dcf612334205df153f482a9df6890fd456664264e29d272a44f90315ab915305335048a92152c9460a2b09a3c655f1b)))
(br 125
(br 69
(k 9 15 0x109213132027ca128cccc2b48f8588f9090b84827685c54e2af89894ab43886527cad13e679c6322bccf22abf85a3e662b4569c44d6ae4f94a56c64c581c948a899d5c22ac95394a7fc84506ae57c4c57a672f153538812955e2aea729607058c824b2199a7c47852c1447c56aeaf85b0410247abd063142951e2bd027f949495db0b1022fccda394a585252b4851c5db19998a922ac50a92757e4fc66070706689aa570b39abec619f3f10247885d5ce6afa98ad13e94c1c5797e2fe530b10140a522b23ca5457952cd2162b4c6bf47c5423c9da088aa0e71948488e28f6681c55e52d4e5f199985fca48095aa2a6e314ad94c546288395a9f10733ea6bf92847afd3580c5c27ca7829333257f1981bf4092b253581bf481a2715568a9ccd47282aca628933c38c555220c314fda98cc182953995c2a4fd456c23788d848a54566b3304d5fa9539b3d5e18c7303fe6715135416b7033189a9fa611cc829fa9ac0ea66b040e0a634485fbf48cbb4929478cc145fcd4e2cf4f819f253886798d2b2b0713f64a3b4fd989947eb1481a2a6689e989313884c4c71554831a6a97cc5fa8915228298cd62a8486340dfaad1152941cd9e98994194c689478fd4543ec1454cd4e256825a3c82a7c047399b483a9bfd0a4142960b0320b151fe8560c654f1b)
(k 9 13 0x93a3cb9060c664a7e93d24258983193463683a74233253f4449a31b41d3a4f08493a8593882c9dfa4f51924282943287019ea3250da32760842c54429b42c5058c877cf52a415a2c18d9cc3167a22a8f22a27e46851dec18c84c53d42bbd124f48aa0a8919a27f3548d0b19101778713bcca27e858cc94679314494141632fd24a4067a4151210b150813ec944e91ea50aa52c1632c181a9c49ccf859097798a08184854e33095898c465012c66693bbd1e274b983858a3c4fc2c80a328484ac0440c264a23e2aef608425154a99b331298a93b8cc0d277ea5c828cd3d94a1df3d267193462a54d170ca9e8a9a77134ce32ef92866a348c9524152185a3c50e0a7183884d648f1049aa12892130711219eb94886524b07224b1c6502102431bd3538c141131b98a4a504718cb35fa2248d0de9e91242c6f68a544a99216193c5c4abbd4a8f085a5525849fa1744a9bca582994779fa113484fb1921289226d18a84b8e31922494a3642e4ed182a0582af))
(br 91
(k 9 17 0x80c1cf92a4474f980a746094a54913123051e44e932bf6292914a295833720a9ac4c9898216a37904369442b2c1ada626552c95d241432c9482a2a1d282d6410dd2829464aa5689334dc265a232cec99a6ebf0bf1964ae92a69bc4e028f17e9e8bf809d226f3d688d1608d13a4379960e17f013a55217ec50e6e94f9011d30708162939328206766f0d2609033574c641a51e10a37c96a6d11217493968874bfd1b98832903013a6cb3d52a0c4960a7481cc612362b335f880c7505032d15f3254c9013a55220ae94051920e41cf95f8c141cf9a9c953a7122a839d21c6322433342c456167392a023e5522144dc3fc4da27494110b29c8460902e992d2d4a7d23a959d24151d4567a3fc8aa3e621a274cac1fea98acc5193882671d456628cbfc27cbf426322fe629ec6d062a49ea747ca6b5320a8ac6c8a9193a66a272a52649d9ebfe2641484c6c3a66a82c84a0a7a9aa0b192329ea622633350552283192bb3110637b441bda2a0cf54b159b84ed3790a27354744ee6f1580a24959151c6629b8258fa28a3e4a4948aa13379e91d454712320de46a441dcc5418acdc1449147c957e0cabf3fc9ba3e262333744dd2ad09d92a36454f92969aa94899b8808511e64a20ce9334798cd5c454529828ac96773727a404b0a6b2546676455194c6365a40bb159dab73d9bdbd1e40456c951927492a333346c4ea8a496532b11548473988cd257058ca03472364f482a264227a634ee2a484cd3a46091b058ccdd3e0e29d1251f60a7499a7f2023441e502404cb3d92841535b5dce324f9f91949492d4c4166a344346b23ec953124ae9a5ca61e2b456626d122a7ecc42365633466a34a6cf676a9c64899359093b8cba5fea7)
(k 9 15 0x4c51911f0111e23cc72523280bf47490b4c8c546462a2a8c89d23a8180c1c8aa3641c42ccb316288919e718c9314753580bf4a2a324c5fa2266ae9548c90fd988fd839f2650de224919aa3c8a915465224642351b8ac2d352b69986785bf662ff56afc6293574a32212ad1f484a266e31460ab4859f64a0c133ec3253888dcc40299c57efd46e62ad1fa60a3719242304718ca36e97f846d3741ba4929d23a6324cce946c8db3d7e711d27d20a266bf7ea36c53988309930506e9202c510574883a147b306324753580a2419f1b41d7e4960a41525749c53a2a4549377ecc45fa7aad20ac524266a0a484c5418fd3066f1926a549fa1833585ba49a8ad14f988a560ba6167e89162c943e50520b2b41c8a9f2bf92921183058c9d20209233582c9482c659e71085944b514a295831941e421c4c52330709685bf57e24a9ac2dd30147a7c40867a04a58c8810e240c14409e58a404811194159e719a8a912a4548acc51335314152409133510244c267a55d9f1926a5498a1354498a38a7c8491568bfe32858d935455251315066a8c93584c6d5a414ad25501020d660a2748f809c467a265ac9ac6e7a10244c247fc74a582c658220a415ff5114a2964a294ff14a7fc6d6b82c641036b298f62428cd4c16b3b90890cee321fe2f3d4782d4c68cade8f0e21262e9ba7c1c49240cfc84bfe37357488dba4544e29595a56423ed2609022b47b3099f17b0c94309473c8ff18a5321e651fe890ca44c6eb2334e954cc4608e24091a236714159f1908f455199bc05faa7))))))))))
(br 104
(br 118
(br 97
(k 9 15 0xa54ac2950b1b14244e2a4951352adc47c33e66698ab93c4d461630f44d6e0ab93a5469a9622f90e928c45ade7e28e4e11574aada60b111ea52e657111292e656b78784bc9d0f156d30d34b85b5299e8a8b92ae4e10b2f78a8e264bc428e71f1e2428a12c4a736cfc19c39a144fd6e7d5092b4ac541b54e0ada7eb742d65425ca2422ca350972cf08b2567f5b9d23c5464292727f15214833c512a58dc142569a528a5456324e6621d456cba4a94a12a7f53d341cd4e52c150a22a52ccc8983f94f3f3e6570f11350844a2d520fe6b12f829ec89a2d4ad3162244534f6449a64ace68550889c5552534a0a9b0552c6d6e2573f116116a92963b331565888ca2c7f5288e9d4ab54c6dd2ff049d21828b98ccbc97a7f115188514a294fe39a3c478fe23d3f2ba8e36fb08d5296e3c44acad521133a632a529ab703e8eabf5b875389191e31542aa6660b199c6474aa52e1434eae4b708d2a52f3b09d478b12a52f2b11a5b8952671354a2e1e10539ac48b12a4753b33dd2a9045a960a58ade360d73b116919f622c6b9dafc13e76cf09711e5f9ae7623d1f09d9da9a94afc8cb3d173310e9485496e4f0f6358aebf9d919455f73f20a1c672095a19de3e478a967c6d4707)
(br 91
(k 9 14 0x125294296424fd152959aff11222caf418751431539c142955e97a4a454a58f9194967e27c318d641a4a5cabc42945948a52164b53065455052150692919235054a4e2415733f83a8c2fcaf9984ee5a2664af1a59294ed538d8a5ca422d0a52bc5f241ca549c94c548aa0e1dd4af146e0a29426a911ce36266a5038912a98a94b1b45bfc1d2918a84b5168952c143991f5191657be5571301decd2bc6d0649c77c6c4de4e2c477b36373123715398a6a0e8abfc1ce6e5cc9c1d6a6264754143aa0b159b87541572af4981dd15999070f22a45552669cc17f3398912334912b62a21e8344d4a8b0a99333190a0a4cd27456266681ed1313075778891d6a68352abd570b0994a4ab26e948a578957137c8911f43ea2427e36b1089a2556113137883f90aa720c8910620cb6494f69f8da960a2b4a50aa5290aadc6c5295a58c548ea422960a2248da7c529528b8ac7c5581ed0aa120a9108582962a59d8851622768554d4a838dc64296364195628a42a2aa1294f652c558f7433b83ea94a945c4dfe41490a0a2b4f74d092ce527568b12650b310fa4989322c9f568b144ce9549255344747d9b956e950c544592141482a7e3629b3122b25083496a61d43ac9c3ac566ee909f92a570547820e9b217f8449053a51e8b55a9616d3)
(br 95
(k 8 12 0x11308f498e923d074588f2643d9394cd274551e93115478f61ee22455d2ab57c2c4155e08f54ccc4fd334cabe2222a22aa942c42c66668b83bec33d1524a8a892aae4ef908b4ee5a8a88b999251323dcb515a5c1e2618c8ca0a7124e89a0a992268ba328d0ca8cce491a42254a1ae67e99c4488a3254488d0d1996c1c2ad524ac55f6a31464944a93a4693228a9d92a8e262268aa8df61424aaac1dd3949ccd558668e465a9a661615e9911eb11438fa26ab0ca2ad9a428855883aaac8f54873153292ad2a27c99a3ca35cbec24b3350d1e5c83ca648d22a7508f999214b6869555c2e2211639a84a911e45506b10a942e6627e8313a73389433d9154652542a7c42e6611a54d16262bd433d906990b9a1895949252544292a0f74525a9538d0ca94c89d23b4512b2946a8e0eeb)
(k 9 13 0x52a0e24a4c94b0555c6c20c3f9de895283f9df4b4c9053e55713045e6e4ea4c284958a881528a13daadd20fb3713148e369b24a26c9598aad330b0ef26e3627283266152838daac9347893a32535dea5102ab51907237210fa4d92d4ac441fc9b42e5a4de43054cbec8d90b49848d331b4d84dc6c4c8fb47c44455070775905217251153ae368f5588ba3eeb2231322a8dc145152d465157588d08f31a0b198dc1c908ef8a852c653a0e315445562bc9aa2e8f08323e2aef8dbed46b1049e0a8f2b55e20aaf13f4b95f111054fc6c445074b899c443a92aad57a4df6058a4d5a27c54abe22fb0cd8892d1e4cd9288f2b55f0b0a942d194984b62292a5295232b110642cf6cd4fc1dd6075a555f0b1272a4f14a8ff668af82c6c2be66858a92be3622ecd0f30b759433bc7595f0b3dc4424b1375888bed134bab55612da59fc4aa4a23325588968a27f52c6c52a222565252e4a2724ee3ea58cbac96892a5ca593883a5483912cd296370525e12a7b3ae2e12aab8d8958387592eb12668d9394e99b35034d3432ce562a58c87d19495069549dea53362250c52c9d1b82bed46b9))))
(br 130
(br 102
(k 9 16 0x10624b6f4fe867b1071508b2bd06a50bf2bd2f11b3f8c8992b6b7448912242256f490b748963198a89f2bc8f13e57c64524ef1f528b11494796223f495fa345894b1928647e929fade0ea3057d0c8db144452f274c89146c732bc4894a57a2d6e4b5151251732d4bcf62fd561567122b3745d5c5b9070e3253f92557d2c1fcaf3589755c9c5c88d5f92f5b82857f352c448ade2a2dc4696ebf83844abd4b1b51c4c528992ae3620c730918a90f2bd4aab15e935ba0f0b121458286714fe42935785ca5c4bd2e18b2d528935be7e8aabe228382951e5897e9b132af13f468b5478734fca54caae3623c7ccdc8ca7e9393f25cf938aac426b6242714667eb92430702e60f4396a5e9b855d6d37232b99fc442265e2c51e2449f91283a3438936995f8995788f2bd4b1b51bec22d3244423d8a8b5385aa3c4cafc3d846d1eb552c941b5625a94b114d88d87f26e4aa52e44951b52ac449afd4646cbf24c9ba2c2462a29c3da8c9b9f94b190735f8ff1fe794fd2629c7f23cbf14aff45cac26c78a529316a7b9f847a7e9ba2d4b255bc0c9f8e623ea51f69585f1c63f3f4588925d3f11f7888f8da948da3e226268387f26c2064a8f52a8c25e5625c93a36a59293f83a7c4963626e7e24e8f5288fa7e714baad6a0fe7c88d99d4a9b2ac38838aae7e0b538aae4e9725a3e496c1c90a4a8da96a246d2547d3647c55c9513106a514589be64ea35889f08d9f823f3f38aae4e972369f89fa5e4ea35c91f40c51c6c5ca361471b8fd348f8a393a0627c519171f8da942ae3ef941c4da063f85293e4a4ff2b1e30713f1f45852c7c949730751cfd6ef3)
(br 70
(br 129
(k 8 14 0x3051908fa685fd6c47a9428d1ec14fe7a11b22cbaa511652946c18ccdca2a3a0cf51c6c28d82fb1e217e369bba67a25c9319e60a8c52a6e33270fb33e3633de6146fb1f6978885b96d5acfdd212639a84b507127e9bc257e6787dcdd1ea360ca433d8634d4e2d4bf4d8bf458237494654ac32c4a4a52b514e4bae5e6136b513649916bf7488f25cb127e5a98aa72e423c61bfe9a3fd3f43c5aa2e7aa58888f25c3fd4a9360887a9cc30fe7314a539ec5a8ce42ce69b0ff528bf4d90f3fd4e8b1825f94d305fe14d7f9731d173119fa4d6f2b)
(br 141
(k 9 14 0xba6090ac31066183c4c64fde6b54d896a9af10cf938cf535e2b55599c2dde62c41dcba2791ea51729f87b2145d5294b3c512a7619fc4f97e6196e186a527d8213e6096e5abccc3a5883136b51e6b72fcc3428ab13f26aa533de6b522679adc2959ec378a2c608b778852adca6922ab14aa72e84cadc5ca9c1733d5594e793051223c52a961b50aa711e0be7b1dc8fa5a4eab11ea593d42a6d6a2dcb50b641b053ed313e3f91d41d1e11d47b049e2d4a533c23cae8e906c193883ad50a29434a3a52ad5e21ed0708f5aa941555941a5a8e89f23e9615c6b4fe4ec19d83db0c9390abf1063db054219e5f9826117e850cf5abc5162fd2f18247e0e8b1062af4935a7c29c712ba928ca0f3f5ba8c7f8a35f89b16eab28e3e2defb4ac172ab95c7cf616e51ca44f947518a35bcb60e2841452d7991f69a7c83a2e9a9455096ea36089b2aca99374f5023c5499aa8d9e73)
(k 9 16 0x256f347c839d260c4c2c4b54b4e930627091f62ac7f2fe263ec39a3e67c4e963ec949295f8f997860ca474c7c74b3e9713848f30fe22d6a5bc4de2a30f195888a5ca37d85192e6512eab1f7092564584dad44d56a4dc715ba2e3ef179cfc7d84ac5293f3760c2cfb498b116ea5618558ea9db0c23d625a9721ac9311d389331f55bcd2e2d4ab1372e656b7033a12b52e5e6970b179b3c2c43b93e95adde6f904fcade627c4ad374fa4e162849f7db04e625ca53042a2a533d864dc8ec048fced6a2022ae6f3f5b8418d73b60bcc33cc114560be4b73591f2fccf55c4c4b94a7c92922f61232f327e27aaeca5f30960bed47271d22dc5bba6261169fadc52a7f110ff52972c103c5164bd26562e4f19dc1d870f18229cae42d1e224a53e55644d3b42c85a3c95a168987b2963eab20e60ae48590b478e94455661ae90b44c558b95bc7c859576f3991f44c589135b9cc85a3c95a268faac60ae696173070e63cce9559731f0e647d565cc4d2e157172221124baadd25b8a360c7c2e52e7c894a8d831384874a9c74aac5b8a1ad622156b57484c9d2a70a574aacad8b685adc9f5d1cc52841a956e6088f3fcb99ea161e1133e53b51b04b10859cd8223d3623d3b51ad4959134ae8a94adc47c7cc05e618a5f8894d5baac534a55593b4bae64e256839073a626a520ec50a72ae3e83ae42941ade73f8f8839f29925aa589adde2d3)))
(br 90
(br 105
(k 8 11 0x7383abc1b48d9f62a9b28c2051e4491b0fa8151adc8fa167f839dbc42c7c3090b3f8d91111ee909dd263e5b4a49f51d95c6e2a4ac12b1b2e9033d4b4479031d60a7c4396e204950d21ccf34d3d84f6226d2232d44847c6c4ad1e44adc95c442eba62aab156113444f6ab9691b27b111d34910a55c95362148106d4590eab5388713d42a9c1119693d12a35c88d9b496c1c2e6da1746d9ecac505518e94d4290b43d272071b09b1acc2484b35336c951e3fc4784d91e3b8d9d34925646d2b9ea3e23c9fad97c8d9ff1325a486fa9dae4faa5)
(k 9 16 0x3c4fe9f08f3f8409f4e2970e68989f8d807d62bc53e2956f3f19e2956e26ec133c9e8fa850cf2e8faf14fc6de6314041429033d2e83fcfb2b4dc4dd1f2552ade068b16e4a5d2454a58d93f0733d96252c6df625c8d8ff46cdae923646c46cda8f9292b2372574a949f85fc54e61b4a54583eca438cadd2116a592ade0624e81a248187f2dc9f8d9e33f25c22e0647d1d78892c9c47c0ca6a3af18da95e69b2565b90b7491b3a6a643c57bec1ed2a1cd12224205e293b3ca547c6e861124bba444ade2609523ccf1b1e20e2f19fa2c47e7e474e29779aac9692d3c4fe2972d9a8f11e28907d2ae2a78a2d6e1625296e6b2ae4e44c2de0e33e274b1358fa0f3f1562049f2ad2e23b3f528409ad822263c64a6b67c9de61379ac54294fb21143888fa50cba4ec8f26d4b2d1822433b52c9df64d44aaac1c47f4aa7c9297247a9442adc5593e588852256e0ee892154a07b4553e1559e52cd46794b270554fca74090a52adcbb3d0a5a196e14b432de962244a974b73988933ca5939352962b2d14a2949ddbc52bc686294cf3c64e0e68ad24b6873a4c1d6e7d04fd0ce25ba260ba7915b9fa04a592c763609da4b1b22cfea524e46d2792b3c3d8814494a103259f8895fade06a3))
(br 98
(k 9 16 0x49d0304ca2d871b036c0d26c111b23649c0cd3478f9798969cc48902d31a623c36a3aff81a4d822367308d9cd82d30c19e87f9fcc18ec0c69a5d32a7041b05f66984b4919488aa970b479e30725a8a9259384a9cc817db0526af11522a73060c9d5e93858912843e64e45a3699618284993f84f9cd832711f1173f4484fa2d831b798495229b14d10b4a4ff49b04da24cbaa108b7c88ea2d829981adc4b8d346d1e25a7ca7e8b7982ec6c9fbcc8d9135babd42089abd6e6d089db559458456233d2b34d579745788da26af5b9e71d448f905da58e68b0d344e3a974caac11ec38d847c960611f251e32d698d32068dbcc7f84dc6d32798d346c8947b0c1748961adcfe34c478f30f330b4c4ad1379d2d572d06134d0b47842d1f25444b755c3c61829edef305db7b0cc31b083b4d1e5b91323e3f96e47b0e371509da3e4a4f53f8d88894e8f0bab79bc0c81a364ed3f838c344d035b84fd4d36c948fa372d79bc5163c434dff1120669a3c7f87519556994b892a3cfb22652ca9c9d1b4788311245c4d6eab12578a3646c42e4a83d4d2b47b4d5e46c8da0c45c0c93a0625a45a7e36f31fe9323623cff4b8ff1071b4fb4d82a5)
(br 82
(br 91
(k 9 14 0x1070b083578af43d17130448834899e3627f3b0db2b04f1dcba44c6cfe3fc7f9e30f27e4d9063e847eb67723c832e9153c49ba7a5d44c6d16c31061fe362ac4b51d8fbc4a485d1f48fa7f3d42892a936f2933f3091f29de31b45bcc8f890cfd1f13e1fec72779835cbc0f71fa59567708a9f66e8b8985d12129a2ed24ef1f4bc3e912af23a4851f3e9121944296cbb3f10623e5b3b8812427d35a7e36a306b3e90a11ba6cbd210f689cb5122969da164b52142d1b2ea3c90a5a89b38851ec7f2761e3258da0c3da9a90a267e05b53c6cb92ac0db594b4d6216af5585c974b68f95883a161f61e8f14e42d0f47aaca5a26ff20e8fa26f1459493fcf105b8da168f236a705d4963685a0c7f8a320e367d4fb4c3fd223fc45cdd1b146459f4519171d4482d9fc92a5646e7a7b20c3d9194953d418a0a7a5b47b4c46cfea31e24adfe1fe4551f3d9ba2cbb03)
(k 9 15 0xfb26c26de681a36a3081a4cfe4b841cb47d93b3ee4e8189f8dc649392596a067d88fa7ebb96fa1cee367f5182230f46e7a85107445253d8b3a7f07a7a5c47e9a8e91f9689089fa2f4b96c1c97c4c4a9024492dada971fbe91b44c9f8ff1f9d84a9fd1d11e242953f94d4290e5d92a8da6b90775188b0a322e7a5d1464591e320ff23e2219d0374a5c879fe0ce898d90f2251e8b19e33de23ed2740c8947a8d3643c3ed47270f14c9d2799174dd275184a9ec78a6422cfaa38d8249e2f31e28dba478a643291b3ea8c637b0266372d4a8ff46c74bc47d45a2440ec643c518fb47c9e5a3c451ae67e3fc8f3c51611f4588329e9a172839ecd421491a6c643c66a8f836d3441cf50b438d974fe20c25d061fd2a7b0fa41a644bc7f3ea8c4884f4acfe25ef14591c7f92b56cfa4197241cff0953fcb93dc7d2e0fae93794e41d254ad4d4851f4f1fe5597228c8b968a30be89a2cfa891727f91b5386b2568dd351e4b45391f4d48895a3cfe1fc8f519212ac83bfc8388f92a26f145975a6c315e61841c754640cc323aa308b959277d8799868b106a38d91e323cc93b0ca31863ec8ac6d46471f623b1b79a7c799373fc93c6d866d1167f893b0cfb5c8f3116c324e8aa8e365d3f88b106af24e162e446d4610b1b5391c5386d4751e7f834cb4518814bc75734f0831fd4e7f895a4c43a8d725d03f902838d9fe47a7da6c1))
(k 9 16 0x9b2ac43d03a88ff9f84d6965d8483d91e971e619626a39687fa64518fe1fe865d8d8799cc87a568f0da2e9331b6988d9cc8d9fed319e33cfa3cd1b369fc849a696a5d6243c96a8c972361128a91b67975164b85d51cd44ba6c264cf5192f271499a9fe1b4bad355b0c2c473938458e6ab1163fb0e3646c2159e46cdab1818f910b49c1c49a655e47d0722a4b47fab88933e4f1310a126f99383dcfe2283bec67c0cad8818aa9a0e2ab27c999694326c7f3d87f83826cfa810e2938f19a9759f1b51afc5788915657b3e3624cc3096a9a7b2ea8cfe05d20676a312d31a5c6195679b3e4e33c9f2acaf8584967ea312d53546891e692a5c1272b163213e857a4cb196c1da6b90af858af28e4e698a19a6a728caf8d9fe0937dabc8fa3693a8cd35c8939a71b09da6f27519a68121e2be3643c30e871b3f89f2bc9b9429da8e4e46c8da9cb9699767a206931a6a71322130b49abcda30cd328caf04fc6da649cd342491518a31f685a4d5e083c2d26af186a334d725d21628e4e69a665ac1))))))
(br 102
(br 124
(k 8 15 0x21e4de069b1118189950dd6a722e87a2621e24e2aeb1269cc4d5a2268b8888fa268b11f89bade6ab1f60d72779911096a3e22a775875a06ad08f8188f75c4496a124ae06f34d88984c4f28f75c4444d2e1d47975ab489832d1622f35593744cef55ca7222a508bcdd4b2d083994ef8b89b996220ca7f0caef89d143ee2229e273511347ce23eddf1551ac4133117584e51146d1489cd5151151573589a46838eb1ee229551afc4548aa6b4126a513c41c4999c89549cc588aae264d51714a56c542ae6a8b93589cbd070ea25a99a555626455a55362ad8b117dabc57c45a3aa2a648a91532ca424499398bf5195e45aae262527b1117fa7f2b28c8ea22a688aafd0f95a6c4ae222663a0a32b8aa2e061173349c52d464cd170723e93c4d0922241d2b8ec0de6b7)
(br 136
(br 121
(k 8 12 0x28aa48da9446e3e3ad1e52ad4a287f23d6a23d4a25d034fe4ab11254b844d1f32d15d611e8d07f969954a49c25d1a52c7c4b8f6529fc93a0e7594a8f5a8b15ca8c8d81e5d68dd1493c956203dc6cd228c7b40a5452cdc49d1e25503255a897236a308d2d6362a67e494f2eb5ca7c49c4d63e254c54fc6e6228c23d1b62a2d4a071afa3f332564fa3f274b8b509f23e5f62a2c52a8c2e51a2e55228a9ac7c5ac94e2979f84f9d43a91b42d1ab90799389f85c951308b26c46902955a83aa549ea35731f75aac28d368d88da6481a7e932acbe2068dcc4419264d8fe45cfcda28c23e669fa2e0e22c4d916811168f116ab1233596a26e8f96c6d4ab7)
(k 9 15 0x2570f013d6ea545c4c95a7e22d4a8ac6d56ff1061cd6a2160ff2da19ed7227e6545447cb45492da1ad496962b95185368aa316a548a19eca35ca7c51a657eeb0b57586f0e65aa3e361d6b508b4caa57e44c8317e730ae2322966a8f998939fa2c315260e262ab44a8b5389728f99a5c2664f9f843ab4b928a44d5b4ce6a719794324cb7c6c49c5c4d51733478a9234952657eeb5588d92f3513f9ba36a522e3f8ab9fc549b899a621c5d6ab099cd54355cfc9e25537479373fad4a29334fc215624991b40bac1c67e3f9ee6ab91722a4955583da551a1214a8e3454cafd460ea8f26ca308f255461447541a945697211f331733f3a8b98ba4c296860da38aa66651862936b5294f6ab0858de4da565a1c43aaa49ba2a655efb02e4f6eba18b18c84694a8b62826516a95f92317f0b0ff3c8679fcac5351a23d5a1314ac21cdceb155490742d3215f32cdc8f256ff2d54a8b5b9372044fe530f132529625a9fc5a9155bafc28a5aa941e527159b8b12964a8f4d88d14a495d727163190f6b7116848b10f628ae4529433dad67e7f0b552a3c429260cb45469324fc9975afd4703))
(br 132
(k 8 13 0x2bcb71e651ae45fa84518fb4955625c559ede6b50ab7d85fa6c3d97ea30f6ab8d94d2ad6e28cbf2dcab7483a512a326c9712eab246b71563992eb979a345a8932ad5a1165aab56e28451ad420ea18a9745f9725b8859565bbcd6b25408a341c5abcc4dd1329d6ab746ca42dc5aa34ab8d8930ea4d956b715e55ba616146b92d4ad15a28c9b5aade060ea25d1ab91365b9071727b4f956b579c742dc5356f0b3ed2615afb11b8a92948e4b034d8ad559151031b20e4a62b032464bd1b9abed460814bad425d6b2d0b513679a6aca12eab2786d41c97b691b27eab32c95e6b1)
(k 9 14 0x252af46c9b23615e9394adc5b84588b5bc4c2441c66a8b89c6d56ff0a35289b0a52067ea358856a6c77a8c4ed1e246ef51ac63650428c9b40ca41d54a1314d9d53b8e8a710b3aaa42fcef3aa6ca394c6c2528b12647ab494a6cea11e225df1b3fd4a1de9323d634d5bc0c5796215ea50579c55624632bbe6eb15194109a62ce44d5172b55e14d77abd46a50ef106af5189b0c614b4d4d62ea3146ab47ac636fb02767554ca4a55b8b17d858a529f75894902b12948e89194add47070a55791d8d90f25d1b7f84a62aaf12987a369b11d52aae1624eb711d5bc1de624a8a91b5191b4da94147254cafc4953220448515465168f232ff5291511545ab442e4a992d652b781ba408d8e88d9acc49aa3aa505ba9529928b72963b13558992b42b54a4ca9c2964a4c95aab7592914b1d046cd63250e7e20c89c754b1b7f8a6a531b08b62946034c969a94a2c92a5296a8d6ef3046ad65252bae0e141928a6a2c20e8b11f1ba6c956e9918a5ba32136b51322888b34adc1444da656f4192a941d29b28d6a136995f8ad1368111ba6a3492a656f2903cd2552a6ca35a828e4a995f84dad449ab49886d92a644584ccc5254d898c95e6a55bc7606f1))))
(br 98
(br 124
(k 9 14 0x4ebcc3ee5e93c44a584eb4cab97c3c2ade65b9823cd3a3ac4e93945aad5b1316e578445569511741e9aa10ab89a94da13345bcc3c52655bac5bc0c15e937888b55c4d5a3ac15649c9da61574b49dd7171a70717f031864cc40c9d560f6f152c4d3b250c32bc3cd56d32724e54e13af355bac1fc7953c0e2e2fc81a9cab0eb5f8eb5395ec10af4993955ab424c7b22e0655adc2add6f3898ab0a1c0d362731355ab469b048198655ade1e0f346a2c5395ed304f4695e9c889a346d4baac538a7699570f256288b7116a746c0e233d0af2e8c340cd31b487528af27aa512a52aae221f42e9a69f1a6a5608898fe45b0cafa522869b032ad6e40c4388f3c526eb1163caac295164a52655c4d5b151113ceaa19c8b156d330479a751a09357bac5595e20e8d4e88b2bcbad397855b0c88bcc3049d538f355b4c568c12754e26649ab4f355bad0e1a626ea529c52932ab1569bab516264ad4e99479899698b72ad5e608ad3053aa108b1e69d5388b5b88790e8b275568d898af187271360609cd3a9326c8b50c0c4c889a8582eb5f856bacd320ec33cc819d63cc4f6069910379a354e57889a4e81a656f45186798af69879a9caf2b5d7370b7819a6ff0931a6ff4c95a5b8698e701296eb1023bd26276032779aacf31d)
(br 136
(k 9 13 0x45aac4552b1b2428988a94b2144d56af08b12aaf858970a599a2d8644da614b0b34c96c4d5701055b0e66053cf656c38789507f1cd4e5289954b0c8a8953991d0838ea3d52ab8d897136b525e89ab426d0ea90e6204898a897a7a90a3d524852eab69bfc7f95611555a4d162ac4f8ab5fa2e66033bfc529fd2a5fa6c41916304e69f1523985f27c2ba26ef086bf45aae3627a8127a4a9cc46c8141a949e8952fd3d8aa5a4bd1356a4c1129ec4d4aab57bec4dd3f698ab0ab9fa3e4b53e8b9992746c294fe398a945cb52a4ac558d6d3011ac14f9cc8f27eab45ccc4788b1cd3e20e7e2dc4291a22a9cab778ab2ce2aca545dbd2b1b9e89e8b72dea73f845a9c55d16ab77c6e26f315a5a8499a48111b8ca949910f698f345a354e29c4cadc7792b7f91e32a94b59084c5fe22e8b1d0ff4b91b1ec8b538c122d6f3d898235e68b26c2667aa908b46a9cb54a88b22a45a6c2256eb508b4caa57f03)
(k 9 13 0x40c24c49b4d5a24d82ff127070b73ea6a3fd0311b7f93981adcc1273078ea0434e0e22f1b12a2552147d3606226ad236a6b05f62ac8cd34619a7070feb70874b9a6ad1a6c17fa949290341e9a21d13569070a748881bcd3b251e61b56f3d2362de1f35409132dc7987f22d6e1655b3d0ab8da1f354694d1257592561c3d0322681adc87a0689ab444c937581ec938b82ec969aaf698d329b1529a4ec95210df1361c1c21c954960e89bcd4af10ab0f6505d60baeb535569d20e3ad4e5b8eb5585bc7d23a6cb53212740ca230ceba0c943ad0b478ab5b94b2472f44d332d1032acf1368f10bb034e8918ab8fd2c48d2e578ab75cbc3e8db2196881a3cb73062b4d5285395e48c8c5654555bac78845a9689bccc196875bcd3aa50d33d822e26a7226ab7588fa268b52845c4d6e2dd828d9a84ebaca5152528eb40d3a7fc1c61913558a581adc538eb27c9b5a8a5a068b528a5548a72342ea953a2944fd0e8988127ea90ee9d22e5eeb55bcc4b9a60e6ab758a70b73cd16060eb97aa4b712e6991f4bdd6ab3b8eb2acb7468a52ac4bd56eb93a6434ceb4688d2666e3ad0334d1e7f84f97e8d4eb063b01)))
(br 90
(br 142
(br 81
(k 8 12 0x4cd271733f24e1fccf089308e73d8dbbcab8ef9ec4c34e6693c9434d1175c1c1565b8adcf54955503158d848d0740c9441e96730ab77a5c67a4b277988d1748144438c1c206964bc95d7090e2538bf89892a3c4d9e67f5282c9e6849fc44d12bf5b8789a444d523fa948d678a513a78a2c48d1a2754a9b0894686b3cd4a2959f1b77c0c5589dbac779a6478e249cd6f31374967679adc5b8b7799a69fa2a13a4554b219c5d6ab40911224799827d06592a74778b93c479a3cfa5d52875cbd07045aceeb97a0e175e67126e4e881ced1ec10714dde655c451b01)
(k 9 15 0x2fc3d90b608a547b3c225521a48d5391352adc46e4607947c4443ab44950121d1ea50ef8d8754793d7f8752243a90d7eb781a6c5385fa351e2224043ac46868f03894f438487523602c14f90b11a85c0d134594327c406862468fa0e80d0d3e7105fd0d3f0b10344d4e8d3d8a5237110f156c8c4795b034dbac8781cdfe798d8ad09756c2488c05d63c4ff1d7011e222c977fab414e8b7fa02b7998eb112202a71fe78a028945adc46846bc5161164ebfd2ead89aac23c47ade062369f2ac9ea26b77f84bd4b47ade0e1134588d2628f558439573d4f93150c874dbfc4788d21d4e4dc0e2241c8b1d6ab1d677a7c83a361213f558eb47c450709d10b47a353ec1075458754791a55ade02d30cf9090e9284d59e874bc4f92e4d9a41ec973ad3e4fd56810eb4f96f071362ad1226cab4b91b25d0367bbe1227eef10b34e672527e2ae861f66e4ad0715737aac8475a3646ceb39869bbe7208b46ccc55cfd2e1dea72369b81cf4458a72add71388878a944788b78972971160f645a35d6a713f4588127493a3c388baf17589d23da69f11a4454a9b0d3ad87b2227122cd39f92524e9fc44409c4149389532f49d1e5d75aae02f3))
(br 138
(k 9 14 0x1a43ae5e2dc3bd46cf11eab8dc2446d077d907759a61fe899a6ad55881a2c3a6069b5b88596e7d40ca49990b27aa9818a725c859528f75877c6c80bad4615e9193542e66fb13685818d1f335f8a99ebac93899cd4ef7d84a8faef8da8c3a53d8484ce7a7d809fed34f8a72b49183eba4bf81a6c3e8ef8da8c90a7a15a8f74946d35b8fb1d31b2623ecd24f613330712a457a36ef7da8c4f5fe3a4478ef40cf612d355c444cd1e1f685a7c8f8da0e48c1f6360ea9dc6d1e26e77937399f56f034d884a3d562369f41c3991b5393e55936e914d3993eb769814e3b925a6c6d0a24e535df094797446ceb83867c6e06247374a493a9b1b445f640c88beca6c6dde7d51ac41defb42d1311b4454d77a161f4a0cf47f9d34d5bc0d1616274c6c7f8e98dc0d362a4e92dc29c77459d31355810a3bd131b175f61df1b81cf4838445de897dcb44ecb78d91b4de06445f689a0240c1173788bec3ee9b1b779f5460a38d8a347c1c4591b538e94d91129a9dcf51f031413ea9a3bd4d8889b2ac1b55711156b79ebfda6a5)
(br 146
(k 9 13 0x23dd74b25d0316ef13a480889b3c1eca767bcceb1d681ca612424da21681c2414ef380848ceba5a4ea312e3d8cf3ac9753bce13354ea0413a9b14e4db4e0640d4b10710347b3d3b1b1462dca327d0a1b5074ab4c3cd2e13f3fbccda9b12e24e77a5de6ab84ac405a5a68f99a3693bce16116519371b116535a622cd31164d90b69d64da8f146165369d8189d0b726e074d7890b136eb0b742d164dc0c26c7b2053aacbcc1fc814ea8e02a508b799d614a8f6993634c47c2c938d399a7ef355899a4ef30859989f2161293b4c9a933858a369a4eeb14e295462951f0308b799d66993642c998979fa4ef3559b69a2124d8a569bac758950f29b9f8b710ad399bcc58877a5c45adc9b36869a9ca32e8b711ed326d4b039e84c4eb5598442cba7311f27093bacf30eb49de6ab2e8f358a54a59685b9943c8ea8f1e681851bad3eb90ea25dde49c30a4eeb0ea9779aad5b11)
(k 9 13 0x69a462ae2630491ba4e61e674c4d2e2de4e16ef30e64ba4efb12f079492725c519a7072dc1752339a4e1c52e5bbcc49c9726de655ba563092720a3092e58213989a8c2ebcc7991351b042765599f1351d054b01049d571323639890d0d1355c2dde11ed3226a1a1628da6eb8390b127478a523572eb0a344d1a2350ed30eb0f68d5c90b0f71352aae021133dcd4478e69b143153334783acda57d0cf6ab22e4cd0e4cd562c42a67e4910e319562bcf767a182ae6757286899ee6a2944baaddea314a43956679534cd139a8a344dde44c27ce654cce168b7d847a7cab2a641d3e9fac45185d0732e9f53e1755612e678da8723d6221d13529240fa469cd3e4b8afa34d31a64bbbd275597c538791f53e1c55633d5209a3ea7c6995225ddeab3484f9cc53aad1a1de8993c9713751a421f626a952a2c0e69b2ad124596224ee944d1a1df1b2ac909628f52adde711))))
(br 86
(k 9 14 0x93206b9206b70a36781fc8567a8cd309b34e46977992981ac48590709f24e0eb9758a311610ab169adc49d464253f4b829546850a3529629769ae5e62c445adc28d8258a3c6984799e8525c9f9fd2623c7f51ae60711089c0d074c8759fc3fa8cd31a689add4af115610e71215468190314644e6a24e4eeb6084cc83d2d16f344c3d93645c0d6ef91e61d681a1d463cc7ca8cd34f925498545e6479ff35468f322c3a53ed320649d034e9fe933a881a3c69bfd4a212972128588744e06931e6ab06b4b8790ff40cf335a5d1a1fe84a5d563c47f8a59e9ad26d312d3490740d4aa35c87f136af052c2e6614a7caae263c5071e2f9236898c278a95e649492cf51381a2c40de20f23da34992967a23ca92968b116f19788d22d03206f1898ab42d09253073c5d2d35bc741c5135591b119a6a6aeb41c9ba26f91234391e8dc0d4609bd0626a540c7d903479fe932221f7291f7377c8fb0ef7da3c3f8cf535df1b52a8c40d1e7f8ff4f9033fd4ad36091b2bc1d4ff0e94595f2985a4c7fa527487f588e91e5363e41fef938a6f13032cde2294ba5170303c9d33314b1345aac10374a3c9334823c9322dff2f1171323a3f92945894d253747ba4ea1fc851137f9e28b528949fe9358b4d6f15)
(br 82
(br 138
(k 9 14 0x26c0fb1b81a8c4593645cfe3fc25e89a2d53071523f9371b4288b1169b20640e222067fac6367f478a913654c0dd227e5145ccf0653fcdc26e064b5f68f04dc965a44d16f11527c9f6ab1f622e8ea9a7f33e071b5180ff377483a5367f8d91b3a51147c0c23e4af93fc42878cad2e3a48e9d54d4591e23d1b51c1da6c326e52ca6cedfe146260a34d749034d92b46c26c8f429230327695a364fd1b819fc1f42e9d31d24274d34ea1ff3d4441d28f8194b2073d7fd34a28b61881cec81cdc89bc41f4891fcef81c6d4640cf13fc1d28f818a3789110512e8d73d7fd340fa7f22c74a3e06534a6cf5ff3b08322c8f819e21f51d535117f9d5a6117330835791d2172d4f517132265491e3a496c4c74a3ca745b4c7ca8d56b70779f5f620d1d1a651851bbcb734d19459f43ecf95b51634c7da8e5a659b8fb30ca334d1d20628c51bbdf624e163e4ef699f51e41c698b73bd163bd470318657946536320359f469a6a8ddefb8d844d6f032169314d8c94d24289a2d6ec323a26f113eb4dfec1)
(k 9 15 0x5952d1f0312eab081c452e40cf147b4c19ca78182e94f034e833a7eab1ed2e12188a5da6f31523f8ab46dde3bd2569a0e11b4fde6ef81903151548ab77bce02a304baae2229a4ec0c43de280cbc69a0e41e23214788dc8469877899f21fc8b80d2c459a71f20640cf145a6d3222c1753f3e6069d4bc41d3788867a643f9165d80c848dc4de626c46cb922bcc98a2692bc41964a89be4999250ca99a8859cb923cfa4f156779694b4cc89bc5034588f1fd3b015193349c226ab1b0a98dc1c2673f4b87f8d846ccd1b45bfdd2c323661874a3c836988334d5646c87a063ccf18db0c798f190878a6626216f33c5d2d33f8f122634d1e44d06ab578185fe80b0cd340c4cdfe879a689a06f118669a0634c7778a643a666698f91e32114b7fc2e26ab23619642899337490344de2f34584dc0c8d90140de2991063f84523e5b1f289cdd023be36224835c85d202899fc69c7de2f31137c89fbce02ab51adc514859a71b7483fae50b08f11345cfeb9a589799a4ec310b0b793f3b51c9d1eeb80887051c1c8d69a7445d1369913106a375cddf20e944e3228d13468a32168329e6e44d0b8da0427e16235f21fc8d25c4f9472780a744b9464fda6b97991942cd323410ef3469a6b946e0624c87a36908752662622c9774b0c1ac8b97a420d6971428b89b4dfec1))
(k 0 0 0x0))))))))
(br 124
(br 98
(br 85
(br 121
(k 8 15 0x9522682d44279de7911f8289989a7412a66c44ae3c51522aef498788ac94a9521e2b3d0b0a05011c62a19c95d65e30520a88a2a2547195b363e29f1d27b1714a478bf1515a53c9a8adaca2252c7ca6455f68722e53c898a878cf62295262958236c2718a89ec7d4f2569515a4685697c8f32cde22cd99a2c8092f8a89e85f66a4c279163c93b258b8892b43c8ce29d168f89899cbd253353d14d4a93997c0445c4c3393d535413c8cd25499a9e4f45c563eeb1018292503ca964b2f045a36c227d3f14f2f78cae2a21e221de92931496b28722a495fa9504543933459021aca7529272f12a538be4f87b52d6f13b2777cf62ed31258a83348938bee4e24a1c5f7150fb22d2b1195893bec49a2e264455b08f11a71224f253c894a88f262959c59a938b91d1131509599c718a93d88a54222952aa7195b3666af)
(k 9 15 0x4f48991f44e0acd1d669a261cd3344c3893a9bb4ed71d20a0e2fb45d0f44d9a34d132267593a69dae3a930ee44c9ca4305669139e9132964db4e3aa521e44c77b4e3aff09ec5dd66989ccf6262268092652c74415133ad029d4cc94a18712fd262630f3fca1a5f1f496664943391633667157d833527310938ea4b170f22951649c55d6139338f24ebac9a9121c6729722a928f121e1b666a111d49a6a719ca2e26ad0938a81e4e74324e1e3350127e95bfca6a5e29e7a2659b0f9988ea4b05454a190580c3dd60996693a730794293aeb050cf49d92abc2261e256474ad20c3c228e29bbae729290f47d2527a568613c5132f99a2e26b710a5351d80a4a2541cd3245b363e21e7f93247cf5862666b08d9ea544cafc1168d264e222c994a88b53b349ea3ac395866cac9e88b13d42aecaf66c8410e8546892a5c8b5685525c2fa5e8b2bd9b337d895a5c56a7a224ad4f63e47a2c8ea7a4ce6aaf8988910e8d2421de6695c744c90a0f6a5369174cc2162e8746cf44ae3a266789b48d08999a72859ec4da71108b87a4a21c4a99c13d9a43a2e3e0ce528a788d0c4a88b66ccc578ce5b89929c95889fe73071668af19d2a5fa4e5643d250bf9c8e71f23e8790f528bf8891112b0f7fcad864bd1114b4ce3aff14398853cbc44a540cf4140c16570f26e4a6869e8a10539dd864a14c42cbc9792a6795c5da6fd))
(br 93
(k 9 15 0x1820c6a15b87db051b1512591899235f7110a68eaa124699a664b07057e42b73f6064acfb2dcfd8a87d9448d889011432511b110a546b04a0942fd8b89cc5d2309938a031d143252be91a3a66c860e49443d8229cfb2fe2282a344693229ca5609032430f5bcf4266222656ecd1394f62e20b17446568f850c5d0592bf6a68108d388408e2a90ce254bf38986a17e85f9064aa34a70fb1f6839cd26a16089998d0314e98c8c5091a3ece23bc4387da2d7e7132a4d5a25e9998c9086f8185f8be2ba2c7f83d1c9e82aa2c957e93d1334acba8b8e91d3f5522a4508e28b56a4c14b20f21509763a414b1a85fa66a041a6b1c1e7a66c8d321034cd162054e8d1024cd253794e61a84418fe3f51d106cd4090f484714cc38a430345a656f29066a354e5284c4c392a8492a94718388b1de87ccc41d0550c940ce555092b54c5cc32564ae2e8f9252662565692c5d1f33a95fa22a92a949992b4588a9c4ef8b8bf117989c64a935685083ca354e499173308d94c8c9199a9092192c0d055bbc49194e7da6612398c3c91a6669c753223a9906d08a79508a12068d539030799eccd334d5b91f11a4cdf7154758229a2263a6695a20c4ca5446a9e7b3313f4ce3a254a79ecae222564f6466184acf5f721043a567b33839034ec43a0e2a631a1e3e475df3321e3063a13253d453388cadfaff)
(br 105
(k 9 13 0x82c1c45e7a4a8f182bf44090f45a641bd164951712b2b3fbcc44d21414da0c33d3f52a26f0344c90c1c90c3d168f22644c6ba589ec4e769584ec4c20a6b4e91f074591545c4ec9447cad3ec113644c4b93e1751f2b26e222669724c5b12a898c30be938ea2c4aa6e0e23a8aa1c8aa55e6a91134154a25699a3e222668d125959251e317a5a4c11a63308319272b26cfa8f29645c63789ee0e095378409e32f4144091578cf5113ecac9d89c9e29395c5dfa1271741c4960e3bc409e32b8a878a4c9ea762e7924a27a4dc945090214b2578cae2a1e27f12b78a4e2e9520e5065692c15e6af08d97a2643845b24a51379e8294b73ba7c0c5292181a264e52182cac4588ea7a18e2b5f53657114791343c92c0c43e5e8292f444d72b0e6eb22281a1e9b4c9310814de7717082d3d3d26e4b0322e4450f10b179e8934450f1264590b1797827c93389036110252bc60b2b7e89da1e8f0fdb094c26b135299420882a2ea5458194534588f2da96762731375cf44788ba544ec153e0fa630fa6b20a7e9038e9cd3220a8120a9d20a8f52cad823bd1712ba289b2d246cae2a9525626c46cae2b2f1234ae221df3340d2b28a20672eb8b92f0f32b1024ad834508d95bc62b3d0b09e31595c15e6a7)
(br 117
(k 9 15 0x10545d164ea9c27353498a1324932fc529933d89abc22c8eaa57e2754e9922a264a923a234a59e9e43c48f5287f47d1a8b1172df13a293d81a754e029516499372f928236c28f07d236c28107153a4af195c5446a3a988792564a126529928f2742ea067b1711a4e912205151033924a234469925d45bc67b1357bcc3991340d1613aa504cc0c4ac5e9e44e57251374aca53693b0520a81c7440887a2e6d479133cc8288713e2f5d10245d1f3908f9b93b0352cf54e01b673135293949a3c46a055ec117e499154d898c3c92c5c22d431526e325171347849c742fe07254e8a70fa44d1629c1c47995abde71513640d134585d45c57c4d261167952c95e2ad25e5f93313b2533445afc9994e92c860613b274ac4d926798c126e9fa2cb7a7e5fa7607258284d99ca0a6653a4a7924695abc9b8b0cade68b8a8389cc82a4d411299ea0a66a9c4c88b53cc42760b018782fe4a9d12582a527b095a74ad9294e9314e24b0514f293d9053cc95a65268115a11f255087f2142bf2b8e99a734c98c1825fa765229ca52760a28b2f11b3909d5fc95321153fd7c3c68eaf79a2e26b7)
(br 97
(k 8 12 0x4991f0320e3f4265270781a2c4b8205327f0ff41532979f93f40c4f606f321e3c49b4c60608a64cf656fd3c847c0c41656fd206f34ea9c7e88f0f28181823e7a4cc44818a725656fd0f18291e4144e87940cf606f33f91113a8f276256f182bf4485fe2267b3ed02994b9111e22050533bf47e8654ea64243079982864b5d819013252187a3c8187944d024e93712b334790544de2f345a944a90e10f1d1e33d4589b3ec8b136195171d4c8973ec9b22c25487c4d16852064d85fc0c87c4d171d8388b2748744de61171f2524ea544587f2568b81afdfaa910f2263cc0d421ac9b4c82260aa5296993f889c9c20b2195c3c41656898f19289ecae430327a40e4a0d65fd2c9b2072b948879ad3244de6814e9031e682a744dcf13ca264dcf182a9441d0343e7a1e6420cb1d4f62643c90c0e0a27e9b89d958cb035fa6516b7)
(br 121
(k 9 16 0x4f4cd4153a39888a2a66aa5362267f092cfcff2b20a9b5bc9c8a91522a88bc55a2744551156bc53e20a3cc943c60a1e36b66c7c66a0a8acad6e1e2ad0f156cf49b906889113c55acd14f1e2ad438ad9796f2de78c443068a78c567aa711541e7a13e47cac77c550766ade668b0932659a24a79132cd56882a743c53a3c59aad1119b906a94f84967f2b19a9b14b4ae4a4ad9a82a2d6e08ba7cac9b0f26091d4e94f4dd1745cf429e8b3062a92c154f031266482ea4d2a22c4ae2afb19a41d2b33468cd11a4acf4504b0a34c93e8cd19a8d3892b2b41c66a6c2233345937534092f2c32b0813dc5c529928b09b3089596c9b1027b3ec9c2d8950f361958c945ccd1e0ba93c4ccd2264c51366aa43350241ce24ac8abed829519a49c8182a7c4d91650adc8b9137da6644c389425b4999cd832b1421c4e640bee2a8d9492b41c4092b389061e4cd3dc5c958a19ea4b134053a13b52e4e24e5e22c3c8934ac94a795c543f53d336571114b14b45ab64a0958a87b24e4b4b95c5c88a2e1ec9ea2c275021f51612b3d49d2e4b070e612549e56932d83e89d9294f2b45c633d882a2a9e87d0fa49ab64b4b45c4de2af)
(k 9 14 0x1522fd5a4956e0ce4bab4a7358ad2dc24b3d3c982a73d80b69d5bccc6093f5b8c11e23c4a194a0a9d5fc945fa64668972167e2dc82a7afd3c9372268ea7b2905188bfd82a79593719aa919aad0f614c4f9edfa2949f608f12849da570522e3f495a9f2582a951e14a791398791f13222cd56a9c64932264fe0a6fd304264ca95c1d2632432a65523c44c4de88a648d13a78b249b850c1d3a2572578a4d5abf14e3c55a12538ab483a2644e4a9d9485f91166a349584d2b64a7910f2fe267e9132fe3a654c853cac9ba7f2582add162029badc80c1c2fcca7fa0e80a6419a4abf4474fd5f99a99548cd56d3c668f12528ecc5fa336221e4cd5ba9c1e53211e795b8789e55a2642048b4eadd7f254dc0c13e26d333d3362283881c1c4588b81a657e10e3da2c9984ec96069953840e0a9d10539a0645afc4588b9982767a9f81a9d821fe4ea5c4ec0c81a6c889114a525819298aa2d5a2041cc9d49a6707071498494e2934eab412b4b49882a4c829374a62a8d39820e2a8d40b055efb)))))))
(br 86
(br 93
(k 9 18 0x15522b494c44ac1d25092a4e2e2dc4fdde938a93319a4aa4e1f2b024cbb09928a38abeca1887bb443dda958389aa870992c8c25526455f629c7ea560629ca18ed83a564647c7e9db0722aa712676a4695b187ea4676c1c8abec425da9a9037ecc50e3f45b5f71514f7ecc440d0784a2a2470943d1576d54e240ca1a6681a46991612076d9f8bf458a1c0d2384a4c8aa06b7091d5612b11097d9434d60691a1e4a6514387a2e0a317f11a9c9e4a088c24ee424c7438f8a194367c5c0a71c59a53a18cd5bc3c4c91611715a494328d2a22c22ce2a1a6a456225b98d4f1f05bc243cc463f259985b93976c3c76a4b112223361e14e92c44ed31d0c29e3e0e2790e2cd878ed092d64cdb0c4466adcc733076c556219cef2fe2e3361e93958ed4b493c9492c241c66a76a5a1df2d42438cce4b11267157daac25ab78791109576c3d26455f612a9e8a75198c4c63a4f62aa90714984459a7145adc4f6221112849114d1a5596e8b8f88b95cd411b4931a0e1462126343c7ea6254cd9591141d1f0ab2352a4459a712ae8fa0e8745bf40ea8b11aa309528d1a63075a48852c67a938aa3aef9989fa671d1fa2fccd88866cce3b2b8184cadc4acfb9c93197cd646ff091a22994a9111df179689eaaa52cac9488892695296570f0ab21c990eb55296671f095a4d2a4e52d52c5dfa0fd4452a4454b0f14a50e63171361dd3d445261fa95999314f647077683bd264c8990cd95a4cef3ad5428e3e17ca7989dea58e85b85149cf41525b93d77cbc45bf66629e471f1fa9196d17efd22eef49cae2a13f88d0c77a3a9322eeb1118f88b2de0f330999f93f8b8995bc8c9da862829ca94b7afa9e50d7e17e58d0cb79fc0e4af1)
(br 85
(k 7 9 0x1132273512e75947111d68991351c54aa888927278a9132228aa26fb9a8eb1e60279c6733389a2d6ecd1174951512584a2b272124d62a9c92510944512ed93c4d4624a8ac9c849da22e220f325426871f093bb515449259c93945c4dd6bf)
(br 117
(k 8 13 0x3fb3c4559a4559e9b10945cafce62a424bf14a43b064a22f318ea8c4e4fe3cd36609135b88aa731324b035fa2c254a725b3188a2622e89b25da1274990ec12dc14e4e89a2e44e12c9928648c99ac4c9ac448b8c989bb40f34d17ea12c65689c5449d920a38bc9d8222c851e56f25b083cc8b9a9da284c18ec4c4695292c5c324f316f0392c242dd2216f0922d4212f8498d63159ba3c3063a14f0f4245b90e1ed9e79c4e6a40c2069b1472750b2440e6a22e4fa8e4ec12de4a9d1168b89792b799413ce268b8a91325f1576827d2d275472727e939278a89f81a6c22de6b79288188b89a6449e26ed24e2de0624e45a64b789c9422d2589c557e16f13099b252b111278bcb426cb74593253c759af1)
(br 121
(k 8 13 0x9740c94c5418c9f92a8c519161367f28c81a66a5a2e12206a5a2c84a8dfa1de5bc247796f332124b94618d5f27222fd4551e09b28c8b50881a6ca358c953a44449cfe2069b4b95e5190344d172512e519255794b05dac96d9ec7d2544d171578b2445d4611649abc7da8c4252e45923519965245d1d4eb0440d362228eadd161fd461948aa6251116912aa3be2ab19493340c8ba1327256458a322e664c64f111169125a8aa064b87d51ac51e1633d4e845e56af15e7b0faa3222476069b0ea4754a4d91f7e899c7d135ba2de2cd)
(k 9 16 0x28a4cc906342ac48ba9422e662c4c984cd422e0ff42aa53545b24c199c740fef10f7275f91d287354252724e2163af164bb43252933e96324cf13960bbe667883db244eb3e4f25045a4c45a357e2828b116ff3c59213545cdc9ca472913945bfd83151293c63a8a8f1304304917e8febf2dc47b3e4a3044f5fa93a749719cd61825bc4c89b34f62fc5fc745f91e94c544c94ecd1296084e836a76527f5f9292759f259591d29d091fa4263b0726a1e31729e3a272c18ac4c3593a4e51e4f87f14e9d13a4fbc59227c84a96935f81d5828f0c93da759f2551878c75150b14e84e9bc9f78c948a9325388f0a1a9e3af19890983b35364951318c8aa34519252953efd25609f51a7409f51bf4b7a5bc64a3fd1549626c90752651e7f9e28b93b53c3feaa1fefd989d5358e847cae2a24c8f2744c89d3c59220e4aeaf291538391daba7452e2e9b9079fbc526fd2be27429bc56b038996535b9fa564c5099bade4abf2629ea6a4460e2229912b329e2931e2c97e8ff26b1325278c749ba53155bb351703113071949137fc5422ca30933fa3c5089338a760609949a764f255f92708b28e121df330a384c9d1e08b3ea12a11034d946b14ec9440caf4d889a3d162229c9fc27e128f5182a666a37fc559240c1fe6e27e52a30632669f29546ef2262762e22e3aa4ca50eac94dc4983b8ea3d955929d51c9c898ff1ff2951857a3c948a524c6327e6ea39381fe6e234a527d1e4cc18e6e9189f18e67557fa8ddf1560881a6c8b22296a2aa30c9146b126e64cd6264b454ccc9ac0e2226711163618aa3c44e6a9d1111df1551bfd9afb)))))
(br 102
(k 9 14 0x14657884916f340c45a06eb5b8eb1fb0308d51c4c2660622de61331343dd6b722e898a579abd1e206899d479abc266062268b7990f3cc9975adc1c4ef3f53222d4abb7884184699f614e49989a8ca9a2e7791614a8aa8d077d823502a579abc264fd0ef97a0e505faff52aec548fd9a8ff8a88b428eb318274a278c0e9a22c52852c851d45c0c295fe78aed32294759168f08b4c94b3711640a744c91345bc5e6b79ea2410745c0c88bac23e4f6271175aac0819ea13078183b663117591526b274247693d84c1ca28eb9ec46264244264690c1c849369aa462468d2acb24fd4598c45f6a35f81333d889274d50708d9ec4547132124d50945d4642439cc41cd3321838ab26c4ad2699a3c55a8cafa6b3188bec2ae6a454e24d4fd0e3154090744de245d332128b9fa3f533291f61851a07f2d9854a4ca3c93a2649e2e56d3388aac8bbc662156613c42ac8184893204ab8b9248bbf4789025587da054647c447d916257114d890a4c90a0490c4556999ebcd5e24c9e9cc98c3c91c244f62e4f4fb48e12a3046aacf63fcab47d4647c95a3e8d1e29b4c917256117a2a5a71a190943e6a25aeb4ae4eab98c4422f3d778559c49928e3e81839aac559322ace245cf68b22e4cabc2ae2e8199e56fd05151a7338923111959174b646734c848e52789fe990813c62e888789ff2d426468d5183fdf67687f8ba8c4da64fd52c1d7695)
(br 118
(k 9 14 0x855b913116c35283c586851e2c922255834e22ab61a967a89089abc4251589a8d7e4c50f424a35d849e267d8a975afc49d1e529522a52755b0c3ec5548db0cad5678aee22222989111e269a9656bb25650c7b07799a8e3ec37e83ed46bf1623f54654b0c0e254cb5097f8a93f44445d498e72b2629ec8de2bb83a543ec8b8ee57c4d9222c8a9f63ac9ac251526b2789a8d7e27b17454919df091a60e3458ba1e3be12995d8bb34c34ceb42c243acd395c542ec90a52d395c3c0d332ca4f60c75f43c4eafc31865949454ccbdd61a6652948555c4d6e52d3316f093ec9992987b0c2669fd0d2378875256528e92384aee0e10951bbc8bc1c4a97e21e8ba548ea2abf45cac4760e1cca314612aa399a2e3e13d87a5445afe56c31fe8a85b9772b878bb8bb4dfaa116e30cbb156d3588c303bbc626b7055c4e4e1e313518f175afd3a44d0712128c789033b52b0c12789a8d3abf090a4f134eadc15ec97d89f93b2710796a7ea36184ad3a28de31345da6b13e8389e21f6af58afc838a323cab5289d4b4d358b0c12b77c44a19461eda717558d309969c5d07788f158aec52d2745449e26f15f8c334d62c94a8fb1f6a31760ab42aed6f331f6c348c95a46d30a35f8ef2a6558e657c9c939de9fa8cfd5d81fe9693a425154b7eaeda7170af648a349c4cec295b4d8615f4a656d3252eb2ad6e1164ed2caf0fe4e89d5bbac18d465595e24ca32ad3b275fc4c4cd6e4cc95a66bb7ec1d4325)
(br 126
(br 74
(k 9 15 0x4589395a9c1cd9e4f84fc960ea311145445c5e7a1339ea8e3e29c514e6af95bcc43c53c5e7a83808f9ea962aa7958a727c47a964ad30935193620e495469324a8bb3d16bf1563fd3210288c5c9290a3d92545cceab2d62c6a140a227fa64e620e53e1e8b1312a73d87a64104838ce5550859578f152c5d26424ff13139a5e2ae870f040bbe7b171095089ecbc5299c4ca8dfe1526728c98a6419d46a57884ca244c83fd4240cf4ce73099184ce1dcaa84a8d571f19e8b8594265227a8b2c6a1295e2142632944f4c69921dff07998ff1e307262127292ae570f0810fe935092b4f452de32552c5da64a4f13fc1762f071a645a2331132529832581aec408814e81ed762948151c7d5643d0747c819772b7f85fa1e7fcac5fc96f605b8193324b034ad2e43d1769a9c0999ec1d16a90997f91ea510f9a90241d1f4adfebba7842576a10d322d428f08b8f89ec3c4cc4656ff2561433d8f8a717ea192a74ba43c52d438bc9455a861dd4627a93aade71f152143335dc1c3fc49a4ebf5091744494a8a7fcf494a8b05538a1c3ca1a22ff2fd5621e7993d83a2c9d54cace6c3)
(k 9 13 0x43e624dcab9593a22aaf1155794ad36497e14f312144388778887558ef22e14f338f9deab11a4ae8243c99c465a43bfe7aa55da2434c81a8c53946c3206bf4e820586127035f841522d33cc1457e82c0d6e9d0a0a8c459465e47722e0af161a9451851c1c28e2e83a95a62dc653244394622c6ba98b728e6ea581b04fb2510527a2960a8b11e7fa8d822652524a9b12541d264551746a2d7e21ca327a22e6e4eb05e628c9295613a559e656b720e20ea592a56c16989fc9428e3e47c8fd6e6223eab92d2c45eb65150992895cfcd34254f3d23e4264b0514626a45cad7e4ad1f82887cac82c7e7a4254b1168720645c1447a3ea320640d16bf92a7424b0325c8b82a9586494409570511f3bcff84a8c196624267a14b58e2f4929d038283be668b99cc11558f86577c25464549945d035fa34499a640c8b861d263f6382a9576a1))
(br 130
(br 74
(k 9 14 0x1070fb4191549d36f324e49dd624c8b2c60622c89abc93a26eb117034ca0e24e5524e7d10349c7d9ccaa8d24e75a0624df63ac67c0c759f72792a7546bf24e6984ec0c4e884ac4e72712152b4d1e17448cb415cca4d97e9d518a343c21562d38390334c6989fa4e8fa766aab2c40f3279e927969a6a579b0c2125d7d87318d0126c8d34d32204a517496a8e4a4844b48d4c8bb290934c892a65a6f183aec8f9154251a1d6698af93a068f137939a72d13f618fb44d4650dd62f30950e0617ea330e4e29c48ac5a69d928fb3ac8f22a8d26e52a8b2d1f649927619a69d8090f4243ad1322af39a90943c87bac94aee867f08abcd03a78eb40e2e28b17455f61d65ec75a96735195f133ee128d1099484c98713a28eb3cc226af7d9d679a4c39b0c4ca12619d6295f6a39b841926b11f6a306f24d62c34ec9c2c44ad13a2a9ce64ad07408a72951e204b14eb4e7ac1)
(k 9 14 0xfb38845a8cca3acfb47c04426267da72838a32bd0922de60af9392784a8c45a0e2032751bec264b715e45ce626eb16f035f82132f7da8c53a12b741d763ec5d946652263ec2fdd713a288b3ec5fbae6e73093758bf28df68f60a849284cac28124e1b5363c60e4ad035ba84419460eeb755c057616222c9b07945b4de3250929b47991e8b4d89bc0cbb5ba845587f0773fa5ca322d1f0161861828cee4fc9df64f54f27dd68f11649cc316e46c0c4592741926eb47a8582a50a35f84dc1d8640ceb206c35b8819f624e8189a8c78b0c44e1240c0fb6189b4d0278adc51889a8d7e10f9ca6d8649c4991651a3582256f340d1321e81b0d6ea19e8ab28c79a6c29c3acfb3ba0ea3388b169b044d8e20fe47a6e064ac6091e650e247a6e4e294b11c5a60e2d345b0c7591e3c43ad032726d4624ca32069b0930e64db0d1e19c559dd4727508a31873f3ac23e6a13293a189b2af3551c0c4d95615efb40d26618eb3ec81d5c4c9567727d472738afc79907699391174b8984fa564cb4c95b0e4e1dc9b1267593645afe063ac498f64dc0c27e7b81b0d4214689bac4d9165848b26d270320624516c3095ac6c2d33eade4a43c1f4993bc9c2664f130a77982949f51c9df629c6504cc9d465b9ddd645c89adca769b0428c49947277d91313292c9dd6bf21e43da62fcc1156f39391352cd316f0f45b0e029d))
(k 9 14 0x3ad1334d1e519013c5e60ab9ea544cd57010fb4a87fbee0292a8d7625b0125a3e91e28d361e27d1e250a3da725080a8d5269869cf557110fa34d1e2032d24ad355826c45b4cfb2578bcd860408ee45cf6033344c409169292550b4c5588f9294280bcd6e2347796e699f44688d34cfa22c9293b22e7a5bb4c16f3d45b0c1167d256c220c8ba567aa332cdc28c8d13751bbdf68183e9fcb76184ee7a9514f9293b9e895959f5a68f08d5092d1767da3602ff60888a42f307b1e556a11a651844a8e2ec90aba5a9fa65337f85bccc53d0d562dc809dea31118185b9df3d2230199bfc51bc51209949a661e27fa6646175a72f0ab5ba0f2150aec4593a698d3788959fe7f16e8b22651aa45ba0e13a8b205e62ae233d44892a6c5dadc7fa6e26ef341e421170789b4d4240c81c1c4d957111165dadc408819fc8b479564cc27c9c3cc0d3af309d8f8799fc9b4784da65fea380b0c5b89d699071e6759dc49d868193d75a3c61976ff80822e6f1321c69976ff50b063aa5)))))))
(br 119
(br 118
(br 93
(br 133
(k 8 11 0x29458c644d846b34b15092b3107d5887b4ac4409b8da5662162909f499a361371b90a845593346e6208e9352a564a9919a58858a4b150996689358cc4e208390962a53e92522ab10da3b88352a2a20c9398c8542b709512eb1a6895266b18aab4485320ef21509721565ccac8ca9b334b888cac55c949ba4b1b233330831de862ae9b215283ba3290a36a52369b126b924220c7726e369598899a041033349cdd1b10649aae2ae9)
(k 9 15 0x2b42064ee91294b8a16793233d5a5b91525c5cb3dd3331424c8ab286994a8ad1424acc5198a8254999ea32a334c21465508ab2652a56d0cf626c99a8499ab446502a367c6c24e2a6784252a2555a710935094a45d2b373283a55228c932dd431533ce614a19ca350c54cf409312628d33c51a957245455a942554b17698b92845c956970b98ccc43a4a6444cd3a526254e969a94998cd4cd161427312a74a04abb1897a85a715958b924474964509b4a919e214d328c8355a542848d2ae2a2e44cab4a3678cd1728ca8ca0902e952d948a99e1b49598974508ab2852a2e466a84991564ca56621f48d2a4a596e3a556a18a89504ad05d2a92e59e738dbf412ee99984b921242e9528e998cce3a12f528b12b67f2b8c8508b0906a15b9461474956cce2a4fc9089534cf61d32152cf450a7e55d3f8a94d52c64284b1294b253446932589c4da146a1908b129aa515533a5a994acc636ff0fd4854a2b44a97256bf59e3344cd62ad133319562054aa38c8670a133b3458ab458e2e3fc9c9272999a8e2a1f44ad3d26e6e9493716242cad5695156ad1fa51ae62212b4aa6455841ac4254b198aad0a49426d420e66526d2b314c9b4669465583ba8d631510a5693219c775196aa514a4d92a1569512131a850a055cf49b4a9cd321369556b3e36fb))
(k 9 16 0x2965c85bba488a964b9291024ac9d4b3dae4cf84852c844fd0719026642899ead48cac4284815a93146562284b73d915254b7262469314c902b544c24289421eca522502464652256efd066a54752dd1208a4fcd466a04953d888a3298bf54ab9026502cd9e88118d424d55acf8da8c518af1d27e9cc5692a25452e12754491d52a8d7246c4ba362bc889b48d92788a24cf26a88a5e12b989aac9891b7496215348d372512a4dd121ec994dba55e2bc44d34991d292a1e2a731153989ce369b5b8ad132b715a21f239293115a4c533238da6d9243c3d96e44d5a4c5d2af089adce9578ad287112568eba61e1d2738daad730b095284ad8d84ce631b4451646c4cc9ea663646e2aa309d3fc988819289fa1d4d8cc6d46b113b45c8ba8cb0936999294d45c8ba8c998d814527374644cc6c50c5dfaaf668ad1165392333d371b04ca26628c84da64939327b9295a1428ba32cd7eabd920b199c6511222fd2227e8af8daac5694b14afd8b82b4f7298d85492b2d46e2224c8712eb1204219d4b18874e666336373508dd05523f502a58ca8d72fb1fa4744dc6cfd12a25eff4bc255a22aa327a264ab1124aa8c4286d255329b98c6c8aab42642ac9b4c90a2fa56361371b1565f7485191f31098a7b1b5791646d369914b748ad0e63bba68624e42a97310993990b3d8daad1214b4a8b150c6c4f956ad113479458d89bc6d56e98ac256ad3))
(br 126
(br 93
(br 82
(k 9 15 0x47d2b26669cbc999a717132ff0fa4cd9e34e2eb91a6ab2567d99a51888bfcf127aa4c6d321f628e831b6791514e7dcd48c8831de37415584a99b4303bd253d8da8c4ab4e2e2ef4118a4a95a1a641d0513170e9b2912cf266475114cbfc46ae43e9254c91b0de28c8333cccd38b91b67bc493893958184eea38d84a9ec6b69aaef2452364f62a4b62e464978ff99c549e919b287499a5320c338ab3b8fea344c6e820ea678fb55c5451933748952e829b3c3baad131b09320d2a668b952432c0547179a85ca4cd31069522e7da8e23630836292a0f6428ee36b3495509115048b2a4a0a551213d99c5495c74629420a331285131b11b9ec444598222d42448a1146c13ec65fe20c77314519524ad32951523ecee4ac8334d16890ee36a85561f69312e45d2733051359d24ab4c998677da8d724051922e8db14264da4498acd1723ea8c8c86d2248a9f656e978d3420e66182512660645c992ada613b1565f45b4c958de14195a842ca24ce93979431a72f1a6265071b11f4c89aa4e2e674a9330ce19cfe5051546517030f1449421e2ad284da4aa4c8aa324ec998da0d9a26b1508b999a71d2662068ba68a920683191498ea6a4f4cf1a67f20caba0c6dd213c3051145df629a4c8cc4b8d9fc7d84551b46682653a93324e2e1949b4c99d4737)
(k 9 14 0x55a14c512624d9a51ab451aa4428629765e16e85518788a92e4ba9309ecd5124f6564d5f650c41a86891173d27afb14e45cacbaab4ac44508772125f4a858e2aad5183c63a3c62aad748ad668e928c48b356e28444b142249751ab446ec29595a212fb88a5556236ad0ad4ac459e750a19a9354a91d62884b347d8d362aad2e3149509aa2d42cd0a162adc4a91b3ec46e82d362aae2a6084cd829509551b359e81089548849f6ab29d72524474cb3150840cd353ae4d611b8aa248891578ab49a96ec114d8d88ea362061335448670fb1b8a93560a854614e7dcc44ce3e1ee1e30460b4e2f0111746cf645c2be7b1b60c24679825c8c19e899a2c3da9c8dbec60c2663290895690f5c884abca360c452a11b33d29788734a66295266818c64a4448a73557ae44249dc6c99a371d4a662224aaa143da569a1f66314517267298aa859a8d067ba456d54ea19ecd929251aca308150b342a636424d32631b8eba50a236b72051108b448d34b88b608d335cbc949fe8d8a140b358a2563d90f46d1331212c133c3d8be14f4f613376091b67ca48b90927a4da5673949318d93d2632b5582249b98a7b1b7fd34449369e8c11ed1a05f8dc7d0955c452a99))
(br 105
(k 9 13 0x8ba7478a94a2a4a11b9ec4492bc54aad14a111649b444592445329713b22a88cad1e7884c9e66b8da954e2944454a46d176490f4551b22b1740cf55e25f1d444505114487fc7d114ba6445d1f3c88da2f59444daa523a2929ea97158b8894ac52cf682811022253221f3122f59117a5d054a9555b149a90a62853d6d2b8888482e9b54f1155884a2e7b4ac8ba12ab4089aba49510a4c48984aac4ce3a8891f84a5c2993d428ca23f3b4b912a746878c75194cc1b556184f14448135a9c4ad4b3588710e8555821c7f29d45471752ae4444c95684c52f7fc5497a3e95c442c9031952915254e910e4a91f2831b45dd2a54f84aa04222c594839a5636990659e92556b244f443ba63611145ccb45458b9254992068da1c8aa228cbccd6a553899c544ce2f6b0849ee3f5b04ce9298bfe2a4a63e0fe7b8bd2c469255282b47d52d24529024aa66962668d2668ba4aa58ac6d46c1)
(br 121
(k 9 15 0x9a8a896ea3428a31564b946850af2ea562212ea312f1d1433519e2866a33e2295408af10e650814b89788a144052e2744ea129735884a5d0f352522be22954688ea3288a5c999518b9f6a352ae4528af2747da36a59e8294817dabd2a15a528a52652a9f11514b4b1ce3646e06a72bcf62bca1274ad26e4653a296a113ead8da9446d292655e0cb1b52a551609f1d52b1109acf52a8111b4a48d8659bc452a990b720440a565246c50c5c93a37092029895a8b9a84599481096399169588a344653a13746e233d0959bc0488a373126f19329173ed72a551b045596e40cc112a2ad0f154086090222445b056f1b4c93346c27e8b55cbe3a29cab0a7116ab8da1c24d5e2bc29e364ae7e8b55a5622236159444da4092a41c6d4e7f0ab4aabc8b9310a998d66362ac439954d8a91b4be3a88a2d4ac509722d4e11b5298aa708930636b735844adc52abc5794f4d860d152529516ad14e57b14f210325d36ad0a59fc629ce3624b1b81a9d0ec923611b4db255a0a2a533345c5412945ccc56d062b03099116a562852a2d5a545314244c9929a90254d05131b5b898a5240c9c20536103454a656205f7150e2508c5284a522503170993d88b11a40c544ccc4a50c9206828999898d9c64cfc369414c5129b050cfd927b2bc6d5e28446d1757a348b88184ca4a894298c7572cd)
(k 9 14 0x10acf398735384a8cf469ce12b915e459114944c94f4139b1422e8929d1a225321d478a828c9ad4a1f4a6932895b91120425622890a58791a46578d462ea55c8b70654a867a566a8111733d2b1113574a7a15b35a49492544495a9ecd6121cc7496f39cd44f66b1599a341955507388cf5254aa642e4ad1f6924c8505193e9327526b25939594948c919526827d08b9ea4a1f4ada4c5e2a22ea0d242b495a0ccc9930a9582a311b4c8206674145c98883a0c6d1952881254408af28e2e28e373511951a944292e5792646d3f29547115c8af08194855d054b1b15610655d054b1511610c8b55845a7c42916ab8d89557c458a1324651552ccc5284f54a84abd2a830954692945d1b4c88c9722e52b294088da54992128d88856d044a95b150593aa9b19237110ff1752a8d82137271261831999a2c20d4e4dc6c45d09938e6237333582266b1b4651766abd92fb0f214a8713e53a2e3614aa71e29311b3c54a9b66845b342951626466a7b2949a9d8a23a33e227d0cd8ea52a73ec4d4858ea223ed4aa35c852a9c11e7fa36a54f88132433c9fa1e36a553a2c8c898a6e8ca36a5a0925454812565214a1ff3346a2c33e4a53c6e6a4c45296445cd622a36089d2644c94a8b26c31529253252531545d2c948a58ca2ae907922a8796c67958991924c94a40d044c94b254d84495c9294a46a9c295e2629131d23a4688964828d354b1926a15256cce521f4892b6831545b345c93a28315465259b844881465828b9982e4c12267ea78da8d6f03))))
(br 102
(br 132
(k 9 15 0x2dc4ca9c9a9735b040ad532081a4ad63a20498a366a8911a5a8895b83ed2456cd48158c542e89f9a8a140858a435908d44cd42267a815ab3c19f1ba08b911a204b167c6e6a2c4b72e4ad94c4c24aad10246932e957836a630f0b998a2aaf5b93143c33ea7253a42c5062d498adce71b4dc2c7484693264c6d3623a4ca244d636cf5188ea8d7226a4659ea3137255888e9d44da644d5253d99ec911b519154dac55a0e29d2b40999ead6428904d95c9aa9e362743d9368192cfc58932749124a573310895193628275568494e256a6d63155bc0c64932325362654629a8d24ac92655e5c833d1f251371b07fa6a40c6e2aa35883d99ec909751ac55afb16211a8911a58a5ccf162ad27a9911a5895a4cbee5e19e8110294ac442c3da565233d0299929251f47fab44c84cd35fe40a256e14267a0440921475fe99748892b428d1226aa13da3420d462d536b113d3d840d049ea931d44a64205421cd3623450a0546cf8daec6792e11e40a7c4c8cf27a8940a8c4c9929b5a8569d45d0ad94a4c4a6624d5428d1252e84aca526990e99a85051295264e99e93f929614a62a8113556a6225c89a168d9ee4ac957856c6d3109322d5b1522a8ea263a53185846932455033d4c636895b825ccf408972bc7b46cd442d2624d35204f71d5c8ad0a342ae43e94228d5a25c8db3d362ca9b1373125c4db3ccb2509b5095a29240a8c5b9029b8dc5562f3)
(br 120
(k 8 13 0x569d2494569d21328324d6f3f9983151a4891d44adc4f63a92a6420e421066da6a9636bb1299191d52919266539325acf45c93d5ad345aa96360b72b44c94ae999c7426a8b1ec4ca0e7e23499a688ca0ca352c6d76ff0bb8e856c744f4c59088b4f4ad8e8ad29e334d5b85aac44a8a6a256a9916b5396f5acd4539325a84cad67a2d5425c95b1d8d891ad4a5464a297729022d4b195b84ed33458898ca957627699a2d6b357485b856a4c26526265162c4992d536b79f9b45d96e14e1669aad649ec2d44cadcb14d8409454723146588b5a6576cf2562b45355ab7458952b5462649ddbc7495a5124c9199d362ca6712a56a3a9933c264da3483f264f34d5da964b03)
(k 9 15 0x92a955e2bc535071b58bec22d6a13694ac64b03094a9c9ead48cac63629491a7eb114e4d54d21d411032558844d256b1b8188c87b2d431aee368d2828b90ea6a4aa52669b9fe2064a29a8323ca6a2e771024798c28a7e878dac5f6a3126504ea23cff08b256831b5287d91b81a6c0ff9c965f64d5498da8c9489724dfe26e36bb58ab414f198d829d8a56ccd762b4909634d0fa2458a26c99a4c8b56ca616262b50fa1d51256d05291521fe89908e22b5634d29a5888194c9606b71335b96a4694a589272c44d6665053593abdf62628d2940bab5504b72c2a0abd8a810af3e95ab1a28409424d88151ad42c250a633546abc5aa3a22481a0adc494c5408af508b72be62a515e19caf4d925077a495250502fb51ac63614245c3d8bb4f46abc2458ab70a326d42b109b28d62ad94bcc242a514b1b23246c498854c94b338eaedfe24c14b1b4dad498a2a274815283cca49d09d949329387adc9894a41a362964a296422528d07d3d92b53d16818a88aa3492a653624af324b0f14b212522549ba35031549abc24ccf3a850c544cc45cd542cf40899ca51b10a87a4233e371d4c9153fc92a2a90a0424a839d93267c6d4abb8584eadd411155d9255ba04117332d62a8d16a1164dadc40aee4a9913651915464a08ca29aff28c851611b4dcc44da844d6631508f46cff45c856a2828146ca68899ac651510227b4d7f83bd0637215da9606e9)))
(br 98
(br 136
(k 9 14 0xf31e61e68b55c6c50e2e14a7b9187f2aca78db4c448ab262898a877226da15e529571515644838a2e568d20679ad455a2a8191b4551367a688d95efb0998daac4984cc2ec2bb0a557895a2d56f396a5446df60e71b25afb5d821d56b569cbc2962a40c928579767da096b0b24b2b1322e499226822899227c99286ab5abee9a4ad0b132fb09714a29532bb85899295f7430977dc8cd39688d8bb264b585d0c132a72d6072b8ec845291b8e88da2c93a0678c948dc74799a60f69755cb65608dbcd5e117310f64b9a645d6d572d0ab8da071d44893abc49cf157a06932364953581a2c3d916d312eab56c4c14d4556aff8d84694a3fd562a67320d331b5d88d976559210895dc6d322ec4c91eab5abfda624c8b16345aac22d822acf6af2c62665a50e42bb08b1ed5e2643da2d4e10b4d2bcb1a268b5584495aab29442a65771b7d869916a7045ca4429454e930a2a512a116c135a7c9296ab72b29893729a91c84de2548ec850a998184ac878aaac56ede4a8ab8aabc2ae2ad315e0fe6b4f8fb45caf10221cdab522d560f67f2ce1b440a14d6d305d1450a40932730c12d715aba2d4e2bc234c945a9c5794d4fd1545aad2b1b16a5e52b48d4e2d48d916a74ac0de73d)
(k 9 14 0xab44adc34d56ad0f354cc42d4b73045794e5b88b55bce7a1fe42aac2860655adc55bce3a8114579881b094221c43bcd222ec5b95ef36088bc6c69b045594ef398822e2643a8479cc63a0fe699165591357bcc79a5e89adc24cbb10e89a2d2210e8b50ab42bde622da615e955d84a9e6af2edf6c194a34535a655a4a0ff99a06bb2ad6e226a107fccd76698d355d055a08bc6d06fb22e85840c2cff9994d81aec7fb4d823042be168f1595094d1035960935476631b05d494fb578814c516ab79a942dd762ad1569855b4c5395abb8d92916350e6a52c6c52846cf5215baee1e08b52adc4f56e56ca42b6522b5922b54b2581bc4819a62ac8eaec9693a13ad32ec69aae9f254c848ca58588b818991164ca9577215b8d32ec5da647d896cd45cd3576a56093322ad322e11a93aae2b4b22a24eab3ba5430515b092755cbde701))
(br 90
(br 142
(k 8 12 0xad112b7236cf2223891250a02f312181a6c878738d90f8991b2bc9fa0249e129779aac10944a6642424f22949e92f50a642128b4cab45286353ade6619f1b2b44495a9913240adc8d93226c44a2d6f2181aec21d4279a121f45388f558bb13d43aac55a3d4ab98889ec44459564d84ca6e4213723157159ebce0244426436aae232f44d5ad327a9294f2b44e6373d5c82b62ad32ec2e4adaa82ed4ab9176899e89b1768998c6dfe46c2e67e1ac631de36bb1e24f4ad8db3e061e60819e899206931b5da245da5c81888ab636cf8488d2949934d231763c59f031722e67a459564dbce02a3)
(br 138
(k 9 13 0x27c2869a8ba26a5047cf48d2b53e0faa55bc0c3e92a5688d29636f3135af9fe11635cdc45bfe064f4ad798af27c2668b164813ea943eac5f65345893d9accc15b358484acf622af0892b51a1f5620ee7d52d2636a326a8884aa7b1b81899a94204fa4ad144a8959ec6de626703084d16062949e95b4579d2c2567a56c6d4644cad236a355b3c4053d156958890b5b90b2add2294b13a4ad11a29aa545ade662b4e90794d8444fb213a516b715a4a8a126d622c5d31b8188d29440c24534ce31bfc4de2255bec7f88184c0ca68529dc588b12b5314699e660714690335a48a699c7f78c6d46bb10105d9e9f4ad23647ba45653d8087512b47975d24f5121d33527a6d56aae2205174cc44a8a356b04519e623cab74c04518a3808a356820612892567995e7d9e895a3c4d95e27b59554db1b152ab74c451a29a799569514226d3d2ade6749b429c84a6cab74a349b96d1374d10ea0a22a6cf6367f9f5622631b30488a3c237314451250bfc88bcc9e843c6c8f81ba54ad3)
(k 9 15 0xa334d8212ac1050d56ff44982d30b7559217faed3215af30a5a9cad60b4d93090f3a58c147d23979d23054a246a31a691a1699a08d308947d1648536f364c048990b44d2b4fc9c9531b79846e7af34d839d4c3992f4315e4bc4c89b3d561571308fad956f326e7f844aad72fb13d6099e3cccf309359ca4e54c6d4623c8b1464f9531b09f74cac152899ea628092346dd29b0ad3694a15b354849e9b446aa512ab698b712a4add33133c4c9554065e11239a64b79e91b74d4c4ca42979d3431325589526636a3055a2532d35dc446782ebed030da26e424ac2cd34c8ab34c5d9574f0d32ed2b3d26d621f4ad305130ad27a56d2d3f4bbcc3e8c156c0c79a6cd3648276074d2365592369847c0d1b34d82b1099aee1627a8b13d26da68f0c14867b1b0519175960a429d81a95d21e651b3c4aa642760640cfb519564d8a32ac815da9425c4bcfc9fb3de68184e93ec16989712779a06a54db26022829a94a2669abb404568ad2dd162768f46c8da8d9e0fb4d07d52d04408e952cd57703788710ab3291e2949b3d2432d07155855b4d1e156d34d9b41032fa6425e8651aad76608a30e651aec45c0d9e9513612e4ab24b719e9f3987da8cd326d1e19ebb409032ede27d136518c133d1e788a194697146cf55ab62325)))
(br 86
(k 9 14 0x12ebb33cc1094a5d7667a642ad2e2373534c4a9464baed822ecab0ab36ca45dd645d9573567ac4a89135088f4b89724c9b6784fb4d82c921e698d343d7624640d4ac9146c120651b3cca3ed0b43c79c9c60b4c27d83034784bd4328d097d8b185aed571104aa65112c4a513244488a5d6244458d354b035d844cf644d2e0ee4aa6c4aa268b52c0d92f101a65195275295d34112e5790b40d2621297558a729474a4cab6991b29c2067b3ac25471110346d461d48d295a655bc5721e2a70f189a4c9b1e24265e2644952ef189b4d921e26d2664cd1b84cbc1fe46a5ccf8482351267c26360c7091e28d33ca581a8c8d9337f8cf8593346c28e66ff26a4cc25422130b1a6a1c6e2214b330a599c3de2e95dc744b84aa931b25de626c4266a2cc6d46226a35596e15f1b1033cc4444aca5e6af46913043a9e367fc0c3290b5793ef352a2c1edfe5387f21288a3c45bfd3ed311a1170312afb9b91326f0322252bed1e11999cd4444ea4693352a544251a1d48d23d6252d263640d1314a9993381a268b113556662668d10eb107799a96931b14a5892afb7fa8d821fe78a4c3b94669aac1d24aca4ff4996e14669c4556691d225ca32dc979d2939482ae12e9889d4999352a5a618d03045cf622d33c834e52c13c5114a831bfc1426784c6c948ff999099ba370309a98e66fb51a34146fb40e82095a0c0ca0a6e99c2e365594925e9e9463ed2b411039ec45fe34d3378a94789fe28e5bca43e863145371b09b378feff818950ff3ea129b1fe972ada6206999f73523678956770949fe7d8187f7d9654645c8b8591b4ce699bc7f9039f9a67d0c64ac240fe591dc6d29a12fb49ac57715)
(k 9 14 0xd38896e20674853c0de6932ac29e2274b4c819033cd173d9564ce36a35c897a4a2052f80a64406864066608978c8606b70ff07944c6cb981a5e40c53ae64311135808898d83e973111e32524b1b81a8c2366f998b980851c6c4593d4194649ccdfe50ca19730f2871b0ee67a6a46c81236772e4cf37cce16e95d8749e69b092c6cfaa32dc49a066987d1039e9568905d5088b9573d44c6d0a42ca687fcf507330ea2c4ffa6c0d6e45cff46c88a4a8dc0c204ab92852513171124ad34ab8dbed4629b0126e8dc0c40e6e9283ac754d33e664dd1b3ec2dd2bb11a3ec579770b3e840abc0fab781a2cd310334d163ec4a9d30b41aec10e7d8184a995f6a39b842e668340c2545927df6a334d1e11ae929220679a2d1aa10ee29c51bec8b9e93d8b89ebce5a95222a0a3222cbb28c9ba470329af342e927d8d88cc0c81aec4a9193eb4c5352a1f70108dc7c59a6c64faa37fb062aa5)))))))
(br 129
(br 130
(br 74
(br 146
(k 8 16 0x2e96a0ff1124d62c3132bb02ecfd3a2744593b3f628484d29d0ef1b13a509e2889033f5a93f5d89f1615066a3f93e49a75727b0a35c85dae42e4ada74bb5913a69a7e7d6188f1a74319d62970995d8a32749e8f14ea7d72eb0f61174f4781fcfd459a68f0bb1b619373c48d9e25d5d8c534c2a9a73d14978bf572a50fd4e91b528a15d93f2b31b2b29d09d93a16690519f6364ea056a2742751ec32ed621e31b13d93a167d3f425cf6175060f7273f5861fcfd49a7572cf26e295a626427da66197649ac48593e27e6e27e36a53686f1a684a4c619a634d0949ac453946814e89115937a642c25551849a7d72810b914737a7895d05594fa95fac11624c89949884a9a9975845c6c1d67320c934e9168f0f14ebf49f9d64593f3ad3a1d4818da8d9e22c4ca8c58aec589fa4ac5b22d3a51a4d82bf)
(k 9 15 0x2133d4a40934f97f4362c84629821765f973358bbf49087b28cb91c6522e44c8ce60b166f110fdaa84fa244fa6cbf628cf1fa8926c19f579aafe92132a727c528a5478a71fe7ec314a29458a6450962859faec5388d478a34fb043691144982bf1fa10aa12c66acf9ec6c6294614a8f3fd864557e6788d3145f98a4a51b678b92fdd73d8884685fc6d3b350ee34c8db08a322c935fca45a97e678cf2fe3611a5f99e730d3234c55cad6522fc5893212c815aa3e4f3d60c4c33d86282c30dab14293f2945d97e7f94b4d4c8bb13243d0ab111630ccf8d9434c88b4785526cf6b52ba9e85a9ed1ab91865391623c9fbfc5296b1ba69634fc4c88f52a2e7ac588823c99a489722d9eb51625399e52834cbab51a6a5ac959295113eb0c222c311b3da2a88a7d6a4454ec513e5a89761ae5e643cf14544bca445c44879fe94a828894113d7fc454ac322abf07f9ed4243c889498dbfd4abb1f64a51161ae5fa48529111368934c87dca541b693746c812644093e4cb4c8dac88b27c4fcdd4b3d09f5a9760aa39a642aa4d4e46cff2bb2152b149483da7d6a1ecb0a6a8f1a646d646991a7ea4d86b960cac619122d4c318261bf4147376091b23d863f573179a842d2eb908989b0c87a6ebb0b589849a7452bf682c1938b92ecc318650ceec1948b1304b91625297208f8ad36b2444b92c488a94fa294b130526c31e27f91528693cfca18f70f3fcfaa68c3264a4a82a57eaee56e9))
(br 98
(br 79
(k 8 13 0x3045b88b60cdcb91825cd3c8892e2dc469428f1a6718a8712e4f6129b69c4accdcb960ad43d92111711528a127e9ba36810a1459a68f8a89313a5850249a2d82a713f4ad3753d1626e5cb062e22c45a2a8f276b70fe4593a7b0ff528419453a4888b40b054f191e6136812756e2d51b122f116e9d1e22d5021fd722dd3b3f3d81ee7eb94b84e9727b07d45d168f07d45add4a53c4ecf414e9e46e7a1b49d95d64294751b51e465024ec5c3a8da408694eafc12229c7734cd53a10b36a3c41a754ad302994e45a05fa14273204da1bc8b4ea4d83250b58d97229cb9055275727b7e8a74c8a70a78da2c2e4a613ab93da4d82fb)
(k 9 14 0x1167b53c441d68f1174f53bcc459425d92ec108b7e88b6087f99c8b305763049d5c87d881958813dbf4f323c11e7fa84da232959746d40b054e93088a4a8f222975a86d1e2f32e53a56cada2b1b1764553f22c6d49bf445bcd4213a7b14f92891236a195a3d4ec30c325c9b5a91b24a9ba36bb05d50982888c190ad5162d48e9fa4959a25ccd5aaec3ec7e93b2b4b98227495c75d6a740a642924d17c4bae425de25c94d4851f25618b93f45cb057625692bc4ff142619363c4ff3dbf453bcc3d92653da624288cac244a192d3c78a6e8dce5868f26e7f84ea0c9323d4ec13689c847c65060fe4ece4f6a72729b1326087dbf4994488da6e992369bb0672bb409254847e9e60f6a760a74304fd33860c65e7372560f7257e92b79bc4292c329c899fc6c4949d4842867a88cdd86285390419431792a569bd3d4e8f45a9460ac24866e4dc5290f485d7494c860a2c5da844849bb05169d1379088b88a6d6a14aff0e33f09d4493752a2c3fd1b24521a48a1485119b893a429d389b5861c46d2529ca0511252456c2889fc102ebb08c13ae530f18246d29484608939fc44daff5384ea2214a7f8db0ca18b530672eb21e1d660a757e8b8992b13b3f44c11e6152cdc2e49ba2d4ac305d9d88b26eeb47915534c17f85d26e4e8da27503399fa9e321428f0e25bca29d1424082fa053a2449b1e240a849d36cfc22c2d51649cfd020e67891e912053623a811e2408911e51e6d509292428b09dd853766a053224cb7a7e7b132771328b21e1ec9b9f89b5fa053aeb08b27a95c3c45cfd020e61451e6d50921205321ec9322d3ac107d0fa771e26d11641936819c88f1e24e9dc959e28b2ea964ab7))
(br 92
(k 9 14 0x93b0c60a356a970bb26ac35a88d9e6cf668305271719e7585dcd58274c246099e5db0d1aa11355a8893ad9aa3092b0526518a3182749274fe4a930939f9d6b784825cf63ad4693051c95d6b72c4fa5aa748e8f17e94f174a7bf4a6304609fa3f64abb24aa38b8931d27eaec4864a7e9215ba8cfa24a74aec494fea35a846e324f4fd95d8c9f87f9396d2161a944b99e2dc971d63f576a1126418d6214e23ae6ea7468758428ff2567a844482de7f2575a8d9a1a6a71d65da5ca35a83eadc8310b4b89ea566b53b4c46846ce50a235821f5d21a739225fabb11d3f96e494fb7ea8d4a810551f64a14f354e92526b3d0e240a223349d9acad6a16a55528cd092a9e6a52a743051a3f444a32c14ebed061fc53a2e3a6127da344ad9ecd1253d925608b71ecfa122fd0f6c17da752613b3d1094ed3b19276892129724a4956ac107f8b8ad9dc498533f87f154d73d92879274c124b1b8ca94529fa224c1232a54ebed4644429d6e11ecd19a7b88cac3cc7db051a29c7d94eabb041c4fa20d4ef34e89ac459b190fa1ec8f2dc5b9473f6685d2569fa165064e930fea51462af7558479946478f76f2a8fe29ce3350e693a7eb74ec95d69f)
(br 116
(k 9 16 0x8b1f4f644a7425653a7c4fe568ba29e2a50a74689714e6d58892d3495bfcf146c8d88ca232b44dfe29a469fb2b0fa7ec95e213d3f96e5d1f48d9ba2c0d3a79372511f2b789fe16e3623c8b0b19e9fe6e6d52b0c40895a4af11fe4acba3e895c3c8dbfdfa8b1fa8d9257891b465fe6d27211653ce445a267a26c45adc95b4cfa4944594e92ce41fe8d97e82897ea054abb0c33688908b9490922e6e30e371510936ac51a2dc8b0ada05462dd16894eafc508bba192b3891b4a42dd36478f64b91b52cae9234e26284992749708f8d9e24ea964a0fa399152951e4eb4d3e494958a59291b5f11195a4ab729a295430b252389254ae22d3112348ba46cd5162648b0a58daec4f6367f87d94b0c4b8a7698975d83796f293fc3e93f5fc6d36b104da563eca6ba3fd37a689b23629c9b7faec29e3646d1ed39ec4445d1622e8b08f9e94b1b2ba496de16f5dad892a6e7b3f618aecfd2b49426edb1b5dbc4dab505b85ba9cbb3d0b76194e0b792a7a8b13d47b4d3e6d5a89ba3634ca726e8340cf4958b79c8d34ac779286f45c8b2a6a78c88bcdc21da71b9e9b46191b4dd1626e0d63aa2c9392a7d1e10b92a7c9ba2c27e6e6f4191909f8dcf54efd529294dc22e6f5d10623cff4987120d3e15c5fa0d173510922d4626a24e7b1709f9bc2506810c32fd4230d4a24c6b2128b97c4661271212834f9b51a24c848bf92a8c495a61b526419bc1dd461dc9f69ad416da624ad323269cf4da0d651c653d40a9c9e93744e5224d0b9588142440a9632204931fa23da6a50da3a902b792a2d3ac1)
(br 140
(k 9 15 0x27c47a2cbb2821ce4a22d4611f414953e224eb1fe3fe7e6d53adc11aa31371861b51b4d7fbf57613645a34c308d66a3c1098a9d73722d1aa327e24e2afd5f86d2042ed864553f3ae128d5ba8408b679d68f126fd13e409d60fa813ac8da2d9ea35f8a713e36944a11164f8da7108b2e88b28a2427c813e94e1a67d22ca73690929cc30a240a2d133f13e408de4593f4de12102388409cd42bf9294eeb5ba744f8a728290a2d1213e409f4b7a7e7fa2c45a9da6147531033719f1b11626f413e8b5add4eff067a2e360f7113f428addfe26f391373fe72b71069bc447f86f4194e9bbf502895d96348553256ff1fe15c4dd267f1b11e164a799f111fe9bc84fa3f467a3d42226ff29289c6c3ccfe1fc6f5bcdd128b61a944088dce433d46813e87fa14b73693e30cbf14629453a05e6cf14a758dab746875afcc309f478eb51b3d3a2dca533c538759cd6e6d04ebad6e518cf222eb47a7d9ab101c6129f10642512045d1e133538a8c27c84a2e6a1164a526bf36a851a1f6a31464948337840a8df66188d26e89906a3112468eeb745a442dcde6187fc4d1622d031d08d459265889327c8127e9ba2d464dd434fca108b40a256f090f65b82e9ecb7368679f6514f89ba6a9fc251d1f68ea2502a74e88122c6d29e3688f7d8de45a0c3f5161ecd322ca7a7e7fce4daa706d117371169f4788b1b445a7e362ec4ddfa8b7fa854ac1)
(br 146
(k 9 14 0x1321b44d84d97ef175a656e26ccf58b349a8771354f902a760837986c1186cf5892b127759dc9b5b84ca8c9319e5ba2c55dd667a7c2aeb77599e8108b5b9b57e9d1094789b1371b16e2e9328f3c4da8e89aa2c8126a8f2ca7d88b67cac699dc19e81518b72af3545afc5ba6d3a2fc45a9c7585fa059ea31329b66ad420522265763ac2b9033f0794fdd6995b82059ebf0389027b9f84fd8541282b08735fa0450edf2175add3a30cd3136cd25224c9b4eadc205464eb3d6226c38a5c389e2cf09733eb29f2c49089f0f69b23cdb1113a26d3f3d88f275d6b709f25c3c59ea39389f25e1613e4ebad6e815a823da6b50da24277222789626d162594d8a494936bc5fa484f11e28b69b0c2c5218d8fd26de226d02bb09f8b240d05218d911484819badd4a7d27e4244f6124b9d623c8125638a168b679745b95d2e9031d2425b88b28cb7409f44f8cf3d840b3c5fc2d162657619e8f11647cd5864d46f4d8c31ecbb27e9b5b9b56a1dc8b28cb10589c4fd26cdac31165198649b0436887458cf116c14983ac8b67a8d02bf25626c7b9f89e9ec9597e931dd822de87a7e770e68175add3a2c41b61627dfac11fac32160819ea64fe4ddfabb077618811e2775dadc368574593f43d769b5281fd3e7b12b67a168b19ea31320868f52a6c4d89b5299eb11e22647b9f826d02997588dcac9b528a367aec4f9260bb42d02997581033545a3c49d3550d02a367afd9aa1)
(k 9 14 0x226788994e502bf15b3ad022728b3ae26b7282888f346c69c451646cff1320f72b889377ea057605d9172b7f8598da6f411fe16637112364ea6e815ba9426a8b8d8a329c9d11b3ba94995b8a314eb714644d6f390d389a65022348508b67bcc990eb5bc4de223c29e6a89c6c8d9e223c7b2ddfe2de6e34cb7898b734d4f2b88ad42049ba656a2365f20c51c4c425464fcdd1a204fd1468d34c1ec8b89add3ac1045c6d4a2647fbf576264c326a36a2afd5f8bf4e41b58630d7e8d11b5da9461a756e0daa518653a74576b694a358214abb22c5289346b0c4285d799822ed6eb516b8da521fabb30de246e8230449afc7eb0c7eaec498ff5dadcbf5b0acafd418dcdc8d98243c3693b3f5b846dfebb7ea9e7a132bf33c6684b87142d16cf5a88d33d86f30a75d87faed862367faed4a4f47946c3f87f1ec775dcfd6a26c9311a4e67ac34eadc274a70ee24d16a561852c3c5ad1aff5d88ea2445987155fbf6920a54fd8626576678679469d33456d179aa357f1b17646d155fbf426e36a3582304bb22abf7e8a514b3f14a9fb0c234a527cdac11154fe9222ca330eb6bf0fe30cbb46b3e373d7d87599ebf1462d59e3fccf6191533d7f1b1fe2fe364e94a30d1b8a87f75adc30c5fa2d1a4e49ccac49afcda2745f99e22e6a8d1262dc84a353a6d9eb0626a1)))))))
(br 126
(br 82
(br 116
(k 8 12 0x24a9b232102789464a8b040d06324d64ad313b9293b29e6a4f525147358bae48b8972328ba36a76992545c4ed1b3ea3cff51823e9f2522a8c829e9e8f8bcdc53c6c29e32ff458932328da2c4f6364ee32a711ba09199d8b94ae172524e0ef5992845c6cb99ac5d3ec113550636506324d5414ee4a494854d6be22ca924a8ca2a813c69e283252e4a0bc61e2e44c6831b1161b54e20441aa683197faec2be9f91f3b8a814503413fe321749ad963629c3c5165f26a465e24f6367f1394d6c61fc8ba6a3e2ec3)
(br 102
(k 7 10 0xff14992bc426c3c64a4fa2d5a28c9b27a4dcf198853d36328b44adc499064588c92578a2d6e08f3c62e8b5388dcc52511b989e34d2371d08ca2e9e7dc4536c52822849ba250208b29e6d8ecc41bc673688945c649ac95e224c8b19c22517197f91912a5051944b3e36bb)
(br 81
(k 7 11 0xff08b27e4af12dc78840881505e27d92840b3c409161653a8f8088f3fc5067a92a631b4ab0c4ede29b99e7f8f126e8133cffa887d2b489254ff12acf8daec4189d08b2ca3e023cc4e85947c04ac84799e59a0c94fa24a9ba3cff5681d5174793f373fc678ba41d3f1b4ab048d898ccc83b0e3a21cf38c93509fbccee4ed4b4fc764a565193c45486b4f8fe09d35a7c8127944358fe791353f9962eb9)
(k 9 14 0x40409330dfe5ccae9213a4da66c32e6031d045bfd1b538ff4f96e618c31e28da2c8d9b58a07761c75733118a5c89b6187b1e28b26d6e14ec53047893ac32e69e2e445adc3bb0cba2dcc12e53f25020632a725c29e328b888ff20440a8a465fe8b08ba2e0240a758646c4c89b94516ff03f99c999ba057646c80c5ca8a6245e03351179bc45722e49d26e8da2c4de229a9b4811724653a4648ccdd1b45a7d8226240a9c27e361e68b2049f9bb043d840bcd064d91b222a0cdcff45adc4d87f33ca78d895a6250d35fe14e4dc053ac311b7985b99e4fbce22b93ccf43c64a1fe9727a8c902465a619f1b3fd16a70d322d421fe8b56a7d8226c789022064a7d22445d254650226f197f8ff17440a26373d5d8a1a7c2767a464fb4b94e8324c2765b1e66b53902d32329a89aa1f1719f1b0ca304ee40c96b2bb5ca1c60a0218261c3d1b988d32929888f80b0c2069298a02c108097586404a11173da057660cf66a26a3cc2ede3358ba2b0122a2e43ed3ec12ecc38dcc446d8646c655d9353cd7227c8ba174f1e44de9e6560c96b227c53a2c930613fd1b9888f9293746e7ad31370f633a2502789fe22f3533c2ebfe36bb0d322d1e4adfe17636c3a092b2669ba4f0111e5c8f326e3618a8b26c8db0ecf3111b45d766199e21d1746822e6e8db04c337887176994d8c12368b79cf62295))))
(br 100
(k 8 12 0x132c52569b89b1f64ab72524769229e8b1e29f92ab4609015488da52fb0f14f897454c145c955a8705920e67982658c91926f154760211b5090144add0a20244a0eb711d80a321943aa864ac14e853cfcff33c9489d99a6f7541c4d53afb13a13b3f25cfe678f14fc955aa31362a54e22cfa1fe8b448839f64a11541d362a46d498278bf3f459945263a889158c91551bfc5393e22c9f92a0ef156b341f4894592530c4958244a2d3a1128b4c840516894d88d2144ea252508bcd53b015184ea4c4ea52a30c139a7c26a9d18b29499b48ea528d91d2373544925609290cb373fc3fa171b8aa2d420da7f3c41b60e9d22e11b42a7e4a275f6a326a8e9192571d4d512222a0cdc94a6a88a831b3fe2a24a7d24b1d60a2d5a08b5689ba2d8a4a5418c810d173780c54456828e8a12b4c594c1c45b3d52bf)
(br 76
(k 8 13 0x5fa74a4ab45f8e9116bf5690211d8399ebf5484ec9d1b045afd5b1110708b56cc5015fc76aa6517e50a0e4de222b51da48448cabf16ecd0bb22d7ead9888889d8eafe0205f8daa54d2cb29749d48e8a19e846d1d5fa86622a5d2102bb2228eafe02850bb66929568bb17e9d126ada48ad1825d99a1366f0ad788f14ea4d7f1d368c10a166aed022b43c4a18ea626d15a22d3b073056f250f622c4c59f1b5488dcc4499164499f411164d883a2cbe67ca422d9f115f9311027fa374111b5fc447f9129b5d911256838f31be7b2925228eb237c9494869a9cde1471146de73160a5443c5b850936957fc6e6214efb494970712864b0708b5b92a2867a2857ec10f2328b729ca92e88da9cb73990b4fcc6522dc8116e771518387746e62cd08d9fe7798a022364ea2d82bf8e881262cd18222d52bf0c1aaa5622c5)
(br 70
(k 9 14 0x1825fc6460ba445e0e3c483a867a3ec99c2e622ecb72e45d96ea316e5cb34bf8cd142fcc1336322dca713ec174861982a3186e9334a4845ccd179bafd4208b7fafc5faa55b1508b3ee625085d26d760e6a1618a15c86f60a542e57e11550982bf14ecda48478bf33543492e60e0e253b0cbb304508999bd82bf0bb50972cd8c8182bf182877f973550a333446cff45986bf50843bfd5b159885c842ae6b28709d61982a3145938b927666bf80c7429e322fc225e6a360822576a3334808bb44afd521155d9833d137519764c499bfc99cdd16bf568872fc3d92e79d142fd5213d699b54e4ba157219a4daec56912bf098a8de6c10f64b9e6b94ac4429d72304b94a85094ebb2e59a2ec56942255828b30d7e28466942bb01cc8f46e931550afc6791533d7ead22e1073f33e36b97d85d97ea12b4568ad609373fd7f4f13b1ec8da25761a68733572a702b4e22eccf4ac6d7e1771b5cbec5197e2a451b052a1429529e8719ebf5cb0e6206551b0427e2e4aae48a8a38b9176083bb0c4ac5d734b13a5d96e45517608274d64fcc143c5d733d23a4de2a1425c94c8f26e4ea8e2ebf8085fa2c9989ba2d7e2622466e8b60987150a92e4a761c6c46d16619722b44ec8bac85748a8cb960c5dd335)
(br 64
(k 8 11 0x4d48ea141eca39f91967a7442946455d2a909aa554224acf1298aa859abb05394674cfc94c1d3a22ae913f4dc959ab7083a8e4a748519d3251ff1d8c883a220ca48c966aa3256888652466aa74ab042250751935495074f89f67851cfccf14621ca34b8c383c7428e7e67861cfd433542883986a122e7da0e9f13f110c350cd52ab91863ed255384dc956e13ab705d9f982a71ae7a2eca727d2a1075ca7c4dadd9a254cd888b720e92b363ac5)
(k 9 14 0x3c4b724a22e02bf152b93345b93534c9313ea35c919117010db255fa745fa0e8c824d7e6f29e621465f99a932dc5199a5f8a324d829f92ab45f952334bf5b901304cd4fb1461845b3d4633d7e17e67aa5726688a85ca7cb79acf48ab355a0a94988b4fb34568c14f952bf628bb0a344afc5f8fb5ca7c519763ed72cf08b46d5228d72c34a842ae42e53ec5030ccaa709327ccf13ef398a02a3608c327d72950954583c58a8b4f866ae4c5499192e4c5067cc52b8da5586a92ec4428d823343fc60d055ae95d84aa8c26c60bece6a120e368c21b582ad5f85fa3241d2a9d12b146bf4aa84518713157e4aaa5863a46686d5fb145fa84499254dd16ad08b1827d2fe32749071d25fb064a9d08ca2d9aa95b8cd2622b495518ad74b04518c5116ad669d2b70fb18a4d4b73fd5a8b998ad35860a628b858c5254ad28483a7449656858c5255f6c149afd3e1494953e6299ead2dc2a5762a5863fc92a028c9429d60a8c1c66222e02136c3508a12a58a0ff4fa8c7f96e8b1fe495e260838bfcf145a4d5a28549293072571918233e6a22ca136c9460c053abf049b1552262932aa1bc8b98d6ca0d255acd8e82629560a8c5198a2dc4a94645b3d520b6930e24aa6e8b56afc465522ed2a27ca96289327d1533c27d1f3156b362275))))))
(br 102
(br 116
(k 9 14 0xbb2e48b9729f08b2b49d99adc4d88b26d3eb517e5d89fc94b92756e27e9f08b8582a916a149afc113095191550aec8a8a35c952b79aa04116ad5f8a329c952a44a953235c8ad08b3aaa44fe6a3c43d9e64ab911e4a9724251b5190b45936b54f88a8a71964a912b453ad41764dcfe4a5c88aa2d528115228c5495a8b99a1212bada261b66e8b5a9d56f110a70da54c456a1464dc445096a116a988afc94ade2a1e2a7112a30e2889e29b14eb914e5a899c45190e638c551684adc8b89b5a89b8493112640c5516bf9aa348897623c3684597c8f26e22f1243491165dcdd6a26253e4683c8483883a55764cd6e2ec3d9365dcfc3dc6c8b5ac468a42ca32469b088d0de248d022468d9bd36bb24642c78d34dabf03e97e4da06462fc8b2ec948f1a6a6cdab792a64112a74588f5192129c78a363cc953628c5388192a6c3fe5653478cd6324ad3726b13089464654f67683276a790899cde2a23c9b136f30a7789464a8b5b86f24226c958886f21c509369992a049a9371b2428c8379fcb711148cf240a6e4a1bc29c8b8ccfc45a7e7f9abc422d6e12b2b8888b8cbfd76a5)
(br 136
(br 92
(k 7 13 0x152b712abb1224a96254a4c9a96e5890e1d7354f51a3ac3988f7d9d69354a9c83879928788a27324a859e44fe5683ad4f62dcf30f34251a489093a8f33105b95b3c398fe254f27b498b52327916b3d08d5387b5acd440a7e16e85bccf32575a7c46d3e102b7212464fa41d6a9f3d840c945f99c929354f5254648a4d52538cfdd6a3)
(k 9 15 0xf14c840a657627e811071b5365d93f75a656e41c329e26d2165d946cf58842d169f102a31929b5a8a72dc5d878a04789b56e9911e408dab109b369354584797e67a8d02b538c94538bb09f29c8baea6a92add2252851a94cf24a9f10a16e9316e9b928a726e6a6d58852a3c6794aa31469aafc9994e3aca545add53191365184d9ec67a8d9228c3da6d3227c8b13f6499ea30f63ad329b9288d1d69f11a4c86967a8c1b47b4ca6e7a22c9b132eb045a65525f04ca7a8b54893a8691a7f252628b0991d6631b51b3d7e2645f99f1b13214b411327919eb5408812644da95e325084a64fe0da994d8a30f2408b27b46cf57695046d9e52a5546162529fd362546d1524f4db374982f8de465250db373fb243a8de2d4feb710b262a9649374949b9d56ebf4591504c9ec5ba96573d08b9a85da9c9aa2d4b197f94504da55333d0955d89f1261bd364f9b43d94a26cbb4ca56a216e2ddd6930fe12ac90da4aa65d69b14a26cda26ca54aaee7e27e9b4642fe661646d9fadd1725788a322c5896c4cafc4d9e4519164953654d3c54974136852d91b518994588b24a9b3ca7c548793a88b26e92a6d32b547ab4255255a8b729d064f45393e2fe461fd4b510409e325959f73f19d262d4a8899398cf4f07f52853cf532fb1323c503254d8495e2a512629d1a3fcf1529b42d5322654a950b54c89952a05762b4a703f9ed4e8d14e1a4815aadc41c7b5aa644696a153194782fad5024947b24b0778a7c4688f8c8205e7252333578a9516c5))
(br 120
(k 9 14 0x1765384c66b1b5a85a9773d4ca542656a7984caecb583a848389f7984eccca72d56ec5226264b12de0e1b4952c67aad0b94c5e616a9b132bb1329d16e8b8385ba648bcd6372120e5b8459d55a14ec52c445a969a33c0e2529634d4a54e99ade6b19099538a73cd423cd722e4a1a9d5a0eb9eade2617279cd428ca75c96a176499366d56d0c529925c85ad0d5a0db430a736ab532b79885354eb78cc745c845add3a4d475838cd59ea304d58a8b4f946b501c66acf51aec4e89b13b2962add0226c28ed61b451b3d26bf0cf91a8648d36bb036afe3a23a949b55ab74c8a883fa6c4990e4c96ebb9f9b4519764d94d5bc1c51976cf58845a8c9f9169b2c44c8eb26acf4aafc48932b70eb4994643c3dc753616eeb0f242a6d3e13f5b9ec4d9375bbad163ac3fa8294a467b4aab5922ec24d425a8a12557628c37962bb0f29f569fc176589b51d1e7355092a22c9f25448e9a8e9b55a9b0bb0991469aa0a2d5ab708b3c8d21364f91f3b11f1716ef33684dadcf39ab154b25)
(k 9 14 0x47ab490b142a48d2c4fa4dd160da7911e4edfe8b53c642de6e22e8b478a3102b723d622dd3f16f376489506d5bac4518b53156e8194c9445cb14768a52445cec45cfc2b516326326288c98a56a2d6f3329262c5c27e9b648b12769fa056f2594c1c469414cd6241c6295b314968a27eb516e4cd1756cc45696e1029f2dd8b072166296f2594bcc4185088162ad464ab45295aa711e3255abf071988a592844aa444a9485ab68223d3f3fd4eb74584956e56a7c588b53ec5894b25b7a3c478b55bafd362c4a52fccf1315054a58ab44596a539feb75d8b12fc6496294937a08b129662a9292b09615aa822fdf622458d844788d5f99e7113e2d51ead98cd49885fa064ab711a5054a17e8b14ea96487d94ea90fa9f58c65471b1628e8c92c66a0b915b299acc4324e2455621cc8f98d356e2345d9275a9315ba64b147485856b2427e9236ac6322c47d2244d916ad5bc545896a274892e56e2e47f93e7b17ea6a248cb3d464f458c645099258cc49ea62cf42851916c90dab156cd6362dc0daad8aac49aae5e62425aac45d85da551a4d96f2909b2de53150b79e8a1948a32ed731d8384a9725a8799ed421765fa859e13eb98e851a84bb146b92164f946b5172b794a045691d2164dca5424a447542815d9232056a2b48e9c56e991362651614491a644092b29142cf5184aa8c90a6d6a26c992756e252650f64d9169d56b242062a48d298384d66e94a4c264f34a4fe9b36885a7c206521f4818da8c28502bb67ac64b09))))
(br 98
(br 136
(k 9 14 0x52ae42b52629d1a4c8f346c8f52a2c4c95a5c92e5a9822247d2349945a7c4f898a9c3cd4e4fae51a3fc47cdc23cf39bb0427de6b9529b41e64ca2c9b132bb52845ad53e4553f1ec99132799154791960cdd4e8120e60a2a08f53cac5396afb04cad51e78c969a29cb941e3a2d4608f65bc8c2f9730708d9368f304a2a503ed4f553ea641169f2656a5d9ec840a8cacc17fa9d26236a7698ada0e4f4da8f2524cbfd8616e539fc2663a14ea52667a22ea52655a8f45c4c459822962a2968a09b5a94e29edb154688a8c136a944d86d95a9c548459ed4ec91825d91b22d4e8d0aa30c4caec9b8d838a34c92651627d82b5a68798f647b0c9f20422de6a52645393ef11361ec5d61932b50a72d4bb8d8ce1ec99459828d9ea542251626c46a2d322ec8ea2c4c92a9b5a8b53049e91b8e8fa1cc8146a2d3e26c8b1361e241e6685a148aa3d169f10745b0c419365d9162ec8b8ea65522ec469323248d8aa0e608752651e78a2d5abf)
(k 9 14 0x50a542dd1e4ec844e836c843ca769aa50953e90220e9520e29cb7a6c841dc9b5bafd3ac907594a9d1171311a3ad3abf5b88ca3cb90f63b9169d15723c5aa2e45a757e8d6083bc5de7350eb3050790a264944cb05075f83ae8689adcf308b89a430704ca064a13240cee0ebfa2842c1cf3494c15cc745696e2dcad538b70b734a356a14223cf32265fadd03396185b9dc6d0f32116a4f91309136afd6e24c8997eb7568a708b4fad479a7444c839d6bf4eadd032909f29ca53e93b214f30bf4d8bf3badd3a26c8b44cbf56b264a20434c8b27642a514e4f88d294c3478c35fc6c116a52e8c92953a2368ca4a6d27e495d69d5fadc464815385aa7ca74abce6af116e4f8f316a60822d3e5b982b5b69f446c2ebce7b3523679850ce494c850183841d6a9f60c7502262f313ec11e660a551308b5b88b609313ecc345e36bf142809fe304539868bcc6371d0f353931568f341c5db052a2dcc12b62609f38c1c5a9862447145adc24516ad1265d839a84399029f45b057f294688bce492adc53516495a68f095a6cdc90982ff1318e93dac84ab069a4c427d83598bc6c2452a408953044f6b3318dbcd4a27c4fafc126a92d653071314052a4d94ef3226256949ff4d908225169f1169b5fadc8989ba368b5fab59315))
(br 138
(br 86
(k 9 14 0xdac90a7609350fe4d50ea526ab15d9922c56f3f13d254e95a9622349528c524e985a6a8b608a934c8b232a364a7c4751a5196e5357142ca364afc4692a4fc4ad5d0e11a64aa546cf29674a2611abf3251634c64c945f8b6c95928b2c843aec9b24c22d3949b24da324b706767a8c32489a0eb745afd521d441d7e4252360a343ed7669ac4aa90b9881b507989c4b1306dac94a851b04528379b562bb1574589ca227f4d8529fd46c90e944488935abb25161b41d28b9ad5d2626a8d51afc4989326cc9294da44ce92529aa8288afd16b79b8458f64d946c92dc6484aac48ca9421d4a58cd5762c56f3f04766a8d216c94588d51afc2c487255760fea951b3e36652224d44ddd3114683d917131319aa52117374ae22e95b88d28cb16787514288a344dd0b88894a82889d56e8b03fa34b184a4d7e1d49322c4d4935894b190a545c2c255468d0ea888954989f2551a27c9552b4d828f045ced9246e52296873042967121d6b1b8e82fcc92dd17338889da968b10f1114b3890929cb543c6e6a12a9b0b54aaec648c94a859e96adc6c53e67115fa2e161453d254b16982854a51aec22c53cee6ac114ec923629d3e29cdab11764dc9da368d236c945afe3211a8b146699352942dcda29d52c945ce46494669c6e26ff)
(br 90
(k 9 15 0x29483992950a550883b4d2b2509722c69a54e630c88b4d1ee91121ed2a1d28b46c28cf345a369b0c146cee22516b70ff1471b4488f74aa450912d35284291b47ac450882811d24a9fc12b11458e98daa429452a3c9aa0542b71e688895588a152b4cbb3d27a2c4a574827ae969a951147845ba5110bf26e134d5b83260e88a54a116e26d622c5a6e994842d2b117f84aac42c54aa10e90e99acc54a09f6996e4da849558834d4ee90d254a56233d8d9b46089f2de4a27c30516b77490b2dd0242c5f946b734c99c04619454dd6ee90af975522056e175a73d888ff0ff90db4809d2a90f2205373fd1622d824f636b70c1929d30b226a4890d348dd05119e8a0a228f928c14849bc45d2d3528c11e660ab2306536d136182953991f4d13646d4d5b8f3304b769cf42ed6e0db0912b1b4d89526c4da7da7251865d80dea3ca6db1b4d93727e4fc6da6e9589f49a98211e5f29d37889073cca49e64a60f61095c6c478c328d0b949f6924d53d84b04426bf114a8c10a79ec4428f2983935608a7abb0b88a56621a679cd4459a69fa6711133888c19aa3c4d5824f623378089f13545afc4d9114589b6998329262848956092b4dc26e632969a3c5183692a3fa3d8629c9b094d1d374eede8f0e2306929f6988b26aa35fc6dd28d111548bf5b9fe183292925fc6c5b93d6995538c1c41da634ccf8d98313508888bf60bfc4d9465f8a311abf548a511e2a50e5d50c6e6208b99c46031d)
(k 9 16 0x2229c822d11699f5d2c31018887d74aec8088b26ca7749421d33f3eadc2349b2328b0e940b4d8622c3a5023a51654b4d6e8f02227d33ba4254814fcfea35d85492a23502a30de22488994fee91d22228d1366d33888a6c929d3194594129ae9445a68f618a0925889f48d282496773d1d269d356e116699f44089d8fa8f6989f2768b5bcf49a88bba5024f847cad3127b114aa35833714e284895b87d0ba951d29b0b79ea258629c9b09569b044594e4d89ea24b6a5446ba42247d519d3193fb0c256627493611a891433d3a66a07f8b90f3d182953a5a65054d8caec464fa2c54228d3d44ade7e095a681467b6f45e6ec3272c14781f53741cf4c9046a2d4234d2ac14f8c32ec46a542551b31162608c32ed433d0a34aaa50b11e22d822827d51c659f1b1865b98217661c6c4ac4444adc21d2ac19889f916c317661c6c4ee7228d21a6adc4693b5042dcef4d3eb0632ff)))
(br 142
(br 86
(k 8 12 0x9d3fcb92365c8a1d553d94c1c349326485b8935fa641fccf5188b5fb254228c69325832519e5f86996e34d833d0c143c4c498b726516bf4788dcc41525f0da54a9d773d1574589995d95a2d1260afc6985a9c460a1c9ca66c945c4dfe23446b4c9319ebb0a95da1cbf11e49c4c548b54fa8d73110b934e620439653626cd34fb24a19d6b7928264da54aec2d51ab99e824a989d53e52ae42d4a7a18791649f92b2546126b91a649916b72865b9a6116b734cda10a5acc552c989899152c90afc4d12b728c92aec4590a0b745a15124e45dd0c49cb74cc94da932224c492c45324c5254cd3b5b889a2d2564bad7ef1)
(k 9 14 0xa71138c9f48918660a3c6194e898c398c6c16e54aecc32f94e898bb9885da0ca7187138cbfc1e6d311628cf354a26628c869c4c4da8e4a26292a6492a8d760ee44cc52513b89c656ef1022d1ea311653a7d823cc7f05145a3d862a245a3c7989b83a74bb08f1888f2e93eb7a28908cf51bccbb14d50e4289adde30102ee2e858385194e8579836935519fc51ade4a1868d2dc6196e7712651a7d822dc19ec33b83bb0e2633e571b0a34f8a5b4cb736c945b892b4cda4f88728d52f3788a30fa750bb34c7b3e81826d9fb4d4e871261b58654b3c2dcd33e94e34cb74858651bce22b914e33e26117137f85faaf35146a90bf3894e89bfe620bf38a064a27a9f12e54b0c10e7b528875392ebb0f24d5824c636a3083a1d4a47855c1b50b3f9ea1d4ed35c8388b734c71a4a84469a6b9085a86bf3889728c9f5c8bf28c5f9c440ae58226ca32369909fca57e8150c96121325094f3d23623c9f79ae40a92dd135b3ae7a14b1b5cc4c22d6e2dd431462e8bb11267a8e86a910a508a35c851b3cadc5ce3358dcc44d935142819ea2629e4da7453e6a8b518b716e6d09d38943351422849faaea59c5d6815fc95e214a132bf75c9426c89ad9d626e7ef311e9e88b4481d4b29aa8cee117575fb044da4b071d616e49d465fa064a15f99a2cd317628d7f3f8893f14a67d3c48459479033d26de627e276775f27e67d0c47b4e0f4513a6985391ed388846952bb34e0e11e4ba344794ed360869a3ca7063234f6972169f7989f27e41e124e9fca951ae41333d29e4f49b4ea8c4c8eb40afe4a13e4dcfc4fd9e8b79bc602b5))
(br 86
(k 9 14 0x12abb304bf17e60a7ccf2968997eb71761270b5f88f5b84aaec42d26bf2de529909f2546d8584da74652e646136499b495948af9dc9f1a66d0afaeccac133e6ab112a0b23052b291312c4c14a85fb051735328a34d49aa2c85a6ac109f9a89b4aac53ac91466993633cb226ca325c912d66a324b726abf458519ec972fc49946cf216c14a8b7136b1368c92dcc1116bf9b8cf126518b510a34a7cc6859a6c111622e6a4aafd1e25cbb0a232a4c3fa8c4890a216665acd49e8b1294b624ca325c8a232bb43d743f8fa3ca7c4790e898976984bac5766d2122a27f7d8695aa5573110a35d8838da935f9132fd6e1a64aae4bf17e9f2de221234452abb2221226d5b85ba2d265dafd321267f222a334c89adc4d888a6d2abb5287f25c46d3ea320ebf12e27c4ecda7f5bb4c1d52e22f5d528184fe1fda6a54a83f90eb910e49c5ca7c8c69a7e2e6a31116d43ca4528d35b4774d36aed621e47d1465b9314d9a6770f25197e8b12e518a334c9d498295630f4d8a324e699f4792753e26c89adc89b4d17490b14d94652d134584d9a74b4f9643d92e7584d9a697222eba283dd0d2712e9b12ed3988519fc27d233ca6c45d233f91648cf2d352a5592f1)
(br 78
(k 7 11 0x4aa46859234dac490858bcd2ac90b13692a1dd070a338afd03290bf33d029084aa04c960867a8c9b58cd44d840a96824f4772fc6196e23c7751936a59a8b716e1fd46a718251a0e9516e519dc51a6d93010f619e529fd4616252a3c33ca53fa8e6a1ec47b0c27a7f67a8e4e2c4a512a51b253644cbf17e589936d2956ef10c15b93226c3053e4db4d6216e2dceea314e4f95927c8b60962d326d4ae9)
(k 9 17 0x69a3c1dd074797f091165fbc4398d34787314669a3cee45851c6c8b78a841a68f14d1623e561ccf10f269a3cee5fba445a36698d37484c962649dd072fe12950479829558921222955353211e3bba422d1f0152842ac45b67e5ca12404b92bf0967a049f8f18d82059f3584c9c08f67a8ca74094a4c899295d205dc250297222a32229f295722fd011171113258c252a7f132265d2294992128150adc4f9621164ac1d323a54ad32ecf42e66a9484c5a611f0b60a9434d8258cd4989820eed358ca5d24a474cd422ee99aa2de2094cfd36e9116608f19fa549f9a6b988874d641a6c174a944085d7489b2dde3291e274880ae4479e65ba85024850152cd426e6e23c9b295d21fc9b4a89f1fc52b4d73119e849d0b2dc9b16ed35085b9dd0726cbf38a644a82dcfea1255a617e712dd36b10c13991e26c699cc69a3ce3111164ac5d9a65b9dcbf10f69a7e9b949112121373169a6430d8254d6f69a951ee916e132e9162a11d2a59f858a84a58dbc69a6d16e42c27d46b73c50209b3991f4d1764dca434e4628d82e924e4dbc5625254d045b4d8359216a488f16e7727e434140422e9a2434d4dbc54a25c5890290a7c58a429b2424a8b740c0429b2125536f16484d89b85a2c424d339a7c589b426d92136c92c4e647a5414b5f4d921116815b9a73d11650d8213743103279f8b92868f69d76227d)))))))))
(br 84
(br 126
(br 149
(k 9 13 0x9957b34bf15e116255325cabd9a9319a038b262a3b60f335f82bcea52932cd0e664932bf4d8af2e45ca5422f352334126e5cc455ecd49bec09998c44a54a87d9da953a57243c88cfc8b0ce4591539c6c5293214b1b4585ccd44a973117dabd9a02fc543aa251733116111abcccfb988889118d96f338a9cd7eab0af2aca55c853a2c22d5649abd8a29444556b94a855cfc23c9f998c94a5119fa2c8f84591ec52e556294c94d91f4fc6c204a1a4881264c918b1138899295114a929475115cabd9af30c613246cc4e62953128457b14b94986d224449cc1cc5f98a642f912454889333139aaca521e17d16294ff4bcce21e8bbc497c455e934a883dad5315e4598c3187f98e629911d2346282e97d2b113b4e6ab5f8810a6a56629912624cab8abb42e6664643292b4121ef149a95d2bb098a9e3608d98c6d7607d21cfc87a329d4b8972945f05f42a8429477a491138b151626c429cc2e6367f0b705f469931b8a8a13160e8b5f89921e296369acc47691b4cca441ca58785f29637410713ce5a1c4398fe5f0fea58d897132a545c452a2ec23ab9469074acb45043a94a4a8a55cd34714bcfc1f4be23a8d22a7d0faa5a487fc1d2a23b0738a2c459314288d255319a85f25682254752adda26c7f12a8b52c6dd2c3)
(br 139
(k 9 15 0x50666a19073d046d0e6a10d4ab922a9aafc4f54a679355f864afcb983a8c808b97485c9352bd7ee917f0155c2c2aca5a3e2551252a2d8a26a892957228cab66bcc24ca76297e938bf20c56d8a5f839ae59eab8d849b1424d8a952fc33d15399414451949b355e132225563fafc1fd4ab951bec748871e2a39d89ea330f14a67a8d5605c9fd4aa37d89ea1e5fc051f2025192a3c5d2a513d74a32cf08a99e6580874a94cf9ea333b3cc24c811d24aa96670745867afc50cf412a46b3e6a11b35282a59eba428c8b2e97e12a8b67c1e36c31029a8b920c95528cf0b952c1c20c83a7a8722a404b952a8e3e454226035b41e5e15aa320e956799c44897c049552919678cf1e2949dabf83a2c22439973074a9075fabe6633ca5024e5295a4973071075fc06164442bd6394c1cb19165f95f152022ad2a5ca945f9352232d4ab3df64442357f151129ea945f93d4ab3c578956788b21c735fc1e36bb)
(br 159
(k 9 15 0x5fa0c9919a294955cbb45c9121d24a8b677318c50a54390ab92984cafcaf418444be448f14654ac50e2525371c4a622506bf45ccc3e93150512474226628cc44678832149555d0498a657e2844587153ab592224a529c52bb572a32628aa228c82ec661e8f897c64ff16f1f2820e978c569a94c1d164a433ca72ec642992a22dd22ac539722e54b1951c7c43936174954b85085f62a1c950be8fba5161c43e92b292e547079d90708d1d4c533947190a59aa7b652b62844a96d0e4c4468a74294b195189a9e2a0ba5194c4fe0ca509194c4e2294c5a49114c52a3b20e98d6d165d8db0c45895618ab8885ca8c3366667a2c62a64c38d92f808b9314c30a562a2c558a545986950952858629572a30309331b518994d899559614c462c4516cd8fbcc30cc5408c3282c52fd56146bf316523341172f4eb242fd3a335565cbb497899a2d7e17f1551ca632262bf31466cdc3352f62a049ea32618989c57e2c2710e2af26e8b62aac4a97e9799a51ae622094a22989c6a6bf18cf3067b35e69b11608721ccd7e14b410e21c68b1162972ab1112e52a17ca719c559e6af66a0c4397e678b92625d3fb0c284952794e3f844aad7e284ad29592284a55ca8e36fb)
(k 8 14 0x52c04528b9454cf106a5338559028933c74a95171f02750e4ac061e4049d050ba452c06668b8fb0c4464e12f4b94ac333d1125f15809330c980a2e3ef31265d8bb679e612a7497f0199857ba5da0bf5da9687cc44cd7f0123a8fba5170b0bf4a942146cf568bb185722b440a24cf53851ae5da2849e97e52ae5862ac5597e5d91f61c5450576245413c586a51da29d020a346ccc46bb45c8ca81b0845ccde20ea52aee822043a9036111a52bc452d0586cf748bb3cc5f842aaca55d8ada24a567a2c4f8bb46a9c3a8754a85f172cf46b0e631b0956794b988b9324bf3364e4dc9895f2f27a324bf80852c0573338885199a5fc9c28cab5fccc9b82569280afe668b26e938bf11ecd99abe2a172ab095a48cd9ec544a972a5021ea72f5d88d29572618c30e68d5f93f3119a989314a8bb568cd5cb3e36fb))))
(br 118
(br 131
(k 9 14 0x455194a44ab248c8b594ae41471912951c559222aa35f88ca8d72fb1e21471f5c85aa54254b551ae65214246d2938a8c938e84197e8529632eb0b525652255194cdfe2c2589154accde228c74a0c4aad636146a512a935caec5096d8c9d24a52a2328aa84e925488a528cae57625c5ca8c254b9438953a506bb08a90a8fafe3274a2e7646494c55f60e28711938972a32541dd4645955465414750ee98db0c2dd424a9722dc88a2a22228653330a1234f131c4dd6bf458cf1d65292ab94982154238afce91154a5d618e36954d84a9cc9b16a4a93f74a5c475155092a3fc67c6dd28b618bf1154988b5fab48a9fe8dba449ae424c22cc649bc622126f18a88d1369930c4f5e2469429394a55772b17222aaf46df652c8b22afb12a749921c495679731b51858a8c8c92a5aa2ac9094d1546b97588ca2aa1236525e2ad02cd253d9488ad25e29511a21cbf28cea21c7f528a35aae57717)
(k 9 15 0x1358dbac12b218d8b988824e2abb56cac5d84494ab761c6461c4c618b72b5a64545b94b218d82e56e56c3c5d84492a852e5871b9582ad2152a2b1b899394542ee47212762ee473f09fcad865d8528a4a2e2a162839fceda6b708b325a6247155dab41865dc8c30d4f3f428d317261a245388d214ad5dc8e6a146bb30ccd1865194e41cfe2a30c2de428316e61c4cb952c6e3246c8d8c39fa844b91b918bb30e7e2372b52d042963614abb13529636c39fc64296365597e1571353499947231562de573f23295a460eeab52c6d8620c8ea3323046e82839ea561634fe46838ca95772174bfc29b21a48b71565dc457244c5cc4515569214445fab4669215283fe42d319aab8a85cb35130e23ec85d6b78c88d2844ba4652d0411eb5a68932ecd3938b987c4452a1e2ee37190ea5a92a20cb71194192abb2d54a2fc53e8a19dfe8daee47211362bd5626e57aad7e2473726e255572b5d92b13e514a547ad41d66e1453b4788955adda71574c2c8ba4227a94973174542e646758b99f897b353b2fd170e2ab15791a7eff14ab99cc65461924cd9e0bb28e67355cc645f838a7eff51c555a12a5aa8451a56b914667ab4324bb56c545a9233accf42867ad4c3448ab2948f19285264cf4ac8426acd8a8b95282ad9a3acd43894e4d5733f5188ab24cf568a327ec313f43aed0b198d859055ccd7e8917ead19a5fa2e29e7f1923623d1b7592d1d63aec3458b88724c4a8ea5544494b2db0a32a39fae622fb))
(br 138
(br 86
(k 8 13 0x41cff1e634cbb7fcc48d941177317f9e2334bf25e66a4c44cf13cd16b7949d4335e6335f61f69328cd37f879871519a69f083bcd0b4acfb6284bd169fbfc22d1795bc576932e85b93749994859f669bfc4ad1774bc4eb11023dd23fd471169878c4c78ba56e3ecff44c4d5117da8d7e0222639fa8e36fb2220a343cc48d9f7119fbfc4389ea2e5649395c452a51bc5768d0578af4d946255a644d17292231b798127319fa8c889e68b116518a388cdc579168f27e4f66a899e619e95335364f53513e438ff3f51c6df62368b053c649d853dccc7317da8c5193645b4dfe1e629da72b1a651c5de2c9)
(br 102
(k 8 13 0xa39488894a8f16f29459178dbac2dd561564a49ccd5171326a2854129e92524a78cc6d46ff22e165318880e333889cc57a0e0e2c4c908f2acff8ccd49e8fe5fc5c91956325ff3f41c9f9194d5fe0eac92ad7f1b14a499564fe631151bec1f61617dd251aaf325424a4c92368910788992959887da94889f623d4aaf10747a7c95857cd5417d8af13f45c7d3112a38cae22ab628a1204a522e838469569595c4451441aae66b709588ad5d2f3)
(br 98
(k 8 13 0x29cc39a8ab47bfc64bec34cbb42c988ab30e7a9fc6dfe48e0217645828a1e373d7dc4422c937d9a61e28725586192d324cc319261afc30d9252a545292661c4e561f69330c4ccfbb696d948c334d138ea04618254de5ab4d1ec912626c8b69a96420817d9d69307897526d3116c38bc1c4050a5291f4bc9a3691b3ac80b4c52d4f2049a204fa52a2e2e40511156fb9f91b2bc3aca52263a8b08b57cae2653430cdac911178956101a6a234f47a952a4449494a4a5935d1074ae223c497aae034d12946e621173f83a02978af89c74baf3)
(k 9 16 0x27655bfe7a3fc90adc7f8ff7da8d761e27fcbc22cab7fcf48388b5b9e7131f60ef49117137fa8d868916e235462dca316289bce7222cba2823c69a8b146bb1e64847da0f412e8ff226771f73f51b0d123c43fd4613f7fa8d8610689bfd6f4113f5196e79ac4fb19045e0e445f6bb07f29a889ddfec3518c922244556c379a54479467988741c9f93b8b89fbfdf6a35d8ab0ba8b14d3cca69d4b1c84ee0fa678b8c923e7fcd40fb5b99c5d16a361890ccca311348516c35bc041064f5128b1e67d5b91b08e9966701087c751634c41947333ebc5761568dc7d2b0fa2ec536668b256d313641cfde22fb17476370708d0eef19aa2e07746cd4234f199c5d170161ba43c48ba3b11468fb2229f91334e42ff52878c6c58992f311b34c9b5899307047bacbb28cc33ec452a0ff3ee7a1e683d84fa811fe7991383c75420c39f842b0c215865b5473f8d91b445212361c5465bcfda6ff1358d8c34cca388bec3eceb12b0b39a263acfb44d1b4ed462228923651a558645c9fa1da707989170b0cce2e4f48d44ceb9aa2c89cb491cfc52ce413344d1655cd53f97adc3acd3648d38ec1c26d4a19e8b4fcd38e992f30bb27aab12a5fa7a8b999e66982fd3d99a2cd38b831a2ca321cab48c998ab51bec3e946d3156f39fc460240446c8b2ede222cbb80a94256c32ecd383ac42ada65da4611691cfde203ebc51695b0d0b34e0e2548d9f43ea8ad379c45d2b5))))
(br 142
(k 9 13 0x13346e7a44d0b8c861ab71b98a420bb51cccad8a3a1c6e7e242c31864c516314bf5dccc5d8b931556172a5315871b95bfc8d889b0e324cc51b0d7246d3f4ad6a44c51ae55a22d136289fcdcb927f1b66bcc8d8a590845a2419642a55b8cf295722e44de662ac45cdc1fe7f1b618d346d72a50655795a5cb3622075a2ae4a0a2f1b2361d499a2b3444e8a28cbb2568bb4d72146b913f1de82bb08b2f89b67b0e36a5838266933a932bb14655b3444d165c89328c504fa20d33230fa41973335d845cad211214c6673f2424c84d99c7755c6d86a57fba444d2b5ca3212b5c845b3c4dcff3f61a95d22ec5dcac15aa5a372b4fe7a28cbb1873f0995d8bf2dc9961844cd5471b98ad4536365d8bb146c38c82166295c6cb7242a35c84fe6695aec4cd164d52b8d87712eb920c9b9fb0dd2a57f9190b761ae42dc2e50f1b98ad42d5175dab48dc4c0839fa9576e987bc464885a4cab13390a7e8ba8d7222f072dc485064fd173ea643b93f3e87d0ce650fa32cfd328ba8c22e421e2999f9352468fcfe66e95d89dadcf319e79c4499916e912707797ccd464cd2774c5c324ba1f5323c5d32161896a8cd33ac898bb9187122dd72f226938448cb5b99855995d711146999a626e4622d9e224d375bcc49c5454b33519764cca579a0f1717669826577239792333de60f3a5a8c79a2c91aec22cba3fd32d383c844443fd0b2f0635b933235d891cbd0726e4bd56a375848e7b110b943c1da622c5ca8cab26de73f5a893a7eab2ec9fbac89a7f11049bae7e42c91aec204e24cb4ceb90c1c1754a214459753f75bcd8b01)
(br 102
(k 8 15 0x29414a29636a30b552aadfe16aa541de7210c92944a972b522e4585b99451ae67f4575846636a32362e53d3a66646e4222c99a5e564667eab7f8652273526b2b05acfec22d66ab91354b54a12b45cb60ec511b3ae4e46c234935cbae2e07155a372b0714ae66adc5e5a0ab8bc9ca0c6e6b310b58d83b9374113683ad64249c2e6573346cb59a847c1c55a5ccf96ba5e615649adeadcc498bac8d8935798b2105ac851b628ab24c559261266551a042bd26519d48d5c832973439892303a9c4875ccce333f0936793f11ead9891711ea58c89995e930b54baac4cd26cf5c84ba642ad32a562cb44ce3256857a958a11951cfc2333349b3c2668f55926eb5ccd4478fa20e75a34a50cf75b2455a8c4da652a20e8b1573f46d8a11675a36c92369956cf5f711)
(k 9 16 0x226ff41c41d724ad3f257079e94344d0b186255772b989e619ead05f9ea262fe5685cc45d852a633341d46b97d82dd33959324cd56c3131998ab2de56bb0b9618b9698ff2e577070de3f9073e9374ad0769bcdd31116e799d247d0f44d0b4c8b9172e91e617546a59a92f0d327e9b7fc1c20f2147bcd9207544ae42ae2615d3351a9479a26cf10e5c889558a3918e9698439564ca8df62ade73f88c045590a3267a4d52d7f8c9569e603ebacd330e42c90e252825536d330d932d8389f9e6c921e838fb48ca6c1e429927e4c592325d645c671165d52cd6023cd212fc5f87d9fe9389ab44594a4c88b618895588f03ea5d077da6642404fb11256c4c5d913799f7172022b25caec22ce2d3838bb2e4ab7d9e73f0bb42cfb83c850e2ecc310789852abcab33bcc799568f09b1e72b5283ce7e9b2ee0e994a8992244d9764cd87075fcb45598634cbb08745b0e0e26695b0c2d4995589961c6c9f9534fe360c639a5f0f95aec8da6641e422d4c32b4999fb4dfe117330877f90255cfc45e4621c41aae7f1b1212433314b1b25a9b90653cfec2991265d916ad7dcf622c5))))))
(br 79
(br 144
(br 98
(k 8 12 0x2ec4499a6c1441d2e0b957adc39c6d151728ca4ac115e2e4a9972af49c1e0a30460a5c83a668b13a5c8e22756e60abe030b12e22d3305db1abe220935c8e74d0e72d27e2e55e2e482a7473939ec2162249c25e961b49d1ce4e9382d0d821270509749cfc16b1145ccc414e6253152970549abe0e4b41cd4e4c9821fca742cf4318c1418c139c1636fb111305fe26424e3bc7532c180844a2a52a3c5a9124ba6446e4a1de3e9591f4ad1b538532372512a53cac4194f1952b060ad3)
(br 102
(k 8 12 0x172508ff4a8a1255054d9058c8b9254324b92c61211ca52c483912b982c647fa0a8390520d1241d0920e44c1572b751c6c5093120e1cca55bc6506445074a8a99cc39c6c930a176aae4a20ab75c9271075ac6c98a868ca0eaf74c2c929255b8b92362e56f191435096e1f48da05732582933494464fab1073524fa92adc1433ecb6221253dc2e0ab983bac4d892a64fa2049d3c512454a514995c144d467c150252c954213655a652a41d151258a89382a856244485885cad073d852c9536a113226d2588a543c4fe20e9585891a651129536e95a91516a75c44839d705099416128924a4e9255287d5aba56e1d7114142d6562ae124ac92946759560b270eb8891b848eb82adc9892b4c482c1d5e22282c94b54252e75c2d72f3)
(br 118
(k 7 11 0x46df61fea129693a3626e4625616e969ad412afb069ad52b314663611e26d5f0b92b2442d160a1c2d424ec95d624afb51afc052c963705041c6636ff69834ca52864b057594d03e94ad3a689d75c645a8ea2d5333108f275a6e91a607569a84e64ec9616b7)
(k 9 14 0xe95b87fba44e8eb47c05821e6a35c8a311ec911e7887d7fadc4a8a334d1e3ecd37fb062aa5084a36eb28d7e1d67d9fc8f20e4bbcc44a0e225078d88941df64950775a8d7215f0b112838af4985d51bec809093ed72f32020a7a19ccda2e65aeb11b92b4d8208f46cff3ea4ab711e3cca334d2a20ceb3cc9350b047d92e305d616e8b91992c6c2dd193ebac176de5bcaa174533fbed46b9528950738d91b41dd6213193ec92bad46bf10938841c6cf33ac52b4d4e3ac4c94ed31fe52bee0210649bec23273a9883a1bac389d67da8c52b4e4ac11093894e3ac53b4cfa1a70b8082fd271f686eb28cf30e24fceb3eb4e4ab71824949783892a0f434d484c654641c60a0e931125291960a0ea37d9272bc7da8c3eca79a8de3ed25499c4b7798c128c51873609fc41c92dbce6788f34964e5520e7da4a958733cd4e7124e958fa92addd6b94ec143a4952e5fe788cf17e83ae49a96e564b7afe8725829351434ae0acf559011d2b90e69b8588f0cf8da1673222929258391b9accc888958d972ab1233987d64a6c4e4c1c964e203351829ac56661094f58283a54444fa6094a83ae4fea37d8e913d8ea849e90751a544e9074a9054251d26a8b5089acf50780b3c3ea4e9e849e3b1121627e4e9c51193c165615f0b8394d25d5641d46b97981f6224448f2ae2b2508f1f622e9262ff1329584d9c44a93b3f2944e92ac192c149c850d2ac113b2564879c54479fe1dd3ac182848d0b39a86c1136f38ec05a6b5))))
(br 154
(br 105
(k 9 14 0x5390144c147f9fa29c4e94f1982840c5447c14fd2324794e44bc5d2a52c442dfa42c63216e976a84859093fd62ad0ad5882331b58a14950fe2c50a2551ead84a021178095aa37eb24284953fe2a11a4a91f090a32562aff5683ba7aa1083405468924aad109469022368bab42dcad4a9505292a818b8a52b61612a7f42ca714a56dbcac94f158dba5fa29c46ca72368f5291ae90834051a4048ba36a74ea244add245e022742c4db1b92a560ac121210a43c6dda1830922aff5691506928436ac63660a4b092920eb95a05e647d822c64b054a88a84acc5db0b14260817d0ab12468da85db090c29284f50b1b5381d48285b051e3052b05748c13a453e163ac20c1485ba64e8f1d29b1d2a11923ac8d1d681799d25648d13ac960a5602b512a45622788b52b446d2ac1445fe11a3b88aa06b2f308d1de96c11e660a560224a5a85acfc4692b15224a52ebcc5396a8f2568c91b9288f2556a47c8acac399021cd3b1b53b060ac5)
(br 117
(k 9 13 0x5cab42e64a2e67ab50b52ad5a23e6f24a95ad572cd16a4a888ab45aae59a4c45c96e5f83aae59b1915a505195cc95db0b0a31569ca66ad15a51ae6322e63605ad25314a86328d5b1b8a8459564cd72ad1314a8ab56835a8d72b588bec0734eafc8da62204c992a542064ab95a8146b98cc6dda42d1723292a7442d7eab24692ae44a9e64950a3cd193ee2b1b56c24608f30738dbec3ee36bf3052a2d43ba566097e9d1e28890250ca35f89d60a564a0a78db34274e2c18c8a3216f3294a19464f5e6b50eaed05b8ab1b40b348da8649de69d13a2349d7683994641dbd9a19b394241cd3a7699b578588f28e2f1911b49d1e174ed27546fb19a09d53d0ce64444e91ac12dd2619a4ec944ea9cb579cad73050b7304b9528c104ebcd725b9830b829250479830539c9c4aa3f4327a2228f2aec12dd7f331722fd6f2323a4e8cf919752fe3ea325a06b4ec9e7a4dbcd6b01)
(br 121
(k 9 15 0x41413d51c9d1f01254236af8283692b46cbb0545a8488ab4518a15296a20aa34a8fd11b1522aa3568415428d09ec1542b511a11b3d4adfa46c53cae0a9539882a2446e1252ba44693d829fa95408fd127425130511b82c6445c51c9dfa5aa0b014eb04518519274bc44156a33a91b0956888a127b2bc1b5d29e9cc8ea7a4455aa35a888a129711f4ba1c609094b86f57a544455a3c54aa37e93f28c85abc2bcc114657954ba3edfa5287b0f640cf56a1f6af4692542485bed3b2716a2944a902b59e8a3295fa4688920c5a9f6a3182679cd3b1b82ae44093322a788f14588d39c6e2207388c6c14a60cce024ccf1889013ec809f74b14e7dcf62a8b4389d222c10fb8a93d88c6c889fc0e2fb8aa024ad1b4cc8d9e21f65d8acf622af4a858d3b78c7c8a8b5608fb09d3dad4ff2716a2d62a4acb6a9d821369d94d0bb3d276b2a70d24dad4fe495630ba3ed1a9691f226df6d0fb3693a4ac8922a78cf4bb5945c6c969293c62a3ed25939253ee3629f151f68094d92c9e16af82b141032557a363a5611568dcc62a2b498885a864aaf15e496368bae5fa2d48aa3627e8b8fb148fae422e7e13ab92864e0ee4dcfca515e5cb3e37258292512792ad45295e2556ae92362ac40ad499a95162555ec51161a556ad13f4b94642c204f72b57898c5c3dad636b98882ea84b713d26d42b50c250a22ad16d2167b4085ba044ba35d21d45792e8d98ae612cd)
(k 9 16 0x20d5374a3210a74b368619a22a85629cdfe31474abc18b638a895214e9679ce0a12a267154c54247ccf24b3345afc2fd2a11b3111acf668950f6cd57ae5fa19f3d10667cc467c6456915998cd8493125478ae56a2628fa3219b19a1841c66c65682d9563a99b4344ae5daff09d5f89d3b6323b4849db19448c17489ea4ac10cf3064abf4a9191db1f27a5a9192dd3a464897699a4516a4486152d25730509d5f98218331448bf2124954ac17484f6122128b99f494ccc2c126292afd2a2243064a495da9d29278931449829524aa55c898a2a67afcc92621446152ae4254b9749271864ac156bf5471b1052c4b53982fd068b0cd589053a56a738d90518a247253a59a811055b9d2735789887ecc5726287eae59f1b18a18a56afccd99a2c3f519494e9ab92d0b156858ab59b09a1a5c7e8284f6cd74abd560fd94a0ab903ab04b974a4aad0b75f92f3319a4c52576a020975cc241cdfac174874ae439adc74a0223c5392b060b271825884c572fd668cd15ab97483dae4e91728aadc4498a213434a88d5cb060aaf49c2c11f33889254cc2c64b09267150af22e6711568af1424e93345afc425054b83dc155eb97e8c508ab3d5b2320c2aca641abc50821e66ad649056297e8b16a4a91522b335f8fd5c82fd0b156284e96abf0fd5fa54b9679ce3620a7ea244ce02b51da888718a884a328aa228999ab44e95a1131b76889294ad7e880bf44492a56c6e2ac9222405115a8892d41fe5aa511b44a760a45c25e67190939d5131b7693322282a2444a7488ab4a57eae546fb))))
(br 139
(br 105
(k 8 12 0x216ed146fd1318da127e8a378ab4284952b62a84a0214674a4a9d1d24eab48a94e5095aa52825f446d66522054a957e8295d31b08329dd28120244892a7b1b53a7428a935653a409258da560ac108da9dd25684ad63253b48a92b4dddae98583b52b314f476956ad09ec6c98aaddae9848306b2888fa183594ac94939560429054f3d4ae36e98291d07d4093a1e6a755cf485925559de02b501b4819eaae227888ca9c88aadfa22a813c4aca22ab808a54041ecc1948f152bf52a50c9908144556445e27b46c50d3a8db060ac5)
(br 117
(k 8 13 0x1e2ad0ad648388791c547075cbb42b4b983b3413b2560c145a99a0f328d2ab50b5888b583b242560ac19e812b3151a3cab3c55a04aa4c7383bb4cd07383c15728d01b4795cc959a1471b24a5cbb5f618288cac1729328d833d146254716088f11e9320ca35cc960b271150cd8dbb66219b151395cc160e0c1478b98384795ab976d4cf392c2c14725568c90a549546b976847a0e3b49d51ae449d3ac18281731147947050a3588a35cc1d9b19)
(k 9 15 0xad60972304e7270cd7495a41582334668e93060ab93d82362a952b4c93149ca96b983abc458fd578fd408748f6af7689892750e7a85bb42bd721cc11ae939d0d9e174814458b05092d65115f844abd72112af6293d50c2be872567bf636ab0f6838c102990705609057eae47e84abf42e52705609ce4e20ab9304c5049c1583270c583883608c13995715049b141bd06498e6b98292afd578829fa62a2c8a8a1b3e0a769fa731da7e81fe7b0520a4abf58241c4abf4304ff055c888cf50562a0e36fb083c756a12afd57829602214a574c745295a4a89539903150ea8a8a12b4b952849abc565119e9cd2afd60888c6c2062a206228b11d1155a94278d648389ead62a60a0478a9415a6d5585acf5031145a1c27b118d91520288a2a78a4cab57a558a0b53d9fc858813c42954278bf42056a55c458a8b081295fa254b9889491113c58a5c9ee0e454ad22462ae49598840c5488a949574893c4452bf495a0e56c2e4aaf66bcc1724acc4788ad2e4668b93fa55da14b1d0b55c89567bb6870712a5c8adc9c304fe1da889c49567d0dd249c3f99f4392c144088aa7ac14a864d255a12aed2957214ab92fc52b049b8a5a492acf748b93243c572a50ad254fec10fa4a87d2557e3b4c956b3e4afd8d91d11b52bf42d4a58e9278a919224b9172ad255fac105ccc525939facd799113b48d90193ad4919da9d13a9312522456a95fa2372715afd8ab249288941c93a32a58287f4649296327768bf2b4891db070d630a95fab905ca05112960a274ad254a52e5fa2249e93daf9fa952b62a09d93c142b64f1522a49696202a49d464c964efd49b05f6a3)))
(br 105
(k 8 11 0x2d4c516a56ac44556ae905aac62a16b157485bac40eb155bba5db0b050c556e46d82304a54442b47d88c567a29446e8224e52c14a8528a52862b0b2522b63a4954ac174bf48d845a3d4a07749e32eb2253a3ad0b2751b1c4456b25263692a5423d491c458a562a23d4ae95a84ec945aa4ae914e8928274852c6e4a956089923c8a94b1b1e2448a7222b58a8f152bcc4788f2556a2748f22a815384092ab524aa78db058b05)
(br 117
(k 8 13 0x5cab44a972b5093ad64a2c3253c55a4c5254f52a494b55cb345f8b913656c941cd7e23c7b5cbb6222228f46e2afb1296684a5929b9285cab492972b50969e6b54a8f39287b2d572cd8885696ac933446d5a668f35aade2a46cf1192b10336529539ad48a89d9299ab70569428b3c4c60e292a8494a54e6bf06696a4aca45a8eb11494e60f31149ae5db070e22d4b73b5424a8b72c4c12d51e41d1b7885d222b516e88b34ed5c9192d40b52764a71a3afc928fe53adc29d424ab04768711fe0e0fe7b8883fa549d1477da35824944ebb47f29d6eb939824e7b88a0eb924e23e32c101e622ed5cadd262c42227167ad494adc509114a8a78cb0414f11468f14464e494539cd6e2ba8d2ba9d8cae5e705)
(br 121
(k 9 14 0x57ae4c18ec2c495296692562bc485a9a478c18d9e21570b588c146cf18e84ce165bad457b145b93385b36531523a5c929295159e8a5252b909394b052a142af2e442d5e475728122a2e63a93129506368aadc525258ea959afd0955a846e2a7ea55824fc3a56b2716b1d097126af4abf572115409e28b46c495173f0c18d8fe4945362b6726692cf55e9562846d375aba445ab622e6ead0a51b66ec508b2bd5a628f19f8972be4f2512746d6a0c655a655e950a09ed5e4fd27928939ed6ab966c447e81cd6e3c58b15142314e21293c62ac516acfa491116b154a87b2d57357578ab0813d838b1492a54b949956af16a6096e2ac08db6c54e3294dc52a6e9295924b1138bc58a8b9f8b50a192b34454e614b252555ec513a0b5aca54e6c115624a9d4987b0fa19e7dae9024aa4d5e2bc9d13a971f65ab04e6b9938511f4494fbb6ca51d0609fe9a4d8c11e28eb1516a50cd31495a094193c442d44ab04b99388929453a4a6d1322e94a95182a489fcf5f63ee2a47d9a8162d6414162a4b3f29d1f45ade3705)
(k 8 12 0x1fa8a9cc8a8e92fccd255fb630c539c9c2e44a9025cb35fa3a507334b71374958a4ab04495fab98282dc8566bf4ed998cd0c1a0ba45c8cd2fceaed1729281ed3a57ae5d25b829c95830593a4c62867d0c5c98a8a9ce0a2849515eb920a2059a1cd2ac513339afdfa3a5113f420ac539c9c2fccd7e8cd2fddb3385aac4a97211625d5b339288dafc998609ce373d6292746492c1c16abf2e667110c639c6dda0c549c1c49b048f2ac5f9294458a252c5609cc39c6e2a093578ad29582236c94458b3d11b286522bc2bd571b88929609729512649ce6bf7e8c12e4ab08b8d98c3892a50a4e5c8939ec8ac6c8dc1d8a284c5609cc12f439f87eae423ce6c193a4e0afb)))))))
(br 74
(br 139
(br 126
(br 97
(k 8 13 0x8d0c14c8cf41d411729127ac1829744c8c10ea46a86520a12e4c151976fb08b2ed422e5832b82a4c6087f28c29da6519774f19e5f48d609ce5281142244812c2808a340ae42ecea2ed1a0815cc9445d3e7ea13d880d14918a8912045d93ab9678e914f519d45d9468d14e195468160cd446ce65d94628e021165daad8a33c67aec60a8d73111a6458771ed761dd4628d1e077608f6bb09e8da2c27a3e67a8c2ed727f2393509182a6b490b960d646086545c0474d048088b8fa5628cbb22e7b112e8a32e445a3e9ea5)
(br 93
(k 9 14 0xab2e450b4c5c8ed4455646d63399272b08d5cc04508a13c5263b5630d2d35588b58d1b15ad33dc542e9261e280cd51a4c88ac1457973354082367aab11f55b1496a0a9a88a4d51a1f7052369ab988a242c2a8a05423c45195e81948af28c509e220c735cd2450cf5da0fe57a0478bb5324a4f12e496a86284b9959fc788675cabd27070af3a8b982841e8282abd0228c509cc94895d25019a9018895440ab2889f480a0e26aad69c244d54224c832129a9cd5eb9468a324c278fe7325240a231f203094cb041cc93328468ea40b05064d48dafc39c953d040994ce237433dae5560ed92c6c133258db0546444ed26a8891b76a8c5c9417da4d5acf0cf33a362bccf2c88dd0d339a9591110ca8ad64cf338f90119e578cf33aac338feb90af95bc5261dc8d93c55915194cf1f11b33b3c7f518af19c7f29e4d6a217232b06b22ae823b5414d5e32515e3fc1c358789ecab338788fd072867b3fc7da6a5)
(k 8 12 0x57ae442b145798a5fa0c5c97e24ab9679cc3294a839122650724acf5f83fa9572204a51594d51a52ba44c94b2560a8c3f8c52e4a1b34829d24ace993883a362ac157895a867b102cf0a545b14bf17e3354a67912af55c2c4188a90a66a2d260cf55ae424d4249d56bf398c533c49cdec110193a4c5c99a58d9e2349924d8273579350993f9454a526bf0bf41c894990152ae44953d40929415265282ba94b2c151bec8a8f1529122225293f45aac49912405594454aaf62881444a51cc52a8c11b3544abd720a727a3e1f74926b014f4fea312922a89a48a59ea562e602af60bcc83942809e2415264f51f11f3dcfc89558309e23c4fea35280bb1f4f67e4162a41512ab0a74097225741559590f74178a958a47c9d93c5291b30a2a7f039c6d322051b52a9d82d3)))
(br 130
(br 105
(k 7 11 0x75c94295562ad8a4fe7a1eceb242a53c64a1eceb29452cae36990eb236895a84f1fc893aca55ca8c45489559152951b61855cfca55cba43c4613f9265a91b6186f0d69ea04c5126b9578b93c51b2141fc58abe3678a6577071725894a256b949840cf419d72a55d83bc7c8391b3093d8a9fd462873d2049d24a95c6d4ec1)
(br 97
(k 8 13 0x4d4929fdf6304cf0c1294ca7f0ca8da5a8c519822025cb05114698a4b5112865cb04febb1356092509d3fb04629731195c3c5d8c1294444c15c93a7b3f89e89d92bec2244ea7ac1294fe6795c99518b1222b52946094aa3182305f67347c9c628a13051a33c8d214429fc304febb11e304fe67c9c5d8fec52e8b793d9f8b5ad9ec509631517251a24163253687f1cca3a4b3c1b64ac111ae99a845656c528695ba40dab1264fe11e6d2651a62cf6221768d1764c91ec52562c4b99e92bb09d25852b4f4ba264e9449fd4b1b)
(k 9 14 0x41c8b090ae60e23d4341d82af0c1938bf8d83051a73182830c583896d2d151732760a4d5efb24e3a61e226a526442d9ee95781e32b5a91657b3c2bd8a830853a59e738daac23d1392a225891108d49abc49c47c2e4a49e22ab5c8898a73c5272526449c1d8a11f1319e496168329c9a94a4ad5e3154e9360bac0ba7691b490ba469db61296c646e862c72b237438888d86da1aaca1a3683ac4a18cf8d8a1ac60e7315646d628305cc1d6293428eb2243da0e46d0944d0c5291283a0c959127592b23743839cc225f6758f14bc93c465683a4d3213d8dd649b91b9e8b995c445c8da4685395e43c6e7b432864f5021748d5c907494a1cf6368308d80895c2d2727a95a36a61b42c64f3d2128da19ccaca122a6a1cf68a15350d5f3d4089ea565d2568d5ca4d82bb11b838445f68da250724e445073fbac20efb3ac309e31b3fa957224a748e34b42433d3b2714b3f9254f64efb1272764a2967aeb24a0baa52667b1b12d46dd23ec9bbad1b9ea358219f270931fe7e939073068afb11a1118aa34fe41d9f1b5f8fb50c6797f271078d82e60e60bed2630489237074c8fb50d1b1028d9e3252870723689182929954a7f101448fb46e7a5f91b83a3576a3)))
(br 118
(k 8 14 0x222bb0b97593550d77251723da3611257a4f113a47484795f314f59b1b5591b5d88f156ad28cc908d97aedd6146b52eca193155ab45396a5d89957c6c15f318d88a9c4b155ba5a709125a58af1fc5696aa1b3e3611eb514ab92bdd63c52948c41c6c788e649cac9889395895a671146c2647196bc41666696ca6a28d1e22631b849090a367c6e53435dc1c33ca341d769a8af17ea3032d0d3251aee42445358a91117228d772520e4fe228d4d5d64f5311721326d0e631b3d767f10615abb918c951cd43f95e14a7f2bd761cc39aed9f438d92f0bf558bf28cad5cc943254614a7f2bd771b93bec7499a1cd723a441dd2b909374b355e22b075f850d4a3d9d634c879eceb4555b2515a98c6c8dc1d770b)
(br 138
(k 9 15 0x24d3320ec3222262bb83bac9489fca60e24c16662a388beca684f52b57b3622262a313151bc592f31e2222bb1d22354623582c380851cfc80d8c41a46324af11abf519494f5871b7d84451aab12b55abc7d96a22c1c516ad53b2446d4613d4c51695a368d57b04295165188da94fec379cd407f8db049ea562569366abc57aac3fb0de624a28cab889d260b0c55bce02146618c328d9255c943f83fb05463355e55bcc294fe182a511e3fb2546558a520c51b355e5f842b0caf0e6bf5dc6df7271f63ac39906bb0bf3055e93839d214a4c4e9468a524ca78e2ab66abde70b047b0e02102c10af419871b7d82957623cf157a4cc38381fd1ea527a23d1b459d6a716a758a52662267f1145aac20d4a23c3351a810baf14992b1e2a0a2238a2556af79b14649e22bc234c998c25e61d260a3479946c98082ed5a2056a8d15e5d926b10f146d46c91820fea32be3615abb78a960ed3)
(k 9 15 0x3ec93bcc5f8a3648b12951148c52d0d762ecc969bc4156d30c92c485b0483a7ad3798c1759cc89c9cbb8489abecf326a611e6a8a6a7320e7daec79c9e220bb28e7e75bec1567b3ae4ef3256e9051b3d024f53230c93a8c8393ad364c044c9622b62248cf39a992f192ad4216364f43067b1b13260cb5761573314e215571b49c558ab93abde61a62764ef311ac1176698918c169d3e1e93c960219252c95110779a844abe22f3075a4d5e24da614b2d5dc1de2c5052a4283abde6146eb0a3968a533cb1c857618c5da4c52a8e7e1728d28a23573357589ed0c398a551cd4c58dbec5c87b5a85ac9c8d095ccd3f45b155626693a7e932ac4ad3d559b507126234c555a955ef38884f56a5c93f4c55620e45a344c6525ca4c98aad5ef3848a51259faac4ad4aaf04caec9abae4b0f0759fc96a354620462c8ca5266a1a4b115dc1de2cd)))))
(br 149
(br 126
(br 97
(k 8 14 0x970b93d94952a4493a7ea10bb94b04528a54b905295a612d82a531f5dc1c55936428990f630aaca50bf50a15161412ea9ca53f8a72e47fa3e5397ea10bf5594f3117f070a6a650553b04e64a452c152f156538feff5dc6c46c3abfcab988ff4c8971765ccc45c902c1096d24ea55a966a2945d956b914a5c957497684b976a12460a0c1828ff4ca9c3d92eab05d3f85dc6c3f92e8f2ae9aa5a0830497478f74f0f63e9267394c3c2042fc8fb0a37051318dbb5422c28f29b1b5290526a76afd562042369aa114ec194c542045d4c5822ec8b25d563fd1b08f2ae2a8b25c1ed56bb52882aec5d94d39aad7311)
(k 9 15 0x17e9b1027f8a73ec44983339a8cd2e62241d3176911182ff174894caec4595e4548f9ed760f6bb222c50bb25ddab92e8c52fc82a6a2634388aed12ab1360f660a849aa2260abc41cc120e46e62851fe82a531f50a6576076a23311db15338ed44531a1aeca68ff9490f47cff828539f64cd34264ce96cc622c5105445f647ddab90fb4c6361da99cc6222673544466bb62abf559cc5f95e4d50515e628af60ca62a17260a2a4dcab2e59aaf888b9304bf1823a460c164e2fc82b062a156672659aaf859290338beb9ab8677fc447f89919d5e14a65285d21ed7e2fcaf3060b0b1da828458ce569649b16324b5739abe530725a4a4ab0ba4ca8455a95162e5821f49957c3d76932524a616264a58da222943992941478a949fc4516ab093828ab8888a9e3051e2459571152abd8a46c8d92624ce6af6088dbec8882f99b1149abd72f30a78293212e44c155623c50aac495e30521e8dd054a4c5072b44a5058385095b2987a4c2b66a829daab1129923620b1f7890243c4b8cf1f55a95764149aa0aa55c83aca453c149492956a344154e9923629c753ce6a8291ba0a9582d3))
(br 130
(br 105
(k 8 13 0x2eae5567589394b96d045cc84f1528b52acc3296368f0939297624d255c84d976b15a824d627116a52a3d87071565894a24c24dd6a7112ab05d495e2a56287d12655c9490b0d72524810de478fec3112484818aaac3f8a72bd02b15abcc90a367894148490c6cf14485dac4a387337902b5838b575890b0c0ceab46e822ae4278aed4a990ab46d624b4409f48dbb476a957630cab1c441d3651d5e55ac56a2d4c307d4949d788c32c65a9729572e91625284bae44591ea514a4850f5ca4d8624c5ca36a55d91b0e64994ac52362744194cf54ec1)
(br 97
(k 8 12 0x8ac7c3066a62a9c2ac9329cf68a89383c3c24cf63a62a60c9c2664a33cc15894a3a4c15c85a9625288f1ed73110b547972c1878b519eb12941ee8662a9c4c96a5888952a6e367f22a4d8183155296acf2fc889830f9a883c3c5fa9652c6c88888c6cf647c558a8b27e2358250c88b164204b3f98a9d1724ec1c45c444e863a191ac18785c9e479a74acb064e43d2723f0716290bcc7f98a315731113f888e2245115c962e914e515625286323572c196a5c628ff2d42a96a96ae4c58885cc444d5113b6871b4292541c509631b0a58da0f212869398b114c92713fa1c6c8d9223fe2258cb5d24a51b2e436cd4236a53fc9c5ca3582bb)
(k 9 14 0x11b5aa6c4b99e33e36ab16a2d536eb23646c97bad3224e96a5c969dacf74840973572432f0b196c6d82bb16a2d5360af67c6d561565cad446d6255a143e96ae91f653b046091ba387d4091b16af12ae22991d683a7e10a74aad9e4fceb10acf5abb57743053a64b92fcc17d8bf182a77582bdf6c111b42982b10f63c43ec845895f2d12d3f86357d0e0e50d2149ca2cb58243dd6995d8485764b50f133278890f748a19726297e7b8dd343162274c5556730af5c846a2d7e11a8b2bca760907494c12658a42c9385a99e36cf12593afc8da4a49d2d88b15571312710b83abd7e43ceb1611f67183abd8a43c88bac7d8fb495d674abd722428aabc5c95f2706f24f253a4b957c2c5c861578c553bad8211676a4af110b45a4a76a847fc4419d62850c59087b294eb9292725ac5888f126cc542e0e99142588459b4579f6ba2c65a21e67c9c19d63154b5dae908d5792f2fca2abce64850f7f846a5afb5cb05769303c51a8b5a89f88d8daac42d563c52749abd721d69322c8d9d6a710b235164a446ae526af608f12648f91b14f47c55d6a705a99e3647c52cfd16ab0c1948893ade222e223c54a11689454a55592d22260c9c6091715112f149abd8af3)))
(br 118
(k 8 12 0xad6497267bac46d9a5caac2433d07fa1937254c9230f6930c692d0d5abb0c38d867c6c33d56bb0ad2d50a4fd1b589fc5f976618de264ab46d628d252758cf8da6e22fb15a266c32edd226c66aac4c4c6bb0e6428e95db0e36ff0c921eb92fc5c88aafd0f558a548d32bb928b52e42e61e2acff90a2abb74887aac4bae449a66bf0ad25a7b5c90f2fd56bb88c2c217335f8631cdd610b45afd261e2ad192b1087a64e6b54d8f11e27fcb50b24a8a88d5693646d6263050e36969fd320853192d4c9fd627324a969fe0e2889d4990e2cf7882cd454311aad26e52935d85296a8b1624da5c3fd1b38aed8707)
(br 138
(k 8 14 0x324c515abb09b15e5a99252b15d616a589cd762ec94b150b498c9534182932c4c95696b29698d361c1c6494d3240c347ac69a90cdd828384597657d5c5d95e5599c57a3e2211f250f62b5633ad1f1119246986568b5126af62c1e521562ad7e73176445293fb0e36fb03ed9aaf98866abd42609e2408ab06722c33abd5678b1469a36c3236c1528968e63fa36c316ad3588a72b426eb31b16af1648cd2d4c94d45581cd828d57b141a56ad30458ab5ad5d5e15f4f69c2e521868b49c33d6aeb1269398aaf038a2c93ad59a22caf62aac6786698b57579d69fca42d5921569fa2c9eabd8af10cd5593f33d363355e16a23d16ab29c22d56af62c6e22f3)
(k 9 15 0x41cff0ab0bb919feb54c94acd0a566c942ec96aae361565da6494b153509329556295762ae6a334c594c961e11b2932407348d76991924c89b3cd1ab594b344c992a0cb45d8b1264a5698918ad2d5929b192c5192d394c960ef104592e12d67aacb95dccc5cbadf6132eb16d49a46bb78893a7ec92e5e629a30445b3e66265d6fb031b3dd6f1045b3caf9987f26e7e4fcaf93bcc25c558ab4caedf626c3fb0cab18655a5c4c8991ecc661aedfe25c30ccf2ae4a74c9de72d5a8fb3ccf1266798bb3cde3250b94cd1b7d9e74d0ab8d8ab8792e0f64cad44cc3d761025593252aec9b9fe27e8555ccc305771b7d857c6d3f79853aec57bcc3ce7eab78cf45583a9867b07f878ea995d8234a5608bf3fd32bb7d8bb2ade22ac55abc2955ef179cb58a1722656aeb074a65763144ca6c29cf62ed3255a367a3acab1765585d99f234da964a16aeb9abc40c58dd353f55896a0e7309699d4a935dbfc57a7e132bb2be7a15633d26af0ab568ab3fd32bb9694341c4595e8f998bf19eb9758a72ac2faec5ab3c4be62759ce36fb1165c83fa6d6a25d2746c4b9173f5581c56a7da343699e9910742d325299e8b0b9484da4b94aab24e969357892919e52bc64233d729357bcd9b11)))))
(br 118
(k 8 13 0x176d320a84a8c26d46fb2127fcc44d9a64fceb8487f26c5a976d37f87f1329b7d8324994d9a610ac99ac2426d864d452a6d760734cad49e936bb69bfc588cd5595e26d770b98c6c2d5437d8eb0cf8dbed37111d65d8d31365fbac28c6334c9b5d89b61c6e0a19e631fd1111b619767713788a369b19e1d693c4c88a6b3355839baea6bf7d815e69d3d5629636bb05daacf623cab75afe17250ab266162261849785aac8d9562ae16d35a92328698c6c528a58d87755c2c98936ff5d88926c47a3655ad444c5594b1b3b91b4dbfd86e9)
(br 102
(k 8 13 0xa5325f6a3193070c95a8a557bcc4945796af341d022aca324679a0eaf1fe83aec7fad53226c3fcf6a3146bf64c2446c3ae6b2587862a942d536c983bc455884cd5023fcab21642e469b0cf85a0eaf12d216919ff4d83aed320ce3fd170b20eaf52ba451875a8d7e578fb558fb5d8bb3ac2d467abd024cbecfe15ef31024cbed363ac5d95e324995a8772fc57a6d56fb0ab26d6a3ed0b41c9b57bce4a3ac57b3c5a90b7daad72136b5107858cf26536af0f34daac50d0b83aedd22ec55bc4528ab2ecb54cbed8b11)
(br 130
(k 9 15 0x5c98ac142c03bd0d86b960b4c16ab9315565347d424609cc2669a6798d76112bb176c16985d97e5c9eca5304cf519635bd431f460cb4428da10a5d4e96f182bb96a249f99ebf07b5a9129b61c6c132d35a9820a569d258630c61b4d72f305cc3d2708fcec87d0d863fd32d324eeb0a5a796a4cc2d8213253b04b513b69a4ec379c04304c575860a4e164fceb216a514a758a555a645cb05a60d35193ab91a6bb12d14e51a64b169b04ca1ed0f4fcc10ab6192727ed35cbcc304bb9383391f531565dd0e1eeb047aad8a34c9714347bad72679770b19e758c133e96a385d982a330cd39f89adb4559465dd66871b3b826686eb10633d4633d863ad4d4245dd6440db6871b0bb609d6182bb3ae870b5f8d346c5abcc34d568d8b59f9ec2ad86972366991b6191b28d76a5236cf03e9cd8aeb4dc9420cc324e57a4d82041abca3a7b044eae4ca12593a36c328693b0451982bb25e8db14ee3cc799830111b3fa4e3ce16b913260b151246c7fa5c7fa8c51889294eb4caec79b3c176a53ad32c54d850cc6bb286a9c9418c5dd4dd7111763992749b042ad7627e60d0d26a309fb0cfe1cd9e304a35dc6d7efb1f63cceb2ecc319e4982c57e2c57749129b6ae4fefba187d8b175afc9293f7da363ee86bb1fe4ea36c34d8eb18c5793622aaf2edf6930ff294bb8db0d8a46c50c835fbac39892d4d06264c64588b54d26af102a390624ab9498992d4948855cbee86bb858a514a26546c12829286307fa965a614caec2174f3e8a32ec85a4cb12162ecb18da0e4ab905d399027f97626cbb58ad42e57627ebb8db0da707)
(k 9 15 0x1093c50141c849e280aac80b3c9909b41de678ac44fd0733de641c3ccab9f94567cf42ae674d7dc441865193669d34a692e83bce121e641da73d1e69d80867a0ef378b2426e8eaca469a9f60bb69c1dfe1764dbfc4d8a3a474b246bb69c1dd2808c334cbb33c8f304619a70710769936f3588c334c26d2ef314685883d2da614ed342c9b398f326c79c2d2f01649073cc67bec8392541de613307304cf7d9cc8389b798b97da175d21633c5d2c5f69706933cab2c4997d8733fcb983aee232d09b34d865590b34cc321669aacba1f50241cf330441de6d358880a0ec31073f916f31861fd46fb42c9b24a808874a60e79b4d923246990b34dd23fcfb51aec222fb3ccfe1fca34d9073cda6c30f30eefb9387d22e160faff69b054b150fb608c9141535fea583818707176c1a6a940e60fa3cbfd772da6a642168f928b583b260244c648c9295ff1b1922ec5064ad352c1de21829693d14b2d83aec83c2d1b44c2957655bc483a2a554b5236c9a68a52ac4c8972ec8b52d544cad422d4ec99e82ed82a5030a6d769996bee22c5))))))
(br 139
(br 64
(br 98
(k 9 13 0xcd09366abc9e9072959abb19a2aca518230d0aa79ec6c14e8b2bc5395f1b9e845cfc4fd26af66bcc11a38a4d5e2fc5d88324d5f110af49c1c4994e52b05f629420d253c8a514a8b24d9aaf27a7da9c7d8af4467a11657bec4595f1166aade7152328a875a3e4a335e62ecb6c5446d8624d5e5dc960ef11234fde6176579f4919076192779a764a14a7d04cd5f115fa362a1872512752897aae2af30d35dc1e3b0114e20d5e2731318283106a77588b29c60a0e41c46b05f63c5d6af498af22c52a2a19a4f6272575a3c5291b4fd16274cd75a6556237430b957a4c4984653d9ca0d4a20d4ec120e60821e438dd0e3a3e8bf41c8966a65762265da94ab089a248d2025c8e29357c1c2aceb539075da644f490c654ec169c140ce6b23d4a2568db0c79a2c5288b2162a20b2b46582d35384293b3f23c2965614a674e91542c3c8291e25e47ccd0f52852c7c99a3d0f2262a2664f1269993d7997ca71e6899fa2c8f85f11f29d164f53a4f2167e27aa12262ad3558fb22ad3093324baf322a455561f6833ccd3528799a65d64cf442d5645422a60d864efb4990769c142248b79879a2d5649b355e23aaf284991125594e3350550c5482905335430708382932c126e20c4ae7244b4e0a14d9a13233a0cd343a9576fd)
(br 102
(k 9 14 0x20a415157da8c19e71146679766324f157dc6c2bcab8abcc22d5e1d650e37054554622a715dc1c295e628df65589bc550729576fd22a26612192f32edfa41d152268d9e70915629576fd50cf45d81bd76992167e90b3f5e693578eb33cfd518416568393aaf2c420acf5587741d46b5049abc78aec82a8d3224e8dc1483bc53abf3888399e3ed62a30a52163fa2de63f4679947ec1d46af11b7d91b1da8dbed46bf22a28d9e1e67ed6ccf42d5e33c67bed0b5faac95828cfe38bb5f617e9928e0a2661648d0b838a57eaed432515651850bf4225fa2960ea344c33d4249c2c8a89ca6b0b23c85a268952bcd5ee91761fabb578cf2eceb2c4889d224a9abedfa48c8979abd263ec57bcc9289323e227484991f3d7eb3c12747c960a1e6932349ea3e22eb5583297efb2132321282a244960aeb0ed50a0b070657d91283bf546b9)
(br 118
(k 8 12 0x156519a620ea3146d350ad43ac92c1d461f6a35a82864a991f64643ec95d68f0fb41d4241cfd44a8d5ec90e957824d32af7d89fa2c74abd561126793383c4c232714967e4964e4962afb51afc19e835290728c518d31eca33ea96321f6a306798c7f7dc6c52bf41ec731fe924141ee8a84cf50621217f153ed24e3070931cd234c9073accf51890aa2734282fdf6839c457c2cfd3e88348d4b2550aec23467bf55e1f67f10785abd262724988d3dabdd633cb51cc47bac3a4ce2168d3d8eb47abd561052d5255094a109a2a4aa138c1c12705578ab6784399d4afd5d89ca4f0524f453f444a0e44525759d4225f6b5222928878c91121cfe1f652e36877ea9546b9)
(br 126
(k 8 13 0x69cf44487da251aa304659ea74e89d454455a6a720e23a873262aa3508d3274809427904e9f64a23e02a308329da68d939504418cb35b188b20cb6e952b0c3ce321f5d20e98d919699cd4e325371f719276e911224b1b0fefb399191f72593a754614e51c644790620ca76988aa2c8f20ca761ba54ac11195189ea031541c8f8fea308da8d638a8579348383c1542414a718621d0633d4701058e728334e0a34d0e33d467d13941a842330526e43cf50610e37cf4a7698cf2a2678ff0151a254abb0cf5594e1e55e177010f334e6f3d1a639ba66a0af7da4c6787db3d5eab156d30a183982bb82869a9c369a6ab28c46d0551c1c1cc6d4cd56cf428ab1fc3044dcd685538358298d71943a1556d30b1a0c85b4e0a20c60a0ed343aec1fc8fb18449fc8da3e6e1766709e5d8fe651a66143a8d4ab9)
(k 9 14 0x5d8bb1d280b0cfe2ee1605da860f3d10761ba5a60a37d9e73d14628d870118241c519170161ba51a2acd307f80a8c46cd33cdd2c1202bb20e49c93a64518fee980b0e3aa520e3ce3a5c85cbcc34d4e236fb41c2fbccd350c567a2ec47b0c3e9394450746a8c1fd863251af30ab79844a347d51b4c24e52a2aa361856e66a197ea35d88ab0c8ab4de62ec9fb4e0f1d808a33cd0b44430d075089d474e2f110b558a517e995d90f49d8611655abde650c294cfa5a7f3523a3e93b2751c064ab514613d41baca3236e9608eb2ac3ae322371d3fa8d72142475127f06d1f67250c4cc74aa83172448893fa8d7629c4f512bb10a55907225764f4439f546b96993d1f48994eeb08ea3d72ab14222532bb2022fe4a1725d9e9273ea8c808a35cb4d6a0af74aac93a3675a8c4dd4620ed380ad445907578ab8d851542fb05733d431b51afc20d4a404835091940622404318e6a1428b513775c65010465074199c8a46e6ea151aec4190a1a73f29495a329ebae220cf57aac52b4dd2236236a14ee72bb83ae446d37518448e2af0ca38a8e3234c26f3d8da8dd20454f526af5cb051a28c9920f011133ad46cf08c893c4c67a0e7a895191934d4ec127e1d260a4e4e20e3649cfb20e3a5824959f1b51afd3b05)))))
(br 98
(k 9 14 0x405054442957669bf424cc35d9a675cbc266a5a94eb53bcc9f97618256a4e2a23511838af3343249799a8d5794f15798c929c64ab4a10c15da65fb2920a2bc41a9df6444285830522299106a55d8889924454aaf7982fd35829faa109982925525faa561c6c2960a29475a2a44c88942cd52abde64444c992a10a6a3b0125efd99892c150187a95868f069b0480bcd4a5f883a02b5047a460a20f3980a95869d050a948d3ede622475a36a1242a528292a723ac2fa4c4e4ba668c2a5a489324a8fa96429982823b2152a6452d394754a0ca3ca948ea6a2973597a362af380901089829335922a44a4c5042e85d3c8c3491b5424bc7991f4b80a95fa43d1b34d13404fd23614a36d4d639fbec17d1a52a262633308d38cfd9af388aac568a109d225faab0af83a4e0a226ad30c5691344aae221133dc44a5857b3622f31052b57624d5f074682245d44de6af046c55e6a7113579a675ab592266bb20a55b4c4ad2582b0c8993f17c7f618fd44513699ec4954e19b3344d561fa88ccc35a0a90c3d868f1564cceb49a2624aa494f2f44da6ad0fd404358da34a9e5e668a4cbd0144d9223efdac94b9a8cd88bcd4af1)
(br 86
(k 8 13 0x29cf38891176aac222712650b558f11fa85a64465f6798f385851c6cf37e9e2a557b3424cf344c7ea2a0d346e6efd9aa8d1a1a71121669c540309fe4b1b1a6a59115062b3751bf54ac10455fa8d518a5c24f189849bf499bb61644c3f5154967e937dafc7e8f13f622768a5232f122a6094afd22276c1e6642c266a5668ab5fbf4a9bec838cd20ebf95bc5263f45294b83bc5a6bb0518c24281c547318abae122728aa969788ab04a551b4dfa236cd1d6ed126304a551bf43393551c55f649423e6acd42414e656089993c8f5284fa590a66bf49894924aaf29e3627ea7cc469a172594c55e63cc29292a94958a592c55e6fd04f97a262947f51b4de2c9)
(br 90
(k 8 14 0xa5a5a72669e2325f6294c93b636a31d280880c746494b2578b0c6493f279e2324a566bcc2fe0230c61afdd28d0e98d91b7d925414eb142808a1406c6fb519019986094aa32ac4251130512eb899253a444846a8ca5749254f4a550c1489846c544e91ec199c05861c440592a72846194a64a25e73520a76883bb662284631d71392907809d224a4552574a02af79c2c2954220f014e876a85764a49d0ca4053a4a62a7f5184ec14a31016494af353880bcc3a60a1b53d888a376a2556d3)
(k 9 16 0x46c8d8f183aec83a36498a346e6ac311b11b9aa0d463ad350a3b592630e6b3746d42c10c326461a36c9508af0bf809d2064cdeba4066a6551b045f8a3216bf083d248382aeed62ec8ea0e8291d8aafd264145db0c8d93752501b18a4a031599afc9e89bc04cac19a89ab044de029ec5592a146bf42360e7e8a5a7efd7d91552d33858cf26417f498abf498905a481cd7e8d21667075d8a31322848951abd92ed0495929a84d6366993e0aa3608ab135478a1224cf55c15861077eb0c7e8cf42c3a59efd8daac7d91b8289290a495e31b126fb7ea8d7e9d024e7e13574cce36ab04ea360e2c6a5d15f6142679924cbf467a3636a35f85f9d244a6433c8da167ebb556216379db254c895c6cfb44cac9da1e2719aa8c9abcd1a3f42362af364a855e1e244a646791a838b190799a3438a4dfa11283c1433ea7254ca8576cd079a3dd21e68f46cf1449131fa858fef3508f123ca321666bcc23cf124acd7988951bf59241479cd474a028d1e6053ce4caeb82c6446c44e0a74a3d5f0b053c153ad31a647834c9e47a8ca7a5874c6c8f8abf58208d34e2af32321d28d20ed38abc43cc78cbc8f9983cce9788a355a362b011d24f5122266a236e946a320e9789f478a25a7051393c50620c30d24f1115609e3253e81951f4b0fa57d1f3380899a3c3062a42c6cae8daa48f233d0647bc5d23c50f46cd332542fd618464c382b04b1a66465a6fd202699018888799a4dcd397a8434e0a897eaac9a88385825f492ea8441a25fb1b1a6224d34c866c64618a169c944be67017ebc576a5)))))
(br 98
(k 8 12 0xa514a64a0e05d44aac4b54d5593f12e83ad59a991824c956a588bec12561a26a547a2244ceb2956e2da44e7a8144424cc334e4a1a699c4626a583bc426a9d4b43cd354a1424ea5b4d4c84e91f251d6b7648c14bc85a27078ec04306a64991f1328896e4960f2b6186094b2b04ea953260c7c5a9253c55352c1da623cc1256b72c62bc80a96a7077587b294eb1d652a3c418bf2bd26b714a11ea5a9b042bd26295a62d4af296a707858c123292a0c1d6cd4c860c7c8c9372552d4c8896e4ca0e05d5d8c31f52b0e3641c46c9352b0455a5a4e839a36bb2fc24d7eab66a65f705)
(br 90
(k 9 15 0x4242de66958a78dbfd0719276a2229d119abec3c51d838a788a12f30a58a9117f8ff76b4c9a915133075b9a71326a2271d7f83fc8dc4d6f1d4d5e21362166b1b1868989944da6ff11b9abec34e9a8dc2ddb311e23c66a19efb3cc559e34d0997d9e6cd8884ba3cf11e26d0e64bcb43ed4679883a8ccf6195969a744ca165594679b360a2dc85911799e2a5097445e678b243cd6e14a9d69c14fb252128aa0e41da642c799253cdf73567884a16cd475323fcf33c54a3cc4c94a9b1e70b216518a533de661c960a34c33e6a4d93542e631b76a8444dfe8387d8a99a0ea7d0d2cd12e4db0c2e99aab888226b7227118384db0c4daedff2d0b783a227fa16cd4c8f31e23c5e71509ac4dfe8591142de6cd52887b4c6193598c6c55c4c4ad335d9334dd8630e26ff1a695847aacbfa66620993bb4cbfa4a270b76ba492879b3c3ce7a12ec196a966a44c7fb4cfb42d2f10f699f62747d26e172508f1f44b8e68926e5a8abcd9224a60946fb20f0b20e67bcc3ce7e2758252d5383b4e0a16e69c4d0b4bc898d385c1c8aa7e6793f83bce3b01)
(br 82
(k 9 13 0x3ec44bcc156a311250a3df719089a648d956f350c2c232cd7d9e623e16c920a3ed33838ff74883a84fb0998da0cfe265073a419a894c8ed74c6d361fee940417d017fa4c7f9053b63624b053b5014c91d3344c636ed74a0e1624a9910b4cdfe78c1c879e24451d83ba5a6bb077748fa3cd05405123fc47c04f3202799747f9e67d1e68dc142731b82841a271b7fbb63249507236ff23646e324ad1b92c148a84ec652582bcc2371d8392b236ed7fba4519d2879e7014d844e2a82c1cf320a222f341de3251117f8f1839e6768f382a24839e6a10f327f112271d83ba5a6c31f630dfe7991b1b49d829010fb8085d9b543050ba3ecf33ec54fe082a0e3620d1347abc475d292a0223aff50906bb85842cf383ba47988c9f5ff1510653c15a6c1085c953976869c9466a0c79a9e0a08f7993b7fc5492828d95397fbb4408b1a575d4dca7308d392c14fa1e71541446de2ed2167fb342adfe829e6a711d13b7f9f62a3ccff3c59a3fd1176c4d12112ab106336270726689841aedda2670b0a31366bfc619a689bc4788329747d8a911144f166bcdd21e699d343fe66899e67d21679c1489855bfcf399c7602b7)
(k 9 14 0x1f47487da2685afc2630b4c89b67aec388e946e324db0d0aa1051c65256183ed138ca8c85c94e95f871494e92247fcfc429e228e733c64aeb5b8a341c8cb3c7d9d62acc38d88399f1b08e78bad46bf0d33ec92a6a8c9a64f51884c654ec10839078d9d67d518838c13ac958d3a5c1eb252e1271146409f64a1e73b1a70b3ae02b782a743a475882c6d9ea35f879a0a8920a79cfc949e682c1c28d2582bad6e44485bb488bc442d5e41ceb5bc1442d5e4f43ce13555ba0a891764d8bb2be1655489079a17553ac1d6ee94c879882a8c4966a4960af3409053cd133ec82c644ade70b55851bec92a2af36490924b0712b41de67dc1426d0792c2d32af2127f867a8e0a20b07758a4c14ed32499105a9a67257d88da4ac9266263ac76aace946d0785afc829056791b42cff748818383ed074dc14749da828afbb64b0b4caed42cd))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 :=
  fun r h108 hp hmid e1 e2 h3 h15 =>
    OMA.W315FirstRed.closed_to 115 (by decide) [107] [89] (by decide) OMA.W315FirstRed.r_bits115 OMA.W315FirstRed.b_bits115
      OMA.W315FirstRed.closed115 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e2)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e1) h3 h15
