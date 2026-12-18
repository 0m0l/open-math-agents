import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H3_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2`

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

def rootR118 : Nat := 0xc01000000000000000000000000000
def rootB118 : Nat := 0x20000000000000000000000003fe800000000000000000000000000

lemma r_bits118 : ∀ x : Fin 218, Bit rootR118 x.val → x.val = 108 ∨ x.val = 118 ∨ x.val ∈ ([119] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits118 : ∀ x : Fin 218, Bit rootB118 x.val → (108 < x.val ∧ x.val < 118) ∨ x.val = 217 ∨ x.val ∈ ([107] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed118 : ClosedState 218 (rootR118, rootB118) :=
(br 105
(br 122
(br 121
(br 132
(br 96
(k 7 9 0x2942ae4e9b24e8da9c2b4a14f84098d4e13752a6c4c94a0fb7940a9cd72f25e8789b31ca5aae4e294a126a97a9e36871158d89b46cc72ae4ea30ad2859e2d48da853e50c6b285562b47d5d8c721d47035916cb63cbd4b21)
(k 7 11 0x4b897a4ce648556ad14e2bd96242a503ecad460f68f90b3d5ac7142236939ed2a0f646a1d5e25ccf56b242ad5a50a362967a4c4cf19ead236a3a52a59082824cc9d431509f939ec4f8afa6e49338a153a94974aaec2850e24e81127a0aae9a29c4cc844665e90a854a4ac50a832711b508b0a8443a3c1aec2a740cbe2a097a04d6a710249cbb90a3c54d024bc5dc84879ba859eb5))
(br 135
(k 7 11 0xa131c23cc2b50c28ab0464840ad62a4d4409434d8c855ad43d956bb156c7a08c72ed2515663c56b29514a12aab648d1295762055150453c756a0d6a714ad160cf4918a79d852a6e6e48c9da7ea98d89524ead29c8f5587723caf1571509f9b94ea55d844aa4ad0479ee8e9da958e29c63a945089b284f60b53c8da9b28682ab0a1aae4e9f12753b558321)
(br 129
(br 144
(k 7 11 0xad8fa771fc0fed53ea5c4e8d55283592a47a35521494695d3ca944ad1ea1b3d5ac708f9d89395667ab4a1a0850cc44fa966ebb0d64f4fa22c87a183d9aaab19621d36a50faa7328ab29c4dcc76594ea51564fab4f213e23e7955ab68233c871ec55d049b8ff4de822ae869f0219e46b52b5542c119e238c133cae59c8f2851f5384bd41b3a866b23c9ba850eb5)
(k 7 9 0x2ec6393d5dca46892a648ab27cac8faa760868a644fa55773113129c975588da9cab6096b1f052aec4394eb59e8c72d65f1d0c14b898b054e14eb53045495ac7978508819ca5eb52622849b29ccf97b050e504bb14143ad4a0b1d2b15))
(br 138
(k 7 10 0x4bc95a096790ab4286424a92e2b4a1262952928cc864ebb24226e5e28424cabb3d04a0a3f219388f282a143ad4519274f8a0c7d2e2ac93a7d962945f28e8b052cc50f674d941262a0c8542c10a94a8a0a543ec855ac7)
(k 7 12 0x242a110e52a6c4855ac70b54f64e24e9ea6ea54c642cb14a939a249c478a59885d50cde42bb095176a1a5a5e2821b4afa6a5465cbc2947b2ae8e3599e12e955dd2e4e294ad0cb528a533d5ac70a19194a24d9eb503fced4a294a12b59ebb90c64579390a193897a850f194856a26ca129a98a542cb314a898a54d19ec9d764c4519dc4da1d8229aab2a453632a54c44c556d10a58cab58f1b)))))
(br 103
(br 96
(br 137
(k 6 10 0x1eca311ebb14193aac1ef61478228b285057509d46d558a3a7493aadf32525a2d51e0c953a068a136c986cbc52895c9d461d41b68291558914b441c854ed5)
(br 134
(k 6 11 0x1f32747d532ae06d206a355b589d216728fcd45d855bdcbfaaa728fa433b09b4f992276a49ed5b2f04dcbd9214e8b26d3f23)
(k 7 11 0xf2979433109f5388f9e433a868920c5052f50cf28f568ab3fc4394ad550c8481897958ad18f2b9786b2a6a32fc1f5023dd5628d8e3dd1f4d18f2f9392128c408a72b49a1ad4a28d1f2f8fc244bd4a20c9f07d7ccad4e1027d2144fad57e2424adf28f14aab176ff5085f8f34917e594855b15)))
(br 106
(k 7 11 0x123032420917bc744692e4ed1f21819335445593612e4d95679236772186ab44e91326648e069f226818872068b9d9134dc75420b33b24e28327277217fa267b56afc5094714f2d28f218984854a23aa3ced4267121529211163dc75428723a2949d90b1e06b3)
(br 86
(br 144
(k 7 9 0x4796a23cc7a0c0c3d9364651e1ec8d2d63eff2770d0ab1ec4495741898224e65598f4181c9423c7327695b1e122fcb331e0624c9d9ec9b86cbc1ec5da3c9d0eeab0f61e556c78187b11ebb0eeab898bb1575f48e1b43)
(k 7 11 0x46444e4a26d5597846c5686591132c9194ac7c326524cca3252f79c89318e7b26e5f0d2124bd4389894bdd2744e1b510ff5f847d0e264a48f276c711e2558f0323e5197e17e7ba1bfc92925949ff1330d042552f07b63855acdef1d818938ef43052cf655c95eeb3898c784a441ee9387b9aca6268a8bb24e7b9ec3da3a93d447d869031564ec4e4a2753509dc64f64dc365ea1))
(k 7 10 0x8593c4c25a7ba462681acc243030bb1350aec244a12fcbb326060f950922b312950aee2626e94a8444d3aa986727c9132652b3109a9a6eb597a6421a9cccd1f48c92c4d661ee2729b93a757e4ad1d21a19c877fce56aa3))))
(br 85
(br 96
(br 106
(k 6 9 0x6b21cf712b0ba9f50c8451cea0f74794f4148881a4f250db2d64c4c9192724e7bcc5390f798a85925443263693cc49dce5230d0da9c90a21d66085a0c4cf70ee93c85430f)
(br 124
(k 6 9 0x13d5353950c93c242ee4e27e4628e57150ee1929cd650e4e52751a431b091a167a0b29b23cb317693a86430f2824392e93852aec913254f13)
(br 79
(k 6 10 0x4350f2827f8e6565433cc8432e6e9384868f0f49e861dcff8da468712e47e4ea32128692556606f7)
(br 61
(k 7 11 0x47c4d9ef0f1397bc9c6390f4391f43dee2930d15a87977210ae8708f8493986bde4f3b10f43843c3e5b2314647cee23e5dd2c569772193bfc25aa1c9e1245428a8721819270f248dee9b1429e8a193a1e1e4f493a1c93a3c495424d9de2747)
(br 160
(br 43
(k 6 10 0x4868650e3f0922a0ef43272a3a3e3e11e7590c0c3dd21b5aae21d214ed1e21e870f13656850bded651d1e15b210a52b4852270b254b6ae1fc449428723e8713)
(k 7 11 0x20492a42790873991f3791f50cee4510390a2a28c51d2c47c0cf78f88f50e1e50e275f0c9127aba870f448879e54a28c8a9e55a454aba87132870f428cb28c898a3439ee8f3ad24a191e9087bc7c44943278492d3fe2624b6b55c7b90e8f0d143d0e1e6d))
(k 5 7 0x46c81893d0e1f4710993a361432187cec7ba62a1c8c3ba1a518917b89143487cf491bdcaf53))))))
(br 101
(k 7 12 0x909a323286192f954c2bcee361262bcee4f091f219331095245f339af88731e7621c43a151509756c86463549f1ac3267a2b6429393c3448e420d143c8e2a1a31513e359270d15b2124690c764e23a569dc64a1c7c922568ad8eb1e36ff09f23c872b8ff48c91c849ba46873f89084ba667b1d1aa910974ab24d612b150b24f8b356c868f031319589ca9b3b8692123b2b49e06f7)
(br 106
(k 7 11 0x23b1b1233b1219dab44854a282914a90d25452bdd21569670312253448a952a504f74855a59c3c1f29ca62911eea193849d0ea112252d2b318d83e6a2711f248c53be52a910ee439eea187886a6c870972cd2394a5491bde0629cf95043990e1d5525788f21d0aa11277ca4626c9)
(br 141
(k 7 12 0x1f2a92649ca7a85878991c4b310a38a9e3a1332116653a044d8be714f91554491c855ab511e15e952b47c8f69ea268f93842a84ad3b915122f90794c90aa553aec06d4fa564e49c992b54e2a4a6c9c7ca624a96650a150ec91922a444a967a3252a4e4913454653515146910f246c855ac7)
(k 7 11 0x244d12d4ac92231c91518c7245ee47d0f2770d08f2888f469471548cb39084fc9c90a2657121919121c491c84bb12ac92f9dc245414a9462cd152823ca9642c7a1ab4068c54a5a1c3c2b4be29d4b0327611e3dd1e2a57df3135d848686254f7486068aab58e48c56c0c245664b6467cc4d9325)))))
(br 127
(br 96
(k 7 11 0xcb519d4911f290aec043a85398da4546d52361771396828e92ad2ee2a12e93946ad2ee42a509921a874d9421ed3956b2417f5b2eccb8a92f24699afe1a8d91b0cb519432857f1511b50c84ea46c5fc545a943214c9472d6286b62953629597152862764626e670d12750c6d0e9f)
(br 101
(br 86
(k 6 8 0x4993315059436528ca44253670bfaa985a19d4499462b4114a48d3e49d262bd490ce514687731c9d9334914a8acdcfa13e49c8e1b21)
(k 7 10 0x48c990a5908a58a93d0916a9934b9389cc8452933151aa2969a4753327918d50ea3e5223e53e9923a2ba942250ec98dabc27c3e636956493713f274c93d2552152aec28c9520e725d8878e890a3c2163a8752898be4485f28311b988f94748f90aed3210d43a6c98a6592b5))
(br 106
(k 7 10 0x286469b232970f28995a46c7cc4d42af0796492a4751947d0d14b2124220cc98ca55524751901d88e9fcecf64ed4b2156b1c8ea3228e429880fb2390a631d4c886a329f2463d90326a4dccd2f1d5088b13345a5c232a193923909ed5abf)
(br 86
(k 6 10 0x3d92f0d46423576143499657e63c5463a445d897c548a9ed7e45464c6e32a12264ed2f8c87b4e63a12612659284f6bf31cbb8ad044ed6a0f6975d9294f8b54c89d932bf31e5e31e3721)
(k 7 11 0x45662476429b0a13a8b510e4da863a1431d2b64dc553ebf08b2729b5a845533395fa8c21d1e0954994664aa58e3e447a4c439329f2627cb248e8872653ea10c91f8c9289211f25192b3113ea14c8c923c4fa850e9b5a89b2844f9327ca3c7c89f26662950d19e89ea7c8f4ac9d771b)))))
(br 79
(br 145
(k 7 10 0x28636b52fccb25e5f8b340a36c11aa3dc7bb555a2b450c6d6a1aa9b5f867136bf355821216aab4bf28e15d0eb365c0c1ec3db053a254f7304534993dafdaa0b53050f3d14f9ec86370f12f2852156895142bf6a85fa6c2864e4598c4ea1d822b45694643ad449cc62750ec18d859a744a642ad0c643b05970d)
(br 151
(k 7 10 0xb32856a4b5831b16a23c735688f50d826584dd32b5137afb06562d4c108742a4ec98dc245a966608ad2d43190ec1ad8ad3059630460a4e631d42156a4e582878dc346a996284ad2656a32d7e26d1b10ecb5985aa3c9d1366726e9390e7bd0cbf17e21d3659b558303)
(k 7 10 0x659832b26e94893ccd2b60c241eec1478c11ecbba18c1132439821cd275f8bf999edab0f059c859621cf7485822cc50b05ab030a55d96a2370343d82236b32d44551e8daec5d90286a06cb4a92b1394555f1b10965c9d46354cb30460c0c26d82354f70f5f8bf10d93b0460cadef53)))
(br 73
(br 151
(k 6 10 0x11b53468c5446d921d51d909230d050c35ee2122461a9765ab41034c9036aa863a25c86c9d5abf0a726e1a23cf729e562648da9c9b1368f1273dd96591464ca863a0e64da3c9932d9224250c555ab5)
(k 7 11 0x2951e4390f4352b1b1ee4352a294f990b5447850a3e3665aec4849547885438a53e485538873dca6c9c3de627cc3596b511e9394e25cb521acb9091d434b521acb7bab421a7b568ad40c285f23dc3daa1275a95b0d65afc568a312f216584853650a6486a8c7b94346e42ad0ad86b2d6a146435966ac7429c49cf6a16ac3c50d16434f62c26965ab57f23))
(br 67
(br 145
(k 6 9 0x23a68a06cb09b87b048d84da073946cce29ccb2cd22136609671b87a644f5660b381c6d32434af21ab36587ba361367d86acc24f2f868f98da9d82c9)
(br 157
(br 106
(k 6 10 0x9092186a6cb4a3c90a268789125ac91398da4f0d24f0f53b0487893c74609273dc3d42bf27a14b90d1d1d08dd2d82428a154b262649521474549ed3d28e4b818c713254cf49ea2ca394e6392e1eb3)
(k 7 9 0xc73244351e214c919242a6d6a2143db25671b1318d90344d0f5f897a072926653c6d669912724ec94356acb12784a2614ef92463611ea7236a12ce1e44c938838dc244dc3d4a26c4be262669b4f636b311e49e1a8da9d92c1))
(k 6 9 0x14ac10c26aacc424a31aaa7609669111b14ec1868599229981ce44d9373557e13650c6d6a2368526481b55671d0d589a1a0f9259b63626c8f548a71f260a6d6a25a8d8971312d4fe268dcf566c9)))
(br 61
(k 7 12 0x57b2c4bb042751b6085693689ca57e9904bc8490c355a2cd8228450c7493890a85eead12756c342bd321ee732152750c3d7ed50951aa86a5d5a5993d15a49dab1357b2459947236ad608455093ad1d1d11f277198491d52606ad638b308f3a8b348b04bf4c80e72914d4a54260c352e22697478a0d3486b058ead0ce23dee1374d4a44cd2b3b63acd932f)
(k 6 10 0xa32b4cb22a8793a29e36c10a36083aa6d7e599962272f4e8b3206cb948a32cc60a9e36990974355a264ad5f84bacd0d11b53c3d82d5)))))))))
(br 127
(br 86
(br 144
(br 82
(k 7 12 0x2392ef30512c5e749464fa06379d248ac654245c8bbcd2f7daec25c9e0973aa8434a36c212e479467524e519f447c8f1f49228a344591f4b93e79a4b0449d175193749c33a2f1f06781d1ca395cf20a33e9126708d8f9f6508579d9cc31a0c9d89393d427b57b2c3d936458cb26d4728f3d27b193e87b2ac97d2d3b14645956890ab399164ecf6cb8f91b3cc33d85f6c7)
(br 62
(k 7 12 0x17e32d261e628ab72330562304510f34d93f496481e536c11464dac44ba4cca15b3ed2ebb27c9792fa4b24eb452be2362e4c865a4c65a7e9a13f4d2665e26431ebeb1465e715126518936591618e8b18e9b2884db1c21a1acb8a8a5a4eaf27ecb226bf0a3318a39fb1cf61e4bf0ea378792b93f3db1d2ed5)
(br 52
(k 7 12 0x1828f1134b9828abec4fc7c2bd1a678bb08d33d77374784d91565a3419ca925e8a6ab243ccc14dad63e4d425cc133d1a1d593450f332d1b150934498224d9eb57dd844d92e4991e3249f11e4fd3b7da4d5e4549d9e66ab3c4f9aa1d5f647d3507190d54e49fb2ebe4565212b652c45aa4c5752ed59d93316a9f16a930ea5a92a23c976ab269a26c7b22a5ace4498f64db559f0d)
(br 87
(k 6 10 0xf22ecea50c544c847d152ab2d1a4983c8cecb4fa2435592265769723e3284b9e5aa31c4991b17b382ab253518e1e68a47d0dacb567631c86b2447a3e86b54ea5151529286a8a8eb55427b)
(br 77
(k 7 11 0x48c93c5446b04cf19228b0d286461d451264bb32e2a27c8d6099c32c8ea86460a2d532e2a678711e4588f28d609dc3051a4c8791fd56354948d53cc34fb099a6a2a0aa796ac7cf612a7b2648ea82751468d354435aa7967b1c23479608509ec9da3475679924ecab115acbcd624348fd1467c75aa97)
(k 7 12 0x8b4ed1b09bc553249c79cdd9ebb25e2ecb5799961d41ed7e65b5479c56928c91b35626a10cf558a087746aac524f29f608ad9ec8b2ad8e18eab65c7c8985651aab1829f3569629b2f91849cbcaba4e4252e5158e8d18eacb56770d097455320aec14f88925c504cb9bc552624c12655469249aa6ea09d46388fabced9efb))))))
(br 140
(br 88
(k 5 9 0x2ac8d91d93c8c1073b34821495ba9073b48a5c0bf3d4dde631e76a50e22ae6f15)
(k 7 14 0x6925f090cf2ad124a94a1f5524dcc94786a92652b2c52aec4a946cf226c92fcea31cbf2ac4557e930f25189724d7ecf0b263a94a341089c75562557a237352559e2f46397aa317657a554a9107d4f95526f49529aa2944f9765e236c98989333d460fa9f33c3ea4d7ea10f24a895498792548f2451d5587ea5c89a5f155e88aa554ad1))
(br 132
(br 88
(k 6 8 0x4351f04b90b1fa290d9ab048fa36798959e8c749c93bcc4f99717a4a9449e86978a1d250d38852a2cab4be6f15)
(k 7 14 0xa5049c9c49cde2a49d3752b2c2548fa8d4ac7146cf19e50e2abf3244a91247d2e2fd9e1465fccc5fcdd2f8a9c45587928c55a552e09d9573da0a54a3528a367a4445493b2e928682ed4b4913e64c365e51839a4c9933d7ea113e0f7331294ceab1f1274a68622c7b99c3452c46a831599a5e13e3bd2ccb93d25462767b22e94a7d7ec1))
(br 148
(br 104
(k 5 8 0x32d4a8b87b29aa58d8a19a52f504979962a950975d87725d8313)
(k 7 13 0x15509f4beaa46c54aa9159793e5522aaa9a48e92a476aa8a822b554ad344acdd4a11d8a87952d24a3411f68f8952ca6e25ccf3882aca533d2b37b087928c5e94a4e4348f71b67a56aa23aab25ebd86a440f68ab2ccf2969227e1a454a5978712aaa2b2626519275151d4543da7caf5fa844bd7a0c78da8cbf0ee9a97b13aa91544c8f82ba7e869797e899cc9794689a96924bc9f234692461ac1))
(br 138
(br 160
(k 6 10 0x2947da4a8c31d4a952fca382569a254b17999f5529a2c5e749938b10a49f546cf2ad8e2f0cb5fa5f37)
(k 7 10 0x5563e7dd64ac8bd51a6c12f554a8cf2f546690bd16734c35465fb04469372361a2acbdaaac44a95558b4449c5765845a34a1a7d821eda212e71898a10a546b0546304534f649c499328ba18a5c5d2713e49cdd96a15f91749c99a4e18f4557cfa710bb3e9aa1f4a5658a524cab2be2354a8ba1cdd6349))
(br 142
(k 6 10 0x21aa321ab1162d12265f85dafe4e2fdfa44da225c93c8c1763dbce4ea558d2417e932c451962f3137324ee63aae4621431b542857e899d4ab3cd2e1573d44d4a14963a8d1312e5dafd9f41)
(k 7 10 0x5599f1305fb062e07755b0460b3e274912268897588589a2244b1344959ec8c48b3e2f3928a4bcd5192c118291ac4fa18258c7c6097e1f56323818ab33cd528c5d99ebf1465f8c997b0448cc13eac64e4bccf17a9130455582b10f6304c62c5771712a4fd462cea32fd824fc2ac3dceeaac158c9e730d)))))))
(br 104
(br 96
(k 7 11 0x8f05742a6c1ee2a7d5da845f8798d89d1767590843a84129b688798a857e850f2bd8aa7c8b91b98941525318a8654550e12e21c979aa44bb898a09d417665988f32aa3642ab08744e5225e93a1c2aa6150a7e2a06b4b93650bce42a5)
(br 101
(br 88
(k 7 11 0x4641b4cb1d04da347e9f4aa45c465e65d9b52a4650b311264a87d2548ba153e2ba9ea8b21465e627481a2c4e95e658ec8c8b93510b318dbe4b091942a94284794f8bb4e526142952924e5f27d4c9562544c94b1d0f251cda8312a15d0a52a7d0f15)
(k 7 10 0x2428ea7490a9448a548e83ec54854fafca593a3e52a296752747ca2a954f8255f31b484aac740f2954f83cd2c3dafceb154c84ac6d1513e8ec854aaf095456425f88dbe42fcea3ec5445df28aa553e1ecf9057bed4b8b8af27e4e2bc9f17e579bc5532bb))
(br 121
(k 7 10 0x52c64254a5908652963a2144e6629529632b12360d6958ca3aab23625e2e24e9f10a2c5fa97236a58caf490a3a45cf6162651628513e24236c643682fa7eaf1b33a2e95988950fb1714258c745e92a58c652ebb)
(br 126
(k 7 10 0x8ea648eaac4a87d8e91b41ac40eb150f64dc753209b52e2a9f11621cf60ce754dc754210a20c9f3ec548ac744e4f71758afc2328dcc5064651517e19d6339578915583cc5498c6c8dc653ebd26229b318d819d1af98e84acc632226990fab11134c97a1c5626717e19d63378a9370b19bc542f65e9dc6438c4d2e1194a9ac4ba2a7d2669b8971ec919aa862ebb)
(k 7 10 0x136a922abd081d563a08550a6caaa627d8aafc207558e8aa9552ba6c9ca627d8aaec1f247abe721317c9e452c653e13242cc40a1a6cc52af922a454f94288ca54aaa327147c9c9e89521663175d8b11625589557841ac6aa4c5558ea658f1b)))))
(br 80
(br 95
(br 93
(k 6 8 0x8a95c8a9f44c88aa1a854fb04978679b9378ea32116991ee261ee2efd276454c19b8429333130449d364e4ec8aa627d08aa62993dabe2ecb)
(br 142
(k 6 9 0x16a42915214fa4c536990ea4287b12e9321eb61326521419d3e754dbf449d333d89733c4399e8b19e91a664664e7bad87b15c8725ccf4db5442a2a93849c9e4621e06cb)
(k 7 12 0x87243130870ce9b2089b3ec5421d123d87d67c642d6121f5318a87b10a1ecfb3a9cc43894a14ae9b6088b10a3dd2c0ae678aa6dfa136134f621e8650cfa2646398c544c47d99c3421e623ec643dc5daa1161d4f25b50a871262b9f5969f)))
(br 93
(br 140
(k 6 10 0x42c9c4a9262553e5887545d2914da5a42af52b2c529171f425d2625d4b2f3c827e9a359084f8f64719c1ed92529b44fabd2a4547b1c48558bcc25d4a2962625e9da6ea55885299d171624fa5d2afd)
(br 77
(k 6 11 0xcb46c9f314c8a560c84454e2093cc54936c5532b144c1f31da489927e6286852b2cf322a52a6452b0642266263f42366d8aa6498a2af35899c2b9fa2c5e697)
(k 7 10 0x7993f1707b3cd4a3cd9e0eacb3049909598a2af34f99c4b92132c45562f33f44792f2fa492f24297b061a10a6089544dfa7f1fa97a79210ae32d2f8acdc1ed5e4dca3a6f215299c4be2a898f390a5c3f4c1162f33f8fd162f34b8fd3cccb57c5ec265)))
(br 96
(k 7 11 0xeea311aa0aac44d565192905943c6c49d47090ee39a064bc4eaa49cd586a44484874d87708d22a90db692875582366a1f62a4544dc85ab31093a34ca3a84c9f43f90e8d8a8438632969f9dcfb156ad2546f30853b8759087c9d48543b24244228ce9b294f24c426d4a3ad545aa424c53711a3ad562a556376d4350e9f)
(br 90
(k 7 10 0x2948710e8cb2c89a1a8cb543e4b111943a95961625290f3119e4854b196ad1c21c43cc63621d0d53d196587c8438af1b98a645288798b55371d13623c9904d9b533552625290f198d91d45443cc4434f2908fb46d0e434874dbe421e32a56aa7c8e91533e12213150d543a24cf2aa24d6243a9632f3)
(br 100
(k 7 11 0x2823f4cb7c9d4262f943a14438ee67a5432cfda28fd227553a90d0f7191313d9f3131f210e3bd2ca9233273d91926d2f216aabc5799632d2a4c51942893a629b090d2c1e6779fc9cf6af2324da5daab1)
(k 7 11 0xf319d3651c529036a90b1d2122163a8c88b8abcd0e4251d4541e48552c646a86752a6d3e2427b11da4a42a514979c544854a0a543bce2b610d55886aa2ab12ba6c96a628484fa96423cc90a7e2a891aa52a2a27ca512752b56421ecb112a9f083b088327e9aa522a988870f29f20d4ad5a5c655ecb))))))
(br 74
(br 140
(br 87
(k 6 10 0x29422672a3052aecd24f8c74ed62fd141277212f45da94d212e9122ab524ebb4f89c9fb3b0979d97562f303ce426927d4a22f5110e52ced62cb0c29893b3cd624b879b2d4ad5)
(br 65
(k 6 11 0x933f45abcccb28c65a944b99e32cf35a952196bb529a4549767b0f35a91b5ea7c5fb544ed9645c63a7f3b7e93f6a8a5cc4a3c55e6b1)
(br 54
(k 7 11 0xf3091505e6087244f6f332d92ab2fc648ab6594127c6979ad452a4e2959614a4f91c4f94a6714a97798917eaec2ac529771707f5dced96176ab7e843b25aa277554f448d04ae9aa4845dc6d15b0cc5e6b1)
(k 7 12 0x33cab16a6496223c675dc6c2457a5f9620cea52c576fd0c9559763256a2968a9ed622ed4acb16a27c939ed764389b2d44c53ebb338ab6389f2ac3faee962824fad44f8fe504cebb90898d744c523338f75518e43c5562f317e1ed170f6873cd62d516a6496248821cc779ac62a2acbf156c9192455e6b122ebb3d82d5e651d04558f3549767b3559e13b79b1c33aed4b75))))
(br 134
(k 6 10 0xb5122bd17e5557a19d271f7175ace420cbb5a82ad178ace44562ebb22b555884e50eb1131369f2ab1174faed92cb15257898ce5550979c89f8da9798b2562d5)
(br 152
(br 100
(k 6 9 0x8b84d8826745e36bb04111ebb26e361329b21d96b50da087244da7b7987cd7c7c9b59627d32ab27a22ef922e486c26d65961425e625daab1)
(br 93
(k 6 10 0x32c2fbcc658b179c8433893a65960e333163377e8b149c9779c547ec4c4b4b51e69a908e2195620c24dd347193c6c4f95f4b5321f69f2fd9629aa52c5e717)
(br 121
(k 6 7 0xa52648ba2a14b1b4558eaf0ce1dc34b1e364b61209f38cb4798aaf411ac78d88d9094124f558495505563a34a18ce499962ab1)
(k 7 11 0xf98daf45eabc8a97a67826cc31b7c8cf3e532b522a4688daa715aa88ab2d6ab115e11f7ea36691fa8dbe57a1263e5331b08bbe532cb5a84557e46d8efd242d522a22ab59c843c6d15aab2d628309ca8c2aeaafd5e8fd58a4430a2a505622c57e1558d9e47e8fd22a8f8dcb57a26c7da8c8a8ab3091721d0a2aaf94c88747c6d6a9f))))
(k 7 10 0x324815045e83daac9f64a442ee362bcbb6588baede6a5089a2ebb52891d0562fd06acb45892d5dbf62ef916a46ccb19ea093e58bccaa13f79ac4bb162c93e80c2af4fb2c63865a3562f31e665aed4b2102acf6c9a6858bcc79af43cd5e3f562cb0922bd967e932bb5288bb2df309))))
(br 95
(br 134
(k 6 11 0x9f2662d5265e83e9373367ce427d3a1265dad48513f233e44e50f1558b2c225464d93e21c931068ea5c9f58b541033333d465d8872253ec1)
(k 7 11 0x50c90ce484a429f1fa455aa0cb5ac5c4c96a5ec56724f89f2f42144cc559644c27d0e4cc55fab1176c10998e95e4f89927d13226fd58b54fb3117a24ccf0fabd9c82149f38af442ac5fa10a8aac596484891c44c53e3ed3144ad48e843a6c9322e9f3eac5ab19))
(br 101
(br 134
(k 7 10 0x90922af2ac484651c5569d14626cc90ca9155b0424d3a2ac246c93ba6cf22ac935191d3e47cb54c10c94d9c50eb51158c855926b5122d53b89cad4d54d8aaa4c9f1aa5a91d42a1c1dc875a9aa9b388932bc912762ae9ccecce49d373ba6c30522136c1355923563a304f9456728732939176c145427cee85103a8a4298843a4e7e8ab54fab1)
(br 140
(k 6 9 0xab2bc52d2157a744893d1ab2129a2067a90a255e5da941aaa59086aa95022ace214af311ec91e4558eaa31aa24c988a540b55f68744ad47d891918858a8d5529234544e90a3cc8736cc4e2b1)
(k 7 13 0x1216a8994d84c8c2a59eabc4854abb064c5c874f87cd145a50f15208a548442be46d9e85f3e47ca1490b542c8ce7993f153b823a877ea947e9324bd2779c54909fa2962ad54dac4079a366a8a90ac11e6a532556484c913e3ce9690a955e21c7ca433923626cab26642c95a83cc9f52abc47e82325394688f84ad67a89)))
(br 134
(k 7 9 0x5888a99e988657cccd7b391562c45187d5899e720b5234ce874f81f57ab15d8978b19c8b12ee8a650b1242793392f43ad592c1122548916083ece4438fac9589212c498a435749c5895c288ea77262608c9474e244a1d6ad5)
(br 140
(k 7 11 0x22643af43c90e21ce2b516a5e8876489f15d768519e04b9d69691ce57aa3121528856485725c52cf434a5ea35e88705299c2ba3d132113e2b90e715a85aa2a3ece44e62a7158bcc2acaf648bb5292f25f1310218f534bce2a35e962fd054b255e4844c50e715a88a94af3262872624bb2562d5)
(k 7 9 0x9913244daac91aab10673f499588853f49952aec3546aa2a995185710ef3529152728a95c799dc79a728758b04428b1608528c942c6df210f1b3cd2f8aaf413eab6084fa1d135e85190f395a821d6a429ab1b0c15ac85922a4a5324bd1e60aef390ad67a89)))))))))
(br 132
(br 86
(br 103
(br 134
(k 6 7 0x4a51724e99d34348f646cec398b5498f6126735d9213043d992a14dcbc508a723ca3608979c489b0521398a2cbc50c75371b)
(br 170
(k 6 9 0x1351648888d4d6374b27699a6a24e732d6224d5278dc4c9393e5a9664ac1ec8f2763a8c49d824ed3749e22f71374ece6bf)
(br 140
(k 5 7 0x1212baa118e5e966912d450852a868315049a6cc224d425052335)
(k 7 11 0x2cd2b1471f14a2fe82285418a96411ec1a29456491f0ee4bc4cbfa0af44b8c918e47a34e65144b9063fa84a2a354a4bd375ac842c91b3057a0f260922bd0e721a291b07347b04545414794159a466a0995991f215a82c9e45e8792c966910b2c11123cc854b3d08ba5ec1a28f38a8a0984a106151b054a4bc8f0f760aac51a42979eec74d91f23efd3cc9098216ab34c8b3a0cbce749))))
(br 85
(br 82
(k 7 10 0x5245932cbd23e286c72c8a0c7d7b3d44c23d7a50d1f63a8c1bc7b48a543f8c13791a0c22cca5273d8c72cc47af45553d88964ae32e3af70f250a32464a1d268207b1ce86c7142c14683cd0cb32863b21)
(br 72
(k 6 10 0x9388b535044ec86a3f454d4ca429174aa5ca0aaa25ca33dc8fac68a17487942f728cb19ab042b8a9ca51d4d5ee4a84293b55535329fd62b3)
(k 7 11 0x2849511a446a612a3ca2743a0a2486879aa865c5d2a970592f6225052a50e271522645dee27d2ab30ea4483b98e5dd0c8fc5d1a287412868ba36262344f94246c5deec11ee254859398e059889e47126a1e4ea4292a612c52e2829544cb18a94709563cec63c6d661fc3d962710c238a34538ae2849d9ec8d7ba15829b)))
(br 121
(br 99
(k 6 8 0x14a5052a22d4622d63551128a92f255213d92152a3c60a2a32c8b52873122296428f2bcf743097a289ea332129245ac54a28c45ac62a7d)
(k 7 11 0x97454c109724ca5659826483f936c11825e9622e89365a5e6e651263053e3054e2852e12e4fcdd2f12e4454b3d3c8a54a43043ca968745908a522b61283554a9cc538b53053e4f52630490a948ac64fa4654212b1529451b06ab1b0958a857a256a12e52a457a25d928f))
(br 139
(k 7 12 0xa54545995e1e54b3d14a8a8b3166a59e84bcbccb0af8a8952c4cb52a4e6e6512650ca13d888af4c9126cb4b911079a1942bb12a57b2d4a4445fa862a3248d1ec2869647ca195a7d822644a9bc4c9ec9f599cc4a8bb9088896290a944fb045793eb39ec6c0bf4fa84b13d8c92c4bb0bb49992cb4b8c90e250a7c44d0a48ac5664bc4f91aa10bea6a92b18a8c9122b12528da7d830d)
(br 79
(k 7 10 0xa514a59849e87293d895bdcbf609cc529661e4f626c7b28d828f08f14b939ccf62c536222a5306560c193c359629aa510a39acc77182a70f64494a60c9e37531362f47d26d278d87b97c8dc9c305ee9b4785992f45163151668a9829b8692714b64bdc4aa5ca517a50ca14357f1517e7bacca5a56435432e92b5fb04e72f)
(k 7 11 0x97324bd2ea2f62a28abd254a59eca51b1ee5f8c9122bd4bc345d935255921eec12457a8f17a4c9924593d526764d40e64daf62b6114b49a0852cee32c71ee938cb2fd123f45f9eecb4b94332c11c8f30a542c97af72c54a11e890739aa8a2ee1a970b22c4955d9114657aa508f29d2a5ea32284b186c565e93))))))
(br 134
(br 96
(k 7 10 0xb524442a4f0f0a129cca5ab240ca5aa1d932f21e5d8a11765aa9d93170a72859225e7d5db3c26cda49d291ee89a6d0a0ca8726ca1649764a48f93593a37530cb7ba3f3b13d44e6a94d0c42c5d22ab09b2fd1a1ee4397ea142850a1c97a6d6a9f)
(br 101
(k 7 10 0x8baec579361f48545d7e9f13e8eaac38843a5e755084ba5e8ba7c4baac9d89ea1e5e27c878bacd2ac910e4d898a6c43a85260e2c955ad44bc5dc5e2a1c56a1667ca9ac911b47d279dd54978af8baed2a2ec9f232911222bef98ea1d0ab1)
(k 7 10 0x5ea445ac7433cca534cf3a8ab21d2a12233d42751565da559225457a04915e850a4c508e29f2bc5593e9b0cf5092f33ce2875a85a99f5547546136284b333e3a2c61eb507ca7c43a6c8bace1ebd12a4d8b326d7a1372f0e6ab33d4227c9158aed0b1b)))
(br 80
(br 140
(k 7 12 0x10a4bd762966e2ed1e21452aed56fd04fd34879784ba4e9321e7613ea52bd378b893cec4fc5d56cb0a505350337529e4648a540a557612667d044dd214bc875299e815a91529aa54dd620852964ebb262c955bcc4a84dcd56249d355583e9934d21e5e1769314eab2aa64a1e762bc504b18a897d354ab50f62c62a4bd4abb79893aec43ad59f1b)
(br 170
(k 7 11 0x93b0493b2c329371b1767e8b524eb12fd96930f72fd82132952c4fd32cc1a9a7c4a97615e52aed32518f7226bb7e857a54b113b8da1cacc9c43bdd963dc32a1c20693bdd2244d1b49d0e7507f7b90ea560aac2fe4e8faae16a60a1c4d53229c8760c4c5996aa38db3c2651b5d96a16b59438b50f64c4ca4547b3baed2a46cb5518a6a6e55c9c8acac95c6d62f3)
(br 152
(br 121
(k 5 10 0x192af0ca21d0a264a321e2a4bc8752b0426c8a8c62ca6a65978a59092f4aaec4555645636b1)
(k 7 13 0x5fb045d97e85256a50c92ed322565dca4c9609fa6516a4dd767e8c921c7b04d979ee5f96a52a7d8221c2fd769332596730cf27d6a21c4694acf0a57ba7d824851325624d372f5da3c1947ba145d92195a95823247b94a4acad96ab09f2c62e6794125f37c68a2a6a650ca42a6d9229c4c8b514a39a9ebe9f0a7afaac9aa824d696cf07353c5e571b))
(br 85
(k 6 8 0x7c94b1314af30858e92779a56cb0ca428f727cea25687a26854d85190f3ccf9329d50e1951321d4ac1)
(k 7 13 0xca3b936bb28cfd19e42a2a528f25192f28d6a24e95c5562f315e4fb2c10f2f12643cec5da5717658bf0a58baedfa45c4ae2e9f60d145a9762fdfa1cca533c9f21e876085883ea5d7622a7d5fa4c8710a19d4a9f6586794abb2c44f9274399eb579cdc1371d4ac43b2c49e5e5186327d0ef35a887a1ccf27d8225e9327cf333d768f)))))
(br 140
(br 121
(k 7 10 0x29c1ed5695044b2c2bd0248a558e4bd2129c7d0aad854d40a5576a510a9783ea05464ec6397c4288f7ea4459cd29794d3da052abd112478a711e891678aa55021571523647b3ce2b50cb26ce20e31529cfa07da687b19c9746eaa812aa98aacaa94a7eb1d2ab1)
(br 101
(k 6 8 0xcab30975592f2a71759a54328c718e7b45431e768bacd2ab1059b250e45489498909cd1d166c955ad44a96247556254b121e764b447a4e5e13eb3257372ae2ea5)
(k 7 11 0xbd136b307527d6a5ea3c2f656c70811c56a588912c57a13149a5535558bd16a4ab24bb1562c54e136c9192b343a16760bd4794ebb14d4f9365388559b265e29421d0238ad4a367c6c21566588895e8914ec22ebb598bb5598eb14a840af4bb2c45d962a70bb40962244ca44acc4892b6388122e7b5da554afd)))
(br 74
(br 152
(br 121
(k 5 7 0xc248b1c7e932bb08d9ed56c911e63a7622f3731cbebd0658d82fa4d1755864d34993f58eb1)
(k 7 11 0x13e195371263da3d761767b11e63a969bacd929916a559172be8baae560f92cd3221d1eb54f85aa6427ca716b174c9549baf5760715a9ccbb043cbd662ccbb2acf6990ab4888758a15931b0af4f8c94385da9445d66c939895cec5acbd1e6389127c43a4e4ee5a49d26244878bb2556cb10e2c4bb4985897a5dc6d3e2f4b127c89aed56fd))
(k 7 10 0x5ea445d838acd92991220ca9122e815d8ab31d62fd16a5d93e2ac9f2c6aa22eb14889bac44b9f2ab23e10a871ce2eb364b2c5e97618eab6485ac3d1231c8bcad0f1177eaed4a5540e2b54f842a1e762c4b58bc3c4bd17399175d86745c8742b25671b11b49d92588bd4488baac59e828baf490a2eb14b8bd22ebb2445dc8463ac54af3))
(br 68
(br 152
(k 6 10 0x53bcc53b3c9f22646aac49d2f798afa8eab8990e5f94727d66bd1e624426642f3638799ac875e84bdfa912369f59a9428d9e21d8223647a4ccf19660aae56b5)
(k 7 10 0x799568d1324f95685059b04ca23c3991e8dacc43c9f3cd3648aad0abd055c3c9124288bcd8e5e92f10f1127c88d1c4ee228dc3d66a519e33c8760847a4c60aaccf9588510aab23c55b042ad1742c6e1e1366b15e538a721d574308d3989bc84878194193a3de6b5))
(k 7 8 0x1e629d9ec11e6b11825e89b31c6558d141f2b1166bd8d8b117e4daf68a851320db1b1e6c758859de69b2fd7b1518246d6631d9623c5d9e71b31e7a3048d91e63b2e562cc889e6bd12f9b8cf27e36bb10e1ee59679371cde6c131d36a5)))))))
(br 137
(br 103
(br 86
(br 72
(k 6 9 0x4951b166354ba8e945355610b220d562212e53974a88d52acb3a0a564b0326a5e8f22f5464942ae2f195052afd0b20f7290b68f5e91d2ac9a8a14465251d454cd3f0af4b929ed66f7)
(br 82
(k 5 8 0x2ec428fec12828e8c117a4ad064a2f623630fb5dc843f62e2adeeb3)
(k 7 12 0xa1c75110b325ca93dc94978a13da3a4752f3dcfda4925a087b2a41ed1ebd88d151b2922c9114550359b544bd763554312f2f3d87b60869474998a18e91b9d9eea228a25eaa7514311345b489d25eaa7b88c34928d58a92590a3613a479dca71924ea5dfa07b9792f8aa4297192a72468891197c9e1a252a3a767b47460bf49d87b9e87b4768b11355ee9b)))
(br 134
(k 6 8 0x2845e96b1116ad52764ecfa28c7b4db044d89b5488726d422a426daaa15f850c6d6b1d14246c50a3cc14daec53a4e4844dc9e4a0f95a8f93ea9c8d9355554593a6d82c9)
(br 80
(br 106
(k 6 10 0x2da98aaa83474a507d4187d9592b1dc81c9492be52207b2cbdd36c123207dc95193aa1c3d91540df63e94a67a3a3ab30752d8a3258f63ec7c9ed1d439273dd36bf)
(k 7 9 0x9b454bf2d4296529914a8a891296521f5f222af94a65ec10f74d8649950e528bf04da1df2c14e8893dcf90f64daed1e504a729e44be410af960bdc939ee9b1eea555c94608b38e8b36483e582914741950e3eb254e283250bb92be64f1b))
(br 74
(k 6 13 0xbb3253329176648914e82a3478cbec4652d48af4c92ed1e2ecc955c9429d925d85a952c909964a9df62f4bb32464977317cc6c0f69d4897e11e8da457a5dbf440e8e484834ad7ed5)
(br 68
(k 7 13 0x3ac44f913a55c9447af455b044d8bd4887ccc5250b392a453a444f90f92f6227e9833125e2f5f22a4bd30454a3e8325a2860a45561faa72d4bf1f281acdab4706aafcc13e8c14785abe6632b02764ac15383990a8f46d66282fd3e47ea6d56c9)
(k 7 10 0x17a992a45e8bd4c8b32f53a3e4f754a6c5d97a3e54e1956691055a147caa536c90a38bd7ba3e4a29e3646c5f8a35985e96b4747bde22122bd0b332a7459a95fa2a4a514747ad5ab1922230662244bf3251d18264be64a11e51af42ecc947aa47cb0427566608c128d7b31a2927192b312b60992a78d8f728c3f662a718251afc4c53a1f3314cacdaa7d))))))
(br 85
(br 72
(br 104
(k 5 6 0x2b4309463e4975dbf42344b90f417e849d432512e53cd5f2c1)
(br 96
(k 7 10 0x29cf903a97a29c8736c96823f53d495aa890f746df2969033de520637eb56622146d35449e9e95936f992a849482cd562215c4b8f73fac64aad047bde765152515f8dcd4a214287162a7a183dd2c53c9e2e26c8f25288a7a93a9dab0d)
(k 7 10 0x294f9929faa12367ea541654a4bab43888c9c56628251e628cbf43d8857cc451223ca0cb51b25a8cbf52a1ee8f25c23e7e3dd665756af429e361125e9f3254653d7e824e6d86a9c0db2753a244366224f254c5f2a10f798935495314f5277ca55aac9)))
(br 82
(k 6 10 0x68c44c10d188982495fb4111e23d7a11ea160cad1d24a465fa465aa3dca729e4da1c53b45830f07ec5caf2364c982a7508a73f52abb1ee538bb282c1b18a73dc2caee42141309fd66ad)
(br 87
(k 5 8 0x4ec47932f91425885092abb7cc9468c444347ca8592d521e1aaa16481dd1aa125576fd)
(br 77
(k 7 10 0x7c96a8f0f998b54c111b444a3bf57a5a9d414f3b7ca4a11ebd7e8f924a344a2551125092568d65830f086c4448d3186b556b1d11b8a8975e8f725d662c423ca25511aa089758d140ae8d7bd6582ad21a24293c34f99283e50a60a1c20582a78d82547990a4f0d24293be5aa29d470854394e4bc8dfac9)
(k 7 11 0x555253ba8460a226aacc28582d12367e8896a90d292a0ab2890b09d4f92c2d520a841d5422cb45830f046566715ac7442850a163609d53c34a0a247c955494f93a8f942a85820654e90aa17e8a710d608b51b49d98a24459522253a4653142a84449f23689fa7482274851ee6d98a55aac9)))))
(br 139
(br 106
(k 6 10 0x43b04989f2324f911250a956a0fb2b296514abcf4fac912249d928760a9c64abc90a3a569212bc4f516a59f68764acc3dcf61f45147d3da84ea3e531958f72ce3a3dc90acd5abf)
(k 7 11 0x449a2a5092a85f2c107b7bab453843be54225d5a25d7a18259ab47ca854afd2566485dbf5423f4c168a04888c90f7279285ec942c4569ee4ac112256c45ee49c49582913248ca42ad7d8a72fc5797e2b5667317e59a148e95a2b5923da5dfa9d15a5d99223ab314aad0ad3db05ee17b250a56885da9542c17cca460976304b32a25da455a097244f6ad5e8538a743b05930d))
(br 67
(br 151
(k 7 11 0x2cc2d5aa9b16a26cd15e8d540d66fb0d5869293e4d5509a25e8aaa329692ebd59a441370d2366a8d586a856a26458942d55fc7412543582305aab11f286ad4355f2a94d8b0be4fd26493b548da0693b054e1aa8dbe49e93d8d9aafd13342952fb129434d57dc0d66c9)
(br 145
(k 6 9 0xf9274a31f23e64a43c0e693d0d4ec986b044e894accd17ba1b111a2294a1398a134428da24daf4bf1428cb253afd)
(br 106
(k 7 11 0x50abc23755474529127cc3c44b254e55450a631d32536b526250a1a40eaa648fd0da39d5486a443de969f8acc6d2db78651f67ac943d4ec112124303a384dc363a4353d4661e28f3d12c879314967e24aa999bed92b31038ea1e4848cc3e8ebf)
(k 7 10 0x155474c9274488f964a3c7c93213242ad5363249b4f5663254f1b14e7b90316a58bde8e21abf2d63b110b10ea42acd922bc8f1f647a6c8dacd7afd0a73e8f9508918689b7b9291fa5fa34b108f52d552864af9a38a13450d878162652764a5aa1a9b29d92c1))))
(br 145
(k 7 12 0x17b0d162244ad1eea35ec940fa6895aa37b8bd86c445185fac456af68afd14e1d4994d853a4e7ba6d7ed509b2ccbf2bc579662623ea857ed50ee5e83bb04bd4d8d55f89d3555efda38912b488a6c4dafc6aabe4e2f51d21aad0a12b5fac94b8c915abd17a28582648a556ca45e95a4d8bd598c92b52e9d0b10753ea84ad5fb55ee7b)
(k 6 11 0x8f5142068aa6cbb478fba2af481ca42cd0d5d8995f99c2b57a21abd648a12b5765fc9c2557a8e95a5d85ea6c8690d3eab59297))))))
(br 87
(br 121
(br 136
(k 6 8 0xbd29453996b103d946bd4d8b14c53d659f45e843a8b3d5a898a1d3d09f529459ec8596890b24f57a31c23e4ebd5184696b3b0b518e4f9e68b3d17663c9642ad)
(br 135
(k 7 12 0x14a7d2242f4d5a0922ad2367d8b550a1c26cfa2d4c749d1249c8d9aab514abb508a94747d8f72722abb18e18e7b296ba8a8c7939767956c848c9254d9151ab2724a8a94abb50ac40c7909ccbb9e85da9632053559f6c724a52aee4e95)
(k 7 11 0x254ad28b2109d236b193c944484e9f59646d215085dc6d2b3109521cb1998c79085092a2b4953484ac6cc73ed349da52484b1a6a964e1942753e58a5490921a6a9663192424855a4642557a4955b410a594a84949254658f2118eb19392512abd2c427c2ba64b15da866315112324a52b67a15abd51821cd2285ab1922a29abb8dcc52a0c78acc51914a6aa2aa111b988d512f3b8ca5562fd)))
(br 126
(br 139
(k 6 9 0xb113948a228917ea11465fab42fd3a568bf272a35e89d1f562d12325688cac4bf509a31d0c9192ad3467a4644f5f26aa448ca847cb452a28432d2b1912a4b8a15db45633b)
(k 7 9 0x32e3e254b17d85dd5e369f23a3461e4544aaee36ab1921771b43c87aad2a2362ee3295344355424aaad622730f27b1b43cec27e6218e6ace51551898a548aa843e92b191314a8fad1588a12b5111ab3113631cf665c757e1a2569927325c13ead88d1448868962cb4fcc67b23))
(br 125
(k 7 11 0x47d1b44422acb9bcc48c90d17f192c28c88f25c7b86c855a15b0f888c93e4b14643d86d2cd92273278cb2c464d187c450f3b1a23446884aaec5dac6631b0c99d9212c4bf98c95321a29f0935a9a339518284d1a2c7c4f84e9ed6339095338b13baec5144ec953ec9659151a2a34852714a28b218aa4c9391548539a29ed5b17)
(br 134
(br 139
(k 7 11 0x5dafc0655e9625ace6961662cc895ace51d8da8c9d8f61e6365dab45689f21d422454b09750ac5924ec7b5fb544a9625089f5684acc44a9848115a912622d5f22548d8aac67215a9117ea11f2b18e8989e4489428724e49d33989f2b1648c911a4549f4aac576cb)
(br 145
(k 7 10 0x2cc58afc8da4e4f9278ea8c4da3623a93c6d3e1115ec9c5eb1cf6ad12a14f439d87d254ad8d88eaab1b4d8569671b2369b4f8ad24ec911a3253648b1cf61e4912c4a125556d5050a1c9764849666874884f45456a7a5fa4297a283092e9f0b54950e4bb26628e8c91934d16b111562853ed51aa254998ae794fab64ecb)
(k 7 11 0x11e658c99889b8ec6c354ad28ca6a52cb938166632f4bb98d5c3d913278d91b0956a889519972755d4c2c4bf888bf4855a4647ca6cad254bf6a83d9f2d5878908f94aa3c5887c9e5364ab5444ab6362424aa3c5092ad532d5608d448f659850a25f31b444598a69b49793b2c4654e3d9f2598a91ecf9142b3878a10958c97e6d17e65a5cf993b550f3b)))
(br 139
(k 7 11 0xbf22414b2d98b44989316893b166509774b928a14c4a592558b46369913d0d725a58d1285564e458cc636a327a5f92a3247721ebf50b549e84854a64963253e92a475255086b28a8d947475399b9f4a29258ea85a2192559ab2d48d332725dc6e62cb)
(k 6 8 0x4942ae4a2ada31b29246c8eb2da2284b192c8c919230d54dc6e624ed2546c5164a2d4a598c8d1213e9dc9458a631b13a554ea528a31eccb3ec8da31109eb46224f5ab0f))))))
(br 82
(br 142
(br 104
(k 5 8 0x7ca06b114390a3623e4e2c4479ae1e2c5f250c1ce86ab1e66b11e65a1c56ac606c7)
(br 86
(k 6 9 0x1371164d9569bb1c232a4b1dfaa32366a8592cc7b0f645bcd8eb1026d9eb3122c7228a14655119631e764dccb2cd5667c44b2f721e0ab1ed8f432ce0629c55916c7252559aa2c47963c0e9321)
(k 7 12 0x17658c3c88bdc2ecf759bf4126d51aa42bcc4e8fd639aa10f0392b2d620cef3121205e6a732d76030a1e0640def411ef1110e3f6768bac4888b10c74dcbdfa7b91b0854399e48532c781cc4204a3102f72765dac5fb19599f419f0397a42206cb7b91b32ca4a5e90bcc8c82bc8487819eed55a89494f3da6303081525e6fd1e7215d82ee6e8dbccfd1022328543b2c818fd40c9f65b5562a1)))
(br 152
(br 129
(br 104
(k 5 7 0x196b112a9790ebd09729e465590ec10f65e88714246c85820a792b1d62f3)
(k 7 11 0xc12ec4cacc4f9e6cb0f38d94588891b0460bce433d0cf3cc63608b148cf365cac498c12f5065d8bd4f821e369bb04bd2c5e69b0ca5586790e658d8bb08f43a7c4397658bcd362528dcbcf72c48dc8656a1196485e60bb4db2c6385d962652ad36f3928bd0a78daec49956104b179b1dfa20cf30ce53aed32951fa65821d6621d7b1148832d56c7958cf0f2bd4f88d2f5e689))
(br 126
(k 7 12 0x1e695b04b32ec27d665ea24285364be560871cd4e50b04bd1622ac874ab1de62541ed2a53acc4acdd771b05092a9b2253e46c9bcbd764bc51d2f4d91497a1de63cd470a1afcbe571512a21c798f34ab1d622e29f598792243c922955e8952c439cbd7719)
(br 136
(k 7 11 0x3cc79a9c8d9eeb31aa4e89b4ac49d1b4dbcd8227d661e69b5e93d4bd371671b5d9f47c9e61ee7ca0d6a27c8aaba873e43e5224fbdd6613e8723696be4f35ea243e4a3146831469f5e841a7d82588419369f7b8c724e27d7a63a8c872c5e6d1)
(k 7 10 0xbb9292b2ee362369f2ed9627c9589f50ad5aaf925a27460ca45ab564e4ac5ebcc5083fa652abb8d8cb304284a760bcc9b87312a50d3e36bb9089792f42c6c488852c53e27d175db2c49e9a46d0a5d8c758bcc5190e1429f598f358b56322c4b098226e4a21dab47047a6e4a4858251daacf0bbb098292895d66366ac5c5192a5890e90bce2afb))))
(br 147
(br 140
(k 6 8 0x1773d18e5dc845d98eb10fa43883518aaa049d31d631104fa6d7a56996f716229aad948bb2b42c69af38d8cb091484f629d62f3638c708750ad429c9716a65a1de64fac5aafb)
(br 136
(k 7 10 0xcf95b04bb1e695b2c33d825d97a10e67b042750e79ac4b29b1e621ca3bdd7a89083228795e89bbdcb20f29f31c519eebd09f9096251d3b2adee5992ab423d0e2b49f7b89f518235e66b13e79a8c35879cdd363cd56870d64d93ef76084968e8727cf3146ad09d43ac59621d2b1570f2b4518d658bcd8ed1)
(br 138
(k 6 9 0xa4c8434652525aa196162a16ad2460962d18b858a852924b2179bec0ab27d42c10ab50aee4a4bc4798f2514697b05a2f9)
(k 7 13 0xb10a6ab44f946c168ca45a8cb265255d8a13458256c849e85da864a4945190ec168be4137552ed42254f7568ad3cda2285490cf8dd064a04fa6e521b556c11825ab553d0f360b44639561e6839e823556c10fa234e63db1c6a98eb113ea298e25c9f6a95679a4ab460976979e615aab67c9643030688d19ebce524f4d10f363ab4595a2c1356422ac6ad1d17058d358e5dbce4b0f))))
(br 140
(k 7 11 0x1154e43c6cb10c72ee4221ca731d630f054a54ce1e4b14b8d508b4a962f363863bcc31de6d543863bcc63b546aac61e3cccb354479e66598e20daa879682c5e6c790bec292ad6397a21eb34383cc914baf41cd2287acc15b4130b1cb38cf5987b50aed2a102bb14b25d2a56b1d62fd)
(br 136
(br 104
(k 6 10 0x4b94ec121e569e6c704a4f61ed8303419e62aac10f91ed1ec787a1c639063044788f26cf6c7878aaa5c4b994659cc8f31d5af708b56996b1)
(k 7 11 0x43a0c47c3cf310f43af4489433ee1e79b1c20c3d9ab0f43acc798bb9084b90e9b29e06162cb28e9b7b8f92a4bd10eb344c94979aa31e82468354c797a6e590fd4b91f55af4164e6658595d89726c4dd1cab63c84f246cd51163db1d621152109726c3da3cab60955659642284db3c6aaac7b2c88b23c7923642c71265582bd54f62aa9b97af5eead))
(br 135
(k 6 9 0x3550e4acf4d110e284d1354798812edfa1e5ab3d4a856b5468b05ef290c12ecc7798f3354899e859a8629c8b7994355b1c53aed5a46c53bcc43b05a321)
(k 7 11 0x589e65dc947983394e955dcf4354c1345210a123696a9d8259896a36a15dc95f2087508c12ecb318259976a17cc95fb171624392534468cf6523cc9b956c10cf959e6d51e66a9133d0ab639e64dcab5dc947992b12e6394ef360b4425297236a714eab6081e6979b994ab5d8bb2cd9e3cc59b3c7b1363dd1c1ed66ab63ab64303)))))))
(br 142
(br 77
(br 134
(br 103
(k 6 9 0x1421d552a313b5f88548d53111212fd42d525e518d548e424e5254bc97cedeead13a0bb38c45213255218e27ac73cc445d8f321568b32ed431b)
(k 7 11 0x2ccf93a856c0cd5948f916698c0c5a96250a6216aa9215f31b43cbc195621633729cc73dc5897e32deef94988516acb163250715ac4459a62d543ceca98659aab1196889ab2115a5a996f79d93d484569aab18daac6590a0eb21568b51315aa1490ab6362fc4e89732ac64a0f2ad0ab14633a1ccab10e22b471539554866e93ad62217e31d273dcec2fcf6750c93c927588752846392e7990aadab23))
(br 129
(k 7 11 0x9d2c42a4bf2c64613ab1988c73dd67251119784f9e451e2a8f156b39082aa7b63c8c48d56b37b915125559ab1f156b358ab47b97e1aa43962f31626a90e35566356472fa48589ec871eeb31ef239284a5332f3cc43c6c5fbf44beae2adef2598a84988558ab56b1cb1132bf918992c458ab62ad1)
(k 7 11 0x4bd1b12f4cb44928bf2748aac5a213d4c636bb232b516a8aac5e619ead4c49289d2d63247ca2acc3a87b5599f5556c8def11119346220ad2658f2392a3622ab579c3c4e8d558855a744eac64a0cf598cf5fa74b18c8bf176454fa494974eac5a21aab12cc58aec4fa5627e5e274d591afd4231ca322a4e8b355ac49196648cb367bdd5afd)))
(br 67
(br 104
(k 6 9 0x24e7ea069d12779a0613247c0d5215443d0379996651fa7d58b1c45493a1f3b18f034c8a1275fa49d1540c81a8596bf)
(br 80
(k 7 11 0xf965ac43ce92264cb46df240d0d67ad440d0d65897c0daa1aa42c363643cf740e4ab31aa3556250d1b5a9dc6a84bb5440cf932b2d620fda4a1a8521a33e06d524a8d8f740d967e95d214fd19f036a995663cc35b542145999ed586c6c59b2d6b4f12797a1e7b8429aab37ec64928819949d56dfa4cc93cecfd277036a893c34fd26291c0d96bf)
(br 134
(k 7 10 0x4edaac910a6a8466773f147232768db3ce2b5075214d554832a32850fa32b556235455a145393e5188f559c56ab309daa4f60979dac5aabf13a27b39166a327451a14715a8a322292a469d13a28ce2b506d9f966d5119388ca5448d4649a1eea324c919fa1562cb)
(k 6 11 0x429aa32acc54afc3541b67e31df222ac71fad598b2d622c422a99639aa0a332ac64b4f16254cf566204494cb4cb1ca91327e9969d3557e7d0cf5a9960b588acccb7b89d10a1667d6aac5fb19))))
(br 88
(k 6 9 0x1233e53146448dab0d1aac9063be46acc4fa1dd190eed50ab919f26586b2c18e853e91b07f42aaccab30b28690d6387721e8187b2a28caae1ac7918559770d4b91925c639ec214653faad66ad)
(k 7 12 0xab868ab33e065dab4538d1558c9265666b1a219286a9c7cb44496068685d7e8cf26286a7d0aa15d8c71ec19693868f297206284a95db3d5a324465429f1fa284ad81b3c4f519679ad672f12e1570d6389f33d66a30d5508498d555a9d8e0cb253249f27a56e32cf0a7c9606ab5983daac4995613b86a4cd527692a2eab4bb2c55acc558ab59b3d5af7))))
(br 77
(br 152
(br 134
(br 100
(k 6 9 0x49d330ab2ecca2ac9f21d6b1b11a4e92a5d895558951c56acb13a2a8cf0b192c8d2f3286792f43c94fa10f3b48d2f5ab043e91a998539cc978879dce636122b12d491aae4ed5)
(k 7 12 0x2f45ea4c16325163118192544491b564eab222998cf938c135455b2e4616a60a1ccf2f65e2c417e852d646c124ed50bd2d64f1116a3050e4a8d558c6ee29f17a2bf1b5593346d9e2f4b1162d514e3547119d0eb59d8b12f45ec544687d58b542f51e46d3b43823d0e714fad65f390b1162672f65e12b292f49497b2f4f8bd3059ebb))
(br 136
(k 7 12 0x2c4bd2d42ccbf4e9620b127e068a89f48e5b255e8872ad6a7107c9aaab4e9252ac85234438f755b558220d6a4bc5aa1c4fafd7a890cf10ed56087993a329aa6d3e5623cc731621950f1b1468f5e9f44693a275625e879a764a264b111258af62a1ee9f13ebf0994faec4faf50ad1)
(br 129
(br 121
(k 5 7 0x2544c93e2ab5955b048aa424aaecbd0652ac4ba469d92a2ab1)
(k 7 12 0x1631f12a58c6c32cfd13e1eccb64c963e27cc98daac45582455fa2428ab2cfd55d1c63956478ab608790ab5398e952c49c88d64a1e373b0c95885d96b1b2373b4a5262d4951424aca53e2c49f3250e08f4fc957a494929ec3249327e6e63c849a8c92ed2a5ac6c5d8339532ba853f154ccbc609292ad961929505aa6593218d8b10955597a265629117a9f12a97962c99285899c5597a58a442ba7dfb23))
(k 7 13 0xab33c611565997a4a9cc831825e86158a7c55a5f2b17af317a6792a0fa9f58aec0bb2d5264397b2f33e362544a946bd2c5e6324bf13e3250eb52724bcf393ac5aa13e558999c4639a57a21cf32ad62950b25081a52b3925d62d57ec642ac55cae8e1771b678bd0d5a3ac5e617a6d12b46d3e5da646097af39789b88f162d5a3a7c6091b4957a27d1b17ed550b3c6097a58bcdf715))))
(br 134
(br 103
(k 6 11 0x2d6c11aa5e8a160a7c5f8a35e8d51f5833912a3c91a46c446ab3b3d8f74457a11a349f582ad091c855a60b24bb079568ad6092125592ab13e5d897b0592f9)
(br 145
(k 6 11 0xab1625715694a7c588b1569921a450d153e24cb116a4a962c915a589829f6585887d90b25ab4d0d51aac1466aa5553d3e5931b0bd3053e2f592325f248cbc48a8a1ec24562571b6ab11)
(k 7 10 0x2fc5ea25150d5949625fb0464996144d56092a56456d14609f29158aac6586d8889ca1daa31ca72c46a97a58a1c8787b568b10aad564aae9a2c4d5122244c92430f288916aaad824951135487992ab092b251e8da1df33b0bd568b1305922ab4d455262c4c10b16a982c943850d3450963151aac14f8970d594b052227c608c15ace48888d2f58223d26bb08760b25f32f)))
(br 136
(k 7 10 0x5ea8c5eac460a4667bdca2875aa8f3484f74788727cf33e915958aabce3ed116a5881d6aa5ac8def190c133cad51c3d99e60d5676176959ac8f18223d7a297474ad9e4f9f5f228aab4bc47889b48ab555833b818bb2f44eac5e725)
(br 129
(k 7 9 0x123305490c19e93d4a9eead0cb2ec7bb04bfaaa8446e46a292ad11236a8c10fb235686acec3ec8c5d9235a982f39e856d14659e69568c8454d3b558b10fb90ced2f19225d622c57a5dbce9a10f3b4bd8325)
(k 7 11 0x354949aaf311b97850afcb50f24b8dab16a8bb2f4b516ad579d3468a3217e58c65aa8d8b130521929262d4bd304a2c84b17984fb048da5ed1050cbd3e2848f1aafba3893142cf5dc95f3150ad4f4abb4582929532f45aa25232422ad631525213ad190b05e70f)))))
(br 134
(k 7 12 0x9894e15c25652989b556d51aa1ee5e256761ab3b2556206d6aa5556c70929e51951af413e954289f13f2f47aec1ee6f6487dc5d622c49db550e1126d4f82c4ca9e9126d5587b21c9f146355eeab50b041829f5d8a31173ba4c8ba7c3292a875889e9118c9b556cb14628c60a9c5e962978b89748d2f12ab1354f627665bdc5ea8c2ed2e91ac5261aa1ed627b95d56ad)
(br 136
(k 5 8 0x8918e5d9824486d65c945d9622c5971905ebdeaa17b3f17a55b047bb3e4aad)
(k 7 12 0x5eb452527a1424ea7cb13564ac1182274b1928b16acc4254d598842a8cbb305a22acd51761f582a71825da8429ca3285825d8c155b464af90bd3067a2ecc15092f3dc33d073d5686d25cc1688ab0952c662f31833b15a1b52a9eb3c2c55614155a559e159559634179c7e4b03182344d57c9172ae4b0f11b10af32729799656d544bd3b9fc95f719)))))))))))
(br 93
(br 125
(br 127
(br 141
(br 99
(k 6 9 0xa726c569214dccc5589522a335f2d14c858a42aabe55a1154cac5968309094aad16252a54fe295192e4d12b516454a553bcc2e42c55b5516319163318a86715a6f5288d245f2a3)
(br 83
(k 7 10 0x22ab90bd6089544e2a9091328c609224d53938d55f2ad04c87956c854b3d10a528a54a8718a8c11e6a59091328df3310815e8a220c732724854d47931254924c4e2f312a66a14da25f4d0ab3ce42852b54b19)
(k 7 12 0xad34438cc414666cd62a534712f4c998896d354a3359f190c91428d26662254a12b54a15252a54a1126ad67c84195424d52156850cc5a2f90f94c4e24f53113f1909598be69a1f238cc4a589fa6c65464549eca45062b19b982969b19b18d114b3d13668cc452a2a4546d2969b1979c9c9aa5290972273154d5a23e451aa679a548aac479a9e68c866212a56a94a9b3e7b17)))
(br 121
(br 138
(k 7 12 0x89a429b22e12f3349d369506799831aaf2753c4b53366d84ca0ce4bccd274d890962a799490a2693a6e62a1252137499394918f4f1026687158d86661825b09b8988b589c662b924e2aa719493f90ab4a5963a389f51c56d04a0d364f19)
(k 7 9 0x9ec9d1314a14a959e852cf55a09f3e99a9711a4fb05a22849ea542bc8b9eab42c52ed10952b4236cad14bcfe272122e0a5aba5e5e12a50a9438c4c5354b2f9688516a2f52b4d16225485a5cc456850a7d2fa6a964f19))
(br 101
(k 6 10 0x1f217f314f6a71719e1434d52c6486820e9aa58cc9c63a6e09f2969b6393860a8e2f211534998e27c99a3839a64cf19e4f98c4a96266d4ca9a4e6e28cb0a63538b8a324c4fd364f15)
(br 96
(k 7 12 0x26296c5c96c4c52818ce68d1d4b6a1439a26a55094511aa5568a2c5d3344da321040a6cfa5691a4bc97c9c90a5f453287344c4f9362c55a19d2725d575fccd0b0d093a6f2124ebf3989704fd1d7e6723c5792e14268a64a5908ad58897264b15fd5e660ce4bccc5ccb45e957318984cd3e2054ab9093a6cc67d17aad1722b57a52499c353131d5c4ba2e99ce54715)
(k 7 11 0x465210990af498934bcce422668b58c544ccbf8a834d8e42cf1176897e45517589334f642f902c64e2e6670d29a55c64536c7174b8ad12219e670d7c89731c526c71717533cce2aa30a58c84a942f9172a53394e1725287d5ed244fe1b334b82c61b3309186a42f911990a955a25c4ba5296c4c4ba4e25cb590c35332f)))))
(br 102
(br 121
(br 138
(k 6 10 0xb311e8da6c1956612f3349c5892d40d1d372508124e820f246c6cc798a544fc67a3844d032d4cc58d4140c949fa2f31a98938ee8bcc636a112e8b941939311373367851e933349c36cc562b9)
(k 7 12 0x11a58ae663132929e86768c5c264a517a4994a652844de6a8d98c6c2c4710974092252962655992d49c99c2d0f46d362364989740d044dcc52a14a7305299e81a990f9b9dc22681a992d45d0f9b9944d8a52c4ef1b50c942c432563253e8ac995310c91954119e8d8dcf52a4dc4d9253bc6d42284992c5a321))
(br 103
(k 6 9 0x7332a5444d022ea841132ba864a99032a4d664d925509192d45a8e66526c368772e96aa147845e62b526ca14cc6c4c52a2945f91b4bc9ec5cca9559889a328da6d72fd)
(br 133
(k 6 9 0x485612949740c94c70812f64a24d7258c991365f8df2563a8c2666f639254654a1a3371a2c74c8810ee732e526cb)
(k 7 11 0x515372e43f4ef1b0fd3a8689dc975e86725d33130bd4788dcc4a53b92e2e64f192262e429531c1c6d465148aae51b5982654e529cc4b91eb3a9821542a52a668a648d9472724aa29728dd8cc60fd17ecb50865196a12bda3450d17e9973712b3462a7c8af59a3c32e2a2cd157eae4989f29e915162f968898a54a1162d13b8d157c6d2717))))
(br 137
(br 121
(br 92
(k 6 9 0x24f190cf7ecd493832a3495295fb3114a25ca560a3625ca587ca433c938c9419392755d474641628b468ea2c4db6198840b042b84bb0561469c65315)
(br 104
(k 4 8 0x5e932589573128ac11569712ecf)
(br 86
(k 6 10 0x33d154449391b9ac645893f4b8975999e16667d063655888a94cf39c9433ca5a29434fd5629e37210b32b8ee166678b32552e9109749abcba304a533ce729)
(br 80
(k 7 12 0x1154a43e94a12e67a445392e679f4a592929a789114e4b9214a4cea5b09943e929528a5988911f4cf2964a7722a2965254d47929534a51b98a6c8a99e126b328249c54cf48965454cf3e88dd945591a739884a692a399d4b19)
(br 74
(k 7 10 0x4842c62a4b99e529dca0a8e9b12da98cf8d8529572d46e22141abc6e4233c90a96533d15625a814a45ac6d6651c48d04b18a91b6787725c46e224f5026752c649f8a3c9d3f54d56948c91dc389932719246a9e3731)
(k 7 9 0x11b5ea6c529151633133ca54d8b52c458a44a559849acca399e2f4b198a6ce31928e679472949733e4a14a739886f14a6499c5e88f589325717a97598456325151b98af49298249662c92321a48d98a954e7d))))))
(br 103
(k 7 10 0x99a5e4fc793051e2349526492a842b51eb908a59a94cf472a653d357e847dde2217252c0c2e6f24b142568329c5729397a5c608b34bc52e4a97a642e54ac1968b1a9725173350ab4a9a219c8f5ccb5fb17)
(br 85
(k 7 11 0x45c858fd8ba5424b17509a245d2a990996888d50b0415b154788f6085f1b4c1938f910d47b062e1926d15af915ac15385323c56c2c928d19693d4d5fb174ba44569fa0fd8ca3cda3f52e0fe4591e752528d60ae414e3bc6ca7a64c1508a34a83f92ec15c839a17252372914353a160ff438bc855aa5)
(br 73
(k 7 12 0x23cad2f47c94a99157989f25c94a67071326622f5f22b54a7703ea84ad296522b45095a91868a55ca5c3e456c54ea455214952d1370d4c88f2b4ee4452f4bc2c28c8f9288f2e62251452d0e4204c95a7d2e52e7c94b2f21b2593847972b312d5ca95fb17)
(k 7 10 0x7c94b254842cd1e4c89952cb42e5662854525ab952bf4888a53a92d8b896d4c1667d3392f0d4c8b3142c10ce8ba94578ad30536304ad4b8af21a9b22aad47af44465a1436122aad479491f260c953112f211316095751e4b1586a64af0b)))))
(br 92
(br 147
(k 7 10 0xa58c94d8ab2c8abf45fb0411abf2c5fa2fd82ab0938c94d24cc186cbc7e98211a530c15f962ab15a27d8263a189f2c5463f45f96252d0d271712e6094a294c1878c143d1b7e89727ca0a629513ea3262a4ac62a0ea5292b31296a3a83151414aa96978a558d3632f3)
(br 152
(k 7 12 0x222d122268b2c8abcc23636fd22e4995612e63c55338594745d3ea322a8da3225ca38588db04a3b2ca326ef34f83cd831546c4ac459f4b04351599d1d3e3055614799b2c28e8d8ab0511678c78584991acb0b1c551ac18bafc51d3e858479471546d560e33346c22d8f157981fc8f8d91657c562eb114a254a58c825d9f11818d114a6729c589174f9b6372f)
(br 167
(br 103
(k 6 9 0x3cc4691544519798731fd5a2368b99c9765a5415a6598315093235fa25d971999865cb62ebf07f2b89f0fd446ae933389340d2f2f)
(k 7 12 0x29445e2a146c1197194454b0b11528ca39478ab04ea2945fc54b308ca5566cb12f39966c112ea3948609cc4ba8c94a6a254b18a922b38ba7c58a5e1672f3392f4a52e1665292a2559651cb4529671b2be2e930955f92e25d460738ba34a360aac3065225529888a5122c10c194a6b158b8256522566b175798ef3))
(k 7 10 0x10b14346d829f0732b4cb8a9434de22cf22af30fd1e6a78d8738b9030f3435849f99f5588867a6e1b2f08b98d2e4bd1725d2625d563452b25c959a3174fa8c19f2f888af0a4cb51ac112d398fdb1b3e2e147632bd2915a518ab2349f60caca392667cce2abf))))
(br 147
(br 121
(k 7 10 0xb112a589b637310ca4a61ec113246d2a909631524a8ca7e1625f13292c5d19988568a368c5d8258c5189f4a963310b1a3a83198aa442f4c13e942568a29f4a128aad9087d285622528ca5c9485f8dcc44c93150450d36362b653154aabc28652284954542c543179890f14292820a9c959e95b1790858d1d2f4a44fa5e58d3632a5)
(br 139
(k 7 10 0x4944a94658c5428d2a6884790e4a56be44091eb1a5c454b1c94f258946c11560998a8bf2c582aba187eb441a315a1a54ad49abc4c9821dc65658a332c90a652a0cb264c198a4b43237635092946455c855aa5)
(k 7 10 0x3994660c548a8a3528d160ca424a79488b12fc51a45830d0da28e2a28cb1608a352aac29aa32b4a58c8369f24654a93095284d11269b29663038d93112628a937cc6c5fb047ca3613650cc4f925d2660a461b2f)))
(br 152
(br 87
(k 7 10 0x21a8acdc22ab14866eab196196952c66f0b032c5521858652cc58a842848d33a549092a28495aba9e36f3092a3ccb4a97e182157574cafc3048fb1ac62a1662ae86c132e4214a4acf420cd12555649c843050623d26b18d84c8cb5291b50c8446d42b113d1674f8da55e717)
(br 77
(k 7 11 0x21b030fe0f24ad5cce23c713bc6c97896a97112362a65781cbe6e4cd03266979cd0d20658a3e8e9f01e52b114866e3048f999114365e2cd332a6999dc59b1e36cf14619d2f9b833a6497b04a3a8e1a4cd1e24a9917a52a66a363c2c97858c466e2c521464a3c566615c2948d3b9cc97a4258cdc1ceae97a9e36f3)
(k 7 10 0x8dbce4231cb15990b2168bc844bd178da433d13e4b8ee63d3d967d0f38591b97897cdc609e6ab1033ce5e1dd4f8bc6e420858bc6d62a10b26387e9948591ac72428d90b999cc235fb4f79820e2f1b2ac55a16c751829f170f2cf8d95c20c889e4ee7331d9615c859e67f29c85b1d3295)))
(k 6 8 0xd18daac8dbcc4955a5f85095b5790c2c798c1294b33ce7a0ab60a8460b447988d49ab64224d7f17)))))))
(br 95
(br 133
(br 85
(k 6 8 0xad304a303da6e1ee2f434c818d428d60abc4551a44d2a45c3ba554622225489a2e87155684b53713584a2b17a1a3582b9)
(br 76
(br 99
(k 6 10 0x4c49891d435314b55525b153ebfc598d19891d4c61a9b121968951f6624549287d8ad543dcb5a2cd)
(br 127
(k 6 9 0x2669b0fa899ec65a0c456aa525319699c6089ca5e678acdc434609f67222a7d97a5c3d65a131a3ccc436725ec57dc55944ca398d2e2b07)
(k 7 11 0x284b392892a863aaf1158e913929f41ec9792b343463a66a1212533a5e4ce0f3108ec1ccb31926af09765a5f090979899624aa992e636088a89b9698c2865a9383bd4cb37182a4a6290a2a11598a6ec11159b99c2b8328af4b8ac1d3645c92c4d1d297310f72128e0b383d2e63155789ca6333015e0f4b98c55eb0d)))
(br 79
(k 7 10 0x1091a2cd1376598229a3acce0e26707305eb0d08ba5d4612a3acc44de9a8bc54976589b25e0e18ca79d582b912e65850a15822551504da862b338389525c8aa6ecb17250b0451a2a12e26ccf1599c1ceaff)
(br 73
(br 131
(k 6 9 0x5cc4c869fe25f415cd8c1f49b2c6ff5096a18c17ebe7525644e876f1a217d2a408810be75658509945850268c54e3635ccb4434c77a8c74d8ad57915435fe29b1522e2c24f11ceb2d2763ac657333)
(k 7 11 0x3d4ff286b92bcb35692d4fd1565cdc1fe535727b21a7f94d455732f568a1434ff2bea6ae5463d450b34a69094b676b965a5c5c87a9724ecfab16589783ed35feb951b1c284cb2b4fa32d9a578cb0f68aab57317))
(k 7 12 0x972068b1424d9bc5089cbfcb94a892a845ca560e2bc89ae52e2558e204255eac72e69a1f44351aaf29687ae62e7b0cb434c77a8cb13b8387f569969508ac355a975c8973044552acb57886b04cb4d98c18d2e4950d4d8ff2bcf631c50bfc639ee5a2547c92e83a6c49431a153657a85963d47d1253e88d86a6c928a2a427d8687520e637fa8582c9)))))
(br 129
(br 127
(k 7 10 0x19c33b3c45a6f150cea30b15693227caaa6662162ad1a298931346aa998acbc4ba622855533caacc63a0aa99eaf334bc27cb133cde2afd09f93a6e05c942674fcde2a06751c9d9ecb0851eb2125e3d6af13098d5e6697c568225e0eb294c6af131579989997c5446a1327aa83188d2ba6c90a2a31a5c50915484757a8339d5729f2ae6ec1)
(br 103
(k 7 12 0x12711a49c1c46b0494a22811325698288c34408ad3061b090c94a9322822b93e2869f3ec1d4256856a84c186956f50a34a93213f07508a1143250a194c1d02cd13e234e2234932a288a5d5a25c9791daba4e9f65846a4e9f11a976089c89588a7c109839fc7d1dd261f52ead12e22a8d4fb0682b9)
(br 85
(k 4 6 0x28cad30457cafd0d5a5188b23582b9)
(br 79
(k 6 9 0xf50fa4a85f50b344c4ce84982454c1a9a6ca69323053608560a6ea70d10d848a32cc50c1d9a8112794a621d43cca62a2528aa35824548aa0e609d498a0e60871304389829b8aca65eb9)
(k 7 10 0xb31665cc444b972ad2524361223b0d07158b1c2c50a1a51d2c532657a8b1284b543536194889621d47da0ab5730721a436ca2c4a12b68a1330d8a89915b2943626214990fe86c1cc74d8519dcc76685550d5696a972aa25cc75195b1522a0faada0c1d732f)))))
(br 137
(br 85
(k 7 11 0x949dd270ad28d432514249d32c115250a227e82364238a134311622df2a1568a0a1454d4142a8486a62286128d609cc46942254495427b4c8a1090cc50950a3582af0b18a99e13184a54cf8889a99e1167198a3450ca14c4f6957e8755041b5422aa98d5c426c7433284c5174d5fa73388a1c250d3ba3582b9)
(br 103
(k 7 12 0x469ce525cbd41ee4f0d14251b044a4b98488aab4990fac186cbc50cb3285ea20419cfaa13061b25212869731115a2355225a7d4c5fe24c3da542499a8d5cbf46888d548d11f484a4aa14088aa644da343e9ec3f896a54668faa13d9264709507d498f6a19697407999911969ed2a2a51a499ce52297150a1a09559489598ccc304fa9884ca4ca59ed432d7f87aa54238e256a4c8ca6260a6d7307)
(br 73
(k 7 12 0x172fd253272ae2e557888991d496d5dfe2b44a4fd26542cd0ad7fa1a7d27694ae65e972127e8ad1faa14c4b38c8a324a7ea85311fa4cace5b170b512d424e292a84ad9da2e15e5055a2927d50974648c93d4a31024692a71508554e2591ea45a855a73949291d43a92a7a8753894356cec9981d4f5509c65b175c92f454509154a6ab330fa5a96f2c20b275256e2a4d5c3d8f52e9324f50cb5ff07)
(k 7 10 0xb94248390d3a84ac1e52c90a11f6524fd1586a647c8995987d43483ae5190f51eb2d9489299460a4a7d86a64f717242968204a6970fa46a6cae3248d21a50840c552d3ea64f625ac910d4ba2a2865a9997855593290a5cc533150ea2851a608a1142953d8989494ec7ad2d427b4ccb60e25d170851d542c90fa293154b535508554da7d0f69598a65faff))))
(br 153
(br 127
(br 131
(k 7 12 0xa112b3116a1cc3dded2b5525a4a40f6b9b0cb5422349f2c52d98c5c7a9a23d45c683610c651927495087aa64c12b44f83ea7d32d10e61cd093d92633c498e68dac84d96584a0546a10f649ac6aa13f29595590eb410f64c87146846e0d574f963470b8a7cc628e9933cf74b98c54979921ed62534c94f894a345093260a7cb19b88d2c54d4bc42542609631515a212a35087d60ca6ab0d)
(k 7 12 0xa4c555519e58c348b91533a8c5092e8e8a10a1b4a5e1a5562b2f29a67895988cf0a13acc63a344a18b94109968963550ce19c7b28e92a126e57cc62afd1352164e12b3d946a109f2c5eb318b8a307b18d5728e9255e6ea109f264ea1ec992c4fa272abd251b55132282854f96213e710fb2146cc62a11a9b27d2745c2b48d31946972ae1f48da38979f652192589327d2364f5509b27ed645529abcde1ac1))
(br 103
(br 134
(k 6 9 0xb52b41470732d4228d827d0cb5a9324855a10a4a4bf075089927d82f50992a4a111ac183a6c1029f12740a6c2ea85965689ba3582b9)
(k 7 10 0xc1464cd08d60860a34951827d8bae45047318329988d122f370be2b4e64dca5ea1c44693f31204276939ee522532540a859a22a8ca848c8e693a7c0bea1b0a4c989424c519389829b5cc1c20ef54c98204f9ce0ef55a8235827d15546883d5526735684d92f32ca48c99626e0e815089b1023f4c1468fa9f0f61c526ad18265a857309))
(br 139
(k 7 10 0x129182304aa51c342b4254f6a14987b3053e73094c1cca4c4a12c44cb061a32c585374fc1c4fb04e6f52524089f166a31097ea0ea139b343d8fd2b52e20e659b4659469704ac264e7b12758d1ac14f83f61e969ec9725a26250d850939c1d26b90b12358211a58a53074353206594a1a993d8fd12a3ea1a992b526af)
(br 79
(k 7 12 0x4c466c5414260ca62ab91fa60c3c988b921582252b997c242e59622a3db2e8e2134d1722c613159789b2a6f52e5830d1ea668409d5295c84aae54d07b305727519a849eb293989899d45204848850ae7d23439a5662184a17aca44a5ea5a48d98c341c4ea0c14699cc6b94d90d21b09093a84d194b344650d3a9451371594ae65f07)
(k 6 9 0x10d2762659b0717213b59a54a1649330921e18f191254b5ea2cf198485ac6572578390d42443612232570758ca5a5f5cc1e5e93)))))
(br 149
(br 127
(k 7 10 0x4b43e935508a12e65afd09312d50be5317ec744c65e07325542f9155468fac14c5fb0919e24d4d4c5fa33c12b2da9cc59613e9709f5a85f4acc49cb3d471905cd8e5a58ca0963aac9c0c649a6d432d8e831a7c56a0c3d8266c67d284c6a315a2aab13ea6258d2750a4e1307)
(br 132
(br 161
(k 6 9 0x4ed170f64993f290b149b1c0712b60f3b45d2625488c545a87b4a8a33e8e3073053eb91823e4c1568fd28c8aab446b0572ab)
(k 7 11 0x1f218e0e60a7cab19e55a0c1174aae4f61edfa2325cc5d3f0fa5ca5c4cb1e5e2e44b9f22b59f551733113b58d7233e6e8ba4ea1659312b44aae4589415555a504b1a7cad5c9f4204fa2544aa35273987d194b52c2955ca860e932aa638b941cc7233174985a92a454fab94f850a059e1f2a115ac12e556a3))
(k 7 12 0x4c4f9263070339ce2a60d4c1f5310814ca860e9324e1f53124e8aa860ecf22e265a245c45d42931a22628a9cd429f7e8639927b095252d128a94a84e69f14650b3e0ecd05098298c545052d3d91549cc7432624b4faa34f893a849f6785ac450f14287c543da7607d38d8e2f2d498454fa41cc11823052758e2a634687b2c66328d2a9f22a5548ac665e232969f48a92aa18ba4c4c493b051a4aaadfab9)))
(k 7 11 0x45c11a7caa6ff5089b679cc24ef58b8b116267a543e4c790a4e997fa0c7f88cbfc15525466c7072322aaa22e67f0d93898c1c41dea5cad4465fe24a9b2e60ea196812a5acbd730715a97a232705550d8e9960e41dff6384a4c4341fc24456132f4990d0c186a124a62ab94f8b944424c9f5cc359e10d0f6b99387b39846c54435327b57d2e2f43))))))
(br 135
(br 137
(br 121
(br 148
(k 7 12 0x2b49529c2e4ba254d12e48e970c15c9414a95a11a9b254ad2e4e3550954c96e4854a2dc68972471752e12a68c1cc12941c4c1a4c551a649f422aad908e2255928f0c960a2a182c92948a1264524ac9a089912583a4cc929424d9a495153e92152a04f641ca515e4dc551a20e4854b3b8ea8424cfe23d920dea512ac95382e9bd2eb3)
(br 92
(k 5 9 0x7ac1e120f659254af8a983410b54794e11af5294b54bc74465618a9822d52e25d2735)
(br 141
(k 5 6 0x13d4b41f4de4ed21529414d582a707d50921242a15283eb449aa8582b7)
(br 85
(k 6 9 0x12252c6460bd4d11254847a92341123352cab43b94e2bc91123414ba54255192b522093a468296c55ea8f125b0922232913d62a4b457923356094aa1)
(k 7 10 0x142571a22952a29542770f63791d4b525529822c2a1495198aa9c5a96614b2d509254645064a5d3ea5c7aa4a4b5191929fc952e5987ad041e4b70f2b1a0c95351ea8ccb62a0a19fc949d87b2cc5b8b5588af46c568f2109513246bd42dd433f4bcb6c28f)))))
(br 91
(br 134
(k 6 7 0x8aca43e63a90d0c1b522244997c89b608a12b46d136484fac19dc6c3e92e8a9820da7d243150993eb068f25)
(br 148
(k 5 10 0x4d9c4304c9929f4454fa90ab4d108ea6c8c88aa3475aaa4a911527d38860c9592a1)
(br 85
(k 6 8 0x13247bd424343528929f25948ab42b49923492a4686d109320d2247410aa9c6e6af939892a5af524ab0c854aa1)
(k 7 11 0x494929c4454f94b686454c192bd41833522b475095a0db3524b474c91948496bd677611213694a7c88394b19242ad2423aa8492b46822844c82c9455a1ea5150943285a2f93066a2f46d2949ab04284d11a2999abe6a62b456942284daf523a23b55509a20b138d54b58c8689531d7ac1c1629b7a92156846c8542a51a2284837ab06771b))))
(br 85
(k 7 12 0x7722a3e613270f9398a752c8429d220a74895f5308f7ad1e2a2bd2e3d54b251297c8b913b7aa9442932528992b48548be54f1b1422855e52857c54ba2e4ad34457d4e6b24e474a53e4ee2954ea139bf47a81ed22595683585729e869168825cd68d5c85714aa72a6a39dd42122d12844692eb90d6a192d4d542f52e825c2ba9d2226a8d5cd4c494909ec8d122b1a1d1e1ac1)
(k 6 10 0x1c4b35cbf44a95a47542254ad578952b45792eb32aa4ba86522ea389eaa12d4af1ea5aa5d7255ca092d4652946a3a475635f142545617a8164952ebd4b55cddd1f07))))
(br 102
(br 121
(br 104
(k 5 7 0x9911ea10a18e8a194c1c4952947494cee7e27e5a97)
(br 80
(k 7 13 0x4d5294548ad848a87b504a09961294d544b56a528932662a4b45714a974d89fa142a65d5788f1a9292e48b15294ee13b90a3a94cfc5894b0911d456a6b0a52af4b4cb4915e3f91b4a4f61e48f2bc57a5cca2c458c5496a7e57a5c9f92957a367b07342a94ee51d272cca525d372507b9a8974552d06d47c968246d3790bd42776196a4a065a4cde3a2aa92a64529927b2c28d12d1f666555259ba7e5307)
(k 7 10 0x107294971364892eb312e8d84552558c1c974784f992912c566f508146e1227c64acc4fa465225c8da5ab3a089946d092bc57cfe422bc12e9fa09e431e9ec99284b51b64a441ed8e3249f47d042656a2651b217aa544b8975983c9073d8ba812453e25c46bd4234c5a9e5364e79a4c5562b9)))
(k 7 11 0x42c264794fa2e81a3c509a245d1e344a111ab93d850a7c50c5c529f32b84bf41f4d12b268a86525c92981c1c26c42acd8e29d3e2644a936509dc59936c78587aa8450a94969a2f927a27c8f7aace2f1b1033e93b478911c5193d63625c8392e7d071aa91e42d0725cfb192a6818f98dbd5362c49126458871495223e5327913b475298391b14f8d8e753136266ab3318e39d0df28d0af99a5da2b7))
(br 88
(br 121
(br 92
(k 6 8 0x1ec8ca3a9722249d3d84893a3c939ee329511d49cf6a52365364e2b4939ec718c825ebaad8ebd415ef515f4f9989f23c47abe4f15)
(br 122
(k 7 10 0x25cd12549b2321964a4ec4d9673d90c6c2865f5692a50aac458592aa5f4b8976882fa2c3e921a19ec974a89759b1c24f3d4a89da9a972ce322a483b463a5247d2829524e344be859285f2bcb39094315f3f15f330b257c9e2a8f)
(k 7 9 0x6531d4b190c752c848a94a0c756a96a26085362a8f2ad5f2708f4953646463937494855a46c1966e8da9452a4a8dabd4268c745064e2b63a14a7b16a429944283db1d4aada486394932a9493a4245e36959e85a92a9712a478a6a558f070ca2b58ea50ca4f91e638854bace3309)))
(br 157
(br 91
(k 6 10 0x41cc113324d36294f51227a8a15295c68995071b097294488fa8356b1c3695e3d441a455a2347d1b483982654dc343290a5a89714911654d463b07305ea8f)
(br 73
(k 7 11 0x10d2e47ca6e2e62e8f12a5c9fa56a3626d5e3d47abe51e5717221a7b56a5c7a94a244a510af5598fd23d72c70ae8d88ebd5723d4b92125c91d7a95d1e23af514a7aa545991eb9638af17c478b9638fc214f53e9225c88f4d95e1b07)
(k 6 11 0x1666f47a5ca191e59b1c2bc973185853d8da9497182af15e1f31b305ea8f4188dbd432a4456a94b90f537a3c9759c5c245063d424e63ab522f9306862b50d3d44bae606ab)))
(br 147
(k 5 9 0xb93f4993048a9828fa9a7ca8a12609722e4c181aac1ea8fa99722327aa3c47ae460c366717)
(br 122
(k 7 11 0xab3b98f4f02fab5562bc9915eab45d1f252168b956c1079496670708f31e4a2a69b9583051e86a6e06b7153558a6a6a10a48cd6be831f293060a6caf9ad4d6e143a9c942153f3585892d0c608f73d0f93ba4cb314a60abe2f1b)
(k 7 10 0x932230b2ad1722e31c4dc356e1574f083c356e9b818d122a53e86ad1a28cc445991752c961614a63c2c2953641cf94cadc5caac5296657c5e371d242888a7ab68631e322168bcdc2555e15a86add3659cd63650c5f0b7a9a6e561197ea3683a7c60a370b15a1f28cc6d4226e1ab727a8cc5e6709)))))
(br 74
(br 121
(br 122
(k 7 10 0x27a5f26c96d0c41ce62d4be8f13e23296dc5562ac31d66559ed929129e9b9379682f95f3526a64d2e32a111ad10c7599422cca14989ba4e8f232b94f896a5c49d2d50c555741156143154c8a534850c6cc70e6ab3d86d25ca54551a22b434f88aaae8321)
(br 132
(k 7 12 0x46ca5210a15b6529a883db682b9222a092d4a54150850ca60f5505594e4f9e4c9a68ab28288af49f4b9111372e68327088a349fadca60e26e910f246c4446c854a27c3da0e4cb24b559cf455992325415084ed8e55d94b515e5ca7d2e204912854a1434d2669bd060e2f4932a6c92a653d539ba7d6719)
(k 6 8 0x932acc727c3babc4ba0e41cc75c846cb4469432911a4b92950c641e48d9e8c78cc854b3b03da0f414f838c5525ac84b9a35924a9ea449ea965a4951927a5363250ca48c92e52aac8aae55f27)))
(br 133
(k 6 8 0x99232ad1214655aa5023e575988ae4908c714b3726e63c66362cd214b44bcae230922a8c8ab2641cc55abeb28f9282869a7b294f924a63ace36f5)
(br 85
(k 6 9 0x14a5c9ea446121727a9ec5792d7abe4a69eaa58dd4c9fa2a0f263a64ad5284854ea5048a9d5b093d5f2117848a17a9ec486127aa9445e121ddeaf98dd0c2642cab54a3f44ba2a93c4572495eb03)
(br 79
(k 6 8 0x5cd0c23dea84d4c23dea12e50c25fa24a96bd48ca5b0983ccc509073c894c45727ac0c3c82cca59ec5e1214a7c8a159c5deb1b)
(k 7 11 0x598f92cdea57a641cd5aa508d284e61a250c6dea223095e85cd0c7eccc9ea122ce9e11a3cc84a17ac6d4a7b0a53e47ca3caf9384de22a1942a53e4ae10d2ceef3d2aa869429e95c9e8a17a8b5234a15ca3c3e4f246abe0e1ed072cc88932a5638f91612854a294f57cc6c7e8889f3094355a77086a7af9848599f31b7aa3c20cb321af98dabe2e93)))))
(br 144
(br 122
(k 7 10 0x50ca1aac31e873b050d4aab5689da2d6e2949b276a0a849f15a2854aab60c0c0e6a150c4c849cfd42296871d5b89312652982b79d827d827cd0c27cc2132b59eace2f1b03dcfd4227d6a4685091e9707350a9450b066e264a513d59ad43066e9da7ea1236362b41e54e59a958e29cad23c52a8556f3)
(k 7 11 0x60bcc444b781a365253d79c7424aa10b750932d10b78dab6161278aa3292a849488eadd424551a22ab73cab5e6af18212639a86b710b1b0858cbcd420738d9e6a1cd55a3ccb35ac24798b7166f38c84dbccb31564ed1b431e640c8ea4ef3b38f346c9d94f46aaca797539b1e86795680eeaba1ab429eab81b044960649485d8537a1adc4ee3292c6c2b4e6329569ba3292846ced1d276b735bcd42a5))
(br 60
(br 165
(br 121
(k 7 10 0x2b4a11294655a46542a50fa2449ba955a244a9a6ea5509a32710725c4895588a955a13e5590252c6453875294f75550c246393228259558c115741538991199ba6aa0aad4268bd448877468f54b93b25c4a582556228d52894a6a8ad3c306aa9a8c18ac9d3eb9)
(k 7 9 0x2b8ef1b0ad1f494a850d84adc7aa220a155bd64a223095b9194347c94b0914a24441a85564cbd6375321a212a10a184c356e928b783ccc638f58d96e294c12127a9727b27c8494a0eead7abe62e26e1dd5663bd48aae61743))
(k 7 13 0x2e44dc7156a0e2d4b988c248389f60bd441c8494ab7a18a5498b9304a58b82b612579727a9ecc11eaa5a9c6c60856c256e41c3061ab79d87c94aad172529eac18bccc56a4e27c4360eb74d8a7ab54a21a4a53ec141d115c90713ec17ac0c388fa2d4a5305ea2d47aa94c14d860cd48496484af44466ea556856983353d4b50a19ee2260a95722e44cbd5a2f3))
(k 7 10 0x7a9a22bcf559a645ca9499966132b529452b06a69f1ea5c8d12e4c1296361ead12e6862e47a88d5cb0606ab1ea304a59d88da94c12be9da1b334d84291af568adc6096a2cd4a2341c51e59ad4a5156c17a8c168827d828d11a2349f60a9572f3)))))))
(br 100
(br 74
(br 131
(br 132
(k 7 11 0x1194a48cb1d0d26e2cc39a8442ac51e638c743481cde5e930a5c365e9f2663990d0f92c4fe4bcec4f96673318509cd271713e465421432b0ce8ca629ec6d060cd1a973258f68f0f69f26286a5e66ff04798ef596858c5c58c9e7a08d506aaa19489fc4d3731c8bbfcaa92e9bca66208fbacdc5091e5392f49d4b4bbfc4ed6658b1e32f3)
(br 127
(k 7 10 0x276833ccaa93f13e58d46624c52986ccc28483aa853c4e6211f130b147a0e331b10238827ccf47d84a8ac2b39c5ea11f133cc810e2584f347a46324a44188f1ee2679c6439a26505e61656141bd542296f344e632d)
(br 122
(k 7 13 0x11711713f47bcc23d6250a4c9f33e6e2c50b33ca093f58bcd8f25434286824cd034fca43ce2626219d430b4a4e644d0b2164316744d42389648b91733e2645d1385d8427f2527b1744ec2f3478f342d8f2d2be1432d297314e41ee628d8584993e7314e4f92e2f1b)
(br 102
(k 6 10 0x4f99f1b0f311b509ec9faaca425ea1679e615cc746e1640c9799e19d2db0a62b32528da84f62533326f03067858738bc6d3f2519e0735096189cbcf651d174a51b4f91b31e1719)
(k 7 10 0x252434f72f14241b3c25d4b4de4af313b33c9bbce325454119e799f64a4eccf86839c9481a672919e85b1c27c99b3d0bb1c348598f2d0c78595f52d9f1b98a6c1ecf333e5a09e3383d95f47c9682cf8d8cf19f0349d1b0fa1e67b48cb65313)))))
(br 121
(br 132
(k 7 11 0x13749c9b9dc9b98eb126e1e64e3b89963aac5cd1e6388c9ea47c9c775083d5313cd2d4e27ec72621ce9b27559ec8b9534f4579b91345c2667b3747894a374b539211c49116ca7cdd8eb316126e6244d172268bd7c58cce7a24f1715694c4dea1242ba66711567fa14939374bd272bd363297)
(k 7 11 0x66c95313d49893766c840c759c941ed8f3166859c95192328b88f31cab9688b9fc59b1e37317ac2c232b0a04ab4ba424652946cb094227e93a3caba0cb5eb1300f6ab9ec6d139492d44c6394eaf9571b9891b49d3f59c1376596cc6420fa34890a5f2d49c509571b3dd3419e36234559ee5b310a1968c78db3e32ff))
(br 101
(k 6 9 0x4fc3467a6c8189f33c8dc5e1a21a97122b3236b185bd44ec94a1b2f9384fc5df21229f0914fc5d6645c7b13394a7d2f0911e40d3e24f5340cf619d177c841c5d1b40d9eff)
(br 141
(br 71
(k 6 8 0x6d3e47cc4ccd15685975334f65550d7c91713d4993f3759c2494a5a57c33d5495cb6622ac98a2e839e91329a838cbfc7fa1624c2ae17313694d24e832acf642d175991713e559258bd7df2f5)
(k 7 11 0x3d5092127ac2c848f97ac5ca58b141bfc1b4929eaf9938f91eab38ba7c989564c6164c5fec70cd4c6062bf317fb3c97a163fd3e242cd142f519a2adfe42cff29c9ba7deb31368157314fc9c424ffa5a9c4c5fe66b1cf613f0909f50bd56643498bfd9e99))
(k 6 10 0x42cff1375993798c24585214c5fe848b333d370d21a31c5d51e082b3a3e5af5336163d43d99ecd8187b0aa0f68333b3c8599e1ea86b3cab93a4225cb312e5999ef596a3e2725)))))
(br 80
(br 102
(k 7 13 0x12f4ce32949ec859fe679c60e2372979853cbcf345c18dff077e994167177ea0e13584bcc6789b4fc6d079891b41e32852261e62062e65598b31ecf3236cf8187b25c1951b79ace16133679e62667b27e5349067c6c79cdea223699a7cf3236cf94a060f2512519e1cd3f373fc3d93f2983896c1d0924a4262f37226ff0da9aca5e64b43d90720e7b4789f4296427d0b352169490b8c9b636f5)
(br 88
(k 5 8 0x26a4fc6c83a6c319078b9e6af08dc848116e83c364a46cff4285bc35ea7d)
(br 137
(br 66
(k 6 7 0xb725c8d8972ad220ee7b3e91c41de6558f90b23bb056e7307741d459890708f54a464a125a2be5ea5d)
(br 58
(k 7 14 0x1ecaf2dc8f2cc4d95e2be4a7e982771330d21a911fa609b44c8c11b51e1b56e7313623c93af99c23e2e25a92b3e0e3f4c13b8f323c3f4daff4352e25c6d0c1469cd6e6b24a83a3616e60d3d0d3e896c1c8d90d5b91f25166839f2fd11e4b8eec14887b13260aac25c863dadd5e22ec141c6094b83adce64f256328ee25c911f21ee0eaf92860d144b8f336cb5ea5d)
(k 6 9 0x21ac11827e8579b4fdaa8b73f48b99ec1a29943e636799294b60ef510d608ff7e85cd4b3db068a16e8dc848389b67aa47999e83a042dcca304ee4dc364a0cf3ccbb2d25a949b45b9e6a9435ea7d)))
(k 7 10 0x21b030ca3f50740d0b1d145329191cd0d3a839cd4399e71942c242dd0a3a91d4360610b1979bfcb287c96681cc48b99e3ac368a3e50d929742dcea216799dd1942860d143ba32853e865079cc4ca8ca142156e6594f4ad82799f5fe1828d9e6751965b8ff11b0b609e66521a5143b9f617255787d24a5148d609945b9d45ba153721))))
(br 122
(br 88
(k 6 9 0x1f31b12627cff38c1c41cf98dadc9292e4952798bcc9293186b0424a8f3ccc13e883a2f331e6c713f1b42acc23c9f42898a1b0722e45e36f94685911e7fd24a6a768bc34facb)
(br 102
(k 6 11 0x99092cc61689a06b721689bcc11a48addf31b094c4c7cc6d6e237318583ea453f070369f31b41d174684fa3c2626d262f98dadd222448da07314ca9c8d844d0b96bcc4fc6d22b3)
(k 7 12 0x1fe67c1d1b0f35792ecb20e2647b3063646d0941de6a707fcce0e79a3641ca8a6260c6c8492549e0ef35390915e4cd3f1746c4696b0d65895a6679c1c798f396a67170f643420cf3539b66214e83839823cc9f59c6cd73d1e646df26791b0469c49996bfc2d4b254a3e0e608839075a8f3469c45b8b78390779a444c8f6c15384783dca60e8d87b23d1b79a444c9e63db056713)))
(br 134
(br 77
(k 7 13 0xcf3045518211b89954e2bd1136088593f4b2c49724258acc8992144e16c133e4a7d058c948d2f4cf478cf65889a44b15b907216b333d3225e8106796f13a996233cb71be5e0f258cc513516167d113aa86333e8a8d609945b891264f2908992de2675079999378d879658795b846d6f314c884a3b0712f9b91316f1ba5cc4e2b5)
(k 7 10 0x1e56a4c9ccaf0ab2dd2f32a4448c0c246c20da654c87d27e7ca456e5549916e3d9f583130654c899578899d489995222132f484b1183133eacc20eb58485ac24ca212992c4fa2cc494fa9f2c52213e7d09932cf52106332ac55ecb))
(br 140
(br 62
(k 6 10 0x226b7272f316ecf266798ff1c48dc94858990b2669f6692558c1c1e70792a9c2c466c6e164c5131225890b09798f32371309f48b34639394793eb18391322666a4463ac5fab3)
(k 7 12 0x20e9b11a26d6b093fc5a84b99e915982ce9e752148d9feb54dc4c0f383ad536b121667897ccd1b33c8d98f0b8383fd6a8d538fd41d0b25e8599f1b59b342c4b73cc236b72d626236b76693b18cf358c1c48b3d361225abfd3111e0e3133cd1a48c1d4e226812d4b10fd66a456665))
(br 146
(br 62
(k 7 12 0x5885469eb18b8f312258c5e26b319a11ba0a6e26cf0cf89b041e64c9956616f135384f9e6b3226c14dc0c26d2e0c64c8b75ea6d82066c6caf304ae3392f4f2425899a9b59c2c669135492215f94c4ccd40889aa4358f289a468252442c7b27d9abd9885babc5bc4d822a51b31d6307)
(k 6 11 0x11f0789acc359620d64799e7c966989d4679664b6622dd82bd89a6c42e6217ab78399e0bd4cc1d4e244195264dac566cd))
(k 6 9 0x22617a14f1336a6489a12c132d549c8bd11b44d36ff1214dc2d834516240c4bc253d41d664853685)))))))
(br 140
(br 137
(br 85
(k 7 12 0x1222854b1524e4b59e505478abd42b56e33e4e4d42856f3b7a852a342854a5c9ec569312bc41a44a5468a5214ada0addff1b11e5bc4484a5a9382227b4acb4494b796a854a135b3d2c538a15bd3c2865b571295c9534728ea0c9e2a2ae55e3693d94295721c485509570f6a72bd2a7398bcc5c8b9172cf28315142a5b289517254d1715f414a9ac24f418aa8429572509a254d414acc4e6fd)
(br 90
(k 7 13 0xcf44452bcc498715b99e4552d49de649e222f45b99e7507acfd09a0a4c8120e424f55b9e63359e8d1eab1b0a3c2b41d4814795b0708f83a4f114991549de64442048d47c1c4b8469028f93bcd9eb922a2f433cce49cc4349020d2b738cb60e4d48a94a67c8438cb5e6ff14a29c8f5e9271dc23e770749852c9c59890a151152a9de65052f0db5306d9894a83cec52bcc38af56e444b70b3a0c1d9f1b)
(br 75
(k 7 11 0x41d2625e7b24e761faa12ce2e3f59eb912d838ab99c5297a4acb5faff22279850a4cb73cc7996ef594850adc1d5424a8a11ec718ac1c508b1908a18abcc8aab5fe2b48a92707444254f5939358abcd7231099c5cb7838a1295e62dc19e3da5522bd1e62462eb1478bd4a450cb438a428abcc2c4b622a4aac4e2fd7f90b22aff14b170939da2e67bf452c449aa2a7e91193bcd7247)
(br 80
(br 103
(k 6 10 0x3ea052504689326e9eff5bc6ca38a0d3d4b5b92593bcc9792f99a764ee9615a334e26516646ce29516e56a944a6c29794ba0c5525a7896bfc478ce38ae45cd5f9dc6ecb07)
(br 91
(k 7 11 0xaf25eab852cb696ff11529485a09094c66a0a2a5cd4abd05e64c436c1e771b1157a88aa0f5f4bd29282f30da9f8930ae8383cee361ec9326c234913d87d4991c19e2a1d67e837fd3c7e8fd3a8591b50a26b1b3fc46bcc3d63652dfe751eb298a90b1ff6308d96d2cafa771b83885964579b48dc854a73)
(k 7 12 0xff0fd3387b3fe0f3b12583c5c49d2f8a8b090b6598bcc7f90b1fa2a6a78dbfd0a42ca48b290bfd5a0fd5385c65b4b20e0f3b1fe83ca420e0e7ec5cf629c41cfe1ed4e22ea3a527b3bd2c4293b51c253491b54e3fd2cf6470ad214ee53845904ce6f79a944a4f30ff42e2b5f1e677ab92917294a82f3938b31e7318b894bfc38cec5069e9fa765b25253d3f7fa0c85906771722829539a3e0e93)))
(br 65
(k 7 14 0xb31faa520e3f507409072ccb1479ec47a2283c2c9d8f61c57a4ed154c5fa25b65276b110a56a94589ee0eff1312ce2e11e9f857d3ca7aceafd96373b0719da7eff83a4c99a7e4553fa9838cb44b531a5bf5fe3d6524a498d4c41ca5b2cec5e96208d2c6634b0d11f48b418a93b83953504a0a776552d7c5062a0fa57cee0f4f2a6556773f8dadc2a6a35e899a97072a6a34a8b328cb7528b31664aa3d5acf)
(br 103
(k 5 8 0xa9294b90f341d2a5cd8484a3646cd1519c468972344714abf47fa36504d13e88dc851ead)
(k 7 12 0x8f2dc1eb1ba78ea7b0957e9a2255622122564ef312afd5ccc4144b156850531af94eff8d8ff7e8a91fe9491ead5b847ab493ae49785c91e62b179c542bc8f9da2e14b98c55e6152730ad5791e5b162255a22c572474993f11c4c5ff4b5bc1c538a70e69b5b89dc1ca720f0b45c5c8b93b8492e48153bcc4ed294d8909f55ab7a59291731716e5694e5cbccde3f485c4488bcc4456e79a9c88ae48ea5)))))))
(br 121
(br 88
(br 75
(k 7 10 0x2c64f96b090c7908852d54b83cec23e7616a9b85ccc3f63a455721729384cbc428fd2136333926262fd14a7aa63219d89397bfca688f578f529447942852887fab498ae45ca85262042ba3c4792a3f48550bfc5292ab933c9c4dcb9848a51eab99393d4e5317f8952847a8ca4aa3d5f17)
(br 85
(k 5 8 0xf51eb272362e4a193c542728d214a24dc0ee952f895284db2749a2f31)
(br 90
(k 5 7 0x2548d87f1c5fe9b1361612166e7f52a84849ea93884cde0e8f)
(br 80
(k 7 9 0x1334ec57c9c978a54564f091364549557a3c5b8772de971b11b9891b4565e22a719994d93897a4e6d29498a55fab90b741e7616e5e46c5b1073f95e4fd2e62ff13619d72215ea28e671fa8da4ea79dc204ce42a7c7fadd4b37)
(k 7 12 0x26c57a542be967b09b1dd551726b16f5ba7893d559615a4abfc93a76c7116b923863a5463b2cb998a9452d398d84798e5bc2e6616e5e15e47d9e4f1504a95aff2e43fb1caaa3caf939551c4852561231c1c66247ae497bfe2b07)))))
(br 74
(br 85
(k 6 9 0x9712d4de124b6630b1ea849fe3fcaf4b90948450cb54a48663171ea8487b0f6c77f89398c6c424f63d4b9282a6c24ae3d491236b929a88a94da4c515167a0d355f27)
(br 75
(k 7 12 0x446c6a51729b2bc5799e42d2108131e1688cb4fd52cec9893ef51965c98e408571ecc72057a4fc24444f213e913d4a596840af6122525ca7d5f2726e9387b11d4a15cd125e815e9570be50cb4299f44f6c6a986b14cfa4c4a196c9c508fa96cdcbca6250c5d3eff)
(br 80
(k 7 11 0xb3a0cdcf50beff0ea308eeb920e206124ddea46d093f46749d7252d5e52d3114b93c5497a4e9b92da5c1dfe9f13349d722972725b377fb3c49c8b9fc36a4aa71de964952f42c55cff4fcdcce3fd27296af19d96a5)
(k 7 9 0x1031515e345fe848d144488cc4409a28f5cc1c8387ecdd727a92d46c4715a51d2c4b4af377fb3c9888891c7fa6e672aa3f51198b1cc24b47ea233d12f4cc33ceec214b96ced2788d5502a51ea849fe93823d02ff2e60e3d440ae566444f508e47bfd9eb5))))
(br 81
(br 127
(k 6 9 0x2e45c9ac5684f9025ec9c909025ecbd2e7d09797855aa44baf64e29e368f0499f48519e8db296a0cf1541ccf54853c550725c3eb3d02a1)
(k 7 11 0x1152cca541c5e97252cc4978972630b99c7459bd496823d669aa63638b8b32845ea3c25d2652ae4c79785a97a8f12ec711741cb516a974988152ae6664bc988cf19ea19ad7c5b98f338dc242e5562ad4288825d7a9b0fa47ab42d53e4c556528a540ae467956454cf40a86121725b0a5639722e53e9752e0f27))
(br 60
(br 144
(k 6 8 0x14b310cf5696a2848527aad24e638a129e374d52c243e852a6c8f5a8a54bc8a92f49e9a9f29b415091511a7a8d2cf11a97a955aff)
(br 151
(k 6 10 0x18e98a948aae45095a24c812b4b54d93731d4a14d50a63155cc1c2349f5c87d5296a568932944294a8150c245a90725d424547d0b93a90aa111e41d42b54f97a1f4ad10249d2da4a854aff)
(k 7 10 0x98c6c9989793c1c294b59385a9bc52aae36ff11a5e8bd569315296b090fa25d7a2956a659a22345292e45d3e6b14b311f5722948b8a233c7ba7a444b8d146d545e915469f55a25aff10233c318f6a57fd4c56956424ff5bd045c8a51f4858491710a7d06a38cb5fe9f1ea8493b96c2d434b)))
(k 7 11 0x131059984815288f2cd6b0909b5296a22c5295e8d1f48f56bfc5e8cb5284b909678718aae45c996a5469092e56a2e432cea3e96b090fd4243392eff3a96a9f1174f92e1bc973d9091f50a13f3725ccea550867a3448956bd1fa4b51b888cb2e52e55a9484972b59e8972aca122e4dd271dad432d4a1f4711568550bfe426b)))))
(br 133
(br 81
(br 127
(k 6 9 0x22b392be41d34294df5731c20d7a1074d50adc07d2990647cfe725265e971424b8bd98a364c44f89b5ea3ca10bd2566250d2e5b07)
(k 7 12 0x156a50a52ae7e8da66b92671d23709266091529575745dea54463cb51b98947849cc63850ade2a1264fae463b360e18e5eab4b92542ad2b311067d52852c7465c248695663bd4cd22e17d56b94bd8c8490710650ade3622e27c972dcea58bd61a45c509dc5362e975c8952e45cc348aa845ba2f3155d3c194a221a973188112e6352840a5d7a2853119432af45ec345eb1d6e9b))
(br 102
(k 7 12 0x7d284b31427731c2c44fa142e5427b9985095f1b142ff418c713eb959c1c08f5714ac741d1a41d0605152b1d2e29483c6c49ae45894ac79883d9064ba949f22e4ba4d420935c89f24e6ea120c5c93e9759b2c3e8b897b339890720e7d1264ed1a29a511d4bd41cc6360e68d638651647111a46d062c4e331658b124483a35a2b7)
(br 88
(k 7 13 0x11122aad142cb1fe9894a41c47956f50b79ca0eff8aa122627fc1c989ea9d8a6aa68f28ade368327e18f3b5354a4ee0e16f63988cb2631b097b1cbe121377aa9f4d15a47d7c47aac4d5318dd9c849fe17297b1cbe2a0faff26caf18ea590a4c65892a3d2e25ead2dc9db2e7e1558dc24f58a8cb18e5bc6e6217a8bcc42be1a638af479733b83ccc328849eb3b4788dbd49b2e5422e4f54252eb3)
(br 74
(k 7 12 0xb320c25e771111b48a22908972ccce8bab445d064bb2c16ce641e66172472d5664cc5cacd2e9f22e638c7276989fe84cdc2e49b8398e5b978478a526cce63c6c4191ead1365c92d7fc1ece9320e425662b47b59d062b48f205114baf44555a8887731e36ab)
(k 7 10 0x10924d6ea116eb50a165a9416ab94f8b9284f614a9b14a1de36a1429310faa534426ce61d4a6a9506a15b91520e8a9cc7fa121dc3eade368320f335685bc54284b94fc1c50a94849733314a4241f69aff2954241c7b29465a5d72939792532c849feb7136b51fe84956ad039d356e156b75087fa85961074d56a964279)))))
(br 141
(br 85
(k 7 10 0xaf2a629e76b914a2444aae450a964e29452972a32a649a54b198bf42c5319dbd45b890a854a678b928442ac45ca8ca22833d14b2122a9398eb149c245b8a522b630f2152c74a9ec4aa3463ac50631c90adcb1498c72dd46ff)
(br 127
(br 65
(k 7 11 0x9fa2aa6a54cd14d4ac1cc711a50890ab4b53c88aa459a142a951adc41d2a5185192a2459b15a9af4289422049112a66a848a254a72dca37a8a6ade42a513f5ba0e262456724566ab722a24e62c709ccfd6e4c58e214a583ceca212ac72caaac1d7ab1)
(br 55
(k 6 8 0x5393e7913ecd24266a4e3354e73136568b1478b13354217ab1142cd93852b2d8e930cf63867a3c67a8482a3)
(k 7 13 0x5b9cc2c60e234cf334b15b89b63a4c16246a3e0e638a15ba8c5793e26d8e5396a2dca75085492a5695caf41c3e8d6b720e5bad44f94e27e0e2356ea13983ac1cb51076783a97c635ba85474b0a0a854a29507468cf13e29ce62d4a59e9e46789f29cc695a98389a233d075a942952e72116a50b352647)))
(br 103
(k 6 9 0x50cc446a5eb9172528aac9d314a9461c4b92559afd0f21674b98a4e52e764ed9b071466684f9c5724855a2e4712b56a0935bcbd2133493a8d4309)
(br 91
(k 7 12 0x3f458c1c589421e441ac60ea5146839fa5e9624bcb1277075a8b1578a30b150bf54b3111548962528593451a01f5621c6aa68a0d1b3b83b345894a56842ac4bd22a58ab4a54188388f2f9c56a1cc0ea28c566b5f26a24e5f4d24258ced4309162668f61261ed06b19d858cee1af5)
(br 79
(k 6 10 0x19a3349550bf6627ad5c8499aa70b13354a5785a9423cd2cb1142cd36c9c3362a2547d4c54a49c5892b3122a25485a6b35422f448c9cb98683a97a7d115294b39b99e132f)
(k 7 11 0xa114a5e9bc37a1a12a66a941ee9a52a0c1b4a55899a6f939213342d4f52bac4849faa51414a99a58ace6e106b113665a9466acd8e2825093757d1a5954141a5423ebe31c4d9225295d06b1838534bd98a6c8aa622d4deb90afa566219a6f4dd2750bf4338bd93853d4d8a94b373b8a563c265e93))))))
(br 153
(br 131
(k 7 12 0x23d2919a0f32714709a0b3c33c9f84898b3d2a10d5ba6cb919f095189f2f56223c9488d57a7c28612cf66d1c2cd9e639274261a10d3ca4509252cd2e4b60f231d9a58e12bd24f294bcbc5848515eb19886696349296b19cc4aabe13170f62a4a52856e5042e4a54bcbcf21ec639069329641b3d2a252971726391e8d668b72bcb909133506c70e259a3d633b)
(k 7 12 0x1464ac5c599961ec38b3c972cd614791732c47ab57263cbc9d99e16ab92be2e33c4894b5c895578af58c5d9633c9114258c741c54258ae4285662859e123174bc265f0d12f49866c546692a254b13362a59a8494a5d3e3356e0cd9ba849713e4b8953355eb38b92742493a545cb359efd))
(br 149
(br 127
(k 7 12 0x4854a49cbc5099a58d3f909099789754e72b70935892d49c8352883678cf478af906b198867c2466cb4529cc5292167a0c66a4297a4d42cb2c632c7b0a524d424bcbd2a12731588254a1a6a5c2c66750a959afd25e9c89523c2e4b72949f2f52e7d0b73da869a4fccb2a739678fd12a31d074b4bc294b5a6c8662a3)
(k 7 12 0x508a12e450a96c614249956b912e419561974b5092f98a952a26c509564b8932ae2ab9033a85315ca956245c58a851d22e14b2d55c9c2e4a555a5f31518b1d54a52c715172518b949a5c638675ba0c4bd174992910a52d3494c553ea166bf4678cd9da2e58c4c54a8a9cc3e91e45d7263a8c4556e2e52e9f8652547d1c58e93978930932ad42a515627d9a2556297cc5fb09))
(br 73
(k 6 9 0x2945a94a2d4a550cbc468ff96a129390949cc797a543d61a2b45a92aa1295ff21067ab96e3f483639098b90983907106c723e4eb124e49dfa23c52a85fecd)
(k 7 10 0x2346f0a15292d83adc26c952854a25a5aa559e0b7509ec424fd50a94c75313d25450b35217f89885783bfd622c49892152921334b19fbfc3c96211b2d66c1d6e0a17fd4d3d4847a93624e7ed4d4a9567a0c20e2e58841a94a107edbd0683a559eb3))))))))
(br 90
(br 150
(br 122
(br 76
(k 6 10 0x11b44d17051bfe0e19af98d85bc6cff23d965991541c65c5d0b1371b4acc4476263ce2e45e361371b23679a3dff2120e3cd1e1467cc1cf37f921242a5be636a1)
(k 7 11 0x2347914628ccb3ccc42671716f1b8388f2de160cb8b89f8da55fe44e826116e235e62cc4f9568f2dc7fb2c4a966f32ec843e4ba11d504bb1383899a165d1334dc369f34d2ec6d3e20e5d5190b504399fe9f294a323c2f8e61cd3e5d798176268f0ba835ba8451851c5e0e25de601f9cd42830e64c5fe8d2426688d89a3d6e44d3125d5671))
(br 92
(k 7 12 0x262ff2171125e4c5fe14a772569785a8c16717498794bd9e33dfe145112cc9729616cb04bcbc951110f2408d6262367a4ec40a23174aa3c0ef5f25e1642e2ea349898c2c2cd4675126999460e73359c5d3e24c9525e28459a059a4452a5851189a3d9f07)
(br 80
(k 7 10 0x4bcf341c9314b83a7c3b9493e60eb70f34f879c2433c2c79a164fc1d3220f1d11f0920e8592128e362169989cc56e9b242b083c8d5965b913217372631b4ca9445d962269bd85e64c6160b0a05e69908f4c902cf16179a7e0ecd0b738883c2420c7323aa383be53229ab0b2c4f96e4c94a14a4c99c51add371b09589c1e62ff)
(k 6 10 0x3359eff12179a22584a0bfe0e1c48159c246589b132cd8387127c27e0ecd4789f17a4cc2c8389f85932cd8d95642c1a4611c5461cc9b4cc6ca691b42d461c66689c1c498f923ccf4cb2dff31))))
(br 165
(br 134
(k 7 11 0xa32b43e542b732c5b93f071174c87cc6d5610a388b34cc6d074f88aa0e71132a15bc247fa1632d6246cad55889946215631b277215bbd446d7a4c8a995cbd12eb17f91141c54d0a54d331b4f9210718493142643330588733ccc6a64c5471b237135ba6c1d44ba0e8151956b9)
(br 92
(k 6 10 0x7114681b091b19ecb116ada090798c542948d2889f508ab1e683a7c8d3885393e4b8972ebcc2cd3ea332d030923646e7a42c2b64ef3aa86d2566311)
(br 122
(k 7 10 0x11742642b70b73ce12143098b85bc56173716250845a864245662ff14e454a1c855aab085908a342e6248428c957fcc5323fcf345c859dd622b4a755821543154e4164a1529f3210e642d5318ca3429163fd0b1fef941cc56f1b)
(br 86
(k 5 11 0x4589e99a1942b733ce61f34355c2484a422dd42ff)
(k 7 11 0x1110f33fe0e27d670921607384839a659a9f20ecf8d95646c44d1551a3665d65ff3111314a41dfe20d6f1b9888dc2c8dbfe4227cb746c65a0e79a36a513183b3422c4d94689c6e62ff8a8f312745d96839e6810f34f8f941d6e73041adce6256b732d077f854d0a4ca7c3b93e3f916cf10a5bce6b78dcc43fe66898ff2dccf958f3938679c43aadc8396e998dd5612a1)))))
(br 155
(br 102
(k 7 10 0x1e64fc6d1719e2cccf79c848391a40d0b41c81a0e574ccc48190942c49b3e360df0b3fc7f85d19612936584c95c39a2e9f23acf838426931d2072179a84206120a240c259625d1d7988bc250720e84bcd3e2848108147c1c27c9384bcd9eb91e68399e45c85c6e622631733c369314aa662a1fe8bb2d1b12e67bce42f5)
(br 92
(k 6 11 0x1070f2389030943423c6b8dc4432d1722e5599e4fc6e1a20e81848ad8a93b45c9f2accf24ef388a548592bb188f04a95c9749b2c5862ef3849151271181812b09434ce17ca53ba4c8b9e69f33e372f)
(br 122
(k 7 12 0x43486b2c2369fa8897849395062a19ecb21642d265593f1b98a5449c4996f15475178384ac24478a696e4ca6e1a17d2b318d895475e63cc45cee93136b70b74dc5418d063ba9596b12866796e12652bfc95a8681adcb1a66a1b3d9604d942b752ced178d87fa5c50a9484b3de721)
(br 82
(k 4 6 0x2666315293090858aa12b10f34287f95d3321)
(br 77
(k 7 11 0xb31e458a4241e3a84a8441c9713eb384a545b951444f227cb73fd3b90884c548191d49c1d622a290bfc27ce220e7158c252b0d2164363616e4c9e6061037fa6413e06b7908b732d072768596e4846d4cc6c17b030f2934793b18d9654d112356e24c81adc9987922e07474cc356218c88a36bd11b3fd0b2b91b4fa652b31)
(k 6 8 0xcb25e90ab44c4b321a266636397a848a81fe5e9327e0e23683a7d669524220f0919683c348199683cc52a455075088ad04a10f367c855aff))))))
(br 92
(k 7 12 0x19e33d967993d838b332c4bbccafa764f9e7072e9079c90733d5b1d0f35082560f2fa6883a06722347956c54126559e483a34a20f24912e0ef0725d265d5084f8cb41c89bcd2e5d40c243a86b468f233c46bcc44d568f3692f1265599f134f5520d647c4c33c53ace373d4085f2cc9d9e70710ba69e69f12e40847839e6cf26293aad2b11)
(br 122
(k 6 10 0x79c4c89c843ce4e8390726693bcd3e242a15b889a0e61468b712b0711593a3a90bcd628f15a1e4b14786591379c84b222a25606cb98889c1c90bcd42ff0f2ab)
(k 7 11 0xb08812cc242ce12cd22220e9327ccf126838d8a6a0e9333cb17f957311211e71d818b72629b336162dcf389852c551d83879b34731075b8f333d9a24293d35368f849154748396f091262153e3359e29444d0a9b5bcc63623b0712f16e67c4d0aa6cc5fea10b72accf2cc820eab75091b0f92cd0789a3c2271b5091d4851347add360c290a3c909644b96e67a85fead))))))
(br 85
(br 150
(br 74
(br 121
(k 6 10 0x2849998c241ecff25e6244da29122685a2a4b8791dc478eea126662af127508ff15f0b9883b94e488be2655ea18a92ef526231d324452149490bd4929ea3ba842a9113686d154c74ccc4f6a5)
(k 7 11 0x1173fd0914a4c612fd051cc54a4c4a18f651a961223ca35cc447a8a328647abc4788f2ee7725ca1b1d46f59283da94b94244b8a363cc6230b0cf7e9313e55e4c41de630b14298bf54a13b49cf6fd5c823ea6d1147171429b9393e6861dcc798c2dea1f2a7bd44c88f67cf451cc5ff1b07b7f88b9ed410a34bc2e4a25c3d94a4c42eae52f0988829d4a679cdfb13))
(br 92
(k 6 9 0x554d1216c122e888f5296373d0a588898994a57e88122c8f0ee4ba9423e2e4b8ee68a3583131ea2567aa3e2e42cee25d4aa3)
(br 104
(k 4 7 0x236fd42c3594298a171321689abc85a26f5)
(br 80
(k 7 11 0x959d47e9e66505196f2b3a851d54519e73132bfc5b86551a440ee7519485c9498a4af390abc2dcfd3295e039adceb2b14e2aa989cd6e657fc4c42d828d9e63fc2628d7fc6c46bce4245c85adc772354650d4124acf141368eec189bd485a361f31b42d821ff2b42d6e3fd0b798194f58d9e69910b41b0441ade423f490a167aa648b86d194f5538eec111a3b87311a6d7aade26a5)
(k 4 8 0x24299048c6cd63c86d89b054af5)))))
(br 160
(br 137
(br 80
(k 7 12 0x4948abcc57bf447b047ea4a494c1a7852c947c98252bf6561cd5a2b4c12bda20d11b5834315f253cdeb271e63ce7e25298b04fd8187ab051b494fd1727abce4e24b0b1e69292560bd6ae770858d8c1ac90946cc112560d3cd1a1a9c4991a2a50a8493149484a2a0bb03929144962b0b488d11dc32a355e564a795b435292510b21129a1c2492abdeab7)
(br 92
(k 6 8 0x23c1d48d9893125cbaf324e8d92746d1e11f1507749deacfa1ab412a8f958a5256621d495294cf93c4493859077469ac8f2889ac56b22630326b1b0654587746c54aaa2a7ac9e86c1)
(k 7 10 0x4954ac10f635a6212e244f6b14788f33c9891e77498912bc57ac451a968611e3cd5f271dd529505d4891146c4894a39a4c1cdea2dc7ca9d2748839adca724a21757909dd4b432cab4254c17a8a92555e2dcf3097519154fca75bc9450d2afd28653b040f667c9515a1ab522d1)))
(br 129
(k 7 12 0x28c484f2ad1a224ef350a543d4b7508a36891d4942c8f54951eb118249c7967cf55a22259e4b3f2221b49390946d8e7ba1cc4cf15a7f9eb154aa440a79ee87215694f28f313f4a30a7a1ab52a0a79dd5a53d825bc8542a51274dd2a454750771a26d98a4e951314ad3b49d2a7b8881b6624ba2a9527a54cd649e867b0ee4ba625d7991519f3d22ab15691146d8253c972122963a7ac9d46b9)
(br 133
(k 7 11 0x2e49fa629517250c742b4a192879ae44794217e8692ab5622c7434943b97268cc54653d632bca1cc52b150a1928b9346622b4d12e5254c5462bcc7588214f39894b371fec74ac6c0c7a1a955a1dc4955e20d4ab75084aabda321)
(br 141
(k 7 10 0xaf0ea4aae45295ef90a1146d1938952854a26e3453d93a555efd14a4dc939881669e164e755137b08a526e732cd0d5a16e9bd545892b315094d4f4a715a23e7b375cc242c4a3aa8b7508939cc93689721724ab3c1655a5ca967a25662ff)
(k 7 12 0x12117256a7e4c498abc4a8b2ad3443a94d1a3314aae62206592a442c662af2844a875254ee32ae45cab4a4bd62a27a3a92ab9292aa91530686ad0ca17c7b304ee568c17aa8613271272544aa94b98888f25451a845c89f9f3554c52b1105f4a9ea1467a93d90ab4b7528b749df21eb2117220deb2760d0e132b)))))
(br 74
(k 7 13 0x3f5091ea84a3c262af2b48f263118ac2c3b84f9726d15a5f15aa5a190b0344ae6d446624ba2a9113188a2ab947c0c4c9fa263094440f355848732bc9398c2d178a8859faaf21646ae44f91a4c616f536811cc785a654a3f59f1b1621432664e794fa1611798a22b9216f53fcda212912228bae52e0f2971dd4af3)
(k 7 12 0x54d1b40c46bcc7984294b11426362b4a5222b981820d6e2e4f54c509a1c2c5c909344b94f8568ee7315e7a8ad52a0e171b131858b98885912eb928612f3a59e440dea57952468c13fc3c91af5286a556811ac133c8ea96131b40c848c17a88d52bcd43211a224e71286799e4799174944451f1b49d82222598aa455a0811de2a8f0f54bbcc95a06475e625c9346c8f11f438aab572b1))))
(br 80
(br 155
(br 88
(br 121
(k 6 9 0x11710b7ac6c7aa3622eaa9ea9598c245250a4c484d254a7ac74849657f8ff5287fa5ca57ac84368ca41dea46d0b16703102544cb0766893a4281127206a2909954b25)
(br 139
(k 6 11 0x194b3262a4c542cb318d96e1266583bd441d663f526cd10a568b324e9e46d0924afd2de76a51334251583996545fab914a49849c1e66ff0a50ee8d419070fab732cc6af)
(br 49
(k 6 9 0x9b206849fa25e0f3b1fa65a3625eb983a7c2767d7a9634ed4a14a611b47ac343c9953657adc46e1246d099d88aab4cb4d9254548ab2d5f0b)
(k 7 11 0x15cb715a658712b60e41d1e4b87d1b56e9325e1de3641c7ec0dfe41ca6b2c83a2a4554a7a9fead22afd498848fd2147e9b6631b1fe81c847aa12579fe4269b155b9445b8fd23a8ac1dfe1fc9f131368468ca36cc62a9b06d928ff27e2acd81836a6c4abd436b352626d6699))))
(br 102
(br 103
(k 5 7 0x10913242c6c2141c6aa653d612f309f5988aa351d4189f25a526131d495e707)
(br 79
(k 7 11 0x32c4251595bf47e91565c0c9986749e07072560fdb18db1541d1e10b839ccb34292b16707345971705f42e0e41c1aaa71581a644c90a344f52e90342cda1fed12167fbd52e26d661363ba143b9367f99d4a49c0bb177acb445deb294744087799a065448193c960ef3)
(br 73
(k 7 10 0x45485a3620684a54a52564d9a31597a648489909b3fe06678aa3622b49257513462efd0a51952f45e12295157f91525e16cb2a28d82bcc5254860614a68c75fe2053505759a54474cb32a94f5848a096d9ac247acb4554ca68c745463699c9616f3)
(k 6 8 0x2167fa14cb19626d07338a7936670cacb37bcc22a41a0657859071964750b83a0c3d4d18ac0dfe1b53f2947f8ff2bc1c4a8da2560e8f24a7a8ff68a5de699))))
(br 144
(k 7 12 0x4db3c97a7604fa2c759f1b08d0a58ba4c9f2de864ae5e16652a4c9f08d2158252adc2794acf8d94114a6513ea0bd5e70925ea292f3cc1328d98adc98a7d363cc8a98246adc79a7dea063659829f1ea98a76b713ef352c0c4688d8181f62a52c0e5e19e8322a6794a9322a6094b0365826d3e5953f5b8932dc9f2fcc49713e46b04b2a4e2dd1aa505d8eb3de6ff)
(br 151
(k 7 10 0x10742c4a4f38e8a52e62efd21715068cc5fa1329b86c6c2664a8da1a8a82d29998c55fe12b251292666315529314a50d0ff94c5573030c13a840d148b93240c56c221681c54144994dcd66240e920cf4552659c6c948998ac0e1a05765c54869038ac1c9f079a5d96a51072f96652a652b09)
(br 74
(br 121
(k 6 8 0x13e40deb251334b6161ea7fcb62e14a59c2cfd8dcc43fcfd097295eb2d8bca44c8672654a20e7ad653f09)
(k 7 12 0x65a94aca344b93114b98abc23ca517caef5237094cc2c528295068d83883a2a7f0daaf29596ff1ea46cb94799629423dea84c6ccb096c2d177a90b05d96c5d7249d2d7f847a361307aca4c85a067e86714a8aa132b345962cc7aa13178d90b45c40d1b86a521eb1b40d279283992295c5d0b3fe5a84d660e9f21a4c492925938f54965a294b98dd660ecf))
(k 6 9 0x3fc84b3c455fe84adc33ca584bcc8d85299f1b8490d454cb7f892d1c86a4b178390979a7c46d822160e24a8aa36c1528f524a8ac1c1cc832bc6d32136731323aa0d6e495e70b))))))
(br 127
(br 122
(br 121
(k 6 9 0x9fa968bd8419e4fd652a4749f90cc46794619ca746d174a91741ccf20e9f66d3c9d8cfa5a7e296a62de8219f4b5051a4d48d164a89b6aa0993f96e539b4a92569f13)
(k 7 12 0x3da424ad0b5187b26436ade26c10f94c54d398ba4c466d353e5192144c9f60935146899bc53a9e8324e1cc8e1cd1324e832b94f4b4c898a4c831831328d6f1b19e4c94b25c9f099a59cc95a4c834a899a7d9a4ac85a376126c11aa95b99f4b5181eec34f14b3d86d5b94a1c44a975275105925cb72ed062707))
(br 152
(k 7 11 0x227072346d0fd53561227559592128c36c4d361f2a311aa0a1636c4e0e7516e4c8f9518590734c9b62628b1b3ce426522619699226c1136f390a9449906519321272b659137e91711729c9789995e64ac2363685a8d333cc85c4e0e95)
(br 164
(br 82
(k 6 11 0xcd4849790766a43330c125e6596e9990c2ca7a0e4765e909071959af303d96e4b9952f0735ba6d8207b235826526de67e86b116471824542e0f13)
(k 7 11 0x23a89a6ccd04f9f5e6147333cd134d8b944c9989f26440a8e9624c46bcccf266267d0f64c82eccd3e46b360f151e65348ea26fd95933196534a35bc2c8abcd134d8b94bc45666205e652e16a328a2649b8e867a04fa11d7313839d47e86324c31a8e0e4548ac1e6612e83a644cade161332f3f44984714b4c9ceaa33c991334b8ac1e2612f8e89b05b4c8e30789d543e87da587d898932347166c55e665))
(k 7 14 0x4a895996954989551c1c8a9822560e5299f1307c92b097e85bbe6360de6526c3054aa709b799827ea5cb7898592266d0ea6694a44ccd0fa66a8e5284a04216a53c87551be4b8a1294909b09fa109319e69f388208412f9ccf30acdcd4b3992679a2647212799298996c23e12834ca560f55))))
(br 137
(br 91
(k 6 8 0x1d4a5242549a27d0e225c4b99e3ce2b4b7aca49887d0d13ed7c22cee0e14a8d2767b09917652306767d7ac6c1955e4d83ba0eaf26c85a0e733a84b93c8d05f2bcda4b975ea8f)
(br 103
(k 6 10 0x304103614bbcc1764a11e9779bd42e982235323344c9f4f630441a64255067a9ecae114b315e36294991749da83254080ba92a059a5b11a3692af5478239ec1edea5d14a46b057307)
(br 73
(k 6 11 0x4249b4c9a279c9c47c5c8da4a7e8a3175e6771e646e76204b91f4b6265063cc1e4bb5f20cee01ccb22e8c3614aae4254baf547c1c276f5345e61c45d14a57839253f5073cc79b350214b073f57297)
(k 7 10 0x1fa2052ef308325c478b9e64ed1715340bce4a293173cdfa7b1ea2e61625de6c110932961839a23f50724a83bd62e4c5093d423c9792d4e1645d071fca720ea49a21ec6f15deb291319394f1b2a6b0a0e23dea68a5de699))))
(br 133
(br 92
(k 5 7 0xa322e4ad2ecb14ac10cd8a9ea4a8a325526584cb3054b07)
(k 7 11 0x7a94ac125e5199b0725e1eaa95181d5372590adc8ea1214a26d2e9dc959a41c242cb5291722e9714b0728d9b25a2a0428d36579ea1614955e4dc84a33a850c838389927e4af54aa3c484669be4a1ea66c94ee54c732bd3b14b4c84abd477528d11dd9a3cd5f258b84854b25286f524251cc56e1073114323906f50992ddeaa304ca554a0caaf12aa5988990e6b77ad2c4fb360f1b))
(br 131
(br 121
(k 6 8 0x12f8a92b0922e51bd44f91a4be2acd2aa529555181ac24d14a86511a352944f91a25533553459a27ca30954c91a25d434fb35eb29)
(k 7 10 0x92a132f1093d667174ec9da2e2cc52a4b3397899adccf5191722e9f1334ed02cf66d1413e67a2ecd4248bbd667291332ce2e22e31cac18e5e297598bccd3e4cd3b2c32f4983ca54750f6658d44bcea4a9ea5d0c6c167ae44191e24ccd28c830a33d8b34fd2e2e4c53b23a234689f2657aa8d6e2c2b92cca308ecd14618c3fcec7b59d2d9f1b))
(k 6 10 0x4ac4894a8e9eb1b26212b1b9292557925528c149441873294a337857a64b7a5c6deb171274f8a579946978b95242c29552c962efd1613d62e262b09ea8f1177aca5e62dc5ba2f6111751bf65709))))))
(br 92
(k 7 11 0x22a7d10b59b342aa8134468c54faa30c132d073c8d15199a1968d7a9170cb3f62f331315199688c2d2a9f0c13f66689b3c8994d5188ba770742d96254a344dfa32c3dc4c85a8e2210b3cccc85a8c7f847859633d52f67c4d82a5)
(br 104
(k 6 9 0x4a8957e89557895669eb1719a8b857c5e662bcf52545bb3677072222544abd45b93ecd83bcc3e83ccfa997a90313)
(br 74
(k 7 10 0x44c40a7c309023f463c44f63fc811fe24511639027b798b0a62ff1fe85921445317999ec751857111245e6c70799664a8165a945860e7983dc4e22216585e68119a42ca9875b0bcd228f107445e685b1e4a10b3cccf48a3c85b1c216a344e0e15c9f799137ebfe62bd)
(k 7 12 0x121479fec122abd2227e890bfd823cd4e48596a50813f497a2e204c79d89b9024d94ebd295e707063c84a35299a19a89af56608179a945199abd4dc2cfb250659e717167131670b488b727c99608f33043fcc779a9c8593b3ce523cd0b63b2d4af5))))))))))))
(br 101
(br 100
(br 87
(br 122
(br 123
(k 5 6 0xb72661234ba1c5c4789ace5221672d13539cc5324dc8bccd2f0b)
(k 7 11 0x3e48d8bccc608c31b15641de64b494c351b7f9511f2c18b899c9c868f66aa64435aa911228d43d2c41d1779a463fd238d8f39986d2627cc5c9187d4c5e7071824ce630d16b093c832a448d899a5917849f49191d8bad4d73d2162051a50d3310742e5a4cec224ea59f5396087d98c8d32bf1254f41f5222dd374b8d8355224f10e27e2e799866623c812629111eb523429b0d919fe8b892c1d09799f64eb1))
(br 86
(k 7 11 0x17f410f98d865848639391b23286c9d09a58a29172322e7307b0ff239398d7e25c732dc6a8ca87276859edeea121a3e5073fc3d9454fc36963f492a53073fc3ac24284a2a36970d438a29ff1742c93c35095f87b21deec107c93f177d8599273dd1c5b8fb3dcec49d3f14d93b54f7238693513a8b96eb53ce122642767b868996a9843ecf27325e163e43e4e7631aaf321a1f5aa434a1a2c8dff21)
(br 80
(br 106
(k 7 11 0x4348da6679c1c46e1a7f92d465254c60f4b098c1e9630ac448e0e7fa167e90742e66bf04bc8e1a08d989ccaea8a6125e16184737fc847c88bafe624c5290739dc760ef72928c87b7f81eebfa1a667b2769717f238682c4c7534cd23162f33de0f27)
(k 7 11 0x24e8d1b444830a4eb14da0e18d7e2fd2112e3ce4e454ec9439a4e584c122efd166b088760c368a4350921a83d64b110941e4e49cfd91afc7e982f7aa891a2e85d147da0f4b22e41de7279299484a1a7d841e4b3121b454247ca047c9f6b3a5891c1cff0c24bc2cfd2468b87b85ccc83891a667b86c9d7e1cc93898d4cf98daac83adc469f31726a556368cc2dee75))
(br 68
(k 6 9 0x1947fa3ab510b3e475a2890c2e6a156f941d0b14b90bfd6b3117e7b9f62fcf73a82de1648cf37fc84f75ac6442d8242e423e54b2fcea2fc1ee0e85cc485c853b25)
(br 62
(k 7 10 0x2fc588f99c90b60d14485fe26c4d92ebf8587ba44b183b545f849d1b31b05362ab392644e5fea2b04ca204913a88126210642991ee9126213183a7cdab16ac3483a160f70d989071233dc350b608fb42e422fc5250da588598d7f311f685c853a4f52251486879cce0f4b10baf8a198d238b84d97e8398e7641de73920e9da2e79c9d6325)
(k 7 11 0x4ba045fa62356428d12e3dcbf9886d48c9790a7424f254e841a748f23699a4e9b5a9aab10d59091b486c22c4f626631831ce53ab112535506918389924493ac4265ab219186ac8491599091e49b2169907b98c879d8b12fdfea2a358208ece52558a7441cb3a58b37ba463265))))))
(br 122
(br 88
(br 129
(k 6 7 0x93b54c63050e9f11d293253e92f11622d83498687116a6329a929e4434fac198a6c4292a10d3cb05314d843c9522ab)
(k 7 12 0x45e120c2870de43c5e1b3324a8c8b70b3439fe962cd314f44791959a0410ec116e43ace133526245d0721d66950e28e96192a6a28b2357d4b98be50b1b13e499192762ac8f79c242d47d6093b1265f464a69833191c34282a8a1286a4e764c64679c1cff2707b4a91e5588510d9d9ec164818e92786c1d262544ce328da1566f7))
(br 90
(br 123
(k 5 8 0x15a9319e8b899b3d174ee1a9712e4351b4997c25f1749e1246d1d81897d84c14c61a87)
(k 7 10 0x39a5c9892e8f0b78d88f399562065f1034365e734b9ac4992740d5641d090ff93a068dcc41bcab3892760c35367910d3fc979f840a5c1c44d4bc36664244d91eff039cbd830d9387f2123061a7c9949891eff8d9091314689b97c351d81a1c13d034387923ce619e81aac8f11e86a5ce210eab23c81acc4793f86a5d0295))
(br 86
(k 7 11 0x4252912e7cd548c929849644a90e7b8f92467b459034cd234bc34b391d679f249d032ce27eab073e481b3cfe4592724f5524e7d4bd44424f222c85a12975fd042ad1b92893aad1b848f70fe4f92e8712e7d13348c3d92e59d3f27a49e61ac1)
(br 89
(k 7 10 0x1293552f0745c48c6c22d323042ea452f2f12e12f84a5e9620e8ba5e663049ea46364bc4bd224c9844cb3e068712e4bd1708f3ac2c8585bd4e36ab4884bd2c85cb452d224b9f48ea16a5a1532f720621c86b3d1610f0310ef710b7b90e7f1ee48c7bc5e7a974093313e4350e55a5c5593e43c6c67c0c5599e43bdd2295)
(k 7 11 0x22c9f11d436069712e1ee81a1a9798a64264cf8188da350e4348f7ba443ce121fc489830d2965f8974ac264e182870ae9e90e7f8d89721c60afc38a6233d224ba560643436cc415c873550b9892e9510ac10f645d27a98d58684790a39d4e161c46b4353181a45eeab)))))
(br 127
(br 129
(k 7 11 0x24667d14a6b56423f48516e48d7ed58e8952dc8eafeaaa116251460d54959489518355848918cf5f92358d263a13733e8aa10ce6ac7c594fa8e92333e8a0ff236ad2642ad0b13e95510eab2fcea484a5a42b7142b1121508fabf4285bc856a2c43b90eab1093699ebf4acc43550e4c443b056a10f2310ec124660a7d5a0ff271dc4f923589270ff3f3d982875593f4c490b3d6e13745c8c93b3c94b057f0d)
(k 7 12 0x79adc9090d609234d879a6d6a1073b12341cc14dbcd6210e58d0c3d91958bcd56254cf12a9b19ead18221d42bf12a3f85fd0d9eab39c9c2553623ca2a7a9f119284959190687589562469f20e608877c82cc8d36559fc8b8f927b2343a2d5a27a56a2c3e48b30858a7a6742a0d6e254ad22e3e50eab2aa486321b67a4f4978f35398adce71b))
(br 132
(br 86
(br 57
(k 6 9 0x1f3434344cacc611668c8f9aa84aa5c4be1acf10e4aaccf9b09c421cb24d87110eb51d52ec110e2167cd5494acdee12655bdc49afc873282cd6ef726693a1c3dafd0aa1)
(k 7 14 0x45d2d0325e1b4513b4a6963dcbf8189327e4e4bd5441cc133e361e7070fec133e4e434c141e061a479156954ba6c24dee274799fc79a2e964cc2ad66f704d4952ad62b33067a67c6d0a3cc7b0e221542cf26a3ceaac1938b313a2843a9ee1b332962853a55bcd2e2acf30ee25cb33047b86cbc276aa25f451835586b3e0687))
(br 74
(k 7 11 0x10d206870f67c929978f98b9cc26e0e7c886a1d2eb51ee8d9173cc7b96a3ccff4d9386345cf326e8da1d0a21cf308797c3606b112621522262871ee061e6a0aa65742c7b1eef939898ac32b45d0b40c93a2ef34baac4288141d2e25c8c93b9ea152225d03276a5a363dc588d28ba5f1b4293b4cd2f3d43846e0f3b08dcf50f2f1ee4792f17161989538cc2ce6b3)
(br 80
(k 7 10 0x608c1a28ab08755bdcb126639a0633e4ebfaa994598b70ce398cf3f92eb34392740c871827314b40d224b89941ce6b70cf2f92f33d0e2335339acdee750874d93326b0322e939cd7e3dcab2c43990eb32fe3285)
(k 7 9 0x48a144cacc60a0618c9307790a748f42ac421465598f71ee655585991e65588b14e8b1040a1d2e715ac641833b2dc7d13b60962654e85126438a444c8f948aac26522b33a8195326b1564c8e2791614c89d6089925ce28725e9096221d822c52f38a6d6b0d))))
(br 142
(br 67
(br 129
(k 6 10 0x9b275632528a276aa19e9d929511574926d0719ebf4282cccb556aa8435535a88b1a086a90a4ea846aac69248e42ad13a56822c9da4a84b1484ca25c916a8712b56b0d)
(k 7 12 0x48d0d41c2c4b53547313b238388399e3992f6319f430ad2a96b2386c9c163197e82d4d5aea728b1225095a5aa5e1b33093c95fa2aa653542067a852d60e2b5274e61b1b056a14b516256b560e20f550ca4856a2c5ab731625a95b63868fd15a9c8aa2b5aa4c56b0d998651f2ad4f483cc4aac3636f7))
(k 7 10 0x86a0e33e072f21a43606b72ac2328535542194d5868a12628ca1450a6286b555627a2ae328559bdc3de3241d033e5311316ac34fab11234c606246ad354b586883c6c7ea0f2720e55c0d6242d0d20e2761b2706512ed50674fa149d5084ea850d4c56e55c0d7e9b))
(br 147
(br 72
(k 6 8 0x45c4952a7bc0c4a9ef191824b8953d93e26dab0d10312b07929072563220e6525483c94c13561ab1)
(k 7 11 0x24667ab491ac45f9631924a284591e49556824a939d8d591925799fd625ac1c17ea1949231236aa86422d4ab9892f24258bcc8f8972632179aae4b031215690712a2adab235892e07b33d2390ab42b9593daac3da0e91ac53a41d23156975a8bf13a33cfb2512f4855a5507f43873678732fd56652d5830d))
(k 6 10 0x91c1c948bf254b14e9aa2fe160875aa5e1b331625b88705a9e4e6b7868b50feb183c6c9189d8584ac340ef2331a756210f0d5a8909cc90c6c31a521de4a9d2370d5b90d21d212c44de16bf2555703)))))))
(br 125
(br 102
(br 121
(k 6 8 0xb949c2948d2c642af13357827662af15ec790c2c116d5508d506552b1d6623c8b31d6210e8b31ca4926975c931284988ff50a64195425cac55f15)
(br 72
(k 6 10 0x8a845e367b9bdab3114649c644d6328a9354556245d156aae48b94a1473de8285c9463c6432ac50e142278cf1b1fc8aa328ba5d26b3)
(k 7 11 0x2d442c254b97fc8d02a310e46d02b311b4a84692b1945572144815aa4c5291910b45e628cafcb951852c54b0899a55ab195984495e4557e5acc46a8d55995e5ac6449cf745526b910b57b46727512343887858877f87b42c8da3250a1c2850ea52367ba4d661ff2110b98943150876ac656a4552528442e4210e6523c4cb1cff8ab44859fe146ff10e9d135555254eb1ca23dd2613ac76ac656283)))
(br 127
(br 141
(br 86
(k 7 11 0x53487122b894621d555892a68ce4438b233e6a5052a14a67a55a32918e4394b10eb18a9354f5122c4d118e39a4e8aa548f926875299f1914d18e43d565218ed10d1a5d566a21c32ac44ab44589222c4a363d5672f916a9a8cfa293f4bd4a33ca56888933ca58c846a24cf073b1a967b21)
(k 7 10 0x232813454aaf12ab52621a4a58c843cc62ab109eaacb18c8712bc519aab92c45c9a2c1aaa442e50e27a6114f98c562e1828ab44a5c664e9f08b8ceb59e8b52c435562c78c8c70f9195322ad2aaf22a57ac5a218c4644fb452a58c8c4a87f438ce931612562a8ca8d7339))
(br 147
(br 140
(k 7 10 0x9f2b47315a52848a35562c4a541d8c558ab589396385a92a255633957c8c15b652d4a4b551213f4d8a92f27b639194d242ad52a8c5582a8d2b510a55d266aac4fe14b63638b529aa516a8a94b2152d5ef3)
(k 7 11 0x3045c95a52982a31e6af13e2bd5a79c8451922254ee14628d3f49448a327d7e15ea5182ab2c46095e9f68859e8290b446084195e75a0d555a1434912a7715e142af2e692892aaad79c54488af2d46395e51ac44f89f51b04ee2469f98e48d4657ac41b4b141ad67a0a3a39267527d7e14d90c543f8e6579ec4fb055b0d))
(br 99
(k 7 10 0x5c8f352c64558675189920c8fa8c3ea8b2307923e879d8a6c664647d46a55689da95e721091a651624679a2d6215b233cd4a15aa50e699162f357852923231624a95b433cd563049920c2ae865be473910e33a17470aacfd43858a5a1c638fab54715)
(k 7 11 0x5a887568f358c5424443ae421e96a58c8318c14fd2e2e22e9f14a3b90e13f4b8bab64251c18c93ab99c272b92b5479fa1c9c8b9304ce4895a2b4969829fa5c5e2aa31393ce2e4fc9f296a58c8a507b294c239ab49b91791ce41354f6b74b8bbce424dc8726e27d398bd2c4e64609990ab415d3248d0e20c7355b466f63048532ad3989151d5c55e3e484b102ba86934b8bbce2aaf))))
(br 92
(br 121
(k 7 10 0x304af15e4e54993bf42552e2555e63a97110872bc97a5c22d62c79986aa5c4bcbe4f191274b93f2c2a794156ccc3c8ce57c9c25cf24cd1657d2d0e21cc7119508ada0c9c5794b44a33314a88731c328fa4aabd6315)
(br 86
(br 147
(k 6 8 0x1238da2f2905fa8e559d6831511a3d9aa5898213e97304288d53c9eea30d1265792310e49cee6719)
(br 157
(k 5 7 0x12a58a97114643552f888679cc9343652f71298689716243b1e3333)
(br 167
(k 7 12 0x11b1a2f78bca433e7207324e2ef714a67c6e5210f039190312e49bde5f111294ccaf26a2469994c932c89994c934a9234cc9368a1ece10e5915e26e7988a542bd2ad13ac5494a6a126f79783ac56464a44b9eecf16268a1c689d66719)
(k 6 10 0x2be73172361eed18bca446c8b4392260a820d24fa8da31525e4bc2bd548a4bcbf15649bdc4b83dcae8b52a1cb2126f709f3a9e43dc8b328753ca1da228d5f1118246d23a88cf48c67cbe230d))))
(br 79
(k 7 11 0x8f92d4e62e57d2c28e33331170c687a59234dc46c5e731b16353d171163fa1e3608799d1d175189cd9c59cdd1757c54273171398bace96435191159191585a1c8ab3e66970456b2874685594743c551225d7e2460f28712ecf97c4455897678c11e68f15a7c0c8191943417cf21d58315518518a36ac665e3452f2fc5f96486a5f350fe43956b1918972bc29515a4a8e2f27)
(br 72
(k 7 10 0x873dc3292ea313a4bd0b51d5457a064694625c819ed0b4a8aa9948686daa9d44e616957baac21d0325e5e25c4bcbc99915446067b4a8a2c5c97c4412b331674faac65eecf13b8886522f194a89cc64fd9a8af12a8715f178aac425eaa2ac9712e65b087b8da4aaad1225c40d0e2552e1b5eeab28e9ed5)
(k 7 12 0x21c1673b43a5c43a8c2cd2a519ee931ee2325aacd2a2fd3acf1113293340daa07f43accbf508444e6f740d3a1197ba3cb1a768b1151cc98c0e2287528979bc870958ac2c2cd1543b55461fd0324ea320693bdd561fc3dd6b42d0ea311625e43afd3acf043a4e68cbc93afcb0bdd3a49cf722b1751a4c2fce63f8454e6955786ac5c87518af182a37baae7275)))))
(br 87
(br 121
(br 88
(k 5 7 0x25632c722aaba2e2328aa558f310505314ab1e2a262ab14a4ab1e3327)
(k 7 13 0x24e49caf1509f93c65170fa2d488a95124d55b3d0fa44519222b514b8ca228aa16a544842c85c558e9122b1156855c5542870ab11b454480e67b448cb254653a4656a22a92a332722b315092727d5a1ec9f0ada298f0b063c56662228d27e3e4fe168752c84908c7888c78c91514b4f89152d2152c664e45c8aa2e2964f291194f63e25d3f85aac2350b52b1e6295))
(br 79
(k 6 11 0x858ab8fa5c8d92e9c96290a96242ab8acdc54e2a346731722ab3890c8d0b4566e4351f243232430b4b87c93d3465a90a2b4b11b398bd145188da2ad143452a6b3d22a52a6b211322862e55ac64727)
(br 85
(k 6 10 0x529949894a9513a4a92752b4440851b04b1468650cad14e96d565314a8651828934498a54eb3912a254a6232651f252a54d1065589ee3e52b391a24e5154398e939277bd8d06216f721d1749d4691)
(k 7 10 0xbf3dc1cd4aad0a54b8ad4e58e14b1929b0d938b10569ce76495552334f99bde160b2a50d13a95a58ce62e7b11942d024450b6888ac2c52ced621f2a52c4448b18ca1b3b42c2c52a6891906558c367619495346175548813b0b48c86ced06b19c87b2432310d299661ec6539cec8aa4e23e2bd162e2326531c8c8b1c84f7889ce764854585a955a87))))
(br 82
(br 147
(k 6 9 0x58c8c4656231d56911ee589462d50e12ac70eaa33dd57470d160a7c90850b5632609193052e30458c658ef30ab8a8a1146438937bb46523cd030f79495717908931ef331568da0e32ad)
(br 157
(k 7 9 0x871213393f43c65170d1489191a2c1798954cc9f8a2964f24a4ab4ac855a970f3449a24f43992e2acf321568ad1a32d1561cd0e4b89779c861611e59bcc588879987919e42ad8cb1c858890b141b462221721055b1c48a1ce61649924c328ae255aa834bc455af7)
(k 7 12 0x1ee58b4452c55c5546445158188ba16732328540dee103558f24ab1c455127c92aa32968ca2e1ce1681bdceb471ee4a842d467bb458210687119478f731d56952856631d629109ba2e43ac51622a81d1d17518d14ba7c35515588a13452e4651522a5893f90c2d8ef3)))
(k 6 9 0x68a1a9f1aa10b3d22e86bdd82ab08accd0e4553225ca3282979aa8722ef74987f25c1ed06873dd56ad26245e4a495318a86d22ec111760895156d591d449ecc61a24ca322ef731e32b1))))))
(br 95
(br 86
(br 80
(k 7 9 0x8b4cc338634ec9c4b8fe3391633d3b032961267393893a1c33c2c43b3e06ff0b11630da28ff4362a24e63456aa49d330fe2ac639386367c0d0e0c69339c2449c7fd2d093188724643a2c7fa1642d238a8ff9398daaaf)
(br 134
(br 96
(k 6 11 0xa1a47274ccaac0d3a8710eb107321d3aab0ffaa90a2065464ef5206ff3ca7c4e5271f46914993d15fe3fc17e6b2712728a7294c55728d)
(br 88
(k 7 10 0x13349d032aa8a88ac9d3340d0f091430f32363a06ff021e7e7f22a8b46915117238c891c9c24cab21e4e7f07d30a2eaa31cf7151a1c9c525068a8f7331172314991c0cf2f5049c9e7e24c45ccd038383fc9c45c0e4623446a2c459e62ab9)
(k 6 10 0xaf3fd193d8b742c7b9f82665ef53fe2a50c8eccc51d3b42667196787b0a222d3222cf6f50672764e63bfc3d932af91c849384eb3e0610f27246995784994340d9e4f296918afaa9ed7311)))
(br 62
(br 170
(k 6 10 0x93c44c12c488a12712069490342cff4a62a84891d2d0319e4f92727889648ea120f53fe2a8498682021a760f1d42463c55620f53fe2a84b3d834908ebfdfa4ad29849092bd2931c60bfe2af9)
(k 7 10 0x11128a6a9297a9648491d117155891560d244252e9c8af8abe46093b50df23d4ff8ac843f4f98b9453d61222cc18a93d3e62242481bd481bfe434b116292654e8b16383db555e0b14a6068ad2572304948f21e67b217f903454f9304234797fc85eb230849ff213567a928485fe84a1492bf440e3a19efd93a1224c85a8dff15a4891a670742c0c2d54f8d567c0c0b2cf3988b2bc67a8dfe63c55eb41))
(br 161
(br 44
(k 7 11 0xc749d032aa5b8c749d5555865454c150460d550f090c133e062ad8eff2bc9490b40e3a30612514a5a0693d5448e8a6a92f48d27aad7440d2767a562222c8d1169310b3a92722caf88962958aae43e4c1849038e9039082e5169f162a0a5445a4e2af5)
(br 35
(k 7 12 0x12740c818b724ce70918210e45b060622d8eff1fe43861304e60f667a47212c5414a8459848ea1231e2ab113e45b043490a40d1a3cc84be45c39c549fa4f2323a8ad54e2f51323050eaf11740e5224e4e9190924f112471d11b15ae9091631d126458c12c51b15a49155041e62ab110e46916c19a8cf0ea49e2258c552ab9)
(k 6 9 0x2acb723a8496260bfc3d932af11d58915608d531e42f51031cd1a4491507b97eab11426ba1fc7913ec122b419a9092c4468f2aac452ab9)))
(br 170
(br 44
(k 7 10 0xaf0cf2ac879384aaae56730b94b92b7b8ff12e39cee4e930f52e52e2e58e5784bc747a90f072be4f230cf8a827ccf24e2af58384bbd51d15f158584399e7113ec184ccc0758ea5d6e3040ee3cb3d72970319e4609d5728b4f88d5588a9c483a3b112662229d67b050f03)
(k 7 11 0x974cd270e30324e998559c4c1819330e230cece70918e30606ff0ff4c90eaf08aac4752462c62a79063ccd238aa5261a491d454e211a3a98471246b18cbd44ce324449187599abb19229199a884a2b3322b0323a8ac2c85a0723a49092c493c452ab9))
(k 7 9 0x10324c99a07412a64251599a0737212445291ff155cd849993348e4e11a67c760657884a169321242c938accc4591d4550f0303f917038e857916ff8ac8d734904bc9cf74989f22c871ec4248ba0a4e6616e9722cab23a67a1e06172972bc2750e55c0e46f5))))))
(br 79
(br 129
(br 80
(k 6 8 0x12526e43c544399a49e12850ff42b049390e10e5218c949aa9b429093fc8a8eab96099c1f61233c875ca5c3e909334cf409aa19f150cf8aa3ad55c833cddfe8b)
(k 7 12 0x60a6c0fb554e9554ac2413748cf2aacc53a0f3310f31558982ff079127262ff38d553a043839e5622149d60bd47a92a5051298b34408d53e888a7419e2ac110260a22445234de628b4684be631524e91dc488a864452398cacf211267252970ea3e91a8b044c54eac126226315b1ae279a09270ea36a23311171506120471bba4e4552342d0e971774b894a8315476ae93b3c0f315469113ab06aab9))
(br 81
(k 7 11 0x10d93c8d07107a5895286919f64f314e90d60bfc2174f13a5f9983c8ff96a1299121919238387d67a744eb064ef51ea1852a2648b985aa0fa97225023447fa242532768c1d3acd109959231ff1741e961d56321285d3e660ea41cf295107988d51d4d6890c17fa1a83a12810d148c8643507a5915849f64eb9)
(k 7 10 0x50c3442a2a2861b1d0a142c248ba0ef508ba0ed550b34354753090941d9a247638aae44ce127a8d11099990248c91c1daaa1668b18cf2192b455074369723109a790d4264e0c18692b84c9e2e53c4d61a84c9d9e4d48a9eb612627ea128687d13438d56165343ccd7297)))
(br 142
(br 80
(br 129
(k 6 10 0x13343adc6a87f22d7243b3c21cfe26c8742aac519165b90e2dd2e678b72188124e7f13a8755d5425c673a927319624c99e1727f275562748b24a7e99d0f23)
(br 153
(k 6 8 0x2ca8692c2caaa3309043a5d6e8b87521e46fd10e2e4af21e7e10e859892725e46116b921c3aa6d9f0d)
(k 7 12 0x22b232423562b0b08abfe8620e24cab33e132b51d5c21d2610efd436460fd5ccad0b21a21dfb234b8858ab7ec8d5e41d473f10924b072129749849c1ce62accf20e7e9fe9395897cfc55a52a082cabdfe2ac3f8e69384c54cfa18578ab10acf4ec3421947071a28cbf64727083a4b2725ccd49810a595bc1ce60679fc9d4d83fc9c975c99a93172a31535b95641daa73958af24c42a8e16f7)))
(br 88
(k 7 13 0xb527e20e6691a7442c156ffb1c8d5e246d563820c3fa4cfb0b7b8b51fb2399ce4275561b52618e2c73b3fa4e0e2644d8f5435564c9fc5590e7fa744d832aad3a4cabe47271a22bc8b31c6386d5791745ae51a24c4cb1c4cabc354c73fd268b3ec5431d274cc83bddea48c63a6463a4cfa8506d2155621c3190e9b10d3f98e45a643f90a4eaae4703)
(br 92
(k 7 13 0x81a1c889125542ccfd02931395051acf5aa5c44503206f724e4462a39abd1aab1a222d038890725cd54092740c6aa061a2d43f60620699bf5111c62a5aa3458dee4e6662ae067598a6c4492e12e66a049ca2a7d20e639ee754983aa2556a31a20ff2791a62444839ead14b92322268c1cea25d314456e1fa81d5481cc4919ee075aa9664e10f5581c440fe39a4c4b8e633a1c759385921c7581b459e9d)
(br 90
(k 6 9 0x26e6a9ac3ddaa40dff310d59884db54ff38c642c893409314847126416526819b8af19f2719f037fbd44c53244488a645192e57a04ca214d524667c844ba04b30d)
(br 78
(k 7 10 0x40d07444918ff336ab190b78382ae07556792341d0240e42f519e918651035b903679662241caf12740e46ab40c345b932264fa1ee99a06b72c9354947ba6696b55123346aa6c7d0f74cd034d9ff5509e83a0640dfef538cc448d335784fe1691abc3fd239cb1c7e8cf48dff271364387326c87aac0d56d1)
(k 6 7 0x31d36ab1553e9ea2628966a8c32912444eaaf1034b826e067f558cd4a4ab31d460c7859ff6307fc9d33aa9d55ed1))))))
(br 149
(br 92
(k 7 11 0x81946ff1aa40e228aadc2353a4550950b3c2762228c498e23ba74455111aa6c68a56622226aa8cfa1ef190a3838cf2de0715509d44e89516e49a744692aaba19170f78bca45b9562d527090609fa65a4a5315508b522aa127488a343a96b411f4455036792722ac721696bdd265591558a566219e85c244b89363a4e2ae0711216589036790355c56aa59)
(br 102
(k 6 8 0x811fe9910b988958ca4c4b9464c5324c526b50d5989314b8ff4c840cce3dc7340cb3314eadc3390b5188bc1d16408f64c926a1)
(br 127
(k 6 9 0x20ecf0935089d284c155883a4c33b3d472706717e624c982216d1305561094ca0c9310941909499f562c70a5cc45b8e633a86421564ccc4c133e1303)
(k 7 13 0x107142ab092a860ecf16e558ab4a871164b1284956a8ab8a855b1d278886792931eaa96c55238382dd2ed5232232aad8d566abdcc7858b72ae0731096a744ead6622d44ed0b33eaa9d8c8992c41ce622caad2a2dc98aaab13e855a145b95667a745b881679f4938855b927559cd4309))))
(br 156
(br 58
(br 92
(k 6 8 0x3d53142d170f7858d198c64918a331e1612667d0dee24667d553181c44288c19a89b688a333c57aad2b1506a93f8a9466241ccf1ee2233d030d)
(k 7 10 0x16b0d1323448cd5d3a4356b311825a891c2d0d63855c5467c36060fa4acc51926240c3546ff085a8c4b956d14c893bfcab6087fc8d0d4643dd5641cc151c2d3af5038c653a4656a22a85bd51922e85cc546cd0ff4e92a50d331438ba2aff13196ac61ea31e632d51c2c7a8f58a9313d4f622af50658aa16d17fc8d323e50b264988ff91a747a8a385b0556af))
(br 51
(k 7 9 0x42c103237fa744c6167fa1ab51fe20646b9091c1cff10d46ae53a5051948c99a4e91a341f646ff51b3c173334d93342caac0d3ab721610e9dc8d7224681a1dfe21c8ca46ff4e842ec73b2764c6173313185c0c455035c9273fcfa98c8d36b1)
(k 7 14 0x10320e275627d1265599e3dc341199dc1d0d99a064dd031aa4ecce1631cf61570b8acc41ef0b2621962e43a741b50e9558886a628d16d4c6169d1ee8591598a5556af132558499562359e3dc9e1a0a3a9b3d3b15e4ec8e0e235412d4b724eab15723818a31375596f032bc4c9568cbde16f50998a8b7838a3102af3de16cd042d0f63216b15793b2df23638af1ea68a629d19eb512357ac64e13b0b33e06ff)))
(br 65
(br 170
(k 7 11 0x24eaf102518af2ada2950fe6388b25d6e334f52ac83a4ecf42c63a4eff51a647ba4e2167fa055e42c4451b271fe849237a91148d0b3fe630355a743fc4ec466220e3fe632307146933157a867a74d50cfa58cf93bfe3208199c64305eb231114999f2786ad49d90799885abe4a3fc7acce4615f0b08b7ac8c63bfe2a24c1fb232133b63a1c849eaab0ab7ebfe4eb1)
(br 134
(k 6 10 0x85bdc3d8b11ecf294ccd15247270c15589510e55d2c8ca47271314ac5562af19e8aa4eff16a1fc8b4c8ab4e8438f733232f729b2727e3cc5562f5)
(k 7 13 0x66b4488a168a927455fe495156684b5ef0b12a4cc55eb4313658893bfd3a4450742d1513aaf0a327616cd24eff448b122a7f99a9910742eda49dfe9d68858a6c3f916991fe9d7a8cf15ed51ee3fd8e57aac639fe42a4e26caf8aac52b310af4a87fa8d324e92127a7aa6292d2c839fe851ff271fe63c55627d)))
(k 7 11 0xc725a262998aabc7b911939cc42e5a45d0b8a92d15715639177b8a10f64cabc5795939aae4f430ab86916639112c64c696612161ab3183b34fd07b86c9c50860a3495285563d5331557c8c2dc39a1d3a508a10d5989ef0723263c2c63c54509291e6630d4d898a2a9b21c5090b14298c35327b57ccc57885cc59a7f8cd10b98bfdaa216af2e5563fd9ea3)))))))
(br 90
(br 121
(br 129
(k 7 13 0x30423541b1b34b194147bfd114743591e23a8759c2466a12950d523c8766a42116d55563a10e5ba4e8f24f3723b5584a849086aa1e3a47447d0e5bc85fe2accf25690adc509662ce868784ab419f274dd1e08d9e9ac954b8a1117413051d24e8ec245664e2ce471143ae42ae824bd2312e23e6623cb197d062a117418e92f1574110e4bc8c52a8647cde42f5)
(br 87
(k 7 12 0x49dfe83a2a1632784841d9a4751558d4c49d1d83b5692a124e4a9273fd094469652642ad10e8a88725556b908990a0e14b44d1423d132d889330b3a5c5c4a9125c95647c9e133d1025881fd574193858a832748e2a2c63a184c122e45e9666a065a3fe42f509540a2259843b55421aa819e92742c4694aff09ea95fed59089b2548aa3c3566693a856319)
(br 147
(k 7 10 0x454a523ec155a1c20e2a445215293d3d5192229567a3c84915668992c5ea254d51ea5092ab14d8484b2ad21266a54334b1aa91547bd48ca0e4de12a1498474b18cbfc56c2458a4253612f5559fc339aa1033d49a2a3d4a1968a58c840ae4954662219aa1204a50e62854a43972cf26e5ca4c4a8f54653d35aae1297)
(k 7 11 0x21c5cc54529731120e5b896c1d3743c24908b9214cd8e8aac1e2aff0f52e62a8c93721c8c95ab711e50b3e13331218e972454b966896a33337a88145c5cc647a92d2859b1519b1d8391d2e6224dcb0a928ca844399a4ad5497871668a5266424a8f540a3c3d6424a85b9428f2ee7aa04b96687aa7b2d4dd0f3f2563d450a942e48750b3e5e2ac7316650a1ca58bd2e1297))))
(br 86
(br 67
(br 80
(k 7 11 0x12121b4549c117157ca320a3a5a6f591266a99f4590bfc9b8436c74bac8b385851a3693a4ccfa0867cdc19637557cc2419f371333dd034fccb0d1151ceab1b10b4567e8da06d55988ac6c67a472740cc71d)
(br 89
(k 6 10 0x4444cb544b93f46cf7499112068dd0512243371cd3215625dab3f46d033dce31d06990982f508dc44d22971b24d9e27697c6c67a421ce23374c8859c55709)
(k 7 12 0xa0a965122228be48ea421e62a88b3c4fd56c111d49cd25c840e3683c7493a3a5cc44a247467c2515389835510940d2e608ff7c87fa465122451b3c8d95e51be4c625cf933d2b1f12333cf248c97246cf348f54754b48ca2264474af328cf4ec93c8d03279a4679e45c89348e3a518890748c22ca3a5a465f25c4ab3ce233d830d)))
(br 87
(k 6 9 0x49cc7111ff2108b1de96918f748616247217fa64868869f31b1f31f20e8a9f333a589722c837b87920c8fa1b330e68ad0e42b7)
(br 92
(k 5 10 0x971eecf11210d39c9c3bc0cf74692e19e4bc452aab0a3256822aaf719eaaa5493c362293)
(br 122
(k 6 10 0x23245d2386a5c5b9571523248e1acf10d67d4449c51b3cb77f9574112b48d27519eec116e27eff4995622a930e6b7206aba189709791a4c25d1aab2dc50d339ba46cf8687ba4cab2067bb3d6721)
(k 7 10 0x9324e304ee4baac265564b92649cb351b3c9088b3cadc48d3225450a227cbdd2621a7740c919832725c60bdd5629679212a5bdd6e9b1262dc5ba4e81a6cf25052a264ab0e645adc1fe7e9307755841b3d6f0390886942930eeab11d8b88dd7d23338f9242694ab3d46ff)))))
(br 142
(br 122
(br 88
(k 5 8 0x40c0c69b21cab919c45188da3d2655a1421e467c83fc6cf72bcee3e4a197d0699)
(k 7 11 0x434679570320624e36a8cbc9195e1c51648d43938f9436664c5518d94181a1c33cd24c91b3fd41308ab33ce24b5192473912655d447f9574140a8c96a32206a225cab26e852369ba6662214679570326e5cc1e82f70899c93340cf746c8da0d3228c972ace23fc19e1a7fa3723106558874b8f71164152cdd0a40c81bfc448ff308e28f2621c6470d4d8a1a06b721a7fa4c52b3c579ee4e63681aacb321))
(br 134
(k 7 11 0x1c4f7484b10b15786798c67a3caecfd0e65038a659e598712e52f3d11b438872bd621668710e937bc1c9387ca4d0b7b8f91f2938d89399a6c1dd465c8519c428c9738cf493a070723640e9246ea249d03888b121642654384f64f431324bb555e2644ca8c49a1c2be4e81ac537230974f457ac42c67b23938b724c870812850e21d2667a8c5790eb19984389b4284450f3f4bc2def19)
(br 92
(k 7 11 0x40c22c7f27e84a5d2612f0940d9f2f08b46dfe49c9784a0650c5792f0b0da45c0eb224eff1334bc25039ea1c859414490b3fd021fe85b548588143c454a2748928498a0e37a467520e919554ba052608f3b9d452a464ba0556a30a4995421fea325d021fc40a5d0908150bfd26cd13f33d07a088f25cab14225d02932e8ab38898c1c1d557036a89dc2c49c9d5d40e22f7)
(br 80
(br 170
(k 7 10 0x3fd1916e4990f0710e2c4875b907679c4849099b9033e63619b2b10e9b7f83fd4666cb49383a644cd1b4384bd5c43ccd1b668a57b8cd19f277f86790f418190319e4392681bdcb1132408de3fc6543b360ed5)
(k 7 11 0x10742d0348c669365790793a067bd4c4399a42c66c1d5e33d079390742def370484caaf3de1612f23818669bc7309393a067b9960ed50d53fe562647f93346e16d54da0f3125e85a0e102a52bdee41c21d2667bde6e4fd277f885a0ecd4cc83c9dab19))
(k 7 10 0x484459f2a33dc41daacd1aa3de6f6d08f2ccff90a2226290bfe4640c3fd262959e2071b3dd56852068dc443fe367b8439566181b56833d2129793349d622c59a2c4cd41c3887158c26a633493c1daa2bc3355e51cfd277f83a99b0b10a8895e66d4def19)))))
(br 149
(br 122
(br 44
(k 7 10 0x1211318bbdc7f8ff45d1eb112725e42455275893b2174d263177ba4c24cff40e4240c9766838a74a0a3dee3dd0358adc90a96939ee81890a2c4993741bdd4a4dcb94bb3c3e4f240d2312381a35413e64249d035890b40deeab)
(k 7 11 0xb119e559c445d2628d035589311593aacfe4559e484f7116b15bd0c8d89924ccf2dc4cac5fe24ccf26431ac53a49ca396f033dd5731099308e2295821bc8599e8bc25020caa558a3c588b1388af98ccf1fe67a2e7ba4cb7a18859629d22f1b0932c63633d46ff98885a8c20616f723226d15859feb114d9b9ee4c4812c62e9322a84b3d1e67))
(br 92
(k 6 11 0x24c9b1567f2844c51710b3fe2e6f216ab5199a4dd41465ee8f0a38b8a37f8a9a83093dd263dd9e6719a2067b92ecf1037baac7ba4e1259)
(br 102
(k 6 8 0x8ca3c3f9aa518d54bc2c294a105098d4b1947bfc12f3123d124c48f4a8f7212859fe8b99d429324211b4192f2d0e64bd2e621ee9b0ce459eea525e32b7)
(br 82
(k 7 11 0x12641ac4445071f081519ee58a3c848b71093fe829199e3e4dd1e1eeb72167f9467ba3e3249c81adc42d03a68ab54d1b889e43b8672ad1ea32322dcaba5bde628916e49c49a1697206b70937fa06cf9088b99c8b589092366acc467c65eea1)
(br 77
(k 7 12 0x1091fe84c7c951277f8ab2c613191fe0c6b726612a11623dd6e2c4f7558f72647ba4c4b9037baac0b2458cf1b40cf24b54b465eeb744840cae378c6b120e939ee930b18189d46cd57badd4246cf713a7fac47fa644baad2b31)
(k 6 10 0x10b08f448814a8a349d42930989e51225d2aab04e9e51212e49cbc7cc8542b71094485bc25422dc4c92655c9d031562856f4b9885ba84a3126558ab51cc63212a9319e2566245ccf8ca8cd2ff))))))
(br 156
(br 51
(k 7 11 0x4344996e91890ccd1585cc4276818688ba1691a55621630d2256eaf20e12b150e258c6616cd09333e1ab92869189b0b18ca4e4e10eb11264652358a563623248d2ab15782629567d4c226330b19eafd0c8fc8d46ff115919593361620f1b0cd48647277f90b13b1b5b9274cc7fc8d9ef5)
(br 65
(br 122
(k 6 9 0xb72aca5946cf42c8190b4ce2a8dd644860646d273fe1a85851b3cab8ad0c48e0e10e519847119e817f8a3336172d12e93)
(k 7 12 0x15649c341ab3386a064861642e2b310b78384acc519859171434cd0b4ed62872dc608f9306da8aaae1aaf2461f2a324649c84348f94c9274fc49c6caf309032bd6295989630a34095421d46691464a8e228c953489558cc6322333f49d4b22a67c0e1aff0b7839151626ac66160e258c65fecd))
(k 6 9 0x51abc51bfc28d5e08f40a8dff191460e2a37f8a357c341169b27455abd0e16691a0498a0e37a469321aab51ae47c9721c632cd)))
(br 65
(br 170
(br 122
(k 6 9 0x9905592767bdcb2812461ff4b1f2cd8d886d364e534998aac446c58a8327559094559e1f30d2971591b0484a322dc7baae361630d919314b46d25e164c46d33dfe28c46ab2873344c90e55ac62a71)
(br 140
(k 7 10 0x24cab2167bcc4354d298abc4096246cd51aab150a167ba94a5a2a10e58cc44a9a4a58d94d93bfc3292a1fe5b99f4b216f750834b3cab0d285a1ce24549dc9c4d90e7158c243dd0714238c2e36284b17f81c676b721c99a370b0a18dbfdaacd)
(k 7 9 0x2acff40963090aba69153fd324556210e55abc4e9569b88cc4334733fe2a16f1b20693bfe122373104999eff93c24336165050b7fc560ea11260ca6923e4563691d1527579277f8713044094260d4c8dbe48d93b3fe4e8aac6130d)))
(br 122
(k 6 9 0x83a172d15e7f94381c847fc648ca4648e429392349c50d8321329037fc349684395731a599a40c479574390818c794d95f0d2ac8192115741a1a3d6315)
(k 7 13 0x2ad0d1561ccd52ae2b3122212b1198898add0b3de32485452daaca8b4b18234907305626a9115868a6586843911305570d938285aa87142b72ae2aaf22245662263155088acc50b3de32a52168c8d520e81adc2d6d598c2e2acd0f990a2a29b21a582167666c667e938a5a8690cc498c3606ff)))
(k 7 12 0x444ff10337a5a206cd9ba9628d57150ff968f79889b21ca310eaf8aa8428d8220e7fb5440c8b2cd0e51b0682146d533c3c94951aae6215e51c552724ef72aa98c0e22b914628e62938af28dfe1fed5978af28cb342cff6689899b0b7bc644cd034d933247272630343852e2b313fca59159199f275188ca62af25e98a32b949def0d)))))))
(br 85
(br 123
(br 129
(k 7 12 0x7aa347aac47ab54488284ad48972c1296520915c85956c9c4a94b3188d4c4c643471ea246629589b3d64b0b21242442c74a6a233123b255292a49492cc495c244c50a2dccf294a7a1c9b928a533dab1d509211ab1d25725166b1242c17a8d50d536a4488893b06520db11989d47a94a3d5494c4ea122451646d6ac757341)
(br 133
(br 140
(k 7 11 0x912e47b10950a242c29ca75ea15e832452a27436ae4ea21c289429b1629142cc44da3a3a97213648d553f56a5c5c91d15b1113948ae50e244a12727aa12ad122b939acc4dc95d05ea4dca0cae12545414949fc463a5843a842945074d0832452a2cc4662a5)
(k 7 11 0xad167394ac59a7325139989314494a24d2e1425ca22871725295a509cd671d24a5749590a2cce725529314a92147424d632ccc251c95424ac9cc75724ad39475eb411aa574a3a567352895a964a09b2bcea2bd062cd23314a851a1c9b08330abc356aa98ac22be4a73508449669123a0e65995a5c4ace57227495a94528578e75328e62599d44e87352a0c989662ce7228cb34ba45eb2d))
(br 149
(k 7 11 0xa12b63a4753612b310a18ea631952917263191aa52c7572fd05c9fec62964e19e4526c2790aa52aa96aa62962efd4185694a25d726790c8e9f2a09538cd8d262a68ec6541518508a5466635323e0db31304f9aaa764662f6115a3e63e506623e4529f2b750bf4e709)
(br 141
(k 7 13 0x4c47c982af3d4a521a6795f988f9224c1579ea435733906acc50d9d9f2234d58884acc498bf682504a091198a6b538c84c4f541887369cc1f2839d8832bea74b07aa0d8223ca5306a667c9eaa1d4d5254599830d262f99ca4419f0d1ab113e6763d632ad139afa763d65a166a12e6831d)
(k 7 12 0x4f44a9ea56ad75515b4d2c2568555f361b1c7c8eaaa1655a5548ea241ccb2ad9295514b25c7348a54474e6b92b449c614188d3e4e7638fc444185891ac13e52225e3a19e9319e609f27356c348e9253d439cc52317)))))
(br 129
(br 145
(br 106
(k 6 8 0x58c742c53d63886cf64e912425253d93a945183cd1ca7cdd273f8a8a54a0a22794bae448a825884bd9c4c8f24e97e42f5)
(br 183
(k 6 10 0x1214f410f1f68929aa863c7e7aff09ea1d2221cb14f4fe11faaa1d46b90a33a83c962c70d136a1d2209d2c53652a0c43946750fe2250e63a44a33124a1d52560a52060cf50eb3908274a2b130662f5)
(k 7 10 0xa52442c63a23a872c52225ca3528770ca52a1c43a5d733f1274894a1dc8715a975c8b17a9e44894a4863a484b17aa742851b1a29d8e890a74b113b1d4d88eab492ac52215a79142569a28728c599a256943215292110e4eac5ea28c7f0f33ca5d7251)))
(br 160
(br 96
(k 7 11 0x10a344da9111521537311a248915214689d46d98bfc4a52149d5a075399222c72536a1ca368a941d55a2aa8750c244d4ca2b54a2228fa6aaaa1c2ab1f43a8cea25c56865aca1c1d692a38aae428e4a8a893d1c52b3e42f5)
(br 132
(k 6 9 0x25495bd44aac48894621ca33a9434aae490a4e1e685438855ba8449d4259895a4f49554b347ede1215b8a343c7c51a430b087598878a9fe86ad)
(br 60
(k 6 9 0x4c44a8831b64e910b750915689355148aa455aff24a9eaaa22331a392516e4acc4a19592122a18f1f28642ff56a942c5e695a424de2af50ff4fd1b948a4ab62a49c554a39e71536cc622b9)
(k 7 11 0x4451d1ea25d4b2122a284ad8e8d123aad13149562434884aa5ca35288f2dc6a9fc975ccfc5095a2841dd464a90ead7f915163314d833dfa1b62aff1631d4893d242ad16e43a442b50a1a26b48b1c1ad8ea352867c9c36a1cb706d328ea33c6d6a9fc49c878ea8d731b))))
(br 88
(k 5 9 0x34662849b456acc388ca568569e5eac122a2b52513af560a6c56ae41eac12cd31a89273d64a91)
(br 144
(k 5 7 0x27479b04a518250a7c9882ab05fe455ea3ccad52a34d5)
(k 7 12 0x912e479a9448b541fc975c9ea7988abd531a388d7f89fa22b92b45c9eac123ea5222d59e9e47f931a388da1a94a228d122d59e8c1253471471eb0b60a0c859aaf30f24e94225d829f11a4452585836ae5aa1b50b68a46b287166528599224ea1c43b1e86084a4a49622878593e912625989152b1c888ae8f9251731185a5eb20da4452eb93d5aa95)))))
(br 81
(br 145
(br 147
(k 6 10 0x15a304b17aa3a9888d2c49f474d62b51d50bfc8c8d1466620ad295065f9ebf42b63a3041e5625f7a8d557856c557227d471194f9ac63a4d230d)
(k 7 11 0x1727a84fd2dff1714a21b3f1031d5ca5c2728ac2d722850d7f886c6dea3f54313d59da31f2850d2728ac6e3a8721a0f544a74a51d45168e9c8a1142512963a65438255ff4b12b1551c8fa8a98ce62eaf1a286889254869d4a5988d10878fa2448ab456c363a2b5310834492a4555b1f0918ac35fec7))
(br 140
(k 6 9 0x49d72fd24e54d8e33d4b8bc24535219385894b3163bfc424af2958e13584a1c8489198b1ebe678506c7271624895ac77fc6c8a88f25aa515784a5cabc5431dfe25e3b3fba85698eff15b09296430b)
(br 150
(k 7 12 0x1fec72120ea4fd24f5255091eb1d7fc9c848a17f94a455177a9093fd8e1153aa7cd51ea454ea52c75732b1314743451757a3b277e857cc48bbd5f21d4a54f42454a9528452852be582f513e8eae5ff1b1395251f4c55e262893d4d113912b153aae4ee14ad12871b0815c9a33f4384aae52e4c460bd44aa4a50dea3d51d68a458f0b)
(k 7 14 0xff18f09115304af7e85c95a7a92a2555e07728e893d4ea56d2583157f87523ead84c9c9f91d2e527888c719f2784cac578ad23a57b1c4954a5799f277e91d2b43290a56a1cc719f278482e4ada19dc5095a8715ac77fc6c49490a3b43ab868c551b4fd0e1733f4b889254689ea9292a9123e1dc87a1ab58f0b))))
(br 99
(br 88
(k 7 10 0x14b49c8d131424da424ff48d3a2349d8e88ec8cb3568a3a7e9bc2c98a3b2312a444b250d6352cd72779a1ca188d918f57991921b2321a455ea8d4187710936a0d2aaf0f9454b3127a88ffb0c8c436468a96719328f90cb152cdea2cd15166871bca0a327b4a90d3e4f53fc7a8f3236837fc5448d15465fe222356a32386c9c3f8de3ca828cc255a91)
(br 74
(k 7 13 0x12d08d52c9c185413542b9d66210679cc55e50495cc4504c2ad0791aa6198bcd4afd2621232393c344b456c854a0a596a2a752428a95ef302cc7388cb6b29198c2c8d8d146d1585bd48c91596890a94d14689314b1b1a2294c248c568250c931232385bfc95a3e2b89d9e72d3d88f8af2b122294c25993b8f815cc2730f691a1ab68224490bcc244b347e8290ab61709)
(br 144
(k 7 10 0x41a6c79a348690a23b0d6aa64989ea4352d48e3a2bd1d42443646ff21a7fbd506495193448cabc7fbd5e69d28649919494f53c87fbd488b463a1fef5216d111a4b63a466168979a942470d4d9633cd237f9414d6124654121a790f28d7a88f941a19cc8510ba1850613438f9e54aad)
(br 158
(k 6 11 0x1a3114351ac1044c25221ff1925b111130979a94295fa0546866ac8d2260c9e1a1e51b7f9413e48f9668d9e6a1a1c3ca9612ad)
(k 7 10 0x1a2911a28d12246d0679a74224d18e8d14890b79a948696646d15424b3a0ab48688d1ea7fa1a9d418f9232ff4352214aff183151314e94a68c45e63f4f521a8fbfc8f8c186c9d5a4c456a94688f97a95a3cc912b479a9632ff24a6895a6a879a24ad52c44418d548848dab2756c34f34b)))))
(br 87
(br 121
(br 74
(k 6 13 0x9292d98c44222b93d68650a4a2865b1527a969ab191aa495432862a2632788c8c2b731968abcc4a18c8a1a5c5c49e2249c43c55ff1f13196898cb5198aa430b)
(k 7 11 0x295125cbf509213270f58a931286322e6222852784d2c49d422868224e6aae4a59e82cbd484a226094a8922a84ae48aa3249e12a1a5a1c24a9d1192c9198fa16a5448592254b49cb3c8dea45c529aa610d598a3b152468cc9d432123e454d53d64e07746c5493a2af522aa19193952c91a3f1522a6ac9e32b1))
(br 145
(br 165
(k 6 8 0xf58aa2ef90689eb154387f9387527a8ca544548aa563f398bbfc3baaa49d4522b478b890a2b470f593a45ab0d)
(k 7 10 0xf522b471f26aa441eb2d8a86b8d87a9ae4e9f0c29ca2a93a0c5c8b96a88352893a7c49d3e6a9397ca452b3d0b92444acc636194b19f2959c8b9284869425c9ea8d106958a90d3d44a8957e8953561b3d93ac4308a53d62a274953d672454d50ff98a547cbd53e1fef53446ac34939276aa863b21))
(br 161
(k 7 12 0x27c48cf45088d2853f2107aa362a23682b1091528505a2751de2a951394552a22a95a088aa5696224a114b3d059528a5454d150c863a7324e1a331224a51a3154a909456422450947531344c10ca689eb15589212133d9685bc2c9b8d15bc6c28495849eb27a090d4251721286a2e555398a8898fbfe9683)
(k 7 10 0x1274650d46d0b0f97fd2c14a591aaa19082ca94b92850f1d09593a2e12b27263178d8849847cce48bc5445e2ab185885a8e95474e75304e632fdb18a5c65637f90d4e62e1629ebf50d938792c45b88acdd272dec66b0a54dd2a3e4ff438b1a956f1f8d88ba9e9baa71b0d196a32143215bd8e1683))))
(br 75
(k 7 11 0x10b09368c8d5b1d0954f61291090ab646164d1255e6a50b385a464550979ae411d848912b490c661b639daa627afd27a2b6430d91844572569116892b5904ad8e133d485e727084c7d221fa84c7d5a262fd055622593c92b099591f59893a4456a946a92a354954895a86ae42ce2a2b61af591917233310b935c9c4dd315c8b993c441ea5c9ae4e10eb38bc25e74b)
(br 141
(br 63
(k 7 9 0x304b915a2e43bbfd2313648a0e967909356909246f59bc84454fd918455269b15aff3b8c10b9369835322a49bfc5c95a7f8918687fcc5eb2393ac4448da6095a1431d2e48a9f2ad4989108550c7421b3d8eab56687)
(k 7 12 0x49c56a3b170a54255a571821411fe7abe6969092b4319e60c355a770b2418ff4250d3e55a1f31f33d222467a20c4ec74528a53c93aad90adc3d582306721ad1f0e24492a42d662546d5cd646acf4469ab27488a12949d8e88914248a9448a82f91f285a82c111d9eacd5a87))
(br 57
(k 7 9 0x3048a884d058321090b06864845064235b05e67723e256aa4661a15b4b4f521a1b3c58d122127ea236352884a1b6360879424a0ab43fe82c1a19414f430683592823067a254d1acd8c3f884a226b60d2de687)
(br 121
(k 6 10 0x1223450f4b2133d1094669a91a2b210adaca42888aaab4aabd4aca42a184b041a255274d58c8d105956c962248c42c6456a33157f8652b4a184915425eab1)
(k 7 10 0x58cec58d2c58d8c9da4c48909434f5355724188324d63531624f47a95ab1488ad43875454d53d53d2c49e962935cd0c8c86ac65629e890a7b1d09358c65fe163437a888ab4889449e8b92455a1629d305eb432422b488d8d62931622c5ea5c8b148b561b23))))))))))
(br 80
(br 140
(br 87
(br 123
(k 4 5 0x15396ccc4c68e8ec5c296c24764a2955b0b)
(br 165
(k 7 11 0x2dd1724e98b545b887a3887144d59184696287266b715a1ee8ed59d8d52772d8bc1caac24529aa4f8cd46852ab4e6454a3a94989076686b52b55065190745c8bb5646ff17249d316a89ac5e12087484f6588870b27b6ad1c8aa8e571316a9fdfef3)
(k 7 12 0x3fc46d33309233ce2ab113a7f92342ca3bfd4a0f70742c83a8eff6a8839fa859fea504ee5a9fa66a4964cad58e831c6cff0d11b63648dfea512d8d83c8d71799a5449e461ec7941e66d54fb341ab152946ab3616354b0a9aa57f90b22f3321a45dfe3fdab234f8ff4255a2946acc5090d52952330a2a14b4d93bfde721)))
(br 92
(k 7 12 0x474d50f345946ae89f3ce2a93ac43ce668d933ae827d0e7f266489e68b28e2a27c6abcd2e2444ba7cf313e79b564f2f26a8a92a22a6758848e0e7f99daa48c354f245ccc2cd2333c6d3ecd1462ccb748884ccc919662cd236a9fc8b90714a6a92afd91966974f83d90e1e54a4a84092afd6aa5de74b12a25d4a255222568ba4cb716647526cf42ceaf7)
(br 91
(k 6 8 0xa50ff42c84246624c4a5245fe4bd21849cc99933848a510a52c26421fa839e7310a99d4e6275e709a5a5c3f4ea428b2a14fd5289114a7326729097216670d8e95310b0d27612f7)
(br 88
(k 7 9 0x14679cc44f8851955a79c24939aa4cd27216f742c748491d9291d424ca4262a49daa9b10e4f88f7b88f3551d1fb3b0c24ee37093fd16a522e7f8933fcfe1664952737146ff24ed58e87f90e9d1fe8f1fe8390ed54192710e33c6d3ecd)
(k 7 11 0x49bdc33d46ff24e5189b21c27526cf7bc744b94624251d0526236874fc244f89bc5cd54b89743843a2c9797909116ff90894a5c42d294ba4deea512e51933439ee0977b99e4fa4499a967ba36518ad67a1e1219e8b19ef7528fd12f0b46c42d1b2f90ef71ee8da948395585899c2cfd8eb54999aa8da7d9ab3)))))
(br 145
(br 87
(br 102
(k 6 9 0x4dd27a0a7d171a2329aa94c54439aa2e51b4f8d5237258ec2c29512aaac229490a2a9f1331d68bfc6a8871aa7b27c99bce4a49d1b8e8d523693a7c93bce5307)
(k 7 12 0x4547f9e6651fa455fed108d27cf399a4f0724e4753243a8c98a8a434fdae879cc46ac74329ab0d9387fa8a7d474f31493eb54b91962ab11aa5162e4c5171a28f86aa7c6a8aead172f3a4c55fe0fa25daa9b13e6aab61a204d528a256626ac349689f8dc960f4b26225e1645d272c293cdc93cc5fe11d6aa6c6aab61b21))
(br 92
(k 7 10 0x1e5aa9f083a7d9a1828727c43a6e066720e8d8ff4367e136ff8a9614c4ff41d9a16266a7c4da0e8781a2c3fe2a8691522a8ea1ca5c1e3626cfd43427d2a6ac1e4e33c3ea7c8692a6789f94b56067f0d53a8751fb1d43a8c4561608132b3c7ea94679e694b560686894a5a9525679a3aa523a79b560e97)
(br 88
(k 7 10 0xcd031c6d27528f346d9a6711b9886114a6acc53646d0341d9a3cd177fa2c1314760f1b13279c0c6a8a24c9e7274d8fd0ca6a8f39bc0c8ac9c49e3a13279c0e4b07669fc3fd164c4a5334474fe27d1d42be636214869fe474ca612360619c81a747f938cd2747fab43fd1b2755a236f932c754687)
(br 89
(k 6 7 0x9728c9b883c0e1a21636870ce41c4c51d83b3d16a5051a1e36194d513f1b7e87b27c878188b19c8da7c4fb560ecd)
(k 7 11 0x41d0d67c9c26a9167bfc438ce46d03206ff49d3e484654ba947f8975281fd16ff22a86c9d0e4cc7cc6c46c9d43c0c40cfeff09da4a2a86c9e5e434818d54364e9b103338a4ac249a1cfe0fe8745bfc3fd03339163e5614ba964220ecf3550d040d274ec34a0a42869f31b43c7445d0767845c544568250e3acf43bfd46ad)))))
(br 155
(br 87
(br 133
(k 6 8 0x1071521213e43ace36425254766759043a8e619286ad763af70aac95154392522eb8933154f899c94294e641b463acd)
(k 7 12 0x424c11cc41d09529aa830cd52e0eb322a9087c8c74ba38cd15a68cce3b1703c8ea33973158382ccc26691d8ac6c3099a8a90d0d52368b15b88d18ecce2e45d0d424669593550707a9a7c23b153562e8d9157e86d25d158694346d3315b5584884a363e55392a2b4b0d545506b183adc3994b49d0623acd23b2714b31c5686ff))
(br 92
(br 131
(k 7 9 0x22f094a4a0a5315099c5e12949270936abde3a116b113ecd8ad241e68b1e697528b13362a117332c63de3a93116b33cdaa51c4ba069f3cd2b3111a58859a1cf73a84ba7d2a2069f09398a442ba937bc75ab0d)
(k 7 11 0x27c8aa4c4391d3facc3f4d512659d552212f0b3dc7bb547bbf63a4744bc25e60cf84a522dccf4a62a91252f3b0994216f71418a8cf8ec6d263f44fa3b091ab0d23a8ac2e662448a94a60a7e0642d2721221ccd94c0de69b22e948fd8e8334ca4aa5cc11eecf1fab0982a584858d245861281ca62b2b))
(br 91
(k 7 11 0x1225293643a148bc5442cf94854a26b2f3e52b556128e9cc41cd1398f32449d4d8911629b25e909ccaa9e685a1e1247d2112f48c55ff031e613392c1d0b455034854a10b99a1d218e87312b81cbd210c267a1e1297)
(br 89
(k 7 11 0x33c9f2169691612f0b33e7e2148ab3e3633dee8722a4b9224c9622067f25c914f88512a3a90a10b1d3ccca614383f9163dd0a8767c241e68b244c24f8f767a940ff1d4988ec2c1ef1d32833b560f6943841daa970494ca6a9850f037988da2499a068dc1d3ecd)
(br 88
(k 7 10 0x1fe79c9d1522a7fa4e9f0fe459f287103929094748eb5430a0693c960e2b4617c91b21303206979fe8b8aa6c7993e09f819fc439fe8b8a892bcc798d53f8ce9f83b344f8419e6d127d0a3fcf31034f95a8e91d425e76923516a5)
(k 7 11 0x9727c79a361e69781cbc344e651d0b8190979a1c3fd034f90379c84a39258599ef712e5299e3fc9b1fe4ba953e1e70946c3fd3f039789327c731f24b99e9b19e40d2ea59089b24e1cdf21cc9127685a952e9314a498934db3dee2375908aa5290c0dfe2163a8d12e09e937bb3c498c67f87313a7ba12939d91d2072113f0979c9d0ead))))))
(br 92
(k 7 11 0x9328dfe85a121ff1d42e9247d0bb09941d4a584a2a3f449946ff8d8a3334f725e169b22e7f941848974a88aa7c85a5d9a22e4ba4d4619f091613552f1712f0b7bcac8a8f75287b99a596a8fd4a88d8873349599a7c24d2a51caec21154fccc7b99a51cae9307)
(br 87
(br 121
(k 6 9 0x6a9844f9ab2709f3560e9511749e1222aff24ad583d2cb09aa849ff2112a3293252a4e4941952eabd8425d36d58596122a52a25fe133aaca4a4bfc928959888d0ca7fa4b560ecd)
(k 7 11 0x41c3e63683adcff1aa92c2c11a165aa838391522b1b41d6e47d1526c4ed07077f8b725d0724af71aacd85d544c5251f2d18b87b4ec92d2e0e3544dc952124af74546ab36174708da87212663f6a6f75b890994a510b3fd46754c885a6c27f0b2ab3b41898ced0b59c1dab1d11741d0226292a2f076a9078d8a1a0dfe48458e4a41e367fb36169f))
(k 7 11 0x12783a1211a912967c9d5fecf0e64250746cff3cd1642421e770742cf34ba9425cea292973291b8a90b6a88b3dd4a073529aa32c2d9a3dc3a94a8910baa996123dd1b35479c2439916a511d12ef36a93346d3ecd83acc1f29791fa5a44e60eb090e66ac741ce6284883cc509a5a45ee41c7bc2c4ae2e4ee0e0f7959cc7ba0e1679a9499a5e909077bc742569d155a5883d55ee733a88f20e7352c252eb7))))))
(br 140
(br 75
(br 92
(k 7 12 0x669ee8d102d510e519eea522e9d8cd9190d28c2054af72129399b3b14a21d4666c8e3a334f79599c2cd9a3dc174450db0b59b356e67a447ba7691895858b72127b99d173563e0f749a451186ab4938355fb23a593141ca5a5f0d1ea95c5c3d646858a31fab3afa1c86b3e669f24e49dfa256124545292709978d50fd6acc46aace96f3)
(br 86
(k 7 12 0x455273dc7a91d889a29d2165bb1c4464ed52426a8fd528f39388bbdcd58e90b2751784c7c3f449bde3a21c9f10e93848c7355eab30cf2be4e13f38a1c4fe16f78e85b99e8b915499c6120aaa7e94cce5ea59ee7127691c85ea1094f50e518853d50b7ba4d230d)
(br 89
(k 5 8 0x9f0969d8fd3dea6858f731d264fa44335263356e242af3353e9d)
(k 7 12 0x1292167331c8f1ea328958f57994511448f3475091ee79bd499aa6cd38a747b8f7419e6334f758c8e9233314b3de2248a0c90bccca083a9bdda2a50cd9485293a6adac669a3535b9314e47b99b1d8b8a5106106956aa1c908d15299ab79d854d332aab1a0d4af709d354a2cd85895274a599a9089f4aa944ab56464f52126290a742048f42d4a295273d5316aa55e6af))))
(br 70
(br 87
(br 102
(k 5 7 0x10b10b8f939908891aab99894427d2a21683a55aa610675c8b21559c99506b1)
(k 7 12 0x8bbd418646ff039a66918814c5e6b96a87fb1c8d9fb1f12a1850ef352cf493879c442b50e21d2b3b14a4a9ab3183961115a091548c7c6a879255e7317f888ae4ad45c2053e56b561b4b14a2770d5693114aff79c8454c29663335b88311e39a9616f71ea93898c561642c4e4fd28c8ebe42c85ccc45c8d0e49c445074b12b399d94b1fb274e62e12b3952c7a94b2723e6393147d7247c55e6b1))
(br 88
(br 121
(k 4 5 0x23c28f315ca2c5c9ea22e2a22a8b23d4ac7)
(br 139
(k 4 6 0x7f91ea30834e91e5c94af7)
(k 7 10 0x51bfc2e4f510a9cbfd8e22c4e5fec766a4c7e8a58d8989ea66c6d264c666b71724d885bde3a2370b217157a849c8e4e0fd63c8c7b94663c2d9a630a54191e20e86ccd161078d92341e4e933f92311e631223fd9a830aabfcfd668654888f52a4d8f3b0ce63897a8e9da2c98a2ac72768599e6615a8b19a8e9fe86b1e46335310ec85a466723a0e28b7f87f9c59a511a256a954687)))
(br 86
(k 7 12 0x22a939ab2f24e345fe7a9ab4b0ff458a563a54459152674b63a1c638cf21e4e7aa8c839113454a3459ef719e338fe295166388bbde3a3ccf79381fea641c6c2552121d4a8a90691b1ca092233e42a37fc7c22a8b19ea37a93b0d2ff22a67bd642474b9888f720e8aadd230d)
(br 92
(k 7 10 0x18f270f3529cc49d3e4989f244f3458455229324e8abcd8e1d4f3254a5048c363693a74e72f22a22c399e69d5b841e668b245362628b4fd2c296735b9264cc9321a48b3d3612b3999d4af7135489a242c8abf445b542ddfa85c7c8f4d9333453ecd)
(k 6 9 0x1a22c8ca41d8e9b1e68e8449ce623dd2252c399e721136488e6f77a889267312aa98c1d9a9d1064846d344e60d166a0d333cd1658c83ccc52cd6f36388e922689cc4590a4888568a0deea5)))))
(br 88
(br 102
(k 7 10 0x15f3b18e4e98c5293a8713a23c2be169d3184ec2d3b0a33298e4ec8d0e670ca42cff688b37a8fe0874ec2dee4ec8763a4c166aac6cff3287e9fea31fa555fe9363868c1c5790f0b1559cbfd3a510af52a0e23dfe26c7fa74e23fdead5)
(br 82
(k 6 10 0x49c7a9a2850d546cff428f33fe2a8b0ff28879216654387fd2c7fc9e2ea31171948ba74ff20e7fb5696444fd3fe4e23cd58aabc46d6e11e858588f28ea5a762ef7)
(br 122
(k 6 9 0x8515e9d14b49d314e88b8c679cc50a5f13a3fd8e42d177b9ec31cf74a933ae89522e9da58b731d170c68bbdd0ab318e18e633cd0a21c63bcd2b15)
(k 7 10 0x1fcc70f34aa2c42a2ea312a31c4aa4b274e91d424c73549d51a1c8692a475316a91d4241652a6acc53a9b08a9a51d328849953a4246a98f311391a509868c7356630708f79c552aaf11126b3949418e1a3dd0959a14ca26a8ac7c4e90963acc554ca49cff8ac355a2bc8731cb31ec4950e4e5279d8c77999c57c5d2a91))))
(br 86
(k 7 10 0x8719e21ca3289ab4b0a58d98e6a8a521c30a55ff3d1265299ef71154893e679114841cd2a9152829642ff6ac7c33e4e0a3217f849c9c90bfcd23de3a19e71186121ee712464ed9f217a89348c34122954854a28c4888585bde3a1c4611ee31d0e918488bd2c348c32123685bddeab3)
(br 82
(br 87
(k 6 10 0x45c49c8dbfe3e84cf451e172122e1a27385bdca385928842e4a42e9a5968b342aab73fcd222e9d3fcf63fd3e4c4f528eff6ad2c93927908204f69d3fc83b5696f3)
(k 7 10 0x489a2cd068d8d9a67111244d11aa4fdfe79a5a4246c7ea0e6acec9fbfcd166a2c398a39450a1459a23e6510a66a3d2223685335a2f70b742ce627a66adccf4590b243471124f93367c1d17518b723acf46c3999a8e8cd11e85a3c2deeb3))
(k 6 12 0x952421fe83cb48fc5c51a59ee66a747fa0e2053ad5039a05ea27d5e1eecf4890b274639ee932366a93a9f66acc23dee41d8eb7))))))
(br 75
(br 145
(br 92
(br 102
(k 5 6 0x2446ad44d11a3152529892d7a83dcc5ab071aa45498c750f0b)
(br 74
(k 6 9 0x14f4ed31222ad2223f662f31115689f9ed223f5e6d50878893341e52273677a92d3f5039892d0a69e9472922317262aabce4e9f2068687ea07314ec36c9e22cf)
(br 81
(k 5 7 0x8aa449fa4e68ab4688608f31556a7c499174fb540ee6f21d5a1dc8121e3a2043cc5c30a1d3ea5)
(k 7 10 0x22286b3cf312243503679e623488a0686b543ce0640e22a59e9ac4c60e81891869631ab3f13e67c0e22244ad0912b606cf3ce5e14a354f6ad15acf07b529156abcc41d115290d19f116a941345118aa7e967907b11a917ea1a47cb34d440c9388a1755328d113e8d10d206d1b3916ad8a84f9c49ca44d12742ca1aad7a96130468ab498bf49fa4e8183cab4f3a5c454a87))))
(br 86
(k 7 11 0x4a98efd0f988c8415d079493a869aa41d0d21b3d21b21a2abc12329454254b311aa8fd45468c45213e8cf2bc439269186c9c274c73550d90911484d11a29d1221f5a2c715148c350e355471d24213e67c853a2449384a984cf81d0410cb381c85aa27f153043565291145468793dc861af5)
(k 7 11 0x10d18f3121af5042d8f2b98881c8490a75ea20c4e9ac63a8c262f381c85a2a512121ac11264fa75ea27c9d26642d8e4fa459ab323a4889d79883a17550d143c744abcd4a1a31519a4492a20ecd688336670742dea81434688d13da753e242669f43c99a90bd4798914fa55aaaf)))
(br 92
(k 7 10 0x22a10efd424f58ba7c7ec7412a6ac45222a2f533420526f78ecec14711af82961288a4e7642511679332629328e2f2b19a2aa6a94a5114b17272888a5408aa994f5294b2878e8653d4b30ca7aa4c195023692ad548899a1d3f0b)
(br 89
(k 6 9 0x10b3ccfa4fb0427d5e9d2542064a42c9f4a879a764fc1cb0a4b0b48b341aa97bcc8ecee0e8b82dd8e9130428a746aa6616f5)
(br 91
(k 7 13 0x14a2459a20e1d616c718e912744d84e98e793de5642c30cce0e31c9b13a63c1de6a5989f41ab314e890c943aa2a3e5ab3166a2424c52a0e0e1ee8319a93958873dc31d22cd85885a1d21274838c74fe16cd79bd447454e2acd1e6f54c92b2568322a4ee0f333cd4ad1)
(k 7 10 0x9f262849eacf1eb0b085cac4e90b63bce6241c95c5d0b0909ae5e85bcdea277073cda2a5262888833560e344831a3338b8515a298a3b174f89f0893d63a7314a2753e838584c94b2513a66a2427c40b3487838cd85bd423e47984912054a1ea98c2d076aa55e6af)))))
(br 87
(br 102
(k 6 8 0x14a0f6a598a2483941485fe31c30b56629508b90779a7d02474f358ae44e4a1a2ef3555fe4e46acc6162c46acc60ef5)
(br 138
(k 6 10 0x23e50ca5c7dfe1f28728c52a56aa3047fc8692ad2224392a2c2a4bcd62b9095484ae5c96115cb958bd4609495856227ca2ab6430d)
(br 48
(k 6 10 0x294d5027cf39ec454a890b0d54f34e5fe15cc73549cbfe629512a7fa3a28c958890b2ceff90ab42044ab560e204d52c6161e66aa944c9e6b116790ab5fef50f55895527d2a254a34855b0d)
(k 7 11 0x7aa7aa3172b10b92b5177f8a5354892b60e14a892e4ad8891710235663077a8753d4d52b427c8748c6e1b4b0f598a2e8ea42113310919889c9f62f3d7e85ca441f67a4cc7fb3d043eb04b108728cb1254fe1ec9f1728799cc60e1e4a3254b9162448a5354fa4acc6221326aa44c1262b1484488ad484b13dc461b27))))
(br 92
(k 7 14 0xb126c9f14158531344fd41d3ecd16266867438c133448b546699d3f030f24a99a1fa9ca233b5889509cc1e76b18d91510e948a592b0743515678953ac9c3ac0c20606cd4f9fc444f24a8a4a3e86a6d0e45cf35884dd073ca7c3ccadb78ce1f53e87818819fa9b0be1f60e368fd354f540a6241da29f66a2c2662bbcd62668790ce874d8950913ce4e8aac48a9fa85b3526c7)
(br 86
(br 99
(k 6 8 0x41d114351508aa95622931543c748da4247d0a2c4878abfc435217f92a22a8b2066743a6c83a1a0fa6f1fa878e83ea1b0b103454ce43c7dfea3)
(k 7 10 0x8709f8199c3e9ea3050e58c950ff79ac44a93b3d5631b499fc21ab121a878e91b206d51221374958a4243c35ea20e43c6c43c0dfe8b07d8390e2461a3548b9230d7a86790e6535443a2a48c364e21b0709ab3e4e671f2304b1a49038f8609fcb186a1dfea3))
(k 7 11 0x43523271224f8fa27e1aff18e31c9f51863a1c93a8da2a50ff458f51f446dea4a9073ecec41d157abccfe21c13af343a2c21ccd818878d99d361ea869a287518a523a454fa2c26548c344394a951fe4847d20683a0d9a1e71152b458eb1))))))))))))
(br 89
(br 100
(br 122
(br 141
(br 48
(br 72
(k 5 7 0x46494d84336c3251ef3913520a644e519c0ad24f45893f35b886513e508588fc8732cd6c285)
(k 7 11 0x9923242ac45b8609f475214d543a842c28558843b04b14d897a17614c85724c6f2dca28d59a842d15f2875099423c99132479366385863a2c589fde623c859e68b26cde1328b19a58a6d6e3dc42ac457d0acd4fd5c7b95210e9b10e9f265821f48542411e7d5490b1958866c3d07252f71354a4f74295239adc43e76799293e64697a1d427b))
(br 158
(k 7 14 0x2963999a9509e3990a99246948ab1395a99a45d2f428854c9944792aa712a549eec211e6529c538f6a90e622f3322f0742a56a2811522a59a4c50942ac44487d2d5364c9071b50d9c85b8f67d25e8bad4e64c50942b0448d2f3ce720aef31ec36a1ab7a59524ec2a62e55a3c9cbcd2a48d0f07bb0c959a21c9aadd1710e4fc8c476a245d3584c3d0a91)
(br 169
(br 102
(k 6 9 0x3da5426c8f27eae11ea93da049289f42ac47984f9cc40abdaa42a8424c7b106f3638854f8f321e9f4782b9cc2ab314960e5b0a93e6729ac3c94a1689a0d6e91)
(br 88
(k 5 8 0x1454c5253ea443eaa49aa624c53e514245f24acc69e11e5d9da2685)
(k 7 11 0x9b1cc47873869742d4e60c74da14539cd022141fe2e27e0e539cd4214b3f98ef313b9c8e68f1564fa15229520e0c1559cc4987d254f6a9538a9182489cd6f1327246531428a9252464f68514542a469e08548cd42dd2329898509224c5327b11e4c926244993d93f390f6a9578133318b98c43e46979ec2b4feab09aa461e2b48550a7c07b18c519aa154260898d2c8511943d5f429333548adce6f7)))
(k 7 9 0x52c2f91739a844ecf33d93e91091558a779842b049d90a915bc4c4c8992b54213331608990f69548bdc4a92249491a07313e9254753512345d2a9acc50ab12264a5517b85396f1310a57bdc4f9293db354216f133dd821033e99a8b1193eaa44fa156235))))
(br 129
(br 103
(k 6 12 0x2b4fe1073dd2a810b63594b296f73da850a23a994586690a97bcc5565e992dc2d9062de967b48ca45a8b745c340f72547d2ac7089a456eab)
(br 48
(k 7 10 0x1e65bc941627ba14ad8e9413064ac7087a0843b054192b5485a3a163079184ba2c919ee5f0d13244e8210427c7b268cb61488ad12351d3624c7b9dc1c4382eb34aef32127badc9d8bf3343da1e7e15c9714b89a1a8745b554329)
(br 37
(k 7 10 0xb70f7568f76088779836c7c7bc756eab15a4ed2383843a6323609394753115f3e8a1244eb2f5bc3497a4627e972268b0992ab064a087a8a841f5165250ab18eb542c67697842ac481304a5a5e91928b742d2f8fb1c288993cd020f34bd168725e79a5c26d2e1ad0b070ea3686d5489790d0ab75092f13621e770729697bcc15e2652dee27d9a97add2329)
(k 7 11 0x4c9aa5893960c349c8ab162d5a8c745087d588c72ad824fd13a8c943346aa5e730855f99a9b50ca45b8b7246c18690b1833b3cd8e0c13e93b9fa27251424ed631d6a84dc7c7bc8c3064b135582156e79a865220e2c5ab1d0fa5899a2c4cd9f8ab89c94116651f4799b48550ca46b69))))
(br 133
(br 123
(k 5 7 0x9cab4968990e6ab9ca5eb70998ec1c9aa5e4bd3986828a7539c8e62c1)
(br 135
(k 6 8 0x15ecd7999c3992e5baac4744b90b2558a3c2c63a9688f92850afccd133a8ac632d523296866c66724768679858a3e4ac7)
(k 7 12 0x8f16ed5060ac3132551e19a4b17daa2ac26c9ed5a5a5c1e75340897478810eaa1265aaaf15216e79b35221e64b4ab1c478979e74b4b8097abcb626c13cd5e09579c658f090c1869aa0952c6ae6f47855cde8f8b83a982205aa478354f6bf4cd1c3548f1f8bf4cc1c24d06668935fc5d5e0b0976264a8952146f58a3c839830d19a588a12c49ed54b8354c14dd7c26258b5632254b192ced8f33)))
(br 137
(k 7 13 0x23ca599a54b54175e69491e55a5c83a2e6a866a97412967b142d579abc979e63cd2f1e74b4b91707b4a696f357c2421c979d88727a258ad26526979783e52f50962ad41c10e4b4b916c1116d58b99f3320e29de616e838348f72db0ced1e304b78693525a9ac64429162dc8729e9629cb766d05aa0d539a9c489254b4e6b7123929e69755c3c1ee524b44594b3dca56e60891ca60ef7)
(k 7 13 0x13318225dab0d2961224d99c6ab041ee962fccd4dabe6707252f70539ee7b60a0e304b095a608b152e9307868a1b05560abb0cd52d14e60ce49d8ea29d0731957416ac3c94843d2ca5abdaa4ed8e45e1228e7b09545e964d9fca7096b349b22cd219b3b54cf658a3c4a87b4392558aac52e4a4f4a0a54a0922cd96b1c0ff3fa58a9224a12553d28250b365a52cb18cb561ef3)))))
(br 102
(br 80
(br 106
(k 7 11 0x29245d2346e32fd2928ca522be5a878438f6af999515546113f538dc1c27f0f3f81cea33343cabcb4464973f4b9211334b60e7b57c2c24c839369f9492120f2579883cec9493f46c8b929850f0310f10f1b929234cc4d4cf0f46e32fb)
(k 7 11 0x1173dc247197da1c21e06849eecf11b3891907ba3755949ed2a19f3719f1b09fc0e524a53b0cecf8d9ee4a13685cdc19f25819ef291533990e4959f1b42c1c3e87b27cf723243c6c4f8a9c960e814286f1163f91733a4c15d1d9190397a3625e8dc95f68725e46d459d925949eccafd0af43e4a494aa88b929966e26c40caf3dc1c40d0f2be4a659486721c32abe36f3))
(br 74
(br 106
(k 6 9 0x46e0e81c948d92d04b9dd461653d3b10f337dc6487881d4481d064a8123244e7b2110707b96c2d8e42e7e2770b25c8b9137d87185a2e661cc5398f5318e43bee3731)
(br 121
(k 6 9 0xa08913dc3c1a47b87a27210c72085ad8485408e30925a4b8ce41ce240c3dc3c63c6d2240d1b31c57e1e19e0681a0881cdd1b31e43252124b929818cf45c6799c48a1e360e30941c25c2d8f31)
(br 131
(k 7 10 0x4f8f627e372911e4f50b1918e46d1e19f1b23cc73dc94b0a52919098d88f19c7b17e4792d0e71b3d93b13b67c6d0b33d864a8111784821e464ed9f1b18f0b8c88d9ec87236cf2370b26663a0642ccf8dd464a712364e54d3d8b2c6c8513e46cc73dc952223c91a1667b1ca9837d4c39be47b67c6ce331)
(k 6 9 0x31d0f13d408af99d17262f7678813dccf23298bed0e1bc94a4c87262cf63867a4a651177d91710a33a049da2e7184cf484a763dea61cd1321df667c651f1b))))
(br 68
(k 7 11 0x8e93f3ddfa1fb418da428510f79a0eb535418f0b46e6a12f47c6d6a6ac6414e738d8af408bd4882173787867818858daf68290c944d8b7398579ef1315e7bbed1e1d4854958e07132d153520e679f72518e0c63d9949babe515b93e8507147ad63612f3346dab31)
(br 140
(k 7 13 0x21e7b98e8d9aab11fa92a442171b5e89358847ad433d1e2ac948d83ad553d7e92d23631c9799a7f510973ad56162767b14e93276877db55521ee7da3c85a0ec7065aaa4a9ac6d227113e2296246cfdaa88d9f68585b91f4130aa45ea44478a98d8fb42c839fb3b63ac64a1fc49b1c91a1645c877da2daa7d)
(k 7 10 0x63848a6e361371ba2a14d50c24087b08f31e93410f63ce82815497910b40d1b4d88f46e0f314887da2687cf42a6374f21e2a6369b2068d98f075888da149110346c65499074b9032ae8b25d36b12069c84793b9fa370711655b0879c2c5b90e7999f032668191721c47b3e3707a8aa4e325)))))
(br 87
(br 86
(br 144
(k 7 11 0x13b2261ee1b23212f30d54368e639397bc2c8993e8b87b0f70d918d51ed097989f264848d58993f5054b48e8a750d5a3842532bf639ee7b859843e4d58b88745e362d47bd1646425e73d12631cf6434f329725438f745c54a1e2624c7b48c9f3cd1727231d57928c779c2e8afb)
(k 7 10 0x21624c79d1c49c1c79a5e27411e64387b21e8a21e4a28a89c3525448f71f7131e685a5ceac110745c5725cea1ab0728e573d90b109a38d5839ed7e27c236919d66a949edee4cd0928a2374532bed0ea1))
(br 80
(k 7 10 0xf33f47ed14608a592f0b4c89097e9b2a44390d83d2cf62a48779c94a98c14391b0e64bc941cd1ba291392b06161ef1b4348dc2c41d25309947da8e21713839ee28b233ed0e733d815cf64bc4c8da1de67510f7990d3cc1868e8b92f0b908839ec25cea41cf70b5f88ba0e45c96d5caf0b3cc538f306196c2e0e17e8ca0e61a39ec79a1e26d5)
(br 68
(k 7 9 0x8786b043ee420f33dc4d2226489899859ec8d8f68760c943287ea1c7eafc21ce621ca29ee963cc8f4bc4e4abd132799fa60848c368a122fb10b60afc859f7210c10f699a59534bc4e4a751264391d23b2111b85cc53244ca2c85e646cf342c43c3582b5)
(br 62
(k 7 12 0xa92460e44de62a6917e842e0e2f637314c886c8cf360d54799fa0913189b123233d90f0d60d147983dbcc4391321de7410f644de6815491b42c1ed0ba59e7134c4799174edf685c853212641cf62325d79c4d222267b2261ec975fc2c4ca1d8325226272526270d6084bc353d9090d48662d5)
(k 6 9 0x4d939479aa609391aab58c94b23b394245a90b475ab2121684b045a92310f4b6a86aa1c919ed83314c87bc2c7ec652265)))))
(br 132
(br 74
(k 7 10 0x21b032061c4e6434712c65ead0f7428e645d2e1369dca6070710e14e350f69789f8bcf453a0e8bd4ce618e4c65e85a64ad818a9cc483c643389f838839a4b10de9bcbd0e1cc712c44393e918bcf50b1b2262ac8f87a362458e2422a68f8cc3c8b8ce43c6d0a08f298184fd564658f650ab40ad52ef3)
(br 86
(br 66
(k 5 7 0x1cc8799d14678c32116a3994b2adee43de61cc60a1c21d3eb18dcf4478f3559214d4b121e3719)
(k 7 12 0x874592f13252f710b46d033f881a1d162fcf72368739994638e63061a434e223621c8da869621c9b819fc47942731563dd2640d4b43a2cca1ee439fc4d90e8b10b47942731ee43a5ceb451033f93e0cab1868679c4459944b99e7543843a845f90e710a1278a133d0e7539cd46793221d8211b12ccf86a1ce2b5))
(k 7 11 0x1c44bb04aaa642dc8741e3620e8a85047994714884bc1cf35a8798918dcf41cc9f8d9f424cab2c51e3cc3cd2f9ec6d0e7b9950b1913214b25d83453e85ba0e910f697a64ea04fa5e8738b049791b4bce2995ac34609fa10ec1a2883bdc83a1c3dd6efd10e3ddfa7f1224d489d54e6067818e68dd550ec116e838f32dd36973a8bf41c979e6838878d9ee652a63f5567993516f538dc650aa1)))
(br 137
(br 75
(k 7 12 0x892b44aa5e3de3b2916e40e5f0d10a15b3f52de6ab0c144850adc713a8799c4c15a8812ad0a214755692f41cf34aa6c4a50d03deaa3de6b19a99c44650d25a87c96a6893a82dd128f112ab42847a53070b0a328123c8caae5af34aa44858f3879ee4b4951fa87c95023f4a0a067c8b74ce17251124f502f3a28b720687a5b0721ef33de5240c5689b2fe621330b90c945bb061a7d)
(br 129
(br 103
(k 6 7 0x1ee529520e56ad41ccf79488ec95318da1486839d4541928399ef2928298c6d0a7d0a5c1e6229cb70b78da244ed4b8dc1e4a91)
(br 91
(k 7 9 0x14724b5f4bc90a624d4a923e6192c6c90a3a9889122c7392aac2442fce67d9283d9d45f9ee855087ba2c978f73d9cd5b290ab449522828ea5290a2d5a2a485135485827350b544584db044d8a926cfa8b244961224bd827d356d30d)
(k 7 11 0x1f6a797a4cab07b27ed51ab079d8d5978609d48510794b544a5821822fd17296ac342c5824288b6a89308b329ab67127079d845b565f253093b3f451c8b94b551b15a15b2912256c3450b549e1ab2515b294353133cbdf687)))
(br 123
(k 7 10 0xfd2dc2dd424c856d151ec111619f074aaa42de524f53133e364650f1fafb47a147e83894273568731321d542616096a2530721a94ab4b523683a555227a8d9fa6523719252559194a51d8dab433e370742a1c1f4aa32894d3c94c1d311535bc349aa0e7ec64ea14b67c1d2a41c7ca242accf8d833e376583cc42ad1e26b1b0891967aab5bc650a91)
(br 135
(k 7 10 0x136f312647c1c10792bcd5225522a71aa4889b5a92946cd542879c6d0d2761ee8ed5549253f49dc6c9d9610c343a3b54538c2428ad548ad465aaf3458d520f232362d4952b456b560f3b24a8384f6868b6ad1ce68709b246366a8d5549254a4ab0fb0d3543ea142b47d928ad6aaa516276ad0e2475428504c9f64a284ad6aaa44f50a4366a29ca992a44e6b7)
(br 141
(br 57
(k 7 10 0x1079da1cb794eab0f62454e26292d4c23c92a14ada0854922671224f9dd7c3d84893e762142b89e911324acc6a74b83b3ca7aae1532526b0d23261af86f978892149114248aa6a626c992a441e9655a459eb7)
(k 6 10 0xa5cecab3cca5cf4a08a91ee5e1533f52de6fb0f354a9c9e8c21f4f94287d464ad54adc21d6a489314645b8246630767d7cfb4293d4650d04950b076796e9126c355413785acecf34192f7da1d5267))
(k 6 9 0x1f4b708779bec5396e52d0f0d0d5a587d35552fd0fb858264a92bc2e8e8b86abf4a5c34a39fa1ed476a92943442952d597bed0e15b454a456952d5091a587d54c356f33))))))
(br 142
(br 77
(k 7 12 0x929ab0d242839fac724a7e90d83c3c4c425cc75fc9498962214975fb56661632587c2c4ed29929255b863955320c791a77257e9294844a64a98afd0a5a897a1b212c55a2d49716e8b12faaa464b10e10aa15f92558da5ab03098b561a16e67a14b54367a4f4569aa5ac36424950d0ca42b3c2d491a160f3d4389ca0654c9445ab45591654b55631b)
(k 7 11 0x7e9326508698f039787ca1b392a50358c94465fa81a3646e7a4656241c226373d10785c65ee8502d642ad86a0e18f197e8ad19432a0e31ca1aad5a8515a83ad4284b14867697b54429aa214a0b564a06590b561a610850caad948ad2d61a63b3e06162a0c94485596ac3421662928a094355568b586b3c5a8a0ad498a8248ea285838d5262b586cf63687))
(k 7 12 0x10b1822560e7d852e0e95039d2d324ac8616c706a87b60c8e1a09333d2ac7838b716e2f5822dd6d6aa5c2157e0ead52652ac785ccc4398e858b709548b1c3eccf9b8915b8d52558f3926e5b9ce1a42cb72c427d223996a4287f58d4c1cc854ab3c6796e33e962d45e92a8591cf60f1b13242a4a1f49513e859484ab1c558c12558f211830d18297ca4964bd1b17e63b05f703)))))))
(br 95
(br 137
(br 86
(br 85
(k 4 5 0x5b87b2ddee730fe0f65bcfd1687)
(br 106
(k 6 10 0x20627681a1e7e7f28c99a1e41cb781a7451cf61267d83a2e1267d5b82c5115065e5bc0c50c550e8b090a64f64990eaf)
(br 78
(k 5 8 0x631bc1fc8b40cfab1157217437b9118381f677074bd2e93107a59f6cf0889f516b7)
(br 134
(k 7 12 0xc293264214be4488b28c5ba5cfa510ea4a9434452f163493ed544990eb50b790857a4cc26087f2547da5d622129722c52e22af4c9941ed0e5788519e5b9d4be1165ba1caf32824cb78787b42e9e5644fd477da9751bf93b42cb71266796e2319e5896e65aac9440eab2f07f22d62679265bd0cfaa1)
(k 6 9 0x33c50516b712e3ec7b7b8184f6990c293579093048b153a290af7206849824552345a1c4547b98526af328af3dca325c4ab3c0a2a945adce729)))))
(br 135
(k 7 10 0x264a16ac1c94bdc27442ca457b560e93050e8f0d609fa17b47838264a13da864a450c660f3b6aa1c609fa08ba3b543fb050eab12927536252a92649d4581f9cc2a49d284e64f558ab1432916260c3450b56761ec33a6c4e8f7509cea6b7)
(br 142
(k 7 11 0xf70b7549621fb55495434516e3dc7bb3c99a0626deeb75093340cf74cca42856e143333dc339164dc0d330d2068889b7e8459470b4c8fd1ef111ee81c1d261ee9b678a31ea8c91132a2c7e83ad3d337b93b81892ca481cec388fd509d6ae9b5ba742de0616e9b7baac42a2a2859a45c872de6655d170aba6d42b75189d26442d022162bd1d0745cf643a855e4444eccf8396ea11622dc6750d0606d5)
(br 65
(k 7 10 0x33adc4fd6ea32bc2dd1616f0b51ccc264f65b8b724a214fa9985956f713f098c2dab33a3894a66a910d3ea656e09d67a474b27e2c45a8e6d5998bbca4d581cec1329d3565a1329d356670b838932dccf2adef55)
(k 7 10 0x2dc5ba8c3d87b6aabc6a956217070a186add460573da6450932d557c5408b86c2c869ed326787b21a8b5b8b721c6110efb0f6af0673d96ea36accc518953d8a58ca7b4c90728c9b1ed9e1427b10a4ea6c5493a8b5b845add56f7)))))
(br 125
(k 7 9 0x31c6acccf721715085b1c8aa16d54c885b1c519576aa7455daab53ace44cc88d1dee9f21e15a7b918569ee2e21a639ec8687563cc61610ead5e89906186a521a461a2ab526af081262266958c9d44a93a1ed2550c3daacd)
(br 133
(br 87
(br 106
(k 7 11 0x67266a29ea2863a631397a8a18e823b154d98cfa45a642658e4560e93050cb5210f5495319c931909845692b113289910f30a862a870933091d24a989f451e72f52b5320573089f4b22aad20e45e671d10e33c3d427b)
(k 7 13 0x2424349d8883dc34c2ad09b4089d205462826156af40ca9b988817a98e06132a2a9b22c4b58e7b12d2d6627ace431e624c64a88a2b553a8f54961e41c98c9486c44a18e849916751f4aa81962355639ed5a99))
(br 102
(k 6 8 0x13127c4e8815ea8c28d252332108951cc53ab7232232711ea814e88ccfc929338cd5440ce492a3290c3d2a0f643cfc33c3d42d5)
(br 122
(k 7 12 0x3047bd4c9f91721c5698297998672b4c125eb78185bc65ef0d21a4d88793ec109719cfa990fa19d16b7b48f7a9a7424aa5a86b7818c110ab77baac2ad8212a3e90eb156b1c4c94220d3f4b98e1ec9b21c9ca3a972728e95ac79989cc951d8192d1622658250c94438a15b895284f71987b54408a10a13aa756e5247bce4aac34aa8be9d4c84093f50c745bce5aaa3)
(br 132
(k 4 6 0x1f53ab721e27e62c10fa4fc444e98e4450ead)
(k 7 13 0x102869156aa2c1428b6ac3c6ab1c5b98e6ac0c568434b9194351619c6a90c8ca2e1e22c50d55639aa6715586cfe071122a28e66638992ddee25a992f45890d35432aaac74c89d5eccc31c654cbdd0312d6393a5a8a340d7a759c8284ab42bdd3e274a31377bc1c5b92e5198e2de1e2de061d4ab142997bc94a3a6e4961e436071125a4e8b72624eb1c3396e9716a31d3250a8e6681b563a9b)))))
(br 129
(br 142
(k 7 12 0x12349886c8d0e132655b929274d567a2c2dc991114e93293978fd0ead5266469b0852b422cca9486563a645896a50907554ca28682d5438990459950ead07f2828b43b5443d55868a19483f9168726dab071aa19532c74984c9aa871324e88750c1d9e1624e994a109d2a62250d540baa1948b1285ab415bcec4eeae1aa56a1e86071aa8a9a087350ced6eab)
(k 7 12 0x55449cbcaa9fb232469f12f4f8cf032ac54190cec21d172f56c247e9465b9aa1366aa54890676aa853e1ab3b2de1ecd16e6795625297a76b71aacf2ad5a25e67867c867655ab49d98e6a9565a8ab60ce68225e4fa8452e5f15aaa1e3042b4d54993e973dc3286586a72988b1b56822826aa2c9b94c1e46f5))
(br 122
(k 7 11 0x264c12b69715045b552fa38971826a86aabcf74790855ab422e8ec18ac34558ab5683da870d274ab60850cec9925c909213dc5dab0f1823d92555bdc106d5a58504d224c6f6a9628b131285413aa6c2b516284ad579ee662742567a0cab1a4c3496a82d58788b1024ea6c7b0f61429f4dca5ef07)
(br 102
(k 6 9 0x87b544653144887a327107b6acc52a5489f21ed550bf43dcf64cc27d36f76782865a87a049f21e9890f509edaa4c41c6629d2057b07)
(k 7 11 0x9bcccc725a31cfda5c444fc341d49f99c1c1d4284e69f8387c96a4c9d49f88bdc4351699839c1d1156c8b15aab878991627ea22ad639073f47ed8c6a9fb3320f0f09333c9983a22504b1156a1275faf74dc744c8694c463c744caf50e4c441e1b1d18e43e0ed514547516ad4982b58e2b61a1d66243456b1e3a9921a988ada2af486a3a988932655a15d172970750b54f6af)))))))
(br 90
(br 102
(br 106
(k 7 12 0x81d04236f99c91b0979fa370b8ecc43cd02102f3a0a622173920f5108da1e0741217318eae427c918329fc9741e5af3a4a624fd0323683cc44d90332881102439960f558e89b19642a124633c9f8d887a4c52942cf0e250a1df62848795e4ba4c194c23886550a1e1719)
(br 121
(k 7 11 0x97a362051ba0c242051b2148f4994b2116115e4dccea0c6d0224c811029f90a544be1296881c8432c266e0a333d026721e36a109f8d91742d1b12d859398da7c81b3d02f509ca4e1e0a9ce52f40d844393940d062a2844de36811c612b9)
(k 7 13 0x464b947485a7c7d8b985ce425e711850e1f2a0984424ce19d124e51d5c9ea81498f94759e12a612124f5727aa053e21c8eb3c3d5029f51837af41f261204ce1454e93030a54f5284ce871f24f63acf0c240861205ea2a7193d5429f42c6c98a32509190878d91f315e9314648aa3291a0d39474518f933a3b1b6788d89ea5a9cc6dea5ca048da853f07)))
(br 103
(br 122
(k 6 8 0xa33dc22e667bc1c4b51d838ab56c4c518a093f234760e4ecab56c0c41c11396c1d034b51897c551d11e4ec8606f3)
(br 92
(k 6 8 0x7f22c9ca3a8727c7b92f475078192f1419ec74439ee9f8da3c998a720f1d10241d0e9f8d90723644696445f68781b548a8872263eeae678d88b12345a1e06f3)
(k 7 9 0xf3354979e66abec52cfb56c6c40e761c48ca0ea145886a7a892daa107f1ce6e41e82ad8dc7411945d2de652e062b5194dc8c9424f95b4b8d8ad2228395b030714f8a321d5b1b39c2446de6474f36a88cc1d11354445ee2acd581903067a0cf6371d121a5a364860624288c6e32f3448f313242c6c41e3681b5542a5)))
(br 94
(k 7 10 0xaf1e6a511b878971ade70915e0ea60c0d0e182879ccc427c446370f102f38491b42c8495e8311b5781fce242c6d369f98a54518a5888f329451a8e8788aabde71314612aaf28de709408a320e2553f1b20e7ba36879e71338c6446d0687827cd2852648121ec18489bc6c3de22519d460c3c46ce29f4d827d326113985a049c93f111022168744b055f0d)
(br 96
(br 79
(k 7 10 0x10ea110713683cc5421f68d9d55aaf2968788741c9b5088d8751c696a30e22ab1b34a1d5b091467b91e4393d41c83843c6e7b09017e373d4bed62468da1ca3aad3d02b912d4861e43e0610e9b1eeab9192f13240a8cf78593955c2150e39a9c2054697c5636f5)
(br 85
(k 7 10 0xad109878f32166ac4d1242cf92830956a1c869e644cf70e28756a6c43c4bbcd0b439ee08f439ee22a96d04d589c3c2269743bcd12b9096c4de629c878d92342c908f343d0606112a727a5ca5c216b94091323d1287879414c5eef5)
(k 7 10 0x15ea4bcd46b91064ee1e1e687c4d1241c6514b79875aa93b87c4c5661731508752170f282f35ca1c578aaa128322684c3d0e26c3cd0f898f32170f84a1c2633943e1679abd121556aa1a8721e79abc6a93657cc47990f095090b22e0f98da1e462973985a0c11b30be50e85c3c242878dbcdea99)))
(br 67
(k 7 12 0x4492f40bec45df645497c46065b5158587d9173f11585abc22caf859f73311703a39d414665454a8cce1641d0d19e364ecab81c7445e5a9990d41e3681a7ca3a2e44488d66164340f6374b4f676277611079dd06270f0ab25e062aa83d04a0aa33d879634ec57d2d130ca53a831b8c89aa5e812843091b40d062af3)
(k 6 9 0x10f13f1b102f340c27ca78da0624c27e368191d3cd2e812ecbc45e3a45cea22e814f853e2a8ea05e6a31172366f07583a4cab8e8585419da4cab8789aa371908b2bec2a0c55e713))))))
(br 80
(br 102
(br 106
(br 135
(k 7 10 0x48d3b07b5788ea4a67a78a944bcc10f3b96bd43cd5e48c0f6afa5bcc91a2f1b10e29d273b7ac84498f60af79d55251e62bcf7613293b83ca441c678d9177d87da1c8d88733a4e762bc4395e7b46c4fd35a795e23b2d46ca6a373f4394d55d1b9d99e1719)
(br 121
(k 7 12 0x44d032d29245d0b43890c2d1541d2f4b2928eabe2c2a4c4d1244dea4b60e3ec87518449eb0b25b074bcfc7ea2a1ec204cb0b13e4394940830d2cf70796abc26ca343816662891f69b3391721d5e10f2d7ac6c2766790a2a4952983921067b4c966f03)
(k 7 11 0x8cbf50303ea1e330b12d0f7198587b91c1c48e0e45443c65f621c8ab3e062bc465464551957a1e17472768ba364664648c9199f1b838388cb5512e2873741e7e8dcc4ab96b55e671985883b3e071d1075785c4b31915348ce657c1e3619e069f)))
(br 121
(br 141
(k 5 6 0x27c57c5c54c7aae53e6799c3ed1657842a6cf5bc95287)
(k 7 13 0x7d99d175792f2d12d41cfe339254b9354b53f0f09b41d0a52895aa907928cf21658a3a4750b24c90a4ab13fc3c426aa216932c64b0327eaa90958a5ccb3708b26c40e46879ecfe1ed5e26f0323a45cf70f49884a0ea31eb036784dc0ca5a0e4dc3ca5abd3f2920645e1e7d92e4947ac8490a5d6241d0367a744d90f23a94c24fd3281ee1f294252a4a5ea24c3da7c7e94938a0427e654bac62ab9))
(br 126
(k 7 9 0x22e43c748791711943c8e3a67117879ec173234663a2152345e1eb1236295222943d92340d1b339963a2c51b1626722e7b87a4c1ec42a6dee818539ee732bc254c22557241c5292a94c66a6670c219cf7a9a16369f)
(k 7 11 0x7b21c8eb3c7a8c23dc98c5ea667a7c46d034663a40c8ec6d9ea323a8c90323b1b3de464a53b8788da6f252371923640c750f4283dd1b92c8c46e6e10ef746e471d2470f5887b08dc64f6911237ba06263234de371d67894abc10323a2a527326681a1eb90b95792326294d4ce71b216475254a5021314a494c66a6738da153f07))))
(br 103
(br 123
(k 7 11 0x11d3d6067dcbc2471d8187b2ac7aa0c4e9569147413a7ba5a46296a39edf60ae3d9f29155ab627250a0a5b4b8987a9734b1225693e2763a9b91c1c22719389139292542891136854f9294d55a4dd4140ca0937504eaa92469ba163b1b)
(br 129
(k 6 9 0xd52b489adc356762766725e3d5e68b46d0e23b1b121254cef323aa3539292e410b4135516f54760f2325e8d819e8eb910d4a4cf136a846cd589a1d5afb)
(k 7 11 0x11d3edaa839e68b1222dcd55c94a4d90720eb94a88cc249b9091941c41e3a79a2c2b61a454ad2161215a42cde3a2b46aa6f59839fd0e2a479c64fb2961c485474ad839fe271b09d3553f1e64dcb43d5071293ebcd023e4839e67b4e896bd5ab4b89883941569e7130818ac251d8d90744c83c7443515538d58b94b83bd646a3)))
(br 96
(br 106
(k 7 12 0x8dbcca790f8396e2ad3625aa5bcc4ecce13b33906c283c3d0f1307b21c4c4f64c50ef33288708789a1e859292173179d3c2166143c1cea0f72343cf33eabc3cd46899032069f2528abcc94a1b0f43ae45053110d44d0325947219190713f79c2c185e7139693549430cb42dc87a0c4c25c8525c861ef5)
(br 79
(k 6 11 0x1093d43dce641d0e22b1b3ec48d538da167d9cd5e12339c6cab7a8f710794a1d72751ee84891a1f21246a0bddea85)
(br 91
(k 7 11 0x899d48d8faf51ee4de074720646cacc4dee42c2ec6c3d8f54d4f98da16a3968879ba444dcb94b91b51bcc3a90a0ca83a147c8f691097a99157c8893d9f421a63a987d7c84e99cf69b898f71353d9f313485ea216870ce899ed730f)
(k 7 10 0x7d0fa1eceb470de214654384250a872bc4d52186bd4f6424f585c3c51a262150e4d91b578a721deaf311789848972244f343deb13538911ea52c7da1522145365c9fdee236879ee53e266121e1ce067b92d505eab91224261e799ea852b50eab))))
(br 92
(br 135
(k 7 11 0x14d556761766b192768ad043ce32a7ca48ea2a968f30af799950794d643d65a41c3392e41cfe57d3e5225c1ed524bd3c27e362bde74b8ca5442e32506461966a46e3a2831d4667647479cfc674b91945ac4196c28388b1172d7a84595f6141e524b44595e3989554d5479cd63313)
(k 7 11 0x21c439fc42c9fbed0e5ba8c4652d2b31585abc26cce968f521a4141e363ed2e2971b57a7c12f2d85843a47135788b2ac459464bc8c4ba2b0b9f87a8a98cc4c4595e4bc2e6644c41e62a098515151504eaa98d84bc8e071d14b5192e57845d2e324fc21e7ea31193e88732a2c2054643abe2a22a8b07da6e6743aa443abe3622c22a8191a5e06f3))
(k 7 11 0x1ea8ea14a923a23a56c4ed215b13a99cc152878e8874850b7a89daa4505357aa148d91d3d65a4eca9c6d0a1f53a7389c3c1ea67439134744861ef54293b0304b53f43c2e3a24a90c0dea9708ca0e261d5ea23626c8785cb63aa3)))))
(br 85
(br 92
(br 106
(k 6 11 0x8189787a2422af39f888ab30b3ce1e4743f92f3f0ca8b306062941d6223ce82a98da1c8791b43d521d43050f0f3f82ca9479896adcea8945c4cb121e15c8c9844650ef30b11850f0f4590f3cd2e95)
(k 7 11 0x16f03048ade264ac6c4450344c504ea8ec6d1e1d48da456ef71ee40d0f232fd43894a3e8dc0cf7478a0c0c46ce71312d3abdd6e1b481a1e4551f111224fbf4fe122b72ee89a1240bcd2ebd21652e363d61e3d4acd56060caaa9417aa1c398f522516b71128f898b727c7aa3deec1))
(br 122
(br 96
(k 7 13 0x3da446a90e5892589a146d09d1b486a166a2174992a4249672510ea3dcda9c89dce63f551219d8f7486721ee9b2067992e6a0f66a94f7ca2e859e9941fe2e2730f40d4e43d0343889bcd2e4c5177bc8c85890bce2642d8e42c48c4dee122ad12275089489b4928f791853d2e261446b246f74d88f06a996971343a161e244496268505118f433550b3d81d0490889438f31e71b43e272d)
(k 6 11 0x81d0487882a901ee9152d056e2c5aa2a49135448962ad8589ea444f5222456220c58a463285162d5122ad8d8295024f522296424f5630f79b1c10216e3dd2d23137b85b9aa2269156d0606cf))
(br 82
(br 99
(k 7 11 0x3547bc747ba4421e7a90bcc92a222142171143add22484399532d0f68dc65098788dc9443c8dd06073d27b2121648e065053121f3d8dbde3a131444f66a91944481cf63a8779a2485a1e26254c450f14798a76913d9aa4641b49140cf66acc5e6950849cc4f63a654886124430923094a8328c21cd231d7b83f994144e630d0430c6642ad)
(k 7 10 0x2b456c4c56c6c44d130f113031124e8892b52243c851032270f44adc43ab4e6087879e68910ead3f842c945064a44e330f058e83254488523cb78ca440ae7348ab5eebd1132551d12a3fab636474479aa4856f4125439ab6062068d88989a3c0a39cd231989adc194613f84895ce6ad1fa92a46819314f4ad8dc75eecf))
(br 77
(br 99
(k 6 9 0x13216e60bdd233107b90d8da14d55484296ef74ec746aa12952168d88707f3087f2467348bde3aad)
(k 7 11 0x589fc22583031030e24295b1b3f8f346c42c0d828723a4652d4895a8780e691a0c4cd510f8988543b0606b705ba7444d6f2d21e2c55a79c257a3cc48a130f0e284ab5829711b4291e5b8fd282b7878a3a3c9693d8cadd221c4972141c473aaa32915690b848489314355f8ec6c15b1b8ec8c2a63a14b5ba74954882b9cc7f56c4d9e43458a83250711954192a4485c2442cc492a8a3e67a5566a84ab582f7))
(br 72
(br 137
(br 103
(k 5 9 0x11d3e48c8454655ab707356c0c13b2544824b4b39adca98c92a07f26a7ba593539c655af7)
(k 7 11 0x11e4bcb52b3d27a988f79285bc251b10b3d08f2ddef25a08954f479c965a890b78d9111c48523ca589aa24e6b77b8f323c9ea162badd2f190819551b0e239bdeaa0e6870e6b725e8216f1b0aef78cab47c83dd1b7d8b13e61e6586822a166522a9ea4b2d1439a8fb8aa7a16e4392e751033a88abd92d051245cf71ee8f1ee2c61e1ce8287071af8712ba5d5ac1))
(k 7 11 0x13d1e7190a0c95ee3dd1b9e93a891039e8f346c8da067f2aaa0a327b5884dce70b0ca42c6d037bab40a94495b1b40deecf1037ba7a10e58c6e1a1631b3ce321cc711943f98e31cc246c47d1b464fec732ac4f75692d464237550e63dd051956b1d2b09))
(k 7 10 0x8dc642270f44af444b0413e855ea542dc978990b7b8c74aab42261e225198e897568445aa8910ab12b42aa8c9c438ac55b096387e8858dc3c3f92ead1124b9194295b095e843d0a6521e96875a089ec3daa8913f52d2ead08dc3cca21e651d51210b4112e6556c258287))))))
(br 125
(br 102
(br 121
(br 50
(k 7 11 0x45c141ab99c97a828714ac78dcc44bd0b528a52828bcf52b21058ce431e47415c8931faa535463a36b198c5428f1543d3940838af491a8846d1248d642bc972470a51988acacaa590840a5c46cc7355129512691a08a31fc9731d6325)
(k 7 9 0x22a89a242e5aaa31419ba2e43c6c5493a52502224952e68227444a96430f12a2562a262956a89091542e628952b1c46e62162489f431e42959e90f4dc8d8a36aa1c43daac744a0c589155c85e9f4959e90f4d84568298af47ea1e8ab551297))
(br 106
(k 7 9 0x131449445c91225c8da54ca811470cfa3d057225a46cca959885114621e674725e327512a44d1b9e846e62953296111346e4b412268aa37314485494443952611c44b98e43a36b18ca0c9da2e2c5415ca4a2769321c49d048b90e4bac6330f)
(k 7 11 0xf7678612c6328310e162658b8528d2409959e910b18bc3c24a2467a658b88b99c7ca325064a916794124a650f64986543c650b1b232438bd14a63a1c6394f1b087a3c2d0645c7b06592a1d2210e6520e72a30814a97a0fb195881ef316799419c33c551b67d0433d2a25e6711e15ccecf32d5411b33a4cca16287b1c652245ca0a2e31e32cf0c78cac67211b498f658c5e1efd)))
(br 92
(br 50
(k 7 10 0x13912a58c3c8597aa30204cf2f4887b87bf4c10f649888cec98cbc88d650e06145a542050ea33a8a722e9524c58a5c19cda4e56144d1619d2e8787b5433ca714e22d9e87a58d59c9191ab291ab3587843a26570a3309ec232cf459464bcbc21d16102875192ed57e95935498a544c5aaa308b6a983132c62af3)
(k 7 13 0x85a5ea3304256664553351b5411146e9e8ca559e21ca7a5491a8daa12a1fc8ca2d0e21d46d53ace422e7f8d91751a7c10e89aa48ca2e362ae9b1578aa371951888a2a8ca548a93b4c632a563bcc528a96a8f3102fd0104cf4faaa331112d464fed54a88ac44fd22ed55886abce270f0518b128de6bd8a887af47ea7c4550f8cbcd2a24c81a829da2e8710f0f12da7a3210f4144a7c8a93b8cbcdaa97))
(br 137
(br 103
(k 6 10 0x9153c6c0cf1109533b568e3f52513a65488a0b55112826a9062887f25e9132a1d5b030fd283254883da744293b1113afd4195323c52d22429ec48535495533f90a489955af7)
(k 7 10 0x10a8795af71468786579a9c5690f3290346d2227a46e321551b32a0c155062b271236b132ab5468703da9d174188745d5a2246503da246196c5de6af08f48a1e216a323c3ea7f2f568950ba8908a9f4bb190899fa3c2b9369d79a5c48811f257b996161048928e87994f622e8f25c8b8f74792eb1568539949717a29daa892b5e6c1))
(br 87
(k 7 11 0x13b42c2ba1698bcc88890ab6462b50f21e56c461644485a2b312172179a9421a3dd0f92c2cf3328ad4fb048b95a233174a9250619ea3244c44fd06948ab50e3f448ab456bdc7e95a0af194c5e6954b888a1c88c3c8890e08f3d926f721e8aad0f6445314abcccabd)
(br 82
(k 7 12 0x92c0c7346d22873dc478fa32a8c19516194ad35606196361aa8b0836aa43030833388f3ccd53f87e932799948335517314a88f10347932657bb3c3f61e2329507b55e332179895232b1125a0a33215684490b232614abce623dd1114628e224ca448c90ba5a2af307b3ce96355113f52d484e681911494fd1cd032228cb5488cb52a2b4d5242f358ceccac7)
(k 5 7 0x274f70875192ebd1626a8ca7b92ec112342c7524532c7))))))
(br 75
(br 133
(br 140
(k 7 11 0x1631d3d4589554549511eb18784a9630f79ae415a90cecf317256a1d6e47440bd5aa21cb923a568b7879e6f542562c706321c855889f5193f15248b1c588510e275a9a741c4b18793e3d53548ae56e1442e61e7123a2746787ac5aacd1332be6209548a3cb72b496bce26081a5bce1213a48adca36682ea555516e9f1115bc3c87bcd72bd)
(br 150
(k 7 13 0x13a6097a244bd4560e1825e9d5120b0a456ecd1e64cb0479af4ca26ccd6a8bd3552b310aad2d7a57844bce262045e9035543c4ed021c481aaa26f366c945e85255587922b73289f4a889204b0c3daab90b95182265d5ca456e03e93b398eacd48add8e2447d1e69d2644ea7d821824f0cd2e50221c991468160995aaf5)
(k 7 11 0x7aa7ca30ad2e68a98c444c5ef0719a5c8c72e4bd1824993219cc15e99662304b9355eb3915a4c9aa27ed551a0f1d23a66886972a32b57a0eacd6ad5426aaac2463c755a162c70af275e63dc9d5bb364a13ac109cade3e52e4ac723a1635192b55ea11d9a9ea222b0a1c8b3062ab70b19ca2a47432d5622d523e2c4cd8ebcd730f)))
(br 145
(br 94
(k 7 11 0xf740c44a3224572fd3cc839e641cf389883a8cf3668913cd734b1823361e568b92c4cd3393946430481439734109d5799af92c60e334a0962b979cec51982568a31622c5726730460ab50e28a811629d2e5e69b)
(k 7 10 0x102b11631d1630f2969f0a33e92a254a340845a7e8158bcc28c87116b18e8b15cb1c224aa9e67d89852df2850c679a75ea244ad26c3295a4ebd5622e4f517243d037abcdaa2b44eae43abd53ec10e23dd2219d724f48921ef50ca5061e8aae5e63cc811e6173073de96914f845572fd10a3dcca7ac1c455722e49d7abcd6221e7127c4cd2d8389e9733b87a048ca0e3d4b987ac5aacd))
(br 121
(br 140
(k 6 10 0x296fd16245a96116872c6770f0879fb3b5787ea2a0fb5396a044b5369d8989b12a58cec40d2e1252c9ac2447d2b0f25f155caf421d0fad8a0a6af5a58b910e90adc43b543d61e7e89584ac676c7)
(br 150
(k 7 12 0x7d35662c112a20f3b57832a0e7d0b0ddd6f0fa4ed2cb635a2626bd0b0c4d1212a6acee1e25e4f9ab4b17a6acee0ecd1824e9aa19a4ac3d7a9b276274478ae915b93e2758241c4f6770f6394b04a9133d9dc3daaf5)
(k 7 11 0x18e335ab3d0ca3567a44ae4f50863f82764a9eb34639256abd421e52b935d2c7aa2642463bd4b91ea5cac4d5a5a2c4e9722e49d669622271f5ea6c2e6222e652334ad3d44a8c7569eb410c77aac6422c456cf45cb363a112cd04b1833d90bd4081a0b34b18e89ea0e8794ae5ab3b)))
(k 7 10 0x9166ac487a1c87a5e4662ebd21e568b943d9a930b919a5ea6d2241e3a1333dd36910b97e9257bc745682e6667ba6d22bd8c89d43466983292529aae43e99a4a57219a589831f4dd4c949722e5fa2530d2e4a090d58bd5833b87adc4d89b7aa261aab911d83a1c5c9aa1aab18e91d354f590ade7703))))
(br 140
(br 102
(br 133
(k 6 8 0xb71469d0a95b93e2bc4ecce2a4a539adea629a5eadc2495532a1d471b0895293a4a8b721d4611b33a4c9d16e8b16e43a8d62d5)
(k 7 12 0x3f43de0e7eb3c4593343cf794adc27e8b5b99ed50639ec63a8dfa31c4f9626accca5bde0f231265183f67a67212a3b58fd41c589ab0f1622a5ab550915052621ca96a833a4d62619d8354b1aa93efd1555e9aa29c51a1d622c53f0791857c1cf72128795e3f58e7ba4c13949a14a35894a28275549712268387314a677eced292f522b70c258a7ea71b))
(br 94
(k 7 10 0xa59119e9471b05bc6c7fa5cec9d879c6d3b9e84093b07122ad12383a16a313af3a5abc43de62154b22a27d0ab121679a8c398b716f3b3cd0b3d8dc244a458a744e9ec4396f0b518f329614e818a9ec4b51583a230b5788722a1f50af32a651ade3713)
(k 7 10 0x7d51c4c4591342d46f52b48e88b42c58c6deaa9043c6ce614b89944b14588ec2d46a52768e82c5ea2a55e930a90859dac5eab713b568d5276f554a1e364849d1ea54c6c7a95ab70a9579ead50aea55158493b46deab179b1c3d6969d8799aa29cf73dd2e264253f1ea276134b4ed5a28c6a94679a2ca5bdd4acf)))
(br 102
(br 122
(k 6 8 0x1070914293e23c8558c6c43a0e53d412433b2c58ef308da156231c7cc6d22b7079b1e722068231c9d0a71ee76a990962d5)
(k 7 10 0xf68396e275e62c258489a0c8c4a6c22de835309331e8248431d2b4132bce363cc873dcb706721de66a8a55ba2617250c73d9aa5b8af7980f66740a9496b547e8fd2828f2044b682c7798af1e63dcb5aa959d9410bd44adc4998e538a72f53e1ec7143c8c428b72427b529aa0f66aa1d2b3b13e24c914396e0bdd052a9363bce373d))
(br 99
(k 7 11 0x9508756b544c9622446a90735443c6ccab18684ca1d121e69dac48da1d5b1d09579c246a85892154c6d264ec2156210ab148890ced531b5b82a6769312a13b4b50d3d90b54a0a924f64214f4b92ac5e6f5)
(br 96
(k 7 12 0x3541f54e79891264ad3550e1f41951586a456f130892b4751625794e43996962b42456e4fc350b090b70ce2dd0a9927e1a0f942879a2e8558a9c16e6542a6442a7e362a68bc6c4388558cec495ef0b47842a06b127d3a2169927cb71398d8b71ed399d87b2dc9ebce96a70ce57a1daaf5)
(k 6 10 0x15a54c4c548a0a148b58bd444812d9dcf6828954851458569ea8b58a94568614a93d2554a42c2161ab10caa58658d91786a56123ccb71e65b842ca60f3b14e439e65bc6e26bd))))))))))))
(br 95
(br 125
(br 81
(br 79
(k 7 10 0x85a5d170c1868989830d07d33c568f33098c34d22f4ad2647ca744eb54fa1130d60c9c3061a182ff8a94921625ebd24729b3ccd2e25e2e1826f1122475f27347293172fcc5ee1ec8943497a2a868c137840c366b330f225cfa305021d4d50eb3544d264eb9)
(br 86
(k 6 9 0x7b25c2861a4ea4c44911869f2d51261830d18315999412f4933e921304d2ff24e9987b25d7a26a8955919233512328ad0489a2e7bc4526b9091bdc909ff2745d26af)
(br 58
(br 163
(k 7 10 0x9b33466972bd1326a891bdd360956acc519669726f0996a832af4d50bd98b1d36216c712ad566895355727b21a4e5f24e662609614c4c18a9315e8f91322c3334e5031525a5364e456667b6abfc3dd72ab)
(k 7 11 0x12318f0b093b5632ff063c2d17988ff12ad58cb343dd8231e2249c85c5cf76aae44c64631e1624c85a2eab5792308aa658f0b45d9a42d153dc42dee42cf78bb5442e2e12ad529f0b7baad721ac9392e931aa4bcd586ccc22a96aaa55515434c6992ac3062b5f63c2dff39))
(k 6 10 0x2f45c8d59c86a99a5cce4df23012b394cb1c26662d54d95e1314cb544c84c62a999cb1d9b0b0d58c87b2ae21681b1a66632628a8a1a667b0fa6386a6672ff))))
(br 77
(br 106
(k 7 11 0x127156c73dc7fa164c9333d84e9824cc8c2626321e66b52664cd0e26731223233051ab99c99c6383fe4e7bcc56a40c4c4cf27262678cef75c8973dc9392344def47509d4818b529a92a1ac140e4e263117ba7c21cc7998ab2620ce9d91c641fd830d93860c3606c9)
(br 96
(k 7 10 0x8ab3c4c50aab10b8698e7f99c24b1355c3c1475c99e2a22286bdcff0a739c9d0a0f798a4f0d11ab95aa7c31d3311a3ec9e1a13993c3449e2631d3325f2786d14ca12750c8490cc50a0a749cc70d24e81216c70ce9398e8520629e2693a764ac9)
(k 7 11 0x2623250f3de272910f3262651e4e0cf4727cc998c343f9ee57aac48c91c2d9a20685b2662c70ce93898c36072f1ee13ef79891321691b1c4aa2b0f16289bdcaf3d848dee81cc5134cc4422289cc443cc755c568e2e51144e5e22b331931367893a8e3dd3e6494c81a4f2f0ea64a4e7ba667b0b7a667b5e919648b94f99e46fd)))
(br 85
(k 7 9 0x7b1aac922aad1aa568ad3fc9d0308b22a737e88b6ac3c3448923498a1a856087315a46b058eff21e285924c489c3c24f3192b2532344a123582af0a99ce1e1169f7e88b21e1ee939d4868d60839a343d893234469b61e7f0ea48d137ba062266d87a2daa1cc8d1fc44e1e21e067ba2d5ab9)
(br 73
(br 86
(br 87
(k 6 10 0xfd4952e43ce63fcb98aa4e30d04a28ca4aa2a48e7e4cc7ca2b1392889057a29ec94c56872124a4a5398b92121e90d84599d8194bd2aa59a2bde4711)
(k 7 12 0x21e731fc4a65e970fe6acfc8a8a2cbd2e8b19e143454ba749f9ee44486d4488a4233ea2f74293f222f74b8a1a5f2908757d17a1a5f0d15f8ab55161eecf3e497a5d3a7d1214b92f55d16ff0cf24f3f3f8b1277111c4464e3514b8977b87bb3c99a5e974e8a721cf720648def5f10d979ee0e29743ccd16b9))
(k 7 10 0x5787ae42e61eaf15e21aaf13acd8785b22ccd0fa44abd929909d648a16690f3255e0fb1522e7b26a22c58abe2b0f21e7b91553d2e25e4e9f5cbf413aa11ee40d16b16485a93a27d2f277f8c9112b523224e81a1f2521e93c6592a16687b92f2b10e25e770f0cf7b87d1ec99a4f2f4ba7d72d5))
(br 127
(k 6 10 0x86ccc8ba16978c791a26253438a890c342c6871599ab418f2344e422ae63c845689f428ad27d6b0d998ad14799a7e2ac1056b1e2a48c4f85c90f6156c5666d5)
(br 102
(k 5 8 0x246a16497263bf42656a2471545d132268bb254e232cf1192c9ec8cb2542d5)
(k 7 9 0xc92b4b110d25f29648a70f764a8499ab5aa7b04ebf5920e7294344b9f29d56881b248aab48c8da7cc3daa87143569170c19dc3c43626ad2164c54591b24f6af1624f95e1eccf117a2833a362a9f7e8671d43a881cc56a9f60861444c104bc4e6a8aac55a46433a5c7b8ce21e1ea124633e5621e1ea710eaf88799ab4948a3cce2a40e22246f728f3398a7daab9)))))))
(br 129
(br 85
(br 91
(k 7 11 0x1eea11930d60a6c948cf21ac190a2aff19233ca0c555b0915a5494209d399173b679411432560bd4568ea6a90f468890e68d11a5907346a8656b90459b57208b5697268d0ca1a862a04e91b559d9cc45ae59f1d08daa885a090b2352b217371114692b85d545cd04ea0d146b04bd41842a84468594ed563a2f44384953744d4d369d2268e90e21690a3a894da159331)
(br 81
(k 6 8 0x60c9c60b1c5698267c242b4c1246f7678b58c1a0a47272fbd49585f2263a1399ac8d093064e27298ac323305eeb9)
(br 161
(k 7 12 0x50c748aa3aad21a8ab044555a276a760c244e87731c93b3d5a283276a88322c7360bd44748abfdfa4251d1fe22c7985c555a455aa142f51fea742d828708b4f8cf22a67a2daa026e7721d275f10f0b45c54cf5683a95a87224568ea8b23582b9)
(k 7 11 0xc11317e9235691342442cc492a46f549d828710d5688d60ae498a3a13e2ba6d0a26d321ea5cb3d5a3d48aae4475275cb3daa3fd090b94266e95c54569558e95593a56cf23a4c89b42cc432486ab4e61029d2341926b7aa1a98a153622c368ad4ad3b399168d5cb047f57))))
(br 77
(br 91
(br 152
(br 155
(k 5 8 0x45a64b517a2f572444794a6e21c47d28488ae6aa9f22a97a2285ce45ea4243652c9)
(k 7 10 0xc70d3fc346164551a5a9d4a6831a9e5f2b0a1398b525371869155bd577f88d5ca7c0c62f6a69d9289f4be5222cc10891e64a46a761ac90bd978c1256648f78ea86524a4c93f54d256c17f8c1445734107d1928d182570a139883325827b99652264a111546b0430542b57f888a3a4452f9490e8d272889d57242d114e488c743f6268ea227508d4be2688a3a5918250b253b55))
(br 134
(k 6 9 0x4e41ff331eb2f4ed83550c19dc3c84a423065213ec1aa84ec84b11fe7ab06724ee1f4b12e838892744be267d23582c9)
(k 7 10 0x1291eb2120f1d08d5c9a22760e2128890e9d60d5460921455074743253a305aa274a4b04bdaac4e4a20e9d2c443cc99290f90b05ea1cc475398a982ff689f44be1241c9d20e60b24306770f9486a9eac10b5356934d908b94250f1ea2652984a7e2a2744eca4d543cc913ef5928fd24a3f6b6971417ec54506569dc1e3aa1)))
(br 131
(br 145
(k 7 10 0x2e4a0a52f523a929393251d193297a9ac3351d9e89927cc915258c764a3251d18339183414a5ea7d0cdaa9aaa2941325ea1ee33a7cf59283890a4c8c96ad24429ab418ea8460887879924f972132b121e6493ec14a5ea8ec3432a1a2756221a670ce9d5e82f573394750e2f4c70ea9597a9d0fe63a645aa1526434c7162508b14ad449d0b2c16486716a19d42609cc60ae53f31)
(k 7 12 0x11d13a869aa12ab125b2492864c951d408c14e652192c14e8c15c89994e3f916194ce9921e23592c18681fe1ac92831d6acec6484ccacfe2e58e31caa9fc4356a63a6449511958a15063a64b54262869e56a859da4c0d75f338992d42d61a50a146a9e4c11312850a14329609cc42982334a93044551a428eaa139850a1442b061a0cd949418ea85aa234948ea795c99ea69f))
(br 81
(k 6 8 0x17a60a9c7aa628e91d6abdc09cbd5ab237b9314758f0b10225cea13143616c729d3243491a72aacc57aff)
(br 151
(br 96
(k 6 8 0x2c41426731e162654f2b2aa3fd2916ab9988b55561a085ab99c872ab2750a7c9287d7a88d0ce7d0ca878692510e9d5389f0ca429aa4ea1d42c9)
(k 7 11 0x9327c17b55989252973117b558a85ec4531918c926250a7d0a5344fcc498aaa2e562163312e4a14fc545c962649254c57b2333bf453a4e4587508986b24fe08ed9e46aabfc8aa470d339213450d4c58e9923a649211930da69271425c8a4a850d9399c3a8c69731e464ac59285254362ad5))
(br 171
(k 6 9 0x2d5310fe63a64d509bcc4ce142a4a4a86c9c42cc5829f13144e3a4851d2669bc55aa0ce9f2269092149d2986b2582ff)
(k 7 10 0x29cf731c17a4fcc49991c44455fe14f254c646fd0aaa3a4fbde46d519249d3ec10b16093728488d55aa225151159b91193b053e27c8ace493bf4868978e8a19090d60a2ad57f90d31c98c44929ea8692550b045fcc950b561619498c34c71314cc444f9fe98bf43d5422627aa859224b313d562142854fb0459c7a9f449d930d5884dcff31b24939ee9f50b564667))))))
(br 69
(br 127
(br 91
(k 7 12 0x26f214748e91d27c753d43d4b9a0ab48eb462b432521a2cf8e84fae418682ad3462b5525233e3a30642182589a343266a5c4c49a17378a9f41fb553262616b3927cc94de42217391729f8a9558ecc4a59924dc454a742e725355a64d2e424556227c949ea6ab25830d)
(br 106
(k 6 10 0x12b4b897918a167c744389bce57227c58ab48ea86931515a1adea3d48a92ead3e84cd378a9824b99f4950c8419f1daa897a5e96919154866f0d)
(br 96
(k 6 11 0x8d2c47526f2b1415253943ab452531435559786b43850ca569252b953829ccc67ab9691428d10e3aa52b99ba7c8695a538ea4c50a14991c35eac9)
(k 7 10 0x1dc8708735a166709f474c9439314355534a5c53a8c536424743ec848ea1a29286c869b2f4b87d14d90cbe465550d1633726e266aa2c30d556972f16a4689921d421dc9f21e8221d63438aab4988aaa5ccf48c13eb928499aacc63a28455e82ad2649ba62b111a588b94c4a14fd2e2afd))))
(br 92
(br 103
(k 6 10 0x13591a34751319188d1d5824456e22aa16acac455117e9111023c8ea46c552360895c55116aa7c0ca3ac45415b89f285ab1d)
(br 91
(k 7 12 0xa0c744ae22109446ab2b89889ab52b8a8a0c4e3b5f10b8a90b4c622505318e93123b5f1272f899d441d5a98875216ad8a83ac541f62aa08934cd0b32a5c6d8ea1c8ea961f55595883a2aad3562625ca714f4b978f51c48721b13b5ca4444ca354da6084b94144c46c230511355310da60d5486c3c1d6226ac745550d4b94144ab6273b)
(k 7 13 0x12ed50b29192343c758394625f1d13b4a60e591d5aa129bb91512b88c76bf230289debe1c4511850d1ce5241c9789cbc4483ea1b2f4b94383ced5a93032c8c9199dfa60888a824fe5e859443d50d91886a347d246798aac55a2b51d23b0b23a41d1556cbdaa872620a7aacae2a8593723b5f141839d441deb2918285a1e469f)))
(br 102
(k 7 10 0xa319e64a84325424f99e1429f8388a91267aa56e7312f50946142cf0cf50a7e0e8111351832642cf09bb2513315b8b71294c646cf27c344a1aac760e9d16a112b7518894f841ccecf0de4990e67c7491b2441e463dc8ea2b0767a7d42d5)
(br 122
(br 103
(k 6 10 0x41d0225e91a053eb528447532648c927d43292aa2724fa3b0791a744c98213ec141e470d1464f892d052347542d5)
(br 133
(k 6 8 0x81434d50999796f630d5a6897c34d515b374c97c0c997a5e4a1ab1d5bcec4088d4e88eadc8aab4c186939475aa87)
(br 145
(k 6 9 0x1fab4a30ea9487ed514f074bc7b84c9946ad060e6f20e7b94e26ed525307ada7c4e89f3265e2755a25f0d608a7132609960e87)
(k 7 10 0x44cd54342c4fa90d04869ab1d1419fca441e522724fca68208aa350ead21ac9a5cbc4b95a25daa4750f14e35682ad838c92b42852ed521a6ab044a52556a1e43458942d58ec1d0e21e9323af716256a9c2b6522b64a51038a353a6d068994711f52623b55505ee9710d53b056f3b))))
(br 132
(k 7 12 0x1924a49d4355a9309d42a2a9f1075093a43582cf182325554eadc86a3a0656096f311830d6490b2229d1079d8b13065f0d56a1c4bd821454a51d2360e57c89a1b6329a8ad5e5ead49850b048aab53e41c86b059e2744c56a4ea2460c344b9118390d8aab56e73)
(br 137
(k 7 9 0x10712e505114a60ead0ad2860ed51622c8ea6484ea5d074355b2f0a9af8a9978aac45314e8a92b44b982c925e9d94828a74c92c464b061a1929d112ad6aadc2b47d436be4c43560e60ab498a1ac99785b9aa6d24a8887d2230d5ba5c3254ec124a55652878d12b4a128345142d58ec1e7687)
(k 7 9 0x19f25445071fa2755a25ccf5b8ad344a183d142a471928992dda21447156842a2b2f33d0750ca43293225e29e232356858a5ccf5b82c95aa71953b83c34588b52c61a2c471454a0c1d5a4550733d42d5)))))))
(br 81
(br 133
(k 7 11 0x18ef518ecd0ea5eae431dea2dcd531d9a11d4c5ee6396e7522284a62bd5c97c3d45eae52e23af52e5ef4f0a09394beab15296aacc56e23b49435152245c9325ecc58e4c4b712b6a886a2b55979e5094b89898e5bce490cad82ff)
(br 149
(k 7 12 0x2e44252e63945424b983931454cd0b94ba0f13aaa4c6a89d848989f4d12259a1429328289093259f572b713a3de526a9293549617a40881aaca61219c33ca413f25aaa745b8ced566b3c31e3aa78f71ee6b4f90766c8c5081424ebf63a84d5484d066226321609094759e12e6b31e46ff)
(k 6 11 0x83c7527109939293563acf083bd53e3544fae63b2316e4c52514e5bca47ac8d9e16e41cb71d59ef504b98e5bb04cf3abfe72424f5568cd252b9262ff1092525eae52e839ad3f4b)))
(br 133
(k 7 10 0x21c275ea6690988a5e990b94393711d889155ca1cfe7b90d1ea7f911455732f4bab48a99a7a83f8873cc544365e975c89d5546392e797fb542aa9d0878e8ff276626d16a21ccd2e4f3152d8891e44e97c13a7d368cd2e5133b2aaff2784e9424c92534bd47fa127d23a3c89298511aaa1c4750e5eae52eb7)
(br 149
(br 92
(k 6 8 0xbdaacbc3f92e12d8f230759888d3e91550c1cab8979789d20e679fe8650488d54faad0f233d424456a143074bb5422267d553a1e4236ab312842c95516509259f52eb7)
(k 7 10 0x14115a284b73c8aac1def2920e97a7433d3ad509b93a7d888429327d0e64ca860e12f552745560e14307979cd5a1124548ad555a2d542735bc240fa56a5cc79787d33c84955989cc67a624f13190a3a84a5d6eff0a74dcc797868a9c3249997a85fa112978f767a85aa2649d2247d4c44cb456ecd))
(br 157
(br 86
(k 7 11 0x89849cc49d57424f767850626592c4a0aab09839fc6a9722f5ee0e63e8caa12235584a5c0b2d54367e4e8a709d97a5cf71293549d3e943078989baaa53bdc67a75ea2831d4a4678f74b96a5553b115c9074dc8ed5450ca11424ad54e62247d5cd06125b)
(br 91
(k 6 8 0x1218e99279212731721f4b97b8ff1ab1d2e4f23251d84a5c5a8f52e67248525648889a250d541b56250d063a3d44bae61e5b)
(k 7 11 0xf54958eb10caa12aa87a9c4750f538839f47ac3c7ab25628504bd5483ad4b14188895183c34c70651d5423d483a856a63d563a0a14363a435eb078789731ca112e53cbd929907fc34b95a8278fef52e44764a1f487869b48690d7a972975889743c505126792f1d0c994a4a09eb104fa4a82598ec1d42d5)))
(k 4 7 0x878b1284b98ebf4509ea25d72d511d48deb07))))))))
(br 133
(br 81
(br 123
(k 7 14 0xa2a1a4e9ab130712063a91a262b463aa4f6434d54b891ce58223a26672652725569e899ed413e9314e465274c7262184c19cb54bef50c74c9095e8c12648121499a56976aa6c3e8ab509062aa935688325a1953a609d449ab456af672af26227e5a4ac8eccc0bf073acb5521aa812b42fa7d2e4649188196a3a650eb412632b2f672b9)
(br 99
(br 86
(k 3 6 0x2428d3dabc84af4ab)
(br 58
(k 7 11 0xc19cbd449ae4254b9918b9334af26d122e26315e7a92a8d071b8a7f2d1724ad56733109895260ce5ea454bd5c9ac45692475ea3d51d92845582890c7230992f64a4fe2a11a639193f96ce662125a8925a084dcce63231eaa087ca6418af66339aa9f43e51522b314d84e99457a36724c51d91aab0d)
(k 6 9 0x2a48d1253ea6411b313d582668ff21b1d273311253e9394543eb36632d21a3ed55323fccd08c9f5fe6689598ce57a67)))
(br 153
(br 127
(k 6 8 0x13f154c45562a355399899c47542aa9213061a0c6d54e66297142868aa9d43e9729f2f662b709f29a999887d2844f9325ecc44c97a56943558a851e627955410a3adfe9298c8e1b07)
(k 7 12 0x12524b1d09f83bd42bd7a5089f7ad143453127cbda39313062e2264d89f66cc4c15b89b126af13e106bd27e32cd1324fbd60e9d2aa41cbd2628eadd360ee7b07b98af451e6307098ce4ea8e95b17578ad27c60a6241e72997ac348ba0e45c49937075e94d41c50a83152c2a6a73313056e41d171264baf55a25c2f475c597c5ed3d3eb9136334b90f69b4b83dc4c568f6af8b89b334c12e56ed5))
(br 159
(k 7 12 0x668bd2ad724443d956d5898bd132d50eaab578d542446444c6f4ccc5aacd17a265aaaf33d1c66897c4d093d4fa868cd6a856a4cbd5ca5c1d4aaa5a8ea65ea2059a4b55e2b43d6720bf5f8a9d43aaf573070bd869aa8490d21a757a9190eb310ead56684591226260ce489969d572b7)
(br 165
(br 86
(k 4 7 0xf528288982b92bc7f95f211427fa5f09)
(k 7 12 0x5c9fe6ac6525226a14343fd320c295264d52ad5e09b96af60e2656f311fe5c9ea1ead52e4ff3e8ff2dc7fc1eaa454669731741e861fe97292b70c64a8b95ec1e623d4b908183bfc83abe1b392322de4a8684c9aa559dc4d9aa55ade6242420e4bbfd323fd7a3556e55cb6aa11755abc408816ab345bbd44ba0e5bbfe7283025ec668a059a4bd314b41e4814bc5425e2b4f5c89741dfe9f))
(k 5 6 0x2642062abd0ff4c94351d7a4b44957b478ac1c4e65b17))))))
(br 73
(br 123
(br 131
(k 6 9 0x9d3548e8c73089d9c85ac7498c4d0a9b1625e91d325320fcc9475aa2ab1156abc1329d3564635513969399282fa273f25aa0897216a29ccee3af506ac752b17aad4b8753d672b9)
(k 7 11 0x1ea6695f394747a99b0f23a8790a2c44c97aaf3dc44aa8972149d8987b7a87b578919439fce572ad0b92636d1314d9ea6697265298852462c662f5262af0af9cae4928c9989f2cda185895a33456abc7f3b0579855a509d4898f5878cd2be5a993db54222978984e63a96cfc4e90b311139d8d59fa5dea262851319993d364c4d566845a247a9aa5ea5d72b7))
(br 99
(k 6 9 0x2764dae4af1157f91d09d3ace44dc55724e4c957c1c0ca968651f6aaaf3aa1e1212247d92abd92990651f43ea74193313ea6495579152aaff07b9ca2aaf19287bd562d5)
(br 135
(k 7 10 0x3d44eb348489d7a95e5548ad0d72ad05593aad438ad1ed5e8489723a4595f151ed73110579b866972579ed2e286650b9a1c550ed51114ba2a4d84292e9d8484ec959a12e8ad544e8b1285ab3f7a844a2a8b0fa5093b21cbdaaa5d72b7)
(br 87
(k 6 8 0x21b118e93725d929922a4b88ad0e6ed51173d89ba2f15a1ab44c830bfcd5b1896d0c4c95b3f8a8d517a68933390f5435326ab24a8ab66707)
(br 153
(k 7 10 0x1d50ed511543ab4aaa1a1f4871aacd13eb9988ad15ab98a8879fadc2b5ea0ea56dbdfe4e44f95b155cc1c44c871ed5a1edaa3248aa12435ea7f90d22b555cab65e226849f48724a1c662cd13e2cae56e0fa5561aff1422d4b12b4c246bd44f90d56ae60e97)
(k 7 11 0x115a19dc455aa25e1625ca2355a1c555a8715a2b5ea22b1d2b50e0b16a91d8991356c5573070ea4cac69d95d4544cb362614136a2b1d0518aab50eb720e2b61241d0920e6a90d88c746aa22ad43850b559a227072dc2c61aad355ea41cb70875b85a9660e6ac74979070fb4d0e2870fabd8aab57297))))))
(br 85
(br 91
(k 4 6 0xeb132b489ae422e864d88b5cc3c45936f7)
(br 161
(k 7 10 0x3563a4251d4555a87091a1445c555a2b6123548d1dc6a982877a91511545ab4d5305730f12a468d53048891aad43b1c4682971731cf675262c94c83265b3148c4c94b43d427b1721171d43d43156a875068a1ceaa121e41a3582af)
(k 7 11 0x7c8ad43d8287182354c14dbdcc711189888c7488c4d0e26c7aa1e1e48c898ee23446a1d824c50d8885ca3486a6489a85ab4727287c5d5e0c1a5cc4272d5a5bd51318221a758889914b8993149646a16aabdee232928a5ce6629b1397f90d8e89b98c8d8e7b)))
(br 153
(br 131
(k 7 13 0x91b245c89f7a858932f5aa87f9734950c54669ea4e41927166a267ad44c13e87527c9db2543250e2508a118e6ad567635464a86271916e4c8af5e9922bc2651657c55fe304672dcc910a38af53a3dc7b9233dcb5aaa0d2b12357b25aa0c13e9123db258e1398a9d49f5ccc42f68a2a739326625544595e5894b60ce4a3cc62a2f4ff182f50afa383dabc9764cc6462722f50a6acc6330d)
(br 91
(k 6 9 0x4e4d5494bd24a86d342f52e3543aae50d45c545ca4a173393261ac110d226c22e672a687526f4d2189d2e4288ead57b83ad848e993252773953492af52f31)
(k 7 11 0x263370ce4c467579ef0d11d8681868e1d6fe7b98b1c8698f2f10d338676384e9153d4b24e4cf3113933c35621728b2628699c494f586972f74f83e8613dabc4e61a670f69724ac764b044341bdee4bac43aae4a625cc79781466260a3486825cc643dae62b52728a90d21d2eb10861ee854549731a84ce19ca791db3a5c214975095ef71924cb1cf6d5)))
(br 123
(k 7 10 0x2dc2569d1330d8396e16f254adab630f60f6b12f60e3d427563316093107b98b1d323d44cc743a9324acc731172530f50c731588635099c0a13acc6967b6ac8c4c89919c52e1a7b8883197a9d2e60e2e4496970d5b8336aa4ae634513b66cb492a1a41cb71ee620f7313ad2dab13)
(k 7 11 0x41cc1354b7054e628697ab741ce46aa0e44c752f56ec90c9608c128ed5338c1444d525cf62c66344c19263608d5172bd44cf64c8d5266c72d83abc1aa4cd541f533312e6724e486d151d2433121a7fa6264d2c2e60e90d8e46c726e6389d1ec2647b8e9735348e22424b90b99189d1327d2864af56096f0f))))))
(br 137
(br 85
(br 81
(k 6 11 0xb903f542869dcf7578f75cd1c92a127a8b749cf70fd4268e7babe6251c60bde1a8303aae67e2847acb46ac56ae2e5ef1d1093d4ee3d64e51d171eb273dc60ae61a49c474ee7b9cd42ad)
(br 87
(k 7 11 0xca8d152752621352d9d4c950bf443468cc48ed0c50911a59ecea26215cf72564a640aa8ad1cf78685cc561e4c45ca343f9471eaaaa4af728e7bd2cf6a13ab042749924eb1305ea15d49c93c851532a661a43c8d182755c87ba0c506467cc3d2a3dd150ee22a39d1c3dbdcb30f05926c7b85713e8f4b3d9d443857132f73db2542d5)
(br 123
(k 7 10 0x2b5f214142a848d60d5c469314a864bf48eb55427b21a3266250adc444b16a9822c49d3046aa542dd3a6a98259988a5adc8ec44d5046a161ec18683abf42cb042cb54318b4b54b21649eb750a6c8795a22d6e11d435124c4da8b6a839a3582b9)
(br 135
(br 134
(k 6 8 0xa8c8c58923a8c9c91a2b21242b715a5bc94908aa2c4438e7213c88aa1d16d510e10e855388aa1c5ca9d1626c6aae4a1a1cfec1)
(k 7 11 0x28e22a60d1cae5bbd45387f304ae5bae45062a545418e8849cc27646f5908f91cd6e424b913af5608909f260bd5aa5908b569826a854bf42cb04d51fa6a9820c3473da2c49e86455fa6091d6a96d0e4d8d5116c15c8f9494a989295d1d2127ba3bf4208ae8eb548a89d7cadce6a1))
(k 7 9 0xfd1ab0d2474319256850bf50da39ec8e992568c986adc609aa569094356eb902da1cb90c1509327b3a90650c0b7432ca1c86ae55a1ec8310664bf44e992d50f923506234a13a88927444a8592c10f54242769259a191111ac18694950ab4e727)))))
(br 77
(br 134
(k 7 11 0x7b8887b21daa182f75b9110af2b90ed5116275ee8aadceb4b1154c96e6a8f7888a32dc33cb73eb0416ec199b549487b304cf93c4507550b733def1d0975b92f4840f69797ccc9799f27608579833349daac92464556e21c9495392add830f)
(br 80
(br 100
(k 6 9 0xb70ca399337f8634eb0424f233a96e19c1d52eb74e8af4cdfefd065205231ea9290a7394898a5b337f860d5425d6f25131b288192a153b0703dd1d07578932be4ed5)
(br 135
(k 5 7 0x9909d83a1c7e93b83a4c2c48d9d87c98ea61d57222b0723a4391d4ec9652b7)
(k 7 11 0xcf8396ea301ccae7b6aabc6a87b13b073559e10b3110c21a62573556ef716e20ecf518b733c7e81d6ab2983bfe6614183b3e4e24a9920e4ca4c9d8ea1d53ba297241e52b710a3aa4acf0a3164679185c9656e0f2429659ed57bcac41cfdab8989ead525e7fa2a2e2ff98bf6662772910b451455b99f2516efd0224b241d313ad74855b9355255d4864667b55ef1d)))
(br 152
(br 100
(k 5 7 0x2dc214714b89957c1c92a127fb049383fe42939f55ed5)
(br 44
(k 7 10 0x33cb17b9c45e96a85071215479989d1c4857badc848b910a9d93842a4ccf13ab77bc442f4b12bdfe2f4cf13554e96b74e8b72f4aaa2b1d5cbf44cc2e682f75b91558b043fd6e9389323a3abfd5e1627b2769328e444aaa3b579dadc274855bb3deed5)
(k 7 12 0x3fc7b2c47b9473fd2999adc1629720ea3ccc67c9c4e9aaf7388ff1477bb55121629d09d83bfcd54aa0c25e714e9322757a3ddaa3555e224f75b87bc442be0e7bb5572750ffab87f99efd9981cc24eaecd44b55ef1d05e982731824cbde5224ccf2667b8eab74e8993048e9063abf5fe0eab749c4c982a31157fabc28ab2c8e560cfa5a0eaa274953a9218ebddaa7d)))
(br 62
(br 170
(k 7 12 0x10f25c88932af25a67a8cc107b33d52147251ef11192c140d142a60e1533343c5bbde4a1095195e814c92742454bde2260ca48383896307929fa2dc7bb3e2219258d24f560a74544b1839327e982ff039b066630488a534b335ee0eb2324ac133e4ed5)
(k 6 10 0x2f4c919e33cb764b042be4a495828a899494c18792512764b068a810a36791d4448ca92fd24e87c96a616e649273dd9f25a2a744b51522aaf4c98252dfaff0ff2de42485235792b475eed5))
(k 6 12 0x162f509d2d6a24248499b193d6c2589c40e63d53b0738adc1ed2a5cc444a92321ca8a22bd33d72fd25a9985c963232dccf7b92333e4ed516a4e89d20572c1)))))
(br 149
(br 62
(k 7 11 0xad0a925adcbd109678f920ef7a9a0483a429993116f558482a6ab070b733eab257bca448c3ac1cf94983e64a811f27b98d9e19d6e9d1152aaad115839d52612c94c548a9ee755bae48393324c98a65faff02666213b314554260d2498a55fa455271fe8b96e67d2df2505eed5)
(k 6 10 0x2759a712545b97a41c53bf47e9aa282fd22ed54accdfe12b290b783a743e5123f52ad56683551241cea9320ebd18219c7544add73310755b9aa1076799d9a3f4752dc499024ab5572a1))
(br 61
(br 86
(k 6 8 0x1fe5c9eb410f56ac84908bd399fe2f572185110c3216a9f40f78887d3d5836baaa970d07d6791713f3e95e773ddaaa1)
(k 7 12 0x12a5ccc44c4b9a0a32aa9f46a972a14343e942284956a9735b12a355125c85b9ccff1324ab54b93e8ff354b950911354b786d2c4c632334495026a9f429cfa5e96e6ac36963547a9fe9921abd19a4357a4ab3eaa83131998a17b9290cf204faa928a3d652a11ea3dd42d50755b8f56aae6b71d))
(k 7 9 0x56af4d517a6a8839ab473abfc3e85e9027d103554186a9f55acf22e18d171d5fe28eff4c8b92967d434a3a668313a6a844b35155c9313e6d71d5b8abc54cd10a8a931669d4509073090a29d078aab5268b)))))
(br 81
(k 6 9 0x12731ca290d12b399890d1a23061b450d14e8f74acc5061a232a747ba863aaf0af58e2e3043061ad50d739939eef5057d2e2e204951fe869d4444c186ab64e23a98c45eeb9)
(br 61
(k 7 11 0x142fd434b90fd435361d4ad3f5720ad86b05ea3f511223511fa7f9ea3261ac139c9c29c434e643516878e8fd3548b21a735c9250e6d54b49ca4a6aa2c45b05eb0f1fa8687ecc46a9274762243d830d4d9fec71820c17ac3c162f91649598c4536f71ea1ea4690f509d58221a5ca341ef31449a25ca1a75888888d689344b90893acc4475313aa85fa07ac3d728d093c350f7aa64878f78e8f764a85aaaf)
(br 161
(k 7 10 0x739398e1cd154361ead045a861e63bf44e95a13f0d608ad4351d63bfc3984e90a73608439413c93aad141284e6d53061ef5056bf63a13ec10756a95a7f93847516ad11a4991d45b5445b061eb90c9989ea8e9410b987a358221eb924251d27a0bd44861e2548d24e4e8ac35aaaf)
(k 7 11 0x3d4b949caf11198860a6e1ac70fd44572f70c17f9194c5fa888c18688ea1ab94584350f1d116b918286bd61e09588cc4f515a475316a88d60ae5ee44493c348892786b544c91ac1578435eb0f1ea8e888a2d72f72621ab0d8e9fec70fd989823d46b1fb316aabed653))))))))
(br 103
(br 125
(br 92
(br 121
(k 7 12 0x21d1113f43c544fe621172f04392a3cd9e77338c89544d4b8892b02b683674392a4ac9b66ccc194ad438811952b6687b89cfe2a97045cce323348b8ab1c4bccd3389fa6e8b4382a4f713113a89cc0e74b3c90e8b53829e9666a2d8f1b)
(br 86
(k 7 11 0x4547ec4c91a2ac709d439514a88cbf48ca1b2f354f22b2871e58f3318f1b11394a1a44ca2c8e222a5138cbdc4b9112530346e261aa6f1292c9fc46e72949cdeeab021cb588cbc8889d94c4e060feaca54a08a96a9032d65e8709e244b553c4e360ce870438bd9dc665e0718ca1a9acbe269799886943356272904dcbe6689c641fe8a3986f9cc45ee93)
(br 106
(k 7 12 0x16146481cac439154659aa70f24650e22f2b7ba7c9584ae2acd21d162443390e3354e418d9392232b25c9ca1e064dc9ca1c66a5e6644d11435ee9323681a2605391c444e4a71744c4f848d3e731b4adeeab0979982459aa78d82528f48c4c075aad153191a271113e9cc35ee9b)
(k 7 11 0xcd232f70f69107340e5e7ba7c2d49b9789b254757b89b66ce48da06127039787324c97a63037b8918989344c5589f12a8acacf232c0cf7112323451a2748aa34954986726cab0194cf5549cbc4d929564ca24cce8d2aa26caa25d2a7b488971743451652d2e871159989b22a3d9ce96819e48da064ba5426e8af74fbf45387340d3e4d8730a52d663032369b9789126e2627d2b0ca52a6deec1))))
(br 102
(k 6 10 0x64a6c5052612546420933318db244558e1c6067ea0d4e3cc8a9fac7232f70a731d931b4daf422e62324718c9aa040ce48c89998b25271b3cd2a1271b11949833cad312671941b548abcd42b5)
(br 127
(k 7 10 0xf35a92160a2c1a6422b5aa15b21465e615a4ac557a1e715133568ad79c8496a7f1360a5c2b5f219cf31e6a107321e42ad5a8ad21d3627b175581a56a9312a2f4b58c8f332460a42ad248c926a90ab5f273049cacc92329ebcd6a60a2d4f1b0a94d95629c55b458229daa2a445a2a8ca9de61193e536464f955c6c4e51968a8246d0f152c61cc9b608a7a469b8d88379c855ac7)
(br 137
(br 100
(k 5 10 0x1249a856aa683252629abe47ccbce6a716a50897885a0a1d5a558c12423eab54f0315a3f556f7)
(k 7 11 0x7979a9c568892b54f0315a2448d95232ab536f708f489033f52f11f3f222790574d8f6f75684ecfde69714a0bd3e94a835681f4a59f84295a7d2960683538d11214bab43e63629c97819ee915587995f4bd5b1b266971254889da8f2523490a4a7b56bdd36c11113550627e9779846e2246cf390a4d5ab5))
(k 7 11 0x85222254f77e9238d88dbddaac712163890b1c3ca431b53891b55eec10c95392e1929563af46a8d50938d9aaa15a8799cc4954f0311e92a5cc75e88b0f27ba6c8da5e40e42206ab26deea1097c0d2e6391126deed1608f71e69f896941909ccf36383997a95344979aaad7bc447e88f3ce5a10699b556a2b4f363c644492a31da22ad5a31c55b0431d56ad90c0e76a5)))))
(br 85
(br 137
(br 100
(k 6 9 0x30492add424aa446090a4abdc96a4e7e89548a5c4364e819fa2dc4a55aa714e15d5b27a190d21ab70b286ab4951314351256898a256a434f94aa9e3673)
(br 92
(k 7 10 0x1ef1b3542de368887ba3c84a358212b456830322298bddaa7520623cfd7b8b70a9a0bde371d11b5b8939ef412358247495888652dc957e8f546c938735bc0c8d94b262735b92d47bddaa9108f50cfe47d0d1fe3616e1eca19cd4e3d4ef418190d23dee0952b8f78ec452ead)
(br 96
(k 7 10 0x141355ee9b12ea51461fd4a12f41689d4818a526cf73f8d140cf7398d151a0c4949890392b551249c6abdc81a9dea1437ac9c7c9eaa314faa86d929257ac0c6a8d5aa9ea0eb412826d2c6f992bdd4228c49e87411417acb5a29111a3f543236460f5a194f031ea3d49f2725c4ba8e82ad)
(k 7 11 0x152893448c93613d1258da29123e8cab43d52234424479a1a3ead39c0c5491b1f3252147c9ead524a8ca5aa948841a448e906a568a8c689031092cd2d5a9709752896931a59653a2940631ee972546c9e91508971cd5af72226a8224e71d8d92a28327127a1889254504b23badd278d9cd5ab5))))
(br 129
(br 100
(k 4 6 0x2b44c636954245092a9108ea1aad7b92af5)
(br 160
(br 92
(k 6 9 0x48b0488a3ad513d50d5a4558216e2216e93964b1a567ad2daa7907725d5a445aa9522246c7ac752b5b91b6088d96e47c75aaf7)
(k 7 11 0x9516e60b444863e4a51547686ad15b09092a8c6aa4af71eec15092a305a24f424a8ea124563a8c9556a44479215b892bdc909eeb750848b552a146b7041cae4251b05a22528ed0c63a8c9511e5091b3563e31e872156a946a8590f31f1469082cc84f343568848f2ad5a943284a3276f75b88a9e45092756a8cf713e295a21b4a5508a128c790f34356c8582f5))
(k 6 9 0x424a523e286ad90bd43062a8d92b4c622b90c148868b04ad528c10fead5c87fa54b9434569425cbdc355726b8d8c114a7f847d22ad8eb1d4723)))
(br 141
(br 92
(k 6 10 0xff48c2b5fa73109434e62445aa7cda246ff16b0d8ecf426e8ba45fa45a544f84a8db554c5aa0ea529716a964a98e8aaa628d262d52629f2b51d7e89cb54568631e5ab1d4661af7)
(br 77
(k 7 11 0x1cc4f95a86a133d15a91c8443495938ad2554ec9068d5464cc4648ff8ecf50d3c82b6136390adc9e864a3b3d344549a24ad5490cc464c35261fb311110f3218ec3646c70c198a1a474b74984c9ab3114298b0646f7)
(k 7 10 0x112c925460b445652a8f8f93044ad04d1a1ab427d6a6490d21b2124ea356c243fda2508631cd5a324d10c639ab67a3fcc74a8424ff50adc3e45f56b1d462aa47ab5ee911ee28495346c6143091822dc42b1e8251bfe56484a109990b463a4849528c398ee47bdd5aa5)))
(k 7 11 0x14a23afd5c860a9c977fcfc889317e9aa29456ae52e0f5a58f590ab4b921a90864982fd15b11a59ce87272628e84aab54a868a1a351d7fb1c4c57229448ab498a6c4749eaaa98b54a6b988bdc2864e639ee15afd529ea25c469412871d56b1dfea3))))
(br 121
(br 90
(br 69
(k 7 11 0x10914b90bfc46e127fc640d690c8e06a5bd41c6326691908f7fc85ea9523241e3a41d198489bc2490bfd4a275372828ebfdea21c9bc24959eaff22a8ec1d9aa119a8da0e81a324643fec28c8c17aa0f41053d84e23d50760d2e2a1ac9b92f2f3344f86b60d2e1211935d2c29c9f25cd73d25622b9)
(br 81
(k 6 10 0x11b040c6e1319034a966b40bd41adea41d151ff2146d9a95047bd65629c2a51e8fa1e36ad12a226d52328991984a3b1b43829695c26a68109719e56ff35419d0243c6d9aa1)
(br 73
(k 7 10 0x35ae44ae1216c6b89a845c92b3fd4333050c7450c660e2b4238fea184a2225466a845c913212cd50a5e57272460cda0c751113d3d68228647219d89f8a184d052395c0c1ce323fccd4a8899cc47a1d5a08f889cc4568220612206322553d8899d7244c19d9a9bc24485aa4bd2784c65431b)
(k 6 9 0xf552d4f272268893327a66c9e1225450b34a59583494b1909d90a5b1314b110cd21d4309a5a5c3fc47c255a4251d2948aa12cd5091d24f09143a5c85eb03))))
(br 100
(k 7 10 0x232508ff4aaa4848989ce36819252552e145989f432a842267393a06f56089092aff424f563a9c494f581843c0c89a5d424249099a44c98a4acd39c6d36b71190aa4fcd3217f9137a84858f3b0d23ecae1244c4b92139c2421e131b4991b25c8992a46e3225e42ff20e89a32f51261cc8f6392121c7d226734bc24f6119839553d61213b134252e2552144ce727137848ff243092ab1339c6d36ad)
(br 80
(br 92
(k 6 9 0x1529389c6443895cbccd33c0c84a2a8ca264cd15424f64cc60c55094da5c8da1226f1b08ab56ca4fd2e32296b3c54389aa7a81de92ff3d62a8ec0e468b)
(k 7 10 0x13a6a8f6971ea4de1229dfe8b2128a9094563626f21247139390944d2e9b20e89a120a721c8b158d9093d53a40d353d423647150ca8a8ea7a8a4a3646637f822c9ba4a42ff44c89bd5aaa320623aff22648490cec2bd2dfe8314b7f9ac90a129b4b8632751b07d96a3a11475216822371954bfd46b7))
(br 140
(br 99
(k 7 10 0x4ecd6957faa42d91b358a93d86b45ae43c909478fd4251b51ab4938a548c68a471d0955c94b3b14a4ec9dfa1311f65eb92b61248c28c8ba5845a96432b07b25521538a52a4d73b7fa5c071a5bfc955e879095486768f0ffa59f55a83)
(k 7 10 0xff2b696971fe688ff5493aa31394d95a3fd52245213454b1b04d93e7f2764e49c8f07b93a74a5bfd464c42753688c9c9393b1308f489030913b938ad28e96ff4baf4275360774d90e5b9ce3627c87254abaab1b09f29cfa1c4d74b458aacec9d9ac3d4d5256767b1aa4ea129b0f6458794d83ecbe13330d66a8f5356a21f53a1f6121f43f5aa6b45d2d2eb9))
(br 75
(k 7 10 0x95146d11fe28d153eab42824ec4dfa1fead8a85698e9126c9f88af43e88b7a8f5242a544451c4da2144949132d9f55a1a27a944888f55262a7d35536c119a89a564fc9ec0cd63348ec0c3369295c543292b114588aa2289c9d36b912a295a21aaf528c44893c241ee97137aa9c1f49d3d4a589b45823fc44e629b2242951326e2295226d15e92b22a929133314a89b456f2d)
(k 6 9 0x94a927d51ab44c54626c81a0e89a8da21293ea8c939469b56b0419a5b0ce6b81833b3636174953358e4c51b4d8cd41c66bf41ac8753c0c2044399a71b0a8260c5516b9))))))
(br 129
(br 100
(k 7 11 0x8dad47e96e254f522666c9440c344392a2d6260fb252559b1baa8fd23a9991a9c4890e24497125afa7626435eaa113a5552594a1a4863621a4eeaa95bdd21848f70f70d7a9431f4a12430d4ac5092186887b0c6c12e73a88a90fa9d50d543987d286374189ab429613acd92a1a47d0d7aadc86923434b57f90d7ab054e8b)
(br 90
(br 69
(k 6 9 0xcd19a4c5fe832471d434a59079d891b053ef51069511b529aa41883c246aa0ecd3d53e237318ea840b71b4e44fc451e27aa5911aca7d82283074ad0d13d4fc44a0c75aab9)
(k 7 13 0x212909398ecec7a9732b1731105b5084f96d731b2367a92b46d2a85142b712b41d1b8e84fa571120e7b91b41cb64bc7572d5088c4e7e1648f2861216c479428725636ad21a46d2a285325051119a90a85aa2430d2855b2323a1eb453549f98284bfe5628428612474a143ab636474669ea7fcac5691d50c6e463d4950d541a847fa127aab696a3))
(k 7 13 0xd115abd27a568339ad2f3ddaa3dc98bf4d51ee4c6570721a41e631b4688ea56d550ae4354ff508a14ec86bd4ff5390d4c42454e4f8d158483acea3cc4cefd30458cf54fb544f93d254ce19c9f6089f6aa5c1eb2f6087bcad076aa85728b08eb451a0d18dc74ff5692712a56bfd7a0a18dc9c35542f508d5692b122d550bfd82a3)))
(br 81
(br 141
(k 7 12 0xd13044a51d8387d7fa1aad1223fd5a0ca911229b3456f192127f93607cd2d1532c1cff0a989a122a5ff1948868c546aaa63a04f7fa124960e1f268c1e4e3fd0748e2a911fead60a849c8e62259a19b314363a0de4c647391f2839074fb352a20f55434409558eb354252d2727c8f91e34bfc7fa128e91d938a5c253e504ff2ab1d54a1d5ab5)
(k 7 12 0xd10839eb4b7f8a9d2d3a3dcf56aa843fc1d6969d3554268c644bdea688274ff3569668a444e9fe6acad4226c52b443ea1aad21a689368d132274ea21a8a9f49126d1a6aa8646c107b9f536555414a9a21f50d56848a56953465a24447ab47f93a41cfd3489899a9d3da0e32bd12a0d55092a832b6961aacd1ea41d9a952b415340c1cd566a8656b5))
(br 100
(k 7 9 0xc1aaa1aad1314c95a4d43e4fb550fb2560a9c13ccd378929f4166ef55135496bf31a5adc4c50d3d4a5c9582435522a249583554355b2721a42450c355a3d582434a11eac19392748439b0460bd460a4f0d928a90fa3fe96b70e260ab5fa97)
(k 7 11 0x237190d53046a9831b509fc56860a63075c8b92b42b63641ade3211d38c1c54922d5027b544895a6aa769642adca09aac150bdc245ee23e227e83da3afd5c884af4f70bd7bc8d5a0f61ed2295cb5821fa7d4ccf71fa3f69623b117bcb56e97)))))))
(br 99
(br 85
(br 86
(br 161
(br 82
(br 144
(k 7 10 0x216772167312a1cd32650c23b8fe42461092c139a3428ca2246a7a144a9ccb210342ce7632070946d1222d1b424c3410a394e598189da3a738591b28239c0e6e3cc8d98cb1a4e5353c1ab4d3e4b2738790f42e4649df679)
(k 6 10 0x10f48d031f285a5288d2c3994b91941444d17d8850f7031cc40e524a5418aa2285d2cb2871154586140cf24a5154449e90ba0c24e69523623b25859277d92710ba0a227ca9268c7646a3))
(br 72
(k 7 12 0xa0c742167b879fe84a4f3f12525228f51445630d93881d05ea2aa7ad0612c11fe49c7fd2d0e165625189c90b1b496167dbe421d0a10a8705917cf6b1879413e51d7f87fc751115588a520f24ec742c54b3292a83a8c364f2311b49df63d527a58571ed2a42c39d7c388ff4250e7aa0d1d5187fd843191d3d9656315)
(k 7 11 0x8aa548e9e451b049088951871225154ac243c962141a59e48aac51a1e52a42d4628c8a9f321304e6f51fa1831b948515832786955234d12c446b04acd062a43d2746c891fe85be485a37152aa51b05ea3cd0b193038491120691ac43cb4407b90c8cf224711448790a391995630d2462467b469663a87)))
(br 125
(k 7 12 0x3c9826acf460a463052328c855907b304f99e92510d9aa2a4ee4a4951541945623ceb2434996aa442563287839c45ee48e4227a355ef110f668c860618279c864ea5094a8e2a1cca5908306427309548c8c23f63ac8e648a8e724ad2724e9fc55e62427c858a1c918ad6636ff)
(br 134
(k 6 11 0x1627ba451d137af89cb04f99dbd4449277ca2b59354a30ff9091d51c2c3d69a8a8f560858a44ff474a69390f32160bd4a20b1a6bd5ab031fe46d224843d9224dc463a07990c74147518ea45ab23)
(br 143
(k 7 11 0x1cca322a4a54d50583030a2bf5397f8aaa72f74f47b887589ec888919ca821e5a2a38ec8c54c89304939397abe515418ff518b1a42536127328e175914a54dea3e4a37f83ca427328e161224e4aac45ee3f5471d1822c5faff91816243c546091b52c8682ff1627bc749c8c1a094190bd6065123640e4e42c58a83038e90b40dead5)
(br 170
(k 7 11 0x159144c10f9305ee24e7125d154ac243dca338bd421242616614a891985eea51ee22b2b518f7216a38da0623aa31276ac6e469120642d0e3cd6240dee0f97b9cc7f821d621cdef118ec8c6088e9ee4627a7b4392a11191c75ef0312e7a88d529624252a4a51d49c3463b2343bcede0e70b21ef31221e4f752c8c246465051152c0daa59)
(k 7 9 0x485ea4851da48a73de4b0313f4de3a48937529274ddeaf30a53fc4f62292c76461fcb709b296928e9ee060f7272942fa4ef5121474f6ff1297aa4e4dd238ea1de76f24621d2721e93bd5e63d49103b3ca943f9233ca6e06d5))))))
(br 104
(br 121
(k 7 10 0x504d6752c43d91143d0b40cca9d0c18790305d35c3e3a9113191a36163238e89d12298a5632ff20646c28c87449314acb61648454cb452cd69709d90b061ef51824ca865392d4489342c7da250e25a733ec81a167d9dd4646d0f49ca713d878a5c2d1196a24d62067a9fe7b02465b4b40c1ce5a9998c2d2aa5)
(br 125
(k 6 10 0x1454eabc51cea40e1ea5090a2a755794a4c4af244a5106ff8da644c52a57bf45289b2bca590b0414748e7319095a09f31542d22a3)
(br 129
(k 6 11 0x919469d115475fa5bbfc24a9d254f6474494f3314c96e9b146913d4878954c892a86875b89151a941d5fe24f25455222449d7a88728c48943879ad4ac1)
(k 7 11 0x2c4a31124a8a943d1d57bf4272c187bd414a48d0e82ff10f5293228687608af5888ac7546163552ab1d305fe3fd451624a83da54eb31475fb2326210ea526e3a2944c52a909d4914c82263a7aaa49110f4b68611d43c77a19ce42a55b83d6868711b216084ad1f50e5af5272a0c75470b))))
(br 74
(br 121
(br 122
(k 6 10 0x9ca4f194a4adc84a0c544a5194866e2764e454a58d89ec3c9ac644d52290cb541bc9ac90909a69094854a5052d8ad0c8a8b18d8b11c6124dd41818792961731)
(br 152
(k 6 11 0x283151159f95f0b0b12bca588a2a4de121e4a585d0c2c50e5794a93093c6dfa8a8af2962249e1229d4713f6494b65235417f8246b28885f4ca943c9224cabe172d0af07557c6dfa4848cabe16d5)
(k 7 11 0x10f14144c451521f3d1f71911522a9fc464a22a6b28ea0bee32912328893d46642a525a2964212d2a4f6a0962551417d8d691081244f6a58cbfc96897878732c488a96aa40d270e690a4f0fa1858d563309)))
(br 106
(k 7 9 0x8348c90a06242594661e4450b40d22a510d3a9034359248d5e1654a24b03129546470d48c9c1d5fa3261a4e464c3441bf63632448e367ba6c48a95f61367523696a448db261731131648a5878914c61612948a944a59258d3606f5)
(br 81
(k 6 9 0x3ed2342e62af1412570b98a94a0bd498a123ec98c8d5e7aa0c818459062fc6c81c968220686c9d093fc7fbd4f625aa1c44af4248cbfc9ca86a0bd61691)
(k 7 11 0x49a629b192f50379b5061ac14d927b20e869112212396cc442e5a2ab0393a4490a164ee1e4c4ea40ca3a0640e770b48a948a87385a07093dc444d891a2b0f5790d08190b1b85cc485bfd096492511b98c2d0f52a6452a122944c94348d033dcc4ea42421cf658cc506fd))))
(br 83
(k 7 13 0x30484af47e91b21f032424c5ef234297a649321ee711648691d7ba64c96a8acc0d310f27b9aa8907b81a466ac35829b0ca3e64a4293d2c5e61630d6087bc9409c995933b8d86591c35aa91121799aa3f5113cc81849c6d0a4c8164f68e9e5e72103da36594293243daaf744a948799224c819594b506c107ca7291a984890a6b9d820e769186b5636087b052252d3d529ac52903424f22964258cc5e6f5)
(br 123
(k 7 12 0x1826a955233315b92b2dd270b13a10a9cb5582548992a415e627ab06be0911667a8946452bd50d2828ca733149c6c6a87aa9452b54998d8d5495313d49dbecf613144a956e424accc46a88fade82f560c0c1654a4451b92851cf725a286aa3e898e8a3c44c102cd1e22d50e24294a4c982272896ac6e6323)
(br 144
(k 7 10 0x495314349322260bec449f29890d4e485608f522444a95271b09d1131b4296e4c9aa23685264b716e6abd54a1e4a38d53ca0c7ac3c6ab25830314a8c9197d893264c1356620f71d10b1b304648998eb561b23)
(br 67
(k 7 10 0x3547ab04152717c9ab638fc6c29452d9d554c50d8da4c355110f587b068e11286c4464b0676a586a983394743d9aa98982c98d9251831f089a0a9664cc44e99260c356f03086c6d0a27a98bf44353d54c44f64358323)
(k 7 12 0xc12dcd524c476227ea1287d4c2965a245aa5486a97a64a24a549c6c11252c6d0a29aa93d9aa35583030856486aa2449dab0d206f560888a24f50d53d6068dc742dc5bc45127ac3d4a0d68fa621827c9ab1f41a2447df26ac347a91b988489932d39c2c88841cc5fa6a9190fe32617318d842c6c93b561b2324a24a899887b304d58683da36d521a3da36c17ac0e9679))))))))
(br 125
(br 121
(br 92
(k 7 10 0x25c9522acd13188899a55358c8a7d04978aa8c44485c651622298a5c8ca223f51542e628b4a90b1a242e227b43860a63151a298c6495a63112630b51a94989234c62210ea30f697116952964c53b4cd2e29aa393a963225caf15a204caa313146a2e2ab1)
(br 86
(k 7 11 0xc1465152320f2439087ec441e46585865b0c847ea6668a431945921266a393a9446e228a81cd1a85a964214b0f24692c4452c644690e4c94a4190f0ca99294f7219d88710e46a8c4a52587a2a2463214b19909ee4eaf04ab24f65283ecf6425562a2bc4d51222cf652c6c52c848d92345c5632ff)
(br 104
(k 5 7 0x66aa49099a465114b94625ca360a9425e324859a2468d19425d0b1907b9dc454ab1)
(k 7 9 0x115042a0d63192321ecf258a9498a1e2c5318a87b0f72128d122f48a87b32ac4a58cabc22c89988898a82e90a51af490a946a8718a94ab18cbfc504a0c657a22a835893108b58c545e88b58c65fe22a85cc44c992a966892c8445c443da1646c8b58cc4485522a56228eff49d4645c654a10b3291aa52c42354aa313d4c51958a0d5e95))))
(br 127
(br 81
(k 7 10 0x2f53912286b041279cc3582d52524c939354de195152f460b54ce4650d1aa6348a9c4c8915e9aa950ea48a72b922a8591b245f24a582237294648dc854a4e4bd11b43515a1885195159ca1d622442c64f0d0c64396226687a0c543d8fa4394a58c65aaad)
(br 106
(k 5 7 0x2c421c9554a6c5899a398c62c506a7127869412c62a254872c632ad)
(k 7 11 0x54a6c58e325ea9c2253620d2a26c58a0da29912a9084199caf2468b8a83e50699a47216491527491a2a8b588939630d02447146a1cb145c56862c45894a61091c854a8510e0a2a1a1d63150a5454aa8f290be66629f2191a6c908909d4f61a519448b18a8872c4d1163557ca0e36ad21a324435929b14ad10e64d94aad9088aab562c1)))
(br 133
(k 7 14 0x305a2a51320ea99305a2af0f788a3223d33079194e7439080a1c84aa32a64f646432c854a731934557ab41d48f5298228b114651556ae425a91c45722b4c135456972630f7528ae4952d11152a55213dcf6739d8c10c164abca59ee60ae6620fa54b248cb559a9b048af48756911222bd5c8992f437a94af0bd4d9727517a3453217ab91325ea6cc6378b943a4662254d1172751aa92a459aa3)
(br 145
(br 61
(k 7 11 0x146ad11b5e8fd3548db25521833d4855a28c8daf6629b0f2488f74848ca073b959192332123290c9d5aa514e688652c498a8ad19c89b64890a6c909ee831119ea42445ef450f95190d466432756abc26d5a2eaad12256af54622291276ad58ae453992496062e4d18a88da72a317a588ce2c5061529b64bf458b5632cd)
(k 7 10 0x1278db346688dab4b15ca2c569a29c8355223aa548dab54a1f46546492a628ca5458b459a50456a9444493ce522b15ca8c5c90610664aa4b94d83e522af068a968a8b1273ded68da6d5a1f2222f941af42c50648b443a8b148ae4a0865455622968a46c58bf4af93ab54687))
(k 6 8 0x7eae44351999a86ad12553486be55a435aa2a4b914d3d9114854aad81a6c7c9aa5895e27e7b21af91127cabd5a83)))))
(br 121
(br 100
(br 86
(k 7 11 0xc11529395d184a949cf6286a29ee172123627a7d9088b163551f632ff025cc341282255627b87a162a27b83a5221c9508b4bac632f51621f52e28721608958873ea5d16584f526a7ac3d1912a58d54f709)
(k 7 11 0x3b9ee1e85a0ecd3fd1908f3d8949ed22f50f6465fe4fd1910b9f9161ee37317a87b126534f72740c9784ac48c91b0d58ca4b0701f562d58ca4b0f578356433125422d2a2544b916b16ac65fe232651161f4733da56120f7271825892a54c6c0fb4b3d9070325a4a8b11ecfb0711a1f5624ac24588589ecfa24b4b25b3b35c3deaa7))
(br 135
(br 65
(k 7 10 0x2c45e9630917a90892a2a7d58abc6093d49c429073052241cc13eced62f51215059a485ea28e43b5466a328da4d5e24292a32af2428d89da374d8cc244fe8223e32f558a54242f51075492ecd5b81ee4acd11d8391d4bbd562d115e2c5ea3d4872bc7b0909ce127a95e8ba186a9628b20e4f5213dced1b478bd1a2870f56a9324547ad951b212122cb217aac4faad)
(br 69
(k 7 12 0x2b4d155435c64569631d15a4ac2421d5a1ad62f50a51f4529ad0e4452a46562b910e3d5622b44555a8711d429ea3d62ab117252a124b5157aa568607352b44a71828a8e6b935a34276ad528ad7a8aacec9dca51d48d7205891a5f7aab458ae42b491a56baaf1552435d328f6a53082955b1d08956bd50a1438e943849217aab45bae4446aa4844750b5697311a1a94e679)
(br 73
(k 7 10 0x48414b3b8c8793e8476ab3b7aac45294142d5e15525abc84919529eab146a54274d63e8873342949d3d8e2b1aa82be22951ea48c3d8e297aa92753e2ab107723a65aa9277a8af53d498ab351a11235a87350b14467aa509d2c4f6222654b8b10f71152d5429ab18c85d8ebd4f2b9)
(k 7 12 0x2cab42f490b555a24e66c9451cbaf558a3c5c9ea12b5513a226434352a9c0f568b3552286adc855a454a5152f5588f52223ca7a52c84a3a7ad6c5253dadabab0d0e42ad578b90a1cee42a50a91e6423d562af53a347a8cd3d5a248d723d4cd1ea79424e61527d1a25c9ad0e0d6b929c3ea7456972c19382b27956963550de8f0a514a952c6aa254faa70b14a823a95a25c9ae7697))))
(br 140
(br 65
(k 7 10 0x296d52dc909a23fcf51ead54aaa41f4f243890bfdaaad0ff5383eab67a12234bfd4627509102ff0d2af4aaf424f07455221944ed1b7ea0e95579152aa5351e25dfa958487d4c41f64615b5593cec34922454fa1f4d1254d598d2c554fa344852544292ad5989314e62b1b7f897262ff455eab1)
(br 75
(br 69
(k 6 7 0x13a5b87d1ac8f52ae4438951e54a2945d21cfa1ff216aab4689723d499d549da3ede14ad114ab949856a94ff3d5aab1)
(br 61
(k 6 10 0x7e93aa8ae495a5a99c744b473abacef525a4ec9c29cb9a8bfc999338595195c245892d13aa92c52a1fa7927458c25722ab5142493a1290909276668f568588a57ea43512752d1627a94a4ac254f3b)
(k 7 10 0x3fd2349c909632b1622c4fd4852d424d73b16252b444c4ca388fa2c6560ee38ac6160bd58c241c45d58a74d6b91094cc939fe2f468a965b4b359271fb1d3d45392d17a5cd44d6ff17a5896e0fab949c265647499a5af52562af1599c2616a3)))
(br 69
(k 6 9 0xb23ebfc6894e5ccc41ce13070d52464cc8f551fa7d568538d6d12b50a2b4951f45c9ace6a507d58852aaa57d4b98ac52a2aa3ebd4ff5686b1334bd234aeaa4e54b98ac57315)
(k 7 10 0xa3890aa5739da94b12962e48896242a941e49d52d2e76a724258890ab4a79193b1f4b929e96af1a21a29d2a4a514b3d5c8790a7c6ece3d4b925aaaa9676a92ce484486b65b9da16af4a91b172b71274ce0e256463f48552ced629306b1ed6242c7f9eaa94a849e22a5688af3d5092363d50985a3c9ea3a8a9f55aa3))))
(br 145
(br 70
(br 92
(k 6 8 0x56c772bc58a9c1632b0ad58d0e2a8b1fa8892f2e8fd455114a8fd071af945254af110e3155891d40c98bf4aaa9238c559a93)
(k 7 10 0x41d033f5633115e0f71152907668613f5074441ed4a57ac662951fe8e890a92a5474f64a51508ad25631d08b1165952c46aa121579ec475fa3fe2a8ba19292072120e4851d8182c516ff8ad24faad0b18e8484f645ab4a92c5fe254b1669211171d25290a6303253071162c5261ec8b53c454ad1))
(k 7 11 0x19a4554a8b122668a7529155c9ec222a53352a33494a5a8ea22a56888aa3aff23a8aa22a5568ad40cfd18245c54458f649a57115cd545c921568a568822d5b498a84855a5c9e4c11725b2b6aa84ec76ce7b8187b355250b9345471d839f4588a50ee3347749ac5a2162ff1162c4f6a5538b1294529f4444ca41d033f51152a4d7331))
(k 6 8 0x44531216d51114c546bd0a58384acee12115a5a77317f909183077aa9c5299a2dca58e81ae76254938e66b95a9622d1)))))
(br 129
(br 100
(br 77
(k 7 10 0x95091c94f6cd0f6c109712e49c1c1c47d66c8e4a12ed5127077a8951ab2186aa44b9823fc91c84c61650d2548f8c143c6a92a3cc8e1b213d92143c9d87197a5c43643230f64691f97b050ead24a2361a98884a5c7ab043051b31439494852509bc84b4c95133114d9088da4b4b988d54c5830d3c9073d4890f51889bc94e613a3ca374b0f33744cc59ab7)
(k 5 7 0x3d4b1098a4acd918588e2f53f44959a24acd4aa6676a7))
(br 135
(k 7 11 0x46a544949d4854a7913a3cb34495118e927474f6304aaa1a7b23e768711e242a560856973114692515a5cc44f30b1ea469210d14451a2752f1d0a5a893a42d82f54392143492a2241e7a90c74f222468a0e8d1fa3464a7966adc43443562f59d8a93d4a54a82259ab74d91112bb1936445759d99c58a745293a9711d838b17e81ed4b3d24755889e57293)
(br 70
(k 7 11 0x66a541f5a2b10a7c6d079da9c23a3a9ed2b8395516266cc5fab90fa48931668cd4a91d236cd68847d0d43c7442cc1a4a3e86bfd5aa32765290709521ccd7e99c294758893b1d52a4399a7b3057246ca321a41d1b4bcf25198c7b8ea3dc954847bd550d9d9eca4aaa345493ea3e86a1d5a9b)
(k 6 9 0x9129458b4423a7b7ea0eb90f66088730443a0e3d9e55a15a60a1d7a0951e4f6ad6aa6c7fa164d8b9aa8b9242ff958d11aa5290ead14ab98e8ff14a7d35582a3))))
(br 133
(br 100
(k 7 12 0xcd2c44ce76548b724c92ccd7a35498a1ac124a2633386adc1ed2f398ff47646ad3c89909998a46d5304a907324e764cadc8690d91ab6423d491ab52a2467b0ead52644c5323d5210c649a4646933316aabc2f6327a88d54c930e60e6bd9b92f3398add9a9b)
(br 75
(br 77
(k 7 10 0x4a9ec8796aa43ca3a4ec8d146878cab460896a8cea2e63a13b3d91f11246c18793328c4aa42879cc4863b2356a94998ad43898a127b2b52a6690d4c5190fac14249887d48cb546bd17243d4a5e8ea48448cb50f15a753c9211c4591d496a459a2e492cc4218ad438cd5ec644959b0f99848cb546b7)
(k 6 11 0x4749143c455630722a48a5a3d466d561eb70f59683da457a222a5046672cd4996e4388ac652d5ea457210d29bfc525559f8f243c74298877aa3a84c655aa3))
(br 70
(br 81
(k 6 10 0x9b2b48e93623c5f2bc39a2b094748aa6d5a6323a4d8a52131556a1c1f59a1f63a3fd311d52a4850d0f643d0c2931543686ff2565268618c8f1d568336629921a19e62c107d4368a8eab53723)
(k 7 10 0xe6b713383884a1e2aad272608c6115569724ed4b1139c3c3dc953342543eb366299579723dc8712a43bfc7bc755b2315e588b911e51af854b551d1525c99a2e56339136919d8770fab1254335aa9b2e6460ea95038a25155b891d551588ae61e93))
(k 6 8 0x11119b25246ad2e446c339ec8756982a529a929120889d5725255552d34e6b716e19aaf4a8b74457293))))
(k 7 11 0x4e59a95087a187f98c879e883c9d1d21c3ebfeaaad0fa2963a41d9ad10ff32a0e4e5121827d4d92a20c91475a33109b4895a2249b2b63b0d07ad7d230a7afbfe723fc3ea1b2326cd14887aa128710f233fd5a19a6f0539bcfd66af48717a20ecd68adc162a72b4a243891144539a4b15ebfd0719))))))
(br 121
(br 104
(br 135
(br 85
(k 6 8 0x1194a4438754488756d2e4fd2d11635cf52152c74296973050e25ca191aa530642f5054c7d160f29687aa4b4144c7d2f13)
(k 7 11 0x11e33652334b61ea66c1c4b4d6a539cec23296a42669cd4a60c2c608669cd4b1b242858359cd1a5888741c468caa58e8974d494a328ea95721ac52ac41acb1479729727a58a428d7a88ea944b88d52ca48e9ea9aae6268b0737a88b19a735284b479669cc3c99a8f11152ae52e44c52ae5829b))
(br 85
(k 7 10 0x29443c2cff44c4b62645cff44c7a9726ba5a5c28b1311396bd51a25647e2623e52cd68985cb54aa3152a684948b139886b52848d047fa35822e4f5294a0bfca0c4d160897aa3446a16a551c6c85911494f21ea8d90890bfd1d11a21ceb3112160bd68303)
(k 7 10 0x444518f5a591d66c1c4fd4b358ab9ac933ea3e52e531323a7ea428d858c945286725cc17ac860644c89a5c41d1b7aa8e5aa108352a0e2e5464d4850a5aaa8b28d1a28c42e9eaf9467341a96362265c9ff4b0b983ccd2f19)))
(br 100
(br 80
(k 6 10 0x52c2a5ea8d15e263657f898cd48584c845486d2a42c8db311eac1398839ce1e1574b2a55e0e63e8ff7a9ac87a6d2f1315e2152eb1)
(br 86
(k 6 9 0x4595f410e620d4b1cd5e07d9fa2dff211098192957c1c8490e1848fc3c38c26262136728a11655d06262d5ff1f908ff3d56297)
(k 7 9 0x55bfc2266260a2c83912730c12d4e630516f524a84907305eb0f121496622c5eb03073166360e6cd81866c0c89a4a4b5eb0f839132c52517a7d25a1c51a48962f54b890ccc484e71b40c44d0a43d1b3ebd5820ff8d835bd61f3d25a465318d92547e1f1312243d1ba090b46d0398b348799a43e2610b3d7f88d2668dc2d0398c85129b)))
(br 102
(k 7 10 0x9d28a247126691242a092145490c0d1b7aad447e3624452c851e1e451224a541c908e254c3ed052258a5e4a04ed6e42890909633b4e871244b19ba5deb0f0af1c4912c4798a81c6c3153d52e15e504f31526a7a89a97b1f8aa5d36b9)
(br 96
(br 80
(k 7 10 0x771150b11546e62234738491b7a88d9ccaf55d2c968afa7f419a90b26c8a9ea96aad5e1372d4b846d3655cd423487a4ca61f131099b839c24af558ab7f89720646cde621574127deb211ea4e8fa2965ca36559148d95675a08455fe2447d89cb48491b989ea5ad04c6a3)
(k 7 12 0x42d1599a068da6c46e1e4448dc4d095a846c4ca1c255611132d14a497b152825052d4daae62891214b5415586b1139694190c7d6a1ac9cc6c439631f0b15063f2187845a5b1b206ab13920e3655c3d4ef5098a1d4a40c9722c8da3e8bcf51a40d1b1159889ac563ea1a24a18d640d099e91b456268da083e961525554f51a871e44ba2b130a59e93525e269b025e6b1346aae1eb9))
(k 7 12 0x2d47f97257aac2be4a424ff2be3246caf424ff2ae7a424ff23657a127fc647faad5a15e5050b10b35d2d2eab5c9e4488ae4c4d2a0a161221150b44d05565a919544225565cd061e20c44512b511544891262895caad5e11985ab452e3287ae52f130711fe7d8c8b5538455220ca359e47d4bc6572a3)))))
(br 129
(br 100
(br 77
(br 152
(br 155
(k 5 7 0x25cb10e6cd09d5898c4691b4959b5519b29145868b4cd50d4864a79)
(br 165
(k 7 11 0x214bd0ca469355146a17b1b0f2ab21644c79a9a764a8910a2c442835164659293d3aa111a5891b059236367366bd445891112b51123d8ee9d2349e4bc4b9828d4388d275622349d23683ad4f30d0f64b9824e68a19a2cc6dea17b1b25e859cc0c749a98ee9d9294d097a16c12a83d9dd3b253d61a7d)
(k 6 10 0x12946c8da9a2171b5164a609bca69538da0c55dfe970abc9626ab2360f26f25e5e2ac9d1423102ca7542494c125cfa732d6260fa6f0e68da0d9b55)))
(k 7 11 0x484484fa484b18fa5c94a122c63b071823051d334b225ca896307236949aa39b04fb251822c489b06922c4c18f88925cc108960a1ccd23ab12cbd44e9356084e9ab0725292a6ac123a13b4992a249e25c89439621254ea24429aa92a5cc190a84909624851221c7911b2129ab14b8790f24752eb1839394a46ac8509162f50a5b565254cd54266a044954f246b5492a5e7da4c4d830d))
(br 80
(k 7 9 0x898da1c20ef721ceb0925e5893b0979dca4a0cad1b7bbd48788343c54a6a94b552243d3a15a7b13b2b21af54bc4c3fc15cd560c4c98bdce6354989746a86d4993c60a62f74884fcee7b4741131d9f8f560b550eab)
(k 7 11 0x5359a7f9574b0c14594ba29f42c445c4cfa2245893a4ed128b66c9448a622c4f63fd8210e7124443922c1b0845c4cff1167fd2d1283c348d8e62da8287852e1a8916236912435827d06d3893b21e628d45956f5097588ab097459565916290c344b8a0a2486a5d167d8983deab4d23eaa8b186a5d07849294750d53429a7d90a244861a47d0e484fa97242ab7f88fa5c4592f5108b89d04355164bac5eaad)))
(br 135
(br 102
(k 5 8 0x893d48ea52162798aae424b41484e62e4ce11f25344b93c93a9b)
(br 137
(k 7 10 0x1425c9ec508b9112a1958286827513b293db54a09a226a9d2e450ca4456522c55392c35829b0852467e3445cb54f24e921494354d13cc54e64b8891ab0d0b98695c2e477b5925a9a9c9760aac2d51e55a522769b2527d8690d5c9214751f08d1963ab94a5a2244528fa14a59439eb414848e9551830d94ae5aa8b)
(k 7 10 0x1a2354b15cc450d2aa3a8f222c9ea1daa0d1469aa8752ca468943211562ad424ec87495629082e50e8b112294b9225173b2ae7a21c4693d3c962b925210e971e5729b2429eaada31d0a0b062a0ab68cf63a2ac1834155b44d5142a18a1346970b9288ecec4950d2891a5aa2c4950d60a6d6227647a2c52aacd52762868755813d5747032ac61b3b4db0642f5)))
(br 90
(k 7 13 0xab18217b1b2ae628343430506f507ab35165593e44455cc48fa62f508760c35074b23e183212ca3a2ac4b9572b474a6a22830cd2f506144b34b12146c8366cde62455210994f91b41cc490a368f838ac53e13c20e42b12cb05ea3044fcc428c8327e625bc9f6093944dab4b86a6c20c3ca7d364ad0d13652c84439371d6aa8490a220f3154d844a1e3a1164bc85fead)
(br 85
(br 160
(br 104
(k 6 10 0x44e4a2868fc4e2a91060a44ca7aa34488918a92ead24a27f1d27f1f14798a4a4c4f58fd2d0e3fcf590847d2e45a2449a8e8f9ce26750b209153943a393e262b42cb054d23b252628ec450e22546a5)
(br 92
(k 6 9 0x791d4ad11f4ae7e446621e51326cad8aa441b63689a220c2a511f51a262252b7bcfe3a23f138ab54368f21aa6d489151dc28f138aa24f51467bcaceac1)
(k 7 11 0x2129292b24662bd262849151ab3d2272548b041d4590b28506d7b94e912863a9aa8960bd421ca5899ea4247ba94f54183a90b09146f51eea595824af5898f57bd4c8d28d220735289f9532548c4c2250e8a87348430bdd4b1d1ee48582f56aa841e4a1a3f3d8489789890c74f509e2249345c4daaad)))
(k 6 11 0x5c93146d1168a3444509568b93d5394ad823d448cc5a213992b46b30b09722cc15c8a525cc17ab54688ae222d1468d11a28351c88ab52b12568d66162b50d21a94a22b96a9e414ad146860bd5ab21))
(k 6 11 0xff42479216871ea52c84b113b5c852c85fe1532510f29485ead53048da124b9224e9aa2448327d821144cc2c9f216d106f1d49d98e96d53c825e1ad543886a5d629b)))))
(br 133
(br 81
(br 140
(k 6 12 0x439949d0f244962d51063889748af4524af3a8184859f8af1ce973127ef541a3a21c9fbd552a12965489127cbd4b8a924c8b2249155ae45299a5e97223498a2a9129556d1)
(k 7 10 0x9f3d42f4d54193f0d0d541a847a9420915eae42254a474268ba32c5522d155d04106c17a92e1fe7d5e87d2449f2f4548bd48aad7255490cfd1323a89d743ca7e89c554b1725563a7aaa5423d4265ea7d0af98a3a7a8652254a44cf514b1d48aada32d))
(br 85
(br 123
(k 7 11 0x20c48c4c5a94a5928287b04869261232589af420d2257886a631b10687c95824749b29498a44af2427ca62732268e9eaa96aa84324b229492a32915eab4556724665612355968919886aa5d260a96acb626b9)
(br 137
(k 7 9 0x22ad512252b4454961434912b62ab9096c9592568568cb115ca5c2448ac76ae49521b18d54548ad5c455ab3f8c84726c91142455a283a581065db1a44509a31d96896d8c92d2c35642548890ea83a5a8592af)
(br 144
(k 6 8 0x11926225d0f52c948c9930d21e079232616aa0d5ea10975289b64ab44d9fe0879ce868b5289b284549428324ca18456871141a955ed1)
(k 7 11 0x2e4d10b93465b3f17249922568af41c6c1a31f496c62b48ea2ab923a92b46870f10e21d1643c2c86b50cea48ae4a4a86ad06b50e1ed10c9354b25088ac3c5e9aa915c875245a2464b94543b9371b23ea1c255a793981dd422f55a4c5a2791ea84c3c529a28b26286830b546a9e54228488a94489427968abd074b))))
(br 73
(br 135
(k 6 8 0x84a85251eef52f48c8b1222872863a3dc4bac5ead512d4ba2a25d6212b6aa5deeb90f51f6aa50c8a8bd4bd5572cd)
(k 7 12 0x4c572cd0b97bb449bced170d166868b35ee2f4cd0b1334cad157a0c549a2554d1398f51f254b55eea12829b8898ca1a7a858964bd13798b355e20dee474f75082250f1956ad415a4c5372126283a2eb10bd98b36364ec99226bd2b55e3e5190d548a85eec90b12267baf632554b164843626753d43dcea3d51d43b554226a21daa4557b191aa5ecb57297))
(br 137
(k 7 12 0x52daab52967c982c91316a8c1355425a8c113a86c94d520e75264989319292596af5922f42b696ff43466a96454ead541abc8c8511d4288ea9d2e4c196921144a788fb3ccc90a1b571259691675648c14245c8fb3307d256899294b889732d5ea5c0d53a92331a585ed14b929620e98ccd4b50b565a2e632f7)
(br 153
(br 135
(k 5 7 0x13a479595ca1c3451e5cac48d972f723268a4a49439b448aae6aacd)
(br 100
(k 6 11 0x21ac13e5312624c61a791f22152535663211162d4d54bac446d250732cb5662cd0f246cd5668793360e7508b6090d83a6412539cc59abd)
(k 7 10 0x334c12f452891668876097b3123ab90ea4c90e3556225c6aa5e909cc475316abde5aa10d550aaa164bd0e64b636cd05966b548d8736aa86621474e696c11fe51e628eb561ab522a9889f1645c9a241cb3550e242a3614673310ca3993a7d668cd47420c9783cec1c6421c451669620a287334b1368b2c84b1334b3316a8cd2d448a5d7b19)))
(br 65
(k 7 13 0x3345e99a733fd0d07996b546a94d144752f4284ead5a58d558892d1492d4c5ed8c9c99458b559aaf0e6a78d52aa466c643531649ce96438651199ca2ad5588194bd96d8d55262f50fa0bd98d4e720a23a97b53aa931504b1244a515e33af6c7191f20675ed4e62c966c6c1eac1328872c6361eb1f29a7d194295253d69a27296bd5f31b66c3c262d114d8cb3636869aaf7)
(k 7 12 0x2b5425a9924bd2c8c8bd5a8bd64868ce4b5262c966c6cf711522b5507d556725069b1922aa6bd5250f2d166c3c1bd9a578d17b91b3441e55ed5a586ac840b279a5a431b3dd422428c91966c6d4b5a84c59b2d4845ea423c95511b3166c6d921e4f7122cd0c93c9ee164913259a510f27b992484a9cc491669d42e5ee66af52e0c19dd849d1ee294d190c6c9aa5ab91f2a68bd92b361f63)))))))
(br 137
(br 85
(br 135
(br 75
(k 5 6 0xd12e4568c15c84d5131f68bf45055360890a831f569a325)
(br 57
(k 7 11 0x12d4847ad04909a31d0a147d2d1431da0b5423e8921e82488ad2e4612452111d4a6ba90a85aa2371d4b52568a9486a823f543688ad2e4a16ac541aa91869ea3f5364351f27aa0b542466a90d0d5a10b3526ad5508a126b1f0ad9ad0da2f9)
(k 7 12 0x14ad5304609266a9531b2529288d30491aa9294961a355434b0d19a8d59484d94244b053f9281f361465aaa12e4d13087cb546aae4d15481dd196aa846aae4a19422263ed18aabc4894a3050a14a48b062a14a2535d45522d5568f74348690d8ab057252c612a5153e444c7da28b)))
(br 123
(k 7 12 0x1c5365ccac449f25ca4415d22ad01664af509192875246b2a11553d4eab9a0b0488889988304e69b131a595291048d2d2160bd44fcc13a94b48873091929eb4b2c88954a841b66230652112a98eae68223a7aa249587328e3aa10a58eae450a5648d2c2451222542a996b541aa89278d548844a74435224c512d539854a969110654abc608c13a9172a50a304f91314b4a731a25aa73508971357c9cd5ac9)
(br 141
(br 87
(k 5 8 0x8fa843e5521a24dd062a2843dae6aa910a54b5a31d0c223f4b4494b1847aaa542c9)
(br 81
(k 4 6 0x419228eb54488a98eae424d1f48a3ad1)
(k 7 15 0x28430512305ea5c88d688b9aa8d114152d125c9a35f55e624d4f93fc306434150cac344b922a9b49868d04f90f9a0b554e5563e911eaa08fd2a52d68c74a0a32aa8d150a1a8fab4aaa1a24e62304f910a6d2a42a6a6570da54a4d425681135f869ff3124a4d61a7a95721b5f6ab04284912266a98be54ec914a48883245823e50d56886b551d5c94122b2b2b4454a5a0c75a213a21b5f449cc7cab5928b)))
(br 87
(k 7 11 0x485311eb1526226cf58ad8c84cfc7e9ab1922a84d2ca39a24b4a91a315b18689ab47a5a0c344f58aa324ee5a3452d11a4ec667e21347a584d9a27a89b92a33151ff2db1a44245724fd15509153f5194b5a31d12e4b4fdb1925356963f5572a4504c13aa4a6ad2d42c9)
(k 7 12 0x24448b54c921a449f28a922529156aab4569154894ad12965491d8a8d544a1ab91222831f24d5a3f572122c125aad88525a892d63ec90d648b4448ae424284d063eada5a5ca39068e92220d1d3d43d65a916a8609094b4f675122d527f1d5c8b93d4a528e8325a7ea45a2a3)))))
(br 77
(br 135
(br 134
(k 5 10 0x9abe52524a4ed354a525578f54a5354949e22c468ce7b42894aa7254b8524fb294d62ac1)
(br 148
(k 6 8 0x1275f1935351c60aaea3bdc3887d2e583550d1528f760a4b1f107648aaa4a8ad3c2948531bdd82a1)
(k 7 10 0x334c91258fa5cb50f964a0e929cca0a8e9d8970b30716a42be5920b531a5c18d6b1560d8492a5a3066a324c1232b12328d9d883c752b4b535496a69d22a454a18389a92d52cecbd7eae44d5f24eca9cd4609a2495434142890cec214fa50a3e0fac12f64b410aa942f760cd6961a2a525a8ec1c282d19abe59b1b)))
(br 100
(br 75
(k 6 9 0x7fa523f490c3677572765e87cc953a94a1a3feb61fa92a7496bfc92c363f4b0752d65a12f969653a24af911e39bf68a0b25ec1e52555317f85a8ea5ecbc2747db4c961b33)
(br 87
(k 6 9 0x772f66683065162d541b3422499496624d43e93a5ec95f24c5254b60e2d4bd28a9292d7a95346ca3c961a7d6090d05992a6296c1c7a846ced2986b049883c91b334fa63afbe5ab4b)
(k 7 11 0x3fd0d10d6acc4428ff1fed5a5a1ac1066a6286b56bef909aa433143499be6be15f98b34afa529dd2cb221ac124af910666a964be7b315e90d19b3110619a63afbe4ce27b410d5a594b86cc441931494f543696c102166252e1a63afbe5171b)))
(br 90
(k 7 9 0x232908f7389ea8f099476624ae324edeb1b2964ec634b8aac6d0d41b0452d2d2bca595f1b989112367b9c63251e1abd15e7ba564555a0f9afccca099b1b3dcde116434a157ccc5062a66c6cf74183de76830899891550947869d44d5217c88b8aab696d5)
(br 140
(k 7 10 0x56c6caf3dc998cd8d8cd7b9bc45946578754a5ee68848515a39d44855ead6ad2c4d5474a5ee7f8a32bc5188aab55f4b6aa84999fe038cc4e6bd0fa1ce62aab3636335297b87316266a2ca316250abdaa8307ed6eaea589d1fab94a6662e45a507b5ca5ee97)
(k 6 10 0x2bc4edaaf70d15195f1512234431b554620d5e122d57bd2c56d3b4ac7ec76ae122b94a53b0fd8fd4cffa592f25f073f4ff9992b4747ea2292cedee97)))))
(k 7 12 0x8e8ea1facd354bd48ae42631795a528d852c74915cb44a5955476361ec3d98e561131d20c379067b46d4b131489eb2b6a92b4a448a3b1b68a848ea564ad4b10e83988c17a8c151d1d8683e4c72b236a5a56d550ad452dfe152838d97a11654a0daa24475354bd5c8830bd41c6c3f5153eae5a21071b23a2a656a59067f92d1133f7ab554319)))
(br 81
(br 140
(k 6 9 0x5cce61b31272f50895a942294b11ea21662a12a506ff20e4d97226c895a935162489121f552a741b3442438b3506262831c4914d972bd1076688519a17a834be2afd0a541c1e62d1)
(k 7 15 0x2a43e8cb157abe498a3a20ca52e69654bf47c95211af5475a3071154e43e6564d9ea98a7ad52f4cd2d853a449fa59213e4a9334bd41bfc418a948a3a475aa5046aa4454a831d5c8f911af51ea52c75a2ab1394753620cc126dea4251d182f50c29ca2a6691d1f2cda0a9731435121317fa127acac3fe6286c7542b5))
(br 123
(k 7 12 0xaf3d4304f54894a57a84ad11252982b926c8e9ea294f53595a3d45291264c754e224c15c8d54ed36294f5244c123a246627ab24ad0c14690d1ad12b90f54491d3d50a3e48faaa86a62d548a9ea67313626cc99894f21caf26df2931f20b2509cc5095a8c9ea852a54a4c4f964839a9418542af0852c886936d536bd58283)
(br 144
(k 6 8 0x1369315a6888352a2c68992142612a50634526af21a5390f508a55689b21a8921aad2859229c7f91aa14e49eb258223427b63a0bfda273)
(br 158
(k 6 9 0x26c871ad4320c930a5b18839d9fe43a2c0d68949852b4506af17268912528c926c48ae4d1989094358247d310895ec2468bfc44a6260c34f21825917ac9182a723ab9089528f546b44d673)
(k 7 13 0x11f57a0c7ca2a3451657a4c98a32869ea4d886a1ed5325423d4c92f55a21ad530572689cc1aaa726c8787c8c2a1649ad531ea4a61229e2e7fd0ce61f286cc4ff15b090916a91af53448b0d51ab1f509a2af418af10d2e4d157d0c1aaa13455e83083244c998a1a19331098be5926ac3536434f935542424ff5685ebf50d5c9313e4ff689ccf34b))))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 :=
  fun r h108 hp hmid e1 e2 h3 h15 =>
    OMA.W315FirstRed.closed_to 118 (by decide) [119] [107] (by decide) OMA.W315FirstRed.r_bits118 OMA.W315FirstRed.b_bits118
      OMA.W315FirstRed.closed118 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e2)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e1) h3 h15
