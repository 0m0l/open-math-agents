import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H3_R1_H3_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H3.R1.H3.R1.H2`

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

def rootR119 : Nat := 0x2801000000000000000000000000000
def rootB119 : Nat := 0x20000000000000000000000007fe400000000000000000000000000

lemma r_bits119 : ∀ x : Fin 218, Bit rootR119 x.val → x.val = 108 ∨ x.val = 119 ∨ x.val ∈ ([121] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits119 : ∀ x : Fin 218, Bit rootB119 x.val → (108 < x.val ∧ x.val < 119) ∨ x.val = 217 ∨ x.val ∈ ([106] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed119 : ClosedState 218 (rootR119, rootB119) :=
(br 122
(br 100
(br 102
(br 89
(k 9 14 0x8ba7a972bc504af89a2f2714192c0c41d092d936a584399c41c7b4a9424d9fe1e24a7b26d5f532821be4e4960e12e81858bb29e25dfb4b0b15dc9e2e35c40845a1c6f4ac7ca5c960626aa107b50a541fd2a50893a869e8184ca4968af584a6a5f2d83840d44b12d42ecb7968254fa5a8debb93d062615e3f5174b0de2c6967ea5abb8b85064e3da9645976952c419416e4f4140ad6122545da972512b092d426e8e3fa3e5dd4e1e8f20258854a053112645d1eb106f6b90ea13289b16e8bab82be5296a846ba2c6bc949390e52daf093d87b2dc4390b5ba2c2970343d0e5953542d6e2970342daf2510f22d0e47c5d231b12d89849cf731878971bc578a11426f96c3c2865a25496a84df13a082722e95b4196c4d1b459011652c69611250a0495a0c4c968cf1fc6ba59761225952b4b3dc1c2c5762ed473dc3c1bebea583dd7e360f6489145d9685f2be1f0b9287d25c33c8e4bab45060214dbd9ed0f505029509541837a2c832048e56a8612c7)
(k 9 14 0x11b1f24bc2424b2381a12b112eb5048ce2f91f28b8b84d8f6534f940c9d170da4b8a5c9cf729848814a61627e8b2174b2168348c859ee36af21225c8b4d88588f84a5d6a0e69b094c9d2d8992d8588f0ba39ca6129756b3c43c479014c4f71b9989713f3890b43d0798a027b9284bc248492644d1b42516a15892b46d0b2568d916a157824e96b3e83132ae44e821630725ccf95c247cc6c43c87a172509dc94e3094b90146d0f20309479ec50cf985884a5b3f3e62642d4d3e6368b56b1c4c92626239a663628285a24cf2a51645d0942d1b57885cb5092bc4b6264ae12c740d1b15e81a1e4fc369863693044d1f9fd05124b45063e85d152e2c496a8a81d06464b51b7ca2d5a2128f212812166ba2c839418987320616247137e840a533f84abc2250792a3e19c8b91c0c5e4a0c7d024b5313e457a24b7a3e9747c3c48cbe1655323492a630b449097cc6d36b72021674c4b192a3f371221f54958ca4224f95bc6c1c51a588b145880a3483a1eb12c91343d1b7ca3d3619444d179681fe4ac7ae9143d898c5ee2590a9c5d1b989173f51b949b4504da0c7a0a1423e826d3788508fa09b5322068bcc463a2489a12cf46889a172946cf73519e33d1a1f485a3625e268b3d929253073fc36a3c44caecf4ca5542bb))
(br 88
(br 126
(k 8 13 0x21e8bd74810fb4114e15325041dc4a959d3c4387d53854c944594f4f5bc8e3625cbb0af52b2c5d93d1074f8da4eb38bca422d5a12e45b1c3ea6ccb07d2b90620acc8a1967112ea140c2452845bfcab31d2e116ff31d9e18e7d5983ea6c972bc48c9bb3c768b23c42aac22cfa59b1eba25c8b06145a948ba3424c5d9168f5993748d367d2c88b32cb30cb3d92e67a34608c16388b26d9e2069114f81a2d667d40823d4acb1233eacd5319)
(br 86
(k 8 12 0x1171ae63ccc53c0c3f93329d8f1b059d2d238d8cb2ce068b18e31c87a36b30a581a1ea745cfe3052e2dca74ccae847cde9b0f19655c0d171920643d033f835cf64d9668f2ad2e1570f40d162dc3face3644d0346c40e7685a36b32ac1e51e4a90a50c85b5d2e7b14187a2d8f2512e16e438fe2bace3602da9727599fc35cf64d9669716e8b478599ae851667f22c6ba5d5605b59867ced06559fc4ad3b928ba24f5da1a5c175434ba2d8f09)
(k 9 14 0x35c8f08b2fa8422d4e43c38c2467c651eb508b63822d6665c3d0947a949382367b33a9c25a2e0615663a2ca78785f35d278b88d893a5d562529397d1ebb0cea1b1cd784a542135d488bb25c4b976674a8c72ec84b5c43d1b8b94f84acccb428954256a1669715632a3c22d4e43d074251eb519622d4e31d1b59893a1287d748547a9493a268d931878c146e2e0cea1b1cbca861a45f47a62bb18e4bb5e12952ecf45da4e8589bc7c60c8e0632cc7878af31d2333c40cce5790f40d165d08b639668509b2ed277f90363b063232cbb0ba42a3c0bb374ad2f8c8c193b1e1232c33a6cbb0cf85893be6122ce1e8f097a575f1064597737848f91f2478587b2ce1ec7929171515053792c9c4c45bc8dff1b18e149599fc9592c3c40847b2c87acc47aec93976c74a88790a8f4dc93b1df3099e845977090852ec67a2d2a2cd530314e2c9522ccbb4a9f31b0935a95229c87a06b733d1643c93c255e812361772783899a2caf19657c9c7cc6c3daee122ec8d91b2eacc84a627cb2e1e8f07b9282daccbb24c838c9518390349c93be41fe0611d7693a56124c49ba4f190b322d4e254f72587b1e9a7d0bb838bb8b9070bb25ccfb6c2e662173319e65a2ca78194f29ca5a95238d975206878c78dd34878c78da2c48e0640e3611b3db1e1ea71f293a1e43e3649d0f16e5dc6e9b1798898c0d0f46c22d9e8d933525414c60687dd42fa4622caf4b85dccc81a2d9f4519e19e8b46cae29d8e15e971ed7587d363212ed720e2849b6789b1c48190aa1a6a0423d1b24ec798be422c97638ba9247118f4d5da56128d)))
(br 137
(br 99
(k 8 13 0x49509304a9109a1835a4435d047196aac17741177094684b9770914a46a2ca78b73042eaee827d9692d4e5354942366b0915b4492e60d05faa11094a94a0ba6f0ba4888760a2c45a965a504a57e8a5a1e9130497840a8682fd14248897d3d8205d4ba44244ba60a5455d53a1a9eada86832d3eacc1a56633c8399e8f20e67a8422c6f204bab33065a0ce91116c13f43489797cb54a4bc378e2204ba571a41ac8b9c97647822e964b8deb32ed0425b4112f2f45b0435916f93e86b22c489394d52d5087d4b682bb46a9c12d50a0ca726a94a5a7ca2e9e256a19288b10621c9555c9c50e5aa2a5c388ab609353e542738487d23ca399ea110e4a91e42d2eb31f24b4a3a1d823053f30a2c2b94e1f27350aae82ad)
(k 9 17 0x1453fc4b6163590b5088590ba2a3c96bfe7e9712613f52e5a838594148d3f3e4c54588d0979f9f53611250b1556af20e4b9f21cea648c56a5cc127af955c3c56d120a739d4d82495357cc6c5b8b74783d99c14742d04b628ea745a3c09ea745aae1e0fa56d2c15ba0a172d2e9fa1f2a0a16c111f56e8285974fa42d2794a0452d4e2d941459364245049196d2e168f13d4b682282fd2832d12a5acf696504a09e42bc24c193aad2e1f45390b4b9744d896ce5270ae53d2cf7530f6424fd2172db892d8c92725a56d2e8a8f08bcb69626ca59ee4f295792915f271fa278c1142613d9092648b48a1c489523e516b70f61ecafa9a5e4d52f7e857a041a44595e969112f45b067aa78dacc3053616a8f16aff16a4a4ff56839ab4f74b0fa23c84ca55a5ac9d2ecf0a7464a091b9ac248d8714d49584ca51a49d2914a3e9414ac9411e8d7c8a0a44c14ac267a0e2254bb090e22cc952ec5c539661d47b07b4b9752a2d4a705aaad2e9538d845a8c51f45d48d44369713e91a5c4ba1cc8f25c7f99ccf4aa841ed4e46c53bfcfa1cc3dbfd2ac1132508ab92ea14a90733c3eb04a13988d2d429d2a912851e0b29b18236a9ca1142957f82ea5cc155d065a4e4a78539cc8f9d909a98ab23c4491f531428d8bcb448943250ab528a14688d27cd43e91a938ff2ae924b4da2855b9ad05fabb))
(br 74
(br 158
(k 8 13 0x11b0f645b1c6b9a6424d38d91b07d3dc3d8ea72367f845a128b975224951746e0260847c1c42533af88fa5c5c1ee9669c6c7fc7c4c58e1ed1f0f53aec6090743e8211ecb12ebb0a0b2d2e8119649d1b6bb06122468db4c4262e8daec8b860a6e36d780ad4038be5772d8b92d4c423d764c58e1a6791b48b0f67308ba6a15af018d9171a65d91b49cbb3d92745d2e52974a1a62245016b9b6121b4f912e7ca044b682849f2911762643d8db6121ca76984d639178dcc61eab1769382b94e24e429767b92a2f1b80847aec9db1c5da969494163c9e0e4045dc5c3d9965d881216525598f272ca5ac6e121ec459a4ab46cc707b478359ed8e45c8b29d569107b63b04496a684841d2f2da0885305617ca061eb3)
(br 86
(k 7 11 0x4a4d312e45b1c49b3c8490994d0c69c7c22f2d40d0b9487b3e442e4a94a5e12d7047a5c7393a0609755c7c93a362f8cf12e6f29cd28f6990922c2da36858f645a3d8e25c4b8f6a5c9c8181e682a5a5e4eab1459387b43c6c17e4a2823dc94a0c264ec759c046b8875988b25c4b99669c65fe1a74325ad739887cb41ee4f094658ec1)
(br 150
(k 9 12 0x1391cc639fe9712e69aac41d0b4caec1edfe34e1e838c735c5d9ce16a912e6999e23e975587f13b83a169759a04858cb34d6a12f610d347cc55647c31e0e46cf9878f98ba17315d9c434cc75591b22c87a16c72a463a5d6605392d326d035a2cbe29ce65d10b41ce60ba38c2d8e33c7b7f9f576a111b08b8794ec79c88da9ce647d371a6ff31d2e2368fbfc9b8a78d9cd76c121629c7b8089b12ecb202cf0cf41d1ed35a90149ca694ac712784b4d5642d072031b2a667b1c4a6124949da376180a0f27598d30e693b5c9712e63a946b8d747cf2236c752a9c93a3663acd832f0c123d6a69847ad59611e24b0b404f6a963845b5c8ca0283b1c47839b061283b4d4e24e4592ed72022953185b1c23e024a453c9e12d355880a0f2722c23cab4a64e97141496162172583b1d6616a53bfc559322bc242a6a6a9e031b0ee23cab4b82e8e28b16667c958f0b141584ba388a52cca7be542284b360c5c285fe2821f4b33dc958e1dc5ab3d272c31747c1d774b)
(k 9 14 0xc70ff46c733d88b52aec6091b23c46e02c73790f0f71b45acc404de214bb25e978490f21287977172368191b5dc0516ab1164b91b25c81a2d661ec870d7319cc458f6a560931404a5083d2cd343cab9892515542735da9c4789755884b2c4baaca0a32b333d0211b59c6582b51170ab81c7c63c2d0f26e424d3559fe25e85c650f63d966222cb51fe4658ea70914064e2132763acc2630f45848e33032630f69893a3e12aba081fd324588b29d1ebb202b30b38ca1ec71238189987898a470f459a61333184aae6a22ca7083c9d1eb32365d853c0d0f425a6ab0d71773153847c652914e46e2f3125e24d4b98c25567116631d5631c9315c3dacc87a2ebb458ab3e43995c45a1235cbb8d9ed4ea1156458c753a668d8297318daae130111621d661cc570f65dbfd4e23693acc378f6a763b069a6d19e294a760867c9467c2d7620f532cc7110f59a4467907425275d8a5c9d67014785dcc469977197f9412730f0b2c1d0f1662ccf70b98a032507b699665d8a560c658e11b809ec25d02b50ee3fd4a5386390921f1b539ece223e29e367b808572127fa367b50aec47a3631d1b809034242b85793c6cc7508849294650993a5d02b30bb45d0f1666385753c6e622ed1b49e12206cf14ac72ccbb8cb069a7d20e232814056a1363e96b4d02bd34fa23ce6a128a14f1ba6c041327f0fa8ba127723c2aa9d422374d80d2d768d))))
(br 151
(k 9 14 0x46c3e4e64bab44cd2780a12164a98dad4465094b8949fe8b89784d2d16296406467322e36a71fa858b52b61245c7c92f0993889264244db0929c44ad4988859ea2e36ab1452954e4b50111f09116a75a89712e8f2124644bc24f61661649d367356b3c54843a6c99a4e8f28a1f5024cd1927f0b0da40c251e975a883a129724e213454a52e733fd5a45c2b4ef090c15aa2e15a23cda7f84c9c2b6130355b2c2d55629dfa2acad11e4dad44d94e1b55656bf6322d498a9c2b52e26d4f1f818ff15a54c960e26c515028d94a62a9c5393647847a9d02b51164a52e1426d478f2ad0c1205fa284a7164812e8c15685091f5329a9ec6c23cae4b54e23c7949c9cdaab84b4c5590b465251f55215d8ca2c35aa442884a94baab5087b2a440436a84ba06b96a448da2d82a51f28ca354e46447c245b2321f4d79287d50cd78489dd04466822a64a24e6d84c051e4247cc6c6b91b479754e7b24a53849e869784aac999332e9292325d0ba39cb61613329cba971827c9ce12266858da2d5ac714b0d7a5ca6124fd2e1742d87ba5a3c52e13291fa304791762e0834b16a569e612ab0659fca747909948fd45d0955a5e4e3f453a4eab07d2b6822b61329818424ff2714b3fc5c1bd2333b5c27a065aa2e49d4b84a1c548fe4245d2467d93854a4f01968611fc8ca93277e86f24eab48e7aa78d92d0793ed2c0ba3c9f42a54b2d92c2c52d9e938852a245a94284972e9f5fb191fa4f4ba204f92a4fa12653bf69f1b093cb54a56c258eb3)
(br 67
(br 158
(k 8 12 0x9b29c5b9662cccb1ed5e2cd2e99136305561567b18e2acc7938ab31e1f4159a1422d660da915789153956c50819286d2ce368788d9b6ca1b45389729e12813494b2033320e2ce032724f090b34091e55c3e82b50a7246a5bf42c93336c063634e0e18e55c9c9ac6e1211eb32acc787a948088b25c8da6d6e22c1b636d35389129c25c6d8bb2d5e8d1663155e34d0f539560cb57a3cc721287aac4250f45d5663b054af9)
(k 9 16 0xfd1326d11e369252724bcb5027d0919ccc799a1ead10f2b4fd918a92b6361667d10f96ad445d1f99a1eada08cb206ab43c448ad6092d59c6ea65709759956539094b56a1cc975692d4c5526920647d0fae887d755a112328c2fd2128d8c787ab66a11b608c2a523687ab4da41c7ec6c1f4ad8d95663c3d527b20e8484bb2e2e1f4638b32ac4d9568f5a85d3054b2d11f9a8ab96ab61e2a45a9845494a5a8a78bcb454ab636f916a2d5561f54e41cb34a48f4c82cd0afd1f5422cc2c8daab31c36a0e41d0f59983530c750982771662d996cf56865abc45a9c2bc97a29039498eb318e5999631d06ad0fd8ba1e16636c24448db0193aac2cdfa2a4b5368a716657a64a1166a93e891a663064f1943c41c6d5b6506b699964c45ab055641d171fb1b59d4cae19659ad45056a62aac2046d5aa9c25cab6991b4b56663aa44051e166ab32ccf4bab4d228449519aea9446cff41d091122c8c24d2367fa12839754b2d1666282ce374910a424ea31cc232cd4599654a31d52fd212314b3458b34c880a954e6d14a18263a94da10128636b331d527d0733fcab65884a0e8d95d6646c3ec3d8e46447c259ead3d9250b30feab93c244c5670f15250a5a4955b1b28a92847b2cd715311e615792eb396c5df21160db1b69a9c425018dabc16e06578c529d16b708b2be3225c7ca02af8bb2c45a3687b1d1b4b))
(k 9 16 0x1fe8b8eec55da943fd4a504f915cfa25b1743d1a1c43da958a5351713246c243daba1127b14a8396c2daeaf12e9392587847abc978b94d202859415acb452bf5ae2d4a51fa9962aac4892902ec9cfeab03da249192b1d4a0d7a0bf423d772d4c92eb320253662041369fa3065a80a94f649480a6244d344c6132da98c1176990b34cb1422c83a3e5ab5a091b2366b1074250143d5e7b0fa35ce28b21294907a090f9891b80aed1aa711a42d2e7c8558f697a887f91f2d25696d7463cd68222f432cc42d1642d2f2d6089712759a3c42e834921624625e4eab12d93a3e826d16618f4318e8f12eb396be42ad8a49cc75991719e7347cd602ad0a52d4da408b320e84b1431d662ccc7538ba29cdaa53d91f02bb2cab2134b578af14b2d4257717101538bb968c707f59956d71014496aa7a5c6c57956182bb538c10f6915987d2d5370fa98993044cabc9498eb30c155a145785da654e55b1411f2d83826c8f2ccfe6b9572780a122043fa3c59982ab87ad682404848d780ad48490743d762375b515362b6a2c5d0f65909237016babc498af3d93625c714589b24487a0f414c48dc0576a74682c30f16193c2447c5d1aaf18a31cbb46a9cab10f42460c5d56167071670f63a95f21f48787384a341b5761170f46ee2ad845c6dae47d0f46d829913625d221075dca4215af1b4cacc3050243cc77c8598dabb236c14c87f2ec36a458a236d32dc0daff8ba36bb46a9c4c9172028bc6c183414c8918bc3c35e3635e2f0942aac9688d11e55d0440a83258792345c48cae29d1b1b8091746c2347353a0612b5046cfe5dd4c41988848ab2cdfb350f66d4881a48d5dc5c539662adae11f5363c6e0221e8d98e7b60917424638c2488ab31d830f7ca94d73d)))))))
(br 88
(br 90
(br 142
(k 7 10 0x10f40c529f254a071b1fe81b5c7f89bc6cff5089bc6c9b92eff4d88b1073c8e2d10f238a6c4de0e7d47aec5197648c91a0c8b4e85dc9d0b9b93349d03142a32ec68a2dfecf24e45503a993349c3f88b23d4a1fdf30f9b89baed1549ca0c0dfecb)
(k 9 17 0x8db348d9f41a3378389d87d448793746c408819bc1d0fa8d344b937679238da0617665a952387d644a9021965dc1c972e865c1ccf3ed043e93a1f49d838bb93a36f90bb1272e91a55b2e1e2ac9f93f6bc6e4646c8f2bc33cbba68cf0af47b2cb28d1967d196cd7c81e51ebb0790b25f47b2c65b5c27f4d519166082de9b490cb33e4a59478c17f9f4a68cf35d2a11e2ae9acb2ca347f857946d740b36831514546833cd7689f3254e8a316592a3d1b668a3a544e956d19e892b443347d92a0492a4eab1a29ec6e9a49c2569b2587832cbb35e2f3d0cf68c94a484b899ab65d51956d70ab93b2d0232cbb4a8cd17432e665dc5c2e9572746da34d23632e4af99b89519651cb7679271f4cb4aa3cab19e0c1519f5ae658cd50a06830910f183039b82bd9723136458d751b05fe206ff5042828aa3cfa1c49723d36bb0837f8a32ed1ecf28281a0e8a8710b3417fb2c3f8b720e8bcdcd6555f21027fc1ccfa0db51a20c27eff41b5c38a3c09b2c99caa9c5fe5593f41c33b3d1e8d0ca8d94b7f8cb838cb919827d0cf304b2689233055624667b45ff419e8819f49189b206a360b5c8790943d07a58af20e7f9390710e3fc8e06cb12e0832dd2d46247034590365b3d3a24ca10e29b20e6b9968116e0bb22e9697d862a51cb7839617c8bb22d4114238a0f3767a3c4d9ae7cc6c41d1625d0625d760e297116cf5091b2768da0dae4550765bfd9b2107fa8cbb1fe8b678ff608679ae5d4682ca94659aec111e4ac4bced064590365b3d3a08b7fb048da08c107d6b81f6134b49c3ec0d9e15e8d65a0429596103272764264f0367a3c17d9660aae9b19))
(br 135
(br 99
(k 9 15 0x117152821f4a74269b2707b4ccfa459a31d09721d6646d0628295458513dc9422cfa4952a276a70a79da0c11a3eced4e7b0fa46a2d0212ebb1151fa2c93a7629cf24751a7b528adb348aa3493d34538fa45c750b08d08acd8491653871214fb3b499092165dc9441b448ca2d6e470a16688b284fa1427711a56a0c4a8651651a7b0f67d0fa232909ed1a4ba383463a9d9ec1f516a113146509344f68d5287119a4a91a611424aa2c1c51aa708d3d8e27d499090bb5086723691419f45692e46a2c25d7645b456f6529a0f741938c10a17cab3338a9334ed41536320f6a52dc4a9423f54e9304abf485498a15bd04345565d846a9cd13d917470fa0f68d4a94150895294419f42bd2652a354f4d989152ec7b15aab15650d341ed2a28441a54fa6687b2dd5b4192843acc8b13a152a746a4c274505fa8d40853a347d49868a354a7b0b9285162ac8b1ecafa4c3da954e85116ad1a25087d3448b41ade3b4f03d9574d938c10bba795e53d17338a87ecec2ceba7ed054d8c83d9a25391545d9468909344f64f54f3b22aae83b9e99a25c8b56d06423e44790624c13d26795983e4f293509f48c88cced6650a2c454f99995d126598f68525c3e4fa5095e76a70ab4e916d18e850c5450a94a6a829728e85a96b32161264b9e57653d273dc0c50ab2a685785745a0c97a0a548a85f59aae4a5d0911f63aa088cd35414088f15e95276b22456e254d12322b62a8b0ae7da38cd4244e9f52624a9127445a943f54a4e99a2772149cfa933c8d15588f12a8ca4c57a0c476920a55796e49d3e629089119c792be827d2328b13b506428eb451acb)
(k 9 16 0x25c2050e53c6c8b93e45d2e9d04e9fa7f8b893ab50e48d2e3f54eab0ac926a3a2e7947824d1e425254c45cd053e791414093aa133892a848f2121436592a74fe4252ecd046d0b3d0858d9f4fd4189b21246c9b3395e831322e612976688daa446a2c6691655d414da5da2b712a5085ba8526334d12552e0fab73053630411b313f95f171a224ca54684a974932954277142b78d8568cd2b48f4724c8b893a9a7cd1c90d655a1f4cd6897428331455fa8e88b568590bb212ca1ecbad166a842547112b592e8d122d6e9722a4987d3456e0fb15212579ec9315268adeca12a7d2bcba8d47847974931264fa944669a8ea843d8ba5294122d264787b57a342b445a152645d09529092ea5d720ad2f915478ad0f68d3bd1c1dd5a15a77a7a4c4b94223c97212459dd5a17c45a5d2a6897556bb15e938a59e919295fa19caf6685b8ce7d1f2cd0fe19d6e650fa6688b52a3e6e49449efb3126293a464f67648eab2128e8bc6445e6290848cfe819964b5914b1d4e92729b250fe66a069d04b2043ea9536498933f90319a814f91f370cd2b68212647917154669ab93c91d126f92947f0ce45adc90854a2cd198a7468881c745bc5516b926e2429ea2aaf8b8fa07b98a2b472dd320f6a0cc51d68a3d1a2bc8b8f99b94d93c2423cb62b4fe23d5e9905f4e8f93fb4556cb))
(br 140
(br 75
(k 7 11 0x1ae559fa2ad5a2ccd74eb047e91a22d3a29c859824eccd092668bb787b4945cc2446a9c99aae439fe8b33b3c11733425175c8651168f5b88523484916ad498938957ec5dfebb24a539334588d22c45adc84921213494cd16a52889d5485d1fa539668b0a17e9491434d2ea9445884cec8b53a3484a6645a7526c7)
(br 85
(k 6 10 0x49a064255ecb0ff24e6208b4abf453d1684a34ad8a889a5e2764e9313a56d1d66c70952128d2b62a08b7ea5662bb059c5d3a22ca6890a2c75a0dbc5dc5d5ac1)
(k 9 16 0xff2dc5ba4c53cb6146968b8a87d0a74cd099da4c7e9334294b8aa2d4a236579f48185f8ac2457c8dd2e76a70fd3fe9616c288fb4b8aa2cf6c709b23e124588b499417f89b5b88b12b092bc9329e45a2eff3d94b4dc6394d4a972470b25c94d4ad3d4abb18e578af8b848dfa8aa675516e40d3a52d037f98f3145b2c569fa18e454816ba8e9e2ec3ea8e6616ea3538fd2971514f5154b53c0c274e22e8817eccd162e42dd5a4bd27a6d2521136a6a0612cf084a067f212568ff204fa1027d4ea8c8a88d1fe7d1749d81a2d9e0fb150a6a04facf05b3e87922a9b99d4a931473f90e498ad848855383f9265b3eacc99a4251eba1747ea947ebfe962664ce9ea528eb3428a7cbc4ae9e2be8e5b2669785da39417fd2e2a8b6385691422e7f0ff2ba6c67a3c9356852a55fa61129a38ad234a51faffa58a533e6e8b26e2de361164751c38a4cb76393153c7ed05fe7d5da846b87d5b8b332859bf428d1b1474b40d273ed350249cd74e835d022951e4cd234c53aaf08123c9d9289d848ff45c0d964251526e7f8fdb78ff4249bbf4fb4b10215c670813ea9d173313a8494b26cfa19c4793a535027d51c9c29cf26087f206123f495234ce23c3f54aff4595723c51916810d79dbfc4794d4088b7fd2cfa22c7d4ec0d9e19d4d22a67a349d115be9517ea3a3f49da9703a69f4898c10d2227653eab422d9e60bf54d18845c543094e45b3ca135c89acc4555a40d13ae9faa69f4ba65d1ca68fd2348d9f62a46c3f50a4e87e974fb3b59a4c4251a56833cc1a5c4c9dc0c53e5222a5da6c6cfab70a732dfa22d1b8a90352d3b276a72768b67bfd8e83)))
(br 145
(k 9 14 0x66a2c6684e902cd45a6c45516b908b26e063f67ed11fa5693a29717081a093f2062a8b66972b319a81915335fed702ccccd14d8a1cfd164ac6b0f260a6c5c9437fa2e2a4fc68a8c68a4e9b898ac86ba74b6830d17f9726b1027f93a47d728b81b3c22a6b459360977f9fb3f07f9f48ec7d3145c0c2a63a3fd03516522a47fd150398c6da21471b1fe344419363dca6060ff46d46579f62acd6b8a71293fcfa5694e2049d68a8c6893f27e16c4f93a2a7d51a6c5bd6758c7f9083090a66cce0e4a4b928a5c94e4abfe2a2043ebfc7fa5421d3a0eca51547d7fb4435a3eb981a2d9e53c1455bbfe2a1731599a2c21d164ccd13388b0ce4c47d45d041fe8b3ea62d15bc0c49ca290f33839270fa989af338b88ba82ff2e62aaf65a3428d0307d215471b6884e9fd3f22f272530346c8d87f29a6794915485fed766845c852726628e4f0727e5192993c4c4d89b4b94645c54a69fe4e86699c7f275664fcff06768a7546534cd23ab92748ebfd170367a844552746d03609a222e1328d8aabc3f89d68c0d96ab)
(k 9 14 0x4252e7ca8c81840cfa41d0ad15192eb7216849277c92140d278385d4b90b212973e4858a79f4d7075182dcfa1f497070f9a793b3e4972ec25064c495c250b212336430745b1c6891626cc728c336428b8382ea8c8b4946bc761619a4e8ba9731c9b16e49ccd409295344b99b592ea8c97a2e12cf0959387fc7c17d2a68c6c8dc5e6214766b4452c0c848fa7ea564a132256670b0a599c5c4aa0693c1cb68668ba6568c26520ff3f4fad18e87fd6ca533c8ec1c8b91647445ab4cd83d94504ff8e88512e67a0e5d66a7e42bb24e3f5760ff45a4a8baecc71fa81b44ac93e254c735cbb094b8234ad84b1df2212cb22e84ab58240d2720657909638d11092fa5577310ad28649e12256b25d15a931724a88b56bfd7625435cba7fab58e9702164e438ff0365884c0d0b10a56c4d8eb300aa5d3ba341267722d1ab92121dc97458fd1dd5e950b2424ee1dd1f23e5f45ab57628e792127f12aaf6582845d4692f2d72756c241d44695b4b89a5e8b63c54659272930908b25845965ff2156b0682ab)))))
(br 82
(br 105
(br 144
(k 9 13 0x5ca74ad2d45d96a5c98e29cb52e647770bb8d93b639335c9ec40e6e304bb8da7c5c98e31cfa0d12d4a760ae53a4b42858263ab61226ec1196142ad32c962b4e6c72e60f2f15a60932998c76895d18e60c9c9294ebb878990c74de5a5752736b044f91e55a365c92f2346963ab61217725082418b936ab435cda106ad137439b6121b54ec109d609769981cd45693d51e0e4c85c85d1962edb51a568bb96c1e6640d0708d2eae5a223c2351f3d0a15dcb450ab613291762ee762ee66688b511ecb0c2a70a1c0d6ad111e2d686b913750d8e40d6a5da84ba31cb94cc1847963972a7568af0fa6593646cab5392733d42bb1ae0ba41478ff4dd42b54cc7442652558a1a128784da760f6108f4ca121968705928e614da3e0f3746d6a14e50c1c93aad1b5d883ccd0929c96943256393714641d8e7d26e41d8e8dcb426e0e9d0c7838c784cf582f9)
(br 151
(k 8 13 0x16a1ada2cb2a32d4cc22d8e5354f6086d4756a93c6463831e5aa9998d731da20db195ac6c5c89f24d3310a4c549a5a9e36204a1033a2ca750ae42054ec18cbf49293714ec506d3454e087aca9d8214faaa9d8f1b98a5219f2725c34572872465a972a70689aea229ea7346aac78ec0c92863c94988cba8c752981863c9449b2e4e49494b144dad4c112ecb96c1c29cc52e4b5b085398a5cca46389b46d615abe542494a707f22d4e22c99ae89954b16622548105399463a55fa2bac73ed641f58e31d1b96be5831512948840a54a70da96b44a105d50ab58e2b4fd4f423eba96c9d1562835a9ca6a845351e55a4e8db456a0fd33a86810872547e8da6b1769aa109316a6b50e9ad15c82d42ea869a18aab08bbd996c796c542d4c5286b229cfb1b1491b4d63e898ace6d9ac658309)
(br 81
(k 7 10 0x87182d724ac721435d82639841f58319262948c114b7ea2cb58c8912665ad45318ebfc549294758e4ccb92d50207d206934d25a46cc73ebe5831506b1ecf92d64a495294764e2527cc8c6296a2d5a31d968c516a813062b072524a65621c850c163c56364b433c5a9ad020d2b5688831ac6392d2d5027d60d343452696cd44695a96ca64f09)
(k 9 15 0x4c498d352906b9bc7f5587f5791b424a6c1d4f5315e639254d484ca6861af1542492c1eb27b109948891f4288faa798a3484a2af92522528a8b984a048aa12f9b0825d2731cf64fcd4f90a72d5031da8933574425966288eb14c753cd484814d4eab31e1ef99888da2b5927cf9609514c45398ed10c2489024550f4258203d94c0d0943da27b2469aa129492226ac526abb9890343c5a842c9d725345d63c25a28d1725a8bb315223145c96a81a888aa9cc70dabb98927123539725558e5ac0c4c45ad6d4e63c3da31d21e42449d570f4558a2ad7643c93c251560be4d73d09649d5608593aacd64cc6b65925424d1213351096297268ca4f622b3111b9ac2450a366888f84ca51a16aa130496c2492c1df20db3130427e128116a93b442e5fa54463cc61e172559832718a27d831b84cd45ca0e2e4c512240a3c2ae4ed184ca42d69232cc5488c509214eb9172b542a06a2314c79885ac0c5c98e5ac3da31d10f6389962893c3c4ee4f092471560be67a25a92c1c1727b83a47150b9305fa4cd093d87eb1462942c14f8c17cc6c1853e7c8f93458e1372d40c55c5582455730f0cb3147eae50231c7ea0ec59885cc3c5ac0d421730f27f0368c76b28720e304bb8d855aecc111a34b1e1e10268a352d286122ecc711e538fa8128440b063220614ebb7ec6c46a7b0f15d8792da5c64968cb2ec3695a46c9c7e8afa6c6ece2367b099a8469fac71fa1ec9f20aec3f58e5ca04568348f6ad639254250729d7691109469722344fbf44b94f4b5da847fa1283972d194896a06a13444550713e55c3c3394f1b5d86b9765393f1b609151fb1b0d13dc3d8f310a6a5abb509a218e87cb51b60c26b24550f21283a1e4c636bb13746e5a455379eb05f295))))
(br 135
(br 99
(k 8 13 0x1831924e46cc48c92515d28c2e634b2129292555869212929ecf24c51b3d0d62857618a73151289bca89ad562cc849a2ab262908ad8cd94d212d48686ab296305319ea42793d899c65094c42e90ad14851a465312666885192d2e17351764952d559214b490a5a34662ab25a22e62909e4d221c90cec35aac92a62909e4f626315131304a1998a13061268cb4568612b435b448aa850e4c435a84d14ac9617592622cc6b2ac8b5085d6895110b310f298ccc1e6a3253467a244a1050aec48d7516286ab142bb928bb4ed4f5114955b46264ec9da9c286ab2eb46431d042cc51515a1372ecb51d509a359438214f35124f610f2b090b3102e90a6b468969ad56d10ab6888b2ad4e65b067a14e68c74b0942609a335898792849d8a11776ba3a9cb08a72e897234969e55a25d82304a750c2642f9)
(k 9 15 0x2e47ca74d73d44ca9a169aa3a275f2791170f2a721e62ab045a3c8eae44296b1b12eab6884ba7c55be5824c48c8d1468c185cd43066a56cab98be4559a2468ab3463a344c1182ab7ccf42e616285f225c7342c4ba6c8b23a2e91d4b4daab68d650e15645a975125a8aa6a4d5f2c117225a46cd51d8d84bcd52d55b46260d69b2e49f27a4d942f9116b287d1753e4684597455a663ad190adc3c88ec8495508aca3a7911a47537210ee4ba54ca2548bc8457d173b87b27c96be490c754e7912153ad49a9f23e51d9093b14f358985d2652aa10a12be2e26d6e23b3d2d43d9214c63aa12421e49598a354e4909ed3caf8b81e5425d22ec13b8950952e982630954865a7b0f98988d909bc3995f175382863a9aa4b1311746c856e658d9431354b93560c4c4d4b3210ee264d660b142dcd611a50df28ec85133ba842366a1226b9e88928527909594b4609433589a9c484a13b829cc4914b8a111b3153a555604abf45d9aa3aa127a4aab214f4f27e6ac10c14f8adac8b5276a745e3b215caec408f927d8225cb74e9352a268c75721cc4750268adc9755840adcb92d450d3b5bb451e15e4b982ab1099ea044fa973502be7b1755be4104b94092d6084baae63593c8609a335464478af55cc49ea4a304d19684ba3cab98d642ae7a2ae5af94a87b0b93ca7c3291e305564e8971ccbb2e4ab3d83ca743cae53e2bc42b451b350ca5a8af2d51a2d48f16a609943591a5696a739b9434dc57c5d56f9035a6439b468645cd10ce37a2e23cbab55c84f16a6b2ed3d06b26d634b9762d4d145ce75b9bc7642cb))
(br 140
(k 9 16 0x99d8448596639215da1431e660a2c18da1220c99906852966d90ab463a069991384881a96cf0af2988325d16cb21292a66c7908a729635e6697196485ae8360a74a3a9689850b1c63b06662bcbb15e36b1c1b4a2c1849313043d93f2181d7415ecb0a13992ec7226bbb0839956bb142c712e5d8a163b3d5a03fd966be26967b0a1a5c2c9f1561974b4bcbd832d0a7c54489428508b8a94f8d8bb2be676d468a910392a4440e4a814e8399562cc93a0699a2ad76391e9112f53d3363a855a142c72ec2ad662ed431317733050ab577179684884b9ed42bb31ca8859a4459ace81a4a9ea315610761545653484bb2cc712e50aecf61969108fb0a045da851b4b12563cbdfb290af40424e7b2526723a6ea125cab5d89dc0d270812851b1b22a25e130b6386119e4dd764dd8f010b56790963a043c8fa4a84d2167d40b05461827f2ec40ad429cbb378fd358ba0d653a1cdaab02dd468167a0c2ecc74a92d42465976954b96a32c4bd7c4b9166d3c90116e81116cb419a4608af0d697659250f2a763853c6c4b9432745d767b21216a8ba1361408bb508cb26ebb80a342dcb92d59e0da579e498942955d8284da57c958e424b50d79ba6a511ae8160c2e9623640b045a897a593b12e9b93b3c23e1293b2c8a8c1285fa1fa2566f2ae2a8ba78a125cab236204951b62b0108155942fd5382a6032d14b80943159288aa848a82e8a2a1398a136aac3e93b58ce658d969784b1e5f4d0c72ee5a53e062ec5452ec79990349c5d8a8a5d8f33b3893b3c93b2c4ce022a3252569da9c4ba2c5254eab7eb1e5e14ea7b1c50aeca48bba8bf6271d)
(br 145
(k 9 14 0xf927b1b3f94657c5c3f91657a9c558b512d68a5c459468a9a28d25a2ae2af9a58305469b0d1349828b0d1468f93452e202d109d7cb05466b9f83044dcfe3ea311d235161f49f60c860628c4589e1cc8b43a9c4590151890a5a9ec048ea7aff6889f3e5826b8dadc8188daad4625d03202a35a80f3031431b539fc3d956af0f9309a22650125a8db4556a36288089f81cdc4d8b551bfc5ac6d82d708b09d8ea6d2e26c68a354628c1fed146a2e06598ff28582143031018a842c04d18188d475428b266689334d9013f49092b8ec0c36901469fa4863b1545a5d7213b210ff2e60220651cac5c9ac5c93f7fa2e431d5ab3c7f85bbfe2a454a907d43ad6660564f76799ae44393d7c84ec84fd3e69652e4f1709d2e6662e52993c1c242809834b55852e2e5355999c0573154b8839fa8120e5651d80818c7badc1e429d16aff24e1f3179084351e2aab5785ba2cab23a4760222e42b51219b8a4ab26b5c931484d194a5e06cb)
(br 150
(br 85
(k 9 14 0x85952b7a2422685d2ca9449ad464badc29d273f88744ca7c04d145913227174255e13284c04a68a69cc1646985d2d6ed151b1444ca32bea644c62a8e162368712e6b28df2c110e25f1545c97c9d2e4249ec9c3e6971742d5ecb1134bc89c74f98a88ec4c1762a39c2eba4bd272564065f1529e53e4e174958ac6c5995a4bc97d65821754313538658a2409430b0f697854c04a12b28185d3452d2f85be64a44d0b242958a18593589d7450d2a24289d0d5a4bd9697050d1ca385850d7c40a02509b4c59792989c5494961304a1a69f32784854d351d12e95a4f092521ae5e8ec4c4a8a3a575944ce6254a31ad130ee4a92544d124f22673a584910e359124ad352554c2da2c70b25184bb062650c8bc7e4226451c04c1628c71dc2362f2114b8bc4d421ff1b1431711f7ccf48da3f211291ec8da5a3e47d2260943135385f1aca124250c5c565475364a4c62e530ee50d2e44d0b63a2c8ba64485018f94d3e66250a9d2abb)
(k 9 15 0x8b1fe27c9b22e36c11fecf116b309090ec139adc52cff60abc07f29e96b39388d87fa5acc2273f51d4f37894c2c8d1822ebe6968b8a820f4b97a2c305170b39b1c8d90b63839c2e6e2648d9357f9ec60929264c73fc2c63be42bc39a9c772e839abca71fd321ccff3da569645d0723a8bc6c2e91b3711d45e3622f1d2366e7311d83b1c52e2eff9088eb1c378ad266972914e8b9218e83f92b4f94bfe26bb10b425a22ec6946d0709f0b10247c26961fed726e3991542d1ecf32e5e3448b9cd152ec2eea697c4c508cb35ca16088b26e0fb375ba8c5256f1b68c2eb226e2a636a335c3fd374587fc850110142e6ed151b3c4855ecb050cdcff90aee3a296a314b8d89b51b04cb2964ed1790aedf2b5085a74ff6090b21285cdcff29a8e8206b2a18591d7fad59e1f285a6c468b58e91328e16cf11647d134d8a5ca4d6d15b92f42c25f0745d0baca3a9d23a16e814bcf98488e9f3338b93385cdc216af2de124848f8b9a329658256b30b2431d0912e9362645d539216590b3f43ca6441e42a590b476265d50ca44c69a48450c5e522863aff5d90b344538f992aec14e68c4c962f8b729a2c56a4a539a27b11397915a6889b45099492f2133b7c83eb0451ab61612f28d5b332669da5689a9cd18e89294ebb1829294e689ec3c8c189a2ef6471226090b212929ec23b213eaec60a2d5a216c16b8911f28ea02609f48f35d4e2168e9f28b1138e9f2bb509743f95a53915424d14686b09dc2525568c1539ec44d828b9781ae2b4b4edf20f645ab4a73463a404c12848098250ab616730a9979a213360cbe2a3e51d0d1304d72f838f906b60cbe12204c1125549832f85b2d8e97))
(k 9 13 0xcb33c679af6d5765f2115312f90b3cd14ec948592710260c54408b732ca1aada32584d34156cb908a9956cb92be46090922c22e42c16787324303242975b88e9fa6725e9097485a1242c858d8fd8e91d4248ec1e428b6383fc2c9294d2347fa7e624cd25103ba97499424fd94a544251a4cd178ec857618a6598254577171018ec9c68a022e4cb1f250b0446a3a7faee2f2124217665c853209d85ca42e983216882b4f250aec1e49d85b1c1a35185b2e4b032628e842c9eb70a18eaed32152d70a13b86b3faee2e254a11ae42d42c79284748d51adc80a16c768c6c8585d2164f8192e2354604f3584f85c0c9e8b94f65e7ca16976580db0350c942245d35c6c2855a9e8ad46c85276392715a3f53d629a42455b0b22e93a5290a35770955840dae5dc6c8b84d996c10cb93a2ed1a6c249791b85823cbad18486bc2c5dc6c28da3090b735da303ac9f32520219e5dc064e34428d77018dc744bc5ca7e067c8bb196ff2acf9156990a1678ff6b89722d960d6b9285765d8ec856b37))))))
(br 76
(br 105
(k 9 15 0x2547fa0e87a74456829a90920e8ad065e35d2a1563fc79aa91c25d260ff417f9f42ae1281b5e42ad09f978875492913d81a031b102948a18dc544f54127b2935c1c8492b8aa3643d152133b2128acae7af953868a2468be442b5c2ba4e3e54e1fb1b425af2f2067ea1e24ed73d8818a91d21e8acf5f2795584ea36f90ca7faa43b87f912406467c9ddaeab51b14848f98d856d04f98a88da9c5391e1f2a73fcd68d1f441cf953b167a0a787a0683b44a106d68942ff1078ea3625aa11431d7f9f45392e46d0f3fe7e24ea0bfd298a88f14247ca44b91e11b413fbfe0e4dc23e0f2923aa0bfd9ead908504f68f2bc9f3e4504a127e4ecf07fa366d1ee625062a46df26799c142af33e522844b543417f8498e657d04a3ab32911a11e82ff47c1c41e529a8ab4493d7ca9d2abb1154b46b92d12d93c243ac54faa34091548426e5a0ea7d8aa8dfe4f47eb155628c62aac55a369f25e46d4e4f9772d10f539424a9b47f8a727e36fd1213b880b14d7518bec0c5f6071b0d70f53a766a43c3ec54a3123204fb370a12aa519f65b1b0daab27a43e6a35e420d63eb44d796a75f2c121e84867ab450976421752d40843c3c2967326e4e1748d1b50f1510ecf17612121e8e6d4dc1d1e21ec121f2308f3689f09b36a3e4f15246d75592d47c23e0e449432108d47847c1c87458ad50c55fe11f2122a10f158086b28e8f90a3426cd60732ecdd1b5092f25e90d1d1f2d275f223c41d024bdf2a110733c8233ca350d043699e5189b22a67a0e8f35e7b010af21ce221cd641ccf0479bd0d5a46cab4d9013fd1526ef933d0747821e7eadbfc3f82ebe53e1450e5199f375089d943236bc863ab5)
(br 90
(k 9 16 0x599742bd662bd972d0af28d121426ba8d9ecd19643d1f44d762dccb2ed2e12a36aec184dacb8a84a94724cb736aee0e21e81b2c3caed661030915a3699a46c5481c7c5dc4d9e24a2562acb10b57acc24ecb8189539b3c59913334da4aaeea68f10f40d9a21684b34c16b93f18287a0f21097668c51767b0965893c259e24f090a1668cf4ac948488d8399e143072ec8577372468a9664541ce1f2d21e174ad4bc24484da4aabd9625c23d2b155d812eb32ecf425d663156f2d60aac33e4e19f1f0c16b9965dc5c6791f5dc4e5a32c67b5c67a3c22cbb4ba0e67ab4678cd2351e4f5ae890cf568bb33d9aa1908cd116cf11e3f89fa3e0611ecd5784723d16cb0ad08e33a563e4846d2544aa351e6292d0bacd50aee2aff073568816691b9c84bc5d95f4b80a34177274bc93a5eaba0ab440b362a067cbc67d2e02a0ab49d928a117657a3c4799e15eab2aa8f65a341e4a0aad1b5d839cdd9ead12e1674b67a74679968d91b0cb97915a3d851ecd90843a84558af21e364eacc1025ba8ea64250b9bb3c4866e2bd56505014851ecb1472de962ae42bb08f908cb40b365af910e40dae59881a1d963fc6d2044dd9e2271b5dbe54224e87a074916e6d196811ae67a0e87cdc31502ab107204821968144942ffa091b4cc9fb3c479962ad1b598cf6bcf4598ff2932d6599f2f1ae598a126cb35d99ea38090f12622d6f072ac9f9f259c6c2f9071373f479370ff3f56d42ff21e93825eb67cc3c3590f079b8af21c1fe7e8f35dfecb0b3918bb1461427923d7635d17019b8cb11e50aec4ddae8b7fb3e431d)
(br 85
(k 9 14 0xa940c48d531b22c1ad1396a5c2065513d124ba8c4e8d1504a0be516344f92ae08927cb5a25f518791172de1e5b28e5ba2d661e5092623450191c6c8b282848fd4b47f9ec8d8939397e6246c4ea3617e5b019189d425f2a36bb143e42ed067a1cd3a26a968fda0a8d8a5042156e5b0279a6268b11349c5f4ea5d66c10c18a89d0f2ad8487f12d8ec04504f24f480cbc95969831512d9a83fab6830993893a129d08ba46d74ec8495578c112113c6b4e98224b293cc8c56a124f58341818c530468a74568c59e8c14c5231a260a634b9a93522e45c9791cf5f27909749d6613e8ea74344e68d35c8457a561ecb0da1b54215e25ab72bc8b89946a11358d8b7968a71ec09f358da5a8998845d0f96a26b73fd2e25ab77cb451a4b43e6821548b9885d608c146d2d1e5a33d22e30493d052d4f88da5a895ba8ca092d3e5a24b5831362935505153e43e66a2865a4b48a92e8ba0c4c7ca4e45c855a0bf353fc283272f88ba4f418a9f28f25a22a4717e827cabc3d83ca13411f32d39a9d2abb)
(br 135
(k 9 15 0x2454144c871319a9f21168fa09e45792d2d88729e3614b42e6a974eb044588b2367a1669a9f31b8983e636850f98d9cc9711b42a6c4b91b46a2da24d41f4b72d07d22d0e4dcdc4593d429431b24289a75821a28d91e8d1f21233e4e64bd0502478913e6368366adc095a0a8ecd5796612e46b356e13e4baccaf11ab74753a122a08471f642ad0e613a970e635a364212d39a3439a5d9ab79bb2c50479236624851d8388e9e426e42b73293f19a46cc44fd2d90c744fe424c53f6692b41096a852a25a8a9219a9437c9e4a1568688d13d8da4b94724df227e6a790d10f6951b682a1668509b4d10de2a46f1768e4c5215bbe4898f657a7e96cd51b6124a9b96e29236a6a4ad0566166284da12d2b418a91749c468f296d1c9694e4b4af3512d45cf2669bc8999ab77cd4d1e29c4a99a9f12a66a849fa3416e8d6885bb462655cb34fc15f1729cb746d6e431d25a53e621bc89cd54e19a8d5bbe636bb)
(k 9 16 0x8b10328d4ec50ad8fe4a83ed059aff65abc314d1948c54e86b7f8d11a26bcfd460ff66b2d5e28ccb23e5698a8b11666d044f4cd2431d7fa52d1818a318a4db344f4d62b6f95187fca4f966b4636b703e93ad76081ce828b1829f88b81b456e22d4b3e5412836f598b72b49f966569153355f2923a49d1d838b747456ca6069d6590b14e6bb04504a596d0b0e28b66844e527d20e89b35a2b7296859f2b310b4753a242ad22e85ade6e45c4795b3e9aeaf2cc4882bd268245d0790ab4d194b2c090a27431f4b3568899f5a25794883c842825db0c4cd126a7ca8268b351e07d1168f9099a13b299168f89ab5febb96a5c5191b6099e2524a616cd57935146cf5981fe7d679829704bd6d0b52e527f8c18d8d11158a46a8d6e22e83a5441c68c4cfa45d070da4bc4c8ba26839ceb6484a320ecd12f133f90b2b30744c44e2e13f598396c67d2d2b291f253d2629d17aca6a1b4c15bc6c668cd4f8cd19b3522ea0c84a093ea78d66d3f98229c5f2268b86b44e0e5b26235ae61ee264720e44c8ecf4abfd762cc4fd46578a381adc519826795e30460a5caf23a46a8d6eff18a6096614f8e90346a8d6f1b9183e88bd05fac133c30606296874b88dc748ebf419f3f46e3a25ad18594b7c9f481a3546b7056a5b0b9a80bb07a093f8e881a125d4f93560c9c8e8ff56b3c2ea36423f4448b7839827d234305073983b32b454612c9a9fe4793e4716d26b2d8587d3f6821fe9ac9d3e5f1fe3fc734fb044b60e26b2d85b3d2a1b497216cf13eabc1c41d3eff21227e06859ff3522e849034266223cff9f90942cff4b99f4166aee6ea1)))))
(br 124
(br 85
(k 9 14 0x22d1729c950d1658478e3171a33524d761a28712760996791a2955acb48da2e459a62ec87b1d4245c8994e8b937285a31b1a7151a229cd189c3d8a1968511b34d0a3cc0487a4e1a5463cb449389ca8da243d9629da6815ac748d9a62ecc750909484539973d10f4d608bb4a8a91274565e0c193cd53989a84698515050e26b0f22f27454f34d14144cf58a2548f10e25aa76082974d93a051ed310f6995e246d34384b4bb2c4762690add6a6d09b91744e472743c4763687b4d8a097939ac5392f131214f49eb461ed36089294e17da31b13d939272266f091253465b0b44c44e124f49aa73132269153835cf49ac4c8768c3d8e21e639ac8d8c5a5a1e872964753914f3587c4c62a8d6e9d26e939414d4a0c4e1e425461131e696970de4d43c9bcff276083bc244aa430f65845cbc84cdc8592f24f21848874861e29c90a4f4189cd42970b438849174189adc2b7092130b9b890c4d0f49e8246c4ba2b2f49c8a88785d2e5a6f6390f2421cd4f3c92b3522a2a71387812e87170961424b4d4b7a5c4c25c7e4228c792436b0775192a93051404f24acd64f4122e9382f8e6779091f50d2a49c37c7d472d5dab45694228576628d331c89aed4e1213895ac721e89a4ebb8487335cc7146bb4e443d136384ac3d767168829e2a28e0245c579a7156bb144b81e58b4b57835c843cc056a68b2e4629c3b94e0a73cc9daec504aa42af8bb2c8494e28c7168b1d0229c3b94e22a84b4c939e40d3424bf2768a8daec532c254b5226d1939214b439d062ebb18a285164bd13538a342d1368b1d26314d107156c844e8d18d93584a7a29cb5909ac314d187a36314b54242847162c5c8487187b4696871422d48ac5d09628734e47168a8d6e8d)
(br 91
(k 9 14 0x13656c543468b13136629a2a30c54593633596af131405464551726d9a1464db35a31b15a6589d60856a2ecd3062a32cc113f4da7433e9618e8d33e42ad12383a1623f150fa56c2e820e2ad849a2177630d6479674b8bb365a9712e6389bb1c4eb06362bcc71831ba58c12bd1b06ba5a36c70babb90a2627f1b2523063646d8e2a468c6c346b68115b83b1d1a4e53f2128bd2d3b2d1a28b90745e42183170534ba73468fa42b46360bb0b84cdd46a107329d1a6089b3053a11b63a84c1142ad2744e936adcf4629a22849d60d2d0e1f48d0ad9f58ea102ea84ee46ca386956e82c746ab49d0fa4eb06422342357753274458bb688bb22e42c7053d4268c767229cd13066b1b8980e669a0ab4a909b3465a34636911229ea5c408bb4f93a4c54145d964d8cb2ec7326da28d66c3c548c54e90b08f65c851311e40b341ad0b12585a26cf419174251565d2d2e48c91d2c60c4c1f48f65c8444861478cb40b355e26c1f5a32d256918d1a5852da32d217099b9cc508438e620c6b6691742e972d68a049ba7e9ca969d519214b490921a58cd96a3d7611b211829d176136cd96d4c4d982a599a23643378780d1adce63b131012867226d828708996818e72a111d9bc058a274969f5824953926e9cc74a4a72a583ed253952ce6225772d68a8ca89398095a28a614d8468fa20d461f5372d68b3636b5)
(k 9 15 0x9d204a148c21d42c526e4093a50b0484a1660942204a3137270918ba40cb58248ca4a5a8166c6d6a12712f3d6099a9d1822d59b1b87acc2055e03eccc19a7d99c8d5e814ba1ecb09a8baaca55424b41746f998793352d93a3c23c8d3788f254a12ec6d6a284b5234468a12d48d4a8b522e8d66c6e1ebb12711a50c548da661f48b5488b53a1ca36288aa0450a5b1b21e9d6085351e950d14ac3c284a6a3d2b1b5d890849cdc8193c24979232564dcbc5dc9e8b152430f0b0c565e2052a314a10fa93a050e23c815184e54e689f4c525a9ca9aa108747893d35425b0ecbb2ec6d6ad30952758221337213292765d94385b1d5a13a52d2740a8c518bac10ad25652bb0a7d2e2a28d2752cbb838b30bea321e16c71461393a885a1cbaa360cdd4209547c1c4e8a72861229c40a547d8ab05a611a471ac4f8d3499f4658a151850c251d498a312a9f1969339cdc4dcd3498d34395308b25e661cca393cdc51d2c3088750b4cba22a612beaa861b0c849394b968879f9a70123a84b451a8f0ba2965d688d18e88b52e4248527050a1d4659d2e1225e261a32510e284bb2d85a7424ea33e89722693a8d1a24ea32cd9a19b3322a8390721e16a312b84a2a85a5c95c9e5a28d1f0a1848a383c841ce77279b8b31258388f09d9295196d4c3347dbed0483d364e2cc8f0baa124a8a9f50ea30d13e94247893c551326f0b4199697a58a714b93c2429e571569a056acf)))
(br 70
(br 160
(br 91
(k 9 13 0x22a4252d5aaecc712d6887329cab62915144d15cc3c0af55b144bb461e1155ca2d098193f43c42e5ac71969710b62836b155665abc24572628a4a0e515690f68a2e968704d956d13988aae53f4589b3452e11541c2c8b22aab578ad0d6a11429315a8b22a4589768aad8e25a4b4b21851e47c8f2eab487956c522a94a5a9aa843f45d96b45771305d65881a3c438baff1162eaada214e850674b88545b45722bc41ce642b1c428732bcbabb5088b2bc184e645b1c3b8e6bb0cf63a1c5da7e5791608f348e6bb1887f91ebb31cc24f56c841f495b5d0225a81112ab688ff2ac358ce37a04899137e92d8389b9033f81b448390915b83c866e2ac8a8cfa59075dcb6262163597c424d68925acf95b1d422163460f4b2ed3920f0908b1562a8c2e4971364fd8aa31025cabc4dc0e4632c7323c84ae45cabc425729b87865a04454c22bd02c50a340a242249796b456acd)
(br 103
(k 8 12 0xcd0de485fe1252a23c33bfcc751884cdcff66a841e4954b88f08f5192a9314689a426f05951a2625a6f9092aff5d85b1ecbb4d43ea5a28d426f119484f65dbfd8ead126808ce0f635b1c975386b1028f8486b459030cd3593665a5c9f8a781a2e462ec2150e19d2a66a2d4241d01243092424aab40929545a844588535a9da6b928e25ca39189534483a13374981660219b0151cc2165a26f09532ce62f889a567666a4d1e097809bc4f94f2312a335132890744da2935c88f1ac95172cd10b4a99a97116a707d1ad0bb38d74586b35d9aa34085196c5187d28d2a0e721568d10c239a551ebb32c5194b53a2dfeb5)
(k 9 15 0x1ff151ff2366ad4459463355ec510e5190111648536ff1677f8ff45c556ad3043e46810fa44bfd9a246611165792169bfd5a10f6699cba99a0de689acf2970a6af24287a062426b8a90366a2d72cb19a33526284ba3349512a62943151430739887b345194229aa9c3d9a8919a335422d4cd2864f150fa49d3b2850f49c1d1e0b58aa548a92e25cdecd11566ce44860e5d5c8689467ea7a34c5d9099a8906d19a515a921509a7150a14a94628643070d13352a1ac5d5ca5dfebb12e2444ba2a8b29c93a0644e2a2169789389c551622a5d53a858e0a2448933fd2e6912e91056e4256e265d57a857625ca191eaf212a6847a4c53bfe2a174933fc7fa9caf21f091267fa2d2ebb12e2470143c214d636c554e25c2064f4d45612d35c83ba5abb1768794d93814e967927a5d28e2aaf18e1e57643da6a717685a2648e1e52d2f0baa1226818aa2c17485988a18ac258a0d2ad139369120a492a5697e4e97c5417e4e4f4ad8aa5b233cc0408b1b4962ec568e0af93a2e53c549749844c85fe0f257b2c438d63cb4e46510691ad4e25d960891ada7156ba056a0f64bcb48e9a642e5a2d6074d25aa68ff4b8cb18aa391ce480a2623e8edd6064f57587a4222c87a3ad39c85f43cc72ee5a5d21e8982ec3d1712f135dbf5a2ab)))
(br 148
(k 9 18 0x1278a92ebb206a5972cf052d16b96788b28caf62c8c52c974552333e0683b4c1af155687e89f2ae2a791ad72628cb156c51524f956b94082eccf358d37eae448cd3a1ab467b5c69b152233454b2c9531662334d331c8999abb19a5db3d422b428d6e334cb57c8c28d6e25576a13e88aa0e89a84143156391552d135d8a5b1d9f1919f2319e83b4d4f4f2466291919a90c8d962331541c975d9a625a11e7b69b1c48a426683fe5aa32543fe5acd50aec4bc95335024bccd4895520ed3908c72ec4299a4aa2cd350ae59f330a5aad8a25c4baac4ce464f54b48556af6595356d4f25c99cdd192423f6322b4c52865aab5d825e5abb15e2c290942af8a8cb4bd2c336471b5bc5c40d6e2e4b72ed9e1729755856b1c4890733e42bb334c518e484ab5d8a3156bb5b8bb67a865a2ac4aaec6392167ab4989154fb1411690d0d2e2448148490a859eb969c2433451b3d7617681c8483a8d6e0ba2752f0329a2dd2f0955820e89a859ebb12eab0bb6789fa8c90a26bb8389dc1d134bade5a10367ae49f921152cd8d854a7e871459fa8c4db3606b79181dcd731e3631c870f6658bb3108f7fa5d238185d5349784aada6d1)
(br 142
(k 9 13 0x55b1445d0ab91569cad42ad8a34d7232d6b2f08b2ae1e63c4ca30b7628cf5c883b1491ae4a9538a7b3e322cead067a9cd6b90a791b16929115614ed35c93763869d3d4605d9761ea789851aecc724e81a66cf8ca846396e03e94f7163a8d420b729d7663a8d522072321f3d1572f62cc45ba6e12f375d8b567893aac40d562acbacb0b522d72cf978919a6b90cf19e29d56d3388cb35c4b99eb9286479aed342ad67b0126e33cab979271765bc6e7a40c2de471b0b72ae7b0f1fe34e06146b58da5b4d0d35cbf692096a8d765d0bb2dd46fd9882ae6e2ceb52de46ff069aae461cc6d25d6f0f069bfd6a16758e46ff55cbc1565d638c72ad6e91826cab4484dd6cab3692eb787c4c679565d8ab639079b9a62acb591907236a9c4c85a0f37237235ba8e72d11034c6365555756dfe21eb965844c6c1c45d87ae41a4508bb5b9bbfd762bc4dd7250aec5d98ea712e24ea1b4e2a29ccb91ad44985dcddfe32e4625d233895b48cbad1558878a19baec87a9c2b4c22b4d226c8f389124dcff65ad491a3621e5d94d0327e9c8be36d6c721c4d2d15b82edfead0d3285feb90aab4d72a716e5cb44458d14066e26e931a66591629cd7235c829ca3388bb32d5b557fad59f21)
(k 9 15 0x1211a6c501ff239ea424bc5d9643c7fc8d9aaf0cd40e4643d1912187c5cd14bae46685099aff24287ae5123448cae52ebb21e98a461b49710169b148c93187a26c72364c61e90a26bb5392709d1ce1e4b49d4b93d52d2157b2c0da57c851220290ae52e48662bb8b880d3440a5cc529a988ad4bb1c289423d8b94baee1209e3988b1cdfad31095190143d0969b143fc5364f0942d1343d121ff1b43cf6c70736287344cff3daec89a1e5d9093f5729768aac539095090929e6243c9768863a844490140e46c5084d2e2e2263640646d15192329c96c5c9fc2428e464bb4626424848cb236c598c3c5c98a68c8e7a25c56aed0929c50b4642242989214c61225da30f1218b90f1ff1b68c8d9ab719a44c9b212cd5085391984a74226d151976818bb40e12a15b896c652129c6b85dc85014792d63c255a12e808a781c8c29e064850b998a5a5d03226bb84c64909012852184b4d72cf))))
(br 142
(br 64
(k 8 13 0x2e450822e2a8769b1485a3612ed16b8c535c93a84a711627b01286371569ad4166a1638458974bd4ed35c84e5a2c712527a9ca9d8eb34e8fd214639ae454b3438fd10f15a0a2c49d2d43e9a43d6643d418ac5c34e4622cc725e9eb4e2a1949d59a9c22c9d4484eb4e46d162897a148aa0693a725d080cde3693b5c8195e10fadc84874bb2c6b89ec050f538b91272725e9ea42a714ed78ab4d6aab113628b915e44d16c52464f5669d55845a2eb92752e12e7d14e9d4845792e42c1a35b4561e6b2ad8f13035896d06167d6389ba249768a8d42454859968d984adc8457a1e8d91b25da31309d22cab87a068d90f40c87a5da21570f40d973d0fa8392e4fe061cd3927f038da8d6ab7)
(k 9 15 0x275965d89d5ca5c4bc7fa8d8ad30b9a087fa2ad31fe5caee4225d0768ad42744eb4d7212d808c728c63c4e822752d90a5c29e42d35686d484d108b27d729bc8c5994110a34d5b21345724866e9314625ca728e821965935e4268bfd6acf11354863c4d2156828e5ad11132aaa0c8516b905dd06265052d90ab48091790a752e43d1b12d4fc6d7fd042ed0f9b895c0d3f0973ea6ebb7fa372124226e9fc85fe13751a2636d15aadc659661375062e539172111669c05720a3969314587f31cbb28c8ba0822dfb4117651cb5a2890b3459a2a9628599352732153b1c22ca9988b380b153a12da195b2ce6b5114697c041bd4622ac722a96aee27412569b8bb8b94153c855a176972274110f4b88b34e2a1a6cb35e4659c84a692e48646d15aaac10ead6582b2a94383dbfd46d362840cba42a84a35d972242ad146a91134855a4e91368a5c24b0b46d0363903688ada56c70c281aec5dc5cd19088da4d0b2ec8b8c7a088dc3da35b4662626e63c942ee5a46d219bc5c4d5765c98e90d0546a15b9212cc6387fd0490c0cc71034e98ea35b91348576a11331fe63d052e176ff2749ba82c7508908accad46c769ab43792f15b2169ae59e18e5dab459a7459869c055a4e8c7508c724644b14518c78988aab6c72ee42ad079879465d9a6b9a09bc13754c6d2743d8a659194b54128496c4c56c857717090a02c72ed5a262a0a24b36289ca4323454b35ca2c918f62467b548899cc8b0c77e9e5124eb455675))
(k 9 15 0x12d598a0ab4989a29d658345fe955da5c598fd1fb374b44244ba6f1796d65215da8462868a5576d307d45c9d196a90c2ad19ad14b92d52cd10bb4fc8456e5a8cc4c638b21f552a350adc7e95a31412f4b28ab4fd3c828ab5a60bb89ab463976a196857bf459a7438ab44558ea192835ce2ad31448ca0c555ab9458938a12a65a2a5fac512e1724ba555ecb1424a8c596850a55fa4b51525d5abb8b83694d969faa113165a742432d38863c54b350ab6121b4952629d68aac19a33572976584b51965a5c49c25d172ecb59aa15988ab15a610993a2a4289d81881d052513e518f642c2428d03a0c8d9aa114e4a99a21245b35423f5091faa72849569ae59e1965c92d2a4b9668b34ea5c15e4b9f61627e42246a5a741ad0b6392f2d8980bb4d20eaaab72d3ec2d46a15b8cb2cca10a72e8da7e8a70f636c24fd69ae47e88497484bf57225da2951a29188cb1d669d2164b43d93f235388b2be2e2bd0b44c1b69a2ec54fda086d275a2c5558d318a43d2366abc48d9a21ecd4bae48792e6b868a74c52544aa8da6c124e24f0945d2e4051b40e463049d8c81e52ac1314b18792864a8490b46e2ecd87acc3049d21e858b9a0b352e2149d28285a8d42b70b34e829e5a7e897a9d3ac12823f52a66ae52e2146d4b481a128596e9d21242d0342566cd5081ae0684a9c29cba3691f7eae5a6cf12da68c7508424d114e85a697425c97a9da66d0d3689174250afd5c8849a2c748c424939ec84cbd0b63acd3a2853d142a09b440d394bc9f91a74979171a30ba593989cb58a29c4d89ed5513539b4c512d4662e2272d4654e32cb384884d544f91f3165e85cb5a29d60aae6a81))))))))
(br 126
(br 100
(br 98
(k 9 14 0x5bbfc5b82ba45670908b5b8d3202a0c6d09558a553b5c2ddfe2ccf984869a3684aaca76b840a1e849cca0c9d5e0f6915288daec2456629ccb2cc48aed4b0916e11248a9576ff13a46d4e2362162ed355b5cd73d02ae8249e4649df6af15e529f2d38b9273e61229cab212b3212a09027c9cc244da409417cc9c12230d854159aa63629c252a0a4b1b6b86d24af984aac879167cadc2464e84916b3a5887916b729ca0840c6dae84aac50484a4f3f3687d50493bed12244f6af165849392832757acc48a22a510f45d275794a13b1749e12f99ea1c4587b8d844c6c524a98da2d560877cc2484b5c7c894a854aa769848c9c3f917095988da94ff045922a7a7a7a3b966285f3095dcbc459f2282f9151445419fa2d5646c222a0a4af98d9cc8d9115051246df28b5b88f2ac10a93a44a933c6ca28852a6368b59911091cf527489395093949ca988d943ee7e29489558fb3d88f59d4c9ca4e2cd5341109506569292554a4e4ac7b1128b116ab9cbe55e102af082910f61568b2454ea5142204a15794af90ce3e62e1f327157175794124af95ba257713)
(br 146
(k 9 16 0x9d0f94eb5c3e5222133580a94404f94e840613353e55a26b015284b9f259c2425d9649ca731d66a512e2b5664054a7cb5e96791019a952156a17c86badc6b942ab1428c8999eacd0a35d09135848cf25daf510599ee12a1116579274266a54c054107328612f956859956a126b010b32ad42f952a1c2cc39aee022ec2858e67c664e1a7170a8a958e52d2767c65ae2ecbd232b3204710bb4b82c8babb0ba35976c75286b599f2a118e5d96614ac714abb136cf2cd7b0184cbc1f28f19e9b548792a55e31cbb2a6af25d022eccf19ed70ab44acd222453a2cc59a254a12eb31164bb5c4b9f2c7568a533cb30ab59cd446d9e59af422caf0cf53b1c4d58e97568bb2a6af15e59a457a710894e83995e712257a81a885d9562ec44c6d6691025d66910fb2cd22af44af435d164b98eada08638ad6b9573f18f2317663a322a55ab30c7978d72ad2f9aa945d8bb63a5e13a52d84c76b8ad296a555be5431310950884be53a48c54acc4db3c8988584be4fa04b916135d097898ab166659fc9731e12f9568679965798f5d0af94aa44787f2ecd329e362843dab58ef952ac40fa9322e4623c734b94128258c8c2b96240a5d360ae40a840f66550a957625c8b0fe7b12e15d2f2c6462ecb152a858e11b7dabc5055e56a5c50a02a56b8a5152b70bb898b1848b10bda2adc39b5e369b0c7898c7266639ce122a45b9ae738dab59e2444b922286529a8195231bb295c47891252a12b881a6c974098e80cbc87a3658501938a5c6dae54501639ec15ca61234dcfa574d95ab10a793681136a93e885509352044790abd44831d1b9aa144556891204bd102a908b4083dd9552a132d0566cd)
(br 128
(k 8 13 0x5396e8d166852368b91a2ccab42b5c5d96646c59c5e1229642c6daea515e4f48d055c6e7a856b8579671749e1248d171af1b2e29ac9c5398e35d5624ec759d2d4a7913a0fb93a973556849e13352ca48d2724f099aab45b95e8d3289384de4f3584ab4599176bd2cea0b39eb5c5596709428cb19657cf493a4648c84c9c919277dc6e7a26693c64a7c6c59c26967b52a1c14e7dd1636464a7859bee7a8b8a4a9cfb8cc9d4a2f48da9c8dab449d4a508871cd5ac717a42846932651649b2854abb10a2acc752ace1222c424852963297059a14a7a9632c70652954e4d884a1566274a2a14a555c6daf2f15e10b65126455685797663bed4a166a58b8a515a50d0612cd)
(br 140
(k 9 13 0x8d60ab44e91a2bcb33e84690e45b1cada46af56c4c34ccf29cb33e95ab10fa848b3305ae2f47d0c193c26261827d19e425829d1828d438296c156860adcaf46a1c15e53c9d825994129d9e2bc7da82c791c4e8a65050a356e5596622c849ae9719e22c976bd24a9568ad33cbb212b30c1398a92ac4bacecad79788d15e4bab47dab75304b95e935e8cf2cd534125e1664e5f6a9888af25cbb15e8daa6835512e25d769188b25c48af56607d54c6c9715259aed9f65898a10cf4d9667d1090fe699164bbfebaad589d45596635cb31665d9784badc50aacad1ae84acd0e2ecc70a163c8c48e823d88d98f6597ace261f451646ad32c06d639f6261b612b358a1429c22576ff236d78888d35d8232d3d0fa2ccc72c9522b48db5c2be22609667a7b43895d2495857c44c193d1431e122ce9e2ee2f2d1226085d95e591666d88cf6261662ccbd44a440d6bb2c82ed44daa10976b8591b5a61f43ea9d8e14e735d83fda622c35a9d8e5d8970d6c76b9f6cac19786795e8f1263d91629e7dced66c71a622cd3276c7538c7598ecb0853966a24789487d22ea26d63a84659a64783d966575166d63ab562a5)
(br 86
(k 9 14 0x19e730e69387c9ce2355149a2896c46aaff282183458b95584b5c8888da2ec1a4a946b88bb054a46eab2f039a4e7b848d70739a9f309428559278792735e36c10af4687db5c2186d3fb1c63a9cf631df31152cf45250f0c1a4c5cea21e2362f49182f95294943c7fa1460d149783d9b582a59490f46caf1f2a092f5091729d832708b2249bc0c85182679ce36d79a89acf5612aaa128a49eaa0fa2ca967ac1849450b2a523649d2d7fd5463a1ea591b48ce635d0a082328d7368af2c9ec6b95e48d8ef952cf62287039b1ea230457a962e2a545a088b10645b1c5788322d8f4f28a3e67a0752358ec114193b3cf9aa9ce1212e4598ea51232c839abc975e87312f2354d1496a4e52ca915f2718893abc4b50645b1e9e2ac3ed0ec7918c74ad2d2823a94167c9ce75518e22cc7a589746c7db1d0a22caf25c3ee46c752cf62210e5b8539134b6ba2c282ab6b8a0aae46971f62752eaf0a0b5d123ed0e23c849f687598849f68741842d1c52a9d16c70f947909508c13e453a4e976b9271f71b6785593da5ab667d041576faac249199efb639ce6b132529e8ff1a663a3612e451b64f09aa81145988bfd1308b09a2822e972c8b334c45b1cdb290fe25d9e659a62475f0a73d966459b58f3d52ac40cf93a366d3e6aa2967a08b6399e525666106b9ed4aa116e6788b63ac6521aea119e15c875996e4585095d5f1b1666787b50a3c7c96e0fb49c6d9e7311346ea223e824bc5750b1e6acd)
(k 8 12 0x16e579136ba74888a5a4e919a994066c6e8288a6c50636d75b848b5d561568da45668525e3d9f221e899ae53a2f3522ef9a887d9ae1775f52e27350c748e9e176af8bbe622a511746d0a4a4a7c6d17528bb26a8513b49d4f8da2ea59787da1448cd414f3ed8e5d9966aa589889a36b321e8ba9412e3d9345529576504571ed67356683ec6c14f35504aa065639f3393ec4c1958e2ec8dace6acd0d7668cd8d92b4b4329362099b3589c26aaa1))))))
(br 105
(br 88
(br 92
(k 9 15 0x8b3449c9765f0be235165798e7b08b53b3c88ae24b99e46c45c466217e32465025e8a324c51849c458e439ec47e328ba22464afab71191a5da23441b4d146cf4498c718e53d9ca1918fb4bc66ca2463461f314241b69a4bc49cecff4b833a1c24da2c717768a5c36a9e4719131a7a324cd4f29e5f1d1a24751f2386d2baa708712e5fa2a76d191c46aa8511ba6891c3c2be464bc5e721ec87842a4e374d23759988578da8d256184eea194824d168b9f72919e4b83baec97ba84b8671de8f733687d57d3632951362143ea4c87a3a8c91942a2d8e4451d46426d3b8cccc8cbec8e9ff1713d4648e254bb094b82ca4c4293db1885a79ac4f6c61b4a19d9294769e1f425d8d3b10236d3e328b0ce9b5388ed3c14e53611373121e8da4645e664455936cf40be7d51c650ea5053a2f1f9ea5650c6390efb11615a8d11695a7d865213d40a341f69a5088725c3eabd1a952f67222c7d3fc4ad2fa6a534f8c88d222852b27d19623a87529645394a22c876589b21caca9e9e6d057d3d0eaca547daf66315)
(k 9 14 0x7f95e4993acb17a0939ba8ebd92a6c45446a943cc9422d4b19638f9454a520619d4b194953614a8abfc4552652b1c24d8f25659f47d91522ebb31d5e22f290551f62b417f8559ff171831b8487cc2463d064a1766724c515614691b08d43c5682ff1fe9d0f63b909a18872bd26ab08d5051b7f82d9968da571557a12c7988a71f4fb2bcb885db0497a0c249d15e4c612ab08b25c98a9a6d5291557b1c4c68224d16116c73e8a2a83238bbfe329529e8c9364652528298c548c8c798a555e18e958495523285155468fb152368aa621f632957f87f26c40c640c3197fb2c24e6229b319589721c3ea4c97a6e25e764ecffa5a8e8b8cb1d4aa108886d8ca2d8e24667c9448c5db3e6e5392e9b08b63a963a11baab04495f63eb3c28c8b25d8ea58491f50445e6f2922a8891d84d541b50a4aa2a4a436c454b3d093458a548e2e0aebb136cf31cfb197fab428b034e83e942c73a89d1f44ec944ea547c88121c5dcdcaaa5cea1269d92c75361769b12e8110eab10e4bb1e120eb1d0fa31d1f0db194a91b47c4fc450b3110a1d495214ee4750e21c8b12a9363c8c4de3a919114e63e56e3220d552336521d0a45d194aa5dfed1))
(br 81
(k 9 16 0x84a84ff07717d42255a2d71154cabc2351d445ae3fd9ead1120c257cc52a1f71156a942755e4c868c7484a2e224a59dd32ff212af23a272898888f9dc88b4488a25322232b127177cb5d5619488d2c114a288c542bb594b6626152b144c85911563a5421cc78ab154a4dcc72ac45d4a43d2c9b9566386284756a9455a1e96610ab2949b95a662ae2e978488d26435a548891f5251a1ec8b1f51f52ab4889560ec6b5286b22a1ae96774cb14254464fa8725d4a255329b7f845ab4953149d0d14aa0410132cd4951fec58b93518a256524c4a134425a566b4b8d889344c588a6422ef94c52a09e30c6d110cb1562894d242f8fe65116c7568ad0512069a7d8ca95aec11a24250a4248b3462225c853163a05f7dca44be9217c8710e4590230b5e531714960c5442a2e94c2410f4b8d8a7cbd294d62b3108f9ed533cc44a8a221366b86563d3e631d099a3b310f23eb048ec448a3052a21c45e8b110868f8d74d475031952ae445c976898a0ab9ba5e1218240c641fe6e4795663cc44b89755937478fb63ab41866e8b93163b154a46c41c6455ab44454a8a8c71de62c57f8951c49918b390c77d933155793722a48d150d18fce6b2770963451e409fe974d93122e7b26268cbc478de4b89b3dd9c3d94a31d0a3fc9b4bd4423a779b9334bc9bc752e6386b3ec7b8b97d72bd)
(br 74
(br 94
(k 8 14 0x45c970e69f26e8baac496121f74d45e3225cc798a94465174b88dc251755ae48b91784a6220e32ff16f13f018d8971fe9f2ae2a1cc35aae2ed7091a7da248e823e54148ca0a6315a191b1092323dced2eb912eaf236d78083dc64f917237a6caf08d94c9b3991e47dfe9f33884a5c7f9ae9f046cd602a0abe2f6713e232bb0bb7fa7c32919133317f9729b338a522a8cae5093fd2e2e44bc258e8b91b28292c55176bcbc979f234468cb5251729b98f318789f04da7e6e6709bada667731c07b68a82ab2beb650525b7a66d78d89f15e14cd126d3e6713e13f31579727f9dc688af2e602972660614dcc64a0973daac9f68b5e3e26c7f972579dc2055e5c9fe971727f8fb57b1c55a3646cb99993323741379337db5e2a315013fc1ed2eb9141628530a6bb8f9f6af13a398fb5796f1253c93caf55b5e2f59)
(k 9 13 0xbb30492a325098aab18209ec5dfe455aeab628971fe6b9ec3dc247db3d7242484aac34450a7e12bb2bc7d887b44978f70955ae66a810d15c88bae602344c12ec7d9a2b92be620d73992eb92ec5db06121aead21245dfebb2acafa09091833d183312e6528d0d75695e1fe225aeab628af4542bc3dbfcce53cc4cf5d89f3fc9b26a948874d6122821ce6b1b6ba9d829908722a2569edbe2ed75589935d8213e558a7878aca9e364f62f095d84251755b155ef911721e7a1847c98aa70975c9f3172522e4c7117a1aee7b09b08a745cfb17657d363212ead1f209f9bd865abb12d94b145dc652214b17692cbe9e1732f95ca44958af908b29e767f87b4be9b195088b1ec43e521432995b1421c8d27e527cd8487a2e10e7b27c9aa528d84894a6f0f08732937399af177ccf47d863cb5171c83ed3e834087dcec8bbfe53196086b98e5389943c542ee5e9321e2ee369e89b4acb926ebb9799c4665e1828d27c8da335322a8da332f43ca48f94b40c234a13387353aee361a45398e8d1769f87819cc2b9030a7c69338f6bb306334d26e40ca9c7c609765597263cbe2a0f6c727e1e0a6a72e4558f630b1c4d93ec126ebb8dd646290f5dbe662a5))
(br 67
(k 9 16 0x52b5c6bb4468a8407d2862e9d13d46666a565abc6b868bfc2ab095088bc25a28d558a725ed72224dd1b31eb235e327d1364ed093289b1966216632a152b04459f629f1b0849ae523e4d78db05320818aa2440cf55e1fe6ba04505022628968c4426ea5c5dae2968921612f9097a75a31d55865059968f222ef932d2c1cd1b5389d31c8118e4090446e128ea628a996b229e974f11b45481aca22185117ca24494fb39853ca69618494d2e2e27e1e3041b5832984a2a2123ed17a5cb6222463062e6522e8a9e5f33d52b1427b174250211d8ba058a26c88a759e4f42167a224cb0929c45dae8b22e8e91d32b442468b5385140536cf4689b1179ba1f3d1ae449362673d358fb191339e89aa52c12521174f3ed33accc435c44ca509111b6327b2921f662888c10d653c467a8d08acc5365b54906d8d8c51b62b31a788da128bda5239e81f583491ae6d07da6a06332f13329e62292a11373108b1166198d669e8cc754ab9)
(br 151
(k 9 14 0x112d71ae3fc8eb5d5667ab44495a22cab50a946889aa355a29c5151b539194d9f49da9e456628ca844d66ead52b0446cfb3054e145398c7459f61cc938da9d4a0e6a70e70923aff23a8a9153e4e644b5d56c5119448d704f25c896baada21aeab628295156ba7c7da5c7f941345aeab56af4558c540820493a2a2b2909b0d14b94eab98cd51a1bc6733c42526c715d8f89b67a664e823cc48ca85269714219e62117464c68b26d82a752852a4c4ee32689197da5c4b8978b89768aad7ab90c16288e8c5848977fa657614e8d5c87fb4450b1c84b0445ca726ad146ae4449267f9722248113ad16bb15560ff688c511984a24479124bb45aeab1094947f8976bb45569b06b9fed14b828ab2974d89745c4bb4556b95e860a6c8f091a6c539af19609f435d7a63a248b94f5392e2ed371fe9729d824251953d8ea1094a133d26d1960942142226be36cc429e473d0dab1c672a1431755ae48b88945d76479ae4254f638732c639a473d09363a364ed3d4ec5529ac688a5508a1345ae29c4654e53c4592f1950a95822945289ba964aa11fed15d82ae62891fe112ab6bb457a27ca717aab09baed3e31d56ff131448a1182995385ecc444d049cb4556d70195766735ca79884c4ca8b609514c529262f950a958a11aa71a22050a62aac4b8d11a2d725d56bd12946542232976088f25c8ca3a2c88d23cdaa798a95725d)
(k 9 14 0xc10f96bb1532a709aa9d1ab91824e88121e35e2e5384bcd5a28d5c8990f94cc24b913a4293240b5d8aab0409f4895d9822ac2ee2e639ae7b11732be58a25c1b4818c9ec4250218e4bc25821b6228d5ca941aef9628d73048488bbe5aec5558a0a22445ae84a355a25cad1f2c55785598a81053c54858891b1a2345fe4c612ab9aa3572224c726235d56c5065c5d2eb918a608975c8c731445d334bae48a2e53a7b1114492915f1156853a0422cd6c10db115ca344495a4dd829f18e60891c3d174558af9528ab3140e6d14f8c555af467834b053e1a24dd3556b0468b1cc55589891aab16f4cda29f5ebfc538c14f8c71f2c55583fd063da7c51d0995909346625044891f4792aad7ad71425e84b94e7d1194f9f2a16089713ec131c2f4cb4b91a07f8bb05114fcdd5a1fe639176baaca762a944091b4551a11145d3a975e8679f62232b849199997751435bfe2e9711146a9d4a18a8106b4b94ea5097688978baf446e126886b35e2e35d4e8d55ae69679))))))
(br 85
(br 107
(br 99
(k 9 15 0x3493146c448c8d131622464a12b44e95ad18ea2a23492af453a9515a58968956898a2d8d1a6a6f119ecac4e94a0895ed1ca514a316133d3c89f8759886fb3d042be8315282506b3094a884a334751c9c4490e5052a4548912a6f1ec4d5297da8287ad880a74a514ac5212445017d8a9a0a54848bd292a52a5f6890a94491ad13586b25aa0a543d91ab2879a0d2d4f1b12d689010816295a59901525352f4812a51341096cd54144b4636224a1314ad8a8b31cc970bd2847cb464f2d17a4a95a62d0612204539a28aa3444a12929554951553af4538a192a96332f0c5888c5389422df1184a4a25c4d51a2258b1d27f116882954e68c451d8c898af44fcae224ad15ad1348a13453146cd452a7e98c45f60f92ba840ee2fd544399542265a28d112bd0414b966448518734ca249768a544ca2a345f21746b28654d1c35d6c93a569fa4d12c511a429152cc973a8d23e4e656ca1d1ca744ab68313)
(k 9 15 0x2342050a4a8d13ed1ab9222969117d88aa04a9a0b144692242853d2d4d254f61354c5f656e831318a7926aa6a62a0a551226afb25f418aaf445cd13ed095c8b9254d125e51d418992d22684d04834acc415a4ad06363ed413cc54448a0c952a569a2f95e91150488d3410363a0c548491544509a0be58b270a75c91d504a0c448e94140a234d2224bd57a0c54a56288e8878891d295119688aa9529445f622a88a274722693a0b148fa3a44c937dae67e8b047d5b253ec49d5b09658a711a4ab444467efb1021272752d1b095c897a272d20268a749794950627092be24b099782261268a825b89cfc2b4f2282689aca78c9413444b682a78984a97292a324b5a2809ac8ca4aa784d2d7a9714a455722948162893c251718a65d0445d262226d23688a2438c54aefb4a87d9c4127317da247da544557a4443292a1948946cd5f6b922225b117d8a12544ad27a385b1cc8b49a2682c589abc7c84f5151223ad12228ea147da229511d4662e1114a97df6a55c8954c484a6e2de892a682225a31d1f60ea6111669a08fb1128b5489524e194fb24f412ea25a31108dd05a21dc9fbfd11344f613d2fd0424f09476834922e8d93f88827cfe3ad144a6445925969117da942dc9384a2249c89a2eb72562126b93c44455139f8993464e93a0be58aa3))
(br 99
(br 82
(k 8 12 0x6b9ebec445f60d72f80a9c8eacc3e51d35835cf61221298a4f3d7d879223132273113144626fb53884a1c4950e3e67a4065f2712f3e430c7662476231359a2484a4a8c88490944df68d0a9a8f137dc662254d2f0c26b9884c8a635cc4929597dc9c97a369391b49df696a330980a549b9274452a29d098990e21c8b0c27f59880a54a321cac98327223137dab41850e1852a4c4c14c87dc45122b44c90e7711d8892542662892892326e1be2699043c8e635d0f94752f9bc2488becca25e25f3191d6498d3484a1f2910f98a4a84be440e621cca8a9b2380c74f247469226fb113acc946091110ec19384a9a4895dc265ac5098be69652491be4a8a1e96a331d8991920298a5a8ca9c4663a46627250ca958ad2ee5a5254d8cc265ea1)
(k 9 14 0x4f555194aa91332a84bd12e7c92f49d462229abec7ca8626ad12922697be54222697a6ec122293a5e9bbe532475112f497a4e8792f9bbe512c526a4ad532234321f5b4b9414a493a1f352a711989274be9a950954c8955e8629e48b306ba11622d1aa11314651550a5444cea4688aad22a4ae222af138eb16822543065711091d8d2a628a0cc51b1316391c75a212b4327b2b2332f8485ea9c98a24a086b8c8a7213194b54198a544a84a89522d0686ad25e0999acc62635891d0d5a2268dd04a6c652ad11310f351539a2968890ea95045256620f25f305a24f49544a6682c534bfc4a8f95098a2c462942f99289506f50ab47c844a067a56b16821422b4a1a0a344fd5a4fd8b1114248d5a48d2ab17d9112c4f928230460d14ca8d1f29a8144af237dab42366a3ec6b8885da0a5491a5a59e8248c49d05f2c568850898c458b4106b4c4c5a08c118b318888d0d6958cb45fe2240ca9d9286521516a102a6832544b1462889d6d422864a28516ad087a32aaa74d6504a09d4ad8be449f265508a313a5f0655093af92467b0f65453950454a730f4dcba51a258ad18e838d54359948c9a24d4f932a8427a6593844c9da21f26550a741d48d2c5f6234b13e542ad102075aaa5b5350622222d12851a58a542263a15368a24958892743c49d6f44997377cb1612870fb4e91511daaa62992264d662fb0cb091294d5f69d508a0af4a0ac4455628b141508498bf5598a6424eb1368a0dbd130924621d6f2bbed2a23a7ca249d17a9510f44ce62862a8b10f398f9284a0a2488a829593c244a9022557a44c224ae9588bed8aaf))
(br 93
(br 137
(k 9 15 0x2f498a942251ad10a9428773451ab9132429414b4a0add12c5068d5cee1cca5538969752e9524a9ca621a3318888d9a860ab4d112a3062eff969611dc5794e2f8ee953144c51a5e92a17a40add8a8908d6089548b46824bd4117a4acc43ed6228495a0c545eb042565a97a963215a6294a892bca09f22b54a608a0a54d1ab9dc62adc17a8939972235194b54aa717d8c295122c496d849e913414652a4b43048996c7c6094afb5691d2125384ba05f7355c8b92f4952129709550522f90895e8f95051a1dc912e4ad9ab05a223a7ca0496b048e9f2d105396e734c92a2bc57add134162914a09a23e62e3b93125e5a284c523c5c9dd3114193be44a9729784862c5c2e51a7715a5ca5d82132a114244b1484a2e22532955796c9aa227c8f93062e2445ca3c5098a4aabcae0f94aabc22cd146ae4ee2f44697a6d2b3150994455a4697a2357289304f9538c121260a44af0b14250a3049ac248b46ae52e71)
(k 9 15 0xfb44a9429a4766e7752a8429dfe26e7729d4ac5236608a5206127dae45e8a77f972d11fe848a598909929720eea517b093fd8a17a9110940ae453bfc44a96324d44d64ebd2e4ff688849fed1088c3d1ab911202f9748a91682997f972c515129d095c8969028962a967a6b0974dda2182505f2d1938628ad4bcbc2245095a62b066f1b1193e51e1cd4262c5c1dd423e55a2f49f1427762c9e122044bab44ca2e5bb15fe3ec3b9320a2969dd12c5528d112e853148492ea55ca8c8c9a24752711e47d374bbfd5a1173ee2a8d08b4b909233173ba1572b10a78a9f23e6364448b94e68be65a26efb25ca70c28b92f7d92e29a8cc6c39963534d72d53c9d4a445193ec8cc5c29a9a9dda21de2f1b08d294ee4ba2d7214aa714a7725e1a280a7b4b8ba1e97094912778787727e6e2332f2870f4b97c8b91b17a4494a7cc3cee45d2f43d4e730ea4f8bd2c4ee50ca1d34f64454d448b94b81a281564e7434f5f252c9e122123469a8ac9c8ac5c689099b8694562e9f08dcc65a49e32a71178493196a5dfe14c7751d091f6494a2becef1f46c588a0d0c294b1a194e1208b412329ed35f62253d4cc9c28296d84a61f696a83593ba321cc7118a7d9dc8a9f28f9ec5d5e95))
(br 101
(k 8 15 0x235a2b90be1dce6294409cd2f09097489475c89752c9c344feff13a2e58a424d11fead888af2e457bec49e6ad1469092bdf240cb71473e512af1f656972975289d18aff13a9110a3451ab91272dce6212b94ba94d73d25a8493a3ec49c254a0d70911ad16082853a1d55a4751162c24acbec44582d13f8fb4c51d424528424fb23ad13aab4a5acc9c8ba62938b31ac5694b2784d2d2e2944265aa09f6c509fa4efb4e94a204f92958b3d5785693a2471f4754b250ad276228eb46068713a296121f715294ee1dc2e4a53bc9c938e70987852c94d18193f088b4573310b9295f623f1168c9c52e5621e2e2867326e1e93c252e23e5058a29c5c25e1e8ba4f090ae445190914c54a88cf63efb57a544d91e3b813d0ed181909212a1092c9e12ad13721e3a849fe4944ecc64ed13f82a662fb27445df236a555eb1)
(k 9 15 0x1032128984662689162ad939fc43c56d2e121014665e4aa243cab64e10f2d925a5a244469719246ad89a5c12f9391722f1989a24ad3fa9415a9288984c4c56ac4fe4252e9b015d1256a5e2625c9a97a2f4b1569fe4e1171326a58844a5ceb094383ecad162bd939fc870895ea5d36c115a46df2112f9848ad8e909475160654386153a2cb08612067a21c88c9d121855a7f52b1423243a160623ac508732a94b145824efb45cf221612bd4bae45c8976888494e45c6c474f991a82af62889284a99f2c511b53860a5e2e235a229c4d51ad198ae4315162252e344a1314e611ad1222a090f7cb150f0908ba35a2628c523462d04f2282c53449735bfe961095ca342128d5ca9446e1225dfea28973e55ad12a67c97210e8b0a53e61e73849417f8f91f2a52055ec59e8409164257ab92828e8529131da48a550498a831d228a52bd097c8855eb1484891122b95e98ad151941224a09f2a110e4b91645d1ab914e599252630f24a849669713147e4aaf4495a42572bd157a091d3e5418791127f1d21ef9505162244990abd5188945c224e7090f9505128b57b144c51f22a1e2351620ca11ad4519448af54627e93052ceb79469ac87c7d2e28c8b62b4626b7)))))
(br 125
(br 88
(k 9 14 0x2b449d173f94e4649b4ba544652e4daf4518811e52eb90a18d9721e51e3f8b94bb345993646d11454a50853e9a3093345291ab945931334569a30911e2954b4ec4c88a3219b3f22e2ab94bb3c424cd09da3ab3274784aa4b37334205298488f66c9cfe1259bc2447b34454ae8b93f43ae516182952322864a8112a4654a8f1522964e9d0958aae55ecb0952e55e2b4fe45c57c9ccf4782052ac121289b3c8984d95e8f9899b15294ee172578af3ba54a0937250813facc237274c5362055e46d9a53493ca57315232578fe3ba954226c4aabc5652b091a22bd2a424af88a3c11657ce62684a0411a712628b8a88b4250ab94baec14268d950a92959117414a845a54aca46ad8a88cd1c4c525a3d043cd6459525a088b53a2b233e8951a21065dd1c68d652a59467d664a7d8488d0facb1318aa84454b64551641a555e4a44c6ab1116f8889dc8ecb1927234662236521ec7d8ca540af46d3e524fcaf9c95944663155c8ad091c4e7248e62d1262851093fc944ad422868219645d1e63156689ea628d0cb989720db3d4955a7907d9e8950a3a69f66222c534fa7925e771904ae9b3b8c8cb989312333b116599b4af94a854ac7)
(br 94
(k 9 15 0x27c489722b32726e3614f27978576699ca093e4bd4ea3089a0453a2e798a89509f4ad64b2a8313939411ec4a95d9aaf079254ae4f90215c9f0812bc4d5e12a574d8404ae890a092b2524a8ac04ae816683c9354095c8091398a128ccbc3ca7d729719a4d8cd19a9b9b88987197994a89e54e2cca7334ce1199da543049d4aa6c52e228a94b4be32b912597c242e62a84b341ed72262b94e8b926a9da5c4d2ecf0953353625e1e6b29f2628a84492b4560a9c3c96f4a87953840a6a888cf306b295335371b399350ad97c944797315052ae65f1919f1108f2e6f24bd651a3354ec4d2e26c4ce2a8b8838dd6422488902730a78c98a5c9125d3d93149c2bcfd2713047903159984095d36225012e4f622e1c62ab949b355ed7098c6d3606598c6d4a26c3298aa514e5d8488f1153051b37915305024bc8d98a6c204caa511999a4e49d259b8ad166529948d8dc254626e8d81de366598a6c4053132a944c5412363624b59a2abc1dea6304b30cea597901466825343995ec14688f2052f094a853a24931bc57a344b96646a5e1dc97a9a04568ca4689512288ab4b610257599254c488a8f1938a3c47840d052f15d4e33ca53b85062a59c9c529414bd12a73788f12a7729d1b1b89865045503412128dcbd370111a0ce4bcbd66890a09948d988652628d12640d0602951094bb459abb0a3a9e325291912f115c8af14e24a8aa2259e36a76b89d13a975c83ca9c97529ec25d4abb4a8a7294112a76b95e8389847a9441abd9a4acaca8f270f65689562a94408ad468a73dabc378f698a02cd26a989478c898c8c66cad193dae546c7)
(br 82
(br 99
(k 8 12 0x1114551935a5c33cca22298994feb312ebb15a8099e404de4453d4d451cc4ca2264aaec1f92e37a8e5a0d6a327a1f4b998a2cf212b4c53ba592d898af9ec449e9464ad36326914646d66147272a65a1663069a9528e3230443cfa4452a21d5b2d14d93a46254879dc652e2c298acc8708780cd429c7f2cd2a51d4643c44ca5850f425190a7599733121e8cb0448d1ba6a6b010ca2bd125c8b34a88756c44f27b22a4f61227b1b43e621f460cf4409422bca360a563211350d248da27319a9312e4a10a1304af8ca54ad948cb29c39a24b90ee4494d15e43d16322ecaf9ea545387357ab6228d)
(k 9 14 0x80a051b0af4091580821d431b1464fc56521466588b144f9364595e262452964a947291174454737328c50a33ea9b194087b27c9b13ea325d3ac111327e466967b4b8792371321c456669f45888919237113da2a7910e405114c5192f99546b913a4089d1027f22ca337894a04a6c04f258421d02b0ca428cf711328a123c6283da241fe5e3dd36024d542812626566acc2b35729c6b9fd3622ad70caa70ca46a5516232d726cad08c9ce9a9ba552e084ccd369721226c658d8978c842a9c973c83299d0e4051110f194aa2d72066d5ccf1b59b3c27d2a6690f23ce60ee6b9e4399116ba549fa1c9bb35162053d2324de7a95149088d2d0f613294d254878cae49b873305114a93766899a4f0943ab52e2249d16749d19065acc566654c206234515a4495332d663e87111399114651a4f821ce71fa98a6a32692349f94a54404a147902cd57b2c8c8892b4a7398a311262c4ccd408a75c84fa54206d224e97d3632b94b9294644266e5ca362048cae4338ee49d3153c6e9a4c4256328dc9c92c26532f5089526b13202cd135b0935809174d6c6252c1405319b9a42e6928ca0210946eb301237319b84d5299899ca759cbcca2e4508a6c6e6280a3219440a267a6b0a1a4a622e6231328c2e53780a522bd3788898a2a732022be328112eb9a6a54286920a1256374d9889512a8180b351abb))
(k 9 15 0x15a1669557b2c2555e6bb046288ca852abb0955d829e912be3295608a117657a9b195c850abc8ab5d8a254b312abb2e66a8126a8a85d12a254b98aa058212a4d4958aae44aabd964d48495e5c974a30c184840b055e5ca55768d1725798a2b44a95b0f22a4ed2a16f4ba561eb916f47d2aaf65862972a3137608af4ba557618a31462a8c8a846cf537b7a55831b6bc441194aae42559a5d91b07ba8c4c80cbc80a54cd5ccd50212e8d894a6b0963ab4213358999abb23e405318a88b33636296972ecc78988dc652f25652b94682052ac1063c4d3ab32ec31e2646cd717616596a1d8f133aab43d93e194854386913152d2e7b89897089cfd2e639314d6367b12e9f4aae622cf1358d98a3447503ed06364466e94a541ce364a51151b15826788b0a093d94abd2ac111333946146a74891b253274250ec55991113f1b12a5729c60a2a256364b459c6cc148c9c194a1a0a5298abc6294920535978a131462ca462c6d462cc8da224f652c14ac2422aa13f95e4b89522e4bab51e04995c6f599152ce6b2710237a229aa9e371315a689155089745c25e2f3726a2be622852745e2a67c6e82cd5d859c9c4d511569668aa1ca30ae950a3448873d982306529a83da54a388b5c5698a0679ce6aad4394713551e4ea72ec5db1546182732b29a853a8c9a94eb3a0c9cbb4ac2456942688b32eea62b4d134931176d1468bb16626aad314d1b295c4b5355693568923629a498a362206f518449a33133d776318a6895a4515a28c9899ebb3e95e5b06d45497224cf56a1c6292a5794f4f4fa33caf1f55ab3a0c4c508a15d95156895314d105750abc4b8f646d9e9188b8aab48793189a2a1428b23e36bba0b358e99))))
(br 135
(br 99
(k 9 16 0x53d25504628812357257cf445869235728e8c5566128710934421d4222cbb56d051a15a6117262a044987d35976a11424bb463a0faa1142ad13a50b14d17cc4c3e48d98889314ada0846aa484a5da2cd0f9628bb1cd2a1169557856a7ab322c5698a5095c2ce7a93438a1166950a77c96620d82c534459854b14a14996c599271b0afa38a149a2c2cc46c74fabb8980a244d058a68adc1e4a962942930573455a7b09325d42bb66a642bc4c51ab989823526af2e52a2e59abd172a4a621724a9378ca2eba5444acc64a26256a324a52d46531ad9ec5392a8b1724aaec6092a66b2e12314b31663e54e6b18a5686125cca3e54e8b13d0fb317cb2c538d62e4ad49686224952e66226288a4c53d279ea96a7599ecf2286ad029e874f28635c26233d172116ad60d248486b60835a9e23191962e4954583da561253cc51a22d0929c9285c69eb3a4a628c8bb4950966c74989272c3354c626f950a9453a4a2828aabd2a24c872635b2830328295509395051513947515aaae45294e32cf2294851e481a3572454a55088312652a84a7a4665a9689a352b311420afa0a852b253b8a0925294f2469f445a1214ea53c836a951546ae450559459412bcaaa83094191529c3ed045794a5c8972ee127746a567a4a4919278a89714191d6e3b551063c87d4683d916792354b3d14a424a54ac955a23a8b045a554eaf095aea2a2cd1553ae429aa0a4ca6d1d2b0924a4ed26495155b8c111715a39f43d8bb4555d459474ed4e49c8ecdd318494792a96325044388323cada5d9b5519a850458f68d5ca5466c95a2b1)
(br 101
(k 9 13 0x3144eadc116609a28aa7d1ab90fa448c16287b27c4086d88a3572a515e11a9740c4c5294451b155c8af0691ce96214c57cc24456222154b4551ab95b8262b94588d3e4e6b716e5694946499cc5729715a628b727d66213119b8891f4c54e88d1ec88a7d733d529e42857624e81275222ed3625c6094225d3a40ca55e4254f0f3350693cc444a6ae4462a8d5c857d34b313b4b93e578bb2bc579cc8fa6857a7d672911a25df225cbb23d3f371094b91a2ec974fae54a951422ed1e142bb2ccaf40845d093466a81098b466a45e2a8d5c8ad0652e52268c746291d5ca0426b374495a628ad68be4448914c5721559bc753568a356e4950924a5698a256622cd4329125426c213f294254242492a127398cdd4acd1253e95a424af4a8cd12aaf508af15e8d0f32512a52c64528faa11f2d14083b8a54da4a7d15e46a5452a844a845a854b1919ad1478569448494b1921210b31494fa79234939034d95ea10819ed36d14e81373d3395d40d16a50fa8b94f45c545352a06745c654a2334d8aa842ecaf3b8af8b88540c5b90388c551668a3572b1)
(br 93
(k 9 14 0x2b49512a668953366e651621a309668b12949694a6695e1673d3451984a7d2a81132233090b38495e953357a34445a12ad255628f1114a884a1445a12955884fa2c4cea63d93ec123a254ba4fc254ab91f21a309408af4c94d2528ca7cf95284ba051b2dc53a962612b093444dd124b8f623a9ac544aca55e8da640afa4c5c778d8949ee12a56688126c8d91e40abc68a36928818ab3408b3dd352a1ec8b8aae440884a5ca69dd72a558a844c9095b84492e8a983355c94a0a14ca1238a3c113352954e135689156f1b2e62622698a6c45d824093d44cd23e92905753c6e62af15e2ab1156927090771b5828aae48cac2889294466e4f460c643987725d7331a6a952a15e952b4306329ea629b0ae27b0944d31294ee5bc6c0ee7d4a9150fb55509a2811362548ac655e8f0f622e954b90929a98a7a775287745c88a2e2ab9588a12249b34498a2e8f1127c89ab4662529dc449313e5a2b712a2527d509175cabca087d988a5509724f5314a91d12f3568c259a8d)
(k 9 13 0x9d3a9f22bcb942502951420cb314f52a9915a204974aac4244874c8329ad4b1531b1f28b52845a1c5763a0ca4ecc4817ca94f2c509d13e8ba3cf22052e13a7b528975783f9e43ca44af8d86f4d89345ca70952d936975caf47c850a2450a6d0242442517328c5409e42bc6794a2e84a854a0ca8dcc43f9368dc944bae57a2b42e536569e43fa8484a5d62cd1722e5a2315190c5458c535cc4458c5598d1314e6284d12827cb150f0909f13ea53c93329c791ad1a27d66b9a584551a9b136a50f930612d1060c6e121ae764247ca94f2c518a1e6222a64f9e54a45499a129b09b9ab451ab99e9094c4234974d972d15883588f1cd375313625d169d14a5e845a366a1ac9b22cd18eae42f48d989f214e8ba59411373123aa09f2c51f2d1429531b8984c94ac521259ae4d115a62884d2d062133b5996c40820532796288122a4bac572689ac1f2996291a0ca9316d6622434b140d2f9a0ab4989f2d141c6c11a5198922589410bda0c942948d9ba3731448599449112eb1568bd234b1425721f27d4c49a9233e50a8d0da449f27917256cf24ce129768a6d9ab7))))
(br 80
(br 88
(k 9 13 0x68c745bc244c576ff109474f9aa931425a2851295c8cb252a0aee129507faee2e84a3a474a7c6c4dc2662a51961dcd14ae12206cb2ed364749732c8eb1cb366881b2cbb23624c8ea2e56c752c948aa4a3fda221c6899c7f88aa4a8781a2c4d99a7f9fc2e62aaf6582e5171525619b418a856d04f98ed548e8295271b12a8b3ba573103b95a7d8991557825a9d4a2b52b66c94496261d63a4959ad163c8c29502494b9294c20814292ab922aff0975c9fe204ff9ba951651cb712a8a8954985127d4ab922a5292aff1665062a52a04fa0fe29576611154d95e454955c9157f91719c99a1c4790f4b52a2d962467d05395d45ae4da85116578a7a3442a9d7253457d04fb150b94594e51d41848a0c545990649a8e2be474d1665d3ea545d9260932eea27d9286125cbb8493b534a586721676b35388ad3c4b93b4dd77510974565e91a574d2474730a174fb4b45a958e28c971367fb2c409367faec256463fc8ec8c9743b1da319)
(br 82
(k 9 13 0xb314f8d92ec72367f98e1fe63a254f18e59a0292974de5352ebb1275d8c52dcb307f29d66c729e92aee3622cb72cc4bb2c7f8ba92aee2f4b0b32eca7b1e9206b2ce9298aee3b1312e8984bae596334b95992508ba7c048dcc498a3429e4a4ac45d3ccd808cd98c749294b9888b89be58f2316e22d964bd8e1764fd2c5d819e9e2ea2ca763cbd6611610a8b59b1cb19292e4c759aec097a8a2d8e18eb35dc4e3a2ccb732cc721c609662cc53eda8b638a745c448de7d5dcbc25d962767b27c4ecf74b14e4bcbd762ed4b05d5988a99d165dcbd8e95a6c645d84faee32116c72ec2e5165b96645d1925d96465769f035b1e3632cd78bbe69606b46d6610aa5a4a23b2baec651b4588b4acaba567325e12c70672646fa78b69fe674f894d3c94c652a18e8913f4f129a78a4c6e3a47529849dcbabb978cb08b8eb1c1863645d093f91d458568cb1d63acc8d9174266a151a7c5d09949014c41fec68da13498eaed9b37)
(k 9 16 0x81849fe5cb2c32cc12e4c543b5cbb18a2e566173350d13aa2aff314449a25d5dcbc598af658b91030910224cff46c64849fed15da543444a98b4d5d96626ab92ce4611545b2caf112bb46b3484909213351ae84d05021ccc7468d77c848d19b38a7a324da15031d15242502282ff475096388ba328db5d090cb1d68a341a24dcde3a8492b2123162f4b6bbe54624648c3e9ac63a1e828d11a3a98a3fcc7918c72ee331d18ef989adc3fd4628d6e0ca872128da8c9a9a31363880c24ff18ea344d76296c714b63a1c56c972cd8e5dc4d5a3fc8dacc44d8224f1b44d66c7063c25133fe9e68aed2a18e44d76ff12763977092262de3694b5c5b9135dc758a15f130f91a31d8d9fea315eb31464a411649a548728eab41283317f93124a68a622cc8d3ed04aa955494fa98be6260b659c4c8d916870afada8e3a282ad66b1e46129504ba9a9fec12121168723acd56b1c84868a3484be46398b1d51adc23e8b6b98eb31464d5177f89a8c5a0a8c6096695848ff17462a8e3a18b414d49491f46e6a8ecc49766aee6e99)))
(br 140
(br 70
(br 91
(k 8 13 0x35cd12b41f652b91ae5c8ad52b2c195725694e29888ae4d13589d6587331d068713a5c836c45413050e12ead09b3692eb942a2a1725317244b2c99a6c40c974d99606529cdb1145a1c5d98e8da5218e5dd3d5d45e226b52cf452d1b102c13e86b448cf538329648da6684a049d0ca22a7d29e6540b04bd4d8505828e995a2a306b6391614e68de57614e68a8c34487a0a2cbcaee9629631e468b0c12965a98aeec629e1834568c442aaa998a2b418dc4c5185da9441a47154d83baecc75689b32c8a881339153583594e85454da8b5c8819769b13647a5c116975ca15a2b1)
(k 9 13 0x569e48745c5429d2e2c6a6a049f45a943454628cea15a0d5728b8a83ea8c99a6c2e692369028b52b0412697978971828aabe26bd14612f132561215e52dae7b0713592b3b53857a9c4b88525d262467b43b4428cbe7d07d4a92e126988d6b94287f9f4a7ae62a8b588a324c40895608ad2556309162204b1274f6a714e35c7d182339ad722c55a184c12c52a8b52b1c3fd5a117152557222d5e12e57c5c2e4d62be3e266b96ba2c35d174b98e35c35d726b45d2d4a0fe2e58ed110e818a957852a151563a2d62cb22a51825e22b922245dfec14a868bfc98a2a35c4c849a2538974da8c12e697f83bb04974d860bfc4ba044bc4d5e955e87d101305724ee260ffafd3445c467a6b136a31026093b22e220c2609b440abe9a95528d11724a88f31c4aae4afa69ec56936102af4ab040aeff3a8af28e57ae4ff31d171515e1b4ee12b0915a65a2d8ea51823fc68d96120ff388dab926d162555e9758aec5047d588bb1465d9834108b136a39189b2ec8b7fac5a244cb128cb914658ab57a22651c7460d04608d18e8304d156a1e820be4da8d7b453284b8d751b0489946bb146146652b451d96121e51368af426cad1f43eaaa12e9b1f6cad17fac4ea2c45055a5c9bc56972102a326d8228c7faec7fa6d627d1368da9c35c9b6083ebfd6229ca94bca79237fac5728b8a8bb1771b14615d761bc7d60c9c23cc746c8da1e83130c19491b196ad1a2bb306821544d894a6e575d9167d58bfc5da6668916b94a8a316260a12539ac18258ccd2e2c5469b18258b2c339822c6664742c5734d84aec304ca0baa735cfa252c12c52a474a6a048ec040e449a6b04144ceb15ca2d4acf))
(br 75
(k 9 14 0x2746588bae4ff2bd762e59e951ae659765b9d444d3a1e4505013459e7556c744ed5a1e49d5b81a23eb3e9612768b3e26ad3a85c9a2b7428b92269d9ec45983411762cd7257a7d2b111a233cd19284584cd268ba2d095dae423eca438a6aca6b0711ad26c713b49e9a3fecabb5cb450a31c9d305091fe639724ea12d1177170b95d966935689b27484a043fcf64ccc14d916cf08b5ca2e4248995f17408849166745dfebb152c74aac493a121ad72425360f69dae4639770906f33a6c5dabd2a1375dbfc214d63dae49b059ced725785cc8c814dd9d622e484a469b136b3266d70814daec4257224daec718e345095dbfe5e3fc7faec4ab1c204ff5d9096396cab8a7346725951da2a74112815dace26344bb2dcb30569cd6f0921233da22a2274d66953853cb4c1089b2c2576ff14d3c93a849171030959ae4978b3b58a7345fed7a5af42666b22d724cd364cca5a5e40a9c4bd4e13f2999b0444d2f52d4e22e66b96b858a0c495099d8a72e6966b1254264e5952f474c1246b199a6c4bd824cc35d2d72255628b679091624ed2b256124ed4e6b25e9592d4bd4d276969d8812c64a4ac4098258cee127b25e9d86bcad3bab8899fe6ba9e968b638c1113538ff18f532c52a2ca58cdd4d5c91c14d020faa318284a55729f5d89dc7c3692b31266d709547a624cd4d6bd2d96a5)
(k 8 11 0x21d5a57b2c3a92ac110212a3a902a3608c70a3889d55acf23a8888195e63a1d5ab711d458a340c8b59892880a7d1703266af09f45d2d9629c40a8ccb2bc4e95a4aa7d82a50b74d909344a78d88194633b3caf31d2a344b316f0914e5b90945ca759a9428d6e63bfc538713453ed7a5853b3cb32825b8a559c6c344a76796ea30a646d4eaf24a2561233d1d5054ec789af42447d0fa95608246ff42b456e26c8aa944d84ec4cffa5a8c4793620468a75472712214e92ced4a12a8b4edff036788f24a9d14a8b136529ff032bd961f43ec545989d22e4634422d4e48da27d7fa14174fa7f8ff18347849251f48b57a558eb1)))
(br 75
(br 150
(k 9 14 0xcb1962dd36c11135b98e304bb2dccad126226a5bc2602928c168a7435d1fac85b96665c269631d4633cbb274732c268b1e26212f99291d212f9087344d2b71092dd0e8d19e25f1d425136397699328b733c65901297115b9111830967a1c475111830967a8c5b888c259f133aab48982dd3626d6713928d726c26e654da8e022cc244b38489b2edfea3167135690944c9b2124da26b72ec9789d89b5da2bd084a22d7609092b44e902af65884a04ff5d83fe8268c4429cd160977136781ae5793731538d768c447fc5c4c54e8ba4a35da31316f3984ad4b5393e7b25e9b6b826d028927d661228f31c813fd77095ea5431c5b9769b32e6252c8eccd2518e0b2b72ed3665c2602494c11364cd82cf2224251760b2c8f90945e6e2665332d02bb065a04c184b1d2a23ebb11765a1c5b99e4257645d973719e60976ff09b6793721c95659cc8f24a40439996c184b1d5aa5)
(k 9 16 0xa5b3411f41d147face9f8ffa594d9a8b1ac0b19e8cb333584991519a659994c588a5608a5234b19fa966b45ae47f8851957227ea5bfc328bd234b142ae4d6334b913f40c669963aff45b441ad1f223554c57280a8228acd9288fa04b93fda247c2c63ed18188eae53d1a260a8cb123a5162acd99a6c57936568f926d3a2bc2764a9b5e865058a2d4b92a059a2f572b314e5c962608790ff68ac4c14189d2262c5fed11a2b92d83fd7a60a9c296b712ab17fb44818bd23a8d68ae4d60b14aa94cd09eac52a68bfca5865438a79d83b8a668a348aac51d7fae516274589e4c10f260c543453a10246931529f50160c9c89925172d135901344c13e901172929a2b11731d8f967282475a37baacfd36cf12a2bccd5683e48d66adc45e7a928889833d4966ea532857a545bb3480a950222e88abd1d08e99602a54e9172022bd278b9a33512b111333459b1d206a59294c5019994b49e2e475a28d08788a9681843a3b019989ec9e2ea55cb2c344ad1a2b92cea219a3eb44b9099234a53eab4b33c8519f4b3608d11139282b63a7d2e5a29d1a23e9fe5cb04b624aad2e41e498b049d5281654a792c572a70cd3fd62d13d8cd2959610e58d1495262a507d2cd456693d7fc54438b32b59a2632b2b492b45631d14e1665c8b968cbc688a5345733f49c4d16c7))
(k 9 14 0x46d034558240c1f34fa2c6d9a9b1820a2c6d9a9b98a24131328b23ec6d9b0115e45ab4334ce8195e29d362946540c89c54454a62a4ca2c458cc50127eae9159994536cd45ae47f945152b93fe7e1948991d4cce6334cb455185c8797f99b5516266d160628c4c68ab126a42972534adcd5ff3d27a8089ad6c99d1662cd8db44519722dc9328da240c68a8cd62e4cd1314054e569a2a38d9012c43fd629508eac5fed10b18aa0226b1b9891f286ff1ff3d4c54f9488da073129e1959b013463ab94583587d66adc15d83270b94067e10a8aadcb1336368b068b050e5381f6373123b013456ea34db3c569622b43fda2b110eb923a7f9155c90166adc4054a20268add9a33480c5573334588733447c7d12a3ecc50eb103366e8b5ca7c56894a228b5ca02136b9152529f66247466aa466a6da2b781888ae53107d93888ae62b3d0813fd2a12b155cac4808fa162b94062ecd57b2c282116a588abc5155e52929117413eac52a4f4539174304c94eaf8888713253abe8355089c567a948af226438b18ed56827d56858a521624aa4e228b1138887b22d62a75c87d1469915e58a2ccb23a29458a14cd45ae42c4fa254b1578b15287b1163dac572a7988aac749ca3aff23a2dc45a9c9388ae42ab3954962cd0aac768214645c4e727d087335525c8a90fa41a8d6e1263d95c832221275b8dd549558cc5a2c7)))))))))
(br 138
(br 102
(br 125
(br 88
(k 8 16 0xf231d1b594cab31262d4b29951e4db5c56541478872cc20546d78d94128265638af46c65b1e627d176578a0ab297177470ee65c9c9988106a7793b5c5d91757d4d1e22e3baec3d946d78d865840a3c939fc975d99428dae777f8478a3438fe650d799a4e2eca32bc8b909dc9194a1c6b222c6b1f69b2b6382cd4c45daf1b1161b47d11e65ac94ac79882a8ca8f14d9fa8ec728217455a68a38d83190e40a8d8ed792a8448493acc4bb3c51b5ec20f2f95063650428c4b8febb9f917217f848e7af914a7f89791959508a145c844b91690d058ead1175d99632d0e6791721d5e1468723c8b6388d2469b4ac3d857ce6b21ee826528290ab52e0813d89ca0526af12b2b44feb2a0994f6970fa4fcaf908b212ea6cac6540a8daeb9)
(k 9 14 0x455d96aa112e4a936b9047a367729ec75d96a584a109325ccb4112e9b5ca3423695598bb46c2273f4b922c756be41f2892b29aabc28450d055eff659351032715b4722e19c5091e57c5c9740d4c629425064e23e2f1b0c52851a11a95314a1242ada0bfd762249512144a844c4fa4c52a62aa44492a0ee15d134150abc42e4255491485f24d491a361fcbb9396c57a270b15528a1c9295e3fd1721a0ab58e990af1fd6620576639210af2ce4a23cc756c04d212132942af24a47a36b31124855a4b901484cac73d881089908899884aa87254c42b67f2150b1e1611b3d254988bb216c74c90b2164db0a842a685b1d42236c2c510b90ab66a2344b5665ac9495044accf61ecbb46b1412ac79283f95e2bd8a8d089b791b599ee92a111a9288d4a8ff31d5a3fc56b1d432115e19d175d88fabc9ea2e4baedfe22eb311aaf478a9acc1128d33aed021127b14f969a4972858f01a6895166c50c790ab4658c55d9664b46563853e5ac756c05f2a515e598b535d361454d9af4111e59cc4fa19c9715e11eaf31e62d71022c298a832726317479312052eb3448578af2ce36104af638c7112b31261328926d02af92d04578d7166578d8991c51e2647163cc52a25c4b8af2d63625dfe54c234b538c6d36bb12e49d1e26caf8dacc4d92e4cc3d8af1b57b5c4792e25caf14d3da82a34ab1e022569731c404b08d47149abc57880927a0a62894bacca309767a6d72bd))
(br 135
(k 9 15 0x7da0c94c50994a8972943b8772ea7c44936995089916eaf07d57a7d8abb0b724e7da0829543494f62e294858ba29a7d6a5654192acc50458ab5254d9252d43d9252b537415988bcf45ad24264f29118a27d6627d2d2bc999e95b410ad4ca8456a7a0fb415664ab15d8b1504b515e1ccd6504992d5251327c962ad4dadc234f93788d102f92c56a24c4ad644092aaf26b2d09b9a9f27115f214caec495627c8b7a087cadcde12750ac56a0de5b96c58e4e3156f350c5254b612b353e4e2142af90d1d32cbb0a3c24c970f29f568794c4ad13f3fa85622b43ed3c1e55a98c5c3c87f5087d0fe549956244d4f26d032559899244b116226d3246cc43992e1f48f2ccf2ad04cd3d614090b32d22c55b862a341fcfa4ca845858a26d0753c8ba944f92a41d029950cb456a2e45e4a11ec5254ad4c85b8ae47ac4fa795d84da644c963250991328192a545291a1f502c516e4ca42ad0ba4947d4086594b8bc954a273170ba7d4956241c9f2544d9073991e26c8e93f0740aed32a157ca425e82102798b96a504975e9175887b142af09327c8f3eac5761d4578fa58cde8d0af8b88f24cfab165833d047d45c858a90fa4c4a6af659368d08126a98c2d262828d12647ac5961b445234810c298ccd36795bae44c9421964b91a50a64a0a5325166358f6870b7a5a4a1b4378fa97097a0c9577131263d84c87719d1ab7658915dd3e7e294224bd5494a569426f15a5e9f424e161311c4e6b714f988e2a96585055a9710239a8576999694b162cb18a4a87b32cfa224954ca3465841b2d624ca855ec7)
(br 90
(k 9 16 0xc517a254c540d84525614c94aa128e11ebb978712b63a2dc9c8ad5bc6df3010cf2ec5dbfd2aa4899628bd09f4beb21665da54b9a685d96ec57ca06c229299292a5508b9176ff1f22968a5c93d7fa2c2854a7cabe4211e4fc945192e205766b92f1132725e8146d66bd0659672f1765995f27b08cf9c88db3d5af98084251e53636a332c1950747851b5e367fa85634b07cacc27d6ec5408cf5c8b735c59be43e51d43a4e6784d93ebd6b83ea6c4e5f2c529e5193f4db5d6f018d8cf2dcaf0a36b851b5c6bade031b16e8b1161633d4055ecb7fc8c62a4a089b0a34f98089522419d766b9670117627d6ec52165096e13e6b13e22e7f27cd6a11274fb157628c93a5ccf2168ba4e9f59d4d024042658a56862a9a56d253d8488711256ade062f4cf206b780d4c21c20e7ed716e205ae43c266622cb3162cb0b1202814baec22e96d7978b72bcb313f81a1c81d163e1ae5b2ce260b6cf14219e5b40a8caf2cc6ba6ccb081848bd23462a0602bb93d851e25440b1493a8436a2e8f15a509f202099d8b4f4f50225447a248ba4f015eacc24e43c052a1954221d5acf11a14d3d40840a8cad678af27c8f13d23d129b5e8a158b5c4d88326e0217b254044685ea6e7ad74488d13e812242091299629011a4f923e6291e9956ade362c499057c7c36a968f4c8bb061b0a345da652b3d067976952251b011465d88d2056e46ccb0812f912bb4cb144993e153013a890a2c4588b1cd5ecb08b90aed32ad7f89ca049392e45d1b27aa7a3eff49ccebb08151b5cad09f2ae938d83e92a8d5d93d4789356b3d7341)
(k 9 15 0x15a32cb38bd24810ff56a4a17659a547184d842f4409fe959ea4a524a4adc8f1354c96ec73fd5b412a623438952992f4a563cc447d6e49c9b5d9275988107d5d96635cbb2ccdebd15e65a944ad33a9add1e2dcbd12a56a958e29435e12bd22ca095abb7fc0449cce4787d22cba0fa6720e5262f394941f4ee425251f64e4a60e5d5d8b30ba9aaed9e126cf1feaf044a04ce224ba1bd1e8386741dfe58494a36639ff4f26c1fdff0767aed1a32c0aa739a81a8ab3545b1c114957f82a92a8b071458712d8e6cb63abcb096140a52224ad6391b20456b1e162544748d1ac9fa4a249aab5fe081b0ca60ebb4c84592ecb11e1ec8b1cc4aa3cff65abc21d5e45892abc8b40a36b3159929320e6ad216999492745e365245c6925d0de45ab4997faec2eebe4b83faec43a16734c82ea34988814d6c30b25e85db51622c9788aa6aec45acc92a630b37b1d4aa111b28cc75b863b2cd757851b1c909f226682af4a8b0d046382669f4922682504990e281a2ec2b7628c71160a09945345d8552b70b7459969f26c458549634165abd720574cd5ed70ca1466b4494f6287d35d36b717a5781ac836bc6c8b32d6eff13649ccb4f814d524da2d6e2833909b5bd355eb980845b1c9507b27acb27a8b63ab41ec2dcd6554a68b5c8d70a62c58e8b56bfc6b95a0a9a0a345787b26e828baf5721eccb0cb99a4b2d14a8b63c052e2ccd7033e834f495ae33c5795aa580c6c678cb1164db3d1a58562b90b13d95a5188b2c4ad678589fc8b1624c8a5d262eaf65bfc28c8b4692522d4a24c8314fa49f52522d62116ad4cb1d4323))))
(br 94
(br 92
(k 9 14 0x26c4f94ed72dc53b1c4a962af12b14e7b6b95e0f253d2c9b5989b2226b5ba5c19ca78d89f29dae46d6e1629316309638a0a1253c4c4d87149ac55e35cb72cc5996f6321653abc9587d8584dd9d9e2967b6b9272972f59835ccd2b5bc252f1907b0de8bacd2a29c9325d620a73d94f85accf30f12e518b78d85656e79878a312e51a1e790d61e5ae1dd471b0795b91e1c511254b129abe2e43d0314139c6c59a5d4e25c4b87557b5c46e7a5181850b3189adc988975989729aaf6bc6612ab12e6795e0a74491749d1e4fabc975986733c4f956d71274c5669708f80895966678895aaf31d2a147b0c9c466c3350af3a8c7248d729c91a5cc74284bb5caf31d5b4115e2249b4290f31caf38cc62602f9c5265347129a88a468d3dabcc70f248d0a43cf6975889b0a79a8a751e4f191193d8ad0d74fa083ec252ec751bec2a5261419ea15564d9095044451a52846c44185574142cf52e2bc4bc47c9ca5a5ed78482051152cee8d24e2eab156988ab8891122a5cf20ab42cc41f73515f4d8c81a481a6abd1b0112e4987735c9755830a5d3626cfb1f68f07518cc249ab55f414a85789ec5cee4aaac1f58e0fa7b0fa465f67157a4c3da127da6c7d9093ee9a0d679117359567da148a975885060f6711d9887b4760247d2729e1d64f012b64dc1e826f11958a022c48cc069e53d4749cadc4453eb707a09f447cee2f8931da561dcd7171193e8512043eac541a78a5c9c589032f23c2428f330fa38c9e3249c8e0f6a090ac7a7bed46d3)
(br 85
(br 74
(k 8 11 0x9122615e124da5c5389f29dfe25c40a9d4a22e7d853466129748aec4c6123fd0962b4c8da5a42d191f72d89925262fb25ac55292d11a406362365afb7f846bec98d044950248cb44096248c6612c7212214ad1c4f244492d05010ae912d6364247dcfd2e086fb46c4c6830905720c6f48cb58e405092d41e4de214c2c569b5c41861204e62824965a613b84acc2c70c277518770b13b8f2532d51e1dcc718498a4e226736384dc95014c5aefb176445313c91f172d4e2af)
(k 9 15 0x1629b35c2bc98ac5aefb1366ba9c34c57c4c69ac53618e2449357c4c489e416a8f0b59fa6d5eb16bc94529662cc8f11e71135ae29449e32b30ee38a9e46e32d712e6ba6c48869b5d36598429cca526c93acc52d2e639a6d72c85ba6ce33d35947010a75290931cd36b9314644dc944b85d25e4e528d325cb74d89f8b1ad72784a5c46df623612c722e23c858496ad36bcf4d62948487f0ba979387f52acc48891a0838a224d988852628e85d2de134124448d413ecb55792347da7119eb5cf24242c2d72bcba428b729d83410912e90a608c11747926bec5a94e0ba91305f6283613061246caf3049b190bb23645177631c44db054e15e7cbecac9f3092aea58b6214972bec7416b82d5099394e7f1823e5ae48a5d673d0e212eb348959988afa0c96268910969842b5e82112429114690997bfc34c699766396f2d44a942128d1f689638892a48569b5cd63ec44cc416e61469020baaf44d06260e36108f57927112af11ed36bd04505123890a2264b313c8611c45285ba355f2b14a7751b142132d809098c8d7a091749ca503ece73d8883f92eb348c246996e978a7244e2ff1225054b4b91169b5cf231c3c9197d82dee32d46612911660ae977d94ec113631ca291d30a5dae35d0b0fe15c934bacd234189823e02608e2489bc3bbec23e120b29723d4ad30de848831cca5245f6c75191912e49c7fc5d1e10993a2e7f2323ca5d6663a444b9a69b27e5251984884a5d8e4944b90a25cf30969b5d62ad))
(br 99
(k 9 14 0x15f4b1fe6b94e29d821f4a757913958519f48f11328cfa425fe57a54579fea714ed78dc6414e524faa3568d714588abd2a254488a71f55ea36289507d5dc4e1e35c2b6267f9ae21695579f42c4c14a8b156c2429b093e8b16b8519634d1c55ea78ca341ed5a24c7b6b913878a5092aee267d1fe89ab42964e42e262edfe950a5a566b1ed4e56b5e5a1193ea8c8ca943fc85c4cfaad119529fea714ed76086b9f48922624546ad0b6ada161a491205769526649d335d92f95851962ad0fa9585c66129714e1ae52a5c84897235aea74a9092bc5690b4bb5d6215b13071898ff44d1aa71133fd5a3fc56c4e5a11356cfc5892b2784a5d763fcd715e3144c90a60a242367a449358c9c54e3047156c4c7f9224cd5e950a757847c648ca9cfa3fc9156857c9446cf5310fa57c652ab141834bfcaf12e1137c9bc8d9ea5615e7fd36327d12d4c5093da1653c42513379de82468a544cff14a20dff1b093d350248c24af0a5a6a82c18ca54399f2426821ed064ad1ac52261ce127f91324688abd093fd1a4250612739896a369f090e31320246bfcdead51bec4a96217cb2c9c2349b4f5183149891a8c98a56c6cfa133569a5f6a37f8449ac8f0faa308f51ab40fb4bc658298a554a0e28d11aad2c419d262132b2588d2c51b2d817507337da555e25c2254a6b1093ed5e950fb4a92e25492a327d49ac5aed3)
(br 127
(k 9 13 0x33cd716c256669b099a6cfa4489e9f45f1d52a56aec2dcd7808952d8b15242de67014d82c55a628a32c537490a76b96e29c9b33caf4a89b51c051b2309f26dae20ca35b86741cb75d85b9af350b14d94753577270a5c1ca5a5d772f8494b46ca58838db5c8d91b52c33a3546b7102989354f52f52e0244c60cbd2ebb53c646b97646c9b222424889f696bb4a89e87d5d8b74da8c35e362b31b4d90920e9e871969f57695808d70a35b8b16bc6c3898258a6c1f42fae2954083ea560219c8497c9b58aee32b514e15a754b84f5314a9629b0b19f8952c666976b89f11aa707d8c93d448a76295a791675392e25d1a4fa8c62838cd63229e631311723ca7a99110af015a869131aaa7a8c95d2e27a8c9e49ea5d3e25a9a87da6c053108925e7b1146a543889711b31263194a95ab15dbec589f625e3e912792c53e1e43ba2ea3117266d74f9261dd17519c41c4f224c9758aec4467a4cc8d1354ce026951962fb56888a948f262af27c838ee1de3624e9f7da8d8a2bc1a53e5795b4cdae5b1621dd07465466b0c12c63208d464d2a314d46abc8f95999a7e022bc5f98bec5295e58839abc8f27a8ca7e4e07d979fc46a3e0e25a9ea627f0a69f8b858a02454baed2a4653d2ce1a52f8c846b047156875264b51a48d80a8c2067a30497a06322649789fb884fcb6b2719881f66bd351b3d566029512a264b50fe16b272b87d33aec15e633f38ac536d3)
(br 141
(k 9 17 0x26c31435a6e7ab713627b4562abc15e4f96e53c467a26c57a5602d71273e9278490926d9e4255e102bb26caf53851abc51c243ec4d6e29c58a6dae2bc1bc5784c9c8994a57a9c2b47d1673d28e1289adca093518280d349283e9e56f419ea26057d3502919f562d741c643c8378f248e32a751839a9d9e13613ea09f4a726cad93a8c15a59d064e24b413e54f132122b29aa9e2614af91f2a723c4894a9f939e449c88a9e124889aa2240a9c9a895a6c9d368d5d8338c11c4e6952c412af93b9264788891471399e42254e24c9f08894e893d91e4995cf2b3578831124a9cc3c92a9f060906469cd2a58a6c588f21116095cb14d892a9d06af6bbec448fb4a85b9015051153576a70a7a793d4664eb31661f2732ecb3539415bc4cfa112bb22249e02b35288c89327e7a899195190b23c4f68a465254f6122027dcf6b2574aacd5e0e2809bc339014454efb08f12a5793acc0a2249f5463047189add362bc2c4e2a71629ea7ca788957a544f84127a92abd2ab303e912490d2fb9e92524a7d5883f8611644d39b0449222acc05254aa6daeb50a7a8c9f1cc4fa62a518a27a80a05314aabe2e2b4568834aa7c24d4b33d465353e5351e7d0ad2553e47a944994628d5a24c8f9268129480be52aaf27a2048f47ccf5182eeb2774a84a9dc8113e5a95d629b93852a540f6418b6892b4889c4f24c471106c1282a6a46acc052a1f4ad255629f11a52a5e13e52924814a9234448158a6daed3)
(br 71
(k 9 15 0x42c898ad48895578ad2b288903254daecb71272dd222ed0b579134dacc5792252857a56625044cc2e261bca742dae1765b96689222ad040abd76102bb42d669584d844d83d936b30fa37aee4e28c5b966970fa538a79687d3caee2640c97a16976b816f418982de834528313859f43d976a757828cb70115e810fab10b72d92759857ade168324e5b92b44e6a49d66a681f66767858205762ec9b59d4e5e9784c642be964d8b1122795d8b18e84dacc489255889928e7d1bc3c8deb3a0aee270f21654d7658842d664951907344e7a29a812c633535d9f6125289399c8ea272d22280963092cc95a26b74d82bacd2b1459294544cb18cc2c899629b5788c909b096c57c2c979629b6bad42c61215b3f898a32269727e244b115aa3b0c9d6651c519621636148c9ca4a5a12b4192a3213725989474fd27a285514193cb49392e91b0c4c1ce6617c3ec4c9b9f919584a5c2c988912c64b13a3889a24ad93c257613f2ba5d1724e5892789d8425ca6c9c9ec5d2b4514e4f4a9cc62e5ad630b52bd2e4eb35784495a38d84162a6b3e7e972b29e8ad1c62627a934a8858e31316ab1b0abdaefb0be16c3c92abb9385a95b2739841d2751c45315287116a2d9f6a31f25d9f6955784f64e8916a710a2388989f6721c56aa34d898a233d141408e2954bc2552f2d8b538d85aed3)
(k 9 14 0x4da5cb713e305362543d94e569e4c14bb5c4495a4a8a5c451aaf06b95e7d858d714635e970b4ac578af41842cfab74bc4e1319084a2576424c107d89abd3642c9b6b8bb2bc8591130536d74aad44d9135692a13e2249553b04898a72b4f24cc4fa0d2a976b91313e5298a5694e790a326e8e4cd4f0909f4a93653b05760e260a5424d1227b112b2c14a9e430471aa89ec4449d64f224e26d757bec222af25cf22bd8a0f29f07dc44c13e95a976b93624e6b95e710a54b9091f6d74f87b2346f29536c14ab4c6991307d84b4d4625d2712f135d98a424fb2dc43e4e0fab50d6534fb193ee124243e92d4d5257dd8c8c9c626bb538518bb3ed2f0917614a7f8782da327d4bc4c1be1e28c5da956a02b9f632bb4bc9d6607189c644484bc4e32b33145aa3225d09858977d853a3419e4a8ca5d762330969a555e213014951325430425cfaaf8986b12fa69f4b384c644a8970fab72ce270f12e2ecaf25e26fb03ec263220e1ecee4ba8e024044bc252ad34d889a242be4a951114a98a8d085a5cfa4f5121255dc24d720e9594185abd2ab50b36083eaec3eace260fb0b6b8952827d84889ace25e4aa725685ad42ec8fa4f6724a93c4e827d57c6412744cae49616975994112ac1141938799282bc9d83131124952b095d88590b4aa5dae07d608e31914189947250f2c527a217111124dd064a24b418ca555efb12e0a09f54658c653615eb54243ea121f4fb57c652a1f6af62b4e8a81)))))))
(br 86
(br 88
(br 105
(k 8 14 0x116c712e5392729e361277da5c2fa9e8b63a941b5f629cfb9088ea12a13ecae0ae6793f270962ba9e36425569b09526ca32aa2ee868fa2c2347d45a4cee29e8b6389b10a930fa368e2b18791b4714d8591c46da7a2d4e4244d9f63dd9ca1a568fa461c425c86ee4cd1f4bd23b18574da2d2eb903ecbcfe2acee22e7f25c774592904c91743266a1bee5222c9fa5e6d8ed54a2c64519264b91622c50ccd3627cc73ed242c92b3d3884dc7ca123e50a64aa9424ce3e8b1418fc5c83a2e28c4cca19fa6cee49d3e2668b639f4466829fa7afb90bfc4d92a2929b2563625c46a8c9b7f8499fc4d926ff2ad9628c17c7751a4c975c8a31563ed253da5d8ed7)
(k 9 14 0x424ff13284a06cb10b48aec22d66143094391b293096b850c85fec71ae425760da2ca5c90a3d1f45ae4679968987f28c60a5dae35e36206cb5580c199a7e974db3c1f4fe2dca145b2dfe1035ba2c6ba5d7235c610a17fa64519427d14e3e4fac1156265421462cca350d24f93ec6c53c7c97c878e83ea3429696a18981c6aa97059aa865d24faa1a34a4a85fe8b63c8c28cc7308c7538a0bfd1612ed71ae63a372512e639ae5ba9c49e83091962e44b942a53fd8e8bb7884916cb116bb498d71062cc8da6cfe0b28f3fd46cf12f84877a787715e261d64e22dfe5b845bfd42bb0be5b9162ec43a8c8b50913424ff41b1cfb191270fa45c4d7649d9626d270fa45c4d1e122cb558991f43ea1c8b49c559822327d2951713638790f6c72ec5589516e792ae9e48e268b5cc3c136572ae4e4f92e0ff4ba6c8d9217fa8c27f2151ae5ae24e6b8757f9fc5c9fe8b658d710999a7e14b3f424d747972141999d5fe976788d8949dc9799c241765246d293b890a4b594a52f130a5949721564fcaf291592bc6cfe1b44d95cab46cee12c58ec25992b590d23ba4c5d47c9c4851e0db2727e8bc84fe4f4a0a7a1d67e45c852eff5d88b13f4f636117474f6564ac28c8ba6cce9e46d3343c243068e439720622ed1ca0aaa50d6612166439b54b2724a9ea7e0c43ec9529a3845a526d52894a82ac9f4a52e8c12c33f91c4c4791a27f5948d2e658631ec8727ef927f210c643ccd462149724e9fa367b2369fa1d56d713322eaa9e93f283272833306d41997292528b439414f428c970fa7f20c8baaa7b3f90bfd8efb))
(br 82
(br 144
(k 9 14 0xff2ac3fd36cf1562bc8b7fb2c4585ba2d1a116cb266d70fab74bae4554f665955458611449929d560b28b196459f51a2bd3322d42c70d7538d749e4a24c47dfe514cc7fa266ba9e6b1905dc4e5225c89a4ebb3055614e8baed7250d3f11d235165dc4d2763c3c4fd337f87fa5d9e4a4d71161cd5f4509e9639ac7d5eff6592724f2907357d145392e0e6af14f3346bfd7624e9998233e7e87a5c4cd3f31a8c18d2ebb19642d196ba2d722167c8a334d5485a8499a3424e7fccd2e25c8d51b04184176870b10f336b88d7f9352b33f2529ad0e268b0c24c8731fcd221e165083fa2c514c27b0a208f3349d4544cc23e90b49d13a19cd1aaf63bec25ca7558ab6b84ceaa555f7271967db5e521cc8f9269722c219e41cd4e52e2e7daec8b9f6c1a2897196d72aa50a6425d77331ae1829727e4efb2664a51da4a7b177f89323c5188f9ed1d45b5c05346c5c468f6fbb38ff4751f14b8ba863eaec9345a5c97a3a4688d4bd1d3ca9d72132731fc8b07d1feaa8c9a4a18ff3ea3422d25a39433fa667b11650d1a2aeaa50c758ed3)
(br 80
(k 7 11 0xab2cc4d5fe9f166f9176678ab5b8ab6bc2c678976588b19697698975d8ab2168b638c759865976ff0eeab42c3faccf32f1165b95e608424b2970ca39abc3edfe8b65894acc7fa5d9e0de8ca967d9cc848de7dacc849f6ab1f23e5f64bdfe43e3a8b63a1c2dcaf04b8ef4b94aec1dd2f1bd1614b9aa2e324d437ca5f6c78584bb3c3791d26b0b1f6f945b1d0e2ec3f8429bcfb4387f25a6f45b1d6713)
(k 9 16 0xcb3ec4a996ab21e7d99e22c6baac4692d234657cbed8e2ac22dfe7cc8d1911a7cbed968708f4ba266ba1e26b617d91335c31d1e7d8876bcd6330b1194188f1f2c77d83d90e4652d3fb1d56b31722acc72e4da31df212b4feaa2eca1a8ec792bec639730f1965d89724afb63cb46785cc8d0f659230a3ca6aa92bec494ca46d0d8f674a863c8c4967e9ab4c7c97626ad75c93f4954f4ad8efb5192d25a46cd493a5696db40f227c8d4a9f327a1a5624e858cf3c8bb31d2b4308b7fbee5b6106d3e532256fb3e5464b457a0e591fe6d3e4f248d274ac95a4e31e4743097658ab5d8fb63cb52b5511e32cbb31cab2c8559e4da31c93aadf20e655b2cbb31d2b25a5897176638c735d8a8eaac3dac6d31ae5d98efb3e443c63c8eaa35e5a15ecb20ebb21e7d91683b1d1a9508bb4dfe22e8fa3abb559235c9e431d56b308eaacb911ac7918af46cc77da1e879ec44534876384bb2c8faec4a98a59b1d5612e62aac65bfc25e6ab9062d3e5a1f52ec791863a547f91e59cd63221c598578b945b2ccf31d0e0d2c751cd429c971dc8d5d8b915e969666963a5446d7621d8ef97dc043c92a18f3d8886ba468d045d2dfe63cb47f98e6bc666a25a46b1df25249512d5188d4ac4469845aae5a27d1f35e320ee1dd168bc7c2ecab3bb1445b5d1b353e6c60d725cb27b0c5a5a349f18e3fcc79195669a332f0791451a22cc535e6a22c849f6972ca8c879a67d8d343cf21cc69bfcc7969091651f3ee3242491a1f431fe998ff8bc7c49ce67f97263becd746a569a4a50f0a4a8c95638c76b897116c789cb41f50944d2e0faa32551363889a2daf19858d73fc35e66c718eab1161ed56049a49f48b468c72adf3230ab2c8d71f4959491f35e6b1943d0ec1)))
(br 76
(k 9 16 0x55b2c2428f5ab4c5392abb14b1b4b32532107323da6955d887943216590f0cb43a842b8f64a850ccc7f43bec4ab4d8eaf15632c5d99eb33c846a3615c7f7db1ccb43a44599a62451187956166ab48cd38d8914065e13f878af69ca469b1e4214287ca42d59f1b25e18a8d15ea1918a4c2c8b87b1d0f1d18e2ed6a2ecc755871285a633cbb2cd2919e5d96633cb78dad49a9554f5f2fb09765976ab1111b4b61b4e2d33c897892a5ea185b1c67859b3e36b51965558efb438ab11e5587149ca77daec38a02d3038c46aa505a62161c6ab11405f6c74ac2422d6e46d9e244a110f3ed223ee436116148aac5392d5056f1b1562447115f21878a725d477d8af20e4ba2c4bacd43295d8425f2fb21e3e428cd5f626b6196a445791622e4626a91cfdf72112d4248b4b88b8793d15e48d85f655d04a087f2ec4baccfa578b322d0ea163c4c2ac8b6594b50576505a60fa8ed2427c8b2bd96679762bc9f1dccf69cd46987f22d766d13d88869c74da11657b2cbb296b79a9c4f233cbb1233ee527189845b2cc718e2ec8b5ac446388ba82d33ed77010c75588b5a9a64f5557d9c52a0fb5ab3c5088b7db1c3f95e4594b1cd032bc5063e8b5a83f95e63917355084fa844aa2df6cb43834aecc708b9e959a5ad422c50abd962bc50a2d8f230af27e8b65894a35415d83a9433f1114a51aa0a2d8efb28240494db47d46a3a283490e7551f6c72aab53a9472aab6d2c9b4591d50b4e42ff)
(br 70
(br 91
(k 7 11 0x5c9fe8b08b55be4425765593e0ab62c24b93fc7cb5d174b11648a0231df22bca931ccb2ac1c491629ae8ba5a1c6391648cb5578ab2b631e870f08b63c8e3a47cab07d5ad2ca0c64086af6587d45c8dff2115e29c50c24a0a52909f57610f9490b48682bb5488d9767d17655c258e26a48d0f2a6527ca448fc84438a5ca52d8587d514b990d051713)
(k 9 15 0x222918f97da8c88ae446cff2e52a1e499a96874592344488cacfb222465239ac6c7dbfd46c12125388f0572fc6e4e45dfe445ae1fe939116ba8d8a424889354463625652d71f6292d7458954dbfd82d31193ec459f73548c7dc455e2bcd36b8970fb1f646296fb88abc8890e8b5c8fb22c2862e22f4b4588b7dabc24f3d47e421ae3ed24573c92ad37fb2c1a5fe25ca7488933fd351130e2ff45c844b94e3b9e488a55723fc5c9fe791f65aa1c956583b92a4dc2422cee3052eff0ee27b112c8b512f170f2a79092ab9698fb14343c744894e46c8b245f71322644541a1891538592549ea273524e9fc85f6ff2568992f44e5a25e8728288a5513a1c258e4444d5220879aa2c45a468234c9588ae44b941445a6cb08727d46143090b311699353e4a10c34127b1145b14488a19cc7b30839b143995df61228895c2542eac3139aa230b4594ec76baac35df6304d3226fb948848cb6bccd211a62ed6b2718ef9122244c1284fa28cd354ca4de18e8708f44ca32d89b32cc743a426f2322e509699f7291f64798ef9a38d32445396a31df71318e46d6a69c74142c796a03091365a99642495a36b551b5c2ed6a0f24ac05a650521405f6b99a8d33ec5da3c8ea128989565ca51b2424aae52631c25d0eb91728d89765b5c8e92710f1d5cc0446dae89bee4640491c848494e424b55d9967d8b5202fb1c9191f70116a7dc84a335146489131368728c1c5f69560854a8c51a1d4248cfb90ca44da264a87b2ec9b5184d97626ca12c952a308fd9e8a3497295a6825cea509ecfb26ccb438bb13665977670aa59cd25cbeca190d05fecf))
(br 124
(k 8 13 0x7dc9d83290296795aabc7dc25831b09194b7db0652d72126bb2c9488763837ca41f64f1b11d4250ec75089fc4d090a4d2ca751926899131674b43c6d6a4f48d871244a163a1c5da3612e489428763c4c25e52d77db3c46d2343d0e31e42284b5849ae17631d2945c3cb0a36b589adc2ecc74886398a7110ec10a163954639826917663a46261469119663a1e3a31d2d1962557628d8f1118e65a442d66a518c543b04938fb2234b659761f650a1d8e75848fb52c51b144253f22d0e4248b51b1daeab)
(br 136
(k 9 15 0x7d8b95ab5c7d8b987b2c9a92923cff90946d30cb5a9f628d216989f28c5da5451b4cbe16a51c24d792b3c4b9766b89b608ff35d1d698cb2ecd713e479674b11f3edfe23d7225cd36bc84f22d50923ac535c5aa064746d4bb2c7db1d0e2d41aefb63d9c6bc9546236b5206879094bb2c35df68da1243e5ac7172849febb4aaac5a95e1768da1f350da9ad2c43d36478ff4bc84f2196970a73692e63aac579fe5586d2a636b543adc3fc8f5b8b9558ff0cb2ccaeaf116b94f88f16a45aac31d2e0b963b3df62e56a12f3f2e4c7559b43ec976798ea9036c248f5581fd56cb4f89767d2d0e16ad734c6988735c6baa56acf0b935d1d2caad4635cb9172cb0de35c328f2b97db3c6ba122aa4fe8296b5c27f0b1c6aaa0a5b09638ff5d8795caad2a16ad70ff5ab4c3fd6ab71a635cff126b95a8ff7db3c47dfe23e7daec47b4d7222c7da8c9fb1c6388f5ab4daeab909d4578fb1fe1173d8d91eb56b8b09e4ff658af23e49e86297179ebfc504b5908890e647a3646e3e799eb5da624b2d1fed30c74383d9d5fe6bbec8491b23dae1a51d7fad59e43c96c9459d0431d0f1d0c73692a17743316961767321e7b090697d895a18bb32cc7404c51a645cf463a1d21a083fb2cc54f8a348447e833d8ebfc1c51625c4bb4d9650448c953d638a362b5d565d)
(k 8 13 0x121284d30fb579727f8485f6ff698849fe97116d31164abedaec10872555e3edae5c8fb22c50abc4ab4dfecb21212b09a0843c25421f7211fe6b8a3411ae3ed0e84a858e5d8699ae21ca34108b6b917505a7215c827e92ff424b960aac5492e89887063aac978596713a088721713509231170f90adc28d13a4851b4d0f948cf172ab16663a846986bd259e0616bae4bb1aec755a8c858d7508bb0c250b1d562ec50b1d1b67c4e822e49fa26a1aac2ad8f230bb22c45aad8f0f0d70b5479aeb9558b9136ff67b4e42242b725e46c519f64610ecb0b34388751c6d6acf1414b50e21d8eab19e558b931e42d380819ea9aa85a957675184badc30aae261fe5bad42bd6f0f2128daae7b4109f24d727f93f558ff31c63aae4631e1e2d47f93e558a741ca349d55a7210cb63a5a059c24c531d0e51d052d5581e6872169c04d31d)))))))
(br 98
(br 82
(br 105
(k 8 13 0x3e51d08d9aa3b310c74a85d18e8d9a846b1df2c118e3e53551c44285324a58252e224464a28e921f2c11f288a34608c11f6b288cb40a798a665f1dbc84ccc435d4e224b951c467a4511d4c9593e51d50823572b0933354766222e6ba3414e734a9024593f5915654cab9ebe582246a72622352d44a0e41e7aa388d8c3cac225683a5495a0f2f5092b06b46841a347d51d258206d22dae8d26a54a8e234d1321746514d46a2507508949fe83d2d0f494978f68ea666225b4906546d84968fa4d529469f34f0954d61231cab7ccf440a5307608acd0c968299851b611314692596a244b4f62063a46c1c48eaa54e5a237093ec7f97255aa71746cf62287)
(k 9 15 0x27c63c1c5d88b1cc771bd8f0b16e6598e8719622d8e0d66f5dcbc5b83da9b250ca254e6c15786b2168b638329027f9ec1fea685a65774b08b63977130ffb09172646ba270b0951b529b0c254214f26a65252271d9888723498c2c4393546c258229ea6d2c84a4a35d1d099bccd69f2f8082bd6e9290b45a1c4958e5d95e45a54a98a7a2d1a8e92585a8e22ab1293e6c21ff4d8087fd343fe9b012c3291135b9ae1dd8ef96094f08b63a546b8a7a2d6e57845d3d8f3d11b8b96e63a8e2232cb70e67fabc4c99645b1d421f36123a7ca849791a22e8d7cb049688d1af2fa685d163a7946998ec04468d77c8a31173d8ec45572304451acb2ee4e27c4398f0b25288a36624a44448f2225d5794d60c9c3e82e983294451b31a58bb23c2ed8232cbb88ae49898288b1c889119891145e3aab9e88d4c44ca631d20e3069f2914253d3d60be6270f040a16a69ed5e1dca75d8a749d6646c7cc9ccb0fed713f32836aad962eabca687b27f0b96b1c5999632c5d57896994a10ba8d63d2d0e142c7142ab25a46a241bc793e8809e480a869a53494b045b6529ac451a305012b31196d3c409725585091a8b142ab63cad2a0658894f4ad827d14b6b94d6386089fc8c8953e22d73d8d74f8c785cb430444a57116b8a7a571163a354608996a044b512a1252a4867156c7a7b06260f64f835cf34d469f28113e2369a2ec812acc77cb047fa364188fa1cda31cff1fe832a6ab968a30f647df28732847d0eaf1febb2127f90ec715e48d8e22e36d746c467afb))
(br 76
(k 9 15 0x5998efb27b0f043d056a2ecc77d9413e47ca1da615621d8e450734a8c726cd65a2ecb309ebe546c722225e9ea9df2d33e82564e839cc09f93a0ebb24e49ceeab398a743b4c2ad2a1f27d12d559557d9cd4643b1c4f556b746c247d87dc6d0e28c3ee827cc3cfa23446a449491b4a5f67d5d81f48d87ca4ab28296c6d6e30455d0415650916821224d9acb450451be5f67d20e3ec5ba1c919a85f1945b9568941e82424519f5f28d63c4c5a93d4bd564bda643cd33e8c703caee270f48891c6c87acccb12350a1ec720e988a11ec54c1eb246ca79eb4d0f1d1565081e4eeab39a060a73048d51bec21d1a53a842264596a3a4692d17cd2ab6384aa3431cbe0a32558e5f96aac3994147426cb4beb506393e5f9693511295469110aba093e5f9ebed761472d4748e894a551a731467d09546a3a4750ea1698c72eca30a38e8c70b635a8d1b23088cf48a2833d27e6a46cbb40ad42e851912458e877468a31467734aad6eff)
(br 85
(br 70
(k 9 15 0x27c93927699dc95a7a5065e89b1c9e90b4ae964ac8989adc2256e31df61dcc72de1231c3fa9c771a63ed8e5f0c1638c753d9c4c51117663d067a89946b734bfc30516282fb6387f2dca0a22c70b3d06620d7673496ad37f8c71414467ad318e5b93d88a2e3a0e28b2c260a227d8c14465ac724e8b92f4a68e5cc5d3066a304389356097c53e6aa17f89ec5e22d384a1c52ca69e93d7d9115a8a0addfe252c1040a258341899170c238a8c38a54a0c4c1c62e10efb10f1788cf4a089521df64452b0a645c06963054189860c8d171f62d4fb45e47119e9a68a4a496c4442d822546188d04449465050f9ec5e6245c5ac8c1034da08b588cf45ac4e3a112a7c6d2b28e284713066a4a5417f887888892174f4ad6f4b030976823e4e24d4f960838a548788cf41412eb1cb760c4e12af1178d888ad5a63e5115051658497c04b0a02f9117236fb9ec441cd0230917411692911669c44538c21851741988a314ec7088cf5f65aabc2f911b38a77cb4c9ea262227714cda2225d262712fa2cd246cc725a5aa8c4f56aaf1119eb4c97a269ea2e3a285010a5afa96d84e22bc8b28c7350ca51d051a156150be4978a31cd4252430cf4508c3612e94f0a33d42d0427e2ded34fcb72b0c24493528a2f1b9ec4612d70e65d8a76994116a5d91729da7113067a262d30a75d9174120208bd74e361116c1948c1a0901a6d2c08a28d34c1a0cf4f2262d32c29898257549a08853053110b019a94d4c444a9f3588d2c6089a96ec1a090f16aaf0b229cdad30e2368b28b88cf50e4c445a6ac114235cb7286722dd83418983d8a701143290a65a917410535796a45c452ab9)
(k 8 13 0x4f47da820fe9f4394134bfc0e25b98359969411a67aaf05d5a9419eb5c4053d36ae43fca09f6d72ea5b29029ad52a29a9596823d126d0d7a696a959e92d25427d0f3d408a0a24952d4ff16aa0b5c4389f213412d495578b50d3b38812fd05fe2d44092a47d05af3d2ec4421c9512b3d283130792555e0f24aabc43b1df627a550f26969b5c257119ec24daf909ca1d4210ea11462250f1128835c874596aa91161172397a269ea142d48728e2221d1327e5796e45a8e82893485c9af2f14e5a86ba16831306995e8f9c8b523d3d8884f4ff17111a7a7a8b2d4e2404d3141a7c4d3d42a1d022845a9170113d5ac4488a025492f50b4c578af9ca62888a14c6270f0a98888951845a04a1226261ae57a0422e22899ed04bb1d))
(k 9 14 0x96a7a35cba252d77c828b5d02fb0579751d6b8af252d77ca848da1207d7ca543ee7a815782ce97a7b1b3395e815c91127a5864e839cc1c47d0d2958889540bfc22e224f49540ae57613d45a044a92b519030694a9031b9ec45aeb50a7398b57f8a92d5ae16aff16ad7081579aef94a8af0b547b5c0fb5352e22ff51845aa44f56a0a277548a923d13112522d4a79751d4f4e61eccb47be44f50653d3d27ab52d85ad352d0a28fb115acf5f645a050ed319635da61cc1f5a6ff5d88b1165c860cf56ad712748888c24e65c859cce93bedfebb358d30e63f8b569b5c3983ed41b39a47d7f8fb43d72bb0b52d9f60ba388a6fb69888ae596113091f43e5f68794d76af4a8246b914b8b94b49df6ff57b2c3991e3eccb2d5fed3438ff24efb045c7689112fb7fb4c608f93065623d12d751a342268b5381e59645cf5135788ec6c35bfc45b1d463e48d2264ad1b51c748e8c7212a344d1b2d50863a528d0305173111665cf51ab915f1d11d3e48d458912e445a354e2ed43138788d08b6b8731118db5d3e57cf452c8ecf63646d165088891d4f5029357a1c458518d8bb22c5da04c153840c75431312b7c84f62246cd489a3af98d8b0a7a5da97357fa8d6ab7))))
(br 90
(br 92
(k 9 15 0xa725cab27c4b92a102aad3556505352561e487256c34d4f8952569f3e84b9a41b4d2ab0fa22cbb1ae5d9b5029f9ec440fb3d4ad4607d34cf43cc3d7627b411172111e49895c8d3e75679134f4a1a569ec8490a7b112261c64248622216027522e27ea32bc4b91e2aa6551a7b416b94f4ad3d69a05571d1619aa8221f3d88849cff90d3443e7b113c9611034120f114a93d13535b05ae27a7110a4653d38c842050b0123e35b0434e431d06b5388d9b4409ac79478a71028086b1b67a8f698816b87934caf65983411ae49c890bb35abb4f4ae96257559087fa3b1f0be3888fbfd1736a3c53cda2ecd38e9ac57a361b5a6d79ec45562568ca5c6992145a9c8089f60cf480982950d390c7441e96978859e8a217c3c8d68b4088b0d69f60d059e8d08093f90c750a10e97a84878bb28c7da1e67b1841e665d996ff06da5834bee66d745843a2c3790e9733c4baecd79f88d69c869a10e4bd1633cacb2d2e25ed7519f490a929aa35822426d55409b36cfd2baad3450c90cfd2baac741af5f46a3a2c3174acb09fea79b47fa5707a58d71b429cd7bcc764687cf622a5)
(br 127
(k 9 13 0xb1242a5113a0a431d1214469622246902b7266822948d7d899295a6222ab1568d069a3cfb43a6452e6a90a959633c426828d2121a509a0a644588babd560d283a7c41cbe995d83ee366967c445647d4589f91eaf27e47a2d9626c7d91a7d5d87d0d72ed65a6b14acf46797613efb35e7a21c9b4bc4a8d34da7c23e7a1769510eb1a3c47895a1cb613414c8a59f6892549e9124dc244d91233d2a35cb397695848fb414688d4b49688f1a667bec2e91ad78dcf45b8952dcae4693d12d83d2cd34f9f6221965dcbc26a3427df73d1969ec454a27b1b0b73e94a508994daec9090919c50a2c38932af43b2ca1a9e26536908991329b156d79eb4e3b010d333cba284da13457a550912a659a459d2a19e95348592548f35e1241cb72365d916cf304fb414685d8bb01284c108d1a67d909824b5211965dcbd434d5282aad32ecfb2f25f39022cb74db04fa9ed056319)
(br 85
(k 8 14 0x80a225892acb1113e4b192a32566022652ad344c13258c9ca2a55a622458a544452a6909ec44f94ad1596af090a233d4485d8af65c9e02a506d29da611a589c632111699b48d0c15051146cf5121772f06d175324bd4b3d236020af58b2c40895a4f5558b4d2b0911143d092bd9614a4d8891c50e57b2c43887538a721d36d380c744b5092031d4b8891e4b10b192a555e27a8ca04494e24aac436913111594f62226b094686526d3d8ec05a6d7)
(br 141
(k 9 13 0x25a9eabc5782eabe7a990fa1f67a89919404529627c9f53644d42b704ca548ea848ea225b895589f61224e792544b4fb93a647dac40db13afadd361f667202b7202b32224f602a722e4644c9fe4e52d135391325b4b5ba854abb1020819396ea112ba5a322c5119ea9c5b8f94754f133e8524faf90a337a967d8a329c995988cd35430927a5994f50c750e23280a2c88a02b32269592d474ca53632a152b3c2c62e2c54e26a162959ed9c50c5c5891a44488a3460a22a50fa4a91138ac67a2551926aa14969aa78484cd0e9ea9c57a024ad2f5390143a863a1f27d2bc7d925679017ca1c3eac4448b18ca944f4295113ea1d3e58a6c2c612081a6ac4fa4be3a5347ca1d4aa11094051a405094c80bb599ec25622c5017ca564ed309588884a551a27b11089519368d5b8409f457a556226b194054a25480a349793d80c751114260a22a512538827d034d494fa5253910227c8326cdb4d4754229b2504f976b33d4aac5a613f7d9f4a14bc53cf42866a2850152d2c9513d8894d4f5022968b52acc8ca6650480a341f68291ac69227b018ea8d9ed7)
(k 9 15 0x2544f9f40ba954fcf426ccf2dcfaf90d380c74388fa2a4af65888a5e90c0536448d733d2a8d1a68887d112bb809011f582093c05f6bb34d362bc44c44c113d7d8afa5c0596a50fa2967dc24a50fb4bcaccae12899f59e4044ae12578c1529f5a616e7d1128e8a6a22673ea95761467d34ca091741c4f92e7d84aecaf4a827cfaa530444c97c24facf5989512a8d1627d24a9e92a4689721295a8c88a82a5a2cfacf119528711f4954fb4dae2cc3892a50860be4fa28d2b3ec9694d3ea84b3848fb2cc59a854acf10e10e93a853e3e44729a8ea855e0d63e54d2c4c63990f091427dabc428a5a5e448fb4d8ca7aa553b4c5094e27c970ce5ba9c58c4cfa44c4f9ac3f93eb31194065e1ae7a89a9d4abba9a044b6b246932588b165899698506b258b2d5e1f299234b133e261a69f19e4fc448d1f66591ab16b858b2c46a323e465cbd42d344c9091a58a2280b5d4a25426cb321e5e2567a991024fa9417542f90e221e024aa3612162cb34c4a99658abc2ed627d06b2229b69996a51463e94a2c4589f577130b328d4a216a3438e62349929a889627d132469629b5d8b72964aa5e1b4959ea644051997a7aa524e7c92ab16589f083a5532732bc4fa6c137079989b32e4e2848197a1c50a95a7091965ba1e32cbb34c958d3838d34dd554232c4daec4d90ed380c76a623488889c1c93c65627d1213e56e469629b2964f42bd0f0127e4588957c854a07d92a7b4b24f1958b2c10751c44a5ac4fa27ad74a84bd030912f9eb5d1d8088b16253503098cb3c3990e21d36475116b87da1d9e46444a7b110f9235132152b4e8a8f)))))
(br 92
(br 142
(k 7 10 0x4692eb127a4ce9a1e4a722d0b211164b98e519554f49eccc55d3d0b010c725d4e27a63a35171127a22cbb27ea7916c7988a1a7b21a684f692b122f2114f5096331428a72629ea2e230f12910e14cd71f69b495893353ca7a1c438f221d4221d6285989434cc9ea1e83d36424ac9ec244c53d87a9e22d3)
(k 9 15 0x45c80893d358288c8c4269b1914e4fc90a0288a2c5391348516c1af87b30692ab0c14869a88b4cac9622c6c221f599e8fb2ac8c8bb33df63edae84a5c3db4c1a67baca8425e8b509094b88b21c7b69ac69a2328712b7da4619d018ca5c1774d80aac43b4c53835ccf194bac489890c4e52212b6d3562a14289714e53c65458a7a2ca7aecf30f2621635daa88722e849ec53916b19eb4c958f225755aebee226d11665a564467a2574d5081675d5083da1ca7c2d83291164ad8e5d8a140497a16c125f094bd36322a6a11535b542850f2465434d1076589ea9ecb3cc44a798e24e89a5d4f5d996c1879214c42c495a865285159459194ad2e2569751b0453d2baa84b946651af2bb6c444a8f24484b8f250b5e5609728dae28cb163cae334d7d93110f4948490841e5e8b12f83a5c9ea0e8760d644658225749589554647b4bcb190d3498a562c67a24258cacbb9fe6b90f3daac45a67d262b081f733b0c866a4040b28750ca4aa8408db5594ac50a4f55d4251706b35e329e84baecd748e033312a43a4243e0e22e1e5f7211f713a4ca5820ff35d099e9e49510e4aa841f7099986b43e92c127a48c4ce472f0cb4b8cb35d165dd2cf2438bb4ac048385262f0f0c16392b585a6fb9385ba2cc71171908999a2ed327e99bedff212466994f8792b4654f18e4bb5df6232fb2aaa4b4e12b1a692111790cf4a78c735d55ae853a2f3153e1e2c51729c958a7a1ac2989945392b84d55a6484639769528695a62b17d8d71234c69f0f14e84a2ed39e9b45893f50d45908bb29e960bbae94f3187c1e228d))
(br 80
(br 99
(k 9 13 0x25e58c649787f22d62b312b7d889a2d098cc2c252857d894a56fb4661644c21d16a7b0469c95f24a42ecb394d4c2dc679288b34d0ab12330b292929494969ef9ae9f422d6222d0e4d5492e883ca48716d45ac422caf9491315f4f9a92910e90db6925db094914e45d547d92195a336d4287daac9095d8990f257293e6da8b60a344c507ac91a0771ad2b27f0798d661624afb18292be4b0c2c7fa6246a1624b2753df34b438bb2cc8d0c14a6921174b4a60e1f69ad867f0b8994f41cf90c12669f0108bb08b32e9831914f7cc965f2d20293a12233274a8425278ca5420f333edff214681bd56fb12b098587fc1c34e13251077fa13010da938bb22c35a9dfe11e8184c665e34d193ec34e0e465f7272330958d34a4a62247498991327ea4a630f34e0e29269c85132c6561a65d0f942932a4c4c5250191a1e69956870b321c9322e1e69ac69f1d)
(k 9 15 0x2ebed2e4d91b23c91a528ebfd1610b2908753c6cff69819cd745a072902eb5d163ec7d9944b69e2132fa6c64cf1b598233334da5d6ecf06ba2d665b831a1c929ec8b5788748485a54b739845ac4879f68c8fb4650e22d624ad194aabd1e34c8ea2cb712a424fb117192e91d4cabdfe2424384c9cd2aaf55b2c4692fa68991e44ca565a1332d0d3466134d9392d89913525018e84761e69c1d1913641e3a93a7c4a92db090a4c90f92d3c84a3a3ee261ec8db093125b612e8a5c4c859f64a21e7dacc89a5e4ac2d214c9949792a4751334cfb9091d1f483974338ee83a5616739494f14d80cbc928a72e8a74c96f4b44c1374d848af1fe2e53b4c46853a665a254b1a6bec1250b94889a151a96a9b198d846a32a724f4d07736c943ba141e4732254e990ee4748d35adc3d88b0f6895396e47492d34ee5d559291f68c84abed199aa528d2029487b4bd332d29ea49328992169c748087d8c883c042966b53c665e1f5174648cbee422030725a94a4e29e5f194ad35febb24232c8b34d0e466161f70bb694b4bc5dc4c3d9964d9168708b89c2e5a2bc89aec5b95f2b468af1171912efb136a5a16b710b485f6bb083a1e5a46b4ce642cf9266898af4a91934d0e8d01cd772715e41916d7a5a272d2924be32254e74d8d8699098ca528d2922550e53d1944d2f226979748d9acb43b891c047dc8536252954842ed4f2f8cd35fe21caf1dc8b10e3b88b2e89b2d05d5d88745a3556c1))
(br 74
(br 99
(k 9 15 0x146c13e859d4e7b552da348a7a26b3a993185cb4a69831910b98931888a3a96a1a9f1121c88acc446630b968b32a73510e59c467a65182458bb32d1307d98a2c99b061e1b5012aaa6cac349821b5633d7d88083da17293eb06324449120480a620f635e17119284c617117daa432c8b978849fe93c653321cf644c88cc616c196a5c42e2221c95c2e622166d4069a132a6a23552020877dc06b21ee22659e848a025d2026d8c925132810a71ac873d93185c44494da5354653d092e82f2cd330196aac2ea4a64a4ca1e620fba6c664225a3ec640fb19359172f1099e88b3ec7d4ce327b6088c9f53d0369acfb24a7d8cd3562d32c241e6215ea70d37fcccfb9087dcc51906b1ed4e4653145d85623fd091f60a37dabd024256319a68174653dcccaf26211c2f9f4999ae3229b197da8c0ca491f687986621244cc6b3ecce3e986328b60842cd28b1af230a798c3c29d5e21d0b98bee228d)
(k 9 14 0x25c12e8f45c643fd16fb11b2e9fed321645853c6df6b311e2ae064581f745908a5a170f23efb889cc87845ea73d7d9a62350b8ca3c4f5f629afb22e32ff04190f25488fb1f285c949990885d348d24e85cb47c91746cf622ab5783395e465168311623d5e8d0af7fb4d62cb0b114e81a6840d4c8d8788daa642cfa73099a9a04a991114633d353eff0a9c065a101acd4cb13e67a650ba204b104099ca77fc069a3fc1cc819eabe228d7d92d088c965a4a5f624e534fa0426c4fcf5f61034d8cbfd2e05d2334d27a997fc848d9feb11619e8968fb19a68f94ca05a624a88921404ba7714629911404912ea5c3691125b01244ba2032d4ca9d56bb08b26cbb7f86bbe51b1ff0191a1e1ff2d22222f0b94a34534e625a3c91b4d7fc04107217c8265335d95e81a98579af4d8dcf5f62b2236f3091331cdf34510f1b0878d9594a4e61f52d7fcc5a63fc47e5a46cff1768146cd4514e61a709408fb08b46abdff4d045a34ce53d33968a325c8310b3c92ebb3e82bdfe93d350b7dca632c1))
(br 128
(k 8 12 0xbb32c8f16e5dbfc534fa29b2f21d964bd4ec713d5b853936c115ecb7f83eb2ca763c8c538c141a7a2ecc14692b25f09236d709b29d826589709797a9d76ff212c7a6c6423ab30652ea9d8e31c3c90eaf659091761b58e212c72351218ed726d363231d094f47cc9431cc153a1227a51a5e7cb1e4a591ae25ebb12e57b2ec631cc1439943e64a4d96aac29a559fe4cc7fa8b1f43abd962429b27a579fe25caf55b2c28d217fb5d8229aa72cc3e9661fea726cb3a984cdfe93a9c27dfecb35cf42bce65588d22e4d94f4d7fc84469f259a8d761461352e1348955887329eca694d9094d2cd4669032c9e7a10ed796be58efb)
(k 9 15 0x11b31484968bb32d1b6149420ca731cb8b2cb3489742630b5b898a6ca75d83ed225d59ca465a529e91a3eccb2cca72eac4116cb26a9b468539364513653d24814d65ac10bb7d9a63ec3d9f2d36388792e12e6110d5ecb12e3caec5db4e220ca679966b88763bec10ecb10ed763b4d621825dbfc21d9660b1c4d976658c12358f0f09b2c48dacd9e0f232acc27d6690a1658a6d760af7fcf596564908d36510f532350b2c58efb03fe429b5d8ff29d820c12664243bfd962c44bd1d51e424f50ecb63b4e6231c30acc5d87d94ebb7f8d31ae5163c8421d2f1ae59a8c3fd763ed8f21a6a045191692a9a5d98e0876bb1d4d69ac49787b4be521a68b58869bfc4092f7fd345d903294d8ff0b163828e5691bec93a5697d3d034d2921074f40ca5aec18c9f434cfb15e22c4391aaf7d88769a3c4864646490a7ad314d9085d535119ebed5eff098c3ce6698496628728e88cf44f5f64ca4b2157aad960a740d350f0f220489bfe5a236535117fa7cf90ca3e4f3539e8535ff212042be7b1146bec1f28d9177fcf622408929f67329a9e91aff90b4c48a220c459988d31e642ab5d889cb44b6a73d0b343a4244443d4e7a650af8c83eeb27ca42889948495e49c667a264a72630f8e9252043e67b1109a28f25858a9889112663b3196aac4669a10f3196890a22af1032f54c48e2290be67ad307dcf69a1f2a6cf6c215ea727a49c9ebfe9afb90a6214e2bdf73d88a358e89))))))))))
(br 102
(br 124
(br 90
(k 8 13 0x8d90f01a499aac259f3709321d9e26e935bc6e42ad023d76184bb4f90f21e8f05144c6d6f35a08bb1272ee1e9f21eb747502c50af8b82052a44b3c4dade360cf2dc81458b78d95f390bb338a1a6e89205162de36859085d0b79bce424ecf2de6ead19e4e45e8929b598495b8c9126cf2dd5b1b96852a244dd545b9966512b8d91b5bb1433cb78d88db3cb79bab63b0109ca5b17a288126c9aa563620e84c9c96c5c93a0e4b62f4d47825b0f4791d4b52ea565814645ccc4dc3e6f1d12e45d0f4790f28c1a9173ed34ad9bcb48b8a6c1d1796d14315559b859106c523c89d6e6a2247d089519261f53647d6c3e95a6996913051cde7301a2c6d6ed1)
(br 100
(k 8 12 0x2174509cc2e8ab718e8d8c746eaa45d0b1371ba2acc03ec6e8a9b5b835df7352168b94b455787d22c1968b1718e1f48d9968afb59826d6e31d668524287a6631d0aa59ea244f44789bc267b2711e2048b907849f68f9ec3c33ccf1b59881081849168f1074788f8dcc576950b38b85ba6cb38d9171765355efb90849d67179e86b8d757941599d459a94599769596c041173727642254a58488510922e42a563852aab2118e478b34a845b1d4b019681f6738d98e43c3ed271bb09c443d0947933424fb5853a2de361a48963c866aad)
(br 125
(k 8 14 0x2be4f17057a7643131765995f0f0b156865ac4bb112b309358ab50a2ec68af52a6292107f32c9cbb32d4b0914a1a2a5939218782664285314688d1988ad90a9626c7071214a5898b32ecaf8b8af2ccc733c59a963619f1b8084e92ab311a4a86523602a590d1463a36254c55289ea344f51aa508da6662953155e2544c4f2a5598bb24228a86c704798e691664212746cdec768a94112388a2c790a36cf56cd443c97073909a23ab1d5a2244d6aaad23640a555e15a68c6c56b1d7609b8daccaaa168d91b31e02ad678599af3111b48eab013445d89ea3c975982369338933314055e955e92122e2ce36639333111b599314ca5459c04d111b13b378cac79091b31e02091378cac768ab54b2d)
(k 9 15 0x9b28ccb10745d02040a2471a2c5d016babc13345d47454484dd560225aa2a8da228a8b629554d545314aaa6aa2b4636b711262852cb513107a2ac5a2c712a569ae59889116ad639a22641313ed1536639314f5973319663b460e197313445694b5994b2bd973d8b89d31c2b6662b5a31d809170b33e89caf4b73294b310b32ee2e42d09177171c6629505da95222dc4ca964218f2185842d2b26471aac861224247a962ead28228ab71d4950c756a96670114a20ea56397a102951957615a6513256a956ed196a5c6586559858b2c31d62b3aa85996e8513231c9996a941fe122dc8d98ebb4ccd42ec4257ab30d2b74285d9973345c90c254b3d4484094a4c89998ca4938c22042ea6f4097b410c2388b0a7d030929665c5e7ab314a4688d30896a353223d170c23884fd8503090713ca667abb4a811d33350799aa444c8854d56f4113d5b89f32cc72dc9ea247184839b2cc74c8639dc4c8bb32d261956e52cf52f212aa4c8b72948b976659fe7ab15682ecb74ccd44ca044c8a232863a944e83ba7a4f4cadcf20a6b713e4caed1b310bb4f84f51a9f2b420d138d8cb212bb9ea656f416287b294474f6b114a4f87926c8f58b2c14f39cce3614b2d8587906794a0c8f13247b1c294969715a20c6523485cb54a736585294d36b711e5896e42d3e2c49b04acb6522aaabcd6369f46838cfc8ea6b0912b2d4baeda30f))))
(br 128
(br 100
(br 146
(k 9 13 0x236a514ab511b9184ec2d2e5290b09d2bc6cf6af08492f271af1b4d885a5d6a40c23ce71b0e69756b3c5493a25c81a369312e8b5690b4844b9173f217330bd4487367c6c918be42d13034dadc26caf13685a5d7a3d88b95f2740e8241c8f89b83cfc3d8ad26cae0f67f4be0f270f6b2a82af478b721c6715a2dd375f11256a0c2245aa6cce1ec26d5245cd74ad05165701a5525ed064e5062e26daeaf8dacc1275ea052e5289741c4291b44902bd2953615940a5c2b249e829740834c1d1eb30e6a54a8678f64ba048385d594caa0cdc4ac6d42bb0b3152508ad2ccbb4ad94ae4ac8b0b29954212ca12cd4abb97857a8424c6f21d66952a6820bb4aa94af20e21d2753e36a912a5791224e9583acc04796759a59f6899088da3d5223c51cf238accfb4aab4f61522b27b52a5414a65225075d95ea10973dab44a87b56a0e44ace16c7)
(k 9 14 0x29b1f1671711e4d97611a9b5b89b5787da6d671b22e2ec52a9aaf0c75292a42acdf65952f0b34da156a16646d9eb545c8d99e578cf5dc22e7f0b63bed5b210ff49d6a48c2bcf6c72ee660a5254e74d1fe63d942ccbb42831ecab34a8ad52849b3c5052f47accbb5ac9e122bc93acc5292759aee2e2d45ab3cc7136bb0a08d791a1435e46b54dadc48d6e2d4a56babc5a81ecce439245051749c828f2121b443dd682c707b3c8da1ed1648cd721c9b338e2574a834a3d4ab30fb6787da3c8322d8e18e45d5c7b10a31d2b4159ab6373d00e29746d36b7236a28770f69b1c4896babc54acc5792e21745458976789f9f48b2368f6394142566ad3a856b3c1ec838f66f5483d90e8b11b379168f56b1c4798e8d88da3cc74588f2cb2731e12b320e24f0959aed2a31cd715e5d834c6c7f923a79ec5d2b58f33063a55765982ccd2c756c254a25cbb12e46c8d9c56e9b08f4b88da3d5e25c23d124b9c536d72a685a8205b2eec24dc9c97c1d1f478af2a626e5e670cebd067248bb418dacc91a168f9238d91f46d1e24d9e47ca5c9d1b59ab56b2d))
(br 94
(k 9 14 0xa326c28da226633e3614607554dadc5b91b4f8358b79994f67c6d362671b57b5c1726b1378ea6cc709d26e3ad7998951ae4accc4492a52c242956ed116e26ea54798e0a289035a951e4e9a417667cec91d8d2a81a68c7a0c965a9722e26c59a142ccde2bcca46a54288caa58d846d1eaf2cc246af6b8975990b1af2332d543885d95f1f16657c6e9a9512f8da4635cb32e87328cbb12ac71665188db5d5e8325e9aa5968a525c5292e9b2125da36cf07b5287b51885a055ec7025d1337848b2a6caca82899384ad0636b318e4b91b4d89b14a7b24d5ed792bec409414790a2ce460ff49d1ebb35cb38b844a3c20c28a6e46b733c5289b8469247391a2536d7126378932b8af4094145c204af3747ace361122cd036148d1f15b5b8504514d93f23295ae679371125052a97c9cd759c6e5a2135320e93a073716e6785759891a6daf1b25e408e21666bc245da66fba98cf08184acc9f9b8b327e375912e59844acd1e9b86bc8ccf126215364088f44ace374192899a5ca30e244aec1c51e4dc44c6d6e9b09f2be3625b371233691252c6d36d726e389021c44dd1e898dace3ab5)
(k 9 15 0x6587d2e4ff5da5c6595f2311b5d822cbb96a164e6369523e35e364b451c6e72892e56acf12d45c6895267c6d6a1a296c6e46b70855d8bb678c502ed5ad15b86593645a12b708b5bab4ea9796896a2d333442056f252846795e1365cd54d15b828da2b762a36460abcdd027fc1c1a31b26e46d715a41d02b30459473f40e0e54ca32b5121944fe8a47ab52e3fc68c6c7fc1c23c479fed138a5cb8a251a2bc51c1c5794148d3735d468913f4597654d969740adc28cca24c9747c8da3cb3568892e51acf5ac7442c5d2b5f63ec2cdf71b48c0f31b7dab67a2cc24c6f32865338babb2061ee372312f4dd122851b1428f368cb35da22cc4bb2cbb27c284b39bc2d02b506d255762664de42bb2bce62d4b32bd1e35ccb2cc5192733aec3dabd020a120495998a190c2d8e1ee36fb928102bb9b8b314f3baecaf35e362bc83aedfe24253e372f21295c2d8e2c6c73fc56c7c5095b090e6638cb2849540c940e6692056e1a58ed14bcb49984d95e62a353a0d15ba3636256a1638af2b431cd799cb5ff2309765937102a310e285571eccf1b5981ed022ca741448d90d1445e428fbfc6bc6d5e1431b149968469de3651643570ee486da4b4a2c86ae8111f96895286429b92e8bbfd764941e4d23dc6c4b4f695895a86430b63bee9a292c70892b58eb32129289f2050a096c711624d493b8fe651bc909cd5a26771525212eaec4cc95c6c8626633e3673152ac9949fa064a49450994bab517606a8b1bd8e424d14b909284d10a932ad4ba26e8b14f1fd1637b1c908692861218e6968a5d5b2d2664cd253453a16a68cfd271af337f8c53445995ea116e598ff146656bad636196121569fd16a163c8e3aa5)))
(br 100
(k 9 15 0xf6bb0bb4aa42a5042d047b0f6775dcd453d665296a42ca10733d8c718ea585c86aa4a4599163db1c8dad45b87b639131271b679ce6aad1665094a1074798ebb10b1c58eb34a8b31661cc3d9dd76a19acc42dd0a215660b0a052e52aec0d2491ec8216b61408a696ab2d84e2b34a9350cf8d98e2d6c27116a39a8219e6391c2bd1b6b8691858e733dc84428c752ac55b3d11b4fd5a588b54b86525685a5c52d0b536c213a40d2ea60cb4b9494b8d9ed5e131a9a16589212f4814b8b138a6c2c50b4bab56e1630716a97294478b0a052e52a5412b650ee3fa943f91f07328a9a4e6504fee74753e527712a43e53073da85760fa7b0f64bac4950975d88388b1fd4abb32845ac656a11621632b4b92b29516544264c3212c4f6ad6389d2d4b10715b97658a6c4b863cad161fd3629e8120e7b08b2e863cbc909feca655da84498fe484594b8712068dc84e62c47b63ab59e12a2c45d95e458b6a1254cb291065789b2b4a1142952b89092a870ce45b5caf16ccb1b12a50854cfe951073d8caa1a78536c2950bb83ac2975aa043292e5694a08722eca6550832a84811c429f61408e27b4ab1c294c2254838cab540883a54e22ca6558a3d6725)
(br 125
(k 9 15 0x4b95e56a64344cf046e9ad151b5c23acc3fe4ecb428975aac4449a211b6bb456a133313452abd25e988ad11a959096249c5652e46b1da2a505da54c54c8b0a0456c841464b9a58ed112a508aac855a68d354a2544acc412eb55db457b2d0224a15995e2b58e7b0f613731e5a32ab446d375aa264242d2f18f2b1ed43595294714a2ee8f5346cc70f25a8d726cb53887b508a156d34679661fcbb2bc9740921204659b8d78d8712b495a844b9426563d6562031d1251b2cc46b93612eb54492a1474bd66a8a26b2811aeb15ec941fea325d6a25c4bab59622450a5d8e242526375b125389121ed433f23663cc55e31c13e6e235fe504ff63a244487156a5d7622c972bc42e6e8dacc15b217faec90828a2662292ff4ad42285a2c752897262d70859888192acca091b31e62950a3638af1129759ae426e7fa5d76d15e8b32d45a8a54f45ec9566891255a9413fd76a110210f1b49ae425ac7908e24bca152ab59f35)
(br 135
(k 9 15 0x40c2c52c6c2666252b142165e9cd4a4bb444b8975c86d4c58a9316a11ed152a4a14a9724a5cc1c3a94b3129a6c2de36284970a0b156e46d0b5ea2462942a54989aab4bd126569a292ac42c55a2769768a94f6c70a14c97a285622e4ad13e95234264b192a6aa13d84d51e8d20431682b722e5b8e64d51e408a163a64a093731e6268af51224abd0955ed34588b934468b151a50ca44495a5c98a2dc92a7da21ec8150c760e126b115a5092a344cb291623457a2f4d15ba3c24a9f4a89aa3ab5688b516b5b25542811425692ac7162b94b812f25409329504b99562ad11a25616c523a23a931fd5a4a4988ef1b3da854abb0344a1838d12852ead9490725c93a844952a50abd0214d40cd57204992ead224d18e9a45c96a815b8971253cabc494fa263354951241d8ab713526a8ed5642a0ab425c7b5d95e2558ea11073f92e27b4147ad53234442a84b515b3c8ca5acf4329a22b2a6cdd293fc956212ed1284858a13463a7312e25e3a65097689422b4c516ed1284e62bc4094268a5ccb291a29d16a3d868c74b132a3c8e96285858942931a297c1850e4b0b11e4bc74ca204d1112793db1d4acb16e25327184b90f2b73a89aa7a0b5aaa8441d6ab920e9ea569a256c226aa1428a192a7d0225a32a2447ad44ea3642cf3312c25864a16b2544a04112671fc7b4083dabcca4758ea1528095408af19cb78d91e899e84acf4975cd04214618d973315e83fd54aaae456c7faaab45684fd6c7f172974294b3d15a25cca2b4a125223d37aca8e653fc9562b3)
(br 90
(k 9 15 0x23ccb68a9416e65976ff68ac44a8b724ebb68af412baca0495a8465b454a1f5591025355968a3c689af1b58844acd6116159d64b10a325c8f5b883a3d76d15ec947f892a249519eb9408ad15aff2e642256cf2567f99e990cf95a954216e5ea5c42e367f996a568cd42ccad10a56b3ca4a7e4b99e9950824d0a56b3d7219e5892b40a84b90ba5c8751755a6288b8b36bc6eb7498e88ba9acb12a3fe4240b5c6baf440adc2051e35dfe5ca5c08f44a057ab312e48446a054659899568815cb3e7b410d1528d15e840d84d12c42f6c2689631b0d76896317a68cf2c4448b967a342cd12bda085d314284b92b4c5a88892cc50b3e831b16617ab3518d727ab38d834a1646a2577170999e95b210a35b927177174b90b24ecb52b466a33c2cd0233c5999e655083290b3991ecb68a94589a2bd047b2da2284509b44797623d966bb45622c289254b105d4794323d6e6bb457b4d0cf2941aecf95a04bda889f908b72f465a95a33592890a4a89025c9faa9a4992365db3e42ad1ae1449367ae412b4090eaa2ccd72ee928ba84399164cd2e518a565821a5ca6aab075d89b224976bb4468b163b3707d1ad7625ca5658a525c4bb2c2f47d4baeda2294bb33d424f525599411326794aa105b94d5da5d7a52b4411a81284d152a8225e93a0eb304bc9d766bb457b61478496c2811321954aa102ed9ead8ec8425d7625c83c756e0fa97040a5c8947aec4bb5d7a106690ce39b2d4ad19b941067a6642ad31425d0733d3252a85ff2d)
(k 8 13 0x17a52cc44c57b25102102bb52892a057a950cf3a92509a906aa754c9431648f528e2ad1965d81acd2a55b92524ab735d7ad116632cc733cbb4c885b1cb325e85aed4d06f5dca463849b1e532b52863976658cb31e56a50c72ee5e25dae5d0cf296564ad02176639ae5d18ea568ca432da34d58832cbb7f840893308bb32da2b132d543448158868ac4cb25116658cb07f45ab41fd163452647639663fd76a5034516c72ed4ac58e81dd2ebb2cc49d25a7912175725db3c1fecf5da344fd316399e11b988c7629fe895da641272b639665da966a2542e92a92aec92acccf1768d08b25d96678c54d58e4949557841e527b044b1d8b4112a83bfd76990976588b59865d4c41ec3293fd5e107b0a0442d1d9b89bd865265090c1eaa4a6c220692ff5d8cb0892b4deb322c5263a6519625d495dbfc499172b63a965aa1)))))))
(br 98
(br 124
(br 142
(k 8 13 0x32cc72dc21cd75ba8c8d9960e643a8d6eb50a3808a31165aa2e878d9274bc68cf488849c9da2a384aac63828c68a9f2f80aae4e1a298a8c939374fd4631e5f018dc8c41c55cad5e2745493aab6b91124e30b454a49ca7c6c3464a49e22a51730e29cd3e365cd4f3464eab43893a950709324aa5509a30997937117a89a3271565bd07157378885da7cab295a3099eb4c4e9665d96e445562ad27222bb5289d916a52bc5295eab15e2cd4abb3c82958e29da73b1a69ca2c389113455a27468a36721a6a74251742aad0e08b43a6445a36a72d44c4ada9f398d916b705ea3650a4d3246d4e184a145b1c5754abb18e5394f2b4b529d0eab0ab4588b2ad8e5db46270f)
(br 158
(k 9 14 0x6383da74c757c8c13aaf648af69c5c3eca30d14eaadae08194beca59f65db2452d76ab5785794b29146538c15287157a7442946154413c8499e4bb5787b1926f21d4aab698c919252b4e0e15e5db249483ea6460a958efb0518e6d72bdf618e264a7345ae57c8c68982fb24aae27270fb22cc75988b5b931558a70ce262796397a64acc45adcfa4a527253131138f8819492993db47d13a0e28d9498e2351755cc55e18e5db05111a32918231da23465313099408d3688ab2ed83270d645d1e346523449397717558ab2228d1327963cc54b0f05bd2e262ee2e938399116ba8cc71a234652a0c9e6e4a44ed2c49e7614a7fa585ea3c9d3cacc9d893adb1c16e529e652cb0a72e96e5e94a07147abc27ca27346aec63a2e12652d6c5d8d139d4c3054a21c735bd2e52252a0a4c94a942ee973593aae1e2ac9ba1eb3156222ab51b5c30652af0e62ad1192b1c4464a264a50e28d94aec5987106f4f94ac1176d19484f966c13453a1826892556274bd234a8a8260a6468a958f277d8c71ae22271398fb43a9c638c723d5ebd0bb478870e26088d68a54e69f063a6e618887311ac76888724e7324ec760a9411f3721d4a0f2892546ba157a14a2bca5b5c9d174451aab69852acc5d96e2355e26288a554e73035916d353927598a52b55e2bd768f036c454a1c52a0e67156aac88a759309)
(k 9 16 0x275a29dc6c98c3c5d8c934e2252e1f270fb9394b88a1629ca294b93ad4fb8d898d2e1eaf24e858ab88b5c3ed8e2d4d15b821ca563bed3a3eca71f6c7073a09a25aadd5a2ccaf31cb508d2629d2b45684394ac74eb46462b682ab15e2bd76c9057d051a4e863a855a2ec2755652b1da2fb939310d12b556c70ad8d8d12b556b713a2091224d5aaf0559774f608b768a961f130a7c4d42051284c1a5a4e978af156a72dcc789d3c2ec2dcbbb6a668252d272ee6244c52d1355db622890ab2dce644d4b57cac6b8c75281cd473743d6e10f4b44c438e67112f49d0ec155b451a1ae57bec1ce26ab28493a56112af49c449cedb11043aae6e87b044bd564459252e1f3114a6bb453a176579565ba84d117639a4f2f10f94887d245998f378d8559fc565567db1e4e870ab27e4e13f27ac8ab4dc49daefb49a8c43855c9c38a9d764a45d8e71b5b8ab6b85d8e70f24efb63c4d5b090c98581e58e4e90ed38387dc2c5a99217aa308f5ea548769c1d5e0ad31caf7d9930b6b879284d332469cec42d8e2762e5b94f2b42b4fe85d2d0e17b6728298c5d2a2ac8bb4c559a65ad1546af17a0ada09a2b75a856add92282ad7dc4e360792b5ae12a44af55e444d79baacb508d9fd4a2adae08f274f243d2d5e14abd5db24aca36102bb050a8d3ad7081a0881a5abe2e2f4ac8ab31e82ad89becac8a514a35ca55eaac404d1a5a762e52cab0fa5e93a55a8e222960ed3938b703c9c45651251284d14e8d12847928d5a5eaac4e92752e222dda2b50875693a3c94b2ec4c912c78885598e27eab24daead50bec5e91111657a855a444a14eb244bd56284d1528a5444fa1e4c944455946d15eb4e1325)))
(br 132
(br 142
(k 8 13 0x49d0716f372d49f839c6c30b1e6e18ead26ea50448e2ad3face4eab14f41cd152b4c599762ce82688529671b31c5297abb06152b445798e4dd7649d6741558b72ec2f52688d6c5ec1c2ae6a157494c8932dd7ab305d9e5222ee2210e4eaada2a5878bd12243d3721e2221da2a569cf44c8d7176b717707132b35a895cb4aca82968852eeb68906180873185a20d230b465aa55592b1a3272b6294bd4f6570769a8c24ecb0ad52b1d42294266926f5d852b442654a29577015591b06152830a9556c703ba9556292aea9542bb9b856a44958639e55aa107f29d5aadb44286ba2854a5e8a568c1da72f)
(br 158
(br 100
(k 8 13 0xad1aeb710e445aeab091186c252e22af0d75597624511579ec3d916235a61cd6e05d6ba2c39a64a58cb93899144e69d0a285558712755d0a5c453a13d226d222bd578951560f2a72acf6bd5dcc49492b3999632d6e0f648b2c3d8bd46b4d5e11aaf11aa714ebd1293fd4e955dc1c4451a122444c28d1ed5e4446155869aac43abd96095b0a444ccc4538bd358692452b115da9497843aae2608b32cd28f0b543aae1e0d28f2ac2b652478a5559fe4e16a670c242a2c45e962550a2564e1b4ad439fe36294911414985748891294ad43c6c15a691ecda5ea3d5e0a0a632923eba15c8f4a9f410a7f8d89147af576b3)
(br 94
(k 7 11 0x236c70479722de37413cacc4a823d67413caec988bb688890f6650c21ccbb27d132d2620c2af17e7e8d8888510a878892156f312ce82ab18e1563fd3f3731d762ec88abe7e222bb528bb49c88a9c8d94193abd66fb068cd49bd642e927418d937888559468524f4126451c4662256a311a23d76505113dabe0e13331244558a2d109f96c454ad3)
(br 82
(k 8 12 0x252c112963b44a597711036cbc9791746cd529608a305d18469aca52c7688730d10d73f5ba3623371561a260aac79348c14f8c14684ea642ecd24f91e91304d1948651cc4e92aab1563586b638955da36230f11b12b274a5821468d2b20d2469ce52ab688599566398419435aee8d639cc46aee22fb08ba349f21c99988516896313f370738d86d93a1d8212536ac291116438873d843c6d3ec11121572d308c128b46b209943a441b50ec109f23e6e1650ed1948184ba44830b1ce68d1a2a325a9a9a25552d1128d39845d1b3522ed1a5a1e22d3)
(k 9 15 0xad1ac13a8da1cda28da2b512a2cdf641c8dacd6a0d760bec44b4c60ad4ba9f095a084492a25a8921e85439b49db2827d0aad07360a629d0874495b41166544dab59a89d0bb44a7c2c9946b982b517660a63412eaac4fda20874f90ad39891b43cd32561ce3622cbb87adc22f371171a36f43c3cd234c3badca2ab6089110e4889f388ab2de1f3121e35c872de7ed11761bda605d21e8e6d10ed114b54e1e9b90f355583586b369a30f5bb06522b4215a65d96e17436a1557310a5c3d6f071a64d57608996c871769236d1c5c90e639375dcd556061358ee2566b36aad6ec1a082dec17dc6d030c143b4c12b376090f83aec608da305a252d1b304609ae1eb70736b9170e7375d843dbd170ef5b0d6439b443d0ed16096355d2d10a369a2d31178daec3456f4b12a43c3d03988344d6b72e431cc25dabc5791642b5c3090a879faae228d069c1cb3b087fb4e626085f304b30ad29e0e60b4c839670fa08bb12243cfab318e5587d378c72acbb2e8ab5bb06922cc87cc46991ac1069aec2faae6214ed32d60e1f5662ec5da8e73166c760d047d85dcb5560e6ab18244aed1a35c83aecb35ac452a2aca0843b4cbb888a8c467e8911b2f8ab8788769cc427df643acc16687878d71cc51a1da635c735ab066a99))))
(br 150
(br 93
(k 8 14 0x1568d20e59a6423d6623e0ec915a41cb34caf493885a84ca7f92742d56a50aec1d322cd0764868c957a2c256a8501528ab0e260a34379fe2266a9924a4caf483b244c8ab31e4a2ad82a535cbc4f99213f3749d0739841cf6a52bc6083db260ea711283a7dfe44483a648d2f4598b52c234d960ec9479111fe7b0af889fe890eea555848942c9192710ff296c258602991324694ac11534fd9325978d153c599115287f9a69f60cdc50956639672513231d4a24ea52f5a629c3aa847164c1eb2950c74c92709bc45822233749d4a730893394eff1254051152b1df622483a347fa656a31cb70c19b8c1939cc568eea555a8c5ba0e3251e099599834f14aad19287c1cd19488ba4e7b22e5ba244c91ac122e444c12b54e17a895ba95561bc9311144a0e731f45086f112ab88a958f13)
(k 9 14 0x1568b0ab4aabc294ab43b4c1a2c7529828390b41d0e731661cd5e24d0709923556c11426894f345f6444d130556a563c4c959070c752b464a45c68a0f254385ea2eab3fc22f574fd5645da64f03454a60b1e1673518a3056c2d4a49556c720e60b4e5e1f6b310f94adc5bdae21cb78794653d5e2ae87adce6ab1a2238c1a784c91b071565bb044890b509822350b68a94e6c789d74599a60c727d4ad3958ff17a52b1df6264c913ea5658a522257cfd5634c52becab1562cd32282b341d9234c9352b2d0e34c5298226ea595aac4c8c13454a5ebed4631cd31a6cb0992959669966fb06924a876396634529608c7132b095b011a6d11433590ec152aae5e0a0accbd2958efb14a6084c93f88b1c6083fcfe236f1832924aae272709f609961ec9f08755b2c5597a5288725592b33f89f324cb1114394a21d92b322260992b710e6baad1629c8710e652d4183353fd1a25347183353fd32d711a859fe22685b048891b07399470418d639a35a244d130b55add462dc60aac26a36add6a25557110c19a9411832910e51c456e8d14e43860bfd2950844c2d56a50b7125251131155af415caba796a41ce60f69d2ac59ad4839cc3d8aecb3c8b50f62bb2d0ec957852aac52a9c5794e2bdfe29507478a555a5411f073054e578651827323d4a4c4a511a3454ac155a1c7f92912960bfd321ae43a35564dd075e8a4c5d27112308894793f371568752a8da74b))
(br 146
(k 8 13 0xab156a1049c1d42ad113879a64a8b33ec4bd1335e62ab2d4ad9aa644a8b37d9a644c95344369a2511139fab5561566d3445ba0e59a756b1112f56868cac3c9129588968a74518a1184d197ab5563444894268ca44a626ad1564d4f29d878a120288a745d88728d8e41901559013c8c750ab5f64acd126e94c1c1e65e4be0ead69a945794e5994a20ea708f83acd2a254af2dc35d56579ec43a9425597074e828596699672f14a202792028759cd55ac90c74a863cbc4e94a44945564452f18e59945f628d0713e558a52154769698879a73115669b4441da7593c8af0af2ac2ed4e559ee9f310775da945dc1c558a59770747acd92bd)
(k 9 14 0x3ecd32dc60aac988ab34d82a5262254e22ad0ac9044add6a16a6944d5652c3ccbc89c3c59bec59ad5320d727087a5c2d2f2270f20268bed4a0899ce62b7131a592797b2d929d0d1444688d31418baee2289ad880994b50bb93a274f12788ada890439c5115596ed19f8bb22649cbba0a96ab18e255135dc3c34d462165120327a58d317655c9e5f4f0b76492f10a889934b69cac5d851c45562ee1e52c732ed11215a6d198851adc3592a51aec17717519270d63baee5e216b731e2610f4b4be6eab12740d4b519030a368d2d135bad44ea266385bd1221da313559135dc3c5d8872553e1dc532242f8d72f55832d74aec9d46d360a345d8c726ebb558d1445a643c40576fb22268b4c88a02c95282ae6f274bc2ad1268c4e7e11344c442eca35ba148d8a388cdc4dd765592a2acbb346270f1565796e12b4f5db2413e852652a27c4fa1499978991852712745cbe8551b4e6210b3c9f6558ab64d3c5047944e1e7da2566bd0b716eaf9f8a14054a245015991746c2cccb9b89f7dc9c8d88dcfd6e45c404ff276581fe23171115a9f71b09f3fc9d674b4396d14a60967371a74924ca4a03270a55d9a71797859ad4d31114487321d82ab2f4224ee6391124ed1405f645d2769a9546112871cc5997655a823051b0f14a59becc9112608479568759ad626ad)))))
(br 128
(k 9 14 0x4fcc10a2aedf6a50ffa59923fc4fb05a7171ae6393b53d7234cc77fc8c9191f48d7248daf032827d8ab182d32ecb359d2a34c59d04fb51846b05318b8ab0d11a33750556a311a5a846b4cb5608c934e634b888af34c2ae9e95156a352e4727059a6459af5f620e9910751af5a627455c444e846d5ab341c5693a7b43b24559a618e48e36d32ad46bd5786d26e63ab41e53a17b318da4eab23615a5ed664efb1271dd075d8cb2bd1e46d275590349d3ac95282ad7a2f4db3f0da16a990f6c94e8955ec8c49d5623693a7592a517a444bd368ab1a6bd11b5391b5595ec93d893aac49d034eb254b4f0a58d96a2f5a6d16bc944a95248cc12227b236305232367b88b5d3220eff5e8d71ae85aad4a2945d95ec90a563857b2cd317aa37fc8c2bcc7529af0b1fe1af2314e5da46ff4c9233fd7a24a689f74d528af1fe1ec532b54aa70a6d724e29caf2969e56a1d931b1525e93e27cbd578ab3ed4a34c6094afb2d5fe0c92ad762ad8ea515614f4f16b075dbfc5a956af4a846c83a3c9d6494f55abc9fa6253d8283bfc558af65868aad8ea543c4696166994d4bd1968d91b5d8b2c6e4ea504caad8e29aa53046094f1f5dbfc28e3e2f42a69aa514a91956c98db5e5f2d16a32c5c9eda626e730a5a7a0636099205a71b13a5a9a6cb04ec46465994a2469d1e55aab9385692768cdc63a4e31e06558a8a92652b4a8b4637230639af234c893a95410c78189993c8c4eaf435e4606193cdd4ad1558d7344b35a8d12f46897b1b20e3d93e559235ec9da7595186598e0ad3ca957614b1b9b8174cb22d4ac791a845da4646cb959ad4264d152868aa463c0c568ad5a8c732e9e68c9e46176ad2462b41ad529952d3c49d4ad196aae5f1d)
(br 137
(k 9 15 0x10e49a349d1a2bd0872cedaad18e6b9574fd6f3d0d7688d721cf60d1ad976b731cd74494a22ca959c74468ab16f4b9e868adcb38ead42cc895b8bd2b5ae0ab52d4a52d66a707da58aba0adca0b5e7ac91ae2ac52ab4bd2358e0ca55a1c1177759a9c6097a5594a304a546b1c157399fb5e7afb131448c1b68af1a33f2cd7a3055a4e8b35a8ab15eb32ed92282ab07b578a2af5762bd56c992c9c4ed4b22d8e28c5eabd1b054cfd46d70813fe2e53aec449825997a594a95bd0b1522173f5d9bc5da354ac77d8bb1fed723628e96344ff5dadd6a22c45adc44916b3106498f635d1614f4b438a724c8b23649c53d2d1eb320abc5784a5674f41cfa29d07398a5c5c8ba250747852e0e8f26252e0ea77faed924fc599829fb1c36a4645e62609172965dadc4596f7db1d12af1160893fc5c4a91a45a9d761aca714e8d42c45912bb5b83f8a98ea6445a9c5d952fb494538b735887b793f85b458ea5131ab931938b510ec70612c95221da2a322e7ed71ae52c4caa58e2dd4b0a760d3c4c96f3f5dbfd572d)
(br 81
(k 9 15 0x2362e35da2262af26256b5cffa0aac7f88d6bbec131b3a35ae3edfed31fe6bad4345ae1ae91c5c4c8d745d04123469cdaed1558bd27e52bfc4f8b797556528515a27321468ce51ad77d8b90fba2abc2166a11b39215a2d70bd429172f696ff6982ed3eb93fc2dda29cb5d6b3d1a21ae35d529916e1535b5bdaed15582ee7a892cc59912a9246d15a895a62a93445e9a33d69c7431e3a29ca2d3ca2b45ae494d14744758f4f2e4ff5589f3fc6091b91b5d6b0309d45c6bb442f66260d044c8a548da31d14a35cafa0c9556304b313f251671d5a88b96a68aac688d18f8d198c6d2b14e8bd2c838ab68a571d0529ae96958b995a7b2243d8d644a95572569c9c256a9236bd14f4b698d32ac69956a92f469956d18e8235a234616549175daac31c87689174948754b4c2dcd368c7431d1734525558959572569c9d4a1567d9a66117b1d1a65b93d4695634cab5ece48ba0e7d96a14ebd98d2c4ada65a957275782ecc3171121ce626094a9927a46c1ae6e1ae0f4b8bb4c5494b5b9075dad410ea52f6965484494b2b6385f304234ce63a2576fb7f84c94ad3132b52ac5a8690ea5298556950a53289924ea56996a07a8907a990c2a555b4455912237172acfb52aa417cc12727b4c8a9528688a554b4c344a94c94afb3e852cac959f689156d1236959cc488d198ce51b75039b4455cfd122641cda28d608d32ad4a12a68a64609173ed121f5a28d9ccf5af2d)
(br 74
(k 9 13 0xd1504aa91afb1aeb53244696a8b8659ce630f0c7274af558cb648732bd6b27256a18b317252aec4696aaf8bd2c649ae32ca5abc859410c2bd57aacc9878a5abc9f93a0b7a269b4157aac2ad5eb51765593ac993c946b8295765155e2bca76bbed1a14a6d0f44598e22eff5da3463976578d745d055613ebb3fcaf13e1b556d75a8733fc4ed4e45c528f6a77faec3d90a39956d7648a735c5c9feab1fe6bad60620cab176c918e176a79da34458c722ebb4696ab913e45c2ee83315594b4e47d94e8baed1a5aabe1f3d19222c55aa52707393b2c29d9229d56bb0fb4690b2eca924a68c9d56c7528b52ac2654155b1c5288f033a5a9d9213d4fc1d6a2629f31ca755aedfe14afb0fb5d8cb0cb52bee968d2d41f6a7d64bb4488b94c8b9890b52aad5e13e57a0cb50a91b58e579312953f45aac9f94a295822d48da9caf18e57916ab9ccf5af2d)
(br 67
(k 9 14 0x1522a4d15a8a941cd169c746399624a5389d2cd6a2d55268c75561564fa743d94a839a31d69c9c8d8cb9395e63863aa5f62b4892946395e93a042958ed10a63fce22951214ac768aa55629c93a7cab294529b483a045593b49d4ad113f3b87da9512264368faa568a0ea969cb4173378da4e988ab1922bc9d5586b1ccc70d69d1a24eaada7279283f8c92ad1624a68aacfb6388bd848b9f68941c468f649d3ed169a946388baad0769bfc9885a9f73f16a53c9d17b08a72d52514afb5693f11a184a94d4f6a5a78b51253db4c45dfec983abe5b4b1ae48cab3ec468fb528a5228ff3689f3ecab40d2d5e53cd11a27faac1948d52bed8e11a7faac3693b46902af1fe344fb398fb45c9db4696a5698c7116b723a29c9f6b89959ad43fcda0e6a76b8a5abd66c90b5324a5578a76bbec13f4598ed71f65abfcda1aefb5048ecdd4b9a8b51fe6bd049f0b3c8d4e27f235ac7502ab0b54f91714afb57852984408dab55586ba629dd9d4ed38d829e968dab663a344fd1aab14b5788d1a6d13ed4b3b02e51b60a2d1a2e566236a7698992958e52ca0a2e6d558c768cc45c98e166b51a6d110b519d840acc359a2d3ad8d31a659ad6362cca51644293a2cd6a81272d155c761f3d)
(k 8 14 0xb318e69a9cb72ac639a641d175d86998e9dd2c538ab5b9cc9b8a7648a7699f6bb8d863d2c6396e7311abb0c22dce65dcec344e65dc761e14e63aac29cc78eb4c31e9e68a3606a505da7c112306aebb4fd3c5dc5c59976a787853a2ebb5584748d52a9da627d6ab91562ada614b12246ced4ec934cab5d8fb0a7282b75d8892958eab14a45cc755b4e361a2d381bfc638a710aab69848d0652adc23646295f6295a611a6d1ed92a70737d8409a2c15aa7c5a8e645d0aab8d8a712353b4c102c14fad606d7))))))))
(br 94
(br 132
(br 146
(br 74
(k 9 17 0xef0b27c52d4c42d531124fcde2214b014c4cafb2b21017da6e96d64809a33507b96c451e2a6accb48940a5c93a6e49d3e4d454e5b1125a1ae6f594b8afa5c3da9d4a112529f2772627c8794b519a6a9ce612f2d12e8f57aac345f28392eb508f488ab156919881f54e8f2ae2214e7b2950715640a5e02c91024f94643cc93f86495c2c50183a3c5192e5aa04fa1373f95c64c1c58902974d88f27c4fbec2b88cbed1e832ac4090747b24259652b90255a5d222168090f464938aefb48a3c464b593c6c16a7d95ea685a055eb307b68a220f2f925c3d9114b95f2d5583d9f2730797cabc4d8e65890229cc63796f3d93f5590b4cd3e977d8b11568110280acd6a14e559ecf91378189140636b304dcc69b3989b217614093f2034b55a5d92d70ca25e85da54a3c9592de3d91385c44ac8971ed0b8887b40aae5a4c45d8f685c44b18781cd2f25f01a6a04b18c8bb0de970ad4b95c44d564448115d2f0b099809225650225c73889ecb17d90707355a5c808ab48a9459c20b5cb790f9e9ce221cc5394a598084bb5c734088ca0ea52ad227b64b1c68847d6468cd464a672f4b855b242ad933598849e5e8f8384b4d264c041a51e25cd755959176a39a4e6d12c69a184a38ab64a44b115649d3751ce617c48c9c73478ab6bb45f2d3)
(br 88
(k 7 11 0x26c67b5c4b936b310331d9e46d0328d660f229ccab3878a329aaf166bb07b6bb1df61947cb5da629c83a6c67a3d6a7d0ab34dae2ccfb34c699f69b12e7d9a6d732847d1c938cab45588f5a9a625cab0ab4bad4498ab4bb4daed1)
(br 81
(k 8 11 0x2364e903191113ea02b53ec2dce633c48902978c89726280902657d96a14a650a5214d28f69a6c26df61d485276322056a1474dbec41d02b506753c972d503193e8b5222fb464cab31667d9a6558699f625c3eb3e6e654b48ca16022acd30ca31cab88becc218efb34c23cd31908f4baad22ad11e2044eb3c514e640a5c0ca9767a3e320e667a0c9b102214e61e4815da3d6a4c5564c425d2752835c9c9b42a3da6d1)
(k 9 15 0x192488599036bcde227d16a55893aedf6445a6222b507f93aac48a5d66890fb2d54a4e8a520ebb6485913493bed362749732440ad42264eab5989f2d71d1a65ac0c6789fcd52efb09d2169b1b6bc04275ae4b52e2dc4bb5d5624e8d9ccbb2dc4eb5d6a112ab295a6d103e512b32b5223ec55c3c1ed8e699767d88f3ed56ad1f6818ab87acc959374fdf6d78884b9ccab2ec25ce6d31a65592ed76882227f0fe4796e91096565113dabd6689048c6c27e228f599f42ad2215e8f0bb9ba0642e8a7313e489274b91e59aae22ad0f925ce6244975589f156915d8972ac9f698d31a6ab09fa6a5daed1a59e47d8c9639560e632bec40ad4529313eb257618e5dc04639a655a455a0bb4793749d56d368852cf69713f20240994ad4baac68b4dae0b55d8ab295a62ac9759a24136d32ee6e4098e7d026d3a11f4b4fd56976b897112ab5984dbec29d02b502d485b1cdd36c914aab5d8c914a6baad8f010d72ed6a35d56089939aeab69b44d6324ab1f664aecad156818815d8fa2ec9748acc56b5c69855b4daed13ccbc2cc7d88564cc46bc4488a047d8b3a58c93ec4892f4b5785a88f64c4577450c97cc6c262c953b1cfa06f2052ebb2324c61eb71765598e26cab262349f2bbb187b10f98a6cab0a2408af88bed3aa705bab288a5e5a25c818c893abc9aab2888f2977d855d1d5387acd1223291216558514e69731d922bc55aec418e6c77dc455a13a9721e2ad2eb716a16e4ba4556bb16a558ab4bb5da313))))
(br 154
(br 74
(k 9 13 0xfb44d042266e8bc4464b04a68ad48853b244b839b254f6760c643ed4e9b8ff4dece4de4e14b8cbfc6094b378bc04558e618319358974783493e4dcae977db440f31b878891fe1966e5f0ae977d85d11aa093f111228555860a9c9964cc480839c6c39c5da246427da280d35121194fb454a2833d29ad14042ee0250da317122536021cda3194b84654a68a5c3fd2ebb1fe39a7d82324a097422e5f5195626f414fa14176734fb049ba367fa6662d31f64b91150435b067a21697d349114ac18c8b5bec3ed0b2eecf1980885c44648a569a64649a6c198b1c88a022ac8d3266225cd368927236639ec9714e578af6092eb518e1ed2ec929a60a628b84fb44c14c636d3b39011117d87b64cc44bb44ead70fb25e8210f4dd1b5a91b64b043d93f1124e15f1b87d067a11b33becb291b2e68246d3f0f236a7b26622e4ab4b4c92d45a993178085d92e8090a8124412e574d825d6a8157b0632b3)
(br 81
(k 7 11 0x1673113659b045d9f611f192d47f91ed30d297a32fb4d8b526f1959c041831769852c04914796644519233017dab42cd0a09121617315584bc2c4b9ec25d3632a32b37d84651ea50f21750a970b6a69eda6b912e5596a25df60e64bc649b873358939cd1eb56793746c4d89b39a371910b234e6968812944192e858c9ac172858ccc56e0be610ee8ba144dc9f529832710a4fa5da6d1)
(k 9 17 0x4c46b8b3a6f1b4db042148f2ece629b193254a26f1926e7dc9d364fd37267191563056b2745dae10ab559c042edf6558a56985050aab6b89724e8192eab5985d9a65ba6c5992746d364dd2e21556d75aa24428854b89894a7314142a5d56214ab18e4ba95a6b90d78ba4e35e3611b25d6ad724ebb7d8bb4cc20ce642c6e32214ab136b5295a6d1032a94af598658c8ab0972bd12a78858caccd35c8914655a25c2253e5692ebb34c2b5763ec2e95b1939b3da210f3ecab54e628895e1f7113991124488abd66890b3295221f6a533cb350c6988f559671788ab425c8f4c4b38c852a5caf6994323ca9cc4a194198adc93a9e4facd56b914e5593e13ecf5a87db3c2b4e6bb13ed342b467a7914d176598e685448b312eab08f55b4d7234da20ab2cd4a913455a136c110a608bb7d8a569842d0460ad42cea0a6f1b4db4cb39ae35e4efb9e848a14c18ca24639191957624e7fa6ebb4d8c71368ca5dae2d4ab59c043ec4bc644d956d3a68b32ac4d89755b4d0ab912d4652e25d9e1f65aa6d7629a60aac939ae9b25da6d13587da32970733456a1af194bb3c8cb1c0d289344ad7d8d15aaec0d289122d12b57615b3f345aeab07fa7cab24e5594a8f6889325c49d1e2952eab5c951504c111ed156b4cbb2f0b34289d26c4bb5c4bacd8235cb318235c93a36b3a0ad50f057b5e364458efb0b1c44c13a86b9d45dadd0a35d2724e9724eaf14ebb31df610a5108d5bc6cc787cc45da1e136599ae8160c651243c35ce6c912735e3663bec31d82166c155a1f49079598d760c655a216af16e32a5c49d2e49d5e63bec5988598c3c428854bc657225a7da5c539561f73f0f74b4bb5c4badc53889245562d4fb4daeda313)))
(br 142
(k 8 13 0x1a2ad44469855ade824dc599570f34e2285137569115c91943d66a50ab137599af114485da24cf68ad42943e4b744a166e404d1103598559a49120576858c8ab1115c9a2a56986988955a049bc442050a4cc0449e32d15a9ac809a22952d55901176d15a8b50b55dbfc6386b2cd76a58c8ad1fe52ae45593e23c9b5a8975295ad169cbc15aa5809a223d5617625c3e87325d1ecf2ee6ed15a8b526e8f28a528cf25ca547ab45288f42ae44b847cb54a5ab45a614a5aa0452c04515373e92f49d4ad10d1a2ab4478fa698b91f56e4dd66858ca8c7f859cdc1770733cfa6bb4e8a2cd3743c4b8ea24ca325d0ad35c835c97a2b4da206549ab43283eaccd7499fe858c87d13619ebb3e8976bb456ab1)
(br 74
(k 9 13 0x30dbc7d8fb2d696a30fbb78b5a5abc4085ad84c14453a43cc90af2d85ba5ad4fb47957270c19e8c1216acad5022d5924c45dcc63794b2b93f3d88a5c13e5a9cc68aae4e30501222fb27e47aad5e2dec9182688c164c4c958b7a16ab8993f9ec452ed720e4898241c7b3c90f2ad4a306261ec8ca1ea530444982324fb20288aad4b6f398a0ab30f0c9489594087315d831301ccf73b9ec452e1d43067b3b2b2fb0f28994aab93b1c398af4093b262fb7f81f29727cc760cf440897a5c9f60c649d8ab3093227d82a69f331528a6c64b095a25f618ca445d5224ccc483a4f014786b92e1af594f9cc8f25e306b225e9a811ae45c8ba4f4d2fa1e24f4d7caada2d30b547946186628088f2ac81688b50811a51e324c71a64ba04f73b102989d6c22876112e69891185561569164cc441e77010736996a55b44ba0c73fd2e23da623d56911ff011f65647347b455a5849b98e7fcc452e77014c8a51377d927698a7649cc7d90fa0a3268a0480a622052f8cbfd8244c1d686ab28e9b84fcde9631cab89cc4204fa2ac5739b442d60e0e64787b63b247fa5e7615eab7c839b1d371675387cf622bb)
(k 9 14 0x31c2eaae268912260c6447947011822ed4b0bb25c738898313183193e92f176217114bc4c097acc4d8252c1674b5792f3d889951207d5dc4434d565d8732ed466568848aec2be9613d889952e0cad14457679166222754b87917c889d576a3146638c133ce63ecab5d81cd92c10e71118233ce6654bc4d5b450c1938c1063a3e5e51c04ca08189a5ea6c65120b292f399929b60c64a5854dfe478e69b51a27310398ce64aec4da5e5e3ec9751c04fa28c1f4d6971f61aca34bb3c25cd61f48f51b4da22ac559f6d32ec4b91e4458e558c76496644617131f65989f2970b1763ed5659cf622790bb31d2e304d1185a62451e49c4baec48b1df659a8d5aa505d89b2ed1e55ace8216f136087308abb17625dae8d88897dc42ce5e51a26c18c8a0c9c4b8b39385d5dcbc5d93659a8e0211e3ea8c69a2619ea3a59cc4bd1e14b39a3d9e2adaf271133e8d67d846913448fa6b5b959445ae9711e448894d89f0b751d348593f113eaeda2b5)))))
(br 128
(br 81
(k 8 14 0x13109f295f68ba46ff0cf26caf2956a3451747da627cb345df691c9c34cab578fb236d34d8cf14ab325c8c91f569a22754a57aac26d2e46df25298e232835995efb0c72ae8211ecf8c87ca555e46c34a3c3e4de9d4db4c599f25782cacd4ab593c948d95625cab2cd4a4dc295765bc6d3615a68cd455a5f251763450648e0e9528e9182cd6b1b97a6c91947166a7a5abc639539b93a3ec40ad566a59385dc1c8334c2ee3e8dccc4aa644b8b746a9c4d94a2ec95976a725e9b3ead4b291a2553e25e5efb7fcb481a66968cf23623681a6d6f234686740c26cc791ccc4dcfc1f53623d5a137baa6cca3454b2d4b8b914ad155824acf8d9f4504ea1f22fcdc979988f3fc47aab5911ecf9387b3e4cf8da6c4cd273a87d1bd0ab915532a4ad1698bb2bcd115eb31f28392e9b8f941da625ca53e5034b452c6d6e59a6d6b1d)
(br 74
(k 9 14 0x5798e4bc651769ae4698d38bbfc26e3ed714e18ec94654a5c91f6bc0c2be825a992324b5a58fb504c92d42d57634caf559f7678f8fb2aca5acc7daec608bb98b4e2f271a68d94a34cc71563e5a65ac6d5e31ca0aacd31762749f6995620cab59c643385ad66364e883d65a69b29431df6559413e5a6166185f3595aabe4e12e9b12f0b15e1f4b333d6a4fc9d6487ca7452abdf61571769c9c5a8c72749b649a703136294ca14ac72bd5669867d656a13aa714aab2ccbaa6d931b6bc9447a3623d1ba58af2ec1f74b419769752863c445dc6c5d92e5595342d8e14e63c6d5f4b9888d9f4af2447da945792264d054723723236988fb0b3478fb63a5c23d5a5793ed31a2ab488fb176c919e494fb5da5c57aad4b4b05dc6cfa2ad222ec9941d4b2f9387da5c55b1c8d9f61f7191f71ba5b4c1c4fa07d96b11a5a7c7da3f2f2f9114c44f9329996a53d2c2d63283cbe76bb7f8ff2bcc72227f94a9c8c94ed2393c6c63923324a59392f2f14a68867a3cd115ea58dd2daf2d)
(k 9 14 0x10aab12755acc8d8559a72528291ad5359389b93a972068daac49d56d313746d7623da655966b58ea6c8b8bb8d8bb4cc4b96b030c95396f1b9d8c715663c0c5ba6e2dd375ac6e3a2d43ecb59baecc713a5a88b96a7f55ace4ea516e4c8c92754e3ecd32ac919a7339a89b2ac8ca9d0a25c5592eb731c7d92d3254ebb52bfc5b82163ab72cc2ccce4ec652e40d1b5589726a42a6c42aada6b913b88a4648d171a71d9983ed3a69c5c276764dcc734ed71d93825ea260891a9cd1107254ec64d30c18c891a763ab58189b2648ea7450556851f65586164a941829b27cfa52881c444f91e4dd3659a641155659a163ab51224753a36827ca791a74c93d8c92d59e274ab324b55984298efb2ac42b24b552c9636d70ab0fa972d5ae12ed70d73db1c3ee4eb30976b91993aac47dfe93aed4a49c55ae44b576ff1194bb5e6a3ec68966ab0bb9d8b32ecfb232ab93a9493847966464fa9796b5e4a1194bb5c5cc0d270c92ac55a6e0631dae1ae5293ab513f5dbec369194eaae4f250a78d88dc8d9e5d89d21533267234b92340c68c6d564dc599ae29c26cced791c6d6b1d0a9aecab16b1b4d85da6e3a2328daec4bc7446d76639562ad6727528295f6102a553aedfe0752d64652a6cb30b5479cc55b1c1a21ed4b4b4ce32264d14ce3a976bcb4d72f)))
(br 124
(k 9 14 0x1a64bc4452c73156bb88a94294fa1ae6513288a967a2949b51cc493888d55ae25c6baacfb097639aec107db1cd79e9471152ab4445ae09d60c3c578579a6c16bc5c23cfb2ad5e3ecab1377da5daf119e8a6a7242e229749c2be234b22e8889ea0eaf478a51f64691769abc9b8d91729d56bb98a542ecab4a8a32d46997693a553625c93a0e8b82c8c293a8e22d35287d957271372de9d4a956d342c4b9a7116bb4421e43d3369a6e6e4b50f6390f34e3644c9187987cf5122668dc8c51cb4898bb31cab58c3d5a29425daf232468d8a396aac44d6e5dad4899552d5770f0d73c95535d62195464dd6a4f446d2788a8d4ad368c7420ed35186998f11055aed2a08f4ac1c9b1a6d151cc54a11e55a5441c9b519072ad2b311f613ab3a59452ad4625cab4ac455e3445bcab68b4c1c4ad346970b0ab31cd327e58e6e979ec45ae145329622752ad30c90a34db4e62a5095988d34798eaf1f6648c7528c93ed5e126fb262c96bc2e662d4598a52bd76c915e35caf4789115ed74ebec4f8af4a8a568857a54d14eb4c2cd12568d3689313454a2744f6de7934dae07da5a9338a555eab262688af2c4d15a81228f599e45da55921228f13a52b44584b14c53a28d2f47a6da7070732bd562d4abac868ad4d314a57aad4634d62254d3166b5a5c44b1966578af15f4b5a8c72ac792bc4e8bb57d2d9231c5851e1cd56639e44d871b0a74af7dc4e4e2acc934d1d1a76526268a945052a588712b4b11a65aa56caaf16e589a2262a55589564c2c167410fa59a9cb75a94164893a3f417dc4e3725)
(br 146
(k 9 17 0xf64fa16a30d30ad12e14f6f52d92959db1cf625cbb34d3e1a22ec4ab1e774b85a942ecfb42e8a217450f6a711751d0ba2ace962ec8b95ca58972ad774127c83c2d2a3ed2b0fe53d2ca5c2d46af07b42d8e1847325691a7e979eb5c2bf0b1f5662ccd72ae7e19e7b20f0b5189b3ecab16657157411ae7b42d5e16a42c9f87d16567534ba042a67d6487d5a8af0534a9129115f8593fa99f52e8f27eab5d85dcfd5114b6f0ad489ae575050b63c4c5595e15eab216c74a89b58859a94529ccaf2ec5789d4dd1926eab4dac63b0f1562ad662ec31cd39d9ec4ea7c2ad4e5992335855c8d471d12a51c2d4a2ecb70572dcbb4b9926712e5ba7458b4d3626e9fa5cb527e950654652e5aac42ce7a95919324f62c6167913e358c758b4daf030449ecad13eb3528599fcbb0f6a70f65856747578d72bc5796c7b0d73395e4ea6c6b9225295eab13e3d83caee1e19e59b5c59abd6a31c4ba824fabd5759156598ab1ed4a2d55f4b4a85295f4b033ce6451ec9f96a5c57ad423da24db4c1ed5a23e68c754a57aad4626cd72bc6b95e9717623c9d5995e4dc3c6b93ed309734dae2555eab07d4d89733daeb5589411761ec57b7d4c1f52d2759e52d665052f1916631cd79593631c254ae57aa7455d8679cc9d3db24a28cf58ad42d473244a53c93a224b557aae2727)
(br 150
(br 74
(k 8 14 0x8d9fc29df6a3216970ab4ba4e9124e42d2e9b1273f830bed46a50b50ffb7bece6324b5938b5518fb42c9b0f62767f1349cff4bb3c2628d7d851956fb4884b887a9c977d84f676a7649ec2ac977dc2d4ac70fa4c53631cfb13229d8ec90fb63a5cab5287d11e6383d8667353b2446bec41d1eb50f24885a9a33b1d42b97d023ed8e9710b52aae2603353b24b527a970aa12e9b988538d4c10ae973ea345298241e7a9f7faec0e70b10615ce76f7d89ed4ca5ab65b26c15c9f4bbec45e7b1b1f65a92f0b599532164fbec479124c5828d0ea12275478a09f68bcf5029711e7daad76af2aa31d564b89756e6246c4f9563da5da225c55abc559f625da36f18f0b89827cb33fce45393e5589f2ac92731f62ce3618556af0ab278e6c71f63eca7638ab57a5e7ad7)
(k 9 14 0xa71f414eaf0f68583dabd66a532852accfb190c733cab2edfe0fb2cec3450ca53cfb2ad555e2cc9f0c77dc2d4aad34427d763296a2b4569455999459ad55e1f65592e650e657ad5ae2ec5dacc598b335d122cd5a7b0e65da7d4a1941a69b32bfc34c973286108d689127311255b4c975ab5c25cfa2ed12688d71aed331c6ba5cbb3d87325cbb4fa94d73d0fb328b72cca79f69ba287d96e9b5284756ab323a578a5599366528a5a93646d27599f63215efb1ff3514e2bdf75522e7da955a16e67954b523a8585f69835a047d5ba95a2a30af8b89731ca9abdf615e5d9ed4a2ccd7177410fa8d5a831c2f93697216af7d9947da947fa367d8ff46d4a12e7dc2e8a7d988b72cc14b5359c5c057aba5d66156c725c5bea6af6bbec2a898ab659d4c2be9e4747b39d5457adf353289720d1d0895d9ed4aa716646a162cc890af25ccb0b528bb1963a2bc9daa6bb1ae8d42cfab58c8b335c59d3c5d9ae59c5c9d88babc973d9174fe822ec972cea64fe16fb0977d9666b8aa488fb8ccd4045539ce3a12eff3e89b2648d1fe8d9f69e12e63cec6b98e216414b9d5f7550c725e765b83f976b33da3a13b4b98efb85a955a28ca2a5c2d4a516a859f5462ad2eb707da287d5aaec539564bb5da313))
(k 9 16 0x1667f95f1915e27d0b52853a2eaf3fe32ad14398b4443d4e7d8d3688b38bae45c8e645cfb2d55e2e4d19d91711a4fbedfe0fb98a6c69ae41128d27df6ff0a0a250a15c8d27ce6d7358a7132d309720d1b53c64b5818569a33b0a556a62af2962be36a78b334676b987cf43fd8e579ae8fa2e47e4e1fe4d99c731f6af26e7db5cc78d84b98e5395f1950d17a591911739936578b59d84fbedfe45cc93ecb56bc6c2ecaf0b94face7622f1b31e630f9ea54699f6398fb5789f0d1559f6739887da7dfe26c8cbfcb981826da2d322f4b93a8c568369bd726896a1133164835d128d16e6bb44b50f647d5b1af3f46bec649661567d96ab32892749d0637130aba0856b4d324644bc8d4e688b33442ad12d75a9511a34516e14aa7639661a3456bc8c1cd4e68aac63972265ae68b4c4796629cfa236832cdaeb5818c734c9b972b31a25998e7b0d12dce642c6c294735396a68aac294b3a794e5a9a2bb878b90a2ced23539a3191a2ab1a2d31a22ad36344ab6bad45b8d1559a613655b5c5b9236bb456b1b35881c650f1025cb4c879a625d5a990975c85cc0c98c6e464ed45277038c88587a9c0759fa5dae26d7643d270d73d8654bd15a6d101f60ed34d9036b86992e9b1564d9a64bb5da2b55882ccfa2cd6a49d4f1923634d365151b28b1934cfa48d4ead0851d5a63e94eb90aa34cca5a82d636b734d4ad1518d72b4b91129ecc4d12d6271d))))))
(br 90
(br 142
(br 128
(br 81
(k 8 11 0x174972372311617d378da941ae4e17c6b9faac4b8e62ad0e4d88dc445d528ab1569709f8d91b55c8c2f8ca9291b2acbaa56bb442dd0226f07399077f883a7d370839753e815c9360bf3726c5cacd4abb10e1ae4e538ab6ba0e284d126df2d310e529ae3450b26ebb3990b56c52cac938e6439ae4ad4b5321624ea595cdd1e2ec2867f2b7f854bfc7307d9b966a515226e8f2a55a2a54259a1c3285925ea9a79211667a2948d68b5e36cf)
(k 9 15 0x103266819035bb44103275592709d55c0e46cb05d9382ec8e062b49b9b45095af98db3c248ba389322ac9926c9392755b464646d277c836c6d9ed32462ac55b45ae16639c9c4788b5cc0c81916399ae59c6d9e05795d5727132d709b9394e2adaf2341c2e54ecf698b909f5cd0c33d1a529f48ba0e26ce219ed111a7d04746ae49b9ba3c4c94ab35d8811965b99e731331131b5b95608f36b4d329b16611a5d5599eb902ea572740d1b6784bccd0349d962ac59cdd76a52660baa519669a6434e46ab9389f1662465d4ea9434d3a99818b309967cdc68c8c48d56d38db5cd622c8daac25e66819036bb442e4b33464e172a2cee0635cb38db3c22e97998ab51467956ff938a0a464e9749faae06cb09ba3cd7558d11f481b5e46838a767b4d0f3d08b27c8d85d93aac49d56d16b8a925a971ae172a54bccc55891966ab3f8a548c4c94a49cb52f2740d960b9498174a54ba3cb965c9d0314a0b6874dd2619445a9e471b678b93fc811727f956a5107398994d829cca559754a2949741dff2d0d62e865142ff14a67d5e5a2cccf132194baa58dcdd772f02e95a97056a5e7eab3fd963fc21d5239c6d9e2942de369b20eff5d812f3f7fa362ac5d6bb4481a4e12e5d5c93f49dfecb27e174ad5c8a4a7aa735e36cf9191b08d56a5c1755668b5c4ad2e458b31528b1ce36cf0ad26d1a528a526d322944dadcd61723e936ad15a2cc8f4da649e41c7d142a50de478814b93eb92eaee6e174ad3e4938689c50e6b8539ae712b6467caac509722e55acf11e2b4a120e8f578a1438f9093cfd07479426d4d9236ba65a721))
(br 124
(k 8 12 0x49c46c9d69ac422e83a05a687884b3c58a5ed39b8871392648558b4c4daee3643c8390e43d6241d9e2429b4245888151c1da737087679771baa821d9f3708bc6cfe97b4e4aa1133439561cc21ca38488790a233710e599272a5464dd1139c6d9e2ab112842de369b5dab445a6615aab8789743d1b58839d149593737212ab0e69cc6d4604b8e7434e5570f89843a5c4bccd0f65883a1c398cb43cdd9e21e9b5d89b32c49d1eab15652cbc5584798447c9d4aa309f29d4a29d361852709d508fb3943ac5a6d1)
(br 132
(br 104
(k 8 13 0x35cb710e23ca75d9ae2ec5d947370ff5dcfd6e8924e8188746d4d28d035b91726f2122e8712f43c0c0fa11d1e9311e6b0ba23cdaa7a6c9da6a507fa6d62172a3136b15d8931726b21d9626f4d06b2c51f3f176ff5b87146487cf52b09ed364e28c95996471ae7f5514a8f14a294d6588cb43d0c9392d9fb5d569710f4ba062c4a3698972dc49ac5964dca31fe4de424dd469f0d33fc524bb373eac577071452ae2dd633b818b724c732ec49a5e6632c933fe4e25cb7c9cbb9691b28c2c4a3959969714629a889feb147aec4991b518a51969328ce61472b32d2e13e7911eb111e328e6a35d91e6ecf)
(k 9 15 0xba97121b78a39392f4f5434baac4c86d5589752893aad0207f93a0623d2e810464d69752a865e4cc1b4819988125eab2e53d9fa5c7f8ff5293d0feb306b9ea05572709eaae8303438adaad0f10f8bcdc7fa841cd0325cd216625eaa695595b13d4ba4f373fd32ad09310f21a2e49a5d020ba970ab1752f0f52ae6421fe8b43c1fcaf2acdb2740d62cb1193e88728ca709ba1c81a9e7b110a781c85720a721c4d9ae932f085a4ac521508ad242a1090a9d725242ec8542a50e23e8aaa0542b183b4c5c8d3389251a68d92b40d1b9acf62228c8d91b518aca949997d254209f22d431b13d4ad19319168f11b509b5624dc296564de0ea111b32eaa5252d23755237374393732ca36b847a4d49099659574de375539ab44589734cce2b48d12f3715ad349ae642cf1728c80f2b92267b110b94b99e599c4358ba33cb351a866a2e434d327114a4dcd34c89951a8446d42b1a4919146b908941e9256d5110756cfa59a8cb18c8a8ae4b39ec5d022ac59cdc8d9570f14a449363fe0ea11565b88f3fcab4b899838a167966ad282408a52b68619e8d2944b966819e8a5126cf9b8cf21e9f83ae642bb))
(br 104
(k 9 14 0x26c8f14e8904690245ae55608d47a6d62970b91377f9f64209327dfe479f56307046a5c1ad2ea590847d56971fe27eab8fc9c55c0d0e41c93a3c93a068758b2c26d1e9396203aa3eaa9eaad0e136a71254f5563ea1e46196878394311e3ecdc4f94eb126e4de0e8d86b47e4ea32864dc4dcc35baac844394e29e3621e87398aba9e073d52b4c10b3ecb54a20f372272d5d852aa414aab2b6ff90a5c1f50229556a309eab67d0fb557faee7e20e8f4ac43d0d23087559ff3f8185d936b11773d09b438b152cdc27a8925d0e4f52152aae1e48c3e8a39ea2428eaa40e7aa58dadc46d460a38dd6d561572d4b92d49d030a39bc6c49d4690a7a4ed374f6ee1531b40eb6d35285193e4d92755b4c19e7b1b9189090e9b0ca23c35ae51b2fa8c46d4625c6d4dac440d362951646d46b70be4791f4388f21da64589697c484eaad4baae7ed70d79b8b92247d20c6b10ecb15221cff35d2e8b1ae4793aa39f84ba6eb911eff5d9372c49693aa31633b12e90962cb1febb9388b08b9da4e9fa3c3c95521d3d45ae422e56ff2762c4fa28e469d81851d0449c4d371264596229547550fa91a6e6bcf636cf)
(k 9 14 0x10f40cbb34ccf10b4ad1b67a8c9b9fe3fd6e35d5626e9926e3f9c50e29cd748d076991b2dcab1374fe0eff5d8791c4992566926e65a368704ba1d96518a38db5d9f211ae4b8a98d92d46d77130369cd9e5d9351b60687855a5d0320e6bb4c4787d23d6e55aec47859c6d0e1471b6bb3e4225caf26f0f1ff031fe818b78d91b9b88f294ab87aec819234de36cf44cf451871588b1698409f4891966bc8c53a0e13671439aed3818a726cb11565693d152ab4db4c2a562cb87c949a8da35cbb32d0214abb32e1e2ed2b2570349d4635c8f19c6ba044d9aea910226ccb35cda136d354994369ae5397623c4797727679f56207f9027d2ce9ebb89c649b856aa67e939374ad4633e261565299f434dc9192e24c5d9d59ead26c6589727ca56b89322d9e57cae424ad3749d138c851a3681b5c428a781b4c46d0f53aec8da0629c43d67372827fa5c87c1d769f12e29aa727e975d8a514e6d6989fa5d6634c39a731b6baac1766a36869a9cd713e43cde361a44dcbaa590b3e7ab9)))))
(br 146
(br 132
(br 124
(k 8 13 0x26c88ab40af41d1f21204fa4455ab30fb428fb9992116e2a6889ce0f4b5789792aa114a55c842567e41c4acae97114bb2c5994e4b445a754246c47c4432a855a0ea7f4bc22c65a8a97a594b51c4442a4eb13e88112e53a242c9f647a3652e22ad39b3c5088911255c84a19689916f1b222ab56aec2ad121cc8397542254bb1571117629497974e6a19688f1cd270e652d2747c448da848dac4fad30a35b8a123c519cd9e2ac5599e5b9cc47a745596e2dc34aad0eada58ab2dca59cc33e9610ecf2de669749c55aee5a1ccab1271cd4a55cb5a6d1)
(k 9 16 0x85a25566d10b558d768a74438a7398870bb9bcbc28da30b14e0736bd2da29f2e8fb0a750a1c29d2b508519074b68b5d3acf0bb9f96610127d5a7367a642751225a89ac85381451e55cbda689a683ea9c3286b53b3c09e43a75123eb2d021033d0fb4dd9e4f93b358090b1a72f17648447cbda74d5086b50c8f12e29c8f67a745092f42d1e50c8f9e8cf4ed6428cb24d88dadccb2acd612e4095647b2c6908f5bc2c9e46d0301a4ba8b1ae968db3d4e1b4ab27c518d66969d35a2a506d2553233d3a224953455632cb335c950f2b70891c4da4a9a2aba98d31a2a515a68b3c1b44b86b83b456e0d6d15286d26ed1679cc32d2e5194e1f4a728d9e1467d528a325c659a2a5a9a04369021f6424a8b367a74408d3224da4a84494a1b4ad4bd0c6b35da259aacd212b0311256aec52b449ba062b447b4696cf858a5b3c2cca55da9c2b59ed34fc4419e59ab456c445693b019a89d12e8d9f446c25d6e65a74fa126cf0e655a5c4bacd5a6914a678cb2ec56aad0719653a9456b3cb2107479f42651e40cf2ad59cbc2b5662b59f0b90833d1e4b8cf25e97539749d19e5990733c41e434d5394d54c5997641d2b65cbc95c2d2e7d408bb10227a69157112c2816584d956712042ae42889a44dc2dae9708fa6a2215d613896580902b34ab24095d2eb281678cb0d72ea5c3e91f070fb5391e6b840d028da9cfacf08f204fa23da2a59e8cb1a2a516512a68c45970725c508da2864235da2cf4e86d34c9b067a04ba36a9c908da26e8b24c411270720652d46d70a5c0d9ea7409f4232cf408da46d4e69a844b8bb34e0e950ab358972ee8625dae16e659566d26c40d063692ed7b689d2ac8f13655b5c9e52d1b2ad4e69b469ab1))
(k 9 15 0x9f99ed7166839966994124683b4d5e5b54111b9199f596ba64978ae4b88f1f60e4bd070ad1f50e4a95d6603ea050f4142d5e0825d28a4acb442d2e9d04a9371b91825d033d26d6625ea92559e7d6bb2425a4ea5d964fd03678539cc815d88109765a3c96aac25d969d9393349c5389d4d89d6591f29d569728dae49c9d13d8d83ea057668d653e19625c13cd1acc0dae9d24226daf2d85a946493e588950fa4c8d3212c596034a1d564f9626d16307698c95984bd2cbb34c3452e29d762c5a72108f679765985d9754e69c0c1f49d908d151867976a71a2d34f8659a67d0d34eb45632752809e8990d144868ab312a9089752c9516321a292b132255565709555d044a9073eac64ecb242a289f11e4f94a58889559b64ed357859a5c59abcd115a4ba7e52d3acf10b2c4732068a55aec4b95e295a24ad0b0699fa5d9e20e8f0c9479027d14ea55dcb45152b2569d6783ed045594aa75dc9e2625c9b8d12c68a2b5573f0d152b4c3992e23cab9f854a95a72d162324b127d2e32566146d134d4a25a8326f2b11e4bb2d9e25cb329557270cf4fd1e5bcad0b115e7f3d42e6e1a667a027d2b44f85d1f5633d0fa56c2e8b036bc4488a0e28b2d46d760565566d4789f3ec445887d64c1da609bc8468a4297cb52ecb0a741e5abb08796b4c4b4fe14f2d5d8a1344275a31128aa9a5f0769c9d4a08f5993a89047d2c8593629e3721599f443a42ad2a61124acb480a22256a5909072972b589f68acb0a78d889202889627d07d58a568a2248d9f62c5367d2845587d58a564ed35784ea5c4e95aaf13acf2ec08f2ad2d9e5d8ad57823c7d2db3d3b2708729c518e6b7a08cf3453a0a15059e8729c5da3eb756c6e26f9))
(br 124
(k 7 11 0x3450129e83cbc65976608c1938cb236bb49e0232c21d4e88c9da2a50a1a491b23727039c851b60a234580abc1948f2ae96608a32bc33cca972ec52d9e5d9cc1650b4b976ab9094210eab1763f9829792f14a49d0e39b066ea1a48cb10ecf2dc8b90eab08769855b4ccf146b7a59cc5594b28d6e67a5c4f86d5594b67c9c2548ba4ea339aeda309)
(br 136
(br 104
(k 8 12 0x1452ad2f431028d9f56e0d27d67c4c5b90b5583ea1eb7216cf13ed3398ab13ecf938358fa1f5022ac8f156479ad1ab70d2cf4b84fc1ccf11a8f20e67846aa69727cfa812ad7709116518a71f53e28e1649c976587d44c4b90b87a1c23d2e4ee1e4f5138d9ac20c8d358faa35b8ab23c3590f439cc2343ea7d0f3b29651c9da6a5127182d30696099f1b4f83995246c6d6e28c938a354c6c09e4bcf51a85a3d4a0d246c8c51a4e34d1a89036c251a971162269e9ad1a85a9556d7)
(k 9 16 0x324810ff0dad764902570fb6797644cbb599ae690849fecba187fb2ccf7d89b2bd661b5ae450cb398d2167212045990353a5829d027d5da94514ff425a62947dbfd761a6a53fd961b5ae8d13e25c4bc259217484a641ce364bb25ae25cff35c8489735d56af658971460697dc6ce622cfb4bbfc1a52e1ce36d76784b96623e0f090fb3692e1a59e1f48f83bfd7695087548694a8a320e9a8da871965da5441d461146d4392aaf176678cf518cf438cf4abfe960b7399764f91a25e170928a4acd39b8a98db5c349074693eff908b71566b96e3fc39c6d9e5d9a44b97615f4bd159f0b1075da362615efb19e57d2c27c8d4b8599a576a5c245790e4b834bfd9e33d1e26d6627e4b86967bfc4b93eaf09767a1df62ac9f2dc51b3daf5904baadae598a72dc972cd7635c25df6599ae6967c4ec244cd73fc2dccf2ae2632cd333dfe26447add5f4b1fe2dcff23d5e2ac9f9836f6b984659a61148d6b8d335e4615ecb34e0e35d821fe6bc6d9e7328a0e64519e5d236122767db3dfe2dc3ecd2cf898991cc8f2adae970e6558ab4a846a3cab8983c8dab741c3ecd2cf7faee7aad0939f42cd024ad155e19e9523c67bec28c4694b4fc1d76054d95464a9a59e7d7f87d2349d86d8dcf5ae0b7cdd52d708f2686b23cfb32c67accca20427e4eb33ed2c4488db5c3ebfcda12f53224599767d40cf54a0fab72943e8c16b893aac53c6d66c911a41cb334883adcfa0a7409f54abb02cd3a255ff4b0a7368874ac6eca28b4b85b3e271914323c67bedfe28ca5cd4812555e27d3d6b88da8aaf13e3249f2367ad70952dcae305074684ad2d3e1d42052a5767bfcfa1966b9f62052e3fd773d1275988d65d2d4b01))
(br 132
(k 9 16 0x2dccf0c1698d15b87fa8d9e8d1ae4a94156897a16d780a648ca4260a022166599e8b16ea315647b4da2a50b333d16204ab23da611b0113a4051ead57b249e868b06421324853d64b05ae324a565829499448a56895b2144d9e05bc8616a532418d552964289b055e3448394a4796ecb878a0cf5a6234b71969904791aaf64c1c27da235cb7468a14c869a9c56abd92c104fa85a611947cbd9614d35a8ccb0ba45cd645d0ed368a94192c18ca02404c15688d146a568b3e96730876599e1f687688d10fa1ac8f68adc44873569a2cf4686b9fea1202568d750b3c9788f2bc97b5e4243b2d3240421d2f6591967a841a48f2acd61ad2b3ec7dc4d9e1ac35cbd96d15287150521102599aec122619e35ce655c4d821ae599a442eaa9e96642ad11a5c50215a690b33ea06421f471166951668160c642350ba586b9674b9788d161599ae468d767cbc4699f0b90c05929720233da226ac1182d30ad344b635b3d1a35c5692a26a7fc069623cff9e87fa6b0197b2c4788760b4c1968f2cc65b5e02204d750b3d322c2cf25ecb30467983010fe3053e32cd397a8428e5623cd64bd963045585d1b51f4d69b454a2e28130460ab420e4b967613886ba6c4b8fecb60a54a0833d1e1574159a1c5587f59a569626ccb2ae5f0164c9c48501344569a24da5ccf20256d051a25423e2e8399e7320e59a6d32205215041f50241d2f09746d84e31919e2648d4d84a9c4fb01648242a72e9330105d329027fa854abb)
(k 8 12 0x2bc0facf8da3eff24646d9ed715e7f8a96ba6442ca34855e242996b897c7c9fc85fe15a6bb3cc10b357a068b350c13e9662ce5e46c43d2d210faa5c9c46d0ba5856c2e43455791f4bc2ee5f212368fd1419687255212b8a0d2d2146883aee5e7d7f92108db08e225c952e89d23685a5583450a9216972e8e252c4aa350b12e4dcbd827d6bb24908659aec1a58d749cbb979214be3e12e5da973b09930696d78588dcf460a344ecd790c2c458b3116d75483e8cb26e66d74b8ab32cb3938a72ac1754eff5dcbd92a5))))))
(br 86
(br 142
(br 105
(k 9 15 0x11e4b9aeab27c6890a8d0d7929114048f0e7439a92519f355da642e445b1c9285d91e133788a944f8a12ed324d59e12e63a854a49412e5dd0d4a912840fe47916c752b44bb2f1fe35ca1a0212e5399509aa9a42ecc73d88f4ba3456d2e509ae5c88f25d7675558972464dd2f3507f95f55839331fc7fd6cf621273155258f67d222d74bb1c49cda047aabfd2e26e888657fd560ebb4c89d9cc1cd329993628612bb0d24051a2aa932021e6121e4c28f3aae59e4ad4326450c3ccf58e1e572a70975c87f63b4431e869e9434b49ea928d08e26f5b0ab63d0ce625d9755278a1cf44b94e5d8ab63d54f30952c84478856b9114252e3444bc454a35c18497ada22a5061404fa4451b52b3d8ea31262b6ff17343284a1926d74b8a2aec3eb1c5d03457737328855ca4c07f65cdd43aa868aee8aff838a15544b86d5089b2ecfaff678971fe8b0ca9309b6793e116b953899a2d8e7d05d17c6d29d7207f30a2d8f430bb3f93e1952e22d8ea15285d93e67c9ca1a3e9735c929642967a2ba7d35e3249c93c255daa826e4e9d1366baacc7929b449cbb25c65aa84bb5e4a1ae7b41c3a95932a5e8a12eb9116c752b444f68a14e31e868d52849c9c9ba56498a535e869714abbaac8622b1)
(br 135
(k 9 14 0xab529cca920e2adf24650314390a26ab52a2c14ab945858a3cb94d889c7d569705588935445564446d34468be56e1565cc454a22232d553515e26f0725cf94dadc5caac2e6ba8b8469cc6507f328baa12e4ab84a96421215ba6438a42a7346264944deba92a427ca4c2e48f469562e52f1112225d36b704dd213b8634bc24ca25d72a558aec5ca6e4dc4bae4ab52834a6c32a644daac4dc49ae52e25d56a5278bb1367f07f4996e52ca49d2e449cfeab58b2c9a9f2889a21cc2eabe420af351be262cd5b26af94450e42d5b0f9488bb8889768cf41674385976adc85135b943287211661a33589a44689554f6224449159868be542875589128659c44599428887b2ada287176509a3131165d855a2eba1eca1aad4e554b7a174368818576073aa9e4f75b1665088b21c7b2be509ce86ab84c854a10b43c44b70d14384b8b355c46aa7522285059aad222ad0f250bb3191622ca707910e65a1a5c8c87dada868d3da9562c7)
(br 85
(k 9 17 0x8da9c9fa2c11b3f45946126b14bc24424a551852cfd094b861089a94f939c6c91c0c24cff2032390a2624e06975bb4497852a02d19092150497a432d848770d147d4a8724210ed12cd1f8084b541a1aaa872832184a5c68a4226496b4602059d64ea871744feaa59ac6127f9382193b011628cc2606cb162264a35293f14193a7e9b925919231a27f94b3faadbc3992e89cb4b20a568cb49ba5b4d053a964323a18529fc8993743c2d664fd3748c29ea32714e42c6c459325388b25da32d6b92d46c92c9d137c9214dd412432d1220caf9438874854aa103cc954a0f28dc948b43ace0225c4452f37112234754bb5c4b537464d258acc96a823e5424fc4bb45ae1e427a8ca44d23aa1d67350a13fa168cc94398d712e7c9ce42519112349ea42692164fcf92cb44a14386bc44ff58d541fe42518509742ce427928cc24063234490a865089ba5721b79cc0b321a1a5d2796a9612c7096a7f2f28d2221490a357228c554da68ac496c4c9ba8611eaa42c862223ca150c243414b686485428903aa245d56d1e1e4b117686978492f50c51a45f24452106190a86485430907993a13190a147e0247d46898a190cb54abb)
(br 140
(k 8 13 0x31c6393b03101998c732e4e18f0916e65a2e068d0c72748b14ad181a661a4d12961297080ccc3491b035b93349c349660c79dcd4f7030d146aed9e136cf13345b1c36aed4a7914a176a563821d42c7998cf19663976a5938cb0bb9ab3c284b35d880996972858ea584cbc23d7653d8f13011d2ebb080c252ec7095a5d8ed15283490b3fd354690b52b1c5464e99a5a49d373fc4694ac784aed9ea32563467618ea709d679767d0f225d3ad193881946cf14abb31c2dec740c3fd9e83aee8a22c639854ad124e5d8a5638c74deba12725295a2a107fc9c529ff036798e830bb49a5e12b1)
(k 9 15 0xb16798f2746c65c8517090a95762368725e90a958f0103fca530ac497162a367825e6693a1cb16582ea64b72c43c962a505d4c96e12e59b5d624bc45ac54a61638cf2947f28c909a23fca53fac44c9253fd6209ac06c66152cbd770905dc85325b8b77c831df2731f297c9ca1a6e1765e898c751aee6a28c43b2c28d5239b1c4dcc71fca34be12bb3a927087659cc22ce6c722e46d3731eb631d174dcfe1fc7731e5e89aed4a32cff20268a7468a02c714940442e23556382ecbd135d8d721280cbc68911aaa1d96222d11424ee227cd541973597a43016788894380c8468c4d6e65051a5ea10ada56cf21695add8e5557721848256c72ee43098885b99e43b1e02751a22852124250c242e94690c05760d14466e871339bc8421280ccd27439cd9614f112928892250c241425d5d933658217433cc24959963bcce42256ad9f5470111628c873d88765b458ea54bcb44f63635caf5c92740c4595eb96594335cb794f5508590822d4ed1a2cf58e1a219632cd768996433719668a743467e1ec9b32e4e10b3d51606b90a5908529ae9922c3d916a7aa890a7e96d5421e874511696a94d768a4ac74b899b2c4f622525222154910b55589271cda214e8b242cb2866b921839ed2e4851350b1df2242971fe136975ca36cf099a952e4fd277fb2c6599e21c3d9e5321ec8b32c96d0d4a10ecf10e9914f1fd16a550b1e0323)))))
(br 132
(br 100
(k 9 16 0x69a5c52a2d420ab31d4a1a42c9ed0ba5c4447c04f225ccf24eb320216753889a4478a1107a5c44b27b083964c750cbd0f5d0f20f6679cd0e07a4e90a7b5087b10ba1d2ca9a1c39c4e2231c9718ea52cc3d8b331e5e8780cd46392e0e6976b85759907057a1a5c8192ed7156858839cc3eede85d9cf6c718e3f92649c972b8c785ace2225d0709741ce61f67952b1c63ace029516e236736787da3ca6c6d66535560fe4595e4b893a0ed333ce68f0691e5969d0cb9faac4ecb23c8c24ac2c8c3434ece6c715e46cab276c7238cf31cba14795a76c7097a5a76cf39ddcf625c52a0e4fd2ecb15683b4c459073f865aad2eb312e4e88f39b3c2acba4cc7b41ca3a66a533ce6c79787b1a48315e4b98eb3099a7635e967b4b87363b3e17210b33f9164b88b0d73aa5d1e0573f98eb3136cf0ba972282ad1b34d341ecd3a687f18497aca864234c22d4ac735c6b8651c4fe1c516b30d22e8e234cb305d55b5e86974aac44595e4b8593ecb7b5c43a2693398938734595e4ba36639644d99e659568d827b5d1657833cea8f0f23aaad2e075479cc97639064235c5599632e96971666b957272bc3892714e7325cf2c78888b25c639cc4592e5d15e6391b2acf622cc732a1d424dcab46c8d8b742a2c20cab93b1c4fd561e475638d72ea5d62f9)
(br 88
(k 8 13 0x5548f18ed70c71fd96b30c7308b326d2e4855d5d865b4652a68977c8c749c970c736863a95a3293e656a10c74192e51d5620cfa32cbb49c6414a7f26c3da3ca111147a52972ad762b27f222a6a75292ad9607b4ba5424566ab63c3c239273f8ee528939fc777c85d4b84baed9e3e435e224654a471594b99e7c8f93e89728e7b6b9192854a5d6388b24e7f1273f8eebb087599274ccf67c94ac765bec1ae5d638458fe3db1d4a1aeab09752b1e9a143290fac7838575224dbeca106d444ca639f59ed3)
(br 124
(k 8 13 0xcb19e5b94ac7073658cb4ed0b63c4431d4ad112f5d93a25e992dc90a5ea5638b705290e67a5cca4cce6cb0a533e4251a5ec79ba84242979fcb7c2d8e32c4464e4dd2f85b1cbb96aac0889221e48750cdd2e650a12445299f4b4b95e732ad961479392e53a6428636a514e93aad761ccbb44d472aa44e8e7f1163db5c44ce625c7343b3c4b89ba7eb7a8e798895948887508790bb3cc4491284fea50d721cb79ce6e93aad8efb)
(k 9 14 0xca7115641da6d10c74fcb35596ea10d30f2970f21e52e9d658750f30f5b85d2166b9d41a57663bec4fb4d9e2542ed2a4f97449e9610e7f4f8970d7639ee174d0d72ecba32cd209b3fb2cf73f0873a98eb355c4419479488ab34ce21a69110f3ed8e699c4da4a90722643a5cb30fecf12f6399e6d50849d4463a8455a5e3d8fb2857643c80bec3da85973f1427da1eb310e31cbb202737d92f69b3e6a2ecc72cc65b5c33e970b27e31d66ab0955d93f50c7d6590b2ed670f14b43d3f4b8b308a3da1697638975d93f2ecc767bec8399ed388a648da1e7d9425584b94225d9e730d222e16ab5b8a10999b87729c8092f50cdeb21f69122697a8652652422de164043ba4497a9df612b5314f2f698174ee5bc2d2f509cc42c8e22259a18971dc97a9df60ba772dd42ab5d92f10e4bc2c1bc87509a3351a642d2f1112a3ec874892f509a3292222dc4aa5cd297881a1c95858fb34c484917d9a7590af7d9a711a289521e7da4469b4497a86527310f49ce669834e5e9342d2eab6585190e650915d8bb65a5c43a84a6a520ca91184a1acaac51b4c5d87dc44535f7013452a2acd3266fb2cd462ac99bed0e1842f911564ca3094d2c9e450c87d1eb243cfb88dde427b0cb9684590ecb12d4dd22bb5085da85194b5564b47918491344398fea169cbc48839d0e2230861244406b2889948092230976797d81667da44d1186b377143aca5f4d558fb264af93311133012eea698443ca2a86fb1f72dac99e914b9594ac2ecbc575f696c4cac9228750c2d8ea5))))
(br 124
(k 8 13 0x4bb2cbb0657da1683a428d92d42e5ec71963ed8e48592af17613a972bd922ed561fca18fe33c7f9fbec1ce869faad8e2ec14b3f63bec5b98ec98dc4c07f83a268da859e0b18dbec46c8a7da5a50d2d52aad76444a520e89a5ea10b129626fb010e59d96831312d504b259c4522444fb4b54aab6392d46c479568da949711b3989711e3e9cd36cf1562228d9ec53aad4ac72363ed8eaf64c9c32df65590b12e89cfc52d3aaf64852d165596f7dc4c0f7434ed4108b1ecef4b64822d921753252d0c3dcedf70b6386495f0b4444ca461214ba943992e791f6889374455625d4a8785b1e5a31c4865a97090994af65848a94b163bec588c790b266615625aab88b1c558c70f24e9ccaf898c72acaf88b264ed7)
(k 9 15 0x11b31c7d8c718eb333d07a0c9c8389525d0769921242a92559e20e7f25d664d49a8a29d46954a1c4ea361193db1e4e236b32b21569a7b42e8b2157b2432cc718f597d831e9a7b42d922ec65976649cc64a3c509931b9d84bd7663bed3519e1fd665787b63a6a2cc970f2598f6c74ab264ea513f0cb2dce647cb52e5d86797697166c9819212c5a6324d31a6206b79ec57d170b64c84a592e5d8bb0594b9f76f3d8bb1661e5f74b29690a5e172d63863d2c63a1c63a544e98f2115218ea54a80cac752becd312e529662a4978f8b385b26434557858b3ccb162c71762c4a527c245622c49f3ca75962c43da958f0f0b15d8a519e1e495529cc679329d658992c4589191322ccb4f6a563a5c5283991e63a9642295461369d28652b1d62d303dacc4eb2d0e33cb312e398a59ed8ea54a89734ccf2cc4e98e52c972cc7ba2abc3991e286c73da96421f43f91e63a9562c9196164cb2cec79f8971fcc7598484b2cb2cd3612a90aecb324247d964845963921255921fd667b52aae4e31c558bb678cf276a1a945794b3f63bec5b89d2ad2e57867a7f4511655a958ec90b70fa59a5c85966af64826c7d16e8f9fa5d9e27e3ed4aab5d8572dc990fb2ccae3ed9e85a1c3ecb35593291216a563cb423c9d31d9e33c58aec5db1d2e25cb32bcc764852aec51d8eb355c9e2634c296561327b2a49791843a5e16c7156579a6638e619f2b48ca9cfd2f3d27e63c4c1164bb2464996fb1464baae7e1321170b079b79ed4afb27eab1661ecbbc2d4ac963895aacc74fda72118e19e7331c9098e32ce73718e976487b32cc728c1ed8eb1698cb12ec90a73d896a54912bb1c5186d58b4d572719663890a2c909cc294f259b1d9218f2118eb169c0daf11))))
(br 105
(k 8 12 0xc72ec4953653ac44658e1965390311485760bb4c66e4e849b2cf963c94539af19589f441e42125466132f0cb83c858e0ba4de4a1026b8cc248493683c85760da653fca690a22d96810ba22d96c70ca1970763be562a10a94f92f21d2128c0d65d43a8490adea91467c89322cba25d421fc8b53ac58ed11421b56240c28cfa97688b11633d0e651b44ba12fa48bb25d7b4089736ac4aac844f52f23e321b6aad1a68979539ea04a10a7408a736ac50a2572111b43e7a1b487d756250c5e51a3ccf495d5642a713695843eee43e0e56d6f9b93e7b0921e9389718e22dae43c0e7a10e9d22c3da5d62097ad835a3c7b5506b3484bcf55b2ca364224e7d0973e97c8b51b4622b9)
(br 135
(k 9 14 0x12e465315b94e599f44264289890a9c6514e733c86b55a24196aa92a32265f2358ba8984247d494f68124a6558a845348527a5d908429dc2ea5d6215d3da2c9ec242ccf290a9e22b911127b255995f1bc8ca4ab33e9252421232527b113cc24242889ec59a42bb3c890d0c89cc556a7448bb2335d2629ea9c11aaad3511176424f42ec6563095c94f0dea71742eca789a64243490babbad85d485570946542c718e2049d31cfa0e6ab21246b1d124257222e2ae128921231d0735a842ac88994a184ae64213a329f45ca34458bb2bc8b9489f23cbb22e6e63a8562cb1119084691e4fa748c91a50a2d6232cab44c26f5590aa49ea228c952818556429ec451a29c98a872144d568b13d4ca122b6872c4559ae22975b854ac4a724243a5c48488942b147835c852ecb088a34c2444534652e8b12185843d0c43cc51221d42287215385d49490846d0e7b1135aad8ed1)
(br 140
(k 9 13 0x35c0fb2b44e22d12ccaf1135390b4bd1368b1c3fd3725cab31ca797853cfb1388aec5196e2bc23cd79ea5d961234286b29ca135cba1532f65a5d8e2e4c712f3d17263902929e4a35dccc32c55b1c9e9463caed0a13d55b1c204f251aee4a31cb93444b8fa5388325da2b188c9c25cab53a4a14ec791831d0b2718e6b97655d3c2cd569d8ab93c9432dae5b98e5dcce0213a4589dc452e55ae445adda212e59aecc72e46388b5bb454616e63c8c7fa8a6589d68a0c4594e68a5d63030cb408b3488c7055a04d6bb0ab35b2c6598e8f10310b2755ace0219697206b70d61ac35b2d2e55b1da225ccf2cc5754232c509752e598d12cc2ea8556c714212e55c04534a2a111a379568135aee5e2ecb3102b90ab6389bc2c3eccd6ed1518369028318e5d9966518e5d88f4bae43fcb912ec7368cb40a844594628d6e5358e116c75092716e65c0d0631c6798f254bb456309)
(k 9 15 0x27a31cbb92c444f4b3639770922e45a4224a8953c6535c9b8d8b3849770105dc6d168888b28c3baee12b9236518a36b92146c8da12a35b890c4423c2488a36164d7446421464784a258ed118e236c718e21499175772f19e4cd8e45c992ea5d5dc86020b3309162c52ecf12ecb0cb4b8ab39855994d10ab4c8bb210991760268cbc346ea92ac4c2c70bab18ff90962bb84a845d92e25cc722e90aec2924bb1ca4aee43095085da5c2ad8e13735a6431cde9b974174ca63a5c1dcba264a69754eab5dcbc25d960a795a5d8e18e1766e31c2e9952e2855709031d373b97543335dc8602544494ed1114d848a9133211ae35a8e02131448d6a34849fc4e22ab042e4289a2c1cc44aa64289b1c85a3e23454a24d6a35591118e419564acd64da8c8092b88c845598f134badda32d08d11a8912783a858e6884b956cb040d1b53cf52555b1c19f034589da5c55c9c4b9570346d4eb911a22cd72ac32ca793a06975c855a8c9714546957031464f51b1b5b8909952d196770f6a71214f4894994eab0771468949846d627b53a358ed188829ca18d92114d8da8c970a38d85d90a5aab68adc819fecb11651a4e33cd7818730d7a7c0c243555450b2753851aac9768851b5c4592ecb99ae46892b345725383e8b333658b34ac8b1664cc95a9c8b9097465a1d422cca119624e5d50d3c598b38dc940bb214994335c6bcb512d111b49cf213a990b250a149e97642a755b1e0323))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H3_R1_H3_R1.H2 :=
  fun r h108 hp hmid e1 e2 h3 h15 =>
    OMA.W315FirstRed.closed_to 119 (by decide) [121] [106] (by decide) OMA.W315FirstRed.r_bits119 OMA.W315FirstRed.b_bits119
      OMA.W315FirstRed.closed119 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e2)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e1) h3 h15
