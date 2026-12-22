import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H3_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H3.R1.H2.R1.H3`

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

def rootR118 : Nat := 0x401020000000000000000000000000
def rootB118 : Nat := 0x2000000000000000000000000bfe800000000000000000000000000

lemma r_bits118 : ∀ x : Fin 218, Bit rootR118 x.val → x.val = 108 ∨ x.val = 118 ∨ x.val ∈ ([101] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits118 : ∀ x : Fin 218, Bit rootB118 x.val → (108 < x.val ∧ x.val < 118) ∨ x.val = 217 ∨ x.val ∈ ([107, 119] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed118 : ClosedState 218 (rootR118, rootB118) :=
(br 127
(br 104
(br 105
(br 82
(br 87
(k 7 10 0x82a7c47cde359074b08ecf505a9a2e730509853e8e88356c842553e418fb4c8832555b151224186321c834f91d23a914c88356c9c1ae3654c4392a618aa4208728c851b09521d8e9bc5435c5df612b15283218f8909628323c21cc219d023aa563339)
(br 91
(k 7 11 0x15a8d2248706b8aa321eead898ad4e4535e656a732120a23aa0ab627030ce4f86156c563e8b2168981ee3e89ca456c65ee912368a88aab62614247bdc9c9e66b4549e9e7058f8f71ac4393ea109f9ea3c3cd6213f278289cc5d3f7ba0e3285)
(k 7 10 0x45a33392149384dc7626c122a8e8679091f8291f7ba3c4e88bc5450c65054288b5692123e46ca1c9d1f0560a7c7992622a90a3e2160a7d4f88ea4c8723a20a6727e3e9b6084aa0b1b27a82c9c2cc8448c6408d9c99d2b1f55839a349125442a7c90a329b22a90a2d5ac7)))
(br 88
(br 138
(k 7 11 0x8321c828bb43a6c419393ed76932aa418fb5da644ca0a9f1062dc7da1a3ea1c21df69916ea15d8087378ba0a7d0a1868fa874fa148c89cbec43cc506285194f92719d1724e7da1d76950798b827a4c8b45c47d3139a656e0e645a658ead)
(k 7 12 0x8ec4c9c90b0d12a42c645da1a8ca3a6d2268b879234be2743993a26c9d2648d2aab66a2728316ead24e8b8995baec3de32f327c27e1a8ca1d0a5543f50ebb232f32262864220c6d8c9ed2b310930ce9b5d83ea4d8e10d4c5193cd0a8297d3e0ae85a7cf3474b089512afd89aed0e0cb1d28a829f49557c8c9a91b12b3189a1a1963af9))
(br 91
(br 86
(k 6 8 0x9108d48954465264fa1685252908918c84d556918992125290c3519a6873122469543de3285a16627b05f10d3e22c3ea4e5e1f4790fa930a2a1266421163ba662715)
(k 7 11 0x4fa0a8923a4fc540faf94563a22a7d5dc4c9092146c1768f1ad1b1d989311e7214491d46df21135d93f6910e5fd562af505d9233f26a86be4ca1774b47e2a21a8cd342463289cfc3e9138ec54ea44c1ee7f190fa9f29697a321ac229ee26bb3cd0aa1))
(br 85
(k 7 11 0x24282a7c488a18e8652728ea361a2972708e9de0693a75ea870f582a2652d13508872731710f2723a3d912774e844ce4910ce48c2cf92628fa7d2aaf090b050520b0d3d51a2324e61a475eb4b10d47cca4c5eb214e835a448abd4465e64f93948cc43d8ea4f87b48c7d2ac70f24c49910d46531484869d4f29b27a9113b3d8399227b8fa558ead)
(br 86
(k 6 9 0x3da2a45516c70731dc791fe2a26b212263cc54f6af29690a329308b8a834cd43e9424cc564243479a2f311e2909ec90b042832f3a9328bc54f21e2286433cc552a9f)
(br 87
(k 7 11 0x5d10e49d15979d43e9129d07d1d4c222a85bec454eb1f4488aa2efb7ca54328f53e52222a1ed1f829ea7d22a954f905454b3bd448485cc4da45df2955d913247054a41de271d24e63a6e20a9f476929c9370f69f4e5f64dca39de26292797ac54ea99)
(k 7 11 0x4547549c743e92a49d15304ea3f42fc9c4c87dd1531438fb1542a7c2552605f9388ed2c7d8ba4d7e23c7d3ec3a8792fd0a454faa11057d90522a8da0af510593c350a46d214150d46b0421d173d4f64547ac6d177ca553ebb)))))))
(br 95
(br 93
(br 88
(k 7 10 0xda9511a850e231e162553626c145168746c8ca983ca4e0e21c42a7e47270872a29b919f30308b4284ac8c296aba56631343895214af8b92382bf429298a664e7e8994ee1624c9f087156327ea2d0a23c8708736abc2a8ba8b24e48d278299d2b15)
(br 76
(k 7 13 0x8a98c60a2609a32d1486c155f1163ccd64629c8757e068d121958c154515919518181b4af5789a6c31e4258cc78ac2c3689f1355561a41e0b512a88389f98c34679453d647211234fc54f22349f1b44fa1583271278682ba6d0b08731c9e4626e26af)
(k 7 9 0x67a5467a34af29c49e9a838469fb074584ddfa4764e7524e42d278a9f58224e9b67a8419d2a2158241c95a2c7ca2a45527839e44151a0bf2742b05261e4fd454214c63c8fd45a8415479318860ce19e4f07a8a541545c9d5054689b0cf2742b06469f)))
(br 87
(k 7 11 0x2274142c4a531899e24d54342e2a216631de4e9911e3f5270ef154a93ac310b4a93a3dd271ee7ea4e9d6189b24efd58a0c246b1102c34e92a07aa05869d18640a540db194aac506504f909398ec691c2c42e8642e469910224f0b455194ab0ceb39112454939d5420f59c9fb234e845bf47ea4e9d6187ea756228621c7791c9c8595344de250d23939d5331d)
(br 99
(br 79
(k 6 10 0x7b224c120e27662830759394d22507306569322e8fa3210d31b064e3062b43055b195146421a99b1c84b1bf4f220afd45516234856090b4643048931886a630b2f87521c9c9c8791d6628cbf53b23)
(k 7 12 0x1d49c83ace60e1d5829d23a4ca9c26c8d42cea1d4f21e48322a9199d2a2723a8959ce3a8d6091912b20e4e7e93148e7221b232733181a3440c939589199c919d6730b07ac0d820cf351fa651fa7591c753aab11649839a348b08791a763a22b431153e63e95c0c43957233388a9f44a9074ebf4869f2264859892783a3506b1))
(br 123
(k 6 10 0xa113a5396221a8ca4c45a6cb73ace45c932075236730d19f194e890a328bcc562831192346091967a4d3a53844d36cf0609ccea935082873133d362433139a8482a656e45c993e5632b)
(br 129
(br 149
(k 6 9 0x42d4d509625599c282aaa766220aab6086713a8367c9c1333133d0a224f926516b70c333d0a46840a745899e8519e950cfa09294351daa9393f64682a34cea7)
(k 7 10 0x9d0834c96211ab92648fac4a74588581d63e6746aad822ac8d2c47511a24ecfaac3490a4e8590b91bd53b3904c942751568d60846ac419e755ba64a111aa7458cf2463f59e651824c53949d9e7514111a98ce6462ad8250c9ca872767bd53b1d))
(k 5 8 0x4accea12c4619622f9121272b8384f54c8cc5d9e9d03ac75422341427595c7556c1))))))
(br 120
(br 86
(br 138
(k 6 10 0x1232ac9950c931435b9234f8ab26455d0c934a92720c45a4c8cc8c7cd0d0f4b246296b7a188b49cbc8f8997dc845d87e945162eca1a16af4c9562651f2848f8f224d434b2ad6f13)
(k 7 10 0x1e58f1fa284cc4c439ee44e8a751ee5b93e859897c85a3a1565bc0c3f58f238f96515e7bd15231fa5bcfe2612ac710a20c93aacfc49bde327b2464a89521d139891325f27226b7948b92449f10a4aa4e3307081a1e3e2542563755948fd42c8510b3ca56621d63af9))
(br 92
(k 7 11 0x1e4f726a2ee0a8d0fe638f72ed9e951220ea912862ed3991915465069567abc4c5193a8873cc47c9c939babee0f194a8870f2439d43aa562a283071e691c7e0a9f1152552212a918188ea2a7526a82a34fe286899d450d1267a555eab11d0c333ca319aa84fbf52a0a31949c9199eaf13e67c6e6a9d)
(br 87
(br 74
(k 6 10 0x1354c53945427b137c90b83aec44a1647d137caac98a7211b49cfb07418465314f5fa206726722a4f5fa7d91a7c1bd0254c31d0c8cce4ea50c7ea73234888cd4c4dc8d7641ca1c6506cf)
(k 7 12 0xca42cfd22acf10e82a7cfa4d48aa6b6121642cb78392f8cd345155389bf4eaa122a0ae9b22b0b5d93e224fb4159a1f44560e23e9ba627d39d4c514cd414fb232468a99e7dd0c8a9531de3b133aa6412783ca51d143194f6288f767c66aa0f71a9f68f9ec27e3e89024483a1bde328eb3e6a9d))
(br 93
(k 7 11 0x3aa7c4651b10533c8cf3246f909f99e4641de65b10731a0a465e6794fa5426c951f64641de656426cf33126acd09598a354e45423663135ba649b926538930ea4a8fb233cc4659a454fb074f907105469f49b679052368c937899d56ea1)
(k 7 14 0xf746a144288548b344acf327d0a1ef199aa74093a3cea91668cf29d3a1d48288ed0cfb47d9a991199f8cd232919184cc2e62286918aa558eab11f554ca4291f4f87555841c543a9224748e9cea60657ca2a914748e91d7c98e861d4336aa9181898c0cf779c7c4f5f28a8731567f0ca8b8e898bdde7134c91d23a75089c0c97a271b3dcea91129465ee4f86740c8ca62f779a1542b7)))))
(br 125
(br 147
(br 87
(k 6 10 0xad50c9c94a42cb11633931d564f84f9545893e7fa1a0c0ef218588727c4fa0cab2305d305224144494b4d1053ab053e1445292a2959aab12a669d672c3)
(k 7 11 0xad0f33faacb38419e649cfd62bb0ce415825c8c30cd619fd563cd625da3c9ea0a2c4b92244151a30cf33c942c13f879a3433a84465e65097c8a90a50882bcd1ac15da7c3f90e3cc1cd6287162834c9231512a93a60bcc17c89304c607d5d97c89305e67913a58912834f86088941d8c85c8cac8a59e96220d1566d0c218d6828a58cbcd56c7))
(br 141
(br 140
(k 6 8 0xab2bc4692657ab4bb156588675293e2e4ad2acbb67d1c2b4b1988b19c89330e7f07018d5a8b5285f2953e254a54542c48d41b3556c7)
(br 70
(k 6 9 0xb92b41dd1739a72ab0f93f87d50aec4299a9c849c5d768f20e3e5073f8ad2ad0533882c1d769f1562649f5d8ad2ec9ea0a5da7cab318ad2c4243233e59aab07d58aed06c7)
(k 7 10 0x559761f2911f29356b3c5da7c112b94f8cd24556c703998eab9489f2c41f29155b1e722c455b3c414ce5da7c588831e5054f89155b1e6a7109f2c4ab7a87c9869594a4233d078295751c31956c7a18bb0f94555eab9dc2acad238cf30d2b4713e5891555b1e6a7f)))
(br 138
(k 7 12 0xb116335049a1d63190874a9421164650b9fa1c3fa852621d0b4c93745c4d5324a95722c8ccfd268758845d079fa4d3ebb0a255cce14b94cde86033a567248852a1d5b572a661c1e3209c9ccb1266a75719a90a273f85abc588834f9562ac4292a9f0634589fce646a58c8af27c27c8712266aae7f23858a527c4fd06b116266aae86c7)
(k 7 10 0x4f9e6b10a543ab49b8cf216a5568294cf0b12a52c6672af2462c441abc4650642e46ab9c89dc650b217233042bc8b8c8851ce16a55688cac491aade6c70ad4395e284992f8255169fac44cabcda2648d27d8228443ab43490e50a359ebb))))
(br 130
(br 93
(br 80
(k 6 10 0x10a5262715252c10ea42b3c9598224e44e369b67a0f5916e4d87b41ccf30420d2383a26af3a91b450af91a2a48d2b45495c6d276789593f273f60e7d226214932469f2363223479a7e0ecd)
(k 7 10 0x21a9f136183273f47d4fae44553e106af67a54282fd3e883bf52a1f437a7c9523d0ab121a30507454fe21a3ec8d154d96e41d2110758a0e4e9910d3e9363f486a650e4f8a8a3699538a8a644fbf41234fd9e521f6831b8399e20e86a7d828d))
(br 121
(k 7 11 0x247192321f657210a15b96233d073f88ca94a88f3076392b41c55c7d83270c19b8c729cb716f4d16ecf142c195a4629291ac4ab08d338f245adc282ab4392753b063f03142588a55b8b92c4b729453b063e172cf0c320e9a287514f54d42a9632f7)
(br 79
(k 7 11 0xa12ae3f151354662a7ec8c8398230642454fd91b1c2325160f233c91541cfe2467908d2ae867f608a514ac148d5f270c6112af6188316e4194d4f48342a94c19589aa241073d42a94c17a88510a4ac5441861a6840a84835786f12333a848342a963211a50a8f2903e9fc3fc9c8595d060f1b)
(br 149
(br 99
(k 5 7 0x29cb70fd49e8224c8b91ac491982ab09b11a4da4cb224281a34cea5)
(k 7 11 0xa72dc67a0e7f121538ab3fb040c34299d4a6081866745a94ab678a50e6cd20e214cd6199d4e504286830711633a942950a46b3d6f1b14a1566760845a9493aad9e3043f542588a56099d4e0cea126419d0a4cd3419d0a45a9aa514222d4acf5bc0c6794a4656253450b3c1414296e065854d39a94a68a16788ba43610f74d52a0d6e1432432747a9452a9d82f7))
(k 7 11 0x4594ab91078d9438aa4e1fa8a83cc566a50e4e9524ea16792752abc31d1a46c18e8689abcc70fe6386d60c0e82ab14a5588d98f1541d6224ecf2c4a55789dc642c58e57c8c19efd1574d41cfe0932656307638284a1a5632fd57c9c0dab1a994a7a93b504b712a49d4aaf83c6eaa83)))))
(br 85
(br 99
(k 7 12 0x22b0b29a8a982988c145687270fd336368ea432b2368a8274c14399a750ce48582a54548aa56071f0cd7e8afa3446c2e424749cc2c1e4959884aabe72fd09557c563e15a8711ab111b2186c8c4e9225889111a48c8d9a2c44c53a4c51b2111a48b366a1cccd019dfab19887b42d222359a6d4a89899a9519a918a840ce46696407323a5672913ccb191b48ab54b19)
(br 87
(k 7 10 0x49d870b24e1e4952c4cd8ad0c455220cf50c5432942fd8ec4c49e2a49e1623a8ad0e3e287153f47e9438aa448a8cf7e89d3b8fd9fc7627411159b8953b8679dd362af13272cd486164e4454778ec4c47d2acd7e8cd13e8ed9ca1c364e49cfd4e62f2302c4cd9c9953a4548a9fb13334ea0eb4319ca19154853985898a0d626d1133a83bd0d86cf4a91b24220d9b4d27a9088f66ce54b19)
(br 129
(br 160
(k 7 10 0x10b1fc93b3c7e8fd36a423f5552963aa719ab708d3f68e5b94312a2951a675384abf42cadd9e1f267a627509156c54ff1309d2aa8ab050e1fc8d9832753867d148999a7529494a4295454ce19b1b22a795bc7c9087f226913394d3c93a09d43a6d82f5)
(k 7 11 0x588c14699c5b8c12750e304b1095336aa5362af933c7c3061a47e628ac2c2352249ce63346692af92c452a34cea72624491319b1f7c848b347cab62a7f0469314e46093dfb1f26e98a730b438915389ca1b0b2724f5fa85c7c46a4e254cd7ea9c4849546b3ccf23))
(k 7 11 0x670be4499e7914e52d2167a7421e964acf390b04485824c4c3858cf3061a27c79484b13362a1831d47c85bd48f8c1a1c56820f29e96266d5456a42668ad58c56327f0b73193e6187ec9c3f99a194a5254e6a706713c733c8a566ade5627e33656a70959cd22244ad454feb78984ea7e4612295a9c4ad22b726a3688d30d9e245132c62a7f0679ce6a4a89d528912c62a48c23cda41c54a56699e331b))))
(br 80
(br 140
(br 93
(k 5 10 0x7e99e950b18aa144bd133a857bf52a2369fc4c9f2c50b314744988aab59e91091a153ecd)
(k 7 11 0x19a5290eb110ead11e2c54e4842f9e56e296cf07948adc2890e79ac4ff2712219b4d45833a7d0a3348514a7353915294a727d62294cf5684ae6285294a5a5e1cc7f89a456f1b036add22668296f35ba144990e2ca855bab66208348ab59e1e622ef39ea140f320e7ab742916ad52bdc568f70ad67d2cea33d2a0c3a39d49f0ba9113ecd2b62a46c4565ea5a4266d344191548ab54aaf))
(br 145
(k 6 10 0x2c43050e49cfd53c0c4d8cf29d1b14f0346858a1c58a9dfa8b12786866c9cfd838cd3f466a354e2349b67aec19a8ea64cf8a9154d92113f9bc56164748a8873292f3ac364e3347527c4aac5faaf)
(br 129
(k 6 8 0x304539f2b114ec32aa449f2b708f11aa711333ade5290a94538b14382165290962670da449e56f15)
(br 123
(k 5 8 0x9acc43e4c39aca69666c4c215f2194856099f0d)
(k 7 11 0x7999a8d3f47ec545699a7e867c4c89856c4d1644d53226ad39d5c9a8b726a63a19fb630cf5ba6a30c61a3a630c661b3e874b8aabc8e907306264fca993e4991ac110a57b3e4254c7eac4932dc49b3d0b1261cc9fa4c675b89b2c29367c4e2abb10e6692221de60f3438f2cf569073cd6248479a1d821e73d484b11e458a7443a42c13986d16266c1c15cf2cf242c13cd76115486a66342c86d0d5f27)))))
(br 140
(br 65
(br 82
(k 7 12 0xcf2dc618675bc9c2c5274788508f42ac433b356f1b1213369a484a1d2d5a18ccf1625145c45e9642d63439cabc959e62be9a082288928b11eb130c48adca1a2eaf9c8915692b3cca695a4fe7b4323d0af7)
(k 7 11 0x24ecf4a867a55ee2543a9fc8b4f8cf21cc715563b342ab4b67bdd3ab9028b0c7b955a5b3d3a18652e86cf4aabc93a361169f0d2488af438d6b71433f93f5d8274eb4357b3e961a43cd1b34cc64221442a4c5b9ec4993a4892b798492dc2a972349d686cf7bab49899a19a93274ca1435c9b5070f63f4db314a8693344e8bb3de2e2caf779cc50a2bcc723c5685798e6d4aa1e2ab1))
(br 82
(k 7 9 0x166725693179b1c5896e5688510a39ab58f2706699ca29d8956790a242a9dd4458e75556c6c4c4a1a635d4f5e626e2169330ebe6722e1175345ebe2c4b736bce7212679a14639264394b57d6e73126949134394b79a2d5af7)
(k 7 12 0x4a99b1b3dc2553ebb10753adc49c63d2c256f367bdc91b36aa9a8c719ef708767aed3611f4ac1d3eb919a48c4990761a473945c8733a3a20e931724d91e5111f1722625646875d855572c741c31dfa7b90b3179ac42364595f7ba262bea5bdde65f9888b2ecc791893d9458893a5d560e0ff1b12648bdc9aaaa29755237314aaed9ead)))
(br 99
(k 6 9 0x4a99a45d62fd14a8eabe85c84336aa8e824d6266c764e16266ce44a963317ec1c255361f28710eb17ec7c544f2439622c6061624cd16430d)
(k 7 12 0x56a7c428f566a9c30467438910f35899d4f030cd9ba1a4399e5385899b078d88e9e6b12b4cf1faa781a2c4355a26b675548ec1c90bd4256a25455f3f5173110aa2aa30d5887ea1c8b8ae24cce4350ead67886b041f59a25327262fd4ac1d3e41c7a91d1eb1baa835c6c1dd4662055358f32786a654ebb))))))))))
(br 134
(br 129
(br 145
(br 168
(k 7 9 0x43aecab13e559dc2c63a2c53e2c448a65769b142b18a19584fa85774d0a75d8652150560831e56ab176871770558d84234c79592b30495a869a0864c5823066e9f13e4d90eb38b10aab99baeeaebf172588b909b4cac427cce45a857ed5)
(br 105
(k 6 8 0x26c47458a4556c71764750b55885176713045dd856287142304a15d8772ad05588695c44f4cf292ac75568ad20ab115ac12857e9f)
(br 133
(k 6 9 0x324812844f8a143b046388d2850eb10b1284ce284f24e89b1768760afc5745a97f4d4e8c721d83310992ac98ab4f25a9421f531a48992844e97e8b21)
(br 147
(k 6 10 0x98a6aa286ac845d99ebfa4d5c829311625697e53977494ccbc2b55613a2f8ea9b0d590ab59229c2b65e873556a59c5a93b310ce519768110e4fb057e2b4bf26d434d)
(k 7 11 0x1574a4abc84a28879fd84338ad3251d438d53058e9b0b52e6ae4252216b095882b56a5251a293575fa2d8211aad2d429d6a81244b10b5234bf45b06c229b4b0c12ecad4685da1d6a474ad182bb5fd5e6226c4e936bf18226d7f372b64a63e5fa6e8710e48a9d4335)))))
(br 130
(k 7 11 0x2541c5565ba744ac699dc9b90ad44865e9584dd464ea10a19653919241845cae727106930e57215a9721f55124e53657214e89a91a5bc7c2ee7a5fc9d2b50b3c215ea5d92f08b4d91aa8cde4227c4689f389546902ba7d1ab9949290d35fcbc5ca8627455a15ea11a3499442904592e57f271322048f0ee8b4e90a1a4b946cae72c1)
(br 105
(br 96
(k 6 9 0x9d2841769b43ac44888d4743baa250bdd0b4391f50d8eab15a2b65e909621c4a13d50e49d374a450a1d7e9f)
(k 7 11 0xa8c9c2c6a31d16216248c75562d4ad0b543a865216e9d16ea109b3892a50ad431cb78fa4e90ab69a7b0f55b8835a8c72264d652b7568a12d455ab6d20b742a841dcf55b9569d09d2356e4a53e55ab464956b52f8b11eac91438e8f564aacdb3106aa1cab5a846b1cb713798a429f5689fa5e4e66e875889f2dc64a1d4315))
(br 100
(br 175
(k 5 8 0x58adc7a894a34f50718e91ab543b041394190ebf9391f08750afd1a15b212856ecf)
(br 155
(k 6 11 0x45ab4952349916f212c4234d55ba44488a114258d0d16512e29089530ab512abf24ef5989b44d831d0ca6c9d4e4f845a6d272350ec1)
(k 7 11 0xa72dcab2856110e55895a5eb70ab4894327a69ec50c544a6862fc5fc9d0249d42cf25e9c8f7226ab0f746afe861eeab12fa488d1f672bf93b043c9214e62a1d51525443ad66229c97a1d82252b3a1c1952b9f836ad6622c45f95b318a89b60a9c11a7b18d4ef7a18f513a3cad494856ad4f5988d522c4e92277a69ec1fc913b88d0712b6634345c545365e2d4f5989391eb31a19b56f4b)))
(br 95
(k 7 11 0x234f51434696eb51724c89f5095b35031d0d6a4ae6a6d272265773725e4e4284c74309f3c916b74d69613e46ab49916f211365b8bb4e51ab111a5c54d36a866f1511f15146cad274085bcac235463551e43c9d42cf1564c9554f8b5214559321e4a14fcd4c621c50a7e162ec40916b12568eaac50a7d361425cca4a8cd450e6a93a5f490d221cfa13a555cce45593f4b0b95595a5d8b94fcdd1ac1)
(k 7 12 0x12b2c41e5367acc44c521569434e56315085a1c8d4889126c9d234ce2355a52c674fb0421d365692b177310992c53715368ab2648d29c8725e2b62a15a33a1d0a9f60a842069a4d543988ab26ca19aa832866aab50e2c4ad5384195b15115909094fc34a7443a641455a799896277156284ea285066d5b8a1a645bc84b104daecad4594490943535390a72dd3642cb143aee626d15656b066eb5))))))
(br 123
(br 124
(br 105
(k 4 6 0x2849115658ce4c90870eeab26c5fa86971d)
(k 7 11 0x95ce48ea562451ac12baa5a72ad056d0e96a12a219498a3a9b2b6ba26d1d20c0ee934d96f2b12689a8650982ada5ad44e6768e8a1ce63e514a2aa27306d60ce65626c8d15a5894560ce66e2844da549ca3426d6a23542750612056a23562830f24591357d433996eada5afc98a720e2a30a12c68a7312a23495519620e28b56ce54ba19134ac355434b5b82ac48962a39ccae16c9))
(br 103
(k 7 11 0xc327319041ce633171065a97e2fd92a88c920cbf509370e651afc324a15796a8340c9c2726aa064e116832b66e49c5353993d4c15b3937a35933b11d2424aab66e64c4c9c86149c1b583395f82d6a34d15a55ce66e29b211825cce60a254a1a744e95a9b0b92b6ba611512069b2715a2ad3a51ce6332b)
(br 96
(k 7 12 0x6524ef54ac2e656b5071164b995c14338ab0e6932cafc558bf26e3a3d46548b4c13993a9e565f893abc31a9c47ad48d329397ab248989344d431864e91d4989356d2d6a21449932a1c9c3395a8d5f88d1262fcae0a49c9587398861d2e524ae722fc61d2e4f4364858a4452d571d146c911752d2655ab5a67712b499434ad4b4684991b2b8288d474589569112222f4b11b3b55ab5a6c7)
(br 61
(br 105
(k 6 9 0x12250adc5089564aac1c4a18e992b52c2aa84a90a8724632474c946662b12629f9263a97e0e648adc89a9abf459313b85b9634316294cec475224756298d2d8ead)
(k 7 10 0x93aac93d34bf25e9f8499574d272a6d4e5645c5695494cfc5892a5095a2d4ada6afe87190ab4e8c92432b5ac145095a58893a9cb7648b15448ca53615a8ad132b516b510af41857d0d1964a0420d5a2dd9291a68a694d3c8b72fcc72b30c2bc63a0d5a5f89920c4c906ad5a94d16b2964d0c5691d286ad5a94364c4e634b))
(br 54
(k 7 10 0x21d06b1284958b98caaca892790855a0c8ea56938c9612568ed4696b51195a8b5908c358b2424556324912323bc7562d31424e41aa7589d2d7e2af1d2261d455a0e568ed2d6a54c29b4b54e569316a5b8b520c7958d0e321428516ad56984cbd4a693218643d74e2b50912354e4cb542fc61aac9e39a559331)
(k 7 10 0x30c7aa344195ab522652e86c918615af51628508342ad687190c95a89da4d5a24d4b44d3b58b4c56962274b12648d5f8b11632b162474ad499874b5a8a1a16ad2c4a5ad59214352d26ad23ab50d52150eb1699dc5884e56256d0d1a2c57e2b49dac5a6c7))))))
(br 147
(br 99
(br 105
(k 7 10 0x1394c4711564669a12a7b9ca442ad364f87b4a923468b72ac55a728d989311ec8eaac3cadd22ad13e2449f428a8a62916a9319c82f8eea327c2de767b0beab56ac44e90a468ab2c5224f84889097d1aab27d5ac1)
(br 145
(k 7 12 0x468f2bb24298afc2fc714f84aaad229d11d2453a1c4914fae427a5197d561565f8f3719882ec795fa648d2ac1e53246b5642ad13e5d90a2927d42432c748397e9f24432a0e5faed3213e49afdaa10c790f2aaa74a4aab0956ac45591a16251a34ab4889b172bf4f8bf122ab0fe34a355ac1)
(k 7 10 0x56ced5f1462c5274b0955c89f5693910f4358a0c5353948851908a3263435694358aac265159097309d2b633439894313a42a4d0b09383a356211aad27c9310e1f52610ead46d5582bf0a88839cac60e27d83050ad272b13044d5622ac9fa68acac60e83b18b90bf4f89d2bd5b3108d5593e6aa444c51541ac45f9624fb06862c4b90f54fa744c88657c545890b4fc1c27d2246b0546fb)))
(br 79
(br 105
(k 7 11 0x242ad2c42dc40afd3a2ecbf50882a74d520a855888d274851065249b91855d6d0b989e55a5f03e8e2b72bd3a2acbf1aaaf0bfa6aed4245cab415621e521156b110aa1569ec388bfa68951ea6aa459217f171365f9d48faad424d482a14d5589b49a91a4293550d398297e2353613982a15ea215421c4a11568d29650a155ac1)
(br 81
(k 6 8 0xbf15ac946498aa2415624150b52c5f99246c8c870713a648915c846c8c918718c99331568c92ad625f0e25f99212343b24919e55a1239aab51ac1)
(br 93
(k 6 11 0x509925f9ecc120a4dd05508c17d95322a83d8c428dac15fa4c608b91a840ae44cac4c15f8993051a354133312c5ea6a9f4956483e9331513236a5448a1441e969797e75508a148450d4446b060b23)
(br 87
(k 7 12 0xc90b1838a130586fb15664922588a5a843e875509624e95a833d882a844087525505509628320ac3368ad60d0c64899908ad484c22e4952325457264d3464b5499408ab324993552226562132752b4d510ba69326d50845c8746ab58323)
(k 7 10 0xc9484912c4a5a0a50d92558937d8ad2acc917256a86467b0a15b9055888d2857230c5c94258d0d566d08364a0a163637d86a9e4a112a6aa0ab92c6470711a08791a86ad648c3151a5a0b435588541542c1)))))
(br 59
(br 105
(k 6 11 0x48adc102d510e519c63a0ae49a167b9cad44d890a629d2455e5589d5bb242fc3cade6224cb790ab42b7436490a136c9262916a95a2ad319cac414687589561465896b1d4e41a53a46ab526c1)
(br 81
(k 7 11 0xab2fc58ad48493ac9122588ab2c55a274912c5921625ac749132490ab4a323106488932c4ab56843ab49515e84a64911aa56ac5931520a2c5f6212932c56a2a6a742c43ac5930715641562488b52c4ab568b1204992529ca929d12343ab592c1)
(br 87
(k 7 12 0x5a99253539305f6a5b0c5f99353132489621865593264cc49110661ac4da13261204912c4f613246afc61d2d0560d0c0ca99355222358211ac111a5aa663a26290a655a2749914e2644cb54b62449d2349921d9c4c902489d59323)
(k 7 10 0x978b54160e9316e2d52641d4c369092c62b431622ac82956b136b0c588b18e8992acb1568559e495156b164c8c29cc62d50529d864ad053ed2624cc355b045597e22b43649070b1368b12fd0d6a325070b1a197d3a2fcab2c42fcb19ca56b50fb4156254d6b07a88c91874b414bf3ec7d85aa9e9611aab15a935f93982d0d8273))))
(br 74
(br 103
(k 7 9 0x4e456993650a35fb548c86715a732ed7e1372164d4c20d722d58617e932a250a0d7626d55414a6c65472b1515f8b52b4af17e739b851d4457cf6322bca117e3a9075182d0c11a6ac855a136a364850a0498a92a8a9b531365460e8d3557723)
(br 54
(k 7 10 0x1928f1562ad224249d64a9c5a8a12c53abf0c930d6a5c843cfd627f04cd456a13264d4d235389950891cfc33afd62bb176214d558864ad4ab47858aed7ed3069d66161a47528450a45866a8bb4c8918c383d544e5073f069a1e7e8baed62af)
(br 61
(k 7 12 0x2d6565689d64a9ca69534ae0ebf15a539626185b8ca0a0d550d92a7a589330df6919fc10f7320c53d2d9252c838c9078284e45c8ab4d95d8c98a9b535f8992c433afca791aec5d91e2848290e8bac57ed3)
(k 6 10 0x499564851aad0712454e5fb245584f9da2eb114624cbb98aa2588b53245a992812c54e1333118681106b1578c32c4791628d0c651a4661b24418b146abc2476715a48d766498d2b9887358afc8707))))
(br 96
(k 7 11 0x4da8c32936af0a728ccafb246958ca52d217aaac3291ed307d4d8a31462869ba48d328e4345329eac90579a68f2c8870a5d463a2cea6c2592a3388a35cad41472b324e22acb514e9d2c846ce573050c92ecfa28abb073649455d9f69213651aed7226c23ab539976932aa474c669a74b2bf)
(br 103
(k 6 9 0xc908728d6b3d16a5c8c34eafc388af5c87d4ec14156b92d67a13a5aa8cbb5f838ad60b5112b4e9922335348c619472b5ac845c9214155e20c61cac46b254610651cad5307d46c8d76a1)
(br 131
(k 6 9 0x1aab9142b52c41e48d588b1648730e2a35a85aa8d42a713a508992c4214c6a15d8a893c6751afc4894216a82ce56214275618649f4a14c8bf1427330c4c8a131c8daaaf)
(k 7 11 0x20ab504c93a509cd925da9c829925a8d58c9517a93626d42af0bb4c8bb34d42bf1a61f667578579774b19257bed4e25ea114e34d0e2d67b512726a94e34d0eb10d36a94d5a9eb2136cfc2c50b559763d45a8bb509934d0c93e9429912250936d5578a30cebb5f8b52844cabc275425aa8c8ca443542c9434d3194d08743354fe13648b54b551b24535926aaed4f23))))))))
(br 138
(br 105
(br 80
(k 5 8 0xbf2bc126bb5fc5c255928717eb70ab1d5363e87d5b8ad2fe2e10ab12fc46b050e9f)
(k 7 11 0x22e55a540ee8d908a30ee9b388bb3252ab522e11aa34bd8e5b87913e4ab248589f9b9842358e710b73b851a358e519893f13f371164fadc4d93e4a91ac790ab411ac95188d55846b1d5a1e4a4a1455a2e43a353ec10bf4a9165b851ab58e1dc4f95ac75589bab4bb11a4ab249faa654e6ea5ce62e09f4291a710ee63994419761e53e7d155b0841388bb4289da2e7b9ca550eb1))
(br 99
(k 7 10 0x9b1828d5550b046b06ab4301a4ab51ab42ac8d51ac6762345597ead2764fd56b1a1c642342c67719276235559fc2d46146ad15e9115f3115557a7eb111ac1a1bec4d448c655a244b15d895156a30ab56a162969fab632910872fd1ac111a38a168cac6ab23)
(br 93
(br 140
(k 6 11 0x142c92c49094258afc389425893f838b928443ac6ae9311a6a96255c64c84a12445bac6a628442ac5267d88d4dc589235791a2c4fc97d8e1655c48cde469f)
(k 7 13 0x2433713745c4c484b14a91616145cc6274b0b14384991aa111ac12c5135f8a114260afcb144e6e26337297177d8870872c5164aab44a6ae9b0b114246972c1abafc50887389622a9236191cd40f558a4353a589b64898a961374b64a2e26b7087918af2fc7d8b146898cfd6a874a85cd273710e9bc8d3f0b))
(br 87
(br 165
(k 7 11 0x8332464c4cb71f65592f09b4fca46d5093958864cbc1ed5b299887d10e4fab46495a4f9294e4ee8d60d0c1e55a2ac8d4889ca34795883295a8d608a3a6cbf11a7c93ead50cd45693927cad4a864a349516e9dab642354ab4ed620eca6aee3a8ad5bd0d22234912b43aa7c2e9b54319)
(br 177
(k 6 11 0x4dd2f1925085697e8b60ca4245f609f22d5a8d2c4a12c29191cd421e470b1424ed622853e25e9129a43a77212464e4d59dac51719)
(k 7 11 0x4e562858ad89cdc1dcadaca529a90748616fb292525929aa17230ad32464a4464a865e2ad3b588a699f5390c6489a86253435f88b1cc3057e58d0c42c98942b7568859dc4a6868b64c4e6e0c92467667d4c5fd0e3215a648bf142952c68673217132329aa16a37d8c126450a7c60843a2d421a50b90ab494877858b1284918cb264757)))
(br 81
(br 165
(k 7 14 0xc10c1648c14d55a8720e11a8ca445096a468b53548d2c66a8cab48988fab68651e32c94386a9622c45146ab4a1a3222f4346b254e8b22e838c92454e95058956ad2622b582c9a18ad2445aac4c19a9078c9dc608c93b8b13062e15a5f9e460a366a4254741e329f)
(k 7 11 0x22e41d2185a6afb01e48d4fc2d0e8b94f230fb53885a1c9f2c60f192268592942d56253435f93b2ac41c8b9dafe32058a1d164a8bf3bab452443c65164a8eec908cc855a5c9922ad62235829f9194942c9fc645688764c848ccc45c8a13384c4a2875683b9168748cd5f757))
(k 6 9 0x46ac4a10b133906b5162c926e538fb48d0ead1424e4835a8b0c8c43bed5b352aa162f52b592b70915c96a0a2872455a15a87508b52b64229c214ad5864649a1d6319))))))
(br 132
(br 105
(k 7 11 0x4bc950bb38ad464976a113b4f4958fa5e90ab418f3b45c97a765f568d52c49f255762b438ad456922d50b12acda9564cc45d8ea428bb5a8b14be3a474c92ee2ef917624c9f1569db1d5a21d4b5a8bf0a18e976870bf21d429f42b04122ad3b83c8eaad192951923b90f4b27863ab4569d424c9f245622455ad51555895a95308bf2b41f4ab21d624a4219e55a9f428af4dc5a9624aa1d7723)
(br 93
(k 7 10 0x2fc5fcac4d6c73720e2fc539073e50eb5a8a6a1aac907cd4d16b55bd2c29cb731cf62059e1474b4fc6ad8e0e10a41cc4cf95c644292a12a875a863a0f6f4d8bf2965a9432f9a8cf16ad5324b11aa4296a8127cc713e27e96204b11a863ae4873da563323)
(br 99
(k 5 7 0x60d0d2b13556841ab5aa0733dd0c39ced2b191368c86a8b14ac64c323)
(br 87
(k 7 11 0x94d551916e8cb2425f199f8bf27f193d8c92d5834312a354954d8772b5572869b12a35495b7c64c3230953563213e6ac8d192dc3557e3056b7156835536bf1ab190ca3aa84165022654260ad63a0c1a1c7c7c94360ca44fe7683c6429e862fcad9a88729d078cc8eaa3053d2b4771233b94e83a6c1b686b716a6a8a156c65934b)
(k 7 14 0xad10ab129648d1942a845696e16243c746796f2b42ad45b8c2c91231c5928c856a1c56a9c53a0f194281ce86c920ea1c644ed31648c92fe862563227c16a87a1a3221d299aab50b23ab84654391d5c7c8b5608318ad325164fd0c56d9e46464511625696af91925ab063e87060992bf27cc64748fb249f38c5c5a8bf17ec94d8bf12a3aa7e330715a12b0764a9e96a3)))))
(br 105
(br 96
(k 6 9 0x195363bb249f0774993e63ab45a8c7569924153f4b0ab328bf13e8d829ea2fc87126775ace4828f59b90ebb)
(k 7 13 0x17695176a118ead16f1f0b76495b2f05da1c4e95ab70234daabaed0e950d556b1e76274ad27c5d93e8731e5e10ebb1921929523576d59bcc43563a3559231d5a15af50955895ad50715b84a9ed0eb59c8b70589b52a875dcfc285aa2fca120ab14f8870a16aabd9227d370be25357a59dc25479235aac7568af27d3716a1626d4aa1d7723))
(br 99
(k 7 10 0x8d13a2c50a6ac6485962fb08da88a68b127676838ca0a7d9ec46842c2df62148d82b046095611a7d588854148d12a46c2c58c653e1941650a8d8e8145aa8d0953c945468ab2350b0b0a298885348469a5ab195684cab45691a4a90b3eac57723)
(br 93
(k 7 14 0x1834b157a9a2667cdc4292a7a9aa254d59188ec8d6a8289f10eb17d8c128eb54dd052ce9b91dabc8d3624648ecea3d84679822a6c189a0a7d87d476475746d442559e162b50c64d95e48d0e4dd9e950b13692ad5988cf2b421e46b17ac643ed233389fbec9faaf2343c2c828b54fccf9b8325aa1b56b310c9284da5acfe96b7)
(br 87
(k 7 11 0x10b28d1323285c8c9199e1eccf23285c8eae4644f93f649b46495acfb79846099e19ead06d9889b42d8267b26ae7305ab249f354ad8c96e20c9f2325bb24da07d6495a9b0ee56a35834b0b52a66ab26be828b19b4cf8c8cf4dc7acfc61867946a79dc65f60b19b5ab193ee1739)
(k 7 11 0x19ea721d0a8d0f521d6210e855a849a1d5b191625688552d6a30d1364adc29e32464fbab8a71515a9dc9fa587a96a28a1c0a2ad42a9c11628a1d5a0a287648b12b50b2353f57918325363990b414fb9cd5c3b8b69948d6493f4b60840a34b52550514e2b49babc8c64a469fc659ea3))))))))))
(br 99
(br 140
(br 82
(br 125
(br 144
(k 6 11 0x3b94f2334d3b3342352aab27c1cc874aaeca5a4e116950af22c9d9c996469dbcc91a7e29c9f063afa2ea32ac87248b1146432ae761946745c8bac43b94516ad)
(k 7 11 0x1724aa7c21d2abb13b2ad2aad20a21d76569445d9e6568ad518bb5750e2a69d9e6614a85692a619ecc42baad438ad9e8ad51837d2c8da2aad06f2ac8e69ce52a254ab66a4493a722ed3b969392ee7a46d3982a041a6959c8875d8d34f86ac9c4acb4469a7397988da2c4aced5ab1))
(br 105
(k 6 10 0x474488ae9049152419e73215b92110290c7d5e89149409e64e5220da9f23e8b588731226b47d5e950855188b4a9ee1ee51a24519ee8b2887b9471d2bd2227ca194979a768b58898a3e8922e42ad)
(br 85
(k 7 12 0x810c24099407323ce5024e4c295123408339848950d231368591a939589cbdccd8e9640b2892566290891a57552a34340bcc2eaa3a08a33dc9530828e164694642ad1ee668594481cc7b23ce52a57c7bc755a91)
(br 70
(br 121
(k 6 10 0x2444a8bca9c8b359ee8124e9c895ce48aa4eadaa87b25a9cd7c458be5bd2c455165b96c539392752723a1ac4368b1116579eeadae82a8da30ac52b310a724e6321)
(br 145
(k 6 9 0xcd2c4b9162ad10258a54206c2a088290f392b562590c228d024888758d0c959462735d439622569c9852a90cc45895d5262b1f)
(k 7 11 0x2b429d760f34b4855a5115a911225da049595a358ad8f8579bc9120a4aaec93a428b89548676ada99cc0bf2156856c85124a837ab4d6224952423551748696ad8fa8c256721849105c9441ec6f9da0a599cac6aa2e41b44e4ce6158a5662930814f9225682dd5b2f504a4a5656ca45de3b17a588ea72b10f7a0895308f728d021724ace56267131ae863308a321d62ad246bf43)))
(k 5 7 0x2ecf3141a6d54919234fc7c7989309323984b12567ba369ca06aa6f)))))
(br 88
(br 131
(k 6 10 0x4c53915b3b0f2f31e633673051aa1a4cd3889156d5449832a4c2ca0e773f09d6ac5c13ebb7d8ad19a71aad2454ce62ed264187e939aad4e0a4c4fb8b84c51abb11a41d55e695)
(br 138
(k 7 11 0x8312a56b4c91957430952b6e22e2baadb399d8ad244cd55bec21d5a286419a6559e61076d9dcc52afd2767997e12b3b41817d4691a1cf37daec28d0e459224144fd0633646ab468871c479a2d2a3ccab246388f345a54b755)
(br 145
(k 7 13 0x1768513a429a4a1935416725d841c1441aaeaacd1767888720c716688d2760ab908ba8c872acbb2725dcee6a3cd392ee0a24daa0592449d66ce41b59a71356aa650bb90aea23491109a4a1eaa21c28cec46e969c90a5d97e6a6aab417731438f1262bb5c8833c5222ec43bf4574c293c2445d3e41878bf5e617f313ed76b90f32ac8e69a44da95)
(br 152
(k 7 10 0x831c4ad1647ea727997617f3b3ccae2ec34a150695073286699555a2747991b3cd4341ab5ea6a846a8c8b9174edea8334cf34297c429aa1e67313b79ce46990679b54418d569cfc799535f906bb1e63ccab20cd39dbf52a6d)
(k 7 12 0x2ab3b13908f559da0c15b3baab4c54e7227c4e52a9169bec4193d475358b91d4d55743106698ca34d2a1224399471164488b2ab10e335562e4669667683122d3aa848aac48b4c4d62e355354389117ccd55a0e8634c4897266a0df66d)))))
(br 86
(br 91
(k 6 10 0x2442388ad0e9652d213dde68d1317989acf686ab0911ac8a21c6a9e6962869fa6a910799fa9f9150b317b91f1ea8a83ca6c9f429ab3190a0c3c83495f314e8792629f8859abdd22d3)
(k 7 10 0x4f444afc34d3b210e278a54989e247cf50a33190a34389e23c53109d98c84a28725610e8b2626997e5f3888922a8b2461850645da62af317997e423ecb94c4256466999cbf1e643b55e29f1433d91b50e629f828a24274a2872489523484a243894144931274a328a1c2883c946429b0a32287b4a851c566a919d8519231524e8aa62f51313894b4f523350a22248d8a9317ac84beab))
(br 92
(k 6 11 0x13b1065fd0c30cc4488ce8d12aa30f61067ba1a629d082a0d363cd054eadc7892217ef54153a083ae8713c66a7aa1d171ea8abcc17d03054689c9fa61244f1107409e35112278b352a9f)
(br 78
(k 7 11 0x18ca320c224c68121c9307920902484814485197ce29f11220cd33352a102956aabc244839c41c66244bcd1a4c4910d2489c4485e64bcf748a25a6b7091329317a84f9229513998bd427ce305938911c47a93b40a4228d2289040d56128e923230514e5ea0e52b312787b0c68942838d0c2452a1230b38c8d9aab)
(k 6 9 0x930ce3c5761c490c5d1a49a9caf23e2fcc248c8778a7c3883888330a34da1c4f6ab16e3ec8519441bd41c4da41a6b150da286473da555691))))))
(br 122
(br 125
(br 144
(k 6 9 0x9f4e879568ad2ed633514a568bb8b856976a315a5da0e362c498a962b4bb9fc5de68d272183490f246cc5e7270c12b54ad3)
(k 7 11 0x1e641cf95d8f39ac5ca19494f53179827da658d47494c6172714a988a52c65a18258d0c4fd473185860a95a628cb114a58cb4a69e656abc51b0452b4e4f15021d76559c45d9568d51898ab43e55a545729f028d4e624b5357cac4456864c66a2c446b35f2ab41840a8c6a9714fd0c27ca52367298d4c98cd49a956608914e531123355693152be4c613952abc4fab5a71b))
(br 105
(br 86
(k 6 9 0x11aa32fc512ac28c2f95679256631b13f50d222342adee51988a327cab60c74276611c4bfa48bf2c8294c3414ac5446852bcd3b3eace1ecab1566b1f69e22c791562731bafa366321)
(k 7 11 0x1aa475215bcfc4bc5fce61610a9f157398d869214d58ecc427e621f32d4a42bd0248ce44893f318d8979844f89579cc62a0f7504c2409f63a4554f1ac4fd154f5e67d2726acc642a513a11baaa871d3e93e4851d131369434c63b1b11da5a0a90c9d5620a9f2871d10b10f153a9e6484f70c293a1ca38e9f54ac1))
(br 130
(k 5 8 0x9693d4a423503398d8166ea8d2de42a5071204b18dc1c90a4e35aaac1)
(br 95
(k 7 11 0x908bb96a631724f1523a8aa2e2aa9d13e98b064f030f925a93b063a2b442b04236aab18ad0c2b5394e8ad609034e45060f278e8af09f24d0ac1163558a8204b109d3a8fac193d24409635518258cc48ad0e5b0b)
(k 7 11 0x12b0a1b064f1d14381a4f0b28650d5e50c79a872760c543065649d3d2374f35852962609f31b42eaa4ac57e571b42c49e364ae1773989154ac98c5de6334c12c428e722459af914a609631d19a2958258c5451915588f966c2e872d)))))
(br 125
(br 86
(br 144
(k 6 11 0x3c40e68a9566a1ec893068a34ca2d7d4a8d1a6515127c8f93cd272c2d352cf45290b3c8515330b78846d0b4ed464d4f9a995769dfc4fe16afa8a8a828a95a7392761248b8bbcd1b31)
(k 7 13 0xf11e48d4ac9c27c8d989831714a2c869a952a9ac6c297554c42b2873892208731d2e6206ba1a1d63358dbe47889c8d39496418214639aea8d38ce686f914615646a8d2246cbb2833f58cd6c209f2357e5896422d6294869c2e8278a548d8b19193f85be6aa11246afcaea6a0e68d4a9c479828a8ca091a28bce6a4fe86871625fa864d54669c2e6315))
(br 92
(k 6 11 0x1074143cc458b63fa17394ac541467585883a5427479234be5fcd65208344a8cbf1065f9f4589e2950a1a2cc15fa362a11b1549e0a9f22a27e725d89f13ea39388728e16a5)
(br 74
(k 7 11 0x10548485aacd52468382d9a69f24e4848769bcc45aee2ab12422ae2acd0d3a08939a685c556242c7993ed390a94938d39491b4e493c1c69a960a22479a4e27da6a590cf45f9566a841cc26aa350b34d4a106798f369c556331)
(k 6 9 0x1215f9aa9d10b51915579761f2a314669a7cbb5fa64698bb9e89f3cc85aee42a52423cc5fd0d0b34e2ab109f3cd3a2344fafc4fc85820d34f9e721528cd0f349cd390a967a89))))
(br 131
(br 120
(k 7 10 0x98a64b110b9888fa4e85cb4aaca59a2932710691bf50b58a548fa4698841d8c5192b239484a97e7312a8328c51c2c93bce2aad0526168fcb5314a8b127c7e9263f53e7d1234fc7e0a28c97a62bb3ce2ab9)
(br 95
(k 7 12 0x22a1ec83938415767d9189f2c63e1c4b10fd58c7e7a0a4c9e1281066c8d4e5193e711237ea4e42d27a4ac6aa9513e4698222c93a0c469cd62ad09541882c8d3e1e493a729d4988312b7ea4e85a7c4a9278289dd262a933e915414b18fae48a9270a33a9622c5aa49bf6562a64ca8ca9a4e162648d1724252b5142c7c89f274ad3a90a1d52a6abf41d50b29d3e1ec83568955dc9e4731)
(k 7 10 0x1627da4c9c5264f290cd4a8955ccb44a5395c8669125ca04712c67afd1557e8a50ce2ed4a7d24e7e9f2ad518fd3e5620715d8eafd4acc425a939fa8152891aecf303ec8dfa6f20d49588a52744692b39505491fa272fd1c6c2033bf4df39588b725727a09f44d94648d3e2c49ea829f41c7d7305)))
(br 86
(br 120
(k 6 9 0x1212161eea61535bbde0621495132d569cc4a4a7a4aa3a0594396345262957ec8c26428d564c9d6aa2fc98a7b216abe42ad4610eafa1a462ac992aa71485a715)
(br 105
(br 170
(k 6 11 0x1230a3256128ea951512a2649585cc4426468a9151564ca54d5989c4528f78e90357455a5612911093d88b52a2ab1146425620f2754f858d7c4551b4947556c1)
(k 7 12 0x90a94399ab312421f4bf296627924252452c858258452c862a4548a9c455c86628d24213d3c91b215282948ba4a3582242d51325285f4d4a558a16790e2908fd486168d98d7c848a227cfd424f22536122b490fd256733146c8c52ac24251508ba4a95624d5291fa4754b49608550f2a51148d8f29d98da481885c0e3a0793da54d52c242e925767aa58494d304a3956a5908a52ac186934d4862b41))
(br 95
(k 7 9 0x49c515827ca2a8d1629888d45582fd0c14551a40e6a426164e43051b351633d08da2cc5fb231aa8a9039a840cf29f8587c983034551b4122a1f5097c88a9868211b0b24e8ad4c7ec8c7c8875593303989231171511639be5622ac8b1fa93a1c247490e2f98a88781a358355)
(k 7 11 0x1465899c7913543b0428d8221d62fd14628ce224445ac43e6aaa4b050f150f98d84add4ae9f33d848a3146878a8c14ac52aaa989444861667146a594d3e67b43818a32551d3e48ec2c3a82c6c6677ccd458c243e5469ac549898258bf646ab))))
(br 92
(k 7 10 0x58ce4cd27266bf47e87925537031124d92a669631512b13ec15193d505153060628c9b2068a93d7ea7e461fa58c8d1541c149a846cd4959889504aa1c4a9d66a12b3582a7e4648e2af109543916418f130440e623f64695246938c181923969e33508d60c143c4c13a8fd3e92a0cec146c553ebf)
(br 74
(k 7 11 0xab09f1ed7e1ed0b504cd55d343e99a40ccd84c8c2349f5f88d55939555631520a2428d06746d0484a5a4b6430b558812c4505567507b58a7da6a51a65f941559033f45593e48bc42c5fa78ce6473d04d91a78c0c2c5fa85c8d5627c51a46d50399068d7e923aaac57e0bf3dac4ab1325f9621367b55a7da731)
(k 7 10 0x81c2cfd3c45b982555621366727d4ad309f20c3e546754c90b3f44fb4d62bf03f57f3521421c9f5fb553a28c48d034fafcd32aa4285b1ac5f4690348ceaab6088594d81a46ab1224fb4d4a27c132b77888d1e26320d7ecd15627c9169a967a89))))))))
(br 124
(br 122
(br 105
(br 91
(k 5 7 0x89a44b523a2ee429912f8ea2a4be362462656c6b2ee42a5)
(k 7 12 0x236bb03bcc636af11b4388aa55562164e5318da455ec90410fb9089598984914388da2747242969322967dacf2d9c91b6aa1c908612662b3757a941dc871f54621c23d0e855584762619e428f08ea7296984b24791d0c251ce4fa8752b0420d7e4744c9022babcbf9b8892548da261273751e428f2fcce20c4cc74c93b88123b4327223761419925da3c8da2a27ebb90bec3241852abb8d8998ecc50eb5))
(br 129
(br 100
(k 5 8 0x5fc8d374bd4325e2347d9c85b957511464db04b1a1c74a188516e55c6c5596317a8a1731)
(k 7 10 0x52a1ca7216486bead11d43ac4898a72de5660853cd4339314e50f0b919210fe55286791631b54e8599cc19baac40826e4258adcb24ac909073747a6208194a628326260ab43f99f1da1ad42ecb1a8838ab4b133955246bb24298ab4f20ad5bcbd2316a5894e4f8b756cdc8b9558ed0d1642c474fa9b08b56cd582bf))
(br 141
(br 125
(k 7 10 0xce43aac4e50ead25ab1182214955a92d588ab2d498ab498ac6867f161948a3486725166210e48a7298ab498ac68627cab2bc2885940ad420e5ab1a8a34176a72acaf668a321c1450e53cc4156aab4a4419ca721c5146c855a2ac9915a22d76418852b4fe51cbb38a1d6335)
(br 100
(k 7 9 0x21d8258d0cac9439c855ac438a8d2f4e6a31d0b13e851aed1e10661d469e0e351136c10fa38ac6aa28c9f156872dc5b8b89c50eb1a1cb43c9622552f13eb1258af2dca72544aac6a625491a1c43ac51a0714698c29c4aaece35110f4342d4731)
(k 7 10 0x5855510b52cc44e50b35662af1464885dd566257e42ad0774ca2e20d0eb121645d3542e622c4cd0fe51a1e8628c9112ab110e52b0429cb79583bac686cd96aac6095509b24e4258adcb22de86256a199c2c4e649964409628309558aed1e10f39095afaec21d769ca8685c8ca88a1ab4afaed0e162832b4bb5bd2e62b5)))
(br 138
(k 7 11 0x26f4b25297adc3ed0e0fb2309196beeae27f49058a2677abc8d2f086399139fcdd5e058bee7e870b1a4cb5770b15a488c92d5822471712687588c952c7da968717e388ab48843c8d8207d43c8d63571928ec5d4743)
(k 7 11 0xafa58b25885910e5bcc7314daec5895e07fabd0d462dcaf05fd0cee83a8e964d458cad771d14b2bc6a8a338aeea25bc5c1569fab90757855d3f072ae875dc2c2dd6a7d92b23a1f4fb56c4c8ec5d46235353ec468fb56c4d5e11f13226bf16722eabcc51a2366b232ae4fd578bbed7721)))))
(br 86
(br 125
(k 7 11 0x98c4d0b0a59ea6a2ed5785c843883398ec650d8214e43d0e7e5d8508e329051d5c50cfd0f35458a126f0b578a317657c2eab1526228e720b143ce410e51c54e221eab291e29ccc6862845a90a18ce6579044993e69162551621125548d54908ee2ed0e53cc66b1b)
(br 137
(br 69
(br 95
(k 6 8 0x177210fb031ee14e638187121e2b43055b0a4221e06155ef3507d539354c47d7badcaaa2a142879a94b55e62fd)
(k 7 11 0x14afd15f1523e508a1aa85b8992850f4b1ee266073798ad48a881d7d1a2631b131afc85154d89bc55fa22b3752d6ec90d54388dd0d3f5b841d1aaf26241d36a19fa87155948b598ade964746acc47ba6c4c50efd378fd52c5b5433f50e4c56f031364a686f70872656e2dca7318fd49cfe6ef113d4c5359089f94f438a829c9fa1e2b554f4abcc5fb23))
(br 74
(k 7 9 0x1565fac491123290c95556248c544dc5f9933d8fc8446cf7558fd48457d2d7e6487f236a5cd56b3108ad24a1cf4820af8ad2494d553d2a9221ee43d2c8d91b5f237430872be7f0b27e4fd1b55bf662f1)
(br 59
(k 7 9 0x4a53519278d242be92590af28d7e6482655f15789f4a58c99f88ecfc32692c181a367bd0c9f95e475297b8ab8d93f18248abd1b8a84a53543b04918188d95e7bc743de862bd6f2978d54af9fa354b54d4afbc696206b51562655ef19f8b52963f4de21d56f18d88552ca5afc40e6e26e96b511ac92be85848b54b5a1bc5ef31)
(k 7 11 0x6496a55adca719229cb778842add566729621de2559fc3397e19cbf4382ad226708742922cf16a4dd42559fd6e1e2913044899c559fd4f0308aa349ea62856494b23e4fe62c9079a5bc43c9828baae2867f23438c948d4e26b6324c988989ce428a8a781a34469267d5fa8c52cc98d8871f432662509ce4226460a34912969197e2c33555c9ad2d3f9ba862a0b250a3491147556629ea65e2af))))
(br 131
(k 7 9 0x146a5c7c5da9685c8c47523a596f090f15782aa9395afd7658d3f23a2fe3f4b51845cf53117eaaa7aaf08b98822d0f4b9eaee46fd23a3c6523c6722be5bd2c21506254e642d46c90934a843db4fda590b3f546f115543a167ec8e631b)
(br 129
(br 69
(k 6 8 0xc69192351a1c789433f592a7182295424559278a7c4544553efd3e87ecf42a855afa350ebf13752e629091555592112731f57e2448510e39ad5e2b7)
(k 7 12 0x6726c338fe8710e2aa893c4f23c4ce1e291296354f2a13fadc2d5232acfea70ce57c2d59f4b48d0e53a8c3386717533a3546bf0258f6f14d85599d9e19c278ceab438c90e6244ceab48c7ebc54e0d2a35fa54234ce15678cf45599d0a3245d4cef12ac46a7ad53f8234715f9567899c7895691a1d469f))
(k 7 11 0x2ac8aafcf113f0b08ad0d354f9094550f23064a7c8d17e2c4c14fbf62e1e4c11faa1c24306869f22a5a9e222a8bd0cfd91a2d0f4b2be1e2fdb189f0c92fe727898e1642caaa7afd91abc5396e14b5ba2ca9887262b7a598d6a4c54345420e2b5564894a86a989f29c8751d55e31b2aa17f43a59e22d45b88d2dce6bf286c92a6a1bc516f7)))))
(br 80
(br 131
(k 7 11 0x1d4b525abb10f1b17624678a96a3246bb968a2977318da344b5135d9294b416a7310a63afcc636b70632ab3f516360c6af28c73146254d557bc4a484cc8e62bb96c2c7886aadcb116e58cc63630cbf17e75214955192d4dc27d2a0eaa3cc5aaf157824d7e7521457922952469ea9576fd)
(br 125
(k 6 9 0x28a514a55dc851b22e28e2a8dd0c4555e4891ba391b5dcd42fcce438bf578675dc2c22a9f2fe8e15e5fc551b3391b17f15438b11769f2bc4f857cb5315dafe2ed3)
(br 137
(br 158
(k 6 10 0x42b4c514b77b9352de064fdfa34cf1143789a6858e99c2de961aa36ade0607b98d6e85355e2206a70ce7b9a6b72bdfa9108b2bc9b2dcd3909fac91e245cb71a6a516e295a757909fabb)
(br 170
(br 138
(k 6 8 0x3f4d35847e9a63f4d3b9ac2651fa890ce698d32be6e1928b4396e9b1a6458fa304af34ca19a67ea2e3abf)
(k 7 12 0x4a4586628e9cc98875246528ed2c324e626af7069ca63a9aa1c64ade964d4b716ed35dc6c2bc4daed322d5aa1d42dd76999485f9d45a8af34cea998ebc434d6132a563dcb721d361f57e2dc4cb4e625d45f9162fda69917e21d36c18e8304bf3a9aa3d1565b97e6d132b59ac0c23429e565fa54578af5f9d6621565d95e5f9d63afd))
(k 7 10 0x2eca58a2cae065dcd44dd5e48d925dc541a74581852d36304d322d7f438a94b4d42be2b377ec745b56a3dcd30bf69d5c4297678cfc42a82698bb78c6eca2c33f4844ae971b9a8b52bcbf0f17ba372b0736a90ac90ce489925da2e8a27ea593fb0cd452e56d50bf17f2b31d15fb31)))
(br 129
(k 7 12 0x4742fcc34fa3b3504f9f5092966f1504dad6da859fa55e6b311464a87ea9cf76184fa34fd10e9b6089b9ee8f33ca721c43a6d6a244b5136959e4b09aaf75b88b0f7a5a6c3f6628488d8e9cc23516871823249f10efd459f57f5508b4f9367e89a9fa852547ea95624749f5f8a511d78a149a90a19d4a6d1aa528fe848bf33a7d6f3d)
(k 7 11 0xab23a64afd2310f0b0bf8b84f45c8b18c60bf50f4b1352aafd9184852d85bc47ea4715b182ba6cb7a5abc4b4f12de566485a95e52d6e6325629cb7a99cc438872c56e830af29d2a58b0c2bcab3382d4ca8b438913254ea3aac6caa99225a136d53f6623c66b558d8bf17eb19cc9a9fa52d6e8325a78a8e563245b97e64cf478a963c5061cd4b84d5686f7)))))
(br 74
(br 152
(br 90
(k 7 12 0x14e3fc6c53c0c78bdc428e646d3f7881f693348ab21cc248d631b34e726710a46de28182fedb1f13707a593f20e8b91e43c6d0334e72830d3a68871a4d39c89b0928758821e369b78b2442cd34c99e538bf45ca7217073981b5330729d3655c9b1175fbec4d93f85c1d0ebb)
(k 7 11 0x2bc1c4619691325b0778aec2730b3f4d357887216fb04d9850ed35da942eda62bc57aaca1a16fb04f97f398bb4c3f57e45da6bb968236919a7559c99c248c281a0c839328b8bf247073ed0ebb46ac4788f740c39cb4e240d4e0d343a2e9f0839fea22472d4da9d7646c81a6c81a367bc2c43b4d561fcd303fbec43d5636699cd0322e207391c4d343aec2268dd0cd3b2a1562c9))
(br 158
(k 7 10 0x1210913249f10ebb5889f324bb90b4c649f61635786b3ed772d0f157963163555dbf64707055b357e14155bf4f1489212427eafc5550ed311ef1242fb5d8d364c4c27cc9193575f8f113e42522244ceab2c6424f1aaa72bf81827241aad9abf325ee2728d4d458922fd1577ebc55f1f)
(k 7 12 0x9f2ecaf23e3de56ab0fb5da9440c64a8d7e11f7bcacc9558bf34cc91930719afb5d9c43dd5612d66a8d7e424a5cb48fce42357e48e0e899f6cd5785465b2344cfb5d992810a31a6ab2ee2a2bc5195f1f44d9af111340d09023d0f038fbc66a41c42d5f1f1a7171f6bb96822d1a648f126d5f1f091a1d175d91769bee2ab1)))
(br 68
(br 158
(k 5 10 0x5f81069927e3ef15b95ecd0b7428a7226b76ab242bc91559f644da6a5)
(k 7 13 0x9f0b0abd1a2ac85abcea429aac913e216af7d9033dca32bd5645cb769a945b896a12630ef4b0c685cfd4623e8ba174d2644d96e85ce55e26cb7474c9296429e43b91729cc6a32264990639aaa1cd0b2dcee20c51b24c6878d91729cb721c5b932bf133138184c94a6328cc304dd36da5566b030abc75324ac51b25aa26b2b326c3137b92110e830d589b25a6b5))
(k 6 8 0x13ea31a627de2af08540d362362ddee91538d510744daa9157b245f9a6648d33250ab1146819395790b7d89c904b72c5a6a5))))))
(br 129
(br 122
(br 152
(br 105
(k 7 11 0x4a8833245f86d43aed32b52b4608955d8909eec147a949084c91a4ad65215d9370993cc855a09d2fab49395ac15fa7c4853e0fe359b51d42d0e475eeab23a0da99216a507d8ea750e53497c75ee2748aab57e0bb9ba34a5ad642b7)
(br 100
(k 6 11 0x11b043d2d3760822d0e5bd2e3a8b855a1c36ade374329a5358229a958dc9ca488d2c4b22acda4ad44518a33a87bafcb74c86d255570b)
(k 7 12 0x45ab443ac458c9c2c50f0b22ea58cfaba4e858569e485bdc9093e61a169d0f2b12aa49d0b3cb066e2169d3dc9386d85b0682ab23a8ba364adee1772346c5dc5e4e16e8a8872de3b4b15b37a185592a36a3c2ecda2ed2a870dab785ad423447a163a5d88b3dd6a49d0b0bea1a2cf7569551554bd0b50d331d1234be6a93a8617e16ad26eaa92791ce53a10aab08745ac45693a1e50a9f26582bf)))
(br 144
(k 7 12 0x3dac417ecf5ba742d4d35ba94468fe06746ce42f94b4167aac2b46992346aed0e5b91d2ed7e9b0fe938ad2aca569833e4eab132bf0ab2fe3a2ade62c491a957657d5a8d17656b4ece6b2be48c4d91a5ba960a053a6e9d93c8c4cb057e09ba7a9ca1d4abb13ead13a52adda67d13ea09375a8bb5f84f9773724f2b828672ec9f6985bcdc294ab9bb4e2a4ac49cb795c159e8f)
(br 148
(k 7 11 0x5cd2426d6a568872dd4a4e964235464f8cf2dc5fa7d5a234b509f2c91ed3528a54a9842551a27c5f96a69c54be1fc64a2c25686b53d88f16a64a548ba468b67823abf4e92acfa89c42829555855a55920b2a569a445a9565385ca7c6993a28afca79184693abf192ab2e489a4e45e86b567846aacb534d4a81)
(br 138
(k 6 10 0x8758982305a72303066ebf0ab338f260a1c5fb4e4616a69bce5f411a69b8649235fb06922d5412452b39)
(br 142
(k 7 12 0x4e9dc40d9c8b91ac41024cd55434bd7e555436987d1332f13e43d0d92c114a2fd6a286d332522132bf32469d3ca5d0d833913a4bd4326a97d558229424e3ea1c899ee8f5294355b05a60a73eb0448b3d935107bb4c60afd5f24e2fe46871925fb3c19f3d9390b91aaeae34c7b97f0b9c891a1c91ac5e629443992698439634742d5649d7ec10a3558c15fb3e8741)
(k 6 9 0x1822944d6b227e86c19cc6c27cbb2c4c19ac5c69a6a34c146b9338fa22c6734d7e811a65fb067323))))))
(br 137
(br 152
(br 74
(k 6 9 0x56943a0aac2655a21d76b529633d7650d5abf05697f15a195145536c91434cbc46483d94a875d95ad310e564369e34706753d05562fd9efd)
(br 54
(k 6 9 0xb5296c92fc4294b510b51e2ab2fe3a64d0c5c93250cb9558b95f8ab52c456c337176bf50cd42dd92294fa1568f2c29eadcbf50b4c5f8a13a852b4c5dafd0e2dca7136672fc48ae4488c13aa2556fd)
(br 59
(k 6 10 0x3aaac165565fa74a50bf50c998ead46996ec90ea5a8aaa757e78ae43f57e122b169867add927d13226cb7648abc74b0cd48ed0ca0bf556182a713acf11af75f8b7698d326469a867eaac53adde2ad)
(k 7 13 0x2b452e3a2ecad4cad422a5ab053656856d0d4e1328928654d439bab56ec92a2266867e96ef1162294895b8a5285761224c92152add5ad31572a6a5aae7b94e598e8ea5d87516e851435122b43648a1a1c50d4b54d4eb7568bb2b532bf))))
(br 86
(k 7 11 0x14911f4f6822fcc934c5f8c169a2e931d0a12fcab43aaa21c5b94343afcd30a98c68d45cde93150a7648a75597e2856e142b769833d04a134d4a29c870d3aaa6a324d3a49dd823244689da1aac23686bf122a0a559f291614393669a6a34c234a19bd862a0ce438ee5bd7d9f21)
(br 92
(k 7 11 0x60aacbf19e60a7a17633b066b050a8a6a8f2dc912ed9e41419e8e9bcd54909b4790e2acee5fd558329043cd5820cf3b90f415a847eaa750874eb3d7e78c745b855d1e6a0a3a6f3560d86524d422d7f1d2ee9315)
(k 7 13 0xb51a6672444154a16a64ca464c859e3262a9524233e0a33e6a33c67cd4a53563a2962fe872914b8e977351925dcde2a304cd18267c145b90e5f85396f3f304cf9585397e43b04cf9ac742ed32294a721cbf609610fa5452b2b10ebf67ca49789b2fc9594c56aa1032905bb4cf18ecfc2fcce2dd7648b3e7aa1))))
(br 74
(br 103
(k 6 10 0x4a45f96a828b52e5e20ceb924542186b52ac61afce33515a5ca6229c4855a67518a710e3394ebf45a34648a0a757e13b419086aafde22e478cf60b272622ab315fa0a2e5e2fd)
(br 82
(k 5 7 0x4c44c5faa109153aac525fb0509889499d1790ab53ed3)
(br 138
(k 6 10 0x2ad05262c92c42ae722ac9b224a0962ad9b8a12c5414e57f4304699d560f2ad58e6e2843351a50d8646116b12e60b352624c562fd13e0f29f8b84fab4ab2c4ced3)
(k 7 10 0x2e5415242c57339293052170919220cc95a95584843ae42753ebf17eab2c5fb31095a853d5589b1073d5a89148448d055a20a7e8ad69c5cb1a164e53d7ea1c4f5faa791833a82ab0adaab2421d0626d9256ad45a867568b599cf755bc45a96256b4e627b1e2173413c60a1a755244354abaad06122b44394e5f8c94599b4d908f134cab216c914e43ad493a7264aaa7eafe6289))))
(br 86
(br 79
(k 7 13 0x7e8d384c8c28d1b15246429aa34d4a2de2b410fd06743cd646475094489ad045fd262a4f4698d345d254aa11fa9a9418a8a4b4d4ab107f19c7ea2d4219d56215156493d0fb2f0f352ac5a613a3f51669a257f310f211aa3ba8d397843d0c3f69317a58750ce23516b907edd4ce875fb0427afd9193d2fc5fd1662f116e454a514ab76987956d35142468f31522a9ab043c942a59b86aa2a52d26824c5e321)
(k 7 11 0x12328d425a88d246a3649e2871e245445697430c143962fd64a9c4c96211ac143afc909e20f24690ad32d535988d3324b511d318cebf4494b162c9162d3282bf12f54c8da5a83218a83cdc43ccc541292b14854ab7))
(br 92
(br 79
(k 7 10 0x19c8745c529829ea46a1182146c10cd33c8e6a1e4b12b2898aaac56498a46679abc43c66a19d1727afd918468fb498a8a4bf54a26c22c6746d040af6d5551b3560c14117559887ecd4d51164e9fb054483a91a8b2aa7908745d166d8a88b0cf1508b46c141639bdb5559aa16939d582bf)
(br 64
(k 5 9 0xc15a8a53060a8f0859faab9190b475821829b27afd52a1c16e0a5086755b3c19e4667982bf)
(k 7 11 0x8296a58882bf54a8f136870678290ecf11a4e94a78adc2dc878e867a34ce2dd062dcabac2504f19c983353aafc23c3fadd4224e7ba6e8f136875a82766ab77887ba3c7b99ab70ba7e87ed5582283154c4aab049e870cd9aa2a2349baa891a63352967a670b5988872c62a7f558988cf22c8321eaa9d0b73186722d0e354ea9b019d1b5560aad7e6d)))
(br 80
(br 158
(k 7 10 0xa55899c6794a58a0c910b51ec53a969a19e4619d9e8118620cf32456e2d2852d662918a715648add4a09193a9c8d0ceb7679b43f60a4147b429aa1e24d5a6859882fd1633bf4d39187eb0cb734d4a9f)
(br 152
(k 7 11 0x2c4872945fb4c5a9865891d5fcd421d625fbf48a97e05599d7f15608d32fcfa2dcbf17ec13a843d2d2f2c43066e78c844d982bf42885a4e5bd3469962fd242c152a7c5a8b0b4cfd8a92115747bdc7b9624d9a8f7aa88b29a7ea6c3f63a731f44c84ea6c7355d557e6d)
(br 170
(k 7 11 0x4f882d344ecd4fd53b0c535152951e538a36788ea050eb514a6794e2349b43884a0a8f29cda2953ec1089294f21f4a5282793dcdab707d648c14f84e99a8ea12890fa84b3d0219b054541564fc9e83090c139c74dabf)
(br 62
(k 6 8 0x2944d96e7ec151511d4a57e811625f906415928b0b13f8bf22a7f3c852ac43f512bf338bf69844afd169f)
(k 7 11 0x60a34609d49d13666a144e882cac9b2fd1a2c50a8b22a848f72fe3a22ab12fd9a6d085339a66088296243a6cd33f516a50cd2160a1ab4110b053d84853e85608bf30d9e0f223517050894fcde2a0b69f09b9b8b78299c4da2cc10b14f96ed352db48a85897f1d9a89ac8c84b3ca54089ab048e8c326cfd64afd1665)))))
(k 7 12 0xf101b6972b26d6ec908a94a9f5893d5bb4c274c1aa8c18aafc34d6e23a7ecd5555f85553ebf0873a83f4eb5536aad820f2b755469c559234d4a0b28f29ccf2fc5fadc64b4c5196e6785fa0d33351557b8c94395530c995f9b56a08327d7ecd13e12290b4d6ea50f740a0a2834d908bf2944c94ab708d559b428d7e8141ad67a89)))))))
(br 79
(br 144
(br 122
(k 7 11 0x1050a53060b1b0bb8c8c182bcc5d93911abb11acd3588d9885f22c22eaf318c846abc60aec4e949569625d97c0b2ab2928db3b364f232365d8852c4bb306a22ed178c82fce4264be306a2f393bec27293abc79add3a0ab3ce33312629bace56e4f23055a3479b3927799f71556882ce4439e6d507d9c8796aaecb725279ab54a4e5272b4349023ca9582d3)
(br 140
(k 7 12 0xbe852742fd354153a89046c159a335aa1e66722c5b8a761c6c3364679aed0aa10a32bcaa236c915e69a36b19882ecd336b2492162d32bc98aec698875d9eea2508a31158f942af142bb66a544a8519a65f1a450abe6a4242fcc5aa1a679cc4698aab4518834583cb4d6e578a328eaf079989f6bb3352a28caf0f2d3568618c6851474dd8656a2cd31e6206c22069a20a8bc8cf342aec5359a46abd42a5)
(br 125
(k 7 10 0x17693a148292734e2a7d0c169a942fc89454a59385fc54891625da95a6950d39b93523e2c5262945fa5576d38b8589929508560a245d8a69329569afe4f3108da850a4d45d95f2715e5db4d2a162254a15db4d4b3d1468d879234a157a1628caf304a52864e4dd2712a9ac5c7b30445c60cdec3150a5c7c578ba95a6ad)
(k 7 11 0x3cc2dd0616ec92ad0561c6c20ea64f5864b456bc50579abc56a4e4c616a322a3cd4a11258a9452943154a89d1e335454d50b150a945894d6a8f38a8b72c54a7d0a52855e5897e95988951aa52d2b31236a59e8356974d1e24aa6a2967b6acc4c12821e697152528b8799e66ea0a955ad3))))
(br 139
(br 105
(br 140
(k 6 9 0x368beb12247d85dbee7e47e462c6629516298ab4429760da953564e1e4852bc4aa4696a11025b8bb4a83cac55a49c4286d939773d0611b52a535373c94743d2d42a5)
(k 7 9 0x1152129ca2b431154aa623f44ace67a1633910a0f331aec24a4c555b2314a8a90916250c552a45458983394a55a3f54d15a5c542a6a967b4b1825f94a13d5da952a2955a14b3d828648af2ec1b482b128e3eafd43491765681b6c2a12b56254d435fcc62afb))
(br 93
(k 7 9 0x2fc5b9faa1296a325af320a11ab9285fb230da608b99a8c114b3d93bec8288dcd5277d859cc1a48bf11a535936798c9e46f52627d9464fc7b142284812c5f6a5a9835a94952c44292a24f3d1099ba5b4b52a85e6192950dafb24f3124e7ea864719)
(br 81
(k 7 12 0x2fc9ac8c38a2a1498297eb9162ad14956b05fb4b0414fb1b15a2fcfa3263f4b7ec1c293150d73529211a9398c9e4682bd4828958a8a5ae438a266a224f52b4c1468f514b3d28f310f5a1d264efb1f60a59c53abf0e2b114b2fc834eae4588a1c9e62ad2f8b927e4f64f311929113a1f6553aa05121028925420cfb40ae4ad0f241ac54b19)
(br 87
(k 7 11 0xad9a9fb230a14556f4b16e7ec1c79a8649c66a364650c93c8d9249e0af5246419e620a4ace49ea96f346bec9c84095a50a9450902d5079c9cb6959e9231f62c4a1296872782891a859a14a6aa134310679bed1f063a1a4679a869719)
(k 6 11 0x32458cc5eb2306b24d055c9312855afb091b25ea19250d2cb13342967a17ca558a0c28563238c8568ad9a96315465f6056cf5fb2319282bd44e60a2b51a2e4ad9abee368b)))))
(br 149
(br 93
(k 7 10 0x1431905fc64db31142a53043a9299b9e25f8bf0bf3a894cdd4aa18c82864ea53044a97250c1e0a9314a6087897e7125420ab95f9f60ea31098ca7e20a14a63415431953898a5478ae478a850b08d3c5054c52a2343ec157228b050953aa0b4b50bf60f23)
(br 81
(k 7 11 0x26260a361fa78cc51b0cd47cfe33470f15c97e3d5562ac504f18288f47ccd8cd34789922657e42d1f55cc51210705528415727aaac82afd8327093bd495649275f8ad255e20bf1d505a5bf45f8b982c9e3e24f050757ea521fab982bc493afcfb07)
(br 141
(k 7 13 0x1d4a5254b1334619322b4f5254c6c9044831ae4da2dca752d2cf24a9622848366c64368b90674aab5123545c9fa94a560ef10da609621b4ceab1565c8835b85ba2d4a2dcb13d45ba843f5164e51f1f4a13fae60e272b93d58305)
(k 6 11 0x11d0a72dcf2588a110650ae59b1920e608f12852a3c4a141d9a2845698279334ea1eac93c532254cd324f10a14a8a166c669a16256bc44a96266a85e62c4a6b35562e450c65073060b27))))
(br 140
(br 141
(k 7 11 0x912c4214cd2ecf15382b50a66d0c33a86ae0ea3c49146ae4468bb3a90aa1162ad8a96f13db7d0caacfc5bd2c2c4bb2b9e3579897c2dcea438a70f2b716e752ac50a1e9614255a167a10aa182850abcb766a245b99a51c66a8ebb29c82add420636699cb70c641a1d7220cd341466aad626d)
(k 7 13 0x52cbb5ca0491284b11225857212abb50885a859a2ad633f19a2dd06247575184a8b9284ad3a9ab4b142cd5782dc8742a85a61ed7709089579315d889698952ee46102894c434e633748e961a70b10e53c8c4394efb9fbc41465d9c44692af11464699a4aa45720bea35688328cd312b0519aab5886698c87123ab90513719c872e9aacdb1937a5abc498ab99ca7919e6bb12f2c49557842afcb143b4d4315))
(br 122
(k 7 13 0x334af34cbb2525898327176668a6971535724cd9ccd132b10ab34ece9bb0434e5f3193c2c53d439c858c8d762725055646a7a97c8c9ebce4f1d09eca4aa8f2214bb46cc6464c41e662c1699311b45c9625f7d8812c43cb060b1b)
(br 125
(k 6 10 0x4495b272625c8da44c6c8d85cc6d2791c1434caf4c52a2ecd326e93abc58a965fcc5420a31b48db094c989e28924ebf5c82bd436111b3f916519a657cc55b15)
(k 7 11 0x1053f491c5427ab991bc491a0a28466a265a25482ae45864619a89b1a8491ab62a4552309ebf6460b66711a5bd8de68978abc0f1b1abd06618ab08299d122e582bf519050ad4f556829e36379c9c4b5561728982841a25e31b1821155592782ac52a11b98a46f117e9ec9c5f96157c5542182fd183270a12c6d2a08799bc555ad3)))))))
(br 74
(br 139
(br 105
(k 7 10 0x1f64c5193694ab113f27afb4c49f86a9b663195893d4c4589aafb0fb3f5626ac654abb0b52c6721f691a2b212c4498f73156843c8d151133d83dac50f315dafc295762628a94abb7d82854ad52c6324c446a2496a42425215692d485e62349d8ded52c672a5056a96a62b51a58c563eaf)
(br 140
(br 93
(k 7 9 0x4b450a628d262d515e43ac42851a234af6a8af13f7da6287589b45f94e2fd42262bf23d627b11a234d52c5f620d3111aa13ed5e4c440bec536a6a153a94519065791e54c93c8d1398822d4b217d8af49cb0cb542cf)
(br 87
(k 6 8 0x1273988d14ad5519213f6263344c6a2f71aa2c96327a1d1c7d85891afba993147c588b146bee461849114a67a0452ac687390a146898a3452a85aa28562f3)
(k 7 11 0xb52fcb10ad5397e7b1315f9313ed4e89162a50a5a7686cf14220cc95a95a29d628b08d569921aaabc7cfb19293cc57e2b4c98394a4e423cc33f286294918f9434b17f2767a8c24cd246931588c90832fcb5499a48d44879ad4ad2ac98ac4f606f2348345ac4ad52849e9a9ccc4a5a84308e7132962b50622c519a4735fd0d9ef7)))
(br 70
(br 93
(k 7 11 0x19e33ea2fd06d4790e1f4b095aa59199f210a72bc717e891a1caf5256217e5790f2da880dabf33caf96d45430722a9488ad2562091d265b07a8810ef352cf642fb12da88a8cb5155880d2a72bcdb234545894e57a947d8d23ed4a57b3e42f520e44e6e2bd1b29327918545eb1b0b258a6a79c85157d899284712c45f92b54d232c4f37ad7c7ac9e5b31)
(k 7 9 0x5ab34545ea988cf23e36731514c56af70f332452ab4cd53839a73315fa2ca8a6241e7233d063d47aa0d7e4c433ce68aafd9224e8acc43dd7e5299f2156a8c89951839437aa6248d07242588b2984b198bee724b494a849cac424e7d23dea27f3d27e93d25f72124e455397d92796cc5e6af))
(br 126
(k 6 8 0xa32ecad3885dc1d62bf1392ed4a2ed721566720e8317ebb58c1427aaf528bb1e73f0bb9ea96262fc58abc58aee0ea1)
(k 7 10 0xf72ec2d4d240942558912848167d942b4bb5f942d516a15afb8d8f37b8ad33d4633cb5226bf0b13699efb5d8b53242b4c98aa8c2b4c9989eb1b16a64a0af7a19c44e5291922bde7219e87b3545dac6922b53d17656d94d50ee56ac428d925dafe6232464a5ab10f7290f65286acad4367d442ee467d8fb79c847d8d52c65a33c7b1a4992c56a54c1b54e51b54b164cc5eb27)))))
(br 149
(br 103
(k 7 12 0x538f183a8c2b63214305156418695fc654727142285723255a22c45ae4c35a88ca2c4d926b978849cc64699d571b09b1846496a50a16261b42397e2d45cafe860ea294b945a0e624f0ad3a8bf459845cbc415c8d5ca8632f71132fc838c84b4ff134666e12d2971ba9c664e1aa4c51aa8a272d0a1319271b49e0ebb)
(br 83
(br 93
(k 6 8 0x991aa4c8714692318c31a66622643ea3543072428c93f3f6261e2d5142cd1f6467b033a051a46d2d49cbaa9b191233d96331bf542a5)
(br 147
(k 7 10 0xa13c4f542419b4da49e3190cd8c8c39f83f8ab39924a1989b44eccd2c87330c5a97e5599b4d8f84c9864998a242ace6a517e2c8f14142c4e6bf8f8c92d4a8afe622b32d07f96d2479959828633ce133d2962d8635fcc54307)
(k 7 10 0x13178b24544a164c1c6689318de251cfc24e3230cab9888520a4c956f133512414f133466c7c649e33111a30dfaa18394b1b20a8c919133313999a4c5e219b194842ae333f16a8c8bf2acc9398ab78cc4da2643557e465927323298bc4cd4494af7)))
(br 95
(k 7 10 0x772127ec1c8c8f61314da172d07198c242e4a14996358bf60ebb05199b19a683d8db199883da4c569622c63e50a62730c64c986498cea383c9c1fa838f81ccf63497266c669a15a5aa4cc914d3f682ab264284b1a1899132f13f6267b03aa4e32156fd899b662f7)
(k 6 9 0x5353149ad43c4f6ad0f31266d98ac45d8995a85c91af75582d8a6ad4e6163195dc9c1bc835889ebc4cd55bdcf6464a319b1b1424196255bdc51c9d4a8f))))
(br 140
(br 103
(k 7 11 0x7b95e3dd1648ca9a7e1a516b527e3eea6af33ce45a82963ed5127a9cec8fa2c14e63a58a745a855ef30797a8e21fc8fa8caf3dcc23cc24ce71b3dc20e628fa8c3095335676af34ab45a8fe45837a62a322d3628cd254c89aa64114efb39b245f9f61a4a5262879191b27f13a3815ea66acc4a12bc4c64621de75710f3f9b93953498943233ce4ebb)
(br 82
(k 6 9 0x7da2ca334c318fba98cd9193b69abc334d50a166d1d5e83069ac5160cf393555ef30b14595ead08b20e8e20e4e18e6e0b234cc3313ed0e102fb0c679a854ebb)
(br 61
(k 6 9 0x2c453b24ad1f66495a23de6186c9162f32b4ff270b10b19dab57e2ac3ed319c9aab143b4c34d5650a262ac8b285e6f7162335424780d569cfc8b98ac50e0db3106998b554ebb)
(k 7 10 0x2acb12bca70d26489dcc562670bb176b147a4c558c93199a18d16bf0d24c56211aab087988871a67eb1418932bc2bcd344e62b179850a4c3cc34e7e11d168798ac576053bcd6255cc4539560b33158a1c2fd6222c3ce62bb539a5926d0fb5a8af2ad062d4af798699ee3ed4e43a4d5a28c5f8fb4c4671f6a31f67353cec53a2d9289))))
(br 122
(k 7 11 0x8d919a666abc8da4e69ad4295a61a693c167251e36830cf5a97e4d5279186b4c5156991b4d52717e4994ad37dab4698918a715ea699099919a6d53692341456b4cf657c9bc144386393bec1aa6143b4d4a07da966f0517e5ac4d9ebb1231359189fa35f713579052d48995f919312943fb3e6e2be6721e7e8d5d8ab2d5310b1a4bec67c164e15e5ac55a6f3)
(br 125
(k 7 10 0x33d7e6703babe4e69bcc30d46147152fe4e69b243699e21ca7528cf14a87a78939b4cf5faec4fd35798c915b350bb52b4e373d19211b3556856b4e6e08b46ecaad177510f2469e65dcd4568875db4eae0f246ab45fa2ac90ee56bce4f31)
(br 137
(br 86
(k 6 11 0x14934c678ab34d4a591a62bd1b67c7c6487b7883cc45d5d1bb28f3aea36be2d4399375da366a4fc78bde1651d573dc2fd32559dda731)
(k 7 11 0x29c539ec3da1c1eec3231a71514213f9ea1da6a513729ec22feae2bcbf14246a36a74c93d3c48d2d4bf43cc45f96a50b3c08f9e99c669de7e2ed9e1e2af2ee622ac47ad49ea866a3dcbb4dbcc698875d8d32ee4667a2a1f49b34e7a19ea32be5faecab9768da6d0b0ee2ecd543b4e62c9))
(k 7 10 0x19ea330c5596227aaf52b4c85a362c4a56986322c5a96252b4e728311b4da4e24f31859a6c90fe458f14155e7b833abda6f31e6324bf14e5f9eca533ea633cbf1fc5299f1b14a324bf67a8c52abcc6454a545818d4aaf22a3dafda6ad)))))))
(br 139
(br 64
(br 122
(k 7 13 0x23a6acb505146414ab2d4c98d90550dee71052e0f51585211933f5186ad4479d84335e721578a329442a9c52e3a64abe364842154a52d053259f517ba340a57b8cf51a3e5a28cf39e9f6a19233ecf31f691d0e5215ef3909233ec2355ef314e0ea992355e3ed46c9a4c9c908fb4855e28caf9f8a72fc23d4a50d9ea30f37d95141686af9385a88589a3c28d6a5792b2c2a6a0d4a58d0def19)
(br 140
(br 80
(k 7 9 0x43a8c5f851c750e4f23a58452d34d51eabc13d79bdcd352a14839072948494b4b578bf15ea56984f55ea57b9cc17257d360a534b133d6a34cf3474b96a87334c79abd4b2720e5395e2345a8e246b3d72234838d39babc4695331a9d4abb)
(br 92
(k 5 6 0xb514a8b08752aec272b53551eaf16a21daa1fa6aa1d4aa3)
(k 7 11 0xa72acaf0895f95e9d0bb3dd4e34d5623e47b3d461767ba9c47abc67a8cca424f715e518f728cc71f0b2a7b3949f02fb11d5195e8f44ad4578f6838d32726aabe762f81b50f3f1770738ac4459a67b8fb23d4624651906469a7394749ebcd5e34c3550ea30a36a847a8e72b51fa3cdaa1ef432874913b90962fb9cabc234d39c9aa14e43ce4d57daeccaa5)))
(br 92
(k 6 8 0x5587ecb626f706ab354252a2c3f48321d4a11acf50aec318d5415fa2523ee72450fd5da733746abc21cc6273057e935273052d4e2a3)
(br 80
(k 7 11 0x17e5abdc49d4e5f9cc41a3a21cf779866cfd625fa2c41ccf95a3a20e7364a8c798529aaf3474c619af34751aaf1f65f839c7d5ed319a938c61f49f99e7da0eaf15e53a951a7e9a6bb08d28cf749d623354b19ef749d7e19a4fe2683bf48399244d078e92d49c731aacd79a355e14b8fabcbf6992d25b3f27e679c4d33f4678d352bec7ec1d7749)
(k 5 8 0x2ac27279bf48d10679b4d4aaf24e69a1247c33a4e6992734d9249cd379bee42b5)))))
(br 140
(br 123
(k 7 11 0x294855184896252a3c52a842967331a9cac4d54225a9ea7e90a854a214a39924fd5b6198c4c9889cd4d4712b50d2d4af30bf498915b99e4c469ce54a24ccf0c250a94ae0a5b2cc45acd4d215aa116ed309356afcf62845750a9ccc51a08352ce429672214a53d47a8d320d4aadaecc4569399fcd56343)
(br 159
(k 7 13 0x13a5295a468569c491a184894b617d8af29c649438ea1d434b0a5488c9184852ed433d192584d55d8d5215fb13049c74bb50b345a8af2dd061a42c2fb32a94a15d8b5355923d4ba91aa53555b211aa20cbb9a8d5438b519cbb6685da94d55c86690b1d324bb50841b5561485ea24cbb08334d4ab71f642a9d5ab1)
(br 105
(k 5 7 0xb12845095a285aa284ad58afc2455a122ad98adc2256ea5)
(br 93
(k 6 9 0x4893146a9c41d3149ac41ee42ad11a48962486622c429d5a4f53932c85f6a50b51b52610a5cafcaf589054852d46896a359e29b2d19e53c854aa1)
(k 7 11 0x1e656a949ca44468c93999aa10b919ebf3a8b14895a224cf648ae97ead326122c421caf9894aad11ac990a8c324ad2f91215b1f528a1244ad838ad538c915a935f838c7d4328464942bf6782c4a57da4479a845699279c24528a1649e63547b234a556c855f4b)))))
(br 122
(k 7 10 0x3ed0552c2b4b164cfd1b3dc2c65a1aa58c6c6a9632d7da0b3505fc56622bd4b1633f3de920a55dcb498838aee5a6d0b15d8b17bd26a21f691246b11767d9ef319a85394abb246ad14e48cfb57bce428d0f39b92150e965f9294c458c542454e2353258cb5922c60ab7)
(br 86
(k 7 11 0x11546abc60ac2909214fe6eb50c14550744e96bf1123f58252e2a16f213f626c90a50575d9f531909094568624299354b12366a14264d85fb230399ed624c5151ee908792428d58a956e4c4fd0a55bc8626d305934c1ecb1b08abafc5da7e69ac663358a82aac42a8fa55c579835f98858d8428963393cd4a8d2623eb4e42fb)
(br 92
(k 6 9 0x7bafc50b3cd517eb117e678a3285aa2fd633516220ed511e5da9542142bb5fbf45f882962af2fe2a2bd9a284798fd89a1c7d8a183abc82a2a20b2d45542bf5da344e4835897eb7)
(k 7 11 0xb52445291f3ed6a2dd9321095a3ab59a9372fc8e9aac95b9a62dc7d99217f219c9215d8bf8aa345d879976a55b8832ed7ed33ecc43eccf3d93d2fe3a4acaf2fdaa2d4b11eebf25633cb12ee7a2ed7f353888aa9c5190ec114a67aec5da2a3267a2ee0eaf0f74559220e89d5d76bf468cd2ec52a126d0f33255e296c95f977497e85acf48a8859887d5dafda6a1))))))
(br 140
(br 86
(k 7 13 0x1ec8d2c62b1f08a9450e4fcc92c54efb16a2c66a6ac247b8878d8438732156e510afa145528828a143c9550eb19a8c95a8b724c16ed3b2aaf3b1462c62687126f38a85b90e71235ab311120b724c8db294441ac66215728a1df6f51124dcd53c86995d5951a510510b2873cd1a5bcf2b19891520cd38f85121c58a9df62348aabd42a5)
(br 80
(k 6 11 0xc352d1d371873f3dc6797e9b8a5538a57b964162cd15e67a968e7ba0c589ee19eb5294d557bcc9899a528cf2968e24c8d294cf9b93f53aec2fd0a215aac9)
(br 82
(k 7 11 0x1bc83393cc53aec3dd023dcb720a0c3b90e3dd1e5b9392ed478d96413f28e5bc6e72b534cce30cb734de63dcaf13953485988858fadd06890af7997629c8711f48de6af0ce419e6b71f6bb9c8bb10679a3daa65)
(k 7 12 0xa70b72628716e790c998a34324899e6695ba253620440a2483112c9518cf1126788933d3f9c99c989f6bb1f6f31f60833944b254eb51065d9e6354b24fc9f93123d3f9c99c8316e24d0ebb1aa91a2af338ac45397e2256e2fc4f3c59e53498a9b1b2468fa367b8b1262b53ee7f39338c327eb1418cf11a41cc45bb4de6272b5195929d))))
(br 122
(k 7 12 0x2bc5894a53aec4387153ab4a588f9b8cf0b19ba3c8ecc6a252d37079cfe6e8f0ad20c59a5a6f315bad44c64622a60964ad2ee26bf06099ebb9b82c977670a567ade57051762ecb12b66afb14a4e4830f7529649bbcd6a2742c9e6a55b89896e9927e1826acfcfa1f56ea55d84cafc89add5ad3)
(br 86
(br 125
(k 5 8 0x14e4e50e8da941ec5757855cf346cc47b43cd4d3)
(k 7 13 0xc1454a51824694b5f17f3514a8a89a96b3117f4d454a5a99e6b70a55bb4c35692b08a258582292b0c8d4a17e5f30443a1439ad4438e62fcbed50bb91a96623249bc54a58f79b8b53c4c9afcc45096f2deb2d5e63234d898ad4919619ba8446a46bf9a84766f3129652d5f9893152e2ac922a27f3757e62f11e2bf5b8989624cafc3e846cc51f52adda713))
(br 152
(k 7 12 0x17e34c42b256e9d0b79589311d899a6b730cce2dc9941826626b734d92b506720c9ca3b5f5a96e69a942fcf14e8bf09b2fe2a6ab4d623ec21d825b89b2dd76d3528b12142dd3a34d62d5649f40d564cf52b2fd1a15ef327a5faee6a324f30ae7b90e3dcce3dde62159215d77134d83cd4a8f192872fda6a1)
(k 7 12 0x2dca505bb3e3e7dad43ed6ac91f61924dca75dbec5d8c92eccb1311564976bf05d9f4a5539ef2b468c93cc5d8abaee2b134d8871154dac4bb2fda626d1d20c4fe3af3053cfe26bb0cf5d867afc9b429236ab267aa1)))))))))))))
(br 123
(br 104
(br 121
(br 140
(br 92
(k 6 9 0x2548fc1c20d3ab30479cc2f91e9d22d1a23d06a5095295161661d66293a0c4591e8d4eb3c67a4a828c34a91f44c309534ad173491136cc54a97)
(k 7 9 0xf133cb72c448891678915b9632712e988f15b96212e78a45661424bab4b367c4c2de5247820d1eb14e85f10a8f34d8e25c7311e4eac454e52b79389896e6f1534bb3e26a51621293c50b3116667a454220e4ba9c3f8836792eb34e8971bc4bb3c1bd0a458cf47d2f2923e22c973789767d4d4ac3))
(br 130
(k 7 10 0x29452c842c4a161859ac59a33d2908358a3cc75289525c4ba95732502659a5cc956e2e61630ca70feb11e2b71264bae64f07162304d3162b709721d8258c9d4a08b2951ab716647ac59a4a41fc7353cdc5994252a5d861829b046d1516a516e52a5d731f)
(br 120
(k 7 9 0xb730c598cd5056f1f0cd4b56e0a761c9c2659a29ca161ade4b0742c5c84dcc43fa4c499214c51a975690b15f9289d619fd6608d4c95b4516628261cfe428523e59ca18392e47c7f59850b0d419fc956f13)
(k 7 10 0x47ca513223e7323d4ab719a27586b312585893ca60e1664956267a745994b2989852c9c49d4b2116261c9493c1c294b392c2c2b4de19ab32c4fe0574dab43facd9f139ba845b82764ab115a58c453647c58c9493c842dc98b1c8f92c2c2c67e4784694ec12c446916b78fc454ad3))))
(br 86
(br 120
(k 7 11 0x1550712b1307b4353657cbc4ac2c5ca26438de1ecf944c236bf073f93f23290875989fe1649442e627ca6c0a2878392eb997a4c8587324c838390d40d2e06f2867b0f6758188585cc53620c3aa8b5350d5e1d51910397c9572485291211f228cc50f6524298a762cc57d4e53451667c88b122b3a3c9626b7)
(br 105
(k 6 8 0x5f25211a34a5e1ab712f49a6c4ba164c445d3b4bc3494a456f1322647e221bd1f8b897c450b9b92f057a6c5c37a9c81a26b7948378e63dc5d0b07b888a385ced8ea5)
(br 125
(k 7 11 0xb385abcb10f65984b967453292a2cd628709d98f210c74fe77294393b25f299385ca1c4b98e57c5e3231caf85a94294b94b84bae49e232b944cde21713107328c13aae4fe932320ca7f2347ea329a942b326a8c9314d5fa978991912f3f9fa1d51353e321cd1a935c84aca489d0c9c87b89cd450c7b09d3ad4e6226b5389c6488a2e45d1b9abf55ecf)
(k 7 12 0x8d89cec44cfe97a4c4d90e57c2c93895a6e1a0659abe48d12b2b9f29b89b3c33cd612eb78f88709b2e4ea42d0ab725e5ca4c5caa620c974aa6acf1064b91b83a2e31c439bcaf85a966245c4188bccd2e528a5a9adc838b94b94a93143b58834bc8ba35261d4b90b7aaa44a5a9b3e4e173310b748894adcaf52a84167295b8b98ba5c54e0e8d94b4de86244a550859623314bb3e2719))))
(br 72
(br 140
(k 7 10 0x41c9710b4bd9ab313d42a7245d0b66a262731757a9449ea61ee261d4a512550c4d66494951f67523572cf0ca24f253f4b93a831c9c78a5313428751e283a9cb30691d56697668651071b23cc752adc57878a84af3d8652a64a65a95214579d52e1fcaf0cacd06350a145092e755983ee7242d4d4a44c1752a4d4eb5307517471a5936b909aa0e4a328eab31539ca959ec3)
(br 120
(k 7 10 0xa1c365e85abc41d2f42d7293057c9e0ecf21642e0e89853cbc6f1fcaf868978de49d5e3fc3457c1d1392b0caf95516397c963e858a2aab294b45089cc9d0a2659b258382648396685a2ca52d1f257e822cd674fe8f25899392e2ac9274ca142860e286624b9d61ab7)
(br 105
(k 6 8 0x32c5d0b1ea9329c14329143258b849d1f2585a9489843c5c21d1f0b52acc93852c9e521ccc78b9253d4929eac7858afbe43a94a3e4cb2989a1ab7)
(k 7 10 0x2dc5bc5c5b99f130b744d171665796f0b9282356e61995fa0af92c2c42d0d60a4c93a26cf2169490315f0b9286f0eaaf86b0e6ea110b24f29528859827f25c46b3d7212644d9f353f42866289c2d6645c7a94b0b1177eb3d5e44c9cc7c5995e2bd9f1b23e26acf1fe2615f2783ca45192f1fd66154652727557c3586fb))))
(br 149
(br 103
(k 6 10 0xea51afc4b47550adc07550c3424a7550c4d7e4150d5ba6cf5093c158220c8b20689a5d6ea508b5283a91abf4653a0571fe8675165130f146c353624b1343486c652eb9)
(br 91
(k 7 10 0x132bf1322333110a4c4ea9750a6c234758284ca0c8523562f509b23d0620e0a253054cb348297e44d0b19b050bf3acc5361f48d4bae444d2e20d138c8458e74b11e5b2066f12f81a5c8da525c90347a0e0a20b1f113459072913b82a168f07547b1da6a5)
(br 73
(k 7 11 0x9b3d48585368263c2da631c69a168f82a945299a106cd296322950782863a95a6b11ea52820cff0b66acc4188f20e7f11952982839be0a1553aa0b0b26283cbde2435174bd2eb911313a50c2d366683a91b0d26260c5c41475b8c2d72bf)
(k 6 11 0xcd82ac4b3082a3cbf58829cded34654b170f52e4b326d6228c9b6387aac482ae4608a6cc63210659a14c73060a0dec169a951e1469b33413a835c89d4dac57f0b))))
(br 65
(br 170
(br 133
(k 7 11 0xfeb34eae41fc27a7ebf4e94227566284368c659a755ec307d50adc46d273e8478249b53a39a56621251252a6d2cd7229b277a892a330513a6566ac42dc2c53b3f2f8de2cc2c9629d4788cd744164e9694d4e4cd8cd4d5ea5)
(br 103
(k 6 8 0xaf29428d1a3d53a1869d9282e5e29d2864f0d10d17f3b93a0613ab92bca57dc44274a52e5319994354e4f19)
(k 7 10 0xb14349f8c74fd631111b5290d46c52c456212f0d5ca4c4b8cd26d625091112946e0b07057c1ea71952adc15e5fc9e762845fa75250da1729d4b9832786814aaf8297f273ee2214754e9f330b94b94b278c88b53c4e9662ccf9589fc82a3241d19112fb4a92714b192dc3abf5422955304713ceab31e2634eabe36c3)))
(br 156
(br 82
(k 6 8 0x22e2dc40e4a8f85b4c8b99e45e4e45da62e46f2428ba3c90a2eaf85bec11f535b8a9abd86283333ed53678536372115f5310f3f85953125a790bb6ae62f19)
(k 7 12 0x25662b10b198adc0fe4659e9d599310b33fbec3e89d9888586afd62c303ee8a9a89898cb392b0c9a8811ee4a3c498c64eacf4e87d22e8ccc47cb3c4b5f68cb0d2aaf222162c3132b7838fb4961610ab18cb3411145df6869d47d9968a41c931f68cb0c8cb3d2a45cb120e86b0c22eb38cc2c85a074192ae42fcfb8385b9ec275f6c316e8d868fb1665bb4c5b95e59cb616f5))
(br 97
(k 7 9 0x9d5fc450b1255f92578892a84b196c1c5799e242a5a757e15e67a849a92792a75e30d21a296228dbec214cd508632cccf19e8da9b3514233d67254e87da5c57972cf4a93f1bc3d892af12e9392524b3d4b19)
(br 103
(k 6 8 0x119434f5093c14fb609054656ea52225092543493d0e0a0f69d2a6a58c9e2af0950978ca94d24347ec651a46682b9)
(k 7 11 0x10558abc58cfcc7092a7495098bed1e5fbd47ea32af5887ac14fb16225d7257c64d352c5c598829314aabc928952ce0ab910557b34839663dbd5621bc3ed198b8a6cc52593a0634d0a8f24a41d3722f25828cd8cabd4b0b136415623349688b10ab3829a6f54c8858faaf5089494f8d9298385cd9c58c5e4b0511ed324e4fd536688f42c654ab7)))))
(br 58
(br 156
(k 7 11 0x19af134c335864c88cb0d2e69acc0876199efb07f6191967bc48588b619272971967afd3a3c461a1667afd36b910b232cf0b34e9194ab0df642cc71318596e24f0d4659f531318599f4330de20ca78c2c85a324eb0d7eaf10b2a65997225d87197d90b45d11465a6a5)
(k 7 11 0x34deab31058b8a1414f185abc4d8a15985057e46a7444d7e9b5c92543450c6450d2a50c1449e1a8cbc55ecf0bf458bf4d93523297598263134657e9517e9d578cf09d338fd4652ebf232495191ecc6af50b0c8297e20e59c148599af134d321e2872069b17e435194bb0c8babd42b7216217072168bc960a1532ccc342a8444d535b91361a5e322630b16661c65f61bc496228ca3da6a5))
(k 7 12 0x66acc5f966cf2dc4686794ef1266970214a27f33d66fb24a7a94e2428cd7d2933d1abf4eb0c10e9d6796e0874b97e9d618c333ca0a6d1ab917266a6213b0b2e441d3ac35f9a6b118667a2e23e164652e33cc3187271175c9871911f0b7d88fc5c1eaa7a1cc147c2da6a5)))))))
(br 134
(br 100
(br 97
(br 74
(k 7 12 0x2448b9f9f241cdab126238ad44589eb31f241d3a49d0748a9c89a4e46a163e87129daa971622c47b3e49bacd262c47b23ef90e6b3a184bcec6d3e5aa7f13f536421ecf914e974086d131369f27f262a69f28b58898a2c85a5d42bf)
(k 7 11 0x60a8c9704593f3fa4cfab10b54b946355312764ed47071e29895e6d2769753a341030712f6112727d357e0c19aa054e20abf3e822e72f1304ca9d0aa166559c4ea167610af2de0e7c88fd15673912993a6a4ecf9a2b04ca3e449e0e58436cc55e7d0771b54e716aa44368599f60a58443b04ca17f451665192e713a89112e8122daaa1))
(br 87
(br 89
(k 5 8 0x12256943191433f9ec31c5c2875d50b3c5089c9d5220ea8f18c7b0f6319f5330b)
(br 69
(k 5 8 0x12e8d2327c98c2b5357c9134ba1ca1839d0e5e7b1f23c52eb711a4c942cf)
(k 7 11 0x234912844889da6a98b55426308d6787b2671910689c2c9e091378f70b17eab1423eb3ea61f4a7122830656099e8d8b8f941cab0fa32a6a1951a7cc5c49cca7c87a93b133533ece60f0b142cf31a04a19433d913153a6c9d5607d609f2632627c93560a362e2863c66a9d2643c66a8d678b0ccd1324f0713a4b8754c89d0fa9927889a642668ea198cf6272d548cc489be61677)))
(br 122
(br 88
(k 6 11 0xb712b351078e93b17cb79794d10f0711e15f51994ad438fac193d2424e5e9f9671913f458ad3c92216eb322cfa10f4546843ad52b31)
(br 96
(k 5 7 0x12f0b0c669a9c21e624bc25cbf4940898a132742d32b51a617c3f9a67d4992743966ad)
(k 7 13 0x2544bd16226774b87767ab49484ba2e5eb50952359e45d4e25ccf55895598cf21c9491934e5f615aa045b96646867aac678fe47acd2a08b9799e71034cb7a5a2c52d27389fcab2912a59871518b30ee714b89d97ca1a328745cfc3b8871ed16795694d2b42fa6422c9723cbe4bc699bd0e715acc41b49747898cfd2f22d6e11947c5c4991934d0f2f13223c730ea5f9cc2c97aa652c993eadd6691)))
(br 72
(k 7 11 0x650caa713928a276879cb04ca195aa24f171f28f4aac469a164bc6988f85c4cea21d17217134aacc1667f1f28f3a8329b5aa24e69cf493c647c92f171f24b93136b552aab08b388aa2ccea41cf92ccca22c9c87d989b5aab7)
(br 67
(br 132
(k 7 11 0x89be48f94b9f850be6beb727e23e979987cc4d3f47e960c31f23e87172264645aade66cf1424a92723297116598ef4b998369948b24ea31f2609cc3692a45b4c254e6b3a1877182599a65bd85070cfa2a4e9a9aa2cc7ba1ab6072f0b531853c9c5a982d3408970fe4bcf43d92e83c9d2a16b3d33d173b)
(k 7 10 0x789822ccc19aab49c93222c8ca6ab3569943c458dcd1941ce21c4819dcb356ad436a622d4ad4ba0ed523a6a9f249e8e1cc69a5d2712e599827cd2e2e1615abe4b0cfc32b044fd1622d1aad9d89fa2c286964b9e2f92cd6e0e21c6c2b50b59aacca191a93ab44badd9f13))
(k 7 13 0x8d49c3e45391ec12cc97a28a76ac5c4785f9d52f0b15a59b3c4e8ad274b14592eb70614ed033f86099f553564e15a9312f17698991d4d55b8ad20e60d7c3066a93afc3f8b12b5a61d632116304713bab435676a6ac5272f0a73791e4647c9356098d7f170fe1829d2557eab099274aa2b4a13a9aab70ab3043eadd3a4d4b356b3ce709))))))
(br 86
(br 103
(k 7 12 0x12646c4c25c1cd564b9c495a3626127331ab134dcdc2644990e712362657bec5a857937338e8974ae124ac4dd0c4d92626d2f337ac6444490bd446899a264f5acc66e2bca891ab908d9085a9c6a2f57d89b08d1bea6af1732713324ca31cce21d4c2f58ca545a942285357d91d42430bd632b3)
(br 89
(k 7 13 0x858ca163fa4c174feab0a9a971f399292f8650be858c93f47de2b707f42d6a08540e7e8fadd0b7892f47c2167f0b8ca1c5a89325e878c9a647d56214751421a522d35bc241562c50e7f7d82c50e5bcbc499fc309222456e4fd625f8c84fd2e4bd22b769bd4859a6032a850e47cf11275f48aacfe12e6511dafa1424a98d7cbe1963e9113a45842cfa34cfd2e0b132c7c9fabe5f48b4d6f131e2af)
(br 99
(k 7 10 0xfb46460b4c3c4d3488af26d1a4cc2c3d6322fcaf7d885a65e222c9b699ec3d9f63e5e2872627a87a90a914188f875978839da6c8ea6220e76917887b0fe17c78cecf69169adc4663e34c879f89123e9b7c88706f1febe4fd1f69a444753b8fa6d82ab)
(br 74
(k 7 10 0x2bc2e4f541afc870de3ec30ad4f13f88d0e72742d7e9312215f4b5a97e15643cc455a171378be41c491438d31a71709169b543e4d5489733f1f2489731f55a5c3c4d39792f11f55a464e1f6789233f1a71f898559631913b8fa5ed384849becd31a68ccfdea24258bd57e7b)
(br 69
(br 91
(k 6 9 0x89c44899c48f8de9b222af0e65cafc5a8388f7338e8b1849eb1923e9da260e2734bb4c13657cbe6215e48a6481a1e3a2bcb934c7b17219523079d93f2629fa5c43be626f1)
(k 7 11 0x8d464d31a64bc7aafce69d8bf3ecd38988ba355e7b26620f1d2633581884be47ba19198b8b520e4bbec44ea23e686f19da1c11d43c64d39f8732e446bd5135f83f87d96a789fe0f5f07f7d84aea27f789a73f0b9468f569afe763c45096a789fc5c9ea8d0aaa44878ea122345125deb1910925228bd4be4bb4e5e93))
(br 85
(k 5 9 0x7326c98c4c6f13646d2716246927133fb041fe26f9113608975ccfc1fc8d60972bf)
(k 7 11 0xaf0af44d1a8c913699271f65fc4cd311aaf3dc5c2bcf6588122f137c4c7aafc9b0911ecf989abd330b15e8c9f611a4dc0c78a8e5e1f678a8caf85a1c15f78a325f21e7e49d1326449e0e98a7e89d7cfe173271f3135f816b278c9f649da73f0f593a26234e6bf8b884a4e3a9ea971eafb10e13c614da4eb51198e8b5939554dbc65e93)))))))
(br 72
(br 120
(k 7 12 0x12536a9caf0e2478a6cbd3619516b71565b86561acc1f26310eb324aaf61875089cf4c6f908fcf48742acd6e27e6d10a92be45b90e214fe44e3eb355a844ecc33e893987395850a186a7276872dc27739aaa4a42cc32dc5fa2c1c5b9458987f61be44656e2de262729f9fd86b3328369f24e60f3b4aac45b859adcab2a8559b45b86f61c1cea2ad2ab9)
(br 105
(k 7 11 0x27b5f429fd42b31193d4f640cda46488995130ca9cbd566262215f26d0ea10e2fcf50a2568584842cf626b350adc638ee7a8f52154e113af9fc8f11a252a18ec7d56c111a49cfa4285567e989f5aa16e40e3a93d4443956c126a928979ce8a9c90af916e1fd564650e4be124ac9fa8a9ad8626b3328599f26521293c652ab1)
(br 125
(br 87
(k 5 7 0x8d0f72f11b1724e196723d4654cc2c4b88d8baac60893c1c974a8ee28566c3)
(k 7 12 0xa32aa429ea930f58591349acc4bc8d8388d7a9aab90a723e4e139979399fa1c3283ccc5ea8f8588513a4ad547912783994fe194853d51a10af58cac442d177a93542e2642cb13564e10b44d667faf84ba07132324a88f36c9e7eab10e42ca229c8732a320715395727466aa284b311a8ca72a70da97978284da83a344b8ef0b464de3041619299519afaccfec3))
(k 7 13 0x2bc59a4c5991f4b92f41d4e379253044bb555ec30d53d55e47813d0e47c9d0b9f86a92ab94b84fcca7aa1c6f23c2a6852c9728121646b1d820e24a9433d4ac378971ab39afa6df2256113a9987512275f329fc95c2d66ab16e1ecb3558424af30ceab30b361a541fc4f63ab730d668550855acc5992ef5186955c8839666511af52168b956950ca22ec723d0627f5155a156319))))
(br 142
(br 90
(br 44
(k 6 10 0x186812c47c99ef112e41cce25e2e2dcc3284ab25d9e7115617ea125d8624cbf4da146199e2749b5589d214478fe5f9a68149b04479262bd424c536d5)
(br 92
(k 5 9 0x22a1c6d0609b50e49a742ccab33ce233e226a9d42ae4e25e16446328112e67878b3ca5b06568d)
(br 80
(k 6 10 0x1a641cf51927e8191642d67072324f5074650e1b56e41d19678d55fb0c41cbf354eaaf0c32dc93264da17e97b0d169b)
(k 7 14 0x81156852969909b3093f41cab10749a1cc3408c321cf910f075885f926679629d058a96934384992f0b4658681888b10938385790f0b4ba05aa2230b26c9396e4dd2cac883498bf57936f14c9945b99e33cbe11a539326d08f57d2f3bcc453946c113f409169708f3a932b30f14cb3c59947074383f99e9d20e67a8c88a5e839191074bcee752fa5d86226aba3731207071171f2b26acbd3671))))
(br 80
(k 7 12 0xc326caf0af2e9829d13626d0234c49d7e5b99e673ec9421cc32dccf16667a764a651562cd6e17eb133cb73e82beb378a6e2ce3267438cf1f267adc67afd3614e6f33c9799ef146424e85cde0ebf61a1428c735f823696bf57869be457842b0d7f074089b0cf2de4ab907b5fb0c4957eaf36857c2c2e8c342c645b93f4bd0ed3599d43f95e4b89fa5c85aa3075f9a6136bf34d16d5)
(br 92
(k 6 10 0x166752344b8b12dc4bb54fa24ac118267d553a10b4e8cf4d94424e0e813a9113d51abf0cf4689d204eb1919e33c5fadd3a1b45549b4eb3ceaf1)
(br 88
(k 7 12 0x21442c7f599f26509b2bdf28d12742d0a1326d2144ec1cf9328f941c8520ef54688d1aa7d13a839f265aaafc0dea3274933e93f12f7c82cd464edce7e65438ab0d59d90f2f4db4c36859ce4b74e89d7a8ab41c598bef50c655b0c69a1d0b190fa10e6d2746187f2350ef91a6858c34eaccca1199faccb9be47c849d7d66c3272ac853cfcbfa89f50af1)
(k 7 13 0x2bc2892132afc858aa7a8f519e9b02ca6d56bf09f91e5955b4d0a10e4daad1ac109b3d58259a7e18ec18f95e16471678859448d19f210cf328cf2cc444b8c383a04031a0536ab2c89333cfac15f8c110e47d36ab2622fe2238adda61051120419eb3619c63227e2054e5fb0c4d84d9c44b96516b70594babc26d6e57b3c4995e61acde29d)))))
(br 149
(br 92
(br 103
(k 6 10 0x356a2811aaa111ac10a12349b13646a5ea224a8393cdc1368d306730526225c3aa54839392f534a6a0d37191360ff3b15727a989b979274ec4aa6d1af1)
(k 7 12 0x9785afc8c97e1fc41d4d4c5394eafc4a8da6f85ac4599823054b5a89ccbcb308d9cb060a106b38c8839670b0bf2f7885a9fc2ca352e4144b9833712ef10c146a33170f1838594b9830b5fa4c58942aa8599d63282adc42c8d3f88d20478a552e1fd661055fa3582ab))
(br 122
(k 6 11 0x1a64c4cf25d05262d35b9569d126679a655b0410ac1828830e6b309d27e854197e32b10de3f96e16f2f4d823d63171198ba5e932dcbe2a33724e2fc659eb5)
(k 7 11 0x33c8b96e9b8f930450b3eaabf34c2c616f111733cb75f8b745da622e5bafc182932dcab50b4c5b8a155895215631939c245a982262b58596e2de3e41cc126ef9147989f22354760aac28519989f2b70f17c90714782b064e284ab2651998c2d7e4645a8758c9e3319789d284b70ca2c9422866e82b059e9b)))
(br 65
(br 170
(br 92
(k 6 8 0x2cc85a3261119599cc67bc4136874a9823d5664cc4dc95191e288c9d9f6d1262ccc15584990e972ce1623eb313a4db0443902976189b2672946461c9d9e4f)
(br 122
(k 5 8 0x5799e81097535614087b41c9723293b3ce2b505ab3c4e902ab93b048c94d1563bb064eb1)
(br 132
(k 6 9 0xb71aa608bfa196e69cec4d58212ab116ac1a6c9c58425d86679c56a1c438a758230469d850750ca519)
(k 7 11 0x2acb71567f16260afccf13a608b52c467a54d21ec6321cb71e2cf3e8b716e55c6c4e8b733d4325a283f1ec56436cee0e60a1cb72aca1aa6cf93abc5596a1852a0f69530422c4f679c53a0714bad4b105797e67c9e222fd629534859a74789072ce0a0da1453b255fac44d84ba4f0524ef183a84fac3))))
(br 156
(k 7 11 0x11f33cbf55b045f84aafe62b113a19498a547885ba1693c1e0a7d58abc1fccf5987d515020cf4e91aab4158241422d362bcbf4e905464839f2bf4a98c21cbf4e845c652b3f58b0c15e67a7e814e82fd56650bf265564ed3b0560bd43e8b14e92a1570b12a4eb0c4aac44db549eb9)
(br 61
(k 6 10 0xbf0f14659e12e4aad57ec311912e93bed1e12149d6a60c144b93b1967927252854654b25d7ef522e94a4e1426125d278285acc4a1bd6322630b49de2af)
(br 50
(k 6 10 0xcf034a17113556a588b128a8d60abc429e2939199f8444d2b50695ab0652c313a20e679c5612656a23d075882accf4d92f5112755c8582f5)
(k 7 12 0x2bc8cae4c30b1829f68cbd43d632610b733dea46586850b12bd0e558b93d5315b8b0ca53f2fd1961d2c4657220f3f61bc4172cf172b713a50b0d162149d639192528cbd56630cf92cc78a32cf4a855a4ebf33ca2a362dd2e45d3b4c69678a4eaf0f19292598a4e49d19479274667e1a493a068d35652b92a22cd6260bd43c64a214f18da4e3ec974cd279494b09d92bc5199fb0c736d)))))
(br 58
(br 163
(br 92
(k 7 11 0x9b11a5f94273131afa3226c26d7e5594273a8d2c2aea298c0c30ccf4e956f10ee17ec320a5fade0e06f2ac7988927465429509b39a068b678a159db494919508a12333940ea23ed19988ab0ee4ab3de357)
(k 7 10 0xaf262ab12e33d5630c55d5d0217f1317e8cabe222dcc33ec3895e4659eab19e5b986bf98833cc63babc38b0de29d161329111c42fcf7314d8d520e67966655789b1944b8de4c4b33f91b49d314659e7161ad419eb32dec218d7e19e6340d3617f132331720e6790b1e2cf7c98c67acd5e2dc25df68cacc5b9bc92935b0a0e4da32cf166af262234b79f88524e3990b2531afd86a1))
(k 7 10 0x205315fabc1e25fcc56e558cf2cc38adc5f99eab7a8679322cc443bbc455a055e166559c4465568119e3dbc5869d1f64689d09b5b99f577888596e61c1c8596e495866acc44593acf5f8468fecf2cd56b9))
(k 7 11 0xb72ac25cbf5b956f516655859bc4fb2ae7e2cd9e4c48b14e815fb0c558cf067c164e4eaadea2ac33df655a748d61b0483982234d34666213f3e82cd3b3f32bc5050ca9faac215053e89d32afd86b10973e834a5c61962bf4e84ba1c9333cab4a91ab9))))))))
(br 124
(br 146
(br 86
(k 6 9 0x4ec9342ccf067a6e628eaac42c8b6a95ebf0afa2cc710f2f24c40c2cc4ebeab4d857c9b21e071d03290b5f29e1febe9159c4d6ef1)
(br 80
(br 142
(k 6 10 0xa29d424cab7ecdc2dd0345ce608752accbf10ab794a6e22f3f0ff5f55b4caf9a65b8cf136c32de06f1)
(k 7 12 0x1034febe59d3f16f4f67c4c57a9f0b1566199f370ab2beb789b4c2bd3669859c4d6ef1067b0e061949b18469a8ccf898a7accb72be161670b2de0e1fa6196e67c1c2cd2e81c2d075510b57a2645c78c4e7a1664b4b131c2c57a1c5fb0d461371367d1c16e23c489fd56d33c43a849a16753eafc5b8bf4db3e272b))
(k 7 12 0x1417e824627415b89153c8f1419cabe162068ba161aa5591e9189adc44d1eb369a945b8c1031a6cce186a2a6d06b15f8af04988b43cec5fabec34dac5e20b344d32c1099899364766e40d8e1372f40d1378ac4588b15b88ea072f42e6e6a830adc18e764e52b85b051e1399dc2d174758ea5699f44d8f157896a4496abc2bc9bb0d06bf226d313b51e26f1588c31417e89cabe16ab22658b4d4a95)))
(br 137
(br 86
(br 120
(k 6 10 0x6adb51aa1a2c5fa4c57d36ab2422fcaf21cb313243a6621e7e21c994fec22fe867798c2c8ea4250d559485fd1d5f989292441435f252919ea1566b7)
(k 7 11 0x26c6796f1b262d507798936ab1265b9564a5350e7316a87133cb72521ce62d512aabaaafc08d45ced0e5b931679355547e96e8755921297316ab24285112347ea2297458bf499318588521cbf07321ce248a5c3047314a971124d9feaa10a39d7e6277048bf52e22285a1c913facd562ac930fa970c1aaa629b2449089716a4f98922950fe10e85649565aacd9f37))
(br 80
(br 100
(k 6 9 0x11d7ea6a0e6fd0e643b068a650cf95945988fd525310e7619a9d417e7330cda48a54a28871f63a41e6219eb32dc699faab9ea143995e488b742a420b72bcbfa29cc5ba1662d5)
(br 72
(k 7 9 0x2561e2b74d8b783a142bf4525556fd0859b9a62be960fb4578b5434d5630cb7788c333c9aaacd360824cea4aaadfa46cf13f442d5e5bc1c57cd44d89b5796f296ad545b8fd9b847b4c52d4a4a91f42bf5561a6b72bdaa094acc8f98d6e851565bb55e33d)
(k 7 11 0x1265b9564688567a6c6a91ea58d5aaa9442885a487ea4cbfaac745b99e1cc47a955624c3994aab9b8ab2dc5b9569b16e679f45b956a5aa8fd0b7a2956d31824995661cdc16f3d42bc63a6709b1f656514b52acd34de3a0f15788f3c4735f9674509b5a8b0d154b5f9e32b26e789fb1d9882bcbf61ca4b09aa7ecc45f8bf858a55599f2b09b30d7e6081cd7eab7ec76aa75)))
(br 74
(k 7 9 0x61abe62bf16233d5609aa3d56cd5a87d0d5a09e33107e9e5564ecab58d557f2b033bf4d5aa9a678a4422e61a9c51d0e8b99eb309169aae7a4dcab46cf121623da628c9738d8433d665889eb4cb0cd5568508555b5662c9)
(k 6 11 0x2c4529aad3132f110a122af6ab240af789d53224423d22d3528b6a3c5851e559e252ccd3c5ab2b1e288c756a15f78878ad4bf51836a4556d5648a5047adda62dde2910ca1faab428ab6ab267a89))))
(br 131
(k 7 12 0xf1354c9294192a76a94a08db0ebe9b1531075f8dadc8dc2d6a1aabf0d54cbc446caf6ab24fb3110910f3b30e3e2fcb31871f9e857a3494a362fdaa78a6cfd0af8dc2e62951378e8a5c6cd5988cf2dcaf5f9092371d64824d365b859abe173178ab40c6a39d832c759e26267c6d8635496828ac3a9d7e631b2528dc756e4ec98c6c2dcc3a2a6226e65aac75fa1fc59abc438fe2a6732aaf157cc616a1)
(br 86
(k 6 10 0x3c416a64d0e122d4c93c6063c446d9278a2cc79da1c64c5c40d4a9a891073aac2459a95fa4243c666c723b034daacaa8c74245acc69615581c75e2b7)
(br 80
(k 6 9 0x13109b978a55b8f12be43aac9489ea15e2b78e88e85f98d9335192b761c0c16ab73f63b17117318c9438bf619434bcc32ad3611eb55b80e6ab95a549ea942ad2a2a6ab3ad55fb09)
(k 7 11 0x64b54a51aa4d4d56489b25ab73f54a2be9b15661cd440e56554ab256d53c50664add6a1863c56ecd16e245faa53267a891e25a992192879d866afcc98b931294cd26684a069b0bf66cd42bca59892b55612244bf66bf556286889fa83081a6cfd55a4417f3181b258695))))))
(br 99
(br 122
(br 85
(k 7 11 0x39922891397d96e69869cc454e728115323a4616a52aa699252833185b048c8915b90369d3c81892b048ea72568cd48cc6162132b46c2456698c0e9e7f119399361c49d2b4b1988932428ea6d82bf0c18d899c65177d93914a989827524616af)
(br 91
(k 6 9 0x45c9320c5890320659cad4b05021cb3312461610f3181885a329156823e570912197c0c4fd0e4744ad31309226d47c2d4ad3)
(k 7 13 0x41484a0ad3047606a569852c16768705c842d45631d839071219ca56c10c13acbe0a930b1828589c5f61315894a48481cc55afb468439433188f107433ecf611e8359ac4468ad7da96331715e11e8533562568c102ca4c8f37ac49c88f11e6f95a960a11739a72a5087162529826f4895aa313952acc8babdf64e426f1d47a944795d23b3f43acc59ab5a6274ad0c12e63a932c57f0b)))
(br 140
(br 102
(k 7 9 0xb92cc20a8d4d9224eadc8b8632cc834e82de0e59995221c45999526b1020e628d4a837cfd2242c17e9598cac17e952c923333d81feaa12ce29d2549a8ca4aa4566ab1562c489156953390b0df532ac55c7455cacb23ec4fe224aaad22a5)
(br 82
(br 142
(k 6 9 0x15faea1d2b45c5790e4e62f0b22e2626fa7a5e45d5e0df4f4dd1ef31334dc4490b3f0895bd3cde2668ba255e091226a6b78faac589394894b3f5394085b9e68ba455ad3)
(k 7 11 0x1172dc43ab45988d47bcc42d17469176995634cab95845e66d316eab15695488484e669adc34eba4855d43c2c3986f2bdf64cda7172caa396fa9a1621ca7a3e738baad5a29c2fd3d2f23c2c92aaea424e62eaf29e42d1757aac97b4de73114f283050c239aae560614592317216ab5692b48499a6e9586d698af559cc9ea869588f9b8d397d75e709))
(k 7 11 0x214b10af9aab42acf358a5422325559112222ae72913285f2228f91e8741c4e44fcda9aa1522b3588910b343ac459917449364d522ab56c7439841bcd164acf34e89126aab0734a8739aac55b091312ce2e2344aa44ad859312cc8f799072cd264fcb30db254156eb9)))
(br 146
(br 92
(k 6 9 0x11f0b3ec17f173cdfa15afb2fe16b125e2c5fa3041654a609be167890745d0b5fa4ca089d2ccb1a4849c1d4940de2b7)
(br 102
(k 5 7 0x16e9116e990b7419e27dac45f8b778a242cde25f8a0bf45fc2d5695)
(br 142
(k 6 8 0x1314448594f1371f81d04ad216222ab26455b0536bf21630460a649890eb114136a96064d455a6ca556b4c34d222c447d6e4dab606f1)
(k 7 11 0x1033dab4d32fc81819c614aafe16ab1e623ca33f490adcde45c47c2df61127ea166f47d564446d2820df3958a545690b41673210818d58ba16894888979879a771709937c2d5b3169a944d6aa42c85cc48ba16bf414f1a3882aacb716f1702668a657d8895597f0b9c88ba16fb3c55a45c4c5130b0fb053c5e6af))))
(br 125
(k 7 13 0xab21dfa69c7e2210f1194a42ad08fbf5562b414e6f56b4e2e45d2185cc409588aad171230b9884c51b17052cc6430b56abc22efd09155c452a0fd88aad0b45e62cd046a953f889294e4b12362e45e16b9)
(br 131
(k 5 9 0x21623eb7959e6b9056adcf342d5e42cb76690523f115cbc48e97212651c7616bf)
(br 85
(k 7 11 0x3049129440c919a90a3f4ea222446769b245aa244751fb1d52cc46985295efd0eb5f45e621fb311a7091a6a59d898bf44d9faa52cd9a95046c44fd2a68b83548d398f7119db4d4a0d32cc4478a63038e93b40c5ba77551362ab533987f1ec24489256d2576aa739db4e12ad)
(k 6 7 0x3c45894a44452c255ad321c3da0a0d556c249882fa2d5aa569c5c2e44c606ad78898a444ee561233144a944d662556122433b2768b52ab5a6b7)))))))
(br 89
(br 140
(br 103
(br 120
(k 4 6 0x10648a744ad6a4aae44acc51d)
(br 57
(k 6 9 0x2749113a48ab4476662745bab4244b284a96a6274a561a0c1ea814e892c4cad2a68e94f5bc5d22ab099a2e89bd52ac9)
(br 156
(k 6 10 0x146488f540a944cdea4dd869d034cc54f30d2a111208e2754e8c32754ab91eac91025c94f48833a7586ab)
(br 48
(k 6 10 0xb90a3244e244e4aa1075a58433cca79874b419562bc5050f1330d42950ab48ab4aaa8e22d4255a945752d506267a8a52f88895a5ca4c8f3a88eabca5252c310e41ae542b5)
(k 7 11 0x50c4c4c52a5094b292ac4a92b50ae457933618511867123aa189a7452836abc579727f508c326b37204b94887b186831063dabc889114c4ba7f4e8b946c8d9721fc8b252831ed3a5f122508a1a4abc8eb0c284fe24c4aea2952856a0e2b52ac8ea853a23a1ee560fe3da766aa13244d4feab48c4c9f4b)))))
(br 87
(k 7 9 0x10b2b49c8c2f30f35a91d0c63dca5424750b1ed07170fd508895a8309d43aa855ac913a7887da750227522204651228e8f179974755083d5029d1029513a5a92a3ccca475093aa86921e6951e69d28e79a9642c3)
(br 71
(br 82
(k 7 11 0x914e48bb346690a04740c5d0b95a3a2426179ad410a48d4d6e4ade616e90d3c43cfe162551d53c2ca1458887859ce2e830c26694f2250a2a7632a654e3a85cfc8e90a66c5d22ab2424850e1848554d56165132a72b4856e1843d6c210ef5428872ccfc9cc8616d3)
(br 102
(k 5 8 0x11716a41a4c0ea914badc4a94728f2b1f7350b24a9139ad4d17488a9a2e6521562ab)
(k 7 11 0x10ab50f12ad6226aab45d929107999285588c93cc42c756a1e23c52ab10894289aa14ca54c7dc2cf345d2ac948c4c3a855a14ca156655893a1c56a106b110a215224bce6c94ac2434c915b8812ad6a0da1950a9109721d0225f171570b48a5592030c2d17419569509564831c5d064ac32d3d568558bd4122ab3a825d02ab5a834869a7a0c3cc30c5d06b1102244da3aaad2ab9)))
(br 63
(br 97
(k 7 11 0xca9358a142e265032e14b2ab1e255cd522cd03acb52eb522697a3e2c440a24f1a98a7cb4a799df644c810cab154cb911f9cbee923ee4220c2ac92d7e3aa3c4c4b90655c2c26275a3bee7e9d1726692e489e618c750ba3acb4a7a6e934193746c84d4c8dbed9295)
(br 85
(k 7 11 0x26a9cbedeb1b4dc284b12b50e0e29d2859a5c8b13352d27b4b48c4c42972438752b41c53a24a5950b343aae41d6aa2064a5866a9189cfc5c99a0fda9c765a3cd0f1f0a1668853350e4ac7d9e266cd52219aa107dcd50a66a444e525489251f73566a74a22231d42458bd4b926a912262c656cd968a1109474e2ad2169590b44e6a9116ab909189850923358595395b35274f)
(k 7 11 0x4d52256a1c3d51d2bf13318d32850f0b11378bcc42c21e6ef38487b42deac908506578b343c59b3548846e6a91568848f18ea1c1150a3a91b3c66a91508f533489cd432897669eb3f089cd52225d9a7ad4d114e8a125d72b7087858b9334f50875689ecd52279c4ebe4d4f5334b90fb526528d97287978f342d2946c329021949d9aa444e92f94a36f520a2865225c832853acd2164769225c8395ae69e93)))
(br 143
(k 7 11 0x45c52bcc529222459aab0f34293548b0c244b933556204488be710811d4e32d61a5c5094a4a5922e62e3351d2671755855c74b97986696a3ec64cf50aa11065a90a45a54142733366a911614a4e22527196a5d8687088a763a668a127491156b9122cd3aa6a2e44eb360a2444bb34c32364e9e25f428852a6949728313ad310a4388939aad4ab7)
(br 151
(k 7 12 0x8ba6a912b479a3a518e62451d27a848e9e656ad49f842a84ad1f69594b2494b4c10ed38e861a8443b4d222d5e63d4c32d592a710a1cd3548850a14916487aa75a6b710e4a49113b0913af50e2cd12279ae5260ea5f09166ca448ae56e474c90c93cce2408f5475093acb58697)
(br 159
(br 47
(k 6 8 0x2963b172dc50b0c42d260ea38a5d8634c42a5d6e9d08785842ab489a4448b356e2d420cca9d10b8ea8586f121661858c5c4bc2d0e2449720d6eb9)
(k 7 11 0xf12e4a78910428eb5f48a5e26ab04d4599993342a971d89848a7214b3914b118eaac668b52863af112e3d49548ae616872169580ea972ae67531a6334b9295570ba795312eb915a8ebc44e8ad3348ea950a4750b54d3548aae26b7038a5c1c52eb74e85aa0c4aa5d72245390714e90b42c75e2214388ea97095244758588529e9199a1d56c3))
(k 6 8 0x5293b1713342d869725299a1690a6a23aa514ab98ba1c46cf142841ae5174d52210aa123aad3c4b94b8a134c42a5d3ab7))))))))
(br 122
(br 105
(k 6 8 0x82a128f23a87212475218189aa4496a4361242276921febf2989adc4251d958a0ad3470ad47491af9fe26ab02de9e8fa985ba74ab0993990e2ad055a69e8f928b0cb43069295c96270b)
(br 133
(k 7 10 0x1029d09348902b912589a5653d134787f96aac2163a184973365ab515629325419355243066b1b9c87f2ee8f53e570512d11f318b8971fc8f4e64afb12e1324892eaf1fd0220c2456e9722efb479564b5351233915647cc636c9)
(k 7 11 0x2bc8ba26fb11367aac8b8679cc67a1626c91924148dbed26226fb20689881a8ad4c96787d96a64c0c20cc982c6c4d5f65ac4d86048d1e9e9a87da46bf1b28e8e90a304ea5692249448d866b13559fc2462613548c4c8481b64a9189d055614a4cc843e90ab182898ab423d0ab1097c6cda45d1b14b57d0b139aa4592b7)))
(br 146
(br 105
(k 6 9 0x10b0e655ab4588f15b91f0fead53d5611f17e06b723d4a3c485897cf478d3e06a143c742748f8584e89d589944ea249ea56a10ca509694453a2847b949e2ad5b8a514142d124a89726a7f56a455713)
(br 120
(k 6 11 0x1130a16684716e26b179887334b915b135591d23ab9678a4ac444a744754789a06a4ae5867f2828e98620c97668c306781c754208725c89898f3839b436c0d495c89110e2be8781c755ab7)
(br 85
(k 7 15 0xcf48c4ca0881244890b13049123a66a866a8ba1c978f9132268ec5d1e22e9167bf4143411431d4891345d2b283031b4a0c854a66836a4572b714a2266d0db4f5cc2c29e7527a3ac75425684e9355095b1d4889d61857e26859959a0fd8ea168120623b1329f0ba490b959d5727f)
(br 80
(k 6 9 0x44cc32bccd05f2bde63cd3f4d586fd0aa95a739783cd872f4b89aa424720e6357c2c21e1626ecd7988744c85ae44ae16cd4987dc4d03679fc9592b8d8c34e867cad722e60ab7)
(k 7 12 0x30c61bf44ad72619330b0cd4e8a4a56515cadc889822c4a51129d4181fd0b2de56818b1a4d3c619115ba5d722e442d022e5628366c14172cf16212e655c92a9ab0cfe4d53f26acf45dfa4e4912b499a0c4895a3f91e26f395799616fb)))))
(br 137
(br 86
(br 120
(k 5 8 0x8ed7d26559fcd3043cfd318e87f0fe872be430b07f23a9732921429290598ecfd22b7)
(k 7 14 0xb13fbcc3fc2c21c753fb3c0a18e93d0e09aa931d43c7dfa8599e21c2866a913faac4dcab42d0eb50a5a6eafcd41e64f9abf50e0beafa1494a5d6e2be21e6e55a14736790b57b2447d0e6789083da466aab24294a6acf3f9171228b99f357e83fcc43fc8616fb0489fd56132655a53126290a229d07f48aac8e94f3dca56ed3))
(br 92
(k 6 10 0x19eb50f12d5862848ead59e474911548ead48e9d5567f14195a223cd2b98855cae5a0f35aa5cf18ec2c246964b83f9227529556195e2b723a8b8873ce6e16e61cb4954b891294955591145df6fd)
(br 80
(br 103
(k 6 8 0x4ac5a9233d584851224a51d41d0e7107d244e224475b089b9571d429fc10e851fc9da588529556b7)
(br 87
(k 5 6 0x1233d1fc9aa2e79bf4a78f30ea32b26c226f1d4b60f0b)
(br 63
(k 6 10 0x21c95a4c3c50a4d5222576134ceab713d1d50e4f442cad9a27a4508b3548aac2d4752166e4fd351419ea15564dcfa08555cd5222d4851f4917892b4f48ea526510ab110a32aad9af3)
(k 7 10 0xfd156b71224398735186122ab5b8f143c2c2dd3a7889e94ab713d42a1d571d0c926a91558fd619e61fac34b88e8c7351319a832d263afd438584ca975bc7c5b869ade563cc42a1c42ade7a3f4f327f2b26a2de57550c9908b7948fb2466b610c98b89ab25863c5e61928526a915bcf4ca5f))))
(k 7 13 0xea972564c96e4ad4ad30ea42b241d52e15522cd4619228511e755585ba15a642c75215921cc27c2cfd11ed35288dcd4d32230b5a8cd0b7559a6a523a48466cd5e6b51fa6985591e78a42855bb267a891a63c4d327aab48885bc4d307eb351eab33e562048591f25aa0a3dfaab282578d21fd8685894d051166ad41114a4fecd328b685bc5e610eab3c49a9a71f135389a64c6168f07b38b3d9295))))
(br 125
(k 7 10 0x11715a2b5facf12156c2c2443fb2490d252a1931f46c4a63efd42d42c311b45dfa3f622cd16127f558891129e58c5dfa5551785ae40e2c345e6a45da609561c44285871b7e84a8ea2559b1119214aaf56c861731)
(br 131
(k 6 9 0xc924c8ebcc10aa18eb3c4e9724751b508f333458e56b9828ad10a61c6d922b51b47de2b714264a0a6199efd098ad4f188850a7421d2eb91375096a649fc264a19babe3b0b)
(br 91
(k 7 11 0x12b52b4cc914a2acd3334c90a0a15031cda6a598a2413da2a5221de3038e89d2aca094a2832b554ea829ce122744f60a8520a9761a8484832955558ab52c745a5553995555c25a610f0378ab4958ca4b91d0913a94b41559e23cc53e8258cae0ab9)
(k 7 12 0x1fd425a99309056b26128720b1719af319288844d260ac3156324ab43808a7f50aad9a192a725c7f6181fc8755b341c52a1e69e98d42c382cd482992414c9798a52e44ab344752e3f9cc849622b63a87558c90a1a4c1586fd212528a547a2e284ad0a18ea4447a9556d3))))))))
(br 129
(br 122
(br 103
(k 7 12 0x3249ca3a24e94a0592bf11aa511d5f9f62354ab91213f91a64846a557ead2424c51310656c868626440a8c970a52ca3e4eb5242095ae4da90a2e89a36a224b1322e4962691182c39a884d35390a5244b9a0c964eab19241d0e544910914e92711f1355d04558a582c84dab7)
(br 95
(k 6 10 0x93936c1032683274842629d266a71d36adc40a4225d9212f3f16eafc1d318eb0c9c8988ab60ce64a4fc55b05318ec2c8e8c10b1234e655cc59317)
(br 71
(k 7 10 0x30469a451d14a5a9053ed627b162294b182c5c0daa5608c158892a626d699094c51d5ac2c898da1066d828a544c41a3a5a541489b5a6b71621b522106b524ab1a688ea16b52c6621632b474699d40cf214768e46d25476163ee2e8103dd4e4e4d95369892cdc9cc1493a5621c912e69f41859b582ab)
(br 63
(k 6 9 0x36b54569624b18c569627b1725a9630b2262644b9a69d36adc5c8ea4c63a1ab1d2631b64b0c425294951ba694716a649b662ab)
(br 55
(k 6 10 0xb12b456a349b34c648b51317dab51b1716a1aaad2d52f0b146538a58296a2c4354ee4aa8c2366aa764b0c6088ed553185931698a53043891369a5ebeab25e2ac64b54dab7)
(k 7 11 0x10ec942c29d92c315a475a664adc2356a0c6a76485ca5e1611afb2d453b25862e4d55b97c2e4b12b5f65a9a611640a8d9234c7d9a6ad0fb9391a475a64a4f661b254e3245a9722555a8715a2349b5a9ec8e91d64b0d2e2d4d33244e8595a9a6649b56f2f))))))
(br 146
(br 74
(k 7 11 0x43bc50b0f6ab21645d3155ce52b0d33c49b2964ef3262157277d86a9ecab0ab53a95a63cc98cbde2ad25242d3666afc8b8bf8588f14a97799175044b97e9b17f0b558ab13a4090e7f67ae41bc25e3e42cde67aac3699e5355f4be4e3fbed221bc4da16ab19e12f273ec15e6c3)
(br 64
(k 6 8 0x20a30c47bcde2b119e61a16bf18242ccf30d7e30c61a3a9d295568923a49de633c55c757e252bf2169399ef361a845192e33d5633cab3f85fb0cafaac4bbcd362ac82a5c60afe16b9)
(br 54
(br 92
(k 6 9 0xcf21c679e68f25c618f12859e7f42c2bef10eabf619e69b11d50875142cfa0811f2747e82f32969fc75e2b7122284fe3cd5f4d86797e4fd1e8fd056e13114b4fa0a3c60afe16ab)
(k 7 12 0x3cd3a48b0c23da661a944e8d51e648a75a60ce9d5fadc528c37d91d262f36984db0c4d94e3fbcde242cc320d1d5fac4275862645f879cc51d78a756e0bf989229d13648a1661a3ac155a246797e0fef3588cf42cd31a6a5079cfcfe42d7ecd17e9b558798ab52823ccf55d04f148c9c57c33b3d231315f8d9e31d5b8b733c559e31d16e67bcd86a1))
(k 7 11 0x30460a948b986958d33c63a3c4d379ac4618c35394a30ca555a244b95621cb1112aba4ae41ede234e2e8589b097a3ad54dbc5e612eb9294a7859afa6d5667ab48e9721ed5a0ad2c45fa863ad38b835536f114ad3136b110e52ae5e66788ea6ccd0eab90a58e8a513a295aaad89b4d0504dbcd9a4755a2b4a4a7572f15b8b916227572f1172588eabf0f34da85868b))))
(br 152
(br 74
(k 7 11 0x8d34c1ed0ec93c4b911764ad45a9173cd4e47ac45a8757d83fa751b0a783ca592c322688a168b8de22233d1d173ed1e06794bcc568a569d4c19de73545e3eab0c98ba16127a690b55a52c961afc30df62b488aac56ad4bf17e55b2626cf)
(br 54
(k 7 11 0xc31927889daaadc2dc3ab04c99aaac11e78a6d6e4bd1742d0e26c9d6191d2169b0dec355ad442d36618f31a71d2363cd573d528753cc52aaeaa0bf55b3455878a156e911569b0ea559377991f5857ec39aa845899216ed3529f42a685a3cbf558ab5a847b0442caba0c454ab9)
(k 7 12 0x88cfcbf15ab0a234727e5fb0d1717e4d56a55b3c2b5e225f275ac1c618b1294fa25e872accf56bec798b52fd86274b9172ad2428e95ab50e64eb2410ead4296af15b8ad1721e2b7569d450878add5a85296a221ccf22f13a18b10f6ad0b789a14b50895b95aa5698c30c93c53ab7186b517e5a8bf61a844d8fb43ab66a8b)))
(br 92
(br 125
(k 6 8 0x46d2710e2ad9e8ba4f3919e9989f84adb60e8733e5f1110e1fcad2fd5617f55255861034544d9f29)
(k 7 11 0x11701667eab93c44528bf60ca42fd862fc7f14b51558f10dabf5bc7417f27888b52fe5217f5117eb78eb3c2ac2aad536ade822dc56a9425d6a1d57ec194875294d51823546aaac26d2ef3a0ad4558976196ebf0971b56ef18e89729455b060b1f23a7891d5085291a97798f111f79a6e78a5c234408ea9b8eafd863c449d3a50afd9e4a425c9da09431d3c56f07))
(br 86
(k 7 11 0x64c2464c74fb1925f9a64a5217d93f304a555846a5cab67c4ca493a296522dde22fe0e1ec870e6b716f078486aa343db4c52a0e444649a6d53c67e34cf18f890a527d5fade268b0f3838ab33d2234cfb528a514aab12290893d5622cf898d32fc43b2494a228faae1295)
(br 80
(k 7 11 0xc164b0ccd0b78399f13187214145b956679e7092be979699a8995a9823ccc34fdaa3562617e5bb560f1d182304a299a93c1c608b7838c92459f139489a85fb0ccf94c4c5b92961c7e1227e71304d50e26a8ab6099f130b733d7e2fcb76ac1e3b551092959e4fcc133c55c7d078e8a533cab2dd0615678a126d255221e31d23a21d873f3044de128ec1de73d)
(k 6 11 0x3c56ecd1864154623556c116ea511e47cab33d174183c63a90c7de6b520e484252b579894c9d931f61867ca6266692b3ce12066aade6c319a2228fb0ccd79ad67a95)))))))
(br 139
(br 74
(br 103
(k 7 10 0xab0737da9450ca14c6324c44193146ce5f6af20a7e82469efd7d841bed4328650c9ca995e3ed2b4196599cc632b90afa1a562d4ab64873106131a9c648d39ab455b25f6f50af8c919488a8a632d2622e5431995850e63192a223642fb56839afc34d859313)
(br 82
(k 7 9 0xd50838ca3c1068f7d9a69111920ca110b41a8d1e4648cbec832332b11e8f90b50bcd2eb91214c51a42c94a72fd37891156a717247cc248a5e3223e914853111f55839a44dea769ab47a8f582848d3c25e1658a3e322172508385c1498beca990b55c66724a51956885cc450850a365220c46a5d1e1428d55c65e6af)
(br 75
(k 7 11 0x2b4830f35790b5ccb42355afb34c1a71f11956a1e127a99a226989098fb4d1948861204911aafd1024b5230b22279a357211f4c632f32455eab043c6612122ab2b41a632698ab85d86264a4d52adeac9)
(br 68
(k 6 10 0x7d8d5378d52363eab047d57191eafb34d5a262f564a9c66849d5d2355a9cc45315cafc3f498c2d564c51aaf)
(k 7 11 0x1ea66ad46aac44899aab16211947a4556b91aa5891a2bcbf858bf21646ce458a45f62d479a562461646aac579562bc8b5cac63211e8714eb10b1438d548aac356127aafd9217ed51223250eab69cc43ce127a8989eaab11f19488f33d4cd5a847d57193ecd35684655b091621cd5af51564c4733ab357e7b)))))
(br 64
(br 122
(k 7 11 0x216a5216af08f85aac6794a2acaf24ea525cca23c97216a1abcf6830ab7d847abe329105454a8f172a8b3e5a14547b054982867a9a5c9628f8ccac25e5a14a8f8cc74538af448712352e11aaf2ad9e4f5434754908f85a7a9ac2582c9)
(br 140
(k 7 11 0x474910a1559625856b090b5325124b832b24a167abc285515854d95850a5c93a9c5364e8f798858e85188550a3d6250d134e441a3e1064b88d559951e24b1353d2750bcc4a55347a3e4a55350c755ea524e2accf3a855a2479a5c2c2a195b3d6a29a45a3c7da3e21d0b47a8c8e95342d062168f79a5d4ab9)
(k 7 11 0x11d16af316a6a8fac914a3cd6a295a644c7eabd931f0af64bec8495e1fb2b3cd9a7d8fd19a2fcfb3f0facf89852cad1d22644d5ef317e57b267aa128612ed512f057e92b47479a568ead52d8992d4a485857995fa35505a4ce5f6b914242d39142f3578fd1394bc2d7242d2702c4fa839cabccd29295a72b982889a3ccf029506555790b5cce5f642c42d72834e412d51c2d732b4757f25)))
(br 137
(br 152
(k 6 9 0x9d28a7317e0fabf42b545c9aa324449729723a64afd6f2d1725f8399726aa355a514d521592fb0ad15abf398c92b4bf4e86495b3f2fdaad314a2b4bf4e8c92c450a951e0de47a957319)
(k 7 10 0x799454955b11192a10b70b94bbf65a7d8949aa90ab5a6284b92bca1a8e8f8ca945386493d6e464b70b73e90ead4b91d2b4c95f89abec474915b89158c6458b251e17f25192f517ea11f6ad6a8b511f193ec56afc46a3a79a5d733f))
(br 87
(k 6 8 0x2247ea8464ab4b91e65fa0b25286f50cf64852cc67219f39325fafb1e66496e2451d20c4192ef352856cc4f594898adcb121c48bd57319)
(br 157
(k 6 7 0xfd2122754ad317264c147e97e2e60a13a6aa95a7250d56492b3260af519a2629ab25ea1aaa55694323e67bf572fb)
(br 67
(k 6 8 0x8eb4c50a5214a5acc5731902b4b12fb2686f5058b25ea27ef55688cce4ad5cbec8e992275433ed5a3ed1d1f6ad5c9e71f)
(k 7 12 0x8328cd35accf1ec464f556a362fd3a2fcfb46572931a62e632f3052c666641864bec334914e8912b57319498a5698b9494529731979e2c325421052fd9b2514a84c6429633315b88ca947d885296325fcc5622327da943d8b72967b295a68cc255a25c92afd0512e9899e4c44c5e66d52c64296a63199e2fcad49bed722b4c91623256e8f16ecf13a588971f67b56afdea73)))))))
(br 74
(br 149
(br 103
(k 6 9 0x1432863211e50c664eb9172f51361314dae45cafe4f0702365a975c8a52e49b5596a1427d2e57e25cab2fc5291c529728f02752e75b0cc424c8f1fc975ca863313)
(br 85
(k 7 10 0x5cc2c294b94b94242e620b9a0c4d091730b9f9bc52869cee126683f54d5cc14668fd1aad39dc252f1f12e2128cc9c939e3133d8d52340e46348c2c46a5d720f66ac24988f64bc4d9a1849752a3c13b8983aa7617314d97254d090f30b03a9cc6798c4c98a1229b538c84e63331859b59abf)
(br 121
(k 6 10 0xf1212cd1071e28ccc5364c62624cd5324978490912f1952ab43c4fa4dcf14d93141ca553913107092951eb108ca952eb9)
(k 7 12 0x479e2b121282a33530b12d4c984d0c50e1214a5c96a649e26f8985c9e26f838554f111236d8663130733c6a24264f075f8b927e98c250797a4c649e23c4cd5a87d3d478a6d6224d721eac9354b510552ae52e14a3552eb947828e764cc4c4e9e24c4b16aa6ccd12e1473126250c1d26142989fc18d066d58ae57f0b))))
(br 103
(k 6 9 0x3cca530c79c9c50cf393879b0e4a0b5a1a0deb0515e4654a648f556bec3c96a50d31469538c9191a47b23353235f6232af2b4618d2b57999313)
(br 121
(k 6 9 0x4450b0af2960b1f1054fca592a33270af8ccc430caf25ca55093745c244694225e5a23c4b95aaf8c88f25d922bde23244dd0eb50891b50e52aac13185aad0ef11562ad8652a5e7f13)
(k 7 11 0x10534d4ab10f529556465056193f4c47d8af8ca961649d0526212731abd4b0b18642d4b193d68e8310e21d56226849eaab4b885aac7abec4c626f13d846a16fb23e89a16d34654aad0733d92e10f2f42e3212f0b2aca3a76870d39da162fcfa51c25d1b3b43cc6263ec4292f1307da749faacf64bc64466128585fa149789cc586c9))))
(br 137
(k 7 11 0x1427ac74046a157e6ab0d428cb2478878ced0e3c56ead056b250a234b74b8b510ead2dde2f30f19d850a1442ad469b5478c6e3a10ad505ba15868915f6a9f592153af9e2b71f621e6e6a8b5494d578ced5a294d52b42952f2d14b1912e2b50a2b5aac90d55796e494d556bc5e731)
(k 6 9 0x19267abcf514a514a53ed5a2b4f392c441e69b5896e3248cbcd5e0cf79c951961851d0695b3deb051315b9866493756869a0ab72b5ea33c32b2443ab49588f14b3133e5e9bbce3309))))))))))
(br 131
(br 99
(br 95
(br 79
(br 77
(k 6 10 0x819e448c98aab034ccf3291d43c4fa8692307191aee6299246c110540810e4640d33949e52a4543cca448d3345c151a1b491a668b22279116494f233c7c88a8a8a8f11864b3122278c34eab9)
(br 147
(k 7 12 0x48c9987da98274fa4291a6315a4e9827509e3da721f6830585bd47aae24543da56521f49d8287aca4b8a2a7a83ed7e4a630fa4ec141b6164953f5452d2a90d3d5253c93a49505609d6d2b92624c4fa0f26368894cc51112331b453a246831ed2a1f482a468320a3c4fa4a6627b11a448d13e98d72cd)
(k 6 8 0x85bd41f5fa40d1a12a4bdeb5112a252fd3ec96c6b90797e898c0d1a25519082b46468d1253e92b0bb1b34819199988c9fab9133689fa8cb36463345199b2b1eb3f105b19ea4c5192336366cce165f)))
(br 73
(br 92
(k 7 12 0x3f50b5d9f41be167527693a6286827e7e9666286cac1a6621861abb4a8a893b8583f939317ecac8ac7445ea27e83fd8e16123af91e4e12ca895c4f035a2abe479daecfab112b3c87503c966565d8613aa5662184792361a9b24603d10cff2713cea3f52710949cb3670eb310eb0d958690fa650593450d939d63a9d)
(k 6 11 0x21a951237e91d1ab2b938939279dac5767d11d4e92722a0fa4293a39cee4f1d096a3b5108e1fc9e764c493a767d85aed62f50856093a9b))
(k 7 11 0x2ee467b2bc1eb1d31a7491a1645dea0af93c8d0b3dab411228d2a28cbb68a35276692714691c7491ab55e48d3611d37a8c31a6c518455827d31891b44f634458cf7230dea38e84e6467b18d5aaf85a642565d9cd2a4c92712ab91323f4deaf91839ab499aeca70f546a0c8eabe2e2be16b1)))
(br 130
(br 92
(br 79
(k 7 10 0x1234cc4ce8a46d337aa6c3f64699d3c25c9d1e5264bd0b48e5b272662742fa368a234919fe9e505594b64efb11a998955183dd3c9ed164614f91cb4a7c5d071f04ade28da28444f2952b29d12634471aca364f0d1a24e45b9fb49b190b3f4b716e48dfa206165f1fa20616afa2879adc8b9154e6a691bf69e2a7411537e8f2f105da0b464e7d)
(k 7 12 0x27448dfa0f6fd41a543f4de1be16a5276a792342c3e96686d7cfe48d0b49e5e930fa59a1ab71664e94642d2f2cc25cf71f5290b49c2c4fa3c539869664ecdf5f1372f498830fe8d141346c69726c8f966a512659a756f2b0589675f49895166a513625a7925e764364e9397aec294de24c4b9164e9f4b39795ef3))
(br 122
(k 7 11 0x27caf07d4f96e9d0af8592730927049d1ba9ce55f0b40857c2c46a36b715f2768a944e8854f90b13e9b52b040de9f85879d24a4cac5dc5e5a27cbb8d879d4c5d93f0d0af27ea61647d27e5641d064eb1)
(k 7 12 0xc10bba093958859938813ccbb49e3225c794552d47c4ace649855599bc5d9e61e53f274a825e5af30977993f2768a948690679878a64b108321693a7d630d3e88596339162859254664ef30f354d069f4a816e99107273e8834aa7da2af0f14c9611e7511534fce45bd25621764193eb18c841a8c3e9069f0b37993ea50b741a3e2edf612b419e6b708d49d3ebb3ea65a2cd)))
(br 120
(br 102
(k 7 10 0x4ecf679acc42de6af068c2c4abcd5e991e6246325cac426323494fa48c1333191a6d2a216892167d0de55e4642de69557893bcd6214d9298c92bcc9189585a22755ca7c7993e5881dc8392b453207588ae442c641e53f36c948ca4a96b4522b7)
(br 92
(k 7 11 0x4bc9783fced669525ea3092ab424e4af33cadc3c9714bc3ec9515318797990d16e93893af9e72504dc94f32f28cea23e98a6d0b22b271254564ef34aa7c4352209f24ebe24e762929379c9479c54fa4bd2347ca4cecf3434499e715468599bc599ecb3a1a59a4c938af46bcd2ab1)
(k 7 11 0x991ec21a6aab4f2b724a6a9252a91920c3ea1a9309392bce7e4ecf34649596ac41ec85885cc52a9914b8fadc9881f6464320699a16254f991cc4f29f56a6c94842da2910fa4aa7cf34c90b12af3246255e626286cbe169904c4eaa38586acc4519713cd16464bd1912b2742de69f07320e7679add5a10d469327999491a164f9e67d10b79a5562af)))
(br 125
(br 79
(k 7 11 0x12a58a46fd1464a9631907958c2c5881d616a3106b12f87525a3ca3246c5cf3a7ae479851c5d1a85bd47991a45c99bce3245c9cc8dfa1159fa8e16af12d10d3c91b595185552b294b50d1aa5783dca46352cf6460b9a0a928c8ad2967a791222352d1e54a5657257a545264a2e4f541ac5e727)
(br 121
(k 6 8 0xa712756bd4b911942cf229f1942cdea514acd27e1a2cd09529e4e8abd4feb10f6256321bc98912cd859272222629566c2d320f59ec9c88a54cd4684948abd4f70b12b191150ff253d4f61fc9d62af)
(k 7 11 0xa52e493ac4cd19aaf23229ead7e8a3272b15c858a7319272fd578b12be8ca44af8fd57ce59a6f1aa2ed4a12a5799ab119a5796256976a57e8b114e459465cab46697c669724eca32e454662f5569bc28e72af46c5c568265627f5d8971bc3d4deb114acd5991f15a570ce276b1cfd2227ea5569bd460ad27291518912b53248c4fcfaa35889523499669bd5f0b)))
(br 140
(br 70
(br 102
(k 6 8 0x4fe1624f551ab319198c99868d5647290b79f9a2356620e641ade3e0e2b10e641adeab3b1469186acc66717)
(k 7 11 0x5b8794fab449c8895b3b1274ee1a8545562910ad6a9114c52a0f3aa9949558abc5b9260792c64f23318b74bc49d2a51c8e52267318b8892b4d10ad688ad2ed2b311262f833ce4ad378632167328d5f550b13455a48a728ac7e760b327224444d19d88a984d198a542f89557ac4378a5d3d274f93b49e5e6b79a947991558897ca49c977172ba8abcd2a162a54563e4561ab9))
(k 7 12 0x13e6aab4b90d527d5b3d13a45d72a312645d3e2ccaf79a542456e21a9108549d223555e63918af24428adc434ca5ca4e762444ed2ab91aa4aabe2e1fc9f2bde6b10915896e4fb346a8b74d8ad4888ba4e955c82cd22b71a2489175ca7d9a056a7c8e116951e6628fc8c9799b0b03cadce61bd4649ceca7828d5a4acc51f9dc5c122689724797bcd4a97))
(br 145
(br 70
(br 102
(k 6 12 0xaf2c26194a22951293ea3eb90fa0fa9f0deb1aa89f8fb446a87d29da25c92a3881647d5da7c5894e6f1c41f5761bd4f1baf83faecaf15ef314e9f9381f53ebb0f6af858a5355fb31)
(br 88
(k 5 10 0x8e8f998ab4a88329fe4f0d1264aae408ea635fb1a7663378638fa942e4959c8633ce4eaf)
(k 7 12 0x15149cb92bc568989314fab53621a435ab2757889097c9e2257c79c9d0b3f4f998ab54a40cbb296751712b4bb1fa81cacf398a95727915a265a2939364343aab55e0c645d3e22f3137ab43793e7d52a8c4f8ad27e623cd3b17649de731529311e7275789da4f67276fd13196a065752d4364f1112e97a3e4fb457295)))
(k 6 9 0xad28c9512a858a32b4689829f93a449b1460f279cbd3a42cfd2167e92d93a553eb925e4c52715a5ca8c98a56162e4ad1825c95aa313e8fa62957ea941fab36a9315295524f311a27d1274aae53ecd))
(k 7 13 0x45c519fa3d8b91ea5c8b93fd442e4d197c9c5cbf5273b2c625f731312e4d13c8d7631225cace76424a525eb9998af8739dd8c24676b31254893b988b98892f4eda33366adc9892a4d860a8c51a554a12aa512ab30a560a8dea27ca325e27f3199adc2456eb366866adc4a89520546a527d730b01a3273eb35762547a92a68a354a598a52222cc3ecc5223d4e2234a568b356ef3)))))))
(br 129
(br 91
(br 95
(br 69
(k 6 11 0xd11870d2e4588b1445312235519f414ec743493223f534da0c23eb94d89b4c88ea62a0bd4a0a568eae478c353a751aa5c8712668fae5869f10914ef53988e9eaf943931032aa6a7319f626ad)
(k 7 11 0x13247509509fc98a1a3d4892e45ca84ea25d064250d22b31132f56486a972711320ca7f4eac4a897255467d053aa18e9b41d43fa0d320873f8e71d50b44142d524af114278c350a2253a3d4b92523ab0d2e9f))
(br 120
(k 7 11 0x27f3149cb10d194a4a4967f1324a51e3ecd2222b64a618bb141a5a1c2e6a32f98879cf43244ea44b72f9387c9322665331045d8d225d89d79c959b6f296439255465e0db3d125554b22749186cbe4e4a464891aac9497cc62616b310d179c959a51053a44996884f91330da3295084bceab925ec313e122874e8ea42c9e1b5912756859c4c89a8652274244b389ab4226f948a864ad5)
(br 100
(br 88
(k 6 10 0x11d23aad15a5aa2b3103f9f6366a821e9626c871cc7fafd253b250734d8653552210ad54fbd4a6831a6c9f91a87a5849e7f494e6bf0d)
(k 7 10 0x93c341aa9186c244c53243459b552e4349f2cd22f513aa6abec321a61a121cc9d4343e9374b989e44fdea27e9186898c353a35484acd4209192bd4929aa86c748688d4e99f31a58733549d09d48c341fe7e3550d84acc7a84ecc484a461a6d97a1c19427a74d59f8bb1ccd5274b31aaf913a6a9b65e056943414c50f1b122732759f13))
(k 7 11 0x15198915898bb84cbc2b29725e9161810cea56a5c399aa9189836a4436a16126f16205752c24b91aa9b12ec349cf29f043963150db253557222ab121e124543ad6484a528a9f4d5899fc568a0962f52c867c6c212ad9799e7312f9ba969d989111c4792beb18688bcc4a089d98bd48ba841c50e58c34da2b42c4b2f507528a2e26c38a1d5b311364450e4dc474b35f58c3516b5))))
(br 126
(br 103
(k 7 11 0x28e3ad12e45ccf44a91b2554a4e8955ccc42350e3c91b4a811a9faca1c98a557214b3d0a7282651e5224fa5586fb18627c4fa5572f113a44d2244d5ac913a29c94ab48ea750e12a68a758608d9ca3a9d161388799898278a7d72bf)
(br 79
(br 92
(k 7 10 0x262792c28f89598a3458a3e4a49292b2398afca2a728da2a4c525919398b82924ac7cf35911a47cf2bf94bec4c5259190e4762e24a3549299e6ecd033a362a1e5aa1e52abf94a848f843c9443a5646f1)
(k 7 10 0xc12c4bf15af10c12c46093b477d83e95c9d91a941433d91c9c142872c4fa6a892a528735592274d55fc74204929672906794a2f37166d5508429296aa857e48c508a12fcb34aca42ed0e17e9594c95e2cd05fa74a53e81e6528d93a6abecbf4a92920442bc448d4ad5085355e2cd10a7889eca4216931d6aafd42c3))
(k 7 11 0x2e46f25219ab1294c6a70b91bc5cc7d4a324f158a1c2e50ebf1427d99221c1f73f47d0eb9193134b8c9162b93348985cd2e3a875fc5c9494228e949298fa45f60a1494de917884ec95922cca124a8e881344954f6474f0a12e5e21aaa164cfc988c151a7a4a44a9d5f664c7d2e2e491a744c646284688b23aa7682274b90eaa194cac5897213a8d214afa528b13a1ab3f45a1d431d3257ec3)))
(br 147
(br 103
(br 95
(k 7 10 0x172a11321315ca353a8304ea15ea19d8625f0d84a8c1f4c34091a234d61928139a9c5455a538d1508f12929886533c8c4a94e5691d50d5489d053a871aa4e856b56121aa670891c49598a1a9d618c1354aaa829d7a8f5274a0aed729f)
(k 6 9 0x21b2f1726090b3d21aa3176518d543509978869aa859ea8453a7aa09234091114f315052ab50f55187aa555a28d6a4c43d52b2910f0d5db24508a35a82752a3ca7d72f1))
(br 79
(br 95
(k 7 10 0x5043cd3433ca488a82a6a536b23f5f21a7a93a252953d5722edaa444a14c59a204b93567b231332edf6306aa2ee823d4a6c355553cbc50a66162f5334d60c1aaca45cd063e18c1e2cd3c90a5b0cd9499d4f53)
(k 7 11 0x92a845cbc4508f179879a344abc478a86473d12950894bc5e61e48d284f191850c8c495625cbc59a2e486a3486a841630d3c8794ebec2c4bb86a52c90799e64aaabc65e7d12579830d432943494ae5f62550d13b25648b12e5e35903cca54206b4b9413fcbd5a434a125efb5c88d05c9e65efb325763ecc910d4290d3fa8562d5))
(br 95
(k 7 10 0x2b4c929c4a50d35496bb06d162d1255760db51505936b15a434652c4a0b55766315a1a2655d929274609430d64963230ce23e811294ab24751094099d464bc409a250a3f5f142754b86712a92b254e0ce9d1422b68fb453a53c740c69d5092553b250ec3)
(k 7 13 0xb52ec5aca5922ed332f0fe1aab52b4254d194972869096aaee5e87078ca63eac8b52942e4b54092ad59e9591e27d2a20914aab4b52e68278942d597bccaf8f3978c98fb0c11da7a1e7a14abb2b47aa52c91e2274f129aa4c3646192f14a4b5c35f6879788747c252fb24af148cbc4341565f294a82acbe4ac9618919e33d0c3788f191cbde6a7))))
(br 77
(br 95
(br 97
(k 7 10 0x15526695d044e86acacf34d12a5c8ce2e5162053b291720f24eca5928ed4c5189f1d5161d43aa5453a052f2f1393253794937a98a797833a1c4c5425c9d464ca6475123a918518cf2b2b85ca7c9ea8aa0c748696222d721d53b3913a84b263f5f)
(k 7 10 0x1925d92c630c625267053ca49e339e442b047aa6294a2ea69f13e515254459a52545145889833d173398e84ea04b124a7cb05ea4a54d52420cbb4c9624fd161243450a2227e4acd172354b127e1b0909d355425ca1b1d12a234a12c61a4e89f5ccc6a323))
(br 79
(k 7 10 0x1aa792545d972cd1820fb235d915295622ed020ea1d6bf2524b595c8792b43cae48e8fe3cac5aaa1176255622ed0224a84a3ab16ab24338f3b68a125576619595c81493c9f64ab124a55491cc52a50aec88ae59af1)
(k 7 10 0x131569e64bd86f104891a4a9bd376183fcbd3779b244aa621466f3ea1a4345d89556cc5e2040cbcfb252629564c8c2b6be6a92f3d85690d5db5440b242ee5e0c13e942a5afc8d0e35420592424bb2e5ab2f0b940a3e872be8fa55e64951d48c37d7c998324fb5153cbc648b92544aad4c9afc7d8697)))
(br 70
(br 175
(br 142
(k 7 11 0x13d0b99e99c3589f33cc3519621630d14952ae46896265439f44399e8bad450a1a2c5eac90409a2a322c978b8b90a319d02f54f913116b91a273678d108b2c9428fae4554e26088b508a168ca4918d125e5e1fe7f0d4386886750a2c9f0cea325d86bf)
(k 7 11 0x9ea7c8708610e2e284d18fafc0d5425c819d3ea13457ecd17e678bf2e45f4f8fb3445f9bc5d97e5943bd416450afd0e0febf1eac967c4c2857e0cebf5190e17e5947d2e28c334cea112a25e3eb91025cbd53ec30aacbd0e668bf176458fe5b5f69f5cc441e4bf21d3e67891a1ccf17e9f7a8bf06767a8c649228712a5f8c151a7c91959949458fa5d870d))
(br 95
(k 7 12 0x8e85cc451d43cbc8684aa1d7226250a7c88a628ea1d9b231ea8e9579893189c5c43646095aaca626355454351d5c9172ab137ab3c86a220de33a849728ca71ea5cce42861a9f326524ad230855093e519ac94a9c5c88550b3e3ac3)
(k 7 11 0xbb29e345173565ead1230b32f4392f79ae45194ac307d3ee524451d438872945db3646284fb8b91d3d5e611d64a1c5192a668593265f293cd86a714a324d57a850c8c50a62f166982294f55687da62869e49524678b343c46745cb24c5e6875c85cc44509731d0cd509ea5c85ca5d2b291470d61a7c8e9ea78861ca5f62e4c3086a1ca33ec7646cf)))
(br 103
(k 6 8 0x12ac9122a119223a6aa1d42b31f6424f564ab41952a4f89d0f29f788752544ad2b2535542b905ca555a44cad23a1a31d3aae53a23a8723a6aae542bf)
(k 7 11 0x24a2c4d5445f644de21ab1d64858aec355f2ad324a58ad286ab1d5fa1c8499a5c84cb357e2b456a3ac923a64ac45d95a4759247562bf43c8c568b36a8f5648c93c562f32127a8f166909142cd192f5588d53d55a1f635543295c8cd2ecad2e4247093e99a991e2f3a78f1324a119250d644b9e21631d3d5922550d2e5427d0f53c48eb24a197b550e9f)))))))
(br 104
(br 147
(br 95
(br 79
(k 6 9 0x33419d424eb0c2990621a661f5268fae46687d868794cca0c8d72bb1021327d4e84a90a92a758621642d2af1129358ce31a759a254891f43eca43ec1572a3)
(br 149
(k 6 9 0x1628328c5d882976b1275729319a39972b71464e88d5cb3c518b1085aca0aa111d1d525afa74e6c3)
(k 7 12 0x3192aaf15e30cf54eac45b8972be5e264af28e1628ccd0b267ae51a1533aa543290a214af99e8d10a87338ea9d6184aabd63392522648d2861a5c885a46634e8b710b3f9469315e51a16c39f84c9427f16e9713246a8cc12bc58865494756185c9fc971cd2628c7367a76a71d02e52ab143858ae47a90e2c5733f4999ebb)))
(br 79
(br 130
(k 7 11 0x7d4c942bb30454e8a296825452914b4124c6c51851a9582285762af23083a0d4d5e81097305861454c9f55f0d1861f4454faa112da5a829557bc42bb3794857a0c57a5c464893a92a3e9e69a1d4a51828d15e7da28abdc52b9691f294418433c9d48891f60a344192d4b888a17673c9f682b9)
(br 120
(k 6 9 0xf325d9ab730c33d2f42c5c697533f8cd25492bcd2e4549551ae49798624b4ba9895456161d496a5646af)
(k 7 11 0xcd1e6294b9a599a33456a8c86929436ce59c955c87d2e59abb91a343365296842cbca28af4e8955c87586d2c5d972cd9192f254cd0cd5da049d0f24a99a8cae5e69711fac8b9436164344aca6462ab291ea2450a2ecaf3ac365e2e51911aaca5f2979bec97842aed9a52c94b346695e362c52f5661a2c494aec8ca522966bab87d14b2da0abd02a1)))
(br 103
(k 7 12 0x16752c86a154629c21eaaad15aa3172950ad51a96328d14653972106af4a857a0d4b0516e12a935c8951154969620d23b3a453957bc410e078d2d373199522b73f89111a43ab4c351817d263fa457623a872dc28cff530ad89a9620c56a1d1d9198d5ea1)
(br 87
(k 7 14 0x8350ac478a3a9184895b4b9790d3c61618c4b9431d23b234bc9bc2d4a284319058596791a0d628709510e31a7431a95620b3a5e59438873aa749789720d9aa510695106b19c858a5e26e651d50ea18e87d9e35944c358ee31cbc2ca3e8748b0c828f14c820d5af1489532242c4c67f23a56a1c58a0a835092f26647d873b54d2eb7)
(br 91
(k 7 9 0x11f20a24542bb066cfd534687d20ca710d41a660a1064fde69910e89ab5e24dc79a1c3988732a45427f078bcc789872f1723cde3131e2cd9f879bc4b94ac2e4f14895a7993cf24fc5dc4c8fcac9f93795bce5a97)
(k 7 13 0x278ad2e4bb28e7f3b48c1198684f5cd2c52973599f8b921ca3414fe2ec1e27da26879f8ee1fc9ead97a4c15c8712521e7e13e5e935689fa3e8d52bcc388f3978b90cd46a963ec32762ee4612f3f0ad4bcbd262c4f12344994a9714a95a85e625c66bc43cd2f2f05b50a0a4bc7d86a7))))))
(br 126
(br 87
(k 7 11 0x3c4455f678a8c8b878c8e623ecf1aca548c8815090b12b2378b3448cfa2059a4cc8fa547d5cc141f53e56878c4d221f4a999454e6e750fb0550adc7d88120a7d19440931789d54213e3eceb1b4a8bf17f391024f9132fcea43a5c4ee4af14eb0c27646eb261a55f612551a74918831223a9be7695788b922661a560acf08150854d1739a8482a7cfa4e89f0b95faec5d88730d1739917262b98aa0d2ab1)
(br 97
(k 7 11 0x2e60a9f33c509e211a9f5c93abf04fae478a757f3f17e6691f7d8951e2cd9d91d23221c7578d1e260cd78a333f03abc59a82a7c4e972bf24682c7e669708d5f85fb3c5cc153e3ec7d97e9d1157dae67ea314204aa8522829bd4e28d9e28c42c14495e282b353f1b)
(br 92
(k 7 10 0x870faa30b39da2f134142ecfa4753a043cc52abb58afc4683cbc55a226ad4badc12a46aed5a2351b4eb3c272a32ee2e2fc973c43cab4788aacd928ad0f214699a1d4d789f62a3ec28e9f1f19f3109791a1d2a29363095a67493ed1428c9799d3e0a9f)
(k 7 13 0x9f236cf24625c58aee6e8715a1f49d11d3e922b326e21d3a4fde2ad2ed2e47445d42bb5f85dafd622ec3f92e5da840ff37509374b845cfde2ad04fe6e9699449c6d4246d2d53c56cfde2915b856a8c2b51abb67c4c46d4228450c6c8587d91bc5765f91b27e8dbc56e236a70855091b82a7d62cd))))
(br 91
(br 141
(k 7 9 0xaf52ac452922cd0a558a265559a8d0e6106af5884fd26bb2bc969159b9fe26a115a5c891142bb059d064aad898a993e91041d4e4a9966bc4458fe5788b1fcaf4186199e8b1ea5c9fe5610661abd3e11af53344cabd7705)
(br 153
(k 7 11 0x3353219ef320d4a4fc1444d5af11294153ebf11a122ad7887d1cd4227d9abb0f19f8f1978a15f8f309e5f8f2752328561919414278f3438d72d5291f2fd3720a1965a5fca48f92d48bc59a15b2512d3e95b150fa1c51b0509f96a0aa55ca5c3354a2b452cb45699ab94b8899863d8ad439945162ea99cd4220c4caec4c942730993ec341067d4fae60aaf)
(br 120
(k 6 10 0x1e65c8264b992bcd9a24492bcc8a8872e64aad898ad3cc5992579b34c31e649424d0f3156c4d173f12508d2467f315683acfd4224a9966aecac905858a18983aa659a4bd4b0912666250c4d5aaf)
(k 7 10 0x2e447cbf9da268b030d425cafc5c8b989c652f3f0a1b189925c9ba7ea189aec2525cd8d5344e3226e949736382abc2948d1e73f4b87d285761f489a855e33420d4a8b19af3226af079a26654c87d50aee521fcbf19a4694b45106af07d4c89933d1a2bd42bb398898a5a5a5c4babd732d))))
(br 140
(br 141
(k 6 9 0x24c33522c310585841c2d62294a10b141a749524586af14f5c905579862352d13f4e531a999d9a9f06f9d8af15b3ba58b982850ab626cf)
(br 153
(k 7 10 0x2ccad2e4898f347d72a523ec30b14e94b12996d3d7220aa3618a3a5c8d2532d45d9a9f1864c572294ad30d4609524c8d5693eb95db3c285861d458aec30d2a9f5c87893a4c5729f66afc2c9864f8a510695588cf1e4668cf27e96832fcaa13b41ac49f2269db3c284835285fca5534a8b327d534eb0c8eaf)
(br 120
(k 5 9 0xad2ec13ba5a749567abc12aaf6793eb927e91b3433d224f81d6729d578971224eabe7ec3)
(k 7 12 0x32b343364a9d0b14e84a67ec34899a951464b88310b33c9189cdc9da272957a942c53a27f0b44d4b47ca7a7630c9fb1bed2a1f68fa5d4ab915a15e8325d662b489a44cd12685986735082bd4a245873b0a1244ad578cf5dc4e5230e1a067bed2a52a0c7519e912961d6c69f0956793e58aec24e76899311273b7dab57315))))
(br 133
(br 87
(k 7 12 0x1599bc948e9252c6b266c6c43843c4ccd39c544c4cd5651d44e6e564cd8dcb4868a58885ca54a51728bbd65a0b941ac45cb362afb0834a93a27221e7e9d61886aed32bf09f2e65a1324a925418834fac6664dd2d50637050ea8a8cd82905454989d4912758612b3109f4acb4226ad2547598c5532f1)
(k 7 10 0x1622e60a668a1415871b18666896bd48ac344b5338aae5f643466c6cb982882ae4c378a8c1f61a8d99a22afb5c88dbd4cd20ab9468cd5087d2548d26296b35e2bb04f932f513ecd30c4fae466926618c34fccd4627e8727c66a847ac345093266bc48a91a21c7f4a88a9f54627f634fae576bf))
(br 70
(br 175
(k 7 11 0xc344c899057997e6189313e20a59145274b5ca5c24696398a599b452945fbd53a2266f47e52a30b13ce8a21c43afccf8989f668651cdea297232c572bb1465697207d4b53ecd1e7135dbc41466f919263342fa8d86414cd1465f0f1518f182898a9d9ac34f8528f161a8d1312b61c159f1b)
(k 7 13 0x2e4272c35f93967866c8d3e3d696a328a1fc4ad173eafc50b3e262fc7988191a7d9a2c5ea27d72bb0bb2b4b9978c3176cd2e50515a5d8bb5cc5c82c353e21ab915aa3048d0e9f5caed9e45d052726689f1652e3d4cd30d46194f51647aa1577291ea2568561c357f330875d8414fa9f669865cbc449a461bd8620aa53d4b9172cd12366a0ac34f861a5461a8d134159f1b))
(k 6 8 0x19f2b4ecf31eb1d12658858aee5e25de62bc50aed9f1324a2ec5dbcc5da4e26f10fb3c5051e23c6a6af4f8fb172f14159f1b)))))))
(br 134
(br 147
(br 79
(br 145
(k 7 13 0x284faaf1aa7a8851f60a2fcd54c90eb119e355323d4d594846bd4a6a5464962d5988754c4608c14694278d14d5a588d172a32ed7e4a54582d5c21d5a5c8b10f250a5eb93f9051725089b18c554c9f458b555e172951927d5d9ec3c4b1304a13f8c128576a70973248d7a8b12850a324a14a8bb28ab93a898d2d2f4f464ac5aa91)
(br 97
(k 6 9 0x1aa872329517219d42bf18305082b24fa4152a1f4752550535542af07d5f9923c57260a8c3248d5184ebc4a13060b1b)
(br 169
(k 6 13 0x15925f190b14885c4cf4a9713c9fc970eaa35c95ef112a588af24546c9146bf1624d83f9e51b1e258a74c15c93725c4a8b93edb45c94225c833e9ed5f05)
(k 7 13 0x33c28ab1ac97e15f454e60a5345c95f59414bfb1c2c8292221697bc4fb52ca2a73055c9294b867a0ab9245761e22ed7e1765cce60b0bb1a4c4f6562465e162fb132c90ea4a91af12730585a8c2d6bf4159e2fc971425d9113c52e5f9ec5f891468f2305095d89d305094ba4e5e0fa9907978cbc3a90e4cafc2ab6355e72a8c161733))))
(br 59
(k 7 9 0x4b8c951b0c1e4a3afa162be85ac5050b532563535b9fc2ee461e2489925dccd6e3244158284a4c5c96a84982c34bcbc192589ee6641482932b10c93ea1e4621c91cbc2a75158c161610585ccc97963535b858a3458a4458a5586af)
(br 74
(br 103
(k 7 10 0x17f330c951843d457723186276bf266b59c8bf48d5a2751b6493c136ad2e4af26232aee46630a70f2a88f14eafce626c9cae4fe15a9b30d461e2aca0a8357d4ca88b9788b53c62244420cbf4ece60b2b)
(k 7 14 0x82b24b907564a0a918ad979ec48c9e9fa1c64a124649d8f838ad67ec325e1fe4625e4b9429113f4bb2586a71724d92317625c7364cbcf62e49c992959360c62e8c2ad0ba10e172b5c9fc4265ebb0f24ea121549d979cd2607f2ecc69fcec274c69fc2c324fe5dc8d0e2a631a569d0c2425024ad429728d86bf1e25f92397a0a1061548d99cecaaa7e31c2d234385fab2204a110b36ac6aa8308750a4586af))
(br 103
(k 6 10 0xa9a8c4e942af105579825c8932bca70e2a35a8b3cec60973535fce4212a35f884a8d6a48c67284829f55ec924628ca131aec136b92ee0a136bb5f8bf415472b)
(br 95
(k 7 11 0xaf26ca31422bd32324bb918992ec50b265e7b1822d49d848a31cd2b2ecba932660653f97641cfc15465214d5b198e764cc6585a468716a4e8a70ceb10cab52e6722d49d1743594f2342e3a2c43555e84a8492a7592109398a733d7e56c3)
(k 7 12 0xb55c83fa8e7e931225c8b982c2c9f8b92ec8f94b9fad63a2d5aa246462450585a1c1931f51b0c21cc3424a15a8915c9094fd772f12654e5e1772f9191f12e509932f61a9c48e5e18c338fa8327a58a0b2307364882b24fb2f3d83e9ab3b20b0b0c7234388716a6a8d550cf4509aa3eca13c4c93ecbd86af))))))
(br 141
(br 91
(k 7 12 0xf52bc5c922509192d4c998864cc5e279131568ad4894b1c56a0feb3508911b54b14248acd9218649cec2e526599875978a1c2e4fe578af1261cc7f2bd074b2ed6a4249dce53752c1223fd4c8d39d7d924c44988b6acee321155c95f3b78ac4508f15c8b17a89f2bd8705)
(br 103
(k 6 9 0x2ec5dc8c5dad4fb172f14144e4f12ed5e255055c857a54a3415868d2b22eca191825672a3648649773b788c382a6c193531a4c32345dcf67719)
(br 79
(k 7 12 0x3c50e609393c57214682ce5862849cb245cc141e662f14dd7c2bcb95d81fd0a5dc8d422e4872bc30cf59c90a15f175da35f60b15d8c19cbd4c38285c95e5dc8c82b0de3511590b15dc8d424c426cc34a96339648244a9c552b317885dd147ace60b0b0bb4aa2a2c5aa52e1319)
(br 87
(k 7 11 0x20a6ac64a59059c9771716a829e2918bb296829e33b1e25dc8d1a2c446962142b36acee32870c913243bc6b20da832545455946c5c3c522991e291a1c8c895788a2d666e9198d621925d9e33b177451324a8f5318a2ac4cb3982c2c9c9e216b3d2c495355058c83ba8c468ee464f11433731ac458ab2951929cc1616c3)
(k 6 11 0xf508d465629126e466f0828b11be32afa8c35632b39d83fd7e46870ce4667e931e26489d3244aa46320de4aa8d1ac3)))))
(br 153
(br 91
(k 7 12 0x116bf1054f8b108327d63053c42748726d7f311aa78a0a5fced16b927e4e82cafc7120ab90b9262789657e9d10648ac516c30ad5a856ac57e09f8c992710b327eaa95a846aa452e19eb516a649dc64a7d77090d54f852d5b11284b15a9170a12c53ed58c8489630916331648b90ca27cfab12860aaf)
(br 133
(br 87
(k 7 12 0x9f234c922a7a8a6c55f691aaa1e42aa834ac644d92ab53248ba36eab10b09f68aa49451f5f68c891284b1aacbc2c50661883438a30f5516aa8321c4d91a4c9ec9fb0d02bf0b15da4a204a10e65146d5dac69228b179c858ce63305)
(k 6 9 0xc359ca289132586305eb2f0b126c43a8c43a0a975c8a36182f8b143becc92a3057aa7c5d93e26ca30f6205264389b4faed722049f1024fa8d8627c4f902a3162304b14faedeabf))
(br 140
(br 132
(k 6 9 0x1866acec6ac5d2f087649860979da1c9b6aabc214d527e9522e762ecc98bafc2fd0a978d528d2f3a8d52142a8ea42aee2e9f13d6485a95aa32feaa2d4ad28576cf)
(br 152
(k 7 11 0x3a9153550e4d9869f16a22d2acf115469622b4a16a89333c6a962874a875162874f8a1115468ea4e90a9f08e9fa55860ea64d4c6187567a2c1d5721e4755da7d36bf05fa34ad8a8c32c56a27cc34a9aaaf)
(k 7 11 0xb528c4a93945afc5a8712556648a5c6a891618a31aabb0875da545d95a8b5f9392ed9eb90916191711ad54386a9ec48b0c2c5765691748a1d1616d244bba8c445d9937522f3909b64b550233c48942c312a50b5566af)))
(br 77
(k 7 11 0x12f25ec307764abc499864bc439273b146c34a82e4b1418ce3ab0d16bf077578bb78a0a1eac92544aaec3a9762343ac14f15ca2d7ecf20a11ab95f8c93c43a926bf5d90557a7c24e461054fc8d5e24c22cea11a58a1d77230834ac5c9d516c31625c9235da7d7e0a2a34d55dc8c5dbc5050f15c87551895a34d50da9f5dafd9f51)
(k 6 9 0x52d0e9f22e94a8a22e76bf1e221d76cf05dc5d7e4153e28cbb67bd44f891a52a3678a12e458ce450a1450a8c5a972975fb0c30d7e3d60a16a873d537177058b897262a2aee46af)))))
(br 132
(br 145
(k 7 11 0x5f8b132696a317e4b95e2fc958be9d90e4da5c98abe9610ebf33c678f9439636f0875f93e2fd9e9b5dd4421676578c92fc64a1c9f09327d224d89f43a5c18d924f86f6aabe964bc9797e4fd8c9889f1d48797d2d7719)
(k 7 10 0x2fc5fc745f93e2fd9f2b2be0bf678cf9baee56a5a6c116c327e2c66ebb958a9ad4b34ae96b70cf2cc5792e5f99ea3ab91525e7e2b421d5e2b52ed50f62cc2b566a343b2459adc488bf5189fad4b922c97acd2e93a589312643a8cb32b6aaac33f0b14389797842a04955fd8d7719))
(br 120
(k 7 11 0x19ea30bf33e7617e4fd8e1691aec52cb110ea590bb1a7d4658c58e16870ad5b8934bcee7e1194bd0b49afc91898d8e169f11a4ed234db3d76b913b42d0e164852dd7e0b15b8b75fced16c311f04fd8e8b2f0872c69fa662b31858994645683193e8d3393d163053e827ec72f0ce3ec1617459185dd44b7163aa963a2a2a28a631673f8fc2c9e83190e91a5562254c35fc6676af)
(k 7 11 0xaf4ec9dafc2633b5fcdc2fcaf22e774b27e0f22d517312be96b71375c93161898bed462c69f2c6bf5d87dced374bc4fdf73157c2c15e43cfe16162b930c28cb15cacc678ad594a1244b15c9868b1aa509223542fcc6439869558abe7719))))))
(br 124
(br 141
(br 122
(k 7 11 0x13ebb2c457c2c57e624d8fe42d5e05996ac46694f315bad4236be4b4c31364e5470b579314e4858951468dafaed3e11a48a1c9b83f8e67d2164a0e67d2365a0fe4890b5323662b15bb2424c5dabc5da7d1afb)
(br 146
(k 7 10 0xcf1425693b58bc4618a3177136792330d3ec915e4753e30cad276b1788789f43c55a3c4faaf10a61a7c3e83eb055acf64bf40e759578c32bd930b14b5788b96631aa74b3997612250a1c6795e5dc4c1fcaf3e843986a127d0ab1648c31530de354ff5f56c4de2b7)
(br 152
(br 91
(k 6 7 0x1aaad10ea999e235aac90f11cd0a15e3fc4daaa10f2474c98992b20d9a5095324c1febe67c4d5ab5)
(k 7 14 0x12ac961a469b0cd8ba468d0a161bf412a56a34294ad254926ac8c669771730ea21e26ac8cc37e8b55546489578d64448f14ab3616af17666856ace7f15e29d5a8d04aaed1a2c418d9250aed375f19a7885735542fd918cd618cd176a13245199a1769b2bd2af185a7c5696a2d4af1925ac4d1a284428732ed2ac94d9facf))
(k 6 10 0x1ab5985abc2dd0b1ceb21aa3ad65e2c30b789ca42ed9e7e8b55bc245d8735b9fb1d0f10932dde3139483f543418485b99e732ee3aad))))
(br 120
(br 87
(k 7 11 0x6aa7d3227a1769935663234a897c4c98c8d5b511314954b56adc19e952b464887589f64a1ab3b07d9dc96261422c4fa56c9405d48cf542d510e4fa5646fd12f88a5a0954f8991aaa11aaad254c7630c62644c95a5098c9589cfe630b)
(k 7 12 0x48c5a96f331339288702ab252a9f91aec5da7e32424d42bb09526e62b526610a7d24a2544f98a1e7ead4b9311f49b3f498c2d7e284c912512f51d17310599288b98a467ead15a50aed6f1324a5196226d6a19f3321645cfd42c31135b8b316644d6e4fd6a899883fa1643aec85afc42d6627a136d559663235da7d2acd))
(br 106
(br 126
(k 5 8 0x19a9f2bc4c4c30af98c8d2a97262bf3242fd1630c5997f314b8bf2768ba473d44d5ea1)
(k 7 12 0x2dc5b850c2d862ccb7a5a5c4c6467a96e2949924448a54aca62a185abc0a48e35191a16cd1234d8af85cc52a1372315e5fc2deabb0950bfaaab646246ad2bc4bccf89a46bb4d8972ec64c4d6f090cf27d765687d4c55e066c8d5e7d15f314d837a542ce62cd24a88cbc9283eb3495989132aa64937254b542af85856ad49291321e62c911757a856f33))
(br 148
(k 6 11 0x16a5fab4f51427a8bb3353116af52b4205eaaf99a344b49893e2b531a8c8d7613e57c8e669b2262d4a199adc334a517666a5498a7aad918c32ecaf28c91cf5420ea30ccaa121266a557efd)
(br 64
(k 7 11 0x2470923af5050d165a04b94657c5ea32d7aa347a8955f8f564891aed4228caf2ee5a2bcf599a6c3049f1f608f4550992af92814a972bcbb92d142d5374b8cd4dd5ef596c2c5d95e294246af52986954b8162af3ec959210a9f1fca31094bacc4bb0c4faec91a5a8e88ea5cbb92abd42fd)
(k 7 10 0x18699a2c14256bf5265b889c2c89adcc39f8b72164ca2e6f99a5c439262fdfa17f2b5b9172dd0b16f0912a9291350bf55e2dd0b1255b858c9464c4e163f429662b78babc8b96e7ea26cf998a52dc3d58215f0b52bec3362e89898c5deab516a1f562bf16e0b357cb6161bc7f14a3aabc328eabf7ea868a73))))))
(br 139
(br 91
(br 69
(k 7 10 0x11b17e2e51966a1215abf98ccc122b917e8cab6664fde68711fa984e9731f598b54b4a99726ac667e8d8568ad5cafc5ccb505122569aa14a83244ad5cc66673b1622b519a98ad20ab9464968d58ccc6664b51979abc5f8b51ab191e65dcb67e172752ec910d58cab42c93156afe6713)
(k 7 10 0x14b1196a94541573332ec14258a0b1b4191920ab920a84a84969923563331998a5c65e6af19253d42678669aa27cd55ccb45c9ab092229d19a4652d6a9391aac99793f3305c9be26284b93550e2e49166cfd2eb3))
(br 126
(br 87
(br 80
(k 6 8 0x952536111d4089f4ac643566620a81256164fd2466976474cd2ed02454cd2ed2a2eccd4fa34a98bb918bb1626ab26763262684889c663a63)
(k 7 14 0x4e4236abd853982882ce512415138ca94469aa3353e1651fa3a729508d5d88ea5daa2467da0b454fae45864a3e91ac91723548d9184aae5f6648329733d167138ca4444859d255a11a82a7d72c107d91546a4446a047da7d7220a2a6fb8ca0cbf0b99ca352ab1))
(br 92
(k 7 11 0x22c4688d4aaec142b1414cd21d1611fa2a9f052961e49f97e9efb5194f21ca7a85769f1625093e519330a1999cc2b6668715a285771345afc569425990230453ece7da042ed024aa8420d0220d2a205471f528a590e81254475024ed2aa110eb36a8931aa82ccca5a4623e59d1666872469f923a5d3d3e97)
(k 7 10 0x11b2ec56a5c2cd462328d5db3c49592525425f867ace331d1465d8569933f0a1569bd2e2cc64aed9e254569766a92aa15fc4c5684fab458a557e64858c7c4f99227c43b552eb38c8b1324bb14a64a5c4aafc40a369f50c245092e2853e2857613d465429f588266d54fa857ecd)))
(br 140
(br 132
(k 7 10 0xb1162a115e67acc649629514233caf5999410ea14284b976c94a8af2ed4a12ec912e57bcc67aed6a810c927d46284714b95e9d057976b115e5da7d2a142bb23e50a5d4a2845da056ab908b204955786117259a045a95a5c966714b88114e4f8cd4b89f4aacc4acc576d5)
(br 153
(k 7 10 0x3253919a584bb5ca845c99e16152992553555eb3122176a54085799ebb3252a1926aabc5d99248b3d67130b933cb15a94a2bc51b3d6619aa54f86797e234b1579cc6795e66a74898bf244b19c95a5745f95f5388ae52a19a9ea2c66a7c4b8cf27cab972bf5d85da7d9a57a55ab31)
(k 7 9 0xbb166cd3cc5c8bb6a93f859e73119a5c9aa2ec6aabde71d15e17297172bb4985ca543ed7281518bb25ccf12a52cbb408c931abd673b0c9518a53ccc94b8d50d5a5bccc95781aa54651432914a8112a1c54233d66b914a4ab557713)))
(br 133
(br 87
(k 7 11 0x4cd2547425662142cd59c5439972fb22a2e5259cc141034544c162959dce64a3ec48acdea172a2a3a2cdea811ea5cb04a29ea27d724aac4a2a3aa1a48a544ccd0cd4e8b15ca7c9da7e1c8b98a8d548a56632d)
(k 7 9 0x325051f62e60aa32363ed72bb04fae52a585334091321c5c89f7a8b998ccd76bf1379f88113eb9226988b37a8a32cd135ccfc9d8a4a042cac2b989aee5a19b150b99885fcc5eb2d14a12d27d43495c8c17ac166697))
(br 168
(k 7 12 0x162f512653e4689ae44f87da96f54092aa3098ce4cd91a2628466bd5e624689ae46abd696af066afccf27c39902af50a6248c2857e5799f135c8b158471355eabb2264b57219a5d92e57cb5057a913334a2a7b0550851b3caf2fc4395e9f0874f99e1cd7e57a5663330a337898a94b9678ad0959cae4cd19a5c9ea28d0ebb4f8b92845899a5911d5087d3edea8114298a555f1b)
(k 6 9 0x2e4f5919e62d422d26b989a5c988817a8bf89a8c0735090f135f9233cd3ebb1ea988f517666cc53f1b))))))
(br 89
(br 164
(br 91
(k 7 11 0x58a9452a0e0a2b5e28b0a1276262858615af10ad85b550e1746aa1d723c59a1534753b131cc5163a6aa1ccd10e4ac9f8287d79ae69653d2f09d85a9e979f443c242624b4fa5d1928750b0c414ba43ae45cb366697)
(br 126
(br 103
(k 5 9 0xb9294424a52e67733186899730515e2bcbb528af20abb5cbec6189d276955cbc4c9)
(k 7 11 0x14a465055c89766ccc8f91511966ca50599abc5d8fb578af47592284c905cc7c7f9fa5c4a97250abdaa10e5ca5c4391d355727f49cec2ec37b248711d2ee26829aa21d3eb94b8f1324789935912e78993130b908ea199c155f0b10b0f15093a47573133349da529510e648c9379058f895334508e3054fccd2e2327da548988a9e266d8e763244f9924799a855ec3))
(br 133
(br 87
(k 7 9 0x4bc286b289d5c6a89244cea44d433f0b93085c9d499609052ae732e4d550c54456b24c52d89a0af115941506495190df0544d0256456943452e42ee5a8cb550e41482c645c9aa184ea1ccb935543151c882a0cb5132c90a5408829f5322e4814a9bcab33)
(k 7 11 0x14a43a8c2e542bb2664152d4c8f1649154b5453c41967e4b68a6ac750e27496b55ea4b496a1c0fe7d5da669304acfd0e9f5c84a88750c540eb1321c95969c44a812d425c9926f899554e4c9978f1274b982ccd8697))
(br 140
(k 7 12 0x64a8c2d4c9438a152aec212a51e2b933546142cd142b95da7c84909102a55190914225b134aae4968a184a9576cf06aa1e1221c9310e9f5c84a676a11429f6693b28f1313e27e1266ccd86970952944aae4c225f131aa0973254b6acec8f330f34a96a255ab094087313b3a93eb91873308999d02294a30911d679864ce5e79cb489866cee66335138ab554227c40b544e88966b0de2af)
(k 6 9 0x79cbd1d0d52c59a52c43962bb5c89f3555f23172588a167c4c8e89f10a5ab3cb10955d95ed591c2479972578a7a7cb913e6aabe462c626f1)))))
(br 159
(br 91
(k 7 10 0x2e41650ea116243b2448972f105cac4cd5289130c4eb34b9122ad78a2c5c919618d62447d2b4174fe1f4c327a7417522f106924e3a1fcba79ae62623aa13c42ab5d8e90956b546aae50e1c438c6479bc488a524a63204521995e2911aa244719692578ae59a97)
(br 140
(br 79
(k 6 10 0x33485d3c4b85d94a3aae65a3350b338bb0cd99a5daa870cd4a84acf4cd3392f42e5a204a3a5e956aabc2167a4b4d5071969aa974a84a942af25d9ac3)
(br 87
(k 6 9 0x615295a2054252ca125c30a0d2ad508164881284956acbc40887236409bd4a33450a1c20d0e956ac2c574f125d2f1424eb34b212f134bd022524e5032d0cd41b552ac3)
(k 7 13 0x24516930d5978cd1631b176d59da1cc30216be3ac4c474bab9498b91731d4bc5cc2c475099785314d5563e5d93c5d91c299fe7612acd85b550e4cc2d4d538cbc10e715a93a274eb1306f5089d354e2cd0ea1294899271968cd20cc96aa558697)))
(br 126
(k 7 10 0xa14894a5c99b4f1f678abc2e52e1aa972525c9aafb1aac91aaf143cec458f12548a99a78a855e4cc4e8f1508f15cc4c78942cd1297da552ec3146454cd19aa13248999a21d2af15784c4b961a54172f161993131f678b34284ad7891d6a9395ca1d2f0b)
(k 7 12 0x32489aa6326771b25221c57a26f392bc41465dae4f5968b950992335e24552d14a4c65a0a13790ecd9bad498881355eac91594bccd88850ae62afb0b9968cd10e4ca5662f157878c551d0f18aa3aad0cd254878a881454953565ab919a334956186d2d443a557215a5a90b13334957882863a4b62a872543a91d0e250c550ecd6acc42e5312276196bd52f0b))))
(k 6 11 0xc914b1732d3c51b89a4c9f14628e761772d46c25572b589b3c3c4bb20b334bc2c618649bc13a7f24482ae6269330d2e1054bb0d3efd0af9627f3241fe2639987058d8cd44c66ccd2eb7)))
(br 74
(br 103
(k 7 10 0x7f89aecf11871b1e27a8bb9d88daee2661d442fcb945864ab40ea8abc662bf518d517eb93c42fcc989d546488da2ac978cc5769b088a8249505a9a7482c6cf1518a1142b93551b5d8c93c4bb2fc911f4788fa989151072550ae4ff27)
(br 95
(br 97
(k 6 9 0x2bea71fa2c4829647599a2c49d922531f4c56a16449e2240c7c938c3315c90b13e0e7313abf5429703ca74b93182853a634a59247c5ccc42ba84eaa3)
(br 92
(k 7 10 0x2172712342ec69da4e4ec9c87fa0c9eda591624551a44dfa293138589f93a8442d2e22d6226d274fc7c968975095f1770b0753fc9c939fa85984f1059a8a16939faa1498939fc9da9a85aed621faa30673aa6c85c9d3f31)
(k 7 11 0x7b24e51845ac4b264823ac4a15da4c4b8935d84cbc5470b1fa93893cece70914699896aa2935d8bb0b28f8fa274d592c2c9f93893cee122ecfd455332744f885aed924bc455770b4cbc44b891a7d0b5db56629b1e26a8d585831a6ca9c9d3ecd)))
(br 79
(k 7 10 0x1ea3fac4469e282878b363e12f6350ae41fcad13178ae6362468d324f15546482665b2378cc5769b1922c492ae5e23d48fae60a1629d14282ae4455055cbc616284ad2e5e7272524e9276a8fd2628d5c88d3248fc1546c3)
(k 7 12 0x50a3eb93245db5426e5e7b12d1e296cc5aa355765a9312851f2460dea147e5ad55cc2c4d91f294d59396a26c8fa3572f325e324b92d4859faa19f92935449d3a94ad4969274b60ab98fb0c799925d8c9618378ff1319309334c30ff272c8d530c6aa3449ad49d92946ea2c919226d262eccd4c9e6f1988a53348499a7f3f52711b4fdfa93b0d4248c4bbcc0dec9519274bb0e3ea7))))
(br 147
(k 7 11 0x33479d149d354b911b3568254cf3a58bb1fd623cc79cdd9aa116228ea62c4a38d8b16ab24508a1928ad4953a30daa25a50b3572bf0cd2857e1fc3cbcca1588799e55a4b4a6c54af99e798b1334b250c9572f102c53a2a711505022c5e27d9284eaa6c11821647d4ed05ea1871b09761bc5425153911a4ed044443fd04b225d027d282a107d46e829ec7d7305)
(br 97
(k 7 10 0x14a5c9430514241572bf17e3f542cd096ae4a15f9e33f0b93c4f2284a0ae57e2859a3cc5cafc969e250b341651f5c8fd42d430599a5c2e5e213733a859a0b2b9284165723f5426782c6c46d0b44866a045fa74f13e8bf0fa3abc48fc1572a3)
(br 77
(k 7 10 0x78ac49b8a12e5e2cd1ea5cc145c878cc4b9a9afc649e2454c93c5623c59a2c4a119ab93d60b1b1e22367d649425f8931e25cc2e6633484a844754542542812627ab547aa122fe6249542b90b906d92a859a98bc646bb)
(k 7 10 0x1e25ca8cbb46c8d92c414938dadc8d8b9424cd998ad1e27d20ab951bf48297e66850ac45cc14cd3f8669730b0b93c97e66a0ab74b8892b4a0a5a78a3eb90b98297e789f54617e669fa8b0c92fcfa5c8cd46c85ae542bb1ea569fa2fd0519b6120ab93c616a317e3c55a5c882a4d6e2745860ab926241572f185a5cbf63))))))))))))
(br 125
(br 99
(br 147
(br 79
(br 82
(k 6 10 0x27479cb4c1055818859ad46232859ede62ce82a42f52242ca42ad319e48185b17c6b519151ade6244c1344c68d22a8c925829190a653c15e651ca78b9213d43e9053ab4498a4a90ab616d3)
(br 92
(k 7 11 0x25315292928951e43c65aa3a6c2c928b12bcc18abcc8a8833d83ca8cc650c31a8e2e49515465e74b21a5362a10640cf62b4c6790c68d8b84b889304f2a3858bb42c78c55e759115318a30da6086d8a98c7b8b860d348b8c6304eaa38584394c630ea999ee46bf12d2752e4b4af274f65042fe829d14168a358305)
(br 122
(k 7 8 0x3cc89131909214155e1b4975fa743d87b506ce24b1722af390ab41e4833e8a098cf342a2a14d85ccd032c653666f33dac41472d8590d0f279c5e7a14669c2d175f8f345e420e24093934a74859e6a3a2e5fa160ac1)
(k 7 9 0x4bb444492a22425cd69568aac9e925434d151b041ecd34aa1a0f669a5632b113d3e86994c20d63194a88ca4b210f246b051222e85a2a89305a2504f14841a461418f33c90b485a67b075494f246b055aaf))))
(br 121
(br 87
(k 7 10 0x609633d4845296214a79234b13da9d0504aa42ad4c8d31a54a1e29515b2141498b351a485494c4a6a6292a54b911aa0a9af558c544547aa4a9d242134fd36a556214e8152d050a73dc84243259987b53ac54b190875699a8285354b21928b92241dd629512b21a489522443ab44fceecd0fa264a54488756c86630b)
(k 6 8 0x7aa0a8a8a58caac5c885a94975d91542d573f08ab555a4f43060af51157a9a2cd558f51eb1941460a7f15589fc4154a3d47ac5d1920a8c93f7a9ec9f949968d14853aa50771952a7a89596c55628f))
(br 85
(k 7 12 0xd1182f510585a9442dea68b34688fe1fe0a1c4f51a27f6686892acd5fd1c262b14a9313453a08d589fcaf7a811ad125683312327b05f2bda2256332312a4ca8f1566a0c8690b7a94142da2225254348ba1a85b46b21a28d5048c9ea1ed2ab122e86b567a0e23fbd48ab443fabe9181c6465f2467f9fa2f1966a444cd153057e2329992581c7c50486b567a305627f48860c0d4aad)
(br 133
(k 6 9 0x20a6697e68abc182a32f868c151e34d5ea50d1578f558a442fd3205f51a1d6252aec519233f891a1d7e14a3d8a528d0f590e6494f61ec8752c855ead)
(k 7 12 0x4fd1558a0c494855893f2be2a22ab186a4417e7b8684690651abe2aad14e5f89110d5f91529642ad578ad2943f57610a52932bb9f8feb127256abcbf43c8c588a53543186098c7b41ac51e5f8af294d515e4351948ac6722fc468f6af56843afd7717)))))
(br 102
(br 121
(k 6 9 0x2c56652c850b12168c443f52a5c83dd0cfd688ab2bd353f62a0972ac4c912af98c543b9122ada32185cfc2350b17e7e1628d478479568d3f69e2c47ac2c329214c5127aa355f17)
(br 139
(k 7 13 0xf51154d556d12168190b8acc43d5623892d858d1262f546a3291172051c557e8d9884a93aab1568d6884682067a98a3512262898c88d68a942052a2548d68aacce1a30b1a28d11e98a9f1948ce44c94a23cbf39891ac4a526451a369e1673f0b31a28cc8cdf4f058995668f2fd0ebb)
(br 133
(k 7 11 0x2acb31fc4c5127a91548da2af25a2fcb915ed11662cd4a34468a5556679c868aac79166464b1b455628ab358d0f2d48c7c4393a51857c64d152846b4468a555622ad13d421e3e14ab3272aaa8e2b313a81ea6f5ca8c43acc22a710de958c83292aaacb4256eb19455a2ab4885894a345326f0a5598f5262d10ee57cd5328e31951a1d773f)
(br 85
(k 7 10 0x46d1522a0e29d2548d8ccfc4a8b18cc7c3f8928e20bf33b1c667e3442229aa34b1b1c663e910b7d8e32234a7c6636234455a27f1a2fd9b87ea549a9fad11aa339222c4919d88319e47198fce4346228d87a9a27f0fd68cfe2a17e951fad18f84fd1a7112a4fd3a830e23f9632f9152c71b1632d8fa463347)
(k 7 10 0x59a7f1127f154644566a354b17e84d522b116658b56331f15e538952e4fe2e4d18885fcee323f45894a53d7c295674f2bc3467a496a29a8a57e848ac4539225da96333f3781c5a2bb1127e8912ee32a508acfd464e8b94893f09968a334f5dac50f23)))))
(br 122
(br 139
(br 121
(k 5 8 0xa54f54b21653d4b8cac44c6164693158c54388a1a96320bb4f91e8717d1a2b62b4c28aa355f21)
(k 7 13 0x25d2146d1520a26ab946c0c456b245562235035f8a19e420e765866220e7f19106538ae8d9093542c948579847325e424a5354c6068aa3425e7f19b8ab44192e08358a3cbf39846a163609f589435fc2e2a4d42c6628d81d1c4fcbf43836ae53e27c96a2a73096a35f21bd6687589314849fa5b1942c46a7d4abb))
(k 7 10 0x11511558c642a6d38aa3254e369f162242a569bcc2b4bb4389f5f89d90e852ed624ccaf27679837ced4659c186635943a9448a624ecaca9a879988d4b53179ac62b0b10d414485a7154f8306bf032430d2720a543d7e071b13e57c5556305e62bc7cccc1768f27caf58c561737))
(br 92
(br 79
(br 167
(k 7 12 0x51c7d1b4cc8da228aa0b03111454ea3f4c146d1522a60a0c5382d4c8a888a327ea54a5119aac550e454ea40c9aa331582c8c4ce228aa32f307596a0a296324d45452e40cf69529458c54969159cc15fa0d7033cc8aa0d1b17)
(k 7 12 0x11b1fb1f45c8f87911268a362e3444ba2aad23442cf6449d468a96b287115858fd42e3e12f2d1e62ea326a304a59b88d68c14858758a85f28681a1e2e206878fafc8f9198b881915a99e7371fa8cc7e964d488a167e846a1e2a8926647dfa10e8d8a9e2ad2368fa2ed1ac88ac2c319294d60640d0f1f22a22a8d81c5d7f31))
(br 88
(k 7 13 0x11526a8c8ad7ec7c379358f97e09d256331f22b3f13f8ca440fdb3cfcde454fe5fab6761bc4a9554895a4557687a7c8c4fcde4fcc647c8acfd0e4549fc6451ab6770b1159d9034569e29e8ca54a7a76722733549446c552214a8714a2362a8b5688f2fc8a94a1e55143d3d77171158b891a6311494418ca53d3146c567ef3)
(k 6 10 0x1154452317656c5c8abcc4394653e0a25ca312a519bc875694f5d90529eacc5de6fd021e7ead9d8bb8b9e7190a30b095b15aca1e7e2b63e3cd1f0b)))
(br 87
(br 139
(k 7 11 0x69a2469b4446895698d38acc4464d314a988529868a8d909fa121a28d398a362aad09539946a283ab447d2b495988ad0654f502a512ad11a2b17e852ab50d14b1921a147233055b45056a8d4a8a839a95154acc51a11532b44b10b13d8a73790ea51124e9215692268d142362a2352a146891f437a5485a1c4492a56a354b3169ce442cd39292156885a5412a5698473468a769c8458a1669c5662f3)
(br 143
(k 7 10 0x44a8c95264909214cab4af0b1392b51a2c6322c5fa3c48acd5193f646095399662b26551ce4399e2ad85a1c4e92a42c8d9e35f48846a243ab447e91a1ce16959caac4a87ea328aa0c4a932d3a99199192134e161a6a50d3a9a4634e16891fa69b447e9216993d918a385ab68a9f)
(br 155
(k 6 9 0xb127256a34fd0fe22a911fa8aab67687043963319c95b0b2628a886d75154888d42c484b1689214490b2352b319caac4850591a160fd8ad4c90c8cd342e629f)
(k 7 11 0x8ca2b332724648cc5666ab23215b1934e2b3b0f186a2aa89159a9fa29448ac6323c515a2c8c254fe15ad399856a1c98a5434e62b18abcc4a8c278919344ad8aa8a15a2fc890ea43ab66315ac8952949ca2a69a7c1e28aa2662f328a1e29922a8798ab6430b))))
(br 157
(k 7 11 0x11934c85a324643055afd34e9e6f1fa90a2a465153f4224d1859fa19e33398ba3c1e656c5456c5da61419299492a62892b5fa12198a2428e2a90b4498a42ad858255572109c9bd2aa5a44185712c4d1ba97553642ad8ccfc2166992a651a68934490c667214d5d62b19488ab121559fa859a6570c6858b17ea1c1cd0e2ac3cac5fa1e48ba54d14863228c58a427b698fd5b1f)
(k 7 11 0x439e69f4fd1715d10ef9569a252cbb8d87987356c862f5f0f33789515ab14fa7e27c255562a75f4fab63efd1119b91153e3e10f1110f15a384aa44255629f14f3793ead8b93f45453c5de6d328eaf9215589ca362fa42ab1aa58a7e3e444b117634e7279c862f1911e4fa2e8f91722b3f25b1fac8478f32ecbe3ccbb4e48aab50f3f13e1cc9fa1cd356c7e430b)))))))
(br 103
(br 126
(br 104
(k 7 12 0x48accab12e24c5456733aac974889fcdc4ba750ead04e92a48c0c2452a9755b0c45d7e276262771913a4b97627456a5e23453284fc6c4b977139a821cf22ec8b5fa7c8990ead8a84ba7c8d8283d986911133d89761a74228f63487946ab41874b4cd2e1e74f5da7d2ab913e44d0513782a7d72488871e47527c91568974e91b4544bc4ca98916193f1f2228d89f1a62a0e6ad2ee27372a64fc5d2aaf)
(br 139
(k 6 11 0x12e9515a2b60625aa55dc4c828bb8995a444914aabc5693e25caf0bb2bea2889234f4a8418974f97657d844f92e57d3e0a14f81a7cbb5f8ad0954692540aee26b9)
(br 129
(k 7 10 0x56a1c56976951665d89114e9d648ab2ee8e24a9892b414d4445314ad1d5b1314a2964a27c3c93d32a452ac30bf2631144d2e15b134a498aab1148d0e2fc2453a4f95a871120d645a7d7e2555a978f898a5427e9f052624c52f130914e93e2629556a1e8eb9)
(k 6 9 0x30c245313c62a4c4f18dae45390e45856a928712264a9d5e236122ad5dc4c10f4f5dae48985ca54ad9aabe6e2e4c322a78abc428fe2e516173153c55e870fe0872e5231557c4e7eb3))))
(br 140
(br 139
(k 6 8 0x294b9056c4d4a2b5ea44d72970b9a79217a82cd722852252cb626bb1135d84e91ac99084ec84558de9523672af)
(br 163
(k 6 10 0x25cbb99bd4c30879982462a185153f8730ce919ac4e3612b313d44a93f3550f135dacc22e6697a766182d4ad2fec2416a3337ac34266bf4bc99a374f4ed7246d861114bccc3b9152bf353fc6e26d1)
(br 171
(k 7 11 0x3448d972b3056992af296428692f14b219fcec5285d95a79abcc34a92f25eaf86886cbc5a94b211aa97867a7843a2caf8f8af53a55661d4952944a94b3915ead68cc42b4bb908489e664a2c2465a13af390a1aaf25e5ef5)
(k 7 11 0x1a2f10b98f8d14355f3316686c6c13ec329678acd5e325173f0d115a79c86962bca51a2b921af599921296d18f899cc4568ad90a944cd235fa5eb9056cbe6691bd414b39689313d53ec31a3139fa5c529863ccb357a3e4bd138d913091325ea8b1237aa2661a5c64a1a4e4c959abe7ea7))))
(br 70
(br 139
(k 7 11 0x40cbb4ec12a5fce52e8d88ad3d762734920b4f09cc557f3181ae44b852c852d286735d855d442e53e6497c5455a7381bd419491485761453d6a329095a8cc5210bb5c9233581c4c41a8648490a7c955689ac8d1322a3d4ad90d0d761cc56c84486871564898a5672af)
(br 129
(br 137
(k 7 10 0x1311724389729d233514e4bc7c5c89729d5a6489721d772f0ab99a624c4bb478438bb2accf29af87a9925d8d110e7a9dc9556ca42b4ee6892b31a88bb2b4a130c5d95156bd44b8b0a84ceb917256a466b47)
(k 7 10 0x4d62abf23e4e69f053390d4551f4b89ac3486a62a7c6ca393151e6b15098afe6b1f43ae41a2a8a1e7e4d64621d478aa42f50872fe7e2544e89555ce4ea4552214f2946d1514e4bcbc2561a8ad1c4bc7d3ec3))
(br 134
(k 7 9 0x91ae44855b1313ec31728b15a12eb52b5ea3d48aa72bf17e898ad9aa5d733308791a2a4dc73246877a92128f1512343cfe26bb1511dc875d8ab27c43ab57219c9f61c6c4f64615aa29eb23908c92ee2646c5d9929c95a6f1e3359b9611ea4855a9c96478cd65eaf)
(k 7 11 0x236b914a16b3313eaf15ebb7ac845c8b999890bd57630e36d118627e8717657d3cad1764bafd7225457ab42ecaf9bbd6423d5f315236648af7982b4a52bdea8d8f5295e7375d84fd3356a5c1cd5aaf2663567e97aec5d94214e630bb9895e7756c6df246c14b2156a5c8da4250aeda313))))
(br 63
(br 154
(k 7 12 0x186275eb2143416150848a62956895350d5aaf12a6a93e688d127d5ab99bc544e92345572485eaa3c0c34459cc66e13f371aa875c82e53f3751d871b0bb2b4c3244b99f84555b3f0d591a5ebbb391b3cc286af8a92f22ad512657922f98dab4242ad2d4a14a8b9122ad285662544c926ad285a2172b36aaee6e2862b4ce15af9285ab0318630cd55c861accd115af948c6e8f13)
(br 168
(k 7 11 0x2ed2f7ac844a9f230e431102ed5e61c866f0d12f5d8bb6893f3cc254699baee43130b32e4a0a5e12a5a90aad7cc4c488793453ec39b8c324a68a1a132ad7cc4e8f1b0f530e52918bb2b4f530c5d95a2ecad92a22b9978f5ab813a87222955cb0c344f52ec438ee21c994aab65215a9998c4e8f03)
(k 7 9 0x44cc32223d6528991391a1c44d7621e072f55c7aa26043a843bab5f3138d8873d455c4e07470344f956c4c5593ec38d8f5090a555a50879285a3135d89513ef52b44f9217a95b0d10644cb2a589521b455f37)))
(br 56
(br 154
(k 7 10 0xb50f939ab46496a56c0c5a95a9712a3556a4bcd53e55abb236356068a855636ad345f29120609164c0d56435130f989a4303568c92b576f522a8b92f3549f8d85fa849f5d90520b4713a509561e5054fc5c3c9475095a878190d1a24fc543989f2069e23ed543a27034bae441642113a399e360b94ba7c910972753ebf12e48b54a39225c9134e99e06c3)
(k 7 12 0x2d468ae4869a2c316a5590d34449956f956972619cc4551b27468c35175ca2c64842a1d5a0ceab488ad0254e7310cf298baadea0f650a3c48aac87067a39058ba7d730314214745e2abf4f890c343e55a28e9b9e53f150c94fc5dea21c3e52211b5465290994b54a8671dd26ad28626bb))
(k 7 10 0x454bb0ad3549f43c6c439318bc0c8a85693f375d88299c6aa1e3621d4781d8c5c8ad5d890d5d4745e06f50913e42b52315a38c90f959a444994e2bef948ab4e62d4ad04899e8eab087568ad48a9e0713147338a711333d1e06c3))))))
(br 95
(br 139
(br 100
(k 6 9 0x42a1ca31fabb0c12ed262ed0f27063538a29574ecc50f0308b589828584f962bb28c24ce6c1939312a218d173526260c9c8aa628d81bd44782ad03272a8b17e93111640d14f511639c551aaf)
(br 93
(k 7 11 0x1bc7e8da2b52e60a4c354da485f2194712b52e8708746a16205a624f0d58abc608652556a3055a4f8d112681a3c344c193c35323e4578e75324f0d58897262992c5aaf51422053210299a2853a5425662996ab344b91511621d2a6d589271626891715071a4a5c3e94256b05261e422a711ad1a3ed244551ac109e284b18a9b53eb9)
(k 7 10 0x17266a8c899469734c25ca36a8a355c9c1ab315189d13b0322c182818588142daaa35c90b1a2d32a67c91a20616ab57ce48a92e518a39389d13a8d8189321c49a5c53e962e34b0f33593a8c9883ca5c6d9a84bdb5159cc0d729f09724cee24d1625c4bc0d0e25ca5a7f1514639c9c439313587353c0dea25c4993ea30c125d3f031fa40ebe8b5c88b42d2734d5ead)))
(br 147
(br 79
(k 7 11 0x42b2425e6a484d1429a69912ead14640c85b4e6234cda2652e9d2c44290b4153a55840a748586b044e89d4554612553a74da1aa1f47578a852ec31768c8c1828a69f4758a8892eca6a5c4b93b050ce368f23c69b159a8971824b9641a28d4bcd61a25cc11831f48e06b9)
(br 129
(k 6 9 0x44ab41630d3692ebb09d36b2458c8ca09122e58221cb933646ab15f4e8b92d491a74ea0338fe9d92a24988a7869b592c3)
(br 104
(k 6 7 0x3190e9d10b4e92a48cc146aac284af6190d15f0b18639d1d56750b1439290f558c349f95f3193f58ae526bb)
(br 134
(k 7 12 0xc92eca713c536171525c619a630d2e21d0b8a86497721546476728e30d2e24cc32ac988c9909e258a1cda14258a1c9734cf73f192177674ba46192f50c67d12655964b96085cb0c619e27502ca9d8630d5e51b242c50ebb9fa043d860b2497aed262ed0e34c699ec69a1c56976535398586495aa3274c197a4c4e982ab7a87b0ad4690f2342c64aad5e0f7392c45894657b258677)
(k 4 5 0x78956ad2ec0e6ab4a586c9)))))
(br 143
(k 7 10 0x146cd142c31a6d11a242c19da2ab66851aac21d57035c825d3b0361ce4579162ac43ae60642c81a1caf7cab440d0e3e42754f036188722af957b245188b10548dfa9781853a74a30d550843cfc795c9034ea5d869f)
(br 129
(k 6 9 0x539729f0b12e53e48d310a2f50ff13568ad2c4d333427cda4bae5760f946c4d928713a4f83f9354ea9d92c3)
(k 7 11 0x4347a99a9921c4bb0c88a322bda226669986af86ce41a6f112e3c516b90d390bd43b92eaf86857bc5f2ad049a5d7244449c644bc2d9a1bc42c7c9c52e938984fe2698c346990d2e562d11a666838a1669cfe26f943aec21cf5182af3c61a4351942c57b0e42c91332ed0e4344d69f1942c4d667054b843c648cccca305cc650b99a5c43b4dea119a5a5d869f)))))
(br 87
(br 139
(br 105
(br 121
(k 5 7 0x2b449e4a8c885a3f2198a7498853a948acc652950a1466522968a81)
(br 100
(k 6 9 0x2648d2043e5154c51a2427d20532489bc4bd124650d3685dcbd6649450c55f28711226292a253a24f25167053e8b326290c555a9f)
(br 156
(k 7 12 0xad07d2b4aa4a8ea454cad11460ca48c95190de3ecc50e46502234f942c989bd2a28a7b28c952168768a9415c2267a68a32815290d15d5a217274c53a9f2624650220a7d4f837a944b4b598be52a08141a944fa55a2b1)
(k 7 9 0x3dc848ab44951a24aa9496a6e93a622b53149e1614222b4b6889d56d163e9f04c4de1950ed14c88a9f4132249b50e955893124298a54ad52843b44508d14aa7c8a9f225662b1262284959ea3256a96e2bb))))
(br 70
(br 121
(k 6 9 0xad28a989157aca47aae4608a13d5564e94b5ca7c3f59a509355c858a963213f2ed85ea8112d88a2a22290cfe26217494648cae452d494b8a152ca64e252a9c85ea24eab84ca22cd8aaacb94a66295)
(br 156
(k 6 9 0xcd254b10952c66217658a562b430bb439194c4b95896d4c4f94552a8314549c29e4331438b95893d4659a0ab9096253c9cab94f314ac8c56919225020aead4f885a95233e430c548fcc52aa3)
(k 7 12 0x20d131cc184fd4563e5394b3f51b147152ba2c8da2230a5493a2a49ca649c6145506185270af1551a7c4a83d53158a0c218b141c8c528a5909fb133783e467131cc52a0d0e2e4534f89096298a54b91164c52aad46450e4298ac225532254f95893ef5c6aec434a1899279191249e622b56a4c4890ee4093ec13e68a4c4f90814fc9dea43498ab458bd62ac9)))
(br 126
(k 7 11 0x12910234aa625616bb0954893d3344a99b5342d033910e206264a8812859af31125c99a1230b4a895335a21254d617133342ba169579aac4188714a6f5d8a12e48ca55e6b10bb4aa2a8284eb44ad27af34e468942bba29231628326a58a8caca7a58bce4e9f091304b13e939244c14489f5095ac9)
(br 42
(br 147
(k 7 10 0xf6a506d2c4a543aec5290b558bb58ce44890d4644c94ef512585a2502c90bb9189aa24438a5304ee2f9e42255ac95186b42d069f064a264a5c90b29dea2c458a963213185aac94a94b14a82e4f30b2ed3ef3)
(k 7 11 0xb794ea52c6763449598ce458a96f31622054abb0c93cede3247abce96274b1294ab14a4acc67266c8428dea46458bd4cd7993b4c6722c42cda2992957615aa3089649cc9fce479b3642272345619699223cb979cfc264b15d873132589944a946ab9c9e664d5e2b0b))
(k 6 10 0xa31cc9733489aec254bb335eaf31924c519798a52557721096a43575d99211f3179c543b92a8682054a6699498a5632568a312d52a2b311324ab35a3391462b4c98984a973494c498bd5e727)))))
(br 147
(br 104
(k 7 11 0x15a772949c976568830a5519a73f9d8a5176b1918ad2725dac49ca9616872161b436bf5622aa9abf455535acc2d225044aac43a99a19e430b9caac608b17e8528ff4d22ac11133abf522244a2a6a9d2c48c906952944aa5e669d672c311260a5e3f48920ac1295861d4a52328aa0afd18243444cd522525054862a559182f9e4ab14ac315678ab24d60a838589717c3c51252c2da69f)
(br 79
(k 7 11 0x12330c2e4f1acc2c7a9122c5415c943050799fb3150844bf57256c542acf14a889508f15683cd1256a74ab92852a24f5828f30f348d2aab3c6323d4254ad79bc4ab8ac84284c1618a334c60b0e5e15a5514d97964254a1a695b352c64625ef52b6170d)
(k 7 11 0x2acc306755c650b216bb27691a16ad1293c62a264b10aa85aac9e14dafc2d2922af13b8f1292789571542e7ef30f655986216f546430d2e30d83392461ea7d60b249e21c4bcf6619573d0ab5ac643da4685bd67e4ed231ea56c2c58939468f585aac46522232979cb0d2a113469ec1628d3dc8c1ee2651a0a0fa3db24ad4c88758c2c9c8b142d92ab091589822c4c19c8912728d64b0cef0d)))
(br 104
(k 7 10 0x10b2164aaacc31a6972328598687059a1e16216955599c6187ea16ab33861bf4d34b8599871942c858b361bf50e911a68590b4c90b43ab44e4f1455fa4550b13d4164660966fd34e6e12a82bf497b4d2e9f)
(br 124
(k 5 8 0x4fa2421d164fab4788829e9422351213f1b56cd4509394a921139988cdaabc512139aabc55b0b)
(br 89
(k 7 10 0x12a48b0c2862a9f0c35385292a56a1c61992a72ac6427d2e3c50e3c47999256c86af0b1e64e6161ed0b1e287649051e2649153c5428703acc52a82a5d3e10ea49f48c9229512e58d1b1cd0ea161bf44dc242ad2ba649bb261619c2e92a82a5d3ed3)
(k 7 9 0x42d1910b46556670f1a4a629e9538cbcc8594aad1191199dab50e27a56a351979a2c2851b2e62a2361548db1a25e23c5159b9052547ea848cae4ad15ad34b88d23206756d15a69726a4d58669cde429f))))))
(br 83
(br 143
(br 86
(k 5 8 0x4388abc56240c4ea2455a452a46c2ae06122ab8dcd5f3130970791ce2ed34a91640cd349d3ea5)
(k 7 14 0x40d86fd162d31867990313581b0d92a104fc9c7993ed31a6c93e8b33e4619f3631a69f3cc61a4ec95089f1a640cf9618ab13ed359a4469bcc93b252a06d296067c98234c872ad660fd36c0d86913cc8b8d378a4e61b24cb3d20615691048c0e6a7ea4e69b262623681bf5271e64fb4d4a2cd9a1159f8c98d89d334c981cd44fa072761a241a6b327e485a73b49d4a2cc9f61855878a1cc3236ab48acd9b19))
(br 122
(k 7 10 0x19a5dc6d03192355773f04fc8e3627c97b260617681b267e7112e4553f3254610a6699ca38d89ab24ad81840e7e8727f135da34799762b4f32ee431915a5d820546b1648518a349982c912ef3978bb12ac913a40bcd1e16260c0c79aed3f27)
(br 102
(k 5 6 0x9fa4f3d24f1927a8ca442944a8e2d59e838b5632bb)
(br 137
(k 7 10 0x469fabb34c3ccc993a063e4c11926a91b3d465768f1195d834d514a982c92625d92e60bce4e04ec9545989f228ad337b26072f1566a919588819bc7c9aa4f56835632a50815284b6aa1d76355211fa929ab272ec274ab92c0d933f)
(k 7 12 0x4a95a8c95634e1ab108917e7ad51aa58a3c3ce4a2b61a8ccbc8c9193691260a7c3b9125684495b1bafa321e4731b47d25489464ad69856856a2e333f12256b4e7623240cd35d8d35688ca05e72f12279a3c163032d83ccc68ca85761627d11b354c62da8489464ad69a7e4ea5)))))
(br 122
(k 7 11 0x23572870d51e6b946a3285a5c85a428aa8c4650ba7a421aa5cd3c6aa2a90a1e7ebb1760914d5928515964c5421cf21b592bb38845947150b93695f52aed1b1b20a648be2ed474148a86d17e6ac9388ad2e46a9055caed1b031262e4b127a82a42c1818ad3048324c8291b031824bd72f34b882a6a274c1295637116260b25462e46a97297098a45aaa53057727)
(br 92
(k 7 12 0x8b085c550ea31a2bb22a5dc6c9a91b03206345762070528c8192e51a244b946d12f88b28c9fa5c819463f48d4ba24459461c52ead14b5188d5db450f4503cbf446a0a678193f46c858e2ab096a24c12792d8aa0c3f50b8a9e54652ca8c0d2e42c4b942fd25b191228aa35774f20a5650533889182232a5b6a2a831222b62a795194b48ca58952b66aa340ca5bcd2e123190f34bb457727)
(k 7 10 0x8ac6d032ec8dd7d0b1465dc643552a236b12f8a32c458a7458b569e3548d9aab12ed0ed31124b8da24aa3608d51aa6d21ac15d83c99325254519a664c344ac65620d3509a31b142d50ad3c8ad51b04989a64b4d32631b122465a6d54a92946d42bb1a234e36232d36aac54b27))))))))
(br 121
(br 99
(br 122
(br 130
(k 7 13 0x2e44856e8c89f23e16a530413a975c88558811f6f4090958a43191094b5625255f0b34d4a2e4a52c56660cbc2147d255624b8b112540d44d11a369102589a34d5282e4834f9642969e274a54f9ad8327)
(k 7 11 0x52adc978b70b748902b366c2c8b9210715892acd938334ff093044c62e90cde062c498b34554a0cc59b270fe27d0e3364f3785aac938838b857c5d279086aab4b92965e454ab22a2128aab447ae52f2f85c642bc60cf5219382188f538439f432943969ad82a507d2bc3cc9d3e4654aad9784fc840b49ae3aa59ea4327035a9d4a0de318d6a70fa9f56cbe064fc9395a57a5424e9f568a514a8f57cbe16d3))
(br 140
(br 132
(k 7 10 0x162950974ec14d514f21d3e25d1ea50815286aabc9d12e3990e57a964215aa558c5c45d4a29ad5296422c41c69a9d29aa582c9c4e95a588ad2c5aa23cb30ad23a5c44921194954789558891116b156b4d4b2f)
(k 7 11 0x2ac32ac47eab42564e9125e254fd4164e22a98a55622629f3555aaf1fa90869ac63a988d34f5211fb1d8b8b1c8422a4b9a68f90cec47a2a6888aa9a8f2ce43059789d1e4d31a62b4f29f1122352a53abc4f8819e8af58bf44092a6892f27cd612f512743992aaf34d1f0593a942562e27c4aabe4e1e28acbe164ac58a968ec5c4f8f24e95f277e88aa3cb31674f12e4a94a4e95e2bc9d47c9e0ab9))
(br 146
(br 130
(k 6 9 0x24e7d0d39784f95f1148423da6d193a9448d622cc9912f85a4ea568b345b9625293e978af274972964eb9)
(br 105
(k 7 10 0x9929e68ac4539274be3a8882b4d1a6c9c97cc61691053d3d3714f1cd4f2f0d60c72f27d4f27819314dc565210ad3cac53f2707d4f95b2f8586d127448f32126e2c67e11e8793b4622a522e48490ab6222624c64327121b9cbe16af)
(k 7 12 0x5c99a4c54afd12f3f4b752859c2d9b2d1273f67e09588a1727488b73f50b5284fc44fd42c4fc9f2627f9389b9fe067e859cde16d16690b44521216a51fa85a555eab127588af334b709109f26642af5684f926955c86d2559b27888669732f14ea8c9e06f1)))
(k 6 8 0x24e4be3b031276681ce42a56984fae5e30b047a352a2559a29e93aac9d96266a3458b4d4b1118269a5a23d219393b1834f49d7224eb92c4a52cd9b05))))
(br 103
(br 129
(br 122
(k 6 9 0x4bcd429d314f45c9ab674bc9ca196e5049ec24a1a472193ad497a4e4092f94b24918a1c85239782061253d434ead4c108184ae64f05)
(k 7 12 0xf118625d730512e2e4c90fd5cbc50e4756e9781a2875b972f109d5cc164f251e20a12dcb578a1e3a18305528a124e5647d3452f056192725c25dfb2316a4593a49d3e4d52511ab54b9270d2acbf52af10b327cce13afd4396e2764e1f44f8a527c95345fa5bd64958c19e9a3274bc15731f))
(br 104
(k 7 10 0x1734b1766188b47d275ca545089b2b4a15d9274b44de961724f938b99fbf52f1312709d898655cbf47e96f2d11393c652f111865c84652ec32dc26e8e9b8f18f9190a5acc7d2eb99984dbd496c4d7612d4ba94b70f250aec232794f9252ce959e52eb914e4a5422a6735284ba34a55cb064f05)
(br 89
(k 6 11 0x424fd20a415ea8c8c9091a05217ac1484c665e41482837a55e2fd8f87ec545a9933f28f4b89abc829057aa3208784c665e16a64cfc46643470b92b44250f195a99250cde26bb)
(br 144
(k 7 10 0x4152504e8c35a94b3784c649ba324dd6a0c15296a57cbc30d4a5dcde0af524a5685295a50c6612052a864f254645293af582a7c8f853542af09d2855f2593845a4eb524ebb2bdea1e327888b513a9694a24ef55a93f2755a9724eb392e29d1f59d6a50abc6a9234668e3564e3d52d14b3f9baee2695)
(k 6 10 0x61a2c232c38893f89a5c16a789730515a5cc452f270f18f80973aa865f19848609293c542af17650d5e4b8bb9b878abe3e3d52593ae60a0b993a5c3cc2460846a5c4e91b275cc16569f)))))
(br 139
(br 87
(br 140
(br 89
(k 5 7 0x64c4c12abb508813559227afd4bd5c90a222544ab56134b)
(br 74
(k 6 9 0xab2c4d514b49d56890fd9488334daa35499c2d56a50f54694729c2ae873352a3d1f058c2444dfb27529094ba848997625ca15393d99aae355a731)
(k 7 10 0x1113f4b2a528452a3c98962b90595291e98942d516256972485123552f0f54e9ab21988ad2e63e1565c9d4a5355429f0d34497248c5aa24439063b92752cd353a94b28f8b5093ad5568911a9728e538872c666a54791327a29626fd16a528b569c254281)))
(br 122
(k 6 10 0x1432cc23d1a5b82c33f89a3cb319b3185cb4156559383e8bba1c851b2304c922d52c4c65b91a4b489ace16c9)
(k 7 12 0x989fb2d26628b3d7ec8c449424855a4092d4552ad3040963457e8b7031a864f0b162fd96858bf5922744453a890d53cab4a11424b6629569c94495090b392bf49ed2d9216e970fd42c8d408fd59a245594a42c88a352e59a540d5aba4f691566acfe920815292a6abf67aa110b9f8d593cc65a49c49d2a8d24a157119ebf64713)))
(br 79
(br 105
(k 6 9 0x11910e5882c53a6ac951993a441ab191aaa15890e2c4d598890962689ab254664ea5050a95622b55615a58a95ab09)
(k 7 12 0xfd1ea8d03cc9572669eb032061fa9704bae64b0343a841c4f24254212e7953c3ca4a68942cd425fa11f9ea62a7ae4444d15cb34f5468ab05f15556792364f230873d45bc9d2e49ca112ef55dcb43d5722e4a14389eae42e6134b296871092755a5cc9d2e14b2d424528b94ba1c5284aae45ca95424bc9d7719))
(br 91
(k 7 11 0x34c34e631f16a64bd42c51e23ad38f8b93d464a324752f1f438970f54e84751ef55a88f64cfe268b0870508a196994ad25af59fc4d2e32606b308d669425d9134b889a5e322ec52a3a4fd1f23d1a979691d10e58a95a6d1)
(k 7 11 0x424f5232469fb131fa254a510e4ab56127a88f23223d1b2d192294d58cc24529aa47bf626bb246558a1688c92ec7a9098ca5e5e3d45d8f524a7aa54d14bcb45d848a54a54bc651f271928f8c929e47a35277ac0c2d34f0be39c7e064be4e2c42969e8fc0e3a204988952054ad51422854a4ad3e12d3))))
(br 91
(br 143
(br 104
(k 7 12 0x12d050cfe6e1134899b3f559fc172a582a2c93a6228287172989e452892a4682cd558791255c90b506620671fe7eab8ea1c98892a4556217314cb35e22e466acc428ce45a960b0304767ef14b62627f4146622504a0a3af1242a09e279818a516346ae46690327d727914a4cd728b0fa668c327d4b2d82a5c4850b0e6b108593c154ad3)
(br 129
(k 7 11 0x4fca5413c531137505122ad373c5423c572504a0856acc6d8ebc67a8709a9e4f1989375289d2d4c961c844864a5a9927882b4e6a569ac45284ea244ea858609759a74a08713f48ad868a8b5cc14504a0acd725a88911644966b98280cb3f36966b913a4fa25e2cd)
(k 7 9 0xd34944ba2a4dd4aad2330504bc2e5a48632172cd1114555f217885693a52c84b1698c31e24eabc44b3490a9457893cad2eb982a7c2b5e21e28730cb913a5c9e2284a09e2b932937122f156c4c216f1448494caf15cb352eb3)))
(br 104
(k 7 12 0xa12acd31424450547911173054fa5c23282a3ce627d2e27a90a0a8f69a9485a2644c1d42aa34f3110fea0c2d568c91342de211a52c450b9684fc2d1169cc414a66aacd3888d33d616284b9091334feab091559424bbc6273f)
(k 6 10 0x4494b3f142988cd4f67e4f49b9e298c8478b3505479b49f866cfc908b566a0a8f36bd42ecb950840d621e6429d69844a74b982856c45050cf037884eb4c52a43057a8b92c505486329f)))
(br 87
(br 143
(br 89
(k 6 8 0x8aa4278cd5191210def1ab8ad4652f0b066a7de2648a11aac91aaf1438f12846ab254e1d44aa04788e44a99a9ecd4438f14fcfd2efd)
(k 7 10 0x9749d2af112d4652e19a8ca5de234ca13c64f0b1824a88ab3494c9d4214260d5c4b983333c460c548a983275cc14a9a7e54c78cfd12334d327719528a692798d4c2351256cfd2e15a8ca5c698ad78c9d3e12aab09d56b4c49d3e4489f5693f11a974552af18884fc54950e64b99a13e8993c94a685293f4d93c660b21))
(k 6 9 0x3c50b14b05115a0931455e291c4c356461566ac8e262ae2a82bd498855c54a5a18a6d4d426ac64699e2828d33c42268705908ab1aa90b4d0b14390c15ea13a6ad0c82a2a6aa86329f))
(br 129
(k 7 12 0x1a24a95a58b4c15da6788c96092125490c95562ad629b1e2344ad698f148c52b4e7a116f1439233c438b4d631d0a59b8977884966249522ab15a97294f22ac5ad65214153a13e5f16291242828811cd62a569941252d30da6893f371a30560c9c263274e982345252866e12a793049d648a134492a7468b060ac3)
(k 6 9 0x20a7320a971193c62214a609e29782cac88a0a9f2221864f94ac18286194b1118652c152ed116282893c45054f88aa551113e2560aa5908b12425892152c4452c15a2d3)))))))
(br 129
(br 103
(br 122
(br 147
(br 130
(k 7 10 0x5049f5c921504975a8632dd4b630ab6494b510815a973092564295109fa1c84e29282cc844a8b93dc36729d146204504ea892155652895c8441d454107b86ce53a14a8f2ac2acbfa1a74a0a72529414eae442c353ec1)
(k 7 13 0x60a143049d90a2659103091099e86b1652b59d43909430da56a572589aac2042066ac109d94b461a2a2c113a609294cb463a8488f59c4f95b430ad274aba7a865915b13172275a260c744fc2682bf1025554359c40afd13948952fc92c4d564c44b95a3eb061ac91824e90927298a74be525094344ecc65e2e4c116a60a167a124ad97e422ac2750e29b0d4b895559642b4bb90a3a2aea6aee1a85426cf23))
(br 91
(k 7 10 0x9d2421cc8720e6244cb1a27212c88725f13a0ad439873af90d25286cbd0e26497109398b355a4626c924a8984ea6271132d18e8909a31d3262e132484aa9c53b1d132c90aaa829d3bab65ebf02168246ca6269088d8b89d13a753265f05)
(br 70
(k 7 11 0x90943899e421e86b521a29e26c921b2310d25690d0d6a2c31348d730523aa190d649150b93886190e9d68c757e2c30d4d6473f1055284bcd43a93f055c877434439726ac8d5a1442b50f435a89f11d4e93e56a1c2e63a26a86ae53e648b91cd5a97192a75fcbcb3856afcc9a1a461729f2ee0b17)
(br 63
(k 6 11 0x1a2aa887a0c753a5048756afc5995a20456c350ec911d43ad4254ad648875a81a2874ec74c909543ab57e2b4b915b514bcbc20d6a64890c4d5644cc90ab4ec166a44d05326a347)
(k 7 11 0x3242b57f2f15630c4ea1c5395b2f5f9935720a14f1364d1c64c5c8b90e28cab10ead5557e27c455294350e8ba8c4a62e33aad923044eae451ad433a2eab829315549182765f1d44eaabf1175194e56913558ad86b2427c4bb0d3a21427cbe61a758222c45d3e9d5cc166a71)))))
(br 137
(br 100
(k 7 11 0x12ead0b7598b724ac153856bf4b74b9f4568a1408a128e93a5ead17e2ecaa95948a329c9508560a84a39664aab6364c44c56e7d17e952843f5824aab53a0f747524b0897275424d45fc9c8d60d542b4e23196e60c6346d7e1a8706f21cca1b5822cc771569598855acc5b88955be4810ab93a564a91)
(br 130
(k 6 8 0x2c2a11425ac3459956d112719caf9fe824d692b91464b83392eb99a84ea5c25d726707d4bcbd6e505254464f2b16a5c85aa1cb94a84b8f6b72c28d0ea3d87f46ae5422dc50a354abb)
(br 95
(br 170
(k 7 11 0x5849a8569ce5e8d08d5cbf41653a47c4449d31cbd5aa71fa468b905ccbea27f15a619728d172fd4b9432869aaa32f0a15c8a16a8fd4753b3f43ddc4b836a765e21c4eae67eb713592a22264a15d9514c44e9fb414a45590e4cc452a1fa84d04db27)
(k 6 10 0xfa276622757210e9d68831c954225c98a74a12cc74558c68f88e98e2ead16e0b947b564e234b709d929426884eadd733f8e84aa8c93a857604ecfe62770d22766225c875ca555b41))
(br 90
(k 6 10 0xa12e4939272dd4a1dc975ccac8d9aaa196e5088725d731d0975caec2cc8d94543142d5438ab11a975cab4509122de562dd4716ea109d3b90eb93a88fadc9a96ea18b36aa1c4bae55b4b)
(k 7 11 0x262234445254ec9e5611aa1112495a29d8eb0c12a679591a7e89d1cca13456ea508d25c7f9587f25c8d8eae43196e29d2713d3389599e4a6aadd420ce5b9d45bb557249cfd4a858e4e11f2ccea675bc94a3a4efd68a4493822b44539fa950451456eb34884a966fd0ee8d12eb7528770ee4ba347f2dd72ad)))))
(br 134
(br 97
(k 7 9 0x13abf51c918f1a391d17f6d23a650ee2e51d4bcaebe8d20a5f850afe7e3c4bf17e9717ea7978870e250a8e8f350d153853a144bae4959214bda29d27a95ad5e20c14b86755cac508a195a7e0a172495431d1424ea7c20a1f49aa06aa9d3383aad4166aa9d3fcad7f27)
(br 92
(k 7 13 0x246414955585092b632745093a7f13a47ec68d5fd5c1e4957893582d1c97a0a3c44fa846aa0491d44fe17f351cd1a9712325ebf3f8f10a1978ad274c6bf9a817f579187778cd45f95a68c7d1a8725e689422344d65e1573ac757e9d788a12760ab72ce26b5916a4a93f3d345e22849527c13b394452a4e53f2b11ad1828ad0c62d92e354fe43a844692aab2ae2866a4b88d60a7c1d5a24a8f14fa757f27)
(k 7 10 0x3e8b2c1132d12845f98230521afb24328d14c8852cc18d0abf508770b7142639f85098e86bf4e8ac99457ce250cf450afd6af117ea893d4bc6095750afe6a2d53d2b4aba22bf3464f2311d43a3e29ac12864e25e870879f8a197adc9a8bfaac9d9226a871499795a15a508852d6ce875fc9e4709)))
(br 146
(br 147
(k 7 11 0xca9d0c34ed9c5286761895346b2a34f49592b2b4b752c84275a2285aa2568e8810a2d1aaa744ea85862549f182ab0ab10cda0d24f8c6434ed0572bf08d96755a5522c9182112bf2ad3a508c12ec971824ea0ca088961aad4a1564bc451b14ac11114fa7573051a23457e2dd224bd0525c4850544aac3eafc4e90aa16183ea7c25cbf4f84555a54689114a8346a31d979392829f82a7572f1)
(br 97
(k 6 8 0x9d15625e9d7897eb920a788895f982122ab13abf25d722fca750cd48e9560654eae5e22e57e0ca68a5d052fe3efd)
(k 7 13 0xc916ef197868bf5465291b06aa253a3549d56982688949aa6350afc2b652146ad8d8594d53ac9085509760c6a15f89d1f268a856ef143c742ac8fafec62fd0e4162e2544d6c62aeeebf14259de213a50c757e870a7a7d1d508ad0ea9d5f84fa752f2f3f818268c750e9711d4e9564fafc8fa462fe3af10f13053f057e84e88ea765ef11421d5351b53abf4156eb9)))
(br 143
(br 147
(k 7 11 0x31a849eae4952b4295a22b52a475099e8c329642ab1469092a56b2407568c744c4d14ea122858329aa83c87527d1d4eb0c6093a8eae46ac2682bf09d68868add224f4bf2d49d12a9abf572f118229483142285829f9e8ab25c9513a4d452cf5829f5c8609d5a305)
(br 91
(k 6 8 0x345e23249e9a2f1439313c4a13457f1d068c75e227498a3a8b5f841a2cd182ae4284ad5a89d284ad6481b4fa43a84b9828892845ca2c5c9b57f09)
(br 126
(k 6 9 0x4497e2fd5a2fcf168c7417f314a8ab2fd0568b0c4f91622d0e4c52e26a21eaa9d23a568713053e9706721eaa1828d4fa2d7e274971164e90260a7e0a2ac9f105339054d50e9d12a27a9f82a5de2b9)
(br 70
(k 7 10 0xad358a12b452b45465f8d10a15f95a68ca4f143c744162e48cf1255051164eafcce11d39d7d2e48c989358a8a1116c13463abf09f9e9a2f10f13053f0543ae48e9220974fc16b26a8b910ea15f84489d2857e28da35708ea0a5b5c90517f1d68a5ebec3)
(k 7 9 0x5f8a1345e28711d10f295f887788a127c9d82ae450a5e9e89e86350bc50e354bf17e952628e92991a0a564d50b253afcc6a16185fc8c21eb22ad7ef116a4ec143c5052fcce4162e3c46aa849d2b4bf4398d7335)))))
(k 6 9 0xf120a5ba943c4bf414ce4b8bbc156eb917e275e24841bd465fc751ac30b95f85fc75e23045298655c6e0b27))))))
(br 95
(br 143
(br 97
(br 100
(k 6 12 0x45ac4b0927a68ca5352524f313e840a432544a743f9f24252e154e2495153e49790821c7518e6a85a4e9d2161b64e38aae6210e3f935459b562950874ba1221c36a5d3a2748512f5f10f353f516a1)
(br 79
(k 6 9 0x26279095496624b890a83250c685941938635bcc5129d08b44898a828b3688120a714bae45b927848a7455715545393cf20e28496d2e10a46973353f516a1)
(k 7 11 0x989b53ab729c4e90d5a9420e25bca41cc71b0c1572970a14b898a744ba856e2d44d9462dd16b91022e6822e5a248e629d9c9d42852e2dd3a2ac970814bad445ac44b88584842a1d16a111210e5bd2d419f87ea1e462d6629d2c8b912ea12622e646252a08daa11fad14ba74eb1d)))
(br 92
(br 91
(k 6 9 0xaa9e31d4d492d043f66a55d4192cc44e875274ad4589b1e21d6828299d3e26da2890d14d93e3f88ba0a9f2b517150694e91a5688745cda1aa82d8d274f9a297)
(br 79
(k 7 12 0x45c22d0249c92c2c1d6aa71989272349ba089513b351374120b7178a245064a4d54149d0b45e7e18f1d50509918fd043a2dfb351fa85a4f259888731d178a9b4255251c8a13c5fa46843c5494b544591a4ec14e2971420ce8d8a8551e49d9281a64a9d82846a168711a85d3caaa4a82c9ceac1)
(k 6 9 0x8ba043688322e2eb11254e8ad8a91d3691522e85a5daa870fe518958a87f4492b4743a8a19aa4a21e2a6a9fcda23b2710f0b2b43a86d08ed54ead133a3582ab)))
(br 102
(k 7 11 0x21d0b0234c3414c4f14aaacb7026cce6d0a77c8339072336a5491931859f2d15583e46daacc4d15bcac26429c9d265e2b74482aa2a554b73aa65a22648722a10a259366736aad431d10b9893a18f310458ab3542e62f11e2234a6c9e629d4483564f4113693bc431cf24d4893e5e363061a08c79893f224f978d552a136791166a89b42a24258ab4dd3627eab939b5429f)
(br 77
(br 91
(k 6 9 0x11d1426896a4bd8c898ab3c6627907cd4e3a11e78cd45a9935398a2c6a815d3ea14286342d6b09112474da11264d4c1d6aa929b6629d)
(br 85
(k 7 10 0x689fc48cf94c532c712a1b48ea62855099c0993a92b4d19325989e448d430914292a123251d11d36c94508ea0ce6d92c2e620ce36c94509a2284893464b1d426469d1f249cc91094c50a9f0da42c75420ca36c9c36cc42835336c764ac1)
(k 6 10 0xc62629d25c7425496c90c79a9fa3261218e878ec8c475421f2831d532304f95890949c9764c2c1257ca2d6211a8b123ab93d84842e6e8f3c66234d0b93a15424742525750a15829f)))
(br 132
(k 6 10 0x45c6484ba84ad4c9630b1f24f43692e4b6989731e1693a7c8691e4e8ad6aadc12af949d562c49d23aa10c6ad5b9cc458c1225422b53d7c825d5a8b1926d5b91d143552b616282b70ada6c2e4e87)
(br 137
(k 7 12 0x2b4c9099324da0fea12648f274c62744c53ac9129339153e4c6ad45adc2362e0d146b05562d4891324e9b47894268a5d6e4bd170264ca4bde2f93067a45d1a8b12e955689893136a74c125c284c22750d46a2d9287)
(k 7 11 0x3e542235567f2163456e971a215a7f2d5122d5f218e992c4b53695427d6212e9f56891be4852165ba5d42671291430d3c4ba2d49ebc5f28b2624c6461e2a0a2497938a13451a9d1fa0d6ad3451a2d43a90aab9488d42e1ac1)))))))
(br 139
(br 122
(k 7 12 0x98a344b983052864552914f213e87348e6248d214a5354dc60d0c53a1691cc6e2ad06523cd54c821cc645a6495588b130479183054f89748cf92871504b8db619bcc51abb1674696e13a6322a60aae871d26a25e523e6a228ca740915116f95885193e26557431f58214e732ae62c9)
(k 7 10 0x1956926260b244e982458d569a842c49f274d613ec1858a7a4e9f0f236982875d8d1304a18eae44ca3acd0fa29d421a298a9da62ac43a622dc8b0ca4e98cfaa75681cd5a92a9c29d0ea11050e64593f31c954e7d14e9acc5921f4f90589aa98b4f0625a1d7713))
(br 151
(br 122
(br 100
(k 5 8 0x21c98a2b2910d53a549190d98a64458e6505aaad0953f891d350545ac42b61ac1)
(k 7 11 0x2469d18660a8c6893185a2ab70b51a291a629d6189d5b8f93047cd7d6216a7f2dc754cc74264de1047113a2748b4c944274a2b13050e1324e9dc7ca2d6ead0c62632314f37b191521b2322a91cc51a0f93058e6322b291728a9d43097260a9f39a088694e69c8c8691ec18288aa62ad13a48d15b09f27112e7ca0434c3ac7421c9d3a0f28756b06aa9f))
(br 134
(br 97
(k 7 9 0x29c939929594f2316e9889d2844eb24ca2de56284c920a49e9a9d539b4538d1284ea2853e4c49512ab1116a164c544f850da4509963a285920b23aad48e993090da409a29d3f92b2761610246b254e97)
(br 92
(k 5 9 0x2c436a2a25d156aa1caba4e49d2345492cc4da4b882a35829f1424f83a9b6628a9294152eb7)
(br 77
(k 6 9 0x21cb70b184c541625090e3a324992c4a184c8c4fa263249f848688b250a1c9f8eb04438751e2918c185aed324756e2dc95648b10da24e4342a8450b053f31)
(k 7 11 0x9d2b445b24142d34f8c912ead15a649f56f091821fc459828d34d764c51525c46b05920be60ab4918b169aec49cfe3556ec9848992c44cb442c4a169cc44e8d14696e69a5c4585542418e92aaa764e4c66a69c8c39850cd4c6344a1468a169b063a87))))
(br 137
(k 7 12 0x5c9151e2f94c562454f94c5427f29c1cc8b538951aaf93fab42f9822aa99198990da609f2b125aec7c87d9284aa9e621c48d5688b50b2409d3aa5cfe5385c9424ea5ca78e8a32844ea9d92c309d26431a84fe4a54e284d10e250d54369a27ca62f18e8972628b6484e9327f13a27450932f93f98c4397221cb9988f93ea2d5ab7)
(br 146
(br 97
(k 6 9 0x274b92844e84c53ab9284eb1d0b725c9516e894e840d55315c87925c8b50a7c589314487d4c52a4fc9d22d42c9)
(k 7 12 0x24698a74c11827cac48934460a6a7cab44f898bc66a409a234c328ea7f7ca84648c96088f3c4c71423442ba853258aec274f14ab266221c94b043a9123e8c73c4da16e7568cc463c8c3ebe63a9b0fe4e9420c73c54e50a65763c4431b49d0793c4da9524278878a66628921693a853ecd0bb2b50e17656a1d623052718236a6c1b58e4b92760c2d3e0eb1d2b44ba7d6eb9))
(k 4 5 0x18ecd2c466972b70b94b96e18d4ec3)))))
(br 147
(br 145
(k 7 11 0x26c648194754ec463a5caaca69aa354855351130536415729f22229e9ac3167a8937aa869dbc2ed4f67a6931524c10b12889f324753689f324bb60cdc58a3b67aba1ca68c19c8850da7f0be66c24476ae17e729d30556162c934c9d162a0a3ac110255d34698b9608ad4e95739438b93045c9314e8a0a629d5597c7509d98b353ef5)
(br 133
(br 146
(k 7 11 0xada0d8c64911aaa0a15b415569a9d34cbba84568484dab74e9055c8752dc9f21d42970872645693a4a8ea36aaeaa13e9d0c94e883b18b1a7cdaaba09a73109b5889b4c8214ce9b2e5561429b07582ae53e157412831d26e86ce50ec1)
(k 7 10 0x6196e5345dceb3155d54306830514d78939534da27e69ce4194d34393311050cad874d4b869a1c2e6730560c340c1a4c350909bb060b4109f265a627cb131c60aae8331a693110243b046990d60c1672f5))
(br 97
(k 6 11 0x53a3b250ab3f94d53c3495992a0cc488a0a20ab92864a17223a7550d45090ce435312d90d39a76661d45cc74c93f94e9723a88a26324adc7453cfc4095f8e8811429898d9214e634fa764a89)
(k 7 11 0x6750a24c111d44b34b90c15cc34988a0c8442c1582f5066a7d4ea088eb367e0f24ec948887f9fae51229c29d36f509f99ae58224a89042c344d97325085a0bd666c1afaac3f91313e3e91d50c95121eb5b4b92514f0d036bc4d14864a891ea869253d50d3688ea64b968a5caa9e23449f94a8331b585cb4478a2233642475a229e26891ea89a1a2c4a1434f58e9b6a6b7))))
(br 155
(br 97
(br 100
(k 6 9 0x1f4214954d6c3310b13e89598c94989314551a4c562f512a2c51629a6d4e92f0d12e458b7868204ce39a5c8b03e99d365bd4e4aa1)
(k 7 10 0x22a45ae44bad491a740fb25589234950d0d185cc53a671421737928488d55a248d1529a97868b521a9d2468aae44ba84ea1030d11a88b441f5a21b51586ac4558869b53656d234eae43e99a469724550d42efe2154d234b742cc2a133cac2249192ef512f0d4e92516e890da21a2c5b92585a5d7210c8b25c22c219e46d4da160ea975bc95429f))
(br 133
(k 7 11 0x111454648ab31ea22ac7d1b5824e4c94ec95090974c61a1b4970aba78872ae627913e4e50e9d29e55b064ab922a2ac9927450cac4c4a1aaa7c4f9421b532bb92b3425d414d6aa2ae622ac5da6c8695687a69319c84c93e335574f14d3c94d849829b17647a62266aaa18bb13355a693f34cc19ca1e2a4c41f5314db243e4c1479a298ce64af5)
(br 145
(k 7 11 0xa893555c346990e35537090da3f450a6c60931468751e5370d4f898a34354da5091a7f55ae417687106ab1424c4a14da7e4acd10d259214e50e554589f43ac353609db8ac2810eac10ad21479305564ecc45894d989830d9a88d3e4569824ea7da6f5)
(k 7 11 0xc73046d43426e4ab9136cd12160a2af51f20da7f18292ccc27592a798836cc51524a2ba66c15c836c959a0f3150ce324f2f9136c17a889212485ea2559af910e84913495727ab06beab19a849251f3217a9111b445a5c509921f55af9898a12750d0ad1d62ab90894fb3415af99087326e2af504c9f5f21167d5384a516a764c4ea6b7))))
(k 0 0 0x0))))))
(br 99
(br 143
(br 85
(br 102
(k 6 10 0x5354785a820674dd054a8a8871066a9634253133a6e4642d669509594a628a898c2cb12365612543a948d246992763a2ab2947515216b189d8ec9522d1)
(br 82
(k 7 9 0x912423a8b734d23311a69092548a121a6915050b98a54849254749ec268214643c75822553d0f269d2e622be8d14daf9e43e4f246cdd4190ab41ac95699218584aa42d324a90d0505938d313a60a1c46a8e3ad1)
(k 7 11 0x9516224299255a61aa8925682ad0919aa7918355568d1282789a20b28d58982ad8ea1c2ce4c64a4d5f2b11e22a9824c5a73d568a313a60a1da25644acf6121415694168d3492b04254d1accc64e9113a1f35f568d12141d5a29d182424e2ad43868a82506434d24ac112156c244953a495a24846756cc4f23460a1a290a0aa0d350912342e4a3acc52a9b)))
(br 105
(k 7 10 0x162b715a5b8b716e4fc95631d04aacd324f96e27c6aa44955884c9ec588f29f2825884ccc475122d53cadd5b0925e12a304f2ad4fa6c85848a54891228eb444bc9e2f936355174bab4f61621630912fa4cc42fa4b213cab53e2573108bcc53e89212524999884cabf2790962ad3456ea5)
(br 120
(k 6 10 0x10ead10eb10834c92226c41a455ab715a1b5729f08707cab50eb18e84dadd9a11248d0546a7c59a62b75c99c12f4f9534bc915b96343ab662112b7668b704dac74553d3f234c57279)
(k 7 10 0x11d08eb0536a510b26d4ab9056a94d585c243054a9a8a57e819cc156a1cb18e82fa6c3f4f24a90e9f5c8b966a34608953454a8485bb459a2172b0f641ac44acd15292eb71364696353d0991a2a2b32b4b8832949d2b28d60a7d7305))))
(br 122
(br 105
(k 7 10 0x56aac43adc9e87d10e8d28e7990a7c4ae0a55882a956e131568795298321183054fc9c4c56e20a439f443a3c378f62450eb313620a7b47882a3d3e2168f1ac7d43b054a1bcd50a49e69a50e522863ea2b41304ea9f1412eadd5b2f)
(k 7 10 0x989fc9894360a7c5b90d21e162169d07990ab47cac4fe2429d27ac12c48a88d7cb353f3708b8fa9f5885ba752e13ab7598496162c56e6f1254e6168f06f5356e344eb2f07d4d91a23c215627d5ba7d4a09ca568f85a94ab0e25c9362e49b85a5e18cab20e4e8ba7d8305))
(br 134
(k 7 12 0x27c439055b9054fae42c4c15583fac49f91c24789560f64392aad354569226aaac43922b1918b1162698b982add1e06a9e536122d59ec8c1f52156962d312a3e8ad2a9591f4f20fab169bc448cc15cc153f2701d64e7d4c9aa2632723a87098ab4ea9b07d4fae51a12e60ae60a10e4fab4b909f5c8bb0a2ad2e66279788ad21c49562534b315b315ba4456a6da72f)
(br 146
(br 151
(k 6 11 0x10b10b3e9aa9b05925d4a49d7206f3ea7c3e8f2bb66c14176992c59a1315da648eac4ad2e41946f5d89f53d8caa4c45db34b93cbc4555222649b568b729c53a7cad9384fa9e3ad3)
(k 7 10 0x10b29eab1a6485369f1055b8f14153eb916e42cb727e0a1667f07936a7d56cd15f5b82951eb70c15c8973ea7e0a4144e94ab703ec16a6af8569627d85a7da60f22b69a122d12b6627f26213190a6d5a1829b2b29144a7d572711d55853d3ca7c75a611e5cce60b17))
(k 5 7 0x55b3414b055b8989fd5727069a94de1328d3c5053d8b1a949b34d6f2f)))))
(br 91
(br 143
(br 104
(br 105
(k 5 6 0x991324bab44a51d2c72589a443d9221951649e0a22d62a5)
(br 130
(k 5 7 0x2644592ea50ab52b3452956b914a4bc9c29497618975c846aad9b2b)
(k 7 11 0x1fc970b325e8a236739894aad13f439313c8a0c5626911315688d5c8ad5287cd8c791f3134884fd0ead2e4a52264563691125489255c9e68223485a520cb557c925a0a459aab136025cea6750a1e3a4c4a3a8297d144592f1d08722e624ba6d5a116338972b33f93a1c49662791664be622ad539f83e52fb4ac36392c4d22131559d49892ead5c8474ea9916626299262ab196aa25363156b392a459af1)))
(br 86
(br 89
(k 6 9 0x2acd3162156c902299c559ebc50f1d1921ccab1aac943c243f8976489923a970ca4ba45e21163312c5293a489eda60fe0e31d4252e870cea51e20cef18e93d7c9430c25767a67a0a455713)
(k 7 11 0x732acf102acf44399de31d16a06f48bc4ab338d52d4af922f1082ab3fc4c1e556649212856b09071438f90a24ecc53644c46a1c9b6484dd628e8792c612730fa488654a54b136984cbe52f0f9588afbe49743c7448897092a46bef9338afbe687130f258832a5d0eb978a2c5c931354909aaa514a4e9216ac24b93c89b2e469a95629f))
(br 92
(k 7 10 0x4fa6c52a7f3d0a14c46aa44da123133349f931456363c955356126da0aac2968229562112831424bcad6650452ac4a12829e87db0912974fc14369664b89f2367a4d93507533c744389f3a95628c944fc1512f1)
(br 80
(br 79
(k 5 9 0x851273f92f0525e3c4d59ea449389495cd52c5a682a943ca0ac3162354f29b)
(br 89
(k 6 9 0x30d130d54b8d53fa1c12d0e21c976492221e12244c961d840e70584882a5d872b10615f5ad0af114ad38e869cd4a51132f9749b8b1c75e252a1d233d)
(k 7 13 0x32457c6abc67a64c4c529373c50a5acc4339e31d0c9428835ac242c50595864c15133e90924e791250ab3392e69cd6c20f99b9a7352c7259ec4d2246c34d5649e6e20e373d529051ec9b90982a3c434c982a5d861d46713a84c14528fd159b1c94ea4c9e44eac5366d)))
(br 68
(k 7 9 0x8e9849d324899a644cf964a442269d64c84122c98991313a878e89d2659af109966848a42d3529213c4559b56b3d2825283c93766964835a89b10eab089c866e24b6da5a75921254ea4422e9f3ca95a62743ca6c4e96a87335e331)
(k 7 10 0x9d2c53e2448eac41cc9d5884c94158cad4b31698599164bc4c7ca6c4e9559589d4dcc5927d192848c989849e0a9d0b2b50fa1e536c99091d25cb326de234cf12c249cf243a26c948864a6c53696829ec78a3a89986326124d9b441656329059eacd630d))))))
(br 151
(br 122
(br 100
(k 6 9 0x21b4d3e410ef956d4443d044693e435294b85f4dd321170d1fc5aa4e46a9d0f31116598a73686d2cce621a6d45443be4b3329aa9122a4dc4fd7df224566b1)
(k 7 11 0x992744e916a509d3ea5c429325292f4d09b2524ed0531474b221aa69f22647722e6273087176629d56ad427e98a7423e528290ea52c838a74a508b25c8723d4ad13a81860aa52629d4f8a526459a624c9740a28f5293a6aa1d222424f15fa09755ad3))
(br 134
(br 130
(k 4 5 0x284d13ea5c509722844bb2626b3)
(br 105
(k 5 7 0x3aa8453ab45095a57e267d23a3549e9b4d19395f1ab2989a445986497713b08912ee7a285a287)
(br 120
(k 6 9 0x24ea1a26871928e82dc9d221d5722bf59619b40f75961d34898792749f1728b10ad1aca5c3d89b2883ca6c5096a4eb0e9a2d4a11362e4ee9d1922d4a2ad4381d4856895a9109e3ca6d3331)
(k 7 11 0x30d131668ac246896956cc4849094b8bb13643ab66208756c24164ad98a6c4d93a58942c3a5ad484857d6242513b09b67e48436a44a14b850b0c56943098a8992c44252ea10ee915984a475266127321c3a91a3e93ac30ee9b1364a51356cde62c9))))
(br 146
(k 7 11 0x13ec30da3c93b310b94f8a55dc14b193e25cb90de4b8917cc4c90cc55a44ccd5d8d13e4d58ebc41d4e6789aa1943fb55423552108b399aaf93e850b54f11164bc4c4b8f245a6d5a0ef3f13e1f4893bcc53ac915a27af9176539636327a68a1e3a2ec9106d50cf4538a529d434fa24ad3464e176a54d453acc6a9e26d19232478a44d5176a55084898c9923cd53ebe478b4626d3)
(k 7 14 0xd318666c144e8bb4c99225c911e26989964cc5120fe5910a6aa4426f2b326123c63a265558a915829b43f992488c91bc7f448970f67f9581fda6919eacd421fc3ac1498bc478a0a975c82666f310e6c9262f11a678a6aa4897294b234d17988fa8b0d53f897648949fda6b32526a8971aa7f9b91757cd564943355e2f95691506f25cea455770522a1227f8d853a9652d314594a3a82bc5a313))))
(br 139
(k 7 10 0x2e4cd0d12850e14b9fa1d931d0d54f99213a5ca7e0b27047cdd6a13253a966acfc4893eb16485da3c23e4e9f82bd49292e3e9421f45da85f24cd662ec5dc151e14e5dcdc262ad4754e5db4c47535568ab98a4a7ab267f13)
(br 79
(k 6 11 0x1a678c34355253683e942d352ac457e4a5290d648a53d5a62849b78c84cd12152869a3c319926992e9d3e8c31f447a95425c890d0c4b8974e9f4a6a3dea09d5ca5e1b05)
(br 71
(k 7 12 0xab132d316a24499699568902cbd56a82a940a55090b5cc9484bd5562826aaacc32267ad4d0b9b891091afc949e9362750b48c35e24853d1771314189a42f5698528a550c9450c34f5829b43c95342e6e484cd7883ca5c41a56a582882a95a6d1)
(k 7 11 0x21a7a9b4d10ad2c8fa50a1a415ea2ac9768d3419af14190b9b9211a2cd55cc47a8c934c8999aab3c66222658b4cfa334789a61fd57132c93d44cb11a62149d245e27b8689893550bf5110b169853965e244d43251e229c9b9fd6229cbb1e34789878ac47894258ad67b0d0c95062666bd4da1fc3fa1644ccda0aac43886a1c85aacbed327a51e2666bc5a33f))))))
(br 139
(br 79
(k 7 10 0x109334295a73120a1566aa44a7a95a73d14a42cd384ab44399a509353f64653d3d82ae4143270a7a1d431d69869ce41834f9cae4cd828589f48908fa1582ad1122264e9164c9428698d1cf219c974684c4f3272628d918952ccc10fab10b358a04256b2ab1512ce5e58b55922c2b92cc23caba19255994ab1085d3c92c9d1e3241d51e31aac419567ba1b060af5)
(k 7 12 0x7aab45a8f51771346846a44378a19fb134263ead55cdc11af59a9fa2b64f231133d577050a7ce54a142a506548ac468942878e89fc74bb18c56a526f13f8eaae260a555a7a68c7437868c7556910e62261a258da4e6a53188ea4446a9556ad8fb4c8488d4387e92a829f4608fa4d6c2ad15611b612c297cd66f318987d0c17e9a68713f7e89f9dda7130c655c9e4a18c546628d49deac9))
(br 97
(k 7 11 0x12711b231fa46a4f0513549d571d11a93843a533d252fd918952b26691a4747c9b67b3527afd0929b6832755a4416c609435955892b047e8c193a860a9f0c13e9254e84ec952a274a312a468eca48da2853a46d666a4d450d54950db0512a3ec964e1054e9053ea85fac9)
(br 85
(br 145
(k 5 7 0x21c7ca3a9b0824db348e86f11a5f5284a9628ec9536d30f92c5368e84d99d9afd)
(k 7 11 0x93b24ad142568ad68c748a98293a3a988c12d4ad2fa6c22a8d89941162f1938569833d2863a91122338a4d055a34c878ea941fd664f92a2444699da2cd15a15a4ab4c2b5631d22a609f23e66b131a2569622252a227415664b27488d30a0a55a6ad528653459a2b4d321a6495b274744f83da54aa9e55a0574ba55923249d304b18ec944254123a98bc55a25592f93353753))
(k 7 10 0x26cad11a4db2456898a35928712f415921629b21a53d3d78a1e3a2c59a26c49536b1252a56984ea941623e55af143c74cd7ec8c4f50e939090c1a9a6d276489b49c59b35e213693c2450b360a4747894258b346689b335e2fd9188b18c58a444a95a31879254ad94a0aa51294142bc96a62c50591a6da69f))))))))
(br 99
(br 122
(br 151
(k 6 11 0x12721c43cfd315b95b0a331579669d07d48838a753ec115e45505479379c89295d8ca3d220b2872bd3e3051595a94524aeabd4a5046b5b9254645f8fb272bd3ead)
(k 7 12 0x11db4865bfb051ea52b44e54a56abc57a54bf14a294c18e93e3543793ead2bd2a0de4750ea52728aabc4752b529414b53ec10c626359262a09f53e6aab5462749f2b57f3f12228d5a25ac10faad15a954f89d13a60a7c5353ead5f89d14168a944ad4a14a8f4fb060b27))
(br 87
(br 143
(k 6 10 0x1392444e9324aafc5292b191564f85727c952bb2f2324fc854a8913252a724881f67239a94959889127e4e14a7d2fcb18eb44448c6468993f8a329451a253e3c478c84bf3d92123499254e6ad)
(k 7 11 0x4c51d17f3922b2f122589a2908d127cad8a891132ad9884c55a68d6521adc9c4c62a3e6aa8e88bb44f99ccdc0cb394e89124282a3c90a254a4241a6724e53f314a84bd2152a24912555b19048ce43b97e68c9d3a1254e4ca4fa748d0ca910da955884aa7c8ba7e3d8618aa355b0d))
(br 82
(br 140
(k 6 9 0x47d3f043a54db2f1538fa7ea388956c849791e4893e0e71f4bd5b0906f23e892cc5ba3e562545f4bd1f1468f4886f4bc90c7d5b3b1a221d631d)
(k 7 11 0x23c909bc5f1cc90c7422a6d3786f47cec47c9c139475a28707521cb768c9d1e4c5370613e8da2b4f2485052c983274f84565656cec4f88f6895b2797c9448662162b727e560f73b0e64fcad2a2543393f2144888a3a848a32c47998d74235413054658d248493e950e6234989e52e4f851c9c7325caba0c855a243632427347490cec5191e4fc9da31f))
(k 7 11 0x13f588aacfd375fc351913224b3918292c9d3ad10ad16660a3e92b45460cb0d0cb190789aa17d0b0d9f8519565f2de3ead58898ab4d1097ab66a13eab2c52a15731146c168c945b959255562acb75682ad5a5f27d630d93a44245aa2c52a1e54112e2464e12ab139d555a254979622c4ab4a92f48ab63309))))
(br 95
(br 122
(k 6 11 0x9d3541f583372622629d60c9c09f569a64e2884fab4c24082b64e9f60c346096af9093a153e27d2a2632723c1d4bb57cdd32126438c14fc9d3ad1)
(k 7 10 0x8ba5493a3292a7cf93450d142569621769512e5dbe45db45323456f130d18e91713e8bc26322c48ba851d0789aa9558aee26088cfd62bb27c3053e25cc19b8c125e2e2744f93ab12867f1d86a1c4dcf14a8bb7c8f124e11f159b9e27526ebb6883d90ea10838688368a747c9151e2f94189386d43c3576955884c5764ba544a942f915a49d2a50c35aaaf))
(br 91
(br 104
(k 7 12 0x284ad07f21d420bb438e63fcdcf14cc4c4964e434f1979272b4991cd0d2caf124eab89a4421b151254565e899d542226754c83da449956abc829374349cc6e5ef509f8d9564151e157134887320c8ba1c44922415071b122ab24282a3d5ea5)
(br 89
(k 7 11 0x89a849727458a2691232a51324654a6f2320de8512256a5e273f09d58a7c2b46558a0a122b1848852baa49cd054854a3c4529226519289212909e2ad89c7c3990e242a4c650d9d8ad848454e72b119aea1a91122c90d584a2aad8985110e912366a985eb2f)
(k 7 10 0x4c53a569632713a488918babc49cf14ea422b49d2462613a872bc8ba45633f25e2247757a128687d284894ac7726292a1b17898991ddeaf915e7a8af3d53227457c362e0998fa1aaf296420af2953b1724a995888ca1aaf0b28ca9493bd60a9f)))
(br 87
(br 139
(br 143
(k 6 8 0x98c2521262356422544ab56126125a908d18e846c855a73090d1c90b2512486322552156a5c5191990919589211ab314a8b129452a55a339)
(br 134
(k 6 8 0x2b4d11426895a235625f2b2828afcc5627715ab08c92b64f1314244cee8c89f569a2272f94556337)
(br 140
(k 6 8 0x8925ca50b09ab3f89a42a114a27d3a14b139b8a5274ad0c240a548ea85aab309cb454a2756a2c458a74ab4a8a110e3ba55ab31)
(k 7 12 0x3b9f4448eeb30bb2544cac2972c33f2c2b3328c944a8450ac2ad0d5254ee448d513f3756cc449d394e956262bb4e5159bb441765693e64c84328f93bac4fa13a9f16277192892b496a5410ea5264e6559270b3394eb466214a4c9394495a2648964c845692a15ad59098432a44529324e53ad15994f4dc68c754325))))
(br 147
(k 7 12 0x11f0776ac94143214495a4bd0508f9e4c9414fa55c864a415ea9f13e2d4c92be2555643a0ab13b8812d4c9355ea2544d6b297a7d5b0d0753ba7e3c50d21b3f4393547ca9cc489a5e9a8b3153191b4dc9bcfc90a0b53528339f49520c4e9dc9ba1a87588528a58289523ea5226b27510d496b2915582766250c9456a2b0d14a44c7d3ed1)
(k 7 11 0x4e54a86a549c8ad225e29f0c9264ca44921416321ccf156acc4c9214e54a4fb449c9e22b8f14f856c8490d75391aa4a93282bc444d05788ad4c642575984c6a6599cc529624ace44e95a4a93e41532f168d1c14a4c95d662b4952c53e15ca52c4ab2b29f68cdca9a7e2ad2a0891d55ac90c94492156a6566255214153e97)))
(k 6 9 0x274ab43487169416374f056a95461428c9192869ea55891943c749895a294ad2ae330913a558a513114a7d58a7448aae4a16260a461b27)))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H3_R1_H2_R1.H3 :=
  fun r h108 hp hmid e1 e2 e3 h3 h15 =>
    OMA.W315FirstRed.closed_to 118 (by decide) [101] [107, 119] (by decide) OMA.W315FirstRed.r_bits118 OMA.W315FirstRed.b_bits118
      OMA.W315FirstRed.closed118 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e3)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e2) h3 h15
