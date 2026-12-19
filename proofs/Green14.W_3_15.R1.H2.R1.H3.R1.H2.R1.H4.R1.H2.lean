import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H2_R1_H4_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H2.R1.H4.R1.H2`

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

def rootR116 : Nat := 0x2101000000000000000000000000000
def rootB116 : Nat := 0x20000000000000000000000000fe080000000000000000000000000

lemma r_bits116 : ∀ x : Fin 218, Bit rootR116 x.val → x.val = 108 ∨ x.val = 116 ∨ x.val ∈ ([121] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits116 : ∀ x : Fin 218, Bit rootB116 x.val → (108 < x.val ∧ x.val < 116) ∨ x.val = 217 ∨ x.val ∈ ([103] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed116 : ClosedState 218 (rootR116, rootB116) :=
(br 99
(br 106
(br 89
(br 102
(br 84
(k 7 10 0xc3037c0e4a1fc878b88d9bd86a103fc843fc9606ab04495b5b8e843d0d37157318b8a0d6454eb35b0ab3093148444d04df473029ca629094fa0a4e4a58450e5b210898ea4b4176c3c379020de3fc5ca3c3e620f54391e3fc5c4c541a3c3e4a13fa3cc4814b44195b4090e3fa862afb)
(br 80
(k 7 10 0x8720487a4c97913455f629e6f81cd47d85f2bc35a365c4957d9bd024dd0f3ed0e1258d9bd2727127899074591340e4a22c35916810de91a6aab8b92d2273526a8aa1c8aa4e817d9fc89a02459032264a113251131954f40c55f6ef)
(k 7 13 0x24f0924f07256a7aac90c3c98a024c66afb22e4b64e9abc484a0e0817aa26838a0a061280c9df60fb40c5d07789fc28e49c9419642ed879f6ef080bbc809fdf649de243cf124e3f9defb43956ad1278392784849e42711daef8781e64f011c40e3473792528309404fe77a05f6405211c5569d)))
(br 97
(k 7 11 0x12d08f2bde223df64bc9c559f645d0140de33524e24f593d65a2329aa4e552362be4f593d449eb20f4977acb4ba405271029ac663aa122aa683794f4acbb0512a9f9171027acfcfefb1023ecdf079690705390e5d50c163a41c8abeddaa9)
(br 87
(k 7 12 0x84c5c3b6970709ca053a4a844c96bd5034713a23a7ace502a713b76a4d521ea84856a649530d1c933cc3c40837c9c710389be4e814e83692a6f4c8a8a826f54c142555243c2560f2d21f1d4c89956bc40fe6f28f0f4389d087b2e5a29cba24aa90df274e9544e91949cbaf52dead8fe23665a9c6f4e88b116a72ec7502a1)
(br 67
(br 132
(k 5 7 0x25c55b2c25e0a7d92787a6465a3a4a912c51da40512ad)
(br 122
(k 6 9 0x37a8496aac8cc0c458c52a67e93c14548a98b8a90fe629533f8d85492a50d3c549135d8a13fcfe4efb056a5b4749d42126a13189fc746d23717176fb12e41bb5522a58b0f)
(k 7 11 0x43cfb078a85160a7d061ea9284de29f0f4c8ef1de1755361152588571fd422a44ab15e34f26b197dcb478a1e27ef113f78cb44c68e9dc541fd4280cd5f6ad0899b927788a798b3f2332f49e0a2ec7695a50c6425dda4595a24d3224d42ef102c513b4992d29f63ad8a7d6e365daa61f1d)))
(k 7 10 0x127464878ed8cc841be4e1be32811f61fd56ad26240b147da269384b906810ff4709587bb632b110f2ad5a157214e81f727379061fd2e9d4091712e96a1f190814bc9d6249cab23257cfb939192ea05425f)))))
(br 131
(br 93
(k 7 10 0x22c93a328f0ff568c3548ff132cd30cb6f123220b274652a1da7b0fb3f91e99569e48ca4e49c4264e465fe955890912d465fe61af54e25a9197d190632e891768a4a43514b490a930991c9c7da5a8cbfd5a97)
(br 83
(br 125
(k 5 8 0x8c93b8aa4e91c249d8379ed49938738bbd48ba4e45e32ff22e34d095264ec3)
(br 69
(k 7 11 0x84ac42b48510a4662a3fde27d1fe778af3193e6d588f10ff78c657a830a5c64ef7fa5c7a91d454fa25a5d1192ea055ea12621232d29e97c56268492d44d0f485ea4249187d1a697210488d31796a3290bc5fe8d)
(k 7 12 0x43d232f4a10ff8c92d77a0c4692e44cff4188d2324752d548f546a858612637c3c4991a488e70921e90bd4408dec36988d25c7a90f3be261432d7fa0c485ead3a5854c3c4f9df190a5c65fe7a82e92676c3d223b5868d12620586a19d9ac96897a195120c9799a4611b093d61e25a90d4482a1ef509d419273d53146abe962a47f8af77c643fc2be96ef8ca1e91a36767b)))
(br 87
(br 105
(k 4 5 0x6fac88f49cacac9262b499a3eb67b)
(br 65
(k 6 10 0xc31bc3fa2c27c6f3b51a7793323aed54c3c4cd5305040a849524e8645d52f12664ceb612d8bbfceda5854bb67719)
(k 7 11 0x7b22c499db4b0b624e964cc37a4c455228b628931172d4652b05044cef9da351e1df3b4a95b141245daad3d84a9e44aa343c91948696316ba6111b1545c3c244ad22e9dab28f3d84ecb63791546521a59fc96a1e90bdd16116951328f49bc4484999217b8813fd0c7f90287bbc3fcfe99c6516a1)))
(br 86
(br 69
(k 7 11 0x34c9720246497b4cc225ed358890c6428b4b90bbdfe314d37a9cc266236df413096234ced7a850ac48d89846c25213ed19232f17f9f44b46b3dda634ca130a2a25aff78878a2a5946a445252150929485e248490a85decd)
(k 7 9 0x17cba379ac3ec5b1acde8f0be3ec4abb44859aff1dc564ed93896b35fe6b4b94f49c969f647527699e3591528c9f6ed479ec4f84b3b4424e69fbb85d3b4668fa91a7e761be2607b90bbc96aa4a5c645494b8ca7dfe83))
(k 7 13 0x8324e9318aff12146b349395b0e2ff8cb0c82a428e8839692d45cfb3b5ea23445ced3588f3d88f7dcb49f91396c54419431d4888f2664551d769f6836688ca42950accb5f623496934d69f61aa43eca93bc1ce124b5ff1941822e3222e5aff3d493a33094b8a68269ce5b096987abec458ed39a5c849ea46626834788b1199ea5a8ebfc94a3a9687d93bd542b1)))))
(br 138
(br 86
(k 7 9 0x2c61215ef134e032b0769213dc3d5e234d34b51984a9c2429ec3e3a076c84f70f5790f66bbc4382465a46cfe124d454a0d011274b4175433543bbd9afb1328489fa3c3ea2df622e42116f11170f2764a531a38ef0571fd433f9abed0f13)
(br 80
(br 102
(k 5 9 0x1572313f65846b2d5e55c3c3bc939873f4b91e56c9fa9e53438fe27ea94d556fb)
(k 7 11 0x27e8d15632c87bbd0f1d0ab1f6a92a91a1534f8e9351f6ef15646aa52220449cfe77d255d3ec4c106a9958a98989f93e46aa5f634d1b3ed4ec308999677d665a23c9ac4c37b2cef8e821f5914e819e95443a449384090f4f14f3d87c74ba4f4205358c94f44cef6d2451a11945a9c4ac5b93a331321e8cbbc13f5951c6f87b2cfaaf))
(br 98
(k 7 11 0x25a9193bec7880fb3f37a45f6a30fa46844cdb2d4248323522a711a2128d43aac899f62266d48aa49c9964ae0a196499027d788988cb36c3d5207b22d4e65d3c22d031312211665cc4da44d030f0e248c251aaf)
(br 83
(k 6 8 0x1f6c36991484865b4d5e7115e69c848d90f1765a4688bbed861963dc3c8d57aa43694d4886d0dad357877c6484b4cfab1)
(br 101
(k 7 12 0x26a93a641a66584838a648d66aac01de8f2146c3d0524e9abc421e6d3b8e228e7723cca4ed0f3eb4d32af11949c3eabde23bd0615e71464ef5584993f09043cee6d1f532af69ac43ee7e0cf5d4fd170e2fb9688f266910da992628d5788b94711b339f88d57c3c9f94f0e33f5588d47bed9aa9)
(k 6 8 0xfa46bc424e56d34cabc4b5097d88495e818c90f226fb77ac48992d2628d7d8f12272d05d969dafb488498f70f57889c3c2656196bed9aa9))))))
(br 145
(br 102
(k 7 11 0xbb11a9aaac27d1a425135595283176109a7cd44fe128d55952fb09348552ef126495067d90143c2fc4c4d4be3fbed56a111217c84cd44f6421c4a19a9fc87a268d5591740c44c3c4ca668bc851d54b2c459564251314189a133526e89aa5064049ac25f622c25e42809eddead)
(br 72
(k 7 11 0xcb21eef09d65c243f91a9a9df1304fbed8a31596bb0ee4189719465b4cef4aac407f2edf6ff1f653c773be4b13969da20c4ce1ecb8eaa480a1211aff0b797d3b84cdd0626b010972ee6b097d854cb454c7455cd6261274ce031d77ab449e3a82856c9c56aee1224f4f8991d0ad28d3496a7a717f88ebfc2b577090ab5691b139a8cb4242b53d31bfc9294f96c4e2e40453d3d8ec3c4e63a96c4ddea7)
(br 127
(br 62
(k 6 10 0xfb0fb629dea310627c93658a4c7542b1106405f6899194044588b4bc85dead09509f62d25f6314b165aec47692908ef20b494849a24efb20c484c28d2847d99645bc4c65162625d76a7)
(k 7 11 0xf71429307158884a34c556952830f75197628446ab517131458ca0a4165a2f4b11019aab612fb1194755207b90a5c9991d516428b56bbc09b5b25cf60a189c643890650d0cef4597641493c652d1195e96756c25f6a70ef0ee41b154624c4b8ed8c9de955887b2267d9dea32ed5a13a7b32c3c512bb08ca257a2655a8308ba1838cd5f677a5c84884cd662788ad90a354e69))
(k 7 10 0x29d7b050629dea329d7a56d148c98a77c74939f6315463eccb5d8d309f69b2d6220c7dd347d89741a27455685263a32cfba6c9c26a5c49d2ebb538bb1564faf4899f6b10255f74f518bd23556c508d0beab899f6ad12a4c8ee4bcb125e958c9350ab3faf5122ae9e133492022d331504c3350d2185332156a9ce709))))
(br 75
(br 132
(k 7 11 0xb121e45ab45891611327465768f156464d3588ff234d3568469a6ad232b147cac205359f87187896c3e3227cbb2821ce9a17c73a3ac64e17aa314d0e74793a32b14784adff190a6ac4914a93f80c9d5afb2aaa18939279aa244665e87d0d76039d1d1e4d54d7fc9c96a4e8cc3df61562b5195dcbc2f48f8cc5c468ff15a5e9ce330fada9c0ca9927469a5556cb)
(br 127
(k 6 9 0x47506a90ed2f445ab4a941c642748b8e89d22e8b8c92117a90c649dada9c538a78085f16b7aa9e5a2b4a912a54cb61e26a968be13a6353c5c5552b2b8cbec12156cae3a49c589422748b56cae32ef)
(br 135
(k 6 9 0x1e4659772d2322455215b3706f3b55a8777c745591a32e4e1972d1417d92565a755213a32cfb3b65aa92b5decd1622b493a9cc6102b138829e42ad46840b2c65cfc7d99643a7552f5)
(k 7 13 0x12d1da3b5632503fa9e4e29d3178b0c23d522a64e2b5e2cd1491b51e4f8f24e8cb9f83b5627115a8d292368a7938ad9a9fc4f91e3b5359faa65af509f9394d13a27c5a68e8f96c5deb191f661927668789fd273bc559274dd5ad38ec0423d8632c32e6f171174191e65c65eb0309b997037a834eb6a732c30d5269cac9594e65c9e3b05))))
(br 68
(br 152
(br 127
(k 6 10 0x2a4939962a63627696a72122a4a78da0c6594f0f12d5d85d842c650646a9d7a4d519232832355a4b42893a4695996bd552fb14e1f6875691d0de4b5f66188d5394552f1)
(k 7 11 0x23684bec4255ad31138da12ab23a66bc4176ab84855cbcef898a92ae1e93054bd454b362e3bc3be36fb34c8bbc60215a34cfb53c9ccd0bd15b357daee122a51d176871562aca97d866aa59610a5f152699cd2753c5c4394e55bbe1e176ad1dea721e2832d335f6a918a8c93f9a92d77aae266f049d5ad32ae12ed))
(br 159
(k 7 10 0x3ed0f081152ff78c4c669ea152cd8783355255d0454bc6272515a54887a45562ac4199644d5661aa5422b444d0e61aa5e31d0d30838ebc55a3ed763bc9ac4d57011277d893bed5a12d4f95afb5d9353ed4125a89aed5709)
(br 166
(k 7 12 0x256a978bfc50447b0e0630ca70a329e4efb20c49df6538c354a847d94ef17fc64478ab65840b0ccd80856b34a599af50c353c9df63c4cb14f9688b78a9c93841ab4a796bedff170a9a8a828b85487d50bd632196a92ecf5152cd9288305dbfe3254a9c54b2c408a92ad42ef8ec3c418ad11aa78791749da6233030e65da9ccb55887c942ee1f1909156c9df709)
(br 132
(k 6 11 0x29c3dab49aaac17afb34d4e34cfb5689ac4d2b26aa0a5b174bc96c3d56731a70333429c89cd5564cd254b47fcd5f6bb)
(k 7 12 0xf52828bc3c4bd0fa091778c4c779358ba27012027d81528f7db347dbd62e2a409f1bd9641d0552cd8784be82ab3ec21cab1bd530f152f189c94878fa4b50361855cbc54bec56997031424097d3b6830f7a846e6aa2aa4ad1f6bb08d2849aa0e3678a9dff19077d0501559392047fa03351ee7faa54226b0114e54bfde22f4a1156c511e4194e0836690f4130aa424d4255bbe1f1d)))))
(br 152
(br 47
(br 85
(k 6 9 0x11a7aa54a746415af18b89d2b4cd8dc049a895d1d359f832ed69fd74cd8bc2408d66cd67e77c4c2646698a77a549119a0e6bd2546594f211ca368e264911a677a54df0f)
(k 7 11 0x24f0912753bfc2c5fe8309157919568ef58865866b2cdeaf0de7fab47a91665a9d1b0f0ad8b8a71eead15a57a0c9f95e6f8988ca9c53906ad7f88caec26596af13222d1aa716b11a48d6cdead87bc44aa324f89f2549aa657617a76a3c77a3283589190ee30e327aa354efb1861ec95234378959be029d578418fa9f1353b6128d061469a443d1a915682449584bb562d3))
(br 54
(br 105
(k 7 9 0x11718646d5e1e31d56c044693224e912568d14e65a655e29c65a4c49d4e4652765bb56211f2756c247a8cb232a75883994e6f5682b63a9110e1966f2b65399693aebd55229c2591949bbc27f5b1533337877464f5a3b2d5f0f)
(br 125
(k 6 9 0x8caec8c996b119610ea3c4ccd1478ba1ef547aa480837a3c37a1d761fd161cd0610680bfd3ead1093fd626184ece4f6232ff4f8a90e6ad13b1909f56952f530cde3d51aa7)
(k 7 12 0x11e65abc22c7fb2d5ea711b7fa0c1eaaf1eaa72b58a09f0f66fadab43bc941464a538ff51e2ef55495b162cb8c8a758519778a91de11f173d596af01869a38abe32535eaa746c3c23d7a11e245970f0c37bc4d5245d132268cbfc458ffaec3d4e0df0f0de7bc4c2328b41bfd5af1)))
(br 135
(k 7 9 0x34d625488cac4669477aaa51e24e399bcff56bec9386f3fc4ec86322bd52232af3d51aa7046b35560fa991a69d2355e1a6955888ea4446abc8e93a1fe5146bd451cee24c2367e47d1deacd54b2c2ad226686594f4713b47a4d5eef)
(k 7 10 0x49d1746c23ca78bbc42648ba755e56b4c419174fd5624ecb69c24538e22b4a9288274a953c6d062b4cb0a8d6e2ea778bfc08d7aa9c4d5eaad7f8cd3fca3866ab66b278485893b22d5a0a28d27552ff8c8b14a4334ca7acfccb09f938239fe7ead16249d5a25af5335528f11b7f9277aa9e2efb))))
(br 159
(br 54
(k 7 10 0x1868f1967daec419a61a71d42596b10874a99627d06334f5414669332edeb0f0a3bd5f665878a1d771347aa46291e4188322e2622c51e268325a8e94792b2e1e20d0119624acb54c3da6af1de23aa941841c7496c4de21e222cbb48cb484a03357d854a031d3d5a6ad)
(k 7 12 0x2122a5e249ca91ea20c84a4b47579fec582cac699fe1522a55b1d15e56b361eef15e699567fa2e848309e266a64408711e48d66a742359aab1de699eab12ec8e9ea3d4a3b364aa987b2c7a8ff334f54a95a2b4c3202ff0654a91e4055acd15a4b552f58b849552f587856b3456c9e12fb))
(br 135
(k 6 10 0x2327aac4ef1521db19578b17da3c0e240a755e25556424849dcf55885799b254648ba4af554b2c8c91a7f84e93b47552831098ca355e11aa97aa9c1e290c64a90c28d53848cb5297d91d335dead)
(k 7 9 0x10342481bbc2a4f18e8a7274a91e2ad0f156cae32ff0c37fa121970378847cac46b2e0a15257b2da62b45395b097dc9c7f91e52d09212832ac7fbc54e2c4a91eaab15ed36587f99a52deb2d09d3d54e56c9df717))))))))))
(br 94
(br 130
(br 131
(br 147
(k 7 11 0x2548329c4052b9682549f35a8c89aee7e7d14e4ed2b49880a3c9daa6a73d8ed3ec76a667da549c87ba9a9d06af06f5186b4f8835797613b519acbb4793b53b0c4b9063b5014f82d8de931da8357b5c30c3c93a9da56932d9f64fc2366653926af22276a469ea74f6b9)
(k 7 10 0xb943c3e9ae5cc8d1d2260f6a720d5e618474f70f4cd72a911d57824e831d4cd2b2461863a99a2d72b708b9ca5a1763ecb5fe43c1e32d45c4d5e3c487a6741247395c822e1f41117018eb144e5063ec6f16e83a28a2c458719))
(br 96
(k 7 9 0x89c241bd463ed3ec30de418c322c838991914639907277dabc1ff230c39b8c338c4e6a4dc5788561cf4579861ecf34f9389524eff0e21e52aaf12ac38ca9c3f92657891cf5194f8c30af89c252a0e33527b271024b89d1c50640d1b3cc654ed7)
(br 145
(k 7 12 0x27e6e83162fb07f2f9012c5f6ff0fa0f151a34b12fc4c7f9061464693eff7d88e8fa34a0c559195197e26c508b97a1e49d1953c9d119409624a8fb378484c92a1e5164697c45274559167d9c5fea72120be24d3f3741884a4c8b21245a5e261272fa8c9727df62a43db15271fe4f889a2e5f3553ae43d8b14984a8fa93232834f87fa0d1b25e0e2792369e7b5393546556d7)
(k 7 11 0x425069f1524f95e0e29f61a3c57829a0d3ed70b9938b954827e22b91253b906af62888b14c32e4e22a4c530c29ea98dae50915e4fc9df64ad1b13f276b9ec4dcff23293c2656465f625a8d466262dc11ab139c249f896ac66ec3478426335b44c9d0e64658737539372b645c4cfb24e0ca9d549092273f2756f2b5c87f22695a343d93f95c9c95c65ae97))))
(br 125
(br 98
(k 7 11 0x14653c8d2524e27cc248c9f5d89a93f2339c242350753884a325f23284a3446c1d4609d2f909449a55644484cd42ecfa44cb53eff07b5194e2353e92ae44592722e84a233f3d884dbc84854cfe23332125064b5b448a70de46881444f645cb60eaf)
(br 154
(br 92
(k 6 9 0x46eb69f146459864682995a6d4fcc4538a74fc8c8da4e46ca6c9c93c862e08532a8c47aa49f0a9888852a642ad9f9ec89a2227e7fab642194952361297)
(br 97
(k 6 7 0x1c51927e7b0bb4f95b57a2446a5c9f9174fd2e1b45da253e45d5e8f08ca547fa3285988ff4b9174b47fa631b12598c9c93c2512a7)
(k 7 11 0xf646c9c3d9565691f4f24e9f1562662ba5d5a53bbc25d5a4c54e4c456c251a29c4ba553e2349711978aac449769f03990a890ea9790ab4254859188bc852e21512a734bfc0655490cf62b68094d779ed5a56d2a49ca944899254419168d2248ba4e7b53abc1ed5e1ed5213f3d9dc235fe2128897e9eab2bd2acd)))
(br 146
(k 6 11 0x22e5ca7c8babc15e7b66c3ca392a45ddb270b18488f1129f6192757c642b256541a3a227b6689f6183da3c53a255e25c4bcad72a90ae588b11475594e73848890891e54e7b5787b2823da559aef)
(br 118
(k 6 7 0x7faa5270c3334a2ae5522e5df11061a3e6213b53c84c3429212c43492d58cc4838b198abc939070e33124f3b96b0d2b19)
(k 7 14 0x851fe2be4e41d233fd5225447aa623452b2888833bc2babd5a146ef21249ca93bdfead3a8ff08329dff192332723248e2629dfe4fe22a9097848af88bbe8a19b233fc2a99aaac4489a227129a41de280c9ca38bb41c3cb05fe51c40a8ec3102af04badf21204c13c976ffa68af30e23190bbb2a820e7092bd8280825edf09112af88bbd2b2d)))))
(br 120
(br 131
(k 7 11 0x53abcb916e5c92acd08b2dd5e0be41a655a1068b53845abc8cb0ccd08d2648b57ab4ca30cad3a846a8c1465d871235176534bfc20e764441a6cb1945abc23546cd4a88b282a314628c9f3ebfc8ba56499173d8692047945abd8b2d)
(br 137
(k 6 9 0x1114c4628b2bfe621167d2547f846ab4bec512a62a9e462b4750fe46a552f2d11e2335540456d96621162dd32ad29e46116ad1d48ca152f1d)
(k 7 12 0x11d15b010af3352a25c955cc4445d3e5785c98b119f91d4d44d4c54f9b48bc8c3f952977f888cfc8ec3c8189f88a1ecd30e6e83061cd60687822cbb30e7f1d31461cd4da22cbb4b830cb98ba3b010c34b862ae4cd30e7f1195a3c7fa224451730c98a46ff9687b22e88ae48ba22c30459e62e4b81e4d2ab2ee46ff9a891cd47b9fe2ae1e286ff45a163aa7)))
(br 85
(br 107
(k 7 10 0x574cd96c4480861a5a898993f88cd44c5fe4748da7f352ba4b99b2d8889509fd052330cd6128d1131da2163a1866596c44968858ec0512a90469cca91da53a5e2244492c06361ec44ce68925e4fc88c4e5a475259ba5e12ef0ff515352166226a8d28a92a744947b53a164651535106778e28991b88a15121953325aff4252f19)
(br 83
(k 7 10 0x154c5123629132630f77a544d4c518b1d9193544c9ad0c91b14ef968c5112408c142c76322aa46cd46293146c7425d319a9318ec644a98b2d34bfc0f33544a5a2149290a893f91d1121c66335468550f63992e950f74492e44d1d60a1632c3)
(k 7 10 0x27ec32bc61c044a87362c248098a2249748d194abfc618738488e987114267e464628952fc8c848ed426322a65a897f89f1130f334c39ba0c92861a22719686191a5f9a8af2629197c978c81fcb72128d39cb41a48d8b92f2361335569091093990f2135b24a84cfd5e8909d28c8d22e5a236125f62c4c44d1b1270f3b55e1d4892344c51a2bc7344b1410243d37889e498c4ce62de8957a5612ef)))
(br 135
(br 65
(k 7 13 0x1090ff56c74335da0ad989635b30453bbc11a8ca9dff658ea145395e29c53a66a9116b73b572504994859b55057c1c45c4d1a425138c9de1fe84c646692d46612ef76a542bcb988a124c43bd5f1128288c265a16c8b48c57a263ac50c24ba4e3985893f3729d723bd9a03da128ea26b6a70a6a9cf6ef578b114e4a9dc0de5bd051d57a248ec662725)
(br 93
(k 5 7 0x11ead11e9f23a1de953161225498b15fea7042c654e3fcb723aef3e99a97)
(k 7 12 0xb911283a3c4247d6292a2bd124f51d18a8915e5cc1d1e4654f3b19a314476b68d538893062611d5cc8c1e55e8977c6c23a76abccd254b98387911a951724bc954e09749d7284a32ed12a5799b2d12e4451e2b68f4994f1d15f25779ec5c84aa63191848ca1498b147fa5c91a5a2e491b163a8d538c525c4a86162abc4758ab9838919cc4aa5c5696e8c93162c745794e4bc96268b)))
(br 140
(br 75
(k 7 11 0xb128aad328c11dab128a4f9f41ed026088339d6cbb4ac243587d5d9134588b2ed4e069768fa8325a3eaec58a2d2aff17621562538bb22c50d0258c24c110227e221e513609251746958cb52ac31133bd250b1619da92d2c8b3287b1269d23ac122d0ad7)
(br 65
(k 7 11 0x14f2724e316673115e4fb0c29caf938a72a4af999162a49f8db5c4ed4e13a4fc8e4b0325a2a49f6b8a927d86267111da8ea8a6527649dda9557c1c9b8ed494c5938d7818c114e9189560dbc25582ef39c2427d8a27c9d2c4be14ec324e1a696ed22e426764746930ced95d3490a127698653d6d1245c29e6b091462553e13b5558bb64625a539da45d2c1632776cee0eff)
(k 7 11 0x4249dc1d4d4442caff989021ed075898215e61cc6229518623c6b87b61a9d0b1d0969f50906b1ee3aa72883e88b1ee3aa740b144594e0c189a2c98a9d5e22c458f6a76b88923681cc4c16184fa3ca710353a0489b061335)))
(br 75
(br 150
(k 7 12 0x10930c4c8fad72223bc928fb2b848cd30e0e30c6b22cbb89884a2280a24a92c5ae4fd2f3bd171de44e2eff0fa25f133bce709116d7569d49591d83a2241d8649cef8489f9df5b16c6b22c5baee2640425f353bce7090b741c9ac4e42ff56883116ad12b61aa5ae6516235cf65d9172871144c445632b6186088b58c248499b114680b6a39597709445de95)
(k 6 9 0x44e6a5387b2ec8d4ac249091644d76424ed4a94eff1decd083234b7958a724f073d8a726a8d1feb745880a227b77ae4778ed495092d876c1d1140c254fe46c24f6d7))
(k 6 9 0xa74d48394eff2e489a0ecd1722559b1112a1458a28c771464f95a8335c30a9e6b0908b7f89322d723fd0917311628848fa936b911424ad41c41c6c5c9ae7b0ff42a2d4f1d))))))))
(br 118
(br 85
(br 107
(br 127
(k 6 11 0x20c89999de54c74779531b131469de2428954cb50528619b3529268a6b1d0cd4aa6b09213054692d15a4e53b1d7791d54c8c9192e5490a11b7a90b3114f234e92146d5b19)
(br 130
(k 5 5 0x213190958ab4ca7a7f231152ce9e0be8d34e7f1b)
(k 7 13 0x6682565b3148c4b90a668a1b352b3f25648e871546a3222a42ac42166ead6988309f27f553a93f42cdc48d0659c9496a8257a7e955492d11a96c54a2a3a9693f8ac8c22a6b54c6ddf110be4b9ea3bd4f5253f8a8d33bc77cfd2a4652b23277a5d3a12f3748c539172fc64449223c891a78469cc95a6e7512a794fb4c25d1595bbd5a11548c91a573f4aa359b09)))
(br 102
(k 7 12 0x2631b43c9f9237f92387a0c27e4697c4ba46ff95890cb40f30f4ccf7431113465aa0aa425cd12ca9acfe424fc9fcc62243c57a9f3f8aa35f6951a2484d123a774c84548857096c5d23a784c9fc5f9f83fc8dfe7b388915b92340c7f92b174443ee7f1546b2c5b8a795ce21952a43c87adc81a2a4465a7f48830e6e7f12a445153fd3c8a89588cfc3b848c95a24b5ea1224acb52524b1da7c3d52b3)
(br 97
(k 6 8 0x1f6a90ff4192146df68d11b6091aa704de0a7f4296220b3f21552b31114568646d15698ff8c8974c53f2368cbfda21674f2bc82a233f2428cbfd5295)
(br 87
(k 5 6 0x415114548a9157ac5c9f919448898ba747787abecef8a854bec87bbd1295)
(br 127
(br 101
(k 5 7 0x12d8e82fa74898ccac3051a235f62c452cf644a7633170b1498893f90940d2323)
(k 7 12 0x1628d464be9508d2dd5a4a90947484a351222522242ad2744a95a4ebd477247032fa0c4c9522a5194e843ce65524498bd51a46c41ca52111b41c655a129c0a427a91b98a348da5a90aa428f1b41c652afb09d236428d88ca52176519ac6d09123b7945474a3215691b42452d07194abbc4a9194e88dcc49cd6d1a028a163277909a1ab4a1a54e64648cac4429eb1d2464ba3522a7))
(br 122
(k 7 10 0x10323a3ed3e9712181a2481a368eb041e53e468b713e3ccdc3cc661225c46a336f166a905f4f8ff211531b28654c55f7171a2345526089515b1907344a2a8d12a25ad144aa5f612d4a9128a95412e9cd6cbe8aa3439a9a8a982d353848adc246721d49596aa5670f)
(br 132
(k 7 10 0x27e32b2c8d0ca28b23416069d26e34d43918ef11a328bb2297e6a4662aad1de43e9e4643d962ef2fa54256ba8193f122ad232955988ca759612d4ac3d1b77a1c4682fd3c25e330f4a89ba1e8322e878959ba9c2331595bbd5a73)
(k 6 8 0x9d6593f598812a66e26e29e9f1b77c4477860a1515538b727aa7bbc6890b1959c3c32c56a5a8a8ad8dbbe222a4c10654e8ea25c854555aef1de2b56e27ea79a27554ace1e87))))))))
(br 105
(br 86
(k 7 13 0x26f1121f1d12e8a89f12e44a3c25562a711749d374f91547cac8abbce616f3525523091157787b2431512a8aa7df6af11b4250f9b91e46d4e4550f7d887cdc84a2b2b5bbd41e43d4953cc8456dea46d2a8a9843da6e90a648a92ab1848ef28b371de5392b4bac44de8a46d0a8aa7e22d7)
(br 88
(br 74
(k 6 11 0x1870343c2be6287c643ed2b9393f619af0514d10f3b4c43f8ef3f7d92f4ac21e7efb619af1512748d1b3b846e62af27c8713e7ba7843bbe323bc9f958972ab194c49b09)
(k 7 9 0x87bbc4bb0c4950508d3ba33153e9254753130cd142a9c2233f9293f4563a1264fc561245d114250513246c555ecb04bc767e25e6227cef0ef98b444ed073f428aa92e6584895a128d0be7d8a91527620cf665c9c9fc6c9fa932309f3ecae0ad7))
(k 7 10 0x11b10f8eadc7a848c74f565865911279b4909ae445967b22e8792788a255e9d14610997a1ef51ea8510f1072723687a15ea9f11542b0d4ec121e88a3213efb29b2b8291521e4ba9c87b463a22aa712a88a2aef0959f88d8abed5e26e8323695a3c8793ea714efb7a89fa6e8322a9f93f68bec445214be2aa76181b5a244844cde362248f95c45aea9)))
(br 125
(br 97
(k 7 11 0x11b49c49d2e9f1a249d2a45495599271fd5ecd11522a8d9154164e8553b044688d8d88d88d60c564eb922a8da3241447c5453a1425e3223d1b083194ff3f2be2a95939191059fc6c9fa4e24eaf11f3f9dc551ab1050d2a90cfe228c8ff12a4491a51c7f41cfc3f83a9fc6f9face36037a56232d8388d890a9d5f271724a8b920e954b87f27d06444b946cfe2aa9)
(br 88
(br 122
(k 7 11 0x11a45e37312a6293270f64baa49fa361e234236a2a90cb131b5a0ea2a6c9e2f2d09399425e4e2cd532d8b84bc9c4baa61f2513e4a83ecb55245c4b52b499382c92b3108751d3b9f91649d5f4946c548b92a23c950af93a1f4d3d88346caf25b0f8a896a770f5988f5044ad34ff2670f45d2f19)
(k 7 11 0x5348c8ca45d2f251064b50ea6c544194e0a99fd454d47c1423315414fa49c29c8f9893b3ec551a4547b11593b2cca4550723283cc48a99422f318ca0e834aabc4c4ef4a9279283ea832782898a3657c9c25c57a1ccaef29e53e922bc77a2e628d8aae442883ce52d16596cc52a2a29c9f4a93040fa8d2a67296c8c12ed193c660aff))
(br 79
(k 7 11 0x25c791a253aa4c11053e8974a98218446b44c11179ac8443cd23ec655a46441d4f0554bfc08393a9d820f32712e448973cc843ca363e8e66114190b055a1ec36a447323456a5c41d3f7f8e627e9bd6d0e8354bd46588d2a506255272b87aa2aad106953fabc30483a464e1e41f64f0538905455524d51141483bd493a9e22e6249d4f60c551ab9)
(k 7 11 0xa92b434443a542366aa2c855a3452154bfc4546888aa0ea79551e7b54b344aa4248511455de3f87f166ef2b8ad32ca715a7f0caef2a4f60cd2564288a0b3f09588c1c45e6a4452b310a4c9e422427b22ccb98c551aaf))))
(br 130
(br 70
(br 131
(k 6 10 0x16d2aaf22a29e4ec304ac9d62d715e6908ab0c91bfc8ab5d622a487dd52d689f416f294b5a24ec8b53a441534996bd488929878a4cec3dd3e2a14b4ad265b2829e9ee4eb9)
(k 7 12 0xb9918d160a0c7a89f907093d56249cf53fda20c31cd630924ef54787fa2cb71fe9322a8f22a60a0d732b10fad9278a85256268bfc9eae646a712d4248d87b1ac8393cfd151225245f0be7b3e94984c8d6225c49d2649cf72345572d70b124eb991893ae62acb))
(br 84
(k 7 11 0x126b90f53da3c8a8b991a9c5c8b92d8d61ea8f1eaa72544eae4f60d19695e9561c1c2557257986b311921e43d4ef5ad8c33d66e1acf53fc3dae4c3838953d4ff13f4a966c30fa4eae656971fe12d7ac3d662c4b9236c31194bbd66e13958cfc47a7e13b274fae4f509f9fb0c91a7e46da2ff9586b1ec93ae44ee5af53fc4647d3dabc93895968af99b0e0e83)
(br 91
(k 5 7 0x9911541d7222a93c1d627d12b49e0e25d1e2e56625d969d)
(k 7 11 0x16657a749b9251af2326f1b41ac459813ef530d4e85609733519683841cf24ba554e35ccb107074e87a8cb4f98620d3aa7608d741ca72bc3892e838839bc8360a7495a0e53b0c3e8b89f47aa564ac7b83a74e29f5c8d70f65dc1c4a90938cac1f67a658a5cfcc19b89f9ac389ee0e122951f4534fa7195a0d63270a77f8a7618b34e93741c8d8958488f4e90757c9c91bfc6b9ea84a5d6319))))
(br 135
(br 70
(br 83
(k 5 9 0x9115e95172464909ec2b6768b57c541527bad858cec2c4f74f8a92d0358f645ac69268c760ef5)
(k 7 11 0xf516e892125cb048f24e2bc228da54ade762a4b12544a48f9dae52627c568f554adc5892a933588488f7aac4ad11549ae48499a8a82fd6deaaf3d91d0b14ac2456bd47a9498aae5170716220e449833b5b915578ad212b122aaf3d8214a1c555b1d0b14ac248aae51609dc1d2aaf053cef23aa94f8aae526ef))
(br 65
(br 91
(k 6 8 0xad2e447552cd12e4fbd4ff1264f857aa4ad264b74b0b92c4fa3d51556a2c2648eaa4ea25aa97a82b63a58d0c608a49f46d58c1e2b3b)
(br 88
(k 6 9 0xff3d49b8a71c452dea6b1ee0f271fe20e858e91d4944a9073ecb5eaa9091939fe167252163a276958493b50d3725a9dacdeb1923249492a2aaf9384e95e654548da163a2828ca5612ef)
(k 7 10 0x49c438ef668255decd9dacc3bd9aaf0f638ae47a99a3d5273fc83a327acecf63fc92ae492b3682214758eaa48a868c75de59841cf6cd3fc68c75529914e2e4e21092bd2a909a2ad8c94317266cdc57c1c968f68dbd5529f)))
(k 7 10 0x498bb464714fc1c5ca322e4f52ee4e24ebb4c842b0526a715e5d8af2e526ef0c17787583adc19a7aadd762ec7a8b18cd6d4e12b091eaa91720739bc75eab709d3d84acb47a92b095dc9e0e1d4cd3d4256122c5eb190b9336963d421cd71dadadd662ec588873d8ad2e5164fcb95dc744ac2424d525b9665db35de97)))
(br 140
(br 70
(k 7 13 0x93bbc29d2261854c6dae851de65896cc586950953d491568ef3d425d1e49c9748eaa9558c244d4f55489d106ad06d0834387338a56aa2149568ac66210953d6c215de4acad2e2a432c95aaac646ff0832135b3bd623455a1ee9111e5495ad71a254b0d0a1162dabc588d154b0c23c9dd5563094ac1c1df5528e9da3d621172f11e57cee0f15)
(br 75
(k 6 8 0x30cd712d25ac34ac9c1629593896a558613e58d2daf0713a5690a16f2129cd77a90730cb14abfc162f54e87d5685dac52b09)
(k 7 11 0xaf5993e9d09147622505fe30ca23d47d40aa49a848c25ea8a84ae4293a36ff0614ac251502fcdcc2f54fab435c7bc747792a46d0b3124a15e9d256ab2788893a743d966f51df150efaa89d8a48a9663947a56122bcc356c2555e215af4b1154795e425df3b8391b254f511d1af313d53a1fd2b5510a2bb314ab45feb1)))
(br 75
(br 150
(k 7 12 0x162d70b7938b327e2557665c9e6e09554865cfd6e12aa993b344ab0e561621d461a55532b6b89135ddf11162538b316646b066a4acbb32e4e1672b13acb5b895adddf09166588cd162235a31d5b861acc445aea93a8c12c4444b16baa62a13e58c9c345628d162235a2b70512c4d629cf6a97a8cd0bb93952c31524c4f593ac52b07)
(k 6 10 0x3fc569622c4cb090952b61235dff3520e3d97629c9f65c9c5ca127f8ad2e49583895c25ae5388aae5968d1ae4760e474d709590bfe56a920e2b4cb2444a94545526b9126d7889210f645c75feef))
(k 7 12 0xad2e422b2f53cff5ca4c6689f5c89f22b3f848a92b433612b97f89f19a5cc4412b554d55b099ba0c212955895204a9ceab0956973070cd0cd49b455258848516ff5688ea0683a228aa4d72ef15a1fe778ef8aac48aaa5263bc47509456924a9dead20ea951b5c223034553e4451558b2c548b981a12212d74a91b32c48bfc88b5d0a116b94262aa7))))))))
(br 130
(br 70
(br 131
(br 91
(k 7 10 0x7d0faf530c1832b2288330cda1f4c32d82a63ac31f4d6a106b379322bc35a8cfa3d51345b143e98645ae402a4d75b96c758649cad8d63fcb4fa20c9994996cac41a2d2249c20c53d3fa59aeb64ad4b3fcb5ead1)
(k 7 12 0x28c7b0fa48aa437a2229dfeaf1fe538f5244345fe7d54893578931f4a73ec8b5ca7c29d3b358a74cd16455f622c3ed5e73b589135c34d4e45ae6462444aae62223a899ae48cf63d51d44d1654677490fa458d768cad264cc1ceda8ea7b2708322e7e1ec9929cfb12a8ba4cb5feb115e2a49993b5464ea7266af2e9270df3324499ae6224ac2a4d653cb453c9c4accdfec3))
(br 96
(br 104
(k 6 9 0x21337186fb44c4fb5c84893c744fc265610f418ff43cd6a189adc0b79ba0ccb8e827d0f9ba0cfb8488da66fb32dfe27f0943c3992ea5cb626ab)
(br 125
(k 5 7 0x44c5593f0930c8a91584a265ae4eaf13eb90ab629960d72b5c9274a539213194b52aff)
(k 7 11 0x11d2e44d646399194fc2427e6ac305bcdd862acaf62857c252a24c8b30d722e5270de1733745c744d44fade4ec30fe1c55e4d53e2dc6f26a4aa7e6e13f279fc25072b093a08b716ec52565a08317d8aab9a857b14b9255161fe6b2e42be6a4b5fe9561c4c22ab945895a542e49595a7e124d428e268cbfd86d715e3784ad5f1d2e516cb)))
(br 138
(br 140
(k 5 7 0x44cc31355354f0905391eb18491329b2b3eccb57c9c618a730c9ec2562d7)
(k 7 11 0x6296226a88ccd5e619734f0c31294aac69f271274d6ba16f7b49d35a79274d6c22c4af272a928e9fadc1736150cd4ef130ab30c57972618be9e15650963091625857153c9df62e497a4eaf658c32acb918646e12b16bcf422d724ed1326b4f579868487da3aaf276a7ae48896ec315e53d722bcc52de12719f8c5284cb0a92c4a14183eabd967f1721630996857ae69a9593830c8b24d3eb921261ac5af2b))
(br 145
(k 7 13 0x2c52aff4248490927ed17f8d126668c7458957099ba0c12a4592d5597e9e25ab12ae1210617d625b89f97d572d68c4c44c96c244abfd6227f0912a629a2ff55bec0d2ff4750e206d11133fac4a93eb2c8ca264d47723645956d1488af9527720719097558ab48b45fea714e8486724c4bcb5a21267b1fea7a648ca9c538fa4b63ad11498ea9a96c2562d725653d2b8e81bd97331163da9e7ab9)
(br 75
(k 7 10 0x5591d3fc7fc3eb6a70b11a2ab35ab6d717243cd17a9aecb2322c4b94664efb0957f9ea23c5bb2e3a13f4a8c31cd1eb1849271fe939e31d24e8ec25732b21e32e4e172932a65e1a32f4ae5a1359693584cbd0fad861a3c54a5445ae455b467f13)
(k 7 10 0x2bcfb35c58933424d15ba0c8998a344955896e8b2265095e284954e5621dc8354b0c939f6475a23fd271475895265c3dea4bc2c5ae659f7278c88cb5c548a934556ff0cb2e55f27958558ab3bbfc4889584973110ff4456255b5c588f54d45895654bfe36424b988bee7e7b))))))
(br 78
(br 91
(k 6 9 0x6d11d5cb04558da6092f130a35087d22d730712e202d322e0e8f127408994248b10f8eaad2249d091bc8b5cacc3e884bfcbe5989f07d4fc9c3ec3d2ecb)
(br 88
(k 7 13 0x25c8888525e275d26e7a9fe48daf031063d827e5620d3d65c24990833f9694a8ff51e561fe579c47f9febafb9683dcfc3fd0707147233e86d18c6b95e41cfa7120e59a84424996ba5d272723a7a8f53fd1624ef57d92b12320d272711f0325e1214220daf2341cfb1903ecca659ed075783da4683a0cfaa90af658cb3ed075c89fa0e0f74f919f44fc9591c95aed3)
(br 85
(k 7 10 0x2cc7f9eb03097c9612116275d1263d4af998c125e1212353bfe07192a489a06424f51014a9034093f54bfcf659843c3fc4dea29cfb7f9a440dfe14e4f40dea8160b14040d3d82f5538f565853c8daed3)
(k 7 12 0x1071ec11e53c9c53b4e0eaf15d319063281bcf6716b8319e4409bd5e20c8162acc4b8f6439070cab357aa4629ae4183887ac0c34c9d8a6f1ae83045b5d82d3538cb35c315f66bcfc6292a41c1d5e182cb3ed0710649aba710229ee4e41b157210665bfc87196af0f64bae5529f))))
(br 98
(br 76
(k 7 11 0x14f1541cb320eff059a462629c32aec48ace1214e80c8c5b94e5dc1dfe41c59a1c41d4e5d8d108ea7d4c7b4bd669126cb43ee7e958d19e9138a89f4bcff094a835d5dc4e0e14eff3d9f4598d3838b30fb07a081de93231595269e95c5495acc9f92da0c1e021068994ea4c8c5b97634d4f0715b4190f43acda31d)
(k 7 12 0x7d28c3e92b28cb38ea4423ab34981edfe84cb52aab09a4191d10e579725d15e7a9b5524742ed4e6d1f61f66d53b4d222bcb90699a54e3eccb579b4698fb41d5e20efb7fa132d4a865aa432e46a725e93a7e32c4fd2796bee460f74f4ac0ce21ae69ecb3ee2a0a73daa4b92be0e6f047a7e815487d94c91a2b2b5ca0cfa9f))
(br 74
(br 150
(br 105
(k 6 8 0x3d483a64c31524ac91b5d56d106fa7a7e5393ec113f48cd16b9f61ae1b55f470ab24c9f6bc8e562bc9348e0eb1)
(br 84
(k 7 10 0x7dbfc48967133d4d110e5783da0ef1344fa9906d57891a227fbeca74891314f0f7a92320cfab10ff95a6ea78fb4dd764ac9b848976563ecb3a7c467e2031529e7aacc2ea5e261ec97688ff226689bc37c460ec3)
(k 7 12 0xab1eb2f27cc311361b0453897a7e7b25d56d1115578bb2567dabd3e1132eb05867f1a22860e41d5e10e55599072bc32cfba78d19ba56c14f81f695dbd5e5383facceac129e566568388f1ccff22a839665d2aa85861ea651f46d12e7128e446262869e9bd4c2d8d653cf60f6418d76f2467f51df641c91c4d375dcfc3f84bc2491889fe20ca14985992f7912f69a3cad6327)))
(br 62
(k 7 9 0xaf17638a7c838a6a862ac322a4548ad742ecab4d50895c54aecfd0741ac4578ff61889c55070ff8495e41cfe8358c6468a8246caf236107aca862b3f61857a0d62a914d4fd074558613f2324683b4491cfd62d3)
(k 7 12 0x579fc6095f27464d323232caf549a6ab2228a8a12bc95b042a8ee4e8c93f4bc3ed4f2741da64fca712b9facc3793f34cf70754b0c60826ea784c9cd315e69aa469619094c8d309ccfd5269a44418ff51e3224da709588c10284af99d649b9f6838a768dbe4e6984ae7e4ad5e6997552c31a6619ae1a69124e4e126d30fba39271984ac69a6d)))
(k 7 12 0x1829f14209aa9d3e49c6d8258cf4608c12c64e09f5754ec169881166a12c5531d1075d9860fe8327e426560d73f89a5c9f8930aa6b2ec5d94c7f9387f23a4f9865dd6e5b075b89f41c65a5c4fa055221ea38a99fa0c106b72a65a2de1e25aa127e8393c1d627d)))))
(br 102
(br 76
(br 138
(k 7 11 0x50c1d3108323e568389faad971122627e46adca90e2ab2859677c8c1ec4695523552cb226ab12e3bd42bb9f856aa42ac8da4d848399711968ab1294691d5089ea3622cb57c3c236c24c461a86764c4a22a661a841dc8957a364218a569449a8ab6289f91e7b30d532d0ab2bd96479074aa3622fb)
(br 142
(br 131
(k 5 8 0xad2a425a7baa507231525b8ad3d88f5dc3ca121ec5)
(br 135
(k 6 10 0xab23c32d6e89054b2c32d6e5dbbeaad1286899dead2142dcee479422ecb744810644d6d96b72ac479debb68c945d9561a28391912c5)
(k 7 12 0x8f1dc5ba2488ab41769f956127fa84889ae65822665a767e7ba6f119887f9dd2eab0ab2de7e4191e568b2ab4225eeb7898831565bc4c2dd12cb7fbc44b9352dcc5559ae77877996ff11b134481fcbb7fb2c3dd219ac4cef5093f2563155a24b3f27ec568c449f98a5b93756c249e83ad54a927ab7688b78c3133bd5a25656d04d162bfd0723)))
(br 154
(br 145
(k 6 9 0x3ec25496a42ab0fead7dc5c778b71fea78beab2ed970307fd048d90c4c7d96e284711964a88d50d3d5635c831fefb1ae419427dd0d5b09)
(k 7 10 0x1214248bbc44de428988d8d811b6390abe2efb05dcde1255865c45e2224579ec619173dd0c2acee19717445a244a35f73f11145d961970940c4fcdcbe32de211b210c323643174445795650d5b097dcc42b5f611696a7f21898830ea4f8759fb2c8f11396ab62230c50bec3b912444aac84969f673569d61297))
(br 136
(k 7 11 0x55b451ac515227ca1c8c0e2a9958ad0e2aba19ec99acb074a87b20c8d0ff32c5f9f8cb13f8997e46ab62cb4a19437d8d74dcfb988cb226ad1ae2acbe952be4f93713f439fa0e462545498afb838838a956927689d52f451f6254d1558bb106cb15e071b29ed52fb15e5bbc42546b9c4f6ab9f8950f64f96e3455283918831527723d2f25)
(br 148
(k 6 10 0x65c5d231e21565bb2cd73be47030b7788f14b896bfcef91c4c0d11dd97255b8418eeab6285d95f2577c3c2de5a4b4a15d9272bc3a92abb068d15553aadde307)
(k 7 9 0x2544ac4c4b4ea12b2d5151243c4ac4c2a4b789d167e44c954f44de067da274591c8424e2b5de953165b0915e48c44d1c3c55e5b956f7899233c4ab81877abc65add3d2363d8b73bd7655857bbcb72a5974f0cb5b889a0c775588f32cef5db461f25))))))
(br 70
(br 85
(br 104
(k 7 11 0x898cb8bcd49a98b1122eb71136b996554c5419552547da26c50434cdfe31499ade9584cd4bf230953fd0f1099f891c25ff3513f628a1cfd350f34d4ac45f6444ff6b91123a7ac3c4d6424d6228ebfd967b04fe2687b2cee2268786b15e232d1f63fe224fe26204692467184cd52a97)
(br 101
(k 5 7 0x11d18b1115f15142389159591d329157ac5c909ea44e6a226a7cfe2a4d53d0998ff3fa7c5622fb)
(k 7 13 0x4242fc4cfb2260ad97e9f3f44df715090a52ff1eb0945461a2b11262a7a127fcd6563d47fa7f3525e2620440bd450e7e53e2b1115e48dfe3fc35cfcee44deb357da54889238488a9fe1fe3fe7e5184a0e5626a8317e264444f6232327eb0a23157db148a84d52b11455162228a9ea958b88aa8488881246619aa5612d7)))
(br 91
(k 7 10 0x13768a0e832126891e424d1778838396c18aa309f848a918a9f68a0e472b107344a91a4a09a35b87841d46c5789ac4dd06456267784a5e2c5838833fa2c44513789354749ac0c62c46461a355030c7512c50d196a42f587854c8c57c3e2acb)
(k 7 11 0x8f1119bb5c831173466a8a9eacb20e3c5ae2428ea2a1035b7ac3d96af0c54559608b88bc445d97239590f7aa0eb9256135ada26264a60e7880bf179ad6c45e6a88881444fe957d9074744189789a0f2d0adc6c3f87f95e89adc85159a896a2a9588bed52c3)))
(br 136
(br 85
(br 98
(k 6 13 0x27c851a20f6534a7a3b3f59cb5029d041a7c933a8a0acc7b27d02a9166344f60ff02a8873f9690a39d3ca6256a7cb5a27b4089abc422653344be3d88b59cb4d295)
(k 7 11 0x1865d1d41674f2e8eb351a29d15322cd196853344f64cd861e42ce9e959a32d27ef19aa54618ea30d0a329960ba514ead14e89110a9aa2a692426889f9a9d55a7f04963a811d56624a3aacd3a4d51509bb45134b9d55ab70ea1dc810a63b9d48a8f64b9959612b1de4a5d1f6751861ba262467e655990f1ec89829a1e7f414a848c4fcdd33a2899cfd1b9a9d5a2a9))
(k 7 10 0x2a468b141fd5a196d154a5c838951064aab4fe2b441cac4952acb41d8af11254ed0624aa92449d65856c54459963448b32cd2651662a5962ec8b569452a5a2754b85d8b3459969114545ab5e2b70fb59859bed522cca915e54bed2ac3))
(br 142
(br 85
(k 7 10 0x4eacca12b46894256c245095a3bbfc44ccb21542122689a55b351a23dc68c3d661013487ba1f2540acd3a0d132a5a91068acd2e7556adc3b84d5984ac7792acd155084bb2cb3328cb186b315587b44eaa90a22cd1354887aa6622cc574d2ad2a6022a49d688770ff3da7425b012824b5a30f4eacd02c5)
(br 91
(k 7 11 0xcb494568815ca2c3ac243ab44484d115281328a912254c1c54a2422e02ad3acb4548619888bd6e4248841a7c9712e504f35b688bb112cb152176658a98b7116627c9d3597622497659a35b4084ec842758a812444f8754bb44d30f10f659665c90f21e8f0d14bc4d5af1)
(k 6 10 0x1e250b2cd7177070adab4a16b9973508550878b5c83569fc21ea192843da2833aaa44495a68b145995244c59977270ca405079baa542c3)))
(br 148
(k 6 8 0x41cc315ab716f0f13e5b8c513eb756bc445cd1568ad5b98aab0f162841d1593a858620e9f2746593a5ca5cf15b889acc8aa847a93ab70531dcd14ab155681)
(k 7 12 0x3c422aa9509e29f2128a8952ee2607a9fd2ab32bca97d9e213744c2bc8fadbecaa8925c818f5898f784acc23cadabc957dc5542c31f648e0624268b2c508c31ed474abec29e7f7d8fb7aace2e25c7aace26154b324690891da43da472d68a56121214a8c350bee2aab))))))
(br 122
(br 88
(br 70
(br 138
(k 7 12 0x5242de9245ec34d081b096f29109a3894b5e9e2bcc329b0997c642dd96161a6c1c4795e9fb2e66041abc8fa39265bb2e2e458af44c4b2324b527a497425b2c3d8af499174f53c3c12b27a68af9492911f494242a67ecb2e227f4d4a88f29c96a56925da38478bea1127578afa19534ae5a1fe7e29c5f15e4591f4f8bd3502fb)
(br 131
(k 6 9 0x49c206830947453612fb14d98854a9c8b3463b0f23a2de2e1ad2b1ecfb938539a31d548c322cd10f645895619752e52c7b22cb59fefb16e7fcac1fd5b5bc5ce72d)
(k 7 12 0x45c93c24524d165c3cb70aba492d4a865c3da2ff11b7f847c0c4abfe3212b274645351b4fc54cb68f171298d92d8cbfdf6152a68a9ada9c8c87327eb2bfe6296bec549a2259fe49881d363296830a7e8114ea93463acb879ec7da268e93340e3229cfb1171914f1d87840d054d11f178491324cb71f66b94eff095619ae5d12a6b91e689ce5a97)))
(br 125
(br 127
(k 5 7 0x1530f1531b49c8d91741e4f292365764f1904bc4cfe93a3212e3da55532d)
(br 64
(k 6 11 0x1154b496a2b29107969fc0ff615089d5743ec2412f3f41cfe60cb68207b4b9072d1427da6c9c96aa45768225247cb449d0f419f69b19)
(k 7 12 0x839f496aa413a1067f43d2b2d09f9fd067d93971256950fa20e5b5d8c9152329d4b552054a0cfa56a3c1fd5a43c8f2a4419fe5a9529e658a9b2a7473471424e850d35254a52d4a892c25150975662ea1cb4fe1f4950b32ad043e92b2914e43d2e2529d1f42aa551e25459896a74959fa0c4e90a53420edf2d4aa5cff479389512a18d064bc3c4eaba4a9fcae95d4b54d4aa3e325d)))
(br 85
(k 6 8 0x68c3c94cb421281b453a45c96c4cff569fc21e9596aa42a61e2532d4a889a5cc111789acd3a0be9514e7f12d8b89553bfd5b19)
(br 80
(k 7 10 0x1074b49284ea9b258792996889a0e7fcb4ff432121a31d8385dd351d878810fad1212838b325707a091794a565b2711d83868c75258787d1613ed74d196adc2bc5f214ba13b6ba574d3e95a0ba954b88ba4eaf89d24cb72069e7f09789cbc4a91d40c3d6719)
(k 7 13 0x2ba7d27449e9a4ea0447a544795f1309d24cb74f84e9ecb347c0c574952fbfc4890a4e89d38818eb68991e7d2b4408e29d09347a26958c90730448916ad5b820e65cb4f67d20e2cda29d54c3c56931283254e8b72a63a212d72cc8b344a38fe4248b5bab47f8ff1c64e54a565a22c17d666ba74aeab41524b0f65da388b7fa563297)))))
(br 70
(br 154
(k 7 12 0xd145d2127e29d2f2d19646d4f1906594f1755855a9cc31e51b8c8c31872169c0c8b8af29cabada7e0b756956891ec30d4e6d8189bcfc98b4e4e0c2ad2e52f090a98da124be5a3fcaf46d0925f2d55836b0e7e15b2d0d196a12ab4bc4c153318d854a24978b854c6c4292e10e6b54c5e7e2b64e67ea112eb923698841c5d139faa5865353125d56fb)
(br 142
(br 127
(k 6 10 0xa71139f92b44ca783a8519116538b91210a331adaa4a7152d165c3c8da5a899ae658a145986524adc854e1ae53ccc4f6429c92e98c3da2ab)
(k 7 12 0x9ccbc974545087f56d6f3f1a222c35916c307f2a93ab7908ada842a542c31a22828b9a27f0b620521272d12f8d75b50ade5a2a440a84458a1a08b92b6a16187f0bf5b2b6a968adda70715a6891e22e0e56c6b22d4e2bc4ba2ab91261ad02a93459632c8b1264555f40a9c25d02d1558912853119647907b78309ac30b2eb7410da478a7a4c4c69e57d6d971720eb7836a0ccbadb456f0f))
(br 160
(br 91
(k 7 9 0x20623e1f372328193f84cac15e6d2e49d87b2c968b6c85270d72d9f89d4b52f1315b9085687f1ad424ec85a615e4e91613a6badc861e1ac689a450889a85a27f15a1ac9fce48ba42735081cd0652cbea168d6e5b07)
(k 7 13 0x49d031730f21f0724225e5a8c95b3ee1225ccb8195b25c57a261e56c93bee0f7d04ad066b8d61ac957dc9e124860e27e83c8453cb61f6b0fb41e42172cb87822596af2b632ff10940d133fc89cfc4aa722be699ac90bed4f07508284a783c8572c32268790fa3853d25217f92d43d096287fc854213b2142489cb453a5d4d40832e0640d217fc5c4bc4c4ba5a4b4ff98c3da2ab))
(k 7 10 0x4bc5c8bc648b9a61571730e330312f96c4c969a71518630cd15b8c301aeb6c3509a2b79686f0a1619a2b769c1c2b441abe2a8384bc5c2be4f1541cde1731515f07408539726d25d077f8a106d5091741c9cbfd4eb96184ba2b172624bbfd56fb))))
(br 142
(br 85
(k 7 10 0x15e314a92cc62b069f2d07f60cdc18ad10fe1d58ac196a2b2f16e99a322dca916ead182c596bfc408ada9e22e26b30d2ad5b8852044eb2da627465917599a2755485495d34cc422e925c4d2c134468a2a4e5662153960a058b0f)
(br 91
(k 7 11 0x1270c1122609a2691968196a5c4fc673591341d3a15b5556590c1c2430744cfa41d136193712e1ae0f5b4ae2f2d3aa840fb414e8a1275022e4ad186a1344ead3176284a620ca160865a5c25d5a54982830839674190a8450b46b62cc20d135093a6b18a4ea2ccb1662849d3589765d6d021728325c4186b4b9225dab4658b31728b2b6cb4ba74d30f)
(k 6 11 0x2b63fab4659a2a905dc9c9baa60ea1464d30ba409265c9521ac932ed1e2a4c5838c534c548c16998a81538a9102c514ed365c3c3063212d3aaa47fc65422a450a05a6c3)))
(k 7 11 0x22e61adcad15a5da0e26b2d6184860f2d5ba84455075d83fc9c4c64f1b41d155689aa8586fb0a18aa0ed325a24268a5c486265bacd3a2cd31144a156aac5597212ec30d34f96e5d1b422b196191315b96c1d6e7d5082e5f669a7cab629192dc5bcfc40d8a5bacc2856f074e842519a69742bb19629b4599132ada21fe8993e9734d823ed1362cb66a81))))
(br 98
(br 76
(br 142
(k 7 11 0x8aa2c2d9162232745596b70fa28ccb48a9c5b87b53b445b94e23c34646a714f075d8cb468892b6ae952ad24644b45062b4d10935d9e468a364594f345768759c3c87a4648e6e1ec445319a9a2890a720c77918cb3bd1273236998612ee7e276624c5015c4d1212969cc89aee465f7faac779962b487d3cd153888a12ef3d877a1e2a22ca929e0ed3)
(br 127
(k 6 8 0x3ecab0cb879077dc444fe120e6ad23646445097dcd443eba939769a92322691aac4264735808bb2a4939522ad773f1525dc1e232d)
(k 7 12 0x3ec6989f7dcd49692d6991b1107d9290f3ec8d8a80bf3f5d9128a8ad90f5da1d66fb2ac246228d96c4c43d0e3992721cc2a4841eba730512ce924ac9c7d8ef55aee5a0bb0715591a7396a56220b324e5dc8d158091588cb49193148e6e2444f9cdf62468a9cda6ad02fd0cb71f67788989aace62dca748a366b09)))
(br 85
(br 87
(k 7 10 0x3bd13a0982891358e89fa27352e92b225524a8951259faa53b110255f74d2e89fc453a106659de27626898ea047d9158988aa228b19717988cb07f9ed9620495a266141c5c77a268b8e8389cc8e9319a9843bd139ab04465828e8fb88c56128d)
(br 127
(k 7 12 0x4b44089d34ca44e84d5174fe5a8727c9685dcb67e2752da69a51211242ab45693b3d12a409532d3dc445387368898a7f1113f44b4453cb429cd198cd4d230461444918c1ae923818ef4392339cd6128d10a409093451242499a12d14688945c46b4484b2c84bbd0e1a28d0d14695d2053a5f10a2053a7b1a2658ee2154ec121e998cb25b138b8ef848ef68a24d31d)
(br 132
(k 7 11 0x2544b439cd512ad27420c873a877c54bb176d11de734493b1d226778c107bb062735476ba14f89b051d4462a1831d1133bd124c4c225e3ee9f2311313388833bc77adf1360cd44ac442fade77a2243cef8eb44e68d)
(k 6 10 0x4e95b2913a1674f3bc5d9533f96c4488a6a8aa349f8c1a791b3dc658bb2a4d189cfc8dbbe2213a3bd3c3cab60216e89344c10be449823048968c4c2a526b3044a4e4a24d162748968bbe1f1d))))
(br 91
(br 70
(k 7 11 0x22a608da68a0c689de3bd4645c8c95b09091cde12d14196c9194644cff23a8ac244889f84868bdd097f95f1941cac12b39c24b94f8c14e83463a9ac248cbfd466b212899133be2a1e2b90e678cb494c543088a919ae9dd224084f9cda31d83839a2b0922b0f60a2c5c87d7f91d22d3a3c44453598c642e31187c555ecb)
(k 6 10 0x8909a56a4427cda45d224cd173455b1113e810cb4e89f2b506091779966d1129f2b6222b49d2cc4493e3455a838ec3c7f95e5c8bb22c752bc9f4895af1))
(br 70
(k 7 11 0x1a2ff183091075797215ef17fca453a1217c98a0ccb5786594f2341d73110459f707578a77fa12122a720e7d996af88cb43ed5e3ed721961fdf6af04acfdf7090fb95a0eb988c5432c0ff1593bed5e2bc6932c48a9c48bedfe1f7111f7155c8732bcb9173370e65ca3c4990635916a722afb84cd43455a5c8d1112af2e484b06562e51e11668ab4af2e60e2b4d11ac8aa0e8b5391525aff15b44c3d971d)
(br 105
(k 5 8 0x404af15f292124249fbec2de893693acb57c442be564783eaa59624660a454f1d)
(k 7 11 0xaf2e50912d7f95e5cca417669176919688a9fd5e5c8bb45613112325c8ff948d129c34bec1847d86d969a55b09262879170d33f7dabc36a7a4eae6221a4c120457a2430a2234982ad14ed1089348a92bd03198ea0c2eca77f8fb5787d94e56bfcaf948538912b456cfdf629e0eff07d90665a24952e95aaf12a4ad3d36ae622f1))))))
(br 86
(br 138
(br 88
(br 67
(k 6 9 0x4452310f48d6689c9c91c6422d661170f89adc5b87d22e1e2648b91bbc44cfe8c93f2e48308314e9a95938a6c9d2944489c8ddefb)
(k 7 11 0x11e77bec5ba4634cfbac8418fb4452b274bce709116849114a5f6b905f2562e2349584b5c48d11468835b860a0ca70c14fd06fb9388c9a6a72321ec8b69c1cef27e9392777bee1243cfb3c48489545a344692ad35c81f54653a34a1212970ef84aac4ab4daf4d1164b50f3c4878fefb9390948e323ed197788322d6e1fc4bc25aeb3))
(br 76
(k 7 12 0xfb12f96acc25e5a2a5e221eb321eef43c744d6022cb2d9189fc75e223abb2ac5ba2e1e242ef091778d246cd5f71315512b41c95bbe232d48c9abece648d2d5991148c2848d27e6afb43c241ec77a2e1e41ca704ac468644d6e8b152b3788ef07b5491a77c443288b4687f2cd43357d87f1cc47a0e4d5f6285de5b2229aa62a28fb29e761425bcac7b8ec85a6af)
(br 70
(k 7 10 0x10f1f635da72910f8e9747d94e6bc8c306122bcb97dcd420c4abed5e1a67d986126b88b5c8b953c441de3ee7f350fb4ad2d77c46123ed1d2de9f9f7358981852a5388b29ddf116baac2be2e8490722ea7ae488c25a612d77c255644cb924516b7)
(k 7 11 0xd71a64ad2d7789191b2bbbdaf111093a8d769875122a711196c25df1d1ae1821a6032d2846bbc48491e539aed38e85c9f6a91aed310e3c44abed5e6b9fc28a9e229f09f15e1074192b77cb612698884590f4b52e558b9699e22b63f95687509d4329094045d95691969a63ab7))))
(br 154
(br 85
(k 7 11 0x8329cef0fe2f9de44c8a116a7212ef1ef13236116125f9b884bbc349fd66910975992d46c4b8d15dcfcf789845a232d46d0977a1c2de611cc4fd213087568a5e1225c4b90b3f88b5c918ee141919115052e60cb422497ad8773f94146c86260fe452424595448a354e0c268a35ae4ac84a375b2833f2428dc8ddeff)
(br 76
(k 6 10 0x4ae236928689cfd5b06bc46d29f9135d839c06b6651769f8d74b8af59a8426e832ccd729e121de8b1de539ecbb7f877994154bb39a860323246ad84512f374887b57890a5c9fc45aed3)
(k 7 10 0x919829b94e1cc6b6ba3429dfe235116ba1449cb65c9fe2e41836f39c266e47856e1297284ad93f88b4dae750aea969113748b4c4b62e3fda29734859c2444d2b8888b80cb42cd0ea1172d33a88ba12154c289212d322d1ab7)))
(br 66
(k 6 9 0x8b838832354eff0f17f8a788b5c6987fd05de21f1934c48d4eef34835d1653c4443a921de7b3048a3be42ff46aac918a125cab7f85555d7bc64ef10f918a788b4cdab1)
(br 58
(br 162
(k 6 10 0x17709345270d74caa4ef16641a26778b7a671125645c04b196adc7f9133fd6e1214bd044bd2b4bc244252ed177aac4064e1a3135b90144d52f126e808c109196f3795a5e1215b6ba645cade0ed3)
(br 178
(k 6 8 0xab25cd3226f11a7491de222d769883a27175bc842cd6e4caa42dc55bbe46698ff99913788972dc559164bbfc548b35b89777a1e1ed1)
(k 7 13 0x69a4625a993796f071a25c8de22c59b4445ae56f0f0b90d32ae7e22e5ad7b7c4405597c831068db7c8e861067f35d339382660e7312bb795b26f2b4bb5da61bd1106fad9cc69a22b10e6ab77855ccc5d8fe3bd576f5bc2483a2612e78a2c688feaba184197707938bb20e95a0c56e26ab5b84ca5c4592f232addeff)))
(br 50
(br 162
(k 6 8 0x3c45992ea912e83b4c788d14b89769ac47f8d18c9a627491212689169777aac345224c877c049f9df1315b898bb4cddeff4b8f7598d10bb90848b465a9713268b4e0eb7)
(k 7 12 0xd31764bbbcb70e64b8d1918909846b89777b45fe1848b08b7fb456e8d06d84825e4688b5c48e1248cb73be1e8713aff68ac42ce4e699de4b4d383a1e1672734cef22677c3cad88b69c1cde5be222b64b9670f41d6e20cef16e77a1c55b5e4620d1311655d0d272262432341adc4cd2e5d9565bd3391bbdfe99))
(k 6 9 0xb380841cfe222ec8b20dfef1222d30a722da6b107983880acde2b716e0bf232dcbb84889cfc91bbe2246489adc918e65dbbdfeab))))))
(k 0 0 0x0)))))))))
(br 91
(br 94
(br 130
(br 142
(br 104
(k 7 11 0x4f61ea535c5d8a526d2e839ae09b4b8fe39a0ca793d1420ea325cfa49dae1fc8b28c879cc970e65192f2752cdc5d85f20d2e4fd49878c15664e2b2893049714940a9612ff0b312f3f4d88b1163fcfc9fa054af1)
(br 120
(k 5 6 0xa7a940f2a545ae44c916b311f4e8c24c9130e2206e2a2c7d169b)
(br 96
(k 5 9 0x27516d7055408a7ccdfe9b09759822a249d1064ba068a116d79b95609799a6dff2b)
(br 128
(k 6 9 0xeb0eb9b90725ceb7fd242752e3acaca5dff330de1fe5a57c9c599ae20c8b5c8b935d5624ea5116b9116d720e2acee6b96644bae6e1d68b2d6aca6425d3641ccdff3f)
(k 7 10 0x28c9fa6e4f45ccde1e8b29c9b8ff2be5733085976779b83bcde920e655cdd492e657090b3879099b93320e59c9cb7a6eeb9595b47d0b23e839726b8b935d676f0fa75851bac8f379f8b91d73712e173278393775cac558d79b826d0241cfa975ccfcc341)))))
(br 133
(k 7 12 0x26f036bc641574f4ddd6136eb87c944d94a5c8af14a9fa6cb9a2a1e50441b5e071f12b172619ca4a2bc59847a3481b69544d93f57d141ce6f092964192e5b4839d75d9b93fa29f425c5192e839fae6824dc57bc4224c17696a226eb4cd150909b2256a6889bbc5322c29934502a50c276ae66b27)
(br 79
(br 92
(k 6 8 0x42475a061d74187c9438909468eb3e907276959aceb3cc9c515161f478a8a8ba789fc3e4a84c8c359365150f40d171f)
(k 7 11 0x12304cc8d4e50d2b41c9c9192f1f079529af3714a17727849032068b6ba3c608795295e494a775844b04ac9c5ae9d053bac9b9383ca963ef122240caccb452e7b099589b29c3ca7e83a0c26d6a4b90741d643454a95cd64e25614ec181cec4598225cc184cd632294accb441c9c3066b038f88b234459d61f5767913d14b35538611c47d4dad4879d629c9b78d3d0921e4b8a51f51628a7d5db4646ff))
(br 70
(k 7 12 0x2bc41de21034fe7b23305fe9b1379391f48e06d71274dbac4b891a7ed71aeeb9b84da5c4465a9cc1ceb12d80aa268c8dfe7d21e4ad2748dae4452748c9ac649fa932b7f8d71aec126b2314e6bbae6f0923e2724bcac8b8393f1364593935d5f2b758538ff45ce48188b4ecf445cd646b9)
(br 160
(br 92
(k 6 10 0x93a3e959364ac8b8392743c4d96c4b91343d17377590f06f4bc9d66811464588b7591f41c8fcad2e7d0f29d)
(k 7 13 0x13b2723e2764ef109d27e6093a8113a89938892763f4523e83825c44ad51f27b0893c1de244c4d98244c7d07a2abc3c5459fa560deb30f237a9c40a6e4e3c4538ab3787bac47e069389924e81274aa20e609672723222c9b8fc0c4fe26eba2b5c44d3795a1e2cc9d4de4f0920e8fa4e3ac75c9c9fa570747e8a047aee266bcfc53bae6e7d))
(k 5 8 0xf1344689f6273f207194940faeb8090325da32b))))))
(br 120
(br 142
(br 82
(br 104
(k 5 7 0x20e16670833fcfc4fd337f889a6e6919c2054e3bd0e1e8b)
(br 83
(k 6 9 0x2668b2642acfe4647b93187a674f4587f85587a2d06691365d90623e7bcd44593b3355a04266ff49ca19d70faa89922d5a79)
(k 7 12 0xd240a6c43d3f27ef78981fcbb32bfd0b9b83b8654d95b3f8f90f4dc20e8a98c7e660a95667f1304d9a67f011453a8da4ccf743c2d8de32cfcd24fd0f3cae69e8b0a7a2cca3dc9bc3c87d3d66176654d88b1164fcfe6d143418eb899e55a991131dd16195061e44590699568af26e2e69e4fe268b1191174f34aad1e2b69910b3dd161ee653f9a442e72a79ee8126a989e56717)))
(k 7 12 0x26426e1e23c5d91345a6e7e6d08b5690b13787a2d0611737478814da5c4dbac858991728b879eeb30be4b972116b922eeb568cd25da229eb2ccc7b953878699fa2c5d91644d2ed14d9d42cdee25e3e09959bde2626c9f994eb132b3858a7344990992268b344ca973adff4527e859fe1322ed4e68bfe462e4a7085cfd16246ff5da6cda22c832169ba3c8091a9b4b88b9fea77590b405173dd6735))
(br 150
(k 7 9 0x121b2c1c266cb134446688b45c89bad5a4cc89a328b4d9d41164ca6ca77fcd429e4e26c4cab4a77f93f12f530972cdee1644d994ad9fd062629cd1505490654c8af26e8226d3f3f83d143dc45cfe2622e0e1564d976a7157177f84588b8bc1d5e107a0c4c116690d28d83c5dd6c5)
(br 154
(k 7 12 0x1168f2cc759377fa9c7ba6c4de4f0b2869b90b93c4426cb51eed114aa77fc647f8972168b4780fe8d5591669116b91164fa94eb5389f42c45ae4cd0d28593eeb59c5c4d82bd1b0119a5c93703988689769f334b908d80a6e4619a8f2e440cb94051a9b4b9031170108340d01348f29f52822cd14688326d333108b329724da5c4794f575165a86526d3268a96171f)
(k 6 9 0x26626e9e4c96b2712e528652e432a6e7f1f14a1a2a532c842824693a6f23e88a2cca13f41e4244483c851a9b07146a3d6a2049d04e9a54eff2bc5cc458b3d))))
(br 90
(br 71
(br 82
(k 5 7 0x732a41951249c44c95a28089aa8a6512587a6e511d6230b)
(br 131
(k 6 8 0x469c67a1c69b2109f2367b1102267b093354588bb48093d908459767d4f8930e29b4687d33427a6c2ecfa9f88826cbb44c24939a27d0bb9fa5677d16832d)
(k 7 12 0xaf19a8b2ec928bb96a6c669ae446263dd2743d3644d2719a995d95640422e5a4961e9b212ab06bc860626ccd8792784855b5c9b2be234d2b8579364de9b09136cd468af49c7d2828c8af35d27908a5abe234529a92c2616892024695e2b2a2a6c969f6260ea9b1f48d7f84ad364f5134ad37a089b1ce168913626e5a8d1365da4a25aefa69f6120fb0921f214051110f42501449114cd0468a359a97)))
(br 77
(br 127
(k 6 10 0x38c64485094f91a1a434a248d8ccd41a4991c516418694251a111a9d141ceca1de9749cbba9c244fc958be89a5c83aee4269449012ba4b9772111a4fc44fb2d)
(k 7 10 0x10b48c4f95f270c18c91396a46ef112818c1295065050b4ba471f10f2088d6088d3891928b11113a0a1f2110f90a028894524e899a683250a9c468a848972a72734cb5129d06941896c243ace2cd469031257591343d5e610ef84835d8ceb89a5c40dde2bd038f8899df09879cd12ab))
(br 83
(k 7 10 0x13e4494a75c4477c244253e6090f23268a7d4a22dd62ec8b92d87bad13370a535d161cd2575a743bd1221269529ae48d25113170348ae8992c3dd6ab1194f4a295b9ea26421565d919459a448c34a951675a7c2ac8b349d68d9a8891de8d11aab152224c139a2c2426944aec1ccbb41d4388bae5aff)
(k 7 11 0x41d254452ecd10642d16a522612f2d225de04fd2e12ef1094b860c253e1a49f24b0b52cdd0673096bbd12212895299aab12e0be77a5c424d2ab44891cf44f54d34c849ec4422d2e27e99a4e6952cd506ff096bfc52cdd161fe44d011bd3a11f1fe7f130694e9532d9ba2c3992d7587144d0145aad12216a51324f9cc16e0622499c1ca545bfc266a545aad06d7))))
(br 85
(br 142
(br 135
(br 82
(k 6 10 0xd1378d132a244cd094962260859225a2750ef0deb329e2279065909825649b8ce4868755465a26924a4cc33b46aa45c8b4944b916d1328b327aa73c829e669bd763281)
(k 7 11 0x894cc479668b344adade53d1626e66335a24cd1726f21304478e64d99ad1b29d42268f26ceb1724d824e9e793dd9ab34084ba6c40acd3a22268994790afa98f498a229d44c942054e4d88b275662bc9b15f1715e26ce7533bd12c5))
(br 127
(k 7 12 0x56a7b17126d129c53aec3c91b090652ed1229d820ea8f4b868901aa9213c9a4959a28ba054b330f2468793fbac4fc8b998eb116f72ed4e20479236121e426d2e8d68c8c6898245d2b7bc6429e9b9f8892b656404c10d425cea8906188a02ad849134c4c18b93f1a48f0d730ab5161554e3ac99c445388930cc58b2d)
(br 123
(k 6 9 0x1133f0975cc7c2bd134b94a8f11f48d33b38a53048fa5e56282c110137a5e7e9b113458fe19a790cda7a268b47acc53e2e0ff4b53e262963ea7)
(k 7 11 0x99abc5d95eef0514beaf4489728a4ea9632224974fe6e1373f91c7c45e4247c4fe3f2309e995555298b3799845cfc5da7e62c7cef96c04999d615f178c85f35ceb9bc2c579d612bb79d475b152d1a260c649f9d61e54a3ad8b378b89f94aaf0ea9713744aeddf09))))
(br 146
(br 133
(k 6 9 0x57bdcef35c47e062bd4f7b88b9af4f75d045c94f668bb28c971ce126b9d73717257839bbe126687723c77a128919ab3a7840a5c40a75362934f26dd70f)
(k 7 11 0x40d1309b758af26ceb44c3c4b93a10f4ea6ceb11f8890987abd1214a8b10343d4a4d9d657a248b5321e40c4ebbe464248cc0c9bc3e9a4243363e77c0c295a20e644c869b0fa98d10f4790eb44c77c265a891174dc89a6f0f90a76ca69075a2d721164dbac22d6644d2e26dd6694081a67e43e62a2abc4fe26314af8b8a726e1eeb448a7a1ea7334af087a3e73449029b35d3b41))
(br 150
(k 7 12 0x568b31a50226e2b626eb4684095b0928311a29543ae26ac90f2a7119899a44c89a8311a299444d2e11199cc411f658b9a5fe22eb326dd64053f1a4b33adae12b4ba3c88a2e87acc89a1e9b668b323c3992e9b0974d8d439895c053721f130aeef4b976892a61e6228089730ab6127503bd1788a255e22e48e02697f9d61e49d09b256739191375a3441a6e778733ac77abe965da2612c5)
(br 154
(br 70
(k 6 10 0x1371ef132629bc5d230ff819ee45dd7111d645e621d657c5cf789852e2e688a313116539a3377fc8440e63192563dd3f8984bcc4c13ad3f8b84b9cc8913f1fe26eb9ba3207f28b164709)
(k 7 11 0x1111130915e6ba1319068a2f377f92380a1245c29dff03226f70ea52c26326908f2a9092e85d4491f45c75c45194844dc250225ceb2a4791d6808af15ed73ae2228af73ae2612e7584a24ae1d68cc0c112af35e2e3de27010779d51225d5b0934d04989d6204b4a2479848759094b9527521247e42810d29891f11711a284592e7584a2682116af15ed70ef3ac242bc99b5d13458c18493368a96330b))
(k 7 10 0xcb410918978f99683110ff43d01444ca242809a54a21f311318b9a2ff28246c443ad1a3ae82166a74de3295c258b3d0f246444e8213a35caf44d0623453282671f8891f27f1390d048cd54ea1e44650f196428909756945449214644669b113ac2d4aed)))))
(br 135
(br 146
(br 92
(k 6 9 0x8312eb3057a5d0625d670b0539e526eb14e548989454a8992e3ac529dca08a729452d74a74f3c889a0c8593a4baccca8b10352834a7481a052e9b)
(k 7 10 0x19ab30f253bac9b08b528a92bc57a268b1134595e9b408bb224a519ab31662744e9cc8b53bacf219ab32b68f9de222891de814ea6c4763e2ec8ea129b778a0a8eada6cbb89a3d2f5312e224973984b8e6832cd9a2cc49c689cd070b069ae8ca4e834616830f2a739a2c53aed4a2043fa7432a5c40ca0aa35339a9dd737))
(br 98
(k 7 10 0x5047fa06398af1cc579035ca2c39a069b46c4422c795381a2739da128b2bd07191a22bcff8884ed04399164d97711346132d071204d1185164489b29dd6073195a2a53fcaf172224e62e4c28b418eb0a7759674114a7588f5d8e62edfe5ccc459b44f31d)
(br 82
(k 7 11 0x84a0c136971fe9da2e320e68324e2ee6e9f42e2213b4decb1326e4784ee6e89d94ca8390bb45697244d1e274a9c4cb94d8c11821a481ae8c1998813fc7368d54688d14790319131446668b93345c1fe428884340d751616c3fc2c1ce16b7a2da2654188b1ccff13a22d02b3073458ff20576a70a75bd5d45ae4f31d)
(k 7 12 0x424cd089a2d06ff3ac485fea9a6c8b9fe1d7379098227c7f8e666a5c9b68c7466a662435b1376f0a1cfcef4dccc758bb25d362cd728b10625d9a4db463a09da99ff197683fe6266ab288cb4579728cbb44d9d65d89b13626d2eef99847abc59bac9b4c93723cb3097859762edfe526de9b12e59ae51620ccd68c74cb55))))
(br 140
(br 75
(br 82
(k 6 9 0x9bbbce64088b7fa0c5145d916ff2888b68ab442d5e344818491f4acb1a168e91d7fcdc7bc4d168f109a9935a293a4d5fe47c20666ef85a3a9b)
(k 7 11 0x3bd36810814da74968efa288f106495134dd1e1a34b779ce124acef22c144c196a8a7d0699abb48e8839ab45fe24a899ee83a3ca2c7c96a12ef1de11328d4dda4d5a2ff4d9d43be8a44c49e4a3de268f083a2c7c276628e933a2bbd360fb1326b314748f889a6dee8387d77d155e1ef134dc4c4d29aa3b170d2ed26aa2b45fe65))
(br 70
(k 6 9 0x41cc11a31d0ef839fe1ee93d4c68bfe3b550af4786bc0e6e3dcaf1ae44d368b29d09182d17fcd415f3126e7fc24a226c22e0eaf4081ce13373fda2c5)
(k 7 12 0x849cc45bfc849fea310752a127f823c8185bbc89a3a84c5c32c1c41cfe49bfd5f4b0d754946294d742d09398a90a554a3c45cef848ef859cd5f330a54783ea7c289a2a57f94626c9f0f2a50c15291e182a5b7c24aa98a1e48ec254aff399253148e93ea557c9c073aecdc77a6f3b07992c9d4a102a526252983356b89aa943454a8f24a818481a273a8a94d70e628d0309a282baa5459654848184cd5ff03)))
(br 145
(br 70
(k 7 11 0x20284bfc9b8f75c877ccd09304d12668491625da2697fc744444cca7b2bfe5a1d737266939eeb91de26d164c94e485a2ff8ed5440d720fe40612ff96898946ff29626e7e77a763ac51d63360618a7384845c044ae066bc25722961a5164dc4c5cc046b94e4d8a726da2316cb0913684916539091368b29cd24c5326890929cd1b2c75ff35)
(k 7 11 0x9d2e47fa0284884d142b6caff968b91a284bfc32973419a91f3bd372748fae64a692123ad095693a4850913584b45fe495729f24a3bd361de9b23e779cc9d1a23ca944fd1f3be22504d1839968a9b899a12a510144e7e8f9de655c877ccc4dc24528f222d3f32b45ff1d))
(br 50
(k 7 12 0x759fe3ae83070cd1f545304eda984fdef45a0c4c5799a336564d8ff75c4444d014466266a34504a2c8445eca9abfe264dd173fca2d060e4d489d06026913f516424dc2b72b3be834583841a0e0d230d966e3de27217f9071437fa0e831ef134dcadbbe224dc459768f1337f933a9a6e022caa2c1da31d)
(k 7 10 0x88a6ea6811024da744e91e23e0e448459771308f3be12730838b909a292b3ac84aecd2ff568ef22684a2244477c249fc4ea68f2743be123be2224295d04a0c7499bbe0f4528a1df458495376bfd3675)))))))))
(br 104
(br 102
(br 120
(k 7 11 0x20e9aa443153548a0490862ca61e1470796898c2e6a8d08985b20e0f29a2844c2e6a03b91e22c7e8303045a0c3e4a99045c1d13948a1a6e8fc2e6a0d230e53030ee419664fc3e4aa512747d125988b2ee7e47d270ff3f528bb1b4116834ca248fa2697113359562973744d16a57f809765cfeaa752ba4c53f4cc941dcb320c979f855acc9b27e8333a961f1d)
(br 85
(br 135
(k 7 9 0x419968d0b547d1e1d5361d44fceb1d235969705d8e8973a9520f23ac7522b31114693f58d21424d211b214a5da10248c2c19e520ef63ac9a64a0ee6712e1dcff3f1662cc77a188f2cc3f9de6e2cc7765d541fe7e8b8a93ba363aa5)
(k 7 11 0x84cfc234529dd4613747d8c9687f9fc4c5a94a46c252e11aa532c85a82b381c5c50422d4a32d2ea08358bf3f91cce2285846d0492c8c3991e65a46a581c7ca0a3a5051f0f5468ca213173acdd1e04fe7b1122e9ac266e8d07f9f854a2e671d528294d220d1b214244bc7646ff))
(br 90
(k 7 12 0x9708923c32d12ff908ff11e25dff099a8519034dc8c7b92d3dd164b5470709b32cb29794a34107074f86594d9b91320d4d7f9f52e2b44d93e1528b1ee9f8388332c6595c9f4bd14ea32ca5a5a32e1e20e6e733fc4ba3d1b1124a20628a6990a12ef43ce64a51126a27a7f9094521e9bcf622697f90f4d885843d3385c94534d285c24e73711632e12ff448425292ca351ea5)
(br 135
(k 7 12 0xea48ab4a90f58387344a6411f1d568aa98b1d26f254c9e43fd12288ee3fc8a3fc289cd3e554f55482a63b553d5960c53d4da8f18b294da342b65d996650cb3f87fcfeb7553b4ea0d2549964a23ccb25aed7aa5c8e93642427e52ed0cb0e70b9b86794c941a4b78f4e63f87f9f8ce0fe42ccf3f32c750644494bb48490b33c7439a6c8893f1023995b9b9fe678eb2d1aa5)
(k 7 11 0x1cc4fd0995a8ccb2068b1074591141d467ba07291033dd06658992944ccf7529a50345bfc88a124450794815abb0cacb9fc44779274fa3b07a2850489cd5325291b214249391a49c8d32832a0d4b1d7f8769132530746bd4768ed0ad3490246c760e889965a97)))))
(br 118
(br 85
(br 82
(k 7 12 0x39a4487a2434cca3fe661434fd3727eefaaa7275106a592e2cc8f1de7204bbba2c458ff3fae9961f1d0d79991f03fc95119bcc60607b2508a4fd39379530cb593ac761f0b0ffa59a61af11414ff9982cb372acc445e52ff81929242f5253131122a4971299fd75392cc761e8d)
(k 7 10 0x1a6d744d0343c3d54254d04899336b91f0b392c3deb0b14242cffa09a64442a682ff99848accc187c745060643d6610f514eb1d4bab4879ae7f8ff60889b052243c43cea973063a42cff40e6228cd32073125dea8d))
(br 127
(k 7 13 0x1034742ee6a1773f176c17a89752c844b94a25c4199632ccea59386d2562ab2b44cea9712b57c659b51a44d2e49c5555d5364f4344caaa9b2b41a95ef19119474ea22489a5cc111244d2e285831d7a91313f4ee6e5b08ea32839b88d4649fc752989a2c4ba6d4b0f08b4b8973060606752c664e0a54f845a94c146ca61f05)
(br 71
(br 82
(k 7 10 0x197031169389749def192064fd6393c140e62d9ee839d84fe6e83859364742a5073b45c3c25ca9999ee0d6cb93a0a4ac65c9c4c51a61c7e061ac8b8791106b54898bdd0f49ce753054a731d878b4cc6062629193cde16d3)
(k 7 9 0x15ad309758942474d7569944b9075d892b0e064cd273de3212e5d9171d8788925da6750bb9f93f818bb9682253193c2da61b4972cc5d91696c1e1ef513383869c7c42e7f0325b0f7a9ae53c890e65dc1c34e5665a5e4f05))
(br 148
(k 7 12 0x1051077a83ea5e1e106976984bc9c7d82a646191d304ba8f5a8c1ce61fc1772740e6e2ec9b87a44ae1ae61cfc27e5dcb60ef53ea8498839c14829ea7f03b27e0aa320a8b838cb4b844d230560a348ca1e69ab422e1e21e8369847226f732d2e0833be1f551163dd0665d751a34c698974e5170f8e8d324f0561861c0c93883a2665a5c837bc6447d864fc148b9058fb4c9d93644c4191b3b45c3ce6a5)
(br 155
(br 57
(k 7 10 0x10729499860c2c7ac1e4e3d452c9606a104fc1ca514a4fb064e18252c7e070509f4191d77852c7cef65a5c4fa3e52852a7e161eb1f81b4c4b91d08b8ea5af583841b4c5b08cd448b93ed341c2c42c85ced068989dc66d283a2d4b0f)
(k 7 10 0xbb2b48787ac3d03459055d90f69a643d525819a62cccb3f8915da842463a22cb2aeccb8985d97c8332dea1fc65cfd1f61a5c4190581887a0d8211d49d3b87a0da62cc9393b81a0cd33f8c324e95a0c77a7ecb4b877ccd03125858878ea7689c3d16a5))
(k 5 6 0x41c8f852c7e22d324e14a27cfa970fa52b4e3f05))))))
(br 98
(br 120
(k 6 10 0x4b5366d4d5228109fbfc98c3e521a413ea322d8707968939ef313fe6a8d11246825a9b22e4622d2d83a3523051173f88323ea322e160db4d928619b48f89194a360aa5)
(br 85
(k 7 11 0x10925a22c96a12a312d8fa264b5debb8ea243d65a1772d12d399670f8ea64474ea47532ad07aa12a31eb032f881bfc81bd4791033f8ef39c251209b87c743fcef9a89b8ec25828d08d518a39984fd174688bd2d3927f5d8e9fc4687794e734e4348ca46d763a8b8793d2b484a0a7aa3606a5)
(br 90
(k 6 8 0x12d3e8535fe9b44c444f89f94844bd51e0fa9b1769f7fc1494894c9d0f8993523e1223c4fe07297a889206931ee3992981a6dfe8d)
(br 130
(br 127
(k 5 9 0x959364184da35824dca728695a0cff2714a0ff4b9f8c14dc3c106a529c919829b46c0c4d94ebb)
(k 7 12 0x87a071f079539072711d13645967138785f93883a665a4fcc108b89c3d0649d0f48c81a4f3f0fe4fd464fc7345c1c44c8352936c146ca44f90f49c81488bb13f4ae0e7f2baa59775b40d3230427e4e819fc9330c3053e7310753a2c49d033284fa0ce6a3469270e661c0c4a6161ce3a1fcc327c60c2e4e830fe81986304e614465518651cd0345a354b37))
(k 7 11 0x102912064248eb064e23c2455b457ba941fd4a29606122a57bbfc948ff22e2211622c45a7e533d52885a941ff3f529fc2327352a2cc18e823d6610291539362cd331d3cc3c22303399461eb0345903948c13dd037f89b1357ba949f23c93a072926627d3b4ae4e4ee073713e4dce620c9b048a0e97357b89b81bfe3226e7aa3aa514a9111d52b04528b794a60c766e296528b129459291ff1d60a6e1e8d)))))
(br 122
(br 70
(br 135
(k 7 11 0x20e458adbfc83a3c44aad6a22c9bb2d2e1b6621968f12eab96d0447c55c8e7a13e45a5d3f96c143991616c9fc2c29616d313f3f854cfe16adb2c4b96f83a2e6e56c9b0a9ad8fecb0fe8b7f8a929445a5d571d)
(br 129
(k 6 9 0x24647da610b9bc9d2384d3441d1f12e91bfe434120e3688bbfc9bc7d561fe8fa2c26cae47cfd6a22d3f918ad94f1f69ca411f099393f13f22e7aff91853cf63f05)
(br 147
(k 7 9 0x41c28e7f0b1ff230674fe52b5136658aa5349719767a89293fc9b0d794a8e7f0502da1737a682567f9ecde0b091619f92989881161534fe4ba3e1223aa6cae0f2d0cb948a6a044ba3e122de8fcae0e04f9ce9a2963b37093839ae65ca49491d54a3e16d3)
(k 6 10 0x2249789cb48bc2422dfe1299192f172564591f07968812ac47a5e134b0ca409fe1066bcdc4e60f295186191665cdc65a3cff4bcfc918ab8fa1684895a3c2b7218ecdc968619cca60ed3))))
(br 90
(k 7 9 0x949fe23e166d12d2ba1649ca0cb53e7d20e40c732ed425d0719687fa6c8b1465f2120e6a308f9faec8b96c1cfab110349d061033fd0f419a67a109a6a535314d41893d351e94c2cda13e49e133d4849ba9622e06415039eca4faa5)
(br 82
(br 105
(k 6 10 0xc3818c382865a7e1f3d109a6a0a7d24e217254f484847c952785d366e49411f0b93a3f4da990342e526d2729ba5282820c8f85c9e0e42c32b2c07385cdd065390b47d4ca9aae1f1d)
(k 7 12 0x61d2c848ff8e87385c9c4a61661c0c4f606ab2129e893bfe3b231293fc9fa529ec7e06047d7c3fa0e7a94a7c5366e94c2c33c764f0501430b92d6505ae83986d47957591237f91e39963059e845994a113f306160ca6725d9610ba4c1485995173715b9f9361951665bfca9820e6e9ea72a4a624d4593960aae3b0f))
(k 7 11 0x45ac4c10818e90f23b2d4ca5c21e25b3783c7532d30d3839fe4a4ff4182ee1eff25b29898a6a5b292c49f946698ff93883878c11070f85860c4d075dc766ea10bb34d320a32ed43374490951458a532d9191d0bb28e7ea89a7270fe518d339976549420fe399168358cb60e204a91a64767e4ac408bb2b91f3f1969f96a652f05))))
(br 90
(br 130
(br 127
(k 7 9 0x5044a54a24f6da09b42e8da10e6d52cf42e87520e5d2b90748c4d9165d84d95cbb9ecfd621075d937274f9f49f93f40d27b6894a9a9e9b4a68a2449cd4a43d334fc25d17033e88cd341664e95cf6128d)
(k 7 11 0x32c27cfb4529e4fa7e60ca446bc42acb19690f2acf14692743cfb1329e182834f93f25d1e4fe1f09045cdcda11f9fa1293a3cfa0834de4e7d4f9272527891e6d2527d858511064f5133720634e4e84a3cab112f146a94559233987311b4b15630cfc3991e55b4e5a26c4491a4d846906c141d3e73085a95a68f9384dcfc5163e7310b529259fa3e061b44feda52a35e2d7))
(k 7 11 0x6936c442e92936ac423e1621293a0cd22663bd2743d0642556699e88326ca6bc420ce694ac43bd0f49d4d41a52206445a6d749c93d351f0b36a9449dae1aea311697328878a326c9777a24ad398d75591104b9a5571311623c7388b5c41c9788888c9c7325d1e21e779cc8991177a5d570946843ce71320ed712e8387d47c25632d))
(br 86
(br 82
(k 7 11 0x837890cb655c3c59a322cc730732a93faeaae1e50d132ccab789fc4d83f8c5564ac9b2ae129723213729d1f39ccd561fe77ccd2e11a41c4c6175d8c9cc970ea196b21d4971ce86ab87844e7eff26e44e7e56490a6299a1c3de28b11e5591623e4e23cab4b81553fcae0f0923e85c9c217374188bc654f0f3988f47de2d3)
(br 58
(k 7 12 0x2ecd31a687c1c87acc4cc55cfdfe848459f4871cca18ab9fa6e1e97176698d315678aecbe43d66550d343d1e09bdbcef4bc249396f84b4c9b90625ddf0f3988326e77ab6977f89fbfde26d0bb559e211f076991f3bc43c1c9f9433ca324dd1378bfc3be3299c252f45)
(k 6 10 0x20ed33c4245a65d9664bcd44b52e8589fa5dfe42c22d670f1164b977071a685a0ed703bd573f4b9073bd764cc8d45bfeaa2cc8f9de97034cfd2eff12713258cb52e0d29169c1e8a65)))
(br 82
(br 142
(br 120
(k 7 12 0x2a47321e4d83bc3d561070f8599c5995b42d06216b30ce83548ff1068fc2c3b9664eca1bfd1341c3cfe2ac9b4bcfc8584194f330779ba273f7f8a59595de6e4c6875d10654ab33f16d2eb590d35d2689cd7ca1d7559554da7711fbb8acc7e7f531364194e20d528d87a2c8f89f4fc8f47e16d3)
(br 105
(k 7 14 0x7f21e830fe6b88765854c3d073714220f3927d0f41887a448fa5d9621ecb22d4e81137848a7938aacad4f83a3e027ebaa4aa654eb70b9ba0ca711694b2e1e730e645c39c3d4eab216464a94163e27f112360e07d9baa6732a61e19685a4435aa64e8f)
(br 135
(br 85
(k 7 12 0x2044788329cce9108d2a90910659a273f1e827cfeba0f47722e278ee4fd1740a36727f14f5994e8988f2cca7ae919236728b0ce4cd3d848831dca7459cc468754da5c234ee398ce2cc772324d235160ff5d0ee1de930555419cd63fa367ea9)
(k 7 10 0x9bcfc48893ca4feb3044e7f374bb2c278cb4b84f25c3faa66e8b106659823f88d13d1622ccb26d2e8109bb2cce13d9da1665cde1242c9ec141de6ea9994a990baec649b9528d459cc1fca916365936979f87f25e1203ecdce68325d168f22627f5b2d82a4fea1a0c0fe8db2c4ca7458974d8a929c54d6d96ff))
(br 147
(k 6 9 0x10b1969721242d82730ff424fe2cc609ce174b1ff231963fd820feff11f33256599376f84c642173f08385b06b22cccb23c9596fae9ce123068a2564d997097f85393627d06c110b9b95d41cfe5305)
(k 7 10 0x1deab13777c243fd2e2ad0b1179e9174dd07b7a5e134b0ff3f87f42e125081ad1a4bbfe4625e0b3f10b7793726e539deff4691f0a746bfd5614e41bfe0a4248d4146b9058faad4632c91a3228a5f82c7cef2568f88b2ae6e77bfd2f33)))))
(br 70
(k 7 12 0xab2064acab9f9173724e99bfc2074d10349e9b5d9b8aec9c4dd3ba893720c6da6c0dff19095a3eff999e207313e7f41cdc8fbc64f3515643c41a7695997279b87720ca71274ae967f136970ab99a068b7fcf44ec8b3fe664ed13878ff8196326f3f9390327f272066d9e9031a72708344d826988fcec4194e65bfd1345944419a63fca745dbc2c9f42c90f2399ebb29)
(br 133
(k 6 9 0x47c479e32710f1cc849fc8b9288322c7f2669f9dc6089fa0cff2794820cfe69c9e9a6d206a689fa0ca322e527d)
(k 7 10 0x20c97a1a041ce4a49c939ce9a25c879ce7a25c87a2e5225c4ba2c40d164bcf5fe6d14623cff459a67d2561ccff8788498269a064e34d0f107272e92b2529bc3c1fd0665c9cfa9f0897f91f49c2071f49d1e7fcf4ba49481a6693ca47f88b1ccf192d344de3e47d27478977fcf4da47c7fa3f3315d4f4cbb1c9cfac3))))
(br 127
(k 6 9 0x1364ac8ebc5173f09b9f860c75099589741cab305173320e26d2e20c83d2c41caccb3f86b12e9b60c9ca4913122832861824bc76b689a6e7f0f11f425124b83e89948cf64635c38a6d8303)
(br 120
(k 5 9 0xd744e7e83db44193627a9b44c2fb5e464b8a4cb60e9112e12e54d067f1d)
(br 155
(k 7 9 0x1274fc60adac3206d71278393f5752d89881a7ea322dae7d09fc1d0f89860c0dae4ed2b20e60a6aa6c2e4e9127e41c97a488b9992d10635d473f2de57616c19380fa7f45c1c459573f3061f1d27e1cc8b2ae4613e732ad8309)
(k 6 10 0x35c4bc9d0929296a1e43e268493f6baac6b9224b440dae9191856e3e65c75134b84bcfd332270f1463f8d385c9e0e35c9b23e41c8326e4e23f036b90f89a4499a4e87c758329)))))))))))
(br 119
(br 90
(br 102
(k 6 11 0x14b90bb4295da12341cbb90a64ed294e737087c85da43d3e3b68215e38c850146a3ca0a0211341045c0d968d1964788d44a9429497478a5a953f4185199669234459974144bb642ff)
(br 127
(k 6 9 0x4241b6071109b60901426822ec84d053241d3f25c41c9b3a8a93e84dcfc36c1cd2bb88cb4177098c91f2829bc0d3f12e27a8b52aec52d4e227414db0642ed)
(br 107
(k 5 8 0x4fca540511454222ed4494a2968f2ae2aaf24623c45a754a23e2b0322ac1)
(k 7 11 0x5da0687a172110b5da072512d8793a16276c2d11a2abc8a8a2c85da4458a4949ac5429642ed28a3e8d32d5dc4c55a5a2253709b90a7444aadda4b473183352064b60e23cab8ac458a22c47abc8793376887c2d4a73090bb5122c50b3b54b0326aa6a224465a224691c48ba166d24238965da9722252d1e55c55961134b1218393544cdc45912ab07576883bb4e63ea3d7709))))
(br 98
(br 85
(k 7 11 0x2054a731093fd3b0322a1671d87860a36120ca21335455828d5c91511a85c0c23622929114c62a4463b0f52a2c1a63a4e896a3aff4c89d22b1d52844c251aa311d448897f82b61643e3a8b52aec22e95b053f46898894a35171514b2514a205131d8784ea046091d4c62e0e3153048984a365aaf)
(br 135
(k 7 10 0x29414a738495f112768999b2914a264a525a8148839a95162955f1d24a33682132570da4b5026915da78a513240d3e2b0b9485293a5ccc4b88a5a48b31666913aa5aea44a0915216cd2eee2818e9e42743694f52a2caf4252d8882e663110af22cda32c3690260a2e9e89ca62a114590a54893a57b2c5c60e52a2c4595e2de8aa2e0e2bd1232c8b52a063a8d)
(k 4 7 0x5cc544b51514acd80ccc899016694b7fa8d03)))
(br 102
(br 135
(k 7 12 0x1031d3b494865079234da598994252f558e941769d4409175c8814c8812b44da2ea7a444da3436a4240a665224248a3cb976c544a5021419ba52cb26d322449d76c949ba5242c2763acb2ed2226626e5315099b2cbbb8c746597725409092525122e769944da3642a5)
(k 6 10 0x1724dc751514b010a95c93733136a305ca2c9b9aa2b032828a832c9b8ec04ff9991512122c45a34818e9942360e117018e82ed5affa08a5c1e2e176ad27481849d4165214e9524a4ff48bb65a97))
(br 118
(br 135
(k 6 8 0x1154891d4253611d8aca4faa12524b890ca62aad0914849ba84e642c489431d55a94468b93a84fca44e9572152846ca42534f46ae62ac1)
(k 7 11 0x27445536c10a584909485258187fa0f1d14a90c2576136ff0973aa2b0911584b2c23a7583aee5aa1052c252e3fd762e490c24ff8189a90960a3430460a8c972ee1242460ae60675a08bb10944cae8ea744b88ac25828d96aac29452c744e82cccd4b094b89d10b4ee4242e66a55787fa12454faa120e8aab44888e9ff374b90b55a957719))
(br 86
(k 6 8 0x2ac5293523275295423fca2a2c4d8b13294a6d4b848516a55592925258c644463a94c3c23aa52169145aae2abb)
(k 7 12 0x5ca7a4450335d134694d14e42d1613613350da468fb298c911234ab10b3e86d46ca494c4c6086d1f488a3516b9878203234b95e48c4b840a5e131999b2c425424ce32bb08b8a90b44446a0446a44a1398399168d2e413b3739aad52242489033d27e99a6c9bc652e4dc73204ab5dc3e3aa5))))))
(br 89
(br 135
(br 102
(br 118
(k 5 6 0x910915c871227214ea5c25a755493a0ca3ac7522ab)
(br 82
(k 6 10 0x10248c74f10812443fbc4798ecdc3cb2c13a81245564a53114fa99699bc44f21e451cee452de29e4da0489ad8eb3f94de32508155855c4492a04f309)
(k 7 11 0x11722e25c78a449d92a045695222e814b58a2ac5c9e62a03694c653488a912a453cc5348ae9e48a9d92c444fd213a8792758a07bbc4ab4895d1153a690559d6f13fab62835b27ea794f7baae9281928485567524255a4a8184832a444893af12864f6b65c8196b61526555d0475ab655bc64a2ad8a81048903372e4f21234f242ad559d62f1d)))
(br 98
(br 142
(k 7 9 0x4e541424a090b8484ea2e728adc430a2a810ad558fe1365ccc53a275021335b2527f48d745c93a0ca9122a79b884ca2c529727927442cf291ae88b22a30aac42ceb93a2a7940c5c458ad294b93c82adc47f408ada0447972409e52225a3ca058349)
(k 7 14 0x49e2f1912249de31526249caea934f12234bade3251ea928819693b4112240d0278a5a15d458f2f1029c8b36bc465aea4442e9e812662a0f11d5223c54a6d0f2295e29d92ca43c4ab52878a9436ae5164ed27117a6a4a9ebc52212792bc53b110f52e53a13ab926d3e8588b246924960705))
(k 6 11 0x24244922ab2e40b7ab721a08978bc7490bb5ea47529282769733925c93c0e0a9d069242992048eaadea3d50512245d3455a2a45cf44960a9d1561eeab5493a45c754acb)))
(br 102
(br 120
(k 7 11 0x4050b24b171274fcf79298a30d2545cca14f8ba43254ec4449492a2f1d32813d37cfe22454e894c2c61c1c1bd3b1115b88a4a9ac5d8a812264fe168e9114769e27c9bc2c9394b0fe652ac53d02449be16117137bc762e07988c9c8989fa2c7983ca52109bc9e168887f22c798bcd4759374064e44def1d6181fe7e27f17758a7d1c7f93c44ad86193e77224ff03186445164d5124dbde4aa5)
(k 7 11 0x1114944fe82274814fc5c4ec24489293b511328569a4569d51e1173ac743ac44898f58ba0eed4e8444cac323aa089b9fd86a9275032d13f42dd657c1d55a1fd0b45cfc9ba162a49da0c0c85a3a9687a9d4216659298a7aa0682eb8b8a7a1cb392b2b626a7a2c899134aefe4442053b41a79fc84a268b8c51d4a9a0a3deeab))
(br 98
(br 120
(k 6 11 0x6d0da911259fa2e9d061a449d93c143ac3acf7479273dd3e6d4888b96c9b1259fa2eeb4ea0449d8622461a9e75a0e7b9a51642c47bacf71fc8187f42e7e7ba2cda56854c2da7d0213f17aec953aa5)
(k 7 12 0x1225294681c9c47bdc4e5157582e62a8b1415763aeb9f8991324f8de3fa0430d224cca4758fe8f122b90999fa063ac3f9d72b40cde9d93c143fa164c50b2e4f58185061642d1e8b10337a74a0a3a7f75875a9e4b6268b1177592d89a3c7591d529fdeeab))
(br 86
(k 0 0 0x0)
(br 78
(k 7 11 0x818f740d564bbb43a902378ed3f8994a51d1da5cc1c89996204be5cc5d2e1d681c5d56f51ae35dd652c1fd422d89f4bc24991826f93825e132709f758fe3c516d79f83f8df3724b3f17265a4a5384792e9929c6fbfc9e0705)
(k 7 11 0x9fa07051829709160aac9b94681881b0cab2e5eea11da408f74794222b3d3b51d55852d873f08ea569fb0e0eeb0c30f29f9b83fb0e7f0308f11d5766e479fd872782820e6d459270f245c1dd6c3092cfc23c831fcdb2761c143ae2e9384594345d13286a7a6f0b3fb0e7e2273f29e7f7bc75e2a5))))))
(br 84
(br 102
(br 90
(k 6 9 0x7fc84358ff265071113248e221d6739b881a0c2964288a2dfe55b5c1c5324854a43cab1fe3e88b25ce32b1164b94a6588b2c4844fc4475d05320da44c8438c45da529114051a8f)
(br 85
(k 7 13 0x14aff2bc48dfe57cfc09fd3d164ce163ae8275888978e9da454f5115418ee8b3b51ab911a0af8ba3457a1e998a92b3d42351d8b9952e4ac43d32469dd4acb0469952e0cb1d0ca7aa35d6554445168799476a354a8f)
(k 7 9 0x1f48313a474f57fb2c9a88b1173f8a9eab91112e4d64748fd047ba4e9f23aff4193f47c7ac5d96107110ff41a644091a7aa3c13f32c760222e30c8d9f99622cb96a5c7b88f4993b1daaf40c4cc768ff4b358b985cfd061ea92a049924aa50f52953e1eb379f8f58ba5c554a58e888ae62a7aa35970f)))
(br 118
(k 7 11 0x2256a25ca541d039b84593341ad4a713f3593f25e56a17f85292e22b1f41d161dc4ba0c20d2e45c1e7f055cb0c53843e27154784b5ea8f11ea183aec1864ddea89454ee13e8794b37418c33d51553846aac9094a2ae2b0b6b8a7c7482abcd721e85bd4579116b9217aa249391f42dea97055abe3e25693a9f0b6bc548ea32112512364247c8c9133722b2b88a951ed3)
(br 86
(k 7 13 0xff08f88b5c759ae5c875b4d3234c69a3c759aef11a61a6d746ae62315085b4d32f508b7881d447a667ef15d856d4535e5a20c83a6290a23371d7013288fabceb35de29911f4dd2e25cebad8f16ba3441dd65c9373c4b96b9d5a71d)
(br 122
(br 70
(k 7 14 0x7d8ec2d0f9ba3c4760e8ab5cb9a796a41d3540d4ed310769a3244d211af3f14eeb1ae53c0e6e4fd2114f037f9052428fb4d72c31fe13f7fc5e42484c20ee3ed3ca712d9a8ff2e4ab8ec5d2249d0f13540e464d5d6a7232c31194b69a15e9fc866b174084c60615b8ec5e1ea52568ba3a43e62eb45562cb)
(k 7 12 0x36c1432c8f38ac410f9b9fe83658a6c2c4963e4d54d85b4d1e5c842e6e21f5b7f956cb242b926e2046d262909951e5cb4e3aa50206d38ca054a29a75a4a27e8f8aa5ab55891943c14f0f41d02d30ada16cb4b90f2330b69889a7e8150cdc8c92e50bfe3a14e65c9d071426199737196ff829f4988812860a32c4fda6a1083a1e9969cc42ad9641da7218e9629d))
(br 90
(k 7 11 0xd758d342166d47a942223dd628f529f41ae61cfcd33691a224445a68f52858b4c459a68f3ec546594e47861bc465919b6bfcda27e818898fdb4106ff65a951a4ac95cdc8993f4add68f2569fbfcfb051564788d2c4fa41ca70893eb2dfe0974fe6e7fb2d863fc4793fa2846a24fb112827f911a2c1daf2d)
(br 82
(br 142
(k 7 12 0x5252513f78d3d1908b4fe16a7a333709922c6b9fc1c48a629091588cac20de222f1f1e247d3c9891f419214451f2b11629e5323e170769ae48c88b5593f22c2669f99516b97891f46447cac9b9065c94f47c2c4194f479730769b5c2acff91898a430b099cde5711698ab2ca4951256d3342e9f373fc4cc843291b1787893c060a267111119988b3fdef2b022dc5022348358c5e32cb)
(k 7 10 0x891a68f19609949616d34790f3c44191ed35c9b4afa1e106812c6327d20e3e8ab0ca26bc5ae34c43e62a7aad9653427e8b6bbc50f25683b4d728d21646878a340959ae9b1146b0d72101618ff45a3427c2266ec3888770fa8f58c0c3fe9a4e8ff58cad9705))
(k 7 11 0x14ef10ca41de240ca77fb0c47d03788c33ae6e25681a248188b95badfecb089c544fe8689a6eeb3b9153ac75cfe9e11e35a5ca6bae56043619173f83ae44952b5792b7594e4ac45a57075c857a249728a7fbac7f92b4645061f2575c0d969d)))))))
(br 129
(br 64
(br 102
(k 7 11 0x80a228ba946bc5426e82f51096b917295964dcd46282668d88b2d4a7a90723c42d328326e2a11e4189ea9aa0bad96445414d9e64b0f05fa091a235962353647e2a26dd620c8f25654e7acb21e9b52aac4484fb14998384a60e8b4ccc352861a22c59e89bbac62cf48923e9b9a84dc8c6b89d65936eb224479124da964af1)
(br 98
(br 70
(k 6 11 0x2ba61a2f1945475887bad4e3ae2e3acf161887bae2a22e8b275eb2927b110eb8b87ba9c7ac5e463acf52baff8c8eb14e4d9d69108b9ba3ea578cd41369d22d4e13b273ac88bfe6705)
(k 7 12 0x4594e4f9325d24a0eb3ca9c92a6e52888939fe575ea838c892a6c7a9069f828ff30c7fa0e75a9c42e6621eeb929869b15d8ca0e574a6c9536a5789b4608ca29494b06322448b0ce295169f829f492892bac29dd71955832c9ba6bac75cf5e249c37a7e0a9d))
(br 122
(k 7 11 0x43cab1094f986d3163050cb878838c90b8284f9968f2e4a7699426d1624fd42083a6c6582295a67d058d0445c5d961ae83c2450d05a64645063ed361a3426c55a9e0a13fa0b5c55a9da650491aac49e0aa0a5c29d17a0a35969d)
(k 7 11 0x35c838d78fc6430e3e30e0e42c5b22daed30fa9ea86839d70f0de4249393d9ba9cda3e88b29c425064d8d3539b4699f5621f6161ae22dd6b11d67f9aec10d353a944b8d35389fb5ca1a4695bfd1f45ae47f81fe931169f95ae5af094689b29c22c9b378a769b5c8491f13f236b88d2123ec8dfe2c445a7d4a4dd2711aa0a7aff1419ea4b0f0b69f75b2d3b05))))
(br 54
(br 130
(br 127
(k 7 10 0x2129b29c4da7c6b87322d4e23499a3f6d08d5a9db5b29d36c11422447d47d3e4d90f48c5a93f3753aec17737079ada6f2b8893d14246d44a525c9a88923682c18fb0c528296bb119582ea848d13aeb0b19ea964e20ca58f82667a5aa349eac646cb)
(br 107
(k 6 11 0x2944f89b2bad453986194a5aea340e632d75094684f9cd6a52cdc4dd4a26f115aa3c91a3e22d3f5a94af12464de329291f4a45a937ae93784c649fc96fe9d)
(br 143
(k 6 10 0x30485b4cbb094a0e165d996a505acfcc19493f275e29b1964feb22eccb09fa3d6a32d4a60d666e23ca726c26cb59f9835994b0c419165d8c528652216458a15d9373f478a726d3af5)
(k 7 10 0x69a9c3ac48d851f2b126060c2d3ec5418bb5385b29a61c2c284b59faec85986eb47cdc2753e16a4e8c350d34a53ad1ecb26e1825dcdc52b2e4e24b0b2349b0f1a18b12366ea713d93a6e2764acb7581435992cddeb0f))))
(br 118
(k 7 11 0x658bb30e5290a944897232e133524261976f51872525232d1f7f8cd3d4c229c485fecba59092127aa0c7f976a70b64588b619215da3c909271ff1784b2e6eb510629d1690883668a71428f5d88aa43430cd94c1d1f495370f186849377a90923ef54188fbd4bb538989ea9d6585ac245d8a15ab0c29a98cde16275968790b8fbd465a56445219b91f1eb3798a951ed3)
(br 122
(k 7 15 0x1446156b4c8b986a1047aed4232c47ca56a11f56a3c9d10b4851f47cd429d3a56ca5a69917211684c652260842e6ecb30d2e08f4f8accc5094961623d873714e4188b42c90a4ecb47d4c4791f49c9f30d4f292e5a65b4c15a8831fe5ca528ba7c24b594d66e5c8d394c2c47b0d42a5122508b526e47da6c323222e47179491908b32e2e84c8c84b4e6a2e461286828d)
(br 138
(k 6 9 0xd39aa35111078c8c320ea5698eb3361f530d3838b514a22d5ad36b862bac7588366c1e1f291ae8f822ca746c4452b2c46b361e162cb0c38fcac22eb30721658ab5a6b9)
(br 146
(k 7 12 0x5391ed332d4b27137479970911e4fca0c3d96eb14278936264509e29ba951ec30a9a769a11ea527f2950852cdc8f8889d5888b4fc9d295e2d7048972f12d62223c26e6288c3c2eceb3b90627cc34dbc54ac51e25a847ad41d6cb3b91224e7ba3f354dbc53211eb50eb2ecee4dbc54acd)
(br 102
(k 7 10 0x4dc451ac50d720d3e1e29b222cb23d324843dd3f41937291064792343d371146ad420c8f4856a20c9bb2d2187a94849ae659361fe6ba868f865c8e6f211aea1a5620c8f9bc456a22c8347c5a916d711661b2c47d37478772259699106a51ee9f8998fa6de335)
(k 7 12 0x22f190c114ef146987291e2133a6bfd6a4654a43d3b3fc7fc5d0946c441cc9b4ed09122ff09bd749b989d6849090f748a9dfe8d8c84db0484c456a13648c44459963ad4e3fcf747d368d11e217172768b4188b5391f4da95e335)))))))
(br 79
(br 154
(br 102
(k 6 7 0x45a0c9b1fecb21245ae417ca5419363ad1eb524e2953f22e8b6b8a52266e2342353723224449254da963ef1)
(br 86
(k 4 7 0x1165ab1445898cdca50991863ef535ce6d3)
(k 7 11 0x2ec14f111e4254223c991a423cd74c9767ab5106538c520dfe4148b2d51e35de22245a9a44dd4e20ca12d5fe5c869a0a8b2d51e5d9ea943d47a9367323c60bfc60ae5423fcc31829b5abb43fe1242460bfdda7a88f088b0e0aff3c54a1d68f29c60a6d6a3d41de6e7323c9893752bc4425062d4c14d996ff628ed3d43ad3f88a465764e3048b8fc140e6d791c55728d)))
(br 144
(k 7 10 0x23cf1a6a946b8b9568a105d16a7d45a3cb952c543e95a4e8ff23cb92751a2ec4693b232d4d394bd413acb13b0f46844a95e23fc8f0a54193647a2d6acd053b068249c7a9871f6984dc7d43878f5225310bb7ab044597665a966eed)
(br 164
(br 130
(k 6 9 0x65c8c48d25529154687595cb93ecfc0facb75c3c5290991bfc0699ccfab56b9fe1f44d92e45a35721ff2b26d4b1f)
(k 7 12 0x7d14e6b9367323cf15ac9434c52c3d1e5c8235aed348c314b52353656a0f0f94c54658b126292a961e132ad295a62b4711627d5a94113f919a72946bd45a8b54c880ad430bd494c551a2521367992bc54acd05dca54a22a7d294c13361e49c60bd4c311ea569847c9c95c541c5ea6199a4dca56aed))
(br 174
(br 34
(k 6 9 0x41ad456b4c46a0e608c529c8352cdc8c9115a846b060aff115223258788fa360ab90cb76a4a196eb82a7482832dd69d2964af1)
(br 44
(k 6 9 0x2d4c516af504793a20c47d366f197a87934c5391e912c51192a9410647b4d4a5abb42c4fa16a37bac4bac53a468a72328fb0434c833eac492a4e95c454b05)
(k 7 11 0x2b42764ab504e9a7317a878b342d4f175a764a8aa6413a3ec65ea16a7d8aac498a2a137295abb45391e6b98a0e2c11252ebad3a4544fe4aa18d795bacfb0514210647b4cb53c4d217c87a0a789dc7699a494ba833c9251e4d32d4a111195c14faa5)))
(br 44
(k 7 10 0x4a446c445894b25129528b55885aca54146bd48090f24af188b345a8a52c4b9162b53e8b54688f29ca08a592b5ccb4ec149288f24a98a75a64ad295a894c9c94a831f82bb494a224459a13a5a99b291fe47a52a51195aac5ea12b88a5247dead32d5da2943cad449d1f52bb45a94517737528eb589f45c96a8d11e3ad4e28695c25ae24eed65a760b71)
(k 6 10 0x3fe2f110a50b58bc467acd0992c45aa966e16b197f972f51a7150795a8c53e8b93c51a3ac7717c7d196894ec14848d32d62213a60c9d1f82a2aed))))))
(br 69
(br 143
(br 118
(k 5 9 0xc1242b50c3334f55ad050f04b1318591aa09cdea61b4c5c9622e582304c305)
(br 130
(k 5 6 0x44b0c5a9745c9627d0c17f9ea8d0fa182ff3d51a61)
(br 154
(k 6 11 0xbab526234d193c53118b0b0d347b0cbaa514a14b1985a82ad24652a825056a224a578b345c89b30d8a45478a959a335ea8d)
(k 7 10 0x1253d43d682628f54e941569235059a9918a8a9215345c8c3417aa348a856a5c8d115ae892a6cb2b57aac448e4a8a8a4c9447c54b883ecdebb191ff21a6890bd4588cd78c96521ae2d6b3254548ca42f58b8f52baa4c949191587915699e35915d7a99a494cd3c91a03ea0ebaf58cd3662a5))))
(br 127
(k 7 10 0x91c2419656cdd2b52c44294eb9b8ab2d6572126e87832d6b2b1833790bb491a6287887a944addac126a2668214acb46c8e4212eb114e65906a523632f51963ae2213a46a9c11a3eac67acb9181f56a5293a32d1b378c858b2c65c6432d1a4ec465705)
(br 135
(k 7 9 0x2e4242ed52cdc23622949da293292e62b070cb41c94ab62a1323051a9b14dae91146a16a562cc449453a0f292169bc158a252c5454a18b1ca66f0565bac14a58c65219b84e91b218384c9622c54a5d14a589f48d162a0a6290a7596f5)
(br 159
(k 6 9 0x16a495e2eb47cdd2b078c962230c2756aeb8bb2c7a878b34ed888d38ac1c8aa0a9a91594a4a3c6660995a93a571154456b33479414444e92545492c454ad341492bc4fed7)
(k 7 12 0x4d9ef0714a334ad295e24153ad70eb9b82b48d415d615a44911486be419944495af152cddae1af291a69d1294859af1839fc828b5415d60fec320b0b5284654b2b7b8c314a4ec64264a55a9e2d729a4b96335c4b94d5ab0d4a0cd92a6a9924219b3578a945aac5d7378b8889e28cccc455a72b0c35ac8416b15958cd90d7e0e8f)))))
(br 118
(k 6 9 0x10b2ec183418f8c11821eac190d05feab0cb17659529824accb7f93f0b94195611a734db063f0511219727af8cb3d4c39f88587355bd4c38fb4c4d85dc1c5db064e47d1549427583217a9ff0f)
(br 102
(k 7 9 0x234993ac1e62e3791148532a513a46892c7d3275d04276222669b2751a3ad0722a75b2d3220e9b997114849b9972552c3c4944e98707888c34d51a13f65cd5254c87925290a64c326e8fcd41aeeb2ecd261c954af1)
(br 98
(k 7 11 0x2b429dfea51314e9fe41885a94939fe75a665288c3c212ad2762213b0b29c449154a0f2ad27532ab13552bc4495d67f875a761629495cfc14b193cbfc1127d48c7d8705060aae2a3c48aa44c10f1619ea599491588884972528f175a7485a564553643d374add6913060a0f2a5264a720278b0c2aceb9bc249b878b2e7e49c9b30e3e2335d1d691c25fe910ff84b066a8d)
(k 7 12 0x5c9564fd1f4691f8c8cb2acb93ae1e21ebb1aed356c543c45c9f6164fc95bfc1fcba1e4fb370fb1f6185094a7f14a75887a3f153ad7269a444dcff84986c146885bac448cb7598245109469122c54a29d821bca727ed711acb759653b05156304ba0609775d4866ea134cfa156bb0914cb4d5a284b109fc5d9669a451a2c4495d7051174251a1d66f829646991a2acd394c853af5))))))))
(br 79
(br 144
(br 90
(k 7 12 0x3d5324a54a42439bd4ff76a0c7f9325353d52c1c3d62a0731850675039c3d27116ff41a659aad039a95a61f47fa9576a715a3e883d2c789ff3b42d063c478c549fc1cc11e2538faa545b5c8588b2ee0e8785dc7c91c9c66c3ce611ac1107969dabb7f86d23441d32cd78a6c425866b9293b5ea6688b2ec66c3c25685c9daed38a92704a4bb3d4b53288aec5d88b2ed32cd8394a8f)
(br 82
(k 7 10 0x1fc65a5c41e3a76aec32cbb50865bd4cd8b8a13d456b36132311f4dc5dbfe6a4dca593750bfddb191175c8f5454ed5393723a76942a75d84de128366845ae4f5474555024488946b35970f1ae47d0f538d732ca78e9ea47d3723e9bab43b6327a95aa7398cb0eb87a9d3a4649d47b4c29cdaaa95a35c3b95b378e91730d9a2226d13644b364af1)
(br 122
(k 6 10 0x2bd9641d9a8d24e5c8b92829d65a5c579d61298391f1db3726e91a83077f9f576a10ed93b4c5684ba0d9a34ccb4e8cb13656d96cd4685dcdd070c12e49dada9c25d3acb8e8bb13b5b305db0f)
(k 7 11 0x7590b6b9d5a60f18f887a9dd629daed38aab422a7d35c8ac75090eaff5084a5af155684b9af254ebb4569fe41d2d3995e2743e902b90968ffa0a12833aab52e55491cd487c551a2e441d366b8d741eaa45c8fa0f45569d488c95e2cd))))
(br 154
(br 127
(br 90
(k 5 7 0x5290175a3c5da9c18271404b622c8d91a6c8b9091a4cd9192e3354a83)
(k 7 12 0x29c60c24578c17592eb93d425cbb50832e7ea123e49d36c146bb4212b99188eb2c9ea228bcdc91c7de2cd11166ab44887f132a32bd0614e8fa5629cc3659fcc110941a8c4193665abc23283959234dbdd1ac502863aa745c519018e99b099186194b53bdc6098b098c81773793a9c4ac6347e4ec316f3691a9ec260a47d371734f29cc319a26f4b62c5de2a5))
(br 143
(br 120
(k 6 9 0x6bae4b50939b522579721ee9b22a98abcb946b146297209b45b151a34cbb42e3aa5106b1a6e4b88bb143ca6d4a32cb914a44b1616cd)
(k 7 13 0x60b0cd70af629823992e5dbd45a95b010ed182f52d66e3b4a52d429506ad69852ad6222b452ad6023142ec9b20d8a5ccfc5ca5c4090b26e5223572c114e1746d6188f5a88157a960b272322d4ad698ad2d602f71da8ca4629480ab5a6294c53350214ad3478304d74688d76c157315))
(br 139
(k 6 10 0x7aa84d729c608a512e52ab5a696cdc3d5375288d628cb66a0435d273dceb5aa3c1014695b1533646b910b8e96a1d6d76698af1)
(br 147
(br 155
(k 7 12 0xa516a5d9970508d628c317669a9d4a196f1668a55a8b534d5b110ad41a762942d67ac11825685a94ac19ed2cd62943f882a34c52d4a535b0656172cd2959633440a9447ad57709078b0d092d54a3d4ad1ea6295a66a2434d865a91184a969a988b516abb19a34d5a25dea8314a7ab2e7e294b514a7696a6285cbb4a57aa0d830b)
(k 7 12 0x1fc82a22eb1a65aaec25a7321688a128f5a88d4450b7890b8290191a6c2964a5a909a584694b0519af1182b53585aabd363c50515ad32d5d6234a52d45296a56b4e16d711a3c59a4146195ef162857c1453b4d4acb0ad295062950214a445d6b515a42d4a40488baca55ab4d1e294ed15e60a35732b))
(k 6 9 0x2122e62aaf05ca360a23d6aeb22284a2ad319a5a8f12128d2d5d6454f169c8ca59198a88d2d5d609a65c55a63d4b52b66f0b14e1071985880a94cd4249b0a569a3e56f7)))))
(br 139
(br 98
(k 6 11 0x52bfcaf0a3449113054a40c641acff519ee296ff196af11e20dfef714e65c9e320fe57a0c8b1727f8b649c44b345b4e91642d5ecb87a347a9fe22d1eb510717241d9a7f9875b35a1620eaf30d16f1)
(br 122
(k 6 9 0x45457cb425c47ad5164de1665cfc2e6827fa1625d972712e2e54223d6aeb14e25c4099a47572504814ea35970f)
(br 90
(k 6 10 0x1d7070f1619fe8306b66ab47f9d6a70e65786b20d461093f93b2b42da61832d3c478c55161f49d3c5d6d71d61da4c94a8b13d4b52588bad9a8f)
(k 7 13 0x334085c9d966bb4d3a43d7232c65a5c6bbc59b25088b2e1e1970f3c64a14e6593d848a77b8eb32e4f191276b99627a29ce73784b4c4794e20494ab648a344896256d03191224ba85970f10b4fe3e2033f6b93f43c87d2c699870b9bbc63a24f1943c9b94e32ca74eb4ddaa5083a954214e42daed35690f1ae50d3d53b4ccd4090f4789727a8d2b446b3411acd65c3d7235c85cc46bab5e315))))
(br 105
(k 7 12 0x3d4b5294b6405d68f13acb15a4189d658445d6b547a4c4185286d294b649a75961eaad1317aa74b513a48a951f0b12d5a9ea1125a94a1daa565c9e0a2047a94a8f8ac7c5696a3b5254254a10975ad49291d84a951ef71ea928ad29493ad6223b4469daf511eb584852a05291d652a3c369126087375849b2e4e9d828cb182589034507f9fca62ad7)
(br 130
(br 117
(k 6 7 0x23c1f53acb2e461973070b54d8a1619721168d27596ff0a5275961e48b15e849168d24a93a7572d7)
(br 147
(k 7 11 0xb518a5ca2a4b9f44ba742c439a84fa3ca94628c5225fe1e4af0af46c55724e86b26c4dd8a732744e8a686bae9cd1ab9609141e49d838399e54a13a6f2d439a0d8207d4eb2d2e5916f29b0b6091e12ecb4e8970c149cdc8332dfe6d035ae44d88d5c90709608a56586f12557a0d8a81)
(k 6 8 0xed42572a308aae546d715e2e445572af6b8b7c75111824bc25ff4b11e4e86b222c315e20cfec57f86b1fc970d63fb5e122048598a8f07d6286086b6ba2d1a22c9776ae62b3f)))
(br 90
(k 6 10 0xeb29641dd65050b40442d824252d3160f37939cc24e57c1d8a6ba747595a1c58a6b896c05234d8cd31506ff22a297152964e7b90945436c4452c5b88b35d68f)
(k 7 11 0xa514acd21217309212ff7bb1483a12f5253150cb3b54a7aa2a32d8a10962bfc28caf6287f1e4af5298327060c758af741c644ca124465a454f5212cd5c91505324d3a5cc9d96970c326f0924e7bc95155288c8978494a92a2b273ddda0a560c9caf3adeaa1)))))))
(br 139
(br 64
(br 98
(br 85
(k 7 13 0x89a2c0c1a7a944654a44982878e896c55ea32d9a19b2944460d0460c75ff0f089305fe5c87fa6a8d035ce55d8cc754a11ea566bdca5a7227430a365a7890f3c54a1071d11b2d6088d20c8f8aabc3099a4b49d13b4122a296327aa348ca6f1d539252731d28246cb626eb)
(k 7 12 0x14aaf08b23aeb53866d05961831d49cff196af41c3c4587b91332dd73949e3211666b2e1e12652d5b3fbac1fdd68b53896c4cff3d465c9ceb0529ad16cd4e8adb2c47a265355b4186165c655e8d12220d1a1862451aeb53866a2c92bad3a0eb45cd45791545d4c44d5e45c2c459374551a66b0d4af1))
(br 102
(k 6 8 0xa50f565a5c25cf511d46a95970f26a2643ac8b61a951ef112e11a85c3d4a22b1d0658ea448d0653c63a46a951e1d74112e23447d05d73521e23dd6f545572ab)
(br 122
(k 6 9 0x53b049713f4b95ea115610b8eb2e1e1d6c350887a4f4d24f1d8ca9414b0f65817cfb414b9429d0a514eeb0734555ea1172976193f49c3ad632d0a5a48a5a689da0c3d968d)
(br 82
(br 142
(k 7 11 0x4fd333ac32d2ea114e2bd065092e29d822acaf08d459ad97190ab5393d15e4b9944ba84a181aee2459e857d6e928d0e61cc8d274d71965c3c42d2b419561153fa84836b86ba2c95c2c47e16431aeab5c93d1167595719273075388d2849ea16651539ca1253e1f1965b4c44d1e3ad4e1128b6b88329da6f1)
(k 5 9 0x10f29e4fd3383bc41fe0e10942d5f2b4191f41d72106b130d0b6b91f53c46c1c4696261cf54ed3))
(k 0 0 0x0)))))
(br 120
(k 7 13 0x3691a30c4d5728d6b889cfd4b53ca70eea7ae45754d29cf24fd7244b5e3aa514d47ad41a6a58e8b93acd78aab49a9132422431352c755a0eb329a44956a991138ea6a7524a52d25619138ea951e224224d24689aa263aa541c83badaecd15a0da4e99a698888999b0725230cb9a7c545051583a26eb468536ba690dac314d34a1641d864a51b150eb53d1a6191f85cd54ac5)
(br 90
(k 7 11 0x8d5193244ceb4eb147aa26619fe8322a398c1898528739bc3dea4a458cddd63b5fea720e44982274ad224a727907304eb2bce6112ab8a84494a6515a4494aff2ad9ad721e3362243ceb399193d44c94a65948d71da6bc7c7a9d70f4e8f514a9fbb452b35fecb0d733532266162944cc8ad2e7a969371fd9a996189287d7a9db490ea3ec55628f)
(br 102
(k 6 8 0x404714e9acb913a7fb2c5c865274b9658889a4ad0ea9947a5c758eb14a75ab5ae294eb1323ad232d0ea226929eaeb4cd051eab)
(br 98
(k 6 9 0x23a4ca3c52ae4f30f24696a1e8a9334fd0f0c2eb9b841c52a9e9e4b6264f4e9152228e9ea60a2b0f5ca3447513608b93ac7591952a3c1e54aa727853a26eb308794b45c90643ceb53a362aab)
(br 122
(k 6 9 0x1825295b4b058a95970f27e758e6a587594a7387a2a8d0a560aac2951e5c93723c87a7446ae59697)
(k 7 13 0xcb878cb0f283a9c5891f29d82b969834cd33925c3dd0f34d969108d34d96b10d32ad4ec18c846ae44748d1d6a7ae5970f15610b6b9b48fa1e7d21e29d1f35e22589828d5cb4e2aa50eb12e75cd435e4248962a5698529d611b296b846aac46b5d72d38aab4295829683dce63fd1a4ba963222aa7878a732c539971d14e39c2429e2a4e8225571552b5da6ed)))))))
(br 82
(br 135
(k 6 11 0x14d20e10b9dae49dc468665a27153d483a865c95d8993722b43234f15395d235971d0a19ccc14193b4dc276768ed0d4e1f54330626ed)
(k 7 14 0x8c93f78c4d0b2321728f32da623b1378bdc08f6ba0ca72e5a68c93315b3f78847ad46193f85bc59a234c37a87f1065c94e29cbad38ec1c808bb336221ae61c55a6454ed8c846c540d34588a6acd78c7c9193752d6a8c92314b6b91e26ec344ad48090741a26f166819d6b3704f2ecd2106c332ca3197685dc04eb2662ecf219a692044db051b2326e27f0189bc63aff))
(br 90
(br 118
(k 5 8 0x23e87865c7d2b7fa24478cb4b861a5c4dd137fb35133f23e87c547f87ac7e1e1eb0f3fd4ec1)
(k 7 11 0x3fc4db0c8ab5c83b346695a26ccb3689d2b47fb35121970f196ff9191320c56bd60e42d230695d8bb2b5ea66c1c3360f15948654f46d212ad1fecd48d159aa6433536538f5246ff455963fd828d0731137faed1229ccb44e4644ccb4b8d7136478fac30fa34aee0e1d43e93b3f928d78a82b52e8ac7cd709b23cad4c88f38c1d9b11))
(br 86
(k 7 12 0x10744cc25ca162ac5cb5d09888b91fecda095551495aac55ccc9ba264ad137f8d383d04758ff7893f1730769b5e3a75115878f535da6ed23e2ac76bfc8e9db0f898973c60e0a3131feab13744ceaf16688fbd44760eeb21683b5da6991ea5c9074fc9bc3dd68d)
(k 7 10 0x7fa0e8d21e3fd1aed12e13775a3d5647d0b19689bfc3ac1de20caab3c455a3572cd18232d2e41c23dfe5554583a5cab065a26ff41eaa92bc59a41c6988f2e4cb4bd04899fe87bb48d0d3838977f8659cc9787c75ea9d))))))))))))
(br 107
(br 94
(br 130
(br 129
(br 77
(k 6 10 0x4f51b02c6a2ff2754f2328a46c88bfd2b2b0de516461bc971ff235389f246ff41c644a89d1c483a893f295171f1063792e48e3725)
(br 89
(k 6 7 0x1c43897c4093a29d5f8c91b274e26f0f25c89d2e4e29f058c9d3a2333d1d685c9c52c466e27434a7c68a96367f)
(k 7 12 0x990659b9fe5c91ea512b3f87d2e63e47e169724e9b91e24a8cd2d3748c1fcf6495d66fa789ac8c4ecd64dd17197f8ad9ac4e9ec8b8fa9c60a468f8b91fc8fa4a9185cbac8b889c491a369e08b8da473747d1248d1f16a41c6c8d9d660c9c9288b9b9122754e275067f2369192388a367a47c45983350fa237114a9fc529830b095608951f4b988a34889c656294538fa514ff275272308b538a541b06329f)))
(br 117
(br 147
(k 6 9 0x5ad149286f5ac6c37a7417cf24b96a2372f23b2b09d4d92f5337acc4a9060df4f27a95ad437907258d8b50e3254e9729f16624b4fa98831ccb92753ea7)
(k 7 11 0x22c97aac41956af29c91a7c9f92ba2a6e48c9fc6ea27f23a8da224449f222ab9f88b24c9f95a3457ca0abd3f12e25cb95788955cbe2627e464bc5594e2355e4fdbe373525e4965627eab092a8d164625e9aa1453c80a4a38cfea3398da6c558b912e77a2a124de3a29f394de3625e9b09b208b60e2af55d3e4b0b))
(br 147
(br 75
(k 7 10 0x9f2ccfe274f613a5ca7cd74b0b3276260be6b24e6e2764a1873f424af1868d5ccac13f2524b1fa995344861cd6c22e4424c35cda49b92ac1959390b976d060f0b15e60885a3e9529e8a47837a54a7494a9c053a9b)
(br 87
(k 7 10 0x1027b10b40a0c3794e0aea78d86f4045a94e714e86f29d721368125637a644ead452cf6495358da9ed2b30de09ba9a9d022d422495599bc5396a84a0e36c109d379721bc85a0ea70707f5a84e91a5b3d91b13a8dad53649438a044fae438a3c2c56a76a75073f)
(k 7 9 0x839fa469b29c29ea737acc5894a18d4e4d492cac4e89d41cfd3648c24cfc379da918c152a753e294811354f837a7d8253c6c5a8609be569d599fc4bd4e1a3354f837a6c418dea70939b84aa6cde34646216d141a7d8273)))
(br 141
(br 57
(k 6 7 0x41a6c4de6aa70deab26a4d54e163494d5361fcd1465354fc8c57868a0d3e46441a6f355392320d36c1)
(br 66
(k 7 10 0x1494fd069f05316d3e5393f41b0c5253f41a6c3793e1be8ea7a7eb314e1945296c830d17fa7f234d93f202a55594f2762ac6fa8cbc4d89d3fcfd66670d142eee0df2f598b326c9aa9c4d9069f6084fa3441a6e7e8b)
(k 7 12 0x8d5788d4fcfc12b354f94ec108d29e6a29e3227e1651c16d8238cd4304b3a3897acd4f192923066b0b5793f29c529354ad823d93f41a7c27d824d52b528b1294418e29aa7e7ec325651e6a4d67eb33fd2c5994f4fd365385994b2f3fc8f4fc615a820567494d42cc9b14a3ea7ea33f3f89aa168125eb329e26ca77fb04288a56088d38a6b3f45885a04808e229d02b325ea7b04ac94a3e9259acfd5f39)))
(k 7 13 0x9f2cd2b0a71f6264de3a8d1025593e50d2b4ddfe4dc9bc651309f49cac4f92b7fc8d1a4dd2b3f92f85c2427566404b7c448f11a9d4f91f235562569f1069b2ae1204acd19b9a5663fd2b618f67f08f3fd86475564592b1ec8b2ae128d1564e92584a6d2f3f11360844e6a4dcfd1e4ad3f4e84691138cfd5605fa3cac22e570b2cc97a5689b041ec8b2ae265156f95cfe12af)))))
(br 90
(br 146
(br 136
(k 7 10 0x12326693a5c49d3eeb1035294e4f92b116734b89925d67370c39b90349d3f3d861cdd4a4cd2742c9589b93a175310b61cdd2e8f09b1ec7522caf9f854a5e6642c712a4184f64fd2342a6dee1c4a92468f87b9fa6dd6ab)
(br 128
(k 5 8 0x27caf1d652a9c52a3c3ace2ab2363e92e4dcef1fc83236b34ccf48d90b1671ba089fc6e469b)
(k 7 12 0x57acc5064e9d23cab119a391926e9a26c999a826e7f4712e1ec9b93d344dc8d622367b3ad2307b4ba4675a9c4eaccab1669688591a6da30914a26e6aa695948d62564a548c4eacc91a6da212e4b2364e91f3bc866f1d623c9d4b81a53a7f3bd665d1527793723a0c0c688778feb3a08ab09d3facceb28297a392109b66d0459b466a4645586747b454b0b)))
(br 150
(br 136
(k 7 12 0x2569b2a49fa569bc9c228ae4fbbc7787b9fa0e39895112779d52e41c972a661a25523acb3224951948d8b68f097a99de7393d1444895a3446d0d35256ef4b895a3e4f0909f26cc248ceb3983ace69f26c3d880a6e7e83a3e4e29c31a7e9b27c83a3d521de73256ff1863da3d2e7d0f612a4ace28d55838a556646c9faac8f4d88d1e441a029b9f430a553ecd)
(br 132
(k 7 11 0x22c599167f12380962608ab68a34ef1824854d3055e759cc26b4b4acfe1a47548d3618268cd523468c1345de22669304d1256b18ca5c26e4226e022ada2cd182688b130495acc959ec68a6d3a1370112b4b8a6d4cf6b13451f27)
(k 6 10 0x6125ca946413697908d127b2147c1c5884d94e7325d820fa46d069f1074f9524ad2ec30712a512ab13383a6e42ff14e5991b4d822dff132a677c6c8dd04fa157130b3a99df1b0a9558b38dd059b01)))
(br 118
(br 136
(k 6 8 0x49d2309fb0d2e39cdc95907938a6c9d338c88b26693b0e6e8f27e2331f48dee2249ecdd2346666ab1663bd12918899b84494aa908329d4b27aa88546442bbe7b1b)
(k 7 13 0x4d93a69107b6ac43c92313626ddf1b1372744883264952321968a9ea15630913a478a9558650f2ab13e4c91e539362656626d124114e478a70c39b9fd124d94612286891135b236b31134b2ba1c69b198593748c619fc30d12a926c9194a4bc65ff21))
(br 154
(br 140
(k 6 12 0xa9052d16ff2ad3b53a242ad1254c8c2d34544c44918b3889c49196646c4d91ef75287fbdc7f9a52ed10834f94e4d8a725d124684dbfd4ac1)
(br 132
(k 7 10 0x652352e16c6f2569744a3c898b3958b30dea706559a0e7b1b13f23c89a569744aac2ad122ad6650c3fd133d908ff08d559fe898093f44d8229c4a91a9f1121ed1aab68d2c8d89b7f95723045a65664bd0b0ca9ea56c34b847cf52b1664ab453e46c8b3ad4e4f49523446a255737)
(k 7 9 0x47c47e369b91f030a71364fc8e7a30c8b2ae6eff0ffa588f2ae7e91c4c4dc93c4c55a969bc5c7f95723ac84fe6e8f0eb2bcf744aac999eeff52c045991275a3e44c831324d2559a2acc32cc9709559b3461a966f11)))
(k 6 8 0x10714b0b3fc99a4e8f8ada7e4629e68a7e6f1123623e4e26cab1573768907137033fe420fa9f2369b11b4da26022ac55c8c46cde233d)))))
(br 85
(br 150
(br 84
(k 5 8 0x20c8d25c44c80ccd1712ec313f8ea628b329310f729c74ea89)
(br 75
(k 7 9 0x899d4448ea07b9fc2495a7f114aa6c29c53ac63a1a31d899130d191a5468cd6124fc8ed5491a5444e1222c329863b35808650c3350f23099a27e6184a56228d089d044a91d32b4612476020758e8f646cfe22ef)
(k 7 10 0x4fc45d69b0f67b8d175a342a69b3be0227e9b465ee1c446d2ccd75a744fdfe88888a566a2cc38a22898c8ff4447b1019a93f27e22eb46a2c0e2834e875cd51a2228d0c2ef101444e242536eb4a84450623626117113893521245cfe02425de6511138a5512af)))
(br 140
(br 123
(k 6 10 0x11129489cac91855aa8a744d112268152bb4449664b94a25d1e14b37c8e26294972468553854c8cb338cd426c9f9188f2569b4b9214454a07142a7d6725)
(k 7 10 0x10b0851d66a08523d7cef9292529c49cde3b091da8881c88154a3c23d531152852a8b1f25f0b26a92c252f3314a928a5768a2cc41528385a966612e6584abc288a510a29e6a5990b29d4a5145885a955e48cb3102a50f65988352a14ce30c76a4b2308192a95531b))
(br 145
(k 7 10 0x1da26e4b511ff3511d8892580bbc11aff9a89b235526704fd3646c049f95246c466613f9aa36129727e9292e27e4fa6c8d6691d4955226d1d4953524b3f8089fc9427d2f3584bac336029289722280a16a22131d469413b44dc955222684a02a0853c050946a148090946a5ca093e46aa66af7)
(br 160
(br 133
(k 7 10 0x2149545c44428a2994750ef8d9d67ba16231d0b38d895a5cb37b94f34468a6dd72506157854c6e6259892a26f725e1032f47c252e13ea7a5e8b25ea79842255f1308d45b45d735266848f72bc8fd364209b4b966f792833c6e62ed)
(k 7 11 0x13f3ac26a898ea4aa9044aa49b8e8495359fc7c47d3f9ac4dd626b1f089549364fe6b1d7b8a4a7e9b24aa924aef8dc048e9632249fbac7599b1b0898e99af79a83ae3647dee851ee9724a4aabd361171b2bc8ebdc172a299666495ee9711f4fe3a15e3794e6a53c9b92bad5209544abddf1123a13795a2697226eb0979bcfe6a4bd2b0eb4d4e626aeb428b366c6d362bc4ac9fcd6268ea5ddf09))
(k 7 10 0x10b11d54a244760288a16a50479949aa3a895491b3f26a2a476a6b0b4596642d4b1b10b8e88b23aa99a88923c47c2d4a42d66f72124d62242495ccc9fd0c4fe13358e8929948f23a895483ac75257791d23a92bdc95cce169723a4d44951d37aa48ea6a8d808278bf3584884cd51d08b68c9616eb)))))
(br 140
(br 75
(br 146
(k 7 9 0x68962b32821f622589cc4b461a1562548a94447bb454a8f0b395a164589b4cd034244e50977c2ea63dd6f206859ef5f212ef2269594785abe8a81020d34d229cb32c697a6d021ef0b40c479664dc256213e4089b58c2477c0da29d)
(br 154
(k 6 9 0x3dd0a44acc2628b548a2ab4ea73045a9d0a3a8f73454a54a3c15e77c2e6629c22ebf137b96d1174581889cbcef29c45abe12811a23a8c3958a51d5362574d40c5295253d2d16ff)
(k 7 10 0x9d769ff3122677c74998a9c24ef1de3dd86ff969334b43fc9d98bb6aa7513a47841d448b3ddfe4dc888f740d4cff8ea1414481458be959de3fd1110258899a2e2268c74ca4cc2c5fec3113a9933689df1d3ad1468a22998a711711305ee1393dd1e7f9443dd1e4e836bddfed124e99a721ec9b7ba05daa5)))
(br 65
(br 87
(k 5 8 0x24d0254883a068a551da46e6a22e8a5998222ced5160e6502a6173349d1e216814e8ed44636a5)
(k 7 12 0x11f23ca923e9b29c5991e4e884a6ce72708f3fd4a26a52c7c29616ef24652bfd3614a8f47c4ebbcb38fe29516ff538529094ebbd6610a52bb52514a2136f428a09873129553354fc6c5489f2958210a9f8489b9833b538a708ba6e8fa1662608a952a7cb34589f13f2313a2754e222a92753ea513e2054a12ca54eace4b03))
(k 6 9 0x1333dc589832d0c329dfe4c62241c998a77bd4cff8ed5421245c0c4f88b5395252d5f1b9887ba36a791881a369f2bd8335)))
(br 75
(br 150
(k 7 13 0x95aa41fc8ebbe123be22b3097a6c97bbe122a7273be224042553e77c2495c466e7309b4d5273bc4ad62751a249d6295848752560e1de5496359162ed25e9fcd6261ec54a2c998ea9b26e3a92b2b88a3c689211d49583895496024fd2b24a95c9c8d12a0eab192a6c8098268bbe129d1de226c32d8c3958ad23a29e228d0fa5688332aa5163bc90a22951ee3bcb1242ad999d536ff)
(k 6 10 0xeb1ec14ef78894384a6c8189f3be22849cc818ca42503959d7371da136549df458e92b2a457e069b3be4a9d01853f099a89f5491a445deb90b6544ef1094f91b353582366b091091df333ac7536ff))
(k 6 9 0x26b031fe5cbdc84884cd6067b9cc96a3a9ac6c406365cbac46ceb236ef8e880a12899a28523a5caa66aa712d475358d9090852d8ea7bc75fe9b))))))
(br 102
(br 85
(br 133
(k 7 9 0x15b2134499935294b38d92b27c4ad3eb37b850a951d3d459cd42964a8eb45d7371ee26b1b3dc4aabe621ee9f0af4bdef2b095578815cc852e0cf1b13ef759840c94f50815c95b2111a47e27351524e88d5ab45d741)
(br 84
(k 6 9 0x3bd7e3b130a590a3aff2820ca811d440a963b010654acd14b9663453f4748d0835aa7e462568b8af9fc5457a5c9face5a4fc5a8ea4a8ca971061dc655cbac9face8311)
(br 77
(k 5 7 0x13f2bc84a2257cac4555e7b91175a7c23eeb88b44425117b91140636b3)
(k 7 12 0x1da22a3dad6233f2224a96668a5c34622eb09588abc7895e28478ae495ad51615f2b3d52a4fd6668cd40814bbb6123b62a45457cb62215f11a188b12e3dad42962284a2aaf9a891c2425d2b1104ac46bf150973ae222bd3f1725125e13354f87aa541ac739a91545ae426a9eae622eb12b3d52a4d47aa04f62232d8a94aaf8b8ff11346e7e9192f0927a13f5f96c45a28d))))
(br 90
(br 82
(k 7 12 0x345111664d9de28cafa588b093a167f50acc59b465228c8892944616b39b9943f91148506658779532122546ff1a28087f3bca99088d1529f9ba3c4489f07f34acc1666981b449b9284f87f2256649537034466af1)
(br 76
(br 120
(k 6 7 0x1172870324ea19039ec445793e4588b27e7b210eb48e0622c9527c9b88c944f826dd69588845a8c29a7c7582ba549f91a6e0735)
(k 7 12 0x15e4fc251109f51c8ceb206137031034da7e4626dd62544aa6c9f83ca423626ceb81d064a41c7589f50c0e5227c57a471b848a32bc85a5d071094fc8e4225c4bcb420c954fc8c4bcde22730ef2a45047b91a0e955187b1de9aa84952424d5219e9ea4860e834fbfc20ea1948a0c0e4a50432c9b1ec9fada7f351519a9c61240c970ed849ff3f41e4227c4a92e27ca975d044bcde228f))
(k 7 13 0x85a0e7fc84f1216d10de7f8f74b509918613c496a46859fed19484abc44ba12d19aa3415b454b4b990937688b99a8969f448d729bab5523dd1f4d4418f27f172236b39bc2c45aa4ba494568d14ad2b351355c94d9bc2c41cd1419fcd212b3512a68cb44186b5c830a0da33d46c442364b52783ca4368bb091293c8da4a4bb155090b0fe77952ff9089fa0c479673714195a869ba548591a54ae622ed)))
(br 120
(k 7 14 0x1258881bd2b119a814d173546ae44d62e0df074a82664a41d2b114f888911908959aa2c938a59fe4a0de959ac5d4aaf0852544aa6d024949295a8509b9aa56222228e9fc1fc4fc466b1724e0a74b3f87f16557551328a61ed270a7513cc469e13f49d513fc465613f030f3114dc941fe0e129594ff2581b454ab3)
(k 7 12 0x399d69f0658ed3bd3a9f598ef24a848a976a7d720a92753e20ef54cabc4e8d13bd3eb396a5c91a2a12f4d61285bdd6623a3464a1b4369fe6b3726ab92bc9aa2a57a348da124266a92a2a216f75995eed4f884a0eaf4c8819ee8dacc3bc8e9fc14d2b0ce3fb464a46e3b0b59cdd4aa1))))
(br 90
(br 118
(br 105
(k 7 13 0x23eab2953f4545288929d57170b182a122c62a163098b90b11ec308f84aae4295085c7d2f21727909114262e4467e071a2c4445e3655c264611f114854a484b11c488ca41434995a3c95c6c3096245d3f38aae2a9f1212ac23e42a513e47957158588f564448ad2267f451124193747a9622a924e34915ac844aa4b12469fa29272424f4da4ed4554c6d4a23c95aac8d95658c5612ef)
(br 97
(k 7 12 0x11f2f84a16465ff4d454388ff3f111458af97d4622a9fc44b13f9154fd0926a93cb52e4248925a9b3d6429509524eb98890725ce222a8b216975090921684a32974566a25d15296429f2322c62a46cb9106225565ccfe221cc226261bd4a9faac44d3f44851a248352bfe42a912f84a26486162a48b0ca7f9f91146489ca5217b85f29e459bc9f12a2b9fe36b3)
(k 7 10 0x1671508b779531122a217114a9664544552b1177895c4552ab22a41d093891b41c9a92b93c1412f2b49e8309045caeb294c554208b46cfcf746c2827b95c9c8da4e95aa6229f1214467e0ff8cc854a4fd23099cae222469b42e42ab093a2a8f1367f95ac52a0a590a2b0b27e4852e25d564556309046a5e7e2bc9793c45de216972bc89a2285bdc57890c65eea52ad66cb)))
(br 130
(br 104
(br 85
(k 5 9 0x2366997422e7e4fc978485299e368d027e369f97c8b25d1a11a7b11146a25a72d)
(br 79
(k 7 10 0x919cc4bbfc11a8b9fbc4235a634d1e41c468832eb04e678c9c26aa4a951a1e46996252a1449cc63f8836997452a3434c7f528939ccd3919f67b1b0d349d1e52cd320e91c9ce634c919cc4196691c9e372d)
(k 7 10 0x2067b20646d116988dcfc9ebfcda13c81bfe469b046c6e7e8384f0579f97e46a312d8f91e4fd2b40dfe97146698a68fb1942c4f5294dbfe0614947a344d86f07d2fa8c9b2488d1b51f3d8d89b136449ec4d89bae925a69a422eba46c8b9aa35e2a5)))
(br 129
(br 79
(k 7 10 0x2341248f368612867b5924e4da7a469447fa22236f1529f45764e8593a1f67a246f12561e51b22e7b1146ae47f88cbfd291ff4d3683197429cc629d366d9e8a1ce5294e84ad3d9aae49546b041f67a1828326c91a7e7d2b91548c94b0488945919f4e64fca513d9fc451e08352ac4565064ab053ad3)
(k 7 10 0x8d11659cf436a743691ed321629cb31a66d889e21749d2341ed4e6d60a944b9ea0fa4ecfcff4d91f2529ebfc14b29699fc971fea736ac48c9a6598a10feb311f7aa54ba2e49b11f3d982954684aa2c870de9b26e69a3c2849b2228fa68a12228f9e9448a937858a18f8f124e8fa688f11e7f07647a6cd39ed64da26ca123e972949f92e2232b8aa544fd364b8973496225c8f529b4fac3))
(br 89
(k 6 9 0x1d65d27b1b0fe9d0972e93ab91d63c55e2be4e99041c9d0b5ca948d9d69faac1fe7e1e27f9392d1fe36c3)
(br 79
(k 7 11 0x12724e5d3fc50a941b4fa12f274ac444d885a4e7348cff4ab0447c576227193a1648cff4451ab91113891b274fa0719fc451e30460c8d2ad3116254789a422d1b2ea862a25445a5685a852e116a152846a3224e6d235376d0ba5291b3d2524da55822942953f8d861306528314aa70c28f255a612e579d69e9741ad2e424af304e61c48da7e5345a357335)
(k 6 10 0x34c759a72d22227e8d789a6ab27e698d33064e44447c9e9a11651a4e4ba84398de7fb051196b0c3f9fe5788f3ac8aa22af6587f25a97618af2ada6b1)))))
(br 150
(br 88
(k 7 11 0x15e7ac9c83b4c424ff4468651c9bd6461c464e1fda72b106919fe09548e570907336c45a69f0fe3fd2e4787d48d078b90715647c4488bfe7ea914634d1945d231d6919cc91c9c4fd2b2a727a3a4697848a2a5291a8c49e469f839071a67b5744d93f270daa90da46a5e22d1)
(br 76
(k 7 13 0xe70725c398fe14b90bfd11223279f87349e0e952224b8ff83a7c3fe0ea906513eab7b838aad2eb313f9a88f09f75a467349e12254a922f2983873117ae8e693a7c23cdaef20ea988b4c24721898778975496735808b32544b8eb39a4f35848951a69392eef12e25e4eb31664baa622cb)
(k 7 12 0x242c3186b31fe4552783a7c54d522544591ea92e84492a4592ed13489dab48d9f45747349cd28488b3ac759ccfa5d0d25493723c549a31b3eb4d3e25cb327c27e4e9507d4f94320f274a89722c951f5525d61c4480a220ff9ac25820de91ca5091d6478e684c45a221341405111491cc28a5e1213e779169788b455620260a22950de45dfe8883fd83099aa7c88aa5868d)))
(br 122
(k 7 11 0x4f9c448cff4f869a7cc3411073fcab94b4449d23849233fc83b4e4209569c1d0b04ec85961b445c1c4fc8da70394a644660613e5652936c0da630c81b4e42485821a63489d85c948da0e49cd38194b85ca5a2a510a4e88d28f272474553449e9a5351a536471522a1ec9781a472505d819fe91ca52a14b2529b1954848d370314b0b05d276072509b2ac97a38ba2354d91c25a2b1)
(br 138
(br 88
(k 6 10 0xaca2204b57956d3a6cac1573d14d4a8fb2b69a7c8d83ebc4cb9f91b2ada6a90958498248d198d81b4fe9b29c4f63694a7da703109a59232b288b4e3634d56ef)
(br 82
(k 7 11 0x8b2cca589f13f1169846bbc46a7d831b1de5488ca2d862a44f4daa112554c45a68f0b32a62223602ab24260901548971213e9594850136a2dde14e8b26a4fb051a1359ea7cef2a48889f60a364623c53a2cef0a7819dec110e478949b47d45c844789ed7d16235de235531169ae44f87d5489aa2d1a02d9f5523fcfc3f93e59c6c26c7f368a927e7f3e87d46a2d86f1)
(k 7 10 0x30c3e94941cd32e55a9f0ef568f6254d28592b4fd274d49e8ef2a55b2329a9e91b3e87d23e515de751a55ad34f89722c3ea7c25cfaa934d871104653ec184848ca7013c57212a4fb04f19484f92af11f44d5a709095a54a95593d27b234fae6228d)))
(br 82
(br 104
(k 5 8 0xab11e34cf459a36535e24450b479b40de4fa0c8f8580fea381a168326d629d)
(k 7 14 0x16654cacaea6a4e52723d1b4a4b93692b2a4ef588698a9479565cd36430b26a0c39b9728d9a75909ea7da7293688f2e427c696991f4d90847b2c4394e1069d4fb4d620fa1b4549f69ac378c0c06d5ccd67b011e22e426d86f1369354845caa478a423c5527d136479272a42a4d347cad726da688ca6f351ee999b430c9f9bc848ca464846d9bc0e7b11))
(br 88
(k 6 9 0x11722227da7031ee2748f81b4484909a38d109b789b6233f06d819030b3a7f4da3c251168a5c14e0fb3d2753f036990940c81cf426e1281a75a323)
(k 7 10 0x1a2ab172789a23c6069f0b311ed111ea91a2952e849d727d0fa7511e3acfa24e2a67f2b5c8939a49bc25a25d4f93d09f3e92b4d12a548d34f87ba7d663c5192a52e5d61c449b9e226cd24849fa473509f3bd2e5d1099aa226d1de1568d9e33561ace7a34d3a99))))))))
(br 97
(br 118
(br 84
(k 7 11 0x8e8f78992a7abfc27ef57f825c4bcfe3aff23b0b9ba844cd164b9ee2cca51ea52a5e6e20ca54563641c3dd06a51ee977fc648fa7e14b1b11d29f199aa42f7858a0a5a952669ba949ba5b3f8894f47d3f8a93f09fc75193a92a9712b8ca95feab12128a409569712e2acde2053ea5242978a14fc56164ac52cdc8a89f52c7c418ee1069f44cfe22d3)
(br 104
(k 7 11 0x93a370534c4c53f4591144d462630b6992d4baac8d8891a73f5588da1566a1142414fe20e8d2ad462150b415a625b1d414f52727ba1449e5a954bac444d1146a4e2ae161374592f3349c106ff9c88342c6c8995d94a6e20e3622c8525c8da0dfef78c8249fc379068516342d1e20e37278293313799a5c4de36850de4793f2712b1ad1e10af58dc142053e5588511b3926f2747c2da6a5)
(k 7 11 0x10b6987bd7c4091f2f12e46d4b41bfe32a509152962216b92c52e14a8b28c93a169750885a2c9aa8c96a169755882a9442d094bac5a634c7a91569a86429507521469c555625c8aaac28c489d66a46a0e2352f055c88d852cfaff90c6493a37051378888f85847c2e42d352a7c0ff052ac4150b42916a18d8ab14b9a9164653742a85ee3dd3f1ee84a0497a7eb12e52eb3)))
(br 122
(br 105
(k 6 8 0x41482aac47e0655a648a94ea108db449582881a9d02c126a25cd141e3aa908f6888eb46360fe4f50ad182a0e4ad218a894885a5e6e652428ca52810da27e8ba992128e3fc6e7a4551b46a3e06a5)
(br 130
(k 6 10 0x212d1095959a2a326a529ff3f0a53053e07f9fa15662164d49aa94ff3fd2c609cc1bc7f8ae3fcfe839ea15a31b11b2cd425888d9b5824648f4a44f5358fbfc1fe7a2c4d146c6d4b03)
(k 7 10 0x14195ac4589530711d54bfc1464ba5446aa5fe22c9a91b0905d5295246c0c4ad17999174d636252a5236070b9ba8425e5a8493654899a371d8592d2671742d094542266a52a5b1b46aac0fa815095240d6240c81ac4448ff4baa51a1533311b1b14d3e8a12c48146c0d4b19)))
(br 130
(br 82
(br 129
(k 7 11 0x12e631fc4fb4c4592e3f9a67f9e223c8b23e5398c889a27f172d39e9749fa163c50b9589abfe3e9b895bc4ffa68b332d3723c8fa36ff9e9b48c89723e5b4d89512b372c4d126ef13f88b27cb13461624b3f2c4d124af1699f48da568c929859291725345b7fd263e2936f0f27d2168b0ca6d16260a22951492eb466e8d)
(k 7 11 0x13f13760c9cd308b34c4b9a6b92ae2b4d07fa5a7e1e4c193a362921f64af1698d32e45cc9c454851b47f9ec6c4967e459a68dbc66a9f02ebc4fe3c64e29d0b2448b23a7f8dacc85885a7a469447d3f827e6e8d11e69cf50a11d3f9945387f13635b4e9a9b8d385a3e4e44c46c6c8d87f9f83fcfe4e69c75e2d1))
(k 7 10 0xc125d733508fbfd821b44b91f14f2936bfd6222c9729c7fa7d73030973066a236ab0fa84ac6224fc60c6c4dd4f037fb449f8b3286062e64e2e5a63448dacc7fac4da34cb110b34d7258c0cd13e8ab1bc46da281c4447e06ff0d1306da50e121ec9730573354683fd8211f4bbfd632b055cfd2e8d87f93acc49d1b34c975389fa5d6208db7a2ca334c9755b465a95))
(br 142
(br 105
(k 6 9 0x42c5cc1c17c7f45c5c2e47d20d2e12e1ad16b920c9b37aa4256f10868188825cfa811168f85a7c9385f1fc8f27e6e8389f23e16d1)
(k 7 11 0x16d3ef711a216168b1a285a5c688b3346161fe672367b9bd52ab1a223c97858813064e2cc40aa5ef1924e22d1ba78549fe7e1253fa573f46d3e23693c844d53345a37178083ca8c11ad1136a94bcfc9a83fcc5531b0fe8d81751a6b16589a6e50d067f9f88d26ca1a6ea999a2dfe1fe1dc8989aa49b9191125b4dd3e59cd498a2649c7f262a9448a7277014dc85eef1))
(k 7 11 0x48445a37352530309f9fc4d8fe8b054ccd165da683fa2c465164fd1b3fa7c4ceda27e45c85258893f2669fa2e9aa93e87f2369faa48da7caea9a53d4b4fcd64fcfe8b46bc4908b91728b2ac2852a8f9588b1fe2e45c95c9c95a353e3c5292e495a545c845d35e2a91e3178388ba2c9faa4aa9e29f8888c9f446ca42994e4dc6c9e91a88a3c5392e2634f47ae606d3)))))
(br 96
(br 82
(br 130
(k 6 9 0x173155744aa2a0d35cc56bb2b2528d89f8ca162e4958fc0c1033d06f8c9a626caec65fe6d1a69d81a9c5184fb4ca30da9b4089b9ff194a60627c3689f41cf4acc7636d1)
(k 7 10 0x27c4bbbc4d91a4a53329ddf030a78d845a0ca71f5031908d4589513d8ba7e361168ba347d408ef206779f5171268fa0e85a2ca75cb4c29a2866aff9183681f5070340d342060629dff358c868c2c29e3229c9f9ba364ec0da6f51a642d1934c8c9a6a74f89f10699a4f190a7408ad4fb4e2e116ff0977fc8c4b84fa0c97409ff1909d85b4da31d))
(br 88
(k 6 8 0x34c4a9294b89f3bc53a55a71513a4089f818b31197fc0d2ef50579ff2d4a84ba756626c4ea7cff8194f05)
(br 130
(k 7 11 0x4f606a725a1b52d8494e95040a9d098183fa4e8ca17094b8712e5033788fa4ea769a749a8b940c455035ca04ff08d8d55e4891f46d155ccd5164dd3d26e5053d5c92b2b26e8d9fe15f2b5ccd6128d24e8d92a24d1ad1)
(k 7 12 0x1ce6e1ccf77f9728d11b2367bbfd1a8513714645bfcb99a9a23fc46e463fd29346969b9cd423fc4aedeada17091fe56e12d14b92145cd1141344bf35236216adade739bc25a67511b69875949351a691c5c247099ac6cb946c5469869c6c8112eff12e69a763af5))))
(br 92
(br 118
(k 7 12 0x4b92b92c2c4b88b25d670910b529099f84fcd48bc2c888a58ebbca98d8a97b877c447bc2c4ac252e22c9aa5c458954b9670b23a9589f9668b2be36ef095c452a59aa682ab0a95589f1deab3988d2acb313e44556a97b8a93bc455de1dc9529552ab518952cc27e133522211b3f8aaa488a2aef4bc8c4b9462350b14641d2f2711b2be2a22cea0af49a5d1b354f93542d6705)
(br 130
(k 7 12 0x3c5568b0b14b9d6af468a52c5a75d02dabcd33e82851b1545d34127273885293b2785893a5c4ebad1b126af0935792e75c2424d118a91f44515afa168b468a5075c255e2368fcfceb10953e563c53f27f4f29c55168d9aa7c3aca322d4a2c4424a72c4e32715f0b4eacc12f0b4f8a722cd32162575d4f5a67d5289f2464994a4fc9c4fc2cd34e897097246eb8493d22a5345a7c27c8b9ea9d1b03)
(br 138
(k 7 12 0x2c4ab1094ba342a53e13d4fc451a45d62f108d11a8b888a325d62d31d659a0677833a355251865bbd250ab77a9d2e22c598974fc9c45ca7cd49f45a340851969e3ea2e3a0ce8b4686d1f53ea978811a8ecad52779bc95921444f154a06779f4214a95591d1e27d51c5c65878ccc37a4e0e47d3f1434aecb5f27f5588895c5c95d3e168b11b22dde2c445ab4359174f81a9da6a5)
(k 7 12 0x12e2a5e26988d34c9f9a611b094bbbd5625c216168b11a22f1b77890a232b27e2930b8d9ef4f54aac49c99a5dde1ef2512e7f9df3354c8c28d664588ba6a8b4694f2cc9728c3ebdca5a7e28cca9591b157331573fa7832cfc37cadee8b54bc44ade211e37cad5229dde26290aa42a5571785890a2d1783b4d4b1d))))
(br 101
(br 88
(k 7 12 0x8d28454a168bb4c69c54578a5699152944ca12eb212213117594aaf0da425d652b4d2a13aeb598699f45454e8d08f3ea7a46a14a3a4648dd62127f5987d52a76070515e81848d254ec0e0a2a51711947c0d1a4548ac5d56f522e28484bbcfe1568cacdee14b190a545632ef5788a9fc5593a9f14a4a8ab2753f171028a91584bbda6ed)
(br 89
(k 7 11 0x3ad03132af133273d42052e578ab0fe8cc4c9b9570b7bbb45587f464eb0af25d3327085a05230971e502424e3274fc0e0a2bc8c9de85a5c25cab8c8a12ae16f776a743dcaf22d024e9da3b440e33290f78ecdd4213aeb40c93abe0a3b556a5)
(k 7 11 0xeb95a544551946bd47792a8293e25556ed13207d40a7e0a42c85a7c69c5c85bbdda9d1275162222ca7409427aa2a205274844ce16ef76894a4e8ea2b2b24e8ac5c465db210ed4091e3e94e1deed44c45a624e8892750cae0aa5)))
(k 7 11 0x27e370524655a748d93a55927116a110b458eb46d52ab3c63a4fc204f13fc9c26d0a938379b4fe28c939fe3b1b08d9ec8dac4fe46d2985c0e0aa51279493a8d826e7f589952e22c97559e2ad12d51854aad059f89f027e4a9acde16a1152ab14627ea53f93f1627f1326f27d0b058d85293a9f22227e32970fe839692362966f1985a85eeed))))))))
(br 105
(br 119
(br 106
(br 92
(br 142
(k 6 10 0x11b4cc55c5d2724e8bc548a8daa70ba3e83cab45d9a8a11167d90887368cb4ac9b40a5c21c8124d5e22d1755850c544790e459b4a553c3c1ed2e49890a4d164d8851b497a8691a2d4f07)
(br 138
(k 7 10 0x53a0412c539bd0e589215289726c459374fa69b4578813ed4622cb553828df436c05212052e2934f25f59509f450a4280a5e102548a745a8429c879a86d2069b01a78692babe9c49a88752946628d12e1b429d2746cd60229a94c9e42ad)
(k 7 12 0xa709365c9d310ab3d94b3d14a4bc0c24d3329c539264dad64e49e7a1034114e438ad1f526b5a2c1c9e8ad0fb2d4a74692356cd44d94e4bd363e27b278b8498b240cf6361314692356cd40f5033d26629cab8bd364301)))
(br 98
(k 6 8 0xad24683a9c559228088b83c7487a06226620a998c3e3a29c8390f318aa9451c93989255284694acb8a94147498c5d1b13146c56024ac8b9ee0eaf)
(k 7 11 0x4641de3a24f1952c3c4954a4dc0c49c8752c543ea2e4d51726693c749aa8f154c9174e84ce4e7b2ba49eb213aa91321de4a8c9b68f3108d5494208d1f4ee36d1d331504ccce7d9393123a3dcce2ea587abc465218192380843d1d354062a14d504da872d66f8390f40c939030a74286d43c9d631909f3e86d1f50e27d431527a8188f11ecb26c83a9e4f2152893a94acc541f5458ac044989393c1d5eb5)))
(br 118
(br 132
(br 96
(k 6 9 0x4ba942ecad9b92f0634b93f37529cc8aa8a2153e29ca2a6d4a81087518874d8b153852cf49aa8420ce6ad24e539024f4ae9b4fc6c25ca39de5687a36142568dc53a962eab)
(k 7 11 0x49c23e66a5043a950255ac43b927465374b8b0cbc27d032746e2a12655a5c26543155686521497a4f150778a92e55a6e4c636955890f4cc515032f27b1b29a8dc9c32d2e284954fcdd4abb10e5791e4dc43c6ca6a3d2610f415589793249d1b4fa85112c62a1b421ccab1292a105127e7aa28aba6c854ab5))
(br 87
(k 7 10 0x2953b09529653270b5a293515a50ca64f152364c5971715a52919294ad93927090c964e9d1214ba2e13a10d1e44c664ea56584fc7c1b6373b2863694a44c9d6b11040a53278a8474e6a7528892944dc9d6b0f)
(k 7 12 0x11120687a22bb3044453a0574c8a14f963155d8a2c8c8da8b155a92943c5253f15608bb2428ab06629b0ca8a8974544dc6c8ac3d771d09d88a2a8193e24e49d631921e81a4f2111e4851b5389b23c8c88dd54daa728a9f93c456a24f0324f0f21e14f3b49e072109f43e4f1560894c9c93c648aa430313e26e4e25290cec90c754f0f1274d88dcec399032753c4576a5)))
(br 98
(br 82
(br 142
(k 6 10 0x4399422d4e5dc1c2ee6e0ca56d261e26f0983a449e87d5491583cc4438235029ac552753a4a43d2b41caac9c5dcde13112128793720e9bc24539570f399522369f29e4ed1)
(k 7 13 0x29e7627e4ead24e8d0da408d12073b46cf424511256c13451a46c9bc9d175684393f1b4dd3111ac134413e6d6085168d64369311b4d146c467b0912f40e7a4e94d2748998a2229c84aac9d68c944394d24e8d4080f32f45a9c3990220433c9d1a9f05146a1d8211757a4e439ec93a7c8b935848a793a362315))
(br 76
(k 5 9 0x889ed070875494e55a2a3d8a72ee0f1d043cd51221c888a7398b543a3c1de8eab8aa0f09)
(br 85
(k 7 10 0x43c4ad525a8a98bc448891114ea7c551ab922a14f1b22f15808234be77102a70938babc274be2348529ea92889d48da28787c744b51256a3a4b51d03cc5e0245c3b9466227c772368ba1d8245c7368cd48a912454b268c451b09)
(k 6 10 0x4444a44a5f68ba062a46d2d2374528a5da532724a8bcc494a8a2d48d399031588abc23c989a260c6e6a21c2ee6e8f27a46cc42bd125689ec6d1b1588c2491927445093d85395e8d11757a062b1d))))
(br 90
(br 82
(k 7 10 0x1113441422ada34d84cbc11f4d508a6c25a2106d123c9d88a7c8d90306d26cd143c9d3ab116246d0788858a233d11e55d36123051111143c6ca681374d36a7d4227e228f93847911439b4349f488a357315)
(k 7 10 0x15e5c82ae2b0134456936554d155b06133508d4561211b28a9b93895a7b1749e13154fc445662a4b488c56364d51126a88a25074555e2ed070ab8082351e6d88c56129915e919111364454e4f50f09222af2ae2ab1))
(br 86
(br 142
(k 7 10 0x8f1ec32a5c25c8f32c1c486528dc54ab0658389126cee26d2eb1094abe0e424ab4b8ab0ab3cc844650f39a454ea5046a9e2a42488a43154b84dc9cbb2144d92715036a2e2aa706d8488b8aa5d62212971174252e53c8422d2e22c368f33b53c454ab9)
(k 6 9 0x1630911729e6aa689f0e6a793a9424329223094c96210797c2425ea739c9d4abb222468369169711aa726a4269a53b045387da5c9791aa793c854a28c46a2c1b516a70ee1dc6da6a5d62b9))
(br 82
(br 142
(k 7 10 0x1272128708bca61e28b3384abc3290725d3649c4664f0941d4222250922732ac8153aec9594e1368714f45e7a4f5314da9e1e2ec4d9768aa4e4f53187a9e0e12e4329cbb11636a8422ca34385d4bac483a5641e6f1107927a4e5d831284814bc8612b9)
(k 7 11 0x89889427310ea3a3c8baacb111b3e84fa6c40a22a79e83ee4e8485353927514fa812ae9abb1560f240a9e7a534146b240d151b3e88712e4fc9c8d8a155c251ac112f1ed0253493b2c2c5368716299a2e1eca6ac5f684a5caaa7a136a7d54d22148b21d62a736895c44838ca21d43591113c92b50d34fa2124d93365a1c20f17b190e3ee4e102889ce129708ba7a9d1ab9))
(k 0 0 0x0)))))))
(br 79
(br 139
(br 101
(k 7 9 0x4dd198594e43d3aa5122848a72754a49d0913aa55888fa95292ac4a92792a755eed13a8ea1221f1d1278ca754a1124a91aab22252a748ea055ec50a7848a75291d246465db0905f8c91991bac23a855088529a6d8ca95620ee3b4fa5747d5ed5)
(br 83
(k 7 10 0x6a8e68cbec4f63645557090ab46d158e91b2ae121028c9e28b3ed4ac505abb6124f49d2b4c58e90922a8e9379ec6c3b51593bed4ac10ab102fb8a9aa4dc354c639bed4ac31aa608d54542754b2527b0947d6aeb)
(br 125
(k 6 9 0x7345412b155284a4d550a956a1298aa04a69829123229315495e2a562c9c12d88cfc7890315628f11e325102788c11e28f94d424ac554a4d43fa95aac3)
(k 7 12 0x47d15212ed0959ab0c42d5e27e8aaad8618291156c32628aabe56c518a216a5068c3d4ac58e8ed27a76a9415aed60ad46094ac58485a91d52c2d8615e61c2c2b63aeb8f8b50b53b5827323a3542353d609ce122171d454b513a78b164ea5131454a562abc8ea122d6b2888409e30b52b0c474d58489493ab588bae5683))))
(br 123
(br 98
(k 7 12 0x344a71355360287a320ada29573188a6c85a321573f88b0c23c9b89b95aae6a0ad9bcd448c899bb46224d44dc8d2b6ac243553648c619371f23256983379a89b09b84b06571d0f1928c18490b688c38f8d14940923acd51d609ab0995895c95093451e07388d14d53c5363449ea324dc0d4ea5)
(k 7 10 0xa29572b56c244254aa70a590a1e8590f8e8a726c398509cd064dcae12ed14e4d91f29c40a6c137038faadda47c4dc2429537036ab0c256eb4e8a5424eb6a89aa2295bac3b436cf542275a2a5478a511f9abad4e48cc1222eb20288a124a535445d652a3c4ae124d5d6ab12380846cad2784b5536b5))
(br 135
(br 104
(k 7 12 0x21214353c45d60a727622eb92ad44c65215a3e91b310899ec2622c509148c29d224db058b1d0bb4491d9193d49d1d60c1448d762d51a4086f2042acba4088196b044f54e14f3d55c8e0a48c4c5233eaecc18ebd41d63a14f237a91d10a29d3af560bb4658fb43876a3a9292b1f32e4e1fc4e8e693c2c5aa3c7a9dafb23acb9b88516a8f0ed4758262a049d10547511629cd4ea5)
(br 144
(k 7 11 0x2943b8a593b548e836bd48ea124ddeaa11ea957683eb2ca71ea658f553aa47aa55aa26ccb11d40853399aaa752aec8a8a77a8fb11d4093aa75285694e4da944095629d3af576b0414ed552894a6c3ed1e3554e4da964e14b252869bbb453b5612136478c19b9155052353bb5eab5)
(k 7 11 0x489364455e75c7ccb065b555e4daec26d76870a58e823d76ed7acdc9b894c15155385389ba964ac522252c566220a2d64b0b105629da6a94abb11f4a60a4a5da9b24a09d53a960a295aacb938ab26d2714b3712382a9c938ab53a6eb51053b51e26e8f6aaec14eab2760a15640a9d1576b044093a5582964ebb6ab2deb03)))
(br 143
(br 83
(br 129
(k 6 9 0xcb2ec414ed608ed98a6c628c56597646515494ed98a94103156294a2ac52a6ddac318660916294c51dac115c814d8c30e240b14829dac1558992ad76f5)
(k 7 12 0x12718a6ab0c88a623ee4ea53ac60860c9d8a183292ed364c4c118a6ac55867586aa63153c48a8ad93a3678c454a4518a46d19224c16182b64e78c454b37093b14294bb9385d4b4ed8db060af51da2a586454c17a8a6bb45169a9ac554a356022b4b51765aa96232111b618f19189513d7a9db1b10a1da85254e63d49531503276089dc9d4a2628d30c1ce362164ea515a5abae22d1))
(br 147
(k 7 10 0x45505041b160b5910665a9462a4b113b4476028a8c527e958285362a2560afb32d4a414a6c56232b1ea6a8fb52a22252fb42c4e9aacb76c846a8d54a8409aa955d89520d6a4c41dd02205124aaec8d9e26a83dbed033f0f17da958a18a52bec993b59735)
(k 6 9 0x354a53b4c511175ad4829dacb08d7a915769aa355154a895355762048a9059fd648a9413ed259fc446193f456cf35629dc4a9aa3546aa85863b44ea9480b559697)))
(k 7 10 0x8d9aa2bad46aaec4d8a50da9b2d526186f125c7785cac5293f12646d292bc54a55a88ac153f115498f185cd42569ac2de2a562876a5450a94294819ab1576fb09d3b4c5296223c4529da3eb562a0ed5298a8120212b3584b557620a629da7aa0462bc4929ea76a7616cb)))))
(br 87
(br 84
(br 139
(k 7 11 0x8392a217074194ed512b2568329c8aa3b076aae44092b23e8329c408f7076a8474ca7894d476328352b144551d528a694e51cef3103dcc51d454ef4324a2348108d989bd4f4f10252c6492915a784c91a779887753d198ec2daacb)
(br 131
(k 6 9 0x2b4b1294b912ac50c5408c578b0c37a5653843a642b51d4c94f215d905454a0c74538735151da0c85720baa125a8c86f2945d90a545da9d86d5)
(br 135
(k 6 9 0x11d3d4ed2941b54ed5075a9daab914a24f2511593a6446902a72861333112aeba39ddaacb1721da7abed0e274b111d62aaced04a9bc993b63e484a3cc52565b54ef3f)
(br 143
(k 7 13 0x2349900bb2562984ed559328f12a619326aaec31506479112a646bed0546596a51ea23495768cb186769ddaa32d4b210de23d565890520ad54c895314d561882986479f6c522249d4582b2d4b2b0d54d8631bc57938b914a6ab2d2e24ad51056aae4929aac51054a98a0bb056ab0cef3f)
(k 7 11 0xed296229fd0c0c33bc566a22abb1ea829db0b9fbec2548d8a9620774cc2c46c55aa11e991f4fb52b2c4ba2a0ee0ee4ba65970b17265c55aa35515588f1102c509585b558608e99d0647b144c9053eb2d4b2b)))))
(br 74
(br 139
(k 7 11 0x20284a3478a9441d623c48162cb452c94196ab2e4659872946932127292ad62053a7912f11624090729d42c311a55b2d4b1512d849314250b3b8ab0f198c2c2333941bae3e53909232eb14725d2b61cb60e24b272333114a495d70f29a96c2596d50b17d892c2c46617311566ac2596ed)
(br 149
(k 7 11 0x13335294968a5ae8b58ad1c283016aa0a8a98a3550545586771aa6587aa85869702ea3e0a2d50520b154c8a3927055890b2161870542e7e6d19661a5daa20440d348aa0a6a88aa3cd5a6b0c42e1282925425aacb52c9c414498df4d504aec25aa204f13558a4a4a12124a526b15a8a13d505252828a52c440a862b4d4b4828be5093348490c9e9a96b558707)
(k 7 11 0x1ab091aa85b2c253154c94a0ef4976bec6188cb0d4a24a61b54988ee9392eed85861cd4368b930d2ed580c7c3d5154c8cb5291522a52aedda14ebb07714f39758a752b2dab0f1ea40856c547d97640a8a3ecc32ee52f54c8fb0eb50b0cf55294528ea08a54c41f52640c269a26430bd417cc3099690929c99a2aeca295d759415352d5db0dab07)))
(k 7 12 0x23a20f714651d418eb3ed1d53853a1719444536329ec24466168f94f1d65a9495a024188383852bad4e0a13b8bf2b0be489430729d7223227b3f80c9c264a11de7e465014b91943d4b1d0b94b92b4654b09212eb65b54294f64983da94937d8eb1ec8ea02d527488986958eb4eaacee45495baca52251941852bec24e0eeb5393f3acab2328ea9596c5)))
(br 83
(br 139
(br 97
(k 7 13 0x11a41cafa973d53cbe2253d3fa044b8fe9527a8ca0e68c74a78d12555653d1b02f9e47f4092aab102fb8aa0e2648d05f83a05d62049108d5590345502345e27f52b143acfe3ed299a8fb14f2f8feeb408910fb2f8fb3fa054ad5)
(br 92
(br 106
(k 6 8 0x8d07356aad35212425073ee5e10b3d87a948391aa911a9a9093ac84a2a75d3e9a53d078e9072952714a8aa034f10f90bae7a81)
(k 7 12 0x4d51153e2a75a2d1a4748d40b140f31545ab42362ab114f8d846cd4a7c945348d4be0e2c488a367a4bc8d568bda972f0513eac4692529aa369f150589834f8494322a589424e51560d3e1e25e98c55214e497d2e0f1d4588392f2c67a53d1b1529e4bd3d4e4c583c7502a5))
(br 117
(k 7 9 0x21ed513747d0f52b043451a1cc9511ad145562454d15288d2ac9ba7b0f0878caa5aab511d4090f13568c251a2a48ea044ea3ad14c88b232789a42062a8d10743d0243da31d528206330f11a3c52a21d5241ca6c65024d21f291163c51940a95aac5)
(br 82
(k 7 11 0x1ee87b5422cf28ab043c52a2351b3c5a24e455c0d150f234bc516c511a11aab9e84aaac818a93d0b19eb0497b2dda0464db4d58ad40db4d8cb2dab090b5a79258d8c111962a05f611962a0492a74d565c9c609072330f6288c9cc8cb544f51955a6e27473838ab4e51587b046088120e8d9ca2ac54587f21e9d10287a36c110287b2da31d)
(k 6 8 0xc5196d5087bb5821a243e2a60a0e8762c7416ab1458816584f5dab5316361dab531462b455621c96916c516a588b531b2dab09)))))
(br 129
(br 135
(k 7 11 0x314ed4144a49d828c17682b91155b16629b0c54e976659112469093794bb493a524ec15159d9252531598a942964a2c44ee221b6b2a58a8a582ae427b2382891a2a48582ab7681b68255aed321563793934d4c5c8a3b2d1e8d13765cbd4af5)
(br 143
(br 97
(k 7 10 0xdb595351908d9a8489a3250fb1952b149a86d4d53212a5d1f48d97653535b49b54a1533513655d051af509e976b23066a2ac4f5a2f552c144091a205361cc29485208ae0c182935b4bd4da3b0ae9b8d8a1234a525556ed)
(k 7 11 0x60bb44695ab90c51a2c12e8c1315020d12b85fa0b05da17d1af518a31536282bb7aa64103050ae68bb53641572b10358cb31ac64e1365f12f2faac55976345366f16a45976637a8ed41460bd52a534ed1e229ac58c8cb2ac419163f09b629bc8b53176629722e4f23b6d278cbc3458a8d22a76ac662a5))
(k 6 8 0xb14bc48d2518630e6b19528b7a9622c51825a92f528b58892710255b0455ad61253c9b2ad86ed12f529116185885cd2d4b2f8a929094a3d769922a90a4694a95eb07)))
(br 104
(br 135
(k 7 11 0x8e953215eabb0bb8392d13b254a4574eea9c75d6c5062976f518b1d9185763ac5988ed13b1d608aea5a46ad49691a948a99cd3911a275035d8eb15d6ab16a07345ad5d6b12222749e93ab5928b57a8b12342367af58293949dda13a31873a9846d7516c53063aa5)
(k 7 12 0x49d4ac530c1172f5a839a958b0916a2358a758853158608d3690a8eb0c8da4ec5162b552862c7493a944b4e64788d11a52ccd56182718db0c11b1b528b5112bb16ac125d1b05f5dccd561135309755ccc6094b1b61bd60b1f08d6196a24e1bea63ad86a514a2f8eba9916c58e8bb47478976c3828bb252274a9c758247445d4d8aa511f5d91f75b0deb07))
(br 144
(br 135
(k 7 10 0xe70911ef53043b5ea3d56a212ed4aaac3d476a557699076cbd535d9822d47aa3ab90f55a91d5c9cc76a3b3916a6091d4bd731508aceea63b65e2e4ab8eaed16a51095a81b50ea910e990ab21dea95116a55d8812347585294cada18a122a8d83a2d72d5)
(k 7 10 0xb949c3561288d7c6aa764d956658b92d5172f1ea618c10bb97b0cf50b9979ea2f72f2ecb98ea2d4a3ac4bd52c32d44782965e631dd2abb0174a32f5294b5a850825d2d1b2f5ca2dab071d67a8255eabb4c89aa548d3b5864045c8a961977076a907444a691a9793b3d476cc6a7151538a8f5176d583a554b1f))
(k 4 7 0x11107a9d6c51eabb4c881234890da44aed871f)))))
(br 123
(br 71
(k 7 14 0x96a6ceb47426ceb929078eb55522224bcd543c40e630b4464a244466a651cc49fc463aa922292b454a11d54a6c47552a523aeb55b142072509b41d2b54c754a4244c50f41e3aa906d3ba5656a0e49492c3d0754836a04a545c8490a122964b036aae4485aa24283b5552688a68d583c0cd1848d55c86aaa4d17593b1194a4da8886d90c0c9d8ed88aa487a061b65e1b49d85b454ab5)
(br 75
(k 7 11 0xc326c8b89b54ae44589b4ad52cb0a590952ad09b29531426066890b094a6e071f6190921268a9596ed11f02952b21475530712523b0754a6d86137072064ad0308152c25962167591d515164dc860f2f04d9972751642929071031725683aa63b3f14190a028b8c32472581c7d72d5)
(k 7 12 0x689162d4b98182f98b119f8b98788ec3c2d65284b443564a8cc0e9e9b0d15a861c4461c74d16282a56b2120629a97c841425320c9b9fc7552c36ac1c8e840d3652b55723b4d540c4654ad158917212952129289d52b44485ab035a829f1d5292b171aa4fddb0355b2c7683c5a23c4d581a946aa8c4daad8a34420f21494ab81c256a20613aed68ac4ab6583454655c7c8f9a223ed523eed81a6d867f)))
(br 131
(br 71
(br 97
(k 7 10 0x4c91ab520a29aa18aa94355115a8eb1f4f527a35b5485c754a12d4cad47aa94d54ac8411af510250b557223494a6436b55115a88cc7c408da4a9ad4b03046ca40bb5d5366693c148fa1649d3935c754ad1)
(k 7 12 0x6d344455054451d529aaa9116445055481b613030e2a96a888aa42360ad152ad43d47aa3a8b9081e27da691b15223051171d549153d6064243d9d6204a545c844c62a8e9412d642a911642537036aae4829ea10ec53d63a2d410f414abd6424744abd5a2095a0bd60623a8723a8115a5a94721c38a6cb954c840935ac5572283217a92715b2f84c0daabb))
(br 92
(br 106
(k 6 11 0x26693d34ae95f2bec3a6a8a186a0cfc49af6a18a5299372f45c8437845616a59791529b0923e85c75024252b1722a26c4862abb9794130e3f0301cd23a0d3642234ad8a9170bac322e3aa9)
(k 7 13 0xbebb24e5e8fa2e48552a5152378be24c6f4591730c8b0b12852107da6bc4a72f116499bc61a2e12b4d7dc7c3ecc323e52e5eaf9268b908bda735f25f4b204958b8acd7e065f52c544690323b2152bd45356214a2ed358623488a955305))
(k 7 11 0x8e85f569363d52aa505297d5a2127da952ad51ea242f524e12aad97c25ab033445692a20690a3e732429d0be81159a2a527aa0a950812763ad152b04255524a4f168894902a12a5ea204f1116409ea2063aa120a47e3ad11024be524a5ea1a32982a554a1424641424da6c852aa511d2e92d4642e8de52c852a4746d4daa5aac3)))
(k 0 0 0x0)))))))
(br 97
(br 123
(br 120
(br 94
(k 7 12 0x2949717225a9f62c1c8194305b2ae5a1bcab8ec4e7e405135284ed166f4f93f102ac94b2f2428c8b988d0c8ea5a4752d9fc4d2e9b11d4688ea328bcd4d54b89b0858c897a1a6f3552828a6f90b54234de4bcb60ea707926a811138ea152e1ec8b0f226b0b40a5d5e16a42a5c50d0123a96c4d029b0798e9379aa94fe085a33379a9378ea153eb3)
(br 106
(k 6 8 0x10732c8387f52a6c1fc775291326aa6a954f1726e83a7c92a0e26c97242ab65c0c32c53c1e9a44e4a0ff988ac9fe7f1341e5a0ff9fa6c9ba9c9f9317fb2c1367f9fc4e3aa9)
(br 102
(k 7 10 0x143171112aca54d84dc44ab65c0c83a6e89a4ad103f9374fa462213542911474ca7f24a8ea6aa113ec54090111241cc44dc95370899aabc26b3724f258893749e3a23b3f8994b135a596cab8b9fd4ab3)
(br 98
(k 7 9 0x68cb424552538915985794f3146cd48b83694f171060ff53ccea746c666aa524a2465a2ad2d5494d0812a6272d8b8408db4d13e2354f3d818912344d996891533f0893492d20522b30419dc9b3693746a966b11)
(k 7 11 0x2329f13f8b953132260f635d2caba7a3246d3ea72269a89fc4e429b10b22f1926d3e28a7729e8c9ec1ee9e8c9755e4dd212273f13fada9f173facc2a62629aa5206899b5362a42a4fe4452f036584467a9929566b5)))))
(br 140
(br 118
(k 7 10 0x96a5c4ba9c4bacc5a8975e87f8af89a2497548549568dc2c8d956a792946d5f1359cd41665ec24a6a95020fe5495f138d899a6f09052accfe57c4d561124baa4bd0f62a52e9509b4bad45363e89a6e65a95ff21089a9cde4f90711665a5cb321645996a59b8952cc4b85119ebaa59485387f27d06a509f41ace361ecaf885509131973741a948f94b89a5dfed1)
(br 94
(k 7 11 0x52cf6a746c4f94f3714e57982ff1828389f14a60bfd3615caf26e9f59ad45994e14e17d3642d6629c2e92ab357a3e81a284a9668b42e6e1171329c4d686ada269b7fa5c4a8c58983fa24a5304974d88911142a942054a0ce8bd6d0a970b3a166ac1538972269788ba1503a79fc3066a88a7d66ab)
(br 98
(k 7 11 0x145244579525984a9a56a29a5d55c443fcaba69171fed12ae7aa50a53fd522a429dff1740859a2e812223acb30b3296bb1740aa5571d0c24494a0a0cd4c28889ca9502ab0759852a3aca553502ff8b89bc448888da6ea798cd60626e1eca5282eb10a21697357fa9da28d)
(k 6 9 0x11f4dc40956b32221fe9bdc502a925229c65abc7f559130a5cf53940a9c205063b94ecb7fc5c1565d88962484a927c50acd4a196ff48488cd65ab5))))
(br 90
(br 150
(k 7 10 0x445524f9018fa0c4a8952a50e2f4a94485e952652ad2f1304392f174a86aa5d52cb17a2a6424f8d53fd091fe55c467e484a1c451f1fe9fc4d2e9b27e0974db564307080cd53225c44d567f5e84b95e3fc4dda0694a933290995793f1b1374faae22b3)
(br 155
(k 7 11 0x4fdda950c165a0f030d53b51144a0ea926a88929484952a5dab308b8387faa5063b48b125242d53693545c0c928cd88aa5964d4ed17d669712a2234d4587f8ca9511154b2e7e12e48492c4512cb8184a5da2a622651da2a622ab0caa5599fc46d065984266a62a0c559118dace7a445294860e9f)
(br 165
(k 6 7 0x9a97aaf0b992a6a972224960629a8b27a978bb2c84a224451b9a83fcf489bb6522f4949c494972a11359ec041fcca1fc9f5589f5cc464ab3)
(k 7 11 0xd52e4ab20227c32912951daa988a0c439821da952f4a9448ff2acb94bc4c4b8a125d1622258c94ed4a86aa5d52cb088cfd5224b4f1da2ae6b1f8188b0d554889b557b3f055c969e56e3f033f86aa2c769aaa927e8f9aabd0d53b65e9fa3f034b8d51dac14fa6c4a5da24f094a41bd37216ac1c8893d9288dc459a1fc494feab5e855c8489ca5dab3))))
(br 85
(br 150
(k 7 11 0x27cb32541124b9667525626a913526d2a4fc8954b546593623e89cd49b4a89fc4c22677659134da5d524d4a11369507f89a22a959b348989aa24975384d5127f598b3224a9226974daf409520513138b913225524049b29d135e90945c3fc4c54c4566c5)
(br 155
(br 98
(k 6 9 0x22688aa67e29e067f11d3b97aeb03fc748e91a9f9a8cb8197a8912547433c453e2132511284a031d26a9fc44feb3)
(k 7 11 0xb313f11b213baa44a93e1213bb2e060770ef3f85c7552d50c129495908a70de25d2a3b8fecb81842c2c42962529fd6629490a2452acd52ed054a5d2a1114baa59627ea4a6a4fd5d4d54a0ef1d445527f59b3411a85a5c953b885a7c4294a328425d680cd5127f59889075a14a59a83ccd5127f12e75a354ebd))
(br 98
(k 6 8 0x3369a8109b8eaa423f11a6af427f118f9962f6268920253bac9792527f114f849626811139fc44feb3)
(k 7 11 0x29cb30ca223674287f27c6f3aa6c8988925cc14d8973acc14854e089899fd67350a73f95227ea2a5c32aa44467e854dc948194e254a9659352f5038f81763aa92f45497a8989b54998b38d82ce9f2585921243111524dc0e3e136bd0891d4a7a14feb307559a4292aa626ed04bc4d2a11a8121695092a26774baa5961135497a7f06554a5d3622692a142153ea11369525e3faa566cd))))
(br 80
(k 7 11 0x11a0c73d9aa169f26a4d63a42d3527d6611d46a7d4acd04b8eb32e7e83c755209f52c9606294eb11d75c1e42d50cb9fa0e6090b1165f598d12cc3066b0316683aa54e22ccb23a92c2d2e2a50341c9aa4293c251b1358e859b464b0b4fbb49292a2ce6a1524ba7e2bd67132424dd67091a3077689fc4c90c1dab2d)
(k 6 10 0x1a2b11fea90cb4a865cdcff5484a9526508ba0e531c52a8159b3444d373291324f074a89512aeb5383acfe8159890c1cada7f1323e89bfd36bd0cb29c9b8485393626e42bd11d90aa60ed5))))))
(br 127
(br 75
(br 77
(br 129
(k 5 7 0x1058884abb4f1908bd8ccac3563211a5eb060b1f)
(br 94
(k 6 10 0x12d1078ecfd330bb83c9c7888ea02751f48f86188a565a14e4ac9e334d24e9f82f8ea2047d1d4633f2568997699a2de244c4ac9e3220f332273f35441a024fe26b50691d57644d079f90799a565b21)
(k 7 10 0x88cb458c9c3b54d828b12d51196ccc3c54a25b334ad1347d6a2343ea5af525aed3552b212664584cdaa25727293337698d13969051aa2d4d583cb51d9faa44fde24fc1c6568fccc538e24ac9e0a13f8ec15ea183274cddad1)))
(br 83
(br 129
(k 5 7 0x3c5193b4157114666e2ec544f75b8fc148b8ab2ee3e2ee32f5)
(k 7 11 0x8d11950bb42eceb8cb5490a0a2347dc85ea464839d7216aaa4425d62360a485ea26f4b49ddad11332961264efb242475099bbacee2232d4652112a448d5a8c9c4a8f227319409194844252d9bcd512bb31af44655675825a4e3ee332d042c669611990d2d277d8529a33775cd57a15b8cd2c475e2968a5254a98cbac4664e2971996bedaa0a9a895e6085b52a54bee5b4b08d55ccdeb17))
(br 71
(br 140
(k 7 11 0x3d4d523e2d4a590a2c117377a8b56ac0c58a0a40dea6a893c85da950eb9b9038287d9772776b440b52fd2e122c4b5a895e14d96a434b49df625a4762f4b40d5647d162075b20e9544c3560645cdd76bd)
(br 147
(k 6 9 0x17a68a06bb1764b5d71f1d65dc1c2c4b53ae6e1aaf12d642355052d45abace32b06ac5c589424259b2b243074a884a94ed415a226aa6c7c8f98d7afb)
(br 154
(k 7 12 0x90c4c4ac8b999d681c7c668e28fa26445097dd1c78a5a7a86abc4b53889fcb6263d475cb63e2434b0d1909ea388c62d4ff3f7dc5c4b4809aa2ae2e08d55c5eb62d4fe5dc26961a35b08bb45567f17a688d138aee7e0b52363e2f4feab1aabb818a52d5d737)
(k 7 12 0x26ea516252b445a9054b4f15591f44d76bd1da669ea3460a21290a556a414cd12ab53d90345d1d1da12b2d3d62e8ecad1325a81c7d5619a6aa0f2145c3fcad1f758f54149692d415564851f7daf4769ea82b46a28d))))
(br 65
(k 7 12 0xb52f612fb0b595ccc3ad7b1f1094b65616b1145df62d4ae3d66649c7aab73316aeb8fcd44ac829da5ebee4e1f695344bd16a5e95e960956ac7dd71902bad53e13ed52d5723b5a2712122c6560919fa9476a5ab17d8b175884ac484a95a27f1f64ae6652c88a3a4ce0b2b20a88a42fb9f8355431f5781eb3f9bc8482a0e485114766f331d71f45890a7e89d2c4acac3f9278fbee5aa9)
(br 59
(br 143
(k 6 10 0x152d14b52140c234a94a88d1c4a98292d4164e416072b25a23296c86ae57c5c91d415a343999053b606ab09511915f354ac86ae2a4d12d66095e355054d6c69593bec474d59b857b56322f65aeb)
(k 7 12 0x113054cb4ea2022a6422be232d668f15c8909c4a9465432b066c45192330921236c9d2a12784b34ed3d5a2fb1521ea82aa4d12f6861c476aa44dd9a7a9da15658a35352a65a4460a9517a7691d7a88d2a60ab995ccc958bd335d645d0948484a42939d4cd1626d7d8939ea7690966beda27f))
(br 47
(k 7 10 0x25425a9599916414d10b196a0a9575a3412ad5908eb68c64485161eb354640b67fa587f9f9351eb3f5dcb52a12aab3c5a31312d7a9aa4d4a5c649a91ab94f89091b355e895cb49592d7acd495a2e83c652a0a51c48d9fcd476c65a2fb)
(k 7 11 0x2a460a945e99a891ea305da669c46aa0a2f4ca7aae4235ea76a124650723eaf969174ac84a2457c64d141e4e1625dcb50912b34692224d13692183c9cea22283cb50921257c859a9507d688ed20b2717a58cb52a2f4d1a8823e2be2f219a890a964e95668bb13e71135908d127d2b93c7d425443ec8caed3ea11123891950b449686a9da96a8496b364e49ceb4b476a5aa18ca560e53)))))))
(br 83
(br 80
(k 7 13 0x232672bc7589bcd5769f0f149cce39b44295762355246cbb6894d13793a32a511933a36070503ee96af15f3346e2e232a51468d908bb68883a6aa6a045187b57a35524a446cd41b48da893d8dc1419cfa46c6606f515232cbb13582a331b688af12b4d3048ca4ea59084d63e93c14296433781bb42367599c75a8c96a324aabe2e12aaf24e5349527e32eb9088941ca68558ebad52d5)
(br 85
(k 7 9 0x628a5338c527c6294ad113e8baf4ff1b0ed25442912bd3153ebb16768a0a52cf12149e9174688d8eb458a11a0ce719a98a8513e11a78cd52d8b9fd7aeb1a24a8eb4688ca94409a21a2a533a35ea47dda26e8fc148fa6f354657a11a5ecc44650245d1f17a68903373fa948f81fe6e8d8cbad8b03)
(br 120
(k 7 10 0x40cd120646da21d68da7c155d68db463aa520a1d7354088ba37355291b0eb0fe9f9ac5c9b8eb8ca0a3ae7b0310581a362328dcd5d6d146b145352d468544fe75c9d1b4f875c7496a36a89b496a428ca3552d52268d9032f8af2ee0e26c819368d9fcaf0f2bb5289ba6437a1493a0c45d1d9b8ee4860e68a35d6bd)
(br 125
(k 7 11 0x2941cc6752c9c46d4a294f2bb07aa3662a91324d54a28c54abd1a2ed27304339355155ea976c8493907968536332746daa11aaf15f2d25a4c51b1b7ac5c4b44b62f4b578464f32d0f3215d9214f420b51388a990cd42333590a9442cc498a5ac18d85789aa7b213ca949093f071053cb044845a663099a8d58ba264ebd)
(br 130
(k 7 10 0x296c11831b137528a53caeceb0ed449d64191aa90795da361773752a0e2145da24465375da367960859e6f1d46c9bc9dd6bd266182bb1961e577519393520ca50dec18db4493862a6b1b4669617653622a53048cbae6e2374b19675cdd1a2b71b464c3aa260c7d270bd5d8bb5298212b1975cdcdf03)
(k 6 10 0xa5abc6897a4754a3458a45c32d5e83c85ab2705e9ab2198876b454b1b052a9a9bcf433cd58b031a22049ac0c4893542b458a2544fcd52126aa96abac2be962a4a58d8d108d54b545488d68b15d683))))))
(br 87
(br 131
(k 6 10 0xeb11ebb12a3acee5b0a535642548a9112bd62895cb5054652a6f27e2a6662a6b619a50aa254ccc416672795943464a975a0c49d7a16a46a7ca95084f9525e9c58a2424ae4f1f2ed2afb)
(br 101
(k 7 11 0x2323c52d18a6a94b1954d1c23b3f1829fc84fe3c4548a590c668e7720a5099a3564204696c8362a2423a9aa360ac123ea54f8fb102c5232d541482a95532708891a7aa556a0a59e8a53ad1ad53d452c76320adcd642cd14a46bd5f60ab3bd1c75c7e5b17)
(br 125
(k 7 11 0x112bd48462860c6e3e314909fc5e87a9da66a56431fab9dc5a94a0834066aa56295222452a3d7a20aa694266cad1919a4c47699b2119b2b23a2427f05242ed334fe2241427da6a9482b063e774ac9c4a89508f529272a513355e84496a49c90cd54a8f24296a559a49c448f152cd52d62931132528a12a4cd46c844791f4acb5eb17)
(br 71
(k 6 8 0x50956a53ac52c9c1dd1949d2b211193c4464d244aae8e2ec41cae4ebd2262322f48b78a94285aa6296aeb418b50a5a5bd44654abd14acd12d7899a4a8f15eb155717)
(k 7 11 0xab52427d1b0124e334e2334d529602a120a1d72d33542295569511b294c11aaeb4a8a522449d829582876b04a53ad4229444b145488da73195292d75a55571f27e4fe0a2955628f3f50c4c243473b94b3c52d8b8a927ccd1d6a691666a541ea6aaa68e14a75b54f58b8a593a86560bd296428b4cc2a4958c8a94154b1b0b53166696c5c2f636254a53342560a52a865727117968d5315178cbae3e83)))))
(br 79
(br 131
(k 7 9 0x7da8c284b510535a8e56095315466b2c71f7dc9c20c54b563224ecd2422a632d57892d5a893cae0aeb24e2332f090a86c7271425a8c578cfcb65242d58a2864f3f0712a56a47543219b8968a990cfc5e8953b5a290c9df6bb)
(br 147
(br 125
(k 6 8 0x10abd212d50fe5dcfc6a9da3157626e4aa02bb5ea2476a0a414ed9491b27b090fe5dcfe6a1763f9e48c99c5d8ff09a6a942557a1b60a415dac1)
(k 7 12 0x5b0b9285d6478a12d47f4d8378f3050e2296025cbc439a84d61fc20abd33496ad4ae3fbad072b0d533505464b61e28cb5454c15d63148cb54a1c14fecb0b5968b5474c514a75a0e32236534f2a507f5d8dec182c7c294fe2850941519358449091e43351a5099d4a285826b9591f1fd9623d7737))
(br 139
(k 6 11 0x32ca58a5306563044d57a6a98a235eb3f7da8c18a7a9fdf71b156182ab8f8d51eaab1aa0ce8d62c659703095cd441cf56a2d65a5445c90735788a5b2c832d44a91e52d5b418a965b5632eb)
(k 7 11 0x46ccb07f206cb07f28c51b05564b51975c7eae771063c5964fc8f47c8fbed460898c92d4253f62a3c08962cb6222a49fcd642fb5d8cd41495b1450952528f53b6624d583210a58282960a285eb513c916235831f0c52f5124accb196675286760c660737))))
(br 147
(k 7 10 0x82bad2a4e4fb5ea8c177074a8bb5e868c1ceb82ac44a8d1255da3460a3adaaa1142536564163e3ae6e2ec95a9a7b2568fbac1cca395c1d2a225075ead41d68316acb8c94d524a6c1de2197032f4d11a34d8285e92a05580af6966b0e6cb11941466b46a2eb9b86891f51d7a731074a8b55ea8c354cd4a841bb4cd689fdf6a5)
(br 131
(k 6 9 0x1330bd2545eb165627ebd4d8bd7da8c136b51f662cfd7a68aec66a0a5a92a688d52d521346323458aeb)
(br 139
(br 98
(k 5 7 0x9a8fef11e2a32d48181a54abd518d12068108152912bd3f87f47dd6ab)
(k 7 11 0x3d4d52f4a525a7a92d5ead47aa0633496ad5d616b2d3545ec74f5518b11127aad41a484a069a3c63aa53f8b54b45eb5436840cfeab68bd6a28d14b215030fe4dc9575b3444af5560cb031d681a34a10852f4cd8dbec4191a3f9f640c45cfe6ef1529370ea4fccd4c94a294fe8b13246a542ad1252af56b3508eaacfb528a514ad50b5a694af58193d52d392d41023fd353d52b55d719))
(br 155
(k 7 11 0x529fc156bd34512bb0bd3458b3308d5085594319a6862aae621567f0ab8886b22ccb2ae326752c0c5191107f668ab116b55dc86a21f6a316a206ab3ecd5529fc36912bb9a855c0c4a8ab5ea8c5a956bb62cfc26aa50cd2ee7ec58e82355626a8d52b3450b56420a16a8a52058b032543f84f4fea562b4632eb)
(k 6 8 0x15646505819d71f1465d8fe9f852c6c76aeda21124854b1b09fbed4aa327ebb5e8b512b8893590bc4338a55358a284b1295ea284a56ac660747)))))))))
(br 131
(br 87
(br 120
(k 7 15 0x2a42a49a041a3e168b27ca93e84593ea129d1a2cca982a94107158593e59ad48c90b8aa5a42c29b2185a85164f85d264b529566234a389b2d2cca754b544b62e10b50b564210b50b5485a9566cd0e2244a519a81599154b440bee2e222829f41bdab2d54b1425c8314a8b858a2c85052b7190d585c9d1e12e46d0d1949d4e28a96a2ca6a724667a988a796a358abd)
(br 106
(k 7 10 0x1270b34c97a1c48149d2a29d525a9210cd90d0c4585d3daa495c9d432d17a142b312ea92f429d522cc9525aa950d64ba3ac5498b2b13f5248354850cfd670b37c149393308154cb62e2b6bd294b30a94b91aa70b32a54e93a26a1093af68a96a564319)
(br 71
(k 7 12 0x715aacc5096b2120abd12742d6a24ea50bba4f2b4fe169524ebd8289ca4ebd8ca0c4acbb938599275ec161645ca9af632971178c8252204ada36fa959fc56160a5a699b2119ab320a484b5ab271a2af64efb)
(k 7 12 0x25a7d88fc9d0b82a545296b2114a9098a3b485a4e90a94c54f8566170522a96c5c3365b2120a6692d8b9952a0a582a3a66c2d67291274a9426291d3b4c512a62a8abd8c8b7a544468acd3b48c850ca616548a7469da2559b15050ca616f5111968539ed110f7298ab15f681))))
(br 75
(br 159
(br 133
(k 7 11 0x5cbb494a228ecdc908ed334951664aa3c5a852a551b2916654b543b48dbe942b98abec5c9452955911e5cbb52a5645d474ed59817542a0ae4d55483b683274757b0516651433567296a92944459952d515d368faa51728d8a8a92f60af1)
(br 84
(k 7 11 0x474956a850c15721aaa1788789aaa125478a0ab920a788f13565a83ad9ec789728f8409f4950faed4185d3b5668b1720df2d6a8b5354bd78a6c2221e26adeeb32d19a7ac86b625b110d5968b93566315a38515318a96d96b563efb)
(k 7 11 0x5e92a5c9aafb0534a9055caec828a12d4b36a83ed7259b55023343352ab58886a9dafb1da5a8b56aaee4e7126e409e24dc813552a20a5a9ec2d51fa191f3ba2d7242531475275444b5622f4955a9ed1e26e409e247b4493a544f96221ae5f68d14a234d5295115a8f533458a22b519a94cb45cc14d54aa0619a5a8949ab2d4a95d6622290bec5a86511295a2889205ab2d0de52a23050a5908b588bc57a9b)))
(br 79
(k 6 9 0x22a829aafb06a9c566232d541bac4b5d75b06aa53637d9191ab2d75c7c959292e4f175876a0b510b93b906599e42e5da2e60ac193c2c1ab19818a51026aa543c54a6aae64249cf1205a2bb)
(br 143
(k 6 10 0xed3d48a91593bec22d4a8e97a345da1e5ab1914599a4e49d7a14a5e9db452572768c149088d688b55ea2e3b4bd04da54b55ec84aca8f2ba28829ea49d2ad11ea5ac5e5214e9516abd22e95aa5ab2d)
(br 151
(k 7 12 0xbd484fb115356430b2325388ad6478a32a5459194845caf6161aa355023c54b214dccc1d496a053625ad509b6aaf45157a2e5aa8112a5c8b9354c63c536a5908cd4144b632ed68aec528812168ca962e424295ab194152d4a8a56882c65a952e57a5487aa0a6a99a5ec2d66eb093c256a485e303)
(k 7 10 0x42c4dcac2333759a56eb09bb56428cc0c3ad664d82f4d590a6ceb5384aa6c6aace172705eccd362ccbd12a599335e9e45754d2f4ed99a2e1621296cac4d9f68592d95af4d12ce4e242204a58ba56eb08d9085dcde33031034d8cd354b57594e345035d8d5254bd85c9ebe8f)))))
(br 79
(br 147
(br 93
(k 5 8 0x354ed414668fb2e5375292913f82cdddaa11aa5289b2529523cb925b378888f255dab5)
(k 7 10 0x464f12d43563278a6c5b0c5415a21ac2d4d737958b51a30585868c14d50c18fa1653a9468bb5f673068c1447ad4f13585ac7c23d6a444a5789ae56444ed1a295c1466bc6164145caf4810b98a8d182a9485a525cbb5f6a30d58c8949aa88cb56a20241b343894ed57884aa848310b9f895306566f12a53c4460a1653a960aeb))
(br 129
(k 6 8 0x1eb211114d8b9548a9222c59bad488a024d84fe531162846953216abc45388b13b4699e6e4ed298a93d4ec14b5b2d9165dcddab19)
(br 117
(k 6 8 0x11ad5047a365ab523a95894c2cde4ad1d4a54a4ae2305172294d65391554897c5616f110528b1d52852c85ab19)
(k 7 10 0xb5414f10b596a0b1f0b98284697241c550578c2c18296cae0a42cc52e56a04b6232b629ac5654595a6f0b788b909bc2d1eb508d2a5022351e31572fb9fa8c284f16895f14b2f2233723e2d4a19bd5e422164dbec949055c9219ba84354a59089ba3cb988ad48a8bd334d5172a5908a52d4c588bc67ebb))))
(br 71
(br 129
(k 6 8 0x3d53b1ac7a9aaeb1ab2724257d361bced938758ed5dc9c88b166eb526e4a62a294a16ac644dd7a889210a5378a59bc459a24f2114252c65aaf1)
(br 93
(k 6 7 0x28445ad44fdf61f73f29cf249c4d9274cc84486163b51193cfd6abd0bd315e23b440af4969dab17d8f53348cbb542d1)
(br 117
(k 6 12 0x8ca942421074d5262af14654a2150b11a669aa62bc4629ab1940c5c7aa5a5a8b5355218c91182a5422b0b244792168582915354c5335e2264a55aacc11739516323c58a7a99ad1)
(k 7 11 0x4b52114e3ed4ad11e25a85ab3478af4de1bc5c94af1222b56284a907052d4828a56a97af18583556a52c84bd16a14af11ea76a8488ad6168ccdc589055296a5e9da8ca0e668b14a2944751a235ea66a062e2051141493bb49ba4e9fa347d91aa54a8a13c49f90b93c1476846cfd4afb688f131519217372722be9b42d6a214cd7dcfc14b0b4ee0a1e52d788792956a20b4f14ab57dc9d7aa3))))
(k 6 7 0x45d0308d8ba07370f13eca15dcbc5d835632eb4182f642bb7dc7c234d11e2bd518a91ab212f48c9e2d1759193c6066f)))))
(br 87
(br 139
(br 125
(br 82
(k 7 13 0x49cc504fa35e21572146c10234c2d1e6294ef15e9212b6f166cd4335e28d8f193c94469353f952234a990bd42566a2ad290faf18587aa551a20453e6af162895314a92b2949b42acf13f98b4d0fe62cf64a29c478671cc2c11e144ce81a6a5211e33a066a8d508a93142848f40873242859dd2aab46d9b15)
(br 136
(k 6 8 0xb311996a548c92a2a64a9aaf4549661fc9aa351e4b43fc551b4ab344d5e2089adc4e5a19a1fedf2d2b69aa4af19f94309aa569eaccfc17c9546ca62ac5)
(k 7 10 0x96a2a78952cd1eab111b92af4564a99299a8a878c942257a3c6532d11a3dc558a25b4d08d90d044650b509154a9154698b297aa04236a946894acc4aa356a2acf1054bd65a17e2a235e2816284ac849913f9094f8aa04236b71b11262966f166890c9c90aac53c6c26566043ad931859951e53bc57b35)))
(br 120
(k 7 12 0x14b0110155b1414b0142d8a8314a4b58b1314a88a16474cd24e85b543ae9a2959ac54088ea6b0142d7a1aa6284e6171d52a042963abd89a3c9294b0ff430ca2325d41c2e3a26b1d264a910b1fe3aa56a96a29441c452d62842daaa10f2224b6a56684066a990f216c790f2839aa957ab323a234a5a95aa2358a26a6ad2d1b3ad7aa7)
(br 140
(k 7 12 0x979aaf44465ac51022056252d4af50f54087a853a063b095292518a5acb623531622a51a4456a098cd4c28d2051162840a22c53d4549031d52888a1295212832af1305aa352e8f5eaac20496a4e75a358a0eb4a967115a91d49d4b2925a53c65ccca6c86162349512e8114d40a9612d5)
(br 150
(k 7 11 0x11a6acd44d59a355525588d4ba04628bd314d5538c5658ab3541028d316de6a8c5b0a3e561ab3512a6688d7a9aa8189c244a89544d564ac6592aab66846b2d13628a898ab31974f196598bd2de9547cac56d1e2f49555c4d6b11)
(k 7 11 0x8d0aa11b354aaf42648d479420d240a5d2acd152254a19ab54204a93d9d6424a59531144b1446e4a11b93a12b349446bd68e2366ac266a12e8f18a4aaae220974aaac6aa22849ea35626832123ae22a69ea29511243353d6268f26a1a62226a92c452acb17a4f6225293d14acd948992951e23c7f13250cd4858fea56aace96b5)))))
(br 147
(br 89
(br 106
(k 5 8 0x528792f4654cbc41c4871ed32b5095668872560a20a8785a844065620a712a59619a82cae1697)
(br 94
(k 7 12 0x4ad2f19216fb23252d2b42e0a4ad4b42d6a294b51025523285d15f68f042d4a89254990831bd2ac110637a9e0a1063f8de950f6991068f5a93d5049aa9df71b097408414fb34a3d4a216771947129d32f1)
(k 7 12 0x14e47974284654d52911f4d7d9431434ae031d788858913f994245068f23af182a942548306548ca42e9068f82848ca4a526a94a05f61345497444a95e2c50ba2565a46c44bc48f8282e91b4a66a4268f3d111a3cb53220c8911e7f52ad412b96a56222569528450bc48a8f185bed0223c8d91efb1024793544bc54acd)))
(br 94
(k 7 11 0x44c4965689c641aa973052b053c482a162668fc650246460a563678a0c85a5a8c88325e0a2ec8c9e33189852ad452bc452a0c41501259053c6169795a3c294c53544bc4632236c1828249ede2a708c9cc83242859dd2a4654e29480931404989c5124b5829526aa78d8a778898a9a25e6a42d4a7729a15492c2d4b2b1053890585cfd1efb)
(br 84
(k 6 10 0x444d546429444c4c225063b6273f0a541cae36284971424a9bd1314265cadab0514e52825e16cb29daa1ec65a24a562bc45288acd59a7694108d9fc141134192bb48a99a225db358d9e2fb)
(k 7 12 0x23c891293bbec769ab1924a4453b2862a22a42d4a8f82892c2d111f7151622846d25ca547c169a264b144446b148f86f20c9723edf0596840a22972d452a36fb66882a16976acac46e0a47d0b9590b0c12960b1b0c5409114163614ac578cad0620a9aad4ed11aa520a52a3622a77466529508d4a48123678a266a2049abc54ac57d8951826694a62a0466842e6a8962bc482b55969f))))
(br 94
(k 7 11 0x335568f24275a0255d3f3ae163165a20d1b1aa8dc2e3230455883549773f828c526b190cd4ac844d52a5499b1b7d9dc4b4fb4151a514d58583ee43458c92d41496a227da0a8d4649fc2d1e9720a1638cd4c152899a9458cc843ba322a53544c6df6a7)
(br 84
(k 7 11 0xcd35488b144753580cb46a895b5506658ed88c649592e14aab356668d93b2845092f2b8a855a24970ba6294a469da3b6361425d6a9de7f05097528ed08d9abd4a54b53f14f1540876a249ac54234ed44cfc3354a4d6c619b639f9dc4b4ed3343bd8c3bcfd2a975588d3d4c52949a94acd26a9fbb44147acd51a6693f768f513f76a252a62a1c0f73576a9e36fb)
(k 7 11 0xfb4154d4b4cd2ba18305969193ec536b2a2c147aa862a236fb669dc45545828fb415ea3ae9a1eaacc165a42d9a97105ab8eb4b8ab11b4498275a0cfb20a7592d4645da2b05ab9dc949aa2acfb2027dcb496bad2a334a535596979aa7c12eb588844ad61625d0196a322d44ba94334ee514a5334669dcf59a8891de161eaa5236ed8ca55f721)))))
(br 83
(br 139
(br 125
(k 7 9 0x2548d26a47b565af508d4098a25a46cd4816a97aa307f6288ca3d7a27c469fc3f897a5e6b510fe5089ea328f4bcb5ab2708d8aa5e25ad52f5122f4d50fec59e862cf46aa6b2d13e54946455313fa35eb1b)
(br 120
(k 6 9 0x1fca7a343f94f1fe371d0eb119479a28511b1e4fea59aaf42951b3f868a354609ba949bcc51b358184dd1b3575b143f95629636d5)
(br 140
(k 6 9 0x27aab1d737266819614de9608584a5c53e6b0355af45193726f35819061a240a35d63ac29452a36067f55b14a5a662048d295d61f48112ea50a54d55650535535028d81bd41d68d0815ea5e12d5)
(k 7 12 0x3acd50a58d8a975bd42f475b14819d68d3385e9aa25484a05ea8d4b86890246e3aa514ad507952b145293d4283d448a53caf45e9aa1a2a540ceb628eb46c40c0dea8d3f8d51aa44d0abd0eb25e6a26b096a89726b037aa34598fe75b1682ab14b4b93710225e6a8d1130eb9acdd2abd07aa3d2ed5316122ac46b16232d))))
(br 129
(k 7 11 0xed11af508d7a8a5234ed07f44af66a1cc529fd8a4d52711b2ee6af550cdc2524b9f440a668d7a83fa529aa358a535355ec6446889379562f52e25c4b9cc5eaad4a2943794b19172559eaa2cd4a6c9c6297a52d44f24dc4f53550c549ba96365052954452c642ae9e2f4a1accd4768735e86f36c9d8305)
(br 104
(k 6 9 0x2ed1b09bcd57a5298a4cceb46e331105d4d4bd315764dc32d1e970a52352eab998a525c1bce6c19386f2ac39a941ccde55b063705)
(br 94
(k 6 9 0x12108dcd577374044a84a98abb55cb493a37191359083ccd48ccb57625a60c05199383b9124d632731254d4f2304a526a8937aee36fb17625cc19989bb064e294398719ab063705)
(k 7 10 0x1aa82d445192e5d913455ab2d0d54194276875bd51b1b0d5294737d852c148a94afb115295f6829fe362846288acb5aa52bec6091b52c157675a7c3acc14fa325044b9772d046aa66afb7a85295260bec54a8c5298254c6dda405ab21)))))
(br 136
(br 98
(k 7 11 0x830469fe36fb10622d1e7d94b236fb8a87f59ad44f54d4c66e8c859a633d8d88d166a5a6f3d84844a8c8b1fe5a4acfb10253d1b2d8aaac16c8b1fc418674b4d75b46e6e24f355352d4565612d3fc6df6f1)
(k 7 11 0x1e445a3492bc4464fb10a54aae4a10346d5731424b91e2a59aaf44a8a91531521451a2a7592e95558a51253facde2cd11e3aca6ae493a3c8da4e758feb3958215567f1099aa3c3891ab99e847bac96ace32b5))
(br 82
(k 7 12 0x3facc95a3c8d8f58189a9eb034693514d26b5d81a36f50399de371d85811f3581a133d11ef55acdc4748f4dc40b561223f290cb7a98b3710250b5607190cd3166a9296652d1b2968dacc52e9a46d278ecae021666926ecd106c5257150fe95868c6e6f1d85bc4609153c45c9aaf503ead4792362aa39f86a9e27f0d63f99c354d6354fe790fec19383ec54f5494a7cf636fb)
(br 64
(k 7 10 0x1099aa348d8a181cdd2d2071911aaca6a305464d636fb0a950865aa4a0c2c2552e7596735558b378b3446c46a3303559f6334a92cde2c51428c9e20ff3f1eb1b7d8a146459bc450922455727abee6ad5)
(br 154
(br 46
(k 7 13 0x1eb036aa8447884c0dab191666589bc267e2ce363352d4647aa331f7589f8cd1ac8fa0a331f0bd3366e8cacc6a9313d51acb81aac7584b8eb25e57094183cc0d1b19ad52e566454b33ad1eb50bd2d48b81a562f4d531566f10599fdaa1e44c5aa7acfd2e112599fe36fb)
(k 7 11 0x16a3163a669d46295927b095a847ad49ba2a4b9d6ab3c59a9911e5c8559e33120278c558a284d123ccb669031b434556eb7aa345aa5a8e8952859a3c4758cd59972b536828cbf312c690c545ca5c65bad1ad50974a90a3c9014251a20246e6eb35aa5a29709167038c89ba0c36a3c3cacde22cc2e4f19fa5df6bd))
(k 5 9 0x3d413d8dd055678b149e9eab50509a30b559e22adea62c749682ce06ab2d48dbee4abd))))))))))
(br 101
(br 119
(br 106
(br 87
(br 135
(br 82
(k 6 9 0x774f490a4ea7a622c48bcc48bc867b1529e50cee4ce7b1d16919e9e93a7a2ac254aba1c2cef2524a4596b19)
(k 7 12 0x13125c4bc749484baa49122e8d98c542564a5a85ac9c971b532284a0a5c5096b150a14fc94bb5915646898a328d24a99369662ac2c8da54a343f8e6121468da4b3ba662a46429a8d2464e2448d98c5c50923251f42b9154c4ee993dd1c45e7a1dca10669324eccd5b9ea5e3a1dd3f0cd32acc979289722e3281))
(k 5 7 0x14b278b88d11b472962ab516a1ec5a9da93a9632ff050c76662956a45498a2a4bccddb0b))
(br 135
(k 7 12 0x23ab127a16a678c84e92129b195aa3c9da7c979383ba3283234ab25e621dc59a84ab25e3aa513e0de931429f3389ba4f2524afb3f8fb1bd2e14290a4c4f52758e428f24a9689ed8e42975ab343b88b2d67a49d4f4f44f52e51d2946cc62a29e672c69fa5c204694ba2e3ab9)
(k 7 10 0x8c8b580ccc1123694b195a83fad60216a54c542754a5ca3c58919127155a9667f7dc9c938508a159b344c465b0ae62a8c83ed73338587db344ce4649c36c55f6b916348445d17332473f668cd27e4e9b64eb580a5c92a422c47693eb92cc5ca5e465592708766c9421d9b15163669fe48c9793c856a14ab5052a3c875abfe3303)))
(br 118
(br 129
(k 6 9 0x27e6b0948466c947f9663fd6221c6727c21e2aa111152a5d7323246528c112f11455723043bc85fe4ad3784aac668cd156529234dd0eff9088714b2788890a3c47c9c4854a4ad56971219ba1e12b5)
(br 87
(k 7 12 0x44a6a9ec5c5296327848a5c9e22b504ea5cb58b9274f94b5585ac5e222adff2d11a12e9523e4962eab4e9155896a27aff4251508325e17332a6275298883bd2c13a43d555d5368e837fc9d4b190a2d5e42889574ed338c93f0ae43ccc15c9f4b8b95150f1f8a8b913f290ff5894d2bb2952c664e48455c544b5ff4b49e2efb)
(br 93
(k 6 11 0x1372124266f0b13793852cde3a8cbfc26e9e9372d464529732784852c66169723214b27889270b949a5e127fad4267155c852a17156685ca7d19939fefb)
(k 7 10 0x424ff22a284b584ccc5c89d23484a848abed6222a52a3c84893163097f9fd6b2711546460c9d4a2d59a11a32c557214ab508d21e7e93ae622294b917333858b314a32ae42962e42e7eab137438aa9b4e62432f42d4a0daa12e5274991710f0b55ad61297))))
(br 102
(br 82
(k 7 9 0x24a8ea12bb48c194811092430b40a5d7607b93c2445d1f1509abfd1a85c855efb22a909254753a4842eeb3250775dc766e0f2bb1321e4a18babe530f24a1a284a43373989ac25217f9214550126649c2468a351eb5)
(k 7 9 0xbb2cc12e81849ff2d04551ab981c8c13ab3142bb18ab98e8b32e449502af94c3c8a89f9274a62aa111e40a5d7625cff0952424ac56530f1533fe6afb57884a5c90935849614862a8f26a4f4235133590bfd6a99))
(br 98
(k 7 11 0x1022bcbb88bec13a45c751587a062048ac448abed5e8d23a5d88ea3c8759893a1c96bfd6a9904e9dd154f453616790b923e2a8d0774e95e2bd1b1d8784551a9f1cc2e62a8b0653baec1e64a21d298a92927c8aa528d93abdf6a51254b612109294ee738e8b93fc4466f098191d4445a88d7dc548e94b090ef0f22a96846cc440c761e14b09a5c5d5eab)
(br 90
(k 7 10 0x10309584a5c25cbaaf1fe8d22a2ac9d2b288cb5155788748dfe2ac9d11788c54454e64543fc9d5e4550e0db110e7354bcb612991114ea4607d47c24468fa55abe2ab112e25c88d14e640ca6c2457a1e81c2ca69033eac51e25caf5590f40d27206870d221d62af1a2974e91115ec10af938b184a3c57aac9390e2346d4bae62aa5)
(br 82
(br 142
(k 6 10 0x84a5c7fa12bb2664bc8c859762bc5d92f099984bc264f191a2459665d89945c3ba4e8ba3d5e27c20d5d54a2cb30654baee6e22e6722ca11319989d8b9372233d84a5d722863babc8ba1268a5d570f)
(k 7 11 0x8d11aaf1094b90b4a5f60f2fb5d89397721d0ba2bec50c3d5e731f649e3222d622530f27e8fa2e2967b234b193bed5e8f1164cd2e4a54d4cc60a629ec5c8588b4684699c7922d3f4f8785352e49d1b6124e43d3df6b90778192e112fb4253d23e8ba355eab))
(k 0 0 0x0)))))))
(br 123
(br 106
(br 84
(k 7 10 0x1233f07fcb66229ab55290f5cc844b9722823fad59a11e3fad49fbc46689d4494aab898b933616294eb334b914a5c85c9ddd7210cd2969e27f7353dd71787c94224a542d561373f12eaf788258c23b9728f25c3bc8498931a7c5e1f1d)
(k 7 11 0x3c4ab2bc78c2c42d570921e789d65094a4b4f113142c52d0cef0f4a845c3d7225d4d5ac844a5251fe46cd43366b415a866ad4ab1d64babe5a2628d26211d40ae52e4953157c2c5388d294505d68ea055ec587c5c4b9623343bc25564252109b4d61253642294972829b929b56b03))
(br 118
(br 85
(k 6 9 0x53cff0a58c90b81a0445d134451a23f034d86f23caf85811b1757a249722ea58ca5421e16226438b9a0c2c4894b194791340d3f23a4d626911254ae165252b1233589b34feb3)
(k 7 12 0x4e932b30a558852b458210e4759a7f598952c49a8af1627f89ace5aa10ff1224a5429507b42cadc75064b889a9e7fd747fcf51a818b82971757942a55988f10a4a89caa2ff28420495479fe8352c5cb3093a3d4a11650906a57fb45631922290894abcff4b423e127fc645290a4bc8421c9b849217fc0d16136669ec8925d2a44c88b34b922642d5e991218ca9566b5))
(br 102
(k 7 11 0x1e2af1091531147892a2247c0de2b5057c5cd1879111a3293fc929039aa02889524251168a3d6aa52162bca562a0644445e6a972952a1332506557afa315ff1d22698a4b112221963a204999284dc456a9710f44537929378ea955211d97a1c548612d58a8f11d54881849115a9fd66ab)
(br 98
(k 7 12 0x3aca92cc479d61119ba1d66b511d21245cd47f93b175788b244928918eaa445a051e11717040a6aff53c0d1a2a492a3b1787a942366a8894a222ff26a4397208ea9e329d5284f1bc6157c5d023fd094444d55e892952a0af2e6234d4b44d89b22eaf44c742764a067479bc87a663aa55491d14ea5222528858ea1d66ab)
(br 90
(k 7 11 0xaf26e9a694a9531106d15eb39e8b34ea640db114d8f11a3092be9ab11369b97226c88c65160af34a5f274644451e57c2d660da8f21620693a3d629d688b90fa162889f46da6a3d52a516654897136579d6952a4479132532723d0e12f3521288c9d5eb34c90913626e4e689533f052e3293a562e29c8ca4e8f68bad632d)
(k 6 10 0x2cca90ff4c50b8b966234ab25c11b4f98c5c89a6f2154c3c958af45850a2ca75995708b4b574b32ba81182459064b88150d4c11c8d40952ab142589354f50229aaf54bfe2f19))))))
(br 127
(br 87
(br 139
(br 135
(k 6 8 0x2a49391aa72d411b3d52b349495b4f88d96840a94ada7e3ac508d9888124eadc867a51ca6d0c46a7b5b8cb5456c54cfe4251e5a1cd271325895b6a9654754d46aa662f5)
(k 7 11 0xf5314468a7a588d3b4f54aad4769aa12758a556a0669dd1a629534747d572d182528295da6ac863e0eea514e79a5846942d50eda3a94a5a9e4e3145492b9ca96d575c645293f9a8a5a7e8d7682354b4b4fdea18b1f1834b4fe5a16252a9e4efb))
(k 7 10 0x111aebade219b1196d1c305624c53252c9c414994264e47c424ed8ca3f57105849057691f7dc9e6a9f19a5a9313aca76a853a3453c654a13252bd44d5123ed4acd1f64491952bb48794a23f1975b552a26c7dcd447d5678a1e14ad514aed8cd5c878d5788f57dc9d3f21055b15051472427737b568223af11eb0f12b75c15322947714b277d8f52c49891975b554ea9))
(br 79
(br 93
(k 7 11 0x54a6a4b58b3712d8f8a9314a5538c5207233046295227a8cc266aa59bc144d5192a5aa4d59a2248c9038f99c91cb488cfd8af119a6a905354ed4d8d529466bc44a97252c166a3d49eb546a9dafb14a18244cdc52cf606305a3059387d9daa58c9e4424a79a884a6aa58289ac749bc842967b27465da4d44aa6a52c9d9aa1)
(br 117
(k 6 10 0x1192841a32750b04116f19ab341198bc7542465e242572d523249e7a276560a78ca4ea523429d278cc0d2b609232127749d7305)
(br 129
(k 7 10 0x9ec6452c1448e0a8c956f514282bb4213239a9096a84848b46c5dea2ac22e6b237688b27445952a582ae42ad322345493b198b88d2749888d5299d4e222ab41612c504eaadea0a70df09529b49d1168d8293514a84a420eab99aa844d9354851aab053ccf35919358fc15dac1)
(k 7 10 0x22e509e2b11427d9e2b91e27d92353850cfd621daa160c9c54942829176a91709d22e2e4b5519fa0dea1ea2a5ab2119a4753d6a91d7ac5d7222e68a35050a59c90a93bd5822831d4b4558853351a19aab23a8ca5aa92dc5d8b0f))))
(br 83
(br 129
(k 7 12 0x87c451aa511a23491a067aab13a5d91947d233055613d36ad475a35622d4c11361b632939ec49d426886d60cbc50ac4608794eb145892788a354b0518221e6098aa53c927464b15a8c5246b1468c516a62cf462a746894f4dd2333a3556f5046a954247c5294260963238286d212b15a83060b1f0d1a8c8d56ed)
(k 7 10 0xf16aaec46bac7686aa2d6a14246516a50a52a56ad55dc842a56a2d4c516252bd45496ad50a95a9cc2c48d7a88cad5aa8b878d511ac525a153196aad5d71724e87852c9c2c56a4694b0f8285ac9c2366282845a363b0f7a8468c150c9ddad1))
(br 67
(k 7 11 0x76ad4eb22c4bd274654a09b91a648ca9448d3f4ca556abb1162c44652ab575c5c2d4414ed4754a3fac64e2c4b5758b15db442462360aa55c91f4f543117351058fa948fa324653645b556a46423632f5212ed24e8fa32465d6609454f647055883d962a519a465aaf1066a64a59a84c94a6d26e95938a58cad5762943463ec127a4e91b231a24649d2362ef524652b348b860d0460c163e11b3591bb55703)
(br 147
(k 7 8 0xa16aae44158a3edaaa909d1263daa5aa1fcbb256809354b63eeb4cad4408f54a9521522a51af53566240c54a2ed52d4d175ac43b4fb5c9031f6a913a2149d49b456214d2a89333aa433a3e49b456aa5)
(br 139
(k 7 10 0xb114a11ac55593914b350992966a4f26b3f5a82354a58bd45a9625353d52b5633031ea3d5625a8f508b8ea9452ad63214b1d232d52328ea7e96a62f5548ab2a48e91aa562c3c355720d19ec648d355624d458cb4528a96ac656aeb)
(k 7 10 0x3c4ab15249c3c4467e4b45ac847ab461e0cf0510595c445ac843d4d5908c594a630f1a25ac66074716a07f2ee7ed5548ab2a51224268c3c4695633c0d4a2a4b516a4651d54b54415725aa943463a2d48b08b82c0cd18cac5d737)))))))
(br 87
(br 139
(br 106
(br 135
(br 82
(k 7 11 0x1154748e8859dca21433ba9f1546cc4938c52a69e314a929ca385147686a7c2cef250a9236421525114e28a3662f524a2040df0b51cee6d29e98a3453c9e9a2c4a12b699a063b1908a46450a364224f21465033d)
(k 7 11 0x13f12e8ad0c1c477558f529f1546cc44b69e25428aa499236621224c91a4ad6c3d51aa729f0bbe9bc42d324c5250e24851af54652a4549692d0ee8d8acc41ee9f2512d98c64908cd23662544becc65af554d1c848ad9963a484adcb5ea18b5b42e4a12790dc45092e4851a62d6e7a2344e88f54acc3d68e5368613b1dada5c5053dadbae3281))
(k 5 7 0x4244d4e2b30999a91a2a557410c584cb475933858950b17689740a7420d6240a961319))
(br 85
(k 7 10 0x1ea9d22a7aa344451222b354451ac51134751a4d59a216cd29a6692e8d7a87da1f0b23a7a93376a354a22642e3b390c18e98452b358a812166285c9cd313d51a2048cbb4668817aa352e3148d11aed4485099a465db0b3144c62a7a850c65da8d52a541029d29a9a9028d7a88ea058a23c479153ba64222653d4f63ba349f92e816688ec647a90b8ec3d4aa9)
(br 82
(k 7 11 0x632344263a425274cd39768a691af53b47a9098e9db53478ed47527948f5296ed2d48888184a0c29d02974ec6476a622350b668a97a8286168f8a8f51219284fce5da9d0c52354e3d6172993bec243272630b8a92f2c48cc2c8d275ea23b27262a7a3a53e4b0b0ca1948f2051a3cb14244b12ba818ec66530f)
(br 88
(k 6 8 0x12a4e89d8c895205f625487d1c465d68146bd48c85522a8d7dbb494a2276919494465d6f521694c5449e2b113b52ab5)
(k 7 10 0x6f60b14a1182889da9512a16695668a97a8fb43d8a8122a2358a23a8d7a88d3b44551af57dae43d51a314f5408952329691ac588846bec7a92b1976a74668a97a94222a4ab34f58788591aed0a0a0490bb53af522a3d53acd7d87699a8f0f526a3d51a85c54eb47a5493a5a769090f64b4af2742d1e1ec974eacd6a99)))))
(br 135
(br 144
(br 106
(k 7 11 0x4595cab11a939413ba7c23495216993b88fa350b23ea94b854a354e6f0eb4c8668da4e9ec1ea7753a343293f7a9153ac1b497313ba655216a9d0de12cee4c4f53da65674707723a979f90b12e53d6c5492a379323d54f47598a725a234a97ad1d3d75854a17250fe92cf519a6a049e91a234a94b8a1c2c54933473b84f9f485c24992d64e285192354ea5)
(k 6 8 0x22a92b34f525233622951256691d7aa7c15694c559a2cd6a475ea9908d4799a88847616775588ac9e52a5))
(k 6 10 0x25462a044a56a9925e474cd94a944e99a628b54c94a102c542c9714a4c9ddaa23a8a8a592aac11aa52e46694aab8ad84f12669292524af54b82366315176a3cb51d17344e8f253bb55533f))
(br 147
(br 79
(k 7 11 0x6ac244ec443561276c6425daa20c972124cd54794084ba76222754a04a9757309264508b960bb66b052168aa0a4ad4f8890518a6685d1a53a25cfb11928d5454276229ac1532f11ea4a54a768813d4a53b692252f529442d3aed908ed14a2358b2918a7691ab93c66afb)
(br 89
(k 7 10 0x5b0792ba5e0a9d0ba405099a88895c7b20a8725e8e85ad421c9929e0a2756a16a629ec5d87b53cbc669214ec2df6a513223a16d3a997889929d42294388f6991321754252a1d6a194711e44c8e2870998590b84a052ed5)
(k 7 11 0x24b0b425029701f51e5cd362a414b560ac46a9122232d143053c62a99058a9a7d82a94334ed9f8f11dafb8a90b0ed3b9eb291db19529ab211157d9e22570520af51eacd4b87dbd48ac156222b056a84b8fa4cc149abed4aa9)))
(k 7 12 0x4552ecd09f9538abee6a76a22b5232a52224b4285571525e0a08d2052ecd262ed2167da648ca948cb56429510141682415da4146292a46bc4528f162bec789f68cc850e354888fb8aa0a8d1da78a0b0b12a529ab194ba7c8a9aa528a58289aa95f64b5191aaf122b05a38d55383ed564cb341e31d46c1482a32a53552ea9))))
(br 135
(br 79
(br 82
(k 7 12 0x8d3144d98a3b8c19388bb051b1d3348c91a548676287942468b064f3715227a855088e923195988b62a3c7aa3a34482b048cac48b94e793187754905469170f54762e8d62a743c88aa4aa99f882a2a7aa2c938a94bc96061dc9b1f7273d426e131d90846cf44592e508f25351146c542a52e5091b1d1522a52e3c91d46bd62eb91255481e64f25818c52344698a275526b14246a9e2e09d59c648d2a642d5)
(br 102
(k 7 10 0x45ca91aa4dc84b54356122051168c9cfe13b1d1258ea044e92b118588ea0445d3b1162acc24b0b3166e2849398b2d1e6521e4c57887949daabb0f59f846c54fa4749f89b788f31127ed592862c44d5848a93148d12e759dc2358b3d3d62eb9)
(br 122
(k 7 10 0x2c448b045d95258a6e8f11a5487925d6658a744a885629234e8814688b93a46c7522206689c4c5234be4748d4daac2760a45c4ba763a283210978ec5d1ab90c55d9622350316317488bb2c42ae2ec52f921314a923572d5)
(k 7 11 0x14e691f53aeb08b469274eae60668c1413af1489034d877111338ef3f12382a230313d88a3a22b1122d1b175cb144c9194e976588b1242bb3e8a78ef1d24f030a762c5d220daa94f46288bd3d5225c33a364e5311a4b867548795d9dd72d5))))
(br 83
(br 106
(k 6 8 0x52952b51262a4de7a8a113b1952acc2351d49d4a294972d6122ac97235ea0a58c952a1152b5096a048b62a35d717)
(br 82
(k 7 11 0x8eb14598ab8a9ea8ec842358a4a4469bdd612f4ec164e127494c73718a46aadeb0312f3c911468c59288d8a81b69b193148d7a81cc814a54255c64c52363b1713a26c8d7a845a360a4648d1832913646aae3ad1)
(k 6 8 0x20b1320b0918b1d2066889d102c58e9033451af520a7a8eb47446c5c989d67ac0d8a99081a6ceb468b3254206063ada28d7a8eb0eb4a92d54bd4455d628f197ac0c1164791b2d75b456ab1)))
(br 106
(k 7 10 0x8491ab91728b10223a4269a81858f54696b170eb5a855902711ea8d5cc0c2f881485321274ea4ca1a32817588110940c2d7249c408812f88193c2d9ab30931b89d4fc9627e90b356a494f558c46a2c8e83d9171db1cfd72a9)
(k 7 10 0x3d53ab31ea4596654ad411ad1828b31a3095a8819a3051a31d1a28d7a88d21646c5c4451d9faa485952b313654888cfd1ad166aac9289b23a8d458b5474608f51831d40c2c3062a7a81f502c18ea362e4143e8b54ea6c5c9d63ae0a7aa360626c8d1372ac9d8eb05a222f514fc8b1118a9ea82899cfc90a2d178eae552a5))))
(br 83
(br 139
(k 7 10 0x8e9ea8d1aa7aad414a6ac66121cc8cccdea23e26970b12956a1528f7d860a94d54bc9c8c8c52d64e3144dd425593549d6aed84811f1962a344654ab52321025f6291aab7ac0c294d5508f5206c54684793b19234948a59199bbd44acb51eb13556aeb)
(k 6 9 0xeb354314d52957675a7c3553624efb1db19528d575c843ad275a88ecb452ccc4b98252c9e0ad11da93862c644ea3220ad14666f27528b514a46b15d703))
(k 7 14 0xb9212a11727abec232a53d582234d53d4cd558f552d722350b43a5c9493a424fb6a8a56093d3d46a9eafb5cc9c8499a3b47698b091115069ecd0ed608cd23682f5558f5334b909ea6a8ad3d727aa34669eaa908aae4a8cc4f546b142354d7a8a513af53144eb567b27918a527a29612d514a294d53691a4ebd6330306689ea35eab991860962f514a424a158b5632eb)))))))
(br 93
(br 119
(br 90
(br 82
(k 6 12 0x24f1b1f6ff2cc33490bb66e4d5fea110a49d074d8669da9ac6cff5090749c88bb5729f13526aff50888a427d5ca5c1174b3ec9ec6cab099a6a979b516428fab98a91b2ae4a2152f0ab42c85daa7)
(br 88
(k 4 5 0x21e4ba6c4bc9449d1e46d3715)
(br 94
(k 7 10 0x4f8ae8f1671b1664ba0e27f413464a46c969f6231314e3e92746d361e49a873a9833c9616898889aa260227c970699690b14e559a66a8968c240d29721234a266a4044fc465aff044d2f354b5a25044492ed19289b2548f0de49a2602cd)
(br 76
(k 7 10 0x969db2712d3ee4f1b11e4d9151153992f355688aa0e73968b341c839cddb0927a444972421a62307969daff20e8d93512e83c85fe4d49a9c4a092f2526a38c548a92e27e8acbc9f9a89b9feada2497a0c851ecd)
(k 7 11 0x29c25cd2ff2e4968954f42ecb44de0e7d84826c29f732e9f44a9a65b077f89a87d93c55729f26e2365cc9e2a212ff28288a3e0e3fcb94b8b9558b9172b317226cb993c5497873142cd3fe5a2844652d425434d5041e5731193c1d3eed)))))
(br 85
(br 118
(k 7 11 0x30636a71424aa6e1828ca1e8522a98a554f0908aa3e263066e3054e26ead25a954ba441dc3ba5d2aaf26a283353c860cdc4a61e9b9dcea4c43d9134bca5154aae42b67e1ec4f54387c7492a630b3b84a61e7b4754e2330b1114855a508a13bc766ea5)
(br 94
(k 6 8 0x112609dc43d2a47512a70898e94e4b49ba5b1d4bbfc25d1e448929479692d449dc43e4a1865a974aabc25c62a3b378481e4ee4ba564a2368ec648ec3d4ea5)
(k 7 9 0x284a710f4bd4f3d12e4249ba84ee2430f53c7487a2a3fcaf2e49ba967a264af0898894eff968425fe892945797243d4a7722a5c94aa78eb144fd2d88896c46124d54a2529abec4d49ac85f71323297a5b098a8a514aa709bc452152a5c2452ed10975c884cdc426430f529de3aad)))
(br 125
(br 94
(br 75
(k 6 10 0x12a44c2442434963251db2dbb90937892a5b3f4bd3749cae8f2324b6264959a44519a289529c9a90b4be8a8984a042565a13f358484fcb62223e97cb4a6c9e32ff)
(br 50
(k 6 9 0xa2c6426c93a0c9c3fe322ce123fc44c266e282979633122484a32b393a3c2549b9889b60860a029524d4a77)
(k 7 10 0x46c92a8a8dc9c939278da9447a7e4d5258d8a796c4c80b341029b1cd4e26b1b938215128f14a39a7e6f0922246c2949f2266b2784a324c4c109f3a98a8996bfc539254789aa5498c951157840c651152847acd9a09f9ba549ba3c5793e53a2457acc46e2229d02a58483466b2714d96844a62a79ac644fc45fe79)))
(br 118
(br 82
(k 6 10 0x42d0f46c8d86927e1f2907728a979994d93a6229c770ca6924e9f94c54879371e6371125e988a77f92f15f4d93c643b8e632aca8584654e73979270ee49d4e4d9e45254d93a853f21)
(k 7 11 0x254b909ac6cb9aba4f150a18d9729bacc3354228aaf56856c55729715e9890b136568a7a859a578a8af598568fb132bccd3fd2e991155c9fe464465425ca5cc10a19489aa45731593a7c23693cc47fa5e3209b989666525e4a28e8dcc4b929a8dc9e2ab1))
(br 102
(k 6 9 0x1214b43691325262285133523647c544d51e4d5fe971099b95e1e440994a1338a10d28599434892a434d4d616813b88aa4a8121290bfd2ea5)
(k 7 11 0x13d44c42ca79995e2164f9f50345049d3f359ec6c509273691924e5350b4ba6c54d474da32a709f93a84fb2914e2c50b27d2e3eae41bd4e3b92e2e44bca61626b5326b1b24293ca5324a4a694d94c9d62ad1fe9391544c39c249ea5aff4c91524a9bc248493f27115809019a91542e52791019a9099e9954ac5))))
(br 80
(br 118
(br 82
(k 7 9 0x536a7270b9a4c748dc95210ee0ee5f194f64ed3f8e93f29067aa93b49e9a16553cee3649c4ecf68e93f0f9492f46d2129b277fc648ca3a2c64e4748ea43654b9274243995d52521b2c74ee1dc63242c110949e32425278399d3f37)
(br 79
(k 6 9 0x1273fc49e527fc1c0fb5346e1241dfe53494c1ca9a531593c6446e5a24b4d30496c548aae52993c3c8c9a22e5663fd092e5824651d4260f37)
(k 7 12 0x4b9949b344a79134bbfc94a2a0ffa49d4d18ec1c9088499a8fa38cd9489dc851b22b530fa4859b292b915496162bc8f46c8aa0e9fca63b0f09741d9b37066cdd6612d93c3e2a0e6750734648cd06129525a87c560e33423bfcb91251d48e334ffb2cdd2e9307741d2a8e8af29a7d8c89b2be4a1f4af23d1b2e62ab1)))
(k 7 10 0x1074d95e25d377fd549bcd48d90f94c544d9fe1f62ab110f9294f8a8858e90910968cde6a1099bcd47fa1e23e6f3f24a9741c24e4fd4783ca61f154cb3446d291721f458c4ca695a3ec9e530f8a92524b292121024fa254f0ce564732e9de4b37669331ff270775783bcfe528d83ba144260e7b5cc3c92a361175d87877576669088cab75d4d5218491b43d21b2cde3aa5))
(br 75
(br 150
(k 7 12 0x4a83b5fe3445340a559a9f04462a8f101484d18e99432bfd5a11e7fab59a9919a26a37a244055e99212889d43c8d2954788928b132124451d16713426a63068a9b11d32841e8b41213534aabc2bc9b282b3329094ab35022049b2b44cd5a7510260a0288a55febd)
(br 140
(k 7 9 0x3fc2133724eff5684aa042bd2a8f12aff58bb4568b2cddda8e8ed4084dd4d93a42ed7fa945288522442c24889da7d12aaf479132669387da2abc584c1a2c250249c93b44a98a5a6bb43ea969387d9bc25febd)
(k 7 10 0x2c422315478d132842c25631d03e8cb292ba99ae62a26c810819992120612b98ea9489a129b9594443c95e8114b378eaf42054a14b250933793268c74f22f4a511e99578a54945291e409731d84b348e8d126e4e4cd3f0af92af48ea4eb1479091325895a52c75279b86695e9927c1ed1d3293ea59484cd264fc544fa5493a528ea9572ed)))
(k 7 10 0x8aae440a3a14166a54c122ab976a7c4462a1662cd4f1d628a0a3a8f2628a95c8ec1d9a4548ac1dda9923a29c9f13e8f14e73848448ee46e623b5a29f668409da88a3c4a94f1b57af45c85ca7e6e1cc7b252769fc484813fc744ddda3b5729f8385cd3422d4c929da9f081929db0b11139902445210fa45cc5731d3b849dda4f5662069b531298a8908c1a6c9dda9f05563721399024c5215cc754ea5))))))
(br 131
(br 129
(br 75
(k 6 9 0xeb0eb94c642e54a45523588588ba49d052394bd49485cc8d3616a4f8b55cc242d66e5cc44878952e53f2993bb484972282eb424fe3c44be13234d876ca44c96b2116b09938eb15a5ec2632d5)
(k 7 12 0x22a7a8f576a64bd1ea2e54a5ea9c5c99a7a92976a7c3b55a14a5cc85194fb542e54a27d9a23c4fca5ea14a478f515587c9d3f2917294c55daa114a3ac76bd462b3494862cf6222a5dab919a528e248d362469b1c572d54f819b2794a64bd1297aac490952485099390951e32d509ba7d9b1122a9491117a4ac264eed47ad4444bd099222b54d8b562a7d9a13e4ccb58ca42eb25290b35aaf1))
(br 104
(br 79
(k 7 11 0x33466a8a7fbb48e90f76bd42564e49dea29a76a55ff050fa3344b64eed4a8ed335021da668957aa0b2712b197fa5c25a9512a1ce6e7f9f5ea2532712d4766e94bd48ca3aff7687aca51d07ac9e5aed66a8496a0a26ecd8892d2f50519b11478889f43e8baf509588b36523d40bf5d0bf513ec15feb520a3159af1)
(k 7 12 0x50a3c2b64e2b5fe971f6315051ea66becf10957a92766a851e3d505314a1538a2c9c8eb3409b9963a6393bb493c1493bd52e9916a09596bd4255eaa11297a85d24f3f96ad51e1fe32c750527ea293f7fbb412b2776bd52eb11e27f96a3ecb523293bfc5ab351e1f4cd1fe668933b9663fcc7270f18986322c7d7fc652ebd))
(br 144
(br 106
(br 90
(k 6 10 0x9b294b912d4253f4daf447838a9c2f6469b8499a27a8f152a7266535454f6469b7f8715ca2c6697221c9ea954e0e2cd27ab947acc2a4a726dfe0f2a526e539367d335099387f9c5729f)
(k 7 13 0xad2644994a2cd321c527283194aabc49d2a5ca7c2bc9f3e89b2543cab4a90a5a86af1debaa545854a3ca1a16af1369f4c94ef110940818c8157a5449e12b312a48d029b09b214d215e6306391a6d02a75e8a70ff459e449884af4b33f8ff2bcc661569092324a8f148d368b11648d02a752817cc645ab4a72461c50e1c55eb34c88127c4264e4dc8c4dd057297))
(br 94
(k 7 11 0x4bca926c9f7f99afb23a0af5994e25f230ca4acb537454091d2bccd14540a6d1e034a54459d65a9b06322eca4fc65fe971160814b93e9b3a8ff3ac8cabc2d9411a4814ba6d2a2948f0af85a544c94a4fa6d9af11454d8539a44bd169f93e9b7f859936f13fc4da7c38a3d9ab5)
(br 82
(k 6 11 0x29afb21e535f6b924e4fc12aaf8583c9427d4fc9df72909b1d689c2e5214eaf3ae9af109f7dbd404d92af185a2d2e3c55e424b54fb344dd4e5c819516b94b853ae44fcdd431d)
(k 7 11 0x7da851d17278942cd09b7f8b966843c7593ae52d1364a972cd88ad478a5216697166a18e91321211ea91164fa6dff2d5a93723c2853e13e45ad4a14dbfc2cc9f5088f2cc8b0ba9f5a92750ca1a2cb31432ea7df72912e13f373fd431d7a88f142af09b11f115a9428b026e8a95788214be4adac9bc75422548f2229b5aa7d9a99))))
(br 159
(br 94
(k 7 11 0x354ff4ac147fbec8f89926c3ba227da565af104dc9d6a6a896c45e29f0af829270d593c25117d889cb42a4c596c45e2223272127f83ecb6229b222cd5aa3c2232d84911898af44d1d858ed51476a54d53ec5794a50489a3cfb051663351eb5938b5414989621d6222264acb43ec15034511144e5a8ebfc47e0a3fc4ac4488a268196bc42d64e8eb553697)
(br 84
(k 7 10 0xb13541f60a15a992c43b9f6d515d3ea9aa58a8ad3143fdf6d596bc43fc8aae5daa1088a6d32222444f67d58911222ed3fca503ecb4444e2ed47ac48aa5ad54390514a76c543e876c9d73111ea7fcb53eb5)
(br 79
(k 6 11 0x3d44db54c514a6a8d54b866a0543091e2286520b952c9e0a4a5ea628b922a94a95aa136d53165afb1274a54a2e4a2b347594a27a6d5c89566ca43351f2d88ad421ce22d616ed)
(k 7 11 0x409e2af1f678893a1c88a6d6a1748ea0421cba88ad58a8f1ea569da23aad12a2e4baf510eed4bac494a1e12b297d92978a944c895878a525a997884d85d09566a064efb13244e5a2649594bc426ced43932b5478a48b1264b5369274a92c172fb2d50e5d3b43365a2bc9b8e8fb15e9993a052ed5))))
(br 94
(k 7 12 0x49c0f2d593bec2565a1ab2d2469b2464f9ab27849652941664dc8d03450c64dbfc4c9624089b91b563a9706aa6c6ac9e12b515e7595285825d034508196b542dbfd370511f14a4dc8e0a3ec4da5c27cff4d99b2314e45c4e5af1)
(k 7 11 0x7dc14cd09b82ad47a8af21e8f5689f09b94a3d6a9904aa5dea212973c55ab104cc3cb53ee5233450c7457a1f0540829cf25aa7d724a50505d2b6531578a948ea464a62a19426d9a811528f9688f2a32912948d3654ae61eed0af4c9150cd4793f277d8389372d1094dc8c53a12335f691c9d2e424710a593c056a4b45699a52ca466c8de2d5))))))
(br 127
(br 83
(br 94
(br 75
(k 6 8 0x47c348d540c85368b0d220b1f4d8f115e33031192d48e902a5a68954044acb642224b5254a59b88909b2b71990a05aa63)
(br 90
(k 6 10 0x9f2548ca6a3e9352267dc64d28b0711f4c62a290a147d348510fa6d4fa6c23e9ea5a7d4dbac4651648536a50ab1bca2aa24865a424a59a98e5e48468c1418c7199cd4d218c80cd5aa89)
(br 85
(k 5 7 0x3151934c0c14b1d0f1389a66a29452c74295e28e9a6328b0699a8858c98a9f)
(br 60
(k 7 9 0xa527a27e6f051f647d3d11268cde0b270eb9b868c8c4abaca5788ad225f73521211f3d3460a1a30f8eb14224de07d60a54893189512a45c8cd2474630ce31a544f6de31a2d4a23a851e2950f133a953f19)
(k 6 9 0x1194b48f2a66aa0427e7a485358ca14465aa213272be6a890d54c94a314d5294485aa993e91e29502f107f4c8fa40c60d9d5340893bed1325a609151208181c8ceb3049a8c13aea6424c181a266f05)))))
(br 129
(k 7 11 0xb526478a942049f9eaac48e522aca19a92118b2343ca998a0df5336c654af50953158246d23151306831fad92312a62b066e12ac55593d4c9372924dea2466ba7d1518f83d9274dd3e6d8cd345465e204f64dd3f3d52c144861e4d4a991923a7899295352a491869528a12d4a516a50982f54fc9e6eed)
(br 104
(k 5 8 0x1daad20ab53141b51d7a855569237691d414ab62a644156a16b3d1571d6287928493a55da9f)
(br 144
(k 7 11 0x9f52ceb9ba4e4da94b513e2849f2a53226c3eca250cd5192549ba1e7da7d4af50b52555649d192848ca2d4a27b2343c36c645aa4e9898252cdc2d4da5284da1582fb4fbb42b55218c8b4b88b1193e8851f64652a7d6ad5)
(k 6 10 0xad25a8c91d789195ab543051b255ea1eac1246957682e8fb36c14bc9e31d5291b42452bc5aa3c5091832d05f4c92a46d0aab6291f0d3190698c8ed4dc8c8fbac444da78a956a9f)))))
(br 125
(br 104
(k 7 12 0x54c38cfc2241a6433f9a953371055e9632705f2266a4258a2f47a98a4157a26549768ed2f6625f1055ea245e9dac193a7c7699a5684a98aab264629da9f1dab12f8992c4da24f0533512870f5242ed21305a88f54249f93f05938ab19a56a64424d244d36bd1da5ea7e6a04abc66abd09f2b8b136bb63297)
(br 94
(k 7 9 0x9518a8918244a6c4dc9c11142cf4896289527e9b2264e9f131a9a7e4fc892a66e1134d10182cfe4e8f1129a9214d55a2a68f06957935788a2a5af131a56324cd4712a80a273f54c40912465114a8d580d34408812b90144c4d68a4b69a9534c853697)
(br 144
(k 6 10 0x12948d0e4ba649f056cd42b682952a49f4c843d4c9f52bd49a87aa4610e894acd53226a9552b344c8975095a4d84dc8ca5548af0da8729452a5d2a0fa529274ddeaa11278ca5493a6d3eed)
(k 7 11 0x13f13676c6c8fa5c4465a84cdc5345c92a449014d92d62c8e0a14b3d3d436a62ed8d93d84c9c988f52b456bb476a7e462bd4a25a93a7c1f60a7a89f3565a3d5da671aa769ea1b4f52260a226888f55b61e6d18a4f8f143daa8996a1e7ea9))))
(br 77
(br 75
(k 5 7 0x8296b031a2b107d2d606d52329689abc49996b2d90af422da20b596a3a48d2d76c857b13)
(k 7 12 0x26260c4c5497a20a5096b1f25a4451d78a323c480973052d63e6f2922f4ed2d4c25cc8d3e0d189c146897ab5a399c529032f4d1132304de68a7e0a2f4414da75a7d6b272064f9a22949f0fb033446a94a769a313828243138ea9468ab4c520616d32458a937b55e223291cd503344485035292d7590391c7c4592315a96cfd5268c4d6a87))
(br 71
(br 155
(br 117
(k 6 8 0x3548293541532465624845895a5ac65ab03119829196a856cfe3aa919a1d45595455b3455b163ad1)
(k 7 11 0x3449f13ebd0ad27daa5ebc44a9195697a2f48eb458aab13e355e24d466a84a922290ad45696abd1e2548a95ab545a9ea3d55213d88ad58a9f9f9b447552475a2345322a4cd0fa4ca122acf168b153e2122b6330313f3793f5aaa5aa27c62953052acb55ea243b4991dab121290a32d58188e8fe8caac8e91d465dab16885a9f4344d2474fa345091aa7d819fd7a97))
(k 7 11 0x55af4d126303232464c54f8569aa2c4d55ac66060def12aca69d6b5548b5464f1415a28720a1aa96bad6b2712a688695e86ac0cfe35503344e2971326a9da4593120a7a9da3c4b543cfd524c57a27e8caf52f13))
(k 7 11 0x8cc8cb9344529ea66a84ab12d9a8a158e421aa66d060737132688cd264d150c9c19a95152ad345e234556870a1256824c84654a8b27c4fb5642294992c45c92b0515a4ab56064652d22c955e88caf4f50bd4ac15a2970354ed8ca54789163c4ab9faa4558b51da9aab4c52fb450e2d4a9bb48b0ed5688b8caf44d67e16b353882f4be8b8cb452f13)))))
(br 135
(br 83
(br 94
(br 106
(k 5 7 0xa091925d0309040c652eaf15192a5aeb2120818ca5d5e15a7f2a5d721)
(k 7 12 0x558c98b0912eaf0b38289ca32af095a68c112b2d90a6d2e15452c64475d6c53ca0416b4d4c4c124a119a99bd1273849111193165e8ea054a2d43c92e570a9315026f75cdc529368283b6265794b1914ac53c859c2490a956b1b18a47492a62a7a268e9fc20516c55281e6a64fc951d23a7f0eec575aac3ae0a26c1e6324da963af1))
(br 104
(k 6 7 0x254c524675ad47a92aed096bad6a474ed5691d12b31304eb62aac4b4857a8f51ea957695a12d75aac48e0a3ad238e9e58a99)
(br 129
(k 6 10 0x62c44628fa3064e759eb051ea2d4ad315d6ab15a7aa646083cad4ab5c8992adeaed2a67598a4f4eb49e0a769431d71929e75b155613e9b31572415e2a5)
(k 7 12 0xed1da7a86f2058a9903ca3b273150278a9449d095a8ad558953d532254b30a18e84dad6124ddea9f23a849eaab76893d3478a3293927446860feaf75c54f523213e79284e609f3ca6c4fc650255bb4788a11e64e1434f9e4f14dc754a1195784cacdd62ce4e972ac22e2693876c64ad84ad45aaa5ab21))))
(br 75
(br 77
(k 6 11 0x1254247d3b4409e2475728b252495e23b573031093b55a2b4ed818ad68ac4588ed1db212c62623a96a4a4968228325415122bd199cc4c60a124245396a55020ea579171d2545288b82c4de2bd)
(br 89
(k 7 13 0x15996a1266af46690b84bb448526669da1bd7b1d0b515b0b4c9632904895f1d425da4249292aaf5e84aa7c85a6ebd66a04464cd5e8ed3d4eb58a3c4755a5a97a66bc48e99a47525768b538ae44c8ed568ed47449e42ad848992c458a55ea24a790bd2b6430975890cb493a430909643cfd9a48443a54811093b4ee16b219e9c57224a991195e972810f240a549292a4c9c55ed5)
(k 7 12 0x11f2127abec8cc4c528f57d8f53ed729f0cd888ab769094941f62a669eafb3b54a029abe4b1f6aa548aa0a2ac38ae5ea2e53f24e759e5aa49ceb47c0c4c5277d8f11ab272123555e75c2cee4246ac9c7dabd138c92d47475aacf13555a33485abd1ebd12d75a3a47527668ab7a8eb21275c6458c9d1e2d4ed334589daf57d8ed0b12acee474f12ae7e7f162769c626d1)))
(br 79
(br 155
(br 89
(k 6 11 0x1732519a52c761624ca525b11628a58cd3c42cc56694a1c4c55ccec8c98a24acd2168ca94d51e2c5a79dc3554a4b46ac259a424b50ee795cc9c3ed4a4252d485193456a87)
(k 7 10 0x2d4d5334a50ba52bd45c99a1e4c17a86d23a7a99a891423ca964a19a629eb311eac1689dc49d4a354ed5c868af4d51a2c5848d1485eafb18a769aa8e99a42dea3348cb54474b185952f506d37a22c5988711eaa92065e91168b15128f))
(br 147
(k 7 10 0x1e4b55c88f24660ca476ae69e9b172172f5334a5508d55a85292a8112a8f35438936b93cc7c508f217a4a9e424d113cad51e0a5929e492ad5aa0d5294f32523a66c242929e91cf2b55cacc5a8c51a2ed949153d4ed5c9aafb)
(br 67
(k 7 10 0x22d5623cf22228f5a8f5314445d6b50ab4b58acd68c7c132cd3b4a53c878cf4b9172334b9abc44ed2956a9b1aa52951315191216ad0c9194a768f12e6234f19a354c23d5722967a185db675aacc4c4f5548f54258a1ab0914af51217abb6cefb)
(k 7 12 0xf2ed156d11423c9492e5674f1423c8b90f295a09051ea9568c7c1dad12f4494f25cd0d361e431692315724ad0457936485e22bd5648495334a5508f3250c58e9ea3159ad18f8d51aaf57d8f1354334ed50c6c629da6a9c46691e334c5409e34907940a521daa18d9e22bca51e5ab2519a6a8a1768f162ae56767))))
(br 89
(k 6 10 0x4a4b9102a52f42549990b542047d94792bc43cb554a2957a770ca1e2ad4c88110b466363ee52651212ea0a66a3a4764af152830a64549bc4c925529e4529324a89924aa53cc85aa87)
(k 7 11 0xb1354a526cfb11e8725a8e91d629da588f12ad4a0df1f0913791676c4daa7701e31554ab42ad9a7aa5532023d43154c956957684aa4efb10b2a5f689925152fb24e89bb52a77528b924e204a52acee9506d3ad2a0baab54a3dab2111e4d8d593878a94ad156890f6225568f0de608c1a99e29b2a630460d4cd53c9e2354a52243164aeb55a54eebd)))))
(br 87
(br 143
(br 94
(k 7 13 0x954790ba29ab1910118a96a32953b84ba2d1eab0ab1366f3b86f5389aa549ac048ea6b0b4bbc414a79238de12a4fd12775581a46f44a6c93c2d2f050953ba4e1dc47c9cf242d2e11e0f13490290a952a0714ad15127725d561829b25c9092197871045a2a9ea6893789709539c9d3efb)
(k 7 10 0xc52547885cc9e0b2512a9b1ea2854a1025cc9d8afb11d3552d558a5474d5788a516c529aa355366f11d14a4a974eeab828b144436c1482a95f6414f113e52bec4782eb14a5354eeab9aaa41114ab35562829abec455f678ab478821e6a957db353215a1dd9af104ab361633466cbc9f3f952fb5284652aab0cd4a95a53bc5ab21))
(br 125
(k 7 9 0x4a67e9921615b0b94a9415b3f4c96252aa40ad9499418b2f9e94d4d59a8152acc5c9ea2c5051424bbb52a2cc1fe52a15284167e9aa058a9f26a1133f82890d043c8ca1372192c2d1910b9fc168a504a0acc928b382cfc59cd636bd)
(k 6 10 0x2b5aab3212bd0b35ec4c445135ec642cd325894aa1052826daa6f142ed9fc4d5229c1dc4b9128f26e7f135e899314264ca29c44a6502a51524a8814cb544c89753825e72812ce8937af56705)))
(br 94
(k 7 11 0x48512918f1989bc8d912305024c5aa2260a788d50df235a889a3b2d5144a902f120282b552e9b20a49c90d15f64dc4866afb416363ec93c1502475191023c92ac5558349033ccd51d78a945a94112a4fcb511246a0c0d560ef3526b110791ec9f9ac0de2eb)
(br 106
(k 4 7 0xf52b52d37bec529565a92d46d277da7d21)
(k 7 10 0x18a950f582c0c3d56a4755a2b49562b442e66a8e8559e3351720d33575ad6223154d18ac1474b9246314ba18a5d8186d122c59abd60a9f1362a42560ad140dea2aca934503569233ec689d6ab62a644456a1eb1b0db27829277d91d788f5464496229abc494a9a4649ba9a5e3d460c9d3efb908f515ac50f59a87f62c8c9a90255c6413e8193860ae5eb05137628c59aa0a56bc606a5))))))))
(br 89
(br 119
(br 102
(br 106
(br 125
(k 6 10 0x16f4b8fe89c9d1b262226830f27a8dc048b8a3938508a187d1ca7c5c968ca3c96a50c9cfe25a98c3c518ff2743854cc49fa4ea121e15e7e1734993a052f15)
(br 90
(k 6 10 0x21f4108781a8421f5950c54194ad4f67621e3622c43c6e068596b51c9f0fe578694f516a583c840e32145c439271b9e83697a8992893a9493897acc8e2b01)
(k 7 9 0x45c8b22e76c1d0b1173c8ce20f0349cfe4b85c9470b24292c0c90c1e6e10e40a2c4b8329ec8157bb65aa1236121a5a16972862e28eaf25c27a8749c6c15ea1a79130b9289e99c9ea1d0727aa5a16970fe1fc9710e3dabcca47454cb525448438ff2983a85db0f)))
(br 94
(k 7 9 0x42492cc427c92a54f3411364961e50546126224af2708992a5b1757bec0af49a171ba0a124951725a0de38a3e7b1b80ad423a8f274b99889b3ec96a7491ae60242487a129b42c8ba1e85a0284bed0297)
(br 82
(k 7 11 0x23649cfe45cdc2061219c92a529ea45217692907f8ea4a9127a9292547612813c93726f29103091021fcca4dc9457849529a9a04ceed50c3c485018d90727d0147ad421f0b4090f4791726f094552713a42e6f0f3f84861e8745c3dc9d5e1355792f33a4e36fb)
(k 7 11 0x43bec46df6af26e4856b031373385aabe2e11d5c94240d549d9432923d0f0f07da173787a5c42ca1242274b93ac3e3a212929e44252585a5c83883a14de26a8584a850221d0720e52e1e85a5c15e2bc9b87d4d02455724de36a108f90ad5da9f))))
(br 94
(br 87
(k 7 12 0x2122042aa74d553d2d1b11d52c9c296812754e858a7185aa45c44a9e361846ac9cf30f22e9290f0c33b20f4b96818c8353d2c8bce636057a0a3c88a031b202d593ad48d9254b4496970f1264194b3dc6d4e46d2d8b842519a6a6a7b0ae9f0ba29e6a22479498a71253295d034193bec3550624b0f24a9abecf2233354744d9f72d08495df685c9487b550297)
(k 7 12 0x33947272ac33a0e23c4ea366a9fe4eb523a81a5e1f64464b31474495f6879255a8892065b099f86f109969f65a95c5a9f6d593a5c5a9f645c8b919539fc1bc7f8b94e2d4fb33a163613147902851564750242c8ec6e227f879112050f146fb12580ad64e4942064a2768353c64a7a32ab202b581a9421293a8df642429cf31d8790923a792122470f8ea152eb9))
(br 98
(k 7 11 0x9908157b544495a131aec74caa5045a1e3a22b5342d4d115989031d52925475aa7915e0ad43c4c8d93b094c935494a9203270813c91132c554a22a80a94b96abec24e9d5797211f092131b4cad429d161524761f1722253e7aa73f88b5c85d2b4294a98e95a2231d3fc6c988ad8991184852cf51114a40a229e95a8b8ec3d0eab)
(k 7 11 0xfb2630f16a455f620f2187d342e903558a0c861e14a40cbb212823cc056b3d12e12f0f40d421168795e4b994b525e9a8651d652a18abb44590748d420658594f1b558a709333aa479142af15676a2c3b6161da651b5169787c743ecab5882d62ab91428791b5ac24b117221c455224d9fc4a5318aa4296a5e262829bc6c90a6f0325b0f0859091396a2e9784aaddac1))))
(br 123
(br 94
(k 7 11 0x62c752d05ca7e1662c943f8af1fc9b4e85f26caf1359ba8a7f4089bcb51d0d19b87726d732587a5c23a8b6292525e9b4b89b4f8848a53362f3d27a449372522e88866d051192d3c53e6a9294f4fe5b13135908a78e88943d0b9293526a5523aa584cdcfeab2224dd01237119a88dc04578714fc465a274ab43ca72bc55a7e4ab5)
(k 7 11 0x2962e4c93745d56ad111097c2d1e27434a0d3ea568ad42b6a2a04a49e63a4d49aa3d6a23c813444e4818ec3d4a2942b6122963335047d0447dacba15a6911e999a82150f0f22629e6e7f1528f4094b1d55b1410288c961e17224aa1b44c64dc456a217292168993f4d64a24b0b11ec54d62f1d16a9284596b139a89aa4a7f8bc4556284d104452941c95a30f13e4051147ad54acd))
(br 131
(br 106
(k 7 11 0x424504de53c148989321ca5458a58b92d53bc427d4d2433d8785d82ae43f93647493c861e26496a4ea721e8ea4f418288bcb451cd242d5e26d3e53c85e2bd25a4850b788a125af18bb3493a12284f18a87196827de2cd94a32b5)
(k 7 12 0x12924d6b052c42749f14541a3c5489d3f8a2a3c9d8c942a58e82949f2c53b0f2d5ead105492a8f8292d5a8ae93253c1429e528abc54ac510f3c5a24456a3c54acd0cd3f8814d853cb4315024dd6f4ec761e4b56a2bc974aca289b4bcb429c6f25d3a2169718aa740c744b9325a8609bd4f278289f4f44fa2216a9f29e4f0514e334a73f943314629a55e4fcb5e2bd))
(br 135
(br 83
(k 7 10 0x4e962f524f0511d4e96a3d422c9d8c9273fc754ad110293952d524a58820e8f216a8ab8e93e0d347444a527c4ea0a225aa1e29f52d44fe54ca993e8ea7482ae451e7a8ebc415513378fed593af44092d4c93d5354a5e89913a9e8f1a6a94968f182af4d213a8112568a5a990932069e2167a68af6822947a8c168a3281126791024e9bcbe94aab8e86f1254e852cf4f5465062749ea14a555c5daac5)
(br 75
(k 7 11 0x125409b42ecf4969ea4751127e4a42c9f8b9115a9251524dd3185c5daacd0cd2d6222743aab63a4453e4c8f558b444982c481828409a64b474d84e9ab2545c4753ad12a2a18a89a66e6ac24fe414112819bc74354ab2e4a23089b973734994d0a7414095388c9616bd)
(br 87
(k 6 8 0x41492a2e45d020d32578b142a50b409262045494a8713953d0224af152c5d8ad5085c94ee1bcb59c842e4ab926242e42d5309314848bc75e2bd)
(k 7 11 0x12acd888b949a6d191493463b0b23285a8646482861156859299a0834e99b2568c2ece770b5668ad29488ad449616cd68a1c4e99a5e9721aa9693acd1aa4eaf64a4c8c12f478a53495a88ea94b53d44091d4e9e32568c9c498e23569e14a66d3cfe03baae62f5102528a55e8cd2829d68c96162d4f512552b463317))))
(k 7 12 0x2f56a464408f22f4d545b15562648c98aa51e2bd212d525a88d7cde3d4b53544c94a8e8ab3c5aac547840b14b108ec64f162a94d509ac2488d052d559e2bd3f885902495e2a51317896ad510b5a88ec2de2bd5791117a66cd4929eb0b22a173119e90b44427616d192892c2e82b50b52f4ad8fecd88cb49293526acd0951dcff258889aaf616f11565a8817a8a514ab568c653f17)))))
(br 94
(br 120
(k 7 12 0xee5acac8e92f476270f044535468fa9b33822e165aa0c356824d56a9b4b89b2864d6ce8b2229ad3c9a9aa62d04ef1f2224184acd51123b0b23a96a0e3e89c5c1170b254a0a6daa3149b2232b8288b1265063e9b22628c8b24e2ec596c1c4860e2871d0418f7436ac861e1ab21243358f91d12a41c37c4d8b2d4d62ea7)
(br 130
(k 6 9 0x4748ea9c2392e418ef2b0a9d1e4a42c96a4b4721697a1826ea7255387f25c54e7296a9c978a9d464b4789c3c629394d8d525c88d0cc59684a973119589342c274d5a0b147f9aa1ff39a9a9e3b07)
(br 135
(k 7 11 0x47c29d53070614197212e30a354f3d90b5416a9b315567f8ad29c419214a94f43315aa9c8952a69b4bcb43fd365291b3fd8a24c49b144ba9dab1d07f42cc50a6a955825673472a497418970fe5055277898831aa7f106c50d541aa54e2acb928e499033914e3dd56a90815c881a9a5d3725)
(k 7 11 0xd5254a70ff4a88fa2ea76aa343dd3a404a72424ae22957f84adef09103076aa6c85901628c518b019682362e7bcd5250898b9eec522e7b98b2d89884a228fa26f71119fa2647d2544def414daac23e8ba0d0796896a3438cd54e4051112e515ef250c283a2688a7244d114bcb536b5))))
(br 98
(k 7 12 0xa6a34b50ee5760f0520ef120a41de2d513a44c4d5e2954688d4744e91a8308d474c28f27211a8323e82969e31340883304a58ab20e728143c95a4a42e6af15289527241a050f12aab1354690752895cd52d4a92517c8f29c53a2c8340bc5ab170f745e3241e0a4d447cef25788a0c752545c958818bc6441cde95c1453a4a22a929ec838bbc5aa47c1de4a8ba74478a0c7cee7b9138bc7556a9)
(k 6 11 0xf54551a859531711726d074fad427c952b50b11f41d434ba2a8d90836c9440a825751a569072b48da6c85530f257050a7528b15a84aac455a95ea4ae0ac1)))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H2_R1_H4_R1.H2 :=
  fun r h108 hp hmid e1 e2 h3 h15 =>
    OMA.W315FirstRed.closed_to 116 (by decide) [121] [103] (by decide) OMA.W315FirstRed.r_bits116 OMA.W315FirstRed.b_bits116
      OMA.W315FirstRed.closed116 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e2)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e1) h3 h15
