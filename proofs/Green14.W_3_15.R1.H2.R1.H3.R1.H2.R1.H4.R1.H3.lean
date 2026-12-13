import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H2_R1_H4_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H2.R1.H4.R1.H3`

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

def rootR116 : Nat := 0x101002000000000000000000000000
def rootB116 : Nat := 0x20000000000000000000000020fe080000000000000000000000000

lemma r_bits116 : ∀ x : Fin 218, Bit rootR116 x.val → x.val = 108 ∨ x.val = 116 ∨ x.val ∈ ([97] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits116 : ∀ x : Fin 218, Bit rootB116 x.val → (108 < x.val ∧ x.val < 116) ∨ x.val = 217 ∨ x.val ∈ ([103, 121] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed116 : ClosedState 218 (rootR116, rootB116) :=
(br 127
(br 94
(br 95
(br 117
(br 79
(k 7 11 0x8d2a4a29c63a49ca92361a1c438a365a1c4a90e28d9a9d49388b38911404459c51a18d530515b3e83c8c299419110af051173538ad4418833de4e29d1a18d523c55528ea5a92ada865f1558d893d560e838591b0ce5391b4bedb210824c5452bc443c9273de965750b50c7bc9eaa4d53d24f2b78c740af298dc14e285)
(br 75
(k 7 11 0x3dc969eeb50654c8791d47ba154620c8520288a256b3514e86a4219d1f95882934b129e3a4143bad602404a32c4ea8d14521441a02b516275868519d4458c6831462d4af22eab019a89b9dc8b8ec2c8ea6a5a8f73aa0aa9109419091d65623481808d14850117c519d63ac5)
(br 81
(k 7 11 0xc53e99c1ee719a93726a8ed0e161458ea6a7554a2c1c5023dd271e3373193749e56243354342f8f738c74ea8521641cf7206859eea399ce242c3a8c58e9ac8ebdc7b91d8599e6e53862a6a710e60e32d0c58ecdd312aa3dcc7351ee1c82a6a4b535629a418b4733aae028d)
(k 7 10 0x45bdc4d5161c55e429dc40c3bcde661398ecde164342164367a390d404909019acddee671061e27523a82d5d3723af710182c1d16a9103829520533b906af0ee2376741a149c99a21b5547468ce50a8199d1aa723a26b518096710acd26a1dd53015395b2c4ad8551968a33c749a96a4d553014582359a850e28b28a86aa446eaa40461868318ae6795ad50699))))
(br 75
(br 133
(br 129
(k 5 8 0x2569a9314acbf5b0f2aa8a8c45099783ca132b518b147cdc6a8851e66a216aab9)
(br 123
(k 5 7 0x15b1730d5240a74d869353391d51cdc9a93591a5343)
(k 7 11 0x1354a51d12b338891de0241c848e88e93e799a841973312c5fa2b65ca7caa8da2d4ef0120c3c916750b53b97247b5e434b03cbc457973554dcc60af86cdcd73b94326e809d45560e83075549014dd6ad74583aac549116b9149a2bc486a3aa694583cde57331493a83acd60225f0147d3707580becee1063a9e45a98b0907da4a6e1f6b6674f94d554a68a33c9d44c4af47931534ce51d465727)))
(br 125
(k 5 8 0x4f8ea47e032d0c547d3e95c24213492e53e524ea16e03270b949d3e11f9a9b4c51d60321)
(br 149
(k 7 10 0x202628b96ad44a589b99cb42a6668b18a1f5aaaf0af6888d214755891d0fb19788c52a6036314b14d8cc0cae17c28d09a8b15262bc426a219d168d116a92123ab1667371522a49b5188d1471926d0a2e55f0ee338751dcc727107191729b6a83397c4695337152832cb015a857262632b69899ca2a5a8e9d58b21)
(k 7 11 0x354b52b651a87353f45aaa4c51ee969d46b8eb0311a549fa9091d405ee2e433d6e0622280ad42c4ce6ba3458bf40ca994193513788a42b56b90d404673aaa6668b0d5349021ee8b3a8ad99c811ae809a47b9d642101449b48d1f4869d42e469428fa409294b51d3a96c6b8ce18cbe1ae852026d1f6a22d51617ceb219995b2b67535e069b))))
(br 131
(br 87
(k 6 9 0x1f446e028d2249c8de4491e4ad014992428c939390620c388c580906938d9f76706f469120d5318d67ecad1e41b3442d3756cca449393890642e028b)
(br 81
(k 7 11 0x3ec58e1613e6b25a849bc1d4d68599e57271161170b2aa96a6cea42c8b809052d45928a78aaa969d44d8a2984a94599e573307e9d4a626ca9a28969d5055c94e4b496a0b391fa2b8cf2b15355d4737a3e42a7c55505b8921a2c74e22348111a8f0711a51a40d56031b)
(k 7 11 0x2a48f19aa71554a56a54a6c1e2715a95229c7142a7c0e241a656213c789059ca022c6aa6735d3621a7ea0b3928a752567e99c2936d82c04d7548788831c562991e20679c9c562215395ca6c8c9264163e50e169f1457eaa6368b)))
(br 68
(br 87
(k 6 8 0xb51378e906c50714dd013289ac056a20d8b3123a21693c76aa42445c74aa91f019a8995a833cac8b867b3c758b5b)
(k 7 12 0xa708b9c54e19a8f1534aeaa9b10a9f2a43450a66a9ccf1b152559ae46d3e46d4e038c9eb656c62c2e6e9f136a733c0c2ac9baba860e6a70e7010b639d6e362b6a194547468cd66f0b29c68a6ccef7222808e235d0185956067a19c49a8be9b90538c0c4d46ad0ce2f74f8819064ce02d7096a7d1d38a02f74d8d70ca8ca0a6709b1b04d1d4ee11d428cb692aeb50c72d6b90533ccc9abdd528b))
(br 145
(br 81
(k 7 10 0x15733a2e53a6f3127221572538ab4ae6f2111daba2e5384c9370333885ce51d7b9c41ee712ac999ee6946c041e47ba4f558e905a88c5257090a78dc7493bf6624ad1d4e435956958c58ecdca79080ef5585a046aa169398a554c555a360251)
(br 69
(k 6 9 0x20c3a90680d5c55d53372ae27d018dc5c2a61613985cde0610a2c53254cde666707eaa45ca6cce26f213449ba86288da714f82a66f210ceb18e8992ac9b2a4aacd602f7)
(k 7 12 0xa70517da7c49838a4d3e0908e25142a7d4e2922171db3aac9915242a6c3ea169f028d9d0a66a9ccf1b13e26dae24c38a7ca7398a711a42a7c2a2710b9a8bf4d142a6ccf030808ce6b46842a431d55868952485015aa3438a1655a153e2028ca871b49880ad42869ea7cbe3f4d133a1536f7)))
(k 7 11 0x12d0a742c244f94e5485aa6c15d0a9f2a4a733c6c4f84fa16a223cb93ac0c20c5493301a8abc202995a91d19d621724d4e2d7173034f95e8b0a98b9ae2c47eaa4ce0778594795d2c475379087719e564ae2f3351822c4a616679ba7d2b067549264fb5e065f))))))
(br 125
(br 79
(br 150
(br 58
(k 6 10 0x1831b13f2f85c92b278389560a8c8b9e293bac4682daa536225073052ac72428085747d821f44a9130962a5c4d91e4484ba0f213052abb)
(k 7 11 0x1524daee22609272ec8f80c144c8712e51a152c725c53aed12d524e20e715d8404fabb4dad420eaf25d1a0a2a32ec9f976973e838abc4fcbe41a5c338e2bb44b142ee467582f9c66213c73107579466123e972327592e46d1226c971e60ebb908a3c1c890a3a3bac3c912bb07922461a3976978885da243b97693bac308d2978080f2bb83c653156430c258295))
(br 130
(k 7 12 0x4bd2b0a7a8c8d17176958c58f935918c18cc244067a24c80a9cb611a62ca4a48c741cf456e2268cd6c645d352529aa8a4925209b29d0b819e8d19a889252c1a2d9c428c139a2e638a92154f5138c6c4a545609010e620d5e22576d12522568ac1b382558268ca4295a3351a34524826e36919b4eb15e8926b011765792ed1232a2b06a327)
(br 154
(br 141
(k 6 9 0x8308538a3c4c4e29b1552a4ee4da9c54ae41c54e5481e50aa763895578795da244492741893a54ee2a54eeb0a3c44d1106f129cb629e42a5)
(k 7 10 0x3ca9452d2c14f199786d47cfc5141de5f3f88bac4790b338af80c9c3ac8f0774a972a33c84a9013b90144cbd5e4fc6d25c53972eb08f348f2a52323c91a8933c841e4895d889235d62ecc72c6973ae564bc46cde4218a4daee462d2236baadcc433c844b96b0111e33b464e25f210854bb463309))
(k 7 10 0x10b3f88a32f11075788522488a9b5127e5f33c84214da224a5888a78c92345d0729e431b132448d14850a8c84fe22613451b092364fc215131b1d622637458884bcfc19ce32710a4c5121468b1b8c825cbb44b144da462364e8cd3612d50f25a89b16a718d87114ad11a31b8c90b12a4dad45a91b52c6642ed))))
(br 93
(br 99
(k 6 9 0x83a648ca5c237194b5aa0de31c6e6a890a744a4e2ac83162978ca543e84097d0120e98a46449c4ca0be33c8c89418852248105b96a1212b2d909d52e9b)
(br 83
(k 7 12 0x2648911b49d131912f46d8a4152d4481bd131b8cd4c46612465079692f41e4226c958d88ca0f7b9392d25b1b484979218dcd512632428d91bb290591807d214812fc852ec583840cb44b55590d943e903234d89512aa6a6a811024ac8e321b4a92229091196a0a1e449262678c98d133f)
(br 75
(k 7 10 0x224484d54b4d220d073aa549094529a4066b279588ccd67e41c76a1220e4f2b1196acfd2b0b12d445212430b20f2724e6a8c196c652a631099a89098c90caca6a1612b3590cfcbe16a7d21218e4285226a227f21424256432d3aa6c3e9121e49922290a26a2121528d184cd52d3a89692d9098c48e12969194d52d90cfcbec5)
(k 6 10 0x7108352a0ec526482883a569320d8a89030636731ac839388383a548d9114851942e7e224c116a1c51942ccf3fa386d2428942e6e202891da82b042e96a44cfe4e24f2b038a5632858b54dcfe0e8f))))
(br 128
(k 7 11 0x10941490866a3ca895266a9e362d44492ed522f0593cf423c2d64ea5519d60ea34c85271519399c49c8f468895ac252e25c896385392a0d28d47a5ca58b5908810ca732d64ea5242eb1572d642294468ca8f93a255f350c18d8c175895305463acc115295a6a8957829e4660a6c9aa243064e4da558e49c54e5f5529612a3aa6d3563c4d2e182a329a9aabc47d1a52d369749d1f2d)
(br 149
(br 99
(k 5 7 0x12108d339c48314346d565790521249e427551a5411a4297c4699d365452eb9)
(k 7 12 0x14a8514acd0a5939cc9fa4e4fc60c9cea3352733a8c9f8a9466c62a66e90a165353742c24ceb9ac248590b344c59b9114857267121a59d683a89273449526a8c96a54a0d9a2332d1379690b9ac244a84d9268fd365a76c84ea970ce18a939b92a41823e6b490973051e4450944cdc3ad1a0cf3744b149520ea22244688d9b8e28f2542128dcd51949d4a42d2e83a0d9aaf))
(k 7 11 0x3c4939cc94a5a2966a20e60cb62e4b4cd49e7ea3044d1f3f12b278c82c52b19969530958ccfe1297136c70891cc8f8d93f45dd64449a89fb364f19135939534fd358cc248b93f45ccd888b1cfe332d4b84da3297212896385a8e626b2153c6c66bac93927484f223335485539691114f194850b9fa5c3393711327b38899f8224979ac64a6853c6e6b2166abc465074a93610a890858ca42cd53b1eaa83)))))
(br 120
(br 83
(br 117
(k 6 10 0x18ad123a93849d0a9f8dcf426a96c06468b89f11b018dd3c29846d847733867909398b83bcf4d18ecdc29602404838da2254d3f132469dc3353246b463b4309f938d5469055498a13e6aa359b07)
(br 93
(k 6 10 0x7d20c9189741ca2a7aa8c8e0a2a49b6a91b107239aa6448e6a22291a5daa06d9ecfc9b12181a2691a5d8a812a63c88194c9b4090726d32a5)
(br 141
(k 6 9 0x354cd4b46ac74406a30509ed6d3e8089228735669b409f8c9fa8566c1c7e9439a83fd3cd126e3a2149aa0d9aa5)
(k 7 14 0x1034688cb3507390a566c74465ee4f452c66069f08e97e62214732024bd3e7f08d80a8e4620d4a0852fcc43dc1e58ecd0854d51a41d9e3a236024fc8c4fa94b74b13f4bc3e9074850b234f9191ee40ccea1a0f2312f139c852c8c18f0596c4e024fc7b9439fc8c7b9433dc308be368cec710aa391d9e3a9b0414fe8d27a8ea164618a8d0ce854b8830ce4ba047910333a154aab))))
(br 71
(br 131
(k 6 9 0x90a7ebb0fd9f8af93cac4853618a7ecad463f576106fd45ccc4c88b57857a5d3108e4b907297ec2c52438ce60a28e5a4b4519c4de3f4938e305295071b)
(br 75
(k 7 11 0xeb214dc2e642232bb9bc0c4645da033527f1d9bc2c5d91927e9b9091d07d8ecfe17130b93e859469323a87d20cb911b1d2b71911a62c5ec62326295d331fc62aee6e3549b19b2725a535ab19316422a32723b3128a9f83cb56a2af11d2892733bf6172b)
(k 7 11 0x1472b1039599c95c5c177034f90342d47371375d936236938839fcac22e0647617374f9b433a0220ca311d809dc9a94b4ce9b172928088d9fc732bd07270fe46c675191745ae65642c7ea3b170a322cea778989398a6726aaf0ce4ad5e6b15e206672be6b0b232859039aa2e6ea5)))
(br 77
(br 75
(k 7 10 0x4cc80c8c7bd0c4b6670711631e5a9f9ef132669186a8eb1da19338387d1d6574d101102bb9191d2ec8e9d46a8eb0199896aec96cce0e4fc5d94f4cceb2d8986aa2c8ecfc1b5aa3acb65721106808bb4049f919295ef43116a8cae6a2153f22c4a52b2f906677e820485234a6a18cf3f3de3b0b)
(k 7 14 0x1132944fe271d2270103eaee4648e061dc3b9b4a58d833c9e5642ca4c8c42e7e8b2ee0e9f23a476264643552195c74388ea429ab139888eb550515150c4fe871d3f47ea16ca0a33bc4e8a4fcbb28b136a896a72a8c4d2b829444750a4751a11b050b63569b1d1a881106852367a475012ec95a025d9c4ca5f91895a668313345893146bb96c8e0ec7))
(br 92
(k 6 11 0x45dd685a5c46cfe5191b3ac8b418a313e8363896bad3f0ce8b26a18b4d3ae2285d4442ea245a0d2f2b2028e8a928d8e23a852950520d2f13085518a3458315d69599c52a0d2e126adc144bb153f07)
(k 7 10 0x27c5595e10b0b4f9dc8c92b9a9fa2955e26a52c6c91a17370857ea0b074fa0c41c832355e1764b6022ecbf0712d808859d5372a296c0656771524ad3552a0d2e26e388a58091b41cac3a8fa2168da8caf4691b42c1d3ec5)))))
(br 130
(br 56
(br 117
(k 6 9 0x3145ca7c95a0c6285b1bc834fc1c21489234839c91b079a89834325293c1d3e59e3a20e9f236839234766ea19de02a7)
(br 96
(k 7 10 0x29c91a6c47840d568f18e9b33cac1bc42aad1e59d4f1d15e5392a20ea311b4ad1eaf46c045392731d3612afd49e561dc8f8de55a3c16b273f98e9b156a8a9e3623c8d956a70ce47eb29b81a7c29c9b6389b11a4d63e2b91d3fa7ca78d82d6b3354e606d7)
(br 131
(k 6 9 0x4ac27ca320e564db1caf13e518215269f31cafb388f35c9f1364789326c8f58ce4931b11d1532b588c78089c93941ac5fa214a916249ce6364e454a0c54c06668b)
(k 7 12 0x26c8ea9c2d536d70a72da6e95a7c6389f45a0c93845a7ca8b5e0622e831568f139a8a9ca29519aa72d78d84f91b40daf4523a2ac93abe8ad111b4f92746e724e5036bd467e891068f8674d8b913e80a6d8e10739474d125e2acce1b636103338852246d8da7eaa2348311242aae73512669389b2ad8e545438dc054e273511360e7515381dc89a8a329f2a280a6cff1b0674d88da8c0daf23))))
(br 155
(br 117
(k 5 8 0x22c5ca030708b808a958a0c3b8b141abc08d33ce51d588449fd8218219ea32314bb3c7602a7)
(br 96
(k 6 8 0x113047d4ca381c64519fc20e9f23c3ca9cd610a44a9c27cf237a3d772712b206ab47855a3e0223d3e40dae8d)
(br 131
(k 3 4 0x18a93aec2a6668b)
(br 145
(k 5 7 0x1526753a4f0117240cab538234cf036bac42ad2e19c8327d1627c33a9d76d1)
(k 7 11 0x81a2c544fa54aeca8a7a4ae4f0120640d16d111e3157623e4e2ec8b0675da9c62867538c547a5e6614a4654e670c55d8a2aa23161245c45121171152a3e075b053a7c5192747cac4d51981b5c41935465ae14d195391e29c6718a8f44aee22256952a4958a78e9ae8d14e6d5886b94e5b0fe11d3ca347f4baac4191e6ba2c2988ca9cce3152747aeda33f)))))
(br 45
(br 107
(k 6 8 0xc7046cb5834b1173f182848609fe7e23460a6d8e26d3f5dc8c949352bea8cf51991c0c8190a55860a5446a244192a40483449fd3e09f19d0b5b1824054a7f4d8a510a216a3233054f1b)
(br 131
(k 6 8 0x24e9f07920e7ebb2365d84abf54e46d334db045395e2531b4f9335db4493a6648c5395f4d9531b11ba9c9e721364ad265b01)
(br 83
(k 7 11 0x50d3924e89aec9391396c044fd1223ad14054a176d10bb96a37019191d20d1124e8dc05d6286404bb9aa32892328513e5d9e5836711b48ceb0eba1b053e1f44a912c19c833c9d232472f11197c4d7611799a2444b045da669394327b678dc8c8d927a1bae03512661829f819017593314c9fa469999d2fad8d130460c049f93f51aee2623b3f2028ebae865f)
(k 5 9 0x1270214bf338ea02a1a5c40646c722e20c99c044fcbebb4b93f1724dc8c4db058f13))))
(br 177
(br 107
(k 6 8 0x13ec72ecab10946a32971565dc8c8b89f22c978f89f2ee4695c0c6094a918991163fa7c5da9506295571b)
(k 7 12 0x182304c725e029515622d2eb90eb8d8ce6391725cc7458588b13466a8c9529731cbe831274f98e47460a468da7c4b52f013b852c6caf31c5d9169741c7c5288d2ad8220289202a5156c195a3ca29d624c8b2548da3ebe116b90bb68a7e4625ac508d428bb404d13e97c99a0217254a2e56759dd2e15e63c6c31a327e952bb3ac638fd5d9d65f23210a9cac5fa54a2d0707))
(br 34
(br 188
(k 7 12 0x176a735c6888312d80a6d8e19cd154463c04a8aed4e2324daec4dc0daf2304991a41cac9b6395e25699a0d763f53345c1c18e9b468d7099d1576a744909565454ab0449cc53ba0e47517067a1c8c83879a1c9d4eeb)
(br 65
(k 6 9 0x9b27c8d91b2ecaf22e7e8918e19d76176d78d8c72f9172311b6395e2bca727e5f5d8968c79ca670127257ac5170720e1134341d4eeb)
(k 7 11 0x12b2ed031ae3ad4e35d6a1d6a74ac26d831d0eb57c0445a06d746d7c4d9ae538d729d1213e890ee6ba5431d1a9b29d8223a4051d46a9dd74b06b3f44a9fd3e0fe9f3ac544d6464e6bb5384db5d6a1a2809014ca7c51881a6cce405d6a72362a33d81b5d1b23116404b14692375842a9d821dca735d12ab)))
(k 7 11 0x1514d54f234ac9582568afd14e5dcb43051b3991b1c29d7619ca350d36202a541cc11bc8395c9c5d8830a9558c74dc0463aeea2136c745ccc1aed1528a735e460a744cd444ce5830310683840646939bca1a0d4eeb))))))
(br 90
(br 107
(br 150
(k 7 10 0x1564d8674c4a6c1d53331121fce226c305367f30923304e644d531b116225564fc80c8d36f723e7b83fd2cf78983aa0e44a344fcfaa92029b999072663fc4c99cde569711222444cd5321fd2a22614e567f4652e1074ca0c33a25524cd232544466283a46711538d89991c0536bb)
(br 118
(k 6 8 0x1c413638c66361365184cc4479314aac48d88f26ca2112a51129726cce20c7b923339238da255321)
(br 134
(k 7 11 0x4cd0b1513ecac1ef0b4b93f26b095d8f755881a3d168913e4b916c127e7b88f81c6422e5e1fc4ca2d1e2672f202425628f4b83492946a5c9f08f3893580a6d834b2129f90b26e662549b136418fe995da0723)
(k 6 10 0x2c4c1236548225071b9ea272126697a2e89c04849ee23e07370a9449364a89526cbb8490914b33136f7212bb80c8c44d824d92144495a865f24288983134484da24c1388972ec5491152c6d0719))))
(br 71
(br 155
(k 7 13 0x13340ca5a7e25c67999354647f81aac9fa668184251260abc9710d4b54da5a7e7fa883fa5ccd12e60c25039a8a51629727e57a06c18c8a6ccd5b14a8385560a4c2c52e21266abd124b93cac43509446561b4970e288a266a2123362283cac9fa13039389722632bb12724e128090128b116a90976897202892065155193b061b0b)
(br 140
(k 6 9 0xa526ac18d8714e460a7cbb81c7c17619cde7120e370716249c97578c14a857a24c13889741cac25b1725d073a8974197713)
(k 7 10 0x2428dc042434d6aa7a1065da02973061b1f1019e890a5e1a22f3d29a6092f0da88c112a41c45012028b9c66a1830d106a6c4441c8486889889c45c67a1c66b0193cac4048bc866a25c80a52c186c4c80a3e8389090160c7d078d8589829514b3999a9392741d767123688a6b0195895c5d07202972ee272d)))
(br 77
(k 7 11 0x2268fcd6470125a26b012032d17e6220d01529010ae7123695608ada026749c486b64aa02f7919011529fa2c40456cce7191aee0e9f26640cea40d769585dccc225763ad6e420d2bb4a8bb12d83ccd2b2130b25a958691d60f2141896aed0b0695d8a33ac86262430d07785a42424a591cd4898610fa5190cb60297)
(k 6 9 0x1358097697071759820e2eb212c19583ae232d25689cd602771122372b2bdd6119588fc50e568ca16184c6534ba0c8088b335060d30b2352e0c32d1c5272371912166c2d3f07))))
(br 140
(br 65
(br 141
(k 7 10 0x31ca2aaaa735c2055e2153e5495559453b54a3071114f94e9e8b2d4d1196813e8bb2a15da2bcc735c7518e2a5ae8b9a99a892221a2cd9e90b2044283995485b36aad11ae35ecb21768d7205fa4846b91666c4422cce810e64282b94e6966b466aa5)
(br 75
(k 6 9 0xa714b84a7e9b22c428cebb1764fcb611f4b2ee43131a23443aac6c614c671628f9b9274fc8f90cac355439f90228735588a59079f9de430b)
(k 7 10 0x398cea722c53aec22cbb4d94ec70b1479ae152d75d814d5614d629526d8e5f15e27caf2a51614f235dc1c4fa4e2ac4fd0aa75d89b28a42aac66a9c2ee5b130ab2a6872b638953155e891ae2051e0734e51e8b1a2cd578d72564e67e53256675d8bb11e33cae4ea5)))
(br 75
(br 137
(k 7 9 0x6596a7e28c85315ee3dcb31d21655860a5546344ee11655c850b4788b23b3f4b448546f74d9d4859263e82a72134a54a9a7e28d539b994a988f26d464a53554d827596aec4496254855a247d23cea29d0a23c7bbb51d3f54ad7)
(k 7 14 0x2245da16356568f09b8f9ae3550723e83a6c8ea0ed78582129fc765681a3c195023151a2ed0a3dd0321646cfcea9bad97c2ec85951959dd8a2ec356070b25aa290a4b45865b35514ea5290b2ecaf6a8bb1a27562cad1e4b50323b451773523c4768a529f5af3721631656088cde16bb18a588af2c87508e695dcad1e42d434ac2cb153647cbb1ab0b83a544fccd8e8856b86a9a4629bc675d840b1606a7))
(br 85
(k 7 13 0x12a792a41453aaa49f8f789a15365389f29d8a26cc5254bf2311657895abcc729cd7398a723e0631cc528ad754896a3cc711ed729d761ee2ee7a712127698a8e94462a3b1142a244d889a2495578a32bc751033ac5c40e6e674784299cbb53829d0af711e8b2edaea51392368522e4dccf0312b33aec9c90a256675dc751e19c8ea15364754ec1)
(k 6 10 0x12b3394ea331d03136539ae14663a6c2c50aa78e8a727d8b2314e5489599a9511e89b155e8911e4d89b6b94626c23cea42a7c85936a38e92b23d5ec10a34d89f35d162be16214cd13ed55963707))))
(br 85
(br 150
(br 98
(k 6 11 0x1525d9ee53c8c7b9134ad5e5da248090653bac2269594cc20cf1d1e42f8ce4f87780a565113661469314acbb0c240c04ca1dc9b26e8fa5689a3cea97)
(br 74
(k 6 11 0xf20e73344ce2c72ec1cc790e2a3638959c57723073638809c55e14e57a22715da246ba269590148d432031335c23e668fcad1a44d2b7e936970af4fa0223e534194eeb)
(k 7 10 0x46936759541dd2e08344952c7226974d889176c105dcdd01958bb89a5d1e2a48d26e308f2972628e93110711a29119aa25ae650a94f82fa349711a0e33154a25ae1fcbb22489a3628c89a567fa59375db047e91a4d48d083494065623444c8626974787b931638cea906bccd434ae9223e0289a5d3675)))
(br 145
(br 107
(k 6 9 0x670cea910b8ea6a4d51d54bdc10a899a9364751a1139aa8a8954b1c4d52abb1723dd12424f73b890a15362255219cf723a9ac251a97)
(k 7 12 0x4fc8931c2553e6b23a4f8fd23a7ea948ea152e25da20f29f4052a1ef1d4052b629dc8d91f2ec8d63a0c234a4a14ce2148ea264d6027f7b8a8cac2fc74999ef01149404ce754b88907132a048d14319d527525422735908c1869fa4863a8563a6c4490a294a193685314a220c812544d47a890679a838b3428d461a3363a7ea16aa0859a9fa9f18abb0e29a9fa62c74f20c28199a4bcd4c52728ea151aa7))
(br 117
(k 5 7 0x1354349ac0462c7414d2a45a0c4368623f439a98a4044d64267468428d133a363aa7)
(br 96
(k 5 7 0x1dc476160cb090cb039a88510b1d2073546a3c40e6aa7)
(br 82
(k 6 10 0xf2549032232b62cf490bb42047ba2481d54651067988a423de03350ea4051218b334094b215352026898b3314e3b912f7aa88f113093dcca42c4bb14f31d)
(k 7 13 0x2ec4694545ccd0317220685a048d4784ad039a8778591d4d4d14251a8f3a88d1fc4a51d444ce84c2c9588f8e90b4d5aeb911aa74287bc046ba030b0a6424f79aa352a194849dcd14ac81a573d081194d14789fa128f3ac758a9721a2163a10b0d10b7b90b1daa90b2134327ea9a284b95e5dc24f711f039a92112b23e6b0912e25cbb9f9215781d52e5da3e127bc758a89))))))
(br 145
(br 75
(br 77
(br 144
(k 6 11 0xd51d4a5029daa85254d20f502204515284092aa33ad544a8d2409130bb898bb95a8ceb2d20e9582fb163a0ee3d1b49a98b13808ea8d)
(k 7 11 0x1fb3921a1d69e10260cb62631e0ebb21229c60a561ad72261a28d10a812f8f7458a325a99cc4b1344eb1d1275263a5548d9aa1a14e7bc4cbb96c043e92a254d2255021a48123a809454a40480b54c546840896cc692545093dd2d80a8ceb4d23a43486a6a8099486a0355348424ca5f2668b4088493545a5681cc481146b124e84c04ea2c4b92072b35d0127ea4c751b0b))
(br 83
(k 5 7 0x19b1d14a2968689c04a19521a28546b5c45d063363a0cea580bac345fa1e48125ed141d8abb)
(br 107
(k 6 8 0x11d426865b2a2bb212588531724aac4b68d12195aa40f277909214ae3a52d3340e1a0ce7bd545ca128d14a5c9966b0b)
(k 7 12 0x404bb4ad469527e80976c505cc8428d2aa1a168d2a44acbb4abf4c52fc1c7b8fd2a51627d1d21a9a94b017585cc750121a90c1c8ea03138587f42c96a1290a1675867459012c6a2b925a84aa2c5959dc1d695ae6a225a84bae860f29f2c44fcbe4d49f4acb1a8916b985853204b1079257514fc8b85ae4d17e95247414e42790538fcb49b87595c258a83))))
(br 83
(k 7 11 0x35d012873d23a80d3c97901a19dc405aa8910ad10d5288d12f868bdd0328ea2405070ced1669ac639464d49ac84ce41d012726ba03511073795b33b34961530112d80924aaa726ba03511079093568a02cd2dc6c35d1d7b871344ce2726b833c863a856386290b1d405469b0679c9434f8c54d60250c50ca6850a668b163aeb)
(k 7 13 0x80c4c518a95c90626a7ece4339472b47536c718e81913548674db5c3f496c34d25c99a0e6d135c9b8e88341c7b8c18da1a2a65ad70c281a6eca106d1182d718e9b9a83ad06d10a2608673dda23f50d474e29b4283459a99304a310b51c1d2a20e4acad945372119b016a92b03ba0f213de3a8528d8a9f)))
(br 117
(k 5 7 0x3542987f5185341814e3e8d83a545d9552edaaa725647e02419010952fc860e4755345d4ec5)
(br 149
(k 6 10 0x4aac44252ac1173114044766225582316022e6234d16243511a884469b4b2ee6a15c932ee4e5495162cdc548b2a9aa34d8b91729b6a8a6d4429a7551a6d2a20e519d58b21)
(k 7 9 0x10120cd72024188ea22656ba2c6ba0e7e91f09590c1d8abb2222026bc44a7a871d2d84065ec51ae2ab6d83a5411f01a7a3e2a56d839d6429b0c1809063a8c114dae1d432b5d1620c14d2a62c047523a8081fcf78ea8ceb214d8653f41a52a3a8409d6429b242a98b2c85119fb157713)))))))))))
(br 130
(br 104
(br 82
(br 142
(k 7 11 0x13f15e47d3726f2b4bc24234a2a0d6e20d5e0ee539377b286959cc4dca49ba5620ca7a1c252f3313d525ea41c3fb5c788e6a72dc6c3581cd1f2b9b89bd2c9b2c68495f2b0b71b4186b26d1b538732bd9727)
(br 107
(k 6 9 0x45cfc1357aa9d0a47c379352d906853c5163b48d4f441a149abc4ff1b12b47d195b4fa47c22e6f19a688522c3f9bc91a5e7a27aa6cad2905d45cdc2d2a8a14979ec8d1b03)
(br 149
(k 7 10 0x46a5c4f8fe8192757d9c8388c9f52e46a2c164673e93349d0629241997632673746adc235294b846a5c5054946ade068d8aac664eed09fabe6e32c39a0c57a864e20c4da848497d2e1fc672849707399a4e835bcf4106af1068fa22979991909517d36970ceb78182696341996670e64b8fec119641abe4f4d)
(k 7 12 0x4cc16e964d99625caf7dc9c538fe4692776c6c40e3211aa791919a6893a07239b93708d46cee45d1f1f2668dc1c8d8a1142af25e4efbb1a4423efb48e120286c64d32cce1fd824d54d0e650cf6121a42869a5d0929bac67d57bee4e20c2350a9a8378a745d06859ebd44288329cba1f72745d0729c93a2e53cf51a15b7d9968fc9ca0c1ca77696e369f))))
(br 70
(br 142
(br 141
(k 6 9 0x22c458feb11595264631d82ab1968397e3f91320d8e41e8248d07a4aa42a4c79f8c791836b1d42a7)
(k 7 11 0x459824ad8efd0719592b63c245389b20e56282f18985f2dd132267f29d2e35c8348c2dd4178c4d173f0d62a663d6d36041adcfe89283070715ba5c47936c1958c165c9c5b88993641adc918f6a70b69d4f6ab638671419f95b84ac44da9c4797e4dadc848ce4fd093aaad2e1569731c2fc9badadd1609b3089a9731c44c714dadd8333))
(br 107
(k 6 9 0x123538ab45cfc27aa79192b7e92384b1c24d1f2648fa6d6e48c4f612975889bc7d2909b1ac7ba8c8d4f0311658889558b12ae3e3f87a86d2dcfc214ce63c8d4f1b)
(br 149
(k 7 10 0xab23693a7c8da061528dc1d16bf13e46d0620e8b07b84a0d621067b30556c70a699e664667e8482f97e672c49f88f99aad093a89b2fd16971829f89b20c26cce971da8b306660893f9544b99c4db064e1964d99c4da2c3fcfc1c536c18189fcf491d2612b7)
(k 7 10 0x2068b0975f8c71fd06a912eab20e5f906b71fa848cb152fb93831e7b23305078da7c31e4618f23998539549191309938b12ac63a9e360d32342434a13270864991260a0e2154f1b4f84baac107299988326e46b712986919818c725e468da9d2355))))
(br 74
(br 126
(k 6 10 0x3046092f1f2572318e5d8c735cbb3d8bb2bd8227e60a1275212b10afa19a52f3525612b49d062dc1e3612f2db5e274105395e694891b48d3e24683cbd7645c41b1ca6a5e5719)
(k 7 12 0x13349d77411275796329097237075d9ae12b1773357c1eba7d2564cc4bc9d764cc975782ed2b54cfcc1266af15657c2420684aae3e8c92b20e4f5d2e85dc7c5dc9c49d771136d342aca94b98e579135d8bb8188925c94a33230af27df6958a6a47195dc1e4e0d72a8db3f232176a735e6b232868c82dc9ca9a0c1e36ed))
(br 98
(k 7 12 0x11d3aa5c27cba4baac3a95646c93a13374faec5b836a6b135d90646d33505098e824efb9b9374ad065d4fabc225035587d29652e7f1d4b844a0e5d09b47c95c9d035b9f44fe4e29e371d20e4bbf5769920e4b8971b54e1b436d347ea9b075789726c4f49fc74fd4ba656e9107dc9c9e9fb1b4f89b2fc8329a75958448be83a7c36a9d762bc578505497e9d52f3f03aa6eb2a0c6e3aa9)
(br 66
(k 7 10 0x9b4ca9c43536a1045c352e3fac440e1aa911b24ebb5389724f0730448c9f5da6d4241ca125cbb35d622fc91c0c91a7e4acbb83c9c41d3e2eca1538c727d071b54bb42aa5b5390729cbb08b839075dd8d424d432ca78d9173d08b09fb6c6e830713f3f5492311e5f8c74192f2b20e4baed62fd)
(br 118
(k 7 12 0x41a5c8da4e4ba7c4ad6e9135c4d9272669fc4d6e41c8db5dfabb0bf20d162dc8396e9326c8f5d9aeb112746d3e44c3da0d7619cb705f4f9bcbf0da31cf68325e56a909a389125587340c44c5160699a7e93cad6e97033a5d36227335b88310647cde4e16dfabb50883c6c7d97e41d8c358be4d8b741aec3d66a4cd3f49e9a22641d0549a2cad5275)
(k 5 6 0x2bcb7176898d72ed6ea117622e4683ac49592b9e89ec6d335263aa9)))))))
(br 99
(br 74
(br 96
(k 6 9 0x1ae8092e24542a713eaf25689a4e3f9077e9d44592e3a9226bac42e6568385cc1d3e2829cc1dae8d)
(br 131
(k 7 11 0x1010969c48090624d7655939274684ad1b3e8aabb7ea8453542469110ea9140448cb5367eae45da7215471939274b539468adce4aa88325e8b2b28abb7eac43a8f627f5b27efb46e72564aece441d054911f7ed14579414465a7ea7f4d9588faba91a27512bd1b04dd46272d80849a849f9398d8750aa9996a0d76a9)
(br 145
(k 7 11 0xa33b9367554a444d927868b996c042ea320eaa346ca78a395cb55214f2d4685193f1f29c95aedfa4b45d1d52e236713f4a9234daa114e6b9198d8910fe83298fb35c7717c7d8776b96c958776b9c4f6b1)
(k 7 10 0xfb1172b0b12edf69594c89a572f0d727ce27ac6c6b883152ab3d4559c6561632b24448963397d8404914dae424441977338f888cb53f95aa69a7b0f213733459190e32b8488cbec939528c9197a8a11aeb138cac959ae7ac4e7e1373312d8fa4efb088cfd521467550cae9a97))))
(br 92
(k 7 13 0x4d441aa42a451a096216e54c1d225052e7d0c1868379062ec839aac5fa8513954949589394ade23c433ac445a84a91e29b2f87aa9c7d888ade56a91e24283ad35229b3d89b2565f1366ba2c4dadd2e27e99a5d271fb391f64ad3324d364cd4f5d10a4ac9f244d74b92b788f12c673492564e6670d2661ee564b5397da36a983886a4c2f8d64360e9f23a9c9132672b9a95506b288d33986a6d828d)
(br 80
(br 70
(k 7 11 0xa70672dcd6236f553d6c53b5c818a7868a720d522dd331ae45a131f0a98d94633a9cbe2dc41ac44d9ae4bcd789a4c3382591d2dcf636a736c8c29c46e7a9ca3b5b35cda2929c891a8cce1a2b72b3ec41a331b54c1c898adcad1f123139a92b56c48a3a9cc4e1ac1)
(k 6 9 0x16e54c1c5b8ba4b49b27ea93aa5c548a9368839833386844cdb3f2b62a4bb8986d53c8c474da46d53077ea145b9522a30d2a4a24f54924e24f5199c3427d0a48906a98390d0ea2eaa52ed5))
(br 83
(k 6 10 0x122ed2c4938da0f5a89b552d50d719c9a8db1b5885dd451b2a28dc1c379073f5491b4e49aa7299bd582852369389109fd3d1378c755224441cfb3927e1494f5192dc8ecf1d11991b5d628d)
(k 7 11 0x10a3e92324c426468da0d1ab10da3c43c4f59fa14a88fa244a89c4eaed13f4190d15b44de31d3291d434ea3c49711b3fab68336b55522664fa3a24436a1b1d8990d27c4a52222735aca132b35c2deb61235d89a1b3938a35829b)))))
(br 84
(br 159
(br 83
(k 7 11 0x1f4228a2851d68d885509744490a2146d419422466d09f8ca46ed11250976e2bb0b8a45da5887a9bca14282e9bcb14a8850851ed425d1227a9b5aa0a3410b73baa29105b759465791b33a84488fab146ce409ebd63675bc4a14298a0de5d2dc99d049e8f536bc475837bac7b2ea85aa5043ae6e7aac43aece112eb5bbc4579462831975a851b1d)
(br 77
(k 6 9 0x3fc6c8dc9c91a362ae86959f6ad99c5dc1c53d4344cfe44d27ad91356c89a9f338e8511d43a85178962f50b55893320f5b3a9c65697)
(br 65
(k 6 10 0xb725c5b92f392ec5792e58d393f976fb07757896bec574cd2e3ecbb339332ed6f37067578b14b83f964b15bcac8d9d635ab615f2b9997707)
(k 7 9 0x4dc9f11a50adc1bd5e1bca14fc1c0bb89a8c8d50850c4cfb474518758387d1c5721d5432b4b8bb2360de7d2357222c8550c1d3e5f1d67d91b0fefb4f84abec7eaa225edf139c84b93350c4e3a1333acdc579164dd133584b9bc8599a841fd1a0fe21a353e10c7f4bae45884ccea9748a565677))))
(br 149
(br 87
(k 6 9 0x7b0ee41996a51061dc6f20d2b07196234ee5f9390fb4541bac9b906808eb106a5658a525c65bac41c1d2a8b0a541adc2251a4a82eb548d2560e2546b2edd6a1)
(br 91
(k 6 9 0x93a8ceb2ec998a132cbf818592c4bb196a51962357e29506fdb199c4cd4b1d66b469061f458a343e91aeb65876ccc99bf57e8b08b20e5fa8c5fa5e8a28c8b292a0a5d137689732cfe3b5772d)
(br 75
(k 7 11 0x2347d2842fa6e3b4e2752264984da94a2bf4bf030832e54b63202888f1504a09e25f524418b14a8e3270e2fd20299c4cea3541475941cea95282ed50cb47e94d0fa3a92a0712cafcf76b080a234d4ad0e663f56b1ec678185f9edd61f48685da695996a54ed3f4a2bae0e8b)
(k 6 8 0x33aec5dc8ceb22e19727338cb20cf58da94509d63b47e9bc838d83bae439a0c338855da864f070a6c9cce8d8eb41d161dc4b69b2711707b592748c58d46525415163645c1dfabf))))
(br 129
(k 7 11 0x25c3ad164b9fabf0bf9b94e2147d6589b246cb33865c8d371da2e94a7ec7d1627afd2963606746eb6bf1164f4eb319fa4454acbb1a7c3b48d27c4647ec8eb66746d4e4651748c4dd1aeb46c9386716e8b91a375b5f85756c2475b45adc7f0da3e9fa2851a52a7c468c67e8b15299d963f62739042a84174fa224f5429bd4ebb)
(br 139
(k 7 11 0x4b44b60e6b1724a92d7d9dc4492d83a32831497eafc4646595f3d93852cf63627b1b7e9273f441dfb2db1a7c75844d3465bac46d334ac1cc632d077e907898cb15e91196b152ce493a2622c4b97eab12e2fd175b998adc1e3641ca711b9eb2dd71d24e41cbf9985fccc972668da248dc1cc620f33898a0a7a2bd972715f3346d4b01)
(br 134
(k 7 11 0x2032344c3d54e83aec17e65d8c5f9975127aa8c0426e83d454ebb91c9c256a24195e5457e12e53d6c57c4e728e8a72fc26646a316e8b2bc234c622e2697809072dc35495a8942a75dccc16280c766e2fe6622d335445fc04bb918bf154539965fc0453aee4eeb)
(k 7 10 0x46e3e831274bbec62afc8d91b759237e89393d8dc454a9f1fa296363b632266b729c5cade4b4fd389ea9789ce4939d649cadcce3e0a8c9e7a32c9ba6c8d1f5292d89c047d936224899ac835796e1b4ed1754ebb))))))
(br 129
(br 107
(br 74
(k 6 11 0x26f112c44fcc1065d463e88d34da2d4b13061b352568fa362a31f3e93f3061a9b246284b11635da48a1212b111b9aa7235852cd63e49b04da8d0ee9ca560a525d4214b511375960cd63efd)
(br 54
(k 7 12 0x13d509fa8511f4d85b8cf2346c60c7c898c119e469327e46ccea75096d13653a44a4a7b0958a342bab6cfe52246afd6e7226c9f8794fe46b79e826cd36d14260d6456e7b099aad4284b122ef146e92284652347ac6c4f9971f48ea246d179c94944c2d9ea9ba36524ad37888a70b732c4d91a7ba89518f865d45398b8bb29e36a107b19ccb0f63fade468b89b8dac48da569bc467aa5)
(br 69
(k 7 9 0x1fa5c982850a126d828d16e2e888add193e91a44494b061a0d29922260c345097460a366ab522e45d1916f1f12250a233d2e94b26c88add193e8509e3351e2489434946850c7c8f91fa5913378bc8da32899358f96dfaa5)
(k 7 10 0x5089758a141829350849c8c97305628d1322dc7d0f660c354647d2e32d36b50b78f8b915cb244c5091a4b8b6b908523582cb9a8468b71746c2ec7c2dc2691b519ec8e92a51234292e5c88d1fc9b25d6a21435a3e8d608a31fc11aa30eeb7a596c9b111524f223582cb1ea2928d26afd2dc6d4a9f))))
(br 79
(br 143
(k 7 11 0x848cb45a841365da458a22cbb50d4422c53aed422ed8a891560e32b5fa5c2dc8d2ca9232cda23c951762dcb6a7489172540a3515c67a5465226c8da09b44696e4dd2542a525215665c5c768b7369fa1b51b599a82256e6d23682c1)
(br 149
(k 7 14 0xe2bf12e9184699d4a6098a254c156d5d1830d8ccdc3c4c19a8fda0a9a5544cd6c32cda4aac2256c74113d84a1b592c6479974d50c9c075ae522659368d284bf3389b23c5cafd1632c9b14b1917232c9b52c44f226e38a342346d88cf4ed848b52948d2b69b9b582b7)
(br 155
(k 7 10 0x4648ccfcc10a31fd4a609ac8b0d63054eab29a6084490a67247592468c9f54ebb1190fabb5b82256e8b5f83164e8caec94a328b47d6c284c5ad951172f1116a191911116a15292945c3cc9d1923582cb)
(k 7 10 0x48c8c85b8b909435199385291ab79191904896d4a50cf636157174bc33c8c9ea731ba7a9c91927758a8c8d1ba79270d645c8c44c6eb6bf05094ea58d850a95398b8ad96c2850abf938710b99ebc45391745a864624f0d14a46c6582cb))))
(br 93
(k 7 10 0x1423f582953143052a5fdea4bc6d2669faaef58983ea546d8fa6c24d420fb130892f897899b536b701f63ef54b84347d5aa24c19b825e262666eb514d8fa269b93727f137aa84da0daa110d465d660cdc4666e1627f7aa5d2a8f18a1e46f09b3d6a29752852c9cb727afd508ab1e4c11ea8ca852aa7)
(br 72
(br 83
(k 6 11 0x1daa51519aa9286a34529d69511eb5a5e1ac46bad4226c1dc6746bad6e8d9b452875a935146d1a24e469faa108d50859e2f3d44d4b513051b3687587f1554b510dec12852b39)
(k 7 12 0xf71316218cfd1c5432b0ea50a6c24749213370ed388ed4ce6ea10c13ad42b995a2612e7147d134dadc47d42558a523f4906f25ceb45d4a55a569a2e45092b47d2eb72ace245d1912e528db2b2ac55d342addac114a1acda2c4a545d6c2563249d1986bae6e8f2128d9d65242dd3799bacd5458a126e26ac4dabf))
(br 149
(br 91
(k 7 10 0x11284a8c7f1364454a79126294fe670b549826d1a6799b044989b23c9327909398a53f87917e670e3094b89314a8f0ce9b609b46588d4d8b15f8c122638982b517e26cb946ac44d93725d1e3f4b144596a52c8b91c4c1097a5a8a7eac4ea8b)
(k 7 13 0x8b1d67f1566716252956590da4a8758793069ab52389512a7137c9c2b69fad5121165929aad99d4a16250c6458c35d64652721a3691a6760cdc4dd4626c49ac433a84da046cd51933cdd16bf1355c942136939faa136935464fd45878ae4a53044d80ba715a96252a3e6a23e322e5fa8b2c89b0718984cd630d9b8fda49dc529271ea9b3f542589b43f58258a54ea97))
(k 7 11 0x12a56e1b1926c7e8c126c9ba2d6e0feadcfc8b3052f1322e4364e56cc19b87f22d6ecb16a46d464b8b13690d2e486ac516bf053a5d1a11aa742846c8c975889726653a15422328da9c509573732c469fb13528ed2268d6091926c5c8a12c6b6bf1622354252b2c8691a295fb1345829e7aa9c9b78982a51962dd4e25d7eb11134b96e56d7e1fa8553a84da67))))))
(br 134
(br 117
(br 74
(k 7 10 0x27ca3097a1946af0972be5683127329013b8910ae3aaee3227222d2f3518257c6460c9e568f26e938a13065645d5e2bc3bb053ecb08d2864e4069e27d013b91215ca1abe32a713e2c52e4cc4fcb42bd426096339468949773f2b7398c850a9d2d1764fd444fb064f07)
(k 7 12 0x2ac29e321ac4fcbace4cea74295ea10d64995657b0441d72659335fa2c33916579394292b1168341d7223c4e62e93b2c5cc1d829f09f2eea25c49988d96c457249c93dc44748353c648b2b68ca7d42d51062dce642838d152e2b68f2fc9bb2c839c88f11eb717f37808c1126a1049a0e22608b724d432b051533359588d2de46127513064f013b8ad9730727e56e4e24e6f20c7195a3c95a4693afd3eb5))
(br 153
(br 69
(k 7 11 0x7aa3cbf0a12e5064797e9716a4dc5a9dd07578b510ab10695a962591d41a4755a8851d562834b9c4838f541c16467404ee83ae52e48c9741d7e8d0832e57e17614602b511ab911d4692a3d4eab14ba6c12eb9469aa0e241ce4bb07d4dc056ab7)
(k 7 11 0x5094ec10ed3e90a30460ce460c056aa30c1428a11d56a156850eab538895a02b50ea545dab116280aa2ab3051a2a23aac417e5680ad446b0536970834056a3052b142ab46abc83982519075d850a8c41d42bb5393f20e4dcb45396246b052e25c89176c12725dc1d5e95))
(br 147
(k 7 10 0x51a7d1ac10a751901a5860a9d014d8a36589b1770718280976a74a833d6cada6c2860ebb17251b2c4d996c14fc8c41d423f850c1d462c4a14b8d52d480a855e0b946adc5ca02a16088392eb52e458c83aecce2355ea116a2e51d46b053e41c519773f0accb5429720e41d4d25d42af13e5d95e2bcbb50b052b2b)
(k 7 11 0x47cac5b83fad48d27c956b9012a2d74b89f35c58a544f89b4888b1b5ae8d60d2c22e7225cb7c4dae27c8b2bcb7095b29fc578fe1c52e35d1a5bdbe573f0a5a6c91a96b75a9aa15191a567f12e83a6d2abb))))
(br 79
(br 154
(br 117
(k 6 10 0x4b42eb044acee5c9434192716e56ce32b478ada02995fad4254cb9584194e7f1a495c44958ee6da682da9c5c99653c45019ea94609f64ad721c4fb478939a41a44960a9478ae5965f85b2e54e8d)
(br 141
(k 7 11 0x1ae53d0cfb0a750bd42d4852ed4214e6bcf5e22ec3c4719ead453976a136c8c7691a12d3f95f4b17f273c4bb62a246b9ea215427888316c6b91e53a442149a2e8572eca735cdaa19e8a11428f8a19e96dfaa512a47d2b0ee4da3e1be56957e92b23e7729dda2bd1ac1)
(br 145
(k 7 11 0x4dc1567735e96970c1768b9234b52a280b143062e4b87f6ba565a32dfa32de2a30679b97e4d8c126ea3658a5146c518b6116b510cea125b017dc9c315f6404c519c1748952add4e2149955cab99c3aadd36bb)
(k 7 11 0x14a23582af11a4dd4a628fd4a897295066587e9e2a511ac114aaf15622f432dd066ba5e96142b725d763145f9462c6bf5ba5c2de2223d012867a3c452ec6a17e8a13c45bc469aa512a2359611a5da3ccb36b064f2b014e3ebb4b84bc4612465179f828cbb62a245f884974849d58a5c8ad9c542972c22354280a964efb))))
(br 139
(br 117
(k 5 8 0x83ce53d0cb2d4b92867b2719683927165091974b95adc938a756e7e9e88314aa732e724e52b19)
(br 141
(k 6 11 0xa756d3d23a9682bad67a7107d9aeb5369126093d529fc5a8a0c752d0a75094b3d3692341ca0a969220f2d4aa349e92aa492d4f4dac525648d072967afd)
(k 7 12 0x4e646cb0c53f44ace656af08eabe6e9e88d4753d959e248c4692ac1968cb0b6a512ac107195a5dfb4b1ae1fdf73f13dad91d4b53d2b74d95923294c12bd9616a6094a23d2a2cd342552e5288d608af294c136d04aea9b394b45a848cfd8a508a152cf5f727)))
(br 147
(br 74
(k 6 9 0x60d1411a37b065b5906d60a0f411221fcaf8886d60d3460a5aa2ab2306821c4913069a7525a1d683cb6b21fac125d07a08608cb579764bc7e9aa1)
(br 54
(k 6 11 0x47cdc27b595356a711113c54a29a495aa0c5a94a5f98b0107952b2c8e8cba69d44dcbf4888332e82536224dd82b7109474c13b6b2a08579831fa6852cf4a0d344dd0152c76e2a1)
(k 7 11 0xc50fab5282a507d6a941628289f56a20c7952adc177073ac5ab06b2a68839d660d64889834d5b8b514d16f3d48ae4579765a90aa10835abac62a248eb06e2451824dd4a4e54528a75a98cb2e537a085a96e6716a32d4a793069a59)))
(br 126
(k 6 8 0x670a55c9fc3052a65abc176a15288d60adc28d1b5288e8da8d25582d715e9f8bf24cf12ee37070e297)
(k 7 11 0x84abd3f08eb04ff1b025506b93fbac9f871758bf24d1f8dc1c468e29f86094b1f1827f8db5c5c92a8f8953f94b47c4ac24eb38a5c5356a444910e2b5304b2294ebae8eb2baaf4dc41a5d2b190ae92b079692d5d89ea95078d88386d2552f2d3ab148f9119f94147523444c1a58c12d4a4a84c55d86092f4b17238a465766e4192f3f2ee1227247696a11424ba944797eb507f1aeba1c4cb36a35d6b7)))))
(br 74
(br 139
(br 107
(k 5 7 0x9194a60a345292b60bf47e91a558586df2d45cfc46a5a41dfb1b)
(br 128
(k 5 9 0x10729c95a0e97139478ee44a0eaf14e4acc141d2e41d5f5d46d27)
(br 156
(k 7 10 0x3f56260a5c509562c4a54b9d45788b25a7ea5c35abd4225a7f024a950757a3483bf562830aba89134dd079996f4cd2e534710d68398d5e2aca1538a504b94c8f1ee5ab13f94315e4bc4c5292e57cac95c1dfa91)
(k 7 12 0x12746c9abac83ccc3ad0730a4eaf2329a92723f354ce9a47ca8bed0796a5c062cb49e3fd3460a9afda593310922d06ebae860cd5411424cd834d938a129a23d5d535d63f60e835789aa128b11130462e06674d292a6bf45096248883d64ab20eb13acb52f2b))))
(br 107
(k 6 10 0x27eed060d2c60c7c839836f5191f4b8a326d772d20e14a589b50776c6c5592e5289fa2ca325ca692ebb508a325c4baed82fd)
(br 75
(k 6 10 0x25b1125b012c47ea32c108d9b88f2669b2c89b294b1419195d9fa8b2329388cc2484c9dda1c48fc9e5a7ea849fa4e608a17682b33341d82a3212ab07b1c6de1c60eb1968c1109589c5fa75)
(k 7 10 0x3fcfceb133609199f88b27f4d4b5d7371d65d98a1628b272a3106bb7ec1c3ad621fc915285aac5761fac1294b13a94d182a69cc23582a31da7ea9abb50c9c535123f54d5292d3f49160888c04837594d2333f304aebae6e29a890917ea9aa5176c118223f4d52a864e16283282389415665a20e9a5654d50c9cc50de284b141bf60eaf))))
(br 107
(k 5 7 0x893049a96e469faa511a5a94b3f08d5082867b355a9390b67acd54b1b)
(k 7 12 0x468d6914048ca0c1fb2b33a023f51941a5c9a89ca03351651a7e88d0d64e506a55bae420d5ecb2720ba2c8dab51d620cc199a956e2561067d9cbae321094c8ea80ad44292e80a940e284a5d6a2033d529741dd3d5a8651dd3d529b66a2c420e6605ca0e5683cce9aa57ea3c7eaae0fda0a7a9ad6e36244809235b0e22d51a2e5fa6912346aae66bf)))))))))
(br 85
(br 102
(br 82
(br 104
(k 6 9 0x33c648b2064ddd67f095a3cce216998fe7718a3fcdd06af07519cee22f2b4cceb47a5c4191d1a42ca34ce2348dc7481a7e8dc6522a7)
(k 7 13 0x8ca3c4d4fd25689c651e284808598e941234a1256f19a9137ea3c5787b99d2e0cf413c51ec540c5c26aa693d46523172562432b256f14dd19a399d1e53c0c4ba2e45cca12e8120d013b85362ea322c404eeaf20288a4297958a1106918ca543b95e20c950578cf2b3ba5d8a25596a9))
(br 117
(br 83
(k 6 8 0x1c66a62a648d143429214d51a9f02acd53223a8c99c5546819c793bc7419ca09e63a8d62b444c91a95)
(k 7 10 0xc53443147568c7501050d332d4aa7c4fa0c4452a4452168bec4e62e27d1d4041fe723163b1723a6892d8688ca2e42978f89ac3446c643167a458c53b810d8a8d68c766e8f04766ed11a30b13e245a347338990854c93442e428ea1a23335232a1a6f1d549d447532c53b88caa426e7720d3254c35eebf))
(br 75
(k 7 11 0x2664cd32750fb5488d242fb68880bec1c6929b94d80caceec50815d8ea25610238cae7e753b862a048d3b4848a3909094867e750c5408c6bb7da5422ed16284a91a3ab44808c58ec5e3e29696c3499c5c3f84ac85773f8984ac5c90a32d17d89905d1fa754ca2c3d66a7e93362a0424286a64ea0e2c546b4452d334251a88859176811a475a688d232ed4467e9595a3c6381232ccfd8a8d688ed2352aa7)
(br 145
(k 7 12 0x4186765a7c1494cd1a731024fa8c99a2e2e21703338404f7171018ba2c9f26aa97bafc3f5325491a10a831024697d423ec2ee262edf65f4ab1c4889a98abb0419566a42b1c3f87f62a7d3219c7f0ced131d1a176992352aa7)
(k 7 10 0x4e51d2451f17089d1d5e771030e2a965bdc468917d83a9dc90a32fb4ab1c3451a31d1d1a2bb4c92aa709fc5cc77d91932e0615e7b8754062ebf11a4aa9e660afa39dc57862afcaf99c5c44441977194ab1e574d)))))
(br 118
(br 82
(k 7 10 0x5db5c849fa9708da571947820e37196b86b8ea972ec8591b6f4ac842446b89b35e57418e92b8c895077338830ce778d85f25546d790aa419d36292511644ad13a39219b99d1e0ce4a9dc608b2488ce8f0ce19cea9b4b8fd53c0c8d90314e6bc6e521066ba2425dae7d9d4144ce25cb28d908af1d44ba345789b4b9af330ee6b94f1b8e8af07f2bc679c8e654c6e32d1)
(br 90
(k 7 10 0x7511219c83468973ac344ad2e44c9090b81cdc9b9334bcad1e8b12e2bcf741838a5d76951390b933cad2ea92624b88186785a3c7ba6d829f08917e6612f354f895a7f195493f177233dc48ce258cce1a27c8b1e445a241dca3388c29512e27f1b226a344aa642d7)
(br 74
(k 7 11 0x29c84b1c5d9463d552d7176518d7458f21c463984797e863ac65b310bb24491a368cb4496a32a96391346c8d8bb89cb4968c7a1c8dae7b1194b4af25ad754a241d47e99498a36463d52123e95c26828c9293f52124709b791f0bb819fb1325709ac9195492b46495c4e5a97)
(br 58
(k 7 12 0x1dcd135c9f0d7689ec518e64845fcd6068906b9772386819d3e22d7f2381ae4136c724286b5e8a292d77a84699ca32e431d3641d14338a36bbd4be3dc48d36c73d85fbdc7b91d4b63644c9f97d46d72da8688d5063a96b1d1219c44d46890f74b4f633a6d2ea909a9fa0ee33cd66e8f818fb26ab92564de168d833cde068f23619e06cb4f88f13340d1e672067723a89a5da23ed8ec1)
(br 66
(k 7 11 0x11a8ccfe1a7722c23286a3b2353b1c1ae40cce7bafc9b91835e42510a34144aa419dae538a735cf609f7ba7e631ee46d3f6baa512a11333dcee08d2865677819160ee91cd4848a1c8e1a48d373ee43750bb26f034794e4d943492864591b26ef750c753e1c491a9d8ec1)
(k 7 11 0xf735c9712e7722c304ce48c0c60b1c989228eb442a572988a11aeb93d85195ea1448af0f74d99632e6e9f136c7608339230331cd10c7958af31d22c1328b9344a91a28918e40d722fcd754c8c6888199cee26d8ec12acd454899a5681a423d4b52e3450398881a2c97206b12843dcf6272d1338d16baa646f5))))))
(br 126
(br 82
(k 7 13 0x48a5c8db5c47c4cd4b7ac4d1e266f16b8a1272b920c58ca4bd6564ce268f15ecb06722933a69eaa71e2458b923d46d740875146d7232914ac5c8999644d1f464918b895b2d133c5193389547c19e73134b8a120491232bb53c0c26d2e1065119691196818c8b926de226ccba08cb20c8ca26173358dbc40cb3f89a324ce2e22e5620c958dd05aea9)
(br 70
(br 96
(k 5 8 0x32da35510d27d1e5c9031ee9f23ac74d9031dc9f6589f226c725da335)
(br 75
(k 6 10 0x811029b1eaa72a447d1326c8f2aa713a9237ab448689135cca21a818439599c9f7aae417c8f5888f6891f4f9ae95)
(k 7 11 0x9514e3391647d1346c6763b443d4ce2558e23a8dbd452cf118637356baa4688673d4339d5522868fd5c8fc5d3e23a815388fa8489a3ed129c8f93e41a558e13f0d13e32cee2ae6745cf75faa446dea2aebf45b44555a2c728c8c578af1965f99e8e08b99a3657afe2e206689fd4e204a12550d0835faa5ee23e9526c68a9c54a0d8e4349531c1ce3663b45ae7b)))
(k 7 11 0xbf1172ae673dd7ea911d4f8834758ea106ba85024598e2367bafd527b07aa2e261dcc7538b120572970d14b532256c75881631f2ed062eca19472b4cb1e460ee41976c7282d73d848da28123244d7626c8f3aac52e950974087b8be9f1ee9b1369707ba7e4645d2b3452e818e85db4503176399ee7b0a78189f8b8bb68c8c4f90217d5268a5d32c5)))
(br 98
(br 142
(br 104
(k 6 10 0x3ba2e1cd4e2fd531b046d2e6e2ba8d53952eb0266759dcbb374488952abc14d449d7374796753aec4fd32528aecccaecfc2fc251a0ef210f345136479373bcfc23451666779bc24ea97)
(k 7 11 0x96c6c47bac52abc23dd6851334fcbe3aa5a9711b4697628c7ba14bb9192b4b91b32c3aa8c9585d9b89fa2f4b65abc283178d9377ba14bb25d129f0892ee5a225231132d8d844cb51b0eeeb5f80ef3f6587752a255e4b4529337d091a7d024c89b2254b670ee4d93e45d215f9d5ee1133f25a4b6567726d2ea9))
(br 150
(k 6 10 0x46abc9708d202eb578810fb8ba56754b89729d769507f22ea33dcbb91816c6146abc234c278a8cbb4492b0755d85f9fbed2e9f2221173de469f2fc1d52b404ee2fa5d32a9)
(br 70
(k 7 10 0x5f8cf032564bb448c8d18884bae6424ad2127e68c46129f22e27c818189f9089768bd446e5625caf3de024dccb12f2b818970759855e8312f2b15e575213dd094bc052a3ac8490995a5da214333a8c659461853f57a242133f7da5d3f35)
(k 6 10 0x24245d117892b1529f8c92b1d6771524f92b115acd446da214a4bd46561414c94b210a768c457646423741908b525690d06129905c9dc5f4b91b2127ba3741464f144c453f3d))))
(br 122
(br 70
(br 145
(k 7 12 0x8ec846b8a723e539af2d4bd2c22e3a0cf176bccc475520b3c755267688d10ef354fa2e27c7f53852aa42a66b17345af1b0a73389b9591b1726722c33a853f0312140e7217ea98e9214d4484a2a14f852aa5aef7)
(br 82
(k 6 11 0x4cc86972bc689372368ca9ccb143138191b2074d9599c29e364ad21266909e317579177ba0c10aa6a062e484f1549a31d068c7517999ee09a53bc636d7)
(k 7 12 0xf445c4ab1e5ab1099b44ce476361465aa91338ba06b509563a06254d75a865c755240c54c6da24b431e574b3dc8688e8c795d2ca93c62f3325703a69ec28c3b98e4fabd420f681344579ee3d851346631d0a13c4aa45d2b96d35525aa24549a215268c750d2670322ef726aa0a3b211e88f35cb942899c5c4fc0d0d136a0c856a1529aa431d35c58e2efb44c8e8a9b488bccd1fa6cae5a97)))
(br 82
(k 6 11 0x42c3fc5c7ba07191520ce7f26ca98183ee372b152d78bcf41333de8281286f11ee50de28d9fc459ef198b8af182859373307778c6da207bb2ca33124721236d113626219e86836bbc5531d)
(k 7 10 0x26491ac44b89aa530314294cce4613ef74cd830d09b639213c5521eeb14b899152b19888b27c46cee6b9497baa6464cc47a0447a2c8da7c4db1d831d045c8e1a48c97204992568b8bb91ac65a9505d98a5a90a1a15220cd78bcb4608d791c3562b5)))
(br 90
(br 134
(k 7 12 0x35ccb12eb924695c24e23ae0213e696084b9d63acf75c9c425cd225d73210ee2e53ec194a3412e25daf330976bbdceb0bb8fa562ee4709a883dd366b99654d36422134b213233ae0299095d3696968448d74bcd54d3ae8a20c75a7c85a7e99b5cd235c4f9ae690f7a5a5b5906bccd2e75ae51b110974d8851d675212609dd1e11747bac5da5d2a0bb25d2a54cfc4ac8daeb1)
(k 7 10 0x9aa728f20c9ab5c25e5625c5d2ed1e6bc8488a2e23cb926e421d68f26c46ae66a9f06125cbb2e89f35cbb4c86b9764bcad621843b9ef011d69f12b46e3e999eed713e23f2b6ba5d1a9513e11ab926d2e0be4bc84b102eccd2e4191311106404b1144ee4051144a35aea9))
(br 134
(k 7 11 0xc729cd753420e7f1908d88a24235721949b4644691350d2b0ea9b96a333f58a5c5d8bb538a90a92faedae05f54a64958d754a342a435e128d3dac58e1728d0bb8491f2ee5a1dc9b99ac52f2302e6024fc7cee12f191298591a2ee33374788d4654eeb)
(br 104
(k 7 10 0x8b29caf13697039cdd5e35d52152d74592f1115e4b83d50cfe4d94154a333d10b5792e548fe26e89a5cea112af22c44aa4449fcba1fcaf0c13aa5c2663c636a96ba2c9a770eb1d67f5385766678a2dae1fc339342ca9d2e8d)
(br 84
(k 7 11 0x8311a774ac3ba5c2273f7ba6c8c8ee1dd12cb266484468831dc89a088978ccd165052112e3b89b33bc67e1dc53c449375b908ab9de17411124d9473bbc6364f49b2247727aa093144de3211133b93744d2333cfdeed7)
(k 7 13 0x1dc7895785a3c4ae16d70a1974a1a56f10891fcbb419a878b5d1a23e320cb1468f29c7b710cb23ca71ed7d37256f10a7a09e2a19fcb2844d954d7899ba0816d21cd89c453c66a48499a574d09e9c92e212565126675cdc8991228656f1afa34a5a7e849ee20ca775c650317))))))))))
(br 139
(br 90
(br 134
(br 117
(k 6 9 0x2529708ca84ea254b9959dc9c84a91b3957b2c0ea714b8934ce6e234d512ab19ca3c95a6e838b12355e11a951631947a0c2e6564192d8394b20d1e9f)
(k 7 12 0x123246404d799a2c459013d88b2dc579ed0620d0148d7e47847cd53940626226a322daf4b0b0d65110c19ac269641cc1111305ae4797e8b11e5f85bc1d06af08d889aa1c66a2e69a9799823ce2970b147b044797e3395e60d364f2b0c157a7e14b579b52315ec1939eecb))
(br 150
(k 7 12 0x26a974e43faa418335959527512e9c87f5485d065a0eaf23cc28d11e9911e2a52e2571b3fac52a8329618a54c1e364642dd19b1c1dd630441bac49cda9a9074a9e420dd6222eb4a9828f958a8a42464ea60ca4418fe4aa64d526a1b58a8c8eb41c974a8ff117da7c2643fa35464ac9ac6d3e1834b071144c146ccd164accb08d1d6668b46d52d7)
(br 122
(k 6 9 0x1334ac81a369f26681a36d70cb4a83dd034fd354a58c644f865a95af2102c92a66ccd1b9592b0f19fbec50e46242a89e28d7dc6d3e2074d08b81cf44f8da40d1b4aa35af29)
(k 7 11 0x20e5fa7c0eb479653e32d53191064c547ad997210ca6284f8eac509f889769a20d2b17f011d64c57e5ca7c3b888a132b4052a46c4bcac8dbed3ec5468bf23cb6a324ace43894b3ac9a6292b2b12a9b92b1d7194dd1e5fa7d9b35093caca5a471b236fb4f92b0995089ba34995f8adc8481cdd1e9f11e32c8f52c059a4e425d532b1f61c5d63ed4b4de2252d1b90a7c33490a5eb623cfe1c47f4fc05ab3d))))
(br 106
(br 95
(k 7 10 0x1012455e51b141ec63116b751ae422c868cb8e88d4c6026351866a041e24bcd4e24051a8b57a64818af25c48d464b52e7507a5c8a32a92766c050226b0124516a10a65b891d2d46112a32b6979391d11b3d1e63656c9891227a46d6cf31b7b82251a2259b3512e91cf4ad91665d36069f)
(br 125
(k 7 11 0xeb3c475a364fc3c54b398c8a314b2780a3453a32cd18e12b394fc408794fa96334d1274f853c6e222951b80cf49aa628dbd44b8973d47a9fd3e18e8327c6292a91539130c70ee2fa5e8e107195389120d3914f473fcfd532d)
(br 120
(k 7 10 0x25ca3122af12b4baa4296569f0a3c6521a688d3366a16e3b98f4d052da657358e92b1525b98f0715e5bc4e5aa11421ec22d2f2b11dadbad5e1ad4b12e57cac4de6a8ebaca6a3a2073720e6a8b52a3c0f631d13338e857a943688ed0d125296c44d438ea027ba58a1a254f41c4f9318ebd63626e8ca34cd03ea7e334d13f2d26e27c818cc75d6a7)
(br 80
(k 7 11 0x9715e4b92a25d52215173312f030a5a3f514e61a14ea98ebac9ba0e4f6720a7a598f3d0c72acd602405274fe1b2315e4b91d5b88fbad074f98e1ac8392e832267b5483d92f3549c6591f959d6b72990712b4bae4912364f88d54656f54acb453a723362612f2b9684aab72b29c5393e57b2e4e0a53591665a7e0623c41abc9f13e4e55e6b13e4e55f1f1061cc674f89f2a48f833cfd0a818ea9dd719)
(br 75
(k 6 10 0xa720e47a2c254b94064648d374188b479431ed4f4b09558d278c8951074aae4264912555e5ca3e5b2b212868c525441d3eb929e5a1fd5b1531f0818ea9e32eb)
(k 7 14 0x57842a2dd6a525a0f45292aaf29dd6a919616e5395ecb1065794eeb9c903083a9c83b1bad3e0a5a5abcc729b2714d5295e54bae5631c139659068b2450127a9a83de0251a6a054a4ac9cb2d52b701ad22a56292b1d71f41d724e466c05969f29675a36435229c87f80a9e468d))))))
(br 98
(br 142
(k 7 10 0x11311fa6a632b14eeb0c2488f72bd02688f710254881448a9257270934b52abd0652c20e9a9395bb1cad2e20c9712eaf12ea712e5788d53b445392ea975c64548a7102af2a6b62a4a3112af9590708157d6e36bf)
(br 79
(k 7 13 0x3dc52abc6592d49e563dc2dcd680a568d9fc65a8e468d1062127ec652d95a5c4f53514723a5884a5aa39592350451cb636bf05fcd606137529465ba595b2fc96c1e36067a6c9d2d2bc96c6e56f10972966a4d48c9217a8679aa5c9e91aa39f84051b2127e0a68d9abc55e10742ca44483fbc54b3528228caf1fd1b3d8d80fe8fd8d2f2920e23546a3cfe5afb)
(br 128
(k 4 5 0x295e26d12e7b95e3ed2a8d)
(br 149
(k 6 10 0x2ddd6236f13fa94a917ea30f1a68f166a7a7a9197e8a5848b72a65a9729a9684892afb2fc9696e8319a974087729a7ea0c66bec41bc54a2549692a8932d1aaf)
(k 7 12 0x3c494c64575e214ef13ecbf0b740c643ad4ed1468529524a8eb0f735a954f1966cd48fa363c5d615f2912f117dcb43ec66b2e323c429de2cd146578fb232cb3ad4e8d9a852c65fa3accb1073ad4efb96846ccb3ad020f74b46ccb3ad1aaf0f14b66a8c8bf4caa47d894a334b3f4759f73578a950607da5cbf9aaa43c51e26afb4ba94eb47)))))
(br 122
(br 142
(k 7 12 0x16f899834b1732b042aa6661832b12ba69834b25ca996a845491a106a9284c1296a514b95a5dfa09aa0e96a17bc641625492e2c4a12a4f75b99a36bf0af31d4212f590f69fa9a8126552589352e445902b127e4ad1b98aa50a14f5b116d703dabcf722e7e22497adc4c15f4da589723cd799cac9f853aa6631b4693f0a7ad88b6bccc7b943578a1a0cd745d2c6b85a55b6ba2cafa5cac9a88398c6d4af1)
(br 107
(k 7 12 0xa91464f54d3f502a108da8c8b5f87ea8c8b50a645f942788a92565ab110346d4e2969f92aa331c63a6b1b22d42344f12a29686b9f9166592d112f148e3735549330f665cfc63cb429c7f91a5b1b58a344d63640c8b50822c33916cb46c0e3208d3d94b2dc0ca5a8c23451bf65207f41bf66b1b0949439a97e962674d9b89ac6c50e6b4b41a2de2a5)
(br 149
(k 6 9 0x18e57d34162c7788c70838ca5e96fd0479074d4b899282a6a3441ac55e0f15c9428d0ea41d06b163cb45c9525890d29a41d2a60cb5422a4418d2970a534a3de33312d107357889acb5f71b)
(k 7 10 0x31cbf2361f67f588f13ed4a8f0bf3d93513554cb5f69712e7b8899ee960a594a6af14b63614aaf6587d25298b1c23363589522a58f2d14a96c6df68310711ab920cbf17f0345822d7f03658285fb2911b3526b2d0a7bf6522fe6af18d91911f3509aa36c7211352a441d8e579528db1cb41fca8a3652234a59ac6df69f))))
(br 102
(br 82
(k 7 12 0x13e23a9f53944911d6658eb9a853bae3ad109f4a8d11a2914054f231194a875b4491478475a34b091474958cbad4e970914054e19683bf53e3ac8b26aaf9b8d12073529a8ea6a910eb32e7a2245d1e69a214d18e92b206cb9aa7e32a113e4ad134789f5388534423497a0a9a8988d4666e8f23652da2a78e8268eb9ba3c9b826a45a252c3c8ceeb4dd3ea79abc42064288927808d13c446d23114866afb)
(br 74
(k 5 8 0x13508ca454e3a88f40a5c4ca8491857a0e9f968d115f2b24657a7e6a8d)
(br 154
(k 7 10 0x132a715e2654e791134ad6e2bd1e13eb72bd96474919d69f0f19193d4648cb45d69153a347d8ee4788c91a9153a5c22c97ad89712e91a8cea1ac8925d3e1129f0e246a8c4ba9d222047e9a28d24620541484d14495b4652e7554afc1123454e5fd6e3a10a634f83ed5b5799c9f409373ec5393f230915f881a326899d4e7b0a733a251aa1)
(k 5 7 0xa5c756ebf056d2f1d5faa448846a7d4211a9111a9f08cbacc746c754e85))))
(br 126
(br 82
(k 7 12 0x95996b7122a71825392a65a7c254b695a5c4aa6a95825522398cea725c8b9c9294e53d11665d348f99695cd53ea109147483ad88f2551312216d3ea735c3dcd62d88f35d1683a585364e8315e2be9a959586525427cb627caf4aa8456d167b92b57a0d9719040c654e1064fc6e0e14b45ce49cc76260a32dd2c9a8a19dd0799a2c948419966b1b6b84ba3c25cafa6a84b923a172659a89722cafa6a0e56f1)
(br 74
(k 6 9 0x1af132574d2568f9ae3ab05072265365697048b065220c9758c644ac4ad62836394e2c51350d07051d2e9b2b4b82dd0ca346d2b32d3f23)
(k 7 11 0xc768a8425e1ab117e4b85fa0d1332e46a927e6b92e23cd744cb932d820e2975f8b935c2e52f2b78840d231f23e194d1898a365ce4518b963cae47350912064678952424488ea2e503291031d5084197f070a7469425f90d18ed127aa941c8c458a72fcb69758820c3d96d4e4bbc448848afd5214e8d25c53a0c48afd624ac46a45422865fce52b5cc8e6a85)))
(br 134
(k 7 13 0x20e23dd6b1060cd5110899d4f64588f14dd68388f95ac65a13975a56b18ca5c41e564f860cac11eb14193eeb8c9011ae4fb044b9aeb191a3427c991d44fa365215e8d1d56212e9fcdd1925a84c8e6aa1)
(br 120
(k 7 11 0x13746d134ac3688316c75cdd0254ac493a864e4818c952850b6ade6e0f72bcd645ade2624f4d95841abc7f0fe68a9c45b5e863ad5d4e44dd1e6b8eb4194f4d8cd2c053ab65b6bd0e3611e68cddd65fd4304541c6e5735)
(k 6 10 0x8545cfc50cb75792f4b4cc5bbac5792e2c6979594d106cb938cb2534b197397b8a125c4ba3c34497478d150cdc3b88113e57b4542cb1a2204d15092ea7122205422bd0927229e965568a0dd719)))))))))
(br 76
(br 90
(br 134
(br 145
(k 7 12 0x3acce1d76f4ce12770b742d2e8b26e1174b3ac9aa9a94a43035b88b1dcbf4bcac5baec17e554ef3584c04848778596e1dd074a9015f895405369f054b2d013f9094b8a99fa6625284ac52181841aa43fa5576d7)
(br 165
(k 7 11 0x579ae951ee5b9ae8b1163dc8b41976485ae23c772fc832ec90b5cf74d08f4f88f2dd7622506485af3f08b4183a9c489a030b3b82264b95a0277176808bb5b90185a2d1e117370ea42cee9f216834057e203350713bd44a92a30b11e8b6ba5c65893a549f47841a7d7e2844a91e9f1ee1c61283404eeeb)
(br 155
(k 7 12 0x7732cd71768f12a4d511459119f89392b49d775117711a6a244cea28888fad951445299f951a690349c6bbdd3f859760ef0b29ad70bb4056e85a3c88a9abf45a5c2dca929b27959290ee4fc9e162dc5bccc94c2d7707020d7e95d656220cbb26aa6caea20bf41a2c951de5223e02eb)
(k 6 8 0x95a172708345ccd030cb95a4eeb22232c5d8f6831ae958bb89a5e7e1764dca52b8388f32c44602bf2863b92750d3e8308d41a55d72d))))
(br 129
(k 6 10 0x9b2fe434d09ba3cbf90b344d89726b370eb9ba54253376694d7a9b51ebb11e4d9314f57e16e5f11b2f8e2bf23eb63ad2a16f2b19b0b0da8f252958cd8585f45afe6e9f14d85842e9a6d94a42d7)
(br 144
(br 79
(k 6 11 0x26b1b1aa4dcfb9f9b45f86acf52d536564b54d2fca17da5c22c8318a979f8975d94d9392d0bb96ca420e7a96d06368593d2532d535f70715b4067a96a9a26e83a0d9b23)
(k 7 12 0x1ea6693f41e5abb4041fc9b0fe4daee5ad7202256771ea66a0d2e5b84f54d33cad0104d4ba0d7e09748cfe41cb5aea911a4dd1341d9a27ad520e3996e5492f2d17e26ebf3a89729b5f42c53696b741b36562dc4dd3542c9a27acd3d4da1eb712ea3d7611a9eb560226a4d54d369352ecb5ae8b))
(k 7 11 0x75a0eaea4e4dd071d636c9d772d1d64460ecd1d683abc18488a467315188aee5ad729a5746d9e90918b11669094044ac465a04dbdcbb84c8c8da22808fb4ac9b0e2bf849b420c7da167762909509112570908366c2d7e97101334ee478714057eeb9aa7c9688314b4dd8b3d4b6222674d46d012363358b111638087f35e232d9589691b9894a0c23ace28327d9b114066aa9))))
(br 95
(br 106
(k 7 11 0x10126c41e565353580a344b9ee83c2c50e3a84a3629a98a8e4e24e7bc7493a470911236c6e6a1ee51c8c83c6e429f116958a4c9e1614245ccc459ee1168d1170b4bd2c5195e1d52e2bcdb27a690b22c4de16af8393309f51c9e470d091c850d9589712f0d509373dc8fab69711b0926a93c353f03)
(br 98
(k 7 12 0xb712b29d2e75902910f740d0a4850346c0c3212130335c8c9387d21643070e223a88cd5219ba2546212235ef0b08d336167dc8419e4f2b2563f617034ba7c27a7ec6d3e4892e40d1b3ad9a3ac75a5e3a256975bb440eb8db36422367bcf448535a3a56cd8888dd05fa2569714eeb20e75a471b0c690bde3a10748e8aa33dc486967d94595a5e5aa9)
(br 102
(br 122
(k 4 6 0x6896e54a0c7b83c9ac8b8187e8a79ac8e369f)
(br 154
(k 7 10 0x2571124223a5ba2c8eabeb68914e489062b70b4f84f9530b11e409a30d3aa5c538a3408474cea111238906b7458fd548f725c8b68829e364de166722c4ba0c49d3729e064251d7b9ad3f2320623ad15396e475523451123a88cad1f4f8555542acb61aeb)
(k 6 11 0x81a42868e247442d2b4b917214356e4b418643415490311a38c850d23a13ea322e421d72986adeaa752528e90d2454640c7eb454e22290a3a8d28a4863b0b20e91bf53e85)))
(k 7 12 0x1164bb4481842e6248995523dc195528b25da33511d48d52869a23450daa84fc6c40cf72fc2c28616971a25490640c9f53c8e6a850858d8989e31d1fb1b548d71358da7c25b238eaa64212f4b0973aa3a6bccc4b91625c8b99c8e1a474d707522e66972bc99a1691bdc6b827d1a859486ba46fd0d74c47b428d754a366a1e222d1aa98ec6da223e9708b50c8c8d8da4b9292144d8d68d91b5e06f5))))
(br 125
(k 7 12 0x11196aa45d92d54a9c08d2fc845d91b099e8888751f5769796a7c4a6168981fcaf2eda32913e1e29f46cd63626aa99692b02a54f358da7c2560e27d8a3165246e6abb90bd426b1b26b094f91b20e898972edeb2d5485dc4c4f637010969279aa354f0963b5441d5e0a750aee4226a95c452154854a5caf12e4d55ebb12e5495e5dc45a22aa2ee9a2ee6b211aa242a7112bb9ac244d54e4ac458ecd)
(br 120
(br 106
(k 6 10 0x12b46c63c044ae360a95db1e272d26a0cacb0bea75484f54f9187ba1a26a706da68a5a7f132da6d8f1d085c1d13578af27d1e23cc71769f4d89f2bd9604dd6e4683a26c712766a7d4f21)
(br 102
(k 7 11 0xaf196b726e839ea32e5623675a9c29e4646d1275b2e6a9f1374789f6589eca49bcd453d379aaec16d0a4d66e7aa7d4f0312309ad6d438e9ec1566abb53b1c8d832ca79a89aa9deb1b0ee658b741c2d13948f516d7a8eb41eab295343ac8365a6f359084dd135b9d44fd233ae6e2bd9627e919d65553cd42dd27a592b4dca79aa963ad1)
(br 122
(k 7 12 0x294236a56bcd4b72429aa7c89a56a6a621965388d0fd2fa0daf1b9aa421239085f2de7ea71318d9317b8af3de7ecb0be3e9234fcca2942db3750e7e5f4192ed78eaa429e360cb29cd79ac6e621aefd26e65c2d139485291b3590c0c1ee363dd1b988b711b359086d27a7d16e8d9489712e6baecaf0a73f8b7458b729d2e8d1ae22cafa990b46d4b26cd73ba963ad1)
(k 6 11 0xd726c1dd064daa49b87710b9ba26b715ea735e961ae53d0495a6f714c66a22d36d1063a0e5646dae46d4e1a30726cd744c22d52831136385b44e064d5a2a74288db5c89c0d4afd))))
(br 80
(br 145
(k 7 12 0x34422cbb63c3485846e3a5dcd54e176d126b036b8bb4f9032564193e970ce1f46d81a5abb5bbd412a3bc349f23a80a36c753b5485a1a68893a545da3ad153819d1b1d038a0e0e29e6abb6390b4fb34106bb86845aeda23456e3451d0f534606bb538752544192a1c6529aa9b2b2b62154f1d106505290bf354285197d2abb638bb2545d9ea42a9d3efd)
(k 7 11 0x3dcd48da4241d4b25cbb86bd418e559a9eacd0eb25e4215e4b9166393f874be1ad51761965da570d44e7e234fd3342be57270a6cadfabb83829d1a2ee4f0d75a543ac8b2bda24d440e6b2113e4d5a31d66896cacd126a8994d85c0c40e6a25cbb40d6f217a90147449d4a839d7216a8538eeeb1275dc1c4fc979ab3442dee52d3f25e0641c96a5e52176b790bd44b9d60fa9757b561b37))
(br 75
(br 150
(k 6 9 0x33435e964597635e56f514b3acbb53b545d8832ee5614e8f91d89d2c80aa2669435ad1347ccd41cad52c5)
(k 7 12 0x899dc195525ba0d0d086a6a8ec4cbe21a44e6ab72a4a541b3420d522ec835bbd4898ee0faf521506fd25621695a0cbb4f91d2dc41aeda24747ea023de3a771ee8354b1454846b44908f785aa5ead70bb7e8a93458a202c72025dc35aa4046abac7e8d162aecbe47486a3a2ee7ed123a5db1d9aa7))
(k 7 12 0x6a9ea1eef568a7c7ab5c2558e152f56bac41533525431d03aaa3ad17e84d4f768a150306746dae3463aa97a89510a3fa7c42b458a15186a445461a9090784aaa9f1464fa1b016a868a4422507849296887f1a2670c728d56429f09ad05214f98e19cc768c759aa70a718e45cd5a213e659a3356685489b45cfcf70ce4f9af037a83dd094066a28e429f3458ab7)))))))
(br 148
(br 82
(br 104
(br 120
(k 6 11 0x2440fe8385857c2cfa1452b116832369f35d1af507590aa74ae324ac33916eb83a2650d374ae6acd2369385b94e479fc4796e3ad4e9122c44ceeafa58eb2343bc2d273792727e9722d371d)
(br 125
(k 6 8 0x46c2449f93abc9704da7c4f9fc62abe36f516327c7f1829fa5cb3942af93867050a14ce9f1fc93abe36ed)
(k 7 10 0x135256235160da8b2be16f520652d035ba4eed0b19990b75a4f1d04fa3446a2c19c9f1eed746a5dea0b2a727c4fa84976684ba6c8d92714f1baaa35db23091468eb4b94b25c75c9e3a15ecb27eaebdc27cd72dc6dda18a9f116590cb44cee40d1b0672cbad4e9108f29dd697075a153e48a8419caf16d0b8d90b32dee2369bcd4b1cfd2b75a0d9b19)))
(br 129
(br 120
(k 6 8 0x4ac19ebb37047c2cfa2273926e53a7c29e36d746bd444d374784dd3f1953b3417d2e46dae4654efd)
(k 7 11 0x14e3366e9f35c489af5f0772baa748b145191626ccb0daa7338cb0da40a9d223f4cd244c119a7a8cb7e9453e6bc8c314a71578fa6c2c51ad77a8a726dda12b1f29dfa12240b144f976959ae538bb4ad2afd8ca5c13e85468b70b94d96f233689f0954fc659a2dc27d3723768cb0ef2b12e53c7c6592b197ea844b8512c56e12128536ed3a89b5d8b926e8f1729b4f8909f4509b5aeb5))
(br 79
(k 7 11 0x27e8d15e2e576a127e5092e25d2a0ef3f41c649f8c5668d742c9b20e3a20e837ebc43c63aeb0fd6b9063b5f63ecf17ac6c8c885a366d78850c2c285f71b0fb1428d858fb35c3ca9e36f17a83c91b488670cf1b50c649b91b106c595bc59a23420ccb3aa844ae36f17ecd446d4b4dd6a142cd31420e36f578846e7af506783b34ed919351764b9468d95e0da81234cec53b5f721)
(k 6 12 0x12ecd3b49fa0e1dc7aa5e32fd1da468136795dbb5f63b4cd5087699b2309b32ca2508ed336563b4cd2850616e9b2e5763b5aeb51ae35cee4d84d2859a1f48d7abc51721))))
(br 90
(br 79
(br 118
(k 6 11 0x1071b08538881bdd372309ba3c9b2fe0626290a54a1142b9262718d9b486a567d8bf81a5c86c1c46cfb478714d81de6b1b41c46c3572c1)
(k 7 11 0x13d0eb1b66b2d0852427d5f92b41d2acd1ae16f4b4d92e4fd278384a9dc832fdd70d2364fd1b7a88db141c4da1c5e2f58187da372d0c2cd0b791866cac9fbec1375b28c6e0ef590862bc4c10611c4da2e4714b84d17e617591b6098e6a2e475984759c4a5a46758b9369273ae0e5103f9b475c1d72c186a3441e42237079694d2332d1e2cd9a89b2166112e75a0e3ad075c9c419cfa1d6675ca861a75))
(br 129
(k 7 10 0x2fc4d9dc5193f22d36b70ed45a5c1dd9a116972840e28b4bafca6a46aaa6dda23cbf26c2867e770e252d628b869d422c3b516974d85bc4d372c426cda7547aec1b458a551a12e75097889621dca326d828d0c14683dcfcc158a561ad7)
(br 134
(k 7 11 0x12ed71364ad42ed0cb4acce419aeb12164de6675833982972be562c50625dae8d09326dee5346bc8c8593707518859366109b34ac44d9c4a14b8a5a32a1759d41062e576a1768691767d5889b2fc4d92f2b20c4cd82d74683ad0735d4635c774b9c43eac4ea8b12e2bc9758911029abcd246984a120e759363f91ab14189711eb15d8711ee5192e690f73085193645ccd828d27e7bac5ae95)
(k 6 7 0x3344d99a7527295a34959ae25cd789bb44b9766b861468d77687aa3446b348391b6b9214bbb65695))))
(br 98
(br 79
(k 7 10 0xbf0daf14b40da83bc48da06bf0674b57e97489727512d7d92d5f853c8c6694f07789193c47dcb52e810679090725e5a19d2d938979f8bf3d495cfc9b9e28c99e061e21b57f3117e3b94f230cd90c1e361f6970f11eafb90c1d5e8d)
(k 6 10 0xaf1d425a754baec4b8cd57cac28d6e08175c654e28c2466d3ad22a7788b716e29d228d16e754b85186d2054e915fc0c207193c52223a8113f40ceb46d2246e3a8d538810f140a455ed1))
(br 102
(k 7 12 0x1dc8f32ca49039b9964d5d6bf01d70d4d486a07493aadc8d5fa8c468a393e68a35d61e27f036c8c19e6aeb8198e4f5a28d42a9c25aa31192362250da240abc1a576a74ba541fb2b42d2e4de0e1353393f0b5f883c9c48e0efd15583c2d760cad11239a9234abf44669a9fa0e637688eb44339074fa1413f0790a06f52473509583abc4f84d4f58d99c9fbada226a91819070b6368cf2363a9d1aa1)
(br 118
(br 80
(k 7 13 0x30445a06b92063468a9a9948c84faed3640d6e22caf46bd425c4b9de669f9ee30413667919824360ebb1274d5f6974f8c11ee4ad6e970c1319365baeda225c4797625c9ab056f372fe0675040c1c3464626d374661a975d83de96773445dc0d4e206755f87b94e5d8db23031d6d7e97237070fba2a6ac14fa148d8bb868d73d8d71221ed76a79188b2bc7eaee0e1eabb25a6320f271ee96c6495bf52e95)
(k 7 12 0x4652ea712eaf0244bb53a152e08553b1cd17db0431c5fc0c5fc34ea31cbf063c6d039888da7c1d4e2c713e53c0e464b9828d9a83fa7c83a6c4f98e818fb40d0d27d2e8d7a826c4d9471b63bec061246ea9b3f64696a5d2ab9))
(br 122
(br 88
(k 7 11 0x8cc745083ac0cf74b87ba5cff0d12e107192fe1a63bf422d4222d7e22c509ee0611681936bf1365ba85a220ef11f6a1639f496a7e1cc9726632c837ba14ee16f2341c974585b88f26d2f2b12ed78189721a41a9ca120e4bb5d8e20e31df691c6c9fa46f740c35dee9768a34958c7419ae5d8c725a50aee0e18f2b20cd72ecf64acd74344fe568cbf45d81ee470d6bcb52e95)
(br 92
(k 6 9 0x5f91d4b883a7f1d50a044b52e9513e6397e0852f8f70d176639b54275083afd164e58e2470331d4e18e6d247034f891c0c4fa2c46c9cbee0ec750826c8b2de431d0a74ae066717e7da7d2e8d)
(k 7 12 0x11614e7b518fb1ec3ed0653c1d5e106f72dc9ba264ad3f4195ca74b89f23219dfaa74287b25d2a20f1b3450d40cc720e3da8c35cb7689070f636b5d2a3ec5bc8cada6e3f52b074f85b9fb0763aec8693756e0627c7913e63cb435c8ca0efb319373f5d903206d127cc75ba5cea22caf40c19ca35395e2067da36a736cfc4f8675394645c8c46cd7458955190d578f109ccfd4efb63c1d1aa1)))
(br 126
(br 74
(k 6 9 0xc71764bc1c1769735d0799c3447cbb41d2b5882c4b963cac9f46853aec5dac48d107639d54323206958555d91a41c973a8959d58231c5d92f0318e4bcad6319)
(k 7 10 0x639630d26660a36217315f90b7889f18eb1196c113e4e58e4b8a727d390b7a8cae06b991cd421a6390331d4e8d91907063ae6473518e41d034357e7520e033d8d4f452e6468150812e673b89745c8c23ca74b8975fc0c107230e3075091b53b1d6285))
(k 6 9 0x7b3ac305023a860a4f551d6389372d25a75c6562971021af235881f4b991b5d828d12e3ad5e2bc555d96218e4bcb4f73a857a0c57a7d1aa1))))))))
(br 58
(br 166
(br 82
(br 142
(k 6 9 0x1f536f1296465d608340c664e49c859fa93a05e290a7c4fdae0fa62d053635c9b20e324ac9fa56d72569fa6de2a911618247bad421526293f49d37231d7194b89bcfc1de6e41a2de2d1)
(k 7 11 0x4acac7dc24a59397ba6625e068081dd2f2b41dfa346132321220c957e881bf5425a9097dc7c2d4f10974abed9a4acd72d44f92efb76c84484a92541dc8f7888f4b875a2cf741b459a1532b0fb2f92a49c7b916773ed072112e19e4e196837bb45da10632c83548974acac549964ac0dfb19))
(br 90
(k 7 10 0x2e3190789a63226d1984cd424f2b2833f8caa49b8ed3563e2e254b56330326a27c25d1620cbf4f9524d7684bcac0e29b459524ad2741d3f5b20eb96ac8422c5da6c35d36a90d74acee9711975a469f3889b2fc99b5d5b20c0e29bad972d5908674243acee23c9f25e7e3ad3333b55430d)
(br 84
(br 95
(k 5 6 0x1fa3461a3350335045b45ea4652d3dd8b1d25a4ae42868a14b47bc666a48d194b5eaed)
(br 120
(k 5 8 0x29635e672b0f765cfe3af53149684d9070790881a7ecb8c92b1ea9b0f79fb2e3ad5)
(br 80
(k 6 9 0x10d1ab191ab1d16e43475c7456e3ac76a9548e84d9aeed23a86b549fbd6461ab071fad71aa9b32e32671077692b23283cfcc76a863cadeb2d)
(k 7 13 0x16e6ba0e8b08b5baeceb07b76bdc144ee8387749c8199c308a2b7658cb31c7aadda26b82833f6a946328d076a3a8b1a2f7121859170718b2b3b8629448ed05063d490bb5ae3d5011da8e9448ed05360ef1f1da7ab5c45c1c3d5438ea6c1364ab560e20c7aa6cd78ecae5a3ac21675a5737629dc7ba16355d60f5769ab3f95a0c2436b4fdaa4adda9b1ea76b5e3297))))
(br 80
(k 7 10 0x12afd08fb1c819a90d176d125ac78ebd41829f5b8939dc955188ccacd11f695c844fe565fc352e2dc86a423cafe0642425df7211364266f0d0fb23d2a19da241d3f195dbb475a063ae1a044c9caa22606bf09b9f93781add462550317f2109b33c352e4750d25b1f2470714996cad8ed5)
(k 7 11 0x95a5cbb2428cc0c868f53b58eb911e112f16591d4d57e2fc2fdee4652181a3420e1697629823044ad3741de24852d7db141ab074ba55764e486a0f270f55d98efb1d6bf18af15ca7c4d48cc0d7e4a817f1d4494923e8ccd45f9f72146a7c956288ca547dbd47dbb5823b4f541c6a9da9f1dac73c4435aa76afd72a3)))))
(br 184
(br 142
(br 95
(k 7 10 0x1725887599c75bdd430d1355b824646f76287ec6cf70f785a5ceb508f146cf71ab275ca7c4896225d42d10b749d073ad4618b270977698b333384bd2ceb1da26e6566ccd16282cd20ef58d8f531499a36263237ecd5eea9)
(br 120
(k 7 11 0x11b3de464b8b11134d8cb4dcee9aaa4b99fbd4514506b689a6c3de7ecb54b5465b342e56e4d89aa36d726b371455564e7e9373d66b2b4f84b9ee9b13fa2822e864d236f59ab5d524ac939af5b16e4bc4c20c8f1dd1675cdda2a5)
(br 80
(k 7 10 0xeb2c72721af70d53d5523f5a33f0ada6d8e24e7bcd5210c14bb454a2367baa44fcf754a5c5da367ba7dda25cc117644d2f3f20e6bc6cf77ac8c3acee7b93f3dc4fd2ed51eef5548a50c1a294b273ada20f29f81ace641d76ed60c9c85bdd3f37)
(k 7 10 0x22da2a50eb22e7e52c629db3f7baa41da7aaa4ee20c8494ad10777baa58a2947baa5ae10949da2a527e7ba42768f76293f7aaa5363150d1ee9588335c85907ada6e7ea913f5496252c3bbac9caab2752b463297))))
(br 118
(br 140
(k 6 9 0xa0cad3f1371f73f909a36d1062ed271aa974a8a111b4fc41c9cb6a568d543dd422856b0d0715a8bb5088d8a12fc3da0def230a16b9f62dc7b41cfd522547ba8438ad49f95b42d137baa52f35)
(k 7 10 0x304839a2294a94d8246269750923246a95fbf44d8b91c447c60cdd1e6592b2db311c537035ac246b936294a97d8515f93723e89a6e41d1448e262ecfb9b93744d1b7acd5421f75b4dc52e3e40e6e27df76d5ac8410b2ed2f3713e4b977233dd4220e25c9f919c47ba856b0d))
(k 7 12 0x1133ee4217f21152f56a8fb2fc9bbc43eda23ee4207b965063dd2ed18ca966acd04aa5ca1919030f54d865c0c9f50cd45965681c641ead79abc54a13620da24aca1555074aa5c2a4d14182db45034bc6432e0663bc49a88ca0e8b25da225e06bf58bf48c9422fc0ce5bbac979ba32a114226707908a19cad5aa10607184d552a50c8cbf1ea0feeb25d2b1909b41c973b88c97e972469b45ad5630d)))
(br 175
(br 142
(br 84
(br 95
(k 6 7 0x10618d36f73ac8da46242c57588cb14fd98a8c4ccce485497b95b52ceba992d95a5c8392e1959a345da8b)
(k 7 11 0x8b262a0bdc5b9da3f8d18c87bcfc7bc8dae8d2468397613f7ac4ccb7b9d627eed3d4f705f9fa8dae41c56dab2363a84659364fcd132d6e26d8e4fc9fbd426e7e28c9b7b916a56bbc4284893467e83876a865642c8b41c7a88b68c4c4fdda62cacee22c8cbdc1eb13a583db16572d4190b27e3d65b2b1da52a2dae22ca4a3278cfc86a9290a7ef716d6a93f4858a4fd137acb53697))
(k 7 11 0x1728f26cd778a945c8f758844a0e7589fbb4eea313f3ddea3b4ee9750c349f97609fadcc176a5caca8248cc176aed4228497588a10773f8d745bc44d889c8475cdea64cd4b3b89b3ad2b93a5d4ad11623c53647d074ac48d3683a56d520ead9ae60bd542c7))
(br 118
(br 75
(k 7 11 0x4844856b0d10720c54afd1641c63b5d7634431daf2143537230bf177379085fa2c9ca6e3f030be3b9ae2325296ad745881d1d3628c8b40c48542d15dc4c81845a6c772fe420bf4668e6ba72a92a290a72b586c2c2a4a12d61a3f45ac250d27e93c66aa212a12d45aa3c545099191360a8c86a3284ade6a254c120ea12d416f3f3d62683aa65b2b)
(k 7 10 0x63a1ab91763de1a4852381ad42fd7211345c8483842b5e470d5a90331d82a323241a3635cbf458fb2d67e31c45946bf0b528e4296b5e4643463cb60ea92426888db45217d9412a422d1e44d37215aa942dc68952d77b8b718233a3e0602faa5af2312d5492786c1cc15189b1a2832322dca390b5c3460e60a3d76a1))
(br 106
(k 7 9 0x4642d64254b3451e42b68a966bd44b8b9176959085da56b7095466569754883aa42560ea163cb4146bf5c89120cac92d4da5d521554dcfd2d1d7390e280d656a31ceb25c40cee639448c8a331c9796d949fa4e49c19d2e75cae723ad1312e9596d65430d)
(br 154
(br 134
(k 6 10 0x9140435e46d146aa45f96e2ddee5198e424f54ba8425ce23ae02b509b11e6b9ed6a44c5aa335b4b86395b4bd540b746d460663cac4d9464bb5e4623c47ad5d6b1)
(k 7 10 0x90c0cd1226254a98c858a3cbf31e36f512e63889cfd23548a9628919199faa56b2d0bf5189cc85523441ee831d69768c6420c774b8eb3ed1f2152b3444d2e44ca1609e20bb89a841dd2e950639ed6231d422269768a0c50b2e4608554c6d7efd))
(k 7 12 0x4ad3112e12f2b5498f2d7a844e5a78cfd031232fd52176469164bc8da3657e9192c2839d72d03fcb65609596a5eaa23484a6696a5daf2326e2d6562d64e16a254f54bcac28e974ac1c25d2aeb9687acac4b52e42d5b93d5431c9796b5e475986ac41433990868c649ba267dc84f56684bbd4a931c838cd2d657219686898ea1256b2aa46598e8184bc65a255468bd46392e9595ac48196595a95fb41)))))
(br 142
(br 95
(k 6 10 0x62c6c4ba0f273ac4ba6275cd4788c67e92e52d1b988c57593125b0724e45a5a973ae56a91d70d1078d91624f2b4b9d6d1)
(k 7 11 0x126bb28c68a3c529827b90b5da7c85927688f5355529710730483aeceb4f87a9ab073058e284b1041b165644c7125683c8489bd536a94bcb43050214ac19aa1a4fd39041da56d9fcc46b92eb154823c9f83982bb49c9f94b49d3f95a5c5292eeb68c643d47ad65522e4a12c45a5eaa99f86aaa5121aaa94b9d610226e429aa7c28a974d89fd15356baa44d93725cd7a99134dcee93b454af1))
(br 154
(br 88
(k 5 7 0x4b8c196bd45a9d70d02edeb134b8cb78885a5d7efd)
(k 7 12 0x1f678aa4b51526d16a3c4d166a5c6696aeb304789faa518a7a99a17ea9305fa16a893ae1a16b311a250a2489a5c5096ac176d644a9726086088cb14c15ba7c27d8a60a8d1a17e8b098bb60686a6c81a5c0daed9892e759829f5a8d108f20e325ac8490bc4fd529a45a5e2152ed33512314fd1213d509509193d552ed1133ee4278b352e1e2cd758fd3b582484f13f54a81))
(br 118
(k 7 11 0x1f749242988fb2d6723ee936d17e7da67452432d21a4344ba0ed18cd5484a1a968d18c92d90890cb42949741a0f19408d140cc711968a06868a52d64269bed1c5150d26f215a97e31c4b98f217d8c131ca92a3219692d55450952832ea55506a511e15268add0697237078cd4c849272fc50cde1a49c951724ab1c2a2f583aa65b59)
(k 7 10 0x232f525a12f2b8cbf50d06390754cb5ea40cf14b5fa2fd3720e75cb61b591216691920e66c85ea23693d644ba544667ea911b44cf15493f2b30750b1c4b947838b9285d72196841aa4968c783895465d6a1107908eb96880a24eb4b6b2b52fe1ad5)))))))
(br 166
(br 40
(br 82
(br 104
(k 7 10 0x959ae2bdf61026735c2be4e32dee838cbb491bd43393729ccb4f87b95e4591b191f70941b342be1693846a2c1f46d4d98a3351a979188d15b4b88395997270833e8a925c7f22ccd46bae321d67f25c75936670eb9ba56af08f9b9336ba2de31d)
(br 129
(k 6 10 0x8884adda9b35c6bb2e42b509b35ccb8582853ecb7e89b8482fa6c4fb2c62a9cd790c8c98a2290bc4478629771f12f2b35cbe204d723c3b91ec59b8f50eb48976cd5388111e5389162a359719)
(br 144
(k 7 10 0x25c5ab5c9b16acb05bbb432d5ecd8c9e28306d7d8c514e28d968d11aa12563dd36f18e853997192332b0bb4d87f53997236a8a12124ad5e831d6a71462be32cb66a7c8f91983841c646abc51e25cf10be4187d3c602d5256ed4d820e32ed6b91948d968b)
(k 6 9 0x15f3f2334b0975c9962e45cc75e215ecb8cbf48e8cb8cbac136f18e93720c418f2cb8cc9c2869bbc63a0eecb20e9b9ae1ee7ea0596838c8fd2d46592e32cb724e6741c64888838c89b8ebc656a9))))
(br 106
(br 84
(k 6 9 0x9708b50850b35065510648ceb5393f27f2d4d8cb23aa71ea83a568324259e3a9b789b42e4ee6586d4d912b513916391d461a19653b36420f12bd3ecb0eb4fa9c959214add6638a742d479fa0e328d)
(k 7 10 0x23aa723225d032448c857cac7d90a353ec523a12e8d07d13380a352e4cd16bf86ae475857c664e2bc4da2e421169f4860619c27e77519548b8683ecc63ee7e7d2322570790a1a8d63a841368b116cb90865c84a186849d7e4dc8450c353eb5))
(br 90
(k 6 9 0x40ca925665c8442dae958bb8185da861a04d9c6a30d0bb4d97e6bc8552ed046a5cbb26ed7868bb11ad75492b4850317ecd1370bb36952b995cb424eb9a59279bc353f11)
(k 7 11 0x2bd4221a8ca85da3c43c63ac74345f9ae5786bc75194358e81a842972b1973f7886768aa51af515213f5497ccd4b8a95f87d9f47884ba045c9b65b2b40cd112e0db2b7884d2565d5faa6222972d1e33f0a4972531b65b2712e518fb578bf48e3a196a30a365cfc95996af66c8495c0c09fbad9b1d53b451ac5))))
(br 49
(br 82
(br 140
(br 129
(k 6 7 0x27e93b2cd714e4f840bf5ae12ec548c7c1e5961dcd7378954bcac1429f3e89f2ec91628bb27dab37)
(k 7 12 0x419af37102cb066a46221350228632dd6694fcd428d3e5da0e19aaf3dd966b8cd0cd41c7c8fb2dd62ec76a7df7211aa6688325c284fa6ad2c20c7965cfc9b90665c9c41996eb4f93732c225e2488b740a0d522bc9bbac2b90657c9c6a9fa3364e335d6974acac759ee49c285964ad06eb8e83ecce57c9cf7768469644692e49d2b419a59ad1))
(k 7 13 0x2964cd273ada31d0348bb35e831f065c0e832b90a22b517241a0e07725d0b20d016acac4088b27dab079092b256cd889210eb9ba86d124e23c77a5845a3cd7378d725d372b8ebc44251149d3e49da22ec9724e5d92eed176339d680b3642fb))
(br 106
(br 90
(k 6 9 0x95c6422cbb8cc0c419760833d8dab711a9795c843887b25e4220d430d0469c52e0e30d3690d4642861a8cc7dd69f)
(k 7 13 0x29c7d8a71c632950bb8c9194853e13f1981b149091d47e5628c2030d27d1a975f880a5c4263e9f7dae48e91d12b1f9584a8e240a0c669028d8c91911b2b1371d78aa4448224eb9398f1d465212322bc8b9bc3419d466395e45a04fa435214b42bd3f194a9270cea712b90880c850d9989f93c1c27c9a35bac969012aa251aa1))
(br 70
(br 90
(k 6 9 0x47d091d6938d7819520e2970cd30bacc14fc642e4e235d830d044c2cfb4190b3ed3e95c848695208f30a543ad7ea94187d91e4d9b4959f61c57e970ee4357eeb4f92b4cc99c35af11)
(k 7 10 0x5c9a250afcf115e24288afd1954888a334b206cb3ed4ecd01fe57197e888cacfb1064fc659a95081912a12a63218ef10d732d2b78aa4458a75795b35d8ea18ebd42567da5d3e48503519333dd0353866cac9084bcb483bc65665a7d5ec5))
(br 118
(k 7 9 0x15226f0d46542f5096a32bf5487b3d542cd054a0e324645dc85f60db0d4843d92f190978c92b83cb5429509f3c89b9ae8b5087b4a854a0c54b5d1226a9092181a84a90e225cc2952e89b10317f0d4ba244f92e25a9738a54d2b5)
(k 7 10 0x33411d4ad2ea94492ac512a12a6d12a973ad3eb502572d257194ba559a12a68a0cbf6281f5ae8b21a9721a9b0c23352e07b95cb5764b5ae950da3acfa0da531d62fa8ccd4aa7d6a691522bcc750820d12a13d59a107193ec57b345d8cd4352ea14a8af206a709b20de25faa49691f3ee42176321b52d336228ea5d8a81)))))
(br 82
(br 104
(k 6 11 0x1234843ad4334c659a4251136a0c8cce43364233493bb63211941b36232b23e1ef1976b5c1b6823ac9722ccd4683e91b2711aeb8c89b2dc75c65421373f16e8b2bde31d)
(k 7 11 0x3ea6d2e404b932d6f2325683bc4959961da66cad0719053aed011770735e4640462aedf61f7214444b8ed354a13364f1995a544068223b01469115a87d1ae7592795c4419a8388a463241c9b07726c834bcac4fe3a95b5de2a907ea9d226b848976a7121959769b35d2e35c9114e18a5995976489ae978c88cb5d6a26c4654e9114ebb12f2b35de303))
(br 70
(br 106
(k 5 9 0x27f235561a910a98c8a18686990ce425d725188b31d4212a85c844ac650d5793f54cac90a1b01)
(k 7 13 0x549a2bf3c42fcb916ecb206a74890631e57231195f8a96590331d4eaaa7295b3435d01918838c850a0cd77e91120c95c059a95045b45062e468aa463a86562a4a16b863a8431d3f508a5a672b1973f78aa44cc63cfc8b54b463af50af95a024452b8188ea9da2c5090a4f11869211830d9c84b9824ce230d40daeb5))
(br 106
(k 7 12 0x41942488a931d0d448f25514295206638792d51e7d0f1548a95a9b48198e2852a4351d5489523a5daa6822a486952b516a106f1549b42e483abe56143233ee0295109bc6392a549421429512b9f976a9a08f11e2912845f9e25a90d50d648a7b10d489721769726d6a3ed2d02bce2cd5dc652a69)
(k 7 10 0x54b344a89754b146bad40af7d8474ba559a2fcd12558a1dc5da2c5d9ae955a9a45486ba85ea17ea91eaa1668485195792112d34c6576fb0d75487126d191372d34a5c489766ba852a2846908b86a064a953391f683aec4852a1766f54b5d6aed))))))
(br 49
(br 175
(br 106
(br 134
(k 6 10 0x4ac5c92a830b995a4425c75a0d53190852028d4bafc4654e22c22cc741cfd1217f3342c4890633cad2e4fc85c9e0e23d2d19c5792e8375a843ac9726e95ab665ce4ce25c4b9d6a141a02b5)
(br 99
(k 5 7 0x4748e87aa36323ed1925abb12e78c7536a90838c95b8ea024b92d3ee0ea1)
(k 7 12 0x8d28c46a5c4d834cad2eb52564053623c4f50283106cb8c89b78a9419a8f2fcce3ad0725d06a111651866c655e177194b8bb0af41866a5d771915e3352e80a86429505dc1e5a2d45096e25a834bcacbb90822636a72367592d9fa0c76a5b2b1dabb8c8958eb4ae3297019d4f3f44a0e2ddd61952ea1048abcb76588953bc63aa917e1e25f99c4daee42272672ee3303)))
(br 118
(br 90
(k 6 10 0x96cfc4bcc44fe32a9097a09825dc0c479521969b9f6679c833a3cb70b7418ce979588326d7627e99a3c96a549faa5af2116e4786b8cf5b4b890a0c4bcacd79f84bcad830d)
(k 7 11 0x14e68a545f896bd4954bae4639357d97e29c4aa0c8cbee7e3ec93afe0e21695a348ca552ea9304214ce3dcd74584ad6d2e15e8f29c5b8af4791b53bd42a54e8912a538bb35cb5cadea979f85dcb47aaa4d14360e3d48d21582a123a49d0324e8199c5baee4209754cac5d9ae214fa26e8332cd7339532124e8d8912164c63683216d77bb46321a319485f6a5))
(br 82
(k 7 12 0x89a3e7da0cbb909191065dc867acd0671f67d11b6d2073d90bd4818952a4f195bf41228d8c9131e31b465ea122788af46c8da26f711eeb68c64237193eceb4197721669fb3509b35de22449888da0941959444d497b883396e83a0a042dcee4d93f1164dccc9fcadaef15492712eeb24e25c9ba4e8f75c6423c9b29cce6bbc5a31d)
(br 142
(k 6 10 0x63cfd07508a92850af515250c9a9548550b345f88c974d14bb141ae65215522bca7196a9668c729c9705f94662688a714ecb266d778aa4538f72bcc7ad8c76ba85ea46d8a8d)
(k 7 13 0x284fd0a1869fa952428c8a996b14255462fd521ea832ed42cd152908d1629194844aa432d6688ca55fa26666c846891963a0cd715f2b7a8a13044b8d7609e25fbf429c95a5d7235c44919419ae815488da328335c639466ba2542f51465784652ed153b14485522bc1e2893d6361ee32a79f9134ad2e2a5d6cd21a3c4c195871418eb21297306022a4809830d6bad66a8d)))))
(br 82
(br 125
(k 6 11 0x9ab5490a36f51210f240512489427ac6d3e68cf41072b3463227ca990bb44b95249c93a1297688bb3ad012a642cd)
(br 120
(k 6 8 0xaeb547b8fa8cbd44ae4208e4b9072b9ab341072b50e6afd136127adcad3e4ac4ba6c99a565967ed75489bbada31d)
(br 140
(k 7 12 0x27d032a4888792c93d334ed908ed3f52b1db211da66a25528311e5392a0cb4ae3a1ef1d3366aa941a44768f57e847426cf4ed3f67e9aaa446ddb2141a043363624eed474fd958214794fcf441a36ed1079eb36424f4fd08f29d9b3581a8420c3ad2e46d07356692712e49d06eb8e8834acf705b41c6ddad1)
(k 6 10 0x9ac84f524eed093cad3e197273ada31d20214130656ed8485d93e41a6f3d3362247c46e7a20dda20d9b2b1da24f3d334ed9590120d974b13340e7a76cde42b5))))
(br 106
(br 80
(k 7 10 0x13514e9589ca6ac74189ea6acd4fc644b87d26e5d1064fd060e1066b7584fcfdda25ceb1199ec1d9b2112b17f4b2b7192169588929eb7374b885c9d3383841c64359133775c348d89f435ee52d8e4dc93a672b1ee539274845fccc9b5b4b87b15c1133bd2d528915263a9e7e0e685c9d1b8389f106a909bcad52891062de969b9add71d)
(k 7 10 0x14ef10e27da545192a2068c9e2894fb145186d2152e1da9726a9f7dae48e855474ed0e2cd4188dc4466c65f6484112cb2ecf44d94e23629e975b3ac27c41add9653cfd131d78aa44b88926cbb818eb08340512978692b2ec835483e8db3125c4f50d5cbad3eb5))
(br 118
(k 7 13 0x2072b28b2710b1d10a4a8b720644e7ea97ac844a828a149525d522269590a4aa5c25641b35ea428974acfc4ac1d43190a0c752110b195481ee858ed6c93c1d42bf04d552cd1075d952958c81b47a8aa839faa4509529590bec0e228c351913d3ece32106735e6641a26b61ea1528338c64113194dcfb338a235d53219f8891034d92a4f8ba710bb819466212f2b2567da7d82b5)
(k 7 11 0x6092af53f4c512e2a5f64857ecd097135a5bad6a1ee999a22d4bf81817d523ebc50225c7da325a9e29f2ecf58a2d46296b3d1d6789f7451e25a8a97d91914ef112b38ad52e2543892ab575cd59b110f154897628a91524fd4220e31e7ea13ebd450d420aa42d0ca95fb3425d52266759eea95fb15031d)))))
(br 106
(br 99
(k 6 9 0x43491476d60838cc6c8cbee7e3c57625a8e92d5da0536a921a8e92e2572d8392d2ab0d14f1d9192112d41c650d0a94194e4dc767ea1)
(br 84
(k 7 12 0x4850d119659f73f096ce6324fc4b636770a54699a7ace6424e61a83096a475186a4451916418a120d5e1366723296a0d2f2b1199e841c65da14ef196aec0ee1ee7ea7508af26c1bc7b9fa9de22576b14e419373f1064da952f1d)
(k 7 10 0x1014690120cbb3ea6c3b4cd8c866c65963b4469645d8f1809067d4da9411e3b97e8526cce2bd06a117e2fc8081fea27748a5d7228c1dd2e4d99c4bc056a0ce9713f4b9ee770834b97e8b50c34282b7458b74d8b74354609b909e220632a508b909514e61aa13385ba6c2046d4da5d761494e48b50c352303)))
(br 118
(br 90
(k 6 11 0x2de825dc0c305233b97608999d4a5da6cbf11344b5d521962951e46ccf2b11e4daec9f913aba72d745c841333b91667958a326c91a427722daf0d)
(br 82
(k 6 10 0x4bc8c4b93933939419766bc648ea322dca325c7d92e9b90aa410948656257214da5e47030284ce4bcac919f68da0cd790826d2f238e833a5caf15f271132dc9ca974332d06116856bbdc9cc6e32d1)
(br 66
(k 7 10 0x7db0412e5f9dc5fa2e1a2367da9d8e3ecbf237071af231237ba36a71ee465169768ac45d85dc86060f7858a3959367717e5455995a2e1a1ae8d26da2a10de28490bee7e46cfd8381433f9e939526431d0d75088b5fd14a48d19cbd646a9)
(k 6 10 0x335225882dd2245c34d15084bac4a104bc8d72c71430309758b4450b36aa650c758868a5c2dda2bb5089325c5da859a0b14bc0c3dd2ed109758b1c9592b34448eca20d5f3f33aa51af5))))
(br 142
(k 7 13 0x1528510d34429d1ac750952cd0af2569fa5d42344c7588a928463952b142825d6214f3f50b1c4b942d10a73f89fc2c4fd4e5fc6c2590635cacce1fc9fbdc988779fabd962fc3f93f7b98e5f15ea13daa51af502f9373f4b97e13f4b99a8d68b1425d36468d77884fdae1366b83bb2d5f3f41c645c9ae4da5c4d92b1373f6bbc5520fe45a3449d1957a84378ee3ad1e106eb26cce971362968b6bbc5a2a5)
(k 7 12 0xa916a96b34c515242bf4a4a42484da28502242a1638a168bd418e3ba84638972cb2368a0ccb23c459221ee45b4506bf428236562a4776bc356a2a46b9a2639f43f5a25492b86a14689524658e40c57aa4d121ac7959194352d6ba35eab123240d2b7e868c648c840a0e424645d8770eefb41c868acd1ae8c84b95e3fc85a2f512b8c86b9971981bf682a5)))))))))))))
(br 123
(br 142
(br 94
(br 95
(br 145
(br 128
(k 6 9 0x2ad1acd25c484408f753aaaa4458e64b845d4d52c51025c8ca2644ba058a1fdab270ab46932fd0731966e296812243aaa556225ab35)
(k 7 10 0x14549d193144de930b28a157379ac248c9193160e4dd3f859257e9190c5a9c1c51a8f0b40d045160e9392508bafd1616194ab46d379a937116ab10a85ae67e22c5cbf6a6b114e42e6e2144faa442c649bc2d565c92742daa2149749ca2c66a7111099b85194e852a4428a762a043aae44289b4bb560f21))
(br 117
(k 7 12 0x41d0b20e6f0c58490a1530d1530737a6b2101960e86a36be9389785884cdc46c366ab126a24f69059213359ba361a1524b94ec5839251525585899c534b9473785a04204aad1d524964e234991164ba058a49d1f11a4c947379ac045550a43427d4f454964e496164350149455a375b47e6b11)
(br 133
(k 7 10 0x7f8d888a7cce891aa788f12c5119b8929199f858d2e6e53b59492e429a23254dc6a972789035b51a5c3c532428869e34752c4bcdca610af116278cd43c93742c444dd2e813394906744a7c45a649ba4e36b31559096228f212c5261624985ca5d3621547474093f4de2307)
(br 141
(k 6 10 0x54d4c54c04448fd4992522c88a15364948b4cacc0cd469022048b54d260221433a2d622be2058a85147aaaa6421fa851532124e234c53f50a54d4e8307)
(k 7 11 0x86a6c3583ac7cf635d16152895588b4dd34464f6225560718cd1c9ea4a8687b1c6336b4dcfc3c47e1e27b37851cfc811e335af901067448459bcf711a98818bd6c338a59c48c9ed261ac7b22d321ec674dacc21a6ac9c54e22c51553c61a496233f3d8868a735e222acd5809ec80a226744858a146690a9b09f4988527e2327137436aaa91aa40b160f3b)))))
(br 120
(k 7 12 0xef2325ca504d51aaba784d6233dad8a58ca3613fa2c66462a448c3dcfd0a52c6626a712f8c92f46e1a1014a65e85a5c85cfc80a969e14a6f48c378a61fc973dcfe269b1364589726c85a64ca1e49903c93297ad8999b9966a0ce792649b5292342d130978c93625e165f22e49923339fc8d93785a7d0ab3)
(br 85
(br 77
(k 7 11 0x26b0b03aa7eb6a7c6c46cfe0b38dd24c7a7a7f1309f98f3b3dc7c25e021663d9fc9789cb45492f428ce8593f89c643f93e166639fc25d6663cbc42a7eb613e852a5ae1bc3d9fe261ec5346460bf480a27494d63f23)
(br 89
(k 6 8 0x48d0a48cf297085528fd22240b152f2f097a152e223254051219489529fc3f92e4dc628c14464a9ec8c91c650a9f)
(k 7 11 0xa510a52a46772028894a44501919d6c514a2944294a975c9131307ea16654b885528a90df131524f9c4153239ac0512d70f20fd4654a1358a9740955504fd1135052e758889dc9f91b1416471ad9828987119e471942888cfceb27a8cc8c669d64bcd4216467592ec54686a94a2aa7142cd41447142c6512a7)))
(br 75
(k 7 13 0x1aaa718ab310132b5c9b14e598c583bac5c8ea314d72ccafa6ccb130869035b539ae18275040d6e5e8559853c3536222589949fa529b88ba9a062656d3f13942ab70d27f2913e629673785c646b9661bd4e44cd71214fe2614665a4a6c2facc92a9c3f63e73a28a72ccc518a730a36287f599966e4f42a4fd3160e8b0a683c2c19502528814293f4bd1f46a6d7218b0718a88a0e80a9c53a6dab23)
(k 6 9 0xa715e8930426e529bc2c45a523066e3058f1314e13ec51d6a79b85253e9b062a7e0ea70754d53ed78d8898772825942a9c18307a482ca154e89a6d8e2146ba0ea920e62a9c8390762a7c42a6d7323)))))
(br 99
(br 106
(k 6 9 0xab1e226a91aad3644c26cda83a9da6991a64441fd131313f89bc48884397e261d60ed34daa48085496f3f8989b44e461364dd5f8da76a9246b734e0ea1)
(br 102
(k 6 8 0x4cbc489a34a91013daac1752226af14c844cd51aa71e22267f26c1fcbb195581d522ab54acc469139f913232a726e462bd6657c54cdd1948e0ea1)
(br 118
(k 5 8 0x2a42a4b9276a726e468d14e5988926c918eab35489b60aac53a46276a758842a6d82d3)
(k 7 11 0x166ab2e455883a9da6b111959a0e4650791a842462ad83133b850983138c891a84c14d91934c4e5072383a34102f15496244c7ea273f3049da264ee6e69c1d4234c89bc478ae42269b69b0460966839132cd0740a84788fd41d42b1428a59ae5cbc453ac45b9364188319c6f53a7ea1236fd1522dc3396f7150919232308b7a59e35b06735956a944c4c57e6e69c1d1af5))))
(br 89
(br 82
(br 120
(k 6 8 0x5f2dc8c93526e03230898bc6c10aab3f94b0ce3dcfe3257d3f4d84dcfca59fd6f130835793e2bc9f8d8634a51709aab27cce29e9913e3fc5d6f0b)
(k 7 11 0x2bccb370b12467f2913e57a0457e8a9482149f409735f2664617c4d6169f26aaf9ba8423285232915387ea143baa424632a79782462f4b1122233746523350a94064626b69446267b040cd59a1233526d526727a10491a2685a0490946aa15251206822448112240cfd178ca14feab))
(br 98
(br 85
(k 6 10 0x2144852e54a2427d1225c7f2fd52751018d9019188b964670cf4f12f5f8989b5f91b21697334854fa049791148c406472f4b9231254dd2346e82854f82790b3386545aa4289024953788a157e99)
(k 7 10 0x13e811234c84883f548cb399d432a666e44c9fc6483c8c4655f5325e83997374080b7a59365a815ca5c135489533712254c6cea29246d0941d119b995324cc83c8c83c2c8395526b5b80d4c26b0b338eb83cdc548854c95b8bc6d02bf))
(br 102
(k 7 14 0x2929acdd0d2e90252535434ea9729e4f844d0a329fd02f10ea4394e29e5e26d3e05d1f90b44d233399665136752467891145d0d8ca14464ba3acd4feab26a05319e164d9175b994851573540826d25371c5013aafc1554d66e869d52e19445c9b92a6a81135556364061a755f855102650fe45c9126d7e7555aa49e8ee4d55e26a675f84da153e1139a91485a926513748cce5f91b26f0b4fa15daa1)
(br 118
(br 58
(k 7 10 0xfe42d3eab2e4217374352e13753e16484f5899fd5620e815faa432d2e48c949573f2783994b7a936a92145b936465964de16972f8fd1fb1b11948d4b9a9079f8852b34b9bc2d3e10b0d48c4dd2e42c2d7ea1)
(k 7 9 0x40886c65629715f58afca090d8c91b494fe5f826e2685d0582226919fc858444b233a2e46bf54aac94889c64389532355891a1c869035f2f843c8e5e2ac7ec6c5053f558ac98e6f0b4f90d157230ee55c2d7ea1))
(k 7 9 0x20e2ae17230a19495630497ac429e9ea186c644c90222f25509191262ac50c6cef0b58afc9c8b19a8bf0d7af97e662c49b2a47f898bf53c9cc34a5c5c25d6256d333f85bc412eb18c89f93f235093f4640feb198a2644e7f23559412ac46e6a91a848b93555ac57efd)))))
(br 84
(br 134
(k 7 12 0xd321646afca14667e83a1452542909d45f942137157555fa04ca26e55602bf3ab344fc854094b4fceb4684feb3370d34deb3393a81d68d9b93fa4afd195885392e9fa0e75a8475a0ebf1553a86f46b4e4209ec85024bd6c1d6674d2b22c481564fa29d1335c898da4bb2d1b3f78bd4658eb20f4920eaf957590af75c854241c27e4fd6dd6a713b88a429b11f4b93747dd60eb3f8389b90a85a6d5)
(br 139
(k 7 12 0xc518aab354b929c8c8a55c84492ec5295561ea7b2ac528bed36a8b725c2b27f4192e5bcfcd514b27ef53fa95e3130b93552e1dd1f18a6a8651dc8952abd5614a10248a955eab8cb2c262f17a8ab46d8a46dfabf)
(br 159
(br 120
(k 7 12 0x85a6c9db5c5b9ae0da85d75371309b338f6658aca356e1eccb11ab7278a726c4688d3792ecb3f8af92c659dc32eb28d2f814d0e4b9065bc4c29a6c5fcce5bafc4d92ecb85bd45393b65825c7798b2e160daa71715390e559bc4394e4ed2357d365f15653841a14751066d2be654d9fe26d5)
(br 106
(k 6 10 0x247374191f4d87f65865cde161123b92d4d9967f89aac42d068989722e0e0ef1310645c1d720ea36c4d074d89b1371341d4ed30839b830a247a9ec2dcea5f899371063d8eb1ec9b3ab4e0ea1)
(br 85
(k 7 10 0x17f230bf4299a35ccb1ae65cdd4a12591afc4385d4f87732ca52cc7c47c832fe662fc8391cdd8b1114a2266e112ed33451b157e0eacd314a565c2c194774687b25c3fa25da07565a5d9a1fc3a936976284f1bc9b9fd4b13)
(k 7 11 0x4bb2c5f8a53163e196a531633110c53ad7e69c1c459194688314e418ea6f0831d4def5508cb4bc4c5298a4586f6587aa2c5095f4bb2e2618aeb838cd29419d7e20e32c51060a2775f8838c8cb468832cb3950bd61614a469fc31483858afc4d0b65a5c282753d43a932c585afccb370854685f9d5da34c14cb769a468d10b46885ce4eaa1485ea20441cead362889a3441d6e6bb4d4ab9))))
(br 144
(k 7 11 0x1561fcab91c4c7887f91875cdcb913e26e9cd7d42234752657f1b83bd4226ab07ad32fcea26ed310740afc9b92389aae82264814444b94f1fcaf55c4c8dc1e5ac51365c91a0ce97b5c89d04224de3f95f37558d71aeb91729b698a78ef130772260289b5c89a6de2a524648e6e1dc53de29b8589b09b78cc43fc8e2610a5244fd04eaa129e22c9b97b4e0ed5)
(br 85
(k 7 13 0x46d2340419480c8d7efd263130d732d1a4dd417698a6a865b5622808468914452d505aa7f18aaf89a246b86a91a3ad559611f48d2f3b9d5369723e23457602c5222cd5fbac57a3e2bc6b8991f02ea2cde896b82455e8315357a242655e4065e776586725c339dc329fd36a5)
(k 6 12 0x3157f110bf6294b011424b86f91c4c89a1642c20e1689ad90b44e629188332d4a2fd0175cdc48d42334c519b110650e2329d662fd5fc6c14e4dc4453c4da644d42d517e6595b1970b6a880b5d4af1))))))
(br 79
(br 134
(k 6 12 0x27ebf85a3683a848589b69b043c51a1d6af2169709fc2e6e789a66d14e9f8a72fdd683a1542464d360bd453883a6d7e222bf17ef14c826ebf859368550b3446c8dc1d4241d1b5f88fbada6d5)
(br 139
(k 4 6 0xa5314d569c7c356762acf12e6164c636bf)
(br 144
(k 7 10 0x10904cc8c4dc6daa1aa55c8d0b10a266624c5131b62afc7a8f134d4ad70a54698a2fd1634c8d17ec555898b54788f5469a6a5246529125fb167617ec58dcdc4685b851469372352850adc9b6a88b21485a5c8dafd8b07)
(k 7 11 0x48d1b19a6293b52c443d6160c242aad8a42c7aced4a2963648d3b46d4f371019d8d575c7c6087ea848ca04f152b5c2ae162ae222acf1202d54c885a243d4f185a5c335028d9566ac8d422648125c2ae1610aab88a258abf))))
(br 134
(br 69
(k 7 9 0x752ac5f8b726cbf78a641f4855f9a678878a6d1ab9083afd0a10a20d1abf097a5a7f1909726e7ef17aac47591934e0e1da8508bcfd06f53552e20f0b0f1adcd519578af919234de9a95f42d3b7699c6aa457ea1)
(br 59
(k 7 12 0x12e78a340bf46a142fe1646a5e7e83ac48c84da15a6c109b2ad0a46d0b5f90720e52e3e8541826ebf75a0e8510689936973aa8425cab41d620d3a5956146bf85cfc85c1d4246cab13650b4d82ed17e20ed35c84b95f0b3ac4fe16bf216839d652ced2ae7ed350b541d685afc12eab9fbc53235485cfd072168cbad42cd)
(k 7 12 0x10a4b91abf13f215d71913f4bbc420e8527290a5d1ab91075788ccfd2e23269a9c53a0e9fafd0aa11a614e858cb044d8d34644bafe7e09785afe0e10b4bafd722fcaf09b32cea9720e41d7e855088d1ea4db4d82ed031a2f0b4b93f5a53241c976989712eaf20e9fafc2fd0a17e634fd174bb4d42d51365789b55875aac995f883abc9aa4e85afd42cd)))
(br 139
(br 64
(br 95
(k 5 8 0x1729715650b3425d7211242d2ea329d3250b542ae964492ec5)
(k 7 11 0x6aa84eb26a7e88362aac7598b1914a6a98ad312e25c4badcbe2325ba0d5e0f555b0469a94529ea975c8a51125292eab62c4c235ea237353f54a25c75a367f62825d1af5354c59685bc4de214af12a678d2c44d4aab3ae323148ca94eb69a9c7e98a17d4bb163e11aa514a4bb155e334d501d557134bb14f5968f50bea5d56c51424194b5752e29c41abc2da9a97a989712eaf55a9632cb))
(k 6 9 0x4058a52906ab14ab91566a8af52852aad8a0f13fa95731312e8cb2c12eb17a8a12ad9a28cab62855a64a12ddaabf))
(k 7 9 0x8d83ae47a8bf42bb42bcab5f89b2ac975c90b1a70750b54698b92bd2e1028d2657e07110a5946afd56c50d727a46a866e12f130c597c1c4ba6e4629f1313f4bd2f0712e9b20e89b5da60f51dd731320269b5c05599a374f808b70fa7f89a6de2a5))))))))
(br 118
(br 107
(br 134
(br 90
(k 6 11 0x107069afa9a979394b949298c9c44ee4e225a61a63227ca914585a5e6f1113f8c8891973f9bc842ab074d9274bc5fccd134b8872a52ab1)
(k 7 11 0x11a85a5c59912a909f97d0a214975e841956850e29b906750ea46bd5531915619d3619d075494610ab128c83aa6760f5549625ca5c428855883d6669b9d552b324f0785afc4ec4ee3e88a421d6322345197a244bcea42dea975491f4bd4d276558ab555193dcfd62d3))
(br 99
(k 5 8 0x54c450911a1447d235525ec648c884c8c895e891c4552ab02ad0b1158952d3)
(br 104
(k 6 10 0x9b5eafca2842ced4ad38888329d138ca04458529528b888a129452a7c495425face173712a136d352851cee0e2843f94b4b88b69a962729094a95234688cdc491a0f3b4a5431b)
(br 94
(k 7 11 0x2a49b137190f7132323d9294dc8c9b9730b0a989a3212384a275f3793f48ca52a452a2c3f626978f9092470b1671b4faac42d2e20e9594859a949b25483a7e3646444a470942c4a86f448894bc4d56b509b083231264b937338889b1564dc8e12425194a4b98393711644aac92ae616bf)
(br 144
(k 7 10 0x2cc25475408b344d2355c24215670b26e8d875254f555aa485942083429531b8c913145a0a6e89a16816991342c44e8227f138caa556a514a26d2a214a98d8892cc278c24ba5452a1629626a927d56b5)
(k 7 12 0x2470946c55c2cb508d957254648dbd6162ae26117192771113b88ae42324f89844ad4852543ba9622ab9faa44b97e55885a26972fc85aad52247090854382fed3373a9570b44d42425135a89b1fcbf41c214b584855afe4b0b44e922862ad53111290b54bb2c1f8ce65aae67190ab84c8c4083f952b55c8a0bf4a916a529531955c4e7eb3))))))
(br 79
(br 125
(br 131
(k 7 11 0x3551f46c54cb491a3e8dbf51917131903439455ec446a8835292a428a58c83cae4bd2545153d81a844a8d542ad4e2284852549fa95fa0c11e4a10e2b5af8a1095af96ec7031725eb1d361cc811424ab54aeae45cb1c52b451b29)
(br 140
(k 5 7 0x27e8d956b51218da9452a37272524d6362d4a95598ef5)
(br 136
(k 6 8 0x2144fd52d5166b517a34c9b34652a50fa2164da157a13659a156a42c42a6c17c8368b4d4b450d381824a95a331)
(k 7 13 0x4f49896735166d126a8d851ae4b507e51a944db0425cc129a845c92a9e94a2d5664f582294b52e4951b6631b94879504a12aa305560c6a89b45f1dc306be9b3c93d18ca926d431b9292347d274c49894a7acdc528a546ce48fa4e4dcce234a926e376390c0c559fa938ab2e53592852942812ae430b))))
(br 133
(k 7 14 0x26a3464615289296334311260a1a295a31b21a2e50d5a80b52bdc4d1484ea5ec6cb991a6c28a25613372e5194b8848216e343a2c8c92a3337509313d51926f0d22286a62b95a89190d8ddfc564679284899e636724a8ccdd56b322228a93ad61a8cc1c7aa8a3d49ba429387592a8425d0793a42b508993af61a28489558f51114356b270bd4b93136c9572bf)
(br 141
(k 7 10 0x13116ac10a93061a4363e83090a96325a8fd918ab1035acc48ca94a0b063e9b1a243889296320c186d7c3066a91dc5295088530556a7031a330d3f542464263357ed9c8ccdd562964dd0b0d40d6ab3262438d19484a94ad114a838c91928b0d1455564e26e0729509034356b07)
(br 129
(k 7 12 0x4d8bd53c8c56e4e2a4409aa5ca2c94a6cab91afc121b8a52a12d448d52bf3592319d1619c54afc19ce2b355cdc1c4b945854a842a572b511a44afcd628ca72fc609ad564bc4a65ed30b7a585cadeb7410c72e4d59792929c8d371f16a15588c9c4dca57e5150917254a2c2f6128882e68a2e6f75f94a6e4707)
(k 7 11 0x22286a6c84a228691125f0d8fd2c63956294b931c68917290b95aa1c93af4a2a62ab888b529435a54458b94da1c45a3e2e46b598c72e536752325f936bd0cd2154e5f8f55566e5253f8faae12344152f568a2c5e94510250b352794a6e0f23)))))
(br 72
(br 134
(k 7 10 0xb322446b04a892724eafb884bc7c4b91b839bc6aabeb218c8d4fc45c1e52a10a13a8ab25c1d61641956a92852a22497153072cc94a850b1927627697a9d1337889a5e9b29cfe25c7f0daa7162689292ad3b60ce63ed3)
(br 129
(k 7 10 0x95224a72cc4d4de3fb2c94a6a4952937a8425ca1131559fd661bc2ad667f9b86f839454244dcd63f2306d539254a47f898ab4e4a2a7b090ab53937298fb4c978a5284a7378a53f8a2d9ca29d4a18f82ba5c54a1caf9fc4bd37551358fce64a0a9aacbc4aaaa6f0952b9fe22fb)
(br 104
(k 6 8 0x1a70b139409233ee36fd246699f64b48fc8c5995efb83ca4898ea25c3aacc65a966e294758d8b341d8e11baac1c52bee5319)
(br 99
(k 6 8 0x1071f246a72cc8c9a62cd573f0ab26e4709085256330711a2bc4299a4b52554cfe222cc1fe7e9526aa909555828d7d075393f59b3632fb)
(k 7 9 0x92c2c1fe47130ab89c6488a32495721a67dc45aa47c20e32fb1128cc4d573f123425194b91b5086522685a5c89aac4659afb3f95e2052919685a5c94a8441d192e49e204b94a4fefb226858a953c9729e3223284c8c338cb8cc2c98a4a968a551e33133faae7eb3)))))
(br 65
(br 163
(br 95
(k 5 8 0x26c2cd6a21a8558a5c9b90b5c8534c625ceb0b20e9fcee1a48c91a3556a9)
(k 7 13 0x52b445b90d83aa48d9f6c721616aa10ce434d53daa43da5cb789831e327b7d85097c85a5d964b486a531983cfc22721548c1868a9236a5688fb63846e42a5058bd636955989d957133ec4ab2e7e7f041e1a9512a52acd6a2a468a9441e168d8b365a563248489a164a60ed1232182639bc344a4f665831cd63618e16b35091b1531332d56af))
(br 156
(k 7 10 0xc79191b0a557d4c46d52638a955c8df7192765992948c2a50a4ac658e1165fc8c5395f1b68c1c918b39a91946da20faa934450ceea5909214648caae7f0b049e1623676a909fd2d0ab15f8a724e8fac48fa169daa5a608185bd6330d)
(br 159
(k 6 11 0xa52849512e5fa043f96e898b788a16b90ce5f8feab10b4454a4451940b44538ab4ab1c4ce3216aa125e4f0d01033bb0cb52589885a77278689511a3692ab924693a9622294754344ab1c89aae32a9)
(k 7 11 0x22c86a3645b448ca1a5b9352949ac8e3683aa47da3612d8daa60ec7055c4c92c2d1b5992346d8e1f71b6893746d27869fc89a3646e324a48ca268595f8dcd5661531b12b196388dbec46c93ca54b1968836a84a58a19484a9427793ad493c661aaf0a9598a96890b4ec94ccc1d5523bc9e1abf))))
(br 58
(br 156
(br 95
(k 6 9 0x10742c24b0b4ce1a9b2ac3890740a8c8389b28e0686ae48c88b42e6e1ea92c2d5627f255c87ac849b84dc2d3b2fb461aa9)
(k 7 13 0x28c435a22328698ed183aa4868a98190b8390b2526ac0d0d4d90320f2342d6665a5c136c75c83fa5497598d109b8191968a5d4a3442e53b2e2f5918c74494a4fcc7839bc6aa5d52fb0fb54868bed4a0de8fa5f0d29536d30975999611b28d2afb32cde14a14b03a7a6c38982528591c5522a50b43572b3182cb3f8fd0a93b92a1ed3665c0c4bc363eab))
(br 95
(k 6 7 0xd13ec8c8bd3464a2ae430b0b394a33070854d9462d52e24ad14855249c5192f3f1ea1de16b341d430d)
(br 63
(k 6 10 0x95206282a94a9a2fb12e4ab2c434d1b494a98921918b544d4f252fb8192363a6c226529724b552ab0e20ce54aae265cad5364a8511f72d2a52eb3)
(br 55
(k 6 9 0x5b2a4ab28c2acee970d1509464bc1c4fcd15495611952953074b8b92da9551bec16a97869a2cb0bd1a96e20e97318970514ba8cee41cd12dc83a9e3ed0797a5e069b)
(k 7 10 0x1521f683aa52a0f6fb27f0750a1c2a4ab4a9a2898a1345f6971232ac54bed0e2a4c74a88cc34ab4bacc15263a356e0d154bec253034d90d2e552b51a232cfb9f8855987a972b31f73f5490d4845b5f69bca606a14388983bcdd1959c2c44e526aa1a81a6c59a6a68a064a4d59fbec8c91968a0686b2d2e5f)))))
(br 95
(k 6 8 0x10d2322328586ac4216974089b29d1213655c8c83d044d9571942af48690b4364a2422ae468d7a937246ab4350aa9)
(k 7 10 0x4dc31e0e548d152d7c5494a5c93641d4f2324620f2321b19ad9962ce169711b48cfe40d4e246852364de16919fd6640d96ab0b12869da5ec18690d53b4c92894a9cab4291a1368d2ccc75c8c11a681137212cc8c9293fb454a48ca553d2f11a5586f92c6c59c2d0708d8d853a358e55c6552fb)))))))
(br 106
(br 128
(br 145
(br 94
(k 7 9 0xa7314bf26d2117e4d84d46c24628c52aa9b81c941e27f07f2a87f66a354e5643344c9551b510a32a99a132555ac9d7e41d2109f46c0d373d10244853936554696a26e2644c8928689a6c518b5102a3b5afe1335)
(k 7 12 0x992ac4fa2427d569b1171164fa64ab84afc4ecab4d8fb29cbf8bb3407d4ca7655a7e422769f3ec4ec9983a6c4f93628c46a6c66a7e7655890a3532bf8198e29c2d4cd1024fc9c9a0992aa2c9f335273cafe2f3d079242a53e87da3e27c815fc5c83852c1d1f4d8c55fc0c25c8b27e0e27cc52e57f2146863a42992e48f9037d9038384bc844cc0d36a53690345c81a948b94e55a559b4d))
(br 139
(k 7 10 0x2d4f10fe9ea6afb0b749e7a13e8d2f66abf14b3ee7a2b6bf3ecc633490cf47d97f353ca5c5f9f6234d33ecf19a8d32fcfb0c55f9e50219a46afd6f4d1354696a5f93b29d132fda629c9aafde231d110da5acd5f73126a4d49ad2d6a29de218a93a6a9709566a6a9e8772549da069a7f27aa6a7df6a5)
(k 7 10 0x41c4491f4854aab0ee4850d40d362d3034359683ad465a361374d83bc48f8929254d63e975e817b4b928bd8fa5c1371fa6a9606fb1f6558a59d98e24e97a5c13f3b7d956a51a65fc1e061963195697868b517e2b6bf26e664bdf69741d7b11)))
(br 79
(br 131
(br 145
(k 6 11 0x8d2dca924e6292978a22bd29a4f49eaf62224ea8a34b72925c92a9b94c0c2a65a4b53d288b92d4b726c93a352d9492d18a4dcf53218a8b16a939e254a6e9a18b091161f4714d89762d157b21)
(k 7 10 0x26d6a49df7094344d84aa5dd7210fb3794a4b4fb0a149c9ce214b3b25aeb25a20de31b0f581bed1a15981afc8dcb440e36f118efb4d89b02da861b3b3ad6f29045af49b7897e9b850d7b2d758b93c44b61a1857abf9d8629533d042b168abd0a99fcb5f711))
(br 136
(br 95
(k 6 8 0x8d10b1722e1f6421c442b157b23246a19172f69645d352f5f69709746816d20d6e6a8507d62a5d7a89)
(k 7 10 0xab2471b1d63aca1cf56a699515142f58b3d91c7c17ac59e8854d444a34c555855b144ed179ea95a62373778a9c9686d5c8bd254968975eb14ee10a54af4a522e5e8bd4b91752b167a2773545c55b142367a4ed3196aa43891a54828a1484a8a9762af512fb13b69a460b55ec8c5a95252b4e8650443696d348e3e2470314b35052cd51a3e95d4b4db3f1724490391af5f69b))
(br 134
(k 5 8 0x136d32fc5091f14236a9da6286d32fe2e890ab8f94b5fa5c8b9a634e3eeb)
(br 132
(k 7 11 0x52a9da7434dc3ad565a89b69c7c92a6a5ebec34cf54b63e16f1f16f3126b435fc5c2ad7e157354c45fa6f217a81e8a29b3d4a4a6a50e42bf08d539034d89916b5b40d7e6da6826cbf90d565a1ea55a9cbf0a29b6683f8fb47d372fd8a52537414857b23)
(k 7 14 0x4b45fcc462952245319a8c52a4bd4e6464f498a244c66abfa394d2253d52c942965298852d74a9284f19a93d27b318d93114335a8a5af509183152757d179ec8eb60fa4697b239bc8456e2e26cd3314b717b3991c957e4d4a546c9ec8c17e7acd452ce62f257d89506d46ae466a842dca50ee4dc8ea214b2919b2350a83254863f03)))))
(br 72
(br 134
(k 7 11 0xeb22432d0b4b842d475acdf29758af4bc37ca60ea125e41c4996eeb9489b224eb559292ab3307794bad2f2d053d8e3e223553784a536970a38fbad075c89a96f1f50b4c4a46da69171ec65a167722c5b94e6d9f9114a60ebf)
(br 129
(k 6 9 0x41c89a6ccb0dabf29b090a7b2c9b2fd1a2ac4dcd4bf668549729b1e2cb20ebf9ec446597e2845f96f633e85bafcda3c4a11964daac36afd9b25)
(k 7 13 0x66850b3617251f634c298ee44bed0e3ecd39d83f912cb26d561f62ae4acd25e7892f7d8cb55cf425e7dd567655cb67f110cd4b64683a120ab9fcb43ed5227e9b5589aa34f153b3622c729e5f8f12fd9a25412ea92aca714e7f7d97ecd9281ddf65f9e32511f6997f09a69391f7119e82256e9ac4c7d93f5fd1e5b17)))
(br 65
(br 134
(k 6 8 0x3f850ca55f3720e1fc54c1e7f2d2fc216975c88bb4d5207794bac8bcfd43390a183894a42b515e9fa84bf85826c9734ad49fae62355)
(k 7 11 0x7f5354a6d0f541d5e5fa345f857a96273912e5294255883cdd2d57a54484f53f8713d59a839251a67890746c8616156af47c8fc844ee4a4c51a2ae7a0be9b2ac2e6ab3b969130fefb41d9b3f88aa419aa92de46849238384b48d9899aa988b1c7d913098a5af554becbe152fb3f878a94a5a5acb5797e1425487f52bec1e26d92a5b132fe7317))
(br 58
(br 156
(k 6 9 0x5498e5ec8c496461364957ebd28653032061dc9b1725097abf90c2c5fa5a2f4a92ac7d9969725aa1142bf92c5c2e5a62e57e18e5bcfc65bac971464bafd430d)
(k 7 11 0x548a95b8954bc1c2a49290796a850e2a4a1212954bbec5089b5a881cdcfb548a926d8e3c5235b890c2c49552fb12d8ba1acb24a4257a17b0b90a1a4845eca6069b4b97c42d465589325a2de1aa12169783851af492aa5f62530d659210ef0d17a52e1b3f21a48e4228653034d9bc152b9255f60b52acef0d65889c850d21689a1b3f0fb54b1c90a1b034d9fc485255e85cc85174a61abf))
(k 6 9 0x14294afc17a50c8d7f210a7152224ff257dc5c24aa97d87da947daa596242a12f57f0b08ba969e3ec2469b52bc491a163ed239aa845291aab9fc4c558b9698b95f92f22697b4c94a5f372fd430d))))))
(br 136
(br 102
(br 128
(k 6 10 0x2fca52541fdf6495455a8a912a52a6c4aa4ac55582cd025ad1448903255fc0c3ecb52fe3624aa931557171222ad522a49b2ad2ac7065255562457e1c56b0d)
(br 79
(br 177
(k 7 10 0x13710655886a6c26e3e572ae962cc2cd56c59bad49ba0e14f5127e68b167a1569b3464b23085599364a87331d1a31483a54b34b862a545d26a8d13510ad194a95062d4538bd59a14c5255571914a4953d919354348da473d0b726e4725598c59b891a6c2474d81b160ef1)
(br 184
(k 7 10 0x27a3cacc9e8b5868852d4c598afc3168683868a0c6291aa79ec8c8d862a9e462ce1a48c93a468324e91a9cc583bc44c54e2cc9b20d6a1071b5298a286adc6ceb9a90d4ac6409a7f1e56a1e24f51a851e2a553846a1426ad57e214a5688792d5192352a4ec68d148ccd58b37)
(k 7 11 0x25a8ca469b0852552e17a8526ea5788851194f5378d9e56a106b50ee4da321fd193166e8525556b30eb9690b8c8d1919e30703c4ab3ca649126ea99289110255a648d62854a1a5e9f48d9e56a4a486a651726e92af45e96675aad0abf)))
(br 72
(br 177
(k 6 9 0xa915255b2c55acc32cc778956a715625c55bed199aa2e12eab8689b11aa763c7c45cc727eb3918a9106b3434c7136548a559aae322cc2332359cfc1532555c0d1714e4fd1759b1df67f)
(k 7 10 0xa92ac55a5431d569b10d4d5563ec4bbc4ab9facc5292d13665c6443bed5232c9b559bc3b906156a9658ab4d875a472d4649b98efb0cb3290a52aac1ecfb52885295561569499d274b69ef1599fc5589a9353f54842ca5170ca42aad66bf))
(k 6 11 0x992cd6a3ed075485f5b84cbec8396e2a5965f4b87daa58e166672dc869e255b2cff3f1568c895295662561a63852c65a2af0b54c966102996893f4d42ae6a8d27e1544d9aa6552bf))))
(br 98
(br 128
(k 6 8 0x2cca7a26972fc5a9571729a2fd7b0325a1672d408699f6771949dafe6e235312629717eb32955735)
(br 79
(br 150
(k 6 8 0x5fa0f3b26c97aac5f8bd59c6c5493b9aa2e152ab2e49dbc67e1cca968bec918d17d8d126e7dcd67613425df68d55836ae57b55)
(br 158
(k 7 11 0x2fc52a0c81a96425f648d079d88caf68a3ec918b35eafe367311b4ec2ed14a28c9174ed1a8111652c97137034687d2068d5aae49fa4659a1210b0310b3f135486c7414648f8977d966b52e8b90c281a247da5d1aab20691a362e25d10abda2890d6d2341e76f1)
(k 6 10 0x14b4526ef11e2b51e26d0d12fe6e8d9e24253155a3421489a285fcde123c54abd117295e22074514af12d425d211f703a28bf5a9742d572789b69a1a2a2a5cbf2e44290944aad7b25)))
(k 7 11 0x2327d898a32cb3ee5a3ee7b3f0cb4a95259a262334d4f54a68abc5984d1f5522a454a65a2bf09a14a3ed02af1024f54b3f3689fae4ab14ad146d54788f19e93b2665a3c54d0453ee9a4ccb5661a64fd2f789b41ee764ccb41952d7d86321de25face6a0379b5e34d1f66981bcdb4d4ede25fcf45c96e2e4815397e2dc40a9cbf9aa36061357da5b1b11ab929a96bc62e91)))
(br 94
(br 107
(br 95
(k 6 8 0x2369dd544b96737097a29272a4975acb41c44cd6c558995992f37a293784cd42153e5593626685116995982e5023e8cb0b4b8f725)
(k 7 11 0x48c8c925918a90fa52c651624b334b494c8d3628b1985a5c4b89ad0d161169929437a469b13285a5c2565a9b95e522a44dd4b358d883aa51909f59cdc99a2685a5e1ab5236919139f94148e3e224a525c85936852091346d0b2b8a52469a952516333f12e2e4a554c7c809258ca4625c38912a996cbe66ab))
(br 128
(k 6 10 0x166b503fa4e4bae52a5acb43ad4e599364356a2a440e9e8fa6d562a481a6df610244c3493ae57f250bf2a80f4b544aad4b35)
(k 7 12 0x2b95671167371197da0eaaa5478855a6ca7156b32feaa20f193c68a4a8599c4951f56b0d13759838afdd62b69ba168a50c63bec449666897f378484493654becf152cd425cab598b922463a6df61f489214995f8b50854d89521566ab0b9224c62e4e254936fbb185397e4da141368555a2494a945fae6ab25)))
(br 90
(br 134
(br 107
(k 6 11 0x2248b116659564de169713f534fa9b0fa9f12796a5409dcfd4d3e9b5364b92d41d2ab109726a5facd4d217599b83393b5fd155978a641e2973484da5c89ac93b4a478d34fa26685a5c96c1d728d)
(k 7 10 0x12eb315e9512ab105f1fe7e56431d157e990eb5489b1d6bfac9728d1365590a2bd2a2146d255621d683936692acb946d544594b0c6bf7596652eb21729717eeb46c044d88397e41d374d3e87746459a6c4dc1d2a52c5f90b50d67590bf26cae2cc9b55d15322fc4d9f44b9d683ae51a9f))
(br 150
(k 6 10 0x65a0eaf19683cfc2e932b32a44a962172a946d544a8eb3e93549ca98d8fb26cb35589709790d0d272a5729f167010b913e5598497908b92ac5c956972524cc9d6646cab10e46ae552d7)
(k 7 9 0x2bd5d078cfd4aa90be3f95e2657eb329b5505d14b175c957010b32069b368a52fc6d1f5e2175562fc26d4a6d0eba1a3e2a67a5f975729f0a52067d78891a7c99a46b30a517556a90a991a77039e8951b43e95623e5d5caa4559e3352aa5593b4cde3211199fa6e1525d1b4939527d78c0e9ad7)))
(k 6 8 0x24458d2226d076bac43b93683ae435cb90652ea45527589b2024bd3f6baa65aab1564f8eb28eaaac50719)))))
(br 133
(br 107
(br 134
(k 6 9 0x1bc9f09758859aac9ba5d7b1915241d62d310a17258a5d07468204b1b5a5c449454090ab32ab075eafc2fd7a2fc58d344bd63592586092eb13794f2c44bd2e4fb066ab5)
(br 126
(k 5 7 0x24a4fcd42cc8daa66a26a99689294957abf1a2d3)
(k 7 12 0x2c4a5484558b3296535d0909dd56485734d1379791a5a9564bc9f8c849e6f090e29bc657e26c94c643f8a51de521829f8dad459840a46772e52e529234faac237034d8a92153e1169920440a3655a1566252b128a81286b94bafe4abd1625594a5a93546c5296b293688da944de9b1916b29344fa236a9135536324d63612eb12d4a594c0c8d8a594b451af5)))
(br 79
(br 94
(k 7 13 0x23686ad49a878c8c8ccdd6a095a297323213370c1a2c6442bc52e28b0d0e260c94a2c8c4266f3555acc7e8b516a52565428b9a2bc61b070a59488cd144d9a32912a5990944aac25cb3b68b33168a52bc66a5045cc8444936c192bec4a5fa2347d0ba4dcb9499d42fa6e858689b2144d88555973411272112342b464a0eb8d885949099b95c184714291a44aac9b8a2a15665255b24f374bbc66abf)
(br 82
(k 7 11 0x11926ef10b54d8b559917485f72527e81925ae898bee2e2366a24a8ca04d12e4919378cbc69a19c689f440942215a28d94bd4408b525319232f15989293519e527726b19094a334346d06d19ba0ecd1351ea4dca4b97da0efd)
(br 148
(k 7 12 0x7d2324660e25cc126c9bacc3ad42bf24f075ac345a8fa26e50d074de724de7ea12d61a4fc5a8b991a6c9fbec2e6a22e67e0daa19cafc5442866f3986c1d1af5010af591a85668383d66aa111ab97d8839d48d2e57efd0b54d8b512a50a0566286869354356a83167919032513246cdd7e14246b44205425ac360ecd)
(k 7 11 0x1730945d193f429b2314778a468dcc5ea237317e82fda2cd16619abf40a6e335574d9285bad61a9926e2fdfa4dcfb398b5334fd558a12d4509a3378685ac3498a6ecd789190b38690d4abd42ad66255f6fd1e236b143c4ab59850956b39b937283255fb35024348c91b7acdc1eac51ea89558f578bec2061a55afd1b35))))
(br 72
(k 7 10 0xbf2bd1b3c51b352062fc5fc5c4a57f03928fb284ab13759996f111a166419fd4b191668c8ab2064abf9ab342a5299f9a212992afc92a52fb8b82ae264bc26d567f59c8c26d52688a52855559bec9488d32956bf9abf441c93a36aa41c94afda6166f11e25a459bc502bf14255840accb75fca59a11940ca41dc94c1da63ad078cac52b0d)
(br 65
(br 134
(k 7 10 0x3c4b50cb2dc78c5c46c667e334759828d57868a34335e2995fcd42ad1a50895284810615a942285d68daaca45f9259b89741c8dbd5e24d49fbd63234c8ca5672126bf1d61d52e534949a55936ad42bcd25ca54232eb7aa36aab1)
(k 7 12 0x1728da964246e2e7f162af2fc2fe2e055abd4b4d909a21e2a50f1529b42ad7e465213c55e8d9ab148c9a22fcb93c62e24a9aa7e8ba94da345173e89b9e28dcd478a361fe52d126a98c5d1af50a58ca521032514b1907f2bd4a252af2fd02b39a80ff3752c945094b2916e3f8b3252a5578995fcd5a2cd03ee7317344fe2722a662b907f8ba46ab4a67e32c8bbed5e2cc4cb44236622666a4c5565caa57efd))
(br 58
(br 156
(br 95
(k 6 10 0xa12a42861a8d2525488d2ad62fd314cd0fa669722469aa35564949fd1c1fc6759cd47ea4b234d92620466aa4b14b8613c4789c492a0492ae546bd)
(br 63
(k 6 9 0x950a525cab9f9dc295a23352afb1fa66a1acb2528693f7d90d334bd558cd1439aa1abd78a6c5299a3f4cd28a8caf52e334bd29556b3)
(br 55
(k 5 6 0x4a69af50a9295a2cd1133b9a2fd097658a19484ba55630d)
(k 7 11 0xd32ad5234cab4a90d3f5428712a4a5663f4f14352965a5c4a5ea152fb41c7d956b37e85492950c1cb386855acc55b2cfb9a8b332d6e2a4bd4345492afb26c5e9174d59a4a5fa86acc45d9a4a61acb4bcbc5887ea154221ad354878af5463c4d35b8bd33459bd4fd19659c343c57a4362e294cb818fd2f50d4a5674f1297a8957e92912ab11e2bd86cfd2e5f))))
(br 95
(k 6 9 0x26ac50a9a691af526acd0ab54bf4788f15a87f24e9b25d621422ce32f51a28d1e2b51693c532cd9ac340a3a2c666a1729b24ca4a6e9724278902a3868919669b28ca2a5e4abd)
(br 63
(k 6 9 0x9521a4a9a2771a2fb10329aa97a99a7e83ba7e9786b2c909a225d235ea1a3f455af50d9f88cc36069b19a233351565152f255e8ab2d61ab3)
(k 7 10 0x8725c4bbec438bd4352eb30a6429071f72f54890c1c4a9f659cbd2e77246434fd508a97d8a32a5e248c66bc56e19ab340c7da32bd0cd59a06465255ecdc7a99a5ebc478859af6330d4b97c68865c0cd17a99a7e919314b50a97aa34fd11954b366a0814bb2c41d0e4d89b4bac61a6f))))
(k 7 11 0xa92841668550bf42fc770ab5fcd542cd19a3352ec510d2a5fa4a5034d45fa6b0d236a97a8a326aab62a342cc83966a10b355afd0ab1045c4de22068ba8481a6c819198bb2d2e3ec2a5569b1e2334fd55accfea51234d89194a9b19a52acde214ab355814af12fa6c1a478b350ab34b8a294742c34fd0f1204be3c4a29e31938cd4519522155626c9758858a5ca340c957ebd))))))
(br 128
(br 94
(k 6 10 0x2268fa341fd66899358f8a526b1307f52a9c294893face82ab2262ac9ac3566b50b39abc4172651528992a7a25cb322689294c716629d4af19abec4490d3148dc9448d47352688da649aa35fabf)
(k 7 10 0x7e8f15a85faac2ae82fd62a6417e305568d7e8236970d5a84ba3415653d3d1af162cd42acb907f5c956b39e8f114f78cd45c956286a79f67778d358a3ecab0b340bc408d2a55efb8d8a72cc54b2d573d66865abc2cd564f925535358fc8c23eab9c81035959c6e7a9abedfaa5))
(br 79
(br 125
(br 122
(k 7 11 0x50aacc73c4b912d628ab7ea9a9916a2d4fe8c840a85fa344758b92867e8124c8da862e67e536c72316a5cd1d1b2902cd3fb1bf5421664ba852a2acf1628a1142224eb40c6c4baac284da2a512c718a508bfcfd4ef146cd4908d12847ea05219487ec95215c8a94942069b1905dae8852fe5d9fcd5e24a5314f4a1969a3cd636a5)
(k 7 10 0x559e29ea648d9e25ca952d232968acaae4a11af19a878c954ac525a0eb18f3fb694b2125268a3252bc66a14b213142d4794866a711523ace260d1e4abd0919f682949232e57a12e59a466a4d4bd1a28517ac5ac8810c1286524f4acc96367714e50c654afd))
(br 95
(k 6 9 0xb91eaab46c8da1a4950d788cd3f4a0b15569907ea145bc959a246ab46dea52d1b5aca42d4c5335e2868b3558a1966fd8dcd492a6a9d8b911242946ab9182b28538ace36bd)
(k 7 14 0x16e91bd44959a628ab3c5ea99091a3278a15ea62836bc4ab66878c64c515678bd475c351b350f12ae6a49646bd2323d4928899a96de2a50c716d3b27a68c6dfa8684a94afd435428c9a743103788f12d42956ea196e960f57ec8d563d45ec344f525918f59a94a55bf63617b2d2d48696a6694b1975acc495354b646424928d37ea1b59a587ec8c4d4a57ea1ad39d8819a7594d451c8d56172f5435d71f)))
(br 156
(br 94
(k 6 10 0x44ca714e1a2cd2e5662ce2675a5c59a26f114a5c9233b94e2956647c7f89aac2e4975493b51859a2c8d22556bf)
(br 82
(k 6 11 0x8d09146c64f10ab8ccf478c94558918c84d5f72578b34578b31a6a732c2bd962854e284654a8a159bee52284d30fefb5c857b2c48892a76a72e50257bec32ca748c7c8f862a04fe57c4d56fd)
(k 7 12 0x46469ca4464d22c51914e89b4d23352462acb928502174814d48c88ca0df6b30fe5f919344bf92a6b235893b2fccb27e20e46fb27e57c4c3b9962ad235090d5f89731da3354686994f7da472912e598a7bed19a692591ac432ca134cfb2ad23354abf42cca711aa108155a46959482552e29e955597e4bcab50a043b9a25f8c78c9e28d9ab3436a5a3c5226681197da9de24651355cd51ac5)))
(br 163
(br 95
(k 7 12 0x12e857a8a95aac40e6f55895626af554a34344a92cd0a23486966549e255a15ea6285893578c356a9909aa533f48d0a2532507b2cc8a2cd0b3566859a058a9117a2ad9a2f4cd3145e98af1969293144baf64a334a925dea49458ca4929ea2357aab7e8cb1973f2cc9987b28e76a5d361a75)
(br 87
(k 5 8 0xa531632cb10d1ea7ec647aa1af11354694aab8992d25258c644d51a4b51958c359683)
(br 63
(k 7 10 0x16c789ec41aac5c92a6698a52894bd4fd14a24a7755b14588fd3d6361fab1296529512d7aae4ea0f54caa494ad47e8957aac446dea255faa541bec3c59a4a8b50cd3aa56524644b48da0d2af5588975e8fb2aca6a7a830f166a454ab3)
(k 7 9 0xab25cb71d60ea7b19d56770f54192e3bbec10ef125e261428721a97658518b954a1c32dea78a5df62cc96b2c9725231cf19aa5afba78232f578a1b1311986b2c2e552172c53f4cb4b89aaa4f563bed065f))))
(k 6 9 0x425250a72fc7894afb8c8ab464f126a8da52bf0f12066a52bee4acd09da36bf9a92b0d0ab8f82de971f6994d12a59ca63214b4d494408a72554b290b33f8a957cd5f6495291522a4da59cd57efd))))))))))
(br 107
(br 133
(br 105
(br 82
(br 71
(k 7 10 0x24f05036da5eafd1fa4164e1395cbf4235831520b274acac8e9db2123a24a8576a421da82a163611af529246bb67209b94692ed2ab118a895c144dd0aed93b444d4953466e2b325455291153d66f4d36888c54f5414fa0a34f252f54151a1318d9055cd3dfb03)
(k 7 11 0x1fab912a5ca5c4ad2140d2f1f03ecac3eaa52e1da7ea04ab12b7eae5160fd83a2c81a5e3e5f0b90b960a56562e51d156ed908ab6891b819bc8b9a245c8d4460634495949028d8fd14f4151a7ec0d727f0fd418f53f47e906b72929b8974194d0216c3b0ed449251ea82d24fa5320a3b5128c8a97a8adc54a91da8568a0e369f))
(br 90
(k 7 13 0x8293522a82ca4db5d1621568b1112862a60a7ca90b960a0e952e8f5047afe067aca4b936d348d89f9b97247a0e2549f2ae0a252a0c0dea8d1214a94510f1b2ad5223c9522a8d9b53eed11e44844bb458a228d5489198283ac52a1f4951db153053f0d)
(br 118
(k 7 10 0x11eab115559152ac7ea128aa565646c751569590855c8c3d4a49f66e8d9571568a843f9560ee930853ba5c8a897454ca46cee958682927d8aa4ca111b9891b8aa55a2b126e4a893c3521ad92f21c4850e46cea9f1215089f4492aab9194548419dea8112aab127484ea2432f4ac352e12a68d3c4387d4b90d205172f26e26e8b2361abf0fa4dca491d9a9d468a15422851146a7e2aa9)
(k 7 11 0xa912e304ca12e8d087076b7a5e5f5583ac4869034c9725588da1a5cc0cd158868aac4b89346cda3e8a2b061a45c49e8a9cc360eb14ac1411ec14f88aa555621a8d040cad2e955c88bc742062b3512f23d071729740932951a24d5824ad294d62a8d50bf412981adcab4c9823f48d1b47e91a4acac408fd4c91b030fd9aa528e91ad1508a6a642631b9aa3486a2a1a29f8dc7552f5))))
(br 129
(br 130
(br 155
(k 7 12 0xa50de3f97e9310a488bd2d4fe2cce62244a9cd829f14a1a2952962a60a3c3053e1f4478fed152860c347d4a84fc8cb30ce9729447b057a2d44b93e47af4a517e4fa1b232a284d344a93e2951ec136c9c8683ca5ca55eae45a81cd3250a1c932129f91845a84254dab18a8b52c52e11e5ca7c23d424353e6d60837a2c9712a689fc9f23d4a8d)
(k 7 13 0x14a5f9732512aa297217eb99289c8bfa2c6c588975e8b14ad444b8974f89537b061b270bd91860ac44ba4f45478bf1665f9747e9bd2311e50539234fe1fa46a7cb6918fd37a96362d433a36b116a4a93e25d1ec1869230fe458f2b325c50962a521ac15cd3c5896e5e82999697196a50bd3292aa0b06523044f8dea58d9512249729e246a2c1868c1292ab99697282a4a95731f))
(br 90
(br 134
(k 5 7 0x993fc8c88888cdd6e8b123589350bf4cd16231b11e94837a6c9723d6225c26cd29f23d7ac1)
(br 94
(k 6 10 0x5fca53713e5fc6c224975fa6e8f2460f2849fc3c9829f2fe6e2c511306521664d9fc599369f24659afe364dc9726ec113760a951f25)
(k 7 10 0xa53c9834b0a560cdc2c58246cc11b5210c194d754a7d14a36916608b325c58b04e62946d162c147d349b850983292c5113e9291626088b88cdc888b14466e8fa689ba9f1b11b4248b9bc448dac42e4954fb051b1513723e9a0da60a3d1b5282551f4d588a11f6522c48f0f245ca44c52958c6d1af5)))
(br 95
(k 7 9 0x98c6c549355ca341f48d5084d66e8d5488d11aa924659a1446a5d62f526e156aa2e50a2e68a2625ca4dfa0cf231164dd0d46d0ab3137338b147a5e4a26c3f92e45dac4deaa448671fc8b59c6c449374ba3e6abd)
(k 7 11 0x45458952f5043aa4aa2a4ce27d830d17a11f3716240bd54b1929e1628d7a8673061a2e45cc94869736b1728683cd3e4a5319d7a11ab126e6591ea505a6be8f92af6329723211f4d4a66e12e8f2944a4a69519aa52a59b9b49ba9a16f1f27e527d1168d7a9faa1))))
(br 141
(br 95
(k 7 12 0x3fb442862a8b0d10fa46a2d4211b0d3447f5893509aa0e8aa35630d16926aaa565a21fc8b116d146c7552f51665c8a0b440ce939756735508a0c5d35344aa93141e829926aa0a3552fd08b4d51a44441d52b120e2cc771fe469986ad455888a6d662229aacc59a6d6a554aac1cfd5489b23a7eaa440accfe4c44d51120532b341d16bd)
(br 130
(br 134
(k 6 8 0xab202b5033a6e5e2d4d14fc8c1be769cc1c22c7f4a837ac4d1429015aacc45d624d92315134cd53ec1)
(k 7 11 0x3fa944292f52bf45992f14f3fa7e462150152af45c96a5286d136fd608b94bcfd59838a24b329450d3623d4a1128ca0d3ec15ecd42ad1e11a5a9753e3f52a2f4fd9a88f14913e5e2e53e1ea8347a2c5045ea0c4a8daa4a36c27a86d2f49511b37a79fd4b1720e0e68360a4623c6f20eed50883a3d6220c6f08550bb4214794faf5662f48d55823c49a490a8aa2c938a0a92bd4762e524de469fd4ad1))
(br 90
(k 6 10 0x2954b7aa6a8d22e9aaf48389f91ab29aa230d1662851213f318a88925eb38c95b13e4c4ef4b48cb6c664226c52d171f08b5488b4d88b4a9bc53d667f26e8f22238a7e1aed)
(k 7 11 0x1530d2f43d66a2a61a5ea7c5494a242a511247d06a9768295074fa0d7b1923a4749b8a946cd410a9f23e3b177a9fa465250d113f198aa4659cd491c85daa121a475252957a2941668558c348694a459494d4346470d13f1d54a35ea295fa0d145cdc5988aa2ca94344551654b466e9f04f19e1a284a9254a590d3c21a9aa2d1252c7ddaab))))
(br 93
(br 134
(k 6 8 0x19c5ec65629725e47aaca89830514f11e4065f633388fc8c33a5d07a88a7a3e97a5d1524288c1d16b5)
(br 94
(k 6 10 0x8f0ee3f9368c9294dcca47a5c4b91e3054b050849fe6e949311db0713284a5d1eb5091a548929484912aba5e3e2620ee95c252e52a5482a265e24a8ea576922488cc51eab)
(k 7 12 0xa6bd4284b18aa126088f91f27a6c142c60a455095096a22a8f55bb4478c14b8a550556fd045bb5421eb372e45cbb56a3d48abb4fd55aa411eb529eab76c840de47cdcfd045c566eed509274a42564e4566e8f828829fa76a5556d1)))
(br 147
(br 75
(k 7 10 0x11d2d45cbf427ca99b85366f2b5cbb45061223cb941d8224a41d2ab9173354f8b90c17ecd5670509f4be6a1d45c9954511f3503c8fd73255f9253b56a504a2b044de1223cce60cd60abd0b17697a12ab1828bf08d82ac45457e2c60abd0b14057ea8ad4ce2f4b514b545455e9014ac15830d)
(br 57
(k 7 11 0x43486a7c15223da24553f3776a84344bd0da9512ac158860a3c4dd1ed1508955989585ecdda3091667912a5e9354344754d9bcac9ba3ad12830746b053f0501be0aa126566254bd478b31db074244ae0a83b053eb5)
(k 7 9 0xed2f50d1662a5da2cc8f5eafc5c97a2ccc18688f2e50d76ad42f582295a22c4b315d598d194a94ca3048ba9424ca560af44dd4ad147860cd4b314a5992b60a545994abd5c89f16a8912ab313e27d1a5a88f4ab061b05)))
(br 153
(br 75
(br 95
(k 6 9 0x1372c5da5aacc19dda3b66e5caa41d5da22d1a5c87699d6226a0b46976a22672228b5ac34839373290712f76949839fa6786867424889dab547972bd)
(k 7 10 0x2425ed048697b37065bb66e908cb869373f4ed484485dabd1473b56b0d47d7c4a86722d520ceed3f5662330d838793047a9faa91dab3658ed16a76c8446562444ed5ac345aa32bd47d3c7a9fa768ed5443b68a5ca2c7e9dab39a8b53b642172ed10955a8a5ccd57a2a4b12d48ca2c8c8bd5ab061b2f))
(k 7 10 0x3d4ed0a53b4de085528d18abb51e07ec5d4a8f4be82ab15211f1d528a92952f14a8f7697b19252869722cc5ca96965594d2349bbb4889db0d378a514b5d5344cc349aaf486a0e4c5159bbb51eb50a97696a3f4ed2d4889dabd9890d3f49b942ed11186ad42053255af5661728d3d4b521a5c833a2268aa468a866eed8a85e96b290bd08d76aa45ba66ab0d2e60ebf))
(k 6 9 0xfd11684bb497a0a8ea4a2fdfabd1824bc8b305fa2fc5fa3c4fcdc769fa3f5664657b2f84cd4609fb0d17a2f56a16a734343baaddb21)))))))
(br 129
(br 130
(br 143
(br 82
(k 6 11 0x1767f1968b17a1828b6588b24a9b09b1f56e51a7c3e8f63f9634dc8c45b2caf29069cf5ea1fca72da6f1b13da497a49c1ec77a4bf48d2dd4211a7758845cd48d08d45cf582b9)
(br 91
(k 5 7 0x284368fa2849939869ac4c186ad4659160dac1948d13061a0b6399829f22d728d)
(br 145
(k 6 9 0x4d4d313669b1c6987d284699ccb95acf4608c14a8c15a84d9eda70d1356383066a69cfc60d461a0b960a849b94e65d467a8d2323066a27cbb26c1ccc7539eea2bd)
(br 154
(k 7 11 0x4baf471244379a629c5fa6c913685c92a3db4d2eb113f22d1b2e89b22c531eccb46cda1d44b8e49905d48972957e86d0da551728b46a844592228c5ca7d1a1bd6b13623546508a35cd7c7614e5096a6d172fd14e1bd36bd13e518da5ca36b232e2ec1)
(k 6 9 0x46b044b982bd08d4fae44d845ae51aa109757e4e29dfa29da612ea727e464fd14e8d9e845a3682a1b5974af834cfa97a9a522f438ad41b53646a841428d9bb06b20954bac45e982a727a94a86d66f)))))
(br 159
(br 82
(br 120
(k 6 9 0x494899a62469b34e9222e7f689f43b9379a9a28d2da49434e4b6fa692b44c5b9254de6a69c5eba6d0afacc3b9365b92a26fd)
(k 7 11 0x46a2c4a97a369fc17a7f9187b22c3e92a7f2962da467705ba7cda7ea44af2913e34c4aa34fe17c2c4da7f328318fe48d373d0b69baf4508a727cb6fd1ead32bc6c1fc8da592e46492c45a624b6fa69291a71b7a849d3d236575f2b65086b46c5e6e8f0fe1fb25524ee234d33f69e2f4fd9587e96f4910b350eeb10eec116e69c467ab9))
(br 94
(k 6 9 0x17e9b1763fa5c0db5b1fe369f13e2549b5a89f24a9b5f95c4d8bf4b88b25438a6c9759994344712e88d25c6092eb117e719a81ac8b8b9b4bf25e228f14e4f92eb9)
(br 70
(k 6 12 0x25c434f123d6a5c8bb59047ad4b136cd44f8b136c446083066a1b6228f3c56a23d620b645a7d726b16e0db1113e4bbc56a44c955889716e4ba7d727f1a234c369ac7b478a105bcf646d178972a7)
(br 90
(k 7 10 0x264a11328f2e49396ef10a1222954788f1e43fa5c9a9e2990c65ba867a5d0f53d96e2849b8d84bc9c3da369b1424dadde25353d34caca13350f6459365dadc69c451e6d2da23c578c89f25426c9f8d91e6d9389f2e48f6988f5b9f4788c124a56636f19a9492e45f182b0ca6460ae4fc9d190e21a4714fb4e221f48911236a656f0d)
(k 6 9 0x8c96ea12c41b50d9a93534e4614ec1284ba11b599742b94e9aa842eae5fa8504f92c7d08f9397423cb92ebf5421747ea1a3488f2e4bb591727d4b8a72e486ac5a695)))))
(br 167
(br 145
(k 7 12 0x50a1c344868691a69a5c86a6c5e94234d6252a4c9aa4e0e663af4639e28da888d254a569a9c5e8bd3045e9e4e21e2a518e9e9e5360b6a71519e9e4c1468952d478a95a69f06b26ec6434bda88b969a36bf2329a8b52c4b917279296c64f5198d852ac452bc5a627aa513d8da6e4caf6a27f)
(br 141
(k 7 11 0x1151a6c11423f53e2ccfe182d3539742cdfa1275a943592a643ad84d92ab33f87e8fa9527abd54c305a76b1820e2b31fac15ed654e6f27a2a2bd59a2b111fa6982dbf4ae1ea339bc4ecde5b0b6d3538bd2cd77273591663ecec16dfb1708d2f6ee2362f3734cfea5)
(br 147
(k 5 8 0x111196add8c65858d7d17add442c4b5adb4c4f41270d4795137d6ebe11a37c34dac1)
(k 7 12 0x454459668a85e91a936086897a459fd4b3717a7e94a6982f58e869bcd36087f18252c666f2514a2f4a504a97b515983ebc54a7f0936085b52bf429cb952b4e4a4545cbf426e8d34d7208da89a67f78a944483fcdd4a13733a362a2d48d60a3e6b17022e6b5d888235625e9726708f9aa2cd326a1bc8d49b061a4d51934c3e94a34d2b4d14263847d7e6e57d728d0c75094a5cbf62b2b))))
(br 139
(br 95
(k 5 6 0x519a623d173b109518449ad1e2dc2266a8f45d6c3f8469fb351feb71b)
(br 79
(k 6 9 0x659eb2518f1905351b35a59a632c35cec91d6efe22d2731c8491660ae6bf3d0b50b650a94c62d4793f83fa943fad56e8c87906d57e7b152248da9449b051b37)
(k 7 11 0x4ec2dd662d4b93c54a3f478a95139ad2c448b7598b19173511351089a8c6d4b370c72e42266af1add7c0b76095f52c941b542534715a86d3d50946cc146cd69603a91b35adad4bd0fe4585a9fc36a36b6a50da5e89346b041fd6a22d6e292b0cd55f46c566e8f)))
(br 147
(br 95
(k 5 7 0x10d344bd0bdad8bd38a24958afaf6b69729a919091234fc6eb66d0852657ab3)
(br 79
(k 6 10 0xde1e2a53c8b38d86f6084db04369e2a569cec56e1a58c78d6e7b2304f64679304d64da5634c35b0447c26b62e4a5305975f)
(k 7 10 0xdaa512ab30a13d8c75da5c16ad311ac186a6c10d42a55622269bca4f152a4c2cc8da94de24729166c72e50d12a1363dacd7a194f152d446397309af9fc69a7634c9738835b066e5347116a52b4c5298337b78344e244d6c2c52a1b56b4d196b19a6a52829ca7aa69393885a9acbb32e6e2346f2dc1b51a9386b06be8f)))
(br 95
(k 5 9 0x1168da524551e2cc8b8c88b5bad422b2b84a3645a3488a3624e461fd66bd)
(br 175
(k 7 9 0x499c48aa468d0a349c641f516b7176284a5339192359614a8b5b9bc30652294c12de4a2945d88d49b0632464b712635a362a8f24a4669a2e5660cb58d8c5ed445ec26462c4d18a8b32f45ddfc68a554a7f)
(k 7 11 0xde5ba36a522268c542366a2356e5451b52ddc46892d35159a8c114ad12f6322ec8b5ba3c9192346d4a48d1a46d230fe236a5236c14551b6f1ea5e8fe22c36b051a939a860ca452c944f54a2e5094688b3ec55235b8a52f45e94a7d14a5ea4e329f))))))))
(br 136
(br 94
(k 7 9 0x2a29b2a4428aa8d0670cf3f23d074bc644fd1b4964e1c4388f3258c91b12e8f0e3192ae27e3647cde6ab5065a28a2aab372e50a5a8b51169710a2d4e2b316b56e7e5f9a89f25c195099aa4e9912e45aa42056691a6e4abf)
(br 90
(k 7 11 0x27ed30a51b66e465669184ccd4a9246699b67f3d14f26a84cdcbf3988c9747d2545b9b51e14a1c5525d14a6d24e549f5e21cc4c93736a3da74d0b79181a69a2948f534da2e48f2551b3511a3e88f36ade6e13e1b51f4724a5ccfc2fd524793f3769c543f91e4d44ccd3194584cacc2363293c8e3623425747a6a532726e5fcd43491b199f80f7259fa6c0fa6d9fa7da70d)
(k 5 8 0x4dd6e8d09f23e8e4f48dd567e0da1f5a27f0fa9f08b9da3e6ed327e1551b0d)))
(br 94
(k 5 7 0x8f8ccd41fe364784fc6c3069622c7f9ba3e6ab50369671b92844a3c264fe2a499adc6e6abf)
(br 126
(k 7 11 0x1828d02db2e52a502dcd50a214f51eb35468519ac3fc6c0eeb79f91e4d69e8b14e22cbe4d41dd6e53e374b3f8429e4a725214e6aa14f96d4af1092bc51b4c88b15b9ac6d1abf046d4224ca75ccd51a41d324a453d16b926af146d4ad3)
(br 122
(k 7 11 0x4f427c8f319521b56f37094d34fb1911626a2a47fa6a94da2945354b192a4faf11e222ccb5b8b75891b3c47887f47adc23e9b1952ad44d542549354c8852367d58afc2d523a08a12461974d9bac62a48cf12fd519894111e639020ff3b4fde34d8c8671ec8b2dc78d445196e294f22dd174b46c5ab2e5232c509548b4242a916f107f918509b57e78c6e6a8d)
(k 7 12 0x16e45997351948f26ab94a51b16e1168d2de6ea129a3e89622e7a468ca9488b5c89f8db4c11f5b32d6e698a12548f5891b0ff231525b84d5168f46cff372365cb4d4a1973707d4f97e404b13fc6c60ae43066a183359ba3d1a1f41f5464a8b747ac49a88f9dcbfa69235667a990ee2a4b7464d34588ca2d3e116f12ccb93f826a484da7f9ea333747a964ab5))))))
(br 131
(br 130
(br 141
(k 7 11 0x2353f2313e3f4459468d6897abf146d313e2fcd3ac9da27e464317a2e89b27cde27d4a1bc519c451bf4295a2d3b795c4f89f1170d0ed4fb1d0617a5c9365094a8b378aca7c51b44bd5f959295a71f23e3d4879fa4621a95345a6bb)
(br 105
(k 7 12 0x14ab907eca48f12228afd4b58258ae6569516226d6a2d491ac52b0d07524d2a126955c92b24c4ad269558b1c4682ef2d49d23ada568d25546257270e624d8e955891523c89a4e94a461f48f95bc54ad1)
(br 93
(k 6 8 0x2f478b444bc3425d2350936c71292e6568693b48d8f1f18e31e763f52725e568f12e479138c88321a954d84cb456f3f)
(br 99
(k 7 10 0x2865e9fa2c8f93e2cced11e1ad3e93af8bd13eb9126a12d824d628f2221e4c149a7c4fc7d060fd49d7a9f086c9d26b1116a137cec4a97a768498b978cb449ce4588935cc551a11e4fd7c1c6be4fa5caf9826f938bd0de9529a9cae424d72255676b3b5fb2b151126f112739468f14d86f13f3b0de4fd6e4f23)
(k 7 13 0x8d08f96a5411e8d9688d78b4447d1a5b888c35361735b1731f1726121494973397e8570a57e96e4da3c5b91f46ae62a284b916eb522e89a5295a95e225286cac16f0d2e6765b0b94f9a2bf5195b13647d1a3b4a57ecad2f3f17a688b93444d8971366f1829fadc364617e4f91ed19d96344c712542192650ae423da21c4528eab94f84ba3d2aa313e27d7225c6f4a9ce5727)))))
(br 118
(br 95
(k 7 10 0x2a4d1129a48e22535b45886ad4a951840952a315f96a2d722a4a39dcfc68a1a34676514a2d24a29c45aae6572705e88386a6d2e14d27f3b4090d3aaa4d15188cb4494a1ab5222465022771986aa48c96a43552bd0bd96ae51733)
(br 145
(k 6 8 0xa91529f34443537330b94365ebb0971be1a4fc9c4d952344bd4fc6c1627126c4aaa52e2c48daa51ac7)
(k 7 11 0x5ec45290bd95c245497b2709b5e9531b0bb9f8459bd5f9585dca51b6885c98ea92f4688a95ec4c27d8e2557231c18d2ab9af888b1cb95ecad2e0a926e668dacc8daf49d97aafcad6b2d09799a362f4549d44ba148d84b9533346e1ab5388a5284a947c4367ebb08554b1c31e3e22c86aee7f3313e18f538f8a51559daa67f1b418a92ba549764baf48db462719)))
(br 142
(br 82
(k 5 8 0x5cc9c4fc6c519762ee2693c648988b46e2e22ca9a0c37a6d1b11ba0ae5524a51b23da2d3)
(k 7 11 0xbf2e45998e5493222ed340a84509a2549721471bd5268afe362a5196385cb1c50b45a68d0b12358e20e360715096251d2d54c6d7e0d14f8bb56d531b9185ba6463a841d58e21c8d25a7517e998daa5a6f509363820d3e26d52c72ee3227e2e65665177190549d58e0eb5b2ee4f234b85c9528b091a6d0a48c8b54c6d7ebd))
(br 136
(k 7 12 0x639764fd2f4512726d2e9513227c952f51e255451f44fd7abb9492734c8d17646aa572b502a5732d5a8bb0a6c85179989b9fa2c0835daa67e4ad3b2dc9fa2f4345ad5e226ca91214ad1778a95a71512791832aa49796893841aa49799d16322f52b2a21bc9f93c8d2a4ec2e65a9589b2a646bb17a4c91a3784caa48da885daa41a48d78a2d6e1764baf633331519984fd6cbb9189f2ee772708d54b4d6b0d)
(k 7 13 0x17e78bf478bd44ca52b52f4215e2a51fb1304cade5a296322dc853d4b508f7ea95e2132b52f57f3325a7e88f46523469e212a8d2a44ce1ab70f17aa95235a84cd1af5252b55fa8c464f17e854a3412d41a3562f17a9195eb1c2a4fd2d65a0a546c550d0529628d26296aa506f512952bf5e21529f9187aa345e9eaa92825ebf57f1b09511aa112a997e9294550d5a817d7278cad1b12a2e4f145bf54ad3)))))
(br 130
(br 159
(br 89
(k 6 10 0x1da851da7ea94b50e24d45d3b478a95fa5ba2c4ab1c29e8608553aae5e971725e92e22d1b1ec8da252b4a820eef1b2e47e8da68bc54a7f)
(br 104
(k 7 11 0x1a6952857631d0d4bac43b50a2652a43491b1d1aa30d38d88d7883fa542d8968892e91a358ea7093c3445bc51ab71433b476b4cfd4a8975e8459ec8925e4bd4e435238fa5d1aab15634c7f7889722c459fe6ea5)
(br 94
(k 5 7 0xbb1762ed6a991724658e5da9c8da6ea507129438a25165daac5597695a322ad0e97)
(k 7 12 0x55ae4a1172559e2b513778a945c8f12256a2c455a345192e544b74cad4ef0d0a33f91e234fd28cd3162529fec211e3f8d31fec2b1868b91fa519a6ab0e22ec97588b160c34ee28cab1830d4483f5465f1fc3fcdc2228f5a897588fd559c656950c11dd2b1424b8da28d8335173110a38f94f234688f0b16986d468a17ed8491cac26436ce50d9a8a12ea224bca3919dd2ac7))))
(br 143
(k 7 11 0x2e5093f4a58a555b4c1dc8d2de961234ad2da60eec19389ab06370d0c12951629cab1faa55d8bb22d2ebd2d69785d8a850975356088d4d4adaaed391b1c12f2349c5d91545cdcca14e5d07751916898d91511a52a8cbb11a7ea5c25d1a48d2a1171552b4d561825d1a62972d46c8d8e15f2de968d1831b1824bc9e1ad1)
(br 151
(k 7 10 0x56c59b2c5388929d571b0d193860af455b45fa5baec5092d46c4cc9c45542608c125da2fd4a893aa3233057a2ba9ac5453a5cc146b1c2c51722e891164b87147cad2a10e4bac4a76384a92eb11232652aab12e3c51655a94254a55588d63a9da2d3)
(k 7 12 0x52e1a689419592b14ad16984a542d15dc9c31cb33791530408d8acd54a8b31c296364ad7293ace6e14a671ec11b4b6094aa38b8a5ae42cca5a5bc45dcdc60877305172832b4a9232947b21ac15e89712b15304a56885292b4a9ec21ac12c4b94ab2d6727af9fc506be12ac18697a63863a5c2561a638c75eb04e20e32731e2e10d4ad2a6389324ea55eb0446abe57e4e26a8d63c566e8f))))
(br 126
(br 118
(k 6 11 0xbd5ca5c3448b2a4979f88f08b25d665e9a22948554cfe82ab27e4fd4a4fd5246cab688ab25ca55ec642844aaada2d3)
(k 7 15 0xc118e3448b2cd562841b51ab911ac169cd455af49f8ab8c8a32669fa2de22549aae4f169a9459859aac2b28b9fbc55207121d033f2cd4222c69ae4c125a3c5162ac1965bc55164bbc67e4ae36a90f1286568cb1c1ec973066ad14684fc8f4b98f1909aa2e7e5993f4baad7a4fcd30ab52cee5993f1174b34e2e08b25cfaa92ce56f10d38b842aacf19fc654b1d))
(k 7 13 0x8955ad42d4ab3b9121a6b122a91a84b5069aed427508b28cbbaf9a6ab95a54559a61562ad1b231234bd2ad35884aebe9727eab5852112b4aac56b0d16a2ad163f897cd43a96b194bacc2c56a464bb5592707ba59767f10a5ac652ebd0b75444cc9c8d88bc434d1a1572d88845e6690a3678c754a28cd32129921b115a84465a970a95d92d4b93547488cb516ab0ab12788a3e6a86ad57b01))))))
(br 117
(br 131
(br 130
(br 134
(br 91
(k 7 11 0x1dcea4f9615da84b117e53854a84b917253a467211f3918258cfe3a14258cdd5b2e448b065649c23eb72d2321426fadcfc5cb053e8d037a454e27c4fa457212e7527e3ba4496a7d42d51424dd5b9597606fada3d3eb5)
(br 136
(k 5 8 0x9fc9c6a8af15e9727e6f4aa449689fd6e4e9f23293aec4f97e54a4e2e5a72b)
(br 73
(k 7 9 0x5c96608559ca54e6f0bd23495aa89594976af24e5d89cd3c9688d60c9e529f0835a8713052a26e41ad42389f37906958c8952d4598ef3713e6f2662c62e5993e8385893cac5895e60ce4771725a9829f46860a55a68f)
(br 55
(k 7 11 0x11b1a660c9c53a3229e362a4a129e4e910a4ac55249ca4cfd421833b0a99fa854f1d24e34ca914f94c2cbd0698590b9d8ea959c93f4b42bf0b9cc6c5c4fa3492d5c8a11c52a2548560c9d3e0a79fa92d50a99fac4c18edf44f89f46895235222357a4e4489514fc9d1d14578cad5227e516370b09f93a561533f11f1b4b4ea9521623aa727e4ed50d62b7275393f24e8dce51d85a354359)
(k 7 12 0x142952f45094e8d0955097e698af15f9ca7e93a7d1a430d35391e1c48d11aa14fa144b5275088d48825542469a68f093c2d425491a9f216469a6af17abf218a913ef126e9fa562a447c2e3623c9f13e47c6e4ea1428bb18211e8550c76d65d)))))
(br 94
(k 7 12 0x9f14b29101379390df01216835788b1014c9525d083405526f5f88d071ad94e49c9c11741adaa4a4c2d3f1b13e4fc315e260a96731713e5f858abcbf32841a7c539bc49c58a02a937afe366ac74539721e2af10a9f3885ccad524b42e57e2e5294fcfe4f11)
(br 139
(br 79
(k 6 9 0x851e2479722e4968d0e2469394648d47a4c54c444690b5c8a9235e22a49cc2e36a50166c28d5c9e24bcadcb4adcfdaab7)
(k 7 10 0x17224622272b92554b2f23aa70d5272b9978b92446ac767eb70a995849a544a962a59ca3a22a162839ca54a98d86291a5254b394ade2254b76aabc4741f562b7a48b71378c91d85a94b2294b7368c54ac294c52e8a5314db3914a4898258c75662951118b2b07d8c89716283858832955946ce52a8f))
(br 149
(br 91
(k 5 8 0xa50a547d1438ca450b5425cfa46ae445937404b9629aab31a64fc8b2be6e5c88ea8541445aaa9)
(k 7 11 0x1732f69aa431496c9cd34aa3c4a9a6af1722364e54a7c15ea16a836a458a0e2d515b509825ca353e24e629a68f25a3891a9f2bd2a27c4f90a5d095368a6c551a1428d314a0b563a6f54d642e4959795d1b4c524e629a6954788aa548d9e2a9579012bab92548da4e3c4d68d2a53ea513e2bd2a25a9f25a95939a61aa27d733d09f5cd355311))
(k 7 11 0x2e4439062e53e1aa5ca7e232716e6ac649c83793f539ec6c1bc5d5f86f578852941628d5f94e6f8d853a8450adc2245d27c835089f0ba36a8289539bdab1d25a13d93a7c1654a429524651b4ace4ba4a4b5c6c41c44da3142bcca47a94214a950b563a10b2de6696c5496c6c116b72a54a21642d0aa16ac7692b3)))))
(br 142
(br 105
(k 7 10 0x28447a944b95e11933abd4e2bc21542a76a8af232a762c5c1028523e42b55430d102538732049ca7e2166e755094a27eb72bc49d3f86850a44baa76a91f122af0733a89140afca762aa44c89caa51a264af0973aaa446a9d8a284830a141abc0d637ce50239a9c4194e1d4b24de128fa3d4ad1)
(br 95
(br 94
(k 6 9 0x28c5966e85086aa4de09f37c6c58a230d4289728ca932d5440a2227ca329e4e2051185858a23550cb4154d1425d1228c94875a2a5ca92168e214a72a4de2a4428cea9a9d02c5)
(k 7 9 0xe2434d19b8b753a8468ac446a1a1169f9d4868e68d9baa46894e598b34356e10a9f34442a054216e9f23ed11378596f0d4c8d11193a8cb45086cfc38c6ceb5554b344c89110a995984c8e73746ca0a3281548af05d1be6ea91294dcdea3932a315340a9da2c5))
(br 140
(k 7 10 0x1bcb7549d48d15e5492911e57a7e23e13378b8a724f2914e4fd07450de116b14251e216499955f3768a942bc4ba9d0259952212a504b8f28f53a35a2c511722e815289fa0d5245c27c8329e7ea91530df559fc3542d5)
(k 7 11 0x2c4cd0ca19652a2af44c97ad506f908a723481688d50a740c7c53a566f5eb145b91a8d99a1672715b37addaa11a42d0b170de4790b2355f0d0a746b443795ea9081428decd0b737917216d147868a2f0b57a942ce4e06f59a1aaf858972bd6e4fc244a79f9bcaf54b566ea1))))
(br 136
(br 106
(k 7 10 0x5aa3c34d1e49cd34bae4951a61533f5391e464f12a4bd2d55e831f6788a796a442a5e25a8a97d84852b96a54bd4baec17ab928e9511a38ad65a2073d4b42559b0d8c8599c49fa0c2f67e8ba9de22f496a7ea8a349fa5b192a5f69f)
(br 102
(k 6 10 0x12f1bcbf21a11e8d177274aad48691e11e86ad447a8aa508fa2a1a954f9771928a4651efb0854f84cad4a547828b0b4fa144193eb55f89ea8a852954ef1)
(k 7 10 0x8d9dbec4bd3e27e2e11e832e656f10a97d92b788a96989f0e2b32562329f8ba565ab5145788952d64ebd0329454fd2742d557e27e96a4f4512b5f9274fa15e22c4266af27cbb4b8af2a507194a89f13f5b12e27e49e5a694fa542f4fa2bcbf27e93a7cd2162872644b64ebda2a0c4688d96ae56b0d)))
(br 106
(br 139
(k 7 10 0x4352d15e47cac54a329f0fb8a9154248f08369abe562a4479063352a53a7b194fa9434cb24b4d30a78aa5af14888ca5b5b23278a9d3eb7142488a92454e121455a6314d396c7d2e25c78a5a910f18595269a0d5e3c44abec4a94e41d7c789f6a91314a5e296add3f47)
(br 133
(k 5 6 0x1e28caccbd0a3a0da62ec51d5e8378c8445529508a124e94a45a62ee330d)
(br 148
(k 7 13 0x28486a4447d2e25a69c34bd5392d3c4d35789121aa137d648697a598b34794e2cd2b57a4c3c4d39091f1228f81966a50b3629a62f446c354e4b4f11425e92a8d0bd78b14d357d1c3794a28f1f1bcfb3c4e2147868b928ecd90cb440e2afb14ef14690d0a186a4c81a96329f047a9448a860624422a81cdd22a1868a15982861a90cb486c64379665388d50bc53eb7)
(k 6 9 0x4b56a7d9a7091e269a0715464284b34b857bc45b9322de9ad3958af23c4b52a5ca5d760b7509721c52a971424ac6450bc53f21))))
(br 133
(br 134
(k 7 13 0x2548fad44691915ed34a8952fc45a3d6a11b371a695acac43788b4fc5d91660a7e9547840a549ca355e304b72bc418ea6f5a8b51168d07513e8d3788b5bd557e083468eaa1142b51623a95548a55a612b334fe33291475557e2bc27e8590a4e9f2729388590afde2bd)
(k 7 11 0x9f4642f57e264bd13ea578c843c54a1e26991915ef134ebaa5335a20b923da620c9f78a9469841a95e329908af08357b4c5254aa3894a5ea54fbc62f151322fd6229ad11e3178a8699e22fcd313e52bc67ed10cd1068d78c5e52f5))
(br 79
(k 7 14 0xb923ebe4091512ef5ac82f4cd2d4f58fca45aa2a4bae68f2d05cd45ea14e5c99e2afb0b5868a3a962a24d592945c94f477abc4455e2a90977a90d23d6a4fd291eacd2d4a578adc10d94add6a6694b19)
(br 91
(k 5 6 0x434d318a23e2a3c5ea4fc8f869d478878c554a253193c58a91)
(br 163
(k 5 7 0x15f17c3c5eaa91e2c534c948f29688abec62cb45ca2ad38fa5c869ea3c5520b2f162850c55a6af)
(k 7 12 0x1264094ac51522958b150814ac34334b516ad311a2352609146a9c2451aaf40b165246449ab2d311947ad56229ca91e2c55e91908f2bdf62bda71552ce43d61229af134e2a1a70d1a681252a58f95f2041024abd563591ea2562aa51e25ab151e3d50d22a86aa4969e27d88122aa59bb1414aa18a89586b4d5f2b)))))))))
(br 139
(br 79
(br 125
(br 94
(k 5 8 0x49505354428d12e5469792b8dcd44a9aa4460a46ca71e28db44b99aa34a9)
(br 106
(k 7 12 0x28c47ad4a905d559fc88a8e3d66a24e8ca94788cb2e51b35a68445473ead465a967a7908aa4b472964e081a69399ea963220429d4a5c9651a1745394a5c96a6d14a1ad96232a5538f55ca366a6729e4d4f54693513f53aa67b1b12a3f94793a323d4958817aae66b2d11907f9ec6c4f51933a954ed3)
(br 122
(k 6 9 0x8290220678d354b1920aa913148498cfc98c6ebe1e33f4b63219633d1ea28d11b4a93f4851b13f46cdaf15288f2ac4fc7136ae45383ccb572f12a2a3c6d1b35)
(k 7 10 0x11b4d41f5e28d9fc78aa49e8f2579394d53d8da344f54ed3152469a62651129452a9b2b14d52c6423d4b3d929294d425632698952e66b1196ad426b591f56a4654a4689a92b2d2568d05724d6a29ca12cd4b3d8d88f2544792a5d14e8d5583ea5a46cad7305))))
(br 101
(k 7 11 0x25e32a5232d519a2848d11a66c65ab030d52e6b62dca91a23549eae6068d91852a5c8d8cbd4529524681b48552a8460a3422cc152a0d1e232a111ac1868951065b952a518241a35720f2548af1e542b7445ab05)
(br 143
(k 6 9 0x172d52168aa6ab51358ac8c23dab19069a332d5a8bd868546564b5128d14ed3040c754b196ac241728d81a1623535968a918254cd441a526aa9632535194d435a8e46f5)
(br 149
(k 7 11 0x633444d56a8f2364d65af512e4697a4d4b76a8bd26b0d918869c49aa1a7a8e28d2dd6a3d51d434d58c86aa546aa0da7092323556e46d2a49c2f4f22952e46cd4b75c854a6ab910a2e88d1e526888f5528b99ac6d06354b91c51b4644ba37352dd662dc5088d529192dc52cd4458ae715a91c8c823526c19aa0d1f05)
(br 89
(k 7 11 0x334d519af52124950d859eab507f142b77acb426a855e9355a9aa354cd9293521446d0abd0692666ab58684750a4754b0b14ab77abc45e8833c54a5cc6a94a8929f0d085ac91b52cf64e24a5d0f22d51e93296160ee7ac953d1ea16a52cf6e35b0f25287f25a608f2b9978c11c51f4f9a8d55bc142ddaa4352a2131d52852a225d4356a1ab0316a4292552bc59b19)
(k 7 10 0x1352f455a3278c0c19cb746e4616f234654211b3511a52a6b0378895232850f242a3556f508f49d1b9e878a945c9e28d9a9352dc46a3c2d8f169a9673051aa7a84696ef59686ac24294ce5bbd6321199ab3496a6b0d0a53f9524291b9a83fa356ef57893d12a1fcb75287abc51b3511a9f91e498f1528d55bc760b5b))))))
(br 87
(br 142
(k 7 12 0x23c77224d12731952854c64ae9ddab371a30d1e21428d2f6b984b34483a5a3e6e8f8a11426a91b1905391f3711f2b46bc61af5016ea18a8cb4bcdc53b4c9b937ae8cb4bc654a24268922a52569ba358a1a69924240a94916ac246294a2dca5658459528d2f43c91e93196b71663150b3b88b1de922dc8d3697a32d52a59b862acc8f1525e89162d64244a16aadc4cd159ba3678a965705)
(br 149
(br 125
(k 6 9 0x47a36950b12052a2a49546bd49ba3646dea464d32a64a4d450b4e2aa50d311e8d4aad48d91a2369134492bc54a15d78c9502c50a98d8834b5e2bd)
(k 7 13 0x8d106bd16a26e8f162cb46878d352e2c4d51428d41bd42d66e18a46ad46ac650625a8f12d4d56a6288f4697b370c52de5a5eb549aa325bc352e2d4c53546ac35a7090b5315665e9a618a46cd5112dca52cc2dd8a4a8b7314954ba3d22174bd0fe8d0952f43fa3636869e2162952351f3514d4a91f1107f8d84f6727f4787f78a94788609629547a4d0705))
(br 156
(k 7 11 0x2f48ccdc3457b0d17a295222848324478a956614252accbd11a4996e2342dcee6d52a44236b22c54a839b8a508d9a94a8365c144a414e41cfd292529140a358a4fc4aa3e0a3c53d15634d43151353692a54c149ec954afb)
(k 7 10 0x10d21ab312d434b56ac7c5a94a5e9aa435158dcdc6582e91aab3550d8f88d22a435531b15246b2e6ef510d5984697b0d9bbc41428d12552902c57d8294ee4d52a8f14a62acc6295246c8f4abee0a434c50ee34d4ed53c68e91))))
(br 91
(br 71
(k 6 10 0x26eb52849a96296a5c18a6aa5c4d55986ad6124345292e5982cac29c629aa66a1b377894220b2d06d629ab094ba448286694ab31325893f5291b377894216245c1445c2c5298a6ac252f1d)
(k 7 11 0x869aa1fd7305173090a58286ac1428454a36b70d21a82886a3446d6de2699fe3a21c77081849a62a60a4354f1035b789fd22a70b9629aa508b929450b560a0a58e88ea95227f78acc2849cad67e16b092568ec165ecb))
(br 142
(k 6 9 0x8d13f54a846088d2867f1917a26e8f0feadcfdeaf10a5558852951a15677047cdd1ad1628d11aa529a31f6986889bcf4358e64d40a96330917a2a4c51575b9f91e315262f54b05)
(br 72
(k 7 10 0x4fc8f11924af16288caac9abc59b031625298a2ad2d0ee8d34dab090fe4fd1f4f5196283c4fe1fe2a3c632a523311668a92248f8951fe7e776abec8d8c52a48d3ec4f6367f9f84acd45d12a36a951f05)
(k 7 9 0x3d49e9127abec2a5eb1f0fb3c4ce27a86c24469e2f53ee367f0855e8bd08d8c93578b16062328d3343f87f34e2a66a945094a409520fea5119479199fa04ced57d82850a3ec369515ecdd1a1fd073f18a295664aa3e0b39))))))
(br 95
(br 130
(br 147
(br 94
(k 7 10 0x4048da0c1ec43c6d3f5493f42a9c91a1a16a671fe568e82ad4478ad47f80a6422566539621fca796a5c202c54751a4750a475014ca8c869e24bca3218f12e67e2b6631c65a1c4430732154554a9c9ac2e369f)
(k 7 11 0x99a16538a742a844c8a136c0c868835ca7c9aa1a0a320ccb372e67e1730d6988e9bd2b0a712283aa9733521620d0f3f8daa45187550a5625c3aa8499808a38184050ea12656643458a0c51a7f2b2362e50d69c055210b5910a3ec44b710130cd429e751861b0b0b719e7e4d50d969ad3eb505ba9d223689aa65661473f46c2ebc552c5))
(br 155
(br 94
(k 6 9 0x4ac2a4ba2349faa4de3c4614ae6b1b1019ac2c2a49923aa725c4c899a5ca72728eaad1a67588519334ba349906f8daa60323)
(br 84
(k 7 11 0x272750992c485a7291a167f1d046d42752c61a16f3f9584cc3602b513f1f5464c92b4051d2eb14999334590da883fa4539465519f89caa30d2728c887162244b1504cab78ecfe164aca885c8caa8a73234667e918189cd555114248d652b17154523351351750e2c4aca829ca855137cfe368d)
(k 7 11 0x4647f2d6142851849791a34b70a1184974e51b0b11a10a6710b429d42b31b4e50a8d5085b90b2dceaa12164696f015a9dc4591a36885a84b786836a84868da8d314ce4d45886750a34c516250ade560ce5b9328b14e6d0b71b54e11a8b51b15230326a4061625c4ba642666a0ee995ba458ab3)))
(k 7 11 0x2dd352e45b8389328f2e66ab508d559422e4c5488a125cb79585ca350b2dd3f0304b9cc42e024d50b38a3d6a12e991295ba458ab311a2366a888af1fd0b2e85c9ac404919acceae1559a91d9fc6c4051aab202f1438b94b8f111ab95baa480880a1d521e3014c82166a712228d11146d0ea90f12e66b0b4f9293c4548fe85ae52ebd)))
(br 136
(k 7 12 0x24f2d4cacc46878cac93c0eba21280a6415cf24c9725d1728d9aa7c3c4b94fa02a91660d22aa65064f822461a2c9c8d80c3426a878685b94e4fc35324ac9f5a84c9e21354fbc64f2b818b31464c9532b7d90325b0d2d44890246aa602cd10ba296a4764a11b9aa7df64d6024d5254742664a5a92d9ac040e2859a9328e90b78a7e5e0287470cb554ca0c42a7e1a56cb995bc455636224810c69996c064ebd)
(br 133
(br 94
(k 7 10 0x10151433d564e4e5019bc344fa0219c9ba9aa0c050221b014bc42603379190d4268f250af2a43ca8cab3166e15251957379184b94737137a28ea42bc68f1d2821e2671e29f077789730197880cbc4b8f14f99ca346e4e43484d1c345121327728de31d25e49cce20484a348b51c066f35)
(br 102
(k 7 11 0x910d1489531d092a6e78ca44dde335489355055226f1d50a04419358d8d140e6e47d3f1073551c3d51d68cdd568d26a237471073768929868949572543493a7e064a52149c8688b13f5b9dcd18ecdde299)
(br 98
(k 6 9 0xaf4895281068a025da6a642529badca326eab818ab68a3426527598a3688ab49ca1a3651cdd531d)
(k 7 11 0xb19aa530d0296aa9d4eea11322849920546a99bc744fc8154841c343c69a94a1a9f21a0ef3768c75321531d589f40ca40cde3a26ea99a89f8184a49fa969cc754251c05f8dd65171d58cde1a21d4715226aa9a389499ca99c81de7e9caa63b3768a3429a9959893a7d0181878d348d9a82e6028d13549de249e029908d51e6e26e93a8ea941ac61ab5))))
(br 128
(k 6 9 0x23e8daa4116a99badc1d5660a32aa054228aaa9d55327137468812656622cd346c2e91b91a6424f5d32a0552c51529a84b91b54c8d8a334974d4c51168daa65e4dd0d8f9373c437a4a62c6e4ebd)
(k 7 11 0x4c90254a6abd0aca15354c9628d9a646d3713f42a9d7b2716250a662864208569a842151ab1156234853faa6360a746b44b10ea464d353a863ef51661473723eab688851024dd628d1239bcd44de4268b157b09)))))
(br 91
(br 147
(br 130
(k 7 11 0xde47a84c112250b542651eb51225da562ed4e6585291a7f23ccb4acef031032e50d1e33f0911126d2367ed553886c0596a91724b4389e44694ac1126d3478f11530d2e456e6aa50da07169aa4a186b554e4d446c352d2069a9e5969f0da4f66a1fc78a467e09f489b478c74f223a4ca5c4d46d3c92d4ba458a21aa10899faa5aab3)
(k 6 9 0x18a6a99ab322229c8f4c96b0d1663345ac3622234c5182a58ec04868cd5982cccb78b34b588842e6e8f1e243542b30a52a4a1a887f9f9194fb2dab03))
(k 7 11 0x133232d481949474af6aa84424e6474af6a98a14b4931573050a12d450b5442d225dc144456a524590ba46cd48aa226d82cae068f09f848c5334b93c6021733517222e56a982878b34b514a1e2911d552508f14fb549587f4fc1606cb081b55420ff3d26e479b51d1224bb145491d50b560ab3))
(br 87
(k 7 12 0x12f2b1969f4bc32d3e5ea5709025e3269b44d511e55b144698abd848bd80c745a9a621ab534e021354fad4254a79aaf5f71106aa1d4227f372429aa1b191aa27e6a2257b571ea5e93786c6d0623ad108b9bc351e46c6a98a5acd521055a963a23aab34dead123a80a825aaf469a32285019bc34ef0b)
(k 6 10 0x8c9a69f48c4d632fb1434667e2351986c246a9235e8d16993527a23446a7e6ad5334548bb27e6abd7d90d80c44234c50a2c64d35288d62b4612156bd8090934d190a95093f8c98213ea169bd61b1d))))))
(br 125
(br 99
(br 118
(br 131
(br 79
(k 6 11 0x82bf43caec45505468eac112a3d51541482a9d1a04d9e68b2909b5dcb493c1446c54eab90ea17453a142454e8d1a27582aa43e87144482b050a4c5114b52a24e7ea8a96ca4eabd)
(k 7 11 0xa94fc58a3c29d1a4aabc5c9522a4a7468a711ab911ab10b182a544552d9d86f82aa506136b912337a3ea93ace40d69551a7e478951d4b1139afa8cafaa63f2b05c96253c9c53c651e2545c92aa3105218d6a911546ebe115256733b9fa9cde25229e772709558c644baa45362a23ec69cd7e3e4a49386f5491b0524e4687b54ced5e910fd4b8919d496a05362a67e26d772528aa3258d7d1ebb))
(br 143
(br 79
(k 6 9 0xe72d1e51b0beaf2464548da2505538829f48d9d5a2a90898d8895592e12f192228ca24f2bd08a9ea469b6364ac96a6cf53cae43d52581891a362a11eaca1468a360ac1)
(br 72
(k 6 10 0x15f4d0b12bcf64b92960c14b0860c9ca9b1843a5266a56332d11257d831b18226a6d1835f26b399289748cc182c0c1574d4a97213f9dc6460d7c4a8cb359c8a94648d2632d26e43c6c46b068f15)
(k 7 10 0x952342552eb12a44d95f4aaac4c4f2139af915a3b044dae54625a3451a1e5360f3317ea555657c4b9363f50e454d3afce48aac2a0d1c8aa0ad1549d4548b110ea94a8b925a609a6b127e51e5a51da6a92bcf61743d54e4d92b3914e514cd3d552898d87aa9c2e8e612b199cac51e83)))
(br 147
(br 138
(k 7 13 0x2c4a9172345527508f36a360974a91eb12a4a79f8a329d82910c15393f2367f1828f5887f54a0c9a858a3e5a254b907f4aac441aa67ebb25a262b9346361a2a96985c9d48d60a7c449294ec8d4893eaf)
(k 7 12 0x2a4bb1829f13eaf89e9829f9484a52a539b49f1764fcc45d9062e53f2313e3ab05fb1b17a27d5f16254a0caf4a947534418892455f3b57e4a2a5ab191625494e2a4b1244f64b81bd2a236519bd4e53d729114e5d93f41ac45db449f918831465395e9114e91a7d8305))
(br 155
(k 7 11 0x13e2ec7fafc945994e3053e4acbb27d53210bb29cde2a4fe4f89f339232cc46b0491966a98dc145c89f4ad2a1732346853cfc449a29f1a2afa19a615eb31225d8ce90a372310a4692a4495e414da56442d15073f54c444b4345224f8654ad0cfe2ac47ac44491b19deaa718266abd1a29c53ac5a61a2511a3050673f93ef5066a44bb43971344ea2cc8925556444a4b460b4f088a24ce57ced5315)
(br 141
(k 7 13 0x24454abe28cbe5791f3922a54a7c2e4892cc83549394a4f54a87aa54be28d1e08d8ad64f54fd1c4f9562456214d722c52a28b231eb5f51d527f122244ab20d524789f20a41aa5722be3c9062a5565f1526d4aaec449059e8cd2a4489dc89a285da727719abb939afc642359a899893526b5f4a460c15eaa7)
(k 7 11 0x2ac9fa186d20d5269c442c51e418b12f4a99287f13e41d1cafaed2b190b109dac4fe958c8b9262957e8b12e51a2c5a62ad114143fced53150bb54945334915982fced4f4a827ca37e95227ca93f977050bea7c55720f71922a20c918ccec244ee44d154f23))))))
(br 106
(br 94
(br 79
(k 6 10 0x11744410aa79fc64445198391223cf30323282883a3cf3270e22470778945889170da38c46632d098a6cda8388ca032328a98c45131b0539351a1e4614a89b11a9ac451309)
(k 7 10 0x234212614692d46c5dcfce2ab088a1347089888f142646bb9f888cac88aed012124250612f093a85f20d7680c8e3e9b11a2ed2e8f1114665a4fe36466124b51b2473faa89ba4e8f12396881226131f23282828a5a8ca26221363c6325f1126f91cfd7626b0946c91c9e02a7))
(br 84
(br 102
(k 5 7 0x41ac315083af88355c6414e679ca564952317083cb43fa6ca74888dc7c91cfd0711)
(k 7 11 0xf5444a89a70512212298cfcce69c5427e2e8888c84ba460aa727e4fc8aa1c9729d2220b3f46d074fa84bb3d26a4d4aa13d8da9e222449b9314fa72a78a8aca468390753a460a4c535415ea8d23e3c4918aa0e564b5a4647d075dd448f91f9fa0f4182898c4c1b67229e6213f477a8830fea748cfe2e1225dd3c41d4e9f0ab4eca711a7f4193e5d87f276a748cfe232d))
(br 80
(k 6 9 0x46cd44d67a4d51a3c65a1065f47d9b231364694f27d1f1233f9ac5423440c667e4544bc65394185d20a839bd22226022331522e8911b4690593a33074fa9c26c75a7837cb49aa325d9f8834059ab3)
(k 7 13 0x23e88aac20e6fafa3e495159f8ab2362e3c52d23622a70914054e0fe75405664250123f19558914062e29c80acc8da5a8f8832ee7eab88a545584fcfd4e598ab23e9fa9cb394869a5a46c5449c895396717a3849e7a96a9d020da26bc45988953c5e6a234cd19a80a543f87d1b4cd4daec49d3545ebe4b41c4671b50784a353e11b091769acb63e0fe9123633a7c3893d3f936bb9fa9c9face4699))))
(br 130
(br 94
(k 7 13 0x41d3f0e691c9c41cacb04d625c8392e608be57a5493a3ede48c8398217e46838fcac539114d8b94b85cc7c1366d8da9e4623693d051183848d2753a1429e461c6b29560a7c8f84d9b67e214992549b918b112b1183aec48e3e8d9233064f01)
(br 70
(br 79
(k 6 10 0x5494f1b25c19c17e7b1b50c542e4959593646da2c10d61431b5392746d6312db1a365d8fc1c54a2a4bcd42e62a83c445ca3e3f84da331b41d4f23)
(br 156
(k 6 10 0x57c8dcfc60c9c53a2a56c95838955c88ba373f27e48c5446cdf07548b925583591158b856d4253a44f522aadae67f3506746d4e2e4b1304fe1727f1598d8b933a9e7f23)
(k 7 11 0x1074fc9a8a72a4df270fe29e7f2322229cde1fc1be7ea7918509723f1727f2bec69106f12d424c158a3c88cfcd60a99fb44588c157a544ba4654ae4fe11557d7c8babe2be55942832ed6481a4e25d72172918acd42562a8497311077509065352d4a8975cc8e3f2b)))
(br 74
(br 126
(k 6 10 0x91ac41f5425896b48c7d2df09959d44795e15c609627f9fa2e15e0e4d5238fa0c2371525d23247075093548d1f25d0768846cfe5d60a7c5891e4f89704ca84d1a2c8e3e564a2c8e0ebb)
(br 150
(br 93
(k 6 11 0x2ea6a26c4ac9b3447f5728e471f0d14d891911344ba5f0ba6d54cfc1752e1a23f27c8f1a25d36a47271361755307)
(k 7 11 0x20f591a4b11523fc8d112a2888c13288f8387f689743452e60a0e9f12215e36a0f27049eb73f3aaa5420a7a0e912ec9cd3608a8a6a69c4d270369bd234f41d63391525664e34c93a9f153f93f3442ce820aea10af3fb04d1acc9c6886bb5b4ede34d6b03ada52e8acd5238fcac2a47fa79350f289c8e3e22b3548e4f01))
(k 7 12 0x1190b330483982af38857cacbb2ac9c4ad82688c13462e809fc57b4c2bd5229ca9698d21a691425621627f26c8fa56d31a28b855304d1acc9e9a6d2a21524f943279fa362e4a727da641c8308754a328d95e83a842a67e69a5cba49ca6cac535224fd424fd0758ce493c04de163192329cc9e467d)))
(k 6 9 0x20ea12c447e564f89f8da72284ba166a90bb27c1fe7e6754b442a9a6b127e4fcde9a92b27aa2aed3991a85fa85))))
(br 136
(br 102
(k 7 10 0x46a8c46a9c195021772342a6c4d94726aa74181fe7e83a9c3690a9b5da642ad3651525455355388f115a788a9767e7f59a4459846a9d2226e022bd1f0bda3865b291f29c7f91cfd06a924a2be9a15c47d5654d1d06107969074fd1f8c9a5222f6022640bf3f8caad7695)
(k 7 10 0x2a4ab4644fcbb389124fccb450794fa024fe9650d193989b4049f4b88c97d76950bb9fa3240d192e5524248326284aec9f47d372523e8484aae5091569a17680d3c9f4248fc6e622128908925d2a9f05f4aa6284aee7f35))
(br 94
(k 7 9 0x549194acb432a520a791ca50a233470c1a6a472b4052afd0712ea3291a5623ca9282fd80820d1e4fc9c9faa4538c147bf68f2512a448f12c51e2627889758a3d061fb1f2bca6a628f95890a7f3111e5c9b497262894f8fd11e2e5fa6506547bc60335)
(br 102
(k 6 9 0x2f9527512515f4d9588aa9d2299092ce5424c81ae72a129d1a2729597c7f09768aa4b33a88d08f59a052335)
(br 122
(br 163
(k 7 10 0x2845c92d29a3abf5424fc968b8a5dfa959aa041e4be4b833cfd155089acfc50a6a969e34d06750c55720894193f3f54a3446839bf4850e67d234609158da5a5d4183f92e25d1f2d017d2a9712e8f7e88f1fa9796974eab1)
(k 7 12 0x36cfd31454ce8da5a2ea344b6c611ab91fa2149fa5a8da866d46a8652810974fd0215278cfc548a94492e1726746cdb6346cd412d4aac4fe548689532d4551a534969fa42ac4968970feb37e9d42a2f1a6a366b2b))
(k 7 9 0x2a42e6724f8eaa116627d4e991424789ab4d06b103aa8468832c057335408a68fb2b1a24560e9f405321d4959a25660e8358a54688a129c94ae50a565194e45660f294a883d35290ca4f8b19cd662a12e32ae66a8d))))))))
(br 95
(br 139
(br 128
(k 7 11 0xd31a66d5ccd45cc5493a370511b236222e51b82ad4a68ab46d1a7eb141530346e22cd081518599549e8b39a9e64e1b4b31465513d91a2228436a44b99a9e60613327146cd1028d8d89f0a12e62a8169b54819273c48f3f52e2648d1d5461aaa32a9410da2d64e54cf454c94fd8d8328aa82c9cfd2ac16a9911e819abc49296698c6d5ebd)
(br 79
(br 105
(k 5 7 0x50bf44083ec56360fb1178b14989154c636b50a38f93f25e8e2454ed5)
(k 7 13 0x2d4d52cc599e432e525c9aa4bccb17a6a9e64e2d4bd125299ea810a97a96a20511629635ebc45a97ab90712983894c5b18eb632e3ed59fa5c6a8bd3564e2244991327968bd11e40d842448d629115a85f5eca45eae48f8aed59fa8c23d6a4444ba058a4d51f6a97a355633cc0c314d52f4fd2d85cb54b510abd0be8d17afd28e53aa4e61fa6295c469075ea4d471b))
(br 72
(k 7 12 0x6d13f5caa455b4424e523c66a2c31b1275667e69ce40ff1b549351fd662c3355464763828828a98a949565639ac6c329a2ab1594d552b946bf46883a995664d43452705153118d9e24d40ff2d26accaf132a740b147881cd1b1b3c66a4fd0327ef122a9ac6e22cd0cd29d02d5)
(br 58
(k 7 13 0x47cb4fd12d40a8c1464b8ff35789aa5cc9c3fc6c7eb4c4a5254d5051e2949674d1532d5a894a5ca36285ca05aa12eb12a5fa23678cd4d566ce4285fa21d521faa12a64e2642cca9928d58a854cb5ea2a5fb1b3f8cd1e2fd20449e4a24c8f969237eaf54617af13f43c66a928d53362a3c494d65fa4a4d5152f17acfc50966790812f6522f47aa05aa28ca92c5e22a4b183cb52e12e51972d53f5a747)
(k 4 6 0x26a6ac9d1b0fa9899b49082a5d7ab9)))))
(br 131
(br 79
(k 7 10 0x1c4628a976a047e97a88bc48c919ada3ed522211b157688f9f60a6aae43b5022f4c5948ed2f572a31727e87327eb9828734a482a2ab97691f1cdab2704554540cfd8a3f515153110855096b2916a339314551147cf2b9769275443cc7c4fe531518aa8c445a8a29e57b1924688c25ab032065e82b6a19ec0cbd948bd2a6a907353a3f5924c68c8e0b1b)
(br 72
(k 5 8 0x11516294bf459a062cd0366c448d88d5c8c559828d1b290ba918de1c5271b68c14d5)
(k 7 12 0x8d17259c142048aae552ed0515a3598292d888a37694d5145a9ab312c8264a159b542f56a12e93b448ac0d4254bb4599625e8ed54966923f44b902ed09776aa4215365146717d2e41546bd5ccaca487eaf67e2f5463f5a64544baf445692b36a9492365caa4d1828389a25e9529713f409725ea8c988a2a84b59493f1533b8ac0dda75)))
(br 147
(br 106
(k 7 12 0x24c8abb414724ce297202279b6124eca18acd4405022134d4f876a02a3202a11468110a51a7d12284b510949a3e9f212814b89f1e280ad4db03085a8e7e1470b9593120a6d0e28923282a12974f84cad491a8c0cf358589291f3584a5e02bd05a90b5ea5c85a642699aa13392d33492af42862b493a82f63284d1c3892e934f81331b9ead44b94950b340ce995a90b26b094baf602b3)
(br 118
(k 6 10 0x2f4a92049f02a62b3b42e562f4814fd24af03ea5d3e27d6a5eca49fa564157a1b6060a18a9b53eb9)
(br 130
(k 7 13 0x16607362acc39b452214e38b153f290912d4da2144d4dab54f880ad56668836a7c4c913015ea3c91823522a12d4da2241c4a79f9b439c8c0a1ad9ccdb354f829e7b234ac236aa505fb354fd524d4a9202b515224d22c55989f112126c55989f919c4cb6884496624ca791a7d015ec6c3f48d5497ab9)
(k 6 10 0x1674d4a49497278cd49a8b3949e2c518a5c8b9549a23c52931566fd1664055e78b343c4b90eb454a5fa4a4a28ea4fa028f1494052ef112eb99a8af2e64abd))))
(br 143
(br 79
(k 6 9 0x3b54f0303bcfe8e3b512a311b4491516a8d94628cef3fa391b3554ed32227697a222c5142ed408bd2d496b1418dda5e9e4d39482356a710e67d5c862cfc40e6a8c9e48c98b0934daa97)
(k 7 12 0x146bd2a497082af52eb9123518a12a476a8e721db03438a334434ddaa9a383468b0507d5096a54bb4515a72f0a16ace45e8a968d1d2e7508db36223f45ccfc4b9732b829354a43789f92e8d236fd5489729cdb058184384b4bc15a2912224b51b8284bc8e0640c88a46a31054d512af105479055c9096aa5d7b01))
(br 75
(k 7 11 0x10520311079486160c54f8bd80cb6224046297b111254f89f5eb56134b098a7cbd6a8a398a9f13ebd84909829252e454a44354bd78892d150962a7e22293454a4d51e25caa4293453aaf43f4bd78894bd5055ca7e173f1da6a8a2c44f53b50554862c45a2d3145a885ccac49602d584a422f4f10e29294e80b162303)
(br 129
(k 6 10 0x2e536559ac559663b5527f0ab358a12c526415254e459a444cc0448933673f9dc6a8fd334d517a6a96a9faa836c152148e72166d580a1c10a5e98b554f8ed9ca02a7)
(k 7 12 0x27d312cc12280d1d66871525ea9c4ad8a7a9fa28b3f829a220248c14d5599fc265665e90554aae0f582aa4862cc514f582aa4fe1fa669eaa924638af466acc2257a284992f4cd59b568e354c50f582aa444a02bd5399c76a0a05a99a5ec96226795820566c54891141466acc8daf602af2224fe0a768876890b2163b4d544d1c7698a6aa9d3ed3)))))))
(br 131
(br 79
(br 129
(br 118
(k 7 12 0x5c983518d87916c54ca2d7e364f0a117cb9af99d3611a3ca94b92aac12d4a6a8a355639ea3ea193ca4338525435f949394c417267afa7f2946833a7ea154c544fd522a6a3111023063e304a18a87911a52b045268aa19487127e4a68ea7262a0a56361e4a10f29510e1e4a194c5572fd)
(k 7 11 0x81029e36a54688da358b151211e25aca58a1524299c5468e7946bd40cea59c8f1234204f15296150bd652fd10220497bc4ce8485caa41025c9445ca34ce84b162b110bd3891a236932ed36628c5235ea11b298a854a84918bd9497c5e94d3e8bda29c42f68a958c9191193e8a99e83e90b455e8a52e51a672327904daa67b51888a2c7c2369a49d7b230c55ec4612d5))
(br 141
(br 118
(k 7 8 0x7e8850e2bb5e8a9c15533f28e28e952e5460e23d57293338711729b0e2b525aa084ad060a27a7194a85772b0cea085499cbb3a97a4644a90a711468d9485728a95aa69328aa0c7c1f4952b28550aee0ad1)
(br 130
(k 7 10 0x14654d7d531824288d5797623453976851a25d87357c7cba17a5495f1f29cdf59139a4a5610b598b9294e6a6930fd248ea11f4a9d522176bd60836a344994e5dbf5422f48d68a941725e9a267498852a4a49cd4e3457723)
(k 6 11 0x5daf4958f12ed7b290b53542b74f78b165a35424ca7529316aa3494ab2c58a93118a2842d4b2f114e8546ca49e92d54b55ea29ea3cb4528b092653a34a18a9e251c9329c9542ca5fb17)))
(br 147
(k 7 11 0x4a49d8ea09a672be9a4841f6c73f94a941e34d1064ad054a5e89531475294bd94bf442d4a4b452af5a22553726e14a7d23652d1398bb0732ee6f2b08d5197652b451e1bc3398250a945054a3052daccad73050a1304ea52a2a2ec73828a1344505a3059b895c549f9824b4c1a0c15721847130428576578752158219cc12bd4ad194bb4499298f8e6212bd4ad76d5)
(br 159
(br 93
(k 6 11 0x1361e23c4b990d354a0792854a7d94c542334729652d514b0520a2544da3c82a5ab95a8b53c4175e33d13684cb58a10554cf52d6a92d1e48f3c484b557b110479730b2a62aed)
(br 81
(k 6 9 0x42b1414a797e848d1e5a9508d5288d3d4ed05914cc194bf52a811da5297a1db0b5a90b46a3c18b11a3876a0afd0fac58f876c543cbf616b9)
(br 87
(k 6 7 0x42c8f92985bf48f850ca616f512a94bb422f1f42cb635b1418a7e9ad4a2b6c588846a52f50d617c712db1616f1)
(k 7 13 0x1728d464768b93562282a2ea9314788f53147abf6522f49689e97b294b68a84b16221fb2922ab97688aaa496a2a84b1494a6284c65ab4718a2a4fd315022a476a0afd31572464c5141629318ccb5096ac7c5e94a12a50a94f53b494bf502294f5142fd11a1f54a5eb15e23d5052f4ed1ea389e4529da46b05730b))))
(k 7 10 0x91b4482a525464622a7976a232b0ed4452948da241452c2ced25a7ec8d11959119099c486324a4f1242b985896cac4b6232162a5c889da314ed45eb64151118b295d82362a7eca616415113b430414d4aa17e88d62ca63e0a194c2c4a616f525212b2909594c7e2efd216454fd4b62ec5252ed4088a9faa50bb62c449d8fd2f4c595c2de2af)))))
(br 87
(br 93
(k 7 9 0x7eca51114a444a12e927050cd3162321222768a14dd1b82aa47a9fa6688110e4cb36223148892b4992746cba95828948b18290e7d10e8da529576b4412b3f8c840bc58a46dda24e8f0873293f41c6e0a41494bf5213c616bd)
(br 72
(k 7 9 0x2a50b0a146c5c599a22569a9489509529e72a58bbf44e62e10317949374b48122ef188b14295664dca568835a3f2d3f52a3445284347cba9547c1485952455052524a60a8ca948aa6e8d91994a55a2ed)
(br 149
(k 7 11 0x1417acb4628a5285a715126524a0a529552bf47a85291b2914217ca14ad34cd8a8a0a95450bd2969aa0bc45e92b297ec2c2a4d15284697a431426fac8182509752a142952a54b1f0f58d8d12a46d52ac43290b399bd070504ee2aa52d4bd0931ce76c521662b366e10b2a67682a94b52f4cd41842cc5a699b154b52b11)
(k 7 10 0x34cdad14fcb52869daf45991b5e91946c94c9da2ed2528d8d193c1449da24667e23440b36430b0b31674d52852b447eace5223246616b315242c4ed07195290b1bd2ad17691b0a537ace0a3f55912a6684994e8d62a04252957eac4acc14409a247a9229b154166e1fa815394311f0b12aa14ed050818fa76fd41a962f39))))
(br 71
(br 93
(k 7 12 0x41424e9a5362a76c2cd31628288dac5dafd223210d5336220e21b5729b1298dbf5db032527ea2226e42cd33f6569fa560a252950957ea849fa5a2a9058dac5dad10b576a0a5b4714d92140c40a0a12db5d14354e3313362276cfe32415fa256fd48476cfe16bd)
(br 105
(k 5 8 0x52c545054afd354608609d5265a94b0516a29652356230320a444f51490ea9595c154ad1)
(br 129
(k 7 10 0x94a73154642c4a53d652252a54884aac433a9672fd2568a8a12943aad491949298cb5448c441eb1b0e23d5729b0b59cc9e524a460963390afcec244da3ad1d729b8aa2228439a94528754a9732b22a1e4a194a445c8912a8b933ce5faed)
(br 81
(k 6 12 0x3343a94afd3d44688d295fa66a0a3f493a167ec14ed4848294b173a8ed0ea52c143f54b1748a544699a234469da66a94ce19aa548b443c4fd8b8fd3346696a67216769d656bd)
(k 7 11 0x1da42e0b2b105354fd85acc182a58284a582a576b4496a2a7a8bd29496895949cdfa2543f519a3a52d116a3357a232a56899dda2cc7ec5c52b444897a6899e0b1b16a589a2334bd4d85eb544a9a25ebb50545e32344bd2cc47ea7051599cc5dfa16252bf4f507eb054a5a856652fd58a54162957e9dab3106262fd3aaf61617a68bb42544a9d657052732f1fa82a420c13abf5665ec2e4e97)))))
(br 83
(k 7 12 0x214cd09fa051ac522a12f3f34dfaa5172215670514a46a5e215661724ed033f54bb4415526988bb4e3e415171398294776aa488a52828a92f5114a68e8ba5c41552d39fa0c3562220488b55da82846e0a46ddb3f5991f0d52ea22529033f8b86294afd23f1518a66c4488a2a94911979154a63eed81a44356221aa5d829da90882c7c4d95293c8d2111b76a0a4a505113116acfd7a0f197b14cd3b606bb)
(br 143
(br 92
(k 6 10 0xf5272fd1296a86aa45db032221ab29819510c63f6523f60a831aa859a64a5057e97e562442c5a6838ba547e9da438a525ad58b896cae0aa9106bd)
(k 7 11 0x1114154a950d352b4476869cae0aa91da7e9113b62a2f46697b111525ebb68a811ea6285ab143054a5a92750bb6064b483176c55e893bb5053d4c56883f5635116a939a6830a2bf6563f4ed9c9d422ea57ea0a76a443f502bb4aca44a86d5a97a45495cb469a0c8290596a45522f576d5))
(br 151
(k 7 11 0x416735b109246234717b1aa952e656488f53c47aae6730b1a25984a566689c494a5482ae673271518888d1aaa9212c53f52703102415a21d52a4156220422efd48616955c9113d5051223aa5ad554b4c4b6423b434d5188a12d5818fd1626335484b146a9024a4d54aa6d7a2c5a2bb)
(br 159
(br 133
(k 7 11 0xfd789aaa92f4b3081949aa9522a7a88d82888a5481a69054a5fa4adda5eae45887ece45362a5660a94cac5299b214a8889aa76dc495c1517549314a5215e97ca68ea3560a948753364212b39102948a1255aa75599390b99c94195c15526f)
(k 7 10 0x37dac94bb4345764a6a7052562d42f5369533468896a6d194a840c85296297d77111195a894bf519769294b4768b594d4426c6f96b348488caf65a988bd2d6525f88d1c4a4f50d54a973311623d6521aaa99897e8f17))
(k 5 11 0x22a7ea16769ab314b52912909369a962f391fa68a4218a8c9fb2381aec2230348890c2e726f))))))))
(br 87
(br 139
(br 128
(br 82
(k 7 10 0x40bf417b059387d2345e995fb3b1638acdc17ca12a49515262b362a0cb350a1195024ace5faab19a09f6291b4d8a92515753d03397e86513ec507959855508cafd055195023f455314d2bd9abc4316b22a6822da50a34cd8a892af60a0b61fd67272a67a505fb1b)
(k 6 9 0x1fa992045a98a0798ab148abf51b35046952cd8ac442ac2352a8f8a87d22a8d8dc142ac8f2d66a1549ac164e0aa32a3de215262c9424d83058d8558b378cd5fabd))
(br 156
(br 82
(k 7 13 0xa746bc48ccf43e9599ec941533d8dc1423c62aae9a237590fe62d34da25247c2cc51a219d02d32a4fa2c4338f647a04255573b0a73393e4aa851b151a249c45502590a18d8b3205e33533b34489662c44aa8652558b30ca41d8c11e629426785a9a47ec6ab0ae58d4d35d4ca091a494ca19d4329408a126a48a3c33a32a70d658a0c9f1354893540acde2fd)
(k 7 12 0xb325c7b48a6ac523678b34629fa102304a14ad662a284b5122c51e2cd252252c578d3406734b14cd4092250c566a8d0a732e2a25c46943154a895a32835aac44a829e7ea92551a2cca908fa5a54ba23d260914a91aab46e6b05))
(br 149
(br 138
(k 7 11 0xc52cc52a3c0e6a547a0c47cdca19569b90b3f51e9516a1a7370d12051e83528fd223372872946d2a5f0a4a34a6a56b2244b52566a5348dcdc6986727d1a47c437ed244a6863f51e8da554aa108194894ab2955883144f9027f78d352918258d654a0812aeb2c588c945654a9a8c525622cd)
(k 7 10 0xbd334f519b2520a495e3270b362852da5317a849cd49ec1462953255e93514b254c59b1b17a40a222ce6a334f531451a3695688b1234bd4444a96a24e0b274645e96a669ea4acd51f2d0b4c9682b2a9a3149d9ea8318259c94954989719ab39a9414a46692750d24788f58d9413c64f2523694a554afd))
(br 79
(br 184
(k 7 11 0x55a4e29444a35e33511a2866a8889abc45587d78c4481629370c52fa8ccb46d4b1526e9388d4d45a94b3d8dc144de2a0a38aa0497a6af19f854cf452a341b51b358dbd46292a7a8c5255262531fac8959a840966418c14a9276586595d43290a12bc6c9abc54afd)
(k 7 11 0x314234959492d3f682f525a2845f8a84b6370525a2548194c5446cba4097b25a5a3f591ea8d9fa254a112a59a656a17436a058a1eaa1286455568d82fc2de2c54682cc974aca444aad1b3c57b350955a896a36955e8f107fadcb4204952e8813e85f46c558b1108d4d62a19ca3408f549c6998a46a4a235431512a19d42fd94862942359133549444a8de23f47aa2a9aa4a7e9fe36a5))
(k 6 8 0x11eb1888ab46c8f2ea5426a5d1828aa052afd11a2362240b1492a0a1525d2362a4948c9749ad3dfaa5)))))
(br 147
(br 118
(k 7 10 0x11594aec40889095438832ee0b3f8daa49ea324484a8559fa3d76bd1771135f8da16254a59c93b0c1142a58d8a547c1425d2a1063fcfc7752ca522414bd3344a62a82a8482a2a8d89745652955db448aa0a26a68c55059b82960ad114244cd6360493ba329512a2336752b443698252a86529f)
(br 130
(br 104
(k 7 11 0x22a690934193524c5d5d93f3722a60c6c4b9824fcdb29112348ba2449f24e361669194b141c46092e954f89730576216730ba8f41af44ed673685d1b52217a692365d0ae28449b89f53e11e8da0c1ce7650cde56a5)
(br 94
(k 5 7 0x29409744a3e02b303895d3e1948923d773f1018da6e4dc60d1676182aa8c1acc6e4b2b)
(k 7 12 0x22aa13047ea9442e7e24c6f1752d60a9a404a18acdc505fb1b095ac8a15283692b5912aa58d89723450ad42263694b142354280a966a9f14a4548acac3b8cf3f9b892a9452cd47e8bb32cfe36a909f2ea6a23d1b9585d08fac9272b11b4f90b5094580cd56a1064f9c5010ca91628479b436cac4f8a741a849a9358d85d19d1e494fd1373391f5d32a449ac054ab3)))
(br 94
(k 6 9 0x788654ae8a94bf45354595c94338d147937514f1958830ce771128f5d859d152914af14f8a515b4492e5994b370a559bc60335)
(k 7 10 0x4ccd44f9663c5a20ce47a86574d13e599a32913e9594d92850a7c4ad32b39aad40d19da4b4d5293b10278d344f9e28d9a89f0ceb334652c504fccaa514a9abc55226480a95661322854b4514a29542f1959a2fd12b3454a09fa56a5a2d04909a295d349592b9bcd50229452b45e2cd))))
(br 118
(k 6 8 0x59c9faa45589721c9facf3968a449c96346c659b50e2ac94cbc4665255b2d2e1214d636a11358d8a6d110b68b2e6e9f)
(br 136
(k 7 10 0x11b358aa54689522349daa44fb4e2aa5202454974fad42573d548bb6881573d46c842967b1b13b43855b2ca39bc553ec509968a02254255569795b342ed2b62828ec69f18a548a23caee4214a62cf46295210ebb9fc1454cd636bd)
(k 7 12 0xcd344bd17a9285dcfc9f9ac845290e4d4abcac95cfd2efd07ec547ea9542534c11fa8da96ce4b4fd05d7ea852e454295771b14a4bcac4aca721e36244bb55cfd522546f174a518a1353b92e6921c2acee4553f439752abb68815285a267e5289522582bb237015e86292ad12f46588d4fc874de375903459697b19fa8aa7e2a5158dcd494a6e17454a6b378da953f05)))))
(br 139
(br 79
(br 105
(br 82
(k 7 13 0xce8120a4dc7897e2ad10a64f5050fa9ec55a283092cf63629a41c55257885f20daa890c10ce5f094d8d3951d0a8f94e2a19d1f22a8c95daa464830ae537ea84688a608d29c548c87f29bf5024151529efd8d9aa95182399024bc7f6a82167b1b3c43fb55123c4d53f632a7)
(k 6 8 0xfd0812162a25a8145552c513d8d92d4d66246c40636952862a60ad425cba3683bcfc0bb3f44a9d22444fa06d9a91954a9e62d5))
(br 141
(br 63
(k 7 11 0x1aa289a3151a290a94448959124952824a960a1dd4f294752c22569e295137d8a852ca53145436cd5ea8d07d235ea4954a4d4a55a8a92627aa24a50a55aacdaa0db3f1599fc8d152cca562cf47a96a62868c54c118a5a9aab3a58891aa5a9eab39acb42e4da1727aa55821730512a9aa056629e530b63a959929dc27f3578bd54afd)
(br 126
(k 7 11 0x92a7b472c26884298b599e85718a4a90a93a7c8c28652564b99ac5424d22b31598291524d1a5eb0449895284ae1e4a1538599e4a13389315d4624c28c852b891539dcb6a50a5142292f12854a8594828f3f549b4b31424fd4778a966af5)
(br 94
(k 6 9 0xc51829395262cb4a0927969019e92d4f5230da599131124ea305256629532527e988674485b31495ad5662a54b35)
(br 70
(k 7 11 0x4c4c10a59e829e7e6d224a59ab1498931968a529e7ad506721ca60816299cee295121789b8b6a54984499d4f150e62254e49c3051e16d4a68d65270513d48d2d4568e0ce85538216462d4a18a8b536ca52624268894db5e250a4ca7528a74c4549b4892c6a54fe6af5)
(k 6 10 0x14b050a55498b15127528a56a852a0a6ac9c52cd56a2d4a51473d54253b55522ac3ead58b3d1055a9aa3d4d52d66a548a92d44a8fa1f64644a8d8b2d)))))
(br 129
(br 96
(k 5 7 0xa51728cc148caf482a3423c952e51a5e89523d292e54afd)
(br 60
(k 6 11 0x8d24ab516a5288fb1c148aa9a9aa7a14b3514b273b8a5448a6a9632d527a448449668f0fad50a79abc632bd14a2348f9a846a3ccba3bd45e9724a4b9232f1528b1cd4b9295eafd)
(br 51
(k 7 10 0x9aae4539425c8a142bf44f5521f48aa6a8d5cb545c88555935534fd788ab26a8aae51ac507d548c54651a17cb323c8ca9d0a44af46294e4483eb14b94b8b9135a7b147718a6594f19111405aa4d5e289468fd234469fa8550a942a41b51a81286c22e4a9294b20da8d12e3c51a50cfe6a28423cb9469433f1aa4c51b51a394d0a9509f44c94a26a8550bf4538a52e4a935a36c6f5)
(k 5 7 0x1aa6297aab2843f8a5518a347ad4789aaad8c53185c94cfe97))))
(br 147
(br 106
(k 7 11 0x53c770aea312a5c8ee598b65a9fc4668e5b41fec323168b31b4912e66b2d0911f4b99f9150da44966592168e4b53d0b34d9186d2445a88929d1b3114214d1ab99a94d1495862a1e246943154669a0db4192d8d4a670952257a1fd665c8571ac599fd4a79)
(br 120
(k 6 9 0x339f4339474d0b933852d364ab511512e52cd44091a4d54b4d33b1425ca53c8478ee539a52f33af429c52d8cce1733525e51a94f2fd17a05ca5e6a6717a46a8d8b2d)
(k 7 10 0x46c1482af460ad41828d51a94609355e84ac556a1472d16a6703fcb46759a058a4d4609a23a86323543150ce29c831dcf219d4260bf54b2914a6297a2849a94afd41482a5a46b14828a1142673054a20a972358b6129830527050ce60a9447cd656b9)))
(br 81
(k 7 13 0x3f5722e6b2971128a846c54f13f54a7916a4697a09546c544a91e5cbf54ac10be6a972314b9354ae358fd25a7e932314f546ca425a7eaad3223d1b3512a255563051e5caf44d6627ab5472172b511e5caf42bb54565566a87d5cb162212ac1182f535502494f53141e4fa112d523d1b1512a2b91e5cbf54b3f)
(k 7 10 0x1e26a84d1fd72f514a9aa0a6a9fb3908314cfe22a829fb39858cba3dec2b2c53f4b8bd5020ae8599de24d4672e2f56a96c20a7ac2cce0da42c7f3e8952e51b15a1d8c408969fabd296526a8499825f4bc60a5a535c8969fa810a6b9355961257eb0465cb6b34b))))))
(br 128
(k 7 11 0x334bd2069392f1027f8da949387f8d9a6d519a62a0a6a8a5c6d4a354d320a6a925529fb1baf84a98aab3c4d53043567b1b9786aa8c6294b0334e3e7712a11b8a9fd4a11e3fc9c294ff1b34daa40d2746d7a24ea523623c7f93b559a89)
(br 72
(k 7 11 0x314478fea512e52902d50d5204fe3347e9aa8140d1e2f20a6a89fa36a5598d55487ea94c535503391aa31525408c51e2fd4144b94ad597a3e294272fd3354af10a5235fa2358a810812892e52b54fe770939a73d1e2cd52888aa5aa8909da3cf14a54a23e0a206ab08d9a93552bc59a07f33a044093952bc58b19)
(k 7 11 0x18a5e9ab3d225190f68dbd51f0bd398fd4b8529aa978c83f502977aa3c4ecfd5298a6a91b7a88d355527f0d5294fe1aa52cfcc14b8a9698c526a8a99a4544f51940cfd8a8d18a46c145088d549254542e91a3ec6502d5050cf65e1127f27a669fa855989735446c543f92eb19a6fd40a94cf39))))
(br 79
(k 7 12 0x105182ed17a8a94a2f582484549aa11ad5448d552cd4ff1b11baca6a424cb918a152982122549431b052c9cfa7924ec176c0c629091e57a3050905daca225297a22448a94a19ac6c7ea3e0a2332d4244a66a2257a2f5571b6aaec14a3d66b1b23e0a225152a4a520ac1769051ea97898c64f58dcd5aad3)
(k 7 11 0x8d99a26a9fc6c698898da7e91768b98291b2448ca5abb13b9c91544505489110da224bb055dcfdaaa912e49ca320a978088da6c84a429fb14226373546444982214895591f0509b466624b84da3309919054252d4644663696cd41462249e0a8ccfd12d55daf45e8720c144af4de1c49111a4aa84c12e85b4dcf55293f544f54245497b459182891b390ee26d2a5720a4147726dfa2866a699b5db03)))))))
(br 129
(br 99
(br 130
(br 143
(k 7 12 0xb70ab609ac60a3c4366a2a4b97696e2dc7b1727f91a6c2b2c18d95611ac1358848f242479b8c8c216b2c14da7c2a52e5581d48d508304d69f2ed7eb208f589825c9d427c7e9d582a19a8549634d4544d972c1769091e484a5cd31092e438d651ac15b83aa541ed46b9292306b284854972752dc428faa1a2a6e472b1094d45c9425d2dd2e285098a8284ee4f53751122284aa2f4f34542646bb)
(br 151
(k 7 12 0x445aa5455223572911829f1822a3234544ab052245442b053ea70bb8a86b608143158d9829122a60a7c54aed4f371365d87eaee2a4e58313212388d3a68b9424a2a125da6e462844a972d327b098a827e6b6f1a6428b9468955888d5088d2f5369360cac28636608549fa85284ce05099e6a549fa853547e9aa54a565645ca93b522b3)
(br 155
(k 7 12 0x23451abf2b046abf2b2ed4223660cad2a1238da454e152d521495599bc22aa925d722c52a244bb53891255667f1151dac18d88a9831b48893b04b704b5989317a58942469ad821828d4ec46c262b5f9595f109afc55768f11a1154651a6b60823543150ab42b054e9f)
(k 6 10 0x60a8428d829544ca71424292b4aacc899362ed4e1d491599fc58838abf2b2ed2e244378da21a9c9c6bf2b60837824d832bafa54d559a3caf8a7b05363054e9f11e23c60c4e723d460d3d3f17))))
(br 118
(k 7 11 0x1ec254b92cdfa54cac53aec5497a4a5221725ecbd7625ea93aa6c548a928c9f8384f8758fae5364a54e8d0852348d88d33cd54e0dea908dd7d227f59835a5460922a70f6608850f2849c4c11ee469b8faac12f1f5485886b55c7d2a478c125e1413ab463ea94d8494ae4ed2536a4460a7d4ed3)
(br 106
(br 89
(k 5 6 0x10112f5590178a6445ca8cbd5678aa48b8752ad293790d334750aa66c065ea1)
(k 7 10 0x11aa913f19246ab12b10747e1a9154b4c27d7a2641e53ebd789a68f12f5592f25288c1de20514461aa9698771e4bb156698f25dd3c255012ee5e1e48d4fc1c5591a698cd3cc7e469b08fb4e1a47e0244c8f8b894cac97a6d2e19b3746c97b4e2a1bd2f16e55c7c2572529f01978790eb298fa6e4648c9111a3a91721b2333a369f25610d91a44794dade0ea1))
(br 136
(k 6 9 0x8d13e97aac478215569f1568c9e2bb53884a5cab25ef14d86783af44fa0e22aa791889a549a91a244958ca9c546469b12f48acd5624683a6c8397641d22a72cde2cd)
(k 7 11 0x1562acce20ea110746a9da739142559a7010a68ca3e2551b83a7c5596647846c759ba84f114eab2360cea126b63359568d4fbd413f2353859cd4997882354e83a7d4244c4f88aa7d1aa72cd56cd09f5389f8c92e14f35788254854fa9d56bd)))))
(br 105
(br 95
(br 128
(k 6 9 0x1322644cc5d0720e8d43622b526a88b145c9072469f13d91a656a25c41e7aa684b9173749e1b230ba46c5d42d5)
(br 79
(k 7 12 0x9a91a2dc868fa46cddea1f449ee248d154391f5c52b94a1449d36757688da2e5724e17e6e9356c8a9124bc7daaa108d1e3057a8752468acdc0c6852167550a230d08fd14f53aa05daa91321f6220faf18284296c9b53b1424b11414e6485092427d6a9254de1a3551111e28b371f622264d53b5424d8a8ed48476cc47aa0a7687d425aa908ed509343b662713681cc57436224adda4ad5b6acdcbeb5)
(br 72
(k 6 8 0x2c436c6c25d5253c344bae42e562247254d62e1626d0da68a5e0afd2228291112336c154ec509a9b5720ef2524645c3542d5)
(br 149
(k 7 10 0x11ab910b065436168d4bac422c8598c85a05aa42c42cc7270fa84cdddaa11114158a20a42d153776aa48286d6a871414ed5a88d2d49b1729758846c1425e8aed54964628f1828b516e40a85aa0a15bad45c9372e542d5868b17e826cce45545478975ba8440a1a42c8b9baa5da75)
(k 6 8 0x1aab9085a5d0a22aed4151ab108b18c85a05aaa108d8290d49c4690b3776aa441d6a1fa97588fd2d4a684bc2e1a25d02d5508c53d50d21b0511f4085f8688b9bbb55275)))))
(br 131
(k 7 10 0x454fd11e5d88f5aa1a2ec5dcfc0819ecbd76a729a2444caee7a8f62c444d92a4889125e8fcac4bd1186a6d5221a914057209497d724a52a2526d4da957610d95aa48fa56a15b8284b98a8b986cac536422e62a86aec4d8b52dca595922435772916a52c451ed5)
(br 91
(br 83
(k 3 3 0x234a51da2054abb)
(br 71
(br 143
(k 6 11 0xa51ecbb1161175f95bb44f89114a8b958995dc14182b54f88d354769faa488490d496b2ed3d4da75508369d4911728b52868c145dbd452bf5330b)
(k 7 14 0x4345a94b0521aed0da4b90b52b54868d52526a9b499928f53f50514252bb452b56920eaa55ccbc414ed56cf63557622c2656a6aaee5f1308d0f536a656a1b5153d54a264a58888aad4a121645a95aa0eaa12940732ca95a208ac2486a4b595094a7514a913693f0b22c1593d4da7550aeddb37))
(k 5 7 0x23444a942031f3d976a125622c8d27c991ea5a9da6aa863e77)))
(k 7 12 0x2345dac8ab46e6a26cab918f55289918a6f023cda95316a65d48ca55d852ca5052ac94a0a508fa5295c50a4a6d129416364153655a7dda1a34f2369f14a13ea59cc14415154691b4883c9e34d29e47d4f8aa360246cab4fb149d852c4d5627d018dbf62ea7))))
(br 95
(br 128
(k 6 9 0x26b270b99ac5c9ea1a17335468991531743486a3622b5054c5d2788b3429a979189921c50adc1b4f2458b584a5e5e4444090b4d4da9727a4f43fc3533239394d4542e4f284a5c9aa1293c8e2ed5)
(br 79
(br 106
(k 6 9 0x8d13721a3eb708d9184d8e323a8a4e9aa648ba0a8c89399c8ba2e464644890a3ccd4b78a88f9c43c8ea3eadd2ea11162362a4dc9ac5c91a6a913691f0da3eadc8fa352eb9)
(k 7 10 0x455164bae42860a2aca126a82ae51afd09fa062e82826a6d8ba2c975cbd449c865152733a124dd1615c811d52e0439ba3e6d20a46a5d72ed0369128126af19385ba648aa366e1ea4de2b2912250cd47aa062e49446c56220ab91a149bc55dacd))
(br 72
(k 6 8 0x2c408736cd64e8d08b46c5c8a89bc56522246d9aa2e45622cd22249e1a2de2a4492e10d3aadcdad5)
(br 149
(k 7 9 0x45adc4699aab0d52356aa322222e0aa9152117050d22e51aed5aa5c565421a359548b10fa46a85da285aa4d50b2a59a4d4cd444d50a1a68408c6a1afbb42a50b4bc164e67094cfe1a284b17e8ab26c40a8d9a24e339174d24efd8285bad4a1334286b25364f0d6a8a312eb50f233842e8a814ba85da75)
(k 6 12 0x12311b434db2746c144552358bb44690250b541178d916b18a86d25e1a7a8a922eb17e89ba34fd1430d8285b902b9285aa26ca313145ad5da75)))))
(br 91
(br 143
(k 7 11 0xd14893eed044a7a3ca7d2ed51024c94a25d420b99abf5154351a26c7f13ea1252434ea4a68a43612976ac8c45d8a12ea91094b8f29f6ac6494915494ed434d504bb567ea922cea80ad43ca12434b951425ca5a2965160d53fc246a9e4528715ca2d3f05)
(br 151
(k 7 10 0xc521aa6b54409728683fd34869d5aa8d036c2497768970eb236aa8494890a95da6a92922a94bb44b95250b5450c34ea23d0d08b91b5602b516a4a5116284fe22910c588a7d0166827d9a9ecfd232434d6abc4529524592e3f8355535121a8b12e2a4ff2b3a86aaa43fc247907d3fa2d3f05)
(k 7 10 0x355e2912d49ba5c6291a1aa82a35522d5054c86a9e50918a768916acfd2e7f20a5a8919b9111a2ed0dad50eb054ba3c6a8c50fed59187690b629ab374b8ed246d55084c91a3ab3488b143699ad5788971e60a9f0972f8a11aa972d6724643f6329708b4bce431632914051e1aa3d4b91ead5339168d1ea5c8f5425aa9714a6aa853f17)))
(br 83
(k 6 10 0x2867a68cdc409572346455a7d01152509830508f4151a1028d62862a5d4a48c2058b1948840a34669193f54a23e0aa118a2643d4ce8d66aad3e1fa52c8e0317)
(br 130
(k 6 11 0x182304bb3d02850a62aacb99ec8c628ac972c146cd42358b1111e0f33d5c8a8c44c111aa19ba949187d172fd236b230446a854b39)
(br 140
(k 5 8 0x234558989eaab46b147aa524a54afd11e2351155b344f54d49c3168ef54684494a8d2859ad5)
(k 7 12 0xf5172c53342058a53d1f7ea94628f554b5480845ae67a668b98a8296b2479733d102479355cd3dfa1733d222296034f6a84d5528112e1c516b97aa344266e4a419d1a54cdd9a14a9ad3dfa234a924b276aa849e84bcd433c544bc8d1a3148d425aa235fa3153d0b39b9dd9a25cc1505231fa11a670f2973066e19a7e9e4c1a0d1deaab))))))))
(br 131
(br 99
(br 106
(k 6 9 0x45d2f4748124d2314eaf2028e91d246361740d72f8ea2e815791d2528ba5e4bc792bcd72b5ba84123acc344dc15114892f45c37a46415269525e9b9584192624e568da842f85f3aa6e3aa9)
(br 130
(k 7 11 0x46c995396254895c351d162fd5ca1493a6626c4dc9d1b137634892d4fd2f48c2a4d12c6b660c6e3a236a93041627bad8a72a63648c47a4d36b99c89b11d5881bd6e8354b442471f25e934d88324d52b995a342bc6f9983a8bb5912d8f8df234885c9842a4ea46cba91a442e91ac112691ac6724e445d231769b334b6022c45d11a1d57206b3a9bd5217d5f5923f23141549629791e57a4e5695)
(k 7 12 0x23695ac4212a12e6564292b4a89ca84c11622c5a2751391b54260c54205425548158a163afd12f57d422a4a14284dd7c28dc4539a35b1372f262908932dda2a912b46ee212c931f96e2b29c9271b1075baf89b1ae5ea1468b90935c8a32869ba8290a5a9fcad6ea104dcbd4225c9368aa4eaf5)))
(br 104
(br 142
(k 7 11 0x23ea12648d8734348f46e0a0e686a36a97aa344695e15e1d48b5fcdd1b5489123481132bb46d4ec5106ad8834589ba8a5f95845d153728449d3f37a0d6e1f448a842a729ad858a86564a61624e3683578408de244e71b539272b69b9651f26f0922a4de4f0b1464889329cb284c6d1ea5)
(br 130
(k 7 13 0x46c868a542ccc52a1a4351b27045a8ca95f849e16a547886a530b57846ca50daaa440fa17d1af143552255623c47308378d354a2a446a8d7e254a492a445274569aa54781752a5354a5f57849e1a8d2522351ea55bcac29c8f428a7628a71262eabc237412ea3d2abb)
(k 6 12 0x43458bf4869fb2b08329aaf29a8f528a52341d4b79b883788af23d4b151762fcb746ca5ea264b17e8b186c2c236aa23e564b4a689996aed8b11)))
(br 134
(br 106
(k 7 10 0x88a149710242c7412b2782a5a9123e9792d4151ebb11b4882fa0576a72d4419222452a2446d25497a3a754d92b5b848d655e1368da4490a371d25e16f2f48e9a54443c460abb53aa44fe1648c93ca494a2e858a72fe4763488812dc94bd497a53599591f2bc53a1485936a92564fe16770754dc844297e57c6e3aa1)
(br 74
(k 6 10 0x1154e49cc9c91d14aa92f57cc6438eb592b2af1269190b2448aa5a57caeb31708b915acac4ac8a32d4bb49a3c2c6b2af85ca415e5d2e522608969bca72bd6305)
(k 7 9 0x40a8418d02a91e3051422863a888a717f0b58895bc4c12a60a851721d5155895985899a2a2de72a10850c739508a990c75ea29c4da5c8b14e2991d45ac45bb04889115c9513c4a8c6d4ea982a342fe160ea779488f11e932b6b71725791e5bcacbb8288f152832ee22b5)))
(br 139
(br 141
(k 6 10 0x409431d12a808b8982818e97c1fa8ea9d4a6a98a354a55497d4152d25a8abf52aaf1aa41462c7552bf)
(k 7 13 0x6b2024145cbf4d54e484c0666bf0829fab9315264a48298a22a82a3a5f52ae452952d58f8d520a529aab95b8a52d4d53142862a969fa4b5aa955785cbf4c52d450b546aa048ea0aa95fcac406420a59cbc60a0a53e8a526e4aca4b946ce52b16e5797e838a85782998290a5d72a51025cb1450a42d58e85fbc44996e52ae46288e97d72294b95b95e811294157257a55fb0b))
(br 84
(br 130
(k 7 10 0x10b20c88a169128285c74bb1222ecba2456e24436aee22d51114892f4b576f11769c8b15063b1b12a29497b15e212a5d29414cde8d5c86f174f123f41445aa2366aa555e564f12e5455f8245aa529112450146ae56f2b)
(br 106
(k 7 9 0x24421e2a29cb796aec20e2b0b17624496aed0f110ee4d906254b712aaf5dc84859210eb1597a2212fafcf52d5356e2648aa174d57cac97a3e4b4a15b95e1dcb92849b0755b89b37d3c5c85f5094e5d9f89729c5903aa5e9e9b09b539bc0de6d1754e50abe431d)
(k 7 9 0x8d0b92dcaf52d34102788f195c569af5172172bf5a885d3453aec57c844ca5aa6cad8b11075509534097211b310819fa86362049ba365ca3642282908755bae54a0ea812e417c75a0c6c5f92d202bf3acac204be2fd1626c39902bf3ac858b1d)))
(br 144
(k 7 12 0x23447a945b91e45447aed6a2ed8b1118a26ca7abe2ee5eb92dc28489946b61445985a3d4b1d08ecfd2f4d96a5085d86f8ed3c5da3b3f23a5dcbd725b83aad4a12644f65642e3aa5478b52857ed503aa3d4a29452a5ca715d85abc232294db2f42c9794f23a6891a9caf96aedaa95)
(k 7 11 0x25211a50a069b154b4204b9a6839d04535458fc8e52fd25ad514a3f5623f6528d9aa22b4d162fd23f2d5cc143f6522d532454fd529aa202b93045d182932d47ea9a1fb3948a960a8f1fa4c8fd08f2054315a69153f6524b5296a8809cc8f35480962492025897e0aaf)))))))
(br 95
(br 84
(k 7 13 0x23a445e2c513578880a357240449ca61634997a361b0504c6368d9aa0a0ee62931344f14c83bcfc28c532de7ea13c4d13a82de7ea120436b451b378ebd41469222345474f59b84bcbc25c7625e4a13e6d2249741c9c3396e27c97938d18acde1aed)
(br 104
(k 6 10 0x86adcb109f1dcf14c90d58898c6d0d46bf43683ecde2a4942153991a2b3750bd44561a24b0d1259387d3d51d8acdd42ed11b4dd3223d1a2455ec5)
(br 79
(k 6 9 0x4a5352648aa344766e4682050a46cde1af5149939254546d479094566e26f150ea0b631d250b2786bb44b9124c88f46b1449e1a1119bbb43b5430d8a8ed4a49aa0b1b14280c34dab5)
(k 7 10 0xd53b44142dd1afd5c8c5788a32ddaa11d5094d80b55031708142848c15aa4684dd1224e8980a8d6a24e20e2a931724688d76a5d6225d292c48d09780b5493a7e9b93f8ebb40f533cbd1a6a91d76a2c12e9ccddea7689780a05430d))))
(br 91
(br 143
(k 7 13 0xa5434235da21a8d829ea11ac15a87313582c9d4a9f0a6bb67e3f4d53d50221a90a7eed54823d2952bf45a89aa429f93593a3c9fc34eaed0837ebd53ea10fd8b89786952b908f829ea24e9cc3424e7550a3dda1ac39a7293a3d4ad1)
(br 71
(k 7 11 0x43422aa17692b4694ad11da7a94a5a8b52948d828b5296923f53221af14566e9f026e774acea6d355425a8225153a89b9d582ed0da21a6d30656b510595a953e115060cd4ea8aa866eed20a0e6ed9ba95a327)
(k 7 9 0xed3d4b927ea94344754a2bdab1709f22f3f8ea1a7a83aa7ddad1027dda4fd1b0d688fd1a2af1fa86a7e2e27eb93bcac57a5e12f2f14a4fdab17408ed15ed55488e8a57ec5c4bc343d4d54767e97aa57221aed2521eaa127ea98690578a349491d78a95a313)))
(br 87
(k 7 10 0xa90ee44c3412a52a3ddad11aa3b55211f3f1dc82a261a43486bb5a31321a18af14350541925284a33b90514a82b4482c351f2b1aa8ea02294d5081519de562548ecfd310fd474d641a96271710612a2058a6aa0d2e97844a7c41a0a4c8953466241499449de3612a6b0ed449dd4620aa69fb2b1124bc34414ed4a98a1db2752b451f1f)
(k 5 8 0x3f49505d20556c52d4a50c578a2a7e94b2b11b628c15a95711d68c6d4a83)))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H2_R1_H4_R1.H3 :=
  fun r h108 hp hmid e1 e2 e3 h3 h15 =>
    OMA.W315FirstRed.closed_to 116 (by decide) [97] [103, 121] (by decide) OMA.W315FirstRed.r_bits116 OMA.W315FirstRed.b_bits116
      OMA.W315FirstRed.closed116 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e3)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e2) h3 h15
