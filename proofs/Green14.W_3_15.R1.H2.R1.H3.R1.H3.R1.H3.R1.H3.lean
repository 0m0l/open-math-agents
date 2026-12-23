import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H3_R1_H3_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H3.R1.H3.R1.H3`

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

def rootR119 : Nat := 0x801080000000000000000000000000
def rootB119 : Nat := 0x20000000000000000000000027fe400000000000000000000000000

lemma r_bits119 : ∀ x : Fin 218, Bit rootR119 x.val → x.val = 108 ∨ x.val = 119 ∨ x.val ∈ ([103] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits119 : ∀ x : Fin 218, Bit rootB119 x.val → (108 < x.val ∧ x.val < 119) ∨ x.val = 217 ∨ x.val ∈ ([106, 121] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed119 : ClosedState 218 (rootR119, rootB119) :=
(br 122
(br 105
(br 124
(k 8 12 0x4ac43a856b151422856b091422547d648ab5ac4c5a9764849555a5623cb52745aaae2644c8a89d89acc8aa26b597a64434812749ca3a08163ce4fa49d3b135988e93b271fe1f6728e93b135f937096a725684a1a2ae3b2710255a5e8ec4c55bfd6aa314e1ec9ca2c49d394dc4c2e9fe4093b4b5090d2d6a597442a045090a4352ac91334d890d1e969d598468ae2544cc4d1e4ce1a44c9092b337fa85764051d3241cd399092199a2c49e0264d2c0fa815384e91f2149cac24c89bfd32bb5ac1c6488f2765628cbb998bb2d426e8e95a76424843ecac23e7a2848f5a86b26d474acc93ec9e122ec5396a204ff4a934256b54a94e0bb99bfd425d1274cdfe0a9d352f53a06567d8a84dae229d33156b59c97609b539769564c9e1a31cff2ac1754e4acf44088129d8e7f9f49a8c997c343e9324d483538835aa7626c1)
(br 142
(k 9 14 0x3dc13b7baad4b0316a2ad4a50c4c939ee3dc78976bf8187baae262d4bf11598a42a990394ace5e990639d49d226a55995b037ce4754da757e21a7fa2d2b2ad6aa3048c8d1613b5b508a548c276469b598a50911d53a2154a8b0a195a9d724344292681859216468b14e24f5347847a4d732b5a8b307ba18b5908991ee2622a9cc4d0aa1226a526d77070a529d925d8991ee851313c5329d0c7898ab7b8511944e98e559e6624a49d913a0b1cc227655cbd13156f7488a378a9566244519649b5f89d234a504dcbcbf78ccc809e24e94a3c50146a9d72fd2a2253032665ac35422d44d95640656c751959137473244963e2acc759863aac5c98e97a18ab1fa7947847ae41d536286a59db1cc34107741d7641d664ec9da34ab63a443252e8393b12f99a6c9d8a54d9f58ea189893a66ff12e86a0249c9729e073b12250d074991a3fd32bb5f92516a3ea1a48d441f4999c8ab157039289b83a849593b7e84ed1eab92c05ee13747a349dad4a112b8185aa4c29d372386cbc48d365d8b511e5c98f4195c1c26f354c8bb0b2ab5ad0e42ad)
(br 148
(k 8 14 0x41c5f9663f50753a7421672959fab9045a8c05f33cce7222c9183a857e2269b5d89114d50cac17e8b50aec48bf5728d09f5093927c6d03dc4d224fa75665da6441c1569997a0f4727d665c825aa13690b0706741d2afd5da9442496c4d327e8a125576036cbe1289a644a8952957625a95215370720e40d073dc309232f52bf566c908f899fa23e0e4890723d0d2448687b1fe9b639134357661998485370d53961164909334ee1a7123e9118e83a86122764d9849587b9843f8f2a14d8512129128556c70a14d848c2556b312a24b430ff078990790aed4a047a942ca36266113e4989529c86c24e64251f2670d4d9c425ef784a859247c2cc6d8997e23ebb4ad045f90941c20cae47c4d6691081d0d075d89da0c9d9ec81a5e839e5672105d9fc8f368794da8532ad)
(k 9 13 0x14e5cbf45193e1fa9127d4ec110d5190d4050750880bf57222680a0e55a8d6a1215ca9c16c9b5c9574156a344da6e4e880d346d1f44fa756607d51cdc27d4e9d2024053650aad820a181a7d015a88f9273dd66ab56a641232f28c4fbf448c1d663f57211341d4e9120626e0f2b1423f5369f6089b1ee1bca760aac4da825052153ae55aa5055a5602898a70a5539eeb37e8265e2282f126536b383883a6c3f5022d44fa561aa71325083ca9496a1b2f53aad8226c8094189aac29d5629d370d56b245c87ed05820f15cbf4ad1135f89b22c90aee0e2857228d6a1014ac7c96c4c308b24ac543094226cbb83c855b41468b51418aaec2829544d76fd1564894d07d509074d9074ad0576c12268ca421f54341c9518291956a30c77e92d83c4c83c8682ad5282b57e8f84ab042028d1ee96bf0da4aaee2b4d2263f5760fd899ed8335089a860e25b075f848515459135dc1d6a1427517e91121368fa4aaed822ac9090744c33c7d2abb176485153dafd5b414c88b1417e883a551396a6c4b52a7ea0e4650d44c89c1d42bb2acb511f435194a84ccf6b2ce425e5b4189ab592ff))))
(br 101
(br 129
(br 145
(k 9 15 0x16667a383c64a9f2cc58a2e0e22d6e0fa98a1b2f2dd674bd8c262ab2623e96667a3855cc47d1e255d9d2e2c4b91e2a323a648b1325e2b383d3c2b592204b9529621625aa045a96259bc46896ab91462c4f14c8b1474c95ac367e2d4ad0b956d9c59d1c5cc0486b24f21224f9932916a2547d58bc451d622d44aac5930d09cbf452c74b259a1ab94587d3f4b9132589930d6089fc743c4b58e93c484b18e994234bf2c93268a453a8719256a72282ad2d546264688fa9127eb510e5aa7443532529628b5bbfc2e50d6083f9465516643535568ad589e486b045896617c835fa753214a97182a312eab146b1688c927e4ec743c8a325d834110eb15a84392e51856c365e591326494a8529a1824ea1ca3b39313aac4fb270975189728d5a132f10fe338f24ab25662449d5b90d2043ebc45691a3793361192275e3255889fa64a52744c85b4eadc789824ea5c52961a0a3a27e711f47f58a8d6ad7)
(k 9 14 0x6bccc15aab5296f2fa0c543dcad55855ab5932505290e6f9a85bac49aa9aa7bdcd795864afc58d5ca08b32c4ad2fe6a25d92f714a23c9d58b5e6719041a9499234bf2ae822829acfe329086ba9b19958c90ada0c851993bfc7e91a1e5095682c5168d2b44e8fd5286f568d758ccc083409629d6bc9632204ab11ab90fa4897699176b108142440b4448a66aa9d26621cff5883feaa7927532ad5f846adcab1a227d3249499599255ba742368299a4a29b0b3e9aeb178845c342fd1a568ad85d04264a521a955988722d6256ccc7e8b13e95b2514a434fa2829925d5b0964ca4589ee295720c68b7f8528598daa54c96af75581c5169d0e234ad4469274eb444589d68a4455a7e458ff243354ea645b9565c9277fd057e2944e95a22c559bd4a5abdc1bd5a5a899cc4914eafc928912ae99a34de235165a9335fac6322c5411650d17e22d62ff1325a81b682992d5eeab648b70855b87ba6566132f755b24b9132459214350a13e7f28c8b43451964fab10f7468469bc0973f34adc4590e7bb252e22d464fc1b4b39f91ef710e6b8d7327068b4cad45a951588b32acb5116b11325a887688d758d64ba1628b17e999a843ad445ac4bf7f892a5e8b1ae990b2b55ba75e31d))
(br 123
(k 9 15 0x294ad324d70b12b6662cc99ac5e264c1c4ad562b456ccd7e2c4a52b593090ad3261215b191622c55abf326670d0b555972132b57888b078cbd26b5868b715a4c93a1fd26274e645afc24ea8abaa549ad60e2acb50a355cc92656af1049cdd6b07958ad2e4b116213a27526b910ab178834ab4b90f145ac57e29a6f0f197a4d6a2c5930d99c741cd5a8096a2c412752e7aa5236028ead411d39d4e76aba08948fa59a1aad13b4bc752b9683092e93a3c58a562c4b3568fd8ecce324b54b08f2770d4bad4b086954d82a521a24ce6ad0630959da4e8347ac493a5223ca9a0c739988fa5acc50427a0c1650d4c6a6739daad931704ce5291569721472515a6bc242963b411ae234810dea514a9939cb5561af2514b2d13b14b25959af4104f98aa24dcab11e55d7497a0c756a2732510a21497568951f49d0a32fa344d51aad9cca44c93a4cd0a4952e506731d5f84eadc7515a5a96e8d13a5aa04419462544ce6a5ba76bab1162608b328cc25551d398474b240a8caa9af334ba9632464264b32dd3a2349d29aaa9f563291335c8428a33ed35622c4b72cd322dc12eb25bd5d6b1d78886ab41ce3221562119ae91936a956a8f0b0a8673568f143441d0d6a970974189939adc35d0626456c244b531a9c5ce6ab0f14885591f1d428ab3f8a52543ea449939acd930b)
(br 93
(k 8 14 0x5f993090b551a42325624357f1d028de31d80a132b21a17f3b8e8325673b16221a96a5592264b112ac95fcce53071ae12b2d1f32111e498ad2c4a541d4c264a552d6a1628352d92b39d8c92fd3726a3e56a3f5934ba184a962c94645fae50d17e29632435932714a28299294f94756a2129323aa35f894a1a7ca5592731622c56ad799c5c8ba3226521b184c96b0d25b17121528fd58c65061e28ca552104c91e4ebf4992d14b19254b105ac1d27211e225a90a94b1474f95aa8e56ff16a1364dce72d649e217333132b51823065ac9252f1ac8a508d52c641bce67f93252ad41f5324696af15185d6668d21a4ddfe254d747ad426c8f43666c90a1c553f0ef33468566671529b2921b1d3ebc56226c41ec68313e3c507431294dc4ccb4ca7f9e2a323a26cde45d679a83ea7c9b64ccd7f0b)
(br 81
(k 9 14 0x15a5896a52c74132bf1ae5064eb58a8bf22aa0a4eb58ebfc3fd513064e4843e493a428d5ac045ab5e971715a2c63278884a5c50cffa5c5c7fa3b2722e252ad84b5d5614b4b35d271e31d2128a9074dec6f920e475ae50483ac51d93bfd6b2b1e249cd73c5624655a20e9d20e86ce4ad5f84360eb57c82d5270d8e92b06f8ca4f1d14a46886a04a55ab5e2f33232b18b550519608672acb50949655a97848469324e5021bc7f99d4ab50b2528815a8752643993681102a560a5e5a2564acceb12568ead5e20a596ad45acdc849152731d5aa1c14a8f435824356a25ab540a5e7e434c11824355a19d1758c641e49d2528e9f4174fa6758bc478a0e2052e1029711d7899e9e4e4ad474e64e4ad4750eb526a3c4de26d02bf99c2c569e25a9154b8529625ac55ae15a22a8d80bfc96b5e2e2d4872742b4b5a0856c8562ff1015a962f1838f146423a87b384ece51d9bc2d17139408b14e84ea14ad4e6522d4b178c1c3044544f438ceb1aa95a2c63b0d15a5a98213c4699d62d79980fa86ab51a404b34356a87182408c186a5c304b12661a0b18a8589663aff11558c356ad79f915132ff056a362f3513a1329c93e9d5f8909228d56ca44094a1f480a3446932405032d5a83ea34ab568992045f9567560d043fcab5693a2cd32688855ac744368635e2e194811ae8ead44ebc4fa0ff274b2409a28d14d27afd3ebc46ba3ab533ac64f23)
(br 75
(k 8 14 0x569930917e16af116b0db1c744364e21abf49c5c07da2ad5f2424d749d272b0f98a90d15a5a901529931d938a517ec924e16b011fac939d2e2f430b50992056abf41c2c0e72f26e958590d45c4ae5b0b22e85a3495a9424d3a174909a2bf4694b1d5c9151f309073648732c8792fcfb17135295193265e16439b5d2a5fc2c9797e9092f0f6c164c355a21ac94748ba1af910e102f90e6c94a8815fc2d6b3313a32541a58b92fc2ae82ad0aba0b262e2345592260a962a4bcc12827916a68d2c2656e07d8ecfd6af105a9a31d01aec6bf1e6832706da0d2d1a474b5345412822194135d2c586832752ae60209d5b9f421d6e990a55c90221de2b5272aa92a9789b5f91d26ece2b44ead5af338584c834cfd92b516a650ad4cc561b23)
(k 9 13 0x1a215ac9848ad2cc68aac64855cbd2149ad441966a1ac434501436c6a1afe3a1569913a55b442c5061628355841e434147526b57f81e29583a1ac90c91e4bfa0ab478a0e1e2fd41e82b10ff41d154355a17e9558a64266828e8ab20e86a55922ad62b5918ad106a5172f1049cbd4b568a5a949925566c908f24e8212a8f6484aa34937f8499663ab51018e8b586a1213ab31015295e2e4341e4c1a092f15d931709d90c7686ab0ad7f8ab2b66a2e49d2b6520b549922ad0fa5a9a29d8e8951264352aad64afce72721216a9322a2c63b437f8b513a5c9fea522a789fe26e1ab105fc753a3f4ff4554a5899c1625ac75fe29602234b52cca523ab18a82d5e2c986a1c2c44f5e269163197f81ad32f18085c9fea507d7fac62a4744c936b11e2c986ade4606f58878aaab15f9f307166235624ac58c756a4757e4345994a7364825592b313252ad5af17172598255e31545d62252b92d478acc429fa2792278ac60e1e29f16b1d32453561788c92787527e2ab186c8e668b))))))
(br 129
(br 145
(br 81
(k 7 14 0x46a84b32b4b516a79274c104ec95aeb11622c4fd3c9ee435822d4b108d2c52280a9c23603071fec11621fe7d60b5e966b053542b77f92927e60bfcf116a4fcb546ce4949e3256bcac1655a598b52fc86b052e1067f8bea113ab33456e15a204f159a1c568f1599cdef0b0812c44756a6091d58c1e9e29c58a8486a3a5a834c051d78acd0e18258a9c2c5065faddfe8b09d202c1938d12856e2645ac9deeab)
(br 85
(k 7 11 0x13b7e95a294c960a9c20d83273dc5c97e5984050a4ec9d4e688a725c2fc59c04f22fd3b27166f74c87725cf7202b50e6a756886a2d470ee35bdc80a5c538ee2e5014bd3c568c95397e7349d832f13a6091d080992a70c94593ab339cbcba132c108e9cd4e4ca7423a6493ece97a2d7e116284de41cec5f9060ca99599cdeeb7)
(k 9 14 0x670429e56b0712556868ae5fa0f27b93abf0f24e8f17bad450a1ab9839210993393acd14268bdd6f3b07bbc49d8397216a9d56842c84cd142286525cbdc509325aa756f2b0fd338106b1279e4a0941ba99e0e4847ea0e5bb347e96eb115a14e912756e3245ba0d334b2d86494b41474b10a52c54e048bc5627d192a733bf4434f17ea5e1cc7899c589e240696793de0e993587899cd724af70e6ad091438e6b785acc1a29d5f8f7598a12c43261abf2ce5e13a8d324294c953acc14e9127d1a4750a20478a945390e66a8a8d33ae46492e326cea3886cc4f19789da9c8e89da9d936751cceb17e858992bf12a5cace2e4ce2c50d2e65e970b93fd4a435620fafd16297c3592a7608132f1a090d8ead48688d47542b91722742451aa117250a7e52435322e63abf052d051d4291d194405e34124532b311d245662444c50d4693b5099d4e2451d5fac60e0fab10b159bc4b913914a591725997e7517e9114ec9ad8992945f966750cd7891a5fa44c9a59cc3ea1a2453a1f5a22948d25d0d14a469418e9657211a911454fe1ac9538474caf1162c959a1c274b5408b34c8f75284eca4a5324d2334c92643e9faa5a08cd13a86afcb9173410fad1468f12430d1ee5fae63a13b310c953c3420cc99493a1063f592a7869f47890621a7d64acd633b19a58886b34504fab16491d4e572475212c5a20996487d16673675fbfd6e8b)))
(br 142
(k 9 15 0x5896ca342c5896e6baec24d0a56ae45d88b5193f2868b5bbfc7b9132c4f74794644ca1ac4a316a79568569a3132c5fa13227c4ca3142f75baac13a712160e29cd12d56e1569d7e9290b71bcd3514855a34490c348589145a745d916ff07fc9e8610a934d65e22d6eab4c8116859dc1cfd13256a4c8587322e76b709728d7645bfc5696eb90ff50d0a4ed43568793dd463448b10a45ced6eaba0afc55d5d558b32fe0e10b5d2d56e2adfa157515690d31c92a1a2849163acc2cd6211a4c99d075faec25ef74c96aabaf8ad2ccb10dabf0a15bbdc1625fa2d6eff052bf47ba156610e7ba856e56b1c17e857e8b156822d0abf16af75baae82c908f31d624adee538b1458b13dd3f5a8b323c7b18ebb2ac50922bf21655bdc285765593b5f9eeb709d9a89d5b88d2b4b5275fea39c85db1cab13a55afc55bdc3de5613abf9dadc5d956638ab7ba3c4e89d3489152a8c0a9a0d467d639565745b94b494d51e57428d4a5bd25354eac64a11655a949d09d23cc7569725988f2e4c75d9571311a569724eafc2cc8b2cac5fb190b32ad4a2775d13b355889aac419d664595619d76bf17e5985096647cd556f7126588935f8bf325572f4c84690aa12d46896649d7e9d162295763dd572516a5f863b45572f5189ea731f0b385899285773f1461a2a385850ac576558a32c4972ac27616bf45d0c2d420d16d15064224aa17b83d91641d0c59c956216641a64b524a9d0995a9254ea2d7f3b0bf5a9a22e48f2fd162d424516d10c939a9d572f5b85c8324d6a713ad155cbc116b35293aa310a5c87d4c8a1aad3abf08b3e8a7ae66a13a3e97e8b2cac5faf1)
(br 148
(k 9 15 0xa3a54a51322567ba956e6d0a3142f75ba3445bf45386f588a73ca12ad0b145835d62669ef2ba0814ab36b95b4b122cd07d41ac46b97635d4a2ac8d568ad1f54758d04598953357651ca3aed63337e82ddae9d07bade5615a915d824506a33ddae3dd42a51560b73eced7623ca19587d142cd2b49d6bac64b19040a168227440a144e90746a8c2ac8b20d1ab713a13a45c1d0628cab22c90a74518cd27517074fa66aa14e68a745193ea1045a7d424ea6442d46264d15589dbdd168d9c850c1c7eac49d87d4ba4e22d0983a65762ac3c86fa0a12bb0489bca7559415dac45997652d553dc9d1e5569956afc539a210b4953a66a8c51922555064c4a14fa657e24a9120ea120e7e8d792a744ee0e7ea949894299598a3284d106f47da22859a991255188fa55faa55d846a844e5ae92a746b94e35e4aa50a33363e534cd858a190a644c94a42c8f9ae8b4fcf746b456e12c50a2ca31165d9aeb72565dc1c53a32fd1429d83eced761f451b34518f69d6bc9562f110d459564356622d093364a0fa254916684f95f3db3676b30faa087d13ecd9293243612bb83822d6255afc1ecfa2147d4894a3c5414cacc2969129448b3566558bf2c458c7d0d45a9dfa212a10bb4c85dc354221a8b589f427e17516915388b2fca74cb345f9092ed4214b2736b8fa1a8b53a356e12e7b19a54438c25419d9cc3f83f90ea12558e39acc2c682538f27b92f84aad5ac9)
(k 9 14 0xa0aec46afc4588ba0ad426425433c851b4132672ad1313c4c90a32c4cd45d063e15a4ad1f46d06424d445b2428ca733a7e2d4a5a95174d8cadc0b137c855a4c5211ae56d056a22690cd541176b15f82b68222cbb2ae9aa517655916b18c8ab12b4d0fa2d55614b2fe9a7d1b517191561631945c3592c12260b199afe2a0b15dcd49cb263e182d72ecb132452962334bf93d0632fd04a91a569ccff2629c8972dc80a72873fc5bb5e82b50b513b3951866d044590d274cd4ccd56ef11662c4cd5b90d6095ac98f9311592de5ebf2726ba622fc5296eab97d062a17ec91fe2fe6aa308da08bf6485f95a50a34959aeb10b5589eea5a6adc0837bcd435d16419574d528569af3515a959af4d588f7116bf086a2d2b5764b0632264b114ab507bcd54a18f2b1ee2769e6bcd563190c71eeab5285aa3cc7204fa23cc714aab5688166d0431c3194aab568c766b264b0b))))
(br 133
(br 81
(br 120
(k 8 12 0x8eca53148d37050b451a2cc41b454b2d1325a94b19a52a0d664b5294757e2351d11d1ac8352cb5a34304054a46b456e3dc455a29f4056a17c7d26d622c6811018b96e25c6799a657f2f14a14cd125480d2d328686897659a942fcb33469a2fcbb2ce82999685f9636303ea9576589e499ac68b05052abb2cd4b2d8a89d334a1866ac666830cd5997e9f4ac294fa1e51a66943294a1a665abb94c1c2ec813e91a103290674b502469bc5f96e63a2d9a23abf166b74e8b71760bf2d3dd6e8d688a10e24890ad107d6892a254cebb13a50dee3463abf1ee4eacd322645d91e68c756b39)
(br 150
(k 9 16 0x2fd391a2b506f48a02ad1394e85598ea1569d417e5bb467212e45cd141b04304bf68a745fb366a8102fce5a234468a0ea15d89722ea0881275a3070f768ce57e2748ea0e849138ba84a68c72ae72d15b81cd1340956478957fd0421c73a6a72d15a88f3fc5053563a44506928393e4ac045d86f63a855a8d0176034b4cc34d8e4a2c6ad83825d3645ec6bf20243883406ee5057db1ad41cc20e1a9726cbf2fad1b1b050216a611395aa042757e4e56ad11634098e2ecc72f8b318ead438bb2b536a10754787517495a04fa54e3e4e421d3a6397542c1ac868ce4ad3066a17ecd2343460e20cfaa1274508834dcab68ad56e0a1ce5421f58231c6f56d04285833315a99a5640443ab6868391f50c9721cb741d06b57fbe4b1936a98bf949631d6822d4bf16ab321a55a84c109c93d7e2547312aab5db44334b5a68bf304ea81ac8c12d45fa5c86c1c5996af791825e5ebf21a4eb066a26c668fa335362267d50a049493ab3176558ab398408e737177293eb456e182a125283a6640afc3045dafcb583a55fe990815b8a5cd582468504c24252540adc998813fe9a4aeb23fe824db0423cff60891282c12832563ab52e494bb2861bd8e11e5960ab445d0623a731ac50d55aba0d6e0e68963b455613e95883ac901a094d8eb456aa5)
(k 9 15 0x4caec95a4a8ea8ab1132c109756907419362858259c8c4694a2856647463a3448a955a12e4e98ead15a9a8978ec95622c42ecfa56a9583190818c87fcc50d4c93112b92b454a4951924ad158856a6f257c90d3463ab511d37a4617729474ca55539265354753a4748ecdc4c83c9164e9336f94c1dfe21a94a0f5526e13b2983ce502bf040a94b18c97e1a2b114a7ca822ad62ad3c8b11fe43ad47fafc236734b55c508a155b1d16142b716f2324641c5ba2c234cd408a5479237f99e82b50a0ccdfe1a2b75593925ef911a66d0502bfb18ad0fab701067d40a8440b456f230a52c4ad338ad294a6ac4fb191a2a1a5e12a50bfc43a3c335062dcce819cad425e650a12d4a0b367248a056ebf9f8bf254a116b0d1195296226e7faee820a19ccddf27d2462ae821650d8c8ab0fb1910616557415282d5ff417cab58315129409562d4ab31d7647d198093711f56d04a0a6b191425a83ea94818cd358255d0114231d5aab156a5a6eb50c7958a54d55a4d603192025593a27c66c0502bf97880ad419a3ea86562949980cdc809624066b1992c2491a32434ad5f96a2c48d2d49aa52ada288ec348c8a55aa3cc7ae86095b192ace610eb1282ab23a4252547682b528aa18fb232822b6524963abf428949f48d43492c7447492a32b1163292cab52e2ac509822b51d488aba0c8c2853a5689d408b746c6424556284d10de914e94140afe72f7)))
(br 93
(k 9 16 0x4b5f20b20e701284912e8a13a86734cb592952321f5924dcd75aa2a1f612b11929b9378a87d3361212aa13442ad2aa50571cc674ab265a9908fd656a4b4c789899669134cd375f82aca5a0d8c294b18cccc9b96a26ab18cc247c855a554b2d9282eafc5a8a12c541ac94b151132fccd2553212f1352cb686ad05ab448b424f14184bab464858c64c9132f141a6d9a4fd090c219aad4885d16b39495421568d1569968cb626b7116227412634b5a94b5f8cd1453c916b10acbfd0695098a82ff4c9622c54ab505353258c5421ab145ca5febf2da66929868cd434949e4674ab266617e66cc52b0bf25532528a6ccd6315175266b1469332659b2978852ab43fa6417499508a12d439906997f8ac94299529251663e96a8f07326e82a1873276b320c9baca969964a543c5320f14aa6592cd0a5266821a28d1fe99106a55083e91e4ca6c952e223d2aa164c4c5095a1a329434f14c841a65fe4cc19d2a3fa6592bf96c1c3e62a20ea5968831fe972648c87f2869720e5aa5125464fa8688695c8f1259ba2e7396b252a2acf91424b956a509596a1ac989886ccc1f51e86a0cab08f99a1ac9588ff25b0d14396be4568fa86ac43e87d868ff21a7d96b257ec1)
(br 89
(k 8 14 0x11d5899af11392731d4eafcc95b83265e6ba64428694bd32565239cc1e668b07914b529fc8710e6f5689d212ad5592916266adde22c44e65a9506f9980f73352d2a6f96c1c334ab48942b70de1ce4a26c4711e4a9be660de39a3e12ad64b1c35ca12d496a5286b244e9425a93952d57254c81e32948d6252852ca50b5517e50933394742448f23a853e889a3d6a214734cb260e3348514222c8552a0c5c93a5093339139a78bf9f8a9ce53f91c745088ea1532c95b817d064388763852a0cce4e494a948b8fac93f899324f6a11063d8fe91819c7b94a149194b949fd9223c9d25e7f8cac45097e297254e4849327355a455af7)
(k 9 16 0x3042c4cd164911223aafc4350e5899a2c4b248bc43c56266a0c4365e66b2646b713949509568b115aa50ad6492352cb489c25821622159225e5896d63a0c8d130c966864a7341193259191f1f48fc9626116609f49297e2059b2d0439f4cd40c25074b5ba5c25eb14c8a124678ac42c4e228532bf838bf35cc960852859434434f6cd255924bd0d58ab435c6bc35624acd7528529f49a9624aab45692b0d64b052f33142295e22942547996b25823c4c9192cd12e42593135b84965b1314b3307d99a128d1254262625e75234a599a84848c1434950613db3666c956b1c10b1d2469983886ccd7213a9726448d9a4cd0d78c1d621432d1629a861172971cd4b1916241d23235684ce3227646b124629699b5e32a56088ca1a95ac68312e8c97f131623c5321b51d10a97859a6a728d3344ad39949f68228b6312256d2d6728a4a696a192848ca4f168c8d6ef715a5b84c9cc569af15a18d715a4c9af2f2de4632460ce45b92547a86ad8988488d245a31311384913508a568b049ca4a44e12ad63896c8c5a97e509ae1aeb547c942847311e50c4d23928999cab44353a246ad58886a0d1348d324ac8cab54a294732b50d64b04429161228eae448ab4e616792a6e4658c56d2c2b4e73989addeeab))))
(br 137
(br 93
(k 9 14 0x12524292ac4a1cd41a28d9acb43f5631915a2d45aac44b60e7ea351e17f075c815ec6ad0c19391f142a596c94608968b7b1b44d647bf5574105452a8f0a0a551f2d9290911b2d83847acdfac91322b4cd4548fcb4254ce519213456e47e5a8da08952dd920fa5a9434117e2b48d05999942bfa0c842347b648952852b0f64694a455334b11e5854333a0cb60e0469627da0a6abf46499b242666a6482554b514ce832d7ebfc49d5a26533505175f9920faa52644c89968ade5a504c905ba368212b414c85ba65a32d9c82c63264ccd09928368fa7b294a79274cd263d841cce768d21215cff9696226684d548489396a851abf19a93a12294952823da865ac983ca46496345533a0899132d112e2ad6e63ab65a27e7b28c64956b718f1915a2b4a13e8b74c96a2dda32d9c858b1e4a17f211fe26ede284d163cb60e157412826899c589561a2b15f87d29593512823fcab2e52216e5ca35a32d7ec744694324aa1d8c9ca87275693911f251ff072a655adc3fcab5682548f7fce59a4e47fc1d1b415a9272429ab045a92949e825189960ce45896a5696624eab50c9446a527fc1d7e2551d2dc31e130712a86b0592f9)
(br 81
(k 9 14 0x1232fcb51ecab1f294a470716210255d0646fd11a3fe822048d1ff4125e2764af95f8234cd409ff41918968d14251a58cd4f9063a965a255fa2851b41559232661fa9b2ae474107fafcab7ecd429c994ce5e2844091abf83ca4f9aaa447b982234fd16ecd409563f4cd2545f96a55a35fe142669147b1425f956990a73456e26c68aad7e8d9a83dd3668a343dd1aa10673e92d4cacc5088d275a2ab19a4b53a50867274f74c855cb49d142f746afe52093b36822dd07a5afc54cffa5ad5f33911a48d627c8b11632921af904b94ebfa5bfcf64a51912558c8d362d4a19fb1711aa0a525248b96562183417cc9c9aa52f71f2848509be82c755ab43444d9a28d3047bac64613a52adc52b044a456a5e4ab18c845cf747ab556247254bc58d6433502a99562dd077fd044e6a633682f95a8990c79ca343fccd4c89c93996add1b4104e5ee8d5bca43dc999ef2948e4ab109d5abe5432b059963194ea1a2858e2b45996ea11ee63c64689ef230d14eafd361ef2541c4fd42b713a7fad48cb1e56504a10a596b44928a19cbdd571d)
(br 85
(k 9 14 0xc92123465ab704ad4b2da09f216b2d64b045065a1828f252325f31f9294132490a5a991f2b5a1ab40f2849833548847d04b1568a48da9aab592fd24a2b4fd8b8ad4a4f9494992d51e0c13f4ad8bd044cca43068256be6861625fa6458e12305a24ca44506125a932ad978fd1f2c11f2ad3248b8fd22ead13252b0682948c12b4c97cd0c14a7cb04994885729d5a21296a64ad1364354ec164cbce6264fd14a244759a9417cb049a951a08c12c4a1d06462c652183417cab4969327e884ac55a2949b1518b9f2ad60b252f2723a2826493a96c94a0a728692d97a9d09568d115a42592f96087ea134123b2d1f268d2d6ec703995b29122a0c7532464a52c4968db411395b8a15685bcb68258c8c4e8b311e42ac43d962a156ca4a0899508a3ab4b5a8c764a0a62cd6f4108f488469633556842adc8f64c5c8b84cacc8fa0c75faf7)
(k 9 15 0x8f1927cc1e9615abf324f72708f2dcad11ec914a4c992588fd2dc99a0c8c4796e56ca6962528ea842c4ad94a3a4a532bf27283a3ac93dbdc4751e5b8a5adc2da96ad5081ce5a84a664ccde2b4b73b15a5b9f34b64b1c5c9825f84caccad14e7cb05921239792383a8448e0ebf3f823468c757248d1d58bf425aa7505094694a25e92c8d6212d9ca5f29272ff0d2308c6494b28f096cbe6684c3592ad092c8d6248d4a14e7ea66ff6489d1f45687d86b25f2c10fa84a4a2e4ff6892d1fe7d11ad10d17fbf47ca5325a5add2e294992345b9734124ab10a1469a24c95a25c2b52eb12cc5b87b2c55aa12963d942bf92850646a10b1264589428d48afe0f290a12fe0e7ea4b1d7b84e56e2355b2915a25ead2dd2f1d093a66ad4965214aad2de3b1910a26692a12710f34103e8eb2f4ba855a4b5254256e07d96d053315af960b258e9b))))
(br 93
(k 9 15 0x19309119568b12fdfb1d0c94b64a30449d1eb58aa1af924266890a4d1a5894a19b3b9688d136a50fa1f4f23f45d41ac5e20f64f91a589748490946a4d7e2fc2347d86ac486a5592434c726c4968a86ad4c97cc1c58d1914a7ca848690d58afc7c89586b258214a58cdc7c8839d893264a5be4a539ad4436761268d39afc2c6a34694b4c94b5290d4ed62f104aa3e7604fb04b242a969539b260e0cd46839a8d4a58c642e53e518b9459093064e1d44d541569a28d39afc182735fb244a8959d8a5254bf1419ab344550d3e9354aac6c6146a56bbc5fb1717e2fcce284b511d3e56a675190d47452822e2a9558bc4264254ce19d16b18a8589f5318e8b186afc43562c97e94112af91f251a845191543562bf16296a1ac9609411168d04f15d06b112146a820b263a0c9b7ccb42349928c46c544c91b21a08a5c85f22828f07da0a0d62b50a14689526d324854a12a524fb1509541c8562f112a21a9547936c912d15a4e54341468969ec96ca49c96b414c99221a8b2623ea1a8358afe0eff056aacb95299250460b264e28de22dd2102dd5663cb4f1a1a4aa38e866a84c98495325cb522e84b25291215ba4e1825b8b735d472d8b92d8aa12ab7c83ea84cd064ccc284ab96a8e2e8cb0451a33397f8ff1469099b2922a24e431d132528a38e85d7c8a34cc3e697177fcb47c8485271d9b91d5c84c94a475628325aa311d50642937fad45889b264b1296521334b099a0c8417642b17fbc4498f99988bb35424a420dfe52de23fe5b174ab260f2b)
(k 9 14 0x3044c95a6bcbc5c95ab7182649629796efd2024556e1825691b011a23060256bf62e12e96ad5016ba8c474f22d65a4e8b13261a0b14c94b4856b432425a94e80cbd5a0d6869e450d0d56cb4689629d7e91714ab5264b14bc32541a19435890d1930197a5c2fe822fd922d499979cd8213ad110d4ea6456ac44052a568a0a3a5897daeb50b156942c151c9c9795a4bd82304b55184dcb5395b845c6464c5dfaf713a1e45acb6024052f5686493b2f7e878a64c91329b0c92d4aa264b5968b1d051d3c93b3b83886cbca0a2efd094ab6825ac1cfe3c4454cf0d101474c978880a3aa50ceb10cd58b254e3262efd01a68285529412453255475245630709d5f89d2954114b1d2c5e23c5011630d64add164341e502948797896220480a6478ac4b74b16a295e24365e2048ba0e9c8a580bc68222e83bc5628ea2c1e2fd1e301939015b9ae21a4093aa13c60e9b518b72b4b9146474cd2956ef125e568912156eab045b24282735baae2e29655a9441956b112245b2632fd0fa5a85b4c866a3a5a8b178a1d162c4992528ea824ca845296227d32f14dc1deeb3)))))))
(br 102
(br 125
(br 126
(k 8 12 0x3dd26bd126b910d64afc81886a4ac98d8a52c4588cec9458c741a9c434534b85ca2c2f60238a5e7e32442c058e465ee162f714a2157b010995398ec98da6c48839a1ca714e67202f75e9411ee6393f4dc798dc054a1ee8d8a533d4c226368091b232f714ac733d04539197bcbd9226c8558acc6384db1e8218f012362369b63d054a065498c74d91b31d4f5111b31e4b012068d89b63d05920751e52ec7122b32369b58ab42fc29d7a528bf648a0b255a9324a5689ea960258d4f21a8094f9ea2c80a4a97aa67364ace362fcb90c956a4c5e8ad4054a4d5624bc86cd592b37b846e82ad0653c4b3448506024d5e2674a88dc048dd055aa517256ac57717)
(br 86
(k 9 13 0x48d8e7fc847fa3648cff63d04639fe18f259ac245a8499063dce54215c7b1365dc2ea30d26a42e4226e7faec91a86c71671ba0849a172104d54d3fb1e1697a861246c4dce64851b8b9febb11b26e462827350e16c780a94274c79289188f286ff41a5c25d728b8837faec59a4620dfe84b1c5dc6e2a2372311b91d448d84bd55393a9238a8509964b590519cab22ee862ee2f3586ac431e4a46c48dee254a90a7c5d266d8dcf442d8e0e7178dc960209ca6e1691b1d0322e2ce5ef7126202938bc6e1ac912f21a434acc54ba4dc8ad850d9a828ac48ad0dfe8322a99a4d2e2c5012260f2d78ad844867e2c72133a5aff0b199a5a404b197c35762aa44d439ac849fa5a12d2e92d7fa0e87156387344d211924d4c963a6c4790e12b154b4de648c718e879aacc9aa1a23e0226b7704f64cdd57aa93545d764552d2af3533a4e36f9)
(k 9 14 0x2c4b317a58858bc452c0566f71e22cd2d5e99258aec2ed26598c9167012eeee1595e94b0105994b3d80b24e60c93491a73b19ae2c426ab9202bd33a4cbb7f8324cb454d41928953ad4951625a8389615aa4c5153132acc9b6489b5dc34548b0a4d6a2249b59c05f21926bcd4294b1166c935e2f250d79ac2414e935e8a0acd922ec932cd4a2caa089e9a541b1acc528a713d7a92a6e4617aa7295ff0112629c9b35e4658850a04b19ac3424535538bd2ecc94a849a9c26ed664ace0219cb12d45a8b559c044daee1af942c6c8993d8488ba07317885f9d45ab5c819ee2fd164db248ba42bb868255ff3d09326abb8bcc435e7b091414c52a2ed431526a4abe42fcb531c5f94e677c9ae29c8b14e9b0b54d5271764850a4c5f936f95dc36362ec505375d89b63c2c3989126e3626d8f230bd6b9365f98e31d77090b1418b56b8acc2d764cd3145c99c2d930d0bf0d7498e6bb8bbc64a99)))
(br 93
(br 120
(k 9 14 0x2544662eff092c5d1d51c044c8ff5aa2e92c1c31cd728d3b1325bc745bc5e1a7f91d3fc86a331723a8bd8c435198ba2dfa4650d49492d8c8ca1a792428c9627f89517f2594895435f28b0b9284a5a68a52e87fa1a8ba553292cb60f3312a50a3220f77052992672fe0f3b35e4a3f5fe112992fc44a9ab726a4ce32296025cbf4508ee2244ca858e6b96f258ec0c12a7340e622fc9b8682d4959ca5cc71633fc9b4b9411bc9963a2f2d1425f8c745c508834ad5c5a97e205354ad8e7267518389e48b96a67142598e28b0a129aa3176662c6a38b8529929514aa14ccb44e5214088bac499ac89964c360e4bc295174512d99c643294b010754cc356f0b09aa864a3fd6a15c5299cb54960e4056e2dc3d91e24a9b5b87d22483a5532730928c94ac1cd73d91747acc7f88f8b87f97dae16a895ba8e9612a50ca4f93fcb70a1a4a0212aa592c5c51b5c8e12a5cd952540492bf4b29929a88b23c7758c345c92516eb5808a30ea58a3c991424ca4e1b1d04a9cd320fa5f51c2e6e20649a3c5999c5192628e022cdfa85cdc59c5c496028690b8cadc508b7528ff23b0d40d32d7378951025093e4dc1c2d5f24950d41c7ca0e6740a8c3fd469b8a127c7fa8c51a6e0e4950d8ba657f1b)
(br 100
(k 8 13 0x9aa844a819d7e955096b0d044d0394a044da56c750921107612fc1ce669b25a9989589a06a18688eccc8ec045886550850cae3b0947c9416737508957c88b97e9f2064fa844491d9e9175facc63a6e0210392a841ec6f5093645d7e26a4d9ce6f0d4c842a84508b59b832cde2f0d1175091759c0431d3645d2af947c6c4a812a8f8dc5c4b6168188ea2eb38dc9446c8f4f84ee369f4aad60207d4facc80858ca64a9b085207558e840d3340ca64aa184899841ac4e29b11d8490b4cd0392a841e666494f64dce2952064c5214a89f1ec81a164aa0d425aa661b07042830af4b13ec961210a92c2c4984be1285494e71b80925216810ca3eac42625525a7585a661ab721a818891f63611f1943513038c764a8ca0286c6d360c24090142a6c464fa1f536b11160658bc95198da444751280a9566fd)
(br 95
(k 8 13 0x14301212858a1255397fa8c7fbf43fd4211b8c942ff519fa206a143450892a8612216b5216a186a8d03351725083ea4aa151828e4aa184899a549993b59a06a125a21233cbc3ec2d42a38690712a5053345d4284a8c4a972fd46ca451843512a35a84fbf57228c8b90384c1d4224d43126b32aa59955869d55b1d096acd2a5a8957e832c5ca5a5a952364a845459cb55540c6e0286ad5462963a96a951fe86a5c37a447fa1a505558da4d5af90fa56883c0d424844acc41bc938aa844f95e36216949f481833a8e16a108dd5444d0394c9543093e5022b42549320f1340e2aa17f87d2b4338c2953e408333a2e552d4a8867b0a550242d4335046df285a5502909032542da173510b1d50d544f92a8e91d8d8a11ff5126b3185cde1a99)
(br 90
(k 8 14 0x998b1b1cdca4a434b11952d372e65e8384ac56cd692146d79ed2c58e2a35e7b378dc242cd4a037ace962ce6f1b5ec049b9374c827e37375e93758c342052a10740a8c995095a5c8ad4bc204bd1ae39cd66f250a39b8996bc6e1205bab28192a9428e362de5abd80858850cb5333516e1374ca566abd86c2c56a324cc478a15065a4d456d04cf1310b5e9630d1465ec0672284ad17256d0423c51d2e7b0917a58c645ec063621a8ca02bd0a184a334d83bfc4789928d193891b14b011330d4488f08da9512a35985188523d378d937838a34661ab12367f88941e1a995089f41d7211b84909aaa324de1a7526e8da1a9956c7483840a25464348b896a06022061aa32be14701a5c6c204ff96c1d2a049933557f847d7d4b8dc8449c055af9)
(k 9 13 0x808998688ba56721370b92a8c84832c2e0286adc132918592f496128688ba44639ff217c8a1a94f980ab499a3a58e2e2b5077f8ad264a38588da8c8d92556a94484ad528938dc760228d3520e518a341e661165690ab30dea38dac43fe528e90727ea385813e3a938da661a05d206568ea16a326a4953549a172f25228e3a99c1c205662648d2046f519150ef350ef1d49c6e121174ce2a84c1c45e1a84a6aa31014254622f154260e8d06f8089498f2f84a9447902638c722681858ad26689c1dfe106a54bc63c961208b131370b20e9511b4bcaa4acd61a9996a844955a0fd41e121bd094bab4ea11d42d229b28c51896a1285a256e975e8ad4a50b10956cd41950d4dadc56bfc5190d5b9fa1bcb7c249ac5d5a9724a46c85c94de455fe2128bab66aa15884a92541a8c42e9e1e4734d912b704a5674f3f92f1dd262cc93449331fe85a134f4b8929fa6f42506ad52858bfc23cc784889bfe7218e4dc2c9386f639aeff8da8c2848ba12a37f94b0705e9f616809355351d8484189a9c46599c2ca32c4a56badc818d72e50345a121f495162ff8dbf51b19)))))
(br 89
(br 141
(br 100
(k 9 14 0xb524437a548684896267929f22d63a8712a92a6c3a891929250594df3386a4b0b0de98a5af94a9ec92a2e49612162549944c4e2b50739b8b5255e3178692541c5a92a52cf41a4494e6895296b1d80863a6c5548b96199d161a650b09961a41e0221c399bd12b506721a809cc8bb08338e70d83a55f28f092a247d4d83ea2c434fa9b589253e52207347838923b0995170d0eb010b0a2cca1f49323e032554adc8e9239288b89594c960e12b3585826cfa1c5354acc5f2494928d7aaa861245c3e82da7d6a0b69f8bcf45ea825062e4ecafd061725125424e64491e1cd6a0e647c1ca0a254a0e7094d9431d80a140b627e2f492c4a0aa4a08f111639d062e504f18ea242c6463c4b18e9c64a246890ea91aa44d89b494fab186849522589f40753ed055252853a2d620e658936339f4711366548c8e3224a850eaa927a12539af512a580bf426c938491d3e4438fa1bce69b0f9908aabe5628f25e4263a7ca4cca06339a3c930ea42ce69bab85ba4c87123938fd4250143926253093e5014799c7ea1248e0250909404f9478791d536c721223cc226c54cd231a3c7c8b591a1e0273a08f90c247602405f34120e232617b98f3304aaa4ce12aa9638fd404e72518e2149b0ea8f39c24f6ad)
(k 9 17 0x10a9f35d011ae21c859bd5a2526f10f358c89f2b46b88756c5646b109b809174243398e6f56a943f5ae4a94224450a7c4492a50b5e6a21a6f20ea124a910a19aa7c48e4a21442c5e1ad758886a14952440cf234aa7c03794f3d91a16828bc057a27c428ca9114f29d0a2153f0d126408de957c8b727b350539a56e37926509172f66214f231be7a24c2c5af3314e9186737d3c24d394d6e69bc5e1a45e0285163258e885cb5253f44a9429f24a50c74918897eb5c3f68292a164963a23a898bc054af109f86a1224450a7e5222ea0ab456c342b4de8bc0492a1a2a60224b014255a698e88b8cf0d3c444c7492a2e42cf13ea440ce399852a448733c4fa9f1124292a0e2912248520e85a564a8489528c4f92a738bc057a1d4652aa7d1555493a3a93f0d2728687ed06aa9504d25683010399be820de738ba12ad7cafc4f451afd3e28dae35c448a327a85a0c054a29c19cd727e1a84891cf49edc42067b4180a1441c8980a3c86a161f53e20458d274290f2342e02a35e8389422951629512a30a0a257a52a3c2fe6a20e6ba8c9f21a80a9e462e501498a111e224e70152a144f9152034143901479011a526ad8e8a30813e8a7448f12052a671131d1313e8b0a052a9f1122060e24e58c8749e9283a054624c83a050d4750b0113524e420f28f11e6f0ce9380ab5f2b5))
(br 133
(k 8 13 0x38d545897a869f278ce4c91e212a4dc352564b1c09bc9502a12fcb53261a10b294b5e2f71014586f1628b1169d202a57880cb1d45aa41f3390eb1d45a757e0751f492a424cec26586a2c9998e9b64adc32484ca49d162494b735d930d8189bcbc52963253e4508a1588a164c35ee42484a1c848dea506f4a9254cd094db258ead14a33939438a5838b12956e12d8ace5011159c89bc35095692527443916c78eac5422f47c9258e9941d63a5e9f29d1099293986a02815f91d0ce20292c266e730bf41e02810758e9f24d4815ec356a4750112d25296cceaa80c1c8c88ba7463a2d0a22ea7a04bd4a843a2c675ace5e2a3)
(k 9 14 0x15a233294760ea11072b5f2b50915e90d424f79484da8cf78e894c5c3f4ada5c9c26d6e255fa56bddf2bf0849ecb723b072828ea2efd7b84a8de4b5092dcec7ca6c2b5f34b63b244894a1947ea4a7d113a5a76ad5890750848adc9da7cad5f849ed69dc1c465aefd14a9d9196bc95e20afa133b929ec2c61ab724a255253d892cec2864a7b84ab42b64a8687d29432a4632fd64829af12fd6e4a4c708baf8def1116bf7ed6c568a7a125ac1d2514a5898efd8c85bc64ad0918c95b290a92256e57d5b0d232569414264a1bca0c96bec7648a513da6a4ab7032a9632fd788c921a4e850c3592ad13a434495e29d45add7f3b8ec0c474d7928a12d44dc961a17e4d9e2bd47602092b258f01162a181ce6692b25370d5684644e8c945c95e3030c79d8c9495362c497a4b1d162c945c34a08f19289b5e8a6a4af1528f731ca724a8b26d93015b9330b72709f5e99258c0c20d6240e3a8b0ad5897a49d3364a6c495025c91d3258f010914049f528b29a41f5014350a9f5e89da54a527c9b649194f442c344da772558bc60e0a2c7516a514ebd21a63ac4195161ee9b5eafc40522117506028528220e794fa557a2551d2828ec941963b1912b015281764a7d12242ae562f10ad4f8a71018bbdcd624e538ce2c42da7e0e5bc0cc79d82de82c74d829cb781c948ec045ba52152b7a298f191630d45b25fb23)))
(br 81
(br 133
(k 9 14 0x2648d101469154042c689a064b2d123194b8b1a9e409fe7d26a32829ce52f171069978af42060e2048690d409577899e723c6564c483a327324646e6af12053e1ff2d1ff0712d9ca342c72d40af602b5047636b780843af45297ab717a6385e9f48ec2452c056e8d8c89fc644cd8f2517a4cd6e10143502bd92cb44957a58c252e4348693228b233eaf48e85922e322661a22e02b778a6c21a92a0d2b0849e267a7a0e3c656995a8495030710727e9b8a9e227492b1e3339081116c78a93578cac41cde5a86745915494b52c88563c7562a109287d8c837ccd259692d84b1d2e43483c8c43964c75090d21a752367fa1a4b602f95aab43c43fe5a9fad49926e4b5e24e61b3311d4d61a4b50325094c95027fc252e495013c5331e2b1c6e2e1e24b602bd26296be4067aabfd6a09140a6d2992c6c3c57a1bd1310d4096737a6c86bfe53338383ea74107457c994f10914250325089788754ec6440844be4992f4448a7ad4b2819c8aac84f18ec34234bd9894f8685ea148d0d64da06aa4be0611d8d9950d21a819fc056ebf)
(br 141
(k 9 14 0x26c9598bf42a54e4d821692838506aa5b32a9c41cfa53a6d7b0114e4049aa9c2a68294a6ad75b923254388ff80a9d7a22a388caa71fe84b5d6319083ce51a8e86bc8d070d72b69253d418cbfc4d55a6bc242164614329d0b238ec3562a110d3e49926a8d538fd23a4cc348ec0536123929f4328fa2154e195370d26a23b03246d792a856223b0d283010ca4341be3a475fe4bd411a6470142a9c45e023f5354653d4051a58c465fe83a1b392827fa2f0137a557af1142988a5788a12b456a622c45351e819eb5e1217a4f9aef117a58cde1a1594aaf42da6f418089393f8ab5d070d75897b0d14a1ac46a9d7b019188aac43c52a3c5af3d2b41c57a2366a236822848f26ad758c6441d1b017f8652567108d8088d11b2338a9c3490914b012470d6ba246b88521c83a2d62a1043927558492386884d54a8c35013aab63a4755f1f50d0b63787d226830110278a0e9590d41d3e0ce812a70780a540eb559083aaa602ad7cad47ea2e7f8fd143011017ec5c33922808a14cbfe82424fd12a50bfc285fe27e1a990ff78a1227e1a819a95524a8cbf50d06b26d6e9b8a72d64e83c047e89f8694d10a4ac3603170918c8b580bfd7a2563f5154890910b074f9f45e932409fa3f5074c5e295107959159ca84ad94848995093c49284cbf66289085246aaad11a0de75215252d6620e2bd0b538a34a90a9328654594e91aac04aaa124fd55808674ca84224ea246852d49baab0110a44bc4d24cc363a28a9a82c9d56a0cb552d4a593637d14fa4d427de2fd41d174acc429cf63e891aaab45a8952d6b59884aa9cb5aac04329015aa5a206aa07d1d495b5ce51d78c35f2bf)
(k 8 13 0x10d28426e1a26c98a35fb230506734b7fa121fe63d051d7ec647c8f9a5823d5af995ad47f850535a5bfdfa14256ca61226e1a262951f4ad21b551174a9435555a276634b7cafc255fa8092b24a86ac5422dc53af43fcfa329ae31d5ab10716b91d838b10b17fcfc7fa2dfa8d091c9562a18c92b1ff0911d869fe8b5a88ea475b06b92350c95632b1293e94229d7a29d6e9d11d4954223aa741cd75a91d3fc94a3ad75ba2de22050d27422dfa56a56ff0fa13f0920ebb9fe8baa95a22c83bc45690750c2657292524e9e2274ff14ef195c757f03)))
(br 129
(br 69
(k 9 12 0x8f3fd071921ac924a2161af108f1e291992a78d87b94f2b232246a778c74c992892bc5234760ea1048d4ef142842c8e0e4742448e9c50153c8c4f89aa8a8d27e3a58bc5fab923a3dcd71fe49a964750191a9c29c5cc063b0742852883a85631d47892bc50d4cad48087fc8c296767fa0e321fe83058c8cb31d1238ec056a24a91404536468dc75e23c4244ca5ac645a9e2a2c049da52224549949d12258a027d91c9499906195191611768a8991c35922c229e0206548a02a77ec8c29e6a1948511aa78e91d58bc572112a522a528e68d21a8c886a66168ead42d4a927632808a92749986b244f6428ca522e4895354346c41cee3af16badc3251d508a11d4ee192a17b92321a932354e27c2e88591c760e1722e448bfd1a2028d64a9c949233fe3a4950d64aa5fa1e2891e2954343fcf18e883bc53e4942a92b0d64a85322325a8b9246aa594340fd33c8d728d11ac92024ae524950d648594363aa9252434434ea92bc63a0fb254644eec20fb3b92c35929d1121fec986a656ebf)
(k 8 14 0x46d1511e5b92b4954356842ae4a111e238b749cb6ad8dc7495a367e92517a5cbf429d1ab72b65215a5a88f50c942a4ad37bf63b1921a7e8a75b861285091422775f284f70d56846463c05fa5ba9ca104735ca19493a083afcee1a1bc50d0486892a125aadcf723d7e36ad8eb248d81c632fd46d4e3f572142990e62dc6d6a29d6ef10f18e90d4ac5396e5e2132925ea1c747f8f794cad5a7e8496524963a5b1fe8e94124b1d3fd2f2dcad6e22a912b44c93e254a164943213552855b2924a1432578885264ad286820bd5393e8514e3796a1a612ad14299aac7636bf16a5fa2a78a569790d4ad2f568b92b456c946bcad6e2e443592ad0cea715ab708c97267539adfa2f4b50995bafcb924a2669e10a530ee623e91d15b5b932c98686732464a6448a028535a9ca1192324fa2d45853553b261a50ab63723))
(k 9 16 0xbf3dc2e4a15f95b0917f0d16e5684be67254b81cd3252ab58e1632549c97b1e1ac9064b1c49d932f868204b138a5c5e91aa0b1c2de82f710d4b91923292d454163b25fb23063b2457cb731d931b8685c99214b193266697192c717f1b7e85f8c723e32fd7bc742644b9eeb798a1a0fa86adc53a42a0ab48696e4265e435fa97071548aa931a29f56e1f47556b1d92f90d731d923c5015c881324f75f8205e23797e64ccc5c97a2468b3dd6223725649c44cde2404f15c8bd204c95fa160e3c4435e210d6bc6d92bd11641e361070d7bafc242a964942c74c87c94a48d62970863f92e424456469963a840fa86c1c2b8ded78d838886cccf725212436672f4b886ccc434f7254240eb2186a658ec9568d70bd4d5af190de4cbc4516020fabd988ad4641f50b01aa87d2661a202404fad74664ac91924189aa0331434789155151d8ca0286cfe460d764c948a9f2515e33109a9c539469311f562529931917e154b6939ab9d46564c36668b0fa848f148d160bd3ec5456839c959309a5856d5519494122bd326327d2723264b310b156a3a9c9250fa9c9d5930d99a5c5f8ad7c8b98c841c64bf8691926a7c8f92ccc44e51d99c35e2f70918c83ed0486ccc405032515a808bd29633094b81d4a598a1b2313998a1b33265e23c5092b5194041d6661d5330d07d39a022661b2564b1d6f0b))))))
(br 126
(br 82
(br 86
(br 125
(k 8 11 0x63c4c3de260cf034fcc79dc65011825885da5420c739dbde02226bb12ad31771ba0c5c9d8c74393b254c2176d7081a1e333b4884647939906f726e956083fb4d091258489731cd38cced63290d35c8899fd5634cf7398ab26c87638ab0ab2ccfe2ac9f39bdc27ce64db4c5590e4db1c664dc89cb416313b0cd444d019a88744c9f4657a4ad14ea1264189f4bce6f712fa2a530302c9ccb316139a7cf24bc47a7dee58b4c4da8258b1e7711)
(k 9 15 0x28c51a029b146cb1363dc731aea36597912b375d90326c518a359b2c254b18f8b159aed071907d47d3649d3b1733344c7fa272d1fe8ecdd7623a88c9d1f45c8e843ca5af19119445ae0e6a33de3b3708cc9e5221c955cc8d969723611ec71414389ea0279184fe44cf742863d048f215631b59923162919fc91b1c93839c8d8e0733eb1d1f23d2f134d90310e73166f70793dce69765b2465a469b9174759208b1751951405111fe9dd052a52c6389764a9e2628d03193134791b24697246c740c5d8e691844b1c9764c4c25cbb48a2248e02950954b98ea38f8a31471b0378ee92cb43bd05767bc4dae1e4950f24ac9c5bc0c93a4645e267f0378e74144889c248989991d04f20de39d052ac722e92892c7646495174451d89bdd66ab26e45c8bcdd2912e53ae6861ccc90e69727e3e5988398ea314658cdc398b14f91e49b245196228cb18e89f2c676222c789ace360be2bdbd2d1114766e4dcc98d89704de826d5895dfe12591b041e4e741639f42f4c75189bc45ee8f12948d8229c9ec262225d631f08ea26c73084cbdcc788962b34d894a82950da4aa3c63992425173c9464ac7c84a3a21489089a09e495638224ae378fe792562e113309fc979cdeeb355855d8cb307f1ce52106c10b259d062e950531652e1f53641820d225759ac576d3))
(br 92
(k 9 14 0x11a22e321acb322de303091c0d1645d234652ecb0ba4392a7b845c6c53c0cf73c87ba6665c652efb0cb4591926c8cb2d6222c91a329b2467bb2d2e40d13262f755810e7b99d1653c7ba2cc3311368cc44598d611a8c99d164dac5a62ac98c6c48d6648c974595703045d3d1933b4de31d08e9e317558a712722c97a5d4eab9187892ea709a90f4f29e97918a7c75e28b1e2a5a329eaae0622f190874581f50e650d63ec55174bc8d9613f1122a27e2287115aca2e88a5496a2e91bdc33885232329cdee8189b4b8abadb4f4646545cbdf7010974588ea2de24751b5989994b81a2c40d338ca5d9612a59a2d564cd033dc7b92ecb0f74baac8a9038ca2e4bcf740e228b7db5ca68b16594d6093344c99a26c132c2566689cb52e227170d689c25562761dc7d99ac44bcbde2234359364bd2e45845cbd174ab0444846563174a9175992644c3ecec4092f474fb4f4b846a5453d1a53de28cac516676988cb04b116289c44a7a3258a27170654649b6088d34c69a24a6c646533cbdf6bb)
(br 74
(k 9 17 0x1412c4699f658846ccf4113b7dc45669111769881c45f69f094bed82d722644e2e13341559414a49493ba0c5da62372911b6b8d796c45f6bb05dc4d56698ab918bb0c17db5e521824798ed32ac34df747039b4cab8baec196bb26df655b5e821f669ac40d3339464fc5e82b328294aec9491759b5de325073698b3789560cab32ae220b1458b14db4c6096263becaba38304b37b879306068dbec14e36d31f628d66f14f820c8b2369b7db04459e2b36b883a36f122a2ce36fb22a8d87383b4c8988db4e9a9bbfc4dc63a5df60754cd0557115dcc4698fb5e8f120c9db4d661069b11703063ac51630536d32ac699626394d60bec819f628e967b8419168f58b2e8e4444693344d2e141b3a3e811114a4ffa7ac5062c5a67d9147d8812c5a74d13b2c506b324e99911898ab8da8c3fd3b2288bcee9a5353720cfb0e64fb4e8ec11fe8b9293fc9dc5d064b9f6cb5dc641aebb2cde218e59d0459c5d5624eb3466064b465182639667523697a2c2ee6e8db5c6090359cec7b841aedaf177d84bbec78a8c7d953504a349d56c713f46cc77db04638795595927c83d05e21e26727e760a3a0bc4ab93ace4701)
(br 128
(k 8 14 0x2ed67191ee9384ee2ef747b2412e51d2cf78baac23a892f41123ea8daebb1598eacde222e5db2c7ba7a06b24e79a0cf62e3de3a4644da327d1179bcf65eb3648c91ee9b192a717651b5c424a98e831946d727a1fe5e7bace2e8955c6c32a7a29f2f64a3225ec946497946f18ec0c439ee4dc5997b1ba0859c6d3e2ed032ce5e2071b1ee8d9772f6b89728b0325ef79d8831164bd76d73de2efb0f1458c74edf608b9893163d8c9ecec64c9d562f48d1824ca3e304b735aac8d98e7bbed3616f1b146ab6591b31cf11eeab0789f68246cab92c748190745d255653d8dcec29c6a1419daae7a11b26ce663b24f13ec9d6723)
(br 68
(k 9 14 0x11f0a32adaf1b0bba09a7132b20ce5196eb332e8234cbd4f8a92f68f231ae5d8d72ec579a95235cbb9789f3dc19e06bd31cbb7d84facc4faf4bb69c445b99648c63a9c44c4996654c6def415582ae068da8de31d02bd648dd04505a67dc456613788b4d3e206898ab91ade8e44c8ba22116b3a0c6cfb6b91706f89d04a0841d0622fb1418b91719e22d35d88bcd48d86bcd62f4106998e39c4e6a23735575663fd135dc45933d117505665d8b3505472ed5613e2466aa0acc4da8ebd2eda6146b32ede2505174bca888d9cd0311e55b4cc72ee83136493109daa70346cf798c8c8d94646ca97bd0444e365d91b44e82c911b51bc63b250a365889a06b72eccba38611965997a9107319d7b11648a322651aec8da062ee26ff12f28e367d85999c7f28c55aee2681c45ae1ee5dccc31d467bc8c5d98e55c0c638f731d363dcc7558c75dc4e3b19)
(k 9 14 0xd3226ab182fb0c141a6c8188ba59467bb2c519964bca359aec91a3e7d84590e22cd397b054e21c8b12f8da45661668b166873dd9634c69a1c7d93b69cbc93bdc938c22f4e654c4d1ec91561ee51b4c988c947c4d366592311ed3176699e28189b2ba54a2e46a30836593618e8b26e46f7069b1e764d97655c4d671d146898474ba4a4ff60a2e060833392f4baf44db05f6236a35d8bb46c45adc22d06a3599033fd17059a04c194a8240e233d08160966a308b59aa67da6688a3af765b5c2262edaf417d8b1177411631d69826c8f32d534112343a262ec9b97b04ae847d0552b1648b148c2edaf2913628d771d788d33ec69a6c7db2c3f9a634d669f0b10975b98e9b2cc4bb2e462364dacde223622e0e3c49f16536b369c7428de27d85969858bed964bc4fa3af120ed359aee6213b5893e8e87fac5928b18230592fb0f1458a2a36c960b4c2dd067d87fac5a64f84bade3a2c42c45969a26c16489985769ac488c4c20c9789adc99a36a35da6c519311e33b6997611f4111347c4422d8e05d9daa51eb16489dac4bb16247b2447946f11e23c5461851ed38eacc8190346d4613340d16fb266979ee9b2068da8d821468132451bc5660ce60c4c40dfe8d85960897409e2a35db5e327d))))))
(br 74
(br 127
(k 9 13 0x35cf1029cf74356afc918bd8c90713246e2246df27b5f8519235058e8d146bf12d56888cb4f63e4834cd46974dc4c2b4838c9e25f8c115a6bc6c41982789ed462e4266824e51abf17e2fc838c88da3f3d465e2b145c0c568c7a0850d8e53588588ad28e82c7898b92c48ba825194163ab4d78d8789ec5697268a345681a686ad63d044195a5c8a748ac606ab17228268a355a15b1b11b030ea2068dc44d222f1b7c91aa35f9030d78d8ad35d471723681b455646c8b0bf2ae8228ed122e324f51922de30358b2c5e86758881ca48da264d8d21630344ca33ed051a1f51315a86a272d4b8d1232264d18fc0c8b8a3162831628b8accc2655245d4641d1726222e7ad746c6de22aa69113a09d489be4a0a6228c9b609a28d09b98a1a3ea644b8f61e2aaa6286ccd1622c6741ac57e23ed122c8b94196c4c35e821ccc735da28bc6d56bb11b1329b5e84ba458255845e6a5ea45722ad760c194a34948bb8baf49911a4cd055a4a42a8fa116675cce419e724dd773111f48d164c88b10e838534ba6cbb99d5447d179c9179a91546d1f9ebc4a1aaa1565dc5c3ec542b46748c8e7a20cbb98d0445e522ecad1ec5d98e67a0c6562d3)
(br 107
(k 7 12 0x88b2c5dc4c8b9350b34cd05290b34c9a2167173465a098cd532bb2ce83118d88b9a311132204264812acd5a23dd674189aac40e2227a4cca5113e5664cc5c9a31740c94a6a4d51a4a535444d155c6d76f12662b6062ecbd15392ab4b98d88b2ec2f6a6f715a4dccc56c0e1a2ac2e55673049af4993291a2c73555aee2e13656b048192ebd12e4992f5593eb9055e6b2f55aee22fb)
(br 92
(k 9 12 0xd11f6459a7010fb808fb4fa045686722e2a32cab232fb22d22166464599bd16672b5a6b11a6598ad4d9a22cc2b52e63a6df6bd0809eda65593e1f669c044fbc51a1a65dbc45da340ced3469232ec9d93b5db4e334d116698b3276a7aec53d76244bbb0b4de3355880e63fd65e2b320249878a027b59b4d7b17048c8d6217f1b1672312358b4e9e0cb46c8c1628d5dc642c5962c576bf2722c55a5db4e6646cb323225e9e48d1993b2c8da66bb286598ad2cc59aee9ed38b8a7936812c42c55a176812c4c1a7c34544c1a38a5d1e7627cad102bba7c643dd3e1168d5dcc5f7290b1819135d9236582ea4c2c686116b191b2c1a4b15dc4c5d8bb688872c517035f84b63691a271710344d2e4592d5db455632c2eaec5d903123232474f58a2c5997717788bb19649ab48191b23303489030f2b38089d91443af55a7b15a5d84997755228b3408ab2ecba2cc975ecbc45ce6819760bd3c9cdee48d034ba7c3dd564b97e40cb30bbaac4e322ab191774f78ac5f711)
(k 9 15 0x1ec3d8f9838753e42b2d17caf5e31b1620f6812f4b178822ef13dc6d7eb31028892e2229ac6c655faec2eda24665245e2212533bc478afd62cb2522028cc5c59a9e222ec98afcad345f22067ba374117ef124a53a2f1958aac4459606f59bc4132b33998eab059c950d7c85d8ea97d550188afe361ac5f982589f42c5064f91156a030d0ea1bd7a588ad283014cace464cc99bec2c62ad32367b93524d4769a7c46ea624e661324b24da6bb05fb2c2c4bd2ee4ad3838ab146699bc5f9a69f2ee36f90b12644049951afe362ec63acc2ecc78fa37637dc448d9ee638cb28cea202c146855aa47ba3669956bf2024fb04a08eab34c829ce71b31cd307597883237010c78d9d68246a8d7a32c86a0e8b1829725e83bdc305231b34d632398a6c7d9195d881176102bb58d16822ecab156176812ae32b105d8f759968b32048fa0a32bd4884da641a6ad4ccbc4da34568a32cd02166fb08d56a6d8e18e992b49155d04244d631df631c9728d071468d20e31cd34ccbc598b3409313ed8f414daf4488c75986b698f721a4ea5c4eb4d3614348b4d56b19183daccbb1ee4d98e5dac43d8b123e86ab53645c7d4b5769721a1ecb32b6362445190d4b91b2750d7b9d53634459c5d1b2ab0d5dafc2b53a868b141a960caad20cb38183dab40e70d3daccb17b8318f6b307332873539eead8d8b1162b3132408ea25a8dab4d29b6390d46c58a0c975dbec638992c55a0f6972823d9ccea22e53cbd412c522ab888bb21a0f6912ce361a33126259a374121a8dd553649ca314148bdd5646d0d23655a4576bf055d54ea2f4c12cc3e936b1418b129c9d46cab48925265175db4df313))))
(br 66
(br 92
(k 9 17 0x2fcfb13a4754ed30f2ab0d38b92f7dbc4689ae34c569aefb1f6d13c89b2ac2ac8b81976bf12f53b4c7b93189822cd39f9ae8724cab97beeaa206d7788cb246ab12380845c4531406aabf2628091122298c4c98a2280afc99bdeaad3156699030b2d345caaa63335fbc63a69091c5c97c25561e43c868d565f11177297d8bb1095593653c44979533ccd5a68111b26d7e34446e3abf2cde22462b653532526902b4d789cd53188a527b1294455a809ae078a4e064b9ef11aacbdf61133d91e49ab4788658492f7da6da6bd2464d8f748df612f1769848b4c68afc8fa36f11015f9f62ec91405a63ecd378c5c9895a4bcbf1a7139c94b197270ab53c0c9f8a781a2c4ed4ed380c8e6a34d230a722cf791883a9ea744cf7698819a6a71552ca2d7f3111b2369fa2e4634dee22c9ba62b71170311b067a7d8d5d2baa7cfd17235fc044dbc63a47432d7e7dab45faec7b9a67d86b5da0440d7e3de466992f2fcf77da46528d098ce51a599961174323691c5d56122ab15a48b2c22d1a4cd13aaaed7e111277294d556ad113aa91abb7d89a89aa5d5a792ca46e6a22c9ca9e4612efb22c48a9e221b4bd8ed543fd1d4582dced4e488ab5683fd2e531166b1dd768d6987fc8c91acc53b4ccb17e32c12d16d32ce9f1d0ab5991d14f3569a45e2b1)
(br 86
(k 9 16 0x5b9258e97a9b32c44d463453647445d46ff65a34519ee3fd621116bc5c889f258c26364a489c451d122b19188f2ccd70c77fa126ba8c49e867fac4479ae35c8d98ef92c56713a0aac8d9562acbb0de4cc4ec0d0e2c4facb07324d965983da8c2891a32a4cab2cd231b8e8bd11b2ad231d17655ac4598b7112938d957410f629c49967418d97655c4626162bb0ab88c4c166b711a938ea522c66a0b29ad56231b8487b23622f1ba1a1aab23a94a1240c518594990f1ba090358b2c5563684aedfebf1ee07d29c53a4c6f39c6d7e5887d24d112663ebdd3611748af431cd24688f31d7b4115648cfab10b1538918bc46261d48d20248af486a6ab127a2769aa6f1baac46122f488845a0c4c5058ea31113d87523576bf0f655a3e08f41426aa2ae1a28cfab17fb4c919235895124448ac66a18f23a089cc7c7b98f231452c50e2c523350ab436066989329e372f888b11a25ea6a26b1baac4612049bde5e4bd77116bbec126558934dc4cbf308ff0d27cc4c949f3092363dd964d8931f69b89855c75ae1f6f713f1b1eed384d44e2236599a634d367d1a717166155939ccf7899354bd3d44c97a6e89bdda70910e4d838a1c27cf2d33de121371b6bbee221365f9ef1d1f68d9a7098089f23c478a0c6c9d65a1c65bfd62c9)
(k 9 19 0x23a3c5f2b32fc246bf8e9f2a91366b8871269b69824e3b1b3ec9189348e3a9b5faf46997eb1089aa53626d132128ea1d6644c5585ed46371d4257e34d62c9141152f14c8f17c85b9135988dc757e9111b11b549ac27e3654afd234113d5997ef164941424a09f2d313abf11b32e3af11f24751354b2562252b327d111665fc7478be42cde2137233fcbb2261231b32d6e7f8cb13612341b189bb7ad31b919e31d133115faa454863a9da62a49d0bb54bfd7eb1989f4788f18ea22166f17c85fd0492bc42fcfb98c448d892c6c6bc4e8246de2f954897a26fb25e2ce26d31fe3ed1b34d36bf05052313425f626da623a9b5fc957a44c55bfcd716e3ed1759844deefb1137b9a71755a444d813e59c6d2278c757e2829b08ec6cd35991b22ed355a46272564a244d8f15b8fb1f31326d6613f293c420e267f93f115f826536ab05dc4e22fb0bb55622bf3c5523ec43acc7dafc7893112398c9509699472ed133ddf624683109225a69f5fa6d7a2acd31a6870bb8989f29da62227fd557e789f56246c13e97c457afb20659bc5af0d0bf051ade36d70b32fe4f23a08a0b5c4bdaefb2fe220a0c6c4dc8deeab0b797bc45b897ade060538ca69265371b2ae46bf8e845996bf17eb311b0b38dafe3a9b16e5596709039c6c8ea36f7559031179e9ee2665f1b59b5d9240cd30d32cd7f1b1e223b1b3c57e9117e22eb3699f70912f649115f9a67d8fb0fb979312354647439cc57f1b24a5fb4c8ebde469b1368192f3ddf6d75ec041134da356e28c4ba6d7a196ff5887f9036badc81af5e246c4d63626e461764fc6e23271118dc243da36107114d9771319622e0612eb15dbfd7e4442a622bb06bc6c84bdd3ebd2c5f6d1)))
(br 86
(br 58
(k 9 17 0x2822c5931b1a22c468aae37111668685891b51d04fb2320607359afe3628c971a29d658f70a33de33331671b0b33c96221c9731d462f5ef2309731d4623741030977372ba0e4bd5491c65620b392c8d337bb4d371d17e28c8daccde68859b1c5147b4b9663dd1b49c45f62fcc909d5f992b311d446322c6461ec88c6d7ea30c746e3a0f697649452bb5543622d314546cc7a090d04bb4e1a8dd544992f4588bec516822fcd38e868d143ed4f96c3622bb3e92d0b74b9767bc649a96223cb3a0b4c50592f92a221ad3588ab0b22085992ac2c7a08f70fba0b1da3230b75991e25cd33e863b4d32465a22372f10e20cb43b90e5bd0d4b9397b92d63d55350612087b41d15f7114dc4c588971274ba1cb115625c49eaa9364bdc274738e92e25d9333658588a339aac588b3438e6c98d8c12ab114641cc39a1a974db24445ee222b339aae2612ec91cc86a03351ee1f5631d26e8f89dc7c7b92d4d4e713aac45a60735ecb43cb448fa5b554d5f709222a091e3448f559963453632d0e25c638968f2612227d3452e9b2eca08bb8b9a2ab1178884d9334bb2682d3898d34d4f91764266a1972d7cb04559178c91769c441369734cb247860907191829712363b4cfb415185598212e519a717b0d0c1ecbb999335522669a070d14646c88845a0b4cf640ca0a8d9625a9bc45767d5f899a5c4d93f40d1b8ca8c51b2c12f3b4de32bb23248d09aa9098688f68936ab0ab4c88321a7b4b8a33e84bc7d0d0ee7d4db4d62ff0bb8e90326689aec7ca22cb4b8a30a4a6b41445471b0d15dc4d562ac439eecb40c598a087184a5d5713648a0a6abb0bb8984b9532d7b8f725cbb97c45f6d7)
(br 138
(k 9 15 0xf2ab3ecd3196137505a279559a71d079146918d8918981f5231b0fb135fbe42ad7e246ab34c8d956bf8e8ab34c5d9a6bf7f8f93448d966559a63eda34189a647d84dc8eca9a9a60915f89155b2c4897f1b13665859a4557239384b9a69b17248aac55be626176972fc9b8553889136aac1f5364cb4dfe34ca0b442ed7e246d15055669d563ab11fe2970326cbb4b8519671b5f84caec47926b91134ca6da635c20d8f137daf426ab91a65fc76024a45ccd58226d6244c5597651b5d1d05cbecd394a3a6f2262e5a67dcd434cc74da4e2829b3ecab898cb8ec8c2ae264752910f41818ab146cb919354a43e89b2cd05a6ffb387b0f70326cab0ff8c894a3aa0c9d0323b335f88ea8e46cb0bf659571b0bf2c57230455ac42cd05fed32f8bb48c5263a6b8b1505ff032025888710f412c5fe524a4d563a6bc6c58887a0c4d6e1ff1b44c2aaff8d8ab89afdf28d)
(br 146
(k 9 16 0x5f9931b1412cc50522ab32636f9282123234d5415888698f235e87d64846cfabf1413eb25f3130b1648ab2fc25ce2c97cc247c844cf749af5f655992d7113197234b91b1ae48a8c245666bbdd5626459a6c9128c266469d956f769887103559558d9969111b48acc5d9967d5f83eafd931d051b45566997e35c2ecc7a8a83131032ecc7a89a2a09eeab226d31134266a2ccab2ee3abf4c8275665dafc0ff3548aac0aba0a466ad3588245ee49d1d51c6c6bc4c28624567278d90d0e248ace26bf7c84c89b6097e31d0e731967da062657e0fa9b589fc5f90e58a7592550fb34cd7948d744e821f687097d454191a6c3dc877db5d7a18f4113647b0484afc60a1d920ab488c96bb2c939ee30592167095fc6c39846cab48acd7e0ab609cd93137c8c917640d3a8daacd31664da3665a1c4b9a646c19691a45a26955a8c48d562ad3b69bdc4391b32d2215691a18912ec48b2cfa1c45d9569159afe3a65)
(br 154
(br 50
(k 8 13 0x23ecb1ee21229d09aa9a2918d868a4626ab055a462629c55523098dafc0977da1cf2bd126275ae1f6930104e7097da750e1fc7da269d0d32cd0d8487b21eb2809e536c90bf04139c4eaa68a021a3133fc5d9a2d7ac94934469c063a55551524599767d9c47dc06122ec559767dafc236bf34c7d9a74f48c73aa9033dc819768dafc8eb4e92b348a6448923608e2305922acfb1829b35c917b838c2460ae4659762ecb27da457e50499b0438c2491a6cd70cb6891b345f29151891a8c68b2c4bbed0e8d)
(k 9 14 0x3ece67bc45176ba2444c4b9eed7649c4435134d88da26d11a2519631f18258c35fe504c12268db45ae8d1465f94912f5528cf74d868a82ab1eec96b865afd0f1d0bf38889aacbf1766b90e39bec3ecb339b4d3234c7da1d6217e731b44b9362267b13ce6716485197f1b0ab6bc4c44d1b39b4cfb46c240d358982970c15f9cd1ab9038aac9e438ab7b955226fb0e2b35f8cb23689aac2cc424e7558d8558738dd5626bf7c8f721c7ca8c32cbb2c9f6bf4688dca5095042fdfe559172471b3ed1b611f68485d9a6b90daab8986f1fc5d9a6778dd55629108e9ff1b51863a8d361fd031fea365889c2489b4439a46819ee0e355504d189a642c313a09231aea31af1368a34166918d89f2cd4340d13a088b9fe46b1558ab23680c7458566274abaaa1b131554362610e39d5637090ab32e061568d9968d212f95190d5dbfc559965dae57e5542aeab1332c282c75984ec25968724647c4265f0d8d80e75538ac2c789a6c898ab7bb5d925049904cd562260a0309176176bd1565dac4be1e41ed6653ac6769123e166264451311b099e9118686496246c4ec280a6c4051a10929eaa911175da3562b9698bf1039dac423697c44e65dc24122f734e7213a63a1e060894eb243f9a67b98e68a648d3989923445cfe244eeb15dc4c52e368187124439c45ee5db5df655))
(k 9 19 0x47cfb17e69ac4498fe3e93ac927a4a57216317b0a028d14e2ac831065db4e2e5952f44cd77d89f404b2b0429cfbb289b978d74fc45930d15641889946ab8e88f58923226918ab2edff4120689956156c70c72fa8e471d46b444d8bf3ed0e2fcd33ed2634ca31a6445f68f3c86b98448d464d976b11466989b7d8ff5db0448d465d9f6d146841c6459afc8488f37b4c2eea2126f79dbed22bd15268883228919a75d2a47fa270d3444e92e5f89d438d125c86a74a931e26fbb28a908a54c042eccb4b913122a355b463a45d232bb130bb89aa448d0f194046b90e3ecd789b4421d3b4898228d53290ff4ec8fade922a6022ec8faac8717665a46a368c751a4648ec048ed24499363053a451114d89326c3ee229db28c146c344d97ea9648699f69b0b35f9a67da4c34c6bbed1e10efb4b9e4a087b9fe91a6cbb28d822ec91a8da28d5e889c648caf44fe27411a68c88cb0592246a49a28d32682ff0d19ba4e3d927a0886aacd3136c9344fb1a299978975045f95669a9c11e499fc40e1a9d25ca98987f25ca96bbec7db444bdae206639532f8994193b240da54c6d0d31e2699b28276fb89cb527227411f66b972265372f5ec441925fc263613339b24bf89be44cc698c9334ee127c8ab1a46997e990d346c8d9570353a1246e6671a8855c8c55cbc899ee69cec3de7624c89a6c5187d59afe362fd974f23709888558a92f646a3055d46069fa361ce6613f4d956c791c4c46e921471b122cb2cafe82196871035d93765a3640c9b98e6bc6d5632e46a368c76aa65)))))
(br 94
(k 9 15 0x870f186846c6e023fc32a3b1346e32a319284bec2463646cff11b9283a8e31b80a454614b46e129f10148a8da624469c25f6bf1322ed121fc789a6a3438c911b64afc929f7191e2465a610e39c6cf15fc042fcc923c3ed7e9d92a2522b322612ea78c848b25665d89f22297113818a97ba4c11b32cbd1ebb7db5c44d2e5f9f61f6831f6d72ecca3ec6997e659a8a73ecb2aaa25cd38494548df6751469194e48df7151f6848d71768ea8c5d9236488f2ce3b1323a6bbde8a226a73eeaa658c9131932309dcb46392ec989a9c51a26272a31929707551985a64b4d31e24b93146a8c69ac5773323258a36898c92eda70917635e2a46c98c4caaa8b2f88a46fb86825eb751bc4c92621d4b38eafc1471b8eb4c7b92f98bec1024d19546538f131d0d16646cd38ec54654c8c77dc8e02464c90c94a459c757f1b12e07148a3ab34357e236a9275413048dc75931309d244bb46c51d130914737993137c88dc04a38de49992718eb4c648f76bbec2096234886a8ca0b1d0634ca2b1d922752225ec70731fd7f1b1224c93a32b4e6227419532d3043dbda664c6e3b2392a6c5393a1237ba34bf09d3d88cbfd6e974d826d2209b91a0d02123988f68317e9b4ec4c1e246c75362dcf1093c76aa0b739cc536494d6bf48c6d4645d13226234915188da6d6319146f15d89f12e9b2edf6d10d6468d747632788a75f891099cb63a972622dd22bf4d848ac56627c4da4425e97222f76b9948198e12ed732cd44898e4bc55f625c26afb48a744ea12809393c53548a6da6b9)
(br 78
(br 146
(k 8 13 0x44c34e272308726c9128849d7e913289b788fb3c5af352121f681c64f16bca448859859994e6915f855a45e213655a0c2ccca918990746c26d06195231369be43eccb848d30f948aac55afc9a96e0fb4b7ca6e2605b996068744daec916e589a634cf12c56619313162d34d8345464d87d59944458d1519314d89b24566652261c57e58b4c58b245b9622cc9326d7ef18d8b31a626d661231b5f9c44d8f12fcb33252289103093d54f1489371b5f962d1558a33dc20691324f13e89b68afc2fc9b68ac5971d)
(k 9 16 0x5888dafcd37ccc43254e559661f5631913e13ed37c8c11235b89b889828964c3427e2234d62b913e2fe3a2adf227d62d10d37c91944444d7e698ab68be5223e5ae464519965597ed18e88e953191fe3ed363ed094cc55c9d830d6485b9234bd83190d14192711353c65931116e5989b5f8a94243c56f338c8cb35c8d0b21533146ccd095c8cb2ac28e362069155996bf68c76aa6500e71b5f9a678be5222453e2fcf18e8f13edae24e89afc9f0f17ca4489b246491b78b5e7a13e305930914e3eccb5fa1c235825f962111539f7130b30964a6c559f61f2b3788ab3c481b0592d78684f8a344d226baac49d1a7c93e49c9b2aa738e846a6e26474938653e4e64fc6c234f948c4d5622e236738ea35967dafc659f64dac5a21f68ea4c489ec46c5fc0df69f1220657891d5fa2e0645cd12061ce2e0e71b68afd964bc1cd034888b33afd137d85f8f69169a344b88da4e81b2d7e1173345de211778a06917d9a6b15ccd478854c44f914f3eca98891b40c459366589b54cce3b555f85991d5f87f90254a6d6355166548ab2a59226ccb081a2d2254ace3a651135988b26cfb136a95f8b32064cd36bf8e825d36b71f6bf6487fa2c44e72aaa3ab30fb789529b589f6322c4ff0445f7133eacc7d9032accb7fafc03dc465b13163233e8f13e4c90e2324f13eac6668487ba5e5891e12e54c4cf7117da6c44d033c56e3e566d786865848d971d4dafc7d881a1cff6588cc4d233ed36b117e11b44e6a46caac0e3abf48891a5cbf31c5fb2d366baada275))
(br 92
(k 9 15 0x2acd38ba44bb0a734e7a2c45da0629e4669cf5032920629da626ca97d8bf5d8fb236425eeab6b9233c45c48a2fd53010bf5d9962fd56d1246339965b89b10348a9c7b8ab2ed7ea998865bdc53a12bf8088711b40d56405962ad76bf68d563a6508b7fa2e08b91b2c81add2229ed309b999034cd16ff5d8d32062a4b71528b6585f8cb5890e9ca2df691206658872fdf69f0c15f8d35884d8d34cdfeb11361bc93a79febf45aec1528b81956116877db5e521968d86f5d93346d0345afc2fd16d309b919a616f1b48d7f0119697bc4b18ec5414cd110e33afd1625c48a2a688675fa2df61a2f13ec34503789f66b23619d16bf5d8d122a8704bb46473d06d5d91746c4bc8c91c0d16bf658f10d7230919e90e21e02474404f243c8de22467123b015fa2c2fd16fb1e28093b48b4d4e24e4bc8c456464ba1c4b90d99a36bf1232fd164b98efb04badd231320230522d31f6305a6898c12267d9c57ebb4d8a5a5d030f2d3071538d6212539f65d329093ed363ec4bc8c39c6d136882de367340c1ce3691a068b5fa4407368c8e4e116f122e738d8a73ee069f12e45b5c34e2e7d9a23ecd14ecd6424fb276d1898fb2268db448b5faed5614e7897e658a76999c55996698458f6d332cee1a619e068b5f8cb34d3691029ccd0345a12698d3424fb0e28b3455644cf13ecd34daed6335)
(br 104
(k 8 12 0x2aca30834dc8c55bfd1d156f908ec8d465593626d76b122e16e912ee262eca36b8cb44c5dafdfe236899aea31226baac8990944cd75191baaaedf2236a317e63aac5faec2ee26232b748c46d6e9116ed75191b2acff156658ff5dcdd7ea98e994176995b8bb48c116cb2ed7eff16e659135d91b3fc40d337faec22dfecb5fc75521af2f16e60acb13123939394c62624f032631b7f839adcff26e3abf558872469b196232bb4d8cb2ecfa266bbaabfd627504592751aad7e474ff0e60e71d51839a8daf1b0c71cc9755c4d6e13635d4628ce71b1632a865968d726e37135d92317ebb22e0ca918d8bf8991391a8c49e2e2ec0ca2b9cd7e918d89b24e919187faec0b75f994e691a4626ab608fb10625e3a46cfb5da6d6335)
(k 9 14 0x2021198d99522a331c5183e91d44a8e36236a322e0611d80a326511ba2a2446cfb97a2646c46d6f19519f576d71fe24d036b87f9f5467bb2c5d9965591b32cbb2ac2ae4701328236733e8bb2accb3120691c063a4b5634348ec6c4c63a7caecab8983ec6491113a39762068b23b1b8acc5febf07fc0d161fecb5483992240552bf17e9b5d84d8bf488d729c5d9169b1369132c6444d3678c346b976194d781c056ec913626b095f8bb03ea44bb2322ec9786b26269b5b89aa1a69a264d6370911648976ff0912edfecb226436461237f8ca94c6522232b73e57680a6c898813fc99ca632d7518ff2263ed13848bb7fafc34d3e1f6f7418fb80a6d56c11964251d177154d83fe2a5912e48d1622d0625d92464fb1fed35d9352ca6e1a1a6a71a6649769b1362769b5dc648387fc8d362ecff5f85d8f13fd469b8c82ec8b7fafc3fd23519233fd169b869d494a7289923136d37f8fb474819162a48b5d9a6ff9885da469b44c48d1b519134d976ff8cc54fab1)))))))))
(br 134
(br 90
(br 107
(br 136
(k 8 13 0x1132c44ed628593ef71068b12f25e47c4d2e44e4e42c4ed2e4751f137b827c993ca2629aaba652a738daac7ba162c41e49539aac85a5ec611f4f52134a5e46cb12f32d139382166f0b7b8a717a2f6161cc8b34a54558b656a7c0df77458bd55ce6998dacc55a163ec90c2d061d4952364b616995992f1332d89aec3a9374c9597893e1e2650659b9f5620cb730ad1a66f838ea260cacb1324093e4286529d632723a5894f1b91a8c4967e2cc90a2e7612e4caec4b93f4cb2c4ca3625cafa66768b0999aa46a38e845a333b29f2385855e36b32768b28d3e2ae47cc447d647d1f6082fb4a8fabb12a05b32cfd1ecb23646c7d8c860994a791a8d6303)
(k 9 16 0x4ccf13ec46d03acc2c99a3e4ce42ff12a56881d6493a0731279037fc8c6096e658cb2372351865a54ae28d3e32caca8c32d1b51a6e3c513559f7179791311e65982952b28cbde161965dbfc91a7c8da6649d3191cbc9985dd66368192d7bc2d322068b113939ee0ad4a9ce36ab2262b52abb27a2e4712b50e7b8772b52acb23620699aeccb7f89faaccb22b1b91a8d1b3511e48d823dd1b5588da3c4a906990a947add7644c328659bc6cff15656443a9e37235184e907030f741a6681a3cab1034793220d2abb2327f898ab24c6327129a7d2b26591a8d96b112340d82216246738da6566089a065e58a3cb70fb8b9318589797a6576bd1036089910b4be66c10b785c0d1648c2b647273dc12a992b4e71b5591b2370b098a131b399172f25e42e42ad5991b12a58ccc818fe4cd2f2308f8da0623dee484f74bc2c1633f81bfd96c91215b8ad5991349cf755897a64ad1135588d549623c532b75d8f123478a643eac45dc0d1315723518b32ac265662c458cd444add473717610e99598b35589e8ab44cd4b751bc44c9561d4992c44695b53d62a751c8e36266f726691ac41d499518c9265ee9788dd4562651012aef146825ca33493964bc44e946b13e8851627890348e029932cf43491a2355228cf73889d0ca8f0875193340d1e7158c6410ec910e9990ab5971d))
(br 92
(k 9 13 0x42c85aec8ca7a9f1fe2ed019784aaec5da5e16cb093a06ab4fb0442a62788ab2ecd3568bb17f012b59627c4f91356aac8089756b2c1013caad5ad360a345f94e468d32ccab0894f4bf34a9e4617e78a3448d3729e42789a5260eed30f1b99a6754792324c47acc4592647b4c49aee0e24e818a78d8937baac46aec2ecab4687baac8d4787bc04184ea56c7734c8526d356856a1c4591e15a8cccd26f71231e29d4588b266f72ed26bf0874e92e3dc90d5478a433f499a49e90e4057e4048cbc4727fa35971d1a65153523ccb8089525d5734d7623c970634aaee162ad0b40c8d88b81a9d3e34c1ee934288b46cd33389724d971d07ba5c4b52e95558f746cd32363dd1b6588da1df7771965e6371d49ab481a3e9f3488532c459669d22632d3a4bd133dd562ac3dd572f69a3c658cb46d5a2ac8f2425fa267bab446d275f9eecb8e834c9ead19656cd4ab8fb27856aaaf769a165e9323681a7ceb11)
(br 127
(k 8 13 0x2222c4c123242ceb110bf5bc74162a7608b15bb2517030438b134c452e234f94452617e58992c145bec609215696e162c19389516ea1911474d2ad81aac58a3a44d03558830834b84091a34a0e0e952729982de3b3334afc4e48d27e698e9152b32d7c86912e549d622ad85a8c3ed5a44445b043ed26ad5f8456869999c875184a91a24c8d1a63aad55b4c44d33469f28890b838a35f93723a486b28d2428ea12993e442e5a69c455a2168e962a32dc4ce164cd630709528e162069558c44fabb2327da862c51d918469628311d9e9634323a58c8cac97e182952fd1a5653d2fe86739392d1628ec9c8c90e4b51d83c2c4750e2c51d93c8d4647451ac425a954c890a54bf469f21519ba54a3858b1cddf6735d843c9c93a6290b24a38889924e4c958a3a879f9114764f1924e0fa8b5b8ad474c91936143c8e06cb)
(br 132
(k 8 13 0xbb14d46576b11a6658cb5db2417f1b0715d93344d332f15a8d9a8d346cbb5e91b32c8d9ac46d33658ad69cbd13649cc92a5e1932710e34a5c649cc6496239aec5889749d0e39ccd9608f9dc95076985bcec276b732d631912f56a0ed316e568712749965b26060f251c04a1196519375d9a6b10b328c38b4e4e324428712851ed381a1c34c5b889498b32253226559568e33715ac99089926f591124ca4cb70999e8ac9e55ac9809ce371d17e49d46898a3214c1698ad10264b05f6126850bf9da5d9626e51c6cada763251521636d3097456668db2c9991e979968dbed0e17e9f2ecc928e3ed7664904519665f8c92ed96811463ed7e156c989b04e6f9)
(k 9 16 0x9dc9ca31e24be668b07898cca5e95a57c9ea0e56c8d4e10a693c4518694286f4cdb426e919cd3251af491a9d671b20e41c50a640973f5f942b727ead23c97a0e47ace7615b5f0852b54f2317abf246a31e22b59291ace3628c9928427e46a70ca1956e4cafcc945c0c26432add7e46507194ad5190346c8dcdd07054cde22f759c2c2851e12691c1c328e259942a3458bf23e7628c324ca8f04b3254e71146428a3215f20c68528d62a18db4c999ee2fc71285e222e063c449d3340d7e51ac48ca86da15b331924ec0c9d92781a66f70c92c67a264a3389424cd0356cfc9e116f10b3b189d398f13268691c9c419162bb3785bdc565512fc4c9473d78c6c5089d348a3275622748b23c78cfd32275930309e97f697893d908934f5232fea28cccccacb047622ad9d85fc76364ed0b0f956a3a13256d7d931b5991d15b0b5188dbe5111d41630388a0c9796647b246491b7c903216f71f31b88ab5f64443067625e8988ce49da362a48d9333de76f947b245188da9ce20971b50c75a62ec4e5465dac45b96234d82c90b781891c2d464eda65d82c4c953b4e371d11b5189ca8c85192c16993314f1b7dbe428c42d46b33a8499a424ca3af88f699d55a2b446cf747accd3649031f258bec4ed314b5ef0b4187542cb15d8a315f9dc0c29d6651c6cbb14ed38ec44fb13)))))
(br 74
(br 92
(k 9 14 0x17e4e4fb78b2c2ecd340df6ad1399993334c99aee2ec11518b85d9394bc5c8cbed960bf5dc5d82810bb1165db2d4232cbb26c9f1967d9a64f976a1608d31a6bb24e7b8f77d8d70d74b9773b99b2c3ed3ec140ca434c4dbc50a0d38bbc60e12d7dc055abd1e28c855b5c7d9a65faed0a0459e27b50acc7fa2ed3116236327897e3fd1769aee0e35c26d7e9d1fc5f9e23fe728b232789f645cfb22d7ebb6584db4c698bb1565db4e33170de2fcfe6392e1fc755d87f6987f46834cbb29d3c819a73b8cbed5ab11661e2bf5d8bf1565fc045584bc0de2d70de5597e751038c881d3de2b1458cb1ee44d76bf2463de322ce5aab3c62e1bcab304599ec22d2e25cf75594c9b0da1a47b1cc7555849bdc588eb1b37ab4819ee3de36bf1392a4de4b87b976755f84d9a42247b4b97645aac858f63a87b2b4d26f36cb4598c78d9ee10ebf2ee91a769781c646b93e1ee8dd355a09ef725c9ac0cbb4084d9ee639cc4b61697aec9794735cc73dc0cea5e9e42067b3a8a7a8f034f8cb5d8498f6896bbc5f711)
(br 107
(k 9 14 0x10b028c7388aa5322c44f8bc6c44c60ccd7642d3365845a64ad2231b061569134caec51a4a4cb2d572d146182a36584695acb4b8971331b28d572312142cf94c8995591a09f889ee8da14972ed7a1564dbdc1051e970419fa36bb1ee8da3440cf7888f72ed96214a91fcbb8d9956225cbb08b25d36a709b98a2e136f72ec8d3eac58211bacac4c112625e999cd2ecb11a2f42bc468a4441e533212c41e622226999096241acaed5afb05588b329a6227c897bed115d891c94918338f6b32ee071104d9bd665d9571b2367d927819337c8670fa7f91b2d62f122622d662c60612e45aad1e11b45aac8589b8d846eb21be9f0b45acd324ccf740d1b0ab4bac44c92340d1b5387f25e4a0fe93136a97dc847d8b326c973491729c54bee8b115687d83e9ce369b6088d8fb7b92eab0ce0fafb3fac445899a0678a2ec22668b9eacc4ed45998738b9323dd037dab596c9)
(br 127
(k 8 13 0x22644df285afc2fd32bb23269976232972fe16bd1a65890b18efb1927db4e0219246b4c698fb4c90318efb34d93210bb4b5f61f68d69c0440d562663ee26974d976564649a5a6b19cab4648c931c408f6bb968639574fd772d8588b13b4fc67898a904b9a506ad96b1c33a7e9b83a9f2ad96aedf642c4594f190b15d8909ed16c981c44588bf13b4cd435fb2606029a5d93330c999bec2669764c4d3626d0323263856ccd2f0b51845ac501162ad08b588fb12f334db25a6234a317e3ed334ba6c3d897132bf51899b24bf34d627d5db049985fccd4609b6483e88d4dca4c91164dac57f335d891a2d17192589164e4ad3253626d773369c1c40d7e5d881c64bf589036487322ca317e64c0c649274dd7ebb4c8c928c24c8396aee2e058d5b3739aedf6cb)
(br 137
(k 9 18 0xbf3241ed1b5f8f746cc764acc8d8a76083e54ec164b4c2fca1598ea12eb141847a748da22a964846ccab319321097acac4649ee19434b26063246518e42905660d258b1c349629741c455afb0f77d8bf518c72fd32163111555fb0418e96c95115e892a048d26582a3418638694bc4488896a5e4b231253492591b4c609623dd1b18e4bcb6222648d053b9834cf7209ec6998e7b94eab251ef114bc88c6ce2234692cbed5a28c2c48d608574cafc25e5ed312e8dbed7649c96a5c222a78d8a769892a372115311639114cc104d22c8e3254bab44c5454b9f625e3d9cc978f69753b0460a3625a73236a9639769964a6c599f61627b0f60f6f785a8d7e182f969859936fb34c4c91151afcea27ab32c442d46c124a8898234d629b2226087ca229b42d46bf418fb34cb11825f899305f7290b17d87b2c57f115d82ecc72369b98a648d9ee8192e136991ecb15dc443e5a62c5761cc4ccf6972ec1ce231b4db05927d)
(k 9 14 0x17358cbb24c730ab969e21fcbb1cd932534c5f9e2324bf2ad320e6ab5392d1324954f96afc4960ec913e49592f11013c4c9928c953b4df31b0c15d89f2ed7e176c16485ea4c81324569926f272569a5a61925187d60b4df33318234e0e6588528c58b2c51c44c13e85ea1464b0469ab4a3538f13246492f46d56c70f283a367308d80a8d33230bf999279192d3dd2f1ef11305f6232b12f442d1b3ecd3969e2f925a7dc4672182731fc60b4d3e3e446d56919f628d235fc4408d51c8d32c12167d8f10e6fb0a751afe3648da6bd80899c644dd07858998da66bf3c4d3111608c74cbed7631cbb21691c6c99b4c29c7f31e364cda67b097c8d0b638b345897bec4b60f0b5d88b1cc4fe5e85aa40ea5f1957e7daee369912e14e8b2367331df61621cd3f236987da37530aa298c62ba173334d76c10735d8a9aee1654d0b8da4642cf92c41ce16bb99b2d9331)))))
(br 94
(br 125
(k 9 14 0x10926c4cd2ed71364252d6baec64976478c92ec809628f84864b1cbb25e28ebb176c9899627ba3d3611e653dc11e65b0a5c12d899951e0ca8f58aec5897606547aa4857ba6daf250c92ee1218e4c90af94d891a5e855c8bb6bc6c274a96484ba0cc92ecfa7f844d1e3dcb4216631b3dd36152f71624fc0c2c6067ba5c58aedae26c819e275069aa4f11524ec0cea7b05fcbc97bdd1baa9e2855cc445886392e7d89832ac488cf49f2262126558a5c20d2ebb6b9234bc1cd925dc4c06599b5d2e5dac42153ef74db044cd2d949234b487123aaa5b2546ea224b511513ec0d1b05d90b1ed2f553ecb427ea7ade9796897978f785d162231cbb34c17641c2e232d183337f899a5c9491139bdc44606445ee931339792f25c88a3e2646c2151e7d58aedae3dc446364a5ee852669712e9b1ee4787ba15364a52f4452ed35c83c92e5353542ac446a8a2264a4a4ff42b0612ad)
(br 105
(k 8 13 0x13317e2fe372525a6497e928a787b5fa8c8b8938bba2a5aa8c9622ad3ec4c2c49322658aed5aff11b51842902a35988dc0444d2f4b8f74f946c10fab156c24404f68384991ea922e9d8d84ed113da5c405117b842ced1b5fa4d5ab91822aa4988764c6e3a305077f88d9e280a8c852b456992c19186495307272a32b496b043260e568ff1ff1d5187f9f3156087fa4731304f1429f45d8bf41d0a2c55a0757fce51d5193148caaa5b3b0faf960986662368f202a307d23562ad0c240a028505dac5fe64b061216469184564f78e911899c47b95a9c923808858e9442231358d5a5d82a4bb8dcc49dc44a287b4eac63a246a33de02651829184bd5a478f73b88cb49781f5524ea3c51622ad13ac189b264a9b)
(k 9 14 0x35cb92b4839072b69e99a128d26646d4e849ef1910e23a8744d5a2b4b7445aec9042a9d72f10398fa5cd554e1f5320ca9d5b8b91f509202309fc8556892c7427d0a7d42453a12b98dafc47632789238981969ef18d91346c4ce4618f23899194cdff0b568f72025691d44cfb1b25a8b96e445ee2643eccdff0b5fa8c8189d5890b5184c94713237095f86ba12ad6489921653e368509991b53cf4f742ae5e2b311d3c5461318e8a722a9980c8c10a4cc0480cc49a96ea7c7546f1038ab50ec911d4284ca4a98a1301246aa89978c7546bf8d85fc6c3052e5f843c6de2a317e28de2f718e475463c5ee9925a28cf75f99325060b5d2e589312628c9352dde31d5189723af17b8852728e992972622dcf18ea8d7f3385892ce42172588ab463a4e2b496c45254bc8c28c754965a28d2f46c10b51a0d0258c941ee4e8d9257bc46aabf25e889821f213ebe5fa9c60ade36444c1099888991f48360d5493c8d8e08199adcad07596c442247d92b052ec989a6c7f91189933223136b84be662633385a8d361312c6669b1828da2e99a5e06096c7999a3c99a6c9758b5c6083cab563098c89911b3044c9314456e60cb6269b648a3236994cde2bb)))
(br 86
(br 132
(k 9 13 0x3ec3ee0208da8c99a26bb172d38bb051b351565f88aa4a979c5f625f1312e8abec21df70325ebb5087d955699c47d9a644d5526d76a11465fa26819350c24ecde2fdff55699334bdf6c146ca411a32a4c468cb018d87ba66cb1665d84f51c6d420d3030eacb286321973320226543032aa2cca3809431b5f95546456642809e4a10938d871a2959809428d0de237215158e4ed7e6969c742ee66898b38d88aca5173fc5f9ee5d8872fe66cb17e177595586ba8e2f1b9b93346c5ba6a7fc0e32564429771d1354bae483bfc45525378bb0bb8da4a6f8e8751ec44d1bb7ab2619a9fe9b6993705092d0b334bc998ac9c4ca1fc9b21d43253fdf6b10971364550f33508a32c4ac91551a863625e177599db2c0baa165b065a1ccbb1771322a1ceab1b5f89289397a262c6669709f83fa84c1a3c4c3f90eb192b1c2c666162d797aec4de4a21c739ac6df6f91a6659f244d274ccd311b039490332c49d6205f9ba667340e431b8e8819a7212c4f93a91b13b46ce6d31a681996ff0cb4be068dc768a1a6c112e55e4e49e06cb1f669a072f09d4387f21c9b589172fd831b9a8cb24e1632981a742025897f278d84dac52f69897ca6067f25e90a0211f132fc87609cc486666989dca6062ad2989a5e4ac9)
(br 92
(k 8 12 0x1565f9a6126486668bb4ceb1d0ab34d4e3fd3b53d157d85d9a65723629e4610b1b69c76022fcd345c4cdfefb05fa7c542ac4cd7ebb1769d956d38bcd5828d0970935faec42aac49b4e2e10aab03ca1556d35385717440e32968f335049bdcd346c819ee8da5e3325e7bceeaa8510a549572267b3998e2ac9b1cc937b90b1372f5d85fd545fc644f9e6062267ba5e8f24c3c9ee9b699d5f71108ac8d2e13ebf65825e67195d850e46972368ca47175583f98e8188f5d9d431a1412e3fa36ce26cea535593ca37157d853a342ecab1ee2a29d170c6fb42a5c26a792362a3aa6da6b1)
(br 107
(k 8 12 0x1965d93551b040b64dccd7646d46b1042a8a8ac6cc15187f0b18a9278ba8d97230234b199a6d82163332672d5d90b4cc8ec643051b2365a5c58c4ccb424a7359bde1612526577118992514717464266232d8d829c993cc6c9792f4967e65a5c588b192a8e46ab19689865c8d139389b2cc4bb2e661670b26a2429399b2dee136cb13626d52b30e6ab8d88887b909ee930b14e9324f92ecb81b24819ee126f78889b09d819ee93908f72069f0a9153117ba4c979eea8a423dd0388a5d961fc7ca5c234f2445ee9b6084da26f740c7f9153deb29758889a5e7512697ab2f91133e5828d121aca642669b07fcccb28f3eac576fb)
(br 127
(k 8 14 0xa311d2c6872731c03ad3e232d18ec94d86928c1a65ac755c4c639210a6b131e6608d6096241d7f3351c2c464bf858c93d8484bfaac748e8792c4bf34a9d57030bf81891a8e2ecb12d4c92d2fe664ccb122660a232d10b519631918244d0388962bf3eaec589291132fe7290c743d9214db2425c7d3d9764e43ec1d36b19984cd3b5f9627b162ab1112c4fabb8bb4c1a5622c66628a871f43c96244c871e4acac52e6924230444e7e9dc8489cb4d2ab2664e6269b638c14b5214cc4ce42899629b08d94a22589f576202182551a6528d07d3d89ba77212fcd231cbf2cb213ac4413363c8536c908ad652e3e9110ef394dac5a6fb)
(br 137
(k 9 14 0x60943294452311b26566bf092c763646c2aa6566c90695152e4a4f90d24b53fb291f1163888c0d1b1451a6067bb2526223032522146588bdc3e5428d8b147b1d66fb097a6469948a749492a5e220e72f25ec724e31c58a5e22a722b259192924a91ac4538a114e4bac64b1d1624fc7bcec209d44852e93ac64b1169846caa96b1c6392f698d38da9c638754b9a7330419947529d8e25e732a5a60e2349ec969a6754bc959231c60a346998ec9069cbc699ef25949f21a623c7b7b92f8dd54699ef2588892ce592690d33a8d38a92d272969d6220b17bcec7bd1e4a978c70eb118dd6464859bdcc71a620d8ec90833c8e231c827588d15f69b1f66990b46cbb1ed2334c5da2a2ec5d8fb63c551b2907b7ba3631d1b7dbe440d264d8f746c9b548919f641acc9791d3ee369b6389b4b89b0f69769b2542247153e46987ca53254db25822744952fa3aecc911551c8c4a5ee1eeb33f929236b3639295dbec2eeb264a2e91b4d621365dcb4818938d8a385885859aaa8cf6265555dafcaa9554b96625d36c92362aaa2cbc1ee7ea2aa3258192d09b3493c589266525a09dafcfd47929edeefb28a9289745c9f88f13a97a18f79d8972e89764c94f616651a7492a6d621eeb328c8f1ee9b192973ab4e227d)
(k 9 13 0x96c944563264cccac92550a5a266224bd931b192324699987928cb11ee58c9622d303c90e51a9e221466129d1a21c79087b28871e65ec74c92914f4509728d4f590a7519a67d588a29e42c4ca699f4438f2990559a88dcee8aa764c8c93a6648c53c6432b248c97e19592b314e649ee06099286aabf24ac912350a8c1ec6399592b38d863c8c99c640cac73dd4246d035face162421929d28d6225c9d2154333101206b15f84a4cb3723681c8d4246c2ac0c9710388a75932565892bdc28d4288c2c2c64a24d2550c6c4996ea2ccc858cb27232dee97a841bd464b8795dac6671924e99899c861631c7329d33163258db243c899938792c458d441965f219984ca848d07f5898e6113332a4ac98d92708d1e4b1559931b53c8c518bb49d627b890b249da36b1538f709c9d4c9978937ba84379264bd932125e12f231bceab1998690d31b3dc5083f98436c9c99a46972eccab192b4d371d))))))
(br 107
(k 8 14 0xcb091c749aa5a91916998d8cb26b1b7baac3de6a28c92b2c659351be36998e9f2f11661e28d65ae48d946819030a78da8e4628c28e6a484a348e3b1b5584bc98a8e6a246ab0993cacc494d2aa8f2a38ec6c519962ba8b29c65a65258ec0de2b7040e6a91a8d1a32d2e3e5f6c123626cab919332acb3236a324e40e12cb8c8a340c4952345d66265171f5471b24a0fa9923a3ec9646cb7888f304ab24a495829b13548e06cb7dac40e68949444c6d563dc91a6681ac5964cc458cb0f29b39c6c4587d65c0d6e55422d4efb11b58a6c49cca81b2d82c9)
(br 100
(k 8 12 0x2dc7da1c7f84756f2343889b05f610ec1699032dcc1065848c12de267355a9c5b85b8b730612099996aab77fc0d16305f62068d91b4bccac1045ade06ff55afc26b332668d8f128607255b881c956225d0324abf12593a06b116e49d6247606870ee5f8c1329334ec7d5b9ce1217f2716e589275fc0dfecb11355888a4ad358825e6689ac51e4240e71b92a66bf03accd16b1658f112589a5c0e7254e616226751212c61657e27254bccc24333859254e626c711d48de2222792228eafc27c4ce71b5b889dbc899f493afc44d4e1566684cd44387d5892312e39ccd1b49d7e1f4939a64b9ec1cd133589c9469829cb78dafce622629d7e7331c538fad393995829b)
(br 142
(k 9 14 0x852dc1366f5889b5ba8c598b73fc9b51c2c126b921287838b14db2c146ff658cb4daac5c93659854ccc50c0d962c4b332c2dcb199a4a9b278589f4b314258b2c8da6692a6cca22ca126d0732dfe28c51a2c5ba6cab53c8c5b9461335b859d3e22f78581ee753894258adc5088b58c1c4ecab53c46061630314258ccd171630965c645b8aaadd1622d660f75bc4d360a32ddff03558f72ab0341c59a6422e662261d6669b7b8aaa2e06b71337f8b73dd36a3858ab2cc932642627939adc42d36a309b328ab28c88a6d4f230a12c56e1363aa84b1428b14c87d55c1467d2c9945593651932a788d5636123929f4b908546a124cc844fcca1964b1117222e320ff429f6aa1f420e4a9b2068732ac410e67458fa45ceaa165afc54851a6d4e508888f7389429b59829d371b23629d3645c44a10a1142754da8d7e0f6428a1519f422d4628c889ee4a9b5888da22852668b91783a22755cb4c42d4629d0b08b53c0d6e46c5ba2c5bc2c14e5b8db4d7e284196662a26592ac446c5894303929350ce45ac666bf6589994f352144e54665a2228ccb5f96e750a33dd6e0d2cb16f1b5f9112dd232668d9ed63254d88180f68b81d3e220f7599a7331a634a9d178d8b12fd968502dcb62dd7f03459334d88bc6da617f33659d572f1)
(k 9 14 0x2fc7d97e7d085a8d426583ec2c8b32d7e2fdf6ff1e21edf60ff5fbec7d8bf65cd51a13578acc7897ecb58ae4508f9444fa3e51155cd309734cfa7d9ed3626c50adc699f6658fb34d36b1103459967d936444f92c4fa3ed42bf7f8b745cff1e23c4d33ed63351f626ccb15581a2d7e3ed1722e7d9eda7115c8a32ac3fdf6bf17e1ef117d8fb84acccb266899272c6461137bc45f69b0919fecb588a7a2ccb196bf18e4b4b14bdee1ed1981bee22b9a39d46087b9a6a7c44c1111699f6b122285afcfa40c5996260bec6097e58b2e1210b51996bf19641cbf206cb3eac5fe085a054620596bf127b29137c8fb4251ac11a61fed383869d949392e65609294d4ff44d0b24f235188b1275fa46789f47fc2596b14da0c658ab206589eefb599333ed1b40d7e0bf889d4222f12fe0646df621d3d1e2b11623c9033b8eabf65cd5729f))))))))
(br 138
(br 86
(br 127
(br 105
(k 8 15 0x13747aec2c4ee5a8608b28d2c62e1a51eab2024c8b184a6c26c93348a6c8449a6f014688326d62fb05aa8c51c74d226d7a305414854a18e609ec639829b24e50e2e63aad1a12aab17a2ca8c9b5897c18ea323c99a588b86745d1a5887d4cce44793226627075d94312a5891cc75584cb1ca0a27074d81a52a0ce8d264febb18e9b0ce937dd9c3e92e4781a52e479844792e7d18e5fa669603398e3b3ea349517e9323e3622223d5451c7c5aa3c234973c92a4c88f1dd6b4323e4e51baa87926686b1559111134792ac112a71083ccc59aa87b8f839a64b54cd1f21099aa8978f8fab15d863a8c80861a0a55132664cc8425e3e3eac53644c566024de829512ebf282a693788c845d8909ed2e1dc974dac5f6750bf4c8bb2a51a2eca358851a344858e9907783ac53620f211074dac54aa1)
(br 125
(k 8 13 0x44c874988baac7ca2e43a4cfe17a6918280a342fe2e26dae439d45652a898935f90ef939c6c90a261ed43272a1a3283588858d25e93958a0e9630666294b1509132728982452a34d0d074b12953541564d26ba7260ccdf29727e96a224fc43cb68612d9ca1c4465a235829544c4692a23431a850f1b4d88dc8c8d89158d0c1ce86246371355b1c9c865cdcfe4d87f23c10146a54fe1d51f63398a52c433a54489633914a3697a0f269296421b56225d1711f3499d2b63419261ae8f04aa36c6678984aa3c4b8c612af939d5c4784abe4909428d3388f0c69760ce6660ea7caa67311f330fe6bc4c27b538ba4e36bb)
(k 9 16 0xb52aebf14b608bf89935504b10fa6bc8c469f22358e21c5958a842a63a202a946843d2df2b517a474ea24df24684651a4a99ca73dafe3617e5918ea112e5f8c718543331232fd82508a931e822fc5f9645faf6aa162a0964a0aa4bd8c9f42fd195e8bf2cc2447952286972c91a43ad616a3075234b11bd424cc4b98e1533751a8452d2e638793987d4254719858a08de4ca850b0979f88d6392950468a86371989831d1a50b044b58eb725a0bd3ea34a160a8c28cfa6b846962a350c6e469b0b118273a18b74b8a1a54a1ac58e18258c5c8ead5462434b1aea3286c78991316b4328c898d1a1b1e1644c8ccfc5196f2347c1e4c1a0d0e06099a18992de7a2dcd78992a2448d5f9cc589fca19030f7434aa26c708ed0e2e1bd8e6ba8e36ab05aa8e5a28e321cc444fa6892a23ca11f5625fa0c5a92ea39b8c11464a4a323b212c66ea12429c94183ad46082c58275aa942bf9991f2aebf046963398fa7f19818a317ab12829ac24519626f02a4fb4b1366f51a8423c7ca4d2a1bc46d2d46b50e228d8e16aa36b86ba8ca6ab0f91d4378ce8d518a9c9d0749afe360a9509f5330deaa87d8cd042c632d116e6ba5a2836333ad4345425a956639af1b282419494654211a58ccd7e4c9a211b415ac1e26bb1560952a6828d5f846ad4a19429991893126559fc0d19ea4d6a2448d0ee99255563e49524ca18fa8d5f9ce3646441cdc39883afd271b5d858c648316a4650619c8391adc1e56eab09920d6e123b399d0ebf81846aa421d072c91d24542164a91f21d552a10a91651a7cafcfb4126e1aea1aac2f8debf8d86f19e47171ae5f9427c8f92acbf2cc24254d246890964a98e820cce43d0d377cad546cb)))
(br 132
(br 136
(k 8 14 0xcb11e63a8cb187323cc751c2c9688f9af1b20c45e36b340cf22cd03588f93448e96496a36d751aac0f2bb858991322650eb310e938d92f0fb4b8182acaac6cd2f913e3893746cab34b4546b50b328e1628c4cace361674b55606bf047a0e962fcb15d8b308759ac58e2c49abe636163254ae06fb24a163377d8afac2aacde364f49389f4dd1e560f658a6c1cd3e4d8a31e51e5f13728c479672fb0aaa750e6368735ec9696d3)
(k 9 17 0x26e35cb51cc58ae435e9b3799aec9a8b91ce66cb1352fce64d566518598a5518a1235274d1322853e46963359b859aacbf14aa1a0c6c4bce60755dd045dac5722572f558609635950452accac94aa18db4c4b4bf5b8266bb20cb35891751cdc232a36088728da23ed1958a941b54268863cdc63c6562b7a688c913968bb28e6e8d8ab2851997a94818b15d96644d8e29463ac4da464bf5eade8228230452aac60b1e5b490b155a362ad8e6dac8b12669b8b125a9ba8eae2fd4b4de374926e969f6d10f289851d5d2f968a33385ca357e2367f31c9711e672fd63199ac2c81a162e4ab0d199cdc55850cdcab5197f57658a306324e939baec479625654550b4d03838285473734e5e2c4a30b324e5e589462c49a8b2a3a0aac59a5e24c50a6eb3438d151ad4aa8930e6b35b849a3542bf1552944dacd621269b29542d38dc7434d620fb489754724c3ed224bd42a51f65094a6d0b35f8c1699f6bdb08a38bf49a3448942a514a46c26e0ed3589b6aa03fa9542285626d2f64a44c52962ab10e89865a0d330faa358a8446d62fb68ca49498e5a84992f37658ab03e9366ba5c4d8a16ba8e6e1aea355b2e561331cd9655a5c4a4ab979625faec95a4ab0a52559174d66ea30a396a6ec785855ad41cd56bf89856499a4e4a297374cd96972c2558bf44e52bb0fa43a26c77d849a8c599628994628d26ab0a34384689f43a8d8224da2b51465552621c49a4566bf22618f33ac887499139abee36f9))
(br 107
(k 8 14 0x95a669765cdc28e5689aac05894c8f60ccc21ca61bd724d4e6cb2ad2e27c588e69b07f528379fd625aacc244d13c9594452aab8d913058c6d6689858ca458c6cfa23647ac5a2a12264bc6314e66971624792e37895245a2ab07925c958891ab55dc2c5894b8d852a8c8d96611d761bd96b1237139488dc75115a92909765ae42d56647546142b311aa3a7c6e4703049a262e4ab23455ac6473f0095379ceb2cb858b0972cb91ccd2e2e51111a9f997298196317a24a9544d2152899a3c9aa66b94dd630b2564ad375889bd8d3f9089fc84b192c444b91a4993327f1347be4484b152e861269548447ac6664843f91eb18194715649d0e27295d85dac45898c7303faed3340d6289ca42f53658c8c5555958c4636fb)
(br 137
(k 9 13 0x295671b304608928fa68ade37190ab5bafc2cd4ad311b5b82cd63a1aac5bc6e8215697a36a569c742ed1a528499671b10637a6ca39a2bb8c8285262c5671b132bb5f82594e4c8b1162b337a6c4d976184a10deb159a95a631c5d8b4d0636b517650636bf16690a821554ca6c4da9542d38ec1c0ce8d2c52510e55d0d8e060a358f4f25a698d35892d34c4ab051a11a7121e876710e6891b588911f4874694aa11826991b34ebe30452b4e8f2594bec1832923c1f65e14a5eb064a5ba6c5296e23d43a5aad2e1394951f1911ea12d41f4b5b39422c4a52f64a9708f52c1d46142929292e4da4a850a445aae66a4954a971322849952c1c4b65225d1e1226d34556b75d891a8c51a320faa360892a44c196a5c12ea5968a509996a1d6625a919f54623491a941b65a994da84489a26089cd043f922d19faaca08aba182c6b2287619ace67efb63c2c3052e638c72ce3649cc70b659c6d224fcc12ac598c10c61da84b343c6d6a2ec53aac264a7488fb1b5f84fd1e55a5c479254a522bb1474949ad0e7e1374717582c7093539391224dd653563c6df6f9)
(br 142
(k 8 14 0xc709fcddf299b2c1119fbe66e2e455a8e5a06324ec61f445e5ea180cdc638b95fcb5772b0bf49d96287271a2a355851aad8f230b11239093f2e57ecb2ad2e14355ac425d72bf5d859a1cb16392309b308ab489432d20e6394a91832a5b3731cab2d6235514229556d151c2c0f2bb32d724fca19e556196b72aa730b753aac3e8bba1911aaae57e0874bb2c4bcb728e7e3caae470313631d468183ea8e021667f049cddf212691d3e032f1662cc9b91ac4379359b880cdca7b1e4668a8d42093285964d450be4a0aaa1751ea9519074dd66875a868c042ce02167019e9e450d03a08a734646b11a245cd152a8d5645c37a8455926598bd39adc5994e4de2ef91564d488964bd49ae419c2c9fc73658992d47f1cd66875fc6c9796231e422d4a75c8c71631b162bb1214991eb914e2b2b18da6e0e287212fc838a38da6e02d3)
(k 9 15 0x8bb2c2d4bf88c6c2fcb55dc1c2ecfa141b18e6bb8b832d6e972fe662acbb4456b0b2465f84b8752c57ecb43853aacbf222b58d91150465c8ec70314e8088f26e0ed324243885c854a5e8bb34c4cd2152a6b0b0a521e87291a711b38bb31c8d9a7172432309b3c97e0fe6526e794a89bc6d0f113abec5d9a62ecd33e8cb12650e52d3838ab46c3eb2c29d565f84f9d56b11818b5206bf0b74694a9726c2369539a06ab0a5b389526ceabb85890a94bd2c42948d399271714332d4a88840686aba95110c14054a8894d2a48d112f57e26691a5cc74d899a4c9189ccd52999a06cb43d9c2ec5d9cc93126d38b858c6cc79185d9569527c91a6c8197693889d5f74f17e295422fd968d8b5a6c8da95a64ac958734ad365cb4e2214aa0b2c2cc93296831b34c5a8d15585fcb6561413aaacbf8d8b969c442cca14d850cbc889722cd4b43558912943eae59659443d64519f43aacc4694aa18dc8e0212d48cac52546598a32cd7e2654914649cacacd0cb355959162ab4dc6df327))))))
(br 94
(br 92
(k 7 9 0x2375f25c5bc8c5bafc1e6061135493e758dbec4b907898f110a5bafe3646df69b0b78d91b7dacc136ff24d59808930fbaaa6c8f3a83ed528f1173ed52932567d94b3ecf6972127da6e2212ab31528f152930ea3891e42a6e0ed3)
(br 104
(k 8 11 0x13e589f242494a46d744d829711b5f91b5a90314b1b7da4c2fe363f87fb042551360bed2e9b23a8490916af90bf94a062644c20e124089bc750947ad45b89184afe1610a8f1497c96e899f447a9444c4cc74fa29cb74d9413e44d8733eadd22bf8d8b72871d16e2464e244f98ec6de2a3040a8e167f8812133344d193fd2e1113cc24849fe23dae23e36b17d89916e1f51b51c74ff7880f28f5191b09347cbc5b90b46d474d13e4b885cdc85d2d47113ec2446d2aff0674781d5628f4bb5d6abb)
(br 74
(k 8 13 0x176971768d85da6616f112e2ed322168360bec305f62ee0ed30bf8d8c71cda6304d318f1b7d858d1b39bee2225cbf85a6c5a9328388bc04f97887c892a2ebf2d6031b599192d5762ec608731ad33010e6f969c9c8c883106bb236bf09b41976d383834e532546df625c83a8c494c14ba0ebb18246b1e160d3609cc609f669a3c5ac6df31312e23642d1ebb5a8bb12b819771109bcf52e4d8b126d76c11371b7db5c28da620208d80c5cea2fdf2a38d8f12d4bf16b19858c73051b12e8db4df608569c1c429331b11a4b9a6c10c134d1baa869a174f1a7339c89948c46a9f1b80a8d36266a33042728325d4660c648394f265178dbc48d8b1839078b932d32228dbec3390b8887f27a8ca3e36106b11066983ad576ff)
(k 9 15 0x1f69b16a20d4e7dc4c8da16136c17db5c305f63ec6bc6d4eff0d31a651a0c91898fb048accfb4c636bf1232b228be62641d1198b4d36162fb058aed1eb56bc9446ca3a56d37c90b10e31d62fb08f88b4c48afc88ad6123ec8dafc639765f9a65aac41065da6df6698f95ab0434d365f90b23c609a7454a44db1d063ec8dafd2212e5ac2d774189811eb15d84a626c14bbec59842d628f5dad5ae41c78c6c7fc0c92bec699f67891b34c88becf19e838a3c4751ed3216f183acc7f911859070eb1b7887fc6c4bc444b913638e7257d88dc4420ebbb3bfda69b2062cc9b8d91b2222de370311b88bece641de242cfb46d031524b9364cb4c16f1d8d91b4cc48adc88a72972aa6785a8dfebf9891b0c741977130c1899af0311360bec2269b7dc8c27260a6d6e102a33045dade1218297041adc974090747a8c8396ebb1466096ec78991b136b70b14db05af0b12669a2626d6226cbb136d38394d44d0b46c38902488d358ce54626d0309151c2c4d9ae48c6c8da26bb5b848cd312f0b51a2658a6d82ff8c9f4424ff7d90305dcdd1e4dd2360a36fb6b82dd1b1b23691bec8eb4d3623af1132b50994db4d661aebb0d78dace5e0712656b1b237030ff48c4293e4753154c6d36d30ff35e221366bc44f9136ff8dbed0e0919f51a23a7c9f4875ac6c12f4754b1b5a91b78821e370969acc7887fbc63607d46c6c1f51aff05ba36371d9188dc748484398f4f8dbfc4c9113e8469f5fe46e3b2369a6d4634cb3038a8c1362eb38d9f69104d8dc244ad2341da67d9252ccfb0fb918a73eeaa5923a49509599f64d8da6caa84ca6d1b6991b7dbfd7f01))))
(br 90
(br 142
(k 9 15 0x7faec41cb71ff115fc2c5f8bfa48d314ab30bb58afd531b26e294a98d9e217ea31465faa5fecb12f1a681c45565da564bc4b9574f1e33d1e32b0ce1326bbc451bfe7f2311e55c0d9629e8714e5991e791c4990cb2cd0e6ba6e4dc7d95851b5e9f2f087389520e2870b2d74685b953111522ca154a294872cd333d08d388699c4b343afe37010d39b9e203ab5d7685d3cbf4ad46256a30d785a2695aed6e34c34d4a8f176ff838f942443d2495a3c459aef10a3a7a0e5fbfd961d4519764f916b11960ee855d9a64065e89a9416da640549328491743d4bd13113a49f265a79138389332c42b4c42932b35fa1c4790e459132c5765982cac546d78da8448e021a480a967a8988d24d7e44d2b10152cf51e2572109381cf4752aa40d2b46e7aa527a95a3e221138dacc5091a4f94a21526bb14e508bb27a8b528bb498bb54c9347b4e0e2945d94a2068d9084050a48e22a52367a6b040d173f4b9212434d11b40cdb1152a1caa89350880a2c48e0680a5d1abf65ae40d72953d2c636ab0ea35cba236d758aed1e46c3fc5fc6e068b1164786ba2cf20ba8b52aac588e622c8f6b9132c4fabb5b90b46c2848f85a1c5d8795588b8db5ca5087888e6162bb26f0b479e22c49ba948396e6ba2c9b8f98ba0e5ba4e367d518458755caa4a103fd7e754594226681a1d2e0d3371e287518a128c9ba3d627d23622e6e1b43fe4641d099b9769a10346cdb5525e439624dd467d88a9596d1)
(br 107
(k 8 13 0x849733d0596585dadc3fe32a332c51b04fa2ac4bb049195654b2d7228c78b2c85b052a19701262951822ac9565ae66a8d14626ea38d8bb20df62ccab035ae52ecb14f346362ad1b80a8e462acbb296559761f5471b1314860651b045d92181880a0d46cb7f9313444842eb45168da3c3451628576b714290b2c0fb034589765b0616a518255895284ab2163fc3ec2e368f10b3fd422a51eb75d88f1fc3fd1f0304abfd063fc41c2d1ebb658ac93da7c6c9b8a6b4637090faff51ac45d8f240d169f878c952b17651b44fa40cfb42d2b2163c6567d0ee95a5442d2b90891cad2ab91f63ee4211ebb2ad6251b469a1f6859962165daca5491a168dcbc809a2a39692b48c588b15dbec4a8bb2ac4ab2cb336c6c58a8212b1b91c0e7b11)
(br 92
(k 7 12 0x9ea3c5d91e22cd30859fe9547aee0e1234faad821ff392ec24f234b9530165845a9c4f9768f13e6990127d56c117621e021d50155b2e6a8d095c6e9a5345da033d1a65dc1d0a2ec9e8459773da0a14959774d658564fa27d1b0314995a02ab12ecb34d82a513e2565da154a1d65a2942bc044088552aec43865a2d52750bb22d1e9f3e8cb2ccd3097b2d3d52c042ad1e7511e4b92abb12747a7cdb11)
(k 9 16 0x284d1518c1176b13ec2c17e959a2a334c4b92b5188169b04959a31b3ebe43ed42344f911b0b41846df2a13453e80813e6d889c48dc048d8fb42c859f69f888bf1474b1f63ccb5f2d139828d96284a6b4576698409a2a385ac442d034087da069727c29b0b9b89f8da8da3110cb29c5fa56a36086589ba3e56a311e9f58828d6e8146d42236fb12ecb04fcde168992d9584de9a9f8da8da2f93ec2485888bec4ae368392b60a22d3085a0f25a090b9890b789314f622b3083a570b1531198b2cfa46cfb40c48d2f9691b237279eacc8d9f61279eace969188dc9d3d88b2e02202cb3ec84a0ebb20ed348c658c14f8cb2b28b958574faa6d3d135dc2d422023ea8c84a02cb3ec65a27230a38d85192f4b11e3ec9d1b6583ed151b8192121c9f116b17dc444591151888a8e5a5342aa9bd34faa384a270b68a94889f246932284d14988cc2c3e92a1f5425fc6d4612a5f92358c6c83a8d961467d0f92c5167da543ea85a632c3e8b165c644987d518a365a8447a9a17e58a2c58b2cfad13a91928417e589f4d15b9a68b12a68aac0fa96a8e321f451a541f546a1aa8ab68c2c2c5314a89768bec1ce4e08d3396419cd2955184c94a58cf421d2a8d09cac511989f606cb418cb14610751aa454ac5967d2320e28d9892d04ca4ca333c6c126fb9ec44458fb33b2caa88d98c1cd24e511236699060bf1b19d1e444cb2670745ac4fa95226a6832cb728e72b13ea8412e8323683996953493d1064cd164e51147ac4fad15d87d99669c44a50736585d946cb52d4c2fc52cf63610e996987d26423c7d9ea9597410bf21e5a126fb34ccb3ebe429707699f628c1f5764c9167ca5443afe3621ca51f27d65a3602ff))))
(br 142
(k 8 14 0x5d966f11625d845c1d66d3046d96b72ce461671b7882cd162cd3247c44a325681adc538c74d82ccf5671b2368192e51b2d57011038089b5984de57015d898a02898599a74958a1422d4f26d665da663618eab13344c8dc8d8e9b106899379593344d36bb5b848e032f17645c845d92345ac59631c8d9fe63aec638a4ac5215dcdc4da3658890a6576d383a84989e2a0a0e116ab5b845a84ab13da0a429765855c6c84a0ed308b55adc5d9164bb2e9a2dc8196e48d969708b5b91eab1163ab4e2220eb322ea1b2c6593d8d853e371320665a373da0aaca0a422ae0213f8092e50a2d964f42ae7b018d83caae232311185a36f1262508b329d62788a0cf6224f4a0c4cb183b4d0ab920611191ae59612e65add4216ea378897a36992468da0689adc399034bb2c2649141a8d56d1)
(br 70
(k 9 14 0x1fcd32c4c7058a26bb50850d55012c4979636d4f5728507fc6cfa809762ed014d8788f18baed2aa30a334d6234d7222e9508350a1577071461314a91b3fe02fb4644050742e360576ba2c851f6679487da0d03242937fa85764854114361033a2c6f5dac45d91699a0f4d162117233ee02855cb2c419762168b6b822d065d9af193e91b40c22d9628daf23808c7033ac51341aed4223681c0440d16d75cadc3ed0b6b86591f1724632e6a658090b256aac644ddfe858fb3fd0b8caed01202cb1fe2492309b91bfd0ba48bb22ca3409172372380b5cfa40c3fd16cb34c81a0218f0b2ecd326303ae845a02659acbc4d9565dc4c2ecde31df6202ff45c854234ccb2468191729b237d9039ac044d835a2d961e5f69f20622d96d70ff69a262927d3c8fb40cff35aed724652313620d966993722d76176d38bc1c4cc41e6244e327d45d76ff17623626d07a0cb66220c19cfabb8cc2c8bc0422dae26f532628cc2d172628cca5761369f116d713625c677f85319e16bb99834e63172330b14f98a332941bed2ac1)
(br 62
(k 9 14 0x919fe8597658a8c8596242d77070813461648c58c2d1649576b70b181a462dc4aaec5db5e16c11362472b1235ba2e064051116e89bfc3fd2f60c65764a5012024057323658b9495194c43fd765cc444da324b5199594925f196bb06169703fe46c145863adc46dae89b053626463adc85c1d66292aec1c9489b41dfe255138593797a6422685ca4ff41adc40d13949137f93797897a275d232a0a0e5ca5616c15d90b20f293fc6b90b4b90712b0b3fd773712e81a027fc8d96a11ae2c4b98584f9af1b42d664045492b3111b9484aa66162553346dfe46daea35dbc4599135d843a26b3116b1478b32c4177419e88b35c2ce52bb58a14598ff45d76998d84da9e9eacc20d16b10799e96225532bb88842a234f10ed11019eacc41ac48892a22c4c69e85588d74444a91649bfe7abb6589bd055348c2b8b25044dd4c8a79083a79a24cd234da322b25dc5c5dca48cbfea620c4f62e7faec68b5e82951365dc4c4588b12a7f5dac46388992a976b9130a69289b98a32955dc2d82fb1312642c662c113d8d89eaed2b60c242e656167312e577078b8b130445d4d8d84a9422e4a1429834183aedfe153453c426d625d8a94dd1b59cc45d8b195ae622d3)
(br 150
(k 9 12 0xd128450972d344d2b256cb0b32ede22cc45b2c26626107638baed422cc5092ac111195ae41fd2f5097245d2abb69c1c2ae5653c939aed18d91b19646daf4f0b34c98265c9e470124a2ccb98891312a80acc4aaed321cc8b09535d164bae435cb93c9311af29173114aaed961ae5c9e45d93e9893316388a52832528dc8dae952471360bec54d82051d05571b17660bec7db2e02176b70bb319a6c11762ed6e5058313508b732d3d19687183135c8a311b55ae4282a9c6d074caec6986ba6df6504505f7535db04459820aba0caefb5db2d2aff26213e8b25d421473144da25b8c132d7228c89accb914268adeaa262a344e56136c111360ae45ba5e3049788383a6626a119620e4dd05823ec8b889634ac63a970726d3226299196fb7f89930626955d87f16e60a2c20c9b1961e4954dccd82971962e4458f23f9069560aedaf0b)
(k 9 14 0x464559fe791962ecb378934819f64dd198592142dfe4852f2682ec976bac52f2172192a842dde206bc0ca35b983193c50624c53a2c8f1468335d5619620d826731c7f9ae8b50b442ed07116d11ff0150880bfe329524a3fc45b5d6e504b16588cacc991568cb2d2a1766b8c784a06b7156cb0b32ee5307508899aeb716e65ac5a21aeb712e3ed2345b2c6896241d428524647d234adf669c45722ec6bacc7f956cb1766596e20ebb32c2edfeb790927216d7978d741c40daeb732d62a1081b5d6e3eccb58b442cde24b9075091b55907698ab34c87478d75b879284ab24648e229765ae4598a15d8ab34cc72cd1e176fb49c7db5cff65a569a6d0bb5b9966085d962cb7f8182b935e061ae10a6d80ae597234b8ff10191d4c4661246d191af2380cbc116b732c22dae5dc6dfe40c4cc6e0219695344832ec2cd32478b365c04db415587fa54918b1444c15dae5a604c92abb2c5fe264b12ce2f1b11b35e2e2020ce834aaedfecb11b6b85db5e2ec113ea090e3c846e822ea2c60b5c106cb5d962ff4a8c7106b168c45f73d))))))))
(br 94
(br 146
(br 132
(k 9 15 0x44e22bb0f7569015b9764ad0108f88ab5470b068ceca32c606162bb133438815b94b9ba8e1614658c0c519621467bd951d147014d832ac4816bc2d2f1911b11d8d88521c7326e8385b454620427e9685c4485c056620299102a3146d1068ac51e4cb5d76b507d1ee3dd6f0b4d90b46d3120695a1694a6e8d9f54625a8ca4494ab4a5c0c51a067bc2c8e89156a031b59afc5687d5f85bafc4b8ad2969398e8d9f4e7134d90b2261f33752d0e2157f1b1220bf42a7c9924697035980335b9ccfb1309ba970735acd76c90f72ed1e2ecc78083289139a36850e663901328bb968c72ec80a15929912e18ef94a54e0c9899ccf74db042cdee2d6060c9539ae63c4cf73992e16ab15da3cfa31cbb17648be427dee63a065dc451208735e530303053649a14caf7010e6bcbd26f7328752c48347a5c8986558aec4890e123135d936c71ee5fa5e22697c465a8c830c450111e4b89e7bb04ca404c131d927356bec809621f53e5180fa7342a7c3e9122ecca9928c80922529012450e51a3d6623c23e3240592305314b4c97c8f711e978c11ecc9a29ce227d051e5a28a3cc797847cb5f2891925d8c9264c15291d405461d4bb589953611e8c9930124426cbb47c4dacccab114a2c53622497cdce627d1d0ca64cbd1e07b47cecfb12f7ba6d8f11061146c12c4ca64ca55ad3)
(br 124
(k 8 14 0xbf11b59b242cd3a13abf888c71928f83883a54bf12a5fc0636d3059afcc98d91b236bf69c742de16039cc5462444ac05671b5f899c2c2ec734a97f1b64847cb442c6df649c8e98e52d5993c6c49880dac8f37895648ac9931b8e85d9933323a8097664c6e63071ee0fb471323ea772f0733eb064f1169a6c28a9b28ca084a4f691a5acdee0f71ccfa5bd541c5223ea8c50522b38d852d2b3ea8c2fcfa59c6cbb5a82753697182bb0389393eb0536c72de2cb4b15f5ba4e734d837a6d771b648c712264a742568e5a8c764b045694521d925d89b63c6df62369928c8d91b5193ab308f1ceaa2ce825a848acd929507d4787d6392931c23d123dcfb4546e8213a4798f4708f4498e8dd04a21d487089989824b145588bb989bc475ef11328c727460d14639831b64a6da71310b64933182858ad96aedf6d7)
(k 9 16 0x31c52e26d303ea3cc789aec18e951a69f4bd4a11ead13a4789723d5ad331cbb898bb6bbec8987348c5bc4d362469b2aa56c4d464ec989469b35ca2c4d7644ca303ac4d9248d137da6d8f0b2272700f691a596ab308f56a3a2451d5fa6e26226a29453e91ead47414e46d723aa30d759ad4488a2c7536bf8584895b1315a0b33da44ad89d2c2944fa6e7d0f68ea3d5b3b2aaa387d07d4fa3c294b23ed56761ec5883ed54f691162ad898514fa5151f3b8ea6da627d2f24c4f81bc5760a3d2f56a6c274f60fc58a3ca28a98c8bf256aa7b4889b25c2a4854d90e4b99450c4dd2d453d9ccc712e5893b85a3d5b1304b90a651ce4615a5b246899cd26d77dbdc2ecfba89a67b856bed19326521ec3ddf6ad25e5149d3db248c88f2ccd3a298e2d4bf85c750e1f428c63ab48f8ca5c5988f31d5afb12959b2447a524e88f0f6c756b4c4ecfb39a523ed3abf488fb0b334e765d84fa3c39ab5f6324a5a0e17452321949f7d8ad6992f2a31364ca4569927d9a6c7529132c41ec8f8ca5c5dad4c927e4eca1d453f9487b27e8afb6bc0ca5847a6e16083106974ac2d768184dbedee4b45d966b58d87dc8c51851a6d760a3a5a6d8f0b18f0322e6496a19269947234d90b5fc6e6228c52c5c63c0c5f9931b11e639368bb4e4e1465fb4c6998f0313b69891a6d8ef71462cd0e2cc59a1d9226c59a1c4da8da634c910e6b30e6428ca1cc659887359a6d7f1b8e90b22242d1efb12f7daec24d237dbdc2d4fb47c0c4a89959842acd927dc6daf01)))
(br 142
(br 105
(k 8 12 0x46cff17e2fdfef1236888f14296af909d9474523c3891eb588c648d88dcf532518f70c77bc1c2aa994250a2128543842b1d471b4d87fc1c4296b1b5fc0443a9e2fc8f7f8a0a2e5fa160216685848851365289b42c260e1d47ba142c50a529f42944b9e50a3dd1f0988ae47f889a3644d1e638975cc0e824b442c6cbf3de020a33dd1f2b151489632f12b1579ba8b3b9ec44a291e3246527b3b02ca153b9ed04406773759c6e12ad)
(k 9 16 0x7b1e241cd73d19225e33130b94295a8396ebf202202ad6489ec45079190714e6896b1118ea893b138c8ad34501425292744296e0fa8cc255ab95f8d178cec3c6223c65e3c45ccbcf215d9faa319898b93c5ee0b983a1448a645cab42e4b6b75fcac404d15a9012123dd4380ab5924f4b9345e2344789a3430a0a154e1ccd12d56f310852455a4c81657285264ada096a68d557f1b13346d7e464f17b93331c1193ed14bf88bdc0e7550e73164c6e269b12f41e4e136bf13216ef14dc8c4dcb9889e30b7b88f2748ca52c92524eafc23311a2ad429e7a8c93d2fd6ef1818851f22bef942cc484a823dc42cf622ad15a4f447a2ef742c0455c75206b73e662214730e69156884a1602bf10a10b3d3dd721ee5fa1602f10a521c7335e2210a3c51e7d9881cc879e97e8526602b58dacc8084452f192d448afc8ca0268bc60603dc64d1a2c46263c43de23134d91124613b118c8ff5f848afcd178c0e563c438a0e1f4b59c8a529f450fab588c645a9e23c5365fc04848ff17e8cd150988ab49a9115291a5f8a52743993943832a1d6f375a85a94ab778b461629c1650a3aa6cd10710e2872ce022127c96e7d68ad42d56e2d5f20fb112455a14e195325ad5602244654d41ccfab568afc818a745c757f9f22825f9d44994f7f9552cc48afc97a6d6e852945997eb5808a568bc636a3202688859fea344d5a4bc4ee0e4d4a597c2481889d14fa2c47968c463246d1313797a26b3648a526489a3c80a8c11e7d11b9ea262280b5c5b8b14791b042e6f4d46d11849f546d15a92f1fea307d88c648d91b51c044c96e51b45e2bb))
(br 154
(br 136
(br 133
(k 6 12 0xb340ca35fcc44a97e2fd5a80a6428d7ed1212212832cd0e465013454a46cf71624aaedaeb50ad404e658d130899fe8ccb55a80d2d0625b136390903b92ead23e5b135d84b55b130ad89acdeefb)
(k 9 16 0x26c4db4c5692abb0d3a59762ecf77dacc17f134d97624e8f3ed1315b1b5989b14a89272b917e46d2789ab5a76b09eab5a61ef134d8955d84b9ee8f10e46e266b91b39ab5f66306391f1315b1b15afb43869cacfb08984c6c224ad4787bd7e37134d849d77031a63c5472b3ec326628c9469e9ef1b11e136c92ed8e2b4bb093546eec98dc4d4a40cbb3ec4dc6dae29c9b2cc24e0644d8efb14a26d0a44c7956b4d7233091808c93444bbec7da6c254ad7da4626324819ee4bbedae1e30334c35e3644e0653de2fb5c85f9f60f2ad69ae425df6d18491b17e648bf325ef131ae35ca74259278c0c80913568b98b89eab612d314e24456ae5a6206b9638c72e52e226d322703212899af1b3982aab44a88f56a450912ed77bbeeee2ccad2369b0d35fa7a56c248d8f77db5c81881bed661f69b2b5a6b90917b840d4e890f77da54d1069a06fb39ab68a2b6c915b64ddd6b1222dce67bd7e36206fb2069715ad35cc4e827b1e24f4c92fcf78d893c045fa7a4ad1b56c25a62ec84b4c98a126bc6c11ead69a126bbddf614b5387bcedf6a515b092362d4fb7bb5c7dae6069f21235c5d9a264856acd7f098d868ad4c9236bf898a7404ad08949a02b53c484972bf81846c4dcc6128913246e12ad0ad84ae5a626d030e64b94f8188719c9b2b53169ae49e91b569a240cd35cc24698952b44895ab981856a4c64a9e37130937b92e5db5df72f098ad5763fcd723678a446ba37317d81d53924606245ef1317669946ff206d78c8bf1fe4db4c7b9367f9ae2326bbdd222fe12fb568bf28c84aec5dbeda22cc9cb4d72b1))
(k 8 13 0x8c973030d12369b988b75cc2c246321a30b5b8951f69b172d328c3ed174a9a2bb8dbfc7d8a3698fb34e321a651a349f4be4649c52bdc7f972d38b85dadca30bb16aa37f8bb6bcb45a9726bc0e17010d12fc80cb42ed03198590316a20cad8cc2c56b4c3dc12e8f20e32a385847ab5a75760868a6ebb15a5cb4c2ed662b5461a32d3ee2628c19536c118ead8cc2e5e1366bb047d9ae2ccbb3ecd313ebf9885d9a6c18ca242157e7d9a6b9192146c16987307348b4cc9465662ecc96b9f6ad0e60e6a310b519aebb5a8a35f85693e731aebb7db463709))
(br 136
(k 9 15 0x34e026ba644bd4646d674f3445995a2a4973e842ce6ad7f8834044b98e439eead4d8a915a2b5ee976b84b89724ce67b5cbec44d465997669a16404479f4698d70e6d331cf6b9236639ae7f972ad7d9d41a67b2dd36518a71a69f28e322eda226c3dbecd35c8bb42c8b9413eb4c2ed22fb568859767dcc428d361f6735f91345c4fbee327d1667d89d2aa7b69ae41671346c2ce26bba790b1a64bc4e1235e2e1a69726c6390b39a0df6ad3a8d33ec425a67da16830f68d83ec4d361e56645da68589b12e216973ca0df6ad1f63ed0b4bb5ccb450d117e6487b4bc4d3604bc2e629b216ff25e3dc9d3d8d185c4d4628c1edef130d7133137bc2c48941265175f8b978c6d6621678a0c2ce2e3fd32c91367f9ae89a5d762964c9e2730ad1e2b348bdc20d36c715a3d84d8c748ab506971ae4b87cbfcb341aedf6951463c56618e8db24f15d91b27a892e459946ad6985c89521d8ead304639a635dee8f182568d780c6df626c78c6cbb2325c846cfa9b0e6bb56b4c1d4e67b89b4b8975d8b91764b8334ece6ad69bee5e1e31b2ec4b976fb1091eefb56b4d3e25cf10735d92e46cc725e0256a6509226d108f2b423e96834b87323d8e44c4bcbd76fb85a94989a22ee5e1925dd161609f42cbb8c88dc9e02b3089c2d46d15282ecf28f2247d84f9f576d1848d32ec448fb2ed2a28cfb01176255470b7f8b30954c90b47aedaeb5)
(k 9 14 0x46c689234d834cbb8c9f42ecd348e62953454a34d7307166688950d151c8cb71768d96e29a7d2824ca5441b4546a5988b75cc2c0a5a6c6d0b5188da16a38c8d32dd722ec5dc6c9920e4d899c1d7641d3329d178da16a34abfc688ad3461634c2527fab5a634425d4aad85a8d8244c2ce962e65252dfed30d14093b44d1e948a32b5febb838bb2c260c6425d6eb92167d8d3a58913057642c4eece8faec5db4c6992e5dbed4aad1f61945b94d35d1eb55db465f0923e4ed1f424b569869b05f6254bf34ca3146b50454a97e438952fe9afb8d869946ff1722e49b69c1c294ad30536698fb2d56629a52d3caa9a22ccb552c9cff51c6e461fead1825b8979cd23638f1324bf346369b2cc14b3135c5abfd2abb1325a8418ad4ba96120ad2fe9b0920e5fad5fea385c041febb1fefb8f8848ad7f9aebb056b5d76fb12ad38b884ab4849aeb71762b546ff859012b4d125410169a8cbf1464ca56629b1365f8bf518bf44899a2ea34a95a17e51ad4fb80bfe36f9)))))
(br 90
(br 142
(br 120
(k 9 14 0x24e294b9859112e5ee08980b5c4591ed12429e91e48c9323deeb98daac888f78582173144a03214f429443a3d120ab42a969e4067af72fe36b3054a2e4a22c45d557214eb914e5fa4c64a7e3dd4ab313f2954e6b95f14b4f14f52aab6f7ba2e3635c5f9af010f721d6627ab36ba249591622e5e24cb38da85321ac549a28da1c5cbdc439eeb309735cba35dee58a2c6889ec6caca22f75caad1e3445097e68c6cab10e50c875f8bf15238a1c2ea95a20a568c85ae8b5bc0c1aed14bc35e067fcf4ba58897a84ff0a12260613d37c6e02d74c8830d2d126622cb181b5d6ebb1011ee68aae461fe6baee5621c95b5c6b8d7959569d1aef7819190fabf28443a72d1858d7052cc5522fdf27d20653cbf7f9f292a7a8903fe9f554385d3fdaea11ae2ab4f4f642264bb23c9591232a9553010b74de1680891c0daed18da8c3e48992a321ef198589293da197e890da7d0ca8c97ea181847e868b24aa1c9c264aa325170304ccfc32cbe06f72431b8090b1424ec0da225cbf21c2fc9ea350a4fc33c9c19d2643c6cbb010ba4e85d4b8bf3a87527a2ea342ea5d562aa9d43c0c24e568d825d661612c4392e15747479760624e22f75c8958aaa1d725547b9472b988a32a495a864a3de32135a19528909d2a51ab91f67b0324e7ba860434bcfe464fc4967ef781875234a114f1133d37a647baaca38dc05ae40c80849ae67a274a168974938a12868fa76064c44ccf6368711950ac424e938d893a1c8b81afc4e807d54cf6375749cce40d1b439032022267b1b6ba8dfecb)
(br 132
(br 129
(k 7 14 0xab65c04ad24246d07808889429d06988a0250c6c3492b88942ff2e57f550b12e48dc048da850a2cca14c88da0f012851e1ef554f423def0128441d1e46eab2156b4c4450746c8e55d070932c887598a49d499479af1b0899ec455a132a4c6d4212652c1d115c8c911e24ca55cc1c264d643859518995fc6e03410b19d8a52fd962846595647ac64a17f3b83c64518b74684788f2ad6f2532c9dc1e32d1)
(k 9 15 0xd77b892bdd66494689cc10e39cd45992a5d470b15535d560ad9ba1cbf598554e66baaca3242a086b093286da8728e6e5facd0a24caa9ae731414067a5facc80856cf42cc068254eaa4dda2a393c6c97a6e48471346661fe49caca3047a8c739b973330d755972484b10fa4991cc99bbdc4de42588935fc6d0a2952b14ad105ca4c4466e6ba8e5628e173f0b228e162852535e56f724a142a535cb92c871398692948723e7368ccd2e23c4394a9d2ac9b9562fca0bdd212c963172349fda29310e4f5214999255acc5067a5fa4255da2730ff54d062a6f7498ff24b5351cac49849ae54a4f5254651e4dda3331562fc674989ba1d664bc1b51e4dd6687126bf399372cc5926ed151c6e4ecb05691f3d2fe3602e52156c452f47cec2951e5ccac47aac2b497a85262e4ad468b32850e2b456cbd3d47c6e4e09acf6221ee8f92cec558a5479115ccac5697228cbf808ff295431b42b4c52a4e47927398a55c91723c2656647cbda627aad2e411e5b9f52651b445591e6bc946b84794268cdec669cbc498d1479fe23ca134d730795828da2b71465c8a368c446897eb1c96164f43fd6ed1232484d15ccbc7c83aa3c7368c96661275fd54286aa1ae59a24b99ea0216250a14990c65f94659ab693410892b4b92866a2ccb9ac6a30ad2660273a48a1166d705d49ae4406c62e4adb79ce433715a478995989f24c8f0ee7c9fd42d308d5187317e3c8e6932e6b188f2e8e6235aea39bb4636bb))
(br 128
(br 141
(k 9 16 0x9343c0c2b5662b5567f25e264ad909cc2b49990aec2b642d31660ad31a1df26882e932d70fa56a1d52a31ae2dc8f2b50e2dc45b2d4a1e45094a8b15f34d372ea3c3895a8d5d87b9467515a8d0d357d372e8ad468f728d4a8f071519a6875490c9e97e1cd4624c8f1757232c4591eab07146a8dae1cc2cd5248e068b0739ba8c5596632cab2cdee48d372ad472552964478d77b89927a8f698569333d2fd6615af92cc593454648c4c95a932cc4391ed306b5588759843a3da73d166bf2aa528b935d56f7056cfc8f438b352a8d522464cc8465bdc59a8c4eebe28429cca50a9555a7a4e1467d2848f1967e87116d78188f35cb30b7529326b15a529726bc842b572bf15252a8d766f0b235e922342e4a791a6e2ad66a520659a46d73588b08a36b2c48ea6b3166d34388735c5d92659cdc2acca29e8b2acb353c8e5e22c9f0b32ac9ba3d4a5902b4a12d8bb3f23d0e16f3748dae11e399654aa93e54635c9316e49b2c5051148d726baac5091e528548b232c8daea30529aeaba0acdee142499961aca1699668711a49ae57e2b4172933fd7f550a32cd4a498a35bcdc35cca5393d2ab3f7fc8e4285)
(k 8 14 0x2ec08d4bb2d72698b95dafc8584b888aa50f0b47826ed1abc2ce635d5648c5dcac438a12b66a2c883b2cbf2b5530b7fa8c25d6e5c9ae59a16246b93fd964ac21c9fbfe5b0b1567fc8d463fc95cbc95c1c9b9562ac996b82eab573435d82b5730769c845c88886b994a797c8d5641ca5222b95d8a34bca1a5650d2d39d144b5aeab046afe5a08549a5d23246bf33ae44454691854a8e86ff658496768720e2fe22b969c9c0ad5c911494a36baae4612647849cae0eb9698419aeab20e88ae4558935ccad96f709328cf22fd071aeb732d16698f72163dd96871464fd0e4d5537bc649db4d1e0d72f28c909468b0a1a22b7539e449596f7558d308b2ce464994a850a51d50b111ee50d565d890a3da6ad25e5f90e1d4a5458751751110aa57bb2d7303))
(k 9 17 0x1135dbfc2ee6b1b0ab918ab898a98dbdc9a8b3236d791c0c206ffae913156519771b1ff039a8a55482fe06ff1ee25685a8d1334d037f8a32cc7bb2c37962bf8daa4fb311a61670b0da54a16cb1526baadee4d422553452ae07251130aea1cca3ea8e1648e4e2ac35d57130d7558d79bc2dee2748f1265f8fa11e939a83e8ca8b34d534581893a8d0b27f1317e658a319645aa5ae162a947858cac8f28cfb037fc64478da548a98d84793b031ee23c9d4dd470b13547d3a3de6ecb0d25494665966247039ec6d0e0cb7bcdc5988f5d9462ccbb28e7b1b089a5c8f7baadae28c6992b81a36bf10346e6b1317685a36818936990b21d1e2ed0328daf211769592b34e062ae5f156b78dcf42cea38593f898bf28c931ae369526f1af3581c65fead02a5262cc54a4c36952ab348bb46c599a6f71a691c0d4b3d12e558a9498ea0da4152d550a2367b8f789aac42deeb30babb1358cc0c5d87d528ead3478f74ad1b24e8da067baac1752e2fc5d49aec47834c84bf3dd26d35684b9ff3f0872feab271531b13a4b91e1d5164d50f032ba555522a63642d6624f190eb4181bdd96b9055a6f0b5181752149ae46b9730b226ff5d87faec589437fb2e4e2ec47aac8997e931562a4d7458bf2c458b5d76399470b8d8970973a8bf29c975ba2c22dfe5c93a8d95a93236a313a5688b12e752956e22c97658874790c4593a2951e5589ea3c43b2dfe1f447946a535e366f02dcfa8b7f9561467d4e8519162d9f43c88b3ec651eb181b4423da614eb308553b4e3622283942d332c167072fe6232cb3449422a511284cb127214cab356883cc4a169c6d0e1335d8bb8dc848d9a665976a105fa8e365d93f46d9646ccb5085fc6c5fb4c8db2cfb31345fef9))))
(br 150
(br 124
(k 8 12 0x12b2b66ea3106648a356a1c7d8751ee51a3c64aaa68a0596102cb065cdd5afb43a5c204ab23da7272ec28d82989122ac859f71114b7db055a15aa332cfb15a5f93351aeda27314628d966997614b444c18d9cc888ab85a5c2861641c83d2e36a308288907444d2bb56824e362fd32fb2ac2652abb0bb4cb4c4e6168d895152859f6562842ea5576a3176519423244caec874a91b10683a8cfacb9892147cd314b88bec568955d9072b5470b0ad9092a225072b5464c57f1b196445f66989334c56a8e3687296041c2e9707519f602ff)
(br 136
(k 9 15 0x10b4e44ab248591b59897c6df6ad28a8d834ca32d9f69d46cd21465dd16167d25642d0651442d97374c46993746d67193e89db4c51682cb3ec42d472b11e3dd96c926e8d898c2d96bb448fb10b548972ec5bc6cf79d855d043289f2f93b2c839122ee762c2cb2831b93ace0246ca59ee2ac3eb2e4f01141659f652e16831469f68a943ed2b42c9f256bb4089b95647d2cfb1319392f2b11e3eaed1221612641a5df68704cd2da623cb3899131a72f7d8abd5616735687da16830d2ad27c23c51a04fabb68c244a906658955d8bf699430c93ecf432d4a2ec51b2cd33ec04146699f5523252b31a08a32367d931555a65dafc5d8bb51a545588da4cab698b293b4ad5576236931261069724ceb657dab4d22a48994654a2428c971474b41992265769522623c7d51c642ed2a5f88f1f54701156226439d434aad2e12b555d859d527d51ab616ff1f691a164ed2b10639976fb0b37bc2e6e0a95068695b2c7b976fb177130d1419770b478cb0b665a8cb1946132ad25626bb7f8732a42174347b2c22d4a4a95a1528b1cd32b308925532a30a54592a47946224952b532bb8d88f28c4c86f3c84bcbcf728ccb010f7859019a85b9a50936a24349314c9350d24fa5f612ea54a196e51b442184bc2cde0f2952268a0f737a249734885a2612ad55b5c528ea4f8e649849cdb4344d5623685c0493a72751ee93a7d661b4932cc85c4c7525e4f92b41ca1b46165d5d8a528297aa44e9d41d46d55aeda627c3a9274faac53956d3608254e6939ee1a52eab11e1752a3a8751a526bb12f1a526d35685488736c04d72ec549d425d4a13caaa74a93a8ab25c935688b25dae20e935dcbc202b32ac97938b37b9432cd7657152398736b9ee35d2e23c975dc2d96b9)
(k 8 13 0x28cb34c8cb2ad931b0d749d56196a916e839ef3b0b328d52d719651c9e36a51969aae420ea3a08659cc831964ca0eb39d8ad09765cd57214b4c9931b0a54d532bb6bc2c32cae3ec5db2d1a25cbb10e52a8e1634c21ca3658ab28da71f17655d4341d470b10e52d465f94a11a871524acc4a54cc6e8215a1cd2b1b2ec6095ad30738d941a58859cd23908992b50ecb64bfc0d755c9d07898a5c1cad15a648ab9393152d132fce6c169852cacd715ac9658294c9b0b2c2048f998d15b86bccd96568a14ccbc4c8a12e54a64c1d762b45f8bf69b041642346999c8450a0577070a3a58568bf809cca39384aec74129a51d4d76cb7f8c12dc80a8c29ad12b54673182264c1418b9226ad558bf2b5461ae9920295a943e8e6c965a5c4c8ad2043fd0651a84d15b8509a25d1a2ad2665e19651a94c992aee1709)))
(br 107
(k 8 13 0x99598952c59614a9f1a4b151c0c07d8db242cca38da967b011565d8bb49c16651a967b1b80c5c559a25089f25ca1344ba284d14e8284ef4d0739aab5321569d0771f48f5d9562ada34d5889d2b59280c2c3dd56789213dc4ae068f256a3095bee422ccab7b9626d2063dd038590b3dd033b92740e569521681b469a40c2aca1b2cb37b8571a4b1819945597681b4434869515e27b834bc458d1606959e88589f7da3c81aa458a54919f63b87dbde3240d233ee7a8124e3ec9eb2def3708b2ec41bddf619651ac458cf451996f781bc4fa28c9389f42e0673084a65768f1769fa4e8488f7baad5b11)
(k 9 14 0x64cf4859f69d2768d8b385834c0cf746df6ad0a92543de1658a3c58a1681a282cca3349625b0d258bed0b4ea367d08db4cfb4e83051e59d2d0b266fb0a951941285671b568a34ccf734c8f10b4ad462cdee23da74502d86395a8e960eb2b698ad7da7428cea3043ad04d39599228ca13055b1b3ebe42853a1a29d39859ab44055a730ad39d35321069d13e40c9fa68a6a05767d588409f44d420c84e6ad648fb42c8f13e64cf442d0368a7423e064bd036594b16649bdc9791f037d865966f728d0385ab42e89f3690b0bf81a7d3a2ed1240c518a34ec2da212f9db4d1325f030da34d3e4d46d97bec28eaf0b569cc5887da0685a0d2b2167da069f29639a6e95aed027d888a1196d10bf1474b689cc7d851b44e69d0f728e163dd3352d96126977d8932cca30fea13063611f4b4dc5da3685d5449992fb226859f61a697110a3348fb28ceac10d2d139ab45890207551d2cd33ee8e42cfb11ed34f8a32c449d4620d2ec112751a7656043b051ed32cc4bb2d9226e8da5e2ea842369b9d546c1569f5f3090c93e9125994227d2b688a115651b44509a29f0fabba6827cc959c1c95993030b35d859bddf717788a92050b1767b82ac9f35ace36236b393a473d8084067a4e9943de825165e4acc94ea244ad961f628d6640596810d381aa68a49cf70837ba4ecb9b9e27d15642d03a68f740e7a257031470b10625d0349e56cb4eb4622a5))))
(br 86
(br 142
(br 132
(br 105
(k 8 12 0x32424e934509da5c732ee3228418eb39dac692a504da8657350556068fcf6761928f1212c4a3aaaac5289d91eaac70bab995c445d8f708f3188f285274511e31cb150a941266523cc72389b24c8f31def5595c1c7b92f55893a5f035d85897e5191c588c92958e7d1ee64a3c1569b1f5625f8932adee26e5ea19582656650afc9489f1b5562447d63ac40fab1aa8992c463a9542f79dc9440ca4aee8a928b1528649e4399772128d1e293454d458c94a4a95421327344439cd49aa4a42b24486922c4919ea9566325352aea78ab9e4e60e77757d4f5dc844f64ea312721521a787d49c854fac49d8ffa793e24c8d39afeab1b)
(br 129
(k 8 11 0xb315546e572112e63a8c9eac4488b3808cb688a53fc34c95075182864b0b12e5094acb29a1a64aab7b852d349dc1c6887d6390b4ed1e55c95631913d58a8a2ce6a4d5258c85dc1c489431b1962cccb4e8b324e3632dfe55a6439a365589dc1d1b4989d9cc95a76ab5b89d46c214b2ab8891146c938b795b2dfe69aaafc2ce3625ea5558a5638b12fe4a15658a9525163358c84ee0ea144446cff1ccab888cb2ad42bf0ab1ae9395c86aac9)
(k 9 17 0x934b496a8d565557e2846b8b150a8c5bc7d58c6450afe4a24cb11267fa8c3e942bf83824c6350d8d199792f0b18c97f2599aec09e9966ec920cab106bf0c9174bfb1a5c4b45d4b95621d21648aab257e73938c90b15f89d649575526e55a84928a12fcc92aeaa2fc88b24e6597b9762c4bf09daa8ab5089d24b271928549bdc90894a4d7e2e6b1c95ee9712f2c542142935faec1af374b8691fe7d5f93713a7f9d49bac5420ff42a441d6aaa511242b5d56a3958732aa295a207348a9451b463297137496522c53aa11253e8909a45dac6aa50afc12737428e6274909cd2ec999b2c1928515555992737b8a12ad46048a94b2a34b828546ff0e61cd2e5d93742adc90a02508f728d5628e32a5a6851cac0e6f72ed662acbf3454737888c728c2cccaf70c7266bb588832cdee51a844b935998c725c99aed621cc51a66977bc641a5ee4b976bf18e5fb264b0b05147f90aed2613252c84872c5661d4b11748b8bbac9bc5da4d46073142bb90a4c5550a405591a499294f258acc4991e509596ba8c295661429310ab39096224e63d54a135d474155890acc4987926a6d59c9c2c44f4c6876595621d2626ca123cab59a145986d0e3359ea5e2cc59c042ac4f21c27a4cb224c8355909cd92034d55222748d245567312758d83057e42473491a242591c59273aaa4c49aec5088d0852c9a6aaa324a9a827eaa693250a0f69124d761555b9a4c939acd7f1b)))
(br 128
(k 8 15 0x18e599520bb34d5345294fa538c710e6518ea568a8cbf111295255197e31ca1aae46050d2368ae52e87052b4556a31febf6581f4ea59a8cbf69c9c2866e4ac50d8e14b4368c2e5a1734328ca1c9c50d5659b1e4608d53d0da72112d4ad96039acd57259189aa65171562848f95a772569bdc7b97e2cd92698f734d1e2fc7934cf72425194129cf2167257ba955621ca514a59c8c3c9ee282793dd4aab03ccbcf755b247bb4d8e48cd317e50d564ecab69a9c91956d15cc0c8b937324d30bf54d04559a6a70d3548bb1a6a937c5cd1a287ca8c51aacd32fc43b264a1361fcc759976a114e6391e22f215094159aac5589ed05662cd8ec9528a0acca3143282b39baac909664692550c8c3787359afc5197ed31ee2fe822fe4a8bb250b1b)
(k 9 16 0x49d1b2168dbdca294b032ec3de5a2ee32972062a576428a917685c668a49cbb28b0324e8196442ccb4e881b2cbb5c9ff5d0713aaa6aabf24e32dee274ff8186d136a98db2442d134b4d37f88517e69bfe062a4d32fe3649d0313d69c6d4a0b1818d354c668a49cc71634fe26ff0c755d3faaa5b0b25647dfed322655e7a2fe171b0c914ad32ae422ac64956738997e14ac726aff26a28c39afd53458c852b1cff073abc6e7b0337d0464903a0850556699926d528ff31c5d84b9570b6389b3fda72117e699ff272426497e18e39aacbf34dff1b08997e90c6cff3785593ac934c439febf9a8c924289aacd363c0eaa991465583c97eab8d8514c7aac8c5ccada64ac8d92b08549c6eaabf32495a77190935c92144d3d5e6365543b0b9aa96e76d32aa50ce6226589b4aa965222442aa5934a157223c9e8c98984b90b55909654aab81a9c6990b32cd323c5557e14f3b6989dc4c85996878c9929d1224b99216252ceda6c70b1479662c4da2c4b2324649671328d4aab8190b137859969721665afc164c71f44ca3e76d313b81a1635cb389885a46b335cda0ea29dbc89a46932caadef2517693849bfcc72748f81895a7e9da47034b835d1ebb28c1772195a16898732867f11e798dbfca0aaa25d7231d4b0355b4422ea38d93f0ff1b24af76588bc6d5609765888899bfe42995dd5412e39a8d9628d76d1968ff1769f9eecb44c1525dd3eaa2cc59ac4a192c6d7e1562ad8e7bc4c2a499a16aa0fe42ac64b1b13345dee215258db2d92f9)))
(br 132
(br 124
(k 8 12 0xea554d132b2c28e220eaa360c2c8593a1770b638a3236b30fe24c42a8c49a5c499fccacb9ba8485a3658849cad0b7b87335d461472b08f9cd470b96aac858738d88db2cfa46ca317655c4d42039bdd563de534b1770b12239c6d66bf08526e738d88324ccb0a99cd974b091399ae60963334b88744c3e9361ed0e97226439cd8e51cc726c63a8e730fe4991e558389949139b5d76fb10a1212c5671b3f98e32d2e1264b98e4124e63c445f8ab89b048d8c724c97899c4e6c9)
(br 136
(k 9 15 0x274730c751cac479af1310618f3b52e2623cc751c2caa8ca4bcb11aea3958a38592b0ea97c4c3dca3aa9666bc2e5aab256858ab195072660613a453e8ab2ec4c9634b0caaac0c7bc2d66bf17e7b90327e9dbdcc73d8f74f87b97681aae5e0f71318e8707b6394a2769b9cc8f2acd2f70bb478972ed5663ac4115ee5f9379089fa6f214c887528f6aa18459d2c899cc41a269721697aec9d8f6c796873296cb12f398874bd970310e2270b39b1c2cc4b98f033d93b4dd624d42aa591b4e641ced37858b397bdccafb032c4e8e3dc5d1364792e73a58939ccf731e7614b8f9f611e75294488e699599942acc7aea432d9794b28c2951e7d946c10e6bf4f8c72ac1f4b33edee6558b4c1cd968992b42c1cd3635c5955c4d2e2cc39c4d8e24c9792fa29cc3e92b10ecb2c8979cc877da7429df6598b2ab12f3990ec7818a58c79d9cc2e8b33ece72f0e69f0ab4fac5a6c9)
(k 9 15 0x4b45d98ea11ee518f7156a3ab890aec6093e6898ea32cc6399631d665da847b9462ecc7166f728e5aab1762ac732cc60a0dee25cc72ba9143beeb2a517e2ec59afcfb3289ba367f31ca31374d9469724268aed422ac3da844ee9215697368ab4dd0719a6ac4aa82eebb595089128467406323dcbb1124895d50b1df6122bf0c77da6ea14c8fb16f5597f550bb31df628c839ba84245564192e20c9733843a757f1958cd42c4bfae842c0c7f1cc4d956970e6c790839b1c1d64297ac8a8a02732064b98eb12fe6ac917e305f61a2a51a6b1aa8910f77d9a65f9b428cf734cfb4898268a942fcfb34ca5368fb35c5f84dbddf6719a9a2b13286ba5c89a06699fc7b97e699b437a8e6987f21c7db5e6a35c34d2e9b368bb68ac44b98e32cb37b895ac576256b121c4996641bddf61664fbdc1366d3f906b169a95420e6bf2c423681a7c7338cd420687509659329)))
(br 124
(k 8 12 0x17e96aec0dec1519663dd01126accb5363dc589ee91558a3132b35f8b164c6c146a12ccc193a7e1cc5387313d6e1426f63966918d8a317655a842764e1563ed2dee24458a827d8dacd7e2ac0d23ea753655a5c1d47d4d956c70599cd36504c13ec6d9252cbb0ea4c90ec70c14b88714cc163ccc648a99cd4e1929b122ab63c6df7130bb858999762cdef0b44d422670b44d921473f4b44b5771742c2764e9fc4cf75591319689ccc4b5564cd2d8592d8b890a3cab89aedf6d7)
(k 9 16 0x2561690855c8576819212ac1fc734ab263632cfb0daab7b88d966ab93a94166c76482826759b1df61ccc7698658837d9674b09516556bb34c7d8ab3ecb385b1e5a3ecc934c699cc4b8b37d992609a72912f2c5a6c712a8587f1ce5eab8184bce6cb12e195234d865498b11629527d06fb0b27d9554b616ab1562c89b6387323d3e26d62d37b84b8a32c5565fa44a51f50712e7b897324bf1925fd0ce625cbf3253a2cc1ccb2f755b2c1ed465f9624ec4e9ec2c966ab7b8a32c43e966588b19dbdd364ac23c47ced362cd56f752b4c2c4f74189d5f8bf3dcb1698b15543d9631916741558d31a6c702cd06427b8c92ce5eab52c0e4e31d072fc2ac9b63b2447b4c6093a2967e5d9a64ed434fc9fa1ca198269a7ea563bec2fd7629745698b36382ac7d23ece9711e55aec23d2e55966c78594b11e4eb4c4791755aecb28b326e16c77dcb4136c934d8ea2c9c2747d13ab3418732744eacd7e1f463acd920f6730fa598f69d166c70b65d8f68f69829cd25896463acc3265e47966a55588f1124888343a74ab2be50eee1b5450c9b388729c97bbd465e7327620e86c77dc0c4d859d2e1626c9d1f48ca3d2e0949ee9627616b35f89b0b34dac4297290fa9d5991e7b698a526c9694c3d92252d54859628f0d2a29454884795d4a52e5a2452d4cacd5613ab331c9faac51d3f599432748fbb9a4a5a870b145a381a4cb29516962be732ad7e609ec478836395609d3dcfe3210b4711f3f0c741d0ccab17dbde2607365bdc8cc0c1fc7381b244857624c25d63659cdee23e06fb0fb5d889ac685aee5a9390b04b9231958c4d237baadaf11))))
(br 136
(k 9 15 0x3dd364ed665db4c81b2459976f11fe166d37ba062a4d38dcc451a36147418188da074f24689a064d637417b853c8c849ee81823c84c1cd4a98dd067a2830324616459aa682f79284589922d56f72362cdee5dcf481c9592206f778a2423ccb818cb7b8a310b7ba6c2a606cb12342dee2ad3b81ace4a166f10b71e24fe469bace16f71963c56703458d31665bc0d4e28cc72ecf149c598ab8986f1668b85bdc11653a0c53aae6a2dcde1bcab29d8f034490334c819a6b31e25497634cf159a8c7b89781adcfb19206598a35d8bb31d2e2ec54a4ab320640d8e2a6372f0cb46d66f76487926e6486da0c6c65864c0e4a40d1b53cbc65a8c166b791a061666d2a42dd3665d3e36f755c0491926818a7236819ee8b599761193c6068b1235b91e89a6cbb1033dc969f69e3de8284b2d2e49cbb1771b1235b99644d1ef70795b8d72cc59adc81a3dee8b12e45a360b79196606a71ee10b1b2ed039ec25562aaa74249188e8990748d6241def413c47b859538379161bc8b9dbde820a33d84a3da6b904588f4eac60614691c0c40d72cb4b91b40c4bb2c4badc50e425052d898a0835aa4899ce5a895bb1c23681d041cc6b1ecb51225a6b63a8d56d1)
(br 120
(k 8 13 0xd163a64d32ec2aa555315da853268c0c3dc90868cbe7e1664dd35eeab80901176a12e463811e5a731ac8351b441fe80c85124ccab2cc639ee99a2d72266c7242bb50855b1c1a50644a8da34d858f70a1a647bd051331044d0d16b92830114f1925e05d90d352f4588351b4606b716e29ebb4c8b342826deeb3103909665ba8481a5e29f031934d16e5d966999085050a4cacdee89988459377bc2ca0c0c5593640d16b721650455d3e0640dee855c8505eeab2cc4588b2ccde4dadc59a8c5b976598a91b536990b714e5b992ab978b709591556b909ba0acdee45d4f06b94253aae9f4d053aae9f5590a16024bc40d2f45adc44a8da31b1ee11247936f7599761bcab1b4d1166f78d868aacbb0d155adc5b85b91e8926a32c6d66f716647845a3cfa23cb750ac45d91b598c768a8e0725)
(k 9 16 0xa0ace360d67b9cca365aacc934c2ba42ac5a664c9441ccb30842d672524acb4888592581a3c41b2d631910328290b2d2e23681adccb55858a14588614851f0769ae42ecb36996e12659cdc2cd3226d0ad38d89725ebb40d962ed030f742b4e0e42d034ac1632b42921a6b2c429622065da648590c6c4857631e0624299215a707aa9032065dadc22deecb8c91934c4ad335da062cc41cbabb69cbc2ad37598b369bdc2eccb9b88f8c9a6b192a8458a06558ab157035b91910b8cadc8d96eab51851ac4a120653572972ad96d104c8f731d0b1b59824cbb1b10a50d33215d8cb49c1759646cc74c88db2c8da665ebb216212a6ae5969796892a8c83a4b0b176939467bb2ca298e2e4a2d35968388f31e4b038c90308b659464d89b429431b09b8dacc20e4dacd42c70a18d89b2cd6e21481a2c81a4e9765ae6461ee818f74c91e24b2342d8e17492aa4458e640d8e99137ab88f3de82858dacc40d8e2cd2f4863613790c1d2f1364852f59c6d32bb1163dd1e1131b399272431b3fd76cb648a30ff344c791c8410ab926e46f70f7a0c0c3454618f2390a0743068adc968d19fa4e7ba664629cd10a1639669916653b26072f2864252149d2e12ed1426065189920695d35eecb0bb95a1632e4e16e64cbe06206d15184ad9649d1959c0c599462cc9b5bc8def25112132a9398fe48899368452cc5b967234dc8b9ae63b250a0b9228b3324b2853c845adc8f11a488e645903479965d18e991662aaa7a9e4664a165e1763991a35ca72cd16658a91fd1e5d109458fe285764c543284b363a6426e9eaa88493e6e0c7a7a9e46859094149445a4ab724a2cd22cb19228435cb34596447942599b4a9a0a142848f6498e26d66997b84b58ed135c8f51c6d5701)))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H3_R1_H3_R1.H3 :=
  fun r h108 hp hmid e1 e2 e3 h3 h15 =>
    OMA.W315FirstRed.closed_to 119 (by decide) [103] [106, 121] (by decide) OMA.W315FirstRed.r_bits119 OMA.W315FirstRed.b_bits119
      OMA.W315FirstRed.closed119 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e3)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e2) h3 h15
