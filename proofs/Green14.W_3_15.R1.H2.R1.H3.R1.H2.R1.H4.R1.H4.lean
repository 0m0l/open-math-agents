import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H2_R1_H4_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4`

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

def rootR116 : Nat := 0x101000000000000000000000000000
def rootB116 : Nat := 0x20000000000000000000000020fe082000000000000000000000000

lemma r_bits116 : ∀ x : Fin 218, Bit rootR116 x.val → x.val = 108 ∨ x.val = 116 ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits116 : ∀ x : Fin 218, Bit rootB116 x.val → (108 < x.val ∧ x.val < 116) ∨ x.val = 217 ∨ x.val ∈ ([103, 121, 97] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed116 : ClosedState 218 (rootR116, rootB116) :=
(br 106
(br 105
(br 91
(br 129
(br 132
(br 86
(k 7 13 0x73294b90ab2ed2e4792689906691669595551452cd66e2ce2624697d160f1111a505125154d4d48bd04f234c044869a44d014466a17f231279bd3425e7539acca6c1ca6c7e826112e11947cda835289f20e933eac447c83cbd23a289ba5689da45fc8e6a48c5fa0e23e6f2747e9a91)
(k 6 9 0x8fc54388fabf4fad45f85fa0d2e2fd222cc910bf4ad967d4fac42f91f4188ba3e83076d7e567d0bba0a9a76a25963b49f599113b441e2240a0c9f29a76a451ea5))
(br 122
(k 7 9 0x89cbc83c844495a5288d2b5721129d1131765f30ab4de41d23465053ed041e26d5487888f489b54a48442e3e639f54243c6597e59d6c948f12460b3f1e250c8d3b25282106ad49456ca5222fc54acc65966a59081ee7e77242a90fe4392587acd42ed)
(br 137
(br 82
(k 6 11 0x4ad292528acbc22d5a24293a5f113e845ab66b41222b52529585dcbcfa23c87acd3b251128c88b56a4b171424ae822c62a244a1948a2906894ac59ab62211f2b2b642ed)
(k 7 12 0x43cab1dabb47aa427e7b4790144a745aa2e20c3bc3ddaa115f88a5e9d91111e44525658569b516404ad3dcfc97c1d3a32c7b509f44686d1f51e2a43f9eead45ae44464a2bf117692f0fa369114ec942764a2b66b17056d1622ed9fa0e91))
(br 92
(k 6 8 0x4851141420f415688f21ab32fe768b0a15990f548bf12f27868773e8914ecdb2512512e48cf59627ab32fe7717)
(k 7 12 0x2168f91112ea6c2e568f111afa9acb13e36afc4f485c9597172561773724a88cad1e2224bd7c6d65bb40daad15a9f1630f9b91e43d2509e95b7f17cfe15a7fb390f27c27e7a569fe6f170da44512ed5983b656242ed14d95c961641cf68f13b42e4a8bacc494fa5a844a7dda43c9f8bb2e4ea5)))))
(br 117
(br 89
(br 135
(k 6 10 0x116b111e47516a908222f3d8ea742053a13a21d526d9284e9521bd0250c754e2b45698440c7516f51474e9534583d51c94d4d4f0709f58897a5692d751d52885a3d5b09)
(br 131
(k 6 9 0x27aa910537a2e9d08b5494222c1ce26389bd3a751493a88f0ea8b54839a2c378ff174e88713f2ca2c85a3d4a508a929440a74a153c744b83c53a52c5cfe4251e45c39a12589d48ba9516ad)
(k 7 10 0xa90e69d081458a130bd456c244e8524f30956c2c4350b7a84bac4439124ad1ea923a4f86f95a760b271378e88e9fd5a12f1d27c4f92e7509fa2e3aa912b4f63a9d116b98284ad2e7527c95ae44fa3aa507f17d2e4fab61317)))
(br 79
(k 7 9 0x9382897c961e435097ba3c849111eb0d0ee56e1b059391d1b494c84416b647505a1c361e42519082904fe3c632738ba9c296121f60a4343ea1b05938589f50d14a0df2529d52f514b09878319627d4262ecb)
(br 84
(br 131
(k 7 13 0x2d44bcde44541133506225060b2b2831d2c9112570d475228f20a43c75244de4348d45ae44451d4bd160bf115aab456922828a1a970d05d439173f8ea9c5ca568e886ae4a7488458f73f0af35d2d5b17)
(k 7 10 0x10d53bd453853a451e122a79f8cb1228f95c1492856c4e1623c22c936591f2b82cbc23446cac8ea9c5ca5622e3acb82c5c15b1145d4e4744fd5f8ea2f0d6585f196539bc4fe3a8f89bdc48d1d4162622c8ea0b131ea8894182cad1e49490a2227e8f0ca8b8e91d1ee2ef70a0a3c58a4e568bc159629f1727b1d3d4a89628b86f9fc154f0f))
(br 134
(k 7 8 0x122a70a78b8af23e5622ea787ae45392b4750f8ba844ad0710953c3d7232c41d1987a9d6221e44e2ea712241e228f56a2c8892b08153c3c1e95e43d4e915c8a723a8bc1d4223b0f13785c1c1fca748c5d5a77)
(k 7 10 0x47487b2c1661ea720e1661e4b9e29d12b7ba0e1f435a34a72ae1eb91153c62643d072be55c4c144faa73087b85983c448398572ad1395762683878c4c9786b3fc1d5a2b49ca3a464f12355a7f11536a6f0f5389d2c44754a53c248e92b87bdd960f78ec4c1fc971ce3b0715d4b6262460eb912e4754a21e9d8291d23b2b4f5eecb0a52849d13a509fe3a4250541c83a0b3d20e9e9fd224f51987a9d0317)))))
(br 131
(br 139
(k 7 12 0x4bd5a809153fa2c8ac2c2bcb956a02488ad40516484f14561615f154b65731024516a5ab52b96c4c8087520295ae52e43453cb5221234d528959669729a96a444cc27a9e5e5754b454fe8b56c2484a2a4b62629c96c4d162c657a5ca1283094b6562d2b12852185858a42a515e548af5694a2c496d05215ca5c4f6429d097258d63d82eabd06a112d84a46971d)
(br 99
(k 6 10 0x7b14256abc5695e252829ed226f23a8286b48c2565f25e831d5086b44d2308f25e831d569f425e94bd48ea269156a2c3a8399228b12f4bcad5b09)
(br 89
(k 7 10 0x3aa5ca3a229792b4bab44b95222d3a5094ef5085c752e5088ea2d0b54a1c4b825e6d99a3ca71333aa2d524bca750ae44769685888a4694c3c948859650f1d111484a22c652ad458a0a128f0b19494d28a2e56a5)
(br 84
(k 7 11 0x15a5ca7f5b15b4b1732b0f6859764ad134894d5290528437ab55e20a7b42c5361682cad733311d44d22051568ba912222463aa54784d25620c7787a34145223aab5728b21642cbb9f91152ad43d4d621c46ae486a3a914588ea1c939054451d9fa4576a7)
(k 7 11 0x29b090fa46ae47aa741ccb2091945767d1654e22b0f15d32c7572a506184a2625e30c24e64254f2be57cd713528b18e614f5f8998c754a572ad2564ce162e45cc2562508bb53856c2cbb091568534bb48ab647092d424576a73b8b10e62c63a2c458922ad97c244a522f511d5392f25e730ea948a34f56ae5170d)))))
(br 123
(br 99
(k 6 10 0xa107aa12ad9d929263172133b95a0ca5829aed87bd5099d85353b36a1af5426568f13b5494222c9d9573148d5a22cab44c4c113133d53a508368f71d3d552cb)
(br 84
(br 137
(k 7 9 0x12521688c34445233525647e2f310ad2f88b53c8c475724d445c7490bb51ea510629d0e21c9e2e4a72e255b2cde0c62b4f64451db8891295db3b11d52922ab4792b0ed41c2c488f523a76a454222e91569ec11f1db8b2cbf3f)
(k 7 12 0x2165390d4442fc5d964ed2b15695a3c36a9c43c6545e7a2173f45e9e4c656cb8ea449da1e49492c2e5622f0b21f210448cb3b9ec449588b45ccb1d65a9423cda1b64a196a58e80ab479be571d0da95c961650d1f0cb9e95b3f19717888830de8ba3aa7a5e1ab911e5391d658a732e4248ced9589da9c4ed4e11f3b8f88395bb61a24a7688d1469a1c5568f32e16f5))
(br 79
(k 6 10 0xa588ba96761225aa124254b3b47c7ca188bc26964351747444c2486bd40db438ba9676a721a1ec9dc762e2468bd0c8bd2c2b4e648cee1243d0d7aafc5f9ea1f4b512e48cbead8488ba0d4b2b)
(k 7 11 0x4bac44ba84a71094b85397f1d4e91d5092321665a5d72534a7a571d14e4451d65cf54b1711321ef54e8f50fb13568975c85ca3c8494f87a9c0b33b87b2c8790f2b49e1f465234ad9c9e3135289da122b4892969ea7097849724251d13d87cec8ed3d4acb0569ce121b4a7a5d72bf14a4494b56a9e22453ab67f138b8569ec44d5a890f55683c8fa2c4daad5ca5e1a8b))))
(br 133
(br 89
(k 7 11 0x47ab41d63a21a75518ed10509af1a7a331d54853d5d2c62f1d25e2fd3f27f0f8ebb5428724e87828cc4f1568f14e90f3b542f500de3da7a1a815192e415523d542b912587a12474ad07f5683fcdc2fd3e3b17788458ff3b21c43843ac4de1431d4e4ff1710e419428888390c3ddaa5)
(br 84
(k 6 11 0x2bc95a448bb2c48ae44591d2b62ef112b8790f92bd45788344d221eb2b0919fc7c2425f9fa2b135082ec91368e33b21d1f09129656b485da1e6f2708ecde7e3d455a76a595c3d1eed)
(k 7 10 0x5696250a4a2462e284af5a8ad23a57a848fa56658ad9fa45db27048a034f14693ac4a13e89729a25cbf8ea7414e3a3ea84509462fc834bae489906a58ba045c93f12b52c3d060f156cfd2f898b943d1e25c9d1e29111756c24f514618515568ad4bae57e8b)))
(br 122
(br 89
(k 6 10 0x11644ab4ae9313688b1b64206da0c7502a50ab97a469d98ea11474bd3b2333949e425088b20a0f676a740a74476ba484a19283a8db217689d9b54ea9)
(k 7 10 0x11332d1f23f2508fcecdaa711d8991347e76ed06d2951e418a565905494ed54cac5d9522a5da1daa936a62116cb15b4594f1d11654bb54a44cbf152cb0a255a9e47211764152f11eed5488b4142a676ed3d876a85122b4a12e50913b36a9e470d262658cb54931568535da8f152cb3d895a3ccb07720e72a0bb512c7))
(br 128
(k 6 10 0x424af2125cc845c856c2493a4429cab3b91545ae6470d048d972744d3a48d5ac70508774eb2d5e536121ec3da045594e8b5cc5c28572b3)
(k 7 11 0xad22429e424fa94568459a48952acc2cd624349f1264fac49d3e88ba1aa70b154acc3b91263a1a2a567134391f434c74ac4ce2e50d3b86846aa62acb5789d8a989cfd0d1520daa944cac3690645d3abf06d2261a1133b8ba9d2229c8b0b13dc3445c5063f3f3daa454acd7305))))))))
(br 139
(br 92
(br 95
(k 7 10 0x1166f127b88fe7b03dcfd0277a0eaf10e4086b2767d98d1a2b48113b80a343690f8aa0e8745a9c11640c051d31880cd48111707438ef2044051d85a2c23516409fcf6a122a20440bec3fbbcf6a30af26a88ab4c626a5698d6222d0e15a4ce02ef15a8b3d893a129110b1ee9e84c044ae0e7b94d29e9ba3f3985c750297)
(br 83
(br 85
(k 6 9 0x8525c4288ebdc9a1ef392870f286a7a27014683acee8d56a2c21b0f42acc21a8587853e2a4ba36024f49721aeb4888d12e75a455aef)
(k 7 11 0x294b33bc2cd0177a0f1b20e11af74167253e1e08d8693927f3d82dc522eb15afb22627a56c344ed1b0177854a34912124264615b2f47696476268b8382a51a52ab5f6630a57b9222d64167e52d0e1e234851b6021b51d4060e14af73bc5994a14a8d29a2e762cca51154f602ef040cf6022863b078d9f687))
(br 87
(br 131
(k 6 9 0x444958eb88a3444d099594d4f602244a18ea0415a59c2d2e204a94890121b2b4b52a6f28e23ab31428385a1c20c8094d2e27b0125b1d50854dc47f4b5227b)
(k 7 9 0x2343ba451508195a5c4b92ab326a88895a266f4a86b0f67712ecb408972849559c040c72b4b8a687f96a052206f96ac4814a84ab2c4688d419231311a40cae0aeb1423ad220f6759dd02888cb13365a368708d8a92eab12e48898a9a53469ec9d8c62cd4d3da0602ef))
(br 75
(k 7 10 0x12f06f758a91dd571f24a4acad96bec4fc4a9034f438951dd564052b4248fc74eb23a80d3cdecb242404ad8a8fb4ae5a404ad22c96cae121bc7b22c98a430b8e8244a67b3ec8e8a12b62b0ba785894a3fa0c18e5a910c6588f652ab5d707040bae1a7d911958b1cb49e8aba796375c3522257078e8eb2a249e2258c349585355bdcfb568509ec8d29e53d273d8fb439e4959f66311a484f7a79218eaae02ef)
(k 7 11 0x4592a5290339216851f632cfb52a1c65851baceeab07b5090d40480c1d2a1348ea9441e5a8e90786a8480a550e3ac91a2a759bc809ec21a759c95a6288b46e3a7f0b34561a266cb11d98a2b1b8091528f2d7da1d462628d17ca7a267b12d43cad7bbac2cd31456027ba1c15cc52371d8093d1d6770eb4891aad869fd56ef)))))
(br 95
(br 132
(k 7 12 0x910c75194e8d08b46946b510b4b8858f69748ac47b86321c7b2cc2ceba4b8793b2045aa1d062d446abe0213137b2caf12ea31e5229906389145a3459916993788d15e993189925ca4a0263202489e4f6ad09bced1ba394e47e0621425cf2ad2869da62959f43ca45ee9f)
(br 87
(k 7 11 0x2741976140a649110e244f6165271a49140c044ec65a1c2b51d509227b86898a3481236871314689156942266cb4c9ee02ef2369582047b50d2c39c6e3b0726a7684051d43a849d20256a3a76a656628c871ec832032726a86a440deb325d074e95d525351f4ed508cb4c93f25d0748c75030b)
(k 7 11 0x891b491a8c9f82d8d6659b56231d428712e569715090b3ecef204a49df71519ec7d8ef29905b890d4149f91194cbd4e28c25df65321a436e27b7ba7c369964ed0b0ed85d3d664f9074e8539db0f41c4e92f0b5893343c8dc050715d2e842acc9741d0253ca7d766a22b49575db0b5086f2047b90b788a7c2cf73dcfc1edee42de33108127dee20616970738dc1d231d)))
(br 99
(br 87
(k 6 7 0x10e3dacca789924e9d80b2c9d9962cccb37a9c8e88ea06360a78ec6c2faa32b3789d2649106ba88912fab4f707)
(br 132
(k 6 11 0x41c9123a7694e62aac29e6f1434ace70f4cacc25d068989522ca321e9127d965381cd2b0f598a72549183ac445497418978394e8984ad3e8329cb311695c1c55c4ce612e8329c91c4c45c1d22ad)
(k 7 10 0x2fa5c5084b9ec874aaa44bab458b2c3b4ad225f6a712b29c5395643b2dee46e0f1d06f5193f1f66f538952b448cdea329e5691227e8b83a9c2f90d0de3fcb512ab4887b95255cc42450155a247dacd0f13)))
(br 98
(br 87
(k 7 12 0x12ab306f988ad275662362b0112a568d6235192a48ca55062131f12e8acacee1224bc059611d465029d255670b14d9c95a113464d295a5437a4465a2695a060a105ae92b51e5a9584bac11b152cc9da66a59ec48895cc51b3522b1123a8180bbc2e8974ad1d2454a1224bc750225475835d3e3a8120295a34de47485c050e25c9d1dead13b01244f707)
(br 83
(k 7 14 0x22a6315a83c4c4b4b345507849152cd078ea1c8989a92d88bdcf1988cb3ed2e425139195110946a2e0e910f78e8549674f8790f2451a20c82a447ba0f1d2330f408ef10541d195490740c7424a40bec40c15079f9de41cfe912324f63629c3d0e1a48d1331d11a4a93a42c3c45ab556eb22a4092e4252225483a2241e3a81a09112049146849df6818c8831064fa0492a45e2a5)
(k 7 13 0x1fc43aac438f7758f121d4a22a112ad78a941474741d0f758a98e90f4754a875984851d7bbac56a1ea555bbc16641d531d438fb32cef20f1d212549dead48883c748ea444750eb32ac245dead7592b20c911de83c7445841e42eb475dead52a5c8a8f7167094387d9de659b482c752209d59997031def72328894d788a48fef18a8a6c641de5317de31593bed4a9f)))
(br 101
(br 87
(br 119
(k 6 8 0x2050f27c9114227d673b21e0633ea0672eb11950c74598998a8b39d941274a18e88d0959de6a992766301)
(k 7 10 0x13a812a4950814e8b0a05324aacc46c54599474f90949d03012a2455621664bce5020774c93ab307d5091d4ea06021dd19081262958c8952469f3914a4c92250a32274ef1d76c2c4a9474ad06274990de958784ae8e7d4f84f51940a7499102b18e81f53eb12448ea1e1dc7d4fa6495a9a4ad198ea944b65687a5612eb))
(k 7 11 0x4042fac44aaac3ac8a94a3ddd6b123aab24e1430d9c8a18ea02b343bbc7d91d75a5c7594a4883694a3bbde3a8084ecc7090915896aeb09ea2b3b1d66f7da961ea711d2849d758ed10a4567610a3ccf519758811e46d93bec93c0d4a21c84a5a9111922b3b0fa464db277d8a7c9e06a503ec1482cbe7a41509244444c67d296561526d13f54a7484a9e852228727a36a12a58cbad629f))
(br 83
(k 7 10 0x10d2c46f20e9ca028713b4388aa0eef46abc55855a25664050f4587d4fc240e371468ef2a477ce48c90d2253d8dc3d0e2b5091f4426aeb5c653e2cc42a7c469127713e59c6c27d0a4699d56eb0eb839f677850ace7227a851199d88998bed0908921df6b313144a32444b19ebbe1e042ac5f73d1390db277dc653ea5)
(k 7 10 0x75bbc77aac43d4a0a341e8e87bac7d93187a950eb3115418ad1c4990f238a1d661ee869f4419f621a889f5dead26aa3883216621c612b3758eb3bc4f50a3ebec4f60640d42b352a7c1d687295de3bd3e1d6ef1d63adde9f56880a7441a94848fe9f2024253e5285d4d4ed29542871da4f4ed87a0243d0727b013da6566af)))))))
(br 133
(br 95
(br 89
(k 7 11 0x23a9d1359392740a8478a6420f1d588f5097a38a292e9f1d1375da1e8ebb5324944c89a9751622b3776c75428704056a76a1d423b53a205011c4b517687a035d2b21be8e1b69f1d0de40a749a8de3b880c9d073dab49286d204779bbb532af)
(k 7 11 0x1091ee2b60eb91075087b9dc8b1253bc9d2224e244db3f143150fa2c4a176a5d0757814516911164e4769dc8b9ba85ea25cf715e17d2e1d54650ccc7b9373dc57d2f279289fc04f70f7275a9dc4ba6e7b93383a2d730d0938686d4ca4a1264b922b128a184b1a694d48ab6121164d4933692ead0872052ea17a843e2aa111549ab456a5d7303))
(br 87
(br 89
(k 6 9 0x37a549910940cdc4c9dc8e94f4deba485da8710e25c9d254de294952b612294875a90f2ed0107780a74328653d47765c745aab533271422029d284a5142875a92928b212853307)
(k 7 11 0xa53ac5593276c7c49ddacb0bba69330705dc3d27369370cb318de4cc9d4a2ac3b9966f4b890d35294149983cac1de7e7592e12b99a4ab90f6b50fa5a87776b2e4e20a438811be66b92d60f0d256378939ec6f6594d1726f838b932ca8963059292b41c9392e43ceecb4c88344ddaa9))
(br 123
(k 7 11 0x10e435d6242a952a3c4851649492a94eb3d495a0f1d5482265f23e3aa9518439d615a8b2a54a8f55b14a691d2b6420a547c755223e1a1d6770912b61a4ad1d2b54a8f5591d40c41c349fa5e14b2910237d34ab47cac90a3a0dead15b3386c1c1be9a54bed2eb914a589254857224a972c4b5868b925c7aaae062444c9115aa948e86f494b5a6ae47a84869e6f4fe3a3ec92a3a6f5ca5d52cb)
(k 7 12 0x4355a1167b17293264a6a3a868fb264b59fa1d523c4eb14d435768e92a4ca1c86a3a4352ab914d9595a8ea95660ea4895a8eaa443acc5284aa96422b61a23a8759aec4756649d158692315b2921e425b495a434d10e2ecad978ad37c3666415157dae52f07))))
(br 145
(br 79
(br 117
(k 5 6 0x42495c3cef1114d91f3dd4e44429b193ec35deb5)
(br 119
(k 6 9 0x49c43c8ec054ec513d80a1a116754ec87a663abf0a71da589332720688bdd7e5647d203315aa6c1ee765a8b58787bad45ac9e06a5)
(br 123
(k 7 9 0x424b51ea486125a839c258ea7056c76022b6220f2ad8488ec04538ea55c445595a52c258a4948194390c4501121a18ab2665640e3f095aa6c257258e9037a881a567d1032b676732571f8491d4441b4794cc24848f576c0d36bf)
(k 7 12 0x2c4ad07d5895b0915a2b6129b16a3e9da488bb32d2729293c145d922399371f8484dc7c26c4caeeb665c9c4597665cddeabf10d5f90d65a3a116a720abf32c90aec95a1a910bb9590d4854e29b0d4857e29d667384865c0d4a01327d1beb72153b14264955d8bb53acc90a4a53afc538bb9592581a1a2745d9f4a590b2deb0f))))
(br 119
(br 85
(k 7 11 0x29e539014355a4949529ead2245690d44a9e26c7080cc56a15aa708aa43018ea648ebb58e9b08e95a53b15eea523a87843e1aa75abac3b9014b888a02971ee7723a256026fa089b2b4f72027588d289dd6a15b1112242c744551a42c0425d1a58ceb1cc974889fc050f42c354eb9)
(br 73
(k 7 11 0x4a53b53b1486afc86b2c2c5966285094f3b24e995fc743b48ea658e13a48ac4a75f90740483a03315aa6c25c2460ea76296aa51114356aeb11d83890ad61e86a021eebf29e7619cf741c7ba0ebf083d36825154d435555a9dcea25c4760e40d2725e034121a49e02b524e9da9cc6093ab60e869bc86883d3d5a8b10f86a9e52b9)
(br 61
(k 7 9 0x80ae45ca6c929da116b983acc47475ab58a20f1d29e3ad16ad14fa6c0572970458f19dc755a40499132435da264ed8eaa44c90d7693b1119dbb480a663aad4db1c142754ec93a663a20e86ac416650c7602994d893ccc999170112e4dc1d72bf)
(br 76
(k 5 8 0x9143c5a967010a72fd22405372715a83a1e2cd4a405074dc745194e4d9671321eeb)
(k 7 12 0x1629110d51ae480a264b50d5ca3a9b136eb1524b9465390f12e659671d52822c6b86a034f5c835a9e262268eac456a3aa52268e9d53621a87a9dd75f0ad6296665845a3b0708ba786b93c3425e9f015c825707435727510d5cab44b52783a1b1d08d5cc053643dd74d0915395a22286a0e9b29d7221ab915a26693d561a4ea45622450f2b54b29)))))
(br 99
(k 7 11 0x8d55887a9c53aac4ae5e1b4ed87acd322fca70ab1be561dd0787a5451916499f56214e599169917e21e99599ec254a787a26ab56c242fd46538bf15b0715b134599620e4361ea721a7b9098390981afd260955495b0732c3dd0758883d250156afcf643ccb14e449392a4bf1355a448f84063ead2fdee404a90909fd32ad83826453c760ea9142bf4992b15b1f2264bc7b8fbdd569b)
(br 95
(k 7 11 0x3d50923a2e61e80a12f716a56932265ea15a931bd724dc1c498cb538509094dae44d97631a9c285ea1365a95a18d634d84a2e0f0d13224224e6fa484cc76029b83acc11659a661208b48ab5ea29b073dcf52021b577274d882d3c3b4da9b083aed6241caacdd494055b091075088dcdc5060f5b56bd48389741e7a25d0786897a0e8b56ae52703)
(br 83
(k 7 10 0x1570d08b2a456952b9252b516a5c9666f9090925e11663568638eae4bb86c1c559725a8899bd52f717232cbb7a85dbd44a8a6eb548c52e4a914a84ad416509458bb4aaac4c899548eb32d2a6f908b10eb5ca345a882d6d075ca4c5aa2a166b9428955daae1b0f)
(k 7 11 0x8b26d091ec05f45c855a245525983aaa495167014d9bc21a4a8bef5568955293659aec3e94d84856cbd161fcf61dc8ea028b26c129a7a2d5a4a53721202b324284cacdeb91565c96a1015a9729b8181ee13032063d490c760ea90a94daac42437c1e4241d5281ae52ef7))))))
(br 85
(br 119
(br 118
(k 4 5 0x43c52c4c89850ace3b0d0a521e2703)
(k 7 14 0xb91d70f1722cd1589c0c899d62b50f15a4ee1ea75cc340b52b62ab922b1381848b1c56ae61b2f1d69695a14ac51ee21c971dcf746a1a1ef5f56ae51613a9b15e52b2c52b164a244c513b9e88d809221d69156ae54e276a507556887ace7611b0198ae42cd5b132024fabc4b61e4d55a23ead86bad6b1104b8998acac6394f1b80863c3d250b942a9e1a25c538a7878732a42b516b989a942991e89badef1d))
(br 123
(k 7 13 0x44c4c4f9529b02772187a2688a3d52a511154a1aeb24214b2114b2b878a52569540c9f848a527c5288f89aa63a27c89c0c89aa622c512b8690324a45c365e0ee45c363a2a6222548ea22a915b035291121e2a623211163b91347e230d75ae44fe0644d094350f4a88ea9488a3a9754b2c424f5658446771f4d8868a73b61ef50cb4ace681c249fc4d12c7)
(br 135
(k 7 10 0xa10ed5290d75a544ca3a7685ccfd150eeeb82aa4579d63d65621c913ad1e1dcf53ac5aa1d6622aaf65a7c5ca0211629495399770914a7586959bd642212b545457c50c76b276acc82a3aeb86a9c40459c162611582b2d5e25444876a5566730f6256ed44876a55675d848539da8923b3111397ab22568e51d4276acdeac7)
(k 5 8 0x4245ac3503132598a0acc8fbb5ea09165966ed47c4b89b2b62a04a9bcf2ad59cbe12c7))))
(br 79
(br 151
(br 117
(k 5 6 0x8cbbc77ac4af166848b37d895a3c92a229b7b8a3c441d5361d47d56bdddeb5)
(br 125
(k 7 10 0x3be323c4a6a6a6d06d7bc46629b0f70c57bcee2249e320fa36a1d2b4ed2787a940a78cc3d8a29d660a18ca5c8ca1eb35fbd426abf2d4da2ecad448574993e96256afd2e18b5d534ad528a3a1e6d2b56709)
(br 123
(k 6 7 0x1ea848f59da9c43498c44da56a6c11711778a52128b5390924a4ed4f114db145294322284a949587188cc536b5)
(k 7 12 0x86c9c2457f1d14e5f9962fcad2870d59a570925646c05b36d6e76c75389f9b57e27f3b0da29cbea92bca56592b276cb15b9da9d66f524e32dea162cb26d8e176b310d65836aee4a912566587d5d83eaee9a26cbb5985d9969731c4464aa690f378ac2459bd57f0312524288ad415d3665c9d4a2fcb32d47d24426d1b59c761aef))))
(br 157
(br 123
(k 6 10 0x131444264ad4793656d4f1d0f65284dcfc4d46d53953312069aa3a2a5039ea9622c514a3aca51d6a711f1f5d6ad07d4f54a27a7198a6e22b523a1b44963a913d4add34f64491d1de9ac4662bf)
(br 119
(k 6 9 0xa543d031d70d02bc9b93ace031d11b43e620795aabd6640c0ae33d1e065761efb528fb0828c87d56ad5d711)
(k 7 13 0x2966a629964fc6729c8c881067a39272b82a6b275f87b09a9033f7ac651522b090ad84c458efb043aec88a2426c875dace4e63c0c52859baca57d85d9314fd7e295965990d47d4e1f4a763bd63a1662ed5b5fa1c4ad764ad6a4359640d7e2128159c9d4719632d5b5fb1c1418fbd67e3d4eb86a9e0a0add74fb2b12b57c050925663bec52c0e230f)))
(br 163
(br 135
(k 6 12 0x569325aafc5fb1cef2ec485ea82b2c2cd76295961968fc15eb03212105929db3f14e2cddb217ac6c3bd31528ef42622294295761ed8e59bd5dafb20a46d66778f5133213bd96eb)
(k 7 14 0x3d4eb9a867424f50ed95a6b275f91f0a9828549c62a0712c4bf3dc152327050ab65207b9faa60af50b182c258efb11e445964d826e52ad7a81ed1e41936ad84c0c95a4e49c8acae3a16a10eb552c5414aed8c82c54aed8ac9c4ae22eb7d821e22a581bbc136bf8e850d7f271332b2571d8484c5f7372427789b5fc9e22f7))
(br 123
(k 5 8 0x435090bf7a94b2905a97e7b938ad84c4414b2b62853a457f1d222eb)
(br 135
(k 6 10 0x294ad9ec768b382aec96895a944dd76b376859cae0b0915a5397e5997623ca714ec52fc5f94ebb2ce0af51de21d294154eeb1055395b31cf62fcb312252a9d762fc52a9c5d94eb38d9d71d)
(k 7 10 0x29dea4266e3b476a22c72945f854c158ef5223098fbec6385358ef58f89b32c4891224a915d888a459622536bf93c0c81a1a14b031d70d9489589b2be3e21e373114e95bac76a532788829d7e26d671b4363aef))))))
(br 73
(br 151
(br 119
(k 7 10 0x4bc350717e5aa2a8388aac4b598a6c32e1a22a96a2d2b83c7411695c1d8a5aa9415b076291541d115abac4c4eb12d4b8ad75bee2215aa5456061221f63a56a5e1a2b51d16a9b15a5fa825acac56bae0eb9)
(br 99
(k 6 11 0x88a242c57f031ea256af8a832deaa944c3c588a929dea284a78e850afc49d09476b64351da5a9d2224448d2d5e424a714f1d4d84daa484ac48490f4cabe5707)
(br 129
(k 6 9 0x14a25d72f715a5a88f5d84da3c5d909959f6975cc1c86a1206d56c24b94b8bb2b44bae62a3d41f50d5d8458bf375255b090fa455092350d0eaad45ae60ebf)
(br 134
(k 6 11 0x45432d2ef70a153856bd45254d58c25164256a07556a3a9b0bf20a5fa18912b50f25eb62fc97a5a2c5f96a84cad721f45f9728b2d42bcb14a8a690ebf45c257707)
(k 7 11 0x212bb83abc3d61e14a2b52e75ae4b57b895abc4ad5eb91454cc634ad5ebb0ad5c97623a56ae54e15af515b0910f4695ab95fa2e0f210a787865c45ee54c8b26c56a3aeb23a1164d9bc7556ae42b536b52ec5c8bb1f6b92d51e57cae0ea9)))))
(br 157
(k 7 12 0x11510f2781afc5fb1c7695247a1a2128f95887435035f845c2432dd68ac354e2c4af1ea57a3ccb07b58942bf112a763c3c868a7090a95daa90fe4051f035a811654c3e4281a9486bad7215253c3d8e4251d10f63cc57ef7127578f743e3a14e91448b51527bc442e63b0115d2a5295c8bf8ec3e620b52e4ad7bc45030a7889da8ec3d4a23b0f08cac4b565c345384195aa75a843ac4b565c45d6ef)
(k 7 10 0x2bd7695a0b07057c1495c760e3ad1d87aa44247aca60e2e5ef0322284a06162bf46c7ab2e1ec70b54964e758b91274ad2d5abacea15a2bcad368f70143c29dd7078e852973030b19894a5cbec4d95e6286f29d730721e04291b0f53c1d8a1f641d4f0f5cbae52ef)))
(br 67
(br 151
(br 93
(br 131
(k 7 12 0xb68907188ad444cb53ec8645974630b55caba4f45ccb51db5831c466649df62232d4743892e261030911689c7692b304b2e53f4a85a94a4b44429c9b25ae5160fd6b14a4b52a5a91d4c92d66099256132d99c8429eb945888ae54e5a84b572818488492d5ca051199c342e62a14a7d4f62225440c544ad361216ab94261b03)
(k 6 7 0x233272e4136930906d589662c45a932b384836a5d7303166226fb48444c354e435031094090976acd7f0f))
(br 135
(k 7 12 0x23c75c1c3ec8b6288b5c8f50b94251707908f52b307116b586a9c7aa1229c8390750a2e1a2e606bf11e4541cd0d36ac4a15fb1c3b61aa987f29c436127accd13153849537ad6d161eaa714223aa15f9093d54e8b9d89ec147694ef58d852830d756aaf75850afc899eaa740df6b3)
(br 142
(k 6 10 0x15215286a9c9b5c858c359663bdc136a75484854eb92fd1605953ad68b3ad67070b94d8b12a4588b4ccd729713626d624f488a6d19548a71029accced50ace1a26cad94e89a2c59bae0eef)
(k 7 12 0x8aae57f0322a1671313359ae61aef3dc465de2cd7efb1663d4b9819152cced6388ac0c8984dacd730d779ee09b5485ca6ccb81bdcbf08aac454ad436ae536ef076aa536c7206759f6292fb3bc5c9f625dd70796877beddab3a39d441c4450753bbd8a40d0d14e86bbd075c9075790911636c0c83a2210753ae61aef5f9030a986bbc44c4d8e91))))
(br 119
(br 118
(k 6 9 0x13f86ac432d6223c8926d52c70ea225312368c90390a950614a44a9e1eb521e81afc4e63614e4b8791343df629606b3)
(k 7 10 0x232fb40c10349d42b39cc345794e598af29cb32ec3c87a945ca1e11940ac4adaba29d029aa861a196af0a793afc5093653ae42664eb380c742a44d89d5fd751613659ac463936a92964a27459a942cc9ba39eea97d8bf224a921e43e7aa528e49e029b5a87ba0c5fa4422637010f79ec3d4f11))
(br 123
(k 6 11 0x8e9db3f21e4fc137133ee7f1143d52c521e106809b6064450f54ad48883d67ea710332c8f9fa6cda089a2e3a87c850352ae44791d4d962c7)
(k 7 12 0x9c922808b304d9b44cacd772781afc5f909264ed5993f27e4451547aa43d67e4fe8e9caccbf7db1c9b90d47876a1b095981dabb47d843d63a76a148ca0a131474da857aaa422c76ace13212b24150276c354e3d509142454ed29d170d0db0311d4085dc85da1eaed50acd7e1da222fb54a3c2756250afcac9093ee8e888485eaa92129976acd8f0f))))
(k 0 0 0x0)))))))))
(br 117
(br 91
(br 119
(br 135
(br 139
(k 7 10 0x6b2569ebdc449024884e943292090d495193689ea448ca863a789cc9e862a347ba5cf12987ba5c4f516a73492d4953d14f0d55c8c21c8f5489f23cf21e2890de3ca3d3a4a4791123c9aca8a7298c2d2e2624766f0b58c78ced16b3)
(br 90
(k 6 8 0x4c69b19143250631cc93958bd928bd0891c6622b4d35d96c444b622534a98a836d34ab2f64a58425cd23ed461b23)
(br 83
(k 6 8 0x494a397b1d17b2309348ca49d92607148a4e522744a5229322e468d04ea1e3a4349327652a111a5288ea255a0b2730d2475234a4b2f14e8378e23996522ab)
(br 146
(k 6 9 0x47912a511da6aa488a469494737a74488cb2cd4a1cccd243032468885394bc53a7914a4e97a13b233dc629670ba586b3dc59c2cde970ee44849aa51e2a444a7566ab0af86a462be160deab4663aa1)
(br 69
(k 7 11 0x1e296cec62a2627567291723b8fa56a528ca2b0b21a14b4d7889ebc4d217256c850d55c8c81a460fb211664ee072918a78c8e7a96878a940f2f1ad8b2ad2c4a98ed044b6869581cc936595a8d15aab9d82458a0e22ca347d5c8f158a4e5211256bc44ed1256aae3a0ada1c85290b39b8f1194aba1c76175d)
(k 6 8 0x29456e3aa89237baa43ca5a7ba5c48d133d93148d111424eca4e611a50ca42f67aa68b27949849ca424d5e3c8812f52f3d476827d))))))
(br 120
(br 133
(k 7 10 0x1d49111e4489d4fd371d1422ccbd569844451548899a3caea2448e7e9b8e94f48ca2c641e68b2128aa694d99a6f152aaaca9a2aebb1d56a2c2867211b154892126f15568a1232b327289272ad8ec5c1434d3367246445c555ab5)
(br 129
(k 6 8 0x15b16644d1c2253e0c32156897c4456c86ba8b0ad90a333314556a4627cad8cad44d99a137114e84ec46c64f8b52867325)
(k 7 10 0x16a9325e1ccb38ba7c4f62a26653ca453c451796a4425ce65a866c64b8c5499c8516267151222ccb62e12e7322c9328b2108b2a91748cb622ad1260c34d9989f2b456cb62e4bd1725a9128a90a5aad888448eab513b48d6a5393914f354b62e9f0a7399260f34591ab63250d2329cadc5c29e7a44845ac55a13b3d4dcce3aff)))
(br 90
(k 7 11 0x9322a86a8448e1a8a896c3481af6229b12d7f925143198590b45cb1868b1284589430b07d50c34cf392828181d68a96a4c504eb038ca2a25a7588cac29a752e73b4be3225652d039da3c81a6e2212d479cca38b91921aa122a8887981a1a9b91a7ca0885c548ba470d50858d4781a3226c73a5cbd2b28a11a29d0e4b9ccae8c689a4cd32d045cfd2d8687354c8e22ad)
(br 85
(k 7 11 0x54c94225ef171728b0a92764a2848d2262f471215491729d420a126c54a2627411124da23237b888943252331785c744752d898449371d85a0622c1bd421d5731729e1a912462470d40c0c32191a330b24648d03afa3b114588b51c1cd22a742c2462691bde2ead)
(br 80
(k 7 11 0x25285a2f152724ce07250ee599467f8b383c744754628e8ea8d033e88ec5c85c0cdf0d22e8e9214a51d23a48c5e0e26653c85fe122a73fd1786cb492a3a4749d2b68a2671d7f899d34a6c552947494a9a5163b2585848d1d1d8694d4cd154344ec96072309d2b68a5287fa721dd5a4fc843393e812730d3e825a738389f95f3985a042189d37aa499c363b19)
(br 75
(k 7 11 0xa50ea8ea750d22a9c87d45d3e4cd1748ae4c514a274c69487d5e8ea435251f5229b2421e4bd3e87524288945163de2ead23a4f90208eaccea8b548751169b2668b916b3589034749f4e94109397a56918589d6168b20e8686185ccc436661cc8eace171756c6456a468681376345830a42ad99cbe0e26c8689b8eccdfe13a6b23a4355b333de2f2d)
(k 6 9 0x3fc26cea56c2c56c5496a2b1109b152a74895b0d0ad9085c93656c8683030ce2a4cd19a99c0e560fa53a2eff41c5286166c0d3e2a4a5505111855b19)))))))
(br 89
(br 135
(br 132
(k 6 9 0x39a74528611fc73448389cd3aab0ad2429d15a61b78ad2943f881484e69da59e41b5620db251357a1c432e42409e449622694e869568409b57297)
(br 83
(k 6 10 0x9d2242253aab0814ea844392523b133f89eca6be2a4559029d142528ab4ed7e42494275565ec744593b29a98226b67f2a45ea2c8c941102378d33f928349135b989539ba762ef1)
(br 69
(k 7 11 0xa513a56aac5494a4e8611e55b61103528a9206ad2069d55964c189d296561fe0625ef51522a57305adaa64746d27e9ba76166f13a1c4b94bac44c452ca67e2f49d222ad90852ca456e7f1d02ca742eab63a52c86822764a4ed0b15a8705e9571d0b3294e9a492a96ba2b73114a53d3f4ec942b4aa3488592cad52cde2ef1)
(br 139
(k 7 10 0x448894f8ad479e427ea14dd0e1bc9fc2d1ea91122ac794785c94a3cd3d3e09a8ecf45cc354f21a8e9e337509fc4087894a79284fe478f11dc39a2492892bc66e7f2288f27a8125a8ea6289256262f1a79c4628892a74f78c9481885a3c7f0d28978cdcde9d162378a11bc7a972b1968368ea388d28f4e83499a5cd2c5e9423353a5c9bcf297)
(k 6 9 0x13a414ff1320a7ad6c89ab7210b93ca5f2b1479bab70315b8ed4c4e8a514a9d3c8892a4b90de9d4b81de8e3fcfe3a25c81a758a0ab3bcfc2962294d4de325)))))
(br 120
(k 7 11 0x50cfc5393a5042a60b259fc74ad24a53a7c4451613aa74fc1c22c7f5294244939113371524ec944e89d4789cc4c5493a19d13379fc2c504458ff3f89bd63a0799986d1e6168f2b61e69240c8b25a451866e27ea5c752d899fd5a09d7ac148ca4b030e253c1d3f17)
(br 130
(br 139
(k 7 10 0x12d379273fa84849ea97050c95ea9d081116755cce4449161e52e2751f2b0bd2a44b8de9d4082a67e1cd3a6f5089d146479164e9bc56c8b3aa5d631d03786f4b86f39a053a1b49d25d621cc5d508971e5729f)
(k 7 11 0xab4e92f0913a27626153139f889ce49f819092129d959bc40962162f513a5ec24b995a3a8b27e25b5f958974ae663d489d14b928258c75164754f071725493a5084b902bd12e4fae44b50d3aac440aba86a842831d112759faa44f9258e89f8193351e569d3789fa04892744ea854f27))
(br 85
(k 6 9 0x4e68296c4c8e95b0927222c9bc255b0307aa9e6f4b8a13fa728e83ca5c458f28f2225093722709309fd5b17)
(k 7 10 0x94c0d2f11d9bc1c548869d45d0be6d5889f2131d4e8694243ca125f56c5c2c62e162449d45c9129f1113c85f308d2ad8481c53a5257a4348ba5f49589d45ca7c2c692ad83cb44be268591d27490cb62e4bc9c93e56c5e062b49693e0973744e3a6f1124392e4f89f13f1d11d4852d89ab4ff1729e0ea1)))))
(br 129
(br 101
(br 135
(k 7 11 0x29a1e67aa533425cce484f24142cc853a7d1722448925d4a11e55549293c5420f2772843c9427d4ec944b85493a774de8e0819ea449d21c5c468774e8a92751e4bad4868da4f53a22ea511a9d219434dc959414ad3d97e0cae12246a74fe8b)
(k 7 12 0x6124627c4fa760a7d13a2ee7eb509d3a87546925508a94cc27b114893e8b13e136912a57725788959d41b5364baed6a2a49d06d4d9425492b4e9d44d952bb24a276129f82cbc82866c64918a9274b195c14f14589d8490d0889d4af2b11e465234daed6aff07b27a5acfe8e0a116e8f3d08b2767b05036a94cdadc653f17))
(br 131
(k 7 11 0x4cc56a1e8b21e5ac548ac249985cd061e22c56ccde22768f2be5f09f4d9c45497b135ac442c49b2e44fa86821621c491629730f458398a5459270f2ec2f8e29f1764fa6c8793ea15aca448823e52f14653e1e28c9cc485e28ca2d5b17)
(br 77
(k 7 10 0x8289d899bd414941d4ad4e85744cbb16d0b48e7eb50975d925859257884ba96714956a15ab555850c944697b090bd848bb24e4b050e215d3697b1192ad6562d43a9762f463828bb789bc4e96a5eaae272f24e4263213382a2c4b89d2f60b0922238ad656ff)
(br 71
(br 137
(k 5 9 0xf24e9766f084a4cbb9b8bb37845ab5572f04cd573556c5c13b41828a09e4a0a744ea2e530f)
(k 7 11 0x9d9296b0f2124256aad16a43d52ab1623c48ba1a66aad224ec3c9567f1197f8f12d676244a92962f5b036d362e92894a747d1b6bb0b878b10f17fc64318f19d957211e216b5b1fcc71756a2c4cd5a588829bd52849531b4388da2aaa56abb0bb1e449a760a5043c9164dc715acee1e24a84879275095aa4c212935aaee5e2ed3322cac836d6e322c61a2a48b2aaae9b5351c622b509d82c25ff2b))
(k 6 8 0x1051730f16a414b94597624aa1142b549cbc5c8792d44696b0949bfc1fe2e2846f15aab9790515d4349d50ca61e1425ad7c51956245424d5372ad5b170f1568af93a93508ad55cbcbf13)))))
(br 94
(br 83
(k 7 11 0x8145c8b8bb9fc4d331024fd13230ad84909435fe2473727e0a2463fd0c94a0b1306184a2c334a689ab69387a3489a0a4743fab5ee0fe8d0e29d24a8e91d828732ee128987aac7f87fa1c839fe895d91741c1f68b234f829a0e55a348b24c92909a0a6250d5b88a261eb511d8b89f8381a63a9d2041fd5a8d7f822ce2a90ab22ce22a691cf4d29d20453d0794a0a24c668d3239ea361ef1)
(br 77
(k 7 11 0x4450d44c4be27092228484865f33838bb22dfe44450d2b97c245cbfe469722613a57c4deeab212495133fd079887520ebb88911222ff05dd2e230738ad4899139388b13e2d46d5da262212b37a74848debb40839a4f2b07348d6a9f38c14858712d5fe2d60e2ec8b2d626f1)
(k 6 8 0x1168d2d44991a5ac244e94628c935cc145192b43cf14e855a4c4155255a357221e8d08d84916ab3c55b1312625d0f3c53a22c9325c49a7d72030a4cbf0943c45bc55b07)))
(br 84
(br 83
(k 7 10 0x46c8e1af5246f71217896a4fe3b0708d9087b9131cd3aa18e89fa1a5121a7f91c3c15af10f19ec3e4243d23868a5a863a0e69d11a8b19a51cfe32ff21e2450f1ee1cd3b1d5090d0e71941c87bdd6a244274e70f0d644cf64cd3139ab489c75e3171234f90f2a91621e8b21f5123a8f44e2e4cd4321f1311a8b06f2e89190cdabb28e7f05)
(br 101
(k 6 9 0xe62a9228b2473f22629b258791943e2ef510f475e248ca18b93f19a8b27b1112645c356aff25643437c844965f2b45e1ef716a458b527499abc2c9628b958b928f132562bc8f8ecce2f05)
(br 71
(k 7 11 0x10716af721e7f9217b91943e0e7321687a5615136cdc829ef2b5aa4c45e0a23b178588bad48ea2dfe0f1459175aab4bb838f716aff11a3693a173412e87322d230595ccc87857cc237c754223a8b7890d2b50f57d6a284b523af18b8bb2bc8d21e9d27e27e4b509172173f37c7422f0b9ca930d8291d10520b3342e3b1708b8ec3c8ebdd5713)
(k 7 10 0x43c2e5165abfc57a7e1168d5cc1422d5643c45d41829dd1a3d49fc15170de0df2587a747b9224161f0d0f743e4a3dcde2bc3a9226f8bc754224687a2c7ac5c8ba8487a2ef12d55b1310f4592e227210e689c5de246531227115a856915435233328ab511d898e7175088891145c3c2e9175051a2828d45c157307))))
(br 79
(br 131
(k 6 9 0x25ca123278d4c5096a43d72424a7252b5868b9284a79085cc3c4b95b879ac47bdc49d6a78890ca61ea7a99cc17253c3e524ee5a2d64e14ea121eb990825c795cd05092d65693)
(br 101
(k 6 10 0x414f10909f4ee50c3c8285ccacf120a8d285fe11ab928492ae70d0fa84cae1e930a0a4286c3dea4bd0d828f123a86a0a7d119434a282a9dfe2ec4361e7917287a5e121ac5090c66c662f23)
(br 83
(k 6 9 0x16a78c9c9490dadc3c788b53c6331750c2d6322d64e4a5211294161b5b87a4c4861e4345ac5e124342869a5145dfe43c399358cc5de222c73464469421f56b0d8291926ca111986ad45ac168723)
(k 7 9 0xe649a84918508f2938783e9cc49cdea307d3ca4e0ab9086bdd6a3fcf72125d897ae5ef0f399254242864ab549a3c285052d68620b43286b5939191ee1c5feb510922cb57fc165607d7f85ca2e0b4f0b946c252506d4d50d9290da4ad6469b))))
(br 134
(br 69
(k 6 9 0x8f0979589cc1447aad2229cab25e1eb913625e1e1cc9733622b5095893879f56a26c3aa3d2eb1091ae6220a30f085c4d1eab48962ad)
(k 7 12 0x2bd365392d4244652d99a3d2eb1256257234b9271464bc5c519274dcfc1bd365195e4bcac578de4bce60a25ca787ae445d96538a34953312e51c5cea4951729e1ea103c87d48c145783fd0f49a454e8d2ad722448b94e8d2ad5a4dcff48c91a570520e87ca43f8af87c942be5683851d473f28e9ca967f2be271705548a9d4211aa726ca39767fa0f11073878a77f89383a856a77))
(br 139
(br 64
(k 7 9 0x28c508910c72b99a3c17291998e7071464e8a3172672451a2949d23de225b390df1d1467550c4c4e89d3989d5191343c89946914687f1cc8ea8d42a72567b8917a9094b8ff508a123a9d828613361ecb)
(br 86
(k 6 9 0x12314925ab94b96a4249998e6e8f1193c4e646447ac66707139454b52ac4894af1918e6a71115a83b9fc328c29c99a8f558592c5e313)
(k 7 12 0x414ab9c9e31312e48c1c529052ae2625e0eb907507b98e56b52ac7ba6f0fa982c63a292f148cdc274b1828595acae66272b50b09b54f2734948bc48e99aab89a3c244849ee9cad50f5290f3353a213334bb2c559e216a78bfc44d23059c84e91348aae3a2d48a88d242ab11af1a7c8e1ea7)))
(k 7 10 0x3dd071ee7f8ff19723958ab3c63aa519a1fe714b8ff78a743fcce3a8ff4b956b914e29c53aad7244c8f29a1e4fa46ae4cb115469e2a7528ab25c23c43956a72c839d544794e65d355d38bc53b0f0755588f44ca725c1f54e8d14e3de26ab309091fe23e1e83ae48a90f78c4cf2ad)))))))))
(br 93
(br 127
(br 79
(k 7 11 0xfb27a44b2c91a9c23c4cb2ca7788a75a85ec45f735099659074ba0a29d6a7dc9c538cb29de27d888a1a8f29d6aa915206d54d6c715a90908796bed2a65882c8d4f1912b37881a469929de22f48cd4d237d8959194364f5324f0317253c8d6a9b)
(br 94
(k 7 12 0x2b4a30ad13251a068378c7c9b1e25ac1c848a9a7e9b88bec4d90f4cd06af0fa4ad07849f6424fb49c83c2d5a3ec26642242999692118612ad20e41abd8a254b116b512bc445f65acb48f9537d92195a0f094da5c41a4621c299bea620c4ed0707040c8df65aa8e7ea7)
(br 84
(k 7 11 0x11941c4de0a7d8a6cac38c356a21f0d4cd447d8711ed6a5349bc14de1073741d333f06f7893f20b33265062064de1a9fa3c9f9038fa0c86a6d6a22228c838ccfdf68704650e3d90d37d46a604cb2cde3dc8c37a8c91aa29d8aa839fa9c9589929de2257331199fa9d06af)
(k 7 10 0x15eb920ab126428d1e1f45cc25369712782a32a70f124f055893226c8cb2d0e13679137094b84fe4eb5137569362949923e8cad59687132264f29736c0c879e27d8b182885bc4fb4c9052573321e9957883a3f3311918c9b88a0cfb4394e21c41e12630a78290e31c3451a46424f614afb21b0931cac3e90584c0d2e95))))
(br 131
(br 133
(k 5 7 0xaf25e1a7d11e2330d578bd24f0d4cc142f4fa15f214cbc41119facc88c351eb5)
(br 79
(k 7 10 0x2545490397beca7129878b9a09432ce12136f143d324b44dca4a1966446072f7d9e42f46184884cbe0612981bed722e4388bd97c249959a5c81a5216681927114d85cc455204251f032ce22712a67624cb911e5caa44260627aae97b11599c65eb5)
(k 7 10 0xb3206c513382a563155159abc95886a65092d56643cf1152b5818c521319579032cc40c88c363283152152a759c142656681bc4464715991108388cfd52b543cec4b95212e635e84ca5ca4beca4ad56624288bc42562284bec54ad6062bc5495e40df665099598b32f55e7929226e0654552b515a628c55e84c9c4b959a5d272f)))
(br 135
(br 83
(k 6 9 0x8ca7e831095aacc2a6a61fc5ac65669f119868891c41dd2ac55eaac1ed09a19430f13d4f6a99f8f104fd0cfe62c2642242ab27c7149ca912238d461b23)
(br 79
(k 7 11 0x48c48d2f47e4a8485461a81c8c54cad7277147a192b464b997bec9387dc9ca94983cc9e068f0b58c85a93b3cc9d1e26509038d1e124c9e4b5a19093ec38ad43ee5a5791984a5c1c56a5c9de5eb3147378711237aa06494fb23c9c50ca1c0e5e919dcf225a84a4c4cacc38c0d2ecb)
(k 7 11 0x62af47da5eb3256868fb5e899233413ec5e865d344c9f6ad36d46063ec97a4c92c2d667921691a5648e1a42c56b157a15317a9362cbc50e430b59c244995685a562164386f8283b975572515a65a65524ec54c161a24c42d2a77088c24486870b4aa0d7a1bc990de2652e9324a435320f34323256cbd0d84a1d66af)))
(k 6 10 0x424b517a2d5198690d13528b3f7da12bd37c8c315194a888bec62c257aab2120cefb13709436469f10b8c90d0955ec255642de2af))))
(br 101
(br 79
(br 87
(k 5 8 0x1098ca0a12a3ea8c8378bfc978a39dd061df4759c3c77a1e2a60a56ca32b651d4c4eace3317)
(br 89
(k 7 8 0x29c31c9c4852e29e771924a538934ed727f20a7da6a223052625cbece2214a11029d142cd11d8489d7da9633170a1336328193b233178789d0f23fcb44ea241e4814e8445127952cf4509174e89d52c65f6ef)
(br 92
(k 7 11 0x24e86a13233ec1de8654a4f0521a11703436467dbbc2a656426424261a77845a34a92127ac8492a130d3bd2624248d2ef524a849dd063ec8b81c3c2a60a7d8a94188d2a49718c8319a4ba56463ed05518771523891b3d19a46bd60717)
(k 7 11 0x25a7a92d29633172562a61e28ca91f62f050ef3ea8e48d4e14f2324f032dbc44b51d4ae0a2a61e7789d1194ebfd0e4143ed03a0a5a82cf454bd44293a42646438852746d52c662e8311b9391d435de45ca74750d8c849e06869f4fe21a21e32ff3bc8cc5d16a1))))
(br 127
(br 87
(k 7 10 0x3c4509226b3dc8e9224ac5aa130d87d0c95846cac37ad6ba2d491a5819d02464dea12328d21ab59c84391d9bbbde2a31ee2a4a2287371dc5abdcc682847d6aef4388d4641851a4158a8c9477788d1ec6f54dce2e83)
(br 83
(k 5 7 0x87a3b1925a465430d20a27f1d78aa48b91d54b148790f868869cd52b5)
(br 90
(k 7 12 0xa3a6c2aa758ca1a88a4c1271977a1a0db030daef1370d3a88ca3f031124652d228da4b61aef41a1c8c80da937786d8191754c6424d4222d630d9c815c6324e3249e22ef11f93c0c3dd06a92b62a63e20dee49c3656098bdd063dd0d49aa49394d8cc0e1e8f)
(k 7 13 0x7f1e28289f9ee6f87a3c21aa1142434ea41a8c9b3f90d3ec9392795c144ad522a5264f6070f47ae423aa123af13edde4651f1de548ef2a6e651919818a93bd27371f7270a987bdc549468184ac64ef21a8e93aa941c5d1e28c51c648cc3478a33030838c9191364c9171d789197dbbd0eb1))))
(br 139
(br 87
(k 6 8 0x8d31486a22ef23a7ba8495a1228f0d77ad440a3a4cd1d7a89d25c4bc761319115468c52367231440aa63a2726b102888df331024a98a54d1d07050efa38c52a4de31482aa45295b4098d670f)
(k 7 10 0x2d47da1e2973543d6a8f0fb2857223283588b890d29632835a850ac49c90eb516af7058d1d0efb518b53ec52c3c4654207593d1df68759bbc3edee244549df0f152779ed722067b9dc8b27287bbc7baa56a21eef23a8759a5c1bcfb8c91a102fb4158a11a11a969bdf6c5488972863a3145291b5488562ace1ea7))
(k 7 12 0x21aaf3dc1668ca84b5869f6ef0b38684354eb3a38fb2848690d88ae4b57b92916b0d4442663a2c4b394c3c464b5869f6264fb2d4598a110d4f4fa65589fe1f3b77a4c409522ce42484b12d44ae1ea97b88cbedde1f63ed665abbd0f2f2060e30d5a9524343d4de1326f9083bad61b0f53828df6b92068692751df6b11f64350f5c851d1ca3a1e86a4d6a7704a917295c90d43c87a1a935aa5ddf23))))
(br 89
(br 119
(br 133
(k 7 11 0x117495470bd30a0c44c74ad11d2b50e20c83c74de5ca848da2a51d3992a22b51264a52e0c2832d4569179ca3aa143c6445cb56697a2f421d6acd4191514a6693321569170ad438979989ba1c6f15a978bb363af10a521eba475325a8a69539cc751928f318b86699423e6288a2449c664b0f)
(br 139
(k 7 12 0x28f1d4641bc8723a89a3cc44481e5134766c94559115aa1e1d44f65a9f27b0f5c8225192b50e4b5194fa859b0d0fe3c50628e52a228756898bc4888509fe8f2d4f851c6f9ba863b071154b50e4552d418f125a812e4508284f1969fd02cd9c88f1025353d529fc4b8fe47aac23647cf5195391b3f9bc9e8894f57a4653d51d9a878791127a44cc43fae53e13543c65154455afb)
(br 85
(k 6 9 0x11b1534ed475392525c274895ea9e3a88c3c2773751e5205e9e6829f2b65f030ba4e91b5ea5e2542150e2148d9cd4e4baf622fb)
(br 79
(k 7 11 0x2232d2325ac6c4bd6b0312e8c866ca5e212f25f47388f21c6621e573115ac1c214791fe9e8c82854f3b0fe4ca83478383cd1c928892854ecd8e92529c5ead6230f2364ed1b88820667a392f114665efb)
(k 7 11 0xb540c14f1d509e25ac1c162448c3474c8a15396b0f3ec4cd2e2b56a2d6064e488ab5f72f2062b51d839f621a9929cfb13253c745ac461e40c49652112a7abc3c4b45e99e22fb142445e25ac1e8e2d42b52e5ac1c9c91156bee5e93)))))
(br 131
(br 79
(k 6 9 0xfe53c3d052d45ac9c789f65aa6c78a325a8f1276a153b3425cb5388b54d8a10de4ed4f0f4142534d3691796becfeb9)
(k 7 11 0x20c56a3a8f26e41abc3f909a38a12d54f0f0b5668c55e84ba65098e884a5cb5222fb568849f67f084a5d8b4787cbc4d9522430f3c487c7495c158a4345aa3c5a9e2af9d86f206909e4908e2972f4968975eae65e9315a2566f098c55f6cd5491d8c88f25c789f651d2e87097958978e9bd8b1716a4bd2110d8b96aafa391911e2655ef12d55a2648cc5e3b0b))
(br 135
(br 79
(k 6 9 0x14720aa712a336b627442ad4499e43cae4e3272067d8638ba764ed4745e360f592a13670dafb978a3c24a7a19fc929115a8952949ec462e3c54f19)
(br 83
(k 7 12 0xa9284b52325096a19ca910a3c642c5a3a4ca3947829214fe222874757cfe4463210a52ca51d4ec8ed7c4288ea167e90d1d8aab119232204a562d6cce13d2248ec66b67de0d1e8d88f2a419d024f50a47b1447c66a608f8cb3441b150e12a2551e1649552c644e90a1e29d0f5a09e285a38f152b155717)
(br 87
(k 6 8 0x78a948c95225433a0478a958a6f08ba0478a942562e84d1d8a8715224af14258a9312aa39263c54a26e8cc5d25409720ee56a1c9895aa7a4d7b0b)
(k 7 11 0xfb42488a132140c3f93d888a9212c5a39472a4a3b147f3782058a7f31c5c12140e6e6f444fe109a19fca91e281a2e3d64245c476872184b168eab13718ab91c6a61254c53237a12c555e8e3ec2faf4424bec505d62ae65e9326245e6e496a226f17494f22b72f1733717b434592124294a635d2d44766e98c5ca8a6290a22314df254e892a62bd25e55511a1c86130b))))
(k 7 11 0x152628bd14244aacfe07f314d2205730508529481628ab66bee721e23160a6f0fe8c90562aae3a10ec5464b53d4628819c825d8a812863a102549bc8741c144ad3a2955a256c523b0b5ebc55e414fb2563d5565a9e27dcd48282166b317d92d41495bed727121228e66bd65a24b03788b98282ecb42374796bd5f67f21a81c653f17))))
(br 94
(br 120
(k 7 12 0x29c9b256a1a0c6284a8ef174191d23aef4d91756c2c12a9ba8cee263173141e62ead778b54d8ad4754e23a85cdc47d1b9ca9c88ad45aca32b66e4ee3e4744c52a56cedde95c5d06ff12607d49a6d3e4851114b88c4c88a4d5a4ec5396aff16b0b16a4fc5d070720e24d8a2267b2260fb1d77a4d5a3fd0b1262b68f412d49ba571741841bfc20f2977a4d4f0f)
(br 135
(k 7 11 0xff1ecab12a3bd5a6309555c4c3160e272952e4ad7795323a94bbd4e930ff42cee83a2e3fd4e12ab107a819c8ad15651d3e29dff430a77fb144f926ef0ee56c2cc21fec51433b95b0b4b94149495c5c9da2e7fa9d5283)
(k 7 11 0x1170ef88bdc97a3e8bc2424e5e8bc1c458c629d26424a722d06ff1470ef4b185174193626dee26c9510d41c5ddeab0ef2770720f170c238bfd064bc13f4b38c4492a230b020e967188bfd36b511d53a262042eaac6f23a42e73134ad062362c63a83139418a78ecdc25d364ed072b7f8a094e4dc7449a7c23a4ae22ffa18a750533292a0c5d524752985a0e0f05)))
(br 98
(br 119
(k 6 9 0x3fc8b84950e838588d25d1d11692c2d270f216494585071787aac49845aac1f48d2ca4e1e0ba8341e2e10e3ba0e56a2c98a724c62a20e6b17858a745dfef1)
(br 139
(k 7 10 0x1ef2b20a78c1c7b854ab5398c92b2460a475573301be929ca460a244a912256a2de255c4c4695a488ad78882a568d2ad2aa30e2234c2235e2414f14a87ac648ca2695c144ebc50242c256899bd224ac9546503059c8559032d06395c3dee83)
(k 6 9 0x2ac8e95a85c1c858a555829d1a56bc5270f0ff418630c241a1c78a4c94aae1e20ef104b98e1282bfe569520e7f8859fe832569387883a4d0b14eff7886f20c1bd272b8291d11d90c3d56a9)))
(br 85
(k 6 10 0x11b211134861e445137baa48496a20c7726c96c450b7ba1f0d0a926a8d0ee5d418548a5bd4ba46a0e3e4d4a92728d89c5c87a161e56a444a344e2eef)
(br 130
(k 6 7 0x2344688d4da7c9592b46aa4a393e4a61615293878a1c444696a446672b7fc344dcf541899a265d2264e5068d54889a44436929ca0e1717)
(k 7 14 0x1437b9de4a60e9f42c9d899c350931bfc44cf651847cf541ec66341c5c0f54351541a34a93be2e43486a2e838584b62f0d7f8ff107174fa8428452e228d24e1a42cff22a88a4dde4d51725643536f71064dbfc49c1c52e22ef4fad489854ced29256ff42c1be6e95c5d061164f92986a568d42c46aa48589794bbd270f)))))))))
(br 101
(br 127
(br 82
(br 90
(k 7 11 0xf74e48cc3d010bb9e8591451a4ad4b44d234d8838c83eaec1f4655d9a4a994d33646574cd3b626595bc8490906879192428caed0e2be1de9b211170f2124ae2290a0c4849bc4516bb5bc0c8da4e1da49e9b212c903207111034ac8250c850619a2bd219ec6c24ce65195f2780bbc5889329a27a51338f74193d87a3c47906b790823e1e5d88941cf622a9)
(br 125
(k 5 8 0x12707931aec4faa44054629c7aa7e360b122d069f29e1f170872329f40636ef)
(br 135
(br 139
(k 7 12 0x58a7c8c952af152b70a93d895234a10d67ba0c8c92a773188d5393d234c508b8caa41dd5e634f89e9e457835a2cf754a0c56cd6534f57b94e735bd0c3167aa6848b154e07920c8b90cf43c82dc0509409522a5174d5bc8c908b18c9194f8f51162052121cf56f03)
(k 6 11 0x22c992ba0c741222a99e88d16f010b745c669b2b091add16474a0cf4c60a11e4a74f85545cf676116af2dc2dd1684a0c4f94e9324e22d6e53c8e9a2bd33211164c94d4f8bb090d767aa6a2d6f03))
(k 7 11 0x14e45d035bc845396f0111757881adc7694eaf33903314af4f8bb2bc43c6d030af2ee6e1773f5ba2c668cd958cd908cd06d5bd360709066d1cbb176b790bb451895a3b094e55e2c49cade071741c6415e9f3be3a22cb71069fabe4227c8b2dc4a91741846d4d434fabe32a1))))
(br 145
(br 99
(br 93
(k 6 11 0xa7232950489bd3e5194ec52a457cea20cbf9da0ab11219e8fb3c432a444857e225e23c4e2cd9a80793ea7cc629c551c4f6bf93865548829f58a103485094b4c649d2d36836cc4bebf25a8ebc53699)
(br 84
(k 5 8 0x14f0d0a153c744c850a7ca38b9f62244fa3b1953b348e94e9b)
(k 7 14 0x87a3448a0287bc419b0943498c7493c05212023351d43d013690a1dc389bd22a74c88117c4c8914693e07d1ec9ccd31a9d3a18c31a9c468dea30794ca6c6694e8b23a8ca4d42bf1224253645d092353a0a32123a90d04245071750adc5f9e2276724f61e2fc4ca9e3a28c8e90986a650651449e7b0510f9ec344f64e265df1d3e877afc8ebc522b1)))
(br 91
(k 7 11 0x1225aaa42850553a129f078a7c5caa4fe334b527280a3af153a2c8e87d25b09334a99582759a3ea7c4e9528b908b112266952a7116b58684e90c1f53a29d225b13a539528b8bc3c2429d119434ea41a6d6a087214e62e55466a7c5f92295891aaa7613030a74888b27d62548a706d81a1a9b2a56abb)
(br 83
(k 7 10 0x10d2a48098c4158a9f11d5490511ac54f882a7d1723aa933c6c202b590a2e2841ee02b59fa2c8b95217f0d4890d2a63a2d51716b0d80a8c2be54ad4264b6c59082358a5b11a54a2e2e116b52fe1b0f12a4c8b52661a08931aa6534999f9bcb55489941462952829354cbc449d354cafd3ebb)
(br 95
(k 7 10 0x93875416369f0674d89d2448299d3f032ae2b69f8b8adc5e1e2c4a113a5098c9ba2e9f81a2c8184fd5c48c0cce4650b3bc8c9de26617033b91b11a8cd5c8cc0e2e1dc1324e9de16811de932de3ed093b5269f93a8c26e06459354642047d5c9620fa1f48e634cc9d3ebb)
(k 7 11 0x2c480ad4ff270b1202b593a6c534ce2e478ac449ad4eea31327da2e424fb20620cf13ba653b137050a9418fa48c5d621dd3726a9b8fb4264f3b26e51877878793b4fb4264f4d18a54a0693c1449d034890354846b34778cd40d1a6d45947175c818a7d335e33720a28290bd49b4cc9d769f)))))
(br 68
(br 84
(k 7 10 0xbb19ac7066a0d6e8b0f19f889c3c57d4d8ea8489bc58ea713e2061cd4f0f14e142cd4fc658e1cca11ee1b606835bc5c4fd3e27c53cfd761eaa2a7a4d47b66c644e91b3114641a2e27e632d63bec29a93369113c53146887a7ea6d059ab5)
(br 90
(k 6 9 0x80a6453adc2dd16534da84866dc5351366d8c89d88c0c1cc8324c5b90e3ac0c19d2643a8e3224c7527e838882648739935519272746e02ef)
(br 91
(k 6 8 0x29c638834fb1440e1e0e681c5d1a3dc409de7323222e0a45d094669b035fa74779173b60647441c5d8ea1)
(k 7 12 0x738b846a741b53e996380c6ef2353e31cef40ca0a3280c5d029d1e226c5540a6a3bd3598a654602ac9e3a8cb1cef40c28c738b866c0477a2f1d4658e81a0440c9f8ca021ce3b3550afc49c78b14668995f8c57dcd53e21c24f054c98a9f818a71f651b144749ac252d5f89ac252d7d9134b51d78a658ebb))))
(br 61
(br 166
(br 129
(k 5 9 0xc70f148919414f14e88ca0b17549173b542b713254aec3b9214e8cd5494220d36b5)
(br 161
(k 6 9 0x15319969e2af1f65fa5a78b1c4356a16b0d5fbdc4f91a788af5096a45cef31c5a9330d5f9f72708487957c9d318b8af2628cade5649e1a2dc4653a4cabc8caa58f0f)
(br 169
(k 6 9 0x14e5b96a5fc9c2d97e47e960bf93cace642d1f45d06af086cad6a116995fbdc7897e3c56e4ad5e46552c720a2e493a657e14ea97885caa56abb)
(k 7 13 0x8bd2c2dc4a9528390a162de56bb0274a941c645d9065fc867617f213c656c705795317232c79d8af2dcc742cbb9593b4348cb1c5acad270f12108b57952638a95ac661e16e4fc850d31d7e21a9ec8463a0b1f18f194190d2a6167d8f710f7babcc715250adc50afc2dcb5878bb3dcc75fa4c5b8b52a5ee264ed63a0e5763))))
(br 152
(k 7 12 0xb54789990c3cc716abb0a95d8a90b654c5e1e3b47545c99132bb119a58995dced8e8318e57854b1c54aed062bc7b8bb63ac46395e45845c8576995f92b265171ee5daa56a18e9942c63cede2152c77dd4c5a9f631d17878f722e2a49963c3d0629c9515e832682bd1a5a97f273dc2bcb58b8a963c3cc620218eaf87a3454ad421d175798e7ba0e7f431173ba568c8b12ed2a2bc5aaecf743d5313)
(k 7 11 0xb53c4859771918efb23229de24ad6a31df60eeaf2dc96a9e1f4313e5b93b21c2a632a1c5d5e2a43c5625490d8e2a454adc33552b57b88ca54a9265768316e2a54e2c4b711d78aa44c952b57b82661f0d046c3d4e8baa55e1fc5496ef723a4761e2d602a745829d52f1152b55dc4c938b716f0f3c65624eb516a136b5afadc5aa1c20c9f9ac5e3303)))
(br 152
(br 54
(br 137
(k 5 6 0xc72a45396e1331d54bc431d6e57895cb5528d2029597621ede4b552b5)
(br 161
(k 7 10 0x8d8b727e1e8316a7897eef2325f90f4690f475e2c705bc3e2e2fd8e0b7638b727e2f0f41dac5b81c61eaf232a74688cabcb92a5063bd2b5a8ef27c43d32c75f98c5b887abc80a1ea74689b5a8c70ee63a7c54adc63a1c476327bc5d073f)
(br 169
(k 7 13 0x2ec31d4e2a45390e63a65765bbc45c89f57a3442d365388f95a025dad45c8939e2714e8c73dc90aed32bf0bb2dde22edf61d5012ed6a1ee77a7463ac57e730bb788a94688b2ec8db1d7e1df1b2ed6a9314b5785baa5762328ba3f2d4258e2d4a97b831eaaed474548edaa8c75dcb63683)
(k 6 8 0x2c42de2e5aaa414754c3d5e9f0ea8b9354b4ed8d88cc5c58c24ed9db1c3ed52588b12a45498ebb41887adca94688cac57e256a93bd6a93))))
(k 7 12 0x2332b3dc27e7695c3c2ed3e779531b09d588755491a4ad3b788a91531b09377cad6a2d49d2428d0fa498c69942c63cec232c79d8f7959178de0d7e49d1742c63cec8b9174ed8e2eca98de0df6a316a21e635f88dad449d46bf7785cbec1332751afc45c3d3e2dc8cac42c499b589931afd8e0c77da1e8d21eb5236878b53ec87a33179fa0d534315f45c995a8f12358e11d4cbc4b52355313))
(br 65
(k 6 10 0x11d4852d25681d0442d5e42d625bc24a1c5c8e8b12a682f1030a549d5791d15f175491722f1d13e40d370958c644f9195889ac652d54bec548750eab721d36b5)
(k 7 12 0x2167b94e5d84ca329baeca77888c99d012ed6a31c8ca9c29e32bb7d846abc78adc19b1946a9c53936b5a198c4c866abca72a45796e18d4f0f468bb12d63a9c5391ea97d8b12dc53b1c96831a9c4da663aa97889926c95a0221cb75da2c4daa56b1309f2de1e2ecb77881f516b721c425328f10d3a9195da6d6b03)))))))
(br 119
(br 142
(br 133
(br 120
(k 6 9 0xaf146b10875984da44a92756e2fcb716e9b1468758ccc26cee1b50e1fc9fa62f725c7ba8d7e599351668111525cb33292d5e99)
(br 140
(k 5 6 0xa159a1c5493a9714225d0230abc508a91cc975284192ea92855f0f)
(br 135
(k 7 11 0x10a971dc12288902534b89714aab3b8f4085529dd562ac2069eb927eb32bd2e511625487352891578a5244af5593f1029093f1be234f0fa50e2e55932af4b994589554e8af4cafc5b96618cb35787324c57ace9e2dd1218d7ea1)
(k 6 9 0x11b14a43bdc328ee29506af08753e7e8d9ee1f48322a599955ea12662ae361da559333f4bc8c28c99146ed9f8b928caf9984c94657cdd178d8512bc488cd3789776d55eebf))))
(br 128
(k 7 11 0x494998d825d429313ab799855a1493a365353f2bb5b99a844386d57a6682bf0c7132bf2dcab25e7e09b55b1e36142c7142b7132979989993c8c4cd6e2dc998c721d3b45afcb30faaf508692047d166137235ba2d3a21ca31ee8daacb30b39dabd32f1)
(k 7 12 0x2fc27e46b118eab2462475b458aa9d53b27666b709d5996ecd0b7a18a19ecb39dabc184ed5597e1daab8d91710617f31295273b13b4984e952509ec4193a50a249710632942a55bcce1ef712e2366695eb3508b32ac8ba6697166a18789dc3d274cc50d33589433f09116ea199a5d7e2a4579daa105ba5c57acd43338c8ed066b1d33632430f46c908a176c9c90cce470d)))
(br 102
(br 133
(br 87
(k 6 9 0x4d50eb53b49905fa1d0737046ad6562dc4396e52ad430942ed41c645a932f10958b8812dcfa242a55a8164fa5aa2e8d8a8b72941de9a8192852cac7718d330f)
(br 91
(k 6 9 0x5aa9478a745fa325a9e29b27e2244c69a94a0d4a4953b0f24a879e2f70835a8b3768549d478a4445d0301999254a4f17b92945d250e60a273a7836ad47db1d361e97)
(k 7 12 0xa126c7da8c8aa0287a5c3b9363dc4554d4c61e7b9dd2646cf7101819ee9b13544a8d0e19c5190f3f3dd2eb50758181be9e9d99e1e0a133c6c40543031f62863278a8d0e2660ea879fce5011270f4bacc20ca39317ba6c4990e975a8931ee635088ac6c3bcfc9318d46bf)))
(br 139
(k 7 10 0x2462d4972fd2393c3451850afc43a8cb39cbec5796e2dcaf31a6691810e7699a3c50a7caf25d670f1464b94a598a5a585792f33102a35f8234c6af0a54792e27aa6a055f3313a2d51e4b8a125d12b3878b52943790e8da4ea324a98887a3693a967ab37d83c93a14e369f0bf4fa668b29e93a8c93a5e4701)
(br 145
(k 7 12 0x10f142a326c43d26b507b8186f87875455012d64eb314781a1e40d0f929da27a459da50c0ca0c3d729f0678794627c4fc0e6e10d3b4ce9f93afc2a4ea8a84cd8e1a16a758087d29e53d666f26449ad61e97091404de40480a4d4220686a1e40d0f4053a7b12587a029359892932831066f126379330d115464defb54b1c1364bcccc7808a68ea94d3d3b8789f0b541d8cac8b9a089d92883404755aa6e06b7)
(k 6 10 0x99c343c56f0313b598b34f8a527499a456f0f05a9673b455f62fc5fade06ed0b37d84fc845fc56060b75fa445992e9f868fb13e455425bafc5988ac0d364b94a40ca525d6e1ef1b49ad6032f))))
(br 92
(br 128
(k 7 11 0x45c1575d888872ce2e22e8687725caf46aae96b52364560610e97998b5889338589712f3328e2ebf059cee7a25d33858972ac9e8972be9b330812167ab38bc3c43a2a49c4c62e9ac551a1279ac5eba1ef17a6bec49e068a89da2e8111740c867a28c8b8b78aa2c468fa45cda97a687f49e1b23)
(br 134
(k 6 8 0x4bd23126b509327d7e2449f91bb4918919667b8789f21d7f17087adc9f918b55983396f234d90f2673f0ed3fc8d7f3b)
(br 136
(k 7 9 0xed12d9889748bdc27b23468bf3e825d3ebf24695aadda5ac0c81a2a9689719428d0e4bd3cbf4888ba772d1528a97f1b12f4d69f034fbec2db315651aae8a7d7c5aaac52ced179e84f8989cd5612f4f8b8a91ccb39dbee5b0f)
(k 7 11 0xf71472723691c0c91a1612e2ac6f24d6b0b27b1787c8453e6e948a3a9f3776855825e92aba7bb6465344bbb49894d3b69e57a8e95cde1616aa78af24c97a6c2c1cd3157c5e1e45c2348b9b66232d8440cfe51d0b45e722ac970da1b5da874890b45e1e4b47925a2451a534fd3c22e9f2ad2245d3528f495087f22d6212f0b1471798afdf715))))
(br 87
(br 133
(k 7 10 0x16a76a0c87919999ec87899bb632a51e2878b50a129506ed8cacc1664ba756a0c7153c4fa22b3776d142449522a8d308f111b0f4c8970ee8d162bf132f13e86d0e22c4ce418b72ca741c4da4544549b353b9152ca344383bc3d6e294c67d5a855506bf12a0c28d2749541c65db31)
(k 7 10 0x1335bc3c4ccb39dc3417e3d9673b86bb4a990f4ad6e09d23662b53b55616e8310f7bcc41ccb57ba1ea52ce77110bf809434ce1e041cf6430f05acf4aba5c054a27d3940440a2252c3d661224653f0d10e5297f010c61ed661225854d40c36670f9383d873528c699c3c4c85987c066317))
(br 82
(br 147
(k 5 6 0xfb14650ac427df6b30f74789dc05261cc970da9a8a38bbed0eb5)
(br 157
(k 6 8 0x267012031b2329e9194f62e3ec8b4f83ec85194f56f0f1f65590f4442ae97015a8b53ed01438a5ad444521204a99ec3d6ef7)
(k 7 11 0x25c3b6324ad6a4ac914bccc48c6c25e1627e33d1c9722e2a10e911669f8dbec1173d7d821d1739c6d564cd1b1174593a36a656b012024056a27a44c4491405f6f716e1cd569487346c2dce7430e7338b82664297918b71064696a6704ed1d5616b4747889234915b9cc4e8a19deba16a690da51a6a5e170f)))
(k 7 12 0x4ec435332312f170994fa2e21b2921c91a069f50afc24e2a087a4c9f9ec8de240c81a7c88a2a48e1a935fac421b23246f15884350197a4676a8481a46b112381a7d7e24d235a91b09d5f89d5589323753236a58e31148d6b012325b8f71eeb11da9d5f8a30a94bccd1b1e2f75ac2e629b))))))
(br 123
(br 82
(br 135
(k 7 9 0x9ec445b9571d25e4a4cd53492aa6172b18a29aaf8594344d6e44c97a768b2649da26b554c8416f0b3984b2723d6966328f0b5788f1164f51d54ade764052b4744093b475533d0a923662f59987329c2848d3988d0f541aa4f611b3142446bd4c6af1062244191af539ade8717)
(k 7 10 0x81c2c15e831432b2452a131263138ea226f095c962e1126f8e91d88d0552ab09dc45528b90981844e9620d6f170b7a0a430310b90aa656046d2e6b171358b96f0380ad48589da3c55cfe221730118a54aae061bc8f11f1bc8f92ce4939039a94d62c062efb))
(br 75
(br 139
(k 7 11 0xa125a87abc43ae441a06b52ac17257a061f0b15e4450166887a02af2ad724ac40c3dea8d1ea4897220c40c3d5e030cb5729555b1453caf458476672d29f0f40adc5b887cc55e24436adc8d49c928a396d3d724cc879cd9a1314f6670f8e85b93137c3deaa9)
(br 133
(k 6 10 0x3c44ae12b52e455866ad61a770f52e57e29a4cafe1a8121e29b0f1f6875c82e99a910e70f55a5448837932af26e625350d5c895c959a3ed0d21f257a83c6666f2663aa9)
(k 7 9 0x93ad4a90b92d61a213010fb80ae6062e45caa5272f0f52e60643486a132b0ed5cc0d2a26639c3c4fe6221f3366c442ce2bea69fc46671d54aac84a028785cc248eccc96a1e5aa2e1a4744ace68ec3c334ea23c14d9a2ad733f99c455216a489b4a92e4f506d5ac2606b7)))
(br 68
(k 7 11 0x5a84c89d40c2453b357e16a4ea2d6f170a1858cd26c4d602875a8f513a76c255622ccd2fcb516a45d7e9d284ab5bc0c28411aa766c5d7e22240dda9b09588b14439363d5094191d48cd55627444d034eaac29655c4d0f8ea856ec7055c4e5a42d114d90f42c5bc5d9a2569fc3d0b01456f3187c5dea22eb716ea10a120c99a266f5bbc42563c488cb67f332221be26c745d224daae3aa9)
(br 61
(br 166
(k 7 11 0x66c3c23eab818a5ad61aed16e2dc5bc3de22dd7e0915bb1ca955c745a82be428eaa5e27d84965690aa61f0b16e7696a2c4992457e7d8b50f54689691af55492b5bc3c5a91a488af335274cafe664acfb04851a81578f55bc3c334af4c8af48afe862d60717)
(br 152
(k 7 10 0x1f621495b356a2c4911da995fc5c3ec48a164daad6295156848bf3ee222344eade1e23423666ab3ec4c91abf8bb1c26d562dc99aae1e4fcb53ec4cd13669333ed224cd36ab8891d23a7ac3c7abee164b4b51ea3d6870f19a7abee2ea9)
(k 7 10 0x11707db347dbd58ea910b8782a51f0b78848c4d0910f20e2ef57dac420d0e21f1722ea766936b50912d47a99aa719aa18bafc4252a6390944d224cc4ec0c8e8a988c4d3640c952a42a49b99b1d9aab16a18c50cec4ec5d022fc9d4584cd22ab2c487a758e25b1312d559e250c744ad6a24b6309f3387b3445d0678bd552b7)))
(k 7 12 0x9316b2f0de2d4bf31c5c06346afe2e5bb1c42de21bc2355f0b24e1e1bc937daa443d6e2bd2a2d4789f65ac2c7896ab7548789114697e931e2b7638b70f547a345496253bec47ad44191ebf8b81ea635496a8f09d31afc87a262fcc6a70b9136b547881a6d7f0b1725888310b4dc0d6a8711a5a8f12fd223c48bafc5fc0d3a16b0d31c788929d56b034d8469fc87a3c5c90f669ea8354ade7e6d)))))
(br 125
(br 99
(br 139
(k 7 10 0x48c8728cb12a4284c6a70b31f6724b52280c4c5592d5487111aab0f61bc5f55aa52211aab1562ae2a8caa6720f6a72acafa4e2ae32b38784394e518a159c9e02cd040a8e4e27606206ab2cc38ac44b53e4b6d244e7e0e641cb662a9a394d16254c952d10637cc42a454ac68e2c32d40ace1ef5)
(k 7 10 0x730bf48906b107f20d2a4c942b30bb2c45fcee124651b43dea9f23e9f9114d5224d45d2229d849ea12b190989642ecd5222344fd1a8306538a45520df4743d2b1166aac62a025da2627e5dd0c96cd45db1455c4c4048dc55094fc9d222a42a4bb4ccfc24e9d5988ccfd527b1524d4fe54458d06a94649ccd63e2335511154a334709520e33390ff019faad9b23))
(br 95
(k 7 9 0x4ba36f50da46ae451846a44b991c9c3984e9cc9f4b9391314699b0143d1624e811ea5ca7d471712e55897918f533442512872124248d4fa5e5e2344fcd4cd12e87bd62e28c1029ac062e870635d86b8b83e97240509489ac48972bb91a7e4f03)
(br 139
(k 7 11 0x2e446498c2d66cd20659c9c55966f5127528512859a24f2d24e899eac5488cd46c27acd59c9e021173b49c9da4e4652766931277197aace1ea710f1531b14687cec13a7959c9d4a4c448d2f272065189725aa929a8aa0a0da40a5e5ac509ac0cce48d168d29d3d7216651c9ca3c6c3b6528ca6a236a8d3c468b64bc9e8f0320659c3dea9f)
(k 6 9 0x29466aa420e1619a2a4cd4baac2ad9b0b598b93d43154a31572b34f87aaac49529939277aa7e070f))))
(br 91
(br 132
(k 7 11 0x29411f2fa7ca6c053a13e9d8ca5cae9720fa9f5884fa5d3b05122404914eaac12345cda9f11736a5d720fa0a33f36a456227d011414651245cdb3f091405365564f234eafc27e9b14176a9497276560fb2322444a5c448439132f3ba957622f410af9f5364ec8e02b5)
(br 147
(br 78
(k 6 9 0x43e174d414495215092325c7b27e0a7d14a414dab517eed13927e3227e0a919015f923133a1d3447d6e1f17)
(k 7 12 0x28456d72224f166a7c4ba469b12380a323b53e5555d4f48ca434d87a943c8bf57c368fb050a53c9421b4829f52e5fd364a26ca504daed4a795a8bf76d8c26e0a154691e4911d46da689f2fe2e31c47d2e5097e26c4498cf29f1234b97e829b4fa0dabf76d44888bf17f2f928a1232972fe2e13ebf7684d9d501087529364baed6b3f))
(br 137
(k 6 9 0xbb5a9572f47c22e530f08f8b8a12ae5e2249d13a8b87acc8f845c165e12245ca61f1505dd7c92bc4283253a89d31c3c1dc893faae5e4062f3f)
(k 7 13 0x12522c48d42828975f9f45fbb42744fcca9155827e9b32a449d5f9114551a26ca92028b5a848ca5e21224eaac11279555222253abf3c49f852cbd16b5a283c4ab247219789d87d0420e1e04dc8cb69d7884a5229f2757e1529155c945fbb41b51f4d91f43d4a4bc4f4e70f54ad6c6cd0879b90d24a86d353f48e5e2462760b410fa2e4da42c9fcbc964bca1c2ce7258794762e2ef5))))
(br 95
(br 145
(k 7 10 0x4cc2c435569aa16910ab2758e9b11a3195626c36cd53eb90bb9aa1626cab26a9f5c8ab4e89f26d62f508d26d3e235561766f2acb19daa7a7e6e8b8a30898c94f58d1a9f14f0ff63288beab23e15128c7d569b63b3420499518ed4d831bb5091363b4ce3190c25d722759a26517425226b282849da17c634caed3f27)
(br 133
(k 6 8 0x91146b9132cd09d2661228d9a8925c4e850c959a13b092e52e810cd2129710e93a6d6a4e89d2448726d626d)
(k 7 12 0x4545ca5c5888b50a44669420da975cc044c8b94daec22a6b2ecf5242888ed8ab366e3363e132768ed5ca5c899384959a84a24235729708d6693584c565e9f086c24234912665ecd8aaac1514fd3e974691543d016685c8851b4c73546436c061213e977a95b28c99a028708906b1b57297ada7e4f17)))
(br 99
(k 7 11 0x45450acc43d224152f3b5ea3c4a96684c9630584a7c50a2a13e51e0a1bc9d87bd4112a14fa1ecd5490904e9ee1ef5142cd59c5c1767b1328b9da9f48824e7d26d32bb106b18482650645d429f10f1069d3dacc3c53e4caed9b2313a5988690da69bced7a826e470d0919bbb425e9b91a761229f1707ba788d26a910fea123e832f876a131f4dc8c2463684c544390f418fe43d2a4eacd9aab)
(br 79
(k 7 13 0x4bc8c82d1c1dc67b194748e9ecd1255345464b779794f242c591bd41ed232c4294f2bb3e92f244cd21a9ec8d332708fcf4ed1db354b836a5d5248cab4158a25c4b94c48d3529a2d1a2ac91a2a8d66866accb10794f61e4953d82ae64e18aab4145299b19848274be204b15299b1910305090c9e4648c2a4b19ec9e0a274cd8cd1c1032748e7a92846ae4b3908cd162a58cc3deb17)
(k 6 8 0x18a55a9452882a4b0b27a1b69f173d88d434b555ae4121629be462a62e1bd19496162a49d21a90a6556f5)))))))))
(br 99
(br 125
(br 127
(br 93
(br 145
(k 6 10 0x1514aa930714d4f5324d57b0117a969270fa5697a9ba683c9064c501a6a8c5ec6e6b09162a684d93e712053d112389e240d3484a37355ec6412b2d2933d4c92d548814057a2556305)
(br 131
(k 5 7 0x4b52b29aa0c9c1532d31a0c222bd4d8962f4a899a992b441aa4c733)
(k 7 10 0x237332329aa5b1311b10f199ca0c8fa3626e6609b9ca1d0654d3589843aa44dc4c2557a2147d31a8cbf31099ab4c6418a62d6c523e6351a5c28c83438835e88311b43a8d13c1843a8ed608daf632a72a420d8a2324f63696a0d528727ea60a384c9c809094b662426b71f096c7ea651c645153d5566620d010bd8ca9ea656ca79ac6cc689)))
(br 81
(br 145
(k 6 8 0x254a744c254ae5163e1073916278ab54f1912aa4aaa958a99cc1425d27336922aaad53c245f84fcd55a0d33d0aa4a90a4090934cd57b01)
(br 152
(k 7 10 0x27c872342f8a9449348c88d8dd54448bd21d3621dde164ad25484af51a06f56a1c439718bbd5536b222898bd12a894692d5485ea349f95a8727e333b14e4057e4055a6320258848a548d548a912295116445199da9c9ac055a7b)
(k 7 10 0x1350cd95c45190a718e5b1715a0c63dc0493c263e49c2551a3184aa458b2d8b8631024f90e12aad29e7631a24569ee334d23244519969114246291a7792d10f1954a2454911465013bd5a7ba38549131b1131199896d9415a7b8cce44c8ad46a254f3f)))
(br 77
(br 86
(k 6 10 0x8309f41a673f0a7404c642478c669a20d43223339f9ec0e727848f12863288a5c54c88ccd2a46d2d42417b4396c449fc6507070f18c8368b2a7256124d603232722648798a4713)
(k 7 10 0x9741c8ca03230634c88148c1ce0e91a4483a7e1b6469f29a91c058aa7096c451946eaa49d2346e0220c33919a1a3731111a1907070a7404c6215068914e78a03234faf4416464448ca0b2309cc16364c52b8889f21c4faf632839f91b20a29e33393193113143ce626a9))
(br 65
(br 83
(k 7 10 0x319b44c866c657a89087cc62e44d1196a460fa9f06d3e8bd6698e33430bd2a4cd8c95a0fa66c64ad27298bd4da2445eb35131b1ea18c58cfe32264d2089289331b213230a227e5154c659a7b2a22929fcb68641412263b1cb5520f13197aad5551714d96cfe3307)
(k 7 10 0x9687d8d86122612c521296a7e779193d5073f83e93b194b542b127e4448ca630f4e843d1943d0d0719a7b9688dbd53ea90778feb1368bd448632345ec660e1e4a1a366d17a29b19369f4426461532d839cd3e45c2234396aa488a1221c9196b1488a1335222ef07d1a62e3190f5e94343c652ead))
(k 7 13 0x96a330748c48a1e80ccc3eaf443e328ba369989127d019194348c9190f8ca84c64643c66b0127d7aa725a918ef46439cc47b48d07378754b94e4c5394b48c9cd331de8cc8d7e27d42b112d3c94229d132f495468cd45c99c4466c6c80c4e6a26a730b1234e643a541e27d318bd1446339a9c5e90f138c92346c91c6418c879fc45dead)))))
(br 85
(br 102
(br 145
(br 95
(k 5 9 0x122a74048a91542442c0536406a245e874911abd2725d95a4952335)
(k 7 12 0x22ea90b3232a726aad26cfe4f52b45cbf5f2325484692b54a6a8ca5480a849b2f89b2b4ff4f29e107198984891aa7152a1038c265619cbb20e32950f6388ea12b473ca6cbe2b44dd244d9225091356cd4598651d536a93fcfc284ad3f8ad254a73988c95a51418630edb197c98879a68e2514d839883548574d94ed62849505154a0d471f))
(br 139
(k 7 10 0x2448d09924686bf1461cc75a1a26950de4661e4667e1fd5a464f50e6ad53856a64915f9ec1c5e250e1e1cd4e4d55a9717e4d55a292a94d5431513a5689c9bd0f4a8ad9a89ca849aab4fe27287a1c9c9fd52b3)
(k 7 13 0x24b0f10f1852b19123150712a61e0a75309b9988758c9ba392b0a7b1c96be4ad259d9ee7e2349515d4e87b0e6af97d2a7128613646ccc633debe9aa440bf3fa3a568792b27f474daa66204194e5d9aa449aa349faa62a2748c9369503acfe8e13b3387aa56711)))
(br 122
(k 7 11 0x314ad254f703a6a631f23f0525296898ab52b2070f3796340c96a9a8928681a5c8d8c50dea996acc50e1e2a65b31a389f15b6311a56c0c59a631b0a0ab4a93c5124b8ad59cb66b1714d8c91b40c2cd532d8b88d166a909758c661eed)
(br 132
(k 7 10 0x46923590bb4ad8b6b125a88bd8c98b4704bb152a469312cc4acb49bc5444e7e25c9dc566f355690313f4da553a4c44fd8a8714739a6d7b1108d5f820d7a4ac645152db18e2c58f89acb49d1355fa342a280cfe6aad48848a6a4aa3481a749a93f4aab428e7344af53723)
(k 7 11 0x1474548d8ef8cc8c8abb44ea2a22b538d92d0bd429531b7795d2ba9d13aa97b8bd12e9d1474cd7a4eaa67f1123211aa12b62a4b5350a92ee7f11448952a4629dead598b322a82d1c59a633504ed1d0144967111ee1def7399353bcf14b6c7234d846a6cad1155083c4a92ee5a95a788d275365f12d9192d8892d25b117783f9dead9aa252313))))
(br 139
(br 102
(k 7 11 0x29c4794e898878c858cf72344cfead20208720672671d47a90e3d89529cf537a45521ec29cf66f56901464164be8d15a4048d4667e7b15a8098d7ea31254f60224a28c7f2867b0131a6a1254b61e53d139c9bd5223c788a7389471e52d3fa5420279938791c6329d0fe24f0f53aa4f646420672809fc58cfe51e1e49e02a128e9a8c6404f1284fead15a87a722b50f4b90f50aa50eb3)
(br 122
(br 89
(k 7 9 0x4b48d94f96cac314a996c3c3a92795854a3e1e56ac411953a061e63047aa4106812fa768e11ea913a8c952a7878571fd5a7b07f5091b14f3acb5522a4571426292d4c5534711ba3a6a769fd5a2a454d1e1e87)
(k 7 11 0x4893ea711976842a7e6ab11197687b9ce6aad13e4b89f3d84b5da7f12da392d76c643d831cb52f35588ed43c41d31479bc3dd1e7b11e87a1c4e9317b8e627e813b50e9f548244f136ca4369194a89fa266f54cb43c6323b6864b46f54cc43d93e89a361b47b7ba073556a0c4f8971ed5a0a9b5cac56a5c9592712b4f569ecde2240c76396a5d0213e41ac44b52e9faa44648d98ab5daa3))
(k 6 9 0x16317e56d34872749695a2b50e14ebf2b69a1ed3a6f14e5fa045492a5686f53bb45691225aa926aad12d98c651e232b126aad4583e95a1f4ad37c8c25aa943a25460ff2d07f96ab56713)))
(br 145
(br 79
(k 7 10 0xa4a02bf20abb22a41e5a29d018d8ad2ecf241d2714983cb493c6c54bde629b12e8a8b10c2bd14d5eab50647c8d0c2c549d4628abd5d85fc542349d5fa8c96aed22314a72fc5149962af441ab4e6234bb2b43686d44af53709)
(br 61
(br 102
(k 7 9 0x26c809494067e77afc8883fcfc8cbbd36a904ee32ef418bd80a9c938fe5f878a22952225353b8ca9c26e9b019f8534a278c6515405dead0fe53901938752b4bf10156d3478a2a5153d49622256035f9f9390c28a9e2ad405deb3)
(k 7 12 0xad2fc389e248878bbd5a2b4bd8087f099a5abd2755256c7c24f015eafc46d7a46e222f602ef98a6c4894e254938da992756620c915888326c519372b18a9a937015e94d136968a74069abd12212f3f4da549394e80cd55b09))
(k 7 11 0x10518d4f1b41c2544acfe0a4052d2031b8aa8c569165d8ef2349d2b5462ec454c54667e4e5dea33ec4c3152b2b50129a80c9d4618a93a8d7640c4555a8b11a454976284eafcad93a8c56aed221462f55a29a95264ad59d3c5eafce709106519015997620d1a24eb32ec8da68a32ccad2a4ea51cad26a212a793aed320a3a3a0d0124e8caed7acd)))
(br 79
(k 7 11 0x50d030c52fe0a76a8c3b6868188ccd54715aed10a2f51a236bd2a5071198a6c419313993643d2b4c515a1a0615a2b53683107a19cc8aa8d039d83891a454bb62a1c5697a731035ea6ea620c62a8c8c91e2ed8a4dc0c819473b2324fca72ed8a1773f4dd4e0b0905097640d1b41d1e322c4a11376b8387320d0321e4fd0f8c92983d4dda27e83a04549762b31f3da0f5311b418b1a3683153033dd1e0af5)
(k 7 11 0x1151425f91941ac44fccd8c939232ed4c5ea2667ba221ef1177a3e834daa49889b26a8b8a828c65157691307b7b9128307ba3d07310a941c5622ad01eea941c44ed9f844c44ed8f8bd0674e62aa94788a9158fa7f112328abb55aa31de254a928477a0e8e5352d334ed9c919454ed1139f9df1156854c4466bb61eb3))))))
(br 129
(br 132
(br 85
(k 7 10 0x9b22e464ad28276a263e20b1f4d92f1da9ac5d7f4d044535234b756a466f152022b6560fe1849566cdc244be1e4e71f41889155418e28d13a20c419c5325551acd0ad9a94946a457e4045fa5f2b0953cd3c202953cc7d372309d2559a0fe628c51fd5b4f13abf8b8cd09b3ca748984cd05233cab65eb3)
(br 95
(k 7 12 0x224730c27d13e95ac42253e4dc9726e8912e44ab49ac062e25dfe11a8346d0117a1ef214dd1a10639af58b2b91a8c4c9262b50eb325e4064648dfe4fa6c27682a7d221fe26e46ed33418c71979fe919f53221c9113b8389327e467d58820dfe991fe8ca1d5abb)
(k 7 12 0xe6bd628ad2f56f2b0ee41966bb03c9d4f65b8632ed7a9b04d656a34196e3fd1f5688fa56aaadc0f74d48ab5368d1760df5f27d0717a5dc7d06598bb2b4288bb40af53627c184b19aab456ace2e2ec4ba6c123a2a6abd95a0dff1908f5896e23c4ad225eb15462649531447d2b4baf57625c22a914693ab717649646bd4d8b12643792f4da756705)))
(br 102
(br 89
(k 7 13 0x1569510ea121e0614a943291773b4992f4396e21e97a8448e1e1e65e9555c949489d5b8bb9785ddde8789d93a9e7b46cbb9194729f231525bc3c5454244d3a4acbd566f1524e97e27454c3d56ed07b4e92a12a5b90ead7897e27640636875085d53c851013fa748ca555717)
(br 85
(k 6 10 0x10f26c2b44668ab197e6e26676a4b451db638f892c7ced4d87f495011327126c929da26f214ca0c2347f9b97d7f2322e08d5fa448ba863715)
(k 7 12 0x892dc4787fa6e77c8d064951548d42a910144848e028950afc464f11194062e7fafd1246445e36bf8a89f3fc5b9ff1f0809e27b5e94256bbc95a36bf91a8c4f96e2dde206d9293276a7d7e2dc5bca4bd17a29e9f568a0a356e7d13e548f1568a786d92a7d7e993b6469b091ccd5a27c29a8f5bab61e07f4fa549b1233fcf64cd6ead2869a890a4b234da65e227c49e467f81b64a9b4fa6448cff4cab57ebb)))
(br 122
(k 7 11 0xff2ac2b61e830b787a3c9b11741a1e21a4fa0e0a3b5571f0a12a4bb879567894115a55c5e328922e4acde2b4bb3e90f2fdda2ac979417f92176a2ead3c93a970bf8693676a2e0a149afc4996e8bbc653070de5f86fa0a4a127a39be0a2826f0ab87c965e242485255bc3dda0fe47a0c2ae820de790f329788b721ca79ec3c93a4aaae32ad09d9e8ed50d3d908379e49d536320f75b92c3e2eb3)
(br 127
(br 145
(k 7 10 0x54a55472b0fa31505435322a5da1db2b0fa4caee3e832568d90d3151908d3164349518314fa9f0c53ed248c9c458932835dafc8ca1a2432b51bbca0905504f253d762ec3c9772b2565dc14546aa3c9770d4c85dc85da9b)
(k 6 9 0xbb232c5041d0632465e2ad07d78a329b050afe1a0faa6d05178ca2425ebf4ad1f5d8bd2b4569ec5b8499f5472b16e439da9b0b726e564154d8f83ea1a995faecf24851926d3a97))
(br 137
(k 6 8 0x1422347d8291913305132ab8dc541427d2ec9b5ba2f0715626429e6f8293b87c3497887cbd328bab50eb3)
(k 7 12 0x1e3073bca10f25893a8dafc8297e2fe4648d3a48e36a30f212b5d1b44f95a798788f82893080a8cdf2311b62a7d7ebb20a4940fb252dd44569e5e20fa76add2e06d4cacc870ed83a7d7e15aef2025f9df410f25dd3c27cad2ec1569f639089f82827d1b4f8682aa363ccf45fc36029915a5d91a5fbb6469b))))))
(br 127
(br 93
(br 95
(br 98
(k 6 8 0x1f444c24524fa44a8c91902a710151890cc5078d92d0f74f2266605f8ecd48485f8ed245353d3ec864699099d353b48848ccd0e10631ccc419094069290c8d32ad)
(k 7 12 0x19aa79191b3883e8e32305f2aa8c918de388969b47d31a9e4e4750946d0d2664846d8dcc5071414c63a8486d80a1a1f4850bea390c8d369910d4c91144890a664629aa725c9101e6429731a648793853a24878cab425c9320e32445091332d12691c64e2b1))
(br 83
(k 7 11 0x1233348d131323d8996287b137231325455307828449ec91912bd8ca0c47d12838893d8de20ebd10754a662615256a0f4d06d54c141b6a23366a9906f97935464ce5192183af646f108b788c58285ea6c40b165a1ec21263978ad3dd6c4252d318368e32d0e3094c9023dc7ca8836a6481938e22a29986849cd2bd07d216a29990c1e4697)
(br 77
(k 6 9 0x815ec2483bb414d80ccc4ac264683c1451aa61da45cb66615ab711684af6469705ed3e4689a662468110ead4591f41c16e3a90cac56e3a4fc8b546032313120f2db6c4d32f1)
(k 7 10 0x3c499a5c828a91525bab456946c578c4c1529513245ab5e218b3304cc855a2c49f4ac8d2f0705eab6321bc993b5522b49197aa320a87a658a12222c750d2bd4bab56e2542dde282ccc56c24a694d829e2152629ee46998f85895a2b5534112a2b4c5988b716ef144ccc919129989884c644caa448cf15b921424ed8cab60e83))))
(br 137
(k 7 10 0x95a76f105b22e43a0e3210e8316de28914e4481f6725f29e7624c4ca2ef79589316ef70f18c8ad46a9d1723056a660e5045697a8b17a4e51aa78c841a9cb72a4a5952968b6a0e6707828ad13931a9cb708b5e85b4ccc454a244b45ecad0117a4c9eaada593317b2117a539332d41c1de2242ad2f45697a8b20a4857a2028eaf5e24853946a9c286de549ee4b51d788a911aad90a66469b)
(k 7 10 0x2724188d44a9c4d94f051de53854a1cbd4191917c4d98a7791b6b1361d4bd2658a3d52146d557f3120228456a344694343539434643148ea729ba2d2459e3a26e424e4ad8ca9c62c057e2a5392b47697b191431d405df23)))
(br 119
(br 137
(k 7 11 0xb3464f121a4c9170f23241de209922d0e66cee1e930838c82cd5a8b7893b22e1eb70bd494990fa8b7b88b5984caa429de2bd21a7b9162864ab74dc8c918a12ccad152aea263a2b49b096a44ad8893112298c3c8892548c8c4c9525e86143d045495af18ea25ee43c97c5456a1eb324225296c3c4b61f1548c8e1aab)
(br 89
(k 7 9 0x26ccd079879425fa1c4399a0a12650ebf80cbc185425488ec0536ab0ed8e854855a664250c761a1254ecc40f2932ad331d808a92b441a84205da0f733568ed8ec1c3d91b49c3c5044ac94b626ebe1e5413ac059b23)
(k 7 11 0x1010ed4ca032721a80a6c4857e508bd80b348093122443e7254a4486a029b4563a4c5155792526486a1e4348ac069ea11013c69e76ab439a369a88a8688d9fc73b193aa71da24a9d80854bb4a7222509522a4a1266430d09d53842c6d33018ea6e46ab)))
(br 85
(k 7 14 0x47ca715ebf26c47d0e245311530f7a9114da24504de8886f8b9364c51715a2a49b9fc458a0c30f15a628fe8fa1e54a0c9b27f11272989314fe5a21e83175b88726c2835b8fa7e832b4919ac4c26a893b9353154e2248d5f8a92fca714e4d57f090892b66b134890f4dd1f44ca70bda8a6abf66892a74cd09995a3f1d24a908a78fc442dd358fc4c90a562fe6a4ac5166c253723)
(k 5 8 0x45e62bf48c45cb74485ba25e247e46088cfd0e22d6ef111f5bc8d3713))))))
(br 119
(br 89
(br 102
(br 133
(br 135
(k 7 12 0xaf0508f21ec6f78a74fe2047b57c5c45e761da92d1cf6378af4999c3f8a53c89ba7294a63752624856a485db3f3384a95950984b511950bb55e2b325142ed8da1c2a4794392624a794eadc1da57a1e6e9f857ce53fab857ad6861e52513a6f3b56e97)
(br 120
(k 6 10 0xaf1173f46c518a337894add165153510e46d275510f215a8877da0ca2a422662568a7918652ad08998a42a2c0421cb70ad438ad5bd767e2731b8b84ea8c2b50e2756e8b25e671d)
(br 125
(k 5 9 0x4589a951a3a8e32872321372580a5c51822e43a2cca8127ea19c95b15)
(br 90
(k 6 10 0x4c44990f21099a2a8ca1d4624d5f4724221d433913945443c654224e42ad23690921a283ca6c5290349a264b01)
(k 7 11 0x6745a04931bc46e3a4fd1b44894a03332031b8386f56a1c8189c95a8e87380ccd2f230a95b8a31cc873788730830c864a16e8b46c5293a4aabc5b90ea376820c54c766731147214b8ad116af294930ed4188b56a3a8750c648b8c223a7122e92c052123a90a4a814e83cc04499855a2371d2662048792a2f0109321d1653c8737ab542bf)))))
(br 125
(k 7 11 0x4ec28e750a143ab6322622b4a514a792d67a8780cbc272a749e2629c4bab41d64e49cf73924e40cf62745ecfc9f9bd47478c8568c6a18a8224859ea9c25d36b1a4f1580c8c51a5a8a85094f2721c2da92c9cfe811d6720db2745496bc55a4951524a9ec6c2264a204799ec9e0223c7f12d3fa044b64e46e626f0ed51ca53384c68e7347a368708fa39314f44ea5b1953878a752d3f9ee1f17)
(br 129
(k 7 10 0x1bc5f8f12850f43cec9f0ad5fa1e0f2a5275e2b713e5a97e09d90cee1eed09d2849327c49830a4d16ad5f8ad4048aa369f0bf4d9168da1d6b2f1da49cbf4984dd1c4f69f071015ea53273788dc9c8dc945f942ed1073cad53e26c3da764dccc1ed3a499372514a504f15682c9373b80a2d6f23)
(br 141
(k 7 11 0x1294ec9ec8c52a4b1714210e99a844993eb5142a79789f16a50a9e4615a0ba9fa885d1bc99a0672a18bc3499883538b5106a176878ca53b4f8475421ccdea70e69f9183790ead27e2f070935f93b788bf0674986743ad65e09b5e9bc9324a24d6a9f05aa82852257aa79182fcf62553f2309d5f84350a0448ce628d0e1e2a3939bc8ea4a112b59ea962f01)
(br 137
(k 6 8 0x11722e53c8cb508b9bc7b5096a0b756ca5e30704b60e505127b53853ced2614a56a3ca91e43ca756f0f)
(k 7 11 0x45c2b65a90a5ca396e5392e2dd173f0835396e106a72dd164752f3316a8e95a19c794fc9c5689f90852adc3c56ead15a979985aa7e4f0722e4b84da8c3aa2e7e136b70935393b26d6e8b0b745a964da5e6612f33276a710d5ead49ec5e4f0112745e86338735b899cb450a7499a82793d835a74970de4f878a74f67f16e3c96349d3a5ba581e27b8b9fc0cea13d926a70798ba7c2dade770f))))))
(br 92
(br 125
(k 7 12 0x46c53d430f0793b60645c970a739c6c338f3034f84eec22a497a7cb61f110b529e794f91151c4fc8c09f43ec2810814fc469e98c5e5a58c4f94655838a1d6a4b9434f067a3a6c9c819d3f51ec28725e1e6576c545e94d2f53701)
(br 135
(k 7 12 0x4b4ed12d3f8a74289327cf227c86a4d6a102ed0fe4ec935a92342c35422ac5bc2d2e45c5364323277030792d50e22d6e45cb74bc2ca74f0b72e33345e3a24c8aa5a8ea8494a5a9525dda650794991652c8b2acb74b852a1c930f29f8d92316b3b81cf40e74d9183c85ad351723a584fc8e3623a4a52d76a84434ed49ad67707)
(br 90
(k 6 9 0x11b24c7688f21e068389323696a1d07206a5a6e1a75026cf327868889e41d527078d84461a7981a7c48e1a2768b9571b12655c8c55855c0d1b2e9e67b01)
(k 7 13 0x13e4850742e3a42c9b22c952147980c8c0ed22e7e8dd3d238e8754a60622e8522e1fcde769d476a6e1a808ed4b493a068da7d0115e2be163b51722f2d8da471d83a8427a8b80a2623a76a2e1608776a2f1d12d4393f0d0a0a167b018d90d0874a5233abb606ab))))
(br 87
(k 7 11 0x10710f3c4bf2ca6a43cb52fc9296af149901264b54fcec9e95a52cf2508ad26abd788875a89921d7f170ed878f12770f498b53c62f1311d3295a15b1778825cc24cc3c9aa3a23687c7532f11064c60287ad57a2b4319269d1355151d3b50ea123a768a2a3aed4e97a8126aad8933492176a624cd1b4550f28ef18ea657f0b)
(br 82
(k 7 13 0x10b22e439e480a360f28729e1e81aac2b6220f2ad80bec8794f41e9a0f3214a444c953a22e48529439e55af113b4761655821cab8ec2c28b0b569458e923476033378822f0b8ebc546112670f255a748ea52162f13b67627a889a4475e35b2ae4626ea1bc511223310a6aaaf12a63aae921465db3b85a2e1e2744cd5a8b12987bb40da5591178ab455c0499abb0f4590f76cee06b7)
(br 77
(br 91
(k 6 10 0x2671d202a313a56a2c15b192629d4fe3a2749fc75461e29d07978ab5170b1e2274ad45c4c7895703)
(k 7 11 0x4050791932f110e4bd2393bec28c8093f1b989472032f2369f1264fc8e4eb5080cbdf640480cc44ccdf1d9191d85a5c4fa8e08951d1e1683899236bd10791a229d809034340f667455f74708dad57a4e87d96abd9789d10d13b5537af647010850da795aa7e4e28c9741c4cc9c9392786a0f1b12e22e7e3c5078dc2e3abf))
(k 7 12 0x223035ebec40d563c5f73908c85ec667f0b51a0c8191642cde28d0640d5608978b15f6ad15a214795e96e2ad3b22ddb0f02594e2dcc276cec284e6ab22e1e0795ba5cbf1e28c97e8b03cadd2e25d7a5693244444686c5152b745c3c548fe4b91951878a32a92b487b14bf45cfe161e45690aab2764449387bc415a8b40556c50c54c92522ea13f8ad15b1145afe371d))))))
(br 95
(br 129
(br 127
(k 7 11 0x27b2b43428cfa2b4b745828e9b2b20c45ab56b19056a2d274ae222dc9b0fa19cad21d728b1023c8b52b4d2216793ed36425044dad4348fa95a2e32970a326cce22d6e0ad45add2e116b79d85193727116b7a686927a7d33532256a312156a2c2b4fa2859b4124e26c8b5b85ba2d2eb58c81e52f0b048d4616a32a233a6c1329f2b4754b9335ba2e1b23)
(br 102
(k 7 11 0x76a0f2916b4f9273b242090caeee123079da2c455229b94adc5689dab56e41d153f88127c40666b74d91549cbc4c9360b780c949a8a322d6f19448499473709356a1c4dade2b0b0569bd16494809bd36203275188dc9c49602f74985199d071da46d472720226e4af74f87328c2b49da2ac62248085190ab49d9da2c48a0224440c064aa0a6d6f23)
(br 92
(k 7 11 0x9b16e26c8b979212534585a5c485355697a1334596b0115a4f96e55c867a103117689724ea326cab12e5ba2e1b231293e93b5a888a52ad2532b7692f2532325227caeab6222461b3b4590d222b525686a52ed4dc1c27ca3252933e87d1564388b5b9e424d6a755693f25e91ac36376851a7c4f9267508b97a168712f0ef2307956c2d1676aae9f15)
(k 6 8 0x4fc8c4b929839114a48dc36469320e43816b0183a4e5e2445a9db074f89116b011222f6026f1225aa7e469b))))
(br 125
(br 127
(k 6 9 0x8b91796a8d33163276022749317a17a275034d78a8e33271262f45ec064609f2f5463709921d1a1cc8524ca35e86d4ed56631b)
(br 102
(k 7 11 0x4bc3dce631c5c4fe2a21e670b0f653a2e405ef2325e12746c3fcfcf7150f65ec664607b4bcccf785a6c4fd27a688da7ea749cde4c5271ecb1840d8c9d9398e2e4cc1de7e4fd031585a8c918973de162ef253b61e1d44cd1b9aab63221e809e62a93)
(br 92
(k 7 10 0x146f71270f123a68879177bd36629ac0424ca3988a290af79190f4b52f1121619c970da7f3b6460c76312e43c2ca68fea2c8d160e70f25a56c6d5607b94c3d270ad94c6d261f4ad3b493a4cab1223c9493ea7c3e89f76a054715)
(k 6 11 0x48c918de3dc5c48e2a93049cbc9f0ea4fc8e3213e80c8e2a1275ec8c2c88727d6a25d6228c3392f2b0738da7d7b192531527e116a78d9237bc445184cd0eb52c4bd4b81b5627b0c6a37bc2e629b))))
(br 133
(br 81
(br 127
(k 5 10 0x4c5372968d9dc48c2347913a66d56428ed3440646bd99adc21a8eaf49b98e6697)
(br 102
(k 6 9 0xed9f8768df3f3bd1c27f1537cdc3b6be33a7e9715e4d481b1c5c7884da2c44a766610290a3a466667511b292f67eb7)
(k 7 11 0x1178d9557ba141466291ce4971178dac62dd239fc544d62e16f4f998974c5eef112e214970def17b8bd5b897132f713a1f57ab798a6c999e23ba2e3c5ee3b48bbc4911da30a34ae87d78a64488f74c9ee621564c9dd3723b178aabc4288ece476a724297e460fa26e66b745cf60aba7cdc3ea6676adc2055eb1c5e2a22e8123a99af52eb9)))
(br 73
(br 123
(k 6 9 0xa12144ca5cf10912d6624293178a6caa9e25152e2c4b52666244529474459da4856b553c60eaf0c242885838bd4bae42464a2663a2b51d4969a143259187518c5cca662cd)
(k 7 11 0x11525c2d6428ac1c2deff8393b0eaff5b90e16e46b34b923a5ca1c5688baa921474f2ff4b88c9ec2f5193da5d3722a486aa2b6330757ccc8a8fe22ab93348aabe6e15ab94745a9fc8a9e2af83c6c4088a92f4fb889d9564c9e48bae87f1438aa2ca1a5d0e53442c743cc544397a975c8572dc42a1c1b47b3c93a7f13a976689b90f310f71525d5f0f))
(br 77
(br 153
(k 7 12 0x10703790f69234b9838cd0a243da410c48a02989459a8d19ab95ba2c1ed153386383abc59cc615c4697287298ff2e65e3b4f63b486bfe0e10f5d20248a34474a62e5172911a4497240af56e970ed2de621ecb766814499204a29dab1418b748c940c63dac4b7989e31db490d48476cc51a15c9c99a6f0ea48add72f7)
(k 6 8 0x27e9729620e25d6eb59f9078d84856a7693192d8dee8313f4ba36262b51398e9552be6398bb47693a4e4da4e63a204bd66c95ef23))
(k 5 7 0x11516e8316f2345a44235da53ced0b7a7c8d16b9076a34993d925263173b506af))))
(br 85
(k 7 10 0xe6f717b0117240480bc63b3f1ee274bd1e24449342c76033113729e3a8ba1b1511621aa78da1e29c39c95ee0e6bd434282858e8bd88bdd36042a9d173f14f1b08b9f91711642a9e370105ea9d0a3b4a73f9170f2228ebdd7323)
(k 7 10 0x1273dc9b9634dd9a14e853363a2f499939271369919abd809274748e89b4c97b017bc8c9391d49e2a19a5ec0662203271314f64f5b262f74f866d3c98abd273dc5c474ea2362e1e31d485324cc9945c894e97a17aa71332745e46ff)))))
(br 129
(br 127
(k 7 9 0x2d4aa96b231369e95a2b49ecad6b110295362955a8b78834a2c41a956a1367d17229b4156a2c5689d2aa53656794dad647210ce26cf21f4a53351624c506464e52b4e9392b52b9fa6c668fa5292329b2b4d91119af156a2d6b19)
(br 102
(k 7 11 0x3c93a4961676c3d233c43dd5ab528c0c2ad8c921242ad11285a47015a89d2944e94b2924224430a7b3b44e52ad78a2c80a42a0848cf3418c8ad40490d0444d0b24652506468b14a91c95e2247011e22b323809c4809e56a9b)
(br 137
(k 7 10 0x3c4b5090ced4176c3ca313a13b25788ad4ad4b13f88a76835aa6c568ed14b4d9d4832421f622ad5a92f14b29252ad7894113b52ca61e8b05ad1cf788891929257688b03cd064a94a42ed5288b3b62aab)
(k 7 10 0x7d3b43689e43c91a1e79274e6b50734183c8e72949439c85daab09b788f12d66e13e236029b12146ab6461215aa3e1e23cad5590b4cc928b18c85d90d9494955928ad908998bb3d534ad8cd2d068b1429d90f25c91a8cfa121a0a3488a529092146a1b0f15d46a1a5053b56aad162528aaac45a1a14a8b94c3ddab9))))
(br 133
(br 81
(k 7 11 0x1219ca6c1d4bd4d9128311d5082863b3f14547542af8acdc6689147466ad67e26c8d11d509f43343a8b34d4dad6421124dc95ee314a12248317a5c94c2044c56a59a68cd9485a9a4815ea6e672319a4e96a295310fab12062a0ea2cac481102bd9987fa267d1531d50c641846f8e8a7a2c9d2f58a1ef1d3349d13a590cd276668b059a69334c4ea5ead536f1)
(br 85
(k 7 12 0x3c55a9115a9193b41a9491ae4234ad29491918a58c848ab5e31323a0caad45ced5ca5c2b4f62b52e448ad48890a8625290d75068b4c42a4e648d4345c754a242ad4748ec5c4e63aed5cc3c529254c51d8791d13f45844a2e3b137882f5372591bdc24e021eca52c92245ced1da5a92254cc45a86554c544596a76a9506af)
(br 77
(br 120
(k 6 10 0x2748123a6d0538e902970456534b8988e95b3f9189fa0ca5c4eba14b4d11958c748087548b340d63a9d20e8a88ec66fead19a8a9012b69a8d99a2c36898a5caf9c9238095ab5)
(k 7 11 0x4566689ce48893344e42ad24a8aa42a69313dc973a97a8316a44ccd418ad20d3f4b8ed2d45692641d34515062b65315578469f436ad52916abd0ea41c94c5438b3506294cd4c51a8b2628e8da4090e4348e9b6525ea5e67191153351a5356a17a92ce53f4b8751729cca440a02bd1456689096298ad47fac28090198a369a2628d94a2e664c4929d52912e5aaf5ef23))
(k 7 10 0x2532319ab50913355af108ebc519438cd2e6522e57a9702a507332d48892130ab6322d5e2af17a9296a2b444e668b11256ad5e2f72529d97a1b43ca249ba5d0e4543e96b310fac50949869a8aab55e4742f63a97079a7c548abb5721215aab59b0f))))
(br 137
(br 85
(k 7 11 0x56ae4912961daa12267ea32bc96894c953a2d4ed5785cc8444a44948adab63af145c3c4889d2a4af2444ea6c24516ad3d87328c39a6c25b1d43672436961db2d5492d0b254c75e2914489595a8b112568832b6427312145c3c2b6234b08b8ea42f124a8eaa54af7)
(k 7 12 0x454cd419ff1928486a0eb523a83bc486a32508cd4556a48d1d23aff78cfc242ad0faa11261ce66838c94b1153197a835a9e2af2724a6966694b4e490a34cd919232462b6234b282cd5a8832b44952256c442f4ada2a4b231062f6465ad2337c75e2f71e2297314fc4c5e3334192147e4656c8aad5238688ba2454ad488a520de9b8ebc43c53a4ae5a8e89b5ec8deea3))
(k 6 10 0x53a2d733f0788a78aa2c975288b5cc040ad4592f212a54a25c24238d3e1a8b5cc3c4467629ce6152832b47314129ce71d15215b1729ce73b528a708b9dc5d7224a53c745ec4536f7))))))
(br 95
(br 125
(br 94
(br 102
(k 7 10 0xa2788e3190e24d89b96c448ca2210309a49354457242e4b2b2624e94e232931254bc2d662741ce624c6228d55c3c47d1743e6214e7bc8d171237ba075f0f7888f791a6c499fe8ba47279e84b9465553b0b0a9a7e81cbd120f46540a6e4b01)
(br 92
(k 7 11 0x202a72ac19cf79593580a6c42e1e50d3340e7e46cff43c87c5e621fe9fa9d1721280bdc9ac0e460714fd0c4fa6d0b83a2c26d0b203279189b45c4050a40c9cf6a31097f9239389ac5c4fc8c99bfc9346842c0494a6aa2ab6163fc36899c2d234693542c053697)
(br 127
(k 7 9 0x4061287838cd4898d9cc3a95a8789d26b0980a5c3894e26b238089f29c4f647018d92b24e84c052e9b10184821d5b1199829eab3109b80c8c8c9e3078d9194b496a3284d353187a2c4049f938a713534c06461d4ad27c98854646633493584c052ea3)
(k 7 12 0xa742d1112f0712383c6c4be37010b348d259f892c2e560fab128e919c453891c650538a153e4bc28e6b0b27e9aa072380c9c288b34096292891a2c49e46a3236939275992581a1c48d2f9391a629cc3e8f7458a742a6d3e5144bce7351461ce6aa756925156599272f42e1e48c62840c0c3de07234da17251039788725e81a256a40c9712e818e6f79190b2cc599cc42d2e8793cd60309))))
(br 89
(br 102
(k 7 10 0x93c2c80c5c4052393a6c4d5121115d9c488c05368708980a4c4064e2027f07f809be2e4e5258590112380c9d0f498809dc8199c3b8ff0f10b458ff1755a741ecab9591746492c2e1e2461fe2f2708192c2e02a10ab142879a90b117aec9e02ad)
(br 122
(k 7 13 0x87b150b10e4092381c9c9e8ad9488196c5c1e55b350589424fcfe328d84fd1cbb42d0321735938812648ca861e25b0f12746e8e9f8b93f25e85c3c4f8989b5325089f4ec9c4e81cc9740cb5318793f17ad97c41d1b49c4fc5d022068d94793a7c1b64ebb4c896c9c9f2ed6349216789da2ecda2ec755884fc5cb11418b89a814e93927c40c3d4325)
(k 7 11 0x1daaa89db692d3b49da4c1c5264620499085aeedab109f5a9c497858d461725217013690110137c2c9590380a4d3b27176525354c98a5a84993eb50974fac485936993689398a9f2ac8295680a6d3a10f3526a0691e64f3543c055b09)))
(br 129
(br 92
(k 7 11 0x25c9a9eeab1355265e871da918eda48ad9ac5c3b456c450e22a94bb48d2b527070971da9b4387bc8c9722b0749a04235ee1035520b454d54993822d1b178a89a893d24fa712928d4b8a2c447a8712349b76ca4236531583a7c45c9aab480a6d0e22a8d06b8bcd493aec40a6a768ed91a6d3e6d)
(br 102
(k 5 8 0x51c04ad2ec5690151c5c44535569365da1c2030997a2a15a1b602f791a4c7b89ac5e2aab)
(k 7 11 0x406469f0c54f89f91aec8290191a4c13e71406469b1079d89b24a4069a89135205760fabb4f8ad535269729b079787111a5896b4d0aaa4cab488f741d274fa029d02ace73580ab6470909f24c9a8ad3189f51c5d2e0a48da7117d3f298391909aa2cde41d262c4589f49ea6a710f76293a5097d3f5b26a36c944c93a12ea32ad2227cbb58d2646f5)))
(br 79
(br 154
(k 7 10 0x42425e32ff173170f54563e47d237faec45c91a9d161099798c5cc8d7651cfc51898a6e5e3d62e21d177fc6c5d82d485539cc4b636bb918911e418e5f0946d264246288d2fbd4912e547270738482f88d3985f51c5dea44484c8d36f7)
(k 7 12 0x18a18c92a4c92a8cfa4152339c24498635d91b31527a48a6a8ac509da2c9e02ff1761271b0da7686324d233b4e2bb838ed939237ba6c24c39aee0e4b52e48ced7b876bdc49a5d1a2ec8d976369db0724676bdd3651cff3b64eb90f546cf73990f2368d21f19115369da4544ba2b4914f0722a6d46ae45388d3163629e1e50cc57bbd5160dec51494698aff18a524814b876bdcbef52e54717))
(k 7 12 0x669727519b0112e3da443e9da4d4a726aa4aad1a41c6d4d55a2171541c4d55a6d9d88d2b44d50b8ad246da78ab1ee9c9d4558f7398a4a6aab9190b51a444662244436ae4a79aab4246f716391c551a85c059a1e33f2ac76a461b66aad0a78c836c95db0f7a92d15b46c6c29e320c731a1c3dfe8b)))))
(br 129
(br 145
(br 77
(k 7 12 0x9eaaa17a5f20cb9a089f4ad6b214449c9219592144488c1d3eed0da47d3e2049116e2d53f07aa87697b454d657090cd5b8cd4f8ed2745bb350219ab72c476ae4da0cf2b16a2c4da9f5ec941325acf64e2662f56b3d10236c959a17b3513a2257a46d361301)
(br 85
(k 5 7 0x95a4a53535809cc9e88b235da2357ab928290bd4405165066a2357acd)
(br 69
(k 7 11 0x10b2dc0be9327ea21b56f3b24a8895f2dc27ea25bcee02cd0515345688d3153e41d6f3baa89f2dc66a649aaf656234b70b79dc94568e73580c2456856c858a2b66a85bd4246aa515359589a96f3d4dcb5a165bcae42ff)
(k 7 9 0x12519b0121610166d045ec96373713d3b572405558491b1b509485eb070bd3b5726689926abd84cac2760220d3714d3e9db2b7f9272dcad3b44090aa2a4abd5c824616206775513a5e94d2f4d701135768c5495355ecae121030b03148d266435b4f97deaa3))))
(br 131
(k 6 8 0xad7a973294441ea8d94a4e2349b24c94c46769f21a26d21888f52e52b0b5aaa82276b53b6be9b13f7a9559da2e52b7)
(br 75
(k 7 10 0x109958f54584e5da634dadc13580c24f545c5c4450d4952614691849250912b527277a88b8be835c92b1254095c94a569fa4eb74dc2c93a3e9589b47c5ca6e12337a6cae1a8884f95b3542cb714157cc65557a9b1264187d53d2b4592b16a634dd3642ff)
(k 6 9 0x2530b066cd62e9f1252b59a2e49d2b5ea45e12b716e4a6169b13e499114ec92c2d36136b727d0d16f016694144495a4b0b101a69019ac5e1226c8fd344fc4448c35fe89))))
(br 133
(br 94
(k 7 12 0x48c9591d23a5c94d92d542f87f96f27a4bc6664744d6132b23a9aa572591a6c8e8ea24f0d4a51d494aac8490a3af1a684dd6b4547495c244d97266c964628aaf28ab91331d83a4c7889bbfc9b15ab94b8ff15a15a9795c244761292ae646a3)
(k 7 11 0x475252624ae66a190626a76cc498a7f1d518ad24626662ff23a50e1e4189356abc4e91a4ad391331d9187d2744cc75e29b11a56a0e36856a4d2eb990a2c2e525a5a6e2d4b1a6a7e558915353f518b918c668ed4ba0c928b97693293172a340850c7444a72308b92c52f4d19a28e3b3f1297a92b9d89ba76938ec1d170d))
(k 7 11 0x1173fc235fe8b91726a8bb153f311367f8ff49d353153e3d49ea6a3d503278b8ff5ec8c26a9f26b179884d4e7093d4a4a6acd15a289ea5cc84909214d98a23a9b1362148d2b4e666c266a9f0858088d5c84ad0142a6c496a210b019a9ce1226c80a344d9014251a5166af646ab))))
(k 0 0 0x0)))))))
(br 118
(br 105
(br 91
(br 129
(br 122
(br 143
(k 7 12 0x41cac10f282adad9cea68b083a5883ad9ec478ad2454e504beab092a84996884ea2d7e29a5286d3dc9c06d3a93325b4a6227cd12a4991b69a7313e54895d044f8eb4d3697d1e14d529cc294b2534da54a3c2b4a1a6c35070b)
(br 135
(k 6 9 0x12b0f69594997c349ba261bcc795c549b8b311e53a9556304a15053a166a92758f252262ae6e4ae5e4dcc725689a3cbf0dea70a13d8d2b39d82aeef370b34eb1e8321)
(br 151
(k 6 12 0x8ac2c9b91592892a937b5fd799dcac9da9c4555242d3e4555abf091a1a9253a4a2772595acc3f8912b4f62b516116599fe57131314e929528a5274ea4c490a953e57c68a6522cb)
(k 7 11 0x9f419964eccb478cb15b3b13e5693292c2d7f3727e928bf9093b42cb7a7f4195892a535f4fe26f712b41929274538286177f418f70d9f89ba0ca707b20a7d4eb2d3e276bb0c19a86d84a630b1771313e4c6824149ab054d4c6172b13a244d152b2d1e13acb0c18686d479314ec2d7f27))))
(br 82
(br 137
(k 6 9 0x242ad21e8fb4498a429588f93868d1e3e256b3524a93465f45097d161250420e1f65909474be2a28b2f88cdc1672f958f7122b35688d12256c7c3dc3c65cbda329)
(br 147
(k 6 10 0x1769d8d185cdc2b492b4616414569a30b8f853505264e64c4b70b95a3c5da9c4ad1e117415129d4f847a6e5947c23e1694a45a2cb)
(br 157
(k 6 8 0xb1689292c61f3710f3dc7bc26568f1228790f9e8ab56839cdd293690f50c87cdda2a712915b430b192cae5e4ad298787f5948792b2b65e7321e478571a4fe8912f43ce624a7f32ac66eb3)
(k 7 11 0x95c2c9588b2ed4e06539a6448a1d295988726468ca5972f16665859c2ccb9bc5c19522958a72168356832c833cd35170b3294f93d4acda0e6a71228f68c7c8b865a3e5e4bcab958a732c1330b32ea68f2ae3e256485122ac85a0cb3569cc65a5685a3e6f09))))
(br 132
(k 7 11 0x5fb050513e4de571508fa6e9f2ec589432b8a9f44551347c9acad1e4bc8988f27e6e8fa248f9dc9a92f59a2b2b509d4419760509832b479d45f9538fa0c1dd3d8f90b9b88a9828f9592b5fa7ce6b503dd0c93cdc3c96b1fa688d1564dd1e23d8e2ac99a295420ad662244489548ba5e755990d17e0f3378ba5e2634b157378f9ce2aad)
(br 137
(k 7 10 0x2ac50b2c832ec4be1a8a93711b3b506420ee9d9282865e46d66530f22a25f159b93b0bb2b6932f8682b63f412c49588b568d12a5772fa29f497888a7697c364a4145656146cdcb493fa8c366a4443dc9d1f24e88886b44ad2ced298cbe8a4d47b21e8d0ad59cbe5291)
(k 6 11 0x8d42cb18698e24b0f9b90b8fa0c165358583464a82c2e3e0ca289323aa0b0b95a3c43576a70479b41b4eb0d4a542195620f698d553acb)))))
(br 133
(br 134
(br 107
(k 6 8 0xb513a2b5221c482ac4914fc9c2d4e23466e2a506444d1486b6891229095a245214eacc569520faad6883b9f49f2356315)
(k 7 12 0x47c95cfc95a3e831521dcca1699a8aca86aa6d3aa0a8f1a2cb182598b35593f8b84ba3ccb12b4fd4f7baccea23ccb1829fafc51542b343c742a57653d3f8e84bc7450aec4fe8a8aab4fa4bd3f047aa4b3a78972aaa99fbdc8ba0a688ef2748c4c3464e2c44e4fad18aa3e2b48ba0a8a9dcd1898489dcd165abc1825092c8d9789fc752f2a29c8ab0a948d353f8ccadee2a456a449a92ba6a84c13464ef5))
(br 104
(br 85
(k 7 10 0x11d2269113747d2b87bd42a499245664d52144a2ad70cb489ea6ba341ec73598b38982fcc4b307947c55aead07f599961d4ad8f82a64a8f25653e4a4766eb387845d2c4792144aa446ce44c51144c55aea5)
(br 71
(k 7 10 0x752bc4c64e47d494961e2570f8abd498b5c6b86f0de368e6519d9251af6903b93d55322729122a8b21e93a3e733aa944454a2228aa96624548acc5ae7ad84569322b48ea4e99328c1474d73a85495aaf0459d55ad78a8c10a160a632715250933157a8a924a4c8a9576770f0eaa993b4c6231503690d062d92b39c9d4b37)
(k 7 10 0x1251ae7515e304a54fc9c599194748ea328352c3c4c8f55084fa0c45b5d5a292a10b16ba4c9f264fa0da3aa0c891f498c5d4b15115588b31af155692547443c5542224b31ea57c5532106aec3c8bce4438af41c9c32cd72cd0e2bd06444fe45c554a65)))
(br 89
(br 78
(k 6 12 0x43caec4c92c5c44c8ea27194adee87a4208b2c8cab14c5218b88b23c8954a948ea6292a1ef511624aa17e92b23b4927254c961e1951322e54a9642d7)
(br 82
(k 6 9 0xa4cbcae952a487f2d2589430f8b95d43c87a2ca49158b9fccb3715248887944a9246a645487d743686f44aa6228f121448893f88724243e22895482faa522ab)
(k 7 14 0x514e74195bd48e8da1966a911ae4887f26a915591723a8aa1349484095a336f84a2b373f86ba13374f9092274597cd4e6a125e9b937245133d45561ed755aa44493250519284ea131288c28f2adea090995328b6b8ab156551564768a29713475199a9944651e55bd522ad)))
(br 84
(k 7 12 0x25f1314252c7c56a563d4a58788e9eaa18acdc9092b16295a2f378ab5c142f52963e08ed55459f9d42f8759fab6263d57e295ae9d23e0eb3f456262224462a90a25aeab242242af35e9a5567e242d75a91382895d348ccfdea44c9babc50bd4b0a6a90b5e2a23295a444dd1244e3226657110b21b5ae3e828d051992c854a8f)
(br 79
(k 7 12 0x454262ad2963e127accd48aa6214aad84c5e6e8315a2b6622c43aa84284ad8bcde2ad71ea5f80f4799294a7aa0b276584962f271124c4f252c85ae9d1ea5a852d24298e66d127529156bc8402f98542c17a850c55ae2128e93793d64c148cd4ea1ae285ea6d4c8912127ab0448a9448cd60a8f)
(k 6 9 0x8493b52cdc9fc4cbf115528ad295564c53ad70ad2d4a98289ce3ea54797e23e8f89844d12ab226ad0713d91344a744495647a95af21))))))
(br 123
(br 137
(k 7 11 0x1eca0a242b48f90a945291e22e7d2955a970911cd42485290b23ad042cc74065889fe96914e8a7cd42866a94bd4a2a524a61a0ff4b9aa455a4c52128e8bcad2903faae7f4b52acc8f8a1234ad10f3d887d751a1ce82a59490f166ad86b4496a4288887acd564ed35505114782367f3b075235ea2b5233511a284ea7ac761aa9)
(br 132
(k 6 9 0xab2768f15a4bc3447e1a1830da18752fd0d23e569f1434ace61cd3322e4365f4b12220ccb39cacea047d4ccb399572b52acc6089d97c48acd5ac7)
(br 122
(k 6 9 0x14b49c658a70ea48acc48b2e972f15b53996939398fcec479663053b419972b166868b3638a512144c342fe4214b218faa48f88faa4a786b44c79d84494a60a3c434c79da0c97ace570f)
(k 7 10 0x1b54e20e5665c3456a564ec86cad1e53996434a7c5c156751527ba7ccc3a83ad543ac661b2b598b318e59b2d0f1d0b39594f4ad3b8b92127c9daa497a2eb30e652ccb9388fa3e76d188855acc344a9418d153cee1ea5))))
(br 135
(br 122
(br 149
(k 7 11 0x97ab4d128425ea9153154788f11e9968909509b45488faa49f508ae95263cee422b68d284992ada227cd12acc72768289083a993e23d522a68f11eab68a9420da24bc6927d1ec1063ced53459061af53358feb3)
(br 157
(k 7 12 0xa508329ea73914abb45429d122253a56922275830d23e44a2a23e37c5441a964223e2426db0a3c15cda3d91f46c367ea911647c1d48d1b5530d9f8a12662a0faa16087322a8b2ac22cda4dd068f52b4496a42a99211493ac75562b61a24254c4c224dea74eacc15b15304608835687b54c7d1e122ad27566c7)
(k 6 11 0xe65f9ae8b176a913226576d11161163dcfd52495669d18259a0a97c340a23da0d5a59b1c6895315344b45ae1524e93349292296a72559aaca093f54890aad662ec9b94a4b51aab688a4cbe1b13)))
(br 132
(k 6 9 0x15a750ab908a11ae712261ab521a63b041cceab304466e7308955c854e4792b4f89ba42959cd66a5)
(k 7 9 0xd114e232912c566a518e2456623c59aac4194e59ceda31d122276a10e655a449d5993922455acc4ed1e475431568b5c296ba2c62a0fb1522aab68c4c4184a54ed11293d962b3528c712260c3452cae4e152449830d0a9488b152acc4694152853966a594a1ad18989d12258c34122ab528b14eacc224b34c895a3cab52b45af05)))
(k 5 8 0x4fd3a8aacc94956d116a8a9670904ecfc4893b2f598399768acdc22c9156844cfd1aab68bf50d)))))
(br 85
(br 107
(br 133
(br 101
(k 6 9 0xa58ba0422b4f5a91e8f9211214c5131757a544a91558a7c294fd4292e132b52969e06350a147ea753eb3)
(k 7 11 0x29452a240ea3d8dea587a2c4e61e910de4953e0a9a08899c9bc929de1e9d21a549234542464623e2aad688346628aa3c408f23babc95c3d2abb07b4593e48454c5454a951e1c4485578fa1e4851e8b2263895b44c7147aa5120775891798a427b26290a252a099268e25552b4f222526430f0733893130a7d66b5))
(br 123
(k 7 12 0x434ef2cc0f7219da1a1c6261673321a225df3b889231df131630da584f9ec2235321f4177a241ee1e4faccc2464989662cc9f91c25111670d4289d88991c85134342a88952c4552b509b43e764250d2671143d12162a9c3d6608948a3aa91520f7254884d9ee3b0f42646c7)
(br 119
(br 132
(k 6 10 0x2ecb308da2f314ad2a2ed0ab123e8d858c565625d155dab44a845d4b98a340e68d17128916635311b4aede50d1b47ca3c4e97414482662e73215662348b9c51111a42ac62ab5)
(k 7 11 0x121246c708f9ee7647448d6636474919189723a79236915dab48e91a5daa4254853d84e95242acd238da2ab10b39d9158b8588b154d1646b511b08152c5d96474ad4551f068c76862248f9ee770f13a4750a8ac6d8e11d8aa84a08f69511d8aab454d221ed424a92b40a9576fd))
(br 135
(k 7 10 0xf6a52a43386b3da449c91d1edea9d152245a22c52a474b18a8ad2550d15a4ab44f6254a952aec2c61a1c4b14a96625486a2e8907121a95ac52b2310ab3848224711e47b9d8950ee7b91c85eab51438489cb444ad050924214e82f544833a4448b444e8614ad044c8814ec740e7094a8318d69142ac5664748d2c62a1d4b10a9bd67242a749dab64ed23a4ab448d538fa54f6c7)
(k 6 8 0x8b9a31f0d15d88b25438acd6b3f12a5d9a213a275973f59bf425445ad64248e1a095918f652d12b58b96709)))))
(br 119
(br 132
(br 139
(k 6 9 0x2c4a5153235122648727d662b465cae2a2245952ad43a84b9ec9aa928d568a7284ad4f90f0b51d485a1a7d0e11a2355b35488a707f46ab54ac1)
(br 157
(k 6 10 0x4dab58e7b1432458e0e72b14314e9b0f2b56a890915688715d6ab32423a88f29cb23dd964dc2ca9d76a51224789b23e8e26ccb14a48a3dee2941c63e8da154e2349b2458e43d0ec1)
(k 7 11 0x569771313e5d95b1b18e25cc74dcac5da565a8b54693e58c4421eb54492e23687a1d8226e8daec304cb4bcad4b4122a29ccb52c745d85dcc63616a9f1439bab51d8f857cdc39cb61e3046399632ca1609cc3058e9b0cb4ba96575328616a52c852d879151124d95e52ad439936c18f85dcc626137152943b91e1dd424db065747)))
(br 142
(k 6 10 0x31c2a58f230cb91a5c4d8a913b63ce43a8d653c3d22b3043acd4210e855888152853a95762c44d4c2ad638c713b3104ea6d8f230ad328cb3aa5d1568bf45685555b3dc8d3621c9b5992b29596f7)
(k 7 11 0x952153efd276214954893f030a93064232e223052516a5dc4423d6a3dca7609772181840b0446d1953aedfa2069110353aee62a505dc6dfa254b52961eaf1110ea4388f52bdc90a229892152a3487ac56a129a3a830f0ee2b8773d87746ab4929fa4a60615494d661e87090ab51a43c90ab682a51ee4b9464d5255889746a4582244a54ec1ed2252d1d7713)))
(br 123
(br 101
(k 7 9 0x3d440a94305ea25c46b05360de19d028f52cac40c47acd0e30612305ea20495529d411a8ba0582136c16384796209e8550a1d662cd4b1d047a2f1d6092a42c4fe1695c7454e3a5f6168f598c11fc8ec7d8e91)
(br 96
(k 7 10 0xc723e1432b8490e21e267710e44e0621d3e8f11f2730f7a90fa089158840e46f54f8911029d0ee8b9174f98e852963aa70ea1d491a56f54f842c3cf504f67ea142c744d4858e88587c4d0e43d250eb0915a2a6a14292b3ac7447c4d22b323e9589591f63cee1a13e47cac27d4292c7e0611a42b1d2103db1e770d2129dcae1e1dc47c0c3388ea82858794110b1d47ace269b)
(k 7 9 0x29c2828987c4c50490bd5098793eb30f60f70f4a9135493e07589a3c95a7c08f30d06270f59a6c11390aa51e43c7f2268f5994ea509156844a454e15b53e1e91091256734ac244ae1ef559829a2487acc43e9e1fb3b8f9ed36c7)))
(br 135
(br 99
(k 7 10 0x4540ea8ab44c14dc7424491a5673568890b139c8c48896a567358acd2b0915a0f69b05f3dcec1ed3a56d054d448ad12ad18a84e90aa71394e90a9b608912544ad044289d4097f48c7454e66a39ed66f5)
(k 7 12 0x8f10a48acc9b09b5a89b60842ad5670904dc8c715a81d66e95a3c42a6d8242c9292b4724a7716a4aa1d66f508aa7c2c62a955aabc8b93750e0668842d056629440d822156652d04ac922b1236261668ab463a21a891629521a8522e4f61ac114a86aee1222a0a3233888d54c47d05132124652aec9d93e4e53b8684dd4d4127e06272a568b0446c2e90b234f89521682274858eacdeaa7))
(k 7 10 0x5f305ea4da7c2888b2247960ab41ea424f52bd4d8291048a5448b444492a9f65abc539962c4fe4f94729ccb1822f8c165a7dea51c92d4c568eb090ad14e910ea92a6ea617c8a9829bafbd63ec708d5295a15cb12352214e8fab58e24a2150eb3050a147543b2c5a94353937599962cccb85c253e24a989314f84652b319c89d22aa18eb2d5f17)))))
(br 79
(br 133
(br 107
(br 90
(k 6 8 0x1ecb311759898c5e2b3723293879296429d2421b6624ad378a92152a3c8f96d8c899988a9909318bc6c1064aac62a0ee7108ace52ab13d8909843b9c5670d)
(k 7 10 0x26e5694a7f29652a44ac9154e50286897ab30526e92a63172663685132494fd26ea0c6d213aa2e9d26a8a840c5d4a27298c5ca0a33214e88510b1b08142a9445dfa90a756645c4294a8122b0d22e45c52c164e9d58b2c0be855888aa2c3aa5c93a128aa154247497d14f55492f14c42ac4588f29bab61a21443c5442a2aad0a12362aa9479234c468c94fd21a7aa4a82c9d210a697acd3abf))
(br 87
(k 6 10 0x1170a141c7c5abec8da6e13798ad62eb328e9b92e28452b44529a234542811a30d095414ee449ea1f47968a764e0a5256634f4dc4a93952a050d12a92a3a4950593a762ecb)
(br 95
(k 7 10 0x14523c4953a24632e7e1428560c9e1a182508a92c88aa84c19a9d40b64d408a13051e86a166e08f429355acde12871ee2047725c3acde9e0ad60a3c8121a9d9389721ea392e1b467102979bd3c688a14093b273e92f14327053509833701d633615489a9d542811ee9b9310e3711a2869d50593a74be183270da1d583370a19ba04344a13066e284c12064f0d2750ef5)
(br 139
(k 6 10 0x4dc83294424958569a31d4266ea541b045a84554242a1ca58e8232568823b9cd6b3784acc4ea122049d5289110e4ae4e50a95821431d13540c24415024ec9d62cb)
(k 7 12 0x84a547abec3d67e1a250bd62a8f26e478a122a8f7a88312750a3d4ab51ea49c874190928e5649319c5f9bbd45252b29b375291d4e5232721d1ec110e1a2879b92b16b378494f03464a9cd3d1e2d4e667236877aacc1317aa3d0e23d4a1222969a0ea7321c48c9e6e8f121529eafb608849d48494d07ddc65675265ea730b5a2a1a464d123b599ba1d66f7)))))
(br 139
(br 107
(k 5 6 0x1424e89d2955e46d0d58b2c454b38d89187159c6e1ab5)
(br 132
(k 7 11 0x2355a2b56a454b55fa2c8a97e599832b22a4288d295828116a214b55f966304b318212335b8bbe962ce570d03aa2b43458ad22abf95b1c419150733c94ab516a52b054e13d81ad566454a515a9eacc4acad9a839ad67ac177c6c4a92b4f54a8685724e3629606cb)
(k 7 11 0x5ac6d4e59857275970324a23e368bec74a856b1e2a2b4b35a90345429d82732062ccc190a748a91a5a8d116a9329cbe92c6d4afb14e06d7da9c92a0686b2d6232c4164a4150aa76088a96a49bed5e0b58da9cef12950894a84ad15aa760bec13d82942b18188d93ac1236b17db2d4b270a5659668685fa2c59c6e1e4adef1d)))
(br 145
(br 119
(k 6 8 0x30636fd16a304b552c0c46c94a6c58b2e064d47d0eb4508560a461b2710e49e1a21d0d59886a6d7f1d01c4a9a2ad61ad7)
(br 123
(k 6 10 0xd713af5081bd4428eb095994e4a536c1081bd4d74ead4214e614d1d6b6730be399edea26f096b8751425aca536bf15a0ad3a8a992a6e3a1d495849aec7)
(k 7 10 0x8b1829b212cb0b1658a94db1c4c50d93839c7c9394932e3f0d196c71165d997378489bd6cbb23e9b08b10d3acb7aafc31d0d4da3a14ebb2cd1b12ac708716a75a189b075a1aee930d8483dafcb311f538a75f9669d1664a93d538bf2ccc1182bba4c34495764f45dd3d4e2ec4f69ea759c6deb0f)))
(br 151
(br 125
(k 7 11 0x9290e40c4c9cd1b538c111eb57b844606908878dbbc2d6222d632f75295f3123282a8a1df191823454b0f949353be37271215a9216091f5f860c7e0a094bdcdab50dabf2be324844c8dabf11b439ee2154eb313693b061ef5)
(br 129
(k 7 11 0x3cc8456ca432d1b77a1c4388f4c8b514a5aa3c5296a579498e9b060bbe3614aef2fd762944350ac10c177c6d362c43e92952aecbf65c9c4598265899415362cc9b4acb57b8b11155088152aec428ad529152b4eac111639a8626d26b57784dab58e2b45689b46c544ca14398bb43ad431e57055fc244d8a726d5a22d1b4ac9b2364da9d6a4aca710e29e0a9b6084da56f75989298e53a6d7e2fd96f5)
(br 123
(k 6 8 0xa710d7aacc31cb53db5c3058e2ccc186a6c7791d425664243d9665ac35ae31c599822cceb0d4dd2c31e1e1665ab5e1a1aeb516ab3949332b)
(k 7 10 0x2ec344c7a1c7486a6e5992131c2cd6b0da1859a6463c1657090c73d96643456982c74d8c1182a72b653ace36304b30c14db1e56f51ae8a88acae3a14abb0a1345771d35e362b4a12c4c1182914742cd6ad78688108793c344089398c5d8d75a9d61b4b11e4566e4dd332b0ea438b54cc6e12ef))))
(br 169
(br 135
(br 122
(k 7 10 0xda4aa3c8131c31df695915534b339a4e5798c20c9b5687912741a958226c4554260a3d76304136a9639ed7e3dd667514e479155a847c547b5f9254ad2d59a649285fd6cbb938a0ad4c7136c18f84db0468983251832d1665398f398d8bb2cc2ed1e3b8c741b065705)
(k 6 10 0x31d128a9291254295936c15829b0f614f0560a445a976495294d89b34447cae0aa5085599828a94b1d18e4488f2ed4a214538b53baed661767521495a9482a6d8309))
(br 129
(k 7 9 0x4a48fbdca7912ef12931e3e9b1159b856b1c82b0429c77398574dad63f091828a854c54cb639217b8419d4a911b39936b509b36afc92a0a0e6833ab063ef508f8f8a5778a531c2b5de4154ec18d8772fd761ec89294294a19492582b05362943d94ab124a529ea4db047aafd9727)
(br 125
(k 6 9 0x9d6598f1f0a715ac78f88aa36ef232f752831e2b371331f57cc42bd37639ee0f6c70c7368f660c1463c6c63c563ef5)
(k 7 11 0x11d2bcd715f1515e60c7c14abb8e83baed5e6bc6c1965d96b4d4544a522c1938d71ae758dc34608b1305960753bd0d7630460b2e3e09526ca152aec1ce2a52ad41cceac19592735c3066a751625d96a4d566998dc247aa122fcb510d5f96a7b6b835d6a2970d5f9ee4e35c2cdea2cdaf0d16a609664cc2656f7))))
(br 129
(k 7 11 0x90915485de18c6096b298fa94888a7828890852d65282b046396a7b4d865d151b0b547996304bb538348dac14d95b2952c9c4d9824adee4ddde1153e88a9d536ad63c245098213760c85ee183154861e24f0508220c3da6cc2073419d582ad2428aaa58ef5)
(br 125
(k 7 11 0x14b190224d19ba95de63c5452c7c31cf62d66246c7b1a2c78a9290ef94c5463c158214f052ec12a53b1e3282ac4c1488183298abbc346530f52c9c49cf7152c78c809643cfd5260b1e360a1688d18fafc0eb713455256982c78a88dcfc59a2ad1068ae28910e4fcea7b5495a60b1e1ef5)
(k 7 10 0x6094a35e2b2b00e67b3ab063e1423ac5450976a50eac195c24a5a12474d7182318b52cd330995bdc1ea52966735d8f64e87ac54c107aaa4ad4d90912756bd57e7b6385dc244953647e7e2a4b52ecc10873d8c6b390bd6370f))))))))
(br 73
(br 139
(br 107
(k 5 8 0x4c4a545424f234561aef0ad2c47b91a2a20458c349d85afc548b59ed62c7)
(k 7 11 0x3bc65868c950553b0443d4e65b1c455de638455430b5f82c4a17bb2c32deea7216bf60c7429d8211b87a9c2b4e6ef5a8b123a87a9d8e2c4b51831d16b0f060ad5153989ba2cef1de6386ab57f09094a370f5389720c4e4ad43d16415a2a7608b14749729c58bbd96a521253858c5456cc5f643cad7798e1ec85c742d62b0f2b57eaf))
(br 133
(k 7 11 0x1768f869a27dabc3458212552b4468ac4b565bdc4de0626f031171d43841ad4a12b42d4ad6084795a5dcdd430d0bb5093ad17a8d157afc3f91586858c54a512b2122a4091ea91314551e24e952b52325e4ad1f159bb445344a857cbcfb1558858c554d56c357615a48c2f8f71558c3423c23e2b375088acdc8ac356213327215234eb457ed7)
(br 151
(br 119
(k 7 11 0xc721abb2062ec9186a2a0874eac43de56b51035aaee629b1033dd6a1365711965a5d76a505292ebb7e82c58e49d7f2386c740638a94b1d2456205947a95155a88aad55a15a4aa942b4b547c9c1f5424355a975dc244561a1369dc3412751597234ee1a84ac58e2951516256c2458c3576d7)
(k 7 11 0x12a304bf7ac84284b11eac15389597c43a2c9da9d7e2c4bb6bc343d49b112d7548af424328e2415153e92ad75891548c7a90ac153b1c176d15f829d4a938c17ac861efb21a43d0d11f2b5a852deaa734582214123096593148daeb110d48daea963bdc26cb57b83ee4e7ac3c4d95ab55387a8a29b21e0da6b26d22a76384152536c3cbb1773107d284b55d95b090c18789956bd57f03))
(br 145
(k 7 11 0x15a5d9ea0764daee4ebf0c74d94e6b91d3d49b8b256c242c5a2d75fbdc0f55ac3486c6d4e15a58c35ae4247ac0c50cd71f8d73da4a53c357e2fca18f6d713626daea90c14da36a763c3c658b12d42d606878ad2461b274d8b552821e4f0d0fd344fa0593aa6d52c716250927285962849d4dafe3a0ee2bc9c07793b2e1a4451d1370d54b1daeef)
(br 119
(k 7 10 0x5895e5d97e56c9c5d8255630d93b5c15e489aea9638ad5f811f4d87abc9586723c3391f4d87c256a891762744ae1281b1c425965dc6d6240c4197711177095acc48d9ae445194ac8d91b888b18c8328822ca3e430f5a9270ce2b4cb2bcdc87b5d76a5)
(k 7 11 0xbf11e5894e4ac2857656bd41eb0d15a5dc2583275fc0c86847c25114356a29c84b2cd72a58e29c53d366594e3d53747c345382b64292d3d1f03608ad35c848832b60731093a3af58690331e12c15fbdc4855e46c8f2428a9630d40d4e25686b5d760f68ac35035f821d7e2148b53c3449dea484529372953c0d82090bd51229caaa6c90b5c3d51a8f8aaa435e2ab108e9ea8553b058f0f))))))
(br 88
(br 133
(br 107
(k 7 12 0x4552a4544654a8122b0d659a2af1521318da649891b8aa55a212f1f62a9512a9786aec25c9d5488108792a75a215f4bcc643a5e1abf0bf4b9173f84bdee8acd430a2b17438509a24aa1c5095b453982f97e9708bc266a2fe8aa10de45d0e3fa9495408262654650f2f29f170854cb46362be82a1456a448295932a561a55d2f46c4bdee879ed3ab3)
(k 7 12 0x34596434fe4b844c7b4894a7f10f20489a128eab2659b8a7a7f1d86a1d66f71152ed2a49ca6a2a7720a4e54a455394a93f4c5153bc5d9626e9522a22e8752893a0cbb4a89cc5caaa4a52c9d3acb68abc23ab334425ca19ba050d21a8b89fc351765a750e25c4eaa44093ad10cb1ee7e4b88d8ac355ebf))
(br 139
(br 67
(k 7 12 0x7797e3d87bced967da362942bdf73114b3b9ca0c46d4e2cd8e434a52bc57d1d969108ab2e6e294fd8da1a18ecb7bc743ed2a638215831b5384a94b3b598869ed1d21b095fc3c63887a7e8a8f70d9d8772a4a731e364248d8a386bbd96d7)
(br 61
(k 6 7 0x2ccef1de972fc5f9155692a3eccb2cd22c71a243c835f89124a7d9229d65abc8d93a4f58e31e1213aaf12ab328e1ad7)
(k 7 12 0x10d204c7539462fc56a5c5692aa739c2446d4e21aa7658fb32d8e9104e676cb0b659c6d4ea505293a8343df6af0cb5791b32d4e4ec82c6c42b2d66d70a72fcc721e569ce12304b310d56a5c92a0a4aa9c24aa77d92765b1d2225c32c339ce6e26292a7b3b1cd278da9d4a14e5f9073b46c528838ab2d5e16651c3451cac98a2a52946539671b146828a784b2dae63)))
(br 67
(br 145
(k 6 11 0xd14250d09baed7f03109124a1a7a68a1484afc5db5e1a35d8f0f20643cd76883db5d8ef7026e1b132961e32d2213a0ee8563bf428e4e4b94942c363a222c707d8a8b554c35aeef)
(br 157
(k 7 12 0xd125e9facc599a218c8b1ae5397f3f12ab3868bf35c4aacd8f0f26e27f19147152450f63bec26ebb43d7f032064fc53936c1868cb35d8ef717e40d6614b1114b1d465021829b2fd3a2fccb1ecb309b93b061a29c52a6c52b2c9c90ab314e43d36c18d84c93acb1324eafcb32126893949ca98ca558eef)
(k 7 11 0x43441632b334468884909adafcd76390935d1386c3c09563a1a7b59859c35361a311143489af0d65bdc84a1a42448a3a6bc3666436264e51d35e36ef0ef8dbec1ee63acca74890d21b095d8bf44e1f03)))
(br 145
(k 7 11 0x86afc2ce1ec709b5f884accbf63bdc32c9518eb34885fcec994d89752bbc9f9a28689b344c70d63f90d5dace1e264a2b444c946c77b825cc625ca30d77b5c24e9b5f8916384bd370d21b1b14ec78785192e53a44a510d4d94a206c7489444d92299778bf0a784b1dee12e6321a2ccc787c2463bdc6896631c4e90ab387c15ae6f)
(k 6 8 0x26caf21a7d9debf1de97081d150d4d92ef721e7b8f76882d5ef4d09b2ce1f058690d77b5c4a95a2cd224955e3bc4450f4cbddaec7)))))
(br 82
(br 139
(br 89
(k 7 11 0x8eca497a3a8708dc750eef13b9c87321c574883487321c6f97cee1e3463aa711d84854c6e1e21c572723f9edf60d14e97c8d93a1a29d0cb19e72813790f4f196204ce1fcae264fb43cde16af085508854089d24a9cc6e0a10f394541fc878a86fa9a043f92143cf612587a72d137a748ea2a9288a90b6998c6e16d7)
(k 7 12 0x68c2c85a4448891858b0cec466770b408571ec2c92240c2da339102509a224440a86124dd1926ed185c744a93940a0a24e466728185b5c6b90f35d5e3bc879ae8b53ad42b5de1f64a596d125656bbd2e1a22429ec3d31424af651093edde20ad137d4c346728786322d5b2f4754ec1))
(br 133
(k 7 11 0x688a95a87aa568f049e6f2547b44b5659454dc909a25a53244cc62ba3c90921a28cb40c57662d19ba1d66f71276595210f375988706743cdc4fc2bd4e4ecb68abc5a8a98958dc85760fe43b443f83dabc6fa98892648710ea990c6c9c88ab469290819e6f1507f299a349b485750ad14ae221393dabc959bea6810fe484578bed13d82664a90a36d137a7566d7)
(br 145
(k 7 10 0x2b460976102c12ee0621da2176132bb8d9bd670f0bb13a4091b438812748daecf6b387b5c5384b93653b458235c35d1340d0f68a1d66f7044d5a970de4ed2743a6c5691b87a9d8210e9b1aea75a8879ae35d1d27a1d66ef)
(br 67
(k 7 12 0x2cb033458212981a9d760cf2946c8f1ec68c75670f1fa242bb1021963a3dace1ed727e818a9107035abdc849660cb2111e8dd048d5a91311b4dc0c93a37092821ef294dc3d82ef166689f61825dc84d1252144a98d881a494346cfb908fb68ace1e34487911152fb9f8a1c44fb90acdee3049eaec4851159bde060d189a12911366bad448a3a6bacddf2f)
(k 6 9 0x68abc26c4a55a9760966252975dbbc7796a40cb5659451f7292727da0654a3d66f705dc3cf759835c3cf76888daedded7)))))
(br 133
(br 95
(k 7 10 0x21caf4d46d10e8b1ae13584ad50eb306d4396657b4415259b45ea2cca94392126eb33455e2d4a9262d16ba3c2a5ea23b37438bb57890a84a91334854520a85a49114266eb36ba044c4d17a865166ad43d5e2cc810fd59cc4988b392b445ac85ae9d)
(k 7 13 0x23d6a23a87a1c5aa3d66f716a0f6952a491b45762744ea374f2365149aa431b4392e1a2fd16b0912139d151b2749e4842766240a4288d1448535346631b37cbc95a4a0de9da4868a1e6f0f59b5c908951a28f1a2d75d848976d16589bab51d24a4266f0f0e64c5253b92f4c5253db5d66af))
(br 139
(k 7 10 0x11d35c3bd224750e2b55e1cc8542410b1b68c15aeb310f4388da12b36b8778871ed0959c3c2631b84b5d5eb511d4387dab44dc7f1ee76455f70f57842a2c7b6bafc3ed4e166f78e8bf29c48ace1246c455253dafca715a87bed5e2bcb329daec7)
(br 145
(k 7 10 0x778ef6bad468829e1ed16baec345ea778345525dc3daeb305dc0dea3bc8ebdd366bafc2cca7848b36bb1c4d8f73bcd718f0f598b3152d75a84e84daa58f0f5f92f1a2d70a92ce370f5da1c7b8b51a2bb27e4bdee1ee7312d37aee1eb36b9de0b36ba046b868b5d02f73bd7e087bddaeb317e26dde8eaa44269235d2a474d777ab58e7b)
(br 151
(br 61
(k 7 12 0x4d95e6bad4439de21f292128ea1e8f7b8426c256842c15a31313a35c3cf76bacc878d1081598b368c3dae11f134242ce361671b84b5ddebb1ae21cd75995235da22b493c3df677afc2670f40c52daef7598f717f0f54955454953dc484954dc0c8e9ae84bbd5ac7)
(k 6 10 0xef35c9b54b1c474d73d48198e89206688af63c561ebf1032a57e212ef6bad422b0f3eda21525aafe06bb09a35c6ba054231cd718f0f6892a0fb47c3c87a2643cef8db5d6ab3))
(k 7 11 0x44d1b43c87c546b90977acc3ed0343d7e35d6a13f68c3d035d8ef35c889a290c3d66691ee6b9032ecbf0612ee5248636b3878b37789135c54c3d8e7b04dc3cd75a89fa2b0f5f8a963a345f8bf778652a50f3dd8e236ef43d671d)))))))))))
(br 107
(br 133
(br 89
(br 135
(br 92
(k 7 10 0x29f250af8a8a58e89c95ea8d3e4b1722a0ea2849d32d54a0a963aef14224c972748aa8450c948ad84a6474ab284b50a1a18ab25ca1a7c94ef49125454ee3f8654b8489cc970811d4a68b558a4a4c499172f37839a745596a37a2cf6274910a555a2d6f2b)
(br 85
(br 104
(k 7 10 0x2843a8898daa48d91910226eb20e675a8c9452ce4ce911524dd416689107a819c9193d43a88aa48be2a683204de3bc94e69d105446569089ca96323d44deaaa49d444a7254a963a1224e959549742a4ea1bd3a7314a4ece64a2b49da962a8b)
(k 7 9 0x27843a84ce851212090e1d55210b5d143494855a8b0278aa71a49fa9d10a46521b6833a154a4854d2428c8639ba57411052550230d2612bd232928a1c953924a9c9ce2e26e414ce562544ac6c9d1258da9642cd))
(br 78
(k 6 9 0xeacd03a87538d257eb7232bd16e5ebf420e4266a949288bce42795f434ed0624a45e3ab1264ded1)
(br 141
(k 6 10 0x6f1194752537a949912552c848ca8290a2ecd042a0c929067b141829bd4a485254cb44449320ce81529194e452d0488d556abd)
(k 7 10 0x2b4d110e4951d68a64418cd4252ebd04cb450650adc5d895668bb5891d4c8cd5296e295095e88e9fcb72440acfe5751545a94216b28ea65a26525e29865284a56691919a84a5d7a132bb5f88ea645789c9bd16a5688772bc97097a499c5d867508995f9ec214975e832abc976683dabd769313252899295a2669bea681)))))
(br 141
(br 85
(k 6 10 0x45ca93344aae4d11a26710dac93710a688569a3379a8d190d0c4d53982c5ce69f1224e90a548852d49d0e243af448ae4e619516ef)
(br 90
(k 6 9 0x1314850d9793177aec4c511778cb3be42a5095274a53f8a5a54448c73720d5e2bc7f14b3f9065721ddebd132389214c4c24c4578ff4f263075c9312bc509cd9a9f)
(k 7 11 0x15e77a944e94a9f15577833bbd4a2748526e734faf4578712bc45d627f07342b453e254a52ec2c52a5293ab92a2a08bb26a854c9152154ad137c144d4ef438fe1bc7f5c87f6893b4157623a8cbbd214145466f1752857b44918ef246578ad39cd66ebb4c89a9a28507a925aca15a245d9a73137689355c9fc1a3354962e82abd3ea1)))
(br 123
(br 95
(k 7 10 0x1a2af97a9309322e6a68a643349f5096222c854c90924292d157a8124a2c49912e42a4e66958b117a3451d4cda66f0d162498cd25c9f3a925194b54c83466f194843459aa2c957a9d08b3d8555029d2569ba2ca0a469ba14ceab)
(k 7 13 0x14a9f0754eb341d53a08799bbd4acb25e7793e0613a8ef32d157a17a652557213acd11258877c2502bd8ca5c4e8a2b3646024ccb1d49519b4b2c4d63226b6992b466e28a4ae6f1d257255ca844457a4853a54521242bd86895a7d72b526292a3225e4614c959ec73b7ab2494b90979bb2ddeab))
(br 153
(br 87
(k 5 7 0x6724a9915a4e865a0d4a20d7b1909d5297ab515a0ca92a057a4953726e92a0532bf)
(k 7 11 0x3bc26e9984a842557a20d3225f514250eb509bc2526145a8c3484a0532bf037ad65e0bb9b972a110eb5779070184ca999ba1c2b61a17d25232aa9c53a9ba4c1c53ab72868c827d0c27adc679baad7e8b049d45963345aae507093a88991729384b2e9e52490a750d17ab9978b910d5a996991962059a4e97293246929092c4818caf5de4348109d97a4ca4a6e22d5186a1d7e97))
(br 93
(k 7 9 0x58c34828ef52a2c8294aaf14a545324dca29732f82868a657efd1234c88b2bd022fca5ad51986c848c9199886f2fe561455252f054665e284b920ab12562863a992f66e26491a04b912617e9329cdc5897a4ccbe9709)
(k 7 10 0x24e5e8b25e44e429d0b9a797e7784e9723acc48ea33374f94f524a29565ccd455a3337ab8b9242995265f090815e892a128acdd4214b154856a45c932648caf45c9a2344bf4152652c546897a528995f89d1330d5ac8696af))))))
(br 93
(br 119
(br 138
(k 6 10 0x63126b91420c6970fa835894a10d3ad3c9bd35271923618d624353726e8b23d6eb50509634d4466e4cc99a4d730f08dd2d374194b89937498329a24455b3711657c3e86ab)
(k 7 11 0x50c6495825686ab92c3c9ba5e4dd25878630a29316a992f66610f3aa4c5acce9a9716221417e8690a36955588da6c9908f5e93255a5d6b310818c8ab2d420e63198d8ff282ab13141a3655c664214d3ccac5366e20667192d211b41927699da671d041d0d028d94355c948dc861ea5))
(br 94
(br 75
(k 6 10 0x6115e84ac42561218d4a4d89b98d5e8125e578fb0d23c1f495c26462b50f2d64214a51204b18cbfc7f9098787b2669199d2a44d1eab)
(k 7 10 0x93abca512a918ad24288a554b0f0ff4d95246c48e42ff52893c1ca582923121328532a67b40a961e8307fc1d3243c46642ff52852a1e48433cc5fe8320e3fe46714d90d21a7fc1d2a20c41c1c4ccc51eb5092d0e1e23c478794a97e620ceff43c0f2ff2fa564607746e621de422470f889e44aa054aab))
(br 104
(k 7 10 0xa910ab1092a66470f13224c8f2365262a7d24e8aa369558c140ff4d96341c8caf4c91d41447c5419532415268558afc3fe424660e24f3709990bfc4cc6e460408a28b4996f3746e2aa12422644dcca17ceaad08dcdcbe95988509324ac84246a30f07fa0d324892b1b91887a2c9128450b343c922ad10f3b87988a562aab)
(br 134
(k 7 10 0x588995a97f27054d6249c9c2c57e22d6b33a6a5c4e5062fd05938bf15a5a8b558c66670716a498a79dcb9558aaafcb514f3bc65631515a548ff2fd562c6938872ae666716a829571b5883ea54243635457e5aaa53323)
(br 84
(k 6 10 0x2bd6ea12fc47962b511e5fa1e53d0f2fcea2852a2e56aab17e284b1264a1aaea253c50a0426642ff1424aaacce2d45aa6420c9590aae372317f070ff8c88c92b2155846cff41c856aa5)
(k 7 11 0x88a9497081529630524e2475187845c3e0a21e83a4c87a95fa58e124dc58ae62aa1222988ff18d62b51314551e425fe1eca5213232231587aac4c4974555a49515508ad08344dfe87a64ab5a82a6a5a9a838cbfc16f3b41a870f5284c8652367f9e54b0f246257234c91b3fd4aa12623fe46b5033bfe462132b2468a94b4387aad2b21))))))
(br 101
(br 87
(k 7 9 0x52aac8c96a266ab4ba2b0d14a449020819ca9458c560a8cc5c5088d5591f1eb3722f1922a4364f0541a7c5288316a735584cd4a106ab8a9942ace62ae2a899b8a50b5559cc9ba7646ea651c52ceec68308352cce32ef)
(k 7 10 0xa109f434ff059391529448dde9b22a414a191a7c8aaae36085295df192adeeb10ef5590d20a9f1050db234fc6cfe7b899aac82a7c82c3455852a1e66ef4bae49192e1ec8dc54435629b1127baac23e66974a88714a48d36225571b11210655c6442c854a4bbdddeb5))
(br 85
(br 75
(k 7 11 0x57a547f9374ae1e1ee48e1f492bcf64855f1215284ac8e134912689abc7fcceae43d130658494a17c799888558890a32a5408a54c6233347af44a8b5388ef32a5612246c248b222a09e55a49495a474947533298869df4b1237788ad8d2395c3cf61ef130795ea1a2823ca5440a94b595ccd1eb9)
(br 87
(k 7 12 0x812d468a7492b346897a20c8d9dd3a3bd1a0eebd334d14a846d044e92246c645e9a22f5df4b3dcc41069d5f816b5b90d149ba6b0924257489d2e120e71b77cc57a891224cd2144895296791063d9332a73922290a4a8caa51e811418ca622a6222dca990a257a205171424a8953bc844953940b459aa5137888ee2850d106a95f88f14b469ecbf1de655c8811424ac842e5024682e90246d0d424ac5d9b15)
(br 123
(k 6 9 0x6699d7ea910a1fe6749af424a7793f235e88317a10cbd42c8d7e7b088c8e8a8488322c4288554a3d7e890ef5c83bd031911e215df250a9215df11125878a947c857aa5)
(br 135
(br 145
(k 5 7 0x242cd172a922a8ebbc2757ed10cda68cd292a59094953612828a5153a0b364abd)
(k 7 11 0x2722559a4e5164ace7530cd958cd928cd2d6434311608fad9174854da1a2d7e29b095ea2433883549330de1d46f54a0d16122d12d59a29f252d2a98ee8110626c8392892ce516d1083338ef21022e3f3b4ceba1e48ba6c457a0819ca2c1dd2b45aa572a5133548b9398953bcd13c88ba42cd26624686d133850d12a510a469435095abf161a19de564196b36195ae51715))
(k 7 9 0x14a8a9722f452a2ab99ba3c4de2e2223466337448b91a3378aafc5e898af4a1afd121a31d4854aff0a91069f22a95668ef20d231fe0eb317784fd0c7345a244c6a6485fe214a9479dea55e90d45c54a624d62a9f0918aa3aef22e77917286ef8a89bc5cef52a2d731b)))))
(br 77
(br 95
(k 7 10 0x49c4bc3c878857b95357a4c1d57a9890d83a2b330f77f8674e93386c8c7b821ccc93478d126691926bd4e845ccc8c94b10e46f705ac869a486470f7f9c4a982f52f534795325d3a1629745499c8e1b250a9af55e25caf22ec22430f152f77f899a1e9391615c67a9af53a1ec8ad2c83bdc2bcf65b89f2dc872716e59c8b83cce1a83)
(br 94
(br 90
(k 7 12 0x12746c972829ca930f24293a1e3892a43dde10f77a243da5c49d2e254efa5cc6a6731ee1ff4d2961e4c555296374321e1174b43ce212e634a84ba373177ccc908ff999213fe1e0f69d4364e272a2a83072824d696318ff3beab3122290a9636831de1ed3a43c3b9fc3892a9f15233a62ef8d8713dd09485fe49d330efa2c6e1b23)
(k 7 10 0x20f634cc7f87fd5662153558389f0ceff0ceef52c6c1fd072bd1f8d8839fcaf93c14448ff918485414e4af1b242ff12568919196429d52c3c998f710298ccdde54e4a0af2767223cc753242ff878879852723e2be4e87857c9d0f31d4e0a102418f7928f777d1493867a2c349d0c652bfe4697))
(k 5 7 0x22caf4147fc3c3d9325b8ef13e21ea590819e42a577c6d6acd)))
(br 95
(br 87
(k 6 9 0x630b98a9372e59b1710d569175ca2c2065e98a0e4949acdd0d2e516262839541b6628398ea619519495058baf48a9320cb313357a41d3ad1)
(k 7 11 0x9d2f41ed3e257074e883af45ea7d0af711e45c84a85022f57215a2156351868bd48c95c1d3a2f61e26250b4491a0ebd7b9fc4c83097d0d1128acdd5a10f40c554241d3a4c47bc1d155ca2c5083aa84ff2749aa0ab94f93713ab9082c9d3a7bac61a3fc9d13732ab432a624149b99612b113a2760a2c49d32ae57a97))
(k 7 10 0x22a21b270ea77bde4620e8484bcad0d4ec9e0ab91061724ed04791112c5ef19163054baf427cef45d061f42950799a0d7a45c2066eef22a455deb9097222a59b92108352c6420e3325a9af61e41c4652e2832783af60aaf22a0bd41abe3220e9f2f4d117a49d1568abe0a2f477a245cc561eb7)))))))
(br 101
(br 127
(br 145
(k 6 10 0x1564da54ef13e2c5de7f0fe9a9de27d622556aa3139335054f89aa33051059c853a8e368d5885f1ec932148cce44e51a4a90ab10e24751a8cb3556c705aa6c5a884cad43354a88cac58ebb)
(br 82
(k 6 10 0x11928c022d2d6341c65debb3dc8c956273058b85dc65df1b089adc8d946ef5a844d6a8b3dca311b4188345aee3321)
(k 7 10 0x13b50d0a146c746ac43bd462869d63aac2868da8ddeb513f588b7232bb50a0a11644d77310a9c8576b707f21c839fac56a6d1422656a43444e4286ad5ee20ab112bb185893f4ec6686ab63850c645a9432b0b54667f135d9ec8c88d4654623331506865b826ea63dc84b71568ba4295109485468dbbd6a89)))
(br 123
(k 6 9 0x142b12d45aacc2d6864dc27ad49759820dde86ad676871662cd4209d4bace3293212898fd95847d1a8ca5e1a1fa896393359884caca994a59c6ddeab)
(br 119
(br 126
(k 6 10 0x46d3e5b8af2dcb323a468b38d95f378ba845b8b74e8b75085b9445ba8e236768ba448da848b9665da054b1918e286af31e3e8b8b32953b26e2cca5a5c5e36ab)
(k 7 10 0x1671b1622ce7a2ae96b51565985999459a1515588b15ac644b9562ac975c8912748daac21636938ab292b199e2a8d588a292eab5ac8c45d6227d2e2bc5989924e935dcbcb71159b8a9ace331750857946598af28d63171761cc39a756b1135399add6a14116aaf31d131f11712f535198f2b0144e6b5a09664554b8bc6d5709))
(k 7 11 0x11959a84b516a102995d9624fd672315e5894b49c2bd2ab15ac5c23ca5a750d5aadc4d519409354a966ab0932dd660af528af59a862e15e950a9a5e7eb355bf4978af49e2e163238685b95f589fd2f2bd6705))))
(br 93
(br 127
(br 145
(br 84
(k 6 10 0xa894454562b527208541ac6d2a0842aad431d2825a855d0447556a12d4ce1565a9433d8dc8420d4a2caf5106a5338a72cea9a7e838dc641d63a24d1d0fa4aac5eb2d)
(k 7 14 0x43442542529332b2c4c7162bd1211632d163095e9a22f58e162d108520cd220d2f4c883588b538af4436a651a56a29b10946c1ed6a50956425626712b5a8959ed421ed5658cb41ea6742542934a82fce2b917e24556ad0e2b163847666674fc26491255571b6889711b4dad44b8a726d6b2f212b15ecd42c58e2acb1688970e241926106674bd4c4dcbc10a8384ac57b19))
(br 137
(k 7 11 0x4145ba84439212856e58ad45096a828b52856e4d4ef4c8b73bd19559ec2f562344bd162951a24a9ed5607b4c962951564cbbc97962bd5acc45aa5a6892d3f855962d12f6322f5fa2d5190b54c9565ecb5de971fa1fa8ccc57a465522d48dc65de1deab03ea2d6e54c3c5b9de54ad42a68bb2c6642a50b554858cb5195e87ec15a307)
(br 141
(k 6 9 0x2a4ef0b541c64162953bc53af56a1a2255467b55cc44acd15096a1528ccfd07070a9465535e87e952b9958a915255d044d8a9a0d530f0a9d95071990841c641574190ad5dea5)
(k 7 11 0x13d41c43ca12c47e9de993d887af52e12b0f52d4c50a324c4b14765a3bc714353141e121429729642284952e4970be4a972a587a4c2e58e54896c7427ea13d8ab2c52e4854b1977855c852aa316a3bc77ad52e152bf162b5868b71622f5fa97252a5878a11a236cc45c942389367e92d77a5c2425caad5277a963b33))))
(br 131
(br 91
(k 5 7 0x1131332b5aa3c82854c4d6a20c4dad652bd1294192b23c89ca542d102c5070f2d6670d)
(br 73
(k 7 10 0x10d2566391e57c141732b3f85ca551ea10b995a1a63c3c2c5a286858ae58ebf232898bf44c5fb1eba2530f12f13a484dafc38c661a172bf129a8a130f95cbc4a425a7f4aae5662fda228b2f2fc2a5730f959094642e4b18797f51868526be7f43c588755cafd8f23)
(k 7 10 0x84c3c5fbf43f4718792f1314546cc74c8c73f863a6452566868952658e7fa8a321322fc7758c342fd621c4bf4cb1e4f231361530f5a8b92330d4b90d1a24661ab15f854ad62621b0f27e4fc54c361e832921633f5492946d7a2c61ab5086ac552bf9d929212bd28ad121e21e2e57eb1a89098cc364687)))
(br 119
(k 7 11 0x10925c07789a6f095088a92e84cad130a550a1b3b8c88c8ca50acc94942a587a4c11eb5848a111e86ad6262d4489427b25315142a587adc52a3215d634762a28ea311d5190fa9a5c15d2b3128e8ec56124c4a5109228489d4953894b538d8a512f53276a39ec96c742054b4126a5885a94697a08b18e297a985e96a4acc68f0943626ab)
(br 137
(br 130
(k 6 9 0x12b27e91af4d113f46d4a2c5a22132310e55cfd7b1917a68966498991a4879ec5e90f59a1ab1919fc5590f14a50cbd66166815e88724c4baada2fd0a55e90d2ac25f374a4fa58c55a2b7)
(k 7 11 0x16a16693264e32f0a14a90f59886a1d6221a952cd3224c49cbc3f9ed7b2315f0571ecb13bcfe6a27e91af632ab0569564cad5160995acc57ab7068cee1e4bd2e21e9907f59a2a0f6b3878425025caccd197a4c68add422f44ba2ad14ac52d4c478bd12a3bb455f471419591568c3d56fd))
(br 145
(k 6 8 0x18e86a6c86c9c50d5286855aa4d104aaa557218dbd431c5e93258c353625f0d9381dea6ab0998d972b3236bd0993a8ab4ab1e8709)
(k 7 10 0x27e8314b330a8a330d8dacc829fa4a4b95285ccad0d31e2a14c389727b59a4c2d61a4250d999193f417f2b7eacc5ca13433d894972b331d0d1faa8882ace132b49cbc7e87ea5c54a943f441aa54b1ba9871454a523a52aa45e9a2fd9994d4ad3b4547e952a5a1aac2b4a13da2a11753116ab5291529666b7))))))
(br 89
(br 137
(br 85
(k 7 12 0x2a62dcfd0a93f4ae5bd4ca0a3a3f5173d97d1623afd4b867119669edef3f0b98d88525cb97bbbc3f4ef204429de61a08458e753184f62328525d62152771fb2b5c88eaa4a0bf4a9a3a2845098683196681167b9d925a08752b49d8ebf5a22442f4c25491d8aa2c539cd6f0f)
(br 91
(k 5 8 0xa108322e7f051162c53a0a52a6a68b21a41d733b4181fcf695ae5430f)
(br 94
(k 6 9 0xa0cbdfb0f25f1b07b5788b0f6af8c8398ff2387a0c4bcde12f38a2d1b4387b9c4889fc5293b193dad420e7f464ef91843d33426327789d204b97ea4e5e97)
(k 7 10 0x7ba747b93ab122a8d9eea543c4392f49a5c236a58c854c8dee2147ba4dfaa1097bf53243d1b5891b52c140fe77bde4626efd2d62e4644ec24f72770f49b348a897c3c40c15fa778b55486f43c43d0591a2e7f3bd623bc77bdd0508acee0e11597bf4a995c3c4ea5d26b9))))
(br 141
(br 85
(k 7 13 0x172fd0b93460a2448513ac71a323133a99c44cea6954d88329c53cee3207317a853b8689cc851224a92941a3acd3389ed6c2e4cd22cccdf5324a9e868c943350268cf4f63463b177e892a324199c6f1ee99d04215eab11a21593ab45ea18f537bc75530f0e61cd3a1cc88bdd0a09f1ecea9122c45c75721ee58a144b6a69d2b620c877baa58eef)
(br 90
(k 6 9 0x7b3bca95ca943dce248d173f891a1dde3dc21612ef66a7c3190e29c7f3d9191c60e1198795e43cbc26cc2214e29f7b90d06797c244fc45debd)
(k 7 10 0xb1294991a29b1415e89968bf4214c74a89f5cc1c778c719a63aa61e28618e8754c3c4c99a5ebbe4634468a94549deb11de7e90e214f6bd14a1fd7a0c67f58c162e29441da24eb34a9a0ebd0d18c9233fc153e830953f9157794a1d4f72bc41515919158b9fd3e3dc8c93654c8c4294a0f5399fd63171ee9f6892320f3b45c838f741e528ba7d9aa1)))
(br 145
(br 123
(k 7 11 0x5abbc2fd9a7b1de9b07b4ac5ad265e10628692cd34495ae53e20c8ea53495fc1c2f4b9319422f56a19a7b9f84093acd16a3a8b5a1ae53e27c931369926ebd5fc244a4c7a58c72e65643831e13433bcf70f1194f8a95f8931cc9723aa9778cd25a9f19a4650abf8488ed7c3d5624963aa93be1eab)
(k 7 11 0x27454ae50914b4f81c56a9f2fe12a30fe25ca942526c705e98e9b978546929b5fccc2d57225c3daad8eef10d5e87b5c88491268aac930456c25a9ed727fa187f0fe950ce426a20ceab31e875b4cc0ce855597e4259a63a4d362e44ec74256aa5ac34868934e81d4cf2d1a31d10ab155bd5520ce4e9eddf0f))
(br 123
(k 6 8 0x17a63c3c87ad47ea32334b950a4c49632252cd2e5424356a4250d4647e8e3535fa7c9a9fa24abf86a323f61eab)
(br 135
(k 7 12 0x1425fbf46b02f5172f3789493a5c8d6fd13a285727f3dc5c4b8812748493a97668fd2050d2aa7ea757e09d2c57e829c4956388babe7f2a4276a13d82ea865efd5ca4c126fd3381c47745a4e86126526760f54090a671ea5c9debf43a09570a93390a398ef435888ba76fd23219dfa6b3daac1fc8b328bf284e616250c9492a0a714e87322c44d0448a927b5589d122ab0f6498b13fa8572b7)
(k 5 10 0x25c4b98f0517a4fad4399026392d4144be8aa9a5263d54e2bf09f5aa543f92e2dcfd8296ab9))))))
(br 85
(br 137
(br 94
(br 75
(k 5 7 0xc63bcfdab8753f51f5f27e7b8858c9523dc9ac25deb12322749fd1dfa48dde7b)
(br 82
(k 5 7 0x9d214a913121e9fd05fa8b098a25faaf15215321a986690a2148154a3e823bc9fc64f6f7)
(k 7 11 0x162af1de54962334a97bc8c90a62104909090ae419f8fd98a2c989de7ba1e7314b184a99f8fd98abea63bc84c3c8fa1e464fd2dca99fa2c575fa56d3177884d754b5b952af23211e42cfdfa2bdde5b552f7a0a247782bd4d174b4a9bf48c857a9c267e21341085426a73f1df2387896bbd3510a4e89aa33534599b3f48dee2328122444a755e7b)))
(br 92
(k 7 10 0x26aaf95f4ba343dbf40b545cfc7eabcf63f54b1710f3da2a16a8aaa25466a8d4bc34519ee8a8959353ba352e282814454aa90a97b846cc457ac62a22a4367e8b12aa32bc3992a8ac3cf60f7a0a2c91a82a35293558c710e2478b151d7c2d65aff27e8791d7bc8d2eef)
(k 6 11 0x234569ec96a7e4595e87a0a22cea8908b56c545181969647552ff4595ea513516eff13f3d94b174585a9dd2b4a93f102af16aff3dd524fd0f1424aabc52bfda2cd)))
(br 145
(br 123
(k 7 10 0x21ecd12d66842a6c90c644299b355fa7c19ebe26f099a9098caf456912426a22fd0f3fd5f4d91d335099a87fa15250ff2fcf6cd8cb1c17f3718e9fa0e32112bf31cb98e8529eb212823d5632517263c761e11a1125ccf61e4fd8c4857e5c98f1d88aa4274a98e97a5c84bae45150a4baf424444c758e5caa622ef)
(br 119
(k 6 10 0x1730d172a328a5448ea8d727fc6c25d730f09d3d91a5889d2c5221453c93b218e926454a30af1b5487b1532d1528e88553c6dfec7)
(br 127
(br 99
(k 7 11 0x434a1a4d1f0713aa120ea8d998a92c48d49d244495a13258984e22b43da75364348dc75520a8c36ae33ccc689529ac6c4b99b0946d6ca19365492923731155a192f09093849a2cd46a5419a55216d2112488f2ad33420e364da167a21468b351aa7)
(k 6 10 0x12acd2f4669526897a671a258a3a2f53612b66a550d19ad1468a894958c345cc75530f19a212b15e90d2a266cd4a95ca5c4a84ea04aba7c99aa57e081668814b89f38cd48eaa572a3))
(k 6 10 0x2e4952f45e962d12ca24473a9962c71439097e13abf688a5063544f625d63095e86687b4ac258e9b0735c8cd4a8bf869a2292256864b89566c258e8d17ea9))))
(br 138
(k 1 1 0xc7)
(br 82
(k 5 8 0x1ee7fb3422cfd8b9de0ef4adff4144552b91533be8282921282444fd466a7337b9febd)
(br 68
(k 7 12 0x1fe2327e8ffa19de9d419461191a3434ebfe7246450c517fd0441921a1c3d0a282fd232ff08d4761e3fe835b54b1c505fa54857d4dde1432a4ef888efa0d647e9fe77d144d9fa505df09ad9170af1cea6fd3fe62bd)
(k 7 11 0x19afd3fcef1726695e1849d245391de853358e83068c151d87a2e18e5c8d166a9dff430713f5724659a77a8c2f4a28b8852e41cea6bd7e8a9b1dee2e413a9fa594610aa7a1b1c2d4955c9396397dff31))))))
(k 7 12 0xa108aa1d6227c21d6254bfc152a77f853d0f0d3fddf2346820d2326aff46ac60ac70ef918a51620fe38a0d3f0782ae40eaa0984839c53e13f0720e3bc9f918549df2152bfd9ab5014b217fad59a2048a92eef1de45e0a2a56aa524e1ff071fe77c8d423fcef4ba4d7228468c14b515268846b460a0cad15096b4b03fe42cd4584ee7eff5490d68a0d6f13))))))
(br 101
(br 127
(br 82
(br 129
(br 130
(k 7 11 0x379566712b4a53933a344ad395892b60bf43a863338b141c9c5048fac68e304b19c8fd1629b5da1c48c2867afd26f275da9c4594226c4adfa4da857648c9b588fd2869b0da8d60a7c1b542272592569ca7a6d589a2b7)
(k 7 11 0xa712945d829f0c65ba4627cef234b722e630c14f94e5dc8e5226ebb90a84484489063d4d133ca51a21ca7918b70853b8d15b9d4831fa5b99e82ab1761272c8ee157415bcac2caee121dca09665226e8f29ab716e8ba0c26d4e5baee42b5))
(br 104
(k 7 9 0x21e328296e09342d1efb60c9c8c89f8290560c6c10e5099c43a0c2852224506b78cbdc909278e8918ca0a233397d8912371d5591d2ac93a16fb4147ba4e3de3646d270a28bbdea64ed1b4dc4f8c727b185b8c727063a9a2ef7a1c6506af)
(br 119
(k 7 10 0x11947422f4b8c8b525719848c190a8c8ea321571d8489f2968390abc1be327d91d3b91d3ed0e4762f1b1625a8fb126b539846c8c90a32fb242b5518b5073b19464f54d05928d551b41c6455420e77638cbed5f27093cae3a9096a0e649a849ba4e4254b4853f5ba0e324644fc85f6bb)
(br 139
(k 7 13 0x4a5213f482c9c7b8cd57c648da4e5bcac0af305f691a34b7909237e8909a45115e910af4aac423c83518fb57a06322bcc111b48cce2bcb741ac60b390a1578912c4a11394594644d5e818cc7448d193ec3051b1b45841c649cc14fb578103397ec1458c6460a35469f)
(k 7 10 0x82ac4212bb46d27508bb8c828632bb0bba3c6c51c9e0a9f23242d19418fb019cc71953a85762bc4ad6a9b12b3390657c6419d6a0cd9fc6506b7050a9c878c8a9a26b55baed162ed2710b49d77230bb5090f19127579195dbed3f21)))))
(br 96
(br 79
(br 66
(k 6 10 0x81a46a10f52449b81aac26e4663831831cd646bb938690a19aca5090d2a5a130d246a0bd606bf11b94a42fb09b50d358d8c7246bb938869a44e4e2f521a7aa6e0705)
(k 7 11 0x43c9c63a3681aac3f5030db275fc142e64617f034390348e2e4e5035582bcd49aa4e9cc344d912af2722be4e27219c8b9a95e06b982a348d9462929aa8c48e6ac720a53d4355c6e720775cc6c414ee4d62ea31224d5055cb1e964142e60a8d28482a6a26b1d52546bf939052fc24d239a8299a32748a8576084ae66aa10a32e4919a9eaab08d9a8697e9eabf24e7e91a11a6911a872eab99ac160675))
(br 85
(k 7 11 0x42d029d2141de1a6898e4d50581a341de067b846c0cce2148d63cac216a3779a20877e87721ddf4110f0b033cd4ee68a3606113412358e75206578a310f032bdde235a22c44d95568a1a8d63a444688d9eef52728d21475409a23d49c8e691a34851fa246d1469d58f1d)
(k 7 10 0x2ec9ca3b17296256b50b251afe4e0b2bf2d5ee5dc343a8737b94e11d939d576d108951851cae0a2751d093c7546755fb1c8b91d439f613649cac2358f1d126bb5f88bcad6a45d2310349d1e24d8f2b2ee0ab1)))
(br 145
(br 93
(k 7 10 0x16a8709b5cb1c3464e1161ed2ab5438950855fb454e20a2157ea763a648189326da219d1627ed10db034389393d7ec14245065fa14465069563ac48c83f4fab12e60a1a3053c882a044289ea160ab110a0ea9b1c66a8592d10a3a9e64e995f89ea33270fd82899414634288c955525a3273a97c335322e4ea829b5429f)
(br 99
(br 88
(k 7 9 0x2e43ba445f9561dd1a55055d553a26a9124f1d469944fd228689911a872ae3a2ac28956837ea144688d26487419569511928a9cbf48d09ca4dfa599592d296a2bf4a589d93d54349723ece50624e711fc4292a1bca2a729ea0cfa36bf53f05)
(k 6 10 0x1068ea8c9f106498754153e9d12a4890311b2b263391129f0ca3a90b1d25a9c88d81a453a2043d9c44693e4863a9923a8ca4453a559aab08d28ca2234a888d9a9d4954153eb9))
(br 88
(k 6 9 0x11729c2161a45dde1f4854fa8c21d0a23a87778a76893d4d5398bc6c5393e1dc4d60a9f10e4cbbcfe0eeef0fa42a7d472717e5580daa79e99e0a1fc559de5621cab488a106d7ec153f03)
(br 90
(k 5 6 0x9393bbd032422ab1b77851bbd0355ce410717518559de072b)
(k 7 11 0x4583ca7c10255a153e671054fa2d420ee42cceab24e779fa859129f4ec0c459024f855c0cef4344cc84388f590a7c82a053a24f1d50a8c11d8dbbcfe4590d1273aafc6683acd51d93bbd4623aef102475de6692aa310e21c9551895488288f675234ff03558753d419d9a21dde1b62f1b10b3bd353aa8c3d5053f90551c9c468672fc46943353a836a852a4d5ea82c0d3eb9)))))
(br 68
(br 90
(k 6 8 0x8ba428da4c779d49c869425de42531819032ac930ee45d574790a0c3be4e7b9092965fcc41dc8b5fc85321dd56113829318494d90c0d6f2b)
(k 7 12 0x9566942254f57d8d182a7c8284250581a7d4240c4fc252115e98c7532bf11b4758e3f55e50898c0c688957791d4e62eaf12210a9cc6c3d4bf2b11a466833b41898c6d09081419231926268c768681b1d3aab20a2fd9a206ab2fd054e857a7c7b95ed124282c0d42b7))
(br 61
(br 159
(k 7 11 0x4ad4316e5dc4c4e917226875895e44c1d522b72ec5dabd42057d0e2e1949543ac507190a15b95e4c85da545bc0d06b506690d8e216af232c7b191731e86244af89894d0606ab286858588b515463a355e838ca26fb)
(k 7 12 0x15e9d10e49e2e2ec4ab1d06b10b1638f557bec22ef51ea8d215622bcbb4cafc7b884d0d8e2549d20e06ab1761624c906f72ed2a20c20d6f4b81ad45b97e5a84c93f531174f89f93d0c6891f1eb274fd8d5e12aab0932665641ad5ee03093a835cc145cbec4cafc1d532232cd4a84665b434eaad8e17f0d0bf5ac8450927191052d61a286332b1275f8b78cc2d762dc4a93aab1364e942419564cad6074d))
(br 54
(k 7 12 0x9d12a12663a5506b11765c821d069558bec8ea060877e976b19a8bb1a26395581a75eabf1320b75da2e421265bd4c8d2c62e49c24eab1b1324842c4cf1b49aedde1065dade06b512a5d89d5b8428874aa0d6223aaf14e20d5eb125650e3a90a2e50e5a2be329f0833a9272ed039aadd422ec5d9729f22645c8741ac5f607ac2d0ebb083578bb20d0eb108f22e56242992857641add6b3f)
(k 7 11 0x639a22744fcd18ba1506b109f5c868a1431e328b8d18dbd562fb10a5d895a969f2e493a1699518ef0f52e5469f1724c962c7a185553e9d10baaa6606bf14663a0631d037a881ae4ea18e819d48d94363a06f54eaac4189995976274ab29699818bb117958bb8da8c93d0c4c88390c0ddeb5)))))))
(br 119
(br 85
(br 142
(k 7 10 0x454a55cc8c14b2b84a1648c5292e1454343c2e7ea30a5456868b91512e9d0739ba428aa9616af286426563f646c708d0d19ba750d9c87ec8c2850eb32950a087142732be173748cd18ac6c28a92a75120b2732e52e12e42a1c4293a7308543c6d66059ae9cc8526e95a5d4af7)
(br 132
(k 7 10 0x4fe330b18e42e6f1b18e47d6e3d93b465624544fd3baac66169122e85875255152163646d1f17242d0f3781a7c6091942945555034e8c725d2a1fc8ba8cb512e955c85bc0c60bdcc725d362dcc71322ba5c63cec8d8c17b92f17232a085a92a97aac2ce62820e73785c0c20d032787739bdca0a8c4092a2074145c932ca5d4b2b)
(br 92
(k 6 10 0x1fc9712f4f4692b030971fcaf8a83ca5a972bd2a9f15e46d033dc85a5caf4aa443ed238590b4363626a48e93151664a67e2fe468ad1426f5342d478a879304af318190316711435ee75)
(k 7 10 0x31c63c6c8895f8dbdc24aaa92a31d8def0b147a58b5214951d6821d45a944bf91c0c8587ecad2e21c859ce3624685a445bcac1642cadc7739d1e0620c2c92a910838ccadee42c278e6f79da9450e2e236367d91928e160ef151399892e9d11585a553e2d4952173f10d5ab04a5a948596a46c8ac2d4b4508bc6dee31cf722b3707ba3673177d8a9ac6f70e71b11a5a92b3916e8dac71585cc506af))))
(br 125
(br 79
(k 6 9 0x2c4c109bb060628c678d91b5d820d2e45d46c12ee4ea523685851c9e2eaf11546d4a3a8af46875252a5033a84793ac5444496c55174b91b2bd034694e9e22e81a4e7522e1d46d93c557eb9)
(k 7 12 0x2bc45d0b57a444559abb091a8d0e20c92a2b0b07b41c5d5e22f152ed72b109d5885552e465177ba36b3272b511585aed9a11599994244b18ace4bb5ca4c8c91540c60a5c60963279188cbdd15858516168708725e46167199788cbdc57c561755488c110b45d19418b939bdd03117464464e6877bacc85a4e4a5452e4de1ee99c2cb52c440ae50ea3a384de2a90c2d76a5))
(br 90
(br 93
(k 6 10 0x1dd2725e5f0908aae4cd9b92e588cd4c884a42668b93a9dd4b0b21620d035289bc2d9a264a512e8f43612b7)
(br 149
(k 7 9 0x4ea6c90b356f030b7819ee2748caaa8f4ed4a4dd9a22a8f25c8aa4d730b2164dc4dd1e1652f0b5289b45d6219c2c9273ba947ba4f310ea2e47385a2e9725e8bc55263dc97137032064ba7442e0628511265174b9cd6f09)
(k 7 11 0x870c143860a1e132708729622f7206b721b231154654a4659a27f198491923221d371b98c2c93898ade062bc9d8734550398a949bb361616eaf869271197ba2b0b1821b62303434eb4717246d9a45441add5e818304b710f0b45d62af2e61b39)))
(br 95
(br 92
(k 6 8 0x274859424350b40d1b35109446564ed0b5d8b716e85a5d238e9942c45da4c88929509629f3e9234ac8ba4685c744a6069f46c542ec8ebde16445150c11e62a9f81891a2a9f2468aa861a75)
(k 7 11 0x18eb127e4364ea112725e462ab237ea169d18e445031ee81c2d3a1429321a4eac49f9388592386a84b116e91a169d8ea6c2ed6221aa11768698eb18a84fa8445c9327e1a43ac50a5151d16e85d549f4ec248b88aa349d26616af10b4090363849c7442d26bb21285a069f5090324627d12205214bc2d3acd))
(br 80
(br 145
(k 5 7 0xa50854394a46c4fbf50366acc22d4a45486c9e3ab123a46d274f84bc561624e7586894a7e06b9)
(br 140
(k 7 10 0x2ed4a27d17668bb27eb70b35bcce3a2c4b716e0da8357976a59dbf49385b88559cce3b0d0af2ed4a4fc9d14aaf0a5598879fbde3a2949f1064fabc8daed9b0b23a2953e21c9123aa527d6624e9327d76294529064fa1d620599cd2e5d9d42a66d47a956f09)
(br 155
(br 104
(k 4 7 0x1175799a8ebf48e91d8ac2d03)
(k 7 12 0x932069f14a428ea5d8858e88ad1c3fc749ab310b12f42d6693206b74888a92e932c48b86385abc4badc21a878d9ee3dcaf858f70737ba668dc2e9eb38e8848af9290946d3f8e8998ac2c81add766504fb344fc2446e2e7e93f46e167bc756640d6e3f44f96f0924a8a935295158ec2d5e8913e24c4899a9f295762956217685a06a514b095b90342c6091d45d4b09117a4ac294c55732b))
(k 5 7 0x4f895ae51d8bbf45d8972ccbb4985ccad3e0734ad2e5d9d56f09))))
(br 140
(br 88
(k 7 12 0x27434843c8c7eced1748c9c15e8f31d2a15e4d90e5942c854ecc493a4a3dcc742c749d88f4289398e43ced174ac248d8bb8e8bb9d88f2749dc6e4e2ed1546e1617693cec9bc2ca5a4f1784842c2ca5a4f177ba9448d4613b314753612b31217155786527685455222548ac2c4c50a93bdd4a8d)
(k 7 11 0x4f95e18485a5c48a7d6625cf742d6ecd19a4b93e2555e0713aa5d6e9d2168b8a389143c2dee2768bccc9bc248590942c2ca44d199a5c244e642c489a35316348ccd2e0d14bd4c911a32941bdd6e0b7081a3bf5073b28e8ec5c3992e1634399c9b9451741c2d5e14493a3691204489030913b9b8814bc2d76a5))
(k 7 10 0x13e13a755bc242dc4aae6571708abf5035291b0cf2711593a44819fa8aa948da4e4398f1d5889f0b193886c9d3e7f22cc707d19d274fc0d7212949e0685a9466acc8a87d10e8d20693a553e40c81cad1d52ae52f23)))))))
(br 123
(br 85
(br 89
(k 7 10 0xf6915bd3c19a858e8972dd231327244e3a26299a73190759b885296331d85a1c215825a8b55c81031d8ca1685528711fa81668a790f0b216fb19b2d05942892aa2855891d66c65228f14f898b9122cd9591b19b03075246a2284919a88ecfe3313a383d4cd92a430310f1b12221a9aa44b92929ab363b13af89ba275f1724650f3f0a249850b34ce28473334b93a89fc753548d3e167f)
(br 99
(k 6 9 0xaf12a910afa98af99a069d0958b89fc45171231999a06cd23a8188d17e9b0fd2788d8babd06233534750348a240cb414d89b429093a8bf2bc7ec751ac1)
(k 7 12 0x2bc579729710a26b1d46b0485843535478fe75a38a510d46ae67219b3542e570312e2768d0bf46d7d0b6087aabc609623d4914699b3512e14b3944df6fd24a53e730b1ea5789ec753952c662e14a669ea8d1093d58266cd49594f9b97f0b81a044d92b849ea669224494a1d442d732b2452e1398ba948ba455e95)))
(br 91
(k 7 14 0x2121d626b3226959094748bcac142758ec4d6644da297054ca9cfcca1d51e975998e58894a44b35084da269731c3d4509d52eb34e857a0d134842562467e8ba3d06b308344e52d152c644e8f58684353689cad16b525621b27496aa2568ba7481a569b22e86ced16335a2bf)
(br 73
(k 7 12 0x9d2e460825d232f21a3a887336167f59a8431d1720e6234420d1f17528a5087978fe91334afa0c21275508cd4ea5d6719066accb1689190a52c5a209743ccd670b046a95822456253c655cc5e72fb12f1094365e7f12a4d5191730b59a3e56b52222d42c846ac4b541b061a172973047a99ad1858b912d5ccac988f560c762ebf)
(br 133
(k 7 11 0xd114ab91a2c1172972bc4943a90b1d43acc4dd5541847a9486cde56b50144cd41b448e8839cc5d5e2d445d1e4851757a0d664342728357840a948347c5c23c4e91e8398b4421d06b358c641728f08f106af58ce62e4847aac445d4a48abda244452c6447c946696355090a2e8f2428babd4b3959bec1b4c14e8d140d3620d2b47532bf)
(br 139
(k 7 10 0xfb23abf05f41a56b506f1297ea3c3051b397d83d87b418a9a0e722063aaf23a43850c755e2128ea0d1eb38ca945a817d3a835f88f4e424f314951ef50c67e91a917d859a74a510e11ea53799c17dea4cc7ad0d0e4c55e2724eabc9ca7e18e8ea9a3d4a830c6378a51eca1a1c5798d0654d0d1eac746a4632b1)
(k 6 8 0x43656b50d15796658c648c89181bec5992d4666621a91a188cacdf60b17da4606434b50c788bee7687))))))
(br 125
(br 99
(br 79
(k 7 9 0x2344a9372331fa9841a362eaf07d7e849e0a20b233f9170c14bc15fa53a78415fa9ac7c9a915468fd2369f1706b51e2e2ee47275fae4243034566e50d0393893c1493c641b64e81a2a8d22a8da4e4d460c9c8d81d1e2ef5)
(k 7 11 0x22a8babc1a5275db348c8af8a849e7f191199fc5522454328bba797eb99184a93a46abcf5032c9cf5318f549e32454f546a462eb113a469314566e45522194952628d9c91509d234be5fc5dea22b3f1324a92d44515468234bf3f1fc8cc7d07470a99c52a45d1546ce422a4ce333f3d89ac64f526b1546a459aab))
(br 95
(k 6 9 0x45ae67268a067512f81893a64b168aec9f89713b17818c10d1305462ab2381a764e14715088a352e25e3f031ea4b9462748d81c5c24c3e93aa38b835c5d2381c9d729f)
(br 87
(k 7 12 0xab1570b2162ad0b48b4485897a99469f27685844c839bc2da209d2e5470b4fc9c7e91546842cf246a8e4e1a240a949d1069509d255a2409274f9272454a2ac93a0d62fd2a67ea4e3449da4e81858a358891052ceccd85a042448385a55565509f8284092a4fa8e7e53e2a13ea52551598a367317)
(k 7 10 0x589569127c938b32ad9a4bcc12325591ab14890346c468a5a5c859faa31fa19d3546c0e9eb92361c49aa3606f51ea14241a5ca3528a51ea50c6d6225c9a8f2a308d339465442c91b494d52ef55cc9d3f17))))
(br 95
(br 79
(br 102
(k 6 11 0xf2992345598e49c2472742cf3314e8309f48d205725f18e205726d13a8906d92855c8d0a2e2791b62aa1)
(k 7 10 0x2ac63cbd0ac1031d0d82a158327036ac60a1f53a49c304c6286168726d0b0924e9f92745d0b9892742e46588a7a4e1c50e2f936851178589ca830593a7582f511736879252a18a88b293150e25ba5e0a1e46092791bd41c583054e88b116c111749d830507922e62246671e583153d51a24e6722e939e49d13b31151918a192a626d1431526a26b154685da1d17859254153593b04eab9))
(k 7 10 0x2162656e3d446ae48ab35573704bad4995bc9c978b7938988e29d2adea13ab718248c810cec146aad733913613a9bb345c936b1858754243051ab91159bb355616a4ecbd271054e96b0913a8a89d3692eb9136555374c8894eb356f2b034a1e6e938cd26c8797810f0d369032719a43cde161ea9926c1b65e48c6d4ca1d62bb))
(br 91
(br 130
(k 7 10 0x13eb92724fc5c8a83792e750973e94abb898a525c5296b4d7a852a2b2b0fa63aee132f07d4b94a14ad18993d28a8acae131f1424e8b526e4fa751227c1e53e5916227d0b9b9b4d1528849114e9b43e97252a7c4c91a47d2f52b452f27)
(k 7 10 0x58c7321c689121fb352e4da42d4b2727e5994a4be2b130894acea22f3d4ad4b0909d334245a2a5a988fa1e1614ad131d1a14b1fa0aac7a99a4b9564bd1f4d9091569bc8490a3f295293f47c66911435372f212224ab6691152cdc166268892784d04ea19a84c7c849eb174192919a25d0e52cdd76b5))
(br 99
(k 7 11 0x24f2945d729f03f53598a4ea79369f5ca34424f558860c245892724e7126d82f522a2748d4b84d86ba7a3582b94fc149184da7612274b113ec1079235054fc5dea11a59cdc4693e8b8b1cd4fd8fc8d9aab)
(k 7 12 0xab24655a4448cc150a0a26ccd55a7c2ad2208760bd41ea9746ae459b34b894f66a12a11562e4f2172fd4242c54a5cc9d421354569e7aae51b2313d6093584852ac49e81c51e31a166ac17a83051b3512e0f234902fd528c146cf42369f395cc153f17))))))))
(br 99
(br 125
(br 79
(br 127
(br 130
(k 6 8 0x13520f5112e839831f15283c8c1728348cf61728348e0e254534c18fae547271822545dae448982a791895519532b653c8c5897a49d725053f282d154c1d071b)
(br 140
(k 6 9 0x16229d224fc4194e2fc6e6a48d0f17b1bb2a142ee462bd073985897a6917a7d41946950f60f663a98589527b54d0656c950be83a18ad25546f5)
(k 7 11 0xad03cab49b8d91b43eaa4b45686d262835cc6e6a7520e344418f3454d63687a14418d141c793890725a8dc8d363451a9514d93857cc4a309539858d8d0624e54d8d472d8b817731a998c5c92aa30b93460e9695315a58d0e62838d87320c18d834387bd43053615a7b304e61131b1522a6a67b419351762ec54a9e6b1b918ad2554721)))
(br 122
(br 139
(br 81
(k 6 8 0x3941415e4f2d135b194915e4e63093d0d3f4e8b11855b1927a9f8a4d8e5a4295a20b3f4b4eaa91a24b912524d11a230aa4be8d)
(k 7 12 0x18c8d233530b946d0c2b4a93d92e608609cea611260c3d1b45686224c11525f81aac548c139856aa55e25c2b52e2c50b3520e8d0b13d82fac51f1911e2e44e90ab13d9832712e839210f7194b67ea9b18c1183051724f582791318da0e8d81858cc456972609e45c95a8d0f62fc668683))
(k 7 11 0x21e81a25153048ca1e05f47c641527b9688f8cc3d1b4192725a2ad1226d830f25a8d83aa0d8315a189d1e4c146d0f11b1581d1c8fa7e3691253d35388ab2bc9fa1e8aac441912ad8c8b915e55a2439a2a2bd0707468399d4ab10647cf683c155225b1530444a2a60c3c4e60a23eb994c1d3753))
(br 92
(br 145
(k 6 12 0x40c9ac6c3a92b2d24a41d2afd0bf4541176140953053e95a23e7b4157a1fd3520ea923e83a6ceb450811f430a55fa5492d2f53625496a2a755dd3c83aaa4b5554a91b9a8c18a8a31ecc141e0b27)
(k 7 11 0x3051b09594a4b0f10398c444d4fd49cf623583052064b4c15181d60b1b2632d305063048346c54a184560e4555b31418711510fa4a97dfa0eb054b5534f24a4b62a4acbf82c9d471709a9fa7b30460a6e3e4ac548754dc7e0e23e8acd483857a0cbb8da2afd26a8a88ac1d068d12581a2a11b1583a6e6247d0f1033c9d43aaee9f53))
(k 7 11 0x15b23103a390391845a3696af43cab492b06a71f05163e835e91b4554e2b49514e5daf647071826892a1b4791a2970be538d14ac8d76233311a28dc548aa0ac120a8388329e362b4f220aa760c8d372704ac7d461cc46a8c2f8ad254569828d98a0e2e1364a9cc2b63e8392511247cf783a545691b1598a0ea6af))))
(br 85
(br 102
(br 61
(k 7 12 0xa3c44959224ce8e91c644395e2772b50e221d43a906a90ca9517e8d1a2918a84a99c548be57a0c5992a918ccfc4a8ce2544cafcea29e7f2329548c5c4ae422449f8a791a0e32ff24254d475064a485254d841a7441a34888e268a544d89d5992a918c92b4edfa2648ab44a3896d1e2a9b2cea7883358ff99a544a9214ca9e870f)
(k 7 11 0x2741a2832a90a9910f4da544e820da2fd10a9b4c8b31667126a68a1e9b488fd4649b0a6972cd2a10640a544194e4da4454887a6d22510918a8fd8b8952463225492a329187acc8b5304d906d12053a06a75549191e4a79ff2325c9f88187acd2b4123288911a38a1a0651a562e20ca7068a0ca79a94f3fd2a5f9191145d2343ca34b848d1751cbe38afc48a9c4e63e1469197e7e5794387a562a8d))
(br 122
(br 88
(k 6 10 0x18303262244ad81859a4454a0e5b1725616691166832ee5a25cb399c644b69e6085dbfc42c5e631b28692854a36b38cc3c464a9429194a8a4a5b170e68dd1d1b15)
(k 7 11 0x1e44668e495194c62e9d0e268a545689b2555227424632ad12aa94481d495549a30f5982161e9b60d4c47d0f4653a47c28c650f5691f12542c3d834110f4d83fc44c3d36856088da1e8bd4426e1f4308141923194e8ff1fc4861e9b0892885d1065148c655a24440a744885568a5448a42455a275549ec0e70f90839c3da24cd0f4b8912368193548ab4254838bb466210248aa62a8d))
(br 127
(k 7 11 0x27426e36ad2541234da1636879ec4e63687a34b68a9304ada2843d3685136752549a9dead3d93521e5546c842aa8915a2a5067b2a84e95a7b15a8d0bb8dac6621068525442a6a8d1065388348d2ab148c64344a9489624b86899c689d49985591a0c4d84dccd2a913d89116d99a6d8305)
(k 7 10 0x11946c60afc9087b918750f73dc65150f7039582bd4cacd7e36ef12a8a933456762464a23703454ea40d2b236ada0c7c4c6328d88d8a846a6c2c62a9548898a74162918aa62959c8ac922950b1a187346c561eaf))))
(br 127
(br 88
(k 7 10 0x45c5d9071b10e28c4ba0e9fa0e2f2d10f39a4612b235d82a9dead51856a444893a275a2652365d9359f9a28520e3d91b41d7a1ed0e950f64bbd507191724a85ca8d2217e5c92b235d84e6373f24e96917465279cc1c12b393e8aaa552249d355cc8d0705)
(k 7 11 0x1a2ad04bb455a7b09b20da28d136136ad21ebb3489aab50f4681566aa2ab4f721152246832bcbb68c14419464d853a0c83982a325687a6c660ca9b1cc83a0c964acad136bb9184c5065d8832ee3687c64878631a4955688cab44d95d0625d235dc86ca2c2a8a0c91aec1771b9892d43d031915a0cd8c9528925d0625d7612e60a1e6312ebb4dc86a6bd))
(br 139
(br 88
(br 122
(k 7 11 0x2cc59c3c29cb95184d4c63f995669108d9888d9a84a9ecb38cab4959272bf062dea3a3e76166a9466a649d3b0f7478bf3f0be7bc7c0faa99688f8cc3c4e91aaf3d88a92a4eaa48aa350e2762f974f702ea44fe2a4972f92707a7b97d1f6326a8cab4928a9968539ec8f8cc3cc683)
(k 6 9 0x24a8f15aa71192b54e18c4ec651e831468788aa1c4e4fa4e89d5491a7b41abc468fd598b38781f5466f0fe519948d4893511715568651fa47cac7ea0a4ee2b0708b8aab506b9))
(k 6 8 0xad0b356a1eaf05f9d49151b342468315aa35c99a43cad439272a50f09d389fa4d52554ae42fe5687b34f6bd))
(br 145
(k 7 11 0xa32ec7b0bb4a82b6aa9fa8d4eb1176568ad15b273d856bbc8f9df4123e20747778ef939ed7a9b127a690715a7f3bcbf9d8fd49e0a20e938a39d98c51a9e93c14de1465d9945dd3cbf22aad4384aab456a2c93a0c4d93f47d0656a1c2a67e262fd8f8ad9391b2361d65aa2c45de7b5eae40f67551868a0c3a92222aef419ed5214e695d877a3e832ec28caaa9d065d9bc8c8a777a560a73bd0719a39ed7acd)
(k 6 9 0x833daa4b322281820cab5519448a362aad1413689b44844a0c88ab4595070f3daf428715568652e4ad5186d12a328f77a9ec878a39f895146d157c55064648cc3d66b1))))))
(br 129
(br 85
(br 102
(k 7 10 0x4ad370f23e27e6e5fcc47e8a31ee563fd37689354f47eb454e26428d06a92344c93a4d51a5f5f828c7c87a3e6746ca79ed37231065f8754d8a72fc9b4c9221fa4d8f6654a895c7d0f21e9b29cbf46c544894f12a4893b0f3d887a5412168cdcea4a92587aa682b3)
(br 122
(k 7 11 0x2131f12b47cf60f7055052a244b156d3446a822368d0ce8d9633513e5fd0c24506b79bcc42c458a128da366e2b4952361f151058b84868e7b12533842ccc9d3daa4569224eade1eb309d27d7e2fc2b4855f98e6a2756e3fd1f0f70f0f6a0a743cab536c1)
(br 127
(k 7 12 0x11f1120779564284ab495a092b0ad3a92b4109b95a3f053dd344d642aa8954d443c6e83310854f9354c51aaa9294ae1e2fd1f08d5f8484ca8d215374910956bbc42a9e822564d5418fa6cbf23ea782b049583d91a910914ac7d061ed1f1673dd248d91f3da5536234a316226b312ab0946d257e07b4dd3c1ee9f353f42a93548a354e2432b554554ea1271b41cc42255a09db7ab4f658d144687b86a45df23)
(k 7 12 0x2349f54c8da3f410fd8f841a576f14453d271b77c8c256c14697a4a89ac8d411574684c9fc60a2a8da196f3708d9b92b47e82ef5691f13a46afcaa88da3f4156bbd0e246a71624f91b3716f1f16246bbd224ad2312ba0bbc4e95a4aa4682c7d3709))))
(br 95
(br 93
(k 6 12 0x1413ea8c4243452120ca734b364610f093365e48448e62690a79192f2f7fa64aa892a6cf23fcf5548829f445523338f2755ca7c455264f849cedea0872a8cf237f88713e49e468a9f612b1)
(br 77
(k 7 10 0x10f2af230ea2e61f2f2562a61e0d3234152b20b0f0694be4698d557aff286838c12469d9c92320a92cbc41d2f9191e60ae6562e459a742154e0e29d5cb061e930da33491d44f75488106d38a347b8ce3c9d5725543e8f7172673a8f742d05055e91541494a15829f)
(br 73
(k 7 9 0x13926e7f9052362e4164e9f24e2e62e7fc3c5885113a9711ac15c83c93b0f1129f6690d484a1c3dff4b1324e8c10b37aa748393a1d49d23582b99c8b32e4b11e458b0441446ae5821decd59a761f3b14148d15414fa2c448ce27787160a8dfe27d9a1df4110538835b051a9f1053e9154151ab1075838939fb0560a75732b)
(k 5 8 0x45c236562572325d7aff22e938cd23effa58548e2b9334428ea82bfe569f10eb3))))
(br 130
(br 89
(k 5 7 0x87a2e97a4cb725e176b13f9364ad6f090a99789eaa5358b92f29f1749897a756ef5)
(br 77
(k 6 10 0x2de1e7fa3e83213150ff4c8544f64fbfd523fd1f5e92f13a7b0f6bd27c43cf633a35732313a4ae122f49d5ba5c1ff2b0459593986c3d1a5397a21e24dfe425598fa356e21423e455ca353ec1)
(br 93
(k 5 7 0x424f50975893eb92122a4b17a8b112354b45fe1ec54a4c9f5ccac849fe3fd7a49cff3d53ea7)
(k 7 11 0x3d43d5828f14f8a841a7582b90b7848a92dcc17a8c10b768a0dfe1fe21f4f3fcef2308fa78839dc5420d1a10d3ba34834eb05732b10fad87d23446c248ba36f5a790f9d88327c9110ac19383dc8d1b13943cf63d6375b7fa9c12691a79fe106c10c15cbfe5624e849fe8321248cc15c8837aa7c2e5fe106b95bcae3ea3))))
(br 135
(br 77
(k 7 14 0x12710f3b3fc668a1ced0e7faf4938455726099c539de7b0b927c1e760bd338f72b50dfe9320e41ea233982b70da1ea8560a7c3d9727f8c10ea929ea9d5ba5c7f9ea19c550e29d33490bd5155b91107b19e47553d5155c8b91499dc55828d1fe1ed4e214bb24a444f583982b94987aab483ae4429eac14f83bd0794a227513a66c956e79)
(k 7 13 0xf53351aa92c4549074ac8aa35622a59a8f1293f4957f93b234796684190ac108d2aaa5eaa70549faff3b94f5387b77888a528d1e41e676f583a2a3d47924a7aa752e2748d60ae41fb3b4996e0a9a0941338fd3bcf73b2dd9a4bc512c43d89395a76b77aacc2a97224c56addea4adfe3fcf54b87aa7c3d94e4fc9cef15a929fe66adcf2bb))
(k 7 11 0x304ff0329de935c82a63ea37fcac3bca77f8a78487ec7d073bd727b09f5c8a77f8b317aa724f0784aec349251de753da6c20d9a5890953cff0ff95a0c272953f93f072722447645656ef5c88327c42a454e0f77f89f83a3e8319aef19a7fa9d462427f90e4fab41553acac9f29e9ca56ff079274f6154ceef49ae5368d)))))
(br 127
(br 93
(br 145
(k 7 12 0xab2322c4ad2e5fa244b9549ec254b97e85f54a8c4a9722e41c53e58a552e0a8aa4f68ea64254b982ac5070715a27d7241d061a52e9b0a941e0a10768c153213d3c9071b0c63792f2f53d075e9354648d9fa8cd6d56a704f9e45593882d453620b517e9353f484a4271668a32655a03ed24ea42a7c86a428e83ed460a4865a9954827a9924e0a7d153490fa4295283119429c5621353aa7c82ac572bf)
(k 7 13 0x27cab8ca62a7156ef0b12f49fc15070709b8282f5370512b2d172934b8ad5591d0b74b8a9152993dc3c1455a4996225c4bd4cb15ec6454854cf6d14c97a5b85496f3f41d63050cd0a6c652db9a44f6ab418a92c45593283172558cd4ca8c105839f5621fa7d1d572935fcac43ce24b49fc155243d055b84b57a974d91d7785b9362e4b14b8a0962a92dd0705838ad2a48692e98a0e9926283ac57f33))
(br 85
(br 145
(br 119
(k 6 10 0x242a09620c321b2ab55514b41841ce637310f6274ad58d14139aaa3454c6636911224844855a732a4aa242ad274ca1412c55a8b4289b0a63da36d11a290ab4eb1d)
(br 83
(k 6 9 0x9d2b51d15a4ece446a4448a5c4f51d8782899c7148a147e8ce08556cf4f62b485256867313d4292a1c4d107168a551acd)
(br 95
(k 7 10 0x46952870f69b10f2a89d8e96f84d0c23656cd23290890cd6624ae8a16256841cd51a738492b484458aba34be2b4a9304eb358e91d1068d1324e9354697c1c5527b66d6c56842a7cb1389392128e95a609cd1a23460a149d4d81ee0b450eb1d54832a34549ed9b49)
(k 7 15 0x143344212ad4e63e95286518711fca91a28d48849b459a5049aa8a7eac49aa44988535fa738492266a563e8314b9592d4254b43cd14368615a830908ce2f9855a4345f4e84266b693a9ec42886a6b693aa7c3450d4861eaa88dcd66220ad14349ca3735489214d6128d03c8c2ad12156952751029d2fc76b61d4a1a74ad0bd2b4a93a90a9f2aa98a128d09d3290a2aea1ab49d2a4eb1da487b27c68a352a9b))))
(k 7 13 0xb2b352a833bc46686a709b29e86999192333925aa1d2d0615a4ad0c4ace4bf311224c95e8e853c74a65192623b311434ea6c91242989a2f54188c9228fa8683122a71434ea6c8ebbe7226d0a2328ebbc90a3a9e8ef12a42a0e82282838cd6d52890ee25b3950c999c53677849a154ec1))
(k 6 10 0x9b3bc56a9c246915395a1524d50eb115583af5071914e9192b60811ab19ca9c3a87540ae41c49b41af494a5aa8a829ca544a91a41aa60f05)))
(br 119
(br 85
(k 7 11 0x88c8c057a9a0dfb1b28a9890d4889587abc1670d1122768559c3caf1524555a872622b43aaa5668aa6e362145f9a2752c47e9a29d162445ee2c4d17eab44456656854c6e1a91242275fa7b89d14956d5587bdcf62743aaa6369b91c74568e615a8cc563709)
(k 7 11 0x66af4938d12b48726e3a66a348c8a93344899b19498439371d08543972b113b25c7ea1c9b8e97211b41a3a46e1efd66a4e46b317e08ac2562bf26233566122b18384d9730719ab387884ac57f3b498335325ecac3350995c648484d9a29966c3d6ebb))
(br 85
(k 7 11 0x8ca1e9117e87a6c84a1ecd14e4d8a921c54abc41926475529b4487aa0ca711d10af587a6d8210e4d843aa49b7a8951369110ea966c3d671b08ca9c8f966870aaa4b4987a6e3a166912569a92a9b1355f8ea5e9193f5355690f47d2a7384887a3e9b0a2a71524c91a2648d2a47321288a6c4d9c4f6bf0fe0cea9878a95facd9b23)
(k 6 9 0x7aaa47ac643356e2864b5ea126f595c5c7a99ab7878cd1073f63a84c3e4609d23a994d89b66c8d7eb3))))))
(br 119
(br 93
(br 85
(br 82
(br 133
(k 6 10 0x2b44aabc7d97250d5a50c9557cdc4084597a1ecb32b4855a1e4811ed2a970458b311484f248942b7242222989e450e12814a88a851206132b2831d0f24acc5721e47b0f2b72154277)
(br 142
(k 5 8 0xfd0f2489721dcb750c244c4abd05fa90c4c2054e0ef099bc6d0f)
(k 7 11 0x42d7c426564c521819254c52189d1c4661287a073b088c944acc52917894a770f4ae9a424fb16f039b92b4551949444cef2922d4c4265646dfe484a98994d22629e7721879ec3f50f1214dcee1eca34b8a15bc26560a12064afd0b795c245ba8e29df67fc86262124dcb788cad2929f2503cadd5a50d4f538849dd2b2181889c8456906578ef370a7c948a10679106a1a149590a9e3741)))
(br 92
(k 7 11 0x2d442cee95087a5a752568e539ec3a8ca568ad14c8f12a0ea4ac4d1f472b8ad2361ee0685a2675206858f6953b94f1511e4dd2246c81a265723645606899dceac1088c54f25a881ca5132b32b25615c7b89cb52a97)
(k 7 11 0x9507729d2b3110b4ae8e46e6f151425048dcdd0ac10959888114e8560bfc898d12b56e0ae53a56622dd031119bc6c23e6e5bc2c4de171d14e284d12b56f138a93523c89b445094e8526e53ab58215356cac4ac2c56a171d206ff10a539a24a5355692d4ac4d2e91032a051e46d1342c3c8fb42d099b8ef1508189a5d2aaf)))
(br 91
(br 90
(k 7 10 0x90a2a9b8594b1429314a83a0c4c94337849cc26a9da6697a6e130d13b42d533c8e241d3241c85c543ac249990989a0685cc5362429966a3c1e4710d32d8c84d89b4ccc426cea1a5069714e508348d44ccf46541a9642ff)
(br 80
(k 7 11 0x10f949294890715f0f3f63aa29943c91d23a89a16af32c548e91341e5a15f3720687ca444e1f0d92884cdc84a270d23a89ca62a7d27e96959878b1c1d36244574848f2167327f0d8988a8c19aa427321f0d849532131923a99a272d7f9d448652485fe27c731dc7f8da3ba0e6ea5)
(k 7 9 0x3fc838992f5ff331325ec4c42e2a1fe75549155893f1093ac1c94a1315568ff109485ff6515342ca2489cd4a1a2752c444cca3fd133aab494889c85fea54bc6489907216978e99a2444cb344c90d3c8ad4ba6cea44c489ec66a5c94b064a4dd3321a2b6531308f68894b4522cd8a82f5067326e90ca54b0f)))
(br 79
(br 133
(k 7 15 0xb34550f509212cc5cc556b57023cb98a9e5f607f90321a6a94c11635c49939c548cacd4210d4d8795cc54a5212b35a88499a81182ff2e57f4717e5a85aae4a6a854a284790bf8184719d264cd3c26542af8a8b91093aa84bf608a12128dad48486750c64bf59cdc8e81d68a8ecde2a3349b973311719c93757e631b5a97f0714a669322be1a40c90a545a8eabf7f88acad7297)
(br 125
(k 6 9 0x103a391940e5e2ccaf3466e4de373121e14b2925a8d98ca790f4b68e7588897067a7cdca7a5687d1e2ab90b960a320c694ae62a46c8dc0e5f2725e17c51a5c57a964e14e94a42a530636ff)
(br 129
(k 7 10 0x991155ccac849155c99a15d4a7721a4be2a94c1c52a0e4b8b9888ff908a52cd078d88aa42cd2628a90d455113aae66eb52122059a4a4263378a9d57221493c343066f217fafc21a21652a10a5a99e41432952b064f0f)
(br 141
(k 6 11 0x4c937295264351959893c650d14a59c24529670fa99077fa845c84c5354debf150a142a5eafa94b384a0e242a541dfeb5)
(k 7 11 0x31ac294a842859a5cafc52a3a2859a49e2a98c650f02e5279bc5542142cd0fa143153aae57e4456a87c1c2fe8a17a939b8bf2d45096a755c89ba4e18d4a60a8452ad44a97297a9c2425c5f8a541d6b2784819d4a49e0e96a8442883cb483c9ceabf8e93714a2969b2717e1f52651a5e32ff)))))
(br 73
(br 75
(k 7 11 0x41c5ec24fb11584c0c849223ed0966a043895a2b5226694b291230d15a2071544c8aca4ca222fb528a15aae48e8bd669352f44b8495f264bd57884a84910849956619542cd0caaf408912be1a0fb1514a5a895d24818ad7c2d6c65798d730b094a859a18c3e9328b568ad5e8bf116ad42848a8434ab4ea24e90c64b9252368fb90a854a12134a14752b43694aa12e56aff)
(br 131
(br 95
(k 6 10 0x2e484c0c869732716a10ab10e6ad2d612578ad25a75142b55ccec2bcb999c2c08f279590d4a666ff)
(br 90
(k 6 10 0x2c48788cc6d4a5721273109a0ae446d0f143090eab9a09628f10d2128f0feb92d83fc244ec755cc0e6f2f236529155cc2c89841cec5cee3418d89bcbd0b0a3412c51eff)
(k 7 12 0x89cccff085294ae1f51e10234962952955f3b23632885254575759ba94ae10ab147834962950caa5578af15ea53cc3c2c61e2530f1724a8cb2dbb96512d84a5487a32a52b9158583ecb481cde5e21293cec84cdc26c8311cea4ad2b2d7f90b3b86510d5c9d44ee121750f0eb375ca551ea1)))
(br 59
(k 6 10 0x24e96c54a510d424a58d8a581cdc5364e22a52c246694b039bad4998cd2e606bf23646d624a4339cc90c6d4afb0b98794544df621f1b2e54a3345a9430917331087ae69a5ea966f0b)
(br 147
(k 6 9 0x11912b0f2fc425428796aa52121bd0922b0d8c90d2e48aa3d6a11947ad4b9295f65fcbc8c97e3ecbf12f2c4beb598919232b53ed4aff)
(br 155
(k 7 12 0x2cc8da948dc2cff21e7dabc5a9092be2a2bd668f0af7d8b15f88f2fcb95a85696a265430909950b341469a94ae423df65fabe2a07f5aae45a942cd17eaf599093fc84a1f0b40cfb1325e8b5286771b2bd4a571423ec84a16b522aa1668196764ad618aa8488a2ab55c9031f72f42d4a42c8abed5e232b523250a95fe67)
(k 5 8 0x11d334a51ff2d0a533616243317fad42d662669115c94a44ccd294a2c5616485fefb))))))
(br 127
(br 82
(k 7 13 0x2671d4844ad374249bc8453c6eca17aa71bce61219da6e831fa90c4c2c68184a36908a74dea6939cd425955328c4194690c2c90c4d2f190a706339c9e3214e332d657083264ab9bd2f0b033a5ca7b298e42fb14e2f64e29c3686731a863215c31a5c4b88318ccea10a215e7631a9e42b5)
(k 7 12 0x10b47481a5d0723a194f62128e9d444cf6958392f2d08ea1a85a5c7b9a86521a75aaafc25b354be4225e16fb212968bf2566217e97a1731085afcd29790ad42fe3a1394792e858c93f10a4ac1ca1232bf2d67610681afcfb09598ad532b10b1988b1085256776583853b0513263197d90711383a6c98a9c989628f5a9093ec12d5389cb46890b40819d095450a6958c652ebd))
(br 133
(br 94
(k 6 9 0x8126c5791e7b1365295c4ad4a2963266815d0647cde130f088902a53b91347bec4a90d46d3621a4c6369b3b91eb508f9890d8999a43c5896540c661297)
(br 76
(k 7 9 0x7d96a8f0af5fc34869212a7157d99c8d91d5fc1c475094ad425f90f2d51e86a5c8e8738488ea12a12fc9757898a94cd17e2d4814787359c24de23a98a945fb34455425f9314456b091095097e1438aa84e6284bf59abcaf37)
(br 82
(k 7 12 0x2427f2ba84b50ce6f0853b889ae52e26c90a3a8ca84b92be7626c3ba0c97a689ba8a81146b946c5ca3620e6f3b13751502147155cd34de51067379112e4a143cb526e5cd34ae3eca7a84b53b828e9e814b9d44dc4ee3640c64fb2768d97219d02a111d515025ca5eca1dc3bbec1dc67a387719e6e83a84e626c4bae56a63)
(k 6 8 0xa125cbf1425fcec46d0d10a3e96a8f0ee4bae4a26f084a5d222d50d4d89b2845092e95578fb2fd7263))))
(k 4 6 0x44e0e9929499a0617b2d89a5cbf)))))))
(br 95
(br 129
(br 127
(k 7 10 0x5a85aa7eab0925213f29608811774dea2938a319e8a9f0ab60ab6470d11a4e98242ca326c98a6e8327685ab6935a8932ac2768a5ac4998ca2a9a795aade5612e4ca2cad88b4b88b91a4c60aad5a116ad28219d424de6a75087265163053655a1429d169b90b4b937608a391ad53f21)
(br 102
(k 7 9 0x2753249c8c2764a8ac2c22a7549844a749328285a8c456aaa0a6d6f2b27685915484949e49d498932529b5bc3c9493a1ccb9308732764248c8aae44d9662e51642ca54209d919672142459c94339163cc55029f)
(br 92
(k 7 11 0x41d264d53f2716a4ae0e554438ea9f98c4443cca4c507304eb2914621e3aa6d0e1d4b5075a2a2c3aa8d3e2b42226556d1456cd4b512f3f916445ee3dd461164dd160e754988b28d572309b07585a2d6e234a31234bd0e4c4ea94a2d3e43c3e92946a7c46ab4459313c9d5261825196e7518250d165ba355715)
(k 7 10 0x10d83a1d2f088d553a556520c134d561a2c68b230b5286a62d646609029f16e1d53e5e88d4ac9f9483aadcfb17a49563230932de222dd1185d553a09d95add573116a4e842d6a8acbd274f88b1172f2425988398d5549cec4ec2c60aad5a4ecbd0c620e5bced0baaa7441c39c5527370c139aae5709))))
(br 125
(k 7 12 0xa328f33156888ab85bdc4f9159493b2705acecab8791742ca2a529356abc43d15408554ea92a430b1270f4eb340a393cd62e4a61e28caf25c9884bd1646f712f0f8884b8ea081578b1a4c5e1e56a4c1ce1e43ca33a88b56aac25d461cc9387851d1e4e9f8aae428e4e126ad27c24d2f0b908752bc91a5aa303695e935ac9e32ff)
(br 133
(br 81
(k 6 8 0x1024ea6c8e8bd4093924d3a23556af1618a8bda2909099928b7a2c853acd07591a228485b956651ee758e8ad0f29f0b7a59d62ab924247433d1d072428eade66ff)
(br 87
(k 7 10 0xce17b4b3da0c25cf73d85e9324551b473391583ccc21e7ba34f626a8aa3446d0d06ab07b5690d2649d24a815eacc688f6aa8f74cd1522e7b2663a19b254548a9155c9ee1e48483a5c90984aac555a93)
(br 123
(k 6 10 0x1a25f4e892a048ca4a98a7566cd08ec8d070965aa5d26b920e1d488a3b0717a6717a2cceab74ea1a262476467b2dd562671d2620ea538ec8d729b)
(k 7 12 0x53c9ca6c334554a18a7232ce3a2b47510f235caad173f0ad5c8b94388ea13550ea797f84996e43b356621c7b23443ad43d898d54cebd0b94397a3fc9d3aadd364244eb348383aa756e9b23a3a91556ae486a4248c58cc63aff45ccc3c9664e85b2460f659a1515a1a2d560ce5ba74ab4d8b516a42a7442aae1224c4986759a04499194952159a759a2471147499845c8d5622c7949c55730f))))
(k 6 9 0x3f4b90755ca8c22d0e1d5155cc3c1527b8e911514519d572f72668781d6670713ef710d2ac9d8789d2adef1d4d8bd2670743c26d26142734fbdd9ab3))))
(br 89
(br 102
(br 125
(k 7 9 0x4648c87f28c678ad1c1964a42e2a4fd333dd1b8ca444862e4952185c3c4790b41885d061ebd11b8c87511b4665e859952215e4bccc10b538bbdc53e2f1b9c857d4d1b26e99c2c8ca5a0ce9d90cee1e93)
(br 90
(k 6 7 0x1364de174714246d0b90c3c918878d828ce31985af4186369c9234eca0a431b22a8ca430b87a4c81884a84b9858a090a611455053542a86369f)
(br 80
(k 7 10 0x228f740d0b32a444b83299e3611448cce657bc744d8f62567621e3646d5585c3c91955859254a5194890b4ccaf26e91bdd1b8e84da771d0cf5306f24ea71b08133c2c2bcf79488bd4e367b87a9441e1e41c94a6dee26eaf23292bde1619d29818610f741e528b9b492873216af8a97445d29a9a16369f)
(k 7 11 0x2dc2954e0f6a54393749890a956f3b17a14b3d03da967b3b4392654d3f1b2428ea2a475159ba4a19c872dccb0b1295b9073de46276872aa18682a9a4ca98c29f8d852adc5297a4393f1b2761719048c652f4991d2830f2456e3dd0f10743d02bd107a5a7e463dc9f2f44fd224ec6417b37ab9255bc3e1697))))
(br 96
(br 85
(k 7 11 0x46c8190611242d04b18795a16a42d052d07f42ab53626a43e4a96da47b92d4bd4c92a6294a5afb48c4ca0a5a8788ba42f743e16454a0c86060eb4110b9b9314f62e838dc241226513e2053548d3ceab9)
(k 7 9 0x15b132130f22a4dbec4b843c3d3608785ad496c3e1243cfb10eb50978790b7da055ebd0755081ed424bc4c3aae61eb70b557840d07509d44790eb55c822f4b4dd6a87c2c5087510abd2168726a2167b175ac6e129f))
(br 90
(k 6 8 0x10b40c41d3f1b087a2622a511727e364448dcc616af206156877b919223072074741a1f1310ea595681941465118590346d3e4461f09)
(br 75
(k 6 10 0x10333c8c33c2c8ca0e0f791d148ca52695686987c4c8b93185abc1f69190796a7c5065248d1396c3d2ab910f89899c3e1709)
(k 7 10 0x8da8c42d134ee36a510b51a37090f68d8a5a733b113311030985abc3488121711528872de2642e130f206879ee2b5463dc8713f314d9190cb114c49890228a1498a8d4a194a35c90b10f0f07b9da168ba0d5efb1362054a10f0314a84c3c43a12f742846cae51dee9b0813a89b21d0b0915a878a4c3d02a514a24c9b3aae4feab)))))
(br 129
(br 135
(k 6 10 0x5581ce563067aab4de4222c689ce52a524214aab9284b94123516d11560fa4551b0d4db06531322a13b2113a3cca536cd)
(k 7 10 0x424b91826890b7f81cd42c108d42d162b47720ce6d1528752b44b9828acad7220c42512bd2b44d931688ff42582305727511394a624945193139d1d065688d1e420ce67b9d44f51651a2656a5a0aac1364193e1134b95cc61220c27d372f1094dcae220755294e8b256ab12152844aae12832122130d4190d3fd3e9b60847cc49bc54419378489ba3c9b11f2b45c859ab5))
(br 133
(br 135
(k 6 11 0x133125609095e99b530a59d8c199a748ea2ab90d14894a5c847d2b52c452514a44c248a919484a184dceec71d52b44e6256344a98c8a990a9460c241cd4b1d41aac8499a93)
(k 7 12 0x4bc252123e888af90d14ff276288ea5e93a7f889b061b4b4dad42f55e2f48344dee144d110d4baf66645421a47a0d5e4bccc66bdd2613a38af4d151c6441915898914acbd4b84554ad151852a1211232b462a8357826cb929439a26832b2b448525a0b05eeab))
(br 85
(k 7 11 0x8a922fd09147547570a918506488a9455163448e9ad1f518b92b52f3f17214a832454626cb9244ad4b884d1c9157d2c4b91225c899595a2574160bdc0e6890e6a525e82455a24a52d4944891a494c2af22c2e4a5a0a5c94c55830f)
(k 7 11 0x252d125668a846893a7fc64b50c1a5a2a45495929669944e9d4276563aaf52e4a42f53a7fa8c32a2aaf29699a5c52d0729652f78c84bd5c4b93aa2a1a7fccc4ea1a7fd2c86bdd6a1c48a93b96a43612764b6a69d25a8aae48aa3a9dc342745ea5c4bc9582242f75292111b0d8aca61e9b)))))))
(br 95
(br 125
(br 92
(br 94
(k 6 11 0x85a2ea30f74d883a75263dc2a60e7b99d1645cf741c1ee4667518650fa4ec152f2b036c0c3d92e36c9e4a20ea349cf70da83c0cea28c4bc0d2782a7c116619483de174588ab49489b0f649c9e4b0f)
(br 79
(br 129
(k 6 9 0x1b4c197a9c4a4a9a9f0597a5c26e5292a22f71291d68a4a62a15350d37297ac1c9ca6a2a3252a3290db357a88aa353598c5c25cc128e2e555354164727)
(k 7 11 0x414ab10eb1a4e631053e8eaa31764547ec152e4144b9465dc550f8390b7b885c9428e8f1520f0593cac24a5ad2d2e1eaf705da4c9ce62871516af721eff092d0e1e25a4b6c6639fbd51622a939143053a3ed243aaa46092d3ea054717117a5845cc691a2cbb28e7e12e9316a36aec3aa8e4f35))
(k 7 11 0x1ccaf2560f26095f1587a4c60926a31ee3dc26a8d9caacea1cc2167ed4c8ad0e9293878f52165893146c548acd55a8b0ad2ed0e12e43d832f21e56c5c2c4fe3d51a515fb0722a458757b88d60a05261d4879155698247cce8d22a60a05570310242d1527e7b3a91711133c8c206c288c551aa9)))
(br 127
(br 135
(k 6 8 0x2b44f89f24e42b519a0e649ad642890d13a9214650a464a999a49c856a485ea971173465216a7aa4e42c1)
(k 7 12 0x13e5ec65171493a91945d3ea32bc5492b8caec2a576839058fa17330b15484c962bb6892b24c85a8d7a1355393a45d82a4a0e7313591aec2650722ec1388f5a4a8d3f27182234af4cd562169716b279582aa8a7aa2c28e9693a9d5a24c8ba8c25d2617c9952547274f89713e2a4b53889f53c8c4b85a9829f93c2d7721))
(br 102
(k 7 11 0x28c4793a4d8f6275472b15340c3c4bd0b40aec232f75990b51849536599470b152599467b95814e9b3dd4e1ebd16a12e8b9eeb34e81c57a598af40d4c204a11c5669d878495425acbd769308ac5d4611eb37b8b310b7ba2ea99c88ca9292bde565d8bd092abe673f1026881ee92d14c90b0ea7b2928d54c544950a1d48f5487f19c85508674eace1eab)
(br 122
(br 85
(k 6 9 0xa9346733322a60c0c17cad81c5c27321919335989ac96162c6a3a7c9aab62e22eb330606f708b40c9db4492a5b178a890a2f4342c42a6d8207f9dc848b8eb2d22e204a9a3c95670f)
(br 79
(k 7 12 0xbea32ec17d462d536f70be17c9b50c0c49d2f81a0a40d27838ad11741e0641e4e135b1ac32341deea1949cc25c81a1e9fa2d4258851cfc83c0c8393753549828108d398b13049a22c1ee73a99b4428eac1388a9aa44d9526d2cc26d0ac192a3c8ba16a98a79190b45dee42d2f28717878495298bd0e0645d0322f0f24a2c4be38c9d2611734b04346461a3298b97d4642d669d)
(k 7 11 0x8590b7bacc13b438b925858d140d361ec9b24b0b59c3cad216bb11568a064b62e24a9d5995a5dac440c7ba0eb34e95a18285b440e32368c1d7627697925a9acc9092597c0c4be429691e494a71624e98271a9c5e1e93)))
(k 7 11 0x2d49990aec43a22274be9294f032064f8bd27e4a25e9f53c7c09f5a93b495992d09d3accd7a0a77ec8c1825a9c6a69f81c1c58875498d113ab385875558c111eb52ad3ef7129275a243c516172b5e83057616b2987cbc205772381860c0c20e857b98281182a4a0e10a5f2f448e9253ad4c1949cd3f27094aa67b17a4a50eb316a2062e2756614f535ea4c8aaae1e484b328abd0bd49a9d5a24d0b2ad76af)))))
(br 129
(br 79
(br 77
(k 6 8 0x47d2724e224c18fbfc2e64a556564c4c193c2c4953205792ca50a204ff4a4b9299292aeff2acb9338b90732f6c6afca60f23)
(br 127
(k 6 10 0x11a4368650486d556f2b18298a46a69213a9215ec2c91a16a323e8ba4219c8fa56b74b85aa6b1f45d0b988850bd39cd498a6f0b91a2c23446ae582ab)
(k 7 11 0x21648ce6852d45ba161b66242e4e24f25514ea22c45d3145a34a92630b2161e4711d547275aae48ba4e4c52341d1a2d56e11a4c616852d6122632349e2249ca9262a0a22b724f0b92b349384093a5ca8e468b94120f5345c2f96b0db5739c8d165592317255a47250b951c9e16f5)))
(br 86
(k 7 10 0xb728a9aac41cd1655a34a2c2c4996e26f314851a58860a34bd3493148616ff091a2d621fc4a5168d26e8b93791c2d26252aaa2c94acd6e23556f50755b87f2dc9195598c2c858b1445168d4987ab0556b9)
(br 149
(k 7 10 0x234b10b98688d84d543061283d04ab10d426aa42492ae682b7172668b1146bd2e44291aab26e2f48d26ccd55cd6132328a42525263550a384c8d362ac4c9265b86755c959a43460c95730b2422164dc26b65045ec2485a821215b9a56b4d4b955988b728c5a8ea932ad821622c5363055667167a8a8e46ff)
(k 7 10 0x13a54cec2e64b0b16a434ea4245cc4460c351a92860a0e8d94adc5c8a96693a212889472346aac4e9569d8ab91886c9e162c4a317a58a6c60aac2468d549628313a2f54643552224c1559d5fe194869d45b956a09622dcb12ac609d617255c860a4659a7448ceab9075549414e8b9344a946adc5989d2168560aadeb39))))
(br 133
(br 89
(k 7 9 0x4ca0d2524b4f11923b4f868b724c4cd3d3a5f038a4d3a17a50a044f97a5ba74be274b724c4eaae9ecd1ea90885152509d63a2748ec34be2ac292659192baad14e21d4beaac9086528693452970d92a6c5a8814e95a2b57a040994a19bc7492c3d32af)
(br 81
(k 7 13 0x3a96b4d2653e8697a484a943491af4faff0ff4c87528291cad7a9b15a41abc2061a4d50d1f4ff13a5f11e4e903274f91948d5220c9182fa764e9f68bd45489c9523046090e4e7510995a624264eb54f888a13234957ab9)
(br 73
(k 7 11 0x95bfc5c858d347ab0492ae5031715e5c85aa0c5a9727512e45ab69a3d4b911d7a8755ca060e1648360c34919375a8cd929092132b256b92c8918faff0e29bb3492a0eb93a8b956af43a87aac4af41b4448c9aa63172865f10245d3a4de1b277a92350c5696b4d2f5fe21ab517a854d883495376687524e18d2e49d2560c34bd18298c5d729f)
(k 7 11 0x10d344305078698c3a87568adc7f891bfd521eaff6888386a6490a4a41e56465250aabfcb995d342e61a88a330799893a8a9d06731bfc29ae646bd1254c498dce8e43573938868c15cd8e5628a811318cbfcb9a18298ce14d1621bfc5eae6469f0ff999062a5334d883578a9494832bd122e44da7d820549ec41a6f357fb341ec674291d256cd296f5548669ec675ea6e46ab))))
(br 89
(k 7 9 0x26a8c9fb1d26a26cb709d214e6aba388ca162f09119142fd4f919559252a49d5b850bf5298bb342153e27d7a1fa651fa854d5561194e97c4f9ccab7a841896931fa9f09d5484d4ce4f9cd42ab668bd20e810ea9d132335262d4854fca495909a491192aad3723)
(k 7 12 0x28a8e846ab6428b1fa10a3ac766a9f2f42824867aa4a14758eaa4274ad4587ea6a854f8fd13f355ec244863245c9f9a9211ed0f54bd4213351119ec850a212856093a0fd4450a444eb1d242f55484e90b095ea6c1ea8d8b97a23a751ea8d54ae413283136751359b9ea8d549415e850a7c4daf4418e21c64a7aaa4f6cd)))))
(k 0 0 0x0)))))))
(br 94
(br 107
(br 130
(br 117
(br 91
(br 85
(k 6 9 0x97acc8e94997d0c0c28b9487111659a064b0b097a7e8b328b93b845a132f44c4c398895a89fa2577230e21673f4e49d2bd025449ba27412de57c451317)
(br 78
(k 7 9 0x29c1be469b08137acc1054e4d8a72d46f89926204bf0e250512409bd672722643c9f3c97e1727f27d2f2fece16aa7c8c44d0b40c244c96a204de5fc9f027314e1ecafa4f413791a505255f8892349588929e7a9ba4a6f60844ebb29494e303)
(br 92
(k 4 7 0x24c24d5e8d08497e7d4f91740c8d5394a8b)
(br 134
(k 6 8 0x8b2be4a27e891c56a9b11646881a2c889e4fa1f56a9f0794090326d1a24e91d141cc8b899f480c7512a721648d0b236a22469f888bb0fe5ac9e0299)
(k 7 12 0x4d9f489282918de991275390348c4595e97c4cde5fa0444844916599bcbf05f98516651664b48bd4509449cd3221c8b11689116b352840d239e9e48d27a48e9e475127353cdc4f82b9c5365283e8e29f16a9b29d1a0e26116aa7c4418516650e24be22734c8a50e22fe4a9b0b33797e9913f40cf246a9d0329)))))
(br 133
(br 95
(k 7 10 0x2bc41966992748489ca0cb38da4e21484a649d92d1c94939216360ca9993cd455892abc8b25292d0cc6286971568b4184bc244ba648b5992581a0413f2526458c250a173094b8a2897a8c356a424a8c953b23)
(br 79
(k 6 10 0xb31f449a46712365c8933093548c9338853e4652c6e027723691a0248d1786a2449810ea260ad4a8983250ab92c264616b1b52a6c3054a4a42e6528b45d2707)
(br 87
(k 6 9 0x11626b2f3baac25d723b935449ec51cee458234f633aae2e830775aacc94a364bcee25e0e25f3512fa4a8651d2f92a05366313245a1225c7d22e5241d378e89b9290920e4491330ce62e93)
(k 7 10 0x4a9123b91b24648d2f494d843ad484a5d664251729e204ee495094dd25572f1255289305352927499e484a5d6657d367f0ee10ea523a9494f92a5e9359939524a0d0ca0a2492a5291d3d5611b9cc0414aa898339506a72501848184c8d5621481295398d88194d25370f))))
(br 77
(br 145
(k 7 10 0x25aa8d25010959bcfe151a49bd76990a8d252a1bc9f808a4863809241c69351a38809bd76b51434a8b1206930909d2066fa7842aae7e184a18991c6a2732ad3e27a27a852ee868721a54e9254d039e9be1ea72122724e89f53977538089f609019a89d264529034eb043f96a1bd034e9c6a325)
(k 7 11 0x12512d3049d37c9c94a4a16b294341ee1ac193893c360e0de630735f8539ccdf538da7c42885a7857ce492a168e21c5299c6f14a39a9c9387aac0e35d156b529309157250ab408ab8882f24a80a74bb379cea643c24ebfa39ec9f2ae8610abf25c444a55aa7c405252eea66f16a2064aab5992749415725a9c3d272f))
(br 147
(br 79
(k 7 11 0x7b0b9224f68da0f3b0894e97220e371714f27a838da87230b93053a17279274c13988bb05268d0379e5724c89ea571b2363dc356a16641c6cb92fe4a6312921a39ad65a0898ba0c85057418e6b58d8a7d14b924a86d44f206f599071b1233f90a20d6b0d246419cd8216b29404a19595161b512b2a8c953a71)
(k 6 10 0x4caec81aa6a70e61c45053a529fc9dab6a999d2f59c5c5d881a244488d2767b17539ec9b87d588992822e62ea9a0e6f1320e29d2e4df2f5990d2e48bd3c8bc3d4e93))
(br 70
(br 73
(k 6 7 0x3e973072564e62eaf29c2be2e40caa29c8b22eaf5c9174ad3715e97c4e133525e51c84cbe264264615f1313e738ba0751)
(k 7 9 0xaeb52469714758a469d28615e261ec838babc45e268190643c8187b89c5c4fd0f3dc8ca6a720e54e368b91746ca19ce8e46e6a22e8da0c54e368ba5e738889d11753cfe7391a7c2be26a190116a71a894322e89a87470838b8388c2af89cd48ba2625f09a1c44ae08b2465f9f9232a7438794d4eab))
(br 63
(k 7 10 0x5fc0c46d4e52acca7a1e8390341e8e9314395a4a53c41d1e3683a7c425622649d5f8819bc27b51819ed4e46c418e7434fc8cb08f6a093e588b14184ea0c930299ccde1cc9d3da9c1629527a9d294de504b149acc868738da7ea317)
(k 7 10 0x1235d88b55cfc55a36af246bf24a91a369f0b94b88121489558bb91a372f22e498939797e0b18ba4d5e1a49f9ec8b86f91d3d4e22c2c6474f2fcaf15e5a9172f55891d5d2f24b1b4f84eafcaf09f9ee46a71728385fd1e3629e469f09f4293a085a39dc895a84345891cfd0f2a687a474f53aae8671)))))))
(br 129
(br 89
(br 133
(k 6 9 0x274a7c345aa122d67254509928d194dfc9194f8689f29ebf8dda41ecb7879092d449b44fe27473106b71071b4f8b75fc9c8b89f53e1253d16b9)
(br 91
(k 6 8 0x25292cfc44936204d1528389bd3a7b26e22d022fc6f4c8812e499112a53c88924e814ed044e9191127b14a5ccec4ccacf29f)
(br 79
(k 6 9 0x8b84e9c4791fe77430f23f47f1c53a5c91748ce67b0920b63fa4a9e9ee2e49d19233251254d8e253cff519189d214791250b93ca9cb53896c588b9889fe771b)
(k 7 11 0x2ec9d939bc6887b849fc344fe8786709d33d042aac493a1e1561a4e9ecde22d7e4dc5cc94878b1888795cca43f8de2657f1b43cec12ca8d94de2fc9314f514ce13a4cafe366f58815492a6c7137d3d0f0daaf9fcf72313b3391629458a4cfe46437a82495410be3fd84f7270f68c8ff3d4e87922c419fd7227a7b24e4f4fe6f2fe3717))))
(br 93
(k 7 10 0x22427f3742d1291a6447912225234d8ff4bad44667e1bc7b91860d044fd1e7b5b84e535309199e9a491a3e9a88927e919b4c18cd4dfea71fe212831069912533a6c959189b2558242cff23c9b0ff849a2954bac41bc5a95cff8887fd4d0b0ce496161ed6f41408859fe8b1bc918ae7fa9d82a5)
(br 77
(br 145
(k 7 12 0x145129adad42d652a2b446093a42c934343055146eb649cf5a246612830976896a4187f214b54ca549a84faa3452a3358685893f270de53e361ccc7274f7519e93b05319c7baa8671ee7a6d8c8c12756ea721225c6f608c125cb5948a8cfe1a2a33d4fe3627d8e2b24989337b0484ac53b25)
(br 96
(k 7 9 0x2524a51facad49394394a3e49ca1ca45656d94c7ebe9513e4a56e4d5297f92e236868449b6333b37a9c478afa7eb22166d5296e252a54b9531591169eafcec9da4cdf2527e4a49fa8f1b1ccc74f90b283294961e31c86adc94a1252c2e3e83)
(k 7 12 0xa29c44f96e33a124ec9c9ac7c20535858bf20c9c915ff1b0831fc88a2d3e222538e2b52128ca0dfe2756e1064a4438c71953bfc1c5118d911478837fa7c5aa123fd3eb73689a90f88ad4b73dcfc5391a58884ac48185a5c8d9411070b408b516a7b1169f888892d44652934bfc5ac2da2a5)))
(br 73
(k 7 12 0x12b1255cc2c3fe2268a945887b4f87d129a1afe1629c88a1a47a7d1207f4fc44d152d6c0daa74681c58e4e8ff4f2a30f3d88ba9e929c41ac7b2dcf284c453e4249a96ba894c5399c31c9d378fe4f9ed6217e994945fc24d185c8c2a88f8496e4ec3689dc65272aa3c44a7b0f2a658bfd4e24a234838bd64224953188d47c253e23cff2321071931a7d4ac1)
(br 91
(k 6 10 0x13e4ea8a411f44e93f2b2831f1414486d26e895393a106891c4388da410c2389f4b94fcfc4e892a7612c11123c972106a5cfc2e6530f45c9b9731fa08b94448b94e418f2c14f9254dc832e616a5)
(k 7 13 0x27485a5ca7a7e8788d294c108f1fe963f61e7b8b9531351b447a0cd2631fa54e323454a46582570e24ba35fea713f4788f528a55c8732e45ccd4c238822420d125723ede50c8f539733f0b93fa943d91e8dabe0f647a36512fe6a1c4732e68611238c6c732e48f8bd6e22112226da84cd423483107538d8fd8f88d8bd640df354491eff295829f))))))
(br 133
(br 93
(br 132
(k 6 9 0x6357d4c8f089a1aac4b8b13466a4989babd2f2930f40acc4d53649457cd52a28a11232abea68123d2ec126e8d83bcbc4b9324dc7e8a2244963e87a555723)
(k 7 11 0x991322ac83a3e8345a046110241a4ac13445988fd4d4a4bca294a7f23d6a14b1f12a52abc8f41857a95571b1821269741d233e895a5d0748c25d5eb34c85bc7c5461a959fc8f5a89526c24e830748c4d926b368c9c59a4646d3649449502b324ac112580982a548ea614b412c4c1958b348da30f))
(br 135
(br 89
(k 7 10 0x4251b0d1399094b916ab0b9459a284df49ba52b69534a5378e842a2d724944ad2f40d242e6561e46549e6f4184a4c1fcaf22d0250525808ab68a94a184290268c26929cc8c09e8b529321fc8b1cd3ab7)
(k 7 10 0x31abea697304b7031c0480a5ea6525414e52924a94a829cd4d06a509da4a724e6365265323041abc2fea695ae52e5284bd4d299192945c4ad2557d4d829323a14c5ca2ca0c241dea64265644a4d2e286530b522ea70111657b454a27301544a4c242c692b534646ab))
(br 141
(k 7 12 0x13520c41c1c15e4fcd4e680857cd6861454266a9f2a650e6aaf41b046094968a0241a942d4ce3f87f5f88311a4a4d15a9cd3f2309f2fe4611e41a2c4595f0115ed152aac4c8ab45852aac8496a68c8cce514fe1a2a51a25166a424a2ad4d1919cd3e4dc458714c8f64fd2c9b93518268974a5a5ad4319354fa0d5e2d48b1324fc9c27499344ce45a157eb3)
(br 147
(k 7 10 0x4a9e5829f0c1345074f89d5f9fc8493a184a8a127d4fa5c4952b4b84498443506d16095d2524ae8299282d183abc839092d52e06183abd2612541d5f531824952e494d157c35060f6971a25a9014b89f41b04e64049a8992d68b0d91a6c4e5414e9378489b295a215c3da756a42484a9624c815fa6444902d121a4053ab557831ad497a652e1ec48d6b2f2dce6b3)
(k 6 10 0x1669911f5593e49a2c45b0448d2f59891a6b4355892a7c48e932f49c2483982398278e628649a04c14ba2cd1ab92526a92d0c97a5692a4c92925a588d49b049ba4a3448197ace12af)))))
(br 137
(br 93
(k 7 11 0x20e266467b21293040cfcc15394a498af1573f3fc8f1921229ca52cc939d84a9264cac4539ee462d42556a68ac5fe7f12e0c130a9c40a950e102b349868a9dfe34468a24a555bf483868a1245a7e895587911621e7e8108ea5f5b459370c2879fa254e4ac8ea2cb390943e5723127b0a970711e5a8ca445271fe6141cfd3222c2b923408ca990f245a254ab7)
(br 85
(br 75
(k 6 9 0x538c226b3f688b529cd187888a472d27f3584a3457c644bc9347d162548924e122cd3f5390f5844bd47a0cfcc2225a2fd)
(k 7 14 0x3fd2f2cc469fa2250a50c7e96e892cce70f1fe97a1e2032f3fc42c7c68c3d4a0d17e96f0f599351c41c54e1a244d6c3891b6f9a8adade898493c468fd07153cd4b7449841c51e404ae2251953a14528713f5125bc7e7e8b31c3885a9c4614693a47c8fd74888615bad4222b7234a7173444696ea58c3094488fa2cb53454aaf))
(k 6 10 0x24c3d92f3f20e22f4b41d262733f12684d2cf6af25e22e919fc4bd3a4c883d2d26af3dc9c458539ee5e1a2a70f67f91897cac45c1d270f0fe21cad9be5f1b0276827f9381c4655ca2e1eb7)))
(br 93
(br 127
(k 7 10 0xab1825292f5322260962688c184a4c14ab5438abb182c60e52d8ca9a128741c6c588a7345092126888953cbcb19a868a0c33a9e320ce60a9c80962b5236d12568ca93094d89b29c9909fa049fa254e688d14cc756f23)
(k 7 11 0x7ea0c3296ab31fb2f112ab0598a5a096260ced26295565bcac8da1a54c3da5f0d93897a526385ac6e8631d1ba8a1c86a36205826f4d8a54a44d91d4cc356f230b513fa096a8343949255265b92725ab70b186ad45bb464707))
(br 89
(br 135
(k 7 12 0x7f10d3f9ec424a57eaac4a5372ac3fae6821726f17286c5d533d8b91fb09978b942562931164981e682a53fadc2d4fe2154e1bcfd978a7222528de444a5544f67f0a53d856e82a8a147337bf62e03990b534d81be8281345fb5b1faa755c6c4254346d365b855a144296c974985c96c7312f2d8449ccf7272dd4e2c45aa4b291513d8c18e95158c34212b1a8c6cff23)
(k 5 8 0x952e44b972fd16f2724f230bf4287f9184a94a7f10afd8b851d232956a689fd3f1b))
(k 7 12 0x13a8350c4e4ffa19062728b23a731fe3f44d5fe7145a0eb6890ff41843a735323affa1a9429d0a398a726a8c93fa8c252e12f091514ba9d8e274449cc404d29709ea9cd238a1447d6a539a284a3426c7153a962956a2d4e623e4f14a671124fe7aa7428a50d3594251d14e68a128d4bd0c545014eade1f23)))))))
(br 133
(br 90
(br 134
(br 145
(k 6 8 0x8d99a6c3065253642a89a44f9762674d23699a53494d9f49a92712f33a8b34758a8ac4c14869a19aeb484a8ac44d9d6c1b8854bbc1cd3e5fc0c77bae2345)
(br 136
(k 5 5 0x2cc83133418972cddf1928a40d2e2fc4fb356737)
(br 91
(k 5 6 0x20f4b49c77a0e52d83331a223e8b4484a6969b60c0c8089b4dd82eb)
(k 7 12 0x41c1ca2b049ca3e93bac66a8a93acc49d0699a065d927759454ad210e3195992c3ac97998c1819664cc4d8551ee1ed5e3992e69a5acc344c18ca430325d3440512081a6deeb14052e3450159901041abeae2bcf74b17f377584f96737097a6caf3d8694fd2d83350f74d887265763dd564041f469a6c852e155459773383811f03a5a6d82ff))))
(br 146
(br 85
(k 7 12 0xf71ee26c588d2771ee619a89b1d49588a5c3be3606728a6e1e09e289529b7b9011de9b4bc8c4d8669c4a0985117b891c6cf725ddeb310f405412e94947c9f3be465b90f888611c51120288a569e283350d2289514d529388c3232dc3dcaf308e3114d8a0a469d2969aa4688a55a2eb08f28a22809a2a5)
(br 89
(k 7 10 0x14148c8189b77c444f881a7e32959a2254991354590ea532cdc444f2609031dc615143cb3468a95ef2917ea49411a27328e919e53e2469b4a932505214045793ed152c6ca5a02688939fc83079398d29f1064b1ee8e40c98a8a84a7e463454a9d)
(br 77
(br 163
(k 5 6 0x970e74514d99a463aea69d14b609d617f53526471b)
(k 7 12 0xf723f1b04ba3dde8fd4c8194b43e3611e8f860c0d3e52ddf1bb491f236ef1014e541bec3ea6a50e230a5209d8fd2c23d4b0fa9adc3de521fc879de8704a4e77da7a7e363bd0306943d4d3b2312e8793324673a2887c0e531111b989294b9d61ec478f6973ae2221eeb5b91b14b4794b7790187ccc13233bbe364ea0d4a4a41ece234a7453d3e8794f77c6e4677))
(k 7 14 0x444831820a2c152852cde228f087a3e65528a527cfa14a60cdd0f47adc2dd3a50d1123d2ebf296099208e29494339d2c1c53a424e7234f96e03bc8ce69fa7895274a5a4641a7da21529727c1170332a648187141a757eeb12a20d322028b0ef32a0d4a20c634a52e1327b25d1ebb))))
(br 154
(br 85
(k 6 9 0x2460cea541c6d3315e2ed198dbbc44e424dc8cc4e22f70afa59d6296670111e23d2e11eb1428d1468690eb1d723248d2b14a8d123c4051e971a23bcaf89d2c479fe77aed1309)
(br 127
(k 7 9 0x26288a949741c64888651c48998afc40e628084186181c8501a5a3246c989064ac8509406469b09947936262a926e994489b20288a0d4a22d2f266670ea8f4b9134043f92e9512a80a6c8d95333880a94995ba0e46bb)
(br 71
(k 5 10 0x11945d4f4dc05fa974f98c0ce24444bc65de49c9752e029b12e12e9bc0e62bb)
(k 7 12 0x4aa272f14f8491f45c0c306322251988bbc45901425762071110e4a933095990309959889a5d124ac24e73714a598c14fa3e2657e22c8ca469b08b9b8a532acdef290fe778888a53f8992950eef5987f47ca5a221c4a53056f0cd9199e32ef4d8c13ac8c919a58639bacd5e106a5a469b16675b44246713bd3659c653e26cb33ad7f1b))))
(k 6 8 0x11b77d05291c48d8b713e5fc6e060c2bb7fc8456c57c4c95a98b326cbf0718ca0c4da5459cde0711))))
(br 85
(br 104
(k 7 11 0x1173308d27495668955dc8c22e6a2763a8921e2aa8cc7516a511d879311099aa248da955e4c48ea2576ef03cd050f0c216f333c97c26a8b46946624249ac744a8a0aec4dd76af9acc51217e8b43d66fd13913b1b8e84aabc39a764a0794a87907a814ec94196961848d4584a913375dcd612eb)
(br 69
(br 154
(k 7 12 0x2149899498da48d15e99933a79fe4ccb37bd5445d125697eab84795a972cc32a26122945face36294aea12892cdee2bcbf4050975cdc5da662fc55d12af12f408bf30da497cc5fa4ad5b44c5facdee11197a148ea348fa5f13295d7411534cd132cdef19)
(br 146
(k 6 11 0x973ac2f97eb308ea12b310ab98795e0812f8e2b35fa4c43d6675adc166f721e43d555fbad0a84c441e4518789314cb3a785051e8595889a3e32a5)
(k 7 12 0x144714452110a5143ae823deaa3ae8a858896e1435691e972aaa295542a25fe44488a42ff23699865a5c054b1d101448f7499d659a2e10b1112eff99c3459a621ff33aa8a515e5fadc98bfc94a3a216622054b5d10152c5d099b87fd450125684895214a5aecc61e25c3cacc43e6284a3a8905f5986544a042626544966b70ee4795e2b52b87a9682fd)))
(br 132
(br 146
(k 7 11 0x91a22611761d6bb4a91e1dc9b23d2e26f5380a0425d02097209dcbf26c25dfa47da50a5113a2cc8f2fc479672b9b8812a7118792b14f5dcd646650eb184514996e4094f2fd534ae4653499d4c5fa573725723889e427459a156319)
(k 7 12 0x59849cddd654e4741429414443fcb7444f2ad1fe4de220be972ee4665a2c74112a4cbd370614aab72ba08950932de834598bf4468614a898bf48f2264dc89d051959a46f7097bbe26eb4294b33461578fd44c89d44cd2a2224be650fdab933226eb97933478dc3292f3f4be25f133f4ea614b83a90b1919432a3c588c2ad12330830cc523a0a544b898a5ea7d05194dc6e5a54130a257735))
(br 139
(k 6 9 0x890ceb311ea51310734eacc20d3a1dd0aa59288910a39acc24a53a089d21602a57ec3c4d6624d5120ee831fa8952abc87a368690f5064aeb)
(br 146
(br 48
(k 7 10 0x12e91aec4a9555050a4c5fb0f12a42bac5d8ef4b9d67915250441c8d0a29eeb4a89aa1475a044295286901504a977c8d371b12a4b84da049575abc4d89f24c88a54bf1269b7594113397a5c17f558884d9271da0a15662e49f3bc43d454b93f2b21e2a53e515de9b14542afe46f7)
(k 7 10 0x12309f4293ab314f47a9429552126b30cea54293148c4da9480902b34ec3c52aec1a50a204ce2049b4e8a0bf4f29714a548a797e674287717f534e87912350d4b3ba7412f234ea6ddeeb088a6cbf918bf08588a6dd60674993e8510258a7566204770f226d0b1112f42ae52ef7))
(k 5 7 0x4adff1d166758ff91c3443d472dcff98bf4758b33ae824064735))))))
(br 95
(br 89
(br 78
(k 7 9 0x1271d0f2688ca204418859bb461a23ad17ed94388655b8654343296efd4c840b34fd29632c75a35510219458c344996efd4c88184d141c5064084ca0c2f8d2851c53e1747505d58c647923271109688af12c9b3896265498712056f25)
(br 50
(k 7 10 0x15181a12495ee7f22c9384dd0d68a259a494c2af0811268592a6cad88e9fa3f66a8b28a9ac266e184b10ce23aa2bdd0929a064a970aaa2e6a474fd08baac35063dd0947446e62fdad91d1317ed54869fb4510e4252e24d5e17c81a1cb745cd66e16e9acc44a66222cb7a2c0c44446d0b418e91150523a2bdc9bc264a99)
(k 6 10 0x12542892a153e4cc6c459623c901448550aa794c89f24c338d17b8fc4dda2516224942c3457846da2849fc92abc8b4d90326a92abc3381ca1d16854c845a12850538ea124bc5326c952e81)))
(br 73
(br 75
(k 7 12 0x7bd566a8e91d7ebfc2c6670d274aa87bc7682b907ea1a615693a750458ff84cd445c74fdad884cd50d4744c931424c2fd9ba020a1d55171d0c2fd0c245cd57265054d3265578654e884a0440ca69d21250c537b995621f45556285162162534e9957325)
(k 7 12 0x1628510a45e4a9d04795a58973314287124a6d4ec0c21a50573074293af7095cc5fa16f3116f2313b07938848b92764b2341dee2742b51e9493a6d09d2656f23819fc27cad448818184bf3756994b902fc0ce29d9885cbde0e8b093bf4ca24b270b93db369a26b3704e8ca993464e2e59afd9891d11630d160eaf))
(br 77
(br 146
(k 6 10 0x1352dcda29e8f13ab781cc45893a40a5caa88daa48da14659a90d8894140881a756eeb25240e1a2144faa6362dd3b23)
(k 7 11 0xd14cc526670d25299a82fd23618dfe7e9015261a8509f8d95e3fc7f90d166880cb072de66831322248e9966701868b707120e62ff7ed5499a461ee7598d032333313299c8ce21027d13338913550b14446199c34a1a4611707a9a062ddfa869950745266424d1918f73ac75ccc4c9170326668c8ce247c818278ce894592eff4188195e994243fcca46a2e0335))
(br 117
(k 7 10 0x18c5321a40881a18ad91a6448e1a5ca7c2756e4dd114d49a935aaa6eb7998569355499426f35515528112554a229aae4c643450c875493f2526f3526eb781a2c31909588654c91147422ed68dcd52511642830dac2ad54a896ba2945aa995330d54868c34b3a0643c953a13b1d435350a9214ae2a57251c714ec953e83)
(k 6 9 0x1727faa49d0714ea7caaa4a2b45ca7e6a6d1524f8fd5548fa6f455b95b405372b466a62a927e6a891373a90a23d6b4468a12998bfdfa2045c95311928328ad21573430ad9ba3e6a97)))))
(br 135
(br 146
(br 75
(k 7 12 0x1533e832cad729314a498b194883153579dd0247aec949534ac8ea1319408be9438899488c650e465090a6849643c9098ca744c6caa0a224e8612c65233509a99941e50a22c5332ae526b3102274478534383e8c35f5dcf6212309ecee81a98610fb111233d9de529b)
(k 7 11 0x54a4c951025ca949d182177035289d59c645d899275662656ed108b5b95e3b8eb1022676554caea50fe2ec852a4ee43c8e363bc19d4a2956f0318252d4c52a46759de5224d2306899cb240a953a9b1063b8eb1164188b5ca949d5b841baca58612c8eb84a4d5e42440829a4c8b3285310a8b5ca943d8692e50995a544a6be1ec878896e42656444b768a64408e2688670ce3f94d265ba756679))
(br 126
(k 7 11 0x15e930b73fe6260a6c12aaf499e42a56e254d157889304225ff314da0c2ec84a6d020328a33145a129b7f8aa9948549a5c254f24252e0c27520c4c6aa19d2a7913284aa223a84cde825d55598995262aa989956eb317623a98994a9d051609d2e662b33c8655748dd0432a6480c5d06a5)
(k 7 11 0x932a49d1524eadc4b85b9e4d14eacca488b346629b1de3fcef5d89d24c888ef4dd024e972972468884ed4c594cb372e5267959a143bd2e24cb75988da6e622ec24d624d8a7acc9b42bbd321764b9434dbfd16132bb2cc275069b68d541f4ef5d840a22ef2e5661febb0fa2f9de5ca4c9b4b931262994cc3bb4410c9b408999888da662268bbd06a5)))
(br 140
(br 75
(k 7 11 0x86a14a520e3bc9b7ba0624e67452227f844d0288bde3a40c88cce1a4dc9ba26f726e89906ff9aa2ca2877acc8f176ff1164091e7f9d45997689897aecb324dde659ac240a2851f44793a49ac460a061220422363a287794a6c25e4cd4b515de81274a6b37b8ef28a27cef84acc10e5377a6c54a3c779524f9f60725)
(br 65
(k 7 13 0x2154ad17f819c7368cd491c95de3bd671b0fa295a2117452960eaf2125790d13584bfc988812dd82ef4d88b548ef3fd4abb0a52dc98a7d16136d18683fd361cc39a153f0907fcc55216f1f23c50e6288bfd4a0ff45d3723d0b3108f42b047fa2e9b91e60a953e8b9a8889a2a527452a3c4e8a52ccc19ba7c5488da8b23305361cd3e44433a04d113ec15285293f534ebbe4b03)
(k 5 8 0x8eaaa21245c0c849a2f72be6a9321aaa8f72bc60a2e6a262608c168cd5de9b)))
(br 75
(k 7 11 0x5c911a2c3426dfe19ddf1d2424dcb93fc5d89f3c9ee3fd83458e951214950f3450ef4dcce1a7d1fe4753a2a2b3868ad3fd4a1665f25e779fe80a1b5132a6426e5ca92850be17cca4dd493ad163a0cabb2e45ca7c9b9732f3fe6b090f7afa3e7784bd66f70b34f9df03958eb2ec19c498f25381ace9e2063dd7c0fc3099c7b81c7d2f0ce5165e3dbbd3725)
(k 6 8 0x1eed126b090ad34636869090e6d19abac4d64e8190d2133575adc3fe123acff0ee778734fc6e3a1a2852761a9b)))))))
(br 127
(br 93
(br 90
(br 88
(k 5 8 0x12f1909591c244650a26c833aa0e2549b91c3444d2b54e6227e83839134b88325438a6e472d)
(br 151
(k 6 11 0x21e25a9a9b6375308b86a1e121405119fa244053677a5d0796ccc9a855c450796c4c26a991329543880cd4954b93f0da635392d1329521a36a9c9ac053723)
(k 7 11 0x137212468988926c8da54c3351638d89b4d66626d3591cf426c95918c213721136619688cb444b919266b7538a74dc867a41c4f64280a94af6514e4d89b98846c7941c442a47941c854a0a75bc848d8d18c8bfa368925e1335087449062254e27ea68db2148d364644dc852f2d3484dc8c538995b8a70e28708799a9a29d0191ade5a891114051941a948b53)))
(br 85
(k 7 10 0x23a23c9522612465a29311d4194b1b12e4bc5ba231d4494a2b4891132d27e52c654e23a8925da31308b8e9fa4745563a8908b2263aa55b91d29452adcaabf61e2c47ea5c45869319fa1842f91e8b5492b26a8b11630cfd6e8996ccc23a58cd4c21a5192de12474b723b1953884a3a9346441a3a58cd5a323)
(br 75
(k 7 10 0x84bbe32931fa1215698e5b3308cb052d7ec4c99a128c9354b537231fa20284cd6463f44854e68a13358c8999d495969a44b5263f49b9de32cb66606556cb4539a31989875183551943acb453936346af35466471d0954d884a6e4626e5a10685206419d4429033ab4632b1)
(k 6 9 0x12358a6ca906f42a9c9ba264851106d1e56e33a054ea51124c953474575385f225522a4378da9b465622a6fd2671d52859632a7099aaadc0fab78ea94f30f))))
(br 85
(br 145
(br 142
(k 6 9 0x6104d99cc35f2dc90a022b30130cd42a8cd102975291b3dccd2870f42a9c5b8e64d59a4d44855a754b8a4a351927f3542c241cd1a4e9193bc27e673aa352ed1)
(br 88
(k 5 7 0xd14bc244bcb4a8936549334258e1530f1533308cd953546c252f0d)
(br 79
(k 5 6 0x85212971352561223290a154ec71014656a4d612f7)
(br 151
(k 6 8 0x12e8496b0d08925d6b2d0d14252f3521a9a9a25153584d24969655154d86921a88852d4404c69710980a366b33)
(k 7 10 0x15912f51554429215acf43bd2f2d0e6212f731d0a0c7094cd2f351362756e4b4428892556b358d85acd5ee4253327aa7638d14245390980a6c53c64ef137334bd9496839d44c716a849a297868673dcc726668a12979a85ac0496c249994ec70e663a24989a21ee852d6025116a998a8c349fcd61226b0968a5eca8d)))))
(br 137
(br 82
(k 5 7 0x8ca2c8ca5cd335262fd1ee29cd14b879554a5a7e7bc65171d)
(k 7 10 0xa91264a91a732d48ea6a8b11a45b1c9f880a232d99898bf44e9654593f5acb4638b546499add17353490d4b42d5ef351a29aa1e63cc51a1a30f14ef722e53b1caa955ad8c725a8ccd43ba22859fa2e3a8926a7ea5e468ad23c8ca163a2a48e90230bf4298ad45a36660c240bf4ef137569128d23b195393f43ca2a6b1968846c344ce7e7bcd411b339fcb56a97))
(k 6 7 0x22e5acb45a9a2466133521e22e8d2a65b3312d2ab0f998d143d2d556871d1fa23335348a950e3aa5)))
(br 129
(br 77
(k 7 11 0x651a50946e7b2111f68a424b9214a5830d11f7e91baa85acc44c636fd38afc4a8b525c5356ac190a524a5fb0f16a4fe121a4b12342b7514d5062128d2d52b57068982735aade1b2310d5a89ac2468a12971822966ab57793523427e84a366a6d5389714f2308d539a2fd13f2baa5458b184cd50719)
(br 69
(br 95
(k 6 8 0x5a93a692329f1fa4a5194453546a5c2d53216a5f2e4714687123cb94f89aa348dd4c1c4b98fa7dfb31)
(k 7 11 0x2ba9735020a0c215528f256719aa7c848a5304899a84f69a2266b210539a5830da5adc948b53056e4ac46cc5297ec3c528a55a91a4d4218699a833d4e3ea54182dcd20d25350caeb5068a633db2834ad485112a51122bb3134cd6a683131429319aa354e23c23d6b3706d3056aa706d5a9c4a6834952411fa5198842a262238a0d3f19))
(k 6 11 0x94cccd14261a8d2422434f253334ae1a4c5fb0f0b7869174266a43d177eafc5385f1c4a722e84a0d3e59535469622135711a8f3589ac5c1b51a11a552143ca9506a714a60b4676295093465719)))
(k 0 0 0x0))))
(br 139
(br 85
(br 126
(k 6 9 0x9329449adc2b7414d5120a641d054a2046f282a5159205351034139bbd671b1665292d464448a52266653d067e11341046cd5125054b3f5789acfd8f13)
(k 7 12 0x43c30273918a72227359c6c127518789bd6e3616b514465aeb1355784d4e6890e6b38d8852d49ea629b8839f92f2be2668cd44a8734e96a15ba0cd49a9d4989119ec3d0aef26a16f4cce6895aaddd7090a55485050a5aacca57793d4944e952468b510a8d868b72a4a724e4b0f152c79191d0b3a0cd42c3419acfcc705b9314fd1b4111ab59aabe2701))
(br 117
(k 7 11 0x10a46d3e5bc34868a727e6b090fe4990349cef24a830d18692a8d5389349c498992548914a8724cf2ef59881c9492a948d5bc3c598f613b255ba0e15e5396e1ce3735848d108344bbc4688d3dabc9395321e33a1ddeb3054c1d0627aef598ef91a7c4584e93246bbc9f39ade1ab5)
(br 89
(br 90
(k 6 10 0x9d2270d07b3fc6d0703d93e7109f1a27b94868a963627c9e9ed3a7f9284f88b304f7290fe5f93f1b9ac0c4e92f27e1a0ae99a549d264a51114a8734c94a870889e4419ea7e36ef)
(k 7 10 0x2941ed5eef41c5387f4a54a4f93b0324e5b8fe435de464d10f6fd8187f14a264a5328a544bbc47541378853dbf6360f62e526529252956e2a2496826f29636fd0a1a2e4a7e87ed9445c956e4953d2e4a5ca4f7033cc3c24dfa2160e2c4a0a6439a7c7e87322c7f2dd1b92a7606bf))
(br 69
(k 7 11 0x4d411ea55b8a5054a3c9d52c94398a547cd53e8308520e3223294a8279235fa4dc20d4b190838c8ca37c956f0f26a4d5193d88f13d549118cc94418e21c51f354f89ba028f06552959608c18cc944481c6329f5051f355bad423d6a272857e94313a4f9b64a0de8f46c690da8d11a548e22251e11a6d5ca7e6abf)
(k 6 8 0x4d43066a26a1f64ac711e4958e4ea7d07191197e85bd04b12320e2a72dcf27b92c3c253077e84f9e436a764a162554266abf)))))
(br 129
(br 145
(br 146
(k 6 10 0xbb0868490f3396e5fa6c8c89fa0d5231dde31d3624c9926d6f4113624c9b2989b2fc5d9369733ac48c8732e5667587317ec74d96e9f12e3dd6a6396e515de516321723bd8e830c7778fe4da5ea27b)
(k 7 11 0x2349f2943989f8dad42ecb32dc9b5a899a9e4cd069b5f91953c4dafe8212a1cd36b53d83e89b42afc39ad53f4517e27e5468a973d824c978cd156253d1b132539e53e214538854d9551a0de5ba9c2de7e9b0554da348dac446d3646ce69f24ea7abe9f9ed6b0d))
(br 91
(k 7 10 0x4487b8688b4fcec1ee1a4494abb066a2e6a8d07b14a294f35392c3c3c9664d89f26dd6494399134126a8d26a92a7d16bf1093983aaa62247d1b4f68f5d847a1b3f425360839fc64bf14b3743c4953517f199f8892966e2961f530991c652479073ac7b86d7d16b5)
(k 7 11 0x9b0779e54e23d52830a723c838c90d23ebe11ebb2ce6eb514a5ac3c2d5122a5d61629b59afc1763da0e8a9a83f8a72951e19d5177a0e760f2a58787915a8b5fa4c26d1e107358d838cd41c66b5357cb39b89b26e83a368b24eeb11b3dd6a42883a4cb33c844a3cb945ced7e28a7d136214a541a9c2a4714dad44d8598f6799dc9438a4aa1a6e20e36514214f24495c20d4e8f9da2e329f)))
(br 117
(br 145
(br 119
(k 6 8 0x11b2e4474859fa3696aac5551a5a9292e48ed152e14542a9cb511d4dc9556f714e548baa7f3d42892d149ecfca95581ed4f454b89b25a8d13646d56b10969cd6e8da7d6b0d)
(k 7 11 0x4f4b9125548cd5aaac21d6a4fc2a5565fc6e3a12a972ec33556b5968bb2a5431525cd464b5312a10aa7aa83d93f519289389b9f9ec8d0439fa5a9f5ac34559722ad7650e3a1569b0ab5dade4b092a69f97e2e449686734f89fa9c2d6869540494c953616b3d27a92a6c92aa556f7))
(br 135
(k 7 10 0x20cbf2ec77acc4b6525ca4c24b533189ea4b53398494b52eea69b5992549cbc948935cadc5288d5a897aa6a1a544bd66a18cd426a6b596943077d4e7af78e8b1a872f0812148228695286852b83da54b710a9b84d4e4aab)
(br 150
(k 7 11 0x2ecef15e599372f1275393354d36b7086c1d1b668b31432ba0e4e2032739a7c3360e2ce5e5b9010e65aadd3619a8b0419847966a4eb51ee734fafc2ce4e83886cac9497286aa7274f9073bc54dee779cc4692ab997a5c1e4afa3a5e7785dd7d2f2be97bbe2612a9296b3327f132262a701494ef97a5c4a91346b35eeab)
(k 7 10 0x1de539069f9ac6c7782255b2f28e8ea4aef89a3e1171f2273f27e77c6e02204a720289a2429d139aa3444d12a913f80a4a9b0b397a364ee3a44e4aef7baac4fd2746e022e60e2a6732e49aa4aab7b91b41c8d83dc9d1ba9a8655bdeaabf))))
(br 85
(br 123
(k 7 10 0x2825ad4c548a9a9ccc23a9aaa666a51354cc77c750a17f3566acc26a890af57c9dbbd132dad846a14a9232afa2c8e94c778ef9688b8c9ec22c972a66a4b5de8ca3e7f130a74249ead51a336a229c19cbf42c944954528b1d538e2cd8c8b51372554846d0b1d14542a9cb513e25d6225ca2a163a28a972a2853dc95df23)
(k 7 10 0x2aa5acfd0d0bba093f4dd1657cd486c6c48e5e29c224b99aa2c66ad67f2d1539692d8d892cbc8d0b99687b92d4e470f15b1764bcfe26152c791844cdc4483c9ed2b2d12e2b7635d8afa5e972be97aee5b138483dc9496c8e1e10aa72d454d6b2d123428b35ac348ec2636ef))
(k 7 12 0x46d0d5a896c6e1e256972bc5ac9c19b2d4ae5216f2b5cc3c4364e8c9365bcce0e25c25c86ad64e87c8c4348715b93a7d6b1b77813766a7d6a2157f1b09f10a9b5f89b19b1b5a8ef26d2f237bacc11f2d0f70d5a85a9239289519ab596d4e1e4b4931095aa1eb77784cd0d8ca468309998e5e5148cc34c791a5c16f330b796c4d1e4cc5b8f72386ad60ebb))))))))
(br 117
(br 95
(br 130
(br 79
(br 133
(k 5 7 0x11d4bc86c9c84c9416af12e64f3512597a8e93c8c4493a45a122357228cfab7)
(br 91
(k 5 8 0xda2e4e28b136398735c8a31cce28d08b7f93a890a31cd2340e223085cc8ca3117031cce27d)
(br 84
(k 7 9 0x13b272472f1478791140e5e1069d9392741d2f07139947478d85ca4e6b09da2a9e475524e0b9adc1d1648c88a3a5ccbc7dc9c93c953a6310328e7623b070f651c9ea64d51140e5e3ed2524a831723ea8e8e29e473f)
(br 56
(k 7 11 0x1f485518834ec9c51c1c2068b7f8733fd0e067399e2b52764e3fcf1839ac10b35979437f8b58395c39a362642b8c28d21546146ff3c4438ce7321e928738d95d6a10b4316a7d88592c9d3b4710746c5593a22dff4348d06129a1bfd273992513b270fb33c8e06a7)
(k 7 10 0x6122495a4684a144250b2f1e24488728cfa3c50a0d30116a7dd6c34c94b94ec9c106611b4919fe7d5a92311615c53aae7e51ca78d92f48c91d1e131110931bfd0a9b2362e6222e4870a393a7602212451238090988a1cc28d)))))
(br 128
(br 159
(k 7 12 0x2a66320cb3092a1c8b548f12744750ea926e66205672f045a1c7b538fb53c814dd4626692c755215f8eaa5274e8a30f6a927573230a39e36da0a722d64e116b99188b8ec2c5187f20499146a9868a9265e20b393a471d4e854a344cd1a9d5cadc5188b448614693a11ab92471d54897db53508745c2d0aab)
(br 49
(k 7 11 0x3496b23025ea711475fe25e472d026cce2e52f23a985ba74a92ac22e3b0b9ba0e2571148c5bc75ff3324a2d485a65661fe43d6c9689b92d1d0ba98b591c3c4d946548f10d30d4c85aa5c3fa644683295532a3968b71325ac34929325ad4d3b27)
(br 170
(br 169
(k 6 10 0x21725055a14ce1bd3a4bd17230a726e8b91ce43150b92a470f14e518f14e8839fe9b2470b4288710f2f41d531b14e0e68754885518929bd3b27)
(k 7 11 0x1271471b0d32306742a662dc4b93253c8cf629c21e46a9274e62a4ab13b251fe1ee46a72469941d9c3fd0b419275192f42cff13ab7998a725ca3172234aaa921a7fa3699266a4a7646770ff8da5e20e979bc8eadcff9988d4742e66b2f26b3743e468b06f0d2ab428ab1bc4eadd1243532b3))
(br 38
(k 6 8 0x22c4595e9709bc6ca9c9d1aa30832a9335b88722c975982ac9d463fc9ac2d5e992a24951d6288eccd6e475258588714659adc958a3a99be4e9d)
(br 181
(k 7 10 0x45a1c39adcb389959d1c458e64b5474f5442e65e28d5193cd413681266369192d8ed242ac7b53883a5e7b2b845946ff1467b152ab3b84e90749d52432cc4e9cc78952859368b43d4c3f8a716e9d398872ad0621c859497fa0c9ba5e4bd3799aaca33b8ff4bd0b26e4769365459332173716f275988d2a421e5e9b0de43c9c22cb343c2ea637)
(k 6 9 0x2467fa1669276919fe85a14938ff48e6e4f55199a3420ca37f83fa7438a2d6f2b23b491561bd1626c99274a943828cd3394751b53))))))
(br 65
(br 127
(k 6 9 0x43c8b1c4f15441365495d0246de3652a22670d40d2b88a349aa5a938a791899ca483c6c2ae87234589ba7b2326ea1ca60625c9d99c5495e56b1167539168492b2868b589e31d)
(br 133
(k 6 12 0x11d48ca1a8f251552d7514c96a92c9ca8a824581861257d0c3099d2e25c77102670f15a952870c2574c858c7492ae440c253a22c4251a6155894a3a9295d473711da387d2648ea2d0307)
(k 7 10 0x29c9d09fc9e8aa90a787c0c4ea1a0c28d47446d09538a733ac66e06146ad48eaa4426ce2767e4de06b1438a8952a713329e1b273dc8c2b94e42525a3a0647484a355126684ac64609d21461a3c9442a929bc2445a06a388e90a215634391a9e1eab)))
(br 135
(br 89
(k 6 9 0x274f1132812a685842c448142d3656c78a4f471e30b4ca1c2161245aac4252e4591222c40c253a25d32b7)
(br 129
(k 5 6 0x5aa744396ea71fe42d0e5ba2c7fa1642d6e9b1164a54eab)
(br 145
(k 6 10 0x2d4a88849fd0b58d24274a92ac38a6ea32507b2ae2258ae445817485a19cca894d0e5b93d525112c439d44f622c892349d21556a7)
(k 7 10 0x1ec96a6c8b1164d2a63b9175516e2aca923af19791d85cfc2de1a4bd1d7888b7f842c95564942a5035b0b54968e7b16a45bfc2164aab24b0ba998ca489d3b9160ff3ba9c475fe97a2eaa0c35b0fa5ad1cc626c9716a54a1c4584d136715abfc26e4aab2223149b558a1c752d7fa9ea673))))
(br 142
(k 7 10 0x15625a2c42cab9bc2449d6e54dfe24f434dc84cfd4991a9c49cab26f0b40828e0e939656f4121629c6f12ed62cc731670749c26cfb0ba390924ea791899a469b14e732be0735392e868b7fac493851cde1614e9fc9d6e4dc53d0c8b4adfef1)
(k 7 12 0x1633320e9bc2c4d90b5194f2726e1fe85956712e5362354151838bfd4f1b0ff0ab58cdd4e1573799c8c42e832522219c51cde4626c4290246a8c2c5160e221572634d846d1d46677f9091092f97361504928ffad8a325c9d5cc44276665a89b28cfa27511849656f2b))))))
(br 127
(br 142
(br 104
(k 6 9 0x155a19e28b1064b8ef578ef13a8d559941cd3a4b83999d3e0ef4e9434594c859364699d56750f21d52e29c46cdd55132f14589b20c20de28b57cd42ac2f863879cd3a22487a5d5ec5)
(br 132
(k 6 8 0xf34b0c6859de6508b4b89ba22653ccd41cc83448973c89923602c51de4058a2169ad2d1a08955946510b255a04c614e5194451a049ac44f285)
(br 153
(k 6 10 0x4c9524ea0caa8c69b2ac20d3a4b831aa536559d43bd4e55b3420489539564dadc9b89b2c6aa42d4312b29d36b7a2823557372caf113685a8755428af1e2791e280d566a8b)
(k 7 11 0x9b92b4de8a2a651cde6a18d55a19942a46315a8d9b92b4dd43aaa14419464c44dd4626d3e4dd430694fd1d07554295b52451cf751cdc889e343a2887a0c2f96e7ba8d8a1374588ba198c4fa0c4ddeea3aea64a1a4e3c4795b8a93c51648c9cd0e6a4a44dea6a1d5422ebe1dc9f13f459388b24e79a192748ddf6b429231cc52ce64c6864d449ed721919dc518989e4e75312791bbd8aa7))))
(br 154
(br 104
(k 6 9 0x10d0e65885ad1d36559d41cd2e1d43990da9a46524c6674dcac349621565546a224ae12858ab2bca78da0c1ccce1093ca0c4699c715a8a190991a6c26c939a636830ce7ba128d9cd0a9f)
(br 170
(k 7 11 0xa324f0116a26ca71f69f4288327d331b133458518b74595f014c93353ca713253cde063ee37212021d441ad48558c347d88b3dd1b4294f14639becaa2ba41a2cb529d272bc419f653c6e622ba81a2c8da157311)
(br 60
(k 6 10 0xa30ef34a168310926e69235472b2161470911a8b3ec990d22ba9e424bc9090e8d42e22ad16e28df63c451c841cca388bec88a42485f691c250a0b739a9c7122238a0d6a9f)
(k 7 10 0x22ca320c1d48d90a22ad1464850991a7c2ac9727ce641899a472f0e6b74591f49c7d96a84c8d47011374ccfb9087da5b4788842a7c8893790ab61227c9194c3c4abc8d2d99cbc91adc9b89194d6a48e124ed2349df6a38098c0a3388ab309d51a588a34cc4d91a42d1642d474f9c8b52b65c8e29ba36563ec3891b78a142693138ad53f29))))
(br 134
(br 90
(k 6 10 0x20628a9f13f2d7783bcf230a7ca2aab0b41c444b93e5390b4584fa9d3626c9f112308a734a3494a730b41b441950e3e87d4593729ce63bd0b49c24f55a2c4491a3e19e4f591372941ac429ae301)
(br 162
(k 6 10 0x812a28894424e854fb44889a265146418b742c2668385c455a28cb7959271a3234f9e44c9535396205541c9da224ed1ac842d066884fa154f2788d54909624ce232d)
(k 7 9 0x485294b42a4b726e424b563331069bb44668809a516207594c819d1aab09d85a0da21bc9b2c426d163088b58ccc26c532f906d13ad54a593391a7a256d19ca4252c46cccd1948d14cc99d2468cac589a3291364693385c86ca48441c9c2c65290a64948ab26d0b90d3c468b98590b8088b2ad633326e2169f419270d29b53b46aa85)))
(br 150
(k 7 12 0x1014acef0c24cd6e25d37211de1a64222c83ac921949532aca9cbe2209726ca3358ab2a67328e8efb13655963333ad5414f11a9856ade4215a28efb4fc45de4850995d14588631cca74ac106a7aa839cbe8eef889532a72f80ad41067390a0220de226c835792b08d8498d5351490a032f4b9531a42a631a9a612ae424246980a3546c5)
(k 7 11 0x2162dca93a8ab28c8332c84519063c53f110a913a46aac90a2280a8cca22c9390177888a0d1aa710680a8c46aac9390177a7d0a08d2a4a327e370116e5490114e30a0d1a1f4834fc456a46d2b13653c3c418a7818539370f2b6a615a7d46c8428c83958d1878d1acc258b3d)))))
(br 133
(br 146
(br 79
(br 90
(k 5 7 0x91841d1caf1b19a0f311a28d23ec34265061c4d29d)
(k 7 11 0x25c445727d08b5caa42acc668a14308611c5320e29d888448e29d68888a0268c34ab2a23eae4a36912f4b96e7ba3a2cc83a39473de46206599069d15694a161e790897b838a0d3a3c8f724ea39eea94d8991b4759a84a51b3dcae3bcf755cd44ea02689ef230ae558874e9ef1142d5416651bde361de8510b473dd5620c6d0c27d5c85ba4f033453b41))
(br 128
(br 170
(k 6 11 0x1de57a3a4e46d0e9b22c4b93655a24559478d888c3c9acdd16851165791d1a61a8da64599372ac8791840e6297c3d27888690e234a6d6e9d)
(k 7 11 0x2d45496a10f5ad4d0e5ba6c9ba3615c655aa64283474dd06535414396e9d0a9c8c5a89d41967371364ed050e2cf234dd564bd4113aa9c3d6e3710d2052e2054626ab5505324dd115454d5053a4d09722d72535414e8274afa392e77a4f4b8689d49c4ec3ea625c5aa64408ca5aa829d13a4290940a8e6e63))
(br 135
(br 77
(k 6 9 0x2acb954c9493a5c8214c2873dd572306321d3a1ed7251cf755c4420e82629093dd56810ef40d3a40d722829da98ef2cc97c0e52b7)
(k 7 11 0x214a096e1062cd0a61948af29642a12b34097297083a396e2cc57166b7948832ce3622c832cd02990b58490a548872dcb981819cee458c74310a14c7a33c8c5bc0d561373baa66312c344f2a0a0455c44b75988151d3721488a5c51e6251da24094388bbc21e6219d9a5cc0d069d))
(k 7 11 0x10a612049196e9b102a324e28e6e166972465ba6c5050a40a8dee1a259a741a2695994556d433189d1453fbdc4e99dde9b088a16aa216829188577a8e8e750a39b8a8cd527246889359bbbeaa1a33721a28d0228d5633531515094453aefa3a0c9b893a049bcd42cd5586c45ee46c55c8c2ad0b3728b112aa28e6ed127228e9ba2d05df1d))))
(br 154
(br 155
(k 7 9 0x10134491c24404a1a364fd6f1d45aa4a8a8a20d015a90108b32c76129712340e020c2819955a0b74b9161164b2dcef1d598409e34312e548f11956a8711d426863c4a9336365741a642b91ba39095692349d09808ab1ee16e653b86562a643dd030913246b463aa3)
(br 120
(k 6 9 0x49cb70f29709f4b90143899c065e8b10a5192f49cef4fb444b8833bd36405521c4ef136670ae8310f0113f8fa5251e3693a7d0ab510d778ef4f9310553368f1f11d88bbd064bc51c7ca8c9e0299)
(k 7 12 0x101080c9e1a94a642873f15a4193e79559730909f7bb4494ad4475de22d095c84c8349725bd3d1684a34b580c8c7790923f1d405022ce5bc048f9ee779e4d15584bd2e5b89715a4194685a3c242031f4b96e8b5cd0413f6f1eeef8d8a4bdc155325ac0421cb72669fa3685195325abbe1a2027ba2cd1558214b780a2d7355)))
(br 142
(br 98
(k 6 9 0xa0c248da6e7b91b274969913ad11462a4a38d8f725c874e834a828b34557231521ef4110a3dd2eb34c91f20285459a281040acd2e1233dcca99518ab25d16b7)
(k 7 12 0x12eef4dc669e2d11e222d024c6221de9bd06464c5013c498a032314984a06ca8513e44a4646d0d3c622434ad92c86c452312e4d946b732855a14f721e156859fc449f880994f14dadd162ac669e29d13a5194b49e2291995a35513e524ef4d88147d37518a09e35b4dc3dcca20f5b4de8e812b71148c7884bacca332add3241d37458ef10258cde1345))
(k 7 12 0x20cef204b716e2648b78a0f211065c84f936519f4992b6b5a3c441554fca50a4de8a514f724737129aa9494de8a992424289f1e48fa4ef1a29f69e51c888f14a6ca8528e51cb7938b9107478894791d149089719c4b9ec58a1c58aae462028b5bd566621451cea48e6e4dc88c1d0755689491365196f3928a77a7c589a278a46534a3d14a2d5622834056b0d))))
(br 91
(br 90
(k 5 7 0x136f71470710794a1b2b0c23c87338873434fa9f10992903949e30f089131a99c64a2261b01)
(k 7 10 0x5c878d6c97c063a8b25e86a3a990f18ea1a3c50d4b54f459d4458814e9322655a41cef132ad3290753c4368e8eccceb4505c9de80a572f81895c0c5cc064e29d0115a4363a4b603337bcd42752b84901819552aa9692d132654ec064e4248ea0323081276024fc0dde4748eccc8093e8e91d77c8dee1e44e936ab206b912f81ca42b9322645781d4e1f25))
(br 85
(br 123
(k 6 10 0x3ed4143457cef8e8cd4fcf411642a8c42ace360a777c76475504fc8d3648ddf451f68f83354f1d406673511d9988ebbe4725)
(k 7 11 0x24a9ac7c495f64953580cbc215254d60224a9ac063e2a7258784b6b6fb206d177a1caaa4a4763e4bdde2a72587d5c4493a474ef43caa4049e925a1c3c399068784fc96064954527f1d91bbd0aa70a0aaa850652153643d53254d602515354961210a54d142153654c9411acd4295223547357d8f110942a5a2b28ed4e4b0f11d9fa5aa2945428a92748592c8ddf47))
(br 79
(br 90
(k 7 12 0x4ec94268938e72d388839ee7110a9b0e23c90aef0e22a691a15364bc39c8ddf4720d14404ef8d8611e43bcf2411f646dde819c4e61e43bce681a4e714ecc43c8738d83cbbd3b0906728b1b3dd36468f14c826c6d523cb343bd0386841e8a81a0cae1df0d788939df4d1c4e67d)
(br 66
(k 7 12 0x14691aa677953aa89ebbc4edde979ef558d9e31d2467791daaa070d0e21c6a61eeef9490386c947b88328d032b91d14ecd7891b3dd092127bd6c93c0d2f39cd456cf79389d1357b9ccf13888b46c9d116f1548f712446ea65723e939237b9cc9fbc53646d234a491dbd5b09d938671f69d91d1ca996691bdddf45)
(k 6 9 0x8e878972fb9687d95c7d9a2733c47dae66a40cef20e1f5df410717b9ded1091a5dde3dd479abee8a750f23aa521df451df03868389f5721de83224751c41cd03779e53b25)))
(br 145
(br 67
(k 6 10 0x1253ec87c0c336a223a86d564f0121a02cc6d4f1d436aa15a42a9cfba293f27442a9e4a2747311a58c356aef)
(k 7 11 0x2a44d99c4e952518cd4dd1c4767ea723a2ab5380bdc23b5580c9c86a3a2d60219c5aa6c46a3aa3a391d24a4963aa37b858c34236aa92c042a54592c754eef085335362a4ee2a254c94b92a3014b93f434a8c3d4e21b559383fa8aa32a296a5c47545428855164aa77793d2d5554948e95a474ad77d15ee7b))
(br 151
(k 7 10 0x4053321e56d0c80c0c24b5340c8e44881a4b0f4056a9b0ef4e91d43c9a96b01548ef569cc3f9de214b54c892aaa7511da2aaa929948da1440636b54dacc929125a85ca5cd6344fb494b5a3833a4e9b1f69296a97398a3a0e71213253bc25ddef107519d3643cad4bae6864d5254745cab49ac06667b)
(k 6 9 0x21e4360e8b26a928ba44856bc42ce4e81d561a3c483a075543d015aa6456a0287a06154b541850e1e8b40cef39a9c80a1e224e649c2c68aef40d069d)))))))))
(br 91
(br 130
(br 89
(br 79
(k 4 7 0x22e53a12529327921a89)
(br 135
(k 7 10 0x2e4a70795cc5c3c93242512451164c8992a84b8e681226505519ba26122248b0de9d10244aad4a1267912e1bc9b45a05732f1092b656d43b7a6f4140881112ab275825043fd749bc5de31d1378ea52204972061dd4fa49e64b0b)
(k 7 11 0x42d4b170791725292e7f12e515372e64e274b98b9be820734e8ce6f0818483791684a05729797cac1732d37a4e25c25c9d899be5f010968f502809e21132745d822966f25c9594f27079b786f2ad82165e3173f92709d20e811ea4e6f182ab22ef19f8c14065f1d)))
(br 83
(br 79
(k 6 9 0x1071821e60f4b20e8b8c11e64e2e47387d6d4321e93a2e868b992a87030fa2a5fe2a57249d3a21f4945d274d4e622c529fd4578886c9c2d4c14d87939bfe8723)
(br 135
(k 7 10 0x5a8f28ea2f730598bd6c3c97693a4a504c127e3cbc63b431e24fd1a4247d18278c7687231e25c9164dd2923b4748cee22c468551f6ca8e9de1a4955f23a46c8e7f13137a091a4951126f41448ff48d3703)
(k 7 11 0x13f3fc46c5c9f8276266f304469fc1ee4651cfe4e1350aa2a5723ecfe468d7fc048389ba04409e3079f9febb1e2378f26090d839372acc13c62e48c436663c6271728689c1e7e21a4f43c956899bccc469492ca132311a3c4f219d3f55d0dff1d)))
(br 77
(br 135
(k 6 10 0x789772f495231e3131027f889a045a9c6525c8b92272916b2378d24918b515b2ee0260c96861174f156609de270d1235d8608c1869feb549cac5c9295062642e4b03)
(br 127
(k 6 8 0x11a5a94f2d6469f2eca497248cadad4e32b1339592f27f2b25f338889fd3e47011827893338895cce031d)
(k 7 12 0x2032309f25c8ebc478aee4624abb81d0c929010e3451161c53ab991cac3049d25e56584b90b59fbc6021cc651023bca440bc57713202306562023c457274bb2fad67e25cbb1763c602b59793f2749faec318b9436bf2b25613b1348e034f378c10c21f4e260ad53f271722bf2d49de212e7d256b525627626999bcb22bc4cbc41f67eb55d93f07)))
(k 7 12 0x3194649cdc811c50107d80976449270fe1848d97cdc9fa2ef135c4cb082bd174fccb372049da093f3fc9d809e30711624c49a7cf20e69d27ea94688d25c4e89722c9d97c044e84593b2f80880a2c45a744ea4e1e7789857a5a972029d27c8b83c9f53e9312d4a53e0fa9f4ae8227e2ea32024fa2e0eb9))))
(br 120
(br 139
(k 6 10 0x12651c1d0d2953516a4351d27e6aa703cc363a4f887a271d52acc9c90796b148998a4b61a2963aad)
(br 127
(k 6 11 0x4ccb93144755aef11a568633a8404ef96a05760809963b434cc4061691a5b4f45880cd4a51438e9953244493c056a9b021c81a991ac54d64227e224a494b161e2ac79287350d2408ad3ca963aa7)
(k 7 10 0x44c2cc5aa9e1a21aad89c9c538b59ec3c21f1d295354c90f48d4e5abbc2b4a72a94a07953aec3288b3a8993cab43aa7e8a25e7129d6b07086c1d16628994755a11d43d2e9922d664fc4d65e87a2ca294a43477c74ca99101246ef9a92786ad5370b)))
(br 90
(br 83
(k 7 8 0x21a9f10392849b061b0f1238695615c871de895d92741c41e97031de4ea1b234f90320683ca4468712265a1e4611c64aab87c445da1e43c9f1398793ec18680f293a5a7d0f88935073878ab88cb45661a9ac8e02ff)
(br 127
(k 5 7 0x12d43ce21772d77c444f9de2bcac9123ed2ce30d246065185330b9a9234465b01)
(k 7 10 0x87c9513404ef10740e525598443d014e897a4696c043bca7d4e4b0f559134acbb404ef86a24a98bba295f9795651d532072f0e681a7cbba582ae5f013dc4693eef91881ca481aac40c7d3364b53879c444c1de47010ab88a46ef9a881cbc8190920260a234fa9c3ca090f4e87110f39a24888ee309d556ef9289f3bc27d0177c8e1b0b)))
(br 85
(br 119
(k 7 11 0x9b2248ea9c4465e0eb11968894b42b48980cdc15a25d134315b3785d063b0923a4753a2754e2bc1c4751e880a1f534bd1d32a75360f24e9dc4b8654eacc1cc9707a9d23a5da1e792987928b4130a24849825783d43d3a9b85c9492a6a84a5a9c859912225ee4f613418e852a9c42526c50734e84b4ca81296629e4398de894bace1e4455b17)
(br 83
(k 6 10 0x2b457e271d1438e84ed4e4b0f052c263a1e428246c2626819fd5a08981c949293784a06c587c5c5552d9998a2b480b151a0cd919335cce65547949cdc3b88b1e4c26687939d0e3aff)
(k 7 11 0x23b172e41119ac24309094bc5cbead0cd9691384a06425258593342c3795f137b81850ba186093a84d4c24ea711a7c961e10d4753546a5a25b01a7c25fe9b141476264b456c2456c0c52a0292bde5e475258792501e55b092028b9aa4b2f21226d4f92c3e161bc3b9fc7ba164494b391412132d3fab41127f84c74495099b92518b09a7c3e2eb3)))
(br 135
(br 70
(k 5 8 0x4349b0773bd5a274b942ca7932ff4d94f550a77f84dbfe5a3bca726e3ac5)
(br 60
(k 7 10 0x42c4252639c758aef14a126ef629dc12f2d26f1d62849cdca5bdca5bbe4a29425c9f24d72a9c962250c94bbd37112408a5264ca09329d3c775c84452e534ec9616b313a5ca2220648c91c0d5388c942b7538893750dff1d5284eacc9340c1cc938ebfd8aa7)
(k 6 10 0x8697242c40c758aef10d4491d42cca23a85a048888127616890d288a3a4a48b3dc9d859964a2e42063b0b62acc4b54121b093a877c754a25b0942d1d629234bd030ae25a815dd4c54e9e77c2e4a9b)))
(br 75
(br 150
(k 7 11 0x474ad434224ad5998b091133bd662049d4a4b962c1c808b91ef455681d68af72267b892d4e032f4d91723a4fbdc9291384a032f5984bd5b4528a75838ad2e4475538995395a2f5b24a5ccbc4495a32d15df111265c9334ac8ec5d8a45c88ab44063ac57785c87580a2c1d4c65dc242057254cbb18e022631d77ccd36ff)
(k 6 12 0x1010c52961280ae4848be5ca3a86ab47b82570940e4a89d149292580a7492a16b9978236570921222d0980d3dfe9b266445ee4953a5c899a8b1d4355a28a7fc744ec058aef))
(k 6 10 0x47486ab4405fe9b1163bd5a10da7c0499bbc8ebfd3653d548093e12f859ef133bd5a44cef11684bfd362b48e87f2a60222d5aff53cd456935848ff8e851bfc137278ea7602c5)))))))
(br 87
(br 130
(br 131
(br 133
(k 6 8 0xc23baec27c839cc5c20e924dc83a082cd273727629516839cc6c3e96a2cc5b25d3e136991f5761f4b522d07291328b841a05171d)
(k 7 10 0xbb236a9a7c5ccbc8daa622e66ff117418bb40666434ff8e8b99788ba0ef6a91722529521aa71672f438a3a525ac343ed2a9d28eb94f84be230127c468fb4f845ca49cced628309753c75ff4321e8e850478ca61e8ed4d262ec7b17693979fe1262d92e37ce440c762ec5))
(br 139
(k 7 13 0x11a629529395bec519260f13c94e1e28e3aa744c3c53e09bd44de3d09bced2b3393ef13f93906740a5c95bc58a4e44766ef10ce9785acc9e9f65441eca3235565ccd5251e31d0f61de1642de2112c542d5659c859dc2366a535cce62658432b0458a6a5309ccf489628ab24d1a67049984469bc46926b19c8777885894d531b16246a3a0e230b167285a8e6e2e42352a5ccd4a9126186c25053978b165683)
(k 7 11 0x89a385caacef130b9c2e6e95a0c4ad2624e16495292aa5d91b434c7430c64b840aacef13a3a6c49a9c97814d8b5328f1d1772f498a3d0d3e24b4f296576133785acc18cee4b96b4a44bd6a8498e8e0c6559de66237012524ee368307996c3c096838784b45c754e4a451c7458a5243c8b8ea0e6e40533093809772f202405531b7d850c96519dc16b67a392e9b12e12709878679da0e56ff)))
(br 127
(br 150
(br 98
(k 6 10 0x2868324280bec2263a4850f11b011124dc74c2ab20207784c051d55d2c47e0214cab4be1e2047d43e3a971022a6952390947512bb2360ad4ae3646d06477da2ef1)
(br 90
(k 6 9 0x24cc24bbec31863519dc0ce299851a8307751861499010c31141bbc0f2ef49880ce54641a9c4046188a1e27c83a59019c86320d2e9b)
(br 74
(k 7 12 0x3bd4323f012aa47d1180bec56a56aa91f4460227c8fc05561564190931d0e1e61035a7d4655479499431849b3bd062030945d574b10629c83a191755ce43bd563bdf6bb286559534d834c05de4192b2234347d0710145ccc40880a2d0f30c24c69720e0ef51a7d32137468dea324d4e12b9aa871b28695c45f6146544b1419fc545068d14641bbe2ef1)
(k 6 9 0x26c991074d9df3312644bec3ed065d8a778878976389069b266126ad7dbbccb4511a538fb4d95a2028b3ec38933287093ee023ec9977a6c4bd264e556235e215a8b4bae4cb35))))
(br 120
(k 7 12 0x11b43c43ecb212564d94e47d0610127d462d48b41c7c8fa5711ae828d3e95c4427d071b7d91f20c41c6da21724acac4f84693e9595a8c3468e9ca56838bcd48f906778994d89b0a1d15393181f66f4546d26ef1de1dc97274a5a1a0da2287352954f1d)
(k 7 11 0x315354051d0388eed18ebbc8b9359090945cd18689eb448b8ea0c4ac8388a6e20c8394e68907390ee1c536808519dc9b4f88fa8c51a0f3b41d2e1ab508ed0d362369353921256a1c340635688925ccec59b8aab44a7a1c75070f05195c44a36420790c28d568a34f9772109712e952e6561128d5694324ca34f92f5dc44909338fc066afb)))
(br 133
(br 120
(k 6 9 0x4e52128a88c7d1715a4d859d0c68cdc68bbd453288b99428b1f3cab489a6e778778fb454b1d137598b53449ba8c28d165aa0e3e2cc950b659936990ee1dc9b41ad449946419398eb45df35)
(br 135
(k 7 11 0x11b4189d598d1408388faef49b1441966345dea5143055d0cee50d2ad124dde54ca9a0477a4d362365cd0d370612052a4a5113293746d124d888d5d474dda2ef418a093a89194d10b918c7a5d9e4184ca4ead44e9724992954e2219d2f40a5d6725)
(k 7 11 0xee45d071f1257ba6c4d912309a28e8519dc891029b272d192bbc2028ec4ca33b868a4c1860268a8dde42484bbc8ec5c495ded141cdc46dde137a5d1e1247d3780855bbc7ba6c8f888a0c4f8f24491741aaddf4b126126ef808b9bbc4e5ded141cde4a25c41927394041ddde8391141d0680d2e1ab5)))
(br 139
(br 120
(k 6 9 0x8d25620c59a7ca393e9383bbc2e52695893569f6c512a20cb32529395cd51d2ca2272d46939779393bd6a254a7344932e63c88168a0c3493e8eace6b0d)
(k 7 11 0x9511d498f6928b34abbc1a29d256b9848b31729383b1426a8d28296b144dd8b1d8489aa5b090a34aa7d3912d68c75deab29641ca720e834688d957112570914ba384f9c4c12c6730d77ad45488d315064950d12d47612c55993714f0d23a92a1a9323621d6a3c8ada4d2eb377c3c14b4abbc56b165a236559729f4ae6a52c8d956ef2a44ba9624d8a1412ca4d530f1de12e49d058a54cae4afb))
(br 85
(k 7 9 0x51e4a4956b4312e5d89b92bec26ab5808b57885dcd5f71f226255f64cc4963b134dbdc4762654e1e0534a84dd4e4b0f84829a553b13e5dcd443ea7257d8871e443e8e7720d6a176fb2a6309764bc3da2ef)
(k 7 11 0x404f11e2538a5778ef418bb3c5670f11a7795278bec899f683889a3695bc4fb778949e2ef0f177d1c4f5557784bbbcb52565a92d4e1e930a5c7c8fa36ef0ef86c1d6a47c77c1de241c83d4df63bc4b9769512eb52a72587a7c598958384da0e59d544d967258790f11b4d87159a7d015a8972ecaaa34a292a5aa6c5487b9ec9f4dc95357d83dd0c9344de32f))))))
(br 93
(br 127
(br 83
(k 6 10 0x77ca428e7e81c8441c5aa0aa39f891c2428e6af127b0581896c7dde6924e26e464452148cce4448788178c84a649d210de34c8d475308fb14a677a0e3c52351c7493a064d52716a9b91a0e9f)
(br 75
(br 132
(k 6 8 0x4144bdf73542c21c9095df64b51d83b1453e464b5038f92f9590325a4152d4ad4e8e25a6383a6c47df64766e13318a4ad8cbf014465aef)
(k 7 11 0x66a0c83c2c86a223463aef2428eb1420e1623a8fbc486a3b377787d17c754d90b62dd41131f808fb90a22344b586888bee0b511a24dc4758b3309ac766ed141a0e05f88cd490a0ac57d888a3af1779e47da6a16a223357d98d2a12f242697d98c919472b1f61d50fa7d4d361f699a46a9cbc9588397d331d6292f43497c4499c75df2d))
(br 79
(k 6 9 0x3ecef1277d89388996bec9aa5af1778f13ec49ad60e950ce19e0a41c7da46677889690348d0f2f41c25e4be5b110ef96c9ea61e2952af019199d6a9b)
(k 7 12 0x11d4b53268bc44c89ab4509569273146896b0b338ad5184052d4dad42655a689034cd36f18f93326668bc442d064cd36b5838136a39fc852302d5055499a63999091014dc16472f042693234d89b96898c45099aac4569524858a42497c452125b0f4dd4df687))))
(br 119
(br 133
(k 7 11 0xae3ccdc9f2522949f3c9dc2064a4de129701868214e1e773c9821473728212b4323aa39b9dca09254766e978489327c1e64a24e3a7768aac444ab4de6a28277068a4cef3712e424eeab929254461ab50b523f1113268ca66a0eeb58684cab499a7e9b0ee4fb463af1)
(k 7 10 0x12ef10450f24bcbdf65a816a953bd1c7d96b2f78a4c3ecf296825f45a3bece607d41e5ab58684be8a6712a794b5e29f11d25b0f12b2f12a3ed0f3c90f9689584d1cee15a52cbd2e2128525a78a541e64a8ea943d9554eab))
(br 131
(k 6 8 0x2553f2d0a2cbd2e8113e09b96a7d6b0d25e4fbc408340cfe7626cc59789529d0d3c53f0509f8689f8291f21a791364a92159a7de30b)
(k 7 11 0x86c8c0f7455467ef12ac21b2378a7c3ed0d2acf1344ee41481a1682ad437c349fbc5361e50d3c56618a4bd67051e2132b3828b362892ace16790ab4de0a2ad3785c252e03dd0e46f10a5214a992d4fa3a71a1aac8193e5588e9e32327c9e91262aae86298449fca93dc154f0f))))
(br 139
(br 119
(br 120
(k 5 8 0x1074193e56cb44ccb5a4a5a13e58a54859c88327e6b0d21a2955b1d)
(br 90
(k 5 7 0x26f474b49ec44215566089ca1e873293921634c3d1325069306723061e4b43c90b3d41d3f0d)
(k 7 11 0x814a98b094351123a56c4d2923a0ad3fc6e1a26aad476124749291b14e3af703c94aad9a8532163b09a084193e9d25e7f11d29a5e5aab08555925a08973284b957252692d10e216674b9965224b414454a0e62fa7c25cde5323a10b0b54e4a8699c4f525a0a231b3cc3c51c9f9a88921c10aaba08a72a6872acd30f0a544a7e4afb)))
(br 79
(k 7 10 0x172fb3c492a1ab521a24c899293956656545599ec145a85aca51b2e5f62ad1b2e60a2d4950d1539268578cd44a881c9484a5b3555892cbd1b87886a54a525735788851c4871567892b41c9d9573d379a40b26f1752ab917227b1b889e2a5829fc4961e4950d5a93527253e6b0d78838983250692e4a59cc1e0b0b)
(br 83
(k 7 11 0x3149d8b1559fc8287886782c9c82b14de20a6f20a294ceab3fce478a4e414ab628789bc294ceab3fc74439050cea55587da76a98b154d26679382a27992a5a829e2690932ae9e214a59e9a34115668c758b0f)
(k 7 9 0x3ec4953d436b62ad8b0f033a5f1d2b49ca3a56cb462a1a544c592c3d567f25e4dd0505f2e5263dd03258785692a4a4eb2d41c4943cc165f0f3f87f13756cbc5f12f1be56b925a9ea621a32d416122b6ab217378e89307949cbd0b5cc3d8a97))))
(br 133
(br 119
(k 7 10 0x12f46e8335030a1d0a4b897224ad9bc74a98c214c8d89f7b8a685a0c9421d37848ab0ab44a7c558ca224f28710288a5e4b0f12e12f1d4cbc415678c451b9a9354449f86887bdca0a0288a5c60a2251c80cdd0f4490f4da1e4ab5)
(k 7 11 0x344b54145a8ab44888aac79109a9ad4ee51d1168c942748b10288c263a1e480a74484f3092125593a5ca4c298ce14d3a26d1684a0494aa71192a5c9790509cc6d29829274a61ab54fc1c21c3b9a29f2222e6429792856a3a87a2c8ec243f949878772253f255589743c9aa1a222389dcd192a7d6af7))
(br 130
(k 7 12 0x18a6750c62a860699296b43a3aac51ea616a84a6c40b155617cb949cbc4f6362a66746cc5498a9c6c5951d2c489a38b138d0c5051da38791c4298ce81a9b1556a715b40d3b24b539383f9262d68e9b8d83796a9b137674ae5e51c99086b511138a9e869f21e6292e0c59f86f3f90d87cec4750288a032f438a72d41fcde294935aa6c3ec539fc5a94e719d880a6438ad4a7a9c9d3f07)
(br 119
(br 85
(k 6 11 0x4b51d0b14195a3c52d8ec4c254b54f953929434963b0f0a0c750a27aa778c6c13f46d2d8093eb54392d4b84392efb2d5257ba3b2f)
(k 7 10 0x14a793ec4c94af121e29e82b5252426a65a9012b5f72f0873c833a15f678880a1e875a892d4c42becb524e96a3af1a38ad2e42b52efb2d65e9312a83925424999791b1094acb5258783392e2249e9e5ef2f10b1b7d92f0f29d00f345969064f0d24f1b5a812b534eccf2727b1b41de29f))
(k 7 10 0x4b65e871f6434715a9e29f0fe12a879784ac9c4acbc979fd3e0d1938854d92752ce29f5a826d0f2f23626e5e9f7d88726c8d9fc4d5f69f0b580a4aa789f10a4fa6df72f55bdc2d65a8e826e4b532a6f79792f137534988ea9c34452a9e867f25e4768e4bdee9b558a5254b50cd4252a12a9b1c56b2d1e31d2522e65e1569ba9c953f0f)))))))))
(br 99
(br 127
(br 125
(br 130
(k 7 10 0x2ec832a64fa6c26c4daec83ab91931434a6ca62c49f0c62d9014393f3f51a5c9991b539624b4b195884a8c20d4f1b4f84da04b15d92d1369aa5a6912d8da7e032313648d461368ca4f5541854ac52d107274f89f25ab15dc1c27d465390127d36c1)
(br 154
(br 79
(k 6 8 0x448e6212bb9199c4652384d0c25425577232f84a972790ea4ac252ea314e5d86348c10b5398a46833685398c4388534a0d131b)
(br 88
(k 5 7 0x17eab28c9884b21d2e91a0c42484a1d2ead12e4392abb)
(br 70
(k 6 9 0x112ab17e4da8c2e5234d89199d5613617d2b3148d472b11350d5339890a4e66a9d2b918af4251b1526699d1283084a5c98a46519087322622ad)
(k 7 10 0x9b089c043ac452156a5c539014da2453838a554629c9b448a7242ad0c6a34bd944a8a728d0a286f12ec85b2846d3fa9a6cda2ac9b28c4850a2155a21602a712a5693626ca30e31b53aee46106af26c214bb338bb8da9c56a0246d0a46d76ab44848490a127556d5c4260225b014255b432ca5589b918bb2b47531a8d2e69))))
(br 150
(br 98
(k 6 9 0xa9a6c9f0bb888ab13ebba6a242eca651884a8d1a1123ea86530ea484faa34fa5c999765948d0d2252f1484fa9f51c1c4acad27e4227de214f658084c9466923651a7d7723)
(br 74
(br 96
(k 4 5 0x46686730ad4688d4fa8c4693e9b)
(br 131
(k 6 10 0x50c2b91a1ad1f4fa8c0f14f96363556320d2ad27d5546a0c596562869995eaa4fa6c28e32121a5d953348d36bb)
(k 7 12 0x3bcb2a6c3997626cb129c4c162733c6ca576234307897669558730ef26cd238bc42baeeca22343287194fa8c80a563c53626d77232620e65d83491d071914daa9769b909653bc848a18ce83b2a6e0209eaf09e9b05793653d4e62732ee22891360694d8e6ada18b150c788aeef102485013c4d29b2984095c9f2354697)))
(k 7 10 0x50c5ca6c8989741d07193bd590ad8c9571109777982234ef559292ad362a444ea2b6a6c89a36ef15a2a4f125d36ab306ca7514e12f2b0cabb4d8ef56841d1c595372b14ebb24260ab4d229c9b0a929d7689077ab4ea97306a6222a911154a6d3f45)))
(k 6 10 0x1192a65629d77214444054622285538f114625d07212325d9211130911240c65075323228de269123519234190955a344451a4463219c4690b0778a7d8b3d))))
(br 93
(br 83
(k 7 9 0x48c9d90b0722426d8a2249512f98b14f30f12a4bd8a2a7138c8c51024bd8b1396840b14694be469708ca14959192e2672f25a8c9a512ab23e0fa979792f0d297c1e265951d1b462a5c4a98b079992f41c97cd451b144f90734a5646f10789035b46441a6e4644d2e20c4ed063cde4574d29196e0f05)
(br 77
(k 7 11 0xa9a3a41e0a9909e2b8be48d0782ccc5b889146818ca0b0910e41d234192341cfa4cd234588fa1e898658ecc499a27070484bf1d328a79966a1f4658289f4ac8d32f11e222691a673f0909a553898a32de461a46d99cb4fa48c43c4c4b5055bccd1628c40a435340c4bc950f65a82ccc309024049534c8e1297)
(k 7 11 0x22642a8c1132fa0f4578a643ca121d65a464a2adc78bbcfa20c7e96f1343a5c47489cb52e2ac91a0ea325e6610677a26120fa44cbf2d0d22631d89c3c2572341a0f054cb14519560ce5f589231568909f3e9164b50548e12978f8ab2c4a3224458fa97898ab15689099cb6123ea5dde3f44f9632d11684c6427ca322c994ce5a7ebc41a6ba99c160e95)))
(br 85
(br 145
(br 83
(k 7 11 0xc526a6710a2149558889204858ed0c315023050a4a91d44cbc8088556895224852061e22428a153e1c4674686090f28a14892424e90a818ea6c4bd019aa0a2263a4d44ec14c51e2953b8812741de5342a5c8ca267a43cad31442a0c9c93d87bc478c751a6908c9450a4a8419c51acd)
(k 7 9 0x789dc89ab49aa9280afc87a028e8ad15ab126b0118a4d9071d8f88ea6b5b061468a94d563490d24d63b015fccc1e28d26ab15692d15a5523e9f2c42245f958b18f9a5061062fa34416b69f0beb10d3015fc5c628c5808809631f4a9032de73334aba3a12afd58c7d064bc9f1024bc748d29e5152195935808628cb018e98536135469cccd5244689adbcc28199a834057f09))
(br 96
(k 5 7 0x8b917133bc202852360a84a6c1138ea6d194284dccc809198ec4c4dc0e0aa7)
(k 7 10 0x14efd0f24593b1d0953162e22ca908b469ce662548d53cb44a884a0c954f9170c54d4cea74251b031de4d83cab54e2669526c1e3173c86f96916ad10a4bc69808858792156a9e26971522fd094cd5e0c3334253645d090c245d0a834ccd221b0f4b48c88b077b2cc65a6902de632d8b94e8d222316624463214f3187c76264350f1fb1723287a9c4fc260689)))
(br 129
(br 77
(k 7 11 0x10d46886d557e4361e7889d48cc182ccc5544fbc419d4f7ec3e625550f08dcc5517ed3e46991234688d5f923465054188d5686d3044699ca6a626095c9191a7e9233060a638789ac640cf191fb0fa8a373115197a37233053ea71358ca0b09)
(k 7 11 0x13320b0995a0c78bbc4f48987a0a106673063250e96183193593d465058da9c2868da0d4e23695c8c95a5d62334538e27d2e53ebf10625679788aa93e9aced2b5f8ef29c8fa0c5f1062fcae464852b20b094b8a746453c1582a3))
(br 81
(br 141
(k 6 10 0x8da7a9c4cd1aef1ee9986746890ce6ca4f9214c63a80afc29cd24a866c2632474fd3150925b335f845a0422e725cac445c060b0713626e0ac1)
(k 7 12 0x9693bb289b52e3af10b2d2e3a4ed0629cfd14b4aeb29d8319274b4eecb2d7891d25a37c0495a6622cb79ca768382c1c8e85b82b045ba3212653cb4c12d824e5a6096c4b58a8cc865603063b6b54e5a7d0d2468b5cb642a74da5c1371d8f84dc75ee23b1f2028ea4e9e095a352a14946bdd5a5f20e2e26b014748c88d56cec2b5e24191920cad46a2c25c833489720e3a242ad0c71d46a6d4f23))
(br 120
(k 7 10 0x4aa023a95a8b0958095aa715a80a643490f2b6b2b28692352f539314cbf49c92e25b0127299a0e0e2644e55180a1ea791c1416eaa1d421d16859885141453d944c8a722ca3459187d29c56a0a2dcea21d2142a2d2f1d)
(k 7 11 0x19491a6355262fd2caa992b2d24648e424b456d477ed56631d0b7348818e836b148553c6429e462644e67ea74ce0f05083458ad23a855393941cc1828892b27e8369863b31030c350599b061e2dc7d1061855a9908b3dd213090aa791a3460a0a21b0f46505080a6260a1d5a5bcb4fa4b50f203051068292d3aadc1245118642ad458429a48d1054b462c75022150f404d29d12d8e90f18b2db5c854e97)))))))
(br 130
(br 125
(br 79
(k 7 9 0x1070a398506c120229d83230a9c7d06255823148fa0e0eaf08354a4e0f2a34b9594460e46c54cb54520f2791ae4184f6518bba983e92aa323f534b839936956089b1627d1724a98a4dc7c4da9c4daee4709)
(k 7 8 0x172304af20eb9418518f72780c5c809064ae124252e23ea3a6d82ab13f80851cfc96c049f93f2c546bb89858c649b1465591f4dcac204d258aee1217cbf1bc44493ac4be51d074acde831279687b9ac057323))
(k 7 9 0x5bc4c2dd17ad9364eae42ac4d9415cade5617f5b1065fcad3e13e5b9f49b5dc241ec9f5389fa792b47c4f976a715695afc4f9769b848930f69f2564f89f51afc95a3e4ad1b5fa0c43c9f53a129b5cc8c13e8f29c2de3e4fa0e1220c418b787c4c879592553ea7033cbe564fc2536c1))
(br 139
(br 125
(br 102
(k 5 7 0x328fd5f8bf9586f15c3297e7b80a8c22c8d2f8444ea8d3d94e25a7e9944b4fd2fcac87c652aab)
(br 92
(k 7 8 0x24e9513e89891cad062461f52e9f51b1420c7b27d8a254c594bf4958fd0ea1c4a94fa8d7f2520248d5a4ac3692ead41880c8c1955a87519232464ba8c2565656a0d3e17e9f2624acac4fe82214957884aa8ca932c0446921548b17eab4f735)
(k 7 9 0x494fd2ac92889465fa83054d066b01090c7c8f0db3f062c7d2f2d11f4bbf50ead1118ca4e30469565fa48451c9c4454689cb420cde40901acbf58a2b62a6630f4ac54a4f01928951123dab52b24f010f61192fa553e958f180cc66aaf)))
(k 7 10 0x5697e27233c4bf091b354e13549480a567b91b357e0b74395e8930626ab1e217f358492314e971fb0724a25e6abf5c887a3c87a9c11a6d2253ebf66846a9c8304fcd61266c64668cd9abc49a825d3f254d5722159abf5182fc56983139ac244f44fc654e203235fb355703))
(br 125
(br 145
(k 7 12 0xbf17e734fc958b092628489f97e8f93177a1e824b51a25aef424f6089254751b64b094fa6c1ee9f628779ec9fa286f27cef4a86f2c4515528f9ec54a069f92ae42a44fe4a9b13695a08954680c24ea6cbe53cfc80afcf6cd)
(br 85
(k 7 10 0xbba9a2415d0a4ba6c62912a2813f2d62d644fd167eaf0ef96887a6e4a12aef4d47783aa7d3725a683155e4dc94bb1de4d896a1d8a979fc244688d778ef0ef44c4d0e22c9d2a6892345893e44a555e2675f12d3aa4b4710a9d8bf0e6ef4b4ea4fc9fc0484a5b4792d4c3a90a9f4dcc4468794a92e12a54e4b0f202929254057e2348553899d3cf74acfcf6cd)
(k 7 11 0x103106465034d9b4314ce4da2415e89418f70b99ac7cef5684acb61e7b2061071f8d9479683163e83a868318aa31456292a25b3120e8fd15075357828f039aa343a8449852a9b2a620c972ee7e83b161251414e7e83b144da54548a95f8751b4954dc9498a3e06d54a0c3a92aa39fcd5729f)))
(br 129
(k 7 10 0xa6bbc98cdc22556bf48c107373bd232fe128710f28af113ebf4c92f11a9f0aa27e8b0d263355389748c8793b31929132fd2384a6c4da1227d4e5f8f14360e27c8d0779ed0b0d0c55390f4d84fa6d7f2591ae44794e24b0f4d8a72ac92c3cbf988af93f3707b4be4a2ee9e9b13e5d9561564da7c8c936bba7a9c53e8a26d0f4ae4abf9189f254215365dd160ecd)
(k 7 14 0x1e22345163a46a6e471311d26e264248ec4c5fb348091d9285364a53c763e476269b91aac4b90778853cb4a2c75259184dadd1b1254d91b10aa75cc8d461ef2546c4b443d1b428214c23dbde4b1d91a6caf05063a91bde4a4754f13227095581ed2a44aac1093aa5cf15ba6d76ef))))))
(br 119
(br 93
(br 127
(br 125
(br 150
(k 6 10 0x23c34824d361b55347ad4954fcc42acd2479274f8931a49f338950c634ad54e891654785693e55a3cea2bc9f4ab0488a32b28a6c24536a7190b713348894f8cd4cc314fa9344e5e97)
(k 7 10 0x5a94a2254e0694bad497a96124be321e31108588c258b3d11e27c33a4e9b29c49d1e5f9888324c9f0f1444ce49e02a7528426032715a42d262af0b579274f99c8891b8ca02a74492703ca7ea5888811e53f8cbc428c49cbe4e4bd3f8cc252f35))
(br 120
(k 7 11 0x5a8b59ea3c9a96a9b26a6296a1324f91e5709f81a666708f23a834cadcbf3112a4450b4188ed4c4c96b1128e6e26a8ea65332d4ce132835b91f07d97c4d1b26a26e3b3353a9428e5246d339e91326294c6dfa09f4aa644be26a70a7b2cce5b0709aad6324b6222649fb463a4ac9ba7f1926b1f819354b4968f22b49b3a94b1d9991d4b425f2d8396e2609b5acd44c826e9f453ec761697)
(br 90
(k 6 11 0x10104bd35a31923651a6e589a22128923684a6ca588897913098088da2446e62713444bac6333513397a164cd374652e83c345950998883c6e02224974bc8da7e232d)
(k 7 13 0x2231d2645b9464051128c254d3633192631475254c1a9c2488982444c1264a72dc4c4d50144cd2304a6c065e3143acc63b330a214ab7409075888522423b114493f4ed02a55384acc42c52b076891340c0eb2db2a3a3066a16260cd606102589833585c242b95389a9c1633910b654187d49a2681b452f19034a8d0b40d2e23c444618ea1681a256e23a8911d44adc976891b12e6923aa54b54eab))))
(br 133
(br 142
(k 7 13 0x7713f4dadc3ea5c9b91e1dd0214a815b8b12052f0911e294ae294ee424329a249912af26c408e6a55b849abc9f13e77112b72222b96e3ba94f22947d0fa9b14a7908f9b86194abc3166f094bc3c52887a25a225c44a9612ab0b74d89b137354c8498ea973e93f4d5a215a4da654af1)
(br 102
(k 6 13 0x9329444adc973441324a926af27c772dcf22052f0f26e102a53b892a052efb0b392919a29071319a9de3686ad49484ba54b38684094a4ba6c5aacc8ca6e1eca52ccce294ee4ba566af1)
(br 132
(k 7 11 0x9715a29512b71518dcdc479568d823d6f1346e961ce6eb526e25e26fb08123cb510247a0c304ae57aae8e20c55abe6e1368515e892c48110a4bcca3ab052e1e455982891a2815bc644a982448c11268957889528b714a5baac40a5c3b92e65047cdc2dce652aae2279878730af26d2e8108998902294972cc55a26227911e3b9654b995f6344588b725d02c18c8671dc34adc97222b311280a956b25)
(k 7 12 0x5b932f106525df646d6b250b79d94b4fdf6445013c56a16ec12acb52660e6559e4c187a373192a94879561a335788688b34cbc44dc772dcf24b9f646d572598825cf649a225ba0cab3c4254a578bee8aaf16e4b87dca64a869e313))))
(br 85
(k 6 10 0x9512a7b11d4bd4e5356e8904de1289629412c48928689a5d2aaf0255372bcd429e0684c96a643d1b095adec6237099bcd4276a781c96824242de1253d8c988778d8c584cde5e1bd0911b44a9e3aa5)
(k 7 13 0x2944b94af116a4c49741c589f64b96b093e84b68efb3c446e62938989668f4368e83ad5361cc879f65ac6cf1528424f30f1419ba0ef121e44de34757a4c0befb20eb5478b5163a384ad4d66fb3991b424f11668484b6a68f1671b98ad5362549712efb166f1578fb0a9c25f6731f65ac6cf152a7c2be1e25a92c3cb58484356a58d2f2d3c626262879e24c5095aa6c78a9606b7))))
(br 89
(br 133
(br 142
(br 120
(k 6 10 0x9b28c26c8742a5c7b8874085c90f0f10f1b3dd2628c9723c7ba14999e66a1cc8c90d330ab29c6d4b171461ee659a8f7429355794a2bc42afd3699)
(br 135
(k 7 12 0x1fc2955e3f93a890fead0b1206131919a1fd4a232735b847a14cd13e4c9cc9614d7224c9f30892d741333f5a55d43a1622791324088113657a4cb74453abf08b926888c28742909136613f852c5c4092588c24e6ab05c94d269188109ba09856e4944298a9287384cde2297)
(k 7 10 0x51c244c8930f2339ee87136b7999174cc5893f24aa2ccd03098ca5c14a871364de1214b418b9fe3613a88a6ca7842d05366111ba0c5c1ce6f097baac9b840a8c92abccd7b842a6c4da5c4993a4c902af13a40a8e6609988a1441cf742a6caf0f24d93a2bd2651b3636bf)))
(br 146
(br 102
(k 6 8 0xbf267471412fcc29f17e46d6b39079309021cc254f3291271b276630f1f626d2e1c48da82895a88da24812757f01)
(k 7 11 0x3ec3ecd2f712e2aca2becb57b8bf2dc9717e55c0c5597f1b23651cce4b89d5bc3e629b13916a5fd1e8a51d1b06149a230f98abc5a91941888bde8e156518788daac4cd1b40c19e373b44ad602a504dd2d6a136f77d97e0a233b0632097a6d2efb1353995e439474dad48d94d9bafe022bb5314f51e63650c23c92e2d49747888abc4d93c974e9562ac514644e9e414622b539d361f09))
(k 7 14 0x1f7191063ed4f4f8f11137bbec13f1b98ad62227e57856c4ccd7bbec0f7a3c44f152847bde261e33b5787112a38bc59ab58c881cc60246c89a2e8dd0420cab52d37a3a02b5236bf12e89bec214b14f8af28cc13ecbf08123ccd57a06194815195739a0c304e681aae8f1984cd43357e7891313578ae478b362e3c5134c84d6333346c9aa3688d151323291834869428e2f19ab356b0d)))
(br 139
(br 125
(k 7 11 0x2b456bdc78a021019399e363c494a4a8524a7387878a03277b87b0f193a7d46a512d113250a5255e3354f894bf48893149cb525878496823c66b2726b3180abc0ca9513e4bb165a27d019aae423246c8f2064b4187825e825a97f250a52892f5acf602cd)
(br 141
(br 142
(k 6 9 0x3990a669bc2150e5799a930cda0a9443893a4d5e28c57a4d9abf05cce4fe1ee872950a2833520287a82a539aac1568740887498bf9a8432ad4af1)
(k 7 11 0x2d44353d42c3c157417e82b4954faae6a730929cc7f809015a8fd4961e4d5e2a525a86a7a4344fcb535788731fd56b92968494b3c880a72935f9014e49ca4c3c94a9f5a82b52b2d4d5e2af16a7888510798ad42149586bc53e14142a4abf24a9ead6022d49529413d4968269539bc19cafa0a4c224bf10a52cf682435e29f125a097e789ee1ecd))
(k 7 11 0x1fb2704292a7328c879eea59fde24b89ea5b0f3dd56b90fd9c878c9cf74f9270972d67af78086716e4f96c504f2435e27b87b344d55624678c3506464b53c47baae721572d1ef1914a29632f18e8a32bc9714a2963af11394d52d7baad5b13)))
(br 125
(k 7 12 0x28f0346cf71ef2d23624dee96ab492a5a56881a1f4798a6c20667a392f7b8a3aac5390fa383ccbdee9f3982147397bdc97a4b0327b1b0a3d4e4b0f43c2448d2f53880a9e36879251e31b24619479978a39e53f033389f93f235189ea4b2f15b137ba9424e068da024f87ba7ca313e9796ae425b0f438f643d1b4ed3eaf)
(br 141
(k 6 10 0x2b7554750f40456e3a11d42a6caf5f8933de1e9914a2144050ab923aa55591d7892d1e31d87a9c53a3a4766e13f354757e0a9a167b1d87c24809454c43cabd092953eb5)
(k 7 13 0x2b51d4bc969ef19106b52122d4ad24a96c75eeab23af1029d734b4b91d788194c52949b8ea642157252a9c13e9b86ad64e23a9b1e2a50f2968a52154eb9878ad28a9b294b91363c442aad4e26c39936ab92c75ef2305fced3e3d8b4cbd563c456aac4ee6e55c250e2644065e4fad487c9455c253643c9793ea2ad44fbc49287b94e851fe8229cb597aad4a1e21e48555a9d7303)))))
(br 95
(br 133
(br 81
(k 7 10 0x3c5090f198abc266069183c9a5094bbfc1ed024b91715a426029742ae422e94a474f5c840647337fc344e95e4c4972049bc0613252520faa0c643eca68a10af11e2b90f64ba066a067919949d12e8192b34444515374107d4bbc5ee3dc8b9ec68c1e360be3dcb74dc8ca795e2dd367b07d5c9fe4da5e66102215727fa5e131d)
(br 77
(k 7 14 0x30ca43c5239f9310f68719c972dc33c8e1e48dee4c4f7283078d81ed5e3fccf472dc5ba3278bdc5ba5e671d2461ee854c8f110a99252619990746d2f19b235ac345aa0640cfe1ec675787b23a8da25237b9011ee80bed090a63dc31ccd3f3396eb54bcd49988719c4eade1e2de0619c7b7b849c6d0321e99d1cb79891b2dc2761e2de06475318d99c19e36a291b8ebde4643c274c6671ed2f13a40add2f25)
(k 7 11 0x213034383fa357211b449093da0d5eab28a8d9fe43c849fc4a666275338e92526f0f1f73384a5d0e20ef723a9d26a514fa476127f07d8e87ba12ad42a5d7227c9d10e1e49d5bc0c7f02fc8d3ef716a27492c261e0f15a92dee976693751451667312b64dcf7a2892c3e6215b454bd0c4ce2e18b334b82b68b4d7b9ec112871358ec5e631b23aa2c1d5e93)))
(br 125
(k 7 10 0xa315a49531878fd80a4c7e840526af25c4292ea39aae4237313c61e3f6021fa751263dc0546cd044a760687a3628651aac95a3687a4d5e1ec970f67513e2bcf64bd141cc935789f518854bcd5724ac8792b81cec87947472064bcbe131115a4f856c265e4253610191901449ce361268957810184cbe4e4be66934b899a344264e9f0d2213274fa5c46d2d80c8d46ff)
(br 129
(k 7 10 0x55ab49aa4b2b09f29e6ab9101a789f4bc5aa24979a89f4244ea1e80cc64a9b1558da323f5360b5959375553f11464be4343c95a95c4429e6a5ac65121466b26a2d47d8ca132b12faa85ac650995a6d2e0835396a2ac9b04ed55fa8368c6458c3646ff)
(k 7 11 0x8e91d50573231fa8099a4c4f62be0f1726a4c5fa8ea02042d9545379a43f6624b6028d27d1d83bfc539ee2bca38b89a9ccaf073849093455f111261358bd6ce71d042a9cd139bfd1214e879257ba6c7b8855391b43cf78bae48b89351bfe46ab))))
(br 133
(br 85
(k 7 10 0xaf26a25c893c63af70976284352c3c578831d511207014d84b90680a6e1ab515e0a587abe3ad11a230498a7536294a0a248f0ea0c34113b238ea6dee1e49d083b1a86af0754ea6c528a568897275371d87c949b87540481cacada080d4e6832b6322244dd19504e6a526e102a51d682978e85192b4055e4bcdc68c6424cf23092e20ca9a86892a69b39c3e4b09)
(br 81
(k 6 9 0x494929f4990654cb143294a13f453eae44ce3a9a91d6898a8d1024b91a234818488325cfa2048d68c642964a1ff350ea4ec9491c3536b50a54c9015a89ac5d722958a4c448cca52c75a2f1)
(br 77
(k 7 10 0x3dc9a8d114ac12bd071913a133553294a30460ca64b0f1a24c93a3455ef108d2054528a758e90d13323b138cd14fa15b354750f848c10a681102609f4528f7408674053b23102949114ec3e4a9703aa5c52875478cb452664651181bfc2963248e02f19a90f0ea9714a47903a0a234526260a021c6229d929032bc3053e25cc141d2e1ab5)
(k 6 9 0xff424cd314474cab921a80a121a2b58c94578abc334b525e322b4b9788b991bdc8ca1a345198497266c0caa829a5d8a2bccd4264b0f))))
(br 129
(k 7 11 0x10912eb91133d913424b995a8c988a09072b2b612495092d4d10f2a752972ab11a789254e8d1424809ef254b841a57130752ae7e4053b314256a9b1e2426329185ac66564ad4643426260cd61268c643452e4ebc48c982848c186ad53626c832570904bc7dfad129d56ff)
(br 137
(k 7 11 0x16af71e23c4ff41846a0d115aabc16b2d4393a0d6adcb448e3af788a5c58c4ed2d0f4b9091fe0c33f88a0d0f089295a31d5792d12f354745c95b2314147b0456854ce64bcb53f24b238ec45eeab18a5ca224cdfe2acf12e42d5fe9b3a94b2ad2b21278c44538b5136f199bfd0622240a6cd11ef23137191ee5057268aac3a93352bc63aa3)
(k 5 9 0x3fc1a2752b4837fd2c7f9175ca8c5283162e975ca3b0f15a889175c89b1372529e3af7)))))))
(br 95
(br 125
(br 127
(br 81
(k 7 10 0x93cad01084cd64e9f15a2925cc9d3e11b513153542c20b3d4d4d32780c8c0d3455241a60ab99595a2434b49ca5a4ea49f442c939397cb94fc1c466568b83a891cd602633491149d2d4252119a848d301468a49722e448cc66980cd616424a497280cb449a16a4a025cc9d3e97)
(br 73
(k 7 10 0x4f9195889f26a82c065e2632d87838cd453a2456a03238d9cc26aa756a0215a3360323226362261e2b60e8b0ad4066a29d01448ad83abc0ea4255b2f27e6a2c4a78c82b5019990193cd6162e457a1296ab4878b98094d1a2bc5f29c84c058a97)
(k 7 13 0x2d4539cc53a02af0c618e6629cafa98af9acc4a995f0710b1ce562670125b0fa98b91d4968b51d667010a796c3cc69712713ea739831c052f2310a29d122261e2670157aac4d4634b88909a53a0287a5c96a1e63a9895c2453cb444a0f1b43e8617c808414ce6353a2485882a6a85aaf0112f4d6027526a43972ad31a5c56c1e6617335054cd6af0115a4b50580c6e468b)))
(br 130
(k 7 10 0x3390b4ba4b0912785956af05199e4645d2308184a4f0b4b88b24ca383ae424d238d853c8ce625ca312e53c0c1cca7978a31ce8f1b0b348e364ec9e1222ca30a98da0693c8c8da4f0711a42d273ea5d729f0b348c48e7f1b10b59abe4e2473346c9190b51cfc24d2e91c9d7301)
(br 133
(br 102
(k 6 8 0x2322ae6af726a7ea8c9a94524f355c848e8af749e4b2b0ab2e66224d5392c3c9889d2ac87d4e4b01)
(br 92
(k 6 9 0x12691c9eab3112b49a8e28c8b25e47451470a34fc9c93c5e623de4624c9f10a84a4f014bc949fa2e5195e24c9193ea39393349c4087b468aa9e2a342c049f1174bd161274f21d2742ab52f35)
(k 7 9 0x28c7ea4a274f180a5c28e9d2ae4b0f0934ea524a44fbc428de3019a8811669d92c9c62a8a2ae6a1eeab12b7bd164b090a4a5662c9d45499173dca29e32706559ab445d5652d3f05549c9de3019a854d6649c3c55c064aaf)))
(br 139
(k 7 11 0xa32ac98a4c55966315274c45949c3c3294e62ab42631b929272c69faac0712aacd322cd02f19ac047e89f49cfd146558753d92325c6d4faa64a24e7315a9f836ab49f81a2c234938089356abc4fcf61ed5a4f8fd49a5c808712a4ea25d5a4fa8e6ab9156518b32ac78a8e5a7e92746cf724c8d87b2cdeeab9587ea4a42aac93a327ea4e1e08d2a636b514154d532508523689a0bf602cd)
(br 102
(k 6 9 0x8e389524cd531733f4dd148d8ab7bcd492cac558539ec935a95392c3c0f6714b56a1ec40d0a40d4c21f533daa64b01)
(k 7 10 0x21e7123687a9d0127e81a1f2521e3c60e18b0f438999ec62a62a2acca28c556a4e5e18a92c3d0155abc29d6a56ca721e53cb58a0ab2f87327d4f2f9a89f1570f92c244ee864bd364bd521ecea2b49fa290f1ee9f15657d3e4cc91cfd0f3daa4274ca43d014290f40c81bdcea9b92846e5e28e7e7b0499948597a5e6ab9))))))
(br 133
(br 92
(k 7 10 0x11d0ad9490786845ce491d24f15063a8504ba471d45d545191626c84a8c8b2f83a95b33266a307542a6c8b83828cfa2dd171d13624d5a854bd142154624e1e4f83aa4c3aa8cab13e818b7959562832b51d8c3188b4fa0628cb795a6e4725)
(br 102
(k 7 10 0xab1454eacc4cd2340d364984fbc4811e2409a29d5997c9aa3a88888d143c53655cd632711561fc972ac2247717d0a9f5994314c4d4e229acc584ea9ad3423a854d4ea17d3f2349cdc499662ccab2569b87831a06276469b09b91aac408d14e936b33385995646cab4dd043c90a3ec4459b453f25)
(br 77
(k 7 12 0x93bf41d6670d0c240d15091171d0346db0d9396d27294bf42428ca26db357f8754ac8b2668a09f7fcd612514ff21a4ade2990964fa2e3a5f23249c4ae46ff7e8f126a2a4ca78a64919235489f429e28b8e9c42dca690d516ee7527e4e27c349570f848a32cc55a8a8dc8c1d4655991b91ac411e3d8a7690a75586c463b25)
(k 7 10 0x13711d27d2623d3751c94a695b4de4622c45a255611d4266f235185163a93246a33ebfc44832a9a22e0f1d0b5a6a0e5926a83ab52610278c74ad24ea288b8ec1d462b41e29956d148795b092122b5161c45f26ea09e335223254cc7566af))))
(br 127
(k 7 11 0x11d23a7309f9a8aa91a4fcd536117352d4c5a692b0fa5ca8c51509256699aa2c95a6d2f032322b484a7e6a49884cd536424569374fa57214051d51851a141fb174250a9f18a7e9214066a8d038a2c857eac42154e2928584838ac49ac04549559ac85171d13e22c9ea6a853490126b218ea255723)
(br 139
(k 6 9 0xe64d4b927a9a89f9289f24b3b3db3646ab10127d7216a92c059b0326a1271d1024491e49cfd24e78cd532474ad465272b5785ba5c2331d3a96e9d26a4293aab1192ad0a5ba7d9ab3)
(k 7 11 0x23a404ad4755e668cd4f96eb315e33566ab12521246e3a9b092add3a5051d4d84da153ecd598548e6b910929d254863a9b27a27e8a26e4acd55c8c4961249572669412e42473d5aa4acd8092542448e4ab91412d67a92842a6e0e59b353f03)))))
(k 0 0 0x0))))))
(br 91
(br 130
(br 117
(br 134
(br 90
(br 79
(k 6 10 0xc134d1f2713217e75508e359136539ae47891a4e9b23c993c869a3c9b0bebf246d73ad144c91a34ce2f5033a84ea1e445d2342daed32886708b81a46bf17e6bb4d627d)
(k 7 14 0x45ab210ebf14ebb35caa545ea891e4509b4176a13b9167d09b2f8d3478a15fa1e23cd71fecb15250afeee750c19c85647d65c44c1958f13061e10f659365fa2c2a8fa778089b29c1332335913a39dc69a2681a2dae8d0bb4d8144ee83a7ebb478f10a13ace41de4f015f89391701305af0b0879ae9d3e85fcfc87b4d5222e7d4ac44d033ec3d16b1))
(br 78
(br 88
(k 7 10 0x2a45fa7c81a0e32c9724681afdfe2fc48e9f3d234b987a2c46881b2c5245f3aacd7e990b95f845afd2251cff95893afd198eccc47444da6912e566266a4c749f2930f658699f427e7d69a7c1fda637acdaf17)
(br 79
(br 139
(k 5 6 0x96a46f11661cd0223cb946b045987925e46cb0fa1fd0b599964747348c8eced4ed3)
(k 7 12 0x94cec5c99622cac95a4e49d2b28d4325693c0d7e99091d257e1d5724c8d308191972bf3ed3c2ce0e4a61e8184ec5d114e63dc0c4ecde1e696b30711e45b1ce76d393879073409324d196225ae451a61bc79264948f25d39d3e46a7060877a8d2cf191a0616c9734c959ae6f10b2b33b37afe4e32cbf17e1f4ee5cc8e1f25))
(br 142
(k 7 11 0x53bfca5a6ea1c3d330d353c9c4fd0f49d6641d0f49d4e0e61dd4659c9d7e910b353a2e49ca74cd7ea117199a166b83bccdfe2fc114eea70bf5396429cbf35da66f0ee409ee4f011275994e11653cfdae11f270774c94e4ed3d45c3d964cca1c3c538b337c9d7ef1125114ee1dcb3378815383fd02a717e7fccce645c59902a7166409be4ec1)
(br 133
(k 5 7 0x49493892c0c59c9d7e9124a0ee59c964f0120623c3b9666f2fe4ed7)
(k 7 11 0x94ccc9920f470bf488bf32d032b1e26086590353cf5021a6913c4c13bc3c5990f3983bc96066089dc949fc8de234c733c50340b5c488b9116cb29e1e0de7722e021dc819e237a2dae45c8b21e1de2e3ed2c9b3a81f61ecb1a6399e281a4ed7409ec2fd221114a64e775c8a91dd32202879af3f2a417234cab278091348e1e771af035381bca95c85965cac699970f17289902d78b84d94e911e2b924d168d)))))
(br 70
(br 96
(k 5 7 0x4da044d9dc44cee6b889c751e1dc9f5cc5c1c51d4d87340d3926d728b)
(br 92
(k 7 10 0x7315e930a92c672d3272808af9593f1a72b548af083b4d52579bcef330fe3c9524fc87aa448a0283a1e7769a9c578f12bdae4ac959af072a448a2244cd7789dda7170b19c90322e80ce49cbc4aa1ae39a0649cad29ae8973c65a8b)
(k 7 10 0x3bccd032067f28c4f95ecb17e9f887bd4919695e4e4cb2fc48a9da645ca714e913687fa1ecb14ebf45ac426f5140532538a8cdc1ce670113f51a06a72a9163d43ba068b9548b266af6587d26680afc8bb2c93a1e4750f2984fc9d0fada9da6a9)))
(k 5 8 0x1a68114e206a75fa8445d9624627ce681a44a922d7eb1))))
(br 129
(br 78
(br 107
(br 146
(k 6 9 0x3b8b2f13048105cbc4b22fd034127eb786f458878df6f369027b24e2d45b3c46f8ba7c9397249d7f0b)
(k 7 11 0x3fdbc934ed0b0b9586be2d44f477b7973418783f927378ccac9f840cdd3f8c8b91969f2d44fd3ea79ec8c1ec9f5388d06db09029f2c62e0da4093b4fa9d178c89f0de8127a89c5e832706dbea7a50cbeaaa6d232a1a0442d7f4911a409633db585927a81a08a749d3706fafc4c95a7ab5a770f0bf9bc2ebb29))
(br 135
(br 146
(k 6 10 0x773c4c1444204f1659ec2fde25255d94865d762217e659fc931665f87f165976fa8cbc3c43e8e62cdbd965f8a95cd043c5965fa7c26d7f0b)
(k 7 10 0x4ac2e62629d37173139385bd4a5ce3414b6f659735d95d04b0a224dcb932e5e49c0facbaecae8211f3711639afc1c4ee318dacb5a87b48d4e2cc388b9235422949f4087b18c8f58b2e2f3d071a4a7a29ca3a9277b592b4f68211a9113653a049787d2e65615c8d2c43ec2e6ebf13e5c8815282cac4813eb2ebb29))
(br 79
(k 6 9 0x23cada4ab324ea710995a464441cedf2524b0b97821a1725102a793afc9183ec4450d3d88c2478c965e1f4918f6a7938a5cf49ed1e2ecb)
(k 7 11 0xf597b2c899179e829dff558c92f929252044c8b326ca7409e49ba266f12989a358a46497c94929234c894a225946d557e912321fe465045f996b111e314de7b938234b90df29aec4d252825964a0febfaec44a29452df11496ba197119ec265e0cb458589656b1908b18e665042cd75971123288c25ff2b))))
(br 70
(br 107
(k 6 9 0x2d4c10b52c8a7408da22c89b06bb29182528849cc93368bf45cdc45bc48b895a7e125392b4d516b9)
(br 101
(k 6 8 0x2a43f87b5455255172173413f99c369024f9e43fcce4bcaebfe564bd174f96d5853d50caea832b4de1e8b)
(k 7 11 0x12b5c9dc43cda4fa3c85a1e4a499bfcb99590f89a6c24e6e5c91e2e5361e26d0ce48a06261fe911364a5170f53b1422d724a44d8e645ae6860ce60ca4b99392350c2446753c65fe29d43879293fc99a12712e656284a9152a3048a9d334093354aac3b8fa574ca4ccb2574246ba711527d21ea730a2e6ebf)))
(br 62
(k 7 11 0x1024d8e65da846586bc8d27117374a57eb10ff4d8ff538812e5ae3fc3fcf74108b1e4ae5dcbca69ea9f2c596a50f2458751170f212bf3983b83cd8c26d773f30d041b4a93d93f111524ad0f45ac51e15c45ac49f09bc3c45cacaecb19632e562c66ebb7fad40f29fa124dc7f94e6da8944aea65221773f12e6722d02c5)
(br 54
(k 7 11 0x2fc5fa7e45bc45f99653936ff10b4652b2690b3c64a27c9bc2dea8f13e5d8c1ac885cdcf17ad747f860c3cbba0887afccb2ee5e2fc45a9c9b2122ea3d3e58cf42b72b44c85cdd1e44cff4d93726e55632ff538771e27fa6c3da9d7627b2f116b12223b879194a19ebfd96a509b4480a35d94925789fe9b29d2226e7f96642d1e53a444d91ec10913bbc54ac5)
(k 6 10 0x27cb10cb27c32dfe9bd05124246ba2cc140a945989f5391e22c79264ee143413067a0ff4fa9c1dd16cb2fc388f63d4bf35e164fa3c4f8bb35c9f3ccf56a264a51024acf6204a597cf58a5d)))))
(br 139
(br 98
(k 7 11 0x132529dccb1228f274898a52354eab0ea10744e7253a451ab90ee47836a449ba268d9ca1ef114e8387b9599625648a36460912f9730732c474f2a74984b8ab3089c99c9146cdc19c91aea5ab927248bc626810974090f5584ba05724e90f788992945293dada72ab12eb90812652e9112725e1e48a765e25c489b49d8587925c6512e810de1be4e4ba74454974088960aae3ab3)
(br 101
(k 7 12 0x2d48d050c7445ac54a2674111eb15a90f1944795ea91ae8795e8146cdc4656a162b51528ca3646ff04fa5c3ea2d4a25733266af46ae43fd612670911a1fe81a09644cce65488f93ac6562bcff8e881162a912b4f51a58c8c95a96ada5e8e962b3256d3878478d3879cc4989ed8503276b89724e4bacc4f64e4f5194692f2302f8c67db0b4d3e9d)
(br 105
(br 92
(k 6 10 0x1ae42cb13ea2c6b86503fce55e77898af958a794f9c9644e5226ba049ca56a983a3495a1e27ef16b835cde8b20e12d32ac475a49e27f5990f4ad529d)
(k 7 12 0xf11023b8e627e4e78a7485a3a475e24f495a3a2c51d3283993e810caa793e39ac67b4912b24ed7a0a5a8ec4ca3a16246de1129f78c953ab314a4691311a8e93ea57884091ad743c83a322a4739e9e31d1ae788399fc40b04938e6d79e859a3b278ca7d3aa7))
(k 7 11 0x8b093578791cd3e226f145a345992d3986f2ce4e292227412ccb41be92a0c95e29d11a4e8398daa52751e11ab96b89d5390729c53a74235268f039cad0746ae53e28c39a7444c6ba4d1a8f11335c39c1d1ab91138e8a32ad3aa7408409bc1551d2e4df2711d558b92124ae4e6d4cc23edf1d379cd66c1))))
(br 89
(br 78
(br 149
(k 7 10 0x69a646fa2a132f02ec063a4465e5850125f114c84bcb54517289d2e8299c1c3f822d74a587faecbce64242eae52e223250d352973412c5530f11ea08206762e53f250812f82a9fc8a2e697413786f52c47ac53327)
(br 164
(k 7 10 0xa5a654129c6b854cfd098e8d792c2c8e86f4fdae34c5c9bca906f259729797c4c5c858a175d25c4594ef1949472125ca5e5a026a2d635d2de2c4a71befea5d044b8b7d0ce7098e85ca5ca93c4ad95b50edf2f42e4b0f)
(k 7 14 0x49497dc4388ee3f91d37d744bda6811378590189a964748123a6f92822a163690258afc3b91ed31026f13e6bd2d320f2d71a6224df1d27d4f2722642e5227ca75064e49c8594193afe3a14117f6940c9d0f92bc48088f22ca0a4abf8ea1ea9)))
(br 98
(k 6 11 0x95c1c4ae0e4ae4e256a4aba5d4b4529b61f411222453222c9114952d2299268b9294992e881294849169136cbc4053208baea44db0b202608a7292992bb2948848c3c9ba4f2b13253cfd031d)
(k 7 11 0x22ccb282588a4a5645c3d0249c7348b4c22c47a665e24ad385893a9c50a023790145cbc5261f419e9749b92f49c48839cbe2293839c3d279eca493bc5a66d11644ca71414261e83d24899972b12729e529104d408ca22ca794ac493bc5a71d)))
(br 84
(br 149
(k 7 10 0xcb2d4479276597e7d0b547846a2caf65848d3345a357f3717e16a932bc5a91a8b65bfc2bc8aa1e9997e8b46ae427d4140422d96b13e87d2ba99a828d5cb4c80897c45415c90150417cfa4cc9c1f469a968292a6f0f3fd960b9515169998ca2859999cc23c45cfede46523a2b4d7e9d)
(k 7 11 0x196a50bb9b85dad5fe6d0b953a262e51326e4f9a727246ff658b949d373fd7e8d05ac4d1e0da3ead54e2742448b97c1c87a3a42d2f4760e8f12324e91bc51a41d0f4ea9da608b24647371e2b512729e4ce7b235c91942c8eccc8c90b8ea8c194b945957239ba3422ca78ea4a99888a029923b251628793e80a2e464cd2524b012028f23a87a9c9f21e1de3a8b69a757f3f))
(br 154
(k 6 8 0x9b24e7fb2c21644b4cded705b3d453e4e7fd3646a70ff538995f8d347ad45c85c9ccd36b8f12126bae646216d34a4f12e64e2131917e5c99653c8dfe8d)
(k 7 10 0x1096088b42445aba849cc6b91684a4d728d24a32cb98488f3fc3c8fab9318794244d91ec1399462b68f69a945085d38891d24fa26ca11f45f9c438d76520792e8da60a4c43d2f49b4d1e24c47aecbf7fad43194635da624669afc5861224e1ecb4b869a3c91b5c1c491a068a5bd47292ff8495d25f6f56e1ebf398bf17e6317224a5c9145a9657ea324cada8e1ae7d49b4e4e9d)))))))
(br 105
(br 82
(br 129
(br 107
(k 7 11 0x32e7b1f14e478811968c9b4f72709f488b358c944e91f264a723295d050268d14274de42d3f459323f458a833d4187b27c40d050b478f513ea09633d5387b4f447a35a32913a1f4a7409351973d4ad1f45ae44e62e44d1f44892a831f7a87b235a2f1)
(br 143
(k 6 9 0x42493d050220d62225a2cb0e64acbe2bea3cf6124bc8d898304913c6167b93a3c55a269392f7aa9c9e9ea4247ea2e56b9)
(br 147
(k 6 8 0x20c788b99e8da0de7b4eacc878812753ecb057958a3c4c5ad6cf656c5ad1cd16585ca8b2b85a3c4f89f488b9589a22530f13a9f65976a7)
(k 7 11 0x494f54243e8eab92922136f4a64a22d72b327608955c253ba1a9c4ad3d84868c8deacb1962f91e116b3344fe2568f11ecba394e5dc4c97a164e92578a125c84fced4e658f151e2717252a18d1574b920c85a3e5632c20ccb23e7a5ccac55973257a892ae446ca6270f))))
(br 139
(br 120
(k 5 6 0x9c8b33463b13141898819cc1c918892cc4fe3e8b34626d7)
(br 92
(k 7 12 0x5768279274468a1a570f35e2220c6513a59608590b27d13a7558a2c4688d88aa45846514f5594f14f45ced662ac8b6b9973d16246cae1e23a6ba2c6b9ee0e4751f22a999619cc1c5063a0a66f1065fa6cae1681)
(k 7 9 0x21e42e7289a0440a249ea3a6b893ac64a89acc49d024f84093f276b86bac422dae2049f93d861ecb1ae1ae8146a3a093d867b3b4fa9c10268c3d961394561681345ae21eb7a672f27a4887f68c7435d2bb087f2125f4891d68c2d662873b102d70d7409a28d0a09050268c754eab)))
(br 104
(k 7 10 0x3ec545053f46a3af108f849138a8738f9ae47c3ecacaa9ae8eca64e44c8ec7de30b0a0c2e4e24ed74ac93c768a5748ec544fe17279486d35c6ba35e30722a8fa4e1f41f5973d958a7224958a9978cb3d974598268b2b39ec74898e654a355629c8f059ceeba731ae8ec5459c9e530f)
(br 89
(br 135
(k 7 10 0x2c44888b40ce488963151415caa42c3151237aa0e732a50225e918a742676859cca94893d116b90a945a75634911145a4a081b0cf6121b42c9529d3f6824f9092c284a444e9fb4185844d3a5ca2d632b)
(k 7 10 0x24f2f09e3c5322254f3f0e63d509b78fd339524ad7224b2f455ae29e4f9ae6d1333f0914786f4ecae4f0b2664ced64bc5cc76964e51d20c9ca3ab98592f217292672312258c769224e8328223d323f517130fd45ae65707))
(k 7 11 0x584f5939b48d3f48a89116136b064f2b25e16240cae4ecb045a04fa49d1e2041b64e8f9ab5c292ad9973b18293c2d1f0f19628a5ccae4e4fca0cac9aa3a5cbc63e0e655b2c88a824bd1111f4195ae61e44d4b10646c2c49e8b2b1413d92f45a164454195ae60ea9)))))
(br 90
(br 107
(k 7 11 0x2ac3e93a94a7c1f53e2343d51a9f266520a2468fa9f26a36a651e07d36ac47ab053b0313e14e39a365243c46c0d0b4788f22448e124fc8987a3556d1112519032167d4f81dce29d28c9f3a8c13450707115ca7688c14fc9c809822ada30f18268c0d1a27c3ba748d0774e90b4f9f5630d)
(k 7 11 0x11e5593b032a48788d55b4444a025d868a34b187c342c48d28ca7868a9478b14e9f417e9f81887b441a31fa69830347846b4557091624f92b43c9f68abc5484f91b0f3061a00fb3f36a3cc244d0429d3ac181843e1a8911e869f481886cae0e2b24fd5b9eaa30d112ab87a35a2f5))
(br 78
(br 129
(br 107
(k 7 10 0x24a8ba7c810fa5399622e7e6d09fc951e2d73f22d721c54127e4f93f36ac427f1f9e89fd064e813e9ec8589945d96204f642c9ec7d161168f87b93a0682890da2e62e494de5389e91a9124af523eb945b045396f378a0a2ca7141458f61fd63259f8a75048596325878accf44887f5cc962e2167714e8ba7c496166f24a28281379ee4eb3)
(k 7 11 0x3bacd170c1858f613e54562859b57e1ed5b42d67250da59a9c0f73f3e85387f8bacd231314e22623f3f3b9d4913d92e22c8b94e5d22e2830f45d16755991729c8b24a459d582b925e8f8c1206823c459091ae9b47898275929131224f92e91afccb10f49d22b34c840cbc8d25ea091b0f11665a7d4ef5))
(br 135
(br 84
(k 5 7 0x589f61b1318e1f48965abc32cb329d02f517156e028887123d66b9)
(br 147
(k 6 7 0x41ccb2cc638a0c2d672b07b5c8b1928890b1639ecfa204b353c3450d9635d1235ccb919822456717)
(k 7 11 0x2267d102f50c73d966b913b9f92b4ee1a2c566d715e27a7b305ae2247d23aa70f62e2c18e9de1a3d4af4f8c1182b932d8e475130f63786f3bb5c3f8ee3787f23ceab9598a70c73ec4c1127d29d02f50c73d90d256c76085d086ced167559ae44743d9f5020c145cee1a59b5c9f390d7225238b86591e7b11653c1c40a261a163132165890bac943504b18eb5c4c87740bd4488ea0ca6f0de8b58ae56673)))
(br 131
(br 107
(k 6 10 0x17289cb539226f114b39a2678a044082e696f18b8acd2c8fa5ef145c340f61ed632d25685ce4f13f88b881a4d2ca0cacde4c8f144d2b0de97d2ca4c2d16b3)
(k 7 12 0x752268e91d85c0493a268583aa2c54c2d723d44bd231311348d1685941a5c7692b32668988b598406667b11348e728b5cb1c29e4e08b5ca972f266172ad9f64f0b9ca3b0d1164e6964e61610b9cae50107b42e7296a46261033929289cb63b1703facce62ce4e1f626579417a8b32a42c4c1258a985ccc4bc7f89c5c4367225ca9b191f3f4e657d2f89a2d732b))
(br 133
(k 7 11 0x23f0123eb9172bf1ae26541183259387a95e5cc9d532b1ea5c89917248cae4e4ad276bacc4767e2e65e2e459a46662fca6cacb326635d021ed627d044a7cb3488972ce02609632593c340b192a464e1f51d16193d359653c1dcbe3fc4c3b9252fc9d6627e7727ea92021ad7e95916973041fcba49ceab35c94b103390772261a6083ca7c8e9326f59c9daf17)
(k 5 8 0x9388978a042929cc5c8bcfcee304225e33f45c341fde2938a72648b9f84f49e5eb3)))))
(br 70
(br 92
(br 84
(k 6 11 0x44d2b29b1713345d2255602a0c9c47d4f9fa2ef14544f511918c71132fe66a086ba7cfca797f173dc3ca093d8bc0c958c72673f101b5a27173d8a6ccca6c5d418594f10e42e9f3f21e37c4d1707)
(k 7 12 0x3045599695c3c3dc1c454246728ac1d5e30515558cb2fd2f0b12e43d079994e1830f41c41c979cc2e2e1174ce16af182ab29cef0d12e425564554f03216838589ee1e41c83a9c4551f6b982ab25e2e2ac5fa5c91a9e068b1964b88b8391509395c1d5ec7))
(br 96
(k 5 7 0x20d130475571368a1c41d063441070b93c357e91086b45464243465286c2d3ed7)
(br 84
(k 7 10 0x20e8308385afc81a0e78a9c658cb3d82457e56da30d858831a30d83c74406568792b42e0e43486c2d96af19620f0f689012451d78868a1c3e91e68c2e1b1310da794e32ca77890f11f4b55187c348792d4ad2f83b1c8fa0683bc5a2f5)
(k 7 10 0x41c4b8c783c7431e3a3e843e530748c4c40e525593f40d0778bd4559079489fc4d0778b5c14f134260642d1d32c41d22a7868af638869f46393f41d0d31d0f1d425a2032cdaa778c0c3b8a32163ba462e53c348e8a386b45aeb1))))
(k 4 6 0x83d143460e818a2b4453a061a3458ea9)))))
(br 107
(br 129
(br 78
(br 89
(k 7 11 0x45d250f592a2e5b14a22e9f84829e9229e52913c5415c9e42124f3d925424752128bac4fe2df0b24aa0a1658c5c3da9e1ea110f2b35f9ea4e449166f13248e121bc93117a0917589fe7607140c953627b37495161dc84a4a4cc9e16bf)
(br 69
(k 6 8 0x12238a342367e7b2565353f1973d5063e892942e8ea1dcadcf4de2e4389729f42d7e26c712e51ac1)
(k 7 11 0x3d93e24a84c2d7f230bf8b8a12fe12c11125292b0ea38a7c81608ff16b1f16a9f204f6a30469b5093894e0bf1bd3b589b43057e8192a6c93a3e4f62e2348591a8110f958369033d8f82d47d2dd7c36841408fb0f939ee9a0b636ad446a054a2647f8feb124af107f588a545d1a286aa6d0fe49509aaa042da7e46cb)))
(br 70
(k 7 13 0x3fa170922e8483cc5c1fcbf4093f098aae458b4421a9ec8c7b6884a6923c8ff84b456a9b052ac46d5a8ce294f2cb0a542491afc0aa7ba8a131f07f9587b48e52136891ee1b3f68a8c9b97227c9ba7a6d8488f212ff68894b45091a286a0d3620c4de12810ae4dd7e15e3ed151b0426ca7688f614eb98a89b26f092e582196650cb409a3292224098247cb568bfcf1141444b21dc3bc5e6a8fae54a8b)
(br 82
(br 126
(k 6 10 0xb9598daa124a8130426e4af10815d9824fc8cbfc9ea4a3fd3795c3d1745d04489463c89b609254ac8acdd1f23f1745a7c0daa1282815d9224dcb94589b22d830b)
(k 7 12 0x593446596b41122b106f45a7c5d9821fda20eeff3c46893e4a4ffa0cf5165d1a24785aa2e9f7f925345e22d4b7ddcf10cb88bfc5d85aca4ff4d996b1139182b594c2c6591145a7eba344c10a15396a68bfc26e8ba2d829f176608cb20e6e29cd127eb57fac67a6d1412c57616242d4140aecce1730b27cf252d112168113785b45167d))
(k 7 11 0x5050b146246d11b576a121211ebb3dac44f9414489f2253222c9f0849ed1e27d06a1264ba23c9b11ea142c4c9094dac4609169f36828a2c28a6ca3284418389453651b4445a7c48d360f6d11fe6d848ff23e7eb13e8d107d3da2c28da24f87b1b5633f3061ab5))))
(br 89
(br 78
(k 7 11 0x44c1568b89cfc4fc50ac52f1be2645d092845c9bc8bafc24a5cc5d0d379ce172729286853d2cf129678d243c563170b9a5c364649437ae42d9254249e39cbc609734115d5be124c8deb19582d8fe3d0fe4593c8b9cc9d923a4bc5961fd2724a3c9cc458992e4e72b07f0ea389728b278790deb939d26170f)
(k 6 7 0x11d78c4c1fb3f89a8c8590b688d151c9c55a1652481081859e2d13f8d120442e3aab2e48ebc5170f))
(br 104
(k 7 10 0x4688d5ac3c7fa1e43cff9189b28c3fd423fd3614f0f27aff44c8d6abb08d5a878a2a8b2bd4a1e2869ecb10ab296f18ea94869e222e3e24f0d9fa354612f86a24435123ea8c3ea85771303ba962a247290339168d52aae1e43413739b051a939388307d435364a48f50ad5770b)
(k 7 12 0x8d4985ac566a0b65fa4c304e616a52a0c9357cd64f0b0a304e91ac1a588d2e49d14aab9fa2e26116608730e64fabc8b5ca34878c193a7414b431124e94a8187aae1611357c9c4694a273231cd3a14b7314e5c93a1731552d0d170f65c5c2570f658c113a60a4e160992d6172713a5a8939e29d65c3c1629b5aaee46116b9116c11274fcc13b8c145a7442d12608bb4fcc13bad6270d))))
(br 101
(br 129
(br 82
(br 127
(k 7 13 0x15b14e670f2504b14e91616a9d15b47ebaa69fa8b2c9093448b33cac918a9068c8d1a58a2eb622e3e831161a27b0ee8bb78b534468a34a488b9eac422e5741ad840a742b7372ca2d4f0f13a256449e48d45a7c3e90e4588ba09090fa794f88715236a0c8b5894d1033d14e672a4449f4f6bb)
(k 7 10 0x13927c4cd1622c9d7a84ed1c4e9d4bb8984edbd0b0b94b93a9f27abb84cbc458d12ee261a34527abb0819e9724ea7e131f13733846ae5160595aac53a14145ae53726e204d1468772c53b2989c3c4c96a4f5a22827d344ce23432aec3e93268a5ea227c4f4fab98482e53e36a843693f112128b93253a04f243c53a7c4ae3e445418793e8106d5aac53b27))
(br 78
(k 7 12 0xb10811f61e7b24b0b2e49587d8793eff09993a2e49d258789f27a46c3d12f50962d47d858408fb0f3d92b0813ec3c9f12bac90da28fa7b7f89784d3416a9b1424f9627d7f83ca7e121273a925424ce8784b8b65f4fa048793ef113eb17a84fa7317424589f48b5cc8c0be58cbd0f0812652f277a8939fc4522d72b3)
(br 70
(k 7 10 0x670d15a95427cfa7921a0a93ec3e2b130aa23e95a2cfa16a43d2b689543c8ce7d4485a9a2552929e8b59c9f646ff22e45ae4589526888916a68c8caa0a9a8c5c4f552d13390f21e97a5c43e2e68c8d16f5)
(k 7 9 0x68aa44588f22c45a7cf6b11561f53e3c4ff4d89722c7d5c8f50fe3c92e7d4cb141ea4dc8e7a3c449de2f525e3dbfe9a44c225a2368faff3c90d176879f49783c6473d87bd41f5120da9b1f646ff4583e9270fb2fa684bda34d7faee12b5))))
(br 145
(k 7 12 0x4049f5396b0d345170a54589d17252a2d093449e83f9f65aa9958a71528b116d108b3ead61a1395290c2c44ece54a5b17252a2e2f0f084a953e4b5092d6562d61a1364f4fab568aec4c8a49527d0fa2c4f18ea6487a731712b43caa22e3a3f4fad146899173174253ac7)
(br 82
(k 6 9 0x2a41070957841c9c4c96b0f54854ab70f45845a0c9f5dcac27d1d84a722b74393853956add0e1f1711da1963106af93873252ad82ba0e7b2b24e97845c76b74344e1ed1)
(k 7 10 0x5aaed0f13a46b1c5da0c5d84eb1d2716b0f49cac2d5a231ca913a8b07d93a1eb5346576325a84a964351793849e2e86a74b50c6a987d0c4f89d0469cd133e90f22d2d5aaa6562b74314323b5b39c3caf8b83fa1e8d24e5d82ae573d87ad5a289))))
(br 129
(br 78
(k 6 9 0x2ac2e4f6424b960cac24cab60c4c8f25e2568fb0523848fa9b1094d92745c3c956246792ae5f0908f97956994885d25e939d44bcea3c91572b3)
(k 7 11 0xa125c4f9363e84bd364f9b44d8f64f9f5223fc7ec4d094cb146294255884cac4ae12ab3b884cac60c4d1e3fcf52e445cd191d8d5124623255cdd1f1269ea3f2b8ac248997247c8fcacd184b05061fe89b047d0ff8fa26990f23fd823d63e252a0b0626d1115979fe8992b28e7327d238fc25368d))
(k 7 11 0x2f909959a283106c50992930923e43eb649b451a9b0969a283509332669b20c25e5617c9b83a658abb041c1d4213f96a852e28cb91161f52e9b4e84c98225c8eb05a2ab0fa25c4bae5164c89fc749192f0f6895d47452d0f48a3a8b23a5b50d4761ed160a6d1a25c830c1469ac4c8c117d1aab068a0d32bb060c751a2344ea5cfa23a56e1e8d68880cb5074ca6d8b13))))))
(br 127
(br 117
(br 98
(k 7 12 0x1e2935388d65c3d2b26614e8d2ac9749c74102a7040cf54e4cc869a0ae8da48a3448976815396b3d9485f8a79bc845a858d228d1265da054f190b5568da4dd2b46c266b0310191a2e11b358481773d559e2a5109a08ad3366a990ab24c732132ba083e965012b69a9aa3642334998991263a96499a065a97085c24518e6999b8506170929e8691aac4c923538539ce6625c7384afe3aef)
(br 102
(br 154
(br 90
(k 5 8 0x10d077aec9f8cbc43c8ea468e227d2b5f8bb2b54e23c96a2c932ed9711)
(k 7 12 0x12e0752b62e930bb55c0e6e8f10d294b9242ad4b8a52e5e2ef0a91c632127198b932265e2cb09113e48a96322448e8ee4fa648b93f8c93e9c93d8ea347788ba451648d3ea57888ca3a8d2228ca3aa51214455a50e3a7755a9c5495a234ad15a5515b42d5a222a99cc86a323c616a324285c8e9e2a488ab66675458914448ea354e25711286a5c743a879408a788c3532bf))
(br 90
(k 6 8 0x15252c04a0c641965397f0378ca413ea732e2e13f430a732cdb3d8193f4f52b54c441d4404ee4fcb4569764fd2e230d)
(br 82
(k 6 9 0x10724278bbc55a3a4c8f145a3c45d1acb206245014442cc8448dde8bc751a1e48b92377c75e2484486328e964909dd56a7)
(k 7 11 0x2ca74ad2ac4752145a3477a2e2fcb92b6421965fa4455ae42fcab96c461a11654cdc5fbbc9b9de6595b178e82fe1a8e8b90f15f95a55c74b28b0ef8e8ef116bf908972ac85a42bf86a66aa750ab4451656952222a084345afc41cbf88ab42665063a8b5faa4ea25cab09ba8e4286afd3345))))
(br 90
(k 7 10 0x22280a2e404a1a9e6a9f23229c49b2c448f23a8fa1cc3ea4cdabb88bbc27d825644bc26022ed234ac5d93749c3bc8e03354c83bb2c1de164fa845f89b8793ec19489f25aef24e95a67010752b9264b602cb29626c96bbccb3aaee2209f94a6ca7123778751f51613ea73d83ea9ce6bf0ce0ce3aa2c9395881a2e1ecb1964d8849c475479293eaed630d)
(br 134
(k 7 10 0x22229681264a18eafc32d32202bf8896245ca1080ccd1652d32bf8e99412258c5d1a509114a48b20640d620eea3a5a64404ef8e91db28819628baaccd7e751522c49925cab7791126445932650e64c90144496a8a81a66b1459d4404b1848969cc795392d51496a134325a84c8d0322258a033345cd57ead)
(k 7 11 0x212752654218d2e55bbc4ccea4c88b4d53e08b3a933450752b69998d1735548a74ccab1457884cc84b191899404913c4b199a2c539351a475999cddebf136508a10eeab5389b29c509334b956ef5d839a468b29d1708498d3e77a8596a5)))))
(br 101
(br 82
(br 90
(k 7 12 0x7713d4591e44c95c0cee264a94185dbbca926e35cbba590691a2d13212421061dd324d51441883368ef3d8188b23c268ca8354c442a67b0115e2128995889879194442255e939ef350d244cf506d121e045c3cf7a6cc55210f46516274b25494d36cc49896d94ac606256879648335c9eaec4e84c9074b2da5945c0ca99087bd3493a726725290a0c3e91a4fc8920731a0c3da2f5)
(br 135
(br 142
(k 6 8 0x2642a48b91a272127e918ab4f686122ab538632ad23ad89927e2a4eeab85b4453893835abd52831ceb717)
(k 7 10 0x27c2349f8bc0c4193e1cc90c8e2e2641b62290a9e061cc47922ab0895792b7b94321a128368b3422f4d11636d05062830320654c5cd14692b29a53c0ca08832369b178c87344d0313b2390bd44597622d0650495a2691a2d525352902da04a922e7b238b85d9632907d94a9c8c853a06521073d58c5cad8bb3e8632ad4e4f49ed6c539e48d45d0606fd))
(br 85
(k 5 7 0x1fb1723a3f51d77c248e88366b443f51d8989954bdc11a91275ea29dfa0ee9929c48b459b03)
(br 80
(k 5 7 0x778a5c5d3e52c85c9da2af2462a70977aec46491aed3e2edde45c5da9e06fd)
(br 140
(k 7 12 0xaf3dd031112741353bb14b69181a9c2a453b367e7b8a722ef50cafd81a2c819ee8eb448e8a97e86d4d4194a2a9073194a321668bb3dd3f50ca69fa505112229adc54d4a59b03ae82a5fa8b1394adfaaf047d1681244b17ec0c4091d5491d45bde2e10336cf45d86d589231d0f7958815dbf4a689f22e82cd84885abd2704342e0613f9d90d0b578a9c9c48cfd2b7bb35a283)
(k 4 6 0x2a4cd12b668672749aa2e8b7a88fc5dfb03))))))
(br 90
(br 145
(k 7 11 0x434405e29387aa1ad12a454a2e1e20cd713a1165934652f51a30d272959af3581a340ef0d878869d48306d0c6512a4fed7818834044dc3d1626c96841c859a15e1a8b2a576992064f5524f5a22568baa65a135a5a8a0ff3f515af032530f1521f51636aee1ab1)
(br 152
(k 6 8 0x12b43c5da6a6d09981bbc5490f68843da341819170db034c88ba1ea921ed140d62f52422224cabc4caedde11b110d72ecbe99106958d78bac5532d)
(br 68
(k 6 8 0x48454cb4909030cf3f68bd478a423dd5268a073525a22d034fe421164f60721a684859a8b19a84c0e6a990832ee7a2edde2ec750995dbbc3eaa65b11)
(k 7 10 0x10d34449881a6c933e93a2070d344a93ac44549a20f26d22c95a72d11a2a981a3468a1a2748b19ad12a6221532d206578a941c35622068b10f78906d11ea788f741aa51a1a281bd4334719c9af3525a90a82242bb9aa6493a7a49d174266a44e5ab108ba18d725abb8985d9af0d1176bcd6061770d4b4a941c44db3f))))
(br 98
(k 7 14 0x8b90221e918eb0940d360fe45d5e894fa0c40bc42063d9a43d94e814e87798f1d44aac578672bd3e27c9d3dc8e9234f86155b1c23b0f4b53f1ef2729a9fd2d0689abc21c0e2e08bc8e1e9f2460b5d34db1948d2287c0d4e8d025a738ea258e27d0314d2431d39b1e1e12120d3f0f1353c84fc85093fc0c1a450506cd558cd4688d8eb1c63aee4699)
(br 122
(br 70
(br 145
(k 7 10 0x10d4749f5048b9a21555245d3a16266c5cd111758aa4ce0b186a9d413fc3c29e7e4fd523f917344ce282a72653b0309f2a4d6475413f89f26a28a454e162613c42c4a2a987848ca49913a4cd04949fad145e068b)
(k 7 12 0xb934468aa44595244ca7345e22833b534a1a07178788bcd490899789a31d03c53a4cbdd0b89a074136cfc90840c5d3a22681a9d17548f143da28913e21eb16388ea1f4f0b18790f95858c3e8717549170f163c74476870f68887a654115290a1ed114d87c5e0731))
(k 7 9 0x2641d44b523173dac440c8b588969167bc74b154afc2ad2217e78a7ca92ad0225b41206ab2fc81845c8e42f14cb344c88b1ae4fa66424a4a7242506629981917133031161034181c8d7e31c91a0440d02a7265569d))
(br 102
(br 145
(k 6 9 0x54d143445ca7c9d9489d2a509152d18e91d43484a1a435a3554c9d455917156d129d2222c75548512a490c5ca702197ca963b451a22c3f8e24490703112475213450941b1c9eaed3335)
(k 7 9 0xf14091729cd146cd42fd22245564e85f9f4d1549d44889d788a94188494e9d1a291558ab2a4d15548c916538ab68cd51a26422ca7468a7265e33536cfc3a932022da299419d48b8a9689963a11d0e62aa0d32f11ee81afe6a89))
(k 7 11 0xa10849d63255875879ec45d8e1d61e54853a1355938aaa6607230ca7888ea8502588849b4788a9509ec81916849032a458c36ca14309aac8cea34454886ac4a94590d12358a3aa98b89cc8c22c7f9fc748ed55a27511d78a4648d1340d4e31c9344d030b963c8e2e45d1d2168ea2e83112476627344d2368cd51afd))))))
(br 93
(br 119
(br 90
(k 7 9 0x1a55a1a46d9e8fb110a5d345692f42d133590879202266428326a4f6428952b3481911109a6c85321d47d58c3441c9797a8248656506262acd70a9b2aa64f9d4484fa25d5a0e69b369a4114ea34c4e232d)
(br 98
(k 6 9 0x4251323b3311d99a044fa3a9992120626992427ea3a4451d849294451d688fd13228d4b0923b0b13f8e8817ec4e82444ad0d28ea644cc4e5aab0a553848ca5a2f1)
(br 82
(k 6 9 0x14e84a0c90a524a54e232a79abc41133578855d062625c8322d092831314d5051653c0e32fd099849098c88094309559094a499212ab85890aac2667ef18987309b4c84898c4da66d251bc6671d)
(k 7 11 0x8eaac5888390b4ba663a6501cd12995089923a69226819ed5625a994bcd4446963469a9f89fb45091264fd073723a8990799cb5422671d7888b12b8ea5b4d4fd5644d3343484bf48991d4bc6999cb52e75141344ea089b44eaad2652e1d4459a244d338eab44ba0e40d0b9aa65e2cd))))
(br 99
(br 98
(k 7 9 0x2664ad0625cab89c7444d561b507111134b8f125d36424d1205069103aa0d360fa20e1240d2320d13689d52ead2262268fc75064ac90c1c474bf13968226824b69a89a0e1e504b1a7e90888a265b1d01a5132b0623f48b13a088948c6882acb513130e72b8ea0d5699)
(br 86
(br 137
(k 6 9 0x12e691063d5424bac44587aa849712e55a2e822848325cab99841a847ea4297689d4184fda0a5299883912f125a970beab23e94c8e8a24297022d04beab1fa90c8e6a99)
(k 7 12 0x9701d65a97998a1142990ea9791c1c23b232465f3a8f143ca4a03234ca6ca090d9990d5264624696cce6a7a84264e7510d4868a991e286a5b33838b1096a431d534474fd919168a4b496a13239aa644266a22d097e8a12c455c4521969d41d4aba0bd65683))
(k 4 6 0x284b110641c87a2683a0d32cd)))
(br 90
(k 7 11 0x99294b121a7913d94a6a43535889633f1362b49b2064d9a622224ad2267a9b42262641b3444a63032224bd0b44a0f0d4c8539334f506cd14e4f51941931485eb0352a2c4c54a5888920e20e469910647ac61a113479069911e54d3f41ac65aa921a3362226d62d1)
(k 7 10 0x1a2b1091ca491c75a2a112d3a8f52a5030991e63ad1788a9084c8c89cfe3ad15091313222691c74fd3ab4556ad1a220655a2c788499d556d15688189093d8ea0da2f10731e48368aad32cd2263d466c650629641b3533788cd5588311f45a6af1119418f114ea136bd4988a0a2e3246541508a715341a2de2fd818ab1f44c84ccfc8b8e88ca6a8b7ea0d52a5))))
(br 129
(br 107
(br 122
(k 7 10 0x2828b9544c88d6899c4ca74c1112528b53d8b560a8c2d5824a494ad4c168a6c13a56bc4bf2d6522fca6ad4242cd41a253226294ad51710b94b447b46890bc42428ba534b538949b47d9bad490a0d4a8b)
(br 102
(k 7 11 0x86929aa9d4116ad265e248d7f4508b48d1a16c7b22e234f644a2de228c20cea8b5fcd43d87b9f9294d43894e7b135536428945ad40348db4d9ed2d3727a9589ecd66f1114d4442cb456a5049b9418fd3468ca490a22a0cd50719094c66968f88fa2441913199abc516a5)
(k 6 8 0x132bf2b4344ea9aa349184693f8882dcfd629b688a326d351469aac582b50654d532183294d4ea0d1aa9d45f82e516bf60cd51a464469064dc3c8bbc54afd)))
(br 119
(br 126
(k 5 8 0x4a55aaac8c78c4c558c529d3334646117294d5e31f08da08cd162d13a85059a8b29d4b19)
(k 7 13 0x14b211a3290d1959e24ed2b5a92b2b557110ab4c8ab539115a8bf256b526f2184cd4aa88b56845cd45f96b4d18a1328b5aa8a2d48b9ac8c6884195a8b788b7a164fa568b5aa9642344a6c84bf848122a79aa34106d12974109ea82513c4d141d344ed0b41851a092278cd516a58cb344447517e99aa84d516bf6684c96323088d3452d4558c8d16bf56888d3458c8ccd3056b0d))
(br 99
(k 7 10 0x9956aac4689350862a65572b0975186898b313055713212264d12b5fa224424d126a9995c8d9a15b17345ea12b46a8c45cd14251aab12b91a658a830752655a264d146856a643ab45fa44cd17a911091a366b09222d10fd91a658a9b)
(k 7 10 0xd198c44959560a7426aa8d4dcd408d9ac6646cd022ca788922ad2224ada2b5a69830d08b8b868a6e4e22e3e42c41d6c8fd2c4c94145cd14697c5691a4c9b66260841aac11b554e682235a29b13a2428daa929568a09a28d9ca2e46f5))))
(br 133
(br 119
(k 7 11 0xb52648495aab08d5a88d55abc90a12a31e28c84b9e291cd66617f2916a7897e8ccd546cd0286a555c2468bc55e2943c444ceeaf5289762aac14184aad8aa39f85192f232124c936335160b2c551afca299a52bc6671d14648d164c866c8c4c9292654611a754d44b95a1d49966d5516bf9989accd6b0d)
(k 7 11 0xa09d5fa3163a908f52b4c5334b59aa7c7e8cd3d556a905ca2c992d69a60c345a92748dea20d8a3d4b5132cd49b44869fa66868952a53f420d4acda08aac3454bf4cd5f90d5a8a91166688b529fa08b469073108d54d171d7ab461ed7))
(br 137
(br 99
(br 85
(k 7 11 0x23aa113f48c41a3b4b9ab4425da2f51ea9d3344c87bcd51a1a28d25a505fa4ea42992822448d266991329d8ecc4be44430a3424273a28969ce6a99448692648d0be34536359d4f54bab41828d13550e82898e888a244053a56d0460834a8c6144c74242613063a8d8b887873446831d0f24bab44fc4d8d6c18ea35a23344b4e6242ad404ada3f1d9197c518fe3f47bc7456a3aaecb4e68911d2fa5d32c5)
(k 7 12 0x9708ea35fa11746a0c977aa844b92b1124b9ad1ac50974687526a872643a88d25e829d7e8971239aa344766648e8a48e6a9914b0f739a36464761e475e22828b25b331fa47642d14b9d55a041a849d408a13c45693a973a90725c8392e8b46d0446b45ea12e25a4bbd51d469f44750f418879d52e7891d46b4487a658a9b))
(k 7 11 0x6696a334b539b446689a96aa79f9124e54b3c4a9242d13f49a84191c4f27e476427799b354a8b0f1152fd528b14356a29422d4b1704ee42a545a0c9a935409528d0999192152aac2355226aa545ad59aa3123468fd7896a5781e321529fad12d52e2b4b5294688ad4758a9714a5a896cad1d62abd564342953560bf4b5053c8d1a29d064b96acd1564ce5623e99a5cab8eb1546ef))
(br 99
(k 7 12 0x15268a0c68bbc9d0d1948ef7e8398d29910677a366a4044ea921d6029b061959358fa0c21cea4853248434d15a2ef8eab4475414c9a2cd0998088ea243999a8d0c23999a994187e842521a0a655a46a0c10268a427341c744cc053625a9092168c75dec5)
(k 6 9 0xc50e63db343d521568f515b3566a2c9a935669eaa90cd868b52955219a5ac351d688cd13a5a99b0d0cd3d50d468992963aa951b5c505fa5a98a3f4ad3152e1a26b29e7eef))))))))
(br 133
(br 105
(br 122
(br 76
(br 104
(k 6 8 0xf145492a82284489ae8fa69b4a9a2a5052993847c7de31d0a18e9f42a8ab0e73720ef17e81cc8f9b9e31d27ea5ca4da8d)
(br 129
(k 7 15 0x4a52506d949095066aad05991e6d9881cc9d938ad20cd78fcc68223c9bab66b5d0a0a3e6e4950f59843cdd7e4d5258f8a0c95296bbf42ccd7368878b0c3e6e832cc87b2c949374fa1ed715a252ad419296bc7ce61f49bab4529674911b3524aa912949d2b35c9a2848fd045693e489af099b8911766ba864a2459635c91389b51e15a7732cb355835e6e41a8502197274dde34d)
(k 7 10 0x4793b314a4ae8cb36903412828ea531f12f0903f5279b9067356cd498856bc5254c69a0919fdc41967f3117e56a26658bf32c83adbc63a12798a34ad3c66aa921e4bd0f5592f4fe5224e915051e1073f7883b8e640ca432cc440d049495b8ebc53a084cbd0f398c24a48f2764f4122641bc55ab3)))
(br 82
(br 104
(k 7 14 0x12524a87504a090e7d2829a90335cb190732e726bdb6528d09a47cd73489f35c8328835d6992a4e8f2acf12d43a9376b889288d74dccf152e8f12844ad5e9fa0c93a5649cea4a52245498a53276ba3cda22a8f21213e8f32c93a0cd78acdcfb4d2a67888f35d373c50e4545b67e246932794809ab3a9c3d571d)
(br 89
(k 6 8 0x204b912740a8c6d1029d0b97e8da4a5224d46d50c9455953289354a5225850227281a047e90f36946821294195b3f78a2c5585ccbd0f7e95310fa6ae4db09)
(k 7 12 0x47d095051d292369029bd342351e56943290cb408d74dc8d0ea28c9d1e7892594cd41f66292898cae9a8e82e4db259aaa49490f9b851205298f89da2c7d0b243cdab54248488b425725364f2b2825596327c84a04a904d39a4e504ea6da6a531f478548db312129121281659410838ca3e92d4c5a84594d564da8f0da831f64a2748b1fa81a0cdc5a8b5938838fca5af03)))
(br 70
(k 7 12 0x1430d10298aa45f861244f15681dcbf489e30d4d5728b06d81a1ab51425cc244093a2b4a194a6a2ac9d0c278ab484ae4a181d045589f9489ba26419e33528215b8f9ed079cc74488e648d072f8aa5454b12241cfcdb2950895c35273c44de921b61e78c7552d1)
(k 6 11 0x27e9386f27e8b5989fbc61a9d0a943542608ad2a5e22864a13ab3a08a168836c0c6f166818e278a2c5993e206613c516ad34652751195492b434d1508b329e7d4a4818d723a17cea6f59d053a81))))
(br 126
(br 82
(br 89
(k 7 11 0x4942667f130ab266d2a0cac89a9ea489bdfd5a20494d244b2e6572f1499c8a0cc51395844cdf412663b0713e4dccb4943fae69e24b4914145cd65ed7032a83039881a9734f2a6ad29e65a4832cb994d3ca6cc5414265635d4929e6bcae4b0f0ca0e6790fe6548962272959ae1ce3b690f2b926542103391af03169a7a5643d1256a0e73a0889ce414c652b4fe89c75e317)
(br 79
(k 6 8 0x22445de2ad0fa1e31756cdc5055a40a532b23ea7a568f1252767d9592b2762ecb11692a0622d251f6564ac892762ed7)
(k 7 10 0x9dcdd13226f1135468836088378ae4278b98ab5c2fa0e475394d6264189a96483a56835c91d26e5a63ea7ce50f0ab3990653d2f2b6587f4e4224b9a58459f6724f11a1fd73156ba040db3187a5612594933318f887c94568da92c7d2b479961412cc3c41972569131f15a4a6566d1178f94195a05af03)))
(br 70
(k 7 14 0x4745943489a122ac60cdcf18eb44868911ae8388735c839ce6ed18ed546b8c125d72056cfcc1898a79dd72305af178688b932d781812f134ae2e12f178fae425d72bf15a60b5d16424af35d3e47c60cdc870739bc248fa5e52e1a52e6f1326260b5da3352260ee23b3741997175790329e8b0ada788195c5d722b49bb0423b4b173358ba85af15)
(k 7 11 0x1032841671d4c9948b88b9cd66434b3898a494f4ae3ab320e3063b17435036b9d4292b3167178e9032cd32435632508f2ada24545ccd5621ae39acc1aeb320e6bb463a650d157c54599554895e11639acdaf354c8d123a135599a27391c2494847682b3346b64a60e8ab5ceaad)))
(br 90
(br 134
(k 6 9 0xd73ac809a2304d194a3410e77939ee15aa2c1d5e08f5493f0341dae2b5072fcd775c44106d1579d617e3ba7441a7daeb1)
(br 138
(k 6 11 0x1d66b94a588d7294529af11548b114d9ba9420d4b2968c1c0fe98b466e4ad1e20c8f6583e90e20c9f2b4e73784808336a961f291a25497e438fe2951615a734f856c448d47cddaf03)
(k 7 11 0x4ee06a515952cdc132d7989d620c35e068f52ca41cd6220654a3d4a7d052a3dee11e5fa7c3466e8f87d22483658d11527d2566d47a9441942264ee27c99398509d499132549a23e92b36a951ed781d3435d3e49ccb1322b2949b56252b5e069d)))
(br 82
(br 142
(br 139
(k 7 9 0xa7ae6264ac2e4fe2e4bf4f598204a955d3c5486f40c6596f70b3142819c94b9096d1499bd2e2b07172464ad13e1a55e4fd4b3fb444393e4e53f52cfeb39b8d10b35688d68cfc5088b568589fc9f9bd674f898d109168ab4b923256a0e3ef1)
(k 7 12 0x2e4f147c4cd714f5c9292651f071ee78a529f17223cd727f074388394f78a3d323c41be5678a3d56a911637a129d94f27f1941d0e08f43cb2589e28b29e789be5227e89a564d459a7bdca7a1f09558839e26f107aaa8252d07328ad78a3d0f4cacc5791e1d66e23d374c857c9e524d43592747c7de2d1))
(br 138
(br 86
(k 6 9 0xd71e243c88a3cd78190735d1390a2c9b91e6ba7c4c83cc44b122ef145acc0ed1e4a4f109f266ab113f878a6516d1)
(k 7 13 0x8323c8b142589e2b32a478a1226ef1939aed113235d0e4f84ae6b172644cca5424dcf120e1cda3294184392794a0c9f252d7478839e268a0c53d074ae2e41d3213b419ae7f68a8490a2220c9f7894220c81952d768a3c35e9e95a0eb9a69b4819a256511ae83466e479966bc0c4595268c1e9a7d13e41a26659ae9588b45e0e8d))
(k 0 0 0x0)))
(br 86
(br 138
(k 7 10 0x12f5591e2c66eb304c962889ce6e26f175c8b945c949730f06d84888a3da24448d45cddaf0316235c99599174444466e99548b92349917311172b14580ef374cabc28652d768c1c2c5164ca2e11354a641de6e89b455e2a51710745d1a58a2d72f1)
(br 142
(k 7 10 0x22cd113f4860e99116549662a4b322cca3ac9f0f141ceb32aa43c9e25252132acd33450912e67e4ddd61a4b15990d2e62e08ba4566691a28d558972cc89a6eeb4ccd45156613e54d14fa20e78a2ca95c94f52ca5a8b276b8bf35c22e7e8bc1c2a4549e28b9fc4c22ef14587f23c58a2d66116bf54cddd675)
(k 6 7 0x458d768a34b10b322e6658d143ad162c62e68cd41628b45dd626f036b8a920288962514b178a2d7275)))
(k 7 11 0x888b31f4439226ba2d178e8439f51758994405d64a5726b852e43070b35cbdcf18e83dc75653e8b935d1117f1d17eb1119889627d17e599016b88d5a5553c5726f9991d3c62e750b3284c107593c063a1e480a3a650b332a5649ceb5f9d6221ae35d66652856325))))))
(br 119
(br 102
(br 76
(br 120
(k 6 10 0xeb568970da4b9d66f27e9baa811655418f29b52c742bcee474bb449034bc81c7c91c3536075d2d33aaca4555169fc8420e7f1d5f89197c1ccea89295a335)
(k 7 13 0x1af032830f3441e4d187c744d66268c5408238cd56b0927e8a925456a62aa315553cc74a081e6467592f41a9c961e21e819d7251d651a6b1547428303929691e62b535fa04879551e57e4845699649c3c6592648546bf8ea744858a56862937154687314a9b24c830da5050268c949090268c561e26a75116519d6c50ce3c8629e503155fca45691d0eb9aa3a79129476661d5d64eceb81a43555f96b0d))
(br 82
(br 120
(k 6 9 0x2042c6511a48145c842ab2945822e3283598b510355112bb4d834919b1a8da33509fa6cea2cca34389b2ce6615a8715a4dca51626a43cdeb38b88b28da31d)
(k 7 13 0x80ccc8ea43410814dc94759ee99a4295ca443895c865268a344a50612b45d3415f212a50741109a0cdc20ebaa0ca4a2133b0cd42ba5866a8b41ca522103a68328dc819cc99abcf71ee9f99e528368c6453443d064a2cc831012464aa095d849cc8e9595064a813466e0f34d4753a2cc40c942b48348a42409bc2bc6741b46530f24280835d133140422ca34488741b466eb5))
(br 70
(k 7 12 0x18a43cfa8115243e2e4dcf1459a226c7ba666f09b43a2cd105fc851628c519bc4a6429b998b98484dc3da275aa845a135548c8bc3e2a13aa31161712ca766668c8c4492e499d70f62c741e5034253f3466e20cbf09fc652399a6cd11a2c594845a6c4b9331d681a7d16bf5c84bad4b913f5aa6cd115e9f9a294b15e335)
(br 142
(br 58
(k 7 11 0xd11eea9282458918ca5c569522444da04d13c826cb3a99bd2f0f21e24dee51827566eb0812467ea337843522549948123223333aaa741e5411375599ae51622da2bf17e6883690245cccaab453628c8b5c8cb1d6bf10d99a6c12e759be67554e81b4594dccd1713f4d926d10b2759124cd3faa8772e461a2a2d5af1)
(k 7 12 0x4bab428aaa996321473f26645bac94bdd7e16668ca61e1466578a444852e22ea3155999d7012ab215f88b78a7449425cf2c51254d9174b9961e424849370f2128baa65c8b9a0bdc8b24aa0bac4ea8245ccaa35f868a8a65275e281))
(k 7 11 0x92b147512522e68c552225ca35cafc4cd1748bc417e2669b78cd41ef1708baaccd7f0d0f14db452217e4bc842fe42613c478b455a1555fc353a28c26e2b0f166185364fceb51afcf12744fa1e22c9b1d65067ea35fae50329)))))
(br 98
(br 142
(br 135
(k 7 10 0x27422506af246418813992929a5c448912bd2e0ef2952aec1948d1e5120a681165094ba4c48d1624484a6484a74ad3984e9e42066e8d49bac194ad2fd222048f1ccb93c8424e69924448a04b94b840972974eacc236ba1334928659d76628884694a5942529908a0a24bf2728a8b314d2e5dd3d02112732bc57a95a2ab)
(br 95
(k 5 8 0x132408b34eccc97094ccc9ca7522a33dc455562cd224e84094c40acd2e2649d11a4caad46eb)
(k 7 12 0x3dc51ce445c549d0f73ae8a15a52d142b4912968a650b2b9079a2a04445212c9029d43937275329711622d5e28caf6893f26a46c4452b4612109809dc892b5d622a8b25c51b44f73ae4625c46a8cbb11aaf14a469662bca32ec979fc2452889295460b28957889398594bbdc1cc99234ee25c4b964bb44830a2c5d92f0956bae82ab)))
(br 154
(k 7 11 0xeb17275c8cbf2d43455e5c83b8773c9128b3454af116a2e4759764eceb53d16f1529b4758454e7093ae6e2e480bae46146eb5f828ceb4ae127508b52898c849bc555e1cc8b84a0c4260616b2375c055622d3b09f53d16b91265a916af0a33a92280bade28d08d758eb5f8af202eb5a845a94454e622c9752c241dc8d90bad56ad)
(k 7 11 0x2fc2ad4b5d04b9565a97e997580ee7975c3cab52d344c8b325c8083d87aad4a88a7422c56aac2be63177892b0ee75c3c4c4aebae1e7d14aad0a7c3d7221e78a2d5e89845c3dd68d948ad08b156afa7a128d888f114a4688d4fae422d4a4c8235030f2fcf1338995d8f156bae9b15)))
(br 90
(br 134
(k 6 9 0x304759ae44cd71e2eb9a8d7246ebaca64297591f576106cb5782348b91afcbb7581f583032ec4dbadaeb10f1899ae35c690bba5c949fc8dd711)
(br 138
(k 7 12 0x1834d444294c13442ee62609a3351ae29ad184c44e73709b3ac3ea224caee96878af0ad9a8da10e3995f4d68c243050981b5ceb9ba3c2ed4a898bf22dd6234ad57bc435da215ed746834c4484b455aab)
(k 7 10 0x87a946b9d640ceb52cdc182731828f52a227d0eb5d909659ae206a568860a968a1b4b10d736a649ba1e1b50634475b04e61a25d1a213753609b606a54783ba42a5345574d24243d214044db054a25d5d103659366d21e6b92e26c4db5e074d58875a1f5d486229d)))
(br 86
(br 138
(k 7 12 0x45c3c2870f45aac4b848aac48bc516093a7a2d7211145aae121f43c9569942429e7991a324ceaa9b9374cde28b75afc1dd4226e1b6527d0e654a64445ae8b878a695694a94848da45ac6320eea52522c529899292ae3a8b113474da475169978aec9b8a54a6320a194c761e2ec4c92252a2d562968b2bc2eca1a2caf94c75e2d1)
(k 7 13 0x3a87d22d624caec4ed4f4588c899d5545919034666a8b75afc878a91e254bdc548b30b34fe8a912e5e28b11626687598ea9709721d6609d3a8caa91333abc516eb5f8ab1369f93f52bc455a4622c2ad167352c3caf68884b5c3bd145894a3ac68c24eb190eb3a92952c3c84888b5c91222a5459a2ab28a25ceb3a9330f2992320f321a29568b52bc5771d))
(br 82
(br 142
(br 85
(k 6 9 0x42686b18730e6a97b8a90898493273578409cd234bb2c4588b4487750aec2ab150ee41bc44ece61de462fa77a1c3d16454f122a78a0c8a83bd0c41d4e1e735782bc7b154245483d8acfd46d1)
(k 7 12 0xe634666af3ac2bd0939aec688974cc8c4252e4a425e67177b8a91cc2bca339c25a24241b667295dc642cc832bc9722e28532730e64bae4164819996729658418e75310654ce699136137333bca5762bc8b132949367368c3c9989b949162269b4c88d09b99a8da2f1))
(k 7 11 0x4a4284d194c6494c3c26576f123255962608bb508ab689e22e46ba0c659729715e26576a13c4db4d1064252939a460a13998268d3468ca63229b372ba7587922dae22da329116b9879f41163ec65231170f6093307387c5d968d))
(k 7 10 0x11d0d72451a8b0bf489ae1d6bf8ea640815f8bf43cce3a17e8758d140f125e3b336585992f4f1462cdee2cc9799c749fa42a5888c845492f234a69e4a425eab1d99bad7e752460974dcccf740c80a520993ad54a59e6228ebad7f25))))))
(br 107
(br 90
(br 134
(k 6 10 0x2ec41cc1a5a2620f512bcc14189b27e472718211ebb22c8383ccca5a6e1dc88a2e668989f91bac3ad3211a8893337458b14e89f1364fac58303)
(br 129
(k 7 12 0x47c2649f3989f0e6ad234448ad32a6466a951737041c5d279894b2fc52982a6c3e4a45527a2836c24c1024b4d4d5826d5286d2b5328b9ba3c669a247d0f368ae9b43693f150da4fb34f219a7521e8d22246a7c68ab42b55d9ba1e75a64668a222b0f24b1f68a951609b3e91a8b04190f47a949b36c9583291823accb4c836b2d6222c47b2c4a61e9b52823c9b60a94b129236ca5ea9d)
(k 6 8 0x60bac8a99b211295787375a7c27dd61eb370f54ca3d762b4eb4588d33556a9047cdc0e641cc51aab08393ca5ead1)))
(br 135
(br 122
(k 7 11 0x52aac335562644c94155d253ab313a46932528a511a4eac498c75522947317e5094d4754146a4c608a94554a8340852aac8e8a0c75fa52a756717040d364a107371064ecc62e4c426e7da693b2558822d1e4ecc53222c2ca922cd329d0fe459822353a81a0c0c578a54588347858932bb9b850d534595ea52828ea3556d1)
(br 126
(k 7 11 0x46cc4989671d0a4ace52304d18e895899819a33109bacda31daa9d4608474ea4ca756725137688ad284819489ba93170a136c0d1b150b932c112af4550254a0e2e196812ac9d050ae62e7f0f232a2d66204b91179ca4a989948a88b98a344ae6f4d0ad9bd04458a19297256d31262771029b418772828165ca606a5)
(k 6 11 0x88a44a91029d079369d69904093a9b8189d59826502204d194c0d0655a964acd1a254911079369a20f27523517292e55a53468c44524ee369251f50220c8d45866a0da3292e54b15)))
(br 95
(br 117
(k 7 11 0xee45ccc99a6e92a4eb326f031032cd0908d9ba2e2a86ab422d528682664e9d599292645053a275372781bd42321561d53a5ccceaa8b9089ba2c929332386892a4432891559028b28245a4a94a756613a9b13a4a49945cde06cd)
(br 129
(k 7 12 0x3349d09bc94f54eb048485893b2513309369156889d19a425eb231324953a6d938f5163158b9fc7a8996686d4e860bd44cb3492a763e9b26e86888a4481669251bc92ac4494f593a653ab30c19493208a9fa8d5ccd47ea4a296b37aa2b298b85c836c94f54e9414cd5b2915b111822bb354262a8d0ad598cd44a666e8b)
(k 6 9 0x5cc1cc11731520e1664f2a5fa9d1159b9075cab44488d8a8ab2049d5995583b342825d4e5237aa1a182f5335a222e948a0c5d253aa756727)))
(br 85
(k 6 11 0xcd3f422cd156847e3a225417eaa54abb089455527a8a94e846933314559a45c3f6260fd334de8b45d06a93454aaf059cbd9aeb)
(k 7 11 0x5cc253e688c14cc993461b2713e53e1aeb212212f58fc0c58952818a9668bb137a6a521827d081a6a526d7a868ca59b03529154cc86bac849374588b3461a213378a917425eb0346c6449ceb1766095ea58e8d126f0322694a469bab62a27c3fb4460c0c8ea6a8a94a29606cb2ec294fe29606b37e81b606a5052ca49936952bb1760e649906bb9bb45eaa1)))))
(br 117
(br 95
(br 89
(br 102
(k 6 8 0x48c944ea2c4ec444e891274979988e9c50128294cdd1675202406824743c5418ecdd0145888a03694a4809e44ed064a81)
(k 7 11 0x9bc74ca9924e9ba9e17d01999d42521947988d2dee475299bc949488b21e3c67e93a663a4764af51090758aa2d621d5098e9273d47887922d09aa83c9174d4d5099bc543ca1e17eaa274ab5168222a791966e4dca2cfde31d4cab44888b2765240443e4a9d26a8aa42ad4c851a24aea449d1167512e8121e49d214ea1249c488f67e1255252298d2c3c903417ba663ac5))
(br 129
(br 135
(k 5 7 0x2d45898a5aa2c4c51613aa6cc5324dc9bc6682f50994e9562646293a66ca53725)
(k 7 11 0x3d5250589d572ad24b012525c888a4a9d0eab9aa8ad78d0c8a9ea928cd0b945ab686ab16a6287d2529d235ea1c4262aa9d516b94950166a6c43532314b59c8cd2d53e8092509daa90d80a65472711a21a92a75012a532408810f5456128d20256a655619a1961a9921294a2a86a345a9624351b3904ea664b0109ac55323d51558ab51737))
(br 134
(k 7 10 0xb51295c84fc65aec766e8b117250f74fd221d5254053a3dd3f13aab548ab3b84a5735517307162246523c4b2b34ad8ecdd17331015a85ac0536494669529928a8a8cd23b3380a2e6f2304e6528ecdd163364a0eea587ac9de29d1e2cd4c8789d49f4056aa3)
(k 7 9 0x9d409324051ac5172ad2025560ecd0cd5c89ab35469f1564749b9ef35458f51564cc767e1378eab44651d9fb36661023d53a3343a91b4d5ca2c1ef352033f66aae462351d2d44d5112651d9fb3546a9))))
(br 89
(k 7 13 0xab23a4e5012748aa324be82ad1825fdee2828ca2e7f1d5592509d2ae4a11e409e492a42ab0ee9d4cd340f29d92ca44c84da0a2e9283baae865766f1d8789127415a55a2d1e27494a2e1e274dea578b148888b3a894c5c4a64a4762e798780e28b8ccfc9487f52a3b171118c87a9d5012b6832f11d8b8a92449d10248a964b0f5591104de6b1722d224ea044583f8df3726f358ba95e2cd)
(br 131
(k 6 9 0x99202a52b516cd78c8415af18a8529392058b198ec5c5d8cd8c84ca66cd788b14445d93f4fca56b0d)
(br 137
(k 6 11 0xab15a66aa427e99919e21dd6a7bc344d58a4d59a252917aa1a4648ca6af54355a040b151eab05592635a058a3151e2ae7f193c63b17)
(k 7 12 0x8eccc62926810b15aaa449a670d11a408da86836c3dea2ad350911d4ad399b48115a495194254a2447a9d6529aa2d8a2124c962b522a9a962ad5dc0c8c8cd7881e24c91b4d47686c58791d2b4f524a4695ab52328796a78b353e13ecd09f94ad42e50166bc48a8a6956a52664b0f8184cbc48cbde1a9b)))))
(br 101
(br 123
(br 89
(k 7 11 0x732947aa74a7b34474912758a1b49d4754a2229713a4cc8ea229ad3d2252aad9b1919af12125c92b0e6a7c754a4251d628751e2991564bd3c4c8ab52878a653a737a8d1256689cc24a8ba45564bd3d9b0f)
(br 104
(k 6 8 0x912a57e2a5e2f51e2234789d6525488143c4a5ea13e6af14cb34136cd949e217e2bd067b86ad4948cd8ca1ea5)
(k 7 13 0x8499a295eb1918a2659a7abc45a99a45c997aafc2e58a1cd250e713529ea668cd5f8274978eb14f58c88ea948eb1492b34578e6f58785f9e22349d8cbd478b36063347ac6423acd4cbc61a812325f85cafd0f7e89aa4a496aabf24b0f1353ac659a23b0f08d2c62f1923af17a90d3356a24a54e3aab2561eb174ad070f07aa3a8f20e2e3351d55c654aa9)))
(br 102
(br 76
(k 6 9 0x2743b9363449b48906ab0eeb507720c9b9589d4f8489fc43cdc15475408712253b27aaafc7a868cc4be27ef53692144bc44a429502369a2792764a2ac3c9ce2b0f)
(k 7 11 0x9f059936ab68a449d0f24d9232cc78cfd221f53a1274f936bf3c66a8110f408795a8f11e4a94f93f1567917e87c952221f254ec44948408ab68ca5ea27ca98a84fc5c54ad66a8d1178c843cdd295a83987341cdc20c9b3c87748a424946f409a3298788721e8321e7706f40a6c48b4556a5))
(br 122
(k 7 9 0xa0a645fac440932c513613f5d9b532b51374b92f5580da8347cfd6a49ca89ccb91faab87a948b8a968899153170fed12d67e252b545c94b44aa152d133a345fa1243e2e103410b1a0afcfa294b15a85597e78a444692978a7c49eba92c3d329d)
(k 7 12 0x7d08fc96465fa740f30f3e91a1dc87d8d3f27e8f10f3ba743693a9b5a89d2460f24ec961e8ca941f49d8793e24a7536a6d8a17268a345343bca54187a95fb310f226e1de1ea54e8b529a5ac958a17e992d61a0f148b1492a2e9d2460fb2987a95fb2726e2756a2758b09))))
(br 102
(k 7 12 0x2aa959133b132494b945892a650220c4ec9440a1ab94f8b510278a65a2932525c881106f19a8b9172812661a4a41726d998b9a09d4868b994a4a81102869e2998181d5225aca5a29b0a93daac45d22788652b492a7622253171368b344ea20d5b22e26d5694c9502b3)
(br 122
(br 148
(k 6 10 0x9fc5c25e1a8b1174989d2d5469f12e9184da5d161369740856cc5230ada6d0c5c95a9da2c9296a9b36c0c489460f46d4689f5ab444c83c5228b266929282fd3d5ab3)
(k 7 10 0x2e4ea55c8c3451798a1b274949187ea0c8b95678d366240d4592a641074d86a462a4d12cc4587559a76621669d92ac4408aaa328f2ad5a2330d2ad1b350ea4c8992ad522649fa2e1a1e2a58c193a4c939e2a38b853d3f3aa2c9f84ba58be3c54193c5c50a8278a65671d))
(k 7 12 0x3f44ea5286ad459956c51553285f3a93b1674f92a125552528c92ace4e20c53d0945c9959c755a4a48d13e599531d13a6894628a9927567277e91110278cd41d428b49a5a648159c758a910ea0a38eca4ab0978ea4e752664a34459a75fa0db292750d5a84e957250a2a65671d62a6c458839d45898325868b1235fab9))))))))
(br 117
(br 102
(br 120
(br 134
(k 6 9 0x4fc264b0aae7f1313f2313229c999a88e93e999296b2709da2c4c8b9b2cccea5ac1c53966568204912669f254d5ae2d4599af254d53f17)
(k 7 11 0x9992852b5c3aab517210912761e29c29d4792c3d4ab314f204d713f488409153a4654ab392c5c266755684fd2f45c4c3ca9d4a1ae8b5a8b59e84fd6ccb22ed74f497d0e6a4bc9f2ec17e4dd4eb6a1c3c27c654889b0aa22afd322464fa9c8f1dc87a469b52b5e4b03))
(br 123
(k 7 11 0xb51572524a0a9a2e66754957e1167514ea549556b3232559335f93e2265295aab2fd673521e4f8912b62643d9606d92c3c5692587aad67172025693e15b132cd5622e758c831967270818095a2663a2a48b2cceb335f8a1a7d6b0d)
(br 131
(k 6 8 0x3ac850d45c29d4b1914f0f08d28a735943ac3666bf08f3691623c229cd3e5485694e9f264389d61ab5)
(br 129
(k 7 11 0x6bcf46ba6b190ad898a1acc4d55b1397aac4f95a23c659365391f3f93889a6c2ae268f176cb978869169f13e4043d97ebe436473f0dea08a523541afa3daeb5141a2a6a22d6a20499928a093f454d5259385cab4a096a92c049296a494993fcae5ebf03cb2e2e1e54e071479b4a91e56a27b1709ea3cdab58a8b52449d1564ea0413a9b29cf255a94478b53b8ab4d8ab5fa664b0f)
(k 6 9 0x49d2322a5aa4b0f24e0cacb156d724abf9192587aa49188b5f96a15315494b587cac2d64e2d6470d)))))
(br 90
(br 134
(br 79
(k 6 9 0x1c493a4a7511e3c8d741c4797e4dc9c77c8ceb450ad538f7246ef11aa75f9a4348753894b34ca21d493a5691d35627d)
(k 7 12 0x450af2fc8b450a36b9967788b5f8bf3bd36404cb20691bbcae75116448be1c51e10ea95f9ec48dde5f8bf958ef5687794e89264819de9b0e644d3378a068b6b9a45fa5620ed35687d8084dcfc4dccc7d24696a4e81d65ae8d1de5f8cb9588f3bd7609b91bbc2fd0e478fa69aa5aeb1))
(k 7 12 0x77bc49d2021970f2b4d727e2e2530f045c3c9f4ec96061172f4ac4049f4ec9455cb5df5d04fa9cd732e2e54c9d0a592bc5de23c6b88f14af15dc96066d1ae1cc69a3cf14f86d2b4468f12ecdacb13e9fabed72fe061ae264751b5768f2acf177cd440d1e559e245c47c1da61e26d1f64aa9))
(br 86
(br 138
(k 6 8 0x8b3aafc4be0ed321e4057e40429ea70769a3c22c8d878a7424468ea8b5f91711aa969ae48b897afe0643d1748ddeab09922c69a9e0e8b92f48ddef1)
(k 7 11 0x9aafc5284ca26f79ab4caa9a69d06ba7c329093cacca96990729d015fd142fdee20289bdd66ab242f112e7882968709558424e6ab20e91d143abc57eef2562ec990b978a2e5a12345a5ab9998a5cb62e17277a2ca7aa8166bf9383abbe474f1e21d5a6116b929d7f33a293312740d7e69a9c69c5e6b0d))
(br 82
(k 7 10 0x819decb2ac459968d07936881b2c793e865a2ca745d1b0f11a92845c5cef2360ef1095c5e121ae87ae4a783b4c1df537b884b2cef91a1e0a9658538a78cd4d66f7097c4d1e5994f076987baccef558a1bbde31d)
(br 146
(k 7 12 0x1024c86526d193aa5cab14745ca3bbd2f4893e8ea1ef124e4749f7b9177893223c78b2cb33ab4c534ab3b9664593e22caa4ccf11164fcec872283c9e31d07a789549186f0b676439150223ab28f4f11034f9e42a47a7895480a1e3be3a6500b7533ba442d8f29fa59153249c99bdc1cca925e46ef1de97a1f0311d51e4e87bc4eabf)
(k 6 9 0x43cab3c4d312740d32bf04cc057e2fcb12650132d1489a0e779073bd1e555664d887a34973c499a2ed3658aac9d0f0732a49777c8d4117265a022e4cbb2ccd7e75))))))
(br 129
(br 102
(br 107
(br 90
(k 7 10 0x9b1fc9ea9a2a66a8f256434f62647f11e436587121aa34d838a6c8f265773f08f3688f5d836a3d0d4d9e42651f0923221a47c64928691c66af19f91513e5391ea506523d4b539b85f86d478cb373c62e4dc0f7453a86f529941dd3238bc43893252a3ebe8b)
(k 7 10 0x57d3f2131515211ecb27d4a07345cd51b19115489524c95352915468cb1321368152c945694a26d1b153cc3c519662449923484a4cb39585495ab34592524a994dafc13f999d68a11b3f2ce6a13e32a4436a664a2669bd952327c8ccd48c88113e794dc954af1))
(br 101
(br 135
(k 6 8 0xa50795a94a9b07311a4c90d6a2d4a70e633b454b6306d48855acd3a0f691a6d0226c789b5320f29d1a32916355cdd4b250689e4e64fd36494b514a4cb46c715)
(k 7 12 0x3148bc543dd4a31429dee8bcd51b190a0c062e4041be8f197b8a0c042a632f79f8d11154ccac92a830122a496469197aac3f86d7b88ca1b3f1a236bdcea075a0a3c2348b26c8f9acbe5614a46aa602294991328f5dad4087259fa5e2d49d18aa72668e2d4995d92731475099276c7254fbc49792528a9297e4652d174de2abf))
(k 7 12 0xf624673458ada2c839d85aa0ca72e5254dac69f51c6294a2967a22c45cccd1a29134666aad2470113618a8d8c915079275364cc961e177231454cc1cb37888a9dc265155048d9b93787a0c8a91587a6c3dd224eacd56c7)))
(br 98
(k 7 11 0x9d91655c244e91a9b0ab468832cc84cac4ea127b212bb4888d5c90f24af1212ad27468a128d4db1c22cab688d11e3259d972898344e68d08327c34ab49e95b4b39ad4558ad2748d9dafe12ef09b424a510f1e25ac9d362335352d34da0da93c3cb53e8992acf12d53a0da93a273324e89c5d1acb)
(br 134
(k 7 13 0x651d45fc945fa6c3c64a1e3253aae44ad011d4a715b95c95a713133a28c71a2d393818f33a2bc4515a2d389817645cce8af12fc53875515a2d36bab403e9d4bb9fb2cef2be1f67e97b4e2617e6911a7d13f45099cee0e8b08d226560ea3490d35458bf4d899234ac9b5960ae752c5761a47d24e92bc44d93f233dcfc468ada355206d4688b34cfd4e48c7b4fb4daeb5)
(br 138
(br 86
(k 7 11 0x9592b22c68aac55aee6f0911a91b1c59a6e68a2e13e68cdc8bacc8f0e655a9e762acc720e2347916a6d3466e738488d2771711b0911aa75cb4c4a5372e61e11a8b5f868a4c8b25622e6e73137af88d26e9f9da3c4991a45ae5a6d7)
(k 7 12 0x1726d1f47922e8d87b2c4dcb91964d8b93e9e48d87b5c8ba1e2769f2ec4fc5c65c3e7a1732f4ec5cc265627a1f6630f688a5a0d2b43cbb8384591e4f53e6d28a9b9f44de2e8d6bb4c8786d235de344cb1373e88f368ab9e88f1a2a79db4d4a17e8327cab036a366e83a3ccb03ab466e2ed1e55bbe1213627e6e479b447a521a4b127e6e7d1161b652276d347a35aeb5))
(k 7 12 0x43cbb779a665a9423cf12e54ad70a526c4d94abb7790914e2772b47a94b96998e424a54dcf1658699e2b127c8c88f6892343d375310fad9534267e13f6391cf454ce640937119345a7534791927e9b78d35ae6d1de2fc52a3cb9699211b4a96593b137531deafa1e0da8f2e4819f9ec549032311e40972a56b9f4638a52e5136986d485969d)))))
(br 119
(br 137
(k 7 10 0x2ee5a7889b2baab7bab44b95678859b1cbb25c296ab63c8c2ed173aa8af156c343dc49ab67b8569d4995dcb52e0e6ad1772d25a14f96a5e3a4b55af75584895a5dcb5e2c52969289b1eeab96a1a4b496a5e58c3576b5)
(br 101
(k 7 11 0x45d0917e788af4ad2e91c94849ee50d23878235530f8aa94879ee286f75290143c96cad5e0e65593a96cac96c3c96aee12256af256bb0aba188d91c3daeb50c72ecaf15f2b968f14552d4c452a5b3b4761e43cb53c414a83a590f398af78cedee244992944b656970af25e3a4eaac4ead612c5)
(k 7 10 0x6296b2d18b0f15a5296b1501a47555c555a23aab5285327a25e5a46c3cbf132528348b2a556aad8a22a9aab4479572d5ac2431cd75694a52c5ca5cf162827af762a9420445a358ab935c3dc4cb1cd15684492ef72e58a22d0f12ef752c755723)))
(br 123
(br 101
(br 102
(k 7 12 0x1565f94387a04132f12d4da22d2f0d24a868530eb192fe6a2fc1d6325fcd45f9572521a55ad67e2d50f4654aa92662449d266a91e2879b67e1224daac4666a1b58a8d98b1c4b90d5a9335f95316a8c98f334184cc9494a961ed10ea274a58c9190ea529232f14a3aa3c47633135589d22627e6999a45e21029d314752961eb3)
(k 7 10 0x754045597e69c741d5e229d562451d699ec92a264963a44cea970d393a265cacc465a634d191a68cd4d52119a293d466a6d315229e26878a997aad66a520243e4286952099cb61e8f15e89c35a2b51e24ee1e1730f1134ba1e818b85cc3ca293a5c88f4bd19a9a5c2e52e4eaac48bc56626c992268e8831ce1e8d23a1cd324e91aab12246bc58ec5))
(br 105
(k 7 12 0xb329cb924a2fe669dc744051d1967e599131317225c8bcfcb389863967451668f8b389cd445972849d63aad11314e9f099a9a765591989a0e47d075caa41074caa6962268b2a62b5e299ad89929cafa7f1355ace3aa50a93448095b0d8989f2a447b454ab5)
(k 6 9 0x19a4db1424a8166a4249552bf0c73455a3c428b1d27536bf6289b2ac84a2e26c9d2a64a68afd9ab319a2469b4688ea6cad136c5788cd2b44d55a234ad4758a890651d59a62acd5713)))
(br 131
(br 105
(br 90
(k 6 8 0x1772111739c24d72126bc542351e5288f6baa4424d7a6834963373e86b9d55a2b44dcfab12126ba365ad115aa295b515af0d)
(br 82
(k 7 10 0x35c5c9ae35e66a929654d372e656b30b99588b568b93c5af171455695b12741d2ca6cac1cc65a1ab6aad10a5a2a7f5c94e57e26194995055228284d2c84cad6652c91d6c4581ccae3a8ff5595cdc95a6e1aeb653d4da31d)
(k 6 9 0x12280d1475132265a21a463879688adb44ca99a28a948463c241ce8ad13a84cdae751a23ad161a242b935c9baa66bacc959722655ec722e5c88b235aea9075398a6a3c3ba655e6bb462aad)))
(k 5 6 0x94ad47896acd0f15291521e7521e78a959ab310d788f1668833c54a25aa911ed126691c356abb))
(k 7 12 0x2e552ad2d469a1a08d4494aa90a92ed130d5a90d0ea52aac54a1ab5668b3224116755d89fa2da659ab42ee4632cbb1773a91a8b9fad5e232cd32cc659a7170cb0fa8bb4ca554ad429596548a987955a9566cd0b554844a471d2d4ad485762a4cd6584954acd59bc61ed7)))))))))
(br 127
(br 85
(br 99
(br 96
(br 98
(k 7 11 0x4bab49aa041fc89d75033487aa5d0340c1414344eba9d141658d189a248da6687a14d225c3ba148987365a24ea1434290f91a9c8b94ecb1a219d0f2754f1340c743be120aac0d7e959df099a92b2565fc5caebec0e32b44cd2d10e309828658bf1742426e460e617eba6b21e90aba9b89b463a8d)
(br 86
(k 7 11 0x21a17c84bbc3b8be8b9a299c4e6a8d23244d1a7788d1139a9d5fa3f5197aac4518d129c4d94f39216864844dd250126a42a9e462142829698e6a344614d82268f417e9a41dc639a917345fa7506b428689dc228ea5f1a26b9aa36271d)
(k 7 11 0x29c9b99c14539436588ca9c34a6e271d081c24fd3d43be1a7eafd621a489c6468868c4d2efd113345ea3d4d29b8e8439228ec6432ca781bf465a062054e44d337da6e0a9d23a43c7517e23abf8ba1335081cc6aa32d138e91b44d2307365a271d9ab45fa12286c4cfb12b849137da6c7d9033eeda26b33adafc43e2657489cd443e276d9981dc9b1ae82acc4e3ad10e244d5e8e9f643c87a371d68b2e0a8d)))
(br 145
(br 130
(br 98
(k 6 9 0x13d3f45dcb49d1fa2065a4ea7c68a568d0fe4b52a469014e8d125a95274f6691a30914e1332d4ce0226484a35a31d)
(br 78
(k 6 9 0xfd464a4a327ece44a9024893e26448a9d1b0322e7d932a904c9c5964652a202fb4d88ca0501539ec35d01538a74053697)
(k 7 13 0x264a945c54a3226c47cbb3d962a99691926c58aa61a29cd1162551a269155516568fc25fa9512b43cd72a88b9f69994f35266818aa96c35228e89a9cd038493d03da0d7e53a451d2a24d6aaa4c256221e554745fa455211b4266a3d1354ca6632c489ae41c6e7a8e91b1f73323b1f29cf6550a79e865cf5e24ad190ab3d4193f8ebf5a28d)))
(br 98
(br 142
(br 104
(k 6 8 0x9712e790f6a9106899de8927e8d82fcf42f92e773ca643c8cd40a7426c5fa592e3993a13a830f23da9d9a8d)
(k 7 13 0x21ea74cc20ccb1bd1219aa7468cd4d47ba1e2fd253228c418ee995488dcd426ccd4c91b3dd0946d244189b3aaa4c21364b4fd274be66a6427506779966f21ea740d04969ee34a665391b0a996d349d4ccc41036713b6b9694e9989d8481ce5a752121cca928e5a5f4cc04848772b49b308833bccb4cca74083099aa7468234bf133bc2261e3a82343da59e4899cca92fa6c5392b41b353321))
(k 7 11 0x694f52d3346695a274cd408fd334ad2829d34ca49e90956880cd41ee42ad96889d05097e9214048094d0f230cd642ad084a272ba0bf5363f4950f2d115a4b6033534814e41984719ac241ee6a979355365a29c9e97c4f4be3da0e832166a64345354b6621e3354b4d20e22b4c268cd61214e1ed07212aa87841d06572d256232849a3552132b41cd59a8d))
(br 102
(br 70
(k 7 10 0x4743f4908cb68c74cb652924084757e53d7d199082fc3da0ccb8e995a3550cb0e63f97d421a32b23268b5ce232d3d1f684c6484afc2647b2aa7ad141cd4287419592912b419963454f417e9091e218507190ce3f5099593e425ae41b466a95)
(br 142
(k 6 10 0x122a909acf502226659546517e65a14a2a12327e9ae1fa26a993f97e26ad15a3f542548a999834ab4a1848a913da0a433513556bf5325bc48952610ab3d68a0c18c7f4c8484f6992a9193f50aa7)
(k 7 14 0x28468884cac89a3ed17ea544a87eab4eb2910a5554e435964250da190d255524a44ad05fa13d418ad3f97c56cbc15a17d06631fec6106fb44e424f44ad54e2978ad2127e9554f64283256826917e4a8d14250623e631fd961fd4e9f0ea568fb4a9091c4909f64ce1a84d6d061fd9610b3d1843098c7f1ae2827dc855a551ae71539ee6a99)))
(br 126
(br 74
(k 7 10 0x693c682155a284a0478834a0ccb8b94e0b7d04c283848550671ed073568a3419cad2f8554251a3bac40ef4123512224d211a7b4d86926aa68d1aaa344263e9f1132571f468a2a131f3bac414ebcaaaada1a26146bb95d04be99)
(br 66
(k 6 9 0x21ab147494a3a9915a32ca740821e3aa10b7c75de53ab66a1369954d045f94e439352a8bf32c9aa9cd317)
(br 86
(k 7 11 0x20ceab10a70a313a2a645554558c342668a514ad8bb899df4122677a3f1d3ab44419364e51a53869234757794111ad12122267558913a0899235a273b188b26c2c4fe459310832fd04c22c4184bf41344e6990c2589a28d0a325a849ce82892282eca3412843bcea45d0946ac4236261cc7977b450f35)
(k 7 11 0x4341963ad1019483436b653a64419de6592620cef32ccb1d68d54509168b94e2fca784939109959d49f2363484329caa84a0c458e655d39218cb4985553a3f1d68cd4505068e91d3289b10325d1daab44ea9d))))
(br 134
(br 74
(k 5 8 0x40c69779362025d9ed52990419550950a3425b1f29d330e3093b92d0976bc251ab1)
(k 7 13 0x711369128446b44eb2913646a323452e5494325ca93a9012850b1d0be50a764cc97aa87f3bca91094ce3a8d3a93342ac46883f93a651548505da85018490126e66689d63a25a81a6cef1ae4da9253a02968bb4061281cd53226653a1496a6647d5b84a845fa327794f2126a50d064d62653b451a4b50914e84c6440d3329eea96a128d3bd62ad))
(k 7 12 0x52453c84d1061849325388f9d5a29b09929d09b88a2a644bc2442a9e921543ad15a3431a3191e22c87546e9222c9910aa7909211d447ceb4568bbc9c97650c734e4ea1a2612ecaa404d11a28098468ce45f9068094ebb228a28aa5f2848494eb12267794e29cef44ce7410ea9693342c04319de424aad1b187f3bc2357e899de8b28680c24d143846afd010aa4291aa712f28e9eef44e4335))))))
(br 75
(br 137
(br 78
(k 6 9 0x7a9a497c4490a5a7a9fb4121a629ea8d1fa1faad7aac44054e3d58a102534d9af05099628fd3bcc556936222591df2125ea1a054e3d440b142358b0f465a31d)
(k 7 11 0x44932c51211a2878eab4a09219aa3acd029ac52a12f23622a0a559a2347f08d4a8ea870d2469332108d58bd55a112979f67525e8ea042263a992358b2d046a559a214689d43be3b2123a46bd55a10e7a99b2f19a345ea8d13668881345ea5ad570bea390c758a790a7468869fab14a8956683be3a46c8446a1c46bd55a8b))
(br 129
(k 6 9 0x2750905f5698a4c8fd3d4c512b0568c7c848952748d0eaad68a6c8ba1e9789126aa0a9aad8f8fd2b456b1686a71197e98aef)
(k 7 10 0xc515a62a8c4352a05388a559a35d1f5680f69966a9d8b3312a5192d2749594e4d9a28d998ad28c34496ac61f432b2a0858cb61f337a84255a1ce5a750be25a5f51856c24e69f2229692d4850f7a93526651cfe128d6281d6429928e9fa860e6c5959352a48094d95b16671104ac46868c8ad0e2959a9a412da1c3d8a1ec7328d2a53a359afb)))
(br 68
(br 142
(br 98
(k 7 10 0x46c8fa560bed113268cc4a0a6256ca968d0c3452d248eb2b8da0c969418dbbc9ea6259c399d65643c6107387a6509a1b2cab93a098d761e6199898cb428cbe0bea33ad062e1d49fa364e97ca58e65dcb4aea6290c3d324443c93a39a3498c3da313)
(k 7 9 0x2833519689aa45563689b4450d13a095285113508a7236d146bd446d3315313a290a11ad114368b2c46c4dea9d14617f5b998fd50c56cbe2ecbf41842d0d4f353be362648ca14505de750a746bd42ee5a0a7634b53f2b71ba0cd626ad))
(br 98
(k 7 10 0x485091f684cb4485f668bd490a5a46c7ba5b137e896c869a990bb27d4d2e873568464f18b9a3311f668bd4466070946cd44e93513ad1468bb2a65a226ad11a7883c4ba46a0d973d1e2549135dcb67e3c52d13a9f25b4113a96a369b11)
(k 7 10 0x12d5da0613a87c0e9a991198193317654c4e7f110d1aa9030958da27414c84ca5417681c6c22a8f13a0ab45391b688569a3598ba128d9abf43c4899974125a908a99abec788fe4ea9c8d8792069da0b451af5)))
(br 61
(br 166
(br 129
(k 6 11 0x41468bd4829322568fa33053f5a2951a2868a732c9b82a747aab44a911465a21114ad0d4e4f494bd446c6468cad96cd117469174ac309a31f828cb2564ab444a93a46a9e32c5)
(k 7 12 0x4cab4950cd4353283132a32963d519106d119a3358a68caec63d43f5529521e344a97ea7445d099a8991dc84b44ea7a909465114ab3496b1686cb087ab5ea16339cb43d51af16282233531519b184ac3e872d2c69f8ad9dc84445064aa8e3fcad9afb19a47d5a5484b55a66a64956288d274f511a9093511a9588b340c239c063e1cc90a56cd88b15f733))
(br 152
(k 7 13 0x50c4dccc8d88f97e6bc6d4647468c6e86162d123e87a6606fd1034e8fb5686899743153338e8a71f6912747daa443d1ba1a6681b451a28c0952b4e6fb11ad1878fb346374311a3451d54ccc6894f0358bd41329f8d91b5191147495a0252cd12a63a29d3f1ba192925b110be2a44c91ad13ac76660c268a3446bc606c5)
(br 153
(k 6 8 0x20a5d89d2869526487a359aa711a5493619a829dd8b2b2364b53d88854c6e0a2433527aa292d4f58a9ac459afb)
(k 7 11 0x6690cbb088a0aa933486244cd5dcac2a5fa2760a35c46a9d9b1b1a24263231509176d19582a8d284b1490a324f51988a6acd7dd8c6b866a5477ab4c59588cb34ad0cd35b15f6a318a7e846a9d9a424d129c95212539a2fd12d8892d8eb14849325390629cd121b35964a52d4d412b65969119ab35f743))))
(k 7 11 0x11350c44d36a19d5351034c8689d50e1a2752c53a2368eb448d91f29e0689cd51a11b44e824fa6434606506268d04b5327389ac52afd1334e89d0d14ec74ea40c4594ead1f6a920665b451a11643df74308d5951d54ccd62f510e4e92a1471d10922681b453640d3ead254ea4b496a7c46e869992d3f49d89d049988389c753228c6893e7a94b51d559ac0c23a794b4e71309ec3d2d4c91321f0353b2d1ac5))))))
(br 107
(br 93
(br 119
(k 6 8 0x12d11b8e91b44d2afd23a426168d92d15b8ed044bb4626ad0754bc4b92a6912f506269996ad448626227418d84588ba0c4ca0c6dfaa5)
(br 84
(k 6 8 0x2c49912afd23a58bd44c92d1072358ad44d49584acae37417e91b27e992662bb11899065ca2e3aa5)
(br 104
(k 6 9 0x10527a2c61ab52369991d91891c763208b98a471d85ab41c666899133d90946c84a367b1694c9c64609356922758c8509354892a237354cc8e16cd09aa643992e755688dcd489c152afd)
(k 7 12 0x7e89726616cd085c754a4b56a4cd1942d5a2331307199a2685a5c9ea168ca959a44c5696b33464fd16a2d69b0b86a2c1eab1869113d59a2232d4244156a4b50d334ad84c8c86ccc5052366a5b1b3181ec972226795b3491c361611684819e82a34ccadfa95))))
(br 101
(k 7 12 0x66c8c951238b846a956aa916a234ef11aa9449cc0ce4994f43085336470d4088b94f4344c85c8c46a24a54a8f529439a16b554c3c4352b44c892952a25626a835aa9552f71053d4cd919124754a11f46a1aef19a5888f97c6746aa56aa3)
(br 95
(k 7 11 0xf722c42d160b98dcd4a908b46d1ad17e887b44234a98b846a0da31b7acc411aa9345fa1214d50d85a2d5a22cd182a245187ba1a8ba14d123a25a8dc5c0e71d8db451aa97a8f51467ba7c235470d2a442dead14e8519ee9f5690b11b9ac5c26a8d51884cd5ee9f10245d1a1c4b5a82834caa48e91a3391d554f587b459b23)
(br 92
(br 82
(k 6 9 0x45a343c48d42d164fc50de251c6dde067a0c6ca0a56f72371714151a2624d1a8b54c744cd1646d4e26a8ea2c2573578c6e2efd)
(k 7 12 0x11afd2d4334fd4a94344e1e20a8d23aad0ad53bf4cd42c8e9fa234ad19a56a9e7f134587e9165acfc5699a7ec6d467b12a548812546696aa9338b52a5ee1dead09f9a952cd20ab551c8c3bd5a66885b34fd08d45a1691c350a213352269190b236670d226fd4a8951168d8290d0d32d21b0b26b050f19192d4d438c36264ad3526a80a230d99a356a97))
(k 7 11 0x27e89a5c0d258894c8d1a9786ccc29d0b46891a3491ac61a2528d27b2382c3c2468d9480f644cf5e28d82c6c95a4268888a6b4328c3dca3216220f74ca2cd19ac4e7e21a2167f110a988a4227f1138875235a33512b0b4b8548309465f4aa644a84ba9da28d9189ea3285c8448506a908b8991e5381a48d8da168b41b454acd)))))
(br 101
(br 82
(br 87
(br 84
(k 6 8 0x34419ce6264d13bd0c8293566848c5dfa45c993463b131412351d1417e887cf63b438b905335f63341ac7744c75a283)
(k 7 10 0xf53148d226504a0ce50f22bf451a264c839a348b1d0fd8989e9ac77a1b3443e8610f82c5d1a2830928246c5dfa0777d99c87c5c4d6125048d8bcad9a951017da1245dfa2834323655e124c9ce3aef10f8590f8291b52c9c88599ce76311942cef130734491b52d0f2733d41885c3cef438e88312a4dc95d1d07190674090e474ee465434dd2b41c2d9ad1))
(k 7 12 0x11d1fa4fd0946e3aa340c50420d1ab554854a34cd68811ab5549a26787847513a09325aaa5ee1eea93bc8e99b093ec3348d54ad47e99a4691346e3b175188528c87aa4a3a8246c5c548b57a99af70de6899e068f1fa7787e91a5063b173be361fa3f6363f62613922c7633177b8fd45d093442247934506b581a1c3992a4750f6882c8fd314cf0f24606a7))
(br 96
(k 7 12 0x14e232f78bc741228e9cd039a931073a5c753568881a1e46e3a06730a044e6869f57c5c87a3ad182a348ba0668884ac61a10f4290f53c3442c5c3ab463a3ec1ee815389cc3da31d7a88794643d03174348486753c0e0a9d08d29e0a2c48794b1546957a361a435de235a2b5043c75ee578850a787c8c45d3a0c31746a8d3e22e96a35de09d4fc1482a3606c5)
(br 68
(br 98
(k 7 12 0x84c0cfe3f51d519a495a3a731194851b42d06426563ed4387a3aaf1fa4792310a4ec0c274fd34a8d3e46c46a3a1a48d4fa8c3f53f43ca923f4b41d0d1357c5c8b93f475de16330a86af0c2a34fa1c2562362eaf4a91d54a06f7)
(k 6 9 0x4fb448b9a28d1024e87b95f17549a31d09d689323ec54c5d1af51464281cd2387c5c4c94f034e8d1146a1c5d5f050a0c0cd14851a2644386157880abdde54a365a2bca921ed113a1068746c0e0ab5))
(br 61
(br 129
(k 7 12 0x4a478a333513d8885aa2e68cf65244c8891b199ab348c846563351a3294456b0d0a1c5c33a9e52fd05a94e8d9a8345629d10e45dee53a35ea29dfb3109d3f4cd8b90e10a6299a4ea7c6753c8c1054ea7e2e2754e14f0f20c2350e3b9d56b4d)
(k 7 10 0x344335a28714313a6696a98c4e8e77286286cd2d44693b33502c59fc5c5a94344da2334a1a27473b85aabd238b83456b4327f1310a4e8d15a99b2353c3c3b96a4a93f2d55218a812229504558d9aa91fa314b554cc626f7))
(br 145
(br 40
(k 7 10 0x5caa4d12120eeb18ba143f952264d129e061178dac50af522e28c4fa066899d7e28d0327cd14394ecd053c0d0a234993bc4c866a7d4f033f8871dc469329f51845d024b51d4ca7d52c50ee3450e2354eb5)
(k 7 10 0x9d3353e274b513ecd688d12d552670ee8b8b53154f0f043a049966885b44a72644c94f054e89d2656a1ea82b44b545c62a9d1b0308ea64b5274ee3bc62a7d0e264779a4b12343d5054e91a62a7e2ea3))
(k 6 8 0x34444d0368a3445cd15484caa4d110b4cc0d3af5053a360607746aa65ab511a11d8d88d819ddde22e8d2069d4f87526552c5))))))
(br 95
(br 117
(br 98
(k 7 10 0x4c99b354144cc743390920a993b83b8ce8d53c0c12987a367a3348d9a95714b85a6639cdc668e6a707927450cce7346839c8c2349a1cd4f4313a2969d85a0cef678eb44908539769996829e4246e128d9aa5211b0926446b4491a9e3aef)
(br 102
(k 7 10 0x85133aaa3285a2c13275a2aa4266752661642d33888994cd192a63b0d1371d48d9488b4ce2248511435322354f03043469435248c91b551064893254c34ea2329d0873aaa68ad10ea4589f4084f91711568d11a271488a0a047d8c61167120da2755488310d4198c819a27123e85868c769247c8ec2e6e7721af729d32244459c43890c418e2610459d4e250c43419231ce6ed113e68a9d1b35)
(br 130
(k 5 7 0x1192a450d1953c0c4cd5213745ccc22e66a78689cccc4652933a9e068d)
(k 7 10 0x54c741169146a22588ef2a63a6513240ca999829a0c2990333cdda2751214ce221a65250c99286a7046a2cef9ba870914345cce3a851332675b4dd1a1325391611aa742cd53e1dd372640d2859bc2491a9dde1d48ea148f9119994f4326e2228553c644c9331624ce3b3745c2c8494e404c13b858c25332673926e53c0d173513253bbe1aad))))
(br 96
(k 7 12 0x4144fa2f1d0aac6d0377a1a27c45e36ef40e6a1cd03689173460a8d0a4c6dde68a0621477ac51d8690d40c8bc75ea82a7427e3a27d0d40d624744253f351724fc351a40c14f358d9764d606fd77ab4039cd51aa311d4292111b3539c8c9094e879465dbed3e2128d819a22368191b96a35dec5)
(br 145
(br 123
(k 7 11 0x26a9f10a2162e0b123522ad10a26e7356a7e6a45ca09312451b3554bf4a09522328b2a64214e4ca3442d16ad81854a1e8d1193f516ad14b569527b8bbd42360613534a149aa8c849cd3e4747ea6552c50992362e4ac62c5d3e2570b3150222ea0a2c53a1228441a66829f9a91d11a41d05522b4264e32b40462a0426656142639a98a9f083468714caa4f6cd)
(k 6 10 0x1052b453b34aba2ea313e2b49f314cd908f5314cd68846952f513a4e51b053162f1b15a29d8a132d166aec0e6a713d8bbf439b163608d6894efd31606ef))
(k 7 10 0xa30ad314cd95ccdef0b1176698a3d61e99bec236ef40dfa2a420d5268a34ad1520b187947174e97dea50c1333354bdc8d97613a5da648d8197d8b3110b3dd464c89927426335549a28d7e8fd13785c3446e3a2371da2bbc46d032edde42d037bcd55a8291722f5b0a34f95211b352234d81bdc8591d579761768ecc63681bbd8a89))))
(br 93
(br 119
(k 7 11 0x3ec8ebac5a98b030b1475d62248ebad262125ac3460bf6068f089bf52a42484bf495528990c181bf46888b85a5628321346271d568348694ccb56a27a969fa812649ea5b1107956a7a7ea9451a82969098592d424d175a271d62a5ca09134352a26489c755a1164a9a56a2549e9fa96a0475a6475c758a2b53d3f4114a0d8e360ba8b89c754aa7)
(k 7 12 0x8712a27ea354a064351d16a62cf5a2414a51a2c557cdc4a9524f9a22a4d127ec6162b551a664f50d282cd8182670b86a542664cc758a5aaa46688c96ab1868c58eb449499a4a45aac61a0d31982c0e6e8f18a315522d53e0b525622cd68bec4fd2a2b4b51199fb348eb15a24f93519b19123415193db1606a7))
(k 7 12 0x47cde2e8691d529171df2d09b1dd1b0d5ab041a33d5286126f172424d5215546184bbd1a8283ed1b2105aa365aef808549a283126fb50e1e23e30a0c20e2ea908f13a0ce7752952839bb449683ba943ba3489848b1a0d431534168bbe3ac5))))))
(br 88
(br 101
(br 130
(br 117
(br 129
(k 6 10 0x2545390ea507195a4eb69f44586d0a721cda9b2a54b3d06f53895a2d6b0d26e19c575f88b51d0e43d4e8d09ec9c93cad1e43849e7a8ca0c8c90e93afd3e9d)
(k 7 11 0x26841a94da9f04ccd53e4645788f2bcaea99b8a91329f93cac9da561fc8d9b89f1165793e5f95c96a4e874c91908b8ea354e177194aca926e95a1e8b5ac344f6324e851a3caf4689cc6429a328d45846a9f39046a4d1f2b045a94af9cc652a4ac95a329ec7449c3ca72bd524ad3d13a20c9d52c642328352aa53f17))
(br 96
(k 7 10 0x40e1a0da9b3f54a26cfd10f36a4c26e5a7ec8c7e89b36c0d2a6f039c5c8b07149b1c1dd17034eafc878d70da57cad2a09ba0a729d8181ec9393cac4d606d743e1ab50958198e8b90343c1b606d752849a050d31e3a8d)
(br 145
(br 99
(k 6 9 0x9f9aa2c9aa9c9a86d9ec5c20e7aa2b4449e8a1fca99694f1168c9bc84a0dfa07d9ca6afd4b4da9513e459063f546152833d90936a7435e7a4e53d3e939524d18e878a2d728d)
(br 129
(k 6 9 0x1179ca8a9d26aa4aa229cd7a2c342a2a79c91722e53a966a29ca5a2bf44593e2344f9f4ee1528d2d44689f3ea2c9d3d86ba347e9f4da136d71aea70a98ba7d4b3d)
(k 7 12 0x27c4fc341fcfd4f89f8b842a7da31b21a8b90d4d8a93457e544770eed110a5493d2a4b7175384f62e68bf47ea747a8fa52aa47f4fc3c3f53e29da24f450e7b398b87717f1727a4f62e234852a61aa787a2c6b8d749e1a548425177ea149d152a54fa8c35e5624eb58688b24c9b0fd3ea7c27e4e7ea1da2bb)))
(br 129
(k 6 10 0x8f17687274458ce438b635c9f21cda21cd74ea6c43e7aad93a1f53ea909f458555384fc5d0626a9ca6f7d37bf445d062761e1bcce274adce50e43d4e2746728dae8d)
(k 7 12 0x49cfd1167dabc46d27369fa9f236878b593837bf4a9579ae236579bc8b0a393c253f2b06f20dfa5786b92b394ec930ada0e7afd1063d4de5793e49aa63604fd6d533d13f43152938787313e5bd4757a0c2a49d33a4c4fa8e4f1709b10a53a345793ea98d8931068e9cc2a506af9384f55246a0d4344e1ed1)))))
(br 122
(br 96
(k 6 10 0x8bcb422e1a2469123296a048b21e93a7e2e1cc4e8fa93639194c47ed053581afc8ba0640c958c91796a1ab5)
(br 82
(k 7 12 0x2074127ad1283170a949da28bc74458458f754c742068b2c92a5050254bf62f191178d9179388bb5e0610e6b91653c0c6b9fa2968b8ec5e322832b40cd1232a0a3b1787a348ca2e1228d8d846c5d1987bec234598188313646c3da235c8da1e7d549032a63208f2cc0c9e90341b4652b5)
(br 145
(br 40
(k 6 9 0xb51fc4d94f0314e5a976d10936b846d3f8ea1419d2d879ae8d53aa45d8fe3c4474fd789073f1529aa3a7ec6d0a9f23a8696a3e868c6d0f10f03469359689f1e27d235fa8b)
(k 7 11 0x29c4fc9c5388b344ea3446ba4f0d4c845cf52d8bc3c1328ba7494bc53e35d4f0305a93f27439aebb1e23f66a1f67525a9a8a735e3a99548bb43d2709faa47722d1aa715294ad61a29c8d99c8b13e3f50ebb6889fa3693a7cd70d111aa99e88d5261a96c3e2e5f))
(br 61
(k 7 12 0x548d13dca7879f64652d5a88eaa5e24b5771313d879295a92978c0c8b9ae43d198185a9528f7b8a96385a9a27dca5175788ca54a95da0c3ee4e8e89524e7baa44e8a73ed1ac78c8f70737dc9e2e11ac715246c5c68919234a98ba0c24c8d6393e20d2a22e835489b15e63a0da34387831d07191328bc3e0731)
(k 6 9 0x22ef708d54a2f0f22e234b53eda31b0c72a51a46df645d6aa30b516ad72fd521162a53a834f813b198b9f69d90fb5a0d8f43)))))
(br 126
(br 82
(k 7 9 0x4f477a0cac4f683032569ec5c4393f4dcf745a12116594f42753e578d4958bc648b90e40d4e1645790e8b29c2c9294ac5e3240c579035389549c5e1e8d036c0d4e40d3e19d095d8ef0e71757881a9c9d93540e533713e870939c90614d3e81c5d16a1)
(br 96
(k 4 8 0x4d43a81f6574140d1787a5445c8b468eabf)
(br 145
(k 7 11 0x344bf17e63a8268939244689550e2e4918ba344347d515554194245cd122d7e50443a2d17081a1d16d10fa22c8768b1d1a7513e468778f163d3c40d0652344ea5050913ed128849b1ca7116bf27c5f93e2e58e831224fcd62e1dc7d29c639614f9a2a111627d8e5dafc45d8e868da31d0368a350e850f16394e49c34b1cea21e9331e2e29ca113a63976832350e1e2c726b170bb418c746a1cda95)
(k 7 10 0x8b29eaa26e6b1326b0310a4b4aad052a45e6a830951a27540e1e1a31328a94a6b0350829e330314f13788849a29d31c45e328788ca3dee63a5485419ec688a93450a21c639ed2a2141a2c73aa561e1a3550ea43a52952561d495639298193b1d5a30f4685498e6891681cd449a521419ac6d0343a14778a1d058e818a99ccaaa0d03689d57f31))))
(br 134
(br 90
(br 117
(k 7 12 0xa911e439367799c4dd274792743aec4ca2e1b436bbd0e8309533a344d8d14792d5f9d41763ad164e95a5b110e24ad1a21d3626c4d9a5161367d0754d9a5a3290714388b3a8264873890a36a0c34536752089ca2c43a54d13481ee7547cac43aee1335)
(k 7 10 0x24e8ba7a44e5b590874d8d284cd41ee5dcb496c3e2610e6bd7e0640c2a5ee8f10ebb0eeaf419ec5d9ae22cb0aa27d94843c9d0309d81b5c4d8d1439036baec4d88b99d4e26daf0fac83b9fc9b1ae5dcd613230ee459615461e40c776b8d24ac51b5e6ac1))
(br 74
(k 6 8 0x32baca90994a5d691a6c48c48bae2e10f2322e4d50eeb84c643f9163698209bacc3dd61aea721f1791a3487a324d4da424bb1b646123849948bcac84c65d6a1)
(k 7 10 0x21c43b443ad529918e26493a46878492310eeb68d548eaaa45e32345174687b3ad4243c8bb044f89f43bad7e852868c91a5089b16584c64a11a28d21e81afe4624e8f27cb291d515a284c6468a3443a2e68a8454959545551534568afdd675)))
(k 7 12 0xd7182af2622ed2784a641cd0f0b29ace6324ac91c3c8ca0cd74ac5c9191935e7ea91de1d65da4eef84a2e3acaf6887705150c8e2a5d73745cf7458a745cd110e8b853907177ba2c6890f234688315e4d89f2be165491ad108da188d49c5e1e465274d44f8428db1945c5c938935dbbc9b94e4390b52c731072757b45431d)))))
(br 93
(br 90
(br 134
(k 7 10 0x9741c99a06778689d44d8873e9066d12a7b9f896cce0e136d1041a66b2a90ae41d0e42cf69591b5c1528f152bf0ea2550e9b3beb225623e6e8392d48d0e431366892a7799e8a2a27525a8712a4f89523c9f3889f12aada1d372913e2a28f54937053e86892b353be12eb)
(k 7 12 0xa5418674d844d1f191378c9af0320ed11199f9370cf2b75d74fb0526a1064db5e060958834de7e8f206bf3ec155206d25c9b6bc15a277cf48292e48c7b6b882a541369575cd53e0952648f95847c4c3ea8c839fb5d532d))
(br 122
(k 7 10 0x48d073eb444b61a20d32434fa4352d14b1d21a968bf8ea644b51d4ca0e529f55223a972470f21b0323b1b68b5c6b8d7095a0c64fb09f24cfa56afe623ec89cfc7dcb48c9fa8b4b88b25c94bc43f6274117ed104ac15533325296bee0ec7)
(br 126
(br 99
(k 7 10 0xb908b68a0c20e4622691d3d413460ea1093b1a0624ca099c4d438b46b65ca2e4627c49c1c5c89941c8e36bf1060ea8312343906bf4c88322641c8d4225b134bab421ca0a1268c8d062268b4252e44c399172324c9725249e82282d182a0e0e95)
(k 6 9 0xa523a94c1c3a8479d60e20e9bd954a1a31326ea5508d129422e072922650606754bc649a8ea4cd032129711b4992999c1d0abf08ca52958393b475354a54af1))
(br 130
(k 6 10 0x4da7ca935c345ae4ac29bedd624e31e32a11ae41d8e831364fc95bad075d3e84da4e6bcac899f695820d32545f72707d41aa60ec79684ac41c1c9b3ea644dcce1a95)
(br 134
(k 7 9 0x22c21d061353ac252e0eb196bb444b9279182890e838cb1c75933304eb5f90312e8b42632ef13693823cea3ad0f098c92910e8b24648d1943c252e48c93a330721693a3249d0b4660eeb129839098cbbd4295)
(k 7 11 0x10725c4dd4222d2e4cd7e4fde26d020e465fcd491a271917e4192eefb185f9072344d0ec7047c64ea2668989b919d52e42c7f3bca28da751133f891b1d163ad1e5550b440fad754884a0c84a4e252939ba84505333a91b94bc5dea5))))))
(br 99
(br 125
(k 7 11 0x7d4b444e329d1723a830c8c60c4c7348a34a315241cfa4aca8953079690710748cff272a448a13194e93925b231224e5730746a0c3c5131cd1a2352d0f729a1848a348dab66a07b879cd138c896889a335725ad69711a09f8dcc52d5492914f3f8c9ec8da4e24f3d82893a748d9fc8d949291531796c1d061429d23446ab546f5)
(br 129
(k 7 11 0x2fd1ac11294ac8c35e124e88d4a4d19188d60c14878899ae68a752e2fd82f50834e85f868cec8741c644a9eb0f9895b2fcef0fa4c90568cae462fca760bf42746ba36461727794f2325cc17e88325cc17a82e65653853a35af233060aa3)
(k 7 11 0x234232a74683ac1d42fd232f51ae35e4660853c9c20d0afd139539ae8d2a60f0511a48dde48e1a09ac5d06851352f92e839d43790645c2b8df3b116879192ead7e8f130446a5dea20e4b88b2a5064ebf44654e1f4a76ba360b13)))
(br 95
(br 117
(br 130
(k 7 9 0x41c9c20ce33514e29c25d169d4d93315ea714e99a2d1b0d09d22ed608dada667312b4e91a3ea0d1ea9136418a7458369cc33a128327287a568b4689f26c5c9191c4b923a2c21e8d9495191a3293a0d3b03)
(k 7 12 0x13510a4b86d41843a14999d516ef1de22c9f152235554ca0d0a1194b5174f08d2a4efb28a9a288baaccc26c8d41b44ea27c46499d56161d51a8b16b555064652345bbd5b0d26a13ea707599846952a7918a781a2c2347d5392377a6c99a6e2a54e7309d77952468ef2a48d438651a532045d54a63da6ca93aa0e1ab5))
(br 125
(k 6 10 0x26a9f232a90979593e25da22369f345261432735324e0e25a2467b17346471b4cd170513e123b1cb456c6d0f1274f95a4661e938b8276369f43da2f5)
(k 7 12 0x1d4434eafd1deb51338687ba0c7bc8da2f51de6893510ad17e8ad04f9af237bb45ea3de1a93045bd42d5170d08719d16fd16a4d5fa829b64642c274e246a16f5414fd16a1d5fa82846ab5ea8b0d77a8fd3d5054e8949c48f5aa6d2e234b511ef5414fd26a5a8757ea2c829ea7ea6d8303)))
(k 7 12 0x10d09b4689b06746a4d2b0512a1174ad269596887a3c9b86ad44592629d36136228d3294d506d104ec1482b06064342367642d23948a0a34919f4369073d8283dcfd2386c0c8696a12a8d04a8ee7d94ad45abd4539292350d2126d4ac1606c14d81fd3e296070511b78a1aef15a4151a27cef5ab0546d7)))))
(br 101
(br 130
(br 104
(k 6 9 0x4ac19e5653c6c3a88f41c0c56e8215e7a2354f0f1413690f0e7278e90343c87a7d1ac123627c8346e3223a730a13398c9f09f54d2b10e8e839389f43ca3a0d52af)
(br 129
(br 96
(k 7 12 0x9509f8ca4e1378ca7d8a16c6f4d89b23227c8f6291f4dd4c629234d9dc5088f5ac9e9a6d11e4da743d828d353e94829e6f6b93e8b13ea79a88b29c18e6e959be82fd0ce26ca322dae4dc8b2829c94d4d5398cc5d3e8d)
(k 7 14 0x872c8da4fa34a910f19d1e6b93e53a2e633f42349b5a91654ae44faec1f4469fa8b5c8d74248ca7a3ca9c2a4f62366f7ed05768113e538a927435d1a8b5c843a0d0f1161373d36b5d6a06d4dd7495d344bd4e1173526dae2a66f3d5dc442344fbf51609b6b94e6d5a87b13622dfb4109398e7a8c86d505faa7212539367ea7d76a1))
(br 139
(br 87
(k 7 11 0x1cc632121be3693a1e0fd4494e6f9c95318c87a728d4a84a873449bd526721e9388d54c041a5194088fa352a1d67b11aa0aa66f54a0c41840a0d8a28c83273534681dc95a5a4e79304a13188ca0d529f)
(k 7 12 0xeb18230502a30fd1828d8da1ed721e10649c6c4ebac37a8c5493d20ca17ea2d721431911b43e8280aa56a2728ebac9aa3b1b43d2760a3c3051d75a4e304c587a9c939d6234fd458fd5191b5482da36a911b41952a36289ac6ca0a730f25624e32eb23a7e98a46a8d829f))
(br 149
(k 7 9 0xae8937e91a93b0446cde4c91646d0f21f114056aa91065d86737867116bb2b89908337d0552af11660976d721e758935d95e3f5462a451b143f5423caec2edfa5486328c8393abcfa2ed0f35d1615e5dcdc578af4191d4f53550c9e129f)
(k 7 9 0x141445392ec93c044189922d7680abc3f63611b1b236fd458eb13d3f646bb53880c8c57976214a9142bb9ec6c2ecf22045da863657c9df63ac8b28c8d96f8cabc8527b27127204a116397a6f119eaee129f)))))
(br 90
(br 122
(k 6 11 0x11911a21cf7176a735d372102eca2631646d9894d1ae53537316088d07d144879aec1a0a6e4303206879030ce45c3daea910349e2e8d90b14e9b2361e21e8d2069b908672162360634a0e52d1)
(br 154
(k 7 12 0x57a24832eddf090ee2a4ef2bd121126724ca9418a75d847c0cbb0631ec77818a9a9a2c2273f15ceea36bc84177032a67a0d74ca2ca926c44478419766bc844197618daf19458908878ca0cd72eddea108f2bd1915f2b3388f3a81d6363ac3abde328f12144abd06d1)
(k 7 11 0x1ae630d72ee23030591a632d1041d05a2063a0a24579a642ef242225ae4851147aa4809ae2eca9b5c8d909414449391b218190103b9a48915e47d6d23a0c85de23c3495f2bd094499c4291234a0da202bc8512d72825064280875a367ba066d88a3d533d)))
(br 125
(k 7 12 0x3bd090732edde43d5311176282a92ed3f2109f404732424893e80c9d5e06d4fa02af548792a4ef27d773514e22ca73bd764651117680880a1d07210a9a09a22ecd1848bb051a6a0e42808a9346233d142468d18c8511a287419773557b348c939214bb8d91b54894c6c536330f8b885abda22bc8343c938af54a7c46516549294faee42f5)
(br 135
(br 142
(k 7 9 0x88a824ca0ca091a3793215e8d2a516246510c146942634fc8413d90a62a9578629531b498c11829f142a70a1234f61aca09828d284c6afa1c5c23e4e27d1a49ca3a868b850e7b1754a4e24f2985a0d5ed1)
(br 126
(k 7 9 0x465315049ca522ec5dd74aeca5168489d8c6af1769f11637aa6832b1294584aa7c37a3c6ba2c22daebba0860d0433982469432953c0c50d5e40eee46881c653e2e4af24646606c19489188f29e06c108d2a4f631abe8317)
(k 7 9 0x1178ca7cd12a423254b450645c41b4686af15e0de1228d31a9e0650552244af2122be2e834fb14819178c86344d0348e420c68babd062bd1a24e9f2a46295246c5c1e57660c0c11a8b9585d9ae8b29e0613ec12bc57a0c8d8bc669af5)))
(br 80
(br 126
(k 7 9 0x1034f9ae40e6e8b0f722e963bca727e4e2548bca54122e27cd74594f3581b0444e82849398b9093bca98a7a1a27178cabc2133777903081254ce2273745d05ae10949a07372128188b4266b234f894c0d4ebb)
(br 142
(k 7 10 0x29642a2c0db198b94348d1b49c8cbad3e46c24d1aeb0ce4dc8729ce72768b046b93628284cdc49c3ac266e93141424a79a831a9d0993c8d3e24e75a133777aec2428d8b90b50d3e49c418e7097790b1063994331c9da2424ef045d0d130d683369031719aa59d693b4632af)
(k 6 10 0x24e9ea6b234049ac244592a68a5240c94a7e7a2428b206a745d093469a18c870d7a0a2c4f8a098e06a714e43c25173466b192122568ba54ef22e9f13e41b4632af)))
(br 140
(k 7 11 0x27cd74594e13e958bbf449da28bc744762e2444d4a8d355d48c0d4ec50a34f9de5499a45849dea49dfb2b19b391171d8b82063b1753abc3f51d1469f8b87ec0d091521fb0345b5d762042894d4eea6a90a950ceb9b823aa931d4dee8b12b7e8912063a4859b0914b4ee6a4adea244817e8a9204a1a2e3b1728e859d69386d1273dcc628aa4238c66966b455e83)
(k 5 7 0x23681bd429d0248bf421d16539a31d1173453e1169f24ed18eb0451a068b848c0d4ec5)))))))
(br 93
(br 119
(br 142
(k 7 12 0x49c498e70942c54e12eb0cf3313150626938a11bca7758a10a775a168184c6475a7e35e364a6261466f26c89a5c28ca219d3735cc625c3792e6746ceb413e96342d1b28253d2f1345837c4c418df474dca795a97236d74c8ad11631ae43c8fa45a6c4d91b237692e4ded799897c4c9fa82a7c6c4d4f63791f31ccd4ef1)
(br 126
(k 6 10 0x29a0b23695251206822532b0fa22c81306074d4b893d0419c7b81d354319252899290456b94f358d8a3137818fa53d3632f1)
(br 102
(br 154
(k 7 11 0x812568da8429c9ba24a15a840a5cb510644841916975684498d4e510ae858c649a85f7212561467da2642f112e14e89418a72be89a08a748825df695224226a67da9de24245aa136916a8485118d4f530a2498a731bed4319)
(k 7 10 0xf106344ad41029785bec5a84ba048b24c5398df741028a245396a29df66990818d4e20cfb449432125683190a378ca480889089a0a9e4220240c2429cd218e83217d8a720c8911220c31a268321246333d))
(k 5 10 0xf34d11250506328f22255e5383cc852ead2828894190cf45381e4814b94ca72269af1))))
(br 107
(br 84
(k 5 8 0x474a0c6450450637357e8a0c6c33863519f44d9069926654e268b8ebc498a42b5)
(br 129
(k 7 13 0x1111115a92b225e33542c1ed4e20c7b45c6450542789411e3353f85ac84c12850f0aef1505362d5298588329b5d1e2ad0a720e9a6d8cbd4348a73da8227a7b12b413f88b1027d16a29cf66d8c92314e4a9a5414dc14948a0cc44f4caa087b50ca61e14241a2c206caa7103418c87b2a2990f6a72268ca374182854d32538a63d9544d4f64d6a629e32506266711944cce2e4f68b2824d54137c6de2fd)
(k 6 8 0x3c47f26d0b46499919a9bd4789133fa161074d8cb34256f19a8a3485ea26b5d2647d828a1282f113221e9345c15fa95)))
(k 7 10 0x43beca9a9d3d13f7d94ecd4743351d3ca123155f2b11f212c523e874183e96a84a5d054d87f26c338f71921e789651027b8cb142067a8cc154f031364149fc75065a84be7f057d8fb57aa44d4a911df619c20323339f43ea0219d0784c753626b2327a4da3282c0d4e9f)))
(br 107
(br 96
(k 7 10 0x2326326a878ef29e32fd09f3691927dfa464b946c143d4d17b90b14f1921e29e32fd0a78c9197e91746c1606930d18e90f077a0c84a6c642768b504a78cbf4688fd139466a66d53c16069b20691a3a4b8236068b8296aa3)
(k 7 11 0x53c144a5068283e91b29444a73bc45a360db4353c16069b121445294191e25236cd5421df2128711034bc4a19a8a114334b467b195383c4a6c851145c0c7790144480a23455487788c9d552830a93be4278a266b1b51b347e8a74a50f116f114e27c4fcd49e9174fa343c53efd45c16061de52d163bca98dbc452d1645e060658bcd636fd08ec5d358d93d2745acd60622e4d516f17ec1546b9))
(k 7 12 0xa58a12d4fb9c8a713946a560ac10d141a1e7da0a0774f5a2830d1475070f2528ba6afb22f05a58ef21e24c838c90f8eb452e3ec43d017da4c8291943e3a835486891b77a4ca30ef2a5f6688898ba0c8bc15e2c5))))))
(br 130
(br 85
(br 107
(br 133
(br 104
(k 5 7 0x4bd1f4548abf48d2365761ea50778a9598680cf5d52c3d1ab5)
(br 134
(k 5 7 0x928979dc9f5ac8c4a92f0cebf4e96ab309ba4a9d5f91711b4f5c94f11b48e9f012c56aeb)
(br 89
(k 6 11 0x53d2f0bf7e82726f04da799e92bf4ec6c24a9d5fbac09199c919de9285117394e85099c7725cb50e60e72b24695a8638d24ee9d6584a94afd5cc3c5a8a58e895295fa53d2f12b3bc3d3ad3)
(k 7 11 0xb508b425728d172fd22a6593a5a9a61a62355f151765a9722d51a4ec3c849095c82454152a2c9942576fd4acac17f438a88eae54a2548117e8917e22d725ac54273435ca961e0b940a34892945296a173630b9b0d0d1b155789d2349512ab92245cc542e502a569846ae5d717))))
(br 117
(k 7 10 0x9ead446ae44fd6a53c8c34e5e2932f4fc34e7ab913f4eafe3626c5bca723b3b4be92d387acc4e97608b53a357220278a348caec9fa2614f3f9186f48e1ed35ac342cc95a3867538b0a7a6312223c9f419e228f1357a3496a1a44d1a2341bd0ab39eb4d7317)
(br 137
(br 104
(k 6 10 0x12e0f72f1323dc8d76d321e8fa5e4b92f8a98efd2942e82ea566a225a634e1ab511b34e3e0bea322d493c67e565231a6a58792d25a9fa1e4b49997a5d8e8d)
(br 99
(k 6 8 0x21a0ef2d69895acdfa9514e84909264a79192e8d27269a321c48112f378eed30815765f1959840bf48fa5ed324a84c652e9d)
(k 7 11 0x4b42965ea393a21f2396b4c848295e32512f095c8a55dbf45793523422d1a4abf427e8b7ea957208d5c93f4a9ec2c288cfd095aa24a569c5c2e48d8bb9fad66a12eb912a1dcf60d35111b0144512b569c345c935116fd9f829572fd878b513a12e45cad725acbc245724fc4ccbcd653c3da6b3)))
(br 105
(br 104
(k 5 9 0x5262a0992ea472d5da541751e4a85454126cb53d4493f48d1ab516a4f62aa5)
(br 89
(k 7 9 0x10a458a523a9d37867042ceeba6f4c891c05115ad6ca7a5e2d45ace49e86f2d67285a99492644c99c264a533c5d2f9589d10d38a02b5919ac1028b2454a22c952256a1cc409bd3a4fc8ed0c92a3b5323b3b0b14467a0df3d9d93da1cbc2c67a868b18ec8d0aa7)
(k 6 10 0x8a94ab92d4424b591ac452a2aaf2644a8a1a9c95a556a0f68d2944547b4684754f3d52a042576fa4a55731707b5887b255720b14ac8d6b0d04cc8d2a29c9d939919ed3ac7)))
(k 7 12 0x344c732c2fe1a56ccb21a9929d096392d1e23992f3d68c8c4494a6581a353adc6d661094eb1c868f125d1ad191a6c968934691f15c935c9761168d12346ae44a8a72551acb8b814ecb4e8b95a9c56629496ad42d6468d68d0c5c842a4d095d852ae4cb8b98e13a4a9742157281294084cbd5340a157252cac254a50671dd028e8e69d8bb2d662a6bb235a2fd)))))
(br 117
(br 95
(br 155
(k 7 10 0x4741746f8ec2c8e892c75014e93346c8c46d1b35232859254749fc6d0f5488eaa4991529d62acc14277338778d91626719609191463bc2c266755096280aa53a2a4992469995d4e6168b2364cd3f91a9d1b0d0a12c4c18684bd124c9758a06f92a47552b22064b0f4e885a129994e81123350679995584c8d1b03)
(k 7 11 0x8d11d6296d404b92da8ea025ccfd1a2034512591c753aa909923aa962880a05111522a485a4d1d3ab318a247491024fc953a5b4338aeb946c0c9189d9290b21c42a12214429dd334759888d0c9913b2525291a9e061255482a68e9928f2529e869d054a03474c94353a361b0f))
(br 139
(k 7 11 0x11912585a322d66a9f1064791223a8f5284e4ce8106140a0cfb047c2d031346abc4bd2d4745cc2d0206740ce4a093d34c3c25d031d5388143c549031d12a5489c99c46a3d0283040c744a9028d41c4c26a40a3506fb57b14629724881c5115aa7d6627c0cf3da9c3c528c1488c11a54118a8d2c61e21234882b54fd3c19e728ec4d4ed3)
(k 7 10 0x50c8ec4c2e4eed32ec27ac553c0c51d6a5d84750a5c8692c56aa769c344356a16b43538a3ad4a4a3a4345d4a567a98855268ea7699471322e8b940cbc4ec2c40c742063a294378ce81a9840d048d9a51da3a9d8ab3)))
(br 105
(br 135
(br 99
(k 7 9 0x32ca91369d10946b144b6129507165895236262c4d18ec54254a9275363449d11aaf424f5659ec44d8a658812149153840a7468a3536c109b4a93a488c52763a0737ea5612214d12446292a2726f4ea05eab3)
(br 83
(k 7 11 0x40d1ac510346ad481a743d56a425624258a9523a2342369f175cc547a9093d56a890d11397ac356a1eb0d42840d3d3d0f522f1d9cc35034eb045a92a589228e8b5254858491d44d4f2d47ea1572434913444a9034e92342a05eab31139789e9ea818e8226873b11b1312340bd60610944d0c4251d2c93b475664ed1d40cf49291a2cc818ed3e2e19c398df3b25e5d2068d0738bc75a2a5)
(k 7 9 0xb318a9b10e3b860a3495688c1958b332e2f0904db456a2258a65895a3c9b13a42b2d8218a5a9a2871a34759bd48689d549a22550d2563167ea916ad110965c5d1212a46aa42349565c5c5a92ad18a88ba5465aa465b454aaf)))
(k 7 11 0xbb3bcfc548bb3ba24475a2a513284a5c3048d182f54f897c4d76a7091598c56084ad134d94e8d84868acc62b05ea454c11829101d5374748d1b090c5a6848a9d82f58fb1c53c875991565895acc4ab2e122131f0b928c919f94b1313a46909449094ba2a3454acb578304b329ca58988d5cce411ab942446c4d4e9108d5396665a7e0717))
(br 125
(br 99
(br 122
(k 6 7 0x11330499a0640d2e54d6b20640d0a40d8b4760c7c3988d3152e2cd522a6364d44b9829f08d9ad1e0717)
(br 132
(k 7 10 0x68c6427da24dcb45784fa5e7e1cca9a5c4f963238fbf4345fa4b4a0bf532c523e07b27e471f8192e9d18253c54d8aaf27e2a4652b25d159f92b08360a7c60a2b3b8f87f27c4fa571f0fd5bd2d4ba2b3f918c51fc8985d22b232fcfc9dc7c968a38a92e18a5f20d829f182919331cca38aafe8e8d)
(k 7 10 0x3151708362cfc2a49b466760b141cedfa1cca32aa83468d162c541366591f41a051ac12029c8b1549362ec609025dd64696284da3e57a54306a628f3fa08d2c57e8fd0ce2371948acc4da5c9ca464091948b053a1fa96a73231a24da5c20d5ec112d9192e26cd160a451b13)))
(k 7 13 0x58d3eaf0f58d827433d1dea9f8182a485a067629627394055f17048d5281a35722369f4ac62a570308962aee1216668ccc6089d135671b13a5989d31583037a860c6ca32ec8a88aa35727aaa47a8f546b4412529d224fc8d3a4688d5c8c57ac0e3e2350111b1398a98303152af46ae421468966a98d91f1829f81bd62ebf))
(br 99
(br 122
(k 6 8 0x4ac54d3d1f21e3463e8d314468f2236124ea5c4f49d8b89b2a4c597acc2324da9e1a0df194e88ca7237a058ac1)
(k 7 13 0x23646d1b15136628265372f7e93ab30a74e8c526c2f907170ea959415661e21f6d46522d146b04628b348c8fa6ca993e8fa2e47c9fa388f98d5591c64c54e8d126c6889f41cdc119a3a6a5f4be2a4d49acbd83131829193e31449a6e5f2b12b5562a1224fa573760afc609478a94d91c7d1b09))
(k 6 10 0x2e44291a4e95121e8ef54fc5c0d12052ec1a38d11fa46a9d4a16a975c92349491c5c6089d4c886b056a235a29725e8b93d91a9deb0f09f48cc1848a92744eb05eabf))))))
(br 107
(br 133
(br 104
(k 6 11 0xaf087a0657ca446c6d0d5aa6c4353e2357ed323649d1b3690d42acc41ca4c8cfa26c8f5a96d0f6408b5479f52abb)
(br 134
(br 90
(k 6 8 0x30457b2c91aec4a9234fb4c6989b34d822ecbf27e471b09b5f93a27da60de47a6c9f2fd8303069abd2a1a72924f470f68d91f3514fa4c8d3eeb)
(k 7 11 0x13eeb1d6bf17ed3182379233e837acc1bd661bc4f8ee59a4ea3272464989b18259afcdf034ec9427526275668d84eacdd63acb38189d46c3f93b032bd962a28da55769917e65883254bf32d8212ac10de1bce69d59817295274de5face36204af05c9bd3ab327c60a4da61069f13ab31ea952e5d717))
(br 129
(k 7 12 0x212b5294810659bcb5528bb2d460a966e294b594d745c8a52d49f1378a94a8f65840bad7e2e421c9533a048a9d68f5d9f42126d212954d8d326c699824ba4d7e30419d4a60a3d968d2465284a88f1be4a9b16b4a4deb309a478e2418f54a84ab4e4a9f6089f0a6b35c8531f414d3f23083609277596b599bc14d6660a4647a4d7e18252a3c40a465287d0faa569a7d969d)
(br 89
(k 7 10 0x13e49c5d4902ecdf498d87f1028569a9446e123788daecd3529b42fe92938bf4c89727cbf43c5fd261246ceb1d6bf21e69cacde43cd31a652a7c879d69321e8d8b975887a1492c9c8e8d25294d5cce5a649ca6a92b9399be2e9d)
(k 7 9 0x21e9b12613a938791522a6f57b2c2bcb5574fabb0339bd2e19c529f48a8ce454fa6f578409727d27526d31260fa1bd3a939389d69825582739aa7c254b9418832e53e27c950eb4e89d2355eb915e2bc5b87afd2646c275270f1822562a107270c71b52abd9620c7b14a32d3a29507172634aabc5797e20e8d5c93a9323624ec13ac4964ea54ea7da717)))))
(br 139
(br 105
(br 82
(k 6 10 0x8710ab3075a0d3e1033ea7d9659a7453853cf53e1f43ea7c9ea9d0e1968127d3a12213ed1428db3d275671b3c45394629229c6f9ea1437a7566b9)
(br 78
(k 7 11 0x20e75abc2e4d64f49da7a96a72b93facc46ceb32f0628e764392716f8ed24608f7390be1eceb1ad061f5973db5a048da0e16c4fb2d821bd66096ae5666f27dd62cc4f86f599b42ccde950e24a8fa813dd1c3f87b1a43dae4de20546438eb32d3f2303dae6969d99632dd693)
(k 7 10 0xfa9f0ee3450e20d3f0d18e0de41cf6c72055e32c83b1c839232fb4546204c708dc2646d153875ae44b60ec718ecb1d66598cd149a34438fe41c4d28e6d434de1d665d1c8112b839d66f5791b538a3cacd14f875c1c21acb95a0e633452695)))
(br 101
(k 7 10 0x9791e4f95eeb0854f91e36c0c81a362bcc72d48d98e6d0f575c366a7111e11e9510291a74e21437aa0d3e14a4ea85262bca507aa3d0a57a0c2be1a2550d47ad4c72708f5a840bad035284089f93bac4fc0d3b1921e205d62149d14ac18191b2066753839c3c6093aeb49860a3d461eb034549e8fa5cc8c8eb058e304a54544e46140bad5e8d)
(br 117
(k 6 9 0x1673d12d59a5427a6f5993d4fa7426cd420c9357a34518714f849a047aa0e276329f4188327c49906a513eb5539272343d6a2939272d0da46a1b354a8a710d4a8269194f6d7274e9bd66c1)
(k 7 11 0xc7304639b448c479a27b63847b1d828d18252a7420d0220d4a27e4608d60a04d1049c1cc146b1e2608d639a27b1a2a513a23d1ac181a8c6387f8da3a4ad1b86849cdec106f9386d434fec74a8a31fc5187f8db454a51c932068d8a50a58196b296366fa89fc2fc6f81c6446d3e31cf648c4f4691ced652c0d1337c9d3ab3))))
(br 145
(br 104
(k 7 9 0x27cb324ebb1768da5ad3046c7d4617c31d4e4b9bda612ad35dc4c5983da6c21a875a90aa76989934c9b5dc3c638c73687aa144d885205a6a5126518b521e834d89b24da67d9e869ad61a54463d345454633a3624c97294a769cf51b03)
(br 129
(br 134
(k 6 9 0x23546c71264dafc4f8f6d311a5f8bb32c23692bfb5a643d52a2e4d346a9c4d9496994fa889b07d9fa76d34ec94939a657c9ec9ca487b9eb4cfa4fd4d09f93cf5497a8bf09b3db4e8ab5)
(br 78
(k 6 10 0x1451974d07b69a32a8cf45441f67ad3a4a644a97e6587d2549f2fda6b519617f2917f514da3214c7b32c1969f3e92646d7f4907b3e9269569c94a289b1ec8ca7e7f09)
(k 7 11 0x78ad44258e95151788815f95149d96204f16998e7d1273e8379b45d996699f43688565972a75289f34c699f43d9822fe3646d961f5a66d5acf4848bf32e6e32de214e911f509638a732c32d3253dac6098e65972538c732d0e29c9b0fa53b4ccb3793731cb949d3e7a8d)))
(br 99
(k 5 8 0x5dcbd1f0b32ec46e924ab4d33071964683e93b2532b4a86d2149d65a4c9ea9da70f)
(br 89
(k 5 6 0x34c7f1a66f1a65dc1c4d89d6989d4c8a53d54e25437a76130f)
(k 7 11 0x6f2527883c6be7f4987f24dd6cb25a7592d4d86f425072530f49b4c4c96a0fe7b96aec27469a5a7d28a4e973091a64aad4538b529c9a424db3575a7c07149d364aad5a612ab55d87724ecb16abb0a35a94ed389849c775a8f526d4e24a7f49b2c09b3ea56a2bb05da564a2541f52a9b5a89b53b4e1e0854fafc9911a196854f8f54aa9c49dea1bc94a930f4d8952a27126cd34fad5d70d)))))
(br 79
(br 129
(br 157
(k 6 8 0x5fcfc9ea1b1b24a5f86d37837c356ac117246d253885a9c6329d21a46d0d5a8c10deb3125a7a7a1c4838c9ed3a494a70834ead54ad3)
(k 7 9 0xcb051a9596233277598c1b6122d46d609091bc934e9c45a8529b5829b182529251372726a52c7cf61b44d4da4eb04a58d84ea9596d30fa212714e849cad1b13a7b6387598c5aa12710da9b60852c6cc111941a75960dea511b5a9b48a8b531cf6529f420ccb8c8954f47d8da75a747))
(k 7 11 0xd11a271419671b16a18c51cfe42accde1ea4dd1d064d45aa6d7e53c2fa6fa7d4c9585a8fb3dadcbc9a820d0b359e8659f4951c657476984da33410e24dad60e0de6597e32da6869f421a83274d365a644348360935435a6a710628c9a9cc2e74786a0d8211b3e92b2b10a3da770d69ad64eeb))
(br 73
(br 129
(k 7 9 0xeb2a8a5699f4304d3878de4a4f1529b429e7b6388ab1cce455a660a34529d62cc608f6c7378c72cd3223c49d8e6f2fe4a9d272869134aeae31d0d274f63469e54446c2429656d3274fe2744251b1529446b051f47)
(k 7 10 0x96a550d0de97acc9598e1bd0d21ab313a3051ac79db2c3787d1b49d97a1a1828aced8ed317649da24344aa56c725a52cbb9789595b45a7071a62ecd34ca1218d2b868849b48ca4e9d59bac1fd0f3ad964b5763ae1a1763c5966d4348792f93a7566256b3305070cb4be4e9d1098a98283a358e235a313))
(br 151
(k 7 10 0x18e4663631d965dc4c4a9321369584bac8385d9bca717246cda86a0e95598429770f0955dc4da244d8ed31436590f2bcbb8989b2edd613683a5496a262bcbb87a36d113a5fa0ec76984c9a2d304aa64d169c1c25469a74de53c3d667b)
(k 7 10 0x83aec5dc4c2eca741946eb34c4fc94a1b0f69b445fa7e46cd31a33f898d1838991a6a73461eb304cb4d1934626c70a32ccbb9b8a5304b31a74f10669cfc59afe361bc598da2fe1a99182a711a36a1ad10c14d89b2fcda21b3f14ad368ad652304b353c8c8b54d8b35f8a51f4598dabf69cfe4b03)))))))
(br 105
(br 99
(br 74
(k 7 10 0x29aa72cc7da1c9f1197da0e7b049cae2a45c8aa7df624e0eaf1175983db2c37ace1e07b2469e95c5df62467b24e0eb923e95814e8e9f7d92347c91cae1f0920e11653c3e4632cb5c5c2f982465673b48d0f13)
(br 78
(k 6 10 0x8ba0c24d823dc9417cf6b3182599960bf1783c7459c4c3ed9683abc20e7b9789ca9eb341c1ed2e1bd674710faec462e22f07498b32fc45e728ea57071663dc3e46b9)
(k 7 12 0x48cde21eb33450f131464b90749ae417eb645d0641d4e25f3b29c97853cbe76cb07f9dbed0757821c93adafca722acb08329d2691c1e3a14e7d19641d4f1709768a1e2648c91b4430523879f6bf8487d9ec91a9c22e0e7da5c95895996a7c541ed7e65c8e1e22c97c9d4f83a4d728d)))
(br 95
(br 78
(k 7 10 0x41c54a065990d45d5e2cc81a163062e8313e27d82445672548c9c869662ccc18b88725c4961b270a68d99717858526371783c748192e12691c5c81a2e9745ae491a1620e4bc2c41a1d521bd6625d0f0fb4710b418e265c9d3eeb)
(k 7 12 0x8ba069a9a2870d12ce370913545ae40f67d216919390b8e9d648cd19489140c858b6a3b3f43aa4d18d857841c2d1729d232709348e1e526171d24620e16eb868a720e3da4497115245264ba2c9193949c978588b8390b75c344990d4f6464bc0d728d0a93449f2bc4f87d235a30916d9f93f4fbae3640cd10fa9f2bc4fa8b091474d53eeb39891c0d072bc42d5214f274fbae1ab5))
(br 87
(br 139
(k 6 10 0x10d275072b75a0e951074aa1ad107599c7b4093a28e6f1d68306f24dd6674aae42e51a51d114e887ae62a1069d0834ea04a3a7c439064fa55d64ec4a93e8589543c6c2a5064fa754acb)
(k 7 12 0x9743c4b62a4b94b2741c659bc2964e5160e9309321d074a88a94b0b65aa4758bb2d60e2e4cb07d5c96b0785c347591f2570f3ac93bed2a10f42cfaa565a7c85915878a2a4e0e4ac7da7d0f127075a87d13e21c3ea7e4e87b2d4ad1))
(br 83
(br 135
(k 6 10 0x27675a14c112a52832e7b2744e0647427ccea568ca4254a55994f1d652cf62e25491a6ca568c6c488488fb2389a3a0b591a6d0775c344594a4f48b40d0d11743acd0ab9)
(k 7 11 0x182849275292714b097da7c599a22e4eb4761b070b99d91b1d6b9488a51733b1962e5f7270de22d1a5288b78a1b1327e49854a34a514a899229537bae7211675a349da367888b5ca963a2370905464e9dcf6367882dc9df6a510d5a865a373d52bad3f17))
(br 79
(k 7 10 0x424eb1d6fb3448e895848957588ec6d4ab32120634983ecad3da3a75d64eca3bad271fa8e87d9ec6c4eceb24a1b67b274193b25692a7b272569ebacfa9d52b2c237093b8a5688a51098d92312691bae1ab54d884a549d11d68a956626c8693aeb1a227b178d8959f44f4fb174ea95970f)
(k 6 12 0x9d2ec22f0b21c6f899d6849769506f4a93ab33448ba6a22d4a17c37c350314f4761a8b4686f0deb31062ca2d3a19c47e5675c5c33a2e871ec48867959bd2ab9))))))
(br 117
(br 95
(br 79
(k 7 10 0x13547453c340e72786839c9e0625e93c0d0207393c368e1cd03436467d10a38893cd65a46cf136923071a3cac7891f033e841c9d3544441d1ca48a953c8e1ab5088a461f68f273189741d4710288a46a3c9ce224e6f12b3ec452319641d1d524bd0749c49d674748e169d)
(br 133
(k 6 10 0x474c637c1c51d6a91a1d3508f9b86123437c1d2741820cde41cf65268f334091d4e499c1d170d24e43cbb9b93737927177371030f43c0c49e1a51c8e927a39bd3ab3)
(k 7 12 0x274a713383a1e8b0c62670743d1649e6a18c8ca0e7ea921ab32329c92787c0c4fcf62873f54c46ca1d267e7b2992b39811f533c67e7d2348ea74c64e4a4c3cbb819672f2662149fa5a8d538a8a34469bc6310f0f4585dcdc2649d41c9ca724e878bb9ba1e0632ca7514938a70839ea1e7f1b1324fd514693f539162347d43cdc4de32214b5a489ba44a2ad6a30d16b49d064dc8343a755323)))
(br 101
(k 7 10 0x3d4931367aa2e470d21a49ca8d3c6f9ec0d4e29f470f586a9c7aa7a2665686c9d3f0f08d3791e11a8f8e87aaa481a361e11a18d2a6709512b334686f4cd52835789d28c42a365c88586cd44e9ea7114a4789ca161a48ca54ec643e80fb3d7ac6d4a3d481cf5194eaa53f17)
(k 7 11 0x12a6f04ea4d358b817c714e8f54ac5c4ac1cde9f047c5cde43c86c5d2aa7036a0ca78ba1a5a814a838ba3d1a4ac51c9c8c29383c3427d260ff2d4348d41c5d2aaf0424fe952a42bd2a54a0c435329b12eb312a5aa3e1e3ec23d524fcfc2a5263ecb54fcac2551e23c24d0b4aabe6615285a3c9f5ac360ebb)))
(br 101
(br 129
(k 7 12 0x2962624f1748deb0f1ea0fe4eae6462e41ecc147bd45cce42748d7ac3e2e12a4e91a7513ab9182f509d5cce44aaed0ec7212424f56085da1d091364eae421e4e87bd646bf059a75722467d22e5fa761230486a143790b27b27919f4608832fe469d7a87a8a793c3c7a8a9a784298ca924a9ea74a193c5d4a9f)
(k 6 9 0x1a249d3eaf13e3d52768afc5f8c129527578b91eb1b13a2754b270a952abd3f1712d4190924e419765fae64613ab9166f51ea8308d3f573398b8b911fa9c2449d82f525a24e9d5cc8d3ec7))
(br 99
(br 125
(br 79
(k 5 7 0x2bc7e9230a391c9d3ab917e2321fda2834ac244190a51c93c1cfa20460d1d3af5)
(br 145
(k 6 9 0x53438f6bf16651a9c298de3da544e5fa3e85328d231316621c68a567d4181bca64647f3da55225dc2420f2796837a8c7b20d3a20e831ed1a2749728c95a0e832edfab9)
(k 7 10 0x28c4a91e5fa4411946c24af8a88cce67e8307acb52ab309d5988d09d599bdea13ab90399532da3bd4ea0f6276899be72af13a41d1a2772b41dfab909d1ce8ef54189d11a6313a2547d2748d7a9ec89c4413aa39388f51dea11a97899bd2317)))
(k 7 11 0x15111a59c6cc111e4197e59a742ec4aacd0e16660a549d2447d49c4ca3a564f9265d8fa11e89a4cb34e91f23d2b10648a4d1b090236833ebf484a362a14f7ea4cbb2564263e8329c4e976bf9188d8ce4abf47ea7566b90a71bc8fa0cfa29d1a4245fa752e17e23cbf37a7582085a387597c34a3a2e37a7566f5))
(k 7 11 0x57b44b39489313e9196d1f526b51268d8d88193e93122b34ec9c8d95e13a91458978191b40d2725d3eb913a275662d5762cc9ac8c4dad44ba060e72759a753f0915224e9d59848e36a940c4eacd220c62e49d91a2c24d3a2750739c9c4d4e64d84f60e7354c6c3e8b34ec0d3e214839f576f5)))))))
(br 107
(br 122
(br 104
(br 90
(k 6 8 0x13a831174a506af0e6a0a469f25246c39ca51a14a91ca53a2528348e1a9b01be522ea3e9a86aec3ad3a43c388ce47bad1aab)
(k 7 11 0xde3fc953a14d2371d454fb375da848e84c4a0c94a0c74de9d59c3c1cceb07798941928a98ec3d3aab0933f89b22a9357849cdc525069ba3d7626b0d4290d24675aac49a1440d06499fd1a46d273dd3348c93a469341c10eaba9893a0d3e4c443ca606eb083758a09bcce3facd3abf))
(br 95
(br 89
(k 6 7 0x7bd4c4cc6c7baac46d33aaa330d1558688555ab4524a4c94a621a65505320ff1b127a4bac94c0cde9d)
(k 7 11 0x1d6ab2347b91d7595a9f08d5783049d939fc30abd271726624c20477aaccc5a8811767799c8e921d7532344c90e47aec7b9824fa4e6e3dc75c6c48c24c9e9a94ad5170eb304978c91a11b4d4d5525fcef3341c34868813e91a27d3a102479f48d27536284970accde1aa95d91511a9710d42902c125260a752703))
(br 101
(k 7 12 0x9327efe30a2f0d20640e2ea52068ba742653a5349d818a50a947d351d2762f0f15223e069184e89d4991d4555f1711547c0e1e8d22a9196622b1713ab38783b87787acdee1ed1557aac2353623d4a4ea1a43caf24e8192791a1e7b13a2068fa6a1ac14a9230338fb4d47a9552b5)
(k 6 11 0x26c9f13ab313622eeb13b034f96719136435669710d4d90d4fad45354224e878c74d5a956475520a1a790f2e8424bb4d5aa3e0615b1943d6610a3a8fb19132ab11ea69233b84b52d234aad61abb))))
(br 134
(br 90
(k 7 12 0x58c31ccc8cc0c466064b2fa2077d3e8eb3dc7bd4ca88f7b5ccc7b84d9f5830312a3e84eafc9fb5b4e9a6f103454c125c3bc9f4192aeb34cd4a5897a4e9f698d38192e34e2a1364dd1ed111b40d06bf75d6469a064b8d383840e76998efa2c644fb4dd7112a225c9b0ee9da694913349d363acd34fd34fa13e5f8cb4e89f69c0eb21d5350e660d3439c468b23)
(k 7 11 0x15abb3048d8b92cceb7baac132b332859bdeaa16691c9406541b460e1666f23ad175d553abf1a212392a74953282cd5a4a9bc4ec9417e754753ad1aab4c245171f57e688bb7788eccd173453b19077877cce469b609960b94b95657ccd17345a606f9cc7441e6668d55354557e8d))
(br 138
(br 86
(k 6 9 0x40c24d76ef06f5984ab0606166c111b37aeddf330bf5991b2e43191e5dcde0617719176ab77c243ad561fd7e2ccab27da7171294dc8ea6b1b5d9562ac9327da6d1)
(k 7 12 0x8d9965c9b51d0af40d968d0cb2e51b3688d9966d77c9432c50a1ebb306060672be1ecb11b50aedde7d15e609036583051e57b2e1f17142d10fa1b48d1f6060feb98b92946da2d312e5591e4dc84a3c688eeab4a869cdd1b36857837c0d3626ed34f9cc26f4d688a6a6ccb2edde4dcc146e068f3e89b2bc3bd371b060c0d968f2ad1ab5))
(br 142
(k 7 11 0x17e215a6f745c9b9ef350972649d699565d88525c36a64ab10a9d5facc4292e156eb2cd76ef13a46cab34d76d119632cd34f9660af8d9ee2bc549be1ecb266878a18daedde172932cc8d8af87b2cd38b83fb4da2a5)
(br 78
(k 7 10 0xb32a69b2b45c9194a59b442ad9668bbc4b9825991e6889f3454a12ac111ecb041a953ed3346b225c91a7ccb1023794a5f6469b24cb394847a6c47b2c46448c9a949dd3ed32d647afc1ed3659b469b03)
(k 7 11 0x1532b45cb33446590946d76ef09f399021a27b3051e5cc0c40c5f9a3594466e8d9721765990f4d97f0394869c0d37204b9a69b40d3aea9447b041ed3e408c147d360614b43d0347a6c4cd032951ecb2edde7d))))))
(br 95
(br 122
(br 117
(br 104
(k 6 9 0x9b9069a96b0d15186841a3e9a7d21e4a5352ab0d41a34107235766249c93a7e529d04597737a0827d068f1969222c91aa51a20ea9282a4c9d3b1d)
(k 7 13 0x5cab44de323dd231ef338e8f726e8d9aaa431a669188f2ae6e18c4d6c2a4cfc9accc1f69ab5418a395d8eccd0248c788a3ced6a834f8999e30723a94a32f710691846a1caea6663569338ecdd170d21e20cb9056a2d732f2630f4b85051540c3cbb9b840ca50d15b3593c0c41a924cc99bdc41a9327869272ab2904b24f6b51d3237c753a11d12e9286d641869286d1c93cd55ab3))
(br 123
(br 89
(k 6 10 0xa98ee34c7420e1a50492d263b2703ad3e1a2b72713249d3e3a5f046cbed19890f9289b13f27a085f1a3559492514f56cbe991568b8ea7449cf13d8d24349d23a94bc4bead)
(k 7 12 0xfd156ad0cb8e8fd1568d9aaa440a6a65840b0556152cb418813c44fcc44a53a7887f1657240a5c0fb1940b0527171556588d23253de27d2d69a2d45a91a934b93316a4a666938383ec649f60c34498934e9314351b495293d841cc427d272983827d0a9326c24cbe9d91b442347d1dd2624e9715641936c14f84b9dcab22d5b03))
(k 7 13 0x10f4dcee27c9b3390e2645aa6c9321c9f2764e2fc8c3f51d4293723cf13e8a946c547b13a4fb042ec78a5e7e9387ecd55213f3f056a2e7e9385d29a818798c27e4e4944ea7caea061e938b89f22b0f07d94956bb6890f2ecad11748e7e9992593893d752523e1e4cd2794a7566fb)))
(br 90
(k 7 11 0x103369a29d1034ea1c36825ceaa6bbcd14ea6c275a212e9d77abc1a75d7591a3c44b86777a35362355e24c75bc4319266590375a3cfb1510640d9619641d06f706341926ef34d5e21c4592743904919f4459773728e459234f976ef0c21d49ccd5111ee4449b9850e93d648225c1ecea9f13e9934923445473ea0dd70d)
(br 126
(k 7 9 0x1152745c90e850f124a9d9389aaae1227d72fb057aacad9a8a1928959a21be1a9aa6cea0b347956912e50af70b345de23c49d43a123455e45453d1a56cd411a4510e8510a15b598aa2e9f0d1254ba2e0da8543c0d72d3)
(br 86
(br 138
(k 7 10 0x4d445a7cb309710746a2d72d31e2558f12ac3fc6c445568b438bb22e4d50f1b06543aae1211a7f11b43cfe4ba4c1dd264baec267597889a903a4d3d1a8b5cbbc3bcb3998ef10eb327d322cc9aa6eef8490f2222e52eef26b3741d16eb)
(k 7 11 0x27cb31724f9451573559bdc849e222c84a8b4926f3559bac2ccfe1d51622c6d122b37891b0daf72ac91a2cb34282ccca8710ab94b81de7e83a4436ae5764cc6514991a22855149b88b55cd5d6ef16622e772cda645d0711642bdc7892e41d762cd0a12f330b342c6d0eef8e8bb11a78933aaa2cf713345cee3c50745b4d7213e7d28a08732bbe6a99232aa90a3dd379aa2dd70d))
(br 146
(k 4 5 0x8495eef3ec474c132942f7)
(k 7 15 0x1665792f3346d0f8ea12ef3ecf7172d315d50533424d18ebac49c57c1da60d18da1e99c74b92bdde2bcb922cd17b9f68483468e832ac9f2228707bc75524cde220c9f106b3939bc2ccce1bcb9418691c53e85266a0883a4f1112d3215278a4f33504de214a90be41c9da27575d5441da622c8e97257ccd09778a1465ee1bc91956698d3319664cd0950507471de12d091bd66215171d1413aa7dd745))))))
(br 105
(br 87
(k 6 11 0x10719d2a6891765c5445d074ac3441c8ac5d7222a4ad4b176589719d171158bb2c424674ba1e8b9dc8b90d5dc1d2a2628aa0e9568bf441d2b8a93e14d3694d3ec55a207d4192a934461ab5)
(br 79
(k 6 10 0xeb2b452c551d15a3b91d68bf416626f354ac25fa3f5153ad5a5a8a347d2b22a7ebecb308ed3d2b7eb2d4b1714a2947795856bf5f615b1d42449e1aeb29566f7)
(br 123
(k 7 11 0x1a259a7428d725699608b43a95671d0b3898b35c8b37588ba269508b1bd1706f3bab50a45c6f4aae52e2e492a2e68b2c3e8de4991932e6a952d50f0d107283134a8a6a5c52a4b170a7cad134ba0f0d5c8951dd966885550a4aae45095a4a92225572529fc5097219eaa8794f41e3a4a90752a1d66fd)
(k 6 10 0xb313a22f13425fa86a548aa3a86ab44741bc5f4a916ad8a903036c762a92a6b1726ab7ab24954d4d62e957e91712b46c5494a668ba561ab9))))
(br 101
(br 123
(br 122
(k 7 14 0x4e88d47c3c4ebec4e91a23c9d7db4423d0640d5612b5d11f03047a34de41956a98c892a6aa9345f616a7740c3eaa4418de3ed1f3f789192ac8ebc61e7b08540d56495f62bc8f43c5365687ad4fb4ab044748d378a911a57c5cd18790f07ea3e6aa912941a1ed17d823e622764a94b44a6aa56aa523a8790f7d830a3c3fbec4ebc4a38fe39c3d0624c7da748f11d42a1d56b3)
(k 7 11 0x25687a6c87abc40d3a2069b2be9a7b20621caf13a9b77b043bd0e24e835782cd750312740d3ad12a51ea50ef2a4a98857793723d526f8c824cfa2a4deef0549bc634796649c5e1f1d1822cd428c899cfcb3788c11831311960abd6b0d08759884acc5492a59d05562cc2a4fa2ae124cc932a4df2b14a928a54955f1713657b461e29452cd49494f9aacc4d69e44cef1726223caf9ab45f6fd))
(br 119
(k 7 11 0x3051b21e81a7460c2446d0f40d1e43a9452abc137479f6121b4a69f48d1068711aab5786d29a50a467da1e7d11e5195e8d52c5446c848a957977191763455ea113a429521dd761a28357c3d4b1d1193c446582b55792346499bc63b0d)
(k 7 10 0x3f4f549c3d68250a33031033c62a156289e27724a9b345fa3045dd348bbf420cb69d1723f55678892a653b037ac3c28e4e1dd5249c4f90ea527487bd493bf5a23f51522a4d515295fb3914d7a9fa29af541c3e2eaf)))
(br 93
(br 119
(br 90
(k 4 6 0xa50eb3688f0eb47d34fb1522a3e8671f5d70d)
(br 86
(k 7 10 0x75a1e425f7550fa29b37849d6a10ab898ab4d5d71903b92e7b1666fa793314a2eca6264cdd6f114a759073ac68a3e320b9529dc84916978788a9dc84a5c68bad56454a522a5288b4b84ccfcaec5445a94fe6d78c745c9d60de8392e9b3ae3225d15266b9266eb0eb3ac75e30d)
(k 6 10 0xfa41d72a10aba29d7190fa41d5e12e8b4cd724cdd6f11e2a6833a9a19e52a12922543b8cf5d948af19e9af13e8972128d95e878818ca84299463d8ce8d8673e82e4da9745bc63aa5)))
(k 6 8 0x4744bbd486868a1b1f7aabc16af59f8f50f547ad5a234468888ccd2b19266f104ac451e4fad61b07))
(k 7 12 0x9b21c4392f138aa3aad0879568f8b9de5a89ca3b190ef9c93eb5868869f4b516a957a8aea0caec3d3926e5589ba1e7d47c544f90729aaca6b3741c35a226af73bd0f1197b9deab117476330d0a0bdd564761ef50a5454aa93e4ec360e7b8f75095647498893a763af587b4566eb))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H2_R1_H4_R1.H4 :=
  fun r h108 hp hmid e1 e2 e3 h3 h15 =>
    OMA.W315FirstRed.closed_to 116 (by decide) [] [103, 121, 97] (by decide) OMA.W315FirstRed.r_bits116 OMA.W315FirstRed.b_bits116
      OMA.W315FirstRed.closed116 r h108 hp hmid
      (fun q hq => by cases hq)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · exact e1
        · exact e2
        · exact e3) h3 h15
