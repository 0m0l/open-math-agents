import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H3_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H3.R1.H2.R1.H4`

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

def rootR118 : Nat := 0x401000000000000000000000000000
def rootB118 : Nat := 0x2000000000000000000000000bfe820000000000000000000000000

lemma r_bits118 : ∀ x : Fin 218, Bit rootR118 x.val → x.val = 108 ∨ x.val = 118 ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits118 : ∀ x : Fin 218, Bit rootB118 x.val → (108 < x.val ∧ x.val < 118) ∨ x.val = 217 ∨ x.val ∈ ([107, 119, 101] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed118 : ClosedState 218 (rootR118, rootB118) :=
(br 125
(br 95
(br 92
(br 86
(br 69
(br 131
(k 7 11 0x5897a6f1337f82358f5339a7c4ce46872462362e22b314e61612363a669f1318bac4e625e91c3448d2f174392922b314e5fe6312a6a86f7b9ea434d52f487a2821a6358d8caf07b18e8abd1394fd3386a1e1645494a1b337f90c1ccf61ccde4387fcac928a39fc5c234e64c5333c4c70d4f925454318e7170b2464c23d498c54c70d5887fa8c46485cc62a3fe66465317898d7b47)
(br 120
(k 7 10 0x4bcf745ca091785aaca29fe9f16223e58cbd0e4f85acbd26970ff43e564949dc442d6771944e7e1318ca172f8693b1199fa3f0b3fd8e262950e249ad44fe222974386d1454c962e7b14385a764ee1e2ac9f8f8c77f92b277254c62f15)
(br 153
(k 7 11 0x7faac5ea762ae264349ac55ff47046c35625e88697b2f4987faf53e23286a762f6272f26aff31a5c1bd2640c85a25564fbdc9d9fe378c642d7a232469cc94a2aff4fb1c46a62a088d42e22589034d446c34a92ae97c8ca23fc7f99c54a23570a2cd4a93890d8882dcd50d58cbd2e445190bd8acfc544e223563350a30d2a4f687)
(k 7 12 0x21e8acd4559115e93589bf4879ee47d0e2327ec7c8cbde4643c91bde16139868b11e4719ac55fe09ac3cf75121ac12c491a1e50d0b8ad0483752ae9f98e21e064ec5e9531322f317b81cc49cec6ac4e2228d0d24c9f98bdc3de2303448871418198f1f2224fc319476398c5c98a825898eff8a892a2b1731d0311b0d60d7c468511fc28a362e21f4121e8ac6448cf697bf44ba2a30c2d7aaf))))
(br 73
(br 94
(k 6 10 0x9f9ef0b20e7ba248b87193849d15859f493a0e7524e719f90b1c5eea31fa0eb3f85849e8a8a9f4aaa2a9a9d4aaaf)
(k 7 11 0x11a38c5ccf4b838c9d473f0736792e9d1123a8e21cd1a574594364ec10e21c48d398306be78c5e4ef707b1fc78a4e6f2c495a064ad039390e0e2ec3a8f6a319e93a2e42c18cec87839fe7e1e2751cc789627f21e2827f81b3d3a49c1bcaa3f91b0711317579272523acc53b06f98a243fb3dee95))
(k 7 11 0xea3fc3ac9d2a3c4f66088b9f4948578b89531a6a794b91f45c8bd3c1d62aff075989253068278c9d129f0ea216758a90b10b3cc1c4562221679789ed2a1f44f84a8cb0b319e49f90b3c9274fe4a0f2f1a89ed2ebd09743819471439253ca5c4fd0e9558843a341d51e3f89fc450e9567aec338e61ee47e4e49e6a89518795e8730e6cf07b9cd1222ef13da8d2aab)))
(br 93
(br 106
(br 74
(k 6 10 0x4644590b9fa5b3121a8c83fe329741c8cb3d1796a042da16438cf41d37110da1b47f9f821cc2348ff36c651612e83cac4b88736c5e5ab1)
(br 79
(k 7 10 0x26a8689b888971b5627922e7f89aa1b4d45e4e26a8bcb519389070db274da0422f4f3fe3220f2b45dfa5043c9c48ca043cac64e7d03692f6333d0222c8b9cc6712d83a629f9b49490e8b8879aa5c94a624d6324c62acf3892321a8bd8c87a2a4a5318b9c5828d)
(k 7 11 0x60a349726c3fc873888398244485b066681a35360b198e2e8d5386084721ce3175587d58a2c49e1629b2749849ee2a898c5386351893d45374d7f89b438546669b6790712e8733e0618c25b633fc4bc9cc63988b30626a706f608634ba8e2e81)))
(br 96
(k 7 13 0x819a245aac93849616818b92768a4c1ff0745e160e69324a82a1638a064e9f21649e06216818b88588bc2d47156899e7d13150c29343328da454e361558a191eab4089b818a12ac9b8681ce2e93889a1f4728b17b0aada24348b94f889d49386383a065842eeb1a4e731bc9b498b929253074e61b150de399367f86f93c153e8d)
(br 81
(k 7 10 0x4365e7fa5c939ff0710725c573891585c5c4b4be8b897a568bd2c7fa4e4383a5425f2721697c1c8ac5cfa42d2f45c42e4f074ab444085f4aaac3a8318cf270ceff3e863c9c31bfd2a25b270c73e8c749cf2952f849511319e4829f52e9f)
(br 71
(k 7 10 0x11798c94207174fe4aab15658885a0493a7cda27c45d2ab124e8ba35fa2170f1624f95254c46d0d5f1788c54970734687321d2a136751fe939b496a4e7324e43a2f034f857936939fe8111a3ab4454616164b1a690b21a55270708d4b888cfd2b21a81cbeae4cd13a390344c898a9b1c94a7aae236c6fd8b84d8e743256930734f9524d92b49ccc43c0e0ecf)
(k 7 12 0x9b21c1fe8d459524db3c237063a99e22c8da183fd278a9f4585118a9ea8d318d14acb1c5ce63fca29ea3d6c72d1a32791898ad5453d4a193f4c62f150eb2581a7c4088181915116399ea8d1d53e3d4b168a4c33d162c4930a4c1ccf92883a2e2a9f3e836cd436cb46792333d0732917263078aa2d1a2ac8a92f2c70749c48e0e93c0cfa9f091b460e2633555903226d167a34cefd)))))
(br 79
(br 81
(br 147
(k 7 13 0x3c8929c53a3aa3c389e268871345267d096b44f13e8b898cf23c4ea950673aa044b5a2275e2354f21c47b883b44f1969f5265f05ecb4fa4a8839ab2d0c78ca2f511176ac95027b1020c27924a814a8fd45468c14d522ea8a8278c94fa972628c9419190512a4d4eb39b888cd0499cc5aa8908ad242a827cb50538a04ea23e815a83aa3c82a253ac1)
(br 127
(k 6 12 0x3041034360c5418d0b2a4ea4ace44c6328b8758381e633077881073aa2f2d22d033935485b062b4b0c18690d0d533cd62a272a94b9051e242e62bd4360e42c94aa43a93b3910b3ab058f33)
(br 167
(k 6 9 0x13394a0a1e57a0fb0512a3eaf63e9703ac445ebf646c70fdb192d4547eb06960ea38912571265f9f93122b398192d275e317)
(br 97
(k 6 9 0x892962f66a0c6798fa5c91ab68f88122a829f4750819ca2a549bc3d6171f9fc1c41e864a5250f23e97c4a4fa972267e42ca92f646254972263ef7)
(br 177
(k 7 12 0x9cc2c4d51917b0b4b9191830b63c7c46646075989832b1fa0fa4092a3acae73231124b8a49d5832585bdc3d85f318950d12f5fa5f91898af49f9d617072a2408fd2f49d68875274b56089fcb5157a90b4544ba72f7988929d49ca5a929f492cc5e317)
(k 7 10 0x4443798e9ac8c3e8eb0b28e6389fc650b8390b7bcc44447ac665e31e0e1fa464fd989eb237b85713fb8a4c51656f78bddc17b774d65e4ce8e2c3470eb4b247038389d304969824ed2e2e47d1751d8e1831714398d1c7ea627ac8dee73))))))
(br 96
(br 77
(k 6 8 0x2ae4f030da21f29435033cad483a1e20a869ce4e41494a0b2b25693c35ee20b278191514f39c158e8d)
(k 7 11 0x28f1541d0f098ad62a81c5c8abfc5a8ea1d5ff0b3f48fa2e838974567e1cd4348d8e17c8398e739992f267470e22fc1d1731e6231d0f11594a0b337fa3440c81c9d120e7273a83dd2739c7d1aab0ff4e8973de16275fa40c5a93a970555a8ea4e9ce4e0be7f8ff83a2c388791c6969721a4cd0383a2e4ad2345dee939cd1a93))
(br 106
(br 69
(k 6 10 0x2333f43cf722a4451598c1cff131a39ee43e321433146c344365e4bcff99899c65159f86d87cd433cb198e7e3d61e08d39d0def1725e495237b8f749450d262e4460e48d0745deb03)
(k 7 10 0x10d45c33e6a435174d4e70f0939f91513729444f30308d6190d44536f70f21e4c629e9399f3f0cf9597487cd4e210795a6a714690d20f112969fc6494a3e1e47195bf4a5a3f270da0cecf408a13c819d9f0f38cd58697))
(br 126
(br 61
(k 5 7 0x9691636aa4639168909fc544449fbc48b45459f42258e95)
(br 51
(k 6 10 0x21c452345490344af4828889e2453e8895e92314268c1d1122315469114d5250453e8cf46c56628b24e2359e40cdaab0d146836c9c4d5e3034e87923425e25b3e06399f467cd52ec3)
(k 7 10 0x444871f4f710749a744491541d1ac729e93a5e83a2a4950561a5ca48cfaa8d24e95525c8fa2ecf1a3072aaa4a0f15468aa914555e8f727e7bd0c9fa072f0bd9290b51e2b0798a2c7b8cf10781b0d3a2358e1cc8ad8c9a99ea2a746791236af5168f)))
(br 131
(br 61
(k 7 11 0x4947fc542a5ff0521654ad486952585a27521654af42a50b50d0e50d1925a31c2ec73f0b524e9621687152ff99a5c54c3c8c83abfe1625a3cd2c3c5238f8f185d8c154673a8f3334db1c246c724e5b27)
(br 56
(k 7 13 0x3450348ca29ea6305ecfcc611a6381a1c2293a454f5469cc41672a58bd415290bd8a98e66ff22a0bdb1c54f750cc6272f791895bdc46b1ce62d48d8192c3dcc639899a2d7a2f422cc639a358e2d4f549488a4a1168d2d47994d4c92c8e069b04b11a733fd161cc8ac9cff4ba4c94a0a1a30549473939253d61e20a7ab4492af5ee16a7aca45ac442a5423cc9606c3)
(k 6 7 0xf7133a9b1c19c79a9c0c2d8e69309d81b0c466a642c87a07534d88f9478aa72637f83e98c7340c968b)))
(k 6 9 0x1472071706d4ec9c26cda464a926d9ef70e61b536c7116638a7c0cf76787892f3f22a9f9e2c70e649c3c0fa3aa2d0e0fa8753d2e2249529e7563cccf711))))))
(br 135
(br 106
(k 6 9 0x3051aab1034b9511334b95183c0d2681067a0e7f499621cd569509344c948cf2866a8d0a74088d50963198688c9ea738b83fcec43a0e9333c8baae068b)
(br 96
(k 6 8 0x4bd251fcfd2349b103479160fd33c0c339171546aac4687ad262e2361a2bc458fe579d48d11a45cfe85ad50293)
(br 126
(k 7 9 0x21c162955e9ec4d9133db3c10e6d548895e867cd44591154c551a2264683d9154da999d2aab10722e7b4a87312a7b13a715ea4c92a5211acf21e6a21c4d50e9d235522751519e4ecd5a22a41950e47a757a41c5ea5c19f3f4b9eca8a7228652889652ac3)
(br 131
(k 7 9 0x8b25e7b14234552454f5389534ac714db3c5a9ea2e9273d6061c516164b14bc2c49b869ed2a49d7a9309512ebd13ad18c82c52e9512ed14690d2f5034d8f5494bd344e23d44b93643c9492a5a2c667949a229d1f9f9ed52c3)
(k 7 12 0xbd15e4552a1c49b2c57a9308b3a8755e92a22f5307b0b36aac3692a162975eb0c499865aa4a12ac34b88baac8ba4d0b0cec38a8af18e2be2e2f42569aaba99cc2c292cfd5226d7a217156898f3313b25d7a254f111a3fabe2e9317a25da254b0cf711)))))
(br 149
(br 51
(br 97
(k 6 8 0x1ab1914783aa45497afd0a983844aa67ea31fa6a9253561a3f4d58a8495055497aa783c9c09b889c48693133e229d978d59383aa3c9728c3c91a3aa6e0f03)
(k 7 10 0x266ff27e49dfe7b1523f53626d462669b06349d2d83a8dfe12d3f6469b20e7ea5ea33daf43fcc6282549d454a0a693544560e8d81b3c998c1938fd354c17b8811fa4c523456c622b271569a9551860d045153149dfa1fa556631f60a343dd1648ccf4ab5606ab))
(br 58
(k 7 11 0xcf2a44599e61a6c458d13fa4c63863a6e0e7b07f9384db3dee638c788840c689cd2661a748198e9b83a3c819ee26d16d520634526207273dd56c10958594b49e2e16185a0485893c2cfe9583891d04408613c52b0b7b82a5ef411393064e305ef0b558c749d3f4c47bc8d15123a08a926d273d84997c5785c1d7a1ee42c6098e2e8108bcc54d938f785936956a9272065e90b26d2a54c1d86a3)
(br 106
(k 5 8 0x3dc4993655c0c254468937ea849b8394e45d0d42dee8b)
(k 7 12 0x4bb3c42cc34b98f151153c467a17334b8bd639ec4551a455622f53625d861a2b6a4f050b13ec552617a67a6c4a96a33c57e770349cfe9309d2d606c34787f8939fa2c254b5a887fcce169709558b1c2f5263fc7361c9cf70708f22d6225463af4f625cf71a25ec1c7bc5c4560e7bcc44b9ef4f22f274988391f030f6a88952f4f223d3a9761bf43f93627442d02b549956c1))))
(br 156
(br 51
(k 7 11 0x21c7b99a6c13331a05fea340c27666235a23dc235a29accd520fd8fa3606cf0ea4093540ccf15c49d467b3552a1830d0ff47e6693b44445aa47d277e88a9c5830346aac559354b94649cf70a390e97839fa1f47551cfd5220f273dc4ea8da226ca711a9728c7e92368a74235fa1d48d83aa606c3)
(br 81
(k 7 11 0x26a559ab171173de16559ab0d1ee8a90b30e0e49cab094a46577bb0e0622a2c71555c2c60919a691522ac185b562e810c383885aac85b562e7b92f20e7ba2f0b3547bb0cfe206c34da5422b173de162249fc1cf761aa4c7)
(k 7 12 0x21cff54a2c819193d51568a4c9b18e6892a4d95222e54a2c54abcc7889ec7b8f74d840e0e1ee236070768a7440a2e45da2af49849d074ec0d862bc7ba2d568f22e102af40c93a2e57b452622e93b4556c10c1818f71ef174588b40d36d5)))
(k 7 11 0xf708f7b836c2d1163a6c3064e305eeab078bdd9e3c5562ac99b3c99933549ee222a4f70ff42ce24fc715488f3dd36bd8384562eab609153dd0d19e7ba2a9b6aa2c1827bc2d025050b4a8f142d41217115489b2468aa048b07f4a94922a5740c5daa3dc9fa0e7ba0483aa5860de2fc8c4a9367b28288c543da1629298c2d157f854cfd86434f74dc1d7aa3)))))))
(br 122
(br 86
(br 146
(br 144
(k 6 11 0x21f2f0b3438f749cec4f8754643f9265dd4c4c93f45478a324cb34e91927d8f171136988caccd34e8599444ec64e6cf13b7b851284798b87cd7e4e24ef92cd0eab)
(k 7 12 0x67c0c27ccfa098431d0364864c0c43b1ea2712069f90331ea24fc21cff03a0843cfd178cac4458970e6cf81873117949aa9733d3e40d411315851e6a9842ad0a43d511cd3ab10af3ba856625c59aad171621ece2872bd8f35142a9043c7e6a285522168f22eab0e2c78a8c711798a82d52ae4ef9))
(br 137
(k 7 12 0x2c4ab081a4ef99a9358c85162f0319ef71f32794b5493a2a8c8f99a886c9d1522e126f781b3c81a4ef9948939ee9307f28cbb24df223cf71710e938f93062eab0bb8b846a4c7b7bb3e43430e65460693a1a2a43566a19f3587ace321f3271517c8d367c0e532f)
(br 83
(k 7 13 0x34c5590da6c9c33cd248482233210c722e42869f331288d31a58243c31d1a1ed3e40ca37cc7c559fe27cab63c64e339028e4f318b84fce2954d63226493ac61ad50cf90851c9e2e24cd38784b916579829328c60b4e1a2650d1f2679ce072f25222f5112f8198e0d63e98c717cc9e6307)
(br 74
(br 88
(k 6 10 0xa1c85511160e63dd0d072acc49a88198e7ba142a9ee7f22e62c924e8194390845d0e2b4107308799a2cf625f334b887cbd6719)
(br 144
(k 7 10 0x33da6690b2c9cd334ad41767b9a6cf34c643482acce45a1c733883dce6cf30a343d9f2599a61c4614987b2ccd34c87321a4bb4d9f2f10f558870e23caadf24a50d31c99aacf634cbb087977534a62e235ee7321d9f43)
(k 7 11 0xa1a0f2924e9998e21e7e31d2e67c648a897126b38c8d34659f410695a88b0aa7f6484324e8a9ec69b3cf226483a4c97232b32326993340cf734ce6cf308c73e415d999ed8f1918f070f67bc5c31e0f0320627ec963c54e331)))
(br 56
(br 124
(k 6 10 0x5852743c8b8235475f26431d4649c1e4f310870e64f81ca431c94db686117a193e062ae1e7fc8412e45946ff11ac79c92108bb0ca68715)
(k 7 13 0x10f07325c7b98a532745498a524a62a8b1172468ba74ab988d550c39c1e530326249d3925e324e62a4c60e08799c641ed2e4f89f3990f31aeb1c25ccf81887bfc4b88ba1ef7399eccf4f88b28c9763cd44cd2e6492322e7b41e528aaa44587fa649f19e4fc640e6cf4f87b9cc43bfd162ad8e8d9c8399ec33ce6d33fe5e0f73053e27d9e7319e9d08b8baac455564fb1e8721))
(k 6 7 0x49c60c54819a630ca427c4bb1d631912f45d3e2328b13ed37f821e869f638851e49904cc3d17a1a355721))))))
(br 106
(br 135
(br 140
(k 7 11 0x69926a712a43413f354299b3f5088b215627b05da1c7b27e664352627d869713a45d0d50b3c495134088524a7d5893356d2510e2166b135088712f99a043fa5e2832fba92f99a8417717ab88797ac52ab3)
(k 7 11 0x950e29d26425c738fa4e4ea842853934e5e0a760ce450d464f0d14e42c89cd5662ce2e274c114e25d073892ab163830cd353a04a89c4274bec112e6994f2cc45d0c30a4ed32f8d325d8650c2bb4ce6a17ccb45053a14258a830345d02067a84b181a2f5109330c8733cfe69d052a2829d0aa4eac40cf2ccca971e99a2cccf4ea866b25))
(br 100
(br 129
(k 6 7 0x1431f0c14e64e55d071832791c342ace22cc166953fc1d4329107a89354c8a327e7f22d422cc1e536a8c1d62127270fa40a6d8325)
(k 7 12 0x21628497a7e958c90b83acc284c1338ff2ed0e83c348584fcfe32c70bb262a38b8a12c48127c791764c5473f86838aeca30a75d9468d13f51a85f229c3caac40a8c55ac58e31cf9099a48990faa79886d9cc3583270ab28c398539b45f09fa19cd1610a5f51cc62e07f50ca44ed825583dcc4c151c9e1af7))
(br 93
(k 7 10 0x22e71216838ab0c32d8bcc48ba067c893be418e4e59c2c93c349f92342e5b1798a6413f278692340c98c5c0cb0b96be41b64f0d4cb047f925838a8c5e0625cc70be83a7c40d0a465419fa564e21648e0e07f59a1c738ba565ab1)
(br 79
(k 7 11 0x6792ea1949c49ca54509a69cc94639ee818c724e4f0710309b34cbf3350a46304b125234d2a34d4ea193c346385f0e2469cdee143351422866a8d8190307b589827313260a8e4f170a16998e142d34b8d321c2c65e67a5cc7998699c48112ea118e4bac64f19)
(k 6 10 0x69be47ba1a3058eab0fe27e95286328590b69913434a4a624b98f0b13a50c64d399acc408c73e42ce161719f99eb38ca053a16686cc442d662cd0d9899d320a3938ab639670b08555c358339)))))
(br 96
(br 79
(br 77
(k 6 13 0x69916ff20e939cc4c8e28f24e9093912381cc52138893a5e590c7a3a0e90a5e918ab156999393441e2a71a48a3c9d2f48c7153840c0c38d2454e0a97c864a85)
(k 7 12 0x1169d22e8513a45d5645d8e5f20e8b840cc78ba162a73042c558e87bfc2f9325a8594e9251a45f42840ad4165269d1563450d5da14aa0855d946ff31cab09342882a2ea34e9a445d054e915429cce3270bb2147b53c98a73273fce22acc72042cd0245a745d92659a14bf0b11f12f4ec84e249c93cbd4e24e9d9294754ca3c9c93cbce642c99bfc4e90510b4d7fc9c27487a1a8593cbcbed3))
(br 100
(k 6 9 0x207271024c492a2b4959c2c495f2a120649e2e3e48ba068131e4a1669926c25e93a6e931309b0aa9393a9e1a7d156136ab81883a2e7bc2c83a6d6601fe4f4955a6d8e85)
(br 93
(k 6 10 0x117868d141dfe1f283bfc41df2733a90a9324e4790aab16626cd3688d22cc45c344b692d185921494559ff2d7ca6426296a43538b90b45e1a7f8ab1ff2110b2fc350ab1)
(br 135
(k 7 12 0xc70b2cc8196631a6ca9927869278b826cd32ce932d167258583448b3394e9b12d7ca42d37fa640f6a1a189d102a76990d274814db3c8994e388284e3174790b2a6f945c8bc949da2e97c853a07129e5af9485fe13669cbca494e9d949979498bc9e1a930f949d0b4c9391023fc9c40a6d3a3dd030f67bb1c9da4e99c350aab)
(k 7 11 0xa7093c34f667845a6cd37f85196af9344a3a0e7bace16992827ca16085bdd6647c28c958e9b42aac0c6973dcd359863c9d560b3246f983a169d33c0cb2717c2fbfdf242d5e20e7bc2d669924e3dcc785aae7275)))))
(br 131
(br 100
(br 99
(k 6 9 0x26c8f11e6f09b9ca4a26d297f9ec1c50a9f1254789f42ac40c6399c53e252714d894a04859159da528b9c5468d09893137a8e1626c4c4dea37f89b28d3e24eff13982c2cf695)
(k 7 11 0x4e49cc54132af9c82153703a8c9415f15a48f74a8953e42bea24cc85b0aa64a8f1f2ff18626c3d986a95993f8b8811462046d3f85f1027142a842eca3388a8cbd533f936952865388726d7651a343790e1cd3e544a8a7e8161aa6072908aa62992c69249c4c62a276a39ca354e28c1fca994a84a4ac458893a16995d85551cc52b0d))
(br 79
(br 147
(k 7 11 0x499052d49951a04731469d07ca8c689f273141518a368a76472916268861204b1a4861204b12852a2c4a153c344e8a92ca416829d51b1c4e89d1425d86852539506c6216a2bb688874a45a9524ece43a90e58e52711425ad3451a65f2ff)
(br 84
(k 7 11 0x264399fe7d115689024287d26d334907b9483a9ee7245450ca50a274813fd325f0fa4e52942932a71171cc8f1869d22ec718eff9693922e45d8e50dff2d8a91531c5190e61cfc5a94291ccca8a7e2862b030e661bde52711179689d5892d18f05a88a9a7f61515510ea7323d4325)
(k 7 12 0x1230b5b68f7293fc34652639ff15050a7f295060648d1f9c93f8a8bb11623d76590e28531e86344a118f0f20717a8a349189d4567e0752661aff21a5d96687998d1495ee06399ac44ea8d8f0b13222b4348c2c4a186ccd7654d0d879ee2475f12550838a2c45ca56b538198e9b)))
(br 93
(k 7 11 0x4d89b46a840469846998a556a137252061ccff7c9c5429306d819f23fd520ff4a9a450e2e8d09ba18ff93be47fa1b0b98846a171740c46a170d24e859fe57936f950896c5d0b43449df221d1b29266ff68a64859254b62e42d8e10e98a4f0b45ca4c8e1a48c1334986ccdfeb1)
(br 135
(k 5 9 0x54d0d12597a1a87125a885093b25819f249e1a931254ea1acf04ece29d969032a64ac3)
(k 7 11 0xa72741c459a06810e2d14e8439c43e8d60c7611054e38a0446b4552c30ff548a925e858f97fa8cb340851be5032ce623fc85a8cb368a641c4f76183f936a1186951369959961116d103dca5257bb0d52204d11a299186599322886192aa3408c331c49986f9389a29d105409a227e7ba067107125652d161aa67275)))))
(br 81
(br 100
(k 7 11 0x10d1025092ab32629493186c0c8690d3fd2a548854f93f09998c34f63fc50c35f3271029888b4cc40cfd5154845c7198aa32725e9fa2f292768b92785b1d2a40d3f1f3270e657c5d43250b340a1a1233e515389d4454e28554831c9a7ca0442d156394547d157c9c51a434ff31c2628ac2d8e454f97f9c48698e7b90d9f90d3fdf2216f759a052b39)
(br 93
(k 5 7 0x2ae460cb0d152c785c9c4f98e4cd234a890c8cf954bfc22a285f2ab938a9156a12662f25)
(br 79
(k 7 10 0x1030e24c96a9709d389332723e7f90d186d32531f3fd2e47c99bfd8e2669fc2ca08f7237b8712d45a8ea4ca5c234e242d1f4abe41f2919c53a2155225aab274ff4c97e4f39102429630f794a2e7323c8bb1cfa25e4d64f0b45c505ee8bc8c8b87193be440acd3b25)
(k 7 10 0x14347df2ff31c6190331c63be4e240a74274be579fe42c7b3e64e4b9ee9910225dfe3e5561fe9727e91bdd86a908d5485f24e7fbe4811fe7ca744a8d146aa5562670d136939293dc8c1ecf993aac3464e345ef0b1159091f06393c2ca77cbfd3267))))
(br 76
(br 146
(k 7 14 0x247051670b0f78593116634df2a1a39d42bc9bb08cf908b351d0b45c49a168bd4d1e2c42ce2e67c853a284b122f2155c3c2ad5219c8190a54bdc8ba2c4ea5ec622d0e938a11e50322c9a90590a06f74d849e4238a75a69f22e27d0b33c549274fc5d1e15f171624f8757cc9d56bb05789b1fc8b81a043d966a9b090b21657a4f1709b4fa5e45d2755c0e62c9)
(k 7 11 0x91aa5173340c4ce1a81a16b30b590a16d3097598d16987fa2c4bb4c8192e485a6b3242989a2af9c9d417c21b39438ff4bccd1622ca78184c64f0b16a82c85a69f1397fac21667cac459869cfcb354d842ccd327e92166d39cb465a52539868932cc67b4c7c99f431265999f0d90c3c2ce7e17d131c5164fd232cd5e1170350886c0e62c9))
(k 7 10 0x2ac5599cbb0cf9c8c38793e9d1f21ed153e53ea91f254c8aaac1b606c3878ab33d76484810f667a545d8f9699d451dee49da661867bdd366d4fa8449a166190e5584598e7b1ee4eacd3e2550521cab0b33e8af3e44a8fab3a9c5d76b10f95085899f1722af915322d62b307b5891520566c74a82669fac4fa4aaccf945552c9)))))))
(br 102
(br 100
(br 146
(br 80
(k 7 10 0xaf2428199c909278191e40e0e9d13343c55cfd5230c54cbd0b9090781d84859fa4aca8a833f5489dc4c93c2e4224ec32425489940cbe061fca914657c2e2f4512a2bc6740855acca97e8cf0cf54d1d17478a8a060f5308b8b90f599434d52707f558c64fd0e18e4f4107f83d4606d5)
(br 74
(k 7 11 0x2166344a8d0733c49d0240d5138aac22c7b21e675588fa8f1543c39c5d1e83d4c26271558ab48cf626291aacb3151389022ee42a385b1c59881a4e71a8a62d525e678b324eab898ab33e1e24f2f4ee0e132a72acb328c5195659b562ef1)
(k 7 10 0x18e4093a29c18e9923d5e9b5e86387b4798447a05527d135458a340891b547b13191cd451a058e22d3f10a8acc4215562048551d457a22c8f0e65593f6391e216c783d455271078c5c5194f2145830e068ba8d021eca7081858f6a36396631cb31fa23ca998e7b4dabd7a89)))
(br 140
(k 7 9 0xc3549c4559172ad8e455fe950954e9ff2f1521c57a43cf74a8954e9fe1124285e9ed2a469c58f0715238882c5d42141414da42a85561c58efd051cfd330cf0f59845a46a72758e033aac6392f59ccea27107387a852ad5)
(k 7 11 0x48449d0f2162ae1ef16a893c1e2a1159c8ff4bd334990a54166ab8983dd1755ace92117a4acdaa3f60a06d1166555bf43f8b33382e8cb1745b562a1370520a9990a844aa06071638c74ac2c7c88d8ac5c284a2994959089578cbd4655478a5412b0b63c560e22e950674a8894ec9c50c55ab31)))
(br 93
(br 76
(br 104
(k 6 9 0xf90eb2f25f5322e8f12f41e1626296a6a958bbc41be2e17c9585b1c6384b2bd138b8fd93aac82a0eff)
(k 7 12 0x3c4a8b548b204b19364392728e161566d263236ab1c40891b550b08d0c6d58ba1731639f496a5e928a4a2692c5d1626cfd23416af13692540cbe06a10509e2fd08b9c6a278be43e4b6439073e4cf31ce311223219e8cf08bcb445e5a71a8be454d431525f21a48538af44e2e26d9f53216c73548399ef19283e50b939538baac83a1642c97cd62ef112785a0e26af14b62ed515685b1e6295))
(br 80
(k 5 9 0x25d05979fe8ba8c45bf44b5154947fa360ecf14685868c9c91c5dfaab)
(k 7 12 0x4391a49966d507cc5c3f4f18bacd1e45c3e62eff518103073f5e2b367842c8d2062a45df2a318f1119e43d171e30b22a67a34e2fd5584c5f2612168b9f281031c5ce22228b9c50ea7019e9f194c4816792620e87a172524a96a6317111308d2a0c650eb324a48ccf8c91345c8724e9fc2e623c5112467cc2cf210b93a2f312232313193be487a8e1164b1ce2ecf38aadaa95)))
(br 135
(br 146
(k 7 12 0xf109b61c1c255e2639ec5096625586040a5caf61d4d7a55a3ca99e26389d3c52625556990810e69550895558a120e9d59b5431c8f11eab5482f5868f3553a103533c4c724c2a5ee354fe63aad321ec559868f206991661fd02d5508f4598f68589ab54a12759e08750acc4eaa4206a6bd6184e8c742cd54c9c433e0642d5351d66a12269c8205663d99f5326a50481446a74739a555667)
(br 104
(k 6 8 0x31e2a9913ab312a284953c5fa524a12a438a74a9a560ec30a92662a50d0b3e4339ed2a4e535272952cc3a91e4d54150939525554c89a9cd394ac55faab)
(br 140
(k 7 10 0x9d59b3c59823ce2b32f6a678b0c2acc7a082ce2a4aaad420cf24caba9a5e9578bf45a91731c498f655d4c186ab3d86759d3d2b11186508735583da558e13538a74b6833cd4e24d626a10891fcf64389d25c73258ea1ecb1a6a8733a5566d5)
(k 7 11 0xf141cfd3543f682156d5156fd78a421fb791365987355a767110e6793b167535599c618a926657d0d56598890715622e9333c39a72ab78bf6929524208f61c560e6a81e317498f1618a3a2e19ea71555d25faa1))))
(br 149
(br 51
(br 97
(k 6 8 0x1e26ac64fd42c454f18382060f619fa8c68a0e142f17e9aa107a2af64b27222445251e2a797a4e284a326c46a9e0f03)
(br 85
(k 6 9 0x1112a488a748d354506063dd6640daaa122a11b1f11b277ea22d113f49e1613998c2c28e7e93c65aa10398c7cb196685bdc51a07277e93f0b39fb1d0388a5458d3b9f91942dee28d034564f25)
(k 7 10 0x274f135431a6c5eacc274f11314ab564e2f52518e952ba8c4955218f235396620442de29551842d46f114e42d46c74c9071faf724a13193a8cb34ac2daa7b1214647c8f96a86383c9d46ff27e318469aaa111ea9819113545092a54c0c83bdd66cf)))
(br 44
(k 7 10 0x26c989ec4544e9e33145b3c20b274552e81b0c4d92e2da714e95253878b3cc307b63aad2b1108cbdcf62556611f0311e285e29761bf42328b5382ad162ad8f194e8889ec1ed162167b63acc4b63211639c6481be5e240c3db1e22ab4a87e87319e8ba2e2b4911745cc445c6542d5)
(k 7 12 0x4c9fa4d96631cd53c5468907ca64bd4d5151f25ed55463c4d55a9c4549122cc45c4e9dc5751af4a938c644e9521c42658e7b1168f55b4455863ace0e1ee1cd8e31e22ab3d87ea32b34787b87b6391145aad321ee22c7b1cd8f31464859317e8978cacdaa3f51548483bc447d562ac4b5554c85f55c2d8e45d116a9392aa993f4d578cc4559fe788616ac654695)))
(br 156
(br 51
(k 7 12 0x18e3f46397ca744830cab51be45596ab322a55b1ce33101c5866aa7566639214443fd867154c64909074081c64648616c74c90b27ecf2ac41ce2c354c9491885c8d8e4590b3c490bfd4609fb1e16a30c785acdaa3548cbc4f71aa7bacd9e24218e9fcc61699111469f21fac718e93a8e167120556952869188ac8c27e9563c2d4641ca31fea961851a55233fc5192328d2b1f21651c9d56d1)
(k 7 10 0x42d46c72cc31cbe8912131c46aaaf9519555996a710e20cf30d3a715981fc8b28d567154c6445d1540a420f951c5de23e4639f30b0af28d562ad0b63c548bb56623fc61acc45aac2228b559ec12e7b9c5668f0a9559217f9e2a3166d58ca5415f07618c708b22e7b54bf5560f649abc579163e523234318a74363aad32d1))
(k 7 11 0x20f2d283151073553a4c863a64bd518bd20e6abe46aacc9a91742d137ca8d1235431dfa3dc9fa66c788aac55911638f944d1145daa42d1778a8d2b311aa5594635441c99b54e29d5989d2ac214aaa74e2a35e9073f511548f141c3dd56fd15678c444b5464fc9fcb566d54ac6422aff459864cc30d3b07598c74cc9393149c7312b2363bf556d1))))))
(br 97
(br 100
(br 81
(k 7 12 0x20e8d085549c4989032432724ef1928ee154869aa92a7425ea78692792d15022325f234d524f254fa2483844c9daa2253a40d0d27e8688981b54853b91522ad51f28689f93a57c9e4b454088523552a12ae9f929434ff53a2a25298cfc4a65ea7818a090d49642496628910d2764a6abe41e49d208949ab3f1e49d988ab3fd0d2ad264e485294353113186b55ee1fe94a1a812848692981cc60e95)
(k 7 12 0x85589fc7ca744a9670f2bc869f25493e232b321a92a7421d2992aa61e12942acd0d7b8788e7252621029b252789364faa64a85818f92cca957c1c107789f5522cca98c825292a75527d0a4acdee2cd5e2149d24a6781d1542fd16643c94a2b0313ef75087b90f59a54fe21e9f21ef91291372550c0d3ad5))
(br 79
(br 81
(k 7 11 0xf920e7b8f25f2f43c4be25e9c9fa97a4894a0493bc64aa90ea5e8f717b070f14c56a978c90724ef90ea42aa44a54583af64a710839ccab4690a1ee5f20e715e8f910a5f4eb44a3894c8dee296ff216444d18ad1c6a90ba4c9df20fd8fa1a7f9ab490ff34a62574b81c67f311ee8fc9c309030d3fe0e95093c14839254c5ee9398d3a1e35b0ea8290583a73491e255c955289)
(br 106
(k 7 11 0x2247193c949f96d879a693c64445a649cd33dce33121e8c9251f62a20e93c0c33c3c9aa1af7063448a3a631525f0d67b4d0a27e8fa5f3516b8fc9c41e4e4fe327112afd25693a3e4650d97b4d2ea126249c7ba6c22b49678f74bcbed35086993f4d61e93c64e2b5)
(br 131
(br 123
(k 6 8 0x27460d42414755494512a3acc53a4c56a274f15e9c4344a194a4a2932347c50c968a4a50324a2ce533f1299f929a3c344ab46624364e85)
(k 7 10 0x262f18591a285fa852524a5054e9e2711525a93a16a4e8689f2ff8f9c45e86316d424ea152f2714d3894e869639491f2a4949e2344a186a16b30f0793c50a13633cce8550895262715a84092e399c4455428687320467a164a67548894349395244c9493a5449e4a2aafd25327989c53b03))
(k 7 11 0x43c4ec9c1c64e49d42d32062d5a63c50328ed3095a7c3c42e8a98bdd0b11131928f10ea52493af6324c64a714e833bc44b8f14659e715488ca9298a149712712e939ef3138a752a24e5587d215e2a90852f94538a749568859d147b8f71b5a7310ea0ae7d0ae759488524a7578a5d42fd))))
(br 135
(br 106
(k 6 9 0x8133bc507b6acc59c941c52eb521a33d2a7c86759ab227e4ea043f52e1fa973aa5442cfd4baccfaa1)
(br 126
(k 7 9 0x162b316221632bd09d3c64a24a9d09d92bc4faa909fa14439e2949f552252872527d59a8492a922f47533c284ea2c57a8fa985556556444549c4438ea3d88d1d4faa194a544a893db53a12ea92729aa743aa6aa178843a5b5949d56d1)
(br 131
(k 7 11 0x29ce72b129689298690d4ad4454d7a4fc4bd4da2254858683a8ce7d0ea9559c642bc4da157a4340ea971cd2b194e9192a2951c56a1f4d12544a56a7112a8554db41424e95325788f90714ac0c42b46524bc5a95e2553b4d13a14f3ba8a161b27057c9c3c50a9b5e9253c44690b0d588951664a9a226c8d86a1542344a1254712144aa4a4552542c342862a27ea142bc55359)
(k 6 8 0xa12cc4b8aca84ea951564e8d3578af25d62bd0b58c842db5a215f6d2a7194a82f63271085b6b444a4f648529257192ca569e2542bd7b2510a4ab46b311))))
(br 149
(br 51
(br 83
(k 6 11 0x49daaf91fa24a8183c0c519073546ac364e435a63f606a1125455055191510278c941a481929c60e7e9194351544449d0386c1cfd468fd4e84a60e67c0cd342aa47ea4e0854dc1cfd8187d20546bd)
(br 146
(k 6 9 0x972ac38a8c518224714dc1e061b4812f64e9d1274e89b42878a6c4a68e67a5cfa3c44bc1c3c4eaa344aa481a7e0fa51cfcd3a38fd28c4d9fb0383837936752149d21a6a8f91eeda4110d4d9f64ea1)
(k 7 10 0x971a2a30d151c1c285f25997a41d116893f1ab278c893c2c68c4469a7e93c6468c1eda7110590a062a44eb46721521a3151a30b50c9dfa2d4939a60fb278596681a85aa25c1fb15509530305aa2a82a85525e91568a8e0f49)))
(br 58
(br 131
(k 6 10 0x47a744e89d2a4e70304c50d50a56161ed52284a0bfe4e25f1f15e069712550838a7438a850224a715e87d2527ed150d1021cd4278c95523fca8c3494a1a1bc5f13c574ecc52aa3)
(br 81
(k 7 10 0xbd254a48e21e2714957a2255234c69d25255092d2633f34d2a7712a2847121a957c9122d4a13c4218ff3d8a17c89f96a5544d24ef271255097a4c52a2f47faa481a4a4644ac2daa254a97ea869222a8cd2449e8a54c95e297)
(k 6 9 0x9727449da621626cd386d152ea11a62a4d12842a5a225f4950d144a8714e90325543314b898aac9d152f193bf44e886c9e06434214eea16987111238ad4928fd4a9257891909547a5f0ba4a852ed5)))
(k 7 10 0x13ad514e435054ec1c7f1315392726221542a77e886c9daa2d449894a15361c49547a744a9424e9527383c0c988bd2c49d2b9e23c478d447922282868d1418d0b319791e9d7e8a921a98c2c98bf418d0a16b31514e3031ff2783a5c29c8aa85fa4c43ba844ea9daad3)))
(br 156
(br 51
(k 7 11 0x8690b112408e30792be417c40a9e1a224711b4224839c64e8192c0c5790781838c1cfd7bacc28cbe247452ac144caa338b442cd1214740c9c9f97e1a38ad420e858887fcf451d242a90aa724240c95121033f115408a390a9c28d03253e849d3a4fd27559ff191fa0d29d0a7b090a8183c94e2214234aa28afd3a8874297c12f073a9c5a2a9)
(k 7 11 0x2bc868478cb25598519f50223ca3146814a851878c960ef90812560f0312f4b9ee1493e6629783acce224e7115f0768a742634944851c9c51a0e5f8690338ad4515a20ff4b9c45792ed1838713dc1a689a28813ed244492a38c1d46a9))
(br 81
(k 7 10 0x3c4839573f22a20e7108f9f9f6324553520f3f988409f5314d4a8871b0a633f92af444d424a85552b2d4c60e41d1528227e3bb554550c9cf192be49f9e21432513a4c67e3bd24f193818ca994c1c409e250c95ef0d)
(k 6 9 0x10b4352e69a844a869889cc52ea16884e93f78a5c8c9a2f754bf449c93a4ad350849deea18691559b54464fd508715a87b24a715482cd0a54a6c2a30d94a32284acaa64a2ccd198a5def07)))))))
(br 127
(br 106
(br 134
(br 147
(k 7 12 0x1f2a30a32a83e98d4258d8c4c440955465a821d2abb5886750d44166722ec6498e6209b23431c774495546c927c3193ebba48c727cc90d219c6d3e98c53672112c9988c9a49554ec109f609624cc9327d4213eb12869215a5dcc52ad3)
(k 7 10 0x5894335046a8d8e5d8a197ca1a9c5dc4d1617d1369cc46096250a624c65613ec12c434d3ea126a4d8c12c57664c8e9248c5d923459a7314a88b0a1aae8745cc62733053ad502508a130450d451a18c1554e7314e938c897a66a144c33d4258a55a70f))
(br 124
(k 6 11 0x950d30a322e73939a7499680fb2769a7c3054645b262a87a8438a4e4d62aad22645da6176d312a5dc2e5a12e930c62752a4b4552762ea312abb34e4f31)
(br 140
(k 7 11 0x25d0f1a68710f14727a6931318a32ec5d99f0f09313131a8e9b274acac2b4b10d23e9b49aa86f18784bad4b12b4939e24c65a955d84c52a1a47d40c9c98bc5461acbb33c5192e8112e98a7c5d8bb9899e9569c5c116630e6955394613663262a34e8389314a9cd2312e48d2abb03da1d3ed35888908aa2ca318d4e7d21c22ce229e1f350d243a555ac7)
(k 6 10 0xa11498385dc2cc71a71798a5422c26b4d3150899a1d5a34c0f6a18fa9f69d242eda7318b84f94328d92632ec14338cc51669ab58f15))))
(br 131
(br 93
(br 153
(k 7 11 0x48d0b4a95ac70a99483c8aa60a7c31aa41524c962871f6930b8ab440c69f26d0b4c96a54887588a92c4609626513685a8450982588a8a7cb154887182631825f859f6922c4509635113e5891a5954d85cc52b0d)
(k 7 10 0x12d08d31cac4f89f31c9c31e16142852349586793a544a9f286a64c60be7d29652d6393a553ea3117a5a5609586be4d11f2689829f09586cae4e930a9438c1132d128af93196312af904aa935142b4486b053e2649f152569314c98c1c4852553e7363898a92a10712669298a565b23))
(br 81
(br 79
(k 6 9 0x9d2c685aa4fb4905e9f6624a51556896c5ca5a86c78c9c423e498c7191551e6630ba590b2a30d9988691f7c9a47d21a7c9564e95)
(k 7 12 0xc716af90ca0c7278296a2628d8ac347c93314d3dc9caacb656950fa4ccf149d2abd17a099555f25ecc5193887130440a84638f9508a186a64bda49173e424e714ecac78896d3662bd1495565a8aa652a751f2184f11c52a254713c57aad0f921a434cac7102bdaa90a0a186c9e0a2a4bd08d57898a3582c78a8389528c9044ecc420951276629b10d46515409274566255095c9e62789a52ac9))
(br 73
(k 6 7 0xc11d4ad10d60a7c454e24544ac36168b0a12b4c627cd12b51a1d4456969f2b4e297042cc242d1978a555aaf)
(k 7 11 0x7ca56c929a3890a60a7c10abd95a5c4a9f229cf92f592af256434ea5e8851c4224e242af4c14f829e472726230687150e24accd92c7094a771554a322649cc6442c538e34b98c56a615a4553ec7a184ab1e462aa9589f48e9268c15290ad6389fa480be389f53ea907d4fc2da3151520e65fd0e2a8fa9f26891a1631a7cbe16a56cc4a115ab14ac36668b))))
(br 96
(br 134
(br 83
(k 6 8 0x1434c4691f4429125d9462bca3499546493e2157663891d0e2a4ed294ac5a90b2f50e1e28c28cc63258e4fd0e4e9b)
(k 7 11 0x4ed2912618e8d518bb69c844992f69c3c4b8973185599d163b846d1d3e2ac9f63ccc51885208559dcc716a42a7e662acbb24c3ea8d33270a36493e5d81568d2a8fb2715649d9224693a2e8d5dd14ca146c927c39aecab977312ae28c87aacbb32954879767d8a88d42c558fb0f1422ad369f1a6938a3a7d363eaed0b4915721697458c93b8c92ee4224298937578a92f4a61f13))
(br 104
(k 6 10 0x1768992726cd387ca4b29391a69f04f95673468ab89aee8b2124e21493cacbb90c146995e1329b0135336d4da7d0a09b34d3249a84fb15)
(k 7 10 0x14510b21e657ccb45d90b4293f2111a34c9b235f226c39d0d3e21ef93ec54389a62d52b14ec911a24cb13eaee4224f2145d3e1564f90b648fb2113e42c1c5475750d923ec558f311291a693cc62e053cc4b31563913146c718f0b0d225e99a7ce289b4c8a96a4556222e9f3494e89cc64211346a4e578933ec55f2ad)))
(br 86
(br 156
(br 74
(k 7 11 0x2ba34aa20c84f105534e2a155f2b115538845be50d208484b18a9f28b1f2bb2aa1c3e499908f978abc2ec64a467ca8c67b4e4248d62690f18ca1649c789631912e63c2d3a2ec869277ca2e9357834c850d069318b15dc5da731)
(k 7 13 0x1f2bb31caf1157c91990a2c6389f2bc6990b4c235318a84c6b28d2c47d10b99a1e4212e8a91569c5c8c8738acd445d165188b4b8b5455a7214f95d4d4214654593a69c8411a8cc8516485a715639212332333c3d93f1554843d17551164e994aa95446858a2eab157c9c4638bb28ec64e887d0ca32424d62a41232f14581ecaa46a2cc72a55ea7))
(br 151
(k 6 11 0x1352f61e2f5e31907529e630d12e2170d14719a6857a2cbb0c90ae692bd2a53a8e6213e5ea8c99a2c4caec4aabe4649c2d6b6132674aa241a52a9769c849092115e18c572bce73587898ad64ef9)
(k 7 12 0xc63b86721d173189c348cc3c8c93129e1a7cc9c8c895989f2f10e61558e254712349a9e4551f5460c64f8faa3b18413c48992a38a1b3312a38b1c48d4e2f4f9389f4639297ca1d161e29522e711f5a644c5491aa71e298a555f15)))
(br 81
(br 156
(k 7 12 0x4848b9156385390b6393e9d2d6420e23a8ca9d2d5f33122a0fb232253a1214d4d29f5a83ec8d1554c644c992264fa11b152742362a2748d22662c9a48bb11ac953c348a9f2989234c51521a5454d55e62aabe47caacce454f95d847cd2671f2551f2d324622662262f17ca753e4648c9ec8ca4234c8c909162c7212ac54208d22abe44da3285aa24ecc59295)
(k 6 8 0x3e4a693193c347c92798af52b12a2a4868674abe532bb0909e25f3e84b8bd93c64e21f3472969992169a5c9aa424c61a435f3274aa7c48e1a78877105aba54a7908869f2770f94aa7e4ec9))
(k 7 10 0x1f26710d87a5caf21a3255e4342bda2751056889786a7c86b26664345a8f19aa24434d2970d2a18974990d4d626f987a2c24e9386a260c70d21e86a26d14b8a4a54d11054aa6268c84516430d91821d2a9348c4353587c4df2bb10f5e9a2254d113f319082543ed253f2744c4d5a20c25499c3095218d76874ac3df2d3))))))
(br 87
(br 86
(br 73
(k 7 10 0x32c34f12167ecc41961642e434511246a9c4be1e48d0d7b8652ecf18bc4c4863285832c2c3de1721a28f73f4348c27f98878c5c90a6af70bb3c62e7b9fe26b3097bf50b43d279288ba4e7d1273d8de9907b4ca9caa49da6bd0ca448d2194890e669889292b30d3083799489107a98b39485ace61a8b9a48b83dcfeb3948b586986621543a8df3108b9fd666106f98a25e295)
(br 67
(k 7 10 0x12f8698f3328a5165e154a92367673121494a7a2c8c97a2e45d2f94a1a13f3dc5d2f42de31321a789164aaeca28a913b789fa85a64988a9a2a864a4444661a63cc485bc52a55ca2a5286cbc7e92578c5e26b3)
(br 61
(k 7 11 0x10d0f745ca44c64ac711e63c2c868b33e50da68b324aa2aa6532f1075981fa9c859532563cec10d3c4ab2512e7b8973c62f1345845e268f3c55221645da72510b7b8f18bc4d661a72129c599a64c5278593191c958e9927e8b832d14c7918a723c5390d3c5614c626992a897a2e1f47578c4d5224f2f25e8bc4c25e5e262978bc95a6bd)
(k 6 11 0xc72cc23c7759a641ee8f59946bd18e18f3124b4591a263c48b5d9a620f0b59846916a3116448feb310731d670b6488b22478a544c54545c8d7a6f))))
(br 100
(br 146
(k 7 11 0x3c53126c18e559092f45de226d0b988b31fa85b1d82890a3a28ee5993654a84204a950851a042ad46c744a744853608f909fb591274d9fb451154dcc512bd0b31770b37854acd0e2f485a2e5e9669908bc9d0241d66c149831d325517a5992363a6c31e162ce5e91aa4f67d)
(br 96
(k 6 8 0xc720a49d1328a63c2c45c7563c566289129599f2a12161ec931263d8c785a64aa12f2fa262ec6544e2f4524631d0785837a8c938bc551b0d)
(k 7 14 0x90966a11273c57a59cc444c5dd147722c6d2cd422465994f459081ee8b1378845967451e33598c348590b45d1a23490c8d31132b39793b263230c77ba4f0b11a53c5ca28abc853144ca7869e32f449210ea46d152750a8c509394548aa9d0b2536d86905456323e41335521715a494f0d0a385b1e4e16629d0b63d542ccc745d0b4cc5663070b18c87d1520733a8cb4959d1542fd)))
(br 93
(k 7 11 0x34422e93a555622e7d0f943883a4e16558a1ac658d438ac3498d4e2e9558a3c25e8b892c5d0ea92ccfa45c495024591741d670b2ad421667cc5c42d2316249c5e1a55c9c97a0e21ab18bcc52a5148597c97c4c8595642cb32f9174be267508797a4e1268f1fc878ba0e9568a6493a2e3448b8de7d859624351a059903258b89945e1a7d0ead14988b90b93b4444e2e2631750a3556c1)
(br 135
(k 7 14 0x216c72cd1e1527c9a23e65263b4c9da16b34ca1c8b81fd1654c34d12f4889cc18f0b4cacc88b4e7617a54d293c459c35332f899ec4d513a99e245cb30fabd8c9172ccbd9285e9633b2a62f64a8f0f18b8fe4da6489a4e46893a2f153eb061a41c17b1983d4c78acc8ac5c8a9279491522f278687578a652a9322644d320e69588831cb1a1c5d137e850d1b1518e8bc9d82ab)
(br 51
(k 6 9 0xb30d1519a64450d59cbc4a9454c566515a224a68d143f60f3163c8c0de9face0e0ee4a9a2a334e4e4c4494fa3292b0724a4ac7d8f0b1278689d68898c2c3e6631f12328e16216a37cc9d2aab)
(k 7 10 0xcb151f245cf697d15a299182305562cc1f616c722e4fe1624cb397c3448df21ed07858a2ace5ed14c97c0a934e2f5322ef924298c2d3208f5998e498c755c2d83251a693a62689562ad4625e7c8f185b4478cc53295))))))
(br 137
(br 62
(br 86
(br 106
(k 5 7 0x8a9643c5171716667c0c458cf40d33888f724e55456630d27e87917818a322e2a27478a8e4ef9)
(br 134
(k 7 10 0x7b22e9321622d0e28c7ba2e8b3d885bdc3c64f17499334a4819ee8acc59f4319e1ef29aa898c2d1733e8b11131b295f49cd34a6aa28e81c441ee7e69bc68b2f09331859ac47ba4e9333cfe1926f1f234a1c789ec50b3d5228aaaab2a8c9c4593352d66f78584792f0b1164eac425cf697b3da725)
(br 124
(k 5 8 0x2524bde35522e07f8bd7e062a5e293c943c529a19293c64b15)
(k 7 12 0xa2bf41ee8af108f3c4b2091a5f11a2bf44c68a92bc62eb319e21c94a2a9309d88a2a94b3cb3032624b9820f72342c42d26469623d87b78c5d1645d1110b34cf18bc95672127e23d66115858f6f14c8495a69d23d9ea922e7b9521ee4e698a325c7922e43d0397a2cf79488ac9469cc46992185aa6512aa42e8b1110a8aac51e554584d34b9664be6345455e2bd))))
(br 100
(k 7 11 0x16703262285313c61abb11622d662cccf5492f42c54c5ccf5d825e6754acc59c0c858a96782acbc9799d0b59aed332507b97745909034866249c42d767ba4f45868a72664361e81a6c5dc2c42e1a8bc9e4ac124a1264bd17258188f3c44ec8ccf5488c88baa64a8f3c566fd1ee7c84ea860640d3640c81c5c86bdc4c62eb11f28b9e2a7459175d92f2174709fcbd761fb2f45a1c3f57681c5d66d5)
(br 93
(k 7 11 0x22e9910511f1758855d672f125354da59c5d326f07ea4a86acd1e40c92c5c494fd8ba164a44da170d97acd3222e4c65eb3092c0d0d97a2eb16aa1c28c869ab0b9393125cc116260c34d127e2c4d530499ab92eb3978235467ea8492ac428d57a288593e4ac18ba4c4bc6999d321672f0932361ac150846bf43b90f2f28e8ba3d52cf)
(k 7 11 0x1aa78c95f2d31e27e932a91aa67a2a2644cc44c17bacc454f17c91586a2e5e84561b0b22a78be4bd0777c9668bb54de3c478c3478af449df2868f18bb54f6a31325e8a919d6607cb4cb34ccbcfd2067c90d3e51622c4bd427f34d66d54390d3544b97a16629c7a2cceb258193f3061a304d57ccbd261a30d151869039484dd46a7251258690d53b04a0bf4498f95389d59b559f0f))))
(br 77
(k 7 12 0x345faf754c4c5237ba2c4b9326a956678991a6a13562a4d4989430d13186c45eeb3043a2c26662355f23e4c149c0c4c9262c49920699898d250dabb550eb39799ebb0a340e3e55c0f6674d460c356733045b54f94c50f039783e4c197c0e4ec925a554b59485999c8b868265672f05519ea651d66ab2a6cf92819ea659aac5e96668b3dfa24c18e1a68b3c14786a14f75986781aad830f)
(br 86
(br 69
(k 7 12 0x4ca5cbb111a2bf42c3257c9aa94a8a98c0c4967e26292cfcf649531262f9a1bc49490d9283c5f3439dc3c3e5e21e33fa287ca06f19883e607292667ca06d5b68a2a5c81a1ef94ecbc9792f9484cbe53a4fc7ed5d56494fd4bde31f)
(k 7 10 0x2068512755df27f25c97a065a838bc52e1e2953fcfc24f311fc557ca74398fe3e606ab21a11a797c99e071338f12abe49727ecf4a87c99c691f27127ecf54aec40e5e24697a5c918f63565e7f9f9174bca8c3c979fc7ea4a48eae4355197aecaa25f331412535197c0ca0a764968e5055197c3c858b52a6c255a1a42de21fcbb6acfcceb3))
(br 93
(k 7 11 0x434f14aaa45990d4aac4429625a867a3d2b110d1588d154897a2ef14abf421646cbe1a22e819f298cbc97a2298c348ba5e98bc52a3f44a94532cbda299042e1a935886d0dab316222e630d4c8cf0c234ce2b30329a72f59ac4559171169f88cac5a72f5999f6d08cacd626913f4bd575991758cc52ad5)
(br 100
(k 6 9 0xb30a14c606789033c61a8b11959927264ab4e95245c94549661564ea8606156789c4a2a8516fd0fd465663e450c0d3a435470fd599f278a072f45d16d5)
(k 7 12 0x34cab9f8b399c4422d56fd04cd66d350b542aa95346520f4672cc549e28b8683f92e2a51669a644cacc9f9561529959d1c69b3e4a33c9f97a4d51568aac689259f849cfe5ef17e850c644c92a50cd4948cf92c0c6794f69c3407b350fe33d3b565a64150be5ab0f))))))
(br 152
(br 74
(br 106
(k 6 12 0x86a64599d40f151c2d325589d3a8ab2c9632b27c78a5a91a1a1e296c1d2785886c9c45a5b0758aec3391685a1a3c50a18f0b41d3ac9)
(br 131
(k 7 11 0x25622d7b3349c5d93e13e91d8d5164c0c4fbdc3284399cbb0f27ba7d6a27cbb5882aaeca31e5930d13e4ac9f2ed3225c8599c8b27d7a10b4caeca31465dd8c4be4b5164bc44990a3387128cea28d929d1275459217a4c8f6c98589999c792f53ec7)
(k 7 11 0x868c785c9c7895642d8f1f3dc49ca742de286cbc308e29292f42d3211592af4ea5d89398f0b21a78cbd92a318e40d3a96863a7def111762674749cf7398673dcae216671d53a33c54e332f24f0b7888fc0cf7558ab0d3a3a469f07551a4e7bc2d8efd)))
(br 83
(k 7 10 0x7b18e99206ab0c74c9074bd7a558ab2d455b046aac4225fa3f50abd2ccac3e4c74caec839165e9271aaab638bd28c9930606c90c1428bd1aab517a2f50b253881b58ebd1565ea1448d8e7b9a6d54484298ebd2c46992563a6431cf734d3258b54fa9f)
(br 146
(br 100
(k 6 10 0x10308781c7d4718242d122f4e2c717a206854f86093aab07d1947199c2d8f270891f465216a89c5662647b27d8e0aa3c9827d2761a275f22757b07)
(br 93
(k 6 10 0x13348d667cc1ce228e183494360eb331cfa991210f30d3eac427e0690a1a24e83a7d0a18c67acc3e50d939493e50d83a7ceaa1)
(k 7 12 0x4eaac1ef0b599562ccf9435aa991165998e2cc651473dd07599c53a18c99a2a42deeb35088922a9394648d8e715e9d443438a158221a6a9f56228e83a2c4b515a3b4c1a62146d19c61b1c7c9687b69d1d12c75e881c1c85c9c2072342d0af724e4d43e8ea42c35ee69d1d429f)))
(br 56
(br 182
(k 7 11 0x28e93a0e9d21667a2c21c971ab478f843c0e5e40d493e60e28eab33ca3c2deeb31393de1655b1ca3a5e41eca324e65aaf440e5e6388ab4cc7a385ebf48cb546ab064e44460c2dee2c4b53e445af60e9f)
(br 164
(k 7 11 0x979fb1f23ea38d50ea4fbf58e27c7eb1e4e1fab3132c727def0b1aa4e4fd8f89f93c546a96a18f0b8a84b5aaa2c7d2318e31e17151291f2d5918c78adfd5532891b54274ea2ccb16ad549d99e31e1628ebb31c8b4fc54fb07)
(k 7 11 0x4b8b33e5215d89f2f51169a072f17a354c14548a9aabb34d3e1ab191aa51c2d8e3052f81c9c8884e95678acc55932c71e263a7e16f71aa498e62d45db5485c5465598c927d8e0fe4e8da9322a9f8188b274c75e95519493b55f307)))
(br 182
(k 7 14 0x2746aa3427e0e939039789f2ce8e8525622c2649d2c4bd8599f2b8385e89ca8d8f0b9384e956c71768b2ce8e1768b1624cace5e650429fa6aa7e4e4ac7e9aa9f7b91913f030854593e3564e81c365ea102ca34aa18e993a92710b33c9f86d1c4e54786cbd0ad1)
(k 7 11 0xf731cd5858fd3562a83a24d10fd18ed585863c1cfd8a875455a35512f50863c9cf785a2a22cbd40cc7839944bd320c722cca9928e85838852d483a8f1560842e0f153dc649762348910aa14fc9dab0d))))))
(br 146
(br 79
(k 6 11 0x40cc718e789aad306142d8e51da67b2161aa1aa7d34d43495068f1520631e17070d52a90b9689312a7340cf216250c550d69be429290a06ab2bea3c350ac1)
(k 7 10 0x9d49be450b54ea154792742a8f24ebe47cb05933b0bd13a60c361e3550d5d8633c460a4c86aec838d57c8f930526c981cbc648c94e8c98685dbe5aa24c5ea8c4e9525ed1490aa22ed26285470d051b05f24ab5656544c11325e8c1648c93da8d8f0b18e2f49d1d4c944921434254a133cacc78a8c72066713ac97c8f91921b4c9afc0ca3838a149d64b1d82ab))
(br 74
(k 6 10 0x3c50d1323a97631d234bd92a3038c0e5240c81cbc81a7d0b7890b27d8e25e85bc47b932b186c1c559621d4ab1234fb1da22930b78bf41e32983858cb61627cab48c409632b8c836ac61ad5)
(br 83
(k 6 9 0xc1484f10fd5e93e2ac9f638c76ac645896a9c90a325464bc979212c692651e2894c89f324b16a83198e7b1121b4852ca4ca48b244aac2ad0a44a7d830d)
(br 56
(k 6 12 0x10743c41d3e818d57c8d510b41df28188ab54fd216c110b48c7326c1d3f451033e49fa289f8a9aa7da4a8441d7a3553e2ac9f3558f19082c0c9f9788cc8c4f963157e89f2ad82d1)
(br 164
(br 38
(k 7 11 0xc90c78590b4a50d97a649c88aa8427e8a8a96b0d4c8c927d0b071a2978d185bf417658992638698e5148555839c54858a18aa1439a1ab54fb04318b5285f22ae06324858c955b058e21ab121ac11827b8ce1ec4291ac13992f69a853ed5)
(k 7 12 0x429326a8851564f9545598e4fd158224258a64d50632ee1631d56c132c341924fbc50a519214c8f17e8f16a831d564fc3582890c1355f241cc13561a20e6abe656304fd3560641cc13f41d6dad54fa84455fa45582d1))
(k 6 8 0x839aa60904429fa6a885609651921a12b86b55f2356060f986b5486b053ea1042c55fa1565527451d2f4fa1582d1))))))))))))))
(br 103
(br 92
(br 126
(br 104
(br 74
(k 7 14 0x11146d1f0c310f96a2a9ca327b488c725c8f4191112e63c65e64e454cc7aac655b3b08f3cc6392e9f6189f13532ab4f34988a8611a632ad4d8671948da2e21e328d5d888c8c27e5a0f69f9ac5c99c64349864fc55074f11719cbb137399374b97735a89518c82ae1e6725ebb12e5dbce93130f320c9f3d9534ed115689bc6eb20f34bc7d4708d56cde262228d89d81d565e27c672b5ef31)
(br 130
(k 6 10 0x9727c910912ed5e454969338aa0c30c6b266831eece45a5d3e7d1e627cbb8ba262669f85faad3e328d)
(k 7 10 0xad889e44fa3688a2ef72631312e1ecad223594389313a56a1c8ca22979791112fa7c65ee0ce91226bb11b7ba5e89cc41ed3a25de62769356c468a650ad639594c65e11b598789312659cbe2e2b48d8f34b85519d765261e8d073558734e95e2a255a35763ccad08f0f4b996273513e1f4f65684d93ead3c8a3cc62715)))
(br 129
(br 86
(k 5 7 0x5451117a25d2a50d07439274b2aa4469e9888da1d772f222095a3a0e6313)
(br 131
(k 5 7 0xca4ede3250e2489494965e4aca445478a950e4ace44f852d650e29525978916687930d2b31)
(k 7 13 0xa2c153a8309d82a5c3c55228e8bc153e8d14e26b134b916234599752225d76040cd53146a0a1224699d9aab11a27689a048d41867174c348a9c4d51189a0a9db09942cd225d8a51113da750645444d3a8311a4baec4388725c8d9791182a7ca62949d07b4ea5c59a445466a98aeccb4f20a4162e879e23c64a11782d849792af19c9398882297a4aa44a3a0c46eb288a7e6289)))
(br 99
(br 102
(k 6 8 0x10323092d453940d4c256228ca726912a8790f419e67b13b48d354d891a6d02465e20715da6e628d)
(br 130
(k 6 9 0x46c41d3f1f13708d4fc7d3623f493060e0f332a747d10726ce28d09f2f88313f233cd1681b0d146193e27c8d2742fa041ed2a4ec44c141813f3f41c8c88cdde74f)
(k 7 11 0x8fa0e9b2b441d3e569cc838ad3da0c8da1ec31318da32f30ca26ca938846c544e994f62234313541bcd5a2b48d11b1ecad4d99427e22a5aca1c13e599ec91a3e41e776740820cf3a79ec4652d455069f08faaa32c3888b6aaa69234599ec3ccf617667b3d3c2ce3e96d65e22b488a3683d66629511a8793e11b4348d36599252629511a654183890f0f12a8323283a7d86f7)))
(br 139
(br 137
(k 5 7 0xa5a5c92a329115192ab45466a0a647d865a92a32bb)
(k 7 14 0x5241069f4e5164b848d8d3957832a05764b5397bd848296320b39579055dc1c7bab44192643c87a4cb397846abca5a0c8ca44a4a330f222ad4a949495ef3b1ee09527ec7053dd5e04aca5eead095578917bce52609f2460a25e8127d2aaf3dd661cc932cc889394b535788d54d6a2955dd3ca79ee12a932cd5e0f644acc78a4e1e232ab0cab34882352a40abd76cd))
(br 94
(br 75
(k 6 10 0x137186478f73f2a66184dcccf74707b4da444494f8ca7c9791122497c6696277199990522265222899fbcc3d9114493f08f53123138c9370f2263c8c21152220e22ad)
(k 7 11 0x30c3ca7d5313578a4a6699c0895999c21d66739d95d52426cb329ce751898b329c9b66c3c246a79f8b326d22232670caa77992f2261e20c8ca0e794fa2c4fd5327c44902b32a6833388924448952870f19789acbe1e9fa9c3361f073d84ac441bc79a9a455aaf13f11933d4d264593610594a33534893e24d5af7))
(br 89
(k 7 11 0x4bc8327c899e21574a99a6740abc9b88ca268197aec0cec312a7b9da5f0f2328992f87bdc8f8f18a8af12f32aee2633432a1ca713f378d92d1448992a4399466bc61f351192aca79952a254ab122656687995c82a7c45b566e12f87c4c45c14578654591248b354e2223f916d515e8307b57916334c3489950e19c710ce8315d25ecd33995ef3f)
(k 7 11 0x585311e4f12b20ad2bd0e8d1e66212b5978c6d0f2e222a9fa368db0c142b6e233443d1b13b091b43ca7a55e246cad1aa415231925a2451a30cf73341ee8e56923138cd841b5aa3544e8da19cf34a94cadaa9551874f2ab138cc4429f15ac9199794f4abc67ea9)))))))
(br 140
(br 106
(br 102
(k 6 8 0x43d429523622cea2569fa4e1ea9276439079989599e361529313f33a22951523fa861e10741a5576b3)
(br 137
(k 6 10 0x14f1b10ebb10e53c3c56861a1c498f6a7879773f0f38d87f04499ec2a0aa40a933d9d0e2a54f358789aa7e875dacd17)
(k 7 11 0x7f1393ccf599a1e8b04ad3f544a6c3878831e73b3d6669725a798a7cb502bb08b46ca19873f549352373f5989722e9f3c8bb22c598b311dea7fc3c4c66a83c6c20d1620d2e4c5772d4ad2c1533b13e54b0c398a14ecfeb38794f8d899ce4f320e598f353c3c53cc413e879989f2cca787bd5161e6499870f1523ccf545937334b8b306559cb51b4c5772f)))
(br 86
(br 123
(k 6 10 0x5ac348b956185264ad36951514db1c47a868383491c8d498959d536d12664ce561cd5645cc708d59666a9b450616522297d54cad125ebd49d3c4d8c24a943091a1a0d8ef524a4fc9b5497a595a313)
(br 137
(k 6 10 0x4be665061e29e3650497a4a9711238a9c43aee7e8baa429e1e21d175790f4552ebd21e28f67b28a1c3d1b9a88746e2ad1)
(k 7 12 0x13f2bca0a444fd0ed1139688f3a0824cc3417ac3c4e8d12450e22297136c79d89b245eb3318e115a68e2835e8bb12e53d3e8326da208d94682282939faa4bd28679b1c595359990750e2ad14383f94343aec8b84eb460e930439a46f548c741e8649a6c639e683868c1d2641ca78617fb1e868ba0d2b4b1525e9a24f90d2f4d19d9ea17a932569b0c24abd61e2bc9589b86d3e372f)))
(br 121
(br 99
(k 6 8 0x1168d1064588b3dc549c9eb0f07ba787b7accc4e849468f53c8b3274a94a89a9ea793893b3fd2510f4ebd46895e8da54bb4b03dccd1ba7829d3945c6dff05)
(k 7 13 0xbb25e41c5ecbd5f4b0e24597620b5752d5f1508fa5d074f88715f4f5493b20eaf25d7a09fa7aec9da5da3332727a89729c8b2cc68bfcf50d14589f3c9c4539664d5fe7a976962ab53166f59789d0ba38af42766ad110e2bb2f4eca3cd4ceb389c3c9a92ba78ff8289aace26226a955d0e4c47fcac24aa989cd54f1b))
(br 71
(br 123
(k 6 9 0x2ac254a995a4c55a722d4ea2ad22b320e8309ca95a20694193e48c452b3127e8b85f26e56f5092ace825e92313)
(k 7 10 0x44c5e92ac31668293966a2c244b320e8366b1c31ca08d2b366a5e45e26bb20a669135d8bd334954b905638bb20a4a8bd66a5c92a0ac78889cc1454d8ecd83ccc439392ec34586f19889cc1c498bd618a94e56667186c712b54a725dbfe0a09333aa449936bd051e9f5333976b30f646b1d9a167472ee271b))
(k 7 13 0x2d47910f25eaa09fa1d5259d556b2f023cfd17878c32cf334b8b359d8e9525f3118e21cea2a421d17a5a7d6a46c13e4726e66971864cd0659b1d2a21cc72733382d3c548b54c54f5985999ca7266979590f8b9050919996641a558ecd1479fa2f1310599886c6e8e09aaf46c4aa0ac70834ab467254d0d878d11e487cbc26d7a43cbb5998ecd2663fe730513359a7298bdce307)))))
(br 84
(br 86
(k 7 11 0x2347b89ac6e27511a20a268a1ca19e621ca78dc4e831511309b1ee2651a889513f40ca2871538da1e2ee5da1ca79f92f13a0c945464a245aa455131e64aa266fa0845c97899ec4948a176916aa1ca21c56a10e7b94e1275f35a44237139a8694ab451b291ee2367bb54afaa93f15e63a5513a088992b4122a4aabd2e0a2aa30d99a4d6b11)
(br 106
(br 123
(k 6 8 0x8ba1f6d2452b22641e068b93b95c9496aaa92836d04a6157250a75581a2f1104dce6224a53b53c37cac3aa6ea30d)
(br 102
(k 5 7 0x3cd02206736126ea793741081a86c241ea215487a366da0c949fa062d499a5e5711)
(k 7 11 0x9dc3c4bc0c19e9f1b11bb6887a0ea192a1a27e95ad6225d1151130f9a892c3c14ec315075b092d2375549513119f91113f46e9e83c55258190f2231b2232f86a1c2832521e8ba0f2d4890d0b33392f2b10f86c1d420de4bd044aeab2d88a5421e1e23d762066722e504ce43aee9e27e818a787d0440d23114481b64a86c6d3713)))
(br 121
(br 146
(k 6 10 0x10f4fe275127f1118688c1418f534fd2b8d8cd1131387d042828926e1e9710e66a264da5683a8499a7ea5a5ef1)
(k 7 11 0x46c41d6a4a8d1aa8959ac3c51e6a3442d4f646cd61f13292345418f818e43d3edb4114f63ce63705292a093f9c8f13880fa3a94e7e1d66b590a12d48d9a88725e7f13040a5d6a508814688725cc7a0b36c3150cd2560e12357a1c8da243368214de221c895ad867e097a0a5505688c72d4970c7a7c1422b6d4bb365711))
(br 131
(k 7 12 0x334f7105254f7499661ef412d44aa36726725e910c7829ee9f10e515259788d82aec99a065a846c54b543888c559a4b515095d65e30d4e48796b114a84fd0446e525d048db667114e60a414953c44a9392859b51929ec4552578866c544399a525ee336a32550848ca5494e49c9eec32860a27c43c552922b4922a3de536d4356a71)
(br 71
(k 7 10 0x5443dda3412a22a32b346525d2a24147bad45a9ef55949c45287ba9495ad65244ccd8ad84689154350e4365e7b88b4360a10248c559b3919a8989127d122ecc73dd364bd05142cd28234a76f795c94a792f689052072f12e5ab36564ac4dcbc1760a4a8aa7b4886916b2f5d85acbd053dd3f11)
(k 6 8 0x95335130b58692faad3c5a92a66cac12e953365686a6c334958b96b4320626c97b455e1370512ad1999e36d))))))
(br 77
(br 106
(k 6 11 0x79236098c6c7aa632d4ac1d764cd2e13ccd7bcac83a364451321c96a57075dacc2264a91346911544f2bb25e97998790f2bb2632f44e364ac4f93b459cc970c146ce5ef0d)
(br 86
(k 7 11 0x4441e60e8d8a895d7615987d452e4c5ef2b07946cfe4d55e11a3cc35ee9f1ee10741a54915790f2bcf74baf44be1a2543a9e6224363612b294342347986cd61e1e43c92e43d2c43a37138a90f444468eb0d7bb444450f11b15a190f4543c944445154190e21f113cd0e9622220c8d1961e8a88d8da54346224361e4d50d8d9e6b221f29494aec44a189f3c87346c35eec7)
(br 96
(k 6 10 0x43d4a8a9eb074148294af711313ef709f22e730546c343ca0a414ae2952e20a8d13e95a95eed121e4ae2213ea52b296a728d8283ca9487a0a86a35eec7)
(br 71
(k 7 12 0x5b60f050bd83b344951166a5c4b492a233382a5e8991a66aec4f8bb868bd434cd8389f4350f1b0f24459a24a2da869e6233319a46c6e0ac713e5465614b2949466c16368989f889254e44ad39979d45ea7e1af7)
(br 61
(k 7 10 0x86866cce5679a5c19abd4360eaf04fcd62a2f64a2f4194f14acac4ad294bcf30d83897346230f14e0a6cc52b2b4360f1b25a468ca7890d4a478cb4713c93382925668a7ab295334668ea3353aacdb44b4f11952a1ccf13c8418f32b66d0e22c7)
(k 6 9 0x1ea791e23c93146bdc495ee828752b34966acc41516495eebd0f5495ee20492d4c8d6695982b1c458f231d1b828bd234309d5ef0d22a2f482b4666344459664fcd61e116bd21e36f3))))))
(br 154
(br 106
(k 7 12 0x834b848bd577170cd4b8ab2cc9f2b5771509f43a1a4357621c97c352f331424592a25ef54f8810caa15987aa2c53a044bdea9f4688744c4969697d44e30f1414c5122cc4a99a6729e5656c6c2aca166855943133368e0f25a89146a7c3d61e3d46722c8d1fe8ea12b50e03d9fd42b32ac97a7e2e12b1f15a38a4a8aa2f4b4bd2f03)
(br 86
(k 6 10 0x10f2831509f8d850d1ac727e2a1a30f1771b4552b590d179a4a8ba36282d11e68dcc62b4b068c35264c446b45772f2a246e62a083ca5d7a2369312a49aec970e64b91b5da35a313)
(k 7 13 0x89ccc25e5e58d398f87b4bc82a7e2f0313a27d4210e9f46866a9c7514e599569120678846c0e0a9f448c74dd2f03a93a5a906c2619ff0514e3398e12a6731d1acd95861cbc399770568c6c8fa2610545a9cc70f14e93e5094e678d8408bb27d43618a868c3d13063d84d18dc14a0a72b0c551a22a87a7c8ab1c46d0f44e5e43c4bc153e9314e46cbb22d4210f15237054fd64e2f3)))
(br 70
(br 168
(k 7 11 0x2542ee2ef5839821065dc5dab2d1317b8ad3ccb52548192ad58784ab1c4ab4415af731e8b038d8f328aad18256c0e262d43dd823455b453d422c7340e5e13f491b5ee4ab562f291a295a7246c9ca549587194bde0e1c43de8ad15685abdd82252f712a7b9bdab0d)
(br 161
(k 7 12 0x2560e6898f2d13340c83a0613ec168c6e8246c8387f95e8160c5e73051ee15af78989531c83b46360c1354ad7bd162e15b451073468b1b0a15d95b1381ca441e0a2b52a334958b887131669394388708b53b34e3071493889f43b54ad296c1818ad15a953358f151063dc6aa2e564c5295d8d15683c60f490f7ae9ab314e4b21297bc1c7b9a2ad3058f0d)
(k 7 13 0x68c6d1e31c89c0c1771b4fb45821fec11024ac6e73050d1979054bd820f52b50e7bc0daa43c5148e4ac0e0e41495176c70652b6ab0321e30516d18dca43ccc18288b23cad4a8ad047d2ba4b34ce43b5433b049ca530781827ce3071398299a478e2f3304ad63c5440c98c6c43d1594a62718387ba368acc55a4bd4922b316084a52f81d247b917316a8ad29caf11e5690560b1e730d)))
(br 63
(br 168
(br 106
(k 6 7 0x1eb0f12a3dd4b4f850a54cd59c5caaac25246d2aa7aa5652204950f7b1a864b03252284ad7b850bdcdf0d)
(k 7 12 0x752544e96a3a92a5314f43d2a254ce166953a9942ec92acd421e4a5ad53e13e5340c819a23c90f40d2a9310e66887a07294aaccf707066c1e0644e36156577b91b24a7ac0c92a22cd1eb13166558d2f72c9032071311181b345a8eaf7b089d63a3c8ba1e554b58d87ac5c7ab465e1ead1898a125c9f7bb04888b28688713ef763820d3a5a863112452a1d4514ca4aca5a2ad))
(br 99
(k 5 7 0x19b1130cbb2b44f97614b11619e44a9414e9861eead0f5494757bb053e83)
(br 165
(k 6 8 0x10710749c0c1ee0e27c41c1c20d264fbdd8222a931e47ba0d5ad112f355762569c95a7b4bd2629268a0c94d3d3f17)
(br 176
(k 6 11 0x3dc4e60a1498aa73054f84e60a7b88eb517665285031713a4a51523c7b355420913dc44ad35556414f74fc0c30d3a568a52b452c15562b52d25b0512960a2256bdd06d1)
(k 7 12 0xf741cad818f73044de26ad68d04194d18da1e509565790f284af8395a7b0ab8687bc952981b54498f66184e9568b13124d5a3d9aa958b8ab2847b8a1839ea8b1e21ecd550a561a354872b46a887a73074e95a930e27a95a6aaae062ac61a7432956ad689254a53945424a837bd8c20def312068dd3d3e59)))))
(br 99
(k 4 6 0xcd45a744c4f69499aa71113d4f29f)
(br 79
(k 7 11 0x20622d0ea12061ea83a2d1b4350eb510f21a2eaaac365288c0e5e1a25a9556ac4494a6315a59e4439a221d0799845e968b1ce3622ef52734f81c143989d828a2c442b68a7aca5313c92b21b07252f55093121c8b30d6af7)
(k 7 10 0x3987b97a9d0caad33a4c43d7a1ec8113abd24e06a71a219d05334d581aac4790e0cd33a850210ead68aec7b8668f72fa4c6aa1d4233556244f3585032f466841c969679a2440e5e2931540cff828d566cac19b158190586c1d4e8b))))))))))
(br 86
(br 137
(br 89
(br 123
(k 7 10 0x4653126a1dc529fe531b0fa4393a136ab294fe4d498bf6a6570ce21b474786999c69a3e22151a3c352154e366908cd4e5254c286528cd1e6a2a29f929a5cd4a5c5c435363f9a654d1e4a12298cd5fa4a4214b5998b594d4426e62752324d9524fd4769c96227b)
(br 67
(k 7 11 0x2ec7f0fd3cd2f5d8398ff2f81839cbe1f5112f5d87f25e6aaa4fd819354bd0d0a9508a9a0b561e6708caed1e1fd114be1a232bb22250aa43296a509fdab3f12f3f9529babc4889b4287e994b55d85a942488a1a08f6671424f54854c445aa83214345950a54a2af9032a84fe39889244a11f27331cd66e4346a850ca5f255525a0903142f9b6aa494a4a1a61b511513887f28a6750923350919ac668f1b)
(br 139
(k 5 7 0x8f07b54abc494d23db4c2455224a97d44fe4947b4bcd569c0c3453d88a32fd)
(k 7 11 0xa0c3d3f0aba0bf49fc449fb545d92957bcc87a0643d034e9ab2f04ccbcf3a890f40d3a6989b24448a66361327d2e9330a99284e9ec7397c3c3f9530312911e94c4488b5606d311e1bc7b508d34c919528991427b26aab48c6ccf470a0c54fe1fca8a369b1a29abf57626c97a367f578fd26aa0c6c3fb552f6992f21ef307d24532559271b1a657974ef37))))
(br 94
(br 105
(k 6 9 0x1355047b3ba2eaf1ee06986d0c86c6c7b3ba6c7ba3c2b9253489ba426926e57b58694789fa2f2524b213da5e97)
(br 77
(k 6 11 0x7c84293ea6a71dc0ca858691b071a8a42a71dce70f07d20c9e4384bce265304184cb1b3baec22a7d538992543292f869ff670ca97a37373babc8783293c30922955783293d829716532890d94eef7)
(k 7 10 0x972bc0c19bbf52e24439bf55e83122455195787325cc624473388a087c9c5928712e910f6489123aabd52931264790e1dc1947c9e6861e65e8738857cc40ef539ba2e7310f1b1228f7e8870d27ca3d52bb)))
(br 104
(k 7 13 0xfd1faaf12252aac3dcfe7e9452951a932427b87725c46bde8a25cf752850d1b3bd062a9b0454183e9fca1a0c2349e9b9b89abf62e3f486cbc9fbcd2e2522361a9bd0c1961b2f27ef34383287943926252a2994734351a55d0c4a50d87cbc43caef30e22ac9321a8d9bc6ceebb)
(br 84
(k 7 11 0x2372103e63679c851149a1c6984e9dca711ad35794346c81cbca090f3dd1b909a4a1a5e10636f90f745ca635abd260e70f03dc84eed30eeaf4db2447890abc3e9228f8b849ccc4dd1aaf3b9211e68d91f411478dbe49f8918db544fe3290873355228d2a2889433cd1b90ad50ebb)
(br 74
(k 7 13 0x46c438f757a5e3e6373110e57842d45598d8a725de72115e8cc444d9a613a42a1c3191a7334c1dda69b9089b0e626d0a81d44e2c923650d2f26f1b9889b8884dc449112e44488a5f51151328f246c6cee717c8f51dc9711e869aa236368781843ce277087a19e7672a62a2acbd53146a82889418d87126c3ba35e73790951232fd14a579a634e4a88c862ebb)
(br 59
(k 7 12 0x484871063f48d498a555b042752655b248d91e559294d5aabb0559267321cbb38893236ab2bc49aecfe2a331324af10e2855ebb07d2bec242b051a25ea3c6c3dbdca8c3c87b244be6687a36bb4d826e868da3450d4f4d9294d51145d5e7b69c348192e43d1b559351fd2657857ccd0f0e692a2b1b4d8870d5a18938da44499fc45e862be5e8da34a1a5e8da6d76f9)
(k 5 8 0x13346e6e8ba4ca19158d93581a9c970a73992e9b)))))))
(br 122
(br 144
(br 99
(br 161
(k 7 10 0x26cd30d31128387d04a0a765583990e891c49d9a5071914a2548f27ce614a4fb4c7b5788ca1e81a0cbb4390d26b0f4d9e412a734783c8e2735583c9cd7627ebb4391943c99cdd360f63ca6d5e45c9b11730abc4daec57a1d068d)
(k 7 13 0x3ca6cd30612244a9a41852a419d5a620c81bdc3d906af05d8bb3495e43a0ebe6715e4789b21e732beb2276732bcced3468a0830abc69a9834a0cb314ad39d99c13a83a08d39d8a720ea6518cce41fc9b0c244b4e820c3412829daa65145e33251a61e45134c41a361e4ec9dc3e32f3))
(br 89
(k 5 7 0x5a925509fc4392a7ba6c1a53a3dd060d2b52ac869852b19086a56ae4bdeed3)
(k 7 10 0x40caf0d31912a53cbc43d3ef30e621c9b9cc4abdd2643d561069f06149a555f431fe0e6a70539ce5eaf4a87ba6f433cc39cbd3ed30e64d8579fcd307986a6cee1cc2aec6578e67f1423ca6c1e682d34fb047fa2e4350f08da1cdc348e657c5cee11a8ccfcaf28219d1ad349447a1a8787922a8d21f419b8b5234790f2732be2f431197f8d39bbcd2abb)))
(br 123
(k 7 10 0x81c950f0950c741d0e621641c6a2959484bd92469ccaf9ac5c20c4da56622766920e18e794192a9ba894314341d462e34c419444192a611264d9a634c9b41a845a8ab10a9c87b99a6d8e7194c34418a10e6714f8612452a23c30a54584a19ac956611a9507b4db4c438f6830919ace42ee919ac958f19)
(br 74
(k 7 10 0x2a28a9fc31c63d662ad31365a90309b63c551a8c846c5519698b31038fa1e1368d11ad38a8d3166af2869b1e634cafa1d2e32c7a09848c8bb31e2a8183248d63c55036990d12e5d8b3d1d8f1926a1ce4a26c738cc3c2ad9303a89c447cd3818558d363c961e50e2a43c3e687153c8ab45c8b9a655acc1ee860f6d33cc6995743b3b1e3291)
(k 6 11 0x50e3243e6ac71155d8a1c5536f918e43c50dfe63c55f286859c0c879438abe40911c66b25879438a9438cb1e968721a24ab33e4509830d878a714ed32ce072f))))
(br 127
(br 144
(br 121
(k 6 11 0x7f25caf08d1e61e98aec4bb4c49c642bc974d8972be32095579dc8ca5da6bd1823f9354652e4dc9fa1d76d119225c8d8aa8729d6a68a32a91769a95225da608d1ed5e439542a52a6929632c7)
(br 141
(k 6 11 0x11a7331c4790ebb34c439561dc874988713334eb2c74d9c42ac932ec5da3c5a9365da1c879deae4d4d38b854a469b0a94db4d8e952462bd2612a4f5527cd4ce6a7)
(k 7 11 0x9310f24d33b6a6c24c975e8692949b63b4c0d220982938789521c693052e29c9524c4a9a283578469c4c1232a091ad10ce57aa41a67e46430a355e955d8609cc21e7ebb2b29b08212b5f12b1934a0d8e4dc1dc8f9b8e2a911e2d4ce2bcee4b84c51abb11aaf8ba54254d25288311a95579594db1da739)))
(br 74
(k 7 10 0x454a68a6a958f191418791baa9557ca2a083639776746c1a679b1e830f8ca44868c745c750b59c9760e293a5be6362873f2bc2ac9b63c6c45cc738b4c326a620cf350cd363d2e2b311358d879c3c558ca0d238aed1b1b94857d0cf30afa5aeb1b8c841c3dd0d06c72365060ebb0ab20d8e465075dd9e2ad1)
(k 7 12 0x4ac345e7291a31911e31ce243d4f1b0a126a7cd04429e6d1878d18d850c7320cf387c6498a32bd106a08838cb44389154dd3650d06f9a59e48a8918c85dc55199f97a26b0f048cd50715175454d53890f4fd07196390f1e719143348f7156890f4ccd58690f12620d3799a87150e229d3649c6df287)))
(br 87
(br 162
(br 144
(k 7 10 0x4941d4a232841b44f29b12528aa49b8511964ad31251a646b1e3e24cb348c9d925b5b4c9d8418e6c74693f439bc541e4a1cee6e2ae8da873727ea7918bb26c3cb4c5d9a725152a797c34598b3929434188331d1a16649cdca7143255493950cc7161888c7a187f234938da5f370648f2892358ea709f2259250c95a717)
(k 7 11 0x31cbd222d11159a828923154458e455a22231b86a1c4a6368b8bd2a47e9a654c5c34891328f2c70833cb462241c53c6e1b3d117345fa3444d952a78888baa64a29e1b2f2ba4197a68a4a8d841bf5258b8fd15d41b1c1233a9e4691947b41b46224bc83097994a14dc961af7))
(br 152
(br 74
(br 99
(k 6 9 0x871fc8c9bc3a8348ea733ca6c7e9154387ea2b413a83a9e4614f9151e6aea2b192728abf4d28306fa0919455173493ed3041cc2734d845686798f783985068d)
(k 7 11 0x69c5c3c91a4d6971524a889434be2e4862a651354fdfa45dee52e2b29121346323dcd38ba749f9ee83935a18611fc8d49830c65664d9174bda64bd191e48d5dc343f4ca1fd6a46873195364dd176991934c21d22650feb55981a4ee651f279235771b))
(k 7 11 0x1355dc6c63c544551b5e9a25751563bf4888c78c9353e6362cc4dce6bd1434d66ed1106c78ad2c8b8c7418f92f44d5fac753cf45997a68917059aee6b370935e9f2a78dcbc5398e2d497c961a31c928939b9fc8d98e8d286979398d864c953a63b4e2e04fc95a69aa87370ea21d1ac78ac843f5661fab32689f31ca5942b3929174d4b322e4660ed126a928f268c34aaa6a92b1d06f7))
(br 99
(k 7 9 0x24629c26643250a1c851a9539a6c324489950e5043f9952ab30a78892a11a731fc7b90b4c3dd214e8751a53608ad0cab214694112130a348a8aa50cf390955464c250da2694a89522e8ccd5251432868d43c552283)
(k 7 11 0x8bcdc4864a9d24a53c347e8e6454398f32169933485154fc32921399ef53948f74548ac861abd09b9b8874dcf745c8cc1d06d12228aa4234e2e54d3f484d19493a25e468d2acc861a9524a13b2545c92aae1cc7f97cde421cc549fb371530d438654351913a3f9193f4e654c4494a1a8c98432a452ab3))))
(br 82
(br 157
(k 7 10 0x50ca1936f703ca5c4aa5e7ba4dfa4d89b26e7b92a971ee8f69af4255fa0657ea32953f89169acc8aa42114a0a55fa484798c84a84aa364273a18398fe951414abf5661cd2130411e236872139bdc5392a50e42794d8234572ca42a72224dbdc4d93121e8ca452139a55a6c7)
(k 7 12 0x40ca11a234d7b2f1825d9a663c844f98e5e9e40feb32ee7e2528dbf6062368aa43372432563a1c1cd19598244cb1b3f92e11a7ed8c46a333f0ee244fe439563c86146c6d762428d4645594159bf41fe36484f29b63840d8f1b4651725e8bc842427332c95a69509b22ed34f88326da246492a6c92b4d8e255253f41ce2ed346566f7))
(br 123
(k 6 12 0x46a0d250834961a9f10d41b449a9194347520ea1388654a8288ca4a5430d92acc46521435354ec753887b2334321b074181d4f69187923677434a85bcf70d4864a44424b3339c35aac7)
(br 144
(k 5 8 0x17669a372f12f8d92e4bd764bda68acdc91a6a7c8d38aa3ec7)
(k 7 13 0x99aec8ab1c5990d3e57621a9ccdd8f1b1766a93a8d91b6389bb44f920e41dfa8db1cf34b0f98f8f98383e58f074191b53cf49a87ca1b3729e372f1075d9a615127479a9c1d8e095c1d0d3291a3caecd32228682ad44a1ab27924a9d83b1e662ecc726e4958ed38a82452f52df3371f3070ca4dc959f307649fc9bb4c23446c366e11a3cbe60ebb1aa22b33acb1e3695))))))))
(br 104
(br 96
(br 126
(k 6 8 0xa3a6f4126d571313a4144bc4d56c3040d062a2060a20499328bb454fa4c4619265f0775dc4c98a0ceaaf)
(br 77
(k 7 10 0x234854544ebd43fe1e21f494b852c3d8e6b11b5d9ea8a90a792569787f9dcc7998e24188d09f2049157af463a966f05079c6d0f2bc27aee6e2ec4854a7aa2a5461b0f3b887cbcf34bc4c2f55e48490cac8313b41c4420d4390c3c87c4d4af7)
(k 7 11 0x27c48aac0fb13508c35585da8483132499f55e4847991e27d427bcdc55c4c44e2a90a1e1cc9484190a15ee83528909217fa26a11ea618bb46e26ab10623697a26bb3eabea27f0fa7f90d41482a3c47a858620a911459094382b0d5643c4bc4c3fe1e43eae4b98f2122643d1361889d0d0630c8390bdc46e8290850cdc8da425f61a2641c154a8d)))
(br 97
(br 126
(k 7 10 0x13e8513e1dc8357a440faaf97841abc48d06b37b903216269d0ea4291911a42c7c274c78f9f6920fa8d1354ea36852f9191e285237351568dc14e20fa9d11a48aae26a912e43d1b25d762344ba744bb1d525785d9dc47a629711b47eb298b1d5695)
(br 121
(k 7 12 0x1ce6f0f25c5093a284226679aa4433a761e485133f91963acc46d1e4150a242c7a19361138d99e32a50ce2749abc50e1666724282a264a9de3621d134144ea552e464a489d388879bc8438c1443d2e9563aa48c91b4291926f210f30f11b1b4a88da7c8d10a9b5089121c43a0a7d2262ea341de421de368525552bb)
(br 131
(k 6 10 0x274578c74789d38c642154231c107297ba0a8552a34206872f84360687cbc8dc149c84993e5f94bdd0a2335551505388912ed2aa9)
(k 7 10 0x1150e2790e2638bb9bc143f9474dd7663a542f53e5083b91e8d5283dd134e943355985da845d9dc5090f908bd13ea186bdc3cb1d362cca397c434f1a39dc284f19aa0a2b3354e61af711ac754a142154a43d3a18eab2bc4195ebd0c75595e9d0f742a968627495296322545da155311))))
(br 93
(br 122
(k 5 7 0xc73fa5450a348284dcdc959084c943218789693619c7746a8626f3)
(br 137
(k 6 10 0x50877548469dd371b0d27c846cde3610a9a9fc9721c9b97a642648d8b899132af40832abe6e8d89155bf421d322149ba5a7d10e3387739a355246c4ccb49126d42f3)
(k 7 10 0x4dc52d2f9b8ea8aa6488a2a4de36850c73ca544a897bf490a5e9b08ba5f213a84d9e48726f2f3ed142adfa4da5532af0c72f8e23e4399368d214a3a2e8f4a846a84a09052551aa98387f4649b095414fa8d12a8ca0a26c46a1c6990aa5e6ff)))
(br 94
(k 6 10 0x4893ab309520cff45a1e7b92e9b0973dd1e25c8da147b88345a6536a522220c8a93e2561e994d96741c7b12e2062a255e2910971e483a2a7c9b9e212e7b89c3dfaaf)
(k 7 10 0x20a712549b0a53fd32255faab08cc450644552274957e84abf44aaac1e2793a89f4aa6d32af10e638a17b87bdb4a90837ba77195289d2a43dd3afd152195fa9957841c1c4861ef37a8819ef110a1429354c93513652a161e0ca9948c6c338f6a0897a649aa761efd12f1a50a2e8a1a38852a4ce2944d4ca9124294a14a910a548ce9d87bce26b3)))))
(br 80
(br 96
(br 105
(k 7 10 0x3fc52c845291522b21619ea9f12244c1e53f31528b53dc52c846aa63151ef256192525e4ec85eb0321e909fe4f5258991312589c545d89d61937217abe424c9f97889a5ebb3e88d4d9214bc53c3cbb25e7ba7d870d)
(br 77
(k 6 9 0x43d073dc4c51a528ab105454af3710af74fc843dd0622d9222a7d3d61e2bcf74f89f1f41de8a45490a5e89996628d5dc343d61e43d1525f0d3c87acdc9790846d0f869de26f9)
(k 7 10 0x9313e8b2ec7d0bb8b898bd606495f2911ee3e50d10b215db0c21a4f9f2bb7a92127d4a4850d0bb299e641a7d5e1763e95f0d27ea27f113488bb40c5d8f7988d548a7d8641482a2b4311598c84f90775da0a44e2b0d579053dd17252a48f798c0c0ef0327cd67bc854a8d)))
(br 106
(br 97
(br 105
(k 6 9 0x19c9513e4bc0c4f83d50b0f7c87ac3c9786a9c81889a1e877c88c9e44568aaca62873dd3eb50f644d0243c9fbcd0e13e4950e5dac89f4ae8a43c3bc4c43d132ec9522a9)
(br 123
(k 5 7 0x43c9194844c3c89cfe4aa913e2a64b032528d8715a89f085acc3d530d)
(k 7 11 0x4acac54cfd0d19b15256868a79a887334e246820c4c92a1a9ea1c8cb35531b1664aa1a4352e2ae5399c2554e979a84899a3e5eb350954b99b193890d468358f666a9c9ea327ca1a9fa1c9727a2da92cbc29d0b3d27f13208a0c659a6754c3c244ee438b33392e318ab21c9f2749146866c1c46d3e87a1c4aa5c4965e4950e89895a1f256699d5303)))
(br 89
(k 7 12 0x1fc8b0879fc52cf343cfe958c9154650f10f3fa55a6a504d529a390f030be4950f0f3f94b4350308529d2a24a7f2150f0f69bd4819198d83b925439d44662a81a363e94a676987f085699f4a510a2c26754937584f52cf193f8318f67f16120aa49e9417aa15a6878784dcd47a9528cc3de7130fe0770e2a78ccfc54c0c8c8a9819198d99e560cf1b798671c47aa4a7f2a42d4a9339133fc661ecd)
(k 5 8 0x10d10d3e454a4e1e79c4c22e3227da6a520624d522a632cd)))
(br 121
(br 89
(k 7 12 0x3d51520e4da3249519548a9909134a62a13b8cc1de2af2264bd1341e524866e335e2bb13a949e252843abc4399d860ba5aca45a8586a7153e94a81276261fc9b275ea03d5133533a6e8106790a744d4f692bc59b0f0a93388723295989252a49bc8428f1920a6210e5d48cd62610e6710e3b9c43894792a6c3baa59b1b)
(br 84
(k 7 11 0xeebb3fcb0845977492e8274f71392abc1f62a12a82cb515485fe43c43c55e210f46e276121e3c4ff699358d974718c8d34fc4fd3a0ef3f8dc4d5992b0c1feaf828c32bc8f3fe2a04ec3cee8384e9de7e7b12e4fc81578878db0e4acd)
(k 7 11 0x837fb34295fe3fc2360b377a92f3fc1760b3766aec529197f8716687150d191375db4deab519a25b1922ad36184b9a6f533425c7752846bfcf51dd9abb081265760eebb4683baeda6af2325789ba36775d8a7176772b29769b0e429521e9f91522b216990724247bd576102f55784de42bb2bc789eb0f14f1b23678a3e8a8f587b4d869f)))
(br 131
(br 93
(k 7 12 0x1664be1a46d257ca6c3e53646abc0af4aa362e45c5448d4ac0c32be65245cf912b034783e4be57a544f91b5186bd49691a5488292a8d8b933869f2ff04ac0d1a46c3ca369b2a50a0f30f0f2a8c0c5652b1b38b0c61931468a8a05662362e1318aa3606cd)
(k 7 13 0xf9544873fbd4a5206cd21e27d252653626d06af087a152a9295e0817bc959a21a850f74caa34919a33636435ee3dd323dcf12647ba14cda8c944950d7b83de9325669c536040d464acd54843cf6cd8cacc869f2414cd5495e2cc8a95992aa4f9033aa4afac9eb0d87887a14a94644961e2d4e227d0f5491b4a48da7c1675994c3d0b0d7b886d444aa8a8a84a52b42a2b590cf458686713b5192aa606c3))
(br 141
(br 76
(k 6 8 0x10f13698851ef134dacc294ff3f9a6b51a63361e12569d2d1533592af2265794a669132942991a69abccd26caebb)
(br 66
(br 97
(k 7 11 0x8d08729e8e21c4f552a78796c869034884d95943acd210b3acc361e1529e94c9b1365b4fbdc598ee28f0d3e4a3a7a95cd4e24f50d27d1a43ca2d1d2b21e113133de8e95c94208415587d245e33d5499c338ee4950f4387716d4ed309b4f88f27a9f339252425653186cdc44e4a86d1ceebb)
(k 7 12 0x44c38b349b19a69ad43dd3627a1a67b3e94b0f3241fd56911598790d4387b4850d7ba6e261ee3b8ce4398c7ba6a90a6d9ab32424d84d5033e50da39de2624669c5dfe48433a2e3b98c1de428d26d9abb))
(k 6 9 0x4aa2691116cd04fc64d35286324d9ab52262270d27d362064095c9b2568ba064da359abb0b53366a468b5334e216a1d4f24acac51d6a9f245a61a69f19c4d52a1c68e13f354850d9b9dd76c3)))
(k 7 10 0xf544e1e7f34c868d387abc2267ac3d362072125664a1f2969acc6993609b1968b0d5789593721669033e44dc3626bb08b66827c8b7ba6c529ea89b4d66324435923361e9b22e64a1ed3578cd226579236689f7a9fc1fd5ed319a89a6d7622c8c8ab99e061229527c81a95a6c312f28f134d86997469a7dea19c9b0ba26e9f434ead36191722e5d66aed1f25))))))
(br 89
(br 122
(br 106
(k 6 8 0xbb066a061e9d25a4eaa27f25a86a269b10f3085dcfc8b0870fe9540cb54a2266694489a053b191021030f2650e10f43d049912f40a762608731e826107344e5a1cc9d8ca052ad3)
(br 121
(k 6 7 0xc790a740c69d13ac787cd45d89d87a6c909219788f5d85a97419d5e9508993e429d8784ac3d8f19)
(k 7 9 0x2051932431c9cbde324844f90e6169a949c8ba465357ba7440c66bde6a18ecd3dd362ec1ed9ac72722ad9af78c8979ef190f9a39ef1369a4443e5e7b93113b21242204a9c861e4b49189cbda69913a4883287bca592912529290f5a88519b25328de814a8991ee3e6da19a9da8c94264ca21f5164a553707)))
(br 102
(br 140
(br 106
(k 7 10 0x4cd1b43caa8d244a941073121e41c7b41bc5124cd1b26b0f38a742372b13b0f38aa48d87b276b6a2e5687839cc43493f43d3d7646c31d1b33ce50f37838a2c33b1c3d8e70f55821e4ee7e67789a49f843cfcce839850695)
(br 71
(k 7 12 0xa9ce4c98b94f3b4cc26a91107a9b24e61862569f5327ea3c4ccf1b09321d4154c694aaec368ca4489114f8db24f62948da22952233b3486720c9161b1c194be25648993052d5353892b4d506156a995c3a90664859489ec54d8e694a8a54d47ea2264a566228ea0c94fd44626f7)
(k 7 10 0x7d48c14b51e229e674ae3629f3f63a545492520d3a20d2224434a22f14a81ec694abc4548649ec6f4ab1c9ca1e27669aaa74e3070559927154878ce431e8278c3cc944852bc43dca72771738aad222ec639bc3aaac2729da6371a991b31e826721e489ed2afd)))
(br 74
(br 126
(k 6 10 0x1866f2ac46e62d5063a373779a1e5594f22507411411ecd58791b79889247074190f26d56f127a3c444d064a3543f9ee8193f54cce912826a91b97aec0cf1bab88b46e6e63bce6265)
(k 7 13 0x44cd52562445a9c4789667b110a4a04d596a22244c90ca64a064b070f19587319c44a147896a4f531649c6360818a8818799d37089a089e99d925ac6c87b1cf1798494c240d052d22e87bc5ab351079293d889116a8d5559115a883c9592a90f3328a88f98dc1d921e721445252ac31c7ca1e36c942883c3d1b3dc8386588b1cf63c52d44c0ca71989e31b2565dc45aa9b))
(br 68
(k 7 10 0x46c89a143ce42829c441cf3324e22431b47c94d50a0b564aa910a9e8f132464a3e4a078d1d3792c6c31cf12764b0f79840d0fa090f78c95ab351e2204c9244326363de2646c671ee1f412823d94af19289c9e66aa944595e8daf662fd)
(k 7 10 0x113429aa324e29b3f4262a8af446d5164cac27503494d8811515050248b2552116399ee9b17a414f13266a912422f487d2479a1f214d887a4cb1c1487a2ef121e43de2d59aa74408d228895aae0a24c8da0f5164aa4e325))))
(br 137
(br 140
(k 7 11 0x147147698955d8a8d1dee34c2a67ef72ee221ee4fc54cd68e9107d5493f4d4f748b24a9aee368f0b394e919f9ee13a5491b33d044ecbe1e45d7615e8108f3eaa49786723e82a9a2e9164bf40b5274a92466b478d8b50952466b1b0ce388714392a254912d4a92ea042449e54a761ef302962ad346e8e51de6071b0a82a90a9538a943cd61e13f43a94309024191769a5576d5)
(br 68
(k 7 13 0x10f26e43c6cf70a0c3c918d891889aa495e6a9091928266b30f10ac90a9928c942a46360a792c6c909230f798acc3dab3509d0a94d5033e52264a3e4a0639b8f953b250f24a245f3478d8830a940cf9478a9274f69188852a0c496830f6ab4c64812285294d587cf48789121d0fb394b4fdef25a0a2254c9bd0452d034e9ab553ce62fd)
(br 74
(k 7 12 0x2a31b35511222411aa195fa79d247e9e63f5062a491558216823dc6cfd282d569890a631b444f35a8485525047b69c6cf36487991b6491b5d9c48da447f1312465e4c5aad308191e9122ebb52bf4cb3d08da145d992990575dbcc34d76d59b88d9aa64aec8d9aad34391109132c6dee9b)
(br 134
(k 6 9 0x6a87147ad4648b51f4c947aa443e3688a742d4889927d54a647b82a4858da5e998788da146aaa454e36995d88da65929b)
(k 7 10 0x9141454922c91322453a651524c8c948cf48790f274d31f31ba38a9438657ba6c3f8c954899245a60c248b4c7e9a6c90fe245a665b08fd1322f4f948b4c46c8f6988f64aa67a4bd0f1f254693471a67ca1ca391ef74d84ebf45293a0c997af448be532d3236354fd3ce9246df27ba6e627d)))))
(br 97
(br 74
(k 7 12 0x7b54b1c839aa3f4b30f18e8391e6a9d4578fd25683a92a913a54c658ef30fe18f077e8f731c63b5632832063f5ee15311106fd2822a65a8cb558eab18e1fcc741cfd354ea3dcfd419113f4d50e3598788cb1caf7988523d226513e4662243ca9839592bde6b5)
(k 7 12 0x4c4918ca74b50a909b9289abcd258ca74b53888ca7479aa5132112513a54c34fe274912a54e1c49183854a9e06464a91e6892455e10d1f488a0f4538a741fce23e936a92458f051223f55e21487b54f35489f2a56a8721e989359289b2d49d21e9caa61a10d42a6c4496aa94662213a710ca8513a274e3192a60e14a549f426b314e9c5faf7))
(br 152
(br 77
(k 7 11 0x274850651aa8b4c87f5288daf486b4cc942a1c2fa4a1d4e2484852654af71074e8639ee9d3d865428f327c41ccabb4c9153cc4c90a264859b98f1b18ea8812753389fc911f2858dc1d9226e83c6cc70858daec8cb4daa95)
(k 7 14 0x3dc8da7288a5431d2af31121fc789ccbb1852ad51123552f32819606671074bcd59c9e68b26e839fc4bccabb0673ccbba98bb6ab1d2a57463a55eefd047cfe224fd218d82ccfd496a9194865e44490c95ee4e52525e992824fa5efd1763c4618ca2ed54ab4c798a74449092152d2f4abce3209f888fa27cbb4aa65a62942eccb2f3dc3c478a4432cbcce4ca55faaf))
(br 87
(k 7 10 0xf32642328979864c94b597974889fa222d33f507928a53cc489ee322661a87073408654888114983d05e21e2d32d4839a63296a78c3d323f5192747ea3329282418ca8cb1c878a99a6324660ef179a5414e41c45a62a488a95fa324698d332552873dc445a6245413c5fa8992834e229d0ea64aa44da661b45)
(k 7 10 0xfd1037e9414bcd569c946391e34d3f6ac64639aa504a0c44929e6f11aaab548f110383d04888398cf0fa0cf43cc6778d25fa31c9f9534be1e63bf49998e8f07f3095231c8b78b5632464991194888c99e8278bf4106738c919a091978b55a695)))))))
(br 83
(br 122
(br 96
(k 6 10 0x2bc868798f34e93c799e6430f21e3ca0a27d0f90b1c2635330e0640e264b61e8a882cac87cbe1a3cc89a1f2d0f34bd02b518e329033692f408c73ca9642d3)
(k 7 14 0x10304ec85e62740671c53f214ebcc2329d40b561e41e06c302771987c85e6b51364c88b79abc19ac310a38a6e0e10f61a541c49187b35aa26f2145490c3c9d94b4861f1979b1c0e29f4e93243c8acac4e93923c3c96140974ac9c56b2126e2552187b1de62051312f4ec3daad3))
(br 140
(br 137
(k 6 8 0x799929505ac6caf798712d48dbf461b561e46d92a91fa46d923fcaf2a61ed5f1b7984ea367e9ec46c9d799c61ebd)
(br 127
(k 7 12 0x6699c39b2464926bd30c32464a727163c1c0ce715a854ce652d172112ec32bd2a20a25d2ac32424392134ad5522549ea96256424915e5448b8d92187974618e61a5164848b879c57a485052544e92a7b20a4a8c34889590974276421531b8288db0d2a7163bcc2a59a25466aa586073619e69508788319e7e7161b358ed5)
(br 152
(k 7 10 0x1210cebd242c718e31c970f345895639c57a9b0d52f4954e87e9e6bd2552e29495699352942447952cf435696954858ec30bd324f608b8daf4c779abc5a95e324c32bd2a3f46187164c6d7a23c8391a71192419ec224f62451e38b0c19d8641b558ecd)
(k 7 12 0x47af46ab1c6984461ebd222b51fac93d80f6454ba81a9af44a94a2953b2112a254a590b1de6af10f242f32452a21e22aa5d4de6af14b799fa975e95352c7ecfc1cd2b0f34c4ad3f879a6d55492d14a54c3c1e4f66a9e74b21e4e47352d111c5e623d2295095295e72163b0c839564790f6a88330c3dc4438c1c19d2a30ce2fd10f38b558ecd))))
(br 134
(br 97
(k 7 12 0xaf25c81a1e43e3643d1b4da1463a063c5a61c4f1113a888d26e429892f78a1636256d326e2283a7420a71a8a4221de24ac25705699e2858884392b0346c10af1acc3e0e43daaa918e20ac71133e86b44d0b0f4d8654148989f97a0a851052ea25a6c1)
(k 6 11 0x30422d82c934c64a7a90b1c51e0612126d0b1b2d421536c18784c9371b0f943cd34db0593131826384db061eff0c95490f0551e2654db253222487939649f582af))
(br 74
(br 152
(k 7 12 0x78c6c910c38dbccd50cd40c64a2d7a19b1b41d6a3cc46d4335556cd6383284f31d07334f31b619c4839e66aa340328f30748c0d86236f35e89f3ccc363bf4192bd22e36579071fa3347383a37232364f922c363a6c7996a10b1b3f4f335586d3)
(br 146
(k 7 10 0x79abcc912e2bc97798a924593131111c52e55871328339c4af788ab48889a0e710e30350447c84f164b3438871328d325d0510a88994b218e4b90569c85e64f88f1fa9734c2e8d347cb48da0689c1420673479aa3899522c3)
(br 158
(br 97
(k 6 10 0xa9639ec90902850ca71054b1c978891b90871484194389e677118796488a7c1e49729642f303f59b1b34d0a206fd34d1e1a68dc1488b34e243c63cb41bd8f1b34daa91)
(k 7 9 0x7eb1c879110c787c85e6af0af25de63cd6a242f32431b64c4c639aa43c0ab3526e1f21798b526c8ba6a2d4c9909cc1c442a6d7af10f15a992a98dbfc54a423f5e2388f14844d957112c91111a88c8443d26222c7559c4ce4884cc8592cd))
(k 6 10 0x90bcc90a9420efd87a2a388af1e4d329642c3064b1e0e2bc1c62a90b1c96a430f79bfc30dfa6492109b90c3c90abde7130fd78a42cd))))
(br 68
(br 152
(k 7 12 0xc717a21525908d5215f23e51b1b1211865abe44f992bd8d95e46d213358e3348d81d0c324f39083259b2581864a2c89c944e96a64be42d45564b36373523640cf988a2e45e4246c64be626d30a53358e44c9f3cd7afd)
(k 7 12 0x1fa832447eb2490bcc206d33f6223cca590cec41df22bcc72065494ad388945296421531b17a54d160ac3054c6e0a90bfc34d9246d0f5e90f548911fb0f81911355f3131f24ac9ac3cc9909facd0fd48434cba43d155e2a42a63681c148197a3cc69b5552876184e90f34daaa904cb4e06c12062bd1b79890c6e1ebd1f22748d9cd7a2447e9a69d81b26260f64d586c710f32642bd242a09416aaa59b25))
(br 146
(br 56
(k 7 9 0x31c63af440c64be58240c1cd370f5ec4c7c90f1950542878c8481c4d054e820cca9d28643cca3ce0a855e9511e6879444dd0763c149fa0683bc552c30a9618d50da991aa91192a92429a9524d522c36388195563a0d0f026e375154b257acd)
(k 7 11 0x30c326266689d30440a45870319ac70af0c18999b0f0c13359295c6d7a2271b7c9051494cb358e9b192415497999a26cc989833a0431d0a2ea44245fa79a5cf161aa431d5e40c7ca7491122789e6a96187cb0c264c97cc4d82d3))
(k 6 10 0xc127c69a260cd4893efd13a60b4d87030529643f60e8dd2cf2454fd66b1c42889a75aaf90793c4c9a2a2a13260cb48999b151f266c6d36bd)))))))
(k 7 12 0x4842160e6ab1c879ee6388cb1daaab10d04ec956d99929a1b1e0e4347cb3532af12179852a143c8c74a9c60e26e7f91721434f927c869f3074c90d4b5aabb20a2ae1e43d057b832a1e3ca0aa503ca966e14b057ba7e4212f0f1aaf72bc27d32bb8684bc3caf2edf21ec8790f276424ac58d3342c3dee82aac4e60a414794f8f70f32187a958ec1)))))))
(br 99
(br 92
(br 97
(br 81
(br 58
(k 7 10 0x7fa242f91e0f19aa24c605f23d77073c5254d9e447c4f17cc617ce212d9cc7cb089d17c679cbfd366522a48d1546d5246d0d454c19393927f154943fd3f9c9832b22af5858912545f12b4fd0d85a3e0e6f)
(br 79
(k 6 9 0x1221e6a5408d13c507092a53e9bc82840a548c9fa1c60e17c92a0e53859f65a60a5c6085ec8d43216295772747c8e222893052535882b449d254889e27ea16a50973c63283af4be79)
(k 7 11 0x22a54cfc78bfc4e86f5288121ccb3924a2551e7f81764abd2552e102494c643c7cff3286b0aa9d21a8aa0a4acafa0f3f929f45c4d1858c141d3a6512e25a7bc6429aa50b83a54de9110b95892a2a60a4435d3c46eb241e0a8f938a8a2b2726a53c6dfe0bf110bf1b0cb1508f9384497e2b0b9fbcc4792929c8f2328597e7e7f88f8387d29a889e4814a84dd351149488a541bd2e7d2054abb)))
(br 96
(k 7 10 0x4a52587a6c8da2287a9c26d4a3a8959d64a9f0892454e2944e6528f92987a35364a4859d4a18ea830ea790ea2949ca868db450794a353ef709710b3aa3d4a0de8f24e7b21a7f1252530d93a0d3a27483a5c359064360e06b93ca4359273ad05a29f0ce1e53e41a6d1b05)
(br 121
(br 130
(k 6 8 0x4a525085cae7f15119af90621c835494e4fd771b1520f647a74a2272a6c65254888c87d256728f58897295a327)
(k 7 9 0x2167fa1e972322264a4d52538a7c8889f1e2ff8c87a9ee1ea727e1d43aa2a8d4f92753d0f22a7a875accfd5246454c94879ed3a8708dd064a46d258891b8c82fcfcff16654c3cf61551b1e51e9509d4188aa354e43d3f4381c6b32522a92c9c8aa32ff22292a2b3f4b93144493c643c879acc944b91a8dc551eb1))
(br 126
(k 7 11 0x9b27c970ca872c424a6d2cc92c1d064953ef712e25d1a2cc9709e37c1d0611b074fc1452897588a7a6cb34a89b27e978293f12b41d3a131a5a0a9d4dc7d0624a9d29420d2eb11622c57a9512d276724d458a5515a789b254b287879ec41cd14a9154944e89d4b8f2346b30f12a832ed622749cac49fc4441d1a27d2ad182a3c2a49b878d1041aa62268cfe0a27426c9fa9e473908d83a7c59a4a52c3dee67)
(br 71
(k 7 11 0x8d222494f29b1158587f23636928a52350b88a548ca5a529ea2772d8a8a53d446c563602a9be1620c978c88746a54a5888275062545548cec8d8952f65a2a8f35992ac49f841d064e22a9fa343c9049fa3e8ca4e8314a2c4d12444ace62b5f8d9198888a88d9cd7c9cc645bc1e577494fe5b0b0e648838875a6a4a91b19259583ad35255d88d93b0d9cc9e0f05)
(k 7 11 0x1227f0b153d0c549e3192331f14a929154394314b19588b6a869b0d6a909748907194ac3c3d52e13a3d51a27e6f48a1ea70be87a6c3a8f11e64a235ea9f7b837a444ea0c4893946a6c9f93a2465a971274e51a2752e9f82854c44831d44b8de911063a9235911a2361e2549d41922b11259389b49e5614f279cc14f707))))))
(br 79
(br 81
(br 75
(k 6 10 0x49488d5492a2293c15190fd20e92a230b4a883a4aa93f4959fa92a0f0b3ecb44cd27919e6858e21ac83af4a8a4aad3193f23ea3a7f450bd2fa4b2753dfa790f22054ac1)
(br 65
(br 84
(k 5 8 0x12341d151112832544ab4bd20e0c22dca63617c892a9ee54441cc341155a7c467e75)
(k 7 11 0x44ad74d49492cc441d05a68f35464a813443a93ac10f248cff968ff1e296c7c969e2899a8f330494a4a793c441cea41d7b2d0f660c164e7111241c89c18414f58fc5c2ad1cf62f44a8613e93b050e68aa4e559184ec9c939f51779c644550e5e8c18298317c3c8c22a9ec43a24c18b91529f0505f8faf6464fc60c9de6fd))
(br 60
(k 7 11 0x224c110349ee25d9ac3f4838f38cd364e1847320f278587340c829a3279182469b2712593c2d765f20e4e95a1072a97d7a712e2494c1489fe504f114b19292244ff86c1cf534441525938f140e0ebd2f98c4ce16091afd164618485aee7e05f4968b238f8b897e2e1e3712ec4ce32f30957897723a795120f0b20a29632f314abb0954d6ce82c8e4e47)
(k 7 11 0x22cd2a51123da540bf594b616549d442c85abe7ea78968f695092929f64e2468598242d4a8129892c9cb3bfc2a5fe93a9449e16c135854a1639879aa4fda791b274a3a172d93a9445e4e49e16c1478752748b1272a88292792914555e8acc3496a2f3526b0b2a4ea912164442a8c3193c62e3f445d230b96a54344712a892465073cd392168ca4f25489f4be6f))))
(br 121
(br 130
(k 7 9 0xfd25c7ea944a5fac125648d1b68854c6dea3f454a0e9f3f16d88a4a85a3211999d3e2b07292a0a7246ca7c566a0833594e5dc6e32ff20e345252e8970be4b975061ea4e54d8c94d5664a913d86153a46a0d8327)
(br 88
(k 6 8 0x8b94d3a46516970fd98a3249dea176f52b25dc9e4a7923214d8c95983c9e4a24e98bf47fa3657c662a12e8ac65ea83)
(k 7 11 0x26a53a173125656ca4aa94555663111fe3c62e554ad52c648ba0e41e621c45d1599994e1b6167b2ee4f252324655a1173da744bab64a22c832b48d8a81ec8954a0c7915a8d3a84b8f27b5282167d45a5c7a8f18a95e2aaa0aa636831e6b2870f27890f53d270aa6b8c8971e4f17e8f11549d24e7985892a2b413c4579333fc4ea9b27131a693b4b2ac6457a34a7a4e49caefd418790ce47a357695)))
(br 65
(br 96
(k 5 8 0x7522e92945143aac45253a9177abdc4e868c6c91c1d1b05)
(br 86
(k 6 11 0xff44531a1a2e9525291bdc31ac43a87eaf4889e3174a89d50c456231b4391721dee8913a4a8691c56222e9583a5c3c8549d49d1179aa4a26278c9c9b3a9e6960aa794a89d1e5627b)
(k 7 12 0xa1aa73f058af6a73124a515ef230aa9b63658c550517a588757b9170fb530ff9c95293c8c4ea5e0b0724a2331f4a86358899c652782892af47513a2b2a93aa1c4eac41557a43a2e98936952330588892af448e3e2247d2768e8722ab10bd48d178f89ba3a542c4d13e92a4ec15fa7b2b27b88b8a83a9e4939ea82a74f63d495a327abdcda17a8bac436bdc1cca9a9c160e8f)))
(br 93
(k 4 6 0xb111a11a9520f0533bf411a953696241e0a8f)
(br 77
(k 7 11 0xf715a9503d8cf2583878a067b88923053e227539a067b4a8f11e2928f17e903889ec308c6414e681b054a5352307340cf13ac1cc1131444b240d2aa5569e481aa6919154144cd5348e0b07388a3bdd054783ca955a46c8dca4818c6f724e42d5339a0691c15828d)
(k 6 9 0x14520aff29c0e27eac5054b94c58a0a3f4ad4387912d3da0e970b183bc6c641c87183057f98c5888f828b14152e44488a86ad304858e30707b528a556bf4f22b4c141d1a73))))))
(br 88
(br 121
(br 140
(k 7 11 0x12245d0ea314f99a2e2364e54d4e97d5109daec164e8f2668a88f204871f48311a7b93a2eaf2665045292f337a9559d84b93a57a0ca3a2e3d4a525455a69ee4f0f12e4ed2b5048acc55a2e927454e21ec16cf68d1164e9c672ff)
(k 7 12 0x49515029e47398282be473b11e4e4af3dd3ca1cc62223c1ea5f3fd1657d0e2a8d222988af09722c871cca49edeb0f9287ac3c43cfc3d91eaf8ac2c4e60a11f4d2b51b106af8a854656a4a3c5d8bd5190547cfc3dabe4b2714f91a562c32b8a94f34425ca342c8f9fcae722b493cae4a15e9fc2c5569f1b04ad548d9fc5662fd))
(br 86
(br 127
(k 5 7 0x2730d08dc8d1625c8b21d4648d0741c6450c3f9231b4191b5188d1844a91a6f1c51715)
(br 139
(k 6 9 0x15348d1641d0624f2513a27cec9da2d466f0e64964e25c4b91ea326a7888d8aa2e766308b8a8834b88b52a1c23cf252d3a2753f5448fc95460df191e49ca0e8d24a47bc5167b)
(k 7 12 0x28c4fd0f47cf68aa0c21cfe0734590ef70f61152394f3f51a0f3b14a8a8a71224ea0ca3270fd1fa7d5191b5dd3cdf2301cca26fbb899a5c8fa1e733c6c607939a3c8a935399bc999e223e2a639d90e0fe6321d7608e4d67e6f13531a3d470b)))
(br 81
(k 7 12 0x45c2744ecec9da4f2337882a2a7d4391541c8a87d2760b397f9c42762e20a27ed18a9f50efd0929f482994de0f79f8659c9be2e22a4964e9a9bcaa1948f84fe333b4c49cc9cdf231258ca0e4d4ca495eb173190725c4ad073d53a3e9bc25cb340a6a6585a44938529be2e0651f5226f23e16127af915a7a7e7d0bea543838a1dfebb)
(br 71
(k 6 11 0x3d47ea5515122b312211937c3c9159976139829f48d1ea49d034e60a9d0c24548d4382ea74f69541c5c414e60a6a2a6f4a94a738784a9bd222541652a8b27443d3a97599770b)
(k 7 13 0x22c7f89cc1cde22e8359a748788d5d90643c832ee0e970e612a4ec2d6645c32c2c53cdefd03f5673b9f8fd8f9057fa2c970fd59c3cb224685c95392cc25d2b114894327e4151f918958bc6457827673192362e415ff0712e0fb054e89d21e974abf5067b)))))
(br 94
(br 121
(br 81
(k 6 9 0x7ecc498a9b191e23c632989174544193125cf3192bd94238be49cfd5788311caf17e7e7b13f54a3215b1529e478a75793b1993d04444ba0f65f5791f0b)
(k 7 9 0x29c8c9fa970af2763225d317ea54548fd2a55ecd09d8ca2220ea946418cbb27a0c14858e21bc6906998bf50b4a885cfc8cbfe0a2bd9a8b12e5395e23c9fc2c479549890f4fd4f78bf52a11ea911123d52af6682a55f3309d2be832724e859114e84968288a3d522a50b57cfe0a7b))
(br 81
(k 7 12 0x7ea7e8fa0c8ca4488a2a8fab447e8220c98ab441d524fc9d29cf78cd04de24e8317c418be53cfc939fa4dabd1f3dc8c4c55a1d4ad43809d7e9bd0621d5b652b8a7a32832321e3192a60e9123f2b27e8f95ead3dc5c4195a20e831e245662adb2bfc494ca4d85f23e564650722292a5d22262fd3c4ff0f6af23d5b0b)
(k 7 11 0x53a2c7fa6c4586f21c254df5341bf4465068ba168f08b7f8a58588348c465064dbfc2b8734dc2d2a48d0b7b8455e36515248d37411370b43ab447d0f7e91f1370f8888f2bd0f47d5a087c6622568ad7e9cc15a96aa50e29c54abe962331182a0e2e47c20dfa4884d906fd88c1451d36538de57b36461d488a4466c3c43cafa5ab6167b)))
(br 121
(k 7 13 0x9fa1e7fa2c42cbe4b90f539ec10b3d91a5f2327e8ad859bc08d9cbc632ff4586f21e7f9ed2e3444fc8b85bc51e95232889a224f59788f13442f91f11468a4a730f044bc62a8888ad66633f85a1c4784e5fe8b0be7fb048f4688f8592753c7ea4e85cfc9394d345398cbfcf705131938f153d317e8459bc8f3fe323f423c9c7ea4e5f09d9ae32ff3d9274fc445314e67e5f2569fa3e16a3)
(br 81
(k 7 11 0x54d04549d4ad13615b19a085dd043a9ecbe4ed3f53c4469ea90ad9fbf45d8d12555b2737c8c5d8ad3d837ce43591ead10ebbb2c5c568ad2a843902bb2b632067a6cacbb304aeab440881a086725cf7394d961237410d6a0ce552ff152438409533921dfe2a4952f91e204a93786f11549cded15683790f3f0c69cbfd770b)
(br 61
(k 7 12 0x752164dc3cad0a19fb3b0eb0b8891942da215b171d5e253c7e87585c7d0f15aff4d93110f7e95285c44f159a5426ca9888651593291a679c833bf49da17118783cc44f13455a872220c1859cc26c597ec8e5642c752227e99e7305)
(k 7 10 0x5d895599bc1764dbc51a871ee46836a350e1d43461e445399fa1c41cd1398819cc144fd179ca1e1ce56f785a3c7fa163f49cc2e0a4db044a5fe858bb26c45936ff10b39878bfe466f4a89dc8c55cde47c2c9b7b87bd950b0a1d74a34128221e479451a85c4422c8a22c9b4abc4445190ca46d0c59e2b0b45b450ead))))))))
(br 104
(br 97
(br 74
(br 121
(k 7 11 0x13114b050cda18556b266cfe162632b7ec4459d3b1770729aa593c64224a5938b293f0511223d4b0b9f9277fc845191e1bc5f14a8fa38ae1eca52a4fe1b5771b1523f50b25a4bac44392ea912ebb9f9192a494aee0e232699114652185a3d4b0f)
(br 126
(k 6 10 0x24e25b3f4561e1a47d2a4af82956831569f11b43e82336720f6cd4c5564c515579d48da1e1d4a0c160ebb)
(k 7 11 0x47d571910b9f95f1523234e2a9f10b4567ebb1023a9625344a4c236ce54a5d87123c7b1ee6f22a9f2ed464a45dc150b1b15e55843d5643d527b23d0623eab11a47a953e27c8f2b2988be2ad9b3f43d771115e4f83ca7d7611e2bc7f1920e76122579771912e5d906a913e549465da36520e329454ea13b5195e911528324e49d0b8aa5a9f13e0bf3f5192747aee0b07)))
(br 65
(k 7 12 0xab222799196690724687bf5ee1eaf311b445e6cd5587bc1d113f55e9d1e63d8889fa790f369a152e41cf3263114d43e8fd28890b347d4c5e68520e4d636f54eac43368e7b87abdc4a5ea3dcea27e0a718383ec5449d2b4b4fa1ed1b051d5fa0899099a552427510f90bd4358ff057991b3cc6b27679ac41fcbb8d9e627e0f052467e9238d9394a52327e0ef742aa411b2111b055595ec1)
(br 56
(k 7 10 0x83a5c8ca8cab082a355623546c10ca7a8f7065889e6cd5989f0aa7ac84cd55a743d52e27441dea8f20e978789f88f83a8c3ca5a975d92120f195544b52f0525a90bd5e6b121e3f47fbceb610579a449f28c1d5057e90579a5e7e10b1b4444e92efd9180fb05215464f9bc6683a90d2d82a5e0ea9)
(br 155
(k 7 11 0x2cc13ef74154a54a6c5994d4142f8ff5f4d8f71e452c153f1b12e3dd3f07059b353a0e70b46d111058d94388b354a41c8890e46d0731c3cbb58a3c25d525289714a9f3e84399aa92ad1242c8d8a9889fd6607f49d9aa5131485ea4b92149d1b52ac51ef311a2bcf210b599369123442d1e4da960a43cb32bc4da7deec1)
(br 164
(k 7 12 0x11914b152328a99cbb1461274651ecd07d2253ea35288f10547aed6225c2ec9f51a342253e8554c1c0fa9f8fa1e1b48d19a751ee850ea47d2b829f552fd13f5191e43d194b93f2cc4f83d65a82c1d1a4b9f48790f90a255204488f27d1b3f90c2c7fa4f1911e668d70f52bcc7b95e13a46c855627432a354608d28c844f90b79a8d4ac1)
(br 47
(br 182
(k 7 11 0x839e73b1073f6321523dd1b07949390a521616f390cfc14a42cec1f54a4291ac113f52bce422945291ac128e2a4b39da16530f07f1f53a176a30de3ca7d0a468519828d1ee5da8e854d9391fcbb51d1f1b1e6609153061e25c79a7c4f976afa8c3f92eb30cd4e88dbcd6234c9cc2d4a8f9f89f15246a16a30b185a3e0f2b)
(k 6 12 0x10a4491b0b11a672ec4483191a699529f4282c6be8d34d1f1b0a314a9f8589ca7d1a224852ec4692f3954c1c2a4ea5dbf411e5191b0b34e72262455130b23e44b4d3ec110b90a324fe36f3))
(k 5 7 0x8913e851762253f073f42acb32bd224fb0441e32908ff27e36f3)))))))
(br 82
(br 74
(br 86
(k 7 10 0x2369b055d54ab270f387a368bb4c1e73b2c6ff30a3442cc22a8612aa559dc4434d27799fe1944cbc61642cff1fef33b81be164698557210939552225c94a768b8d3799ccd248d0b252ff2eaa1cec69c5c698ff45bcc7f8ee42cdeab30c645195e4ecff4588593642d56ff33a2e1fe519947faae864ec3dbfd1b50da715)
(k 7 10 0x1562ad3b54c448f2164d8ff6989b2a4aa8cf0b55a644e62e4e6164fc5491a85c7c206165491b39558ab1415581ad5e194beab85ce52242c9cb4d3ea30b62a92d4b8939754e6768f69866a4e42e766f5182172d399522767fc652e7b272d3588155fe236ff8c9ec878677f90f88a344859a9393f49cde3d52787c2d56f3))
(br 155
(k 7 10 0x10e9dab5432226093156c2c82885ab50e2b4c14fa6c548870b19899a6f85acc58885b051115ab14f8850759da3d0ed309b669822455aab0ad87a224f8266b32d446162a52742e0a2ccd35888f216ab12d85acd9af3)
(br 47
(br 182
(k 7 10 0x277191219fa4f0b0d342c8d33c5c599467f8cd28d5611aa334d3f1b2162731713f0b51c1c42c47c5e7245e56216b312b4ccf6ab0f621d1f3b8793f11136559057f921157330f747b4c9c9224fa8e16c113f85921216a3415824c5394851110b1934d6227e2433f9cc2d66f3)
(k 7 10 0x1152469dc642ae7e3d5274f92111b3f33c2c558a3468ab3fe321564fa8e4e69c6c2169124e85a7d470715651a4e28e160a39cc2c9f69b0498a423fe3221e8ba7f2d27f21858b169bcc8b8873d6164650b24f174f81ee164fa8d821630b093c8c3e91246c2d3ea383860c846096327162d307fa2cd358c647a887c85199d860c852d93c2de749))
(br 164
(k 7 9 0x15f2342c7cc5c8a92791a1649cf98ba7c8ca165890b5990b1272264685a7d470721e216519090b27d46c124227e0e34c8d27cb18b89f276b18c89fc84f54ec90c9e16146c12c4669468910b9f890a328b7f858bfc859ee1e771214c52d85acc9af3)
(k 7 11 0x13ea321628d3e79b4c27d468911622d462630b4650ead18215e37c2cff9c93e1bc9727de62ac98a730b0ab489171908b7f93985b4c41cde4fa355a6b1fe3fcab28e8e2ac3795f0b11a33556ff9c88d8cd48686ab8790f799dc7993985843c2da6b3)))))
(br 85
(br 102
(br 121
(k 7 10 0x4fc4167e4fdff21444a79ff1b14f46893cb52f0f1fe4fd21151a79ff2382846d3e224d61e8307122e7f42d3a45d0b43d22b308d7f83d9bcff26a7e9394c51a5f8b82fcfe2226a486867e9ec2433f4b4e2978781b50e223312b7392fcfe1695)
(br 126
(k 6 10 0x7120c22a6720cda455231ec973a88346aa440cea47c4563e7543d360bf3f43c8785517e7f1541a6408d8fd8e7240c19e3e7313f2bd1faac8cea15e2fcfd065d91527f391ce1e95)
(k 7 10 0x20a469d48a90f7ca6c7c87f9ee0a5553f0ab4f3fe2a8305f46a2a952da418751073f10b9fa2b0f4a8b69d48787ca17373aa6c8296d8aa0c48d3f2be5f4684fcbebb11fb1a626785a5533111764fd1f0e246ce45048f8bf0b9ca449faed2a1f31b0ba9c97caf2468a8af8d85f88cfd06a3)))
(br 122
(k 6 10 0x578952a48d2fc5c8589d216958fce45985888d4a952ff8da1649ca893542d272fcb4449662548d2fc862e15238a5cb31522251a59c861ef320a49c1fe824dc853ac1)
(br 127
(k 7 13 0x5f1c482a0c2a5154da544688d438f9515154883d9f28accd2346c464f13d82c673357ca2b433891512233be47b46c0aa913d8651d4557ca2b434191b26673286f125c15491a1c552aad10b4493a26d5a5151a11b99a360ac110f43887bc5412628d4a893a1e8da56322b49d043a368a6511a43a6a7528a4c55b9a9541ec82988892aa56420a92a9068d24e8d85590a560af3)
(k 7 11 0x2f8894e8a68e25f1194fa17394aa8c44a8a43d1942d2a29a9582bcc4fcf34b91b455f2ad032a1b454554682b04878954f84ac6d3225cf9454955691523e4fc15824f46088acdd5b2109bbf51146d3e0cefd13e33a64ad8fa56629b1067e83bc153226505608993f4196721fa8393a8d3a24e9f2630b09f9389f19e62fd12741939039358392fc2d221e449cd6894fa8d2aaf))))
(br 88
(br 102
(k 7 10 0x13a4bc3c4291e0df0b0713791f1708f8b90b48e7e875187f21c8f4caec45622415157e93f0998da0e2374f4fd466f146af918990998ac1dfe8310b50c46c84fd42847c5d0f2373113f3d96645d2f217a88dd049b8977f88d2a5239fc84a8a1693cb60af3)
(br 122
(k 7 11 0x2a4549ec63419768f176a33fc17d461527b17d069f0ff418ff5d898a5a2164ea30bb28cfa23c71429e49722e2160a834fc1c11e3d9664bc5c2ccba2a29738c3e5a45c3f91a4fc6e620a99f9ec87846d462e972ce42f3)
(k 7 11 0x34c82a2e3f4a34389d3da0c34c83414fa4aa7c4f8d32ec8a9153ea0d3227c4f9054aaec4c92a4350a8a8a8a82850fa7182a0e0e05142a2a711158390e9512e21d2abb1154592ed32868391b22b0734885454fa43a0d5a25c10727b2a148da7298a542f9192a4f64b91934c699ec988d2974ac8420d0a4852a48d213ec15e6ff)))
(br 79
(br 87
(k 7 9 0xad15a246993044aab4f29b02f9bcfa568378f25f48c238489bc792fc2d2aa303d9469d448a33f4fa28cfd4a95ad3099c44fd3a8551d4f54e844c5c9d5182292343869184798b898bdcea7b568fd1273aab58283)
(br 122
(k 6 8 0x5190f25b2779a5c1067b28e361f48322487a0a977988d45c46ca4f71063a92920d0b0583aa479a2ec1)
(k 7 10 0xf74192aad0216369c97cc15181e7051e4fa5f0f34ba55761238daa43cab4c14dc9c699214550541a0e11225c8941c8435907057980be99828468f2734ac1c8292e414be25d2af35d88c8874584e62b21698f9305367124e91a368a88cbcd074b8790ea2a48ad0caa6b3da0ca1a320d2974187b1cda629ad34da555aff)))
(br 127
(k 6 11 0x8382bcc254f69b115698870554550e71458f9455361ecf922a4b84d9e4f72121d060aa7b13178c552aad15a4a8954d87b2b49569abc4d9074184b9f28a9c4454f98da0e8310683a555abb)
(k 7 11 0x12ead07cab50e3ce0abb08d4b9f22f90b3e48597d7620d173cd0b60a8c4555a2ed1f918ad304519ee4acc6169b11a07538c152e25482a444abcd464d9150be10c7b37c8c8390f3dbcd063cd0b0be419bc858df3f5db34244ad1526f0be54a927b91854acc9ca6e4ab4e2e22a9c9d41965a8aa44ad1472724255515489554555a3dceb310ea87b34329158795a4d9461133969a5616af)))))))
(br 86
(br 127
(br 74
(br 144
(k 7 13 0x564464c9a6a7e919198a919699a457a7e45da628c8b2bc4ca2ed38acc44551af50534594611a85a2d568b823c2c9b0c28d339a6a51366990a54846cd5192a4d34491934d4b1b0551a44bc5c57d1a69a967a24e1e47769d649fc5e624c4f51a4790d2bb29632f3)
(br 120
(k 6 8 0x9eaab0724e3ccd39490b24e69bcc468ae3d90f4398c54aa9e64f55583885aac0f743aaac5229893b257434c529069c5cab30ce54b19)
(br 152
(k 7 11 0x33a866ac34519e64e95e27da63cc186baaf274eb2727e20cbb21cab2488545893977591a6a1d2f1a466731b1a650d162350b34c4593b698a9a2e0f6f2da22ebb43a58ab2c42660ea1c2c872a69f95e116711470b83a8621e364e5a68d2363cd434584dcec8b69b26b315)
(k 7 9 0x1941ecf32922a4492e42d562875d54ca9dc54b190d39fa0e234c90d252b4e2a1e697155a1c54aaa73070875d9234e51669a9632b120e46d4a295227a8693d455a944491b0e66752a4452ac63242cb10b121cab85a442ad0b2c54a42c8748c64a992783919799a6a1bd62b41))))
(br 83
(br 81
(k 6 9 0x513c44552278a34548de458318ab2746512484f146b244c4c110b213481c4ae85287157caf48ca2a90845c65434d4e21bc379f51ab1)
(k 7 11 0x32452a443d92e7c9c487a32f11f23e60e79a1e21636465e221a3c6330713531c6c304a53c4c63dd0c948a58cbce96790f5214670f67307b8cd4c8cc8e722ec449357ca0c9aa33238d81e66a93cc4939179a94b3d0f2152551a66a49d4b4ee2a27dea52c65e72110746d164e50711545d0ce61e493a2b070919f93f8ad0c42a2b1b41898c5443cf28d91b45517191199da82116a59ec85e6b1))
(br 65
(br 144
(k 7 11 0x9b3ddb5192622ee3365046a26be939a74523335132469161a446a327d28e7e2a49f2355e2342e96b4cd469f262b169c543a9f23e48955bd48c95f4647ca6eca08d44d7cd3a293d0d319091aed1b319a855a249abe5eb1b05510a695147d9e88945445c5146cd43ac9c45a76d3989750d3352969dc54a0a969dbd632f3)
(br 88
(k 6 8 0x24e3d63610f1b9abe49a8d31ea5660f27988d39cc344890d42a6a6a879a5deb1910e21d22464624d448be6363d47145931325a715)
(br 81
(k 7 12 0x2a6364bca5191358dbe4aa8bd8c90d469557cc54465564551a21b156a90d22a7ad0d3d22b557ca442a42eeaaf98d89ac6e32232a93e62b41282594715748ac35924651513b34d957a4d50d4691910d234eb270e34334d3e46421e2b351a70d6a94315f50e72a5c6c3d6d7277ccc42ab07948d58c8a93e62af1)
(k 7 12 0x244355227b0918ca2422d3e5ea5c4cd2783917a1be47c9aa3e6821f32746c435325e93e49d4346df34b988f917a6ac65e2790e6465524b919a0915464043a1d662a8d504d505499e720559ad563645686f9489331f33f46c27f438a9153e637591e6a191b6a91b7cd2e624a42be87150a96ac65e287))))
(br 56
(br 182
(k 7 12 0x1e63d8859e947290ae788573c52e14658a14d583c648d9352a6863c51b296b3a2de617645cd562234a951c5426e6a0f51950e788878aa2c93a2a948f29ba192716332ce5153989ac9c1948d9cc6c4e6aa4e529a1c5546f912e7c82ae8d45c56664fcf927f15518753d446c55a626426da7392a452d46f98d8ab27c4fa6caba358234c8ca2c4595622af14f9ecc107323933162733ba5de721)
(br 173
(k 7 10 0x11aab1169f1aa9709f9890f49df213e73a59e41a47334cf34b8aca8b0b2642666b9c9e68d55853116609cc1d6728db4c35bcd3f21132182698f2734f87b1824eda6734b890a729a9cd16b1099a873945833a37333591b50c4a515a1ccc1325556251324659ca2ca646d292371546445d1a8cc85e687)
(k 7 11 0x34c7322c9f1353d9f23e53e9b23246e621e71b2868b8a9614c478a63437ca1c49d1b4566210a8aa2c7322ad39cac4838c141e5241e32514bd0ca3a9eb5d2373524f0d9887aaab292ca7a885c7d1baace493a3e55637357c8f92730b1626490d2aaf9469ac5e9f29b8aa8c5151a454c1858679a915699153061a8c8ab3e422da71524e69d1445de7359889727c8caac79a35ea1a715262a7be47ab053721)))
(k 7 10 0x1eb2946485cc4234d6464f94890f1ab1978cf47ca1642d5928879a350b11b98be5228711b236f9989233cc7312ed327aaaaba9aa2e32b1216468609cc4690ebb0f185a32246871627346a2e7208731a34a98d87b14a9708929a7c8b6984fc64a90f62acee2ac9f35a343d92e4fb4de721)))))
(br 122
(br 85
(br 135
(k 7 9 0x1337c8a1be6a27112e488a19549ba0a544cce6448b326b192a642d673948982f70f99aa2a16642e829516735928911cc831e697454b38cac4938f2319153e4a1a1ce250cf30f94568679a1ca54693b0e2288f35350d3721)
(br 143
(k 6 11 0x1330e246499a074148a545050b354f94891742c55672f938982a31314664e496064663646e2ab122e15398c0e6a8cbdc53d417c8c1a9a2a8ca2f21)
(k 7 14 0x1211f31b42c90c5c8ca16f714628c7cc6d6228cf390c9c86a2e2548dac521938b1244489c6334f1174551b15f53907275894354c818c133915a1a375f3cd270679d8f39b873a191b50e9f17908732cc339aa4c62f037b9fc25cf92264221a85a3298d1c43c5d270fe3ca249724e50e2ef93891753d2725c2aa711e686f95887921a8aa161e62e710e23ca6d829f)))
(br 79
(br 144
(k 6 10 0x171081a24a5454c1a09d52927e1eca33c841a363610e791f252a2a8da1c5c93a320733594f418783d94e5d2871912e52a362ef3)
(k 7 12 0x20c3da6604f54c6d0646d151e5e67108d504c222ad33884ba82d3b3a544664e839194550747c306a2a0c9e1622a6126225ea27124ec18ba8c4953922e9fa0f2910ea6c648938822506465a75325669c2c8ca1620e2e23c83a39ee6242d1760bdc5193523731495191cc41c9cc609738a0d0b4387c8979a8348e69390e83989e422a7360b241067b87a4f198b927495151338788393c65e6b1))
(br 121
(k 7 11 0x34c4ac645188d4acc485a322630b41c4ac664e16751465318d843d044ac661ed510e26260c9c989831710e1855f3f5188da4e34d3f8acc52ac922e8d90f49ca0a564a27e46a5487a4e49e7f418a847c9ca084b90733aec3e32b113b8c90f699650c36146846cfc50d1e9fc5c9d883939274391539c3d6321)
(br 133
(k 7 9 0x98a6f5d2621e64af92b21d487a0a543e66a9ca4a10e718c8a31228708f2891af798b547b83d8df314a88f12a389bc45e4aaf51b2447899a5c7e12a8f9d88f8b90f1fc3e53592a3cc624f312323de62d51279884acc62b0711549df2254f921f35399ef25378b31194961e8ad0c7b9254792587ccd0eb1)
(br 139
(k 7 11 0x121243272431926228c4795f4390a34097438f60f29729e7b48d4696295514c5eed508f51860bdc38982a337835546893e46aacd0ec92620a2399ef319a80c6834bcd45da067ba4f311514d6fea1c84f249c4798c59a1d921069b8a51ed15a1c8441843a0e364560f31468a31464198c22ce6518c6a528647d0f3991f4fd4627f25419ec92ace32b1)
(k 6 8 0x49d434642888d23e879ec47d46f938b248c890c0d274550fa1ac43dd3f49e1a8c92713558c661ed5))))))
(br 87
(br 79
(br 152
(k 7 10 0x79c2c45c54d30a63e5154d9a7372427b9e61e489518794d864c85a7250a53c91248d360c27f0a68969a545e933455e68b879184f63f4699fabd1ef231338a9435664e5660ef31a649cf1454ab174494345d25243152967ba4275609f283)
(k 7 11 0x24a7911252a5492a8c456869283cc95e60ea2aa0d253d885c95f321044a55464e5234188aa0de6f124a4947541b04908c128685a468b34e6e3cc1e6a2184793c4ea7b117788f345e421e6551a6549d6228910d2a293c84aa484eac1418358eaa926454936859844d923484aa790a934e2224ef342c3cb4e423f4a934de2891e2484f269a9420c9b3cb064b45))
(br 121
(br 74
(k 6 8 0x839558a967112b29ebc441d1a4561627f0b45da642d67310f1ac90b83898bf448a62d344af48c88d42e22495e2908f114721938fd34c83a2f53083a2e8629e2e8d27e8bc2e62a5)
(k 7 10 0x1cca311a85a1c2345994a329890b34c52a62a2a36427b20e8ba3228e2a2332745e42122348f6a307b1a51e54c857a8321e1ee4e49d172f5464f53143c8ca2a529193dc9e42a707b6494a42cd35e848af54622e87a4f350f685aa50e21698c5c3f87b54cfc4c8bd265121124e91ec9264f652c9e4325))
(br 133
(k 7 12 0x45421d4a2368b21147190775192345dee28cde28cb343cc414b432cd0f371f222e6523c37a24459e64211f3dc849d91f113273aa2ea36489b28c1ee909953623da67b5e8598f3210733cbdd3228c264cab343c94838a3448f1598a0c952122278a4319528d314aa3938b32f445d46a505c6b31534cb34c9bc1326559a1e6295)
(br 139
(k 6 9 0xa54aa8cb320e1f2a33dd928311a2249093d4c52aa56988d51a9c2352551854be506152f959a1c7ea32468912a51f418d31a69923269a964a1e48328d4e7b)
(k 7 11 0xa324e7e91a48933548a93f48d4491f4cc0d32193d0e2a23492a22a97ca0c3255247dfab3242235ee4a8955987ea550625434a4e7eaf48d5192524ea710617afd26e4a49cbd53a8c2732741854d1486a332753c844189acc478d154e92bdcf611a28934951fa468fd92a8c328a964acc9388d24ea9998a93f63e7ba0d0f23)))))
(br 82
(br 147
(br 105
(k 6 8 0x9712146cdea712e232950f7214784aa426f2430f53bcc06f92c851f0b182255e22556229c8ca62589e29512a58c968e9f)
(k 7 13 0x78d547ccc5192068b8b128df32512a5389b28c8f8feab92c8490883a068bca5191e7214a94341c98a3290bcd4e28c4c5f245e427f10b90c3c9f2431f929e42564612a92cc44c5254552af11154aa4b217993941d21119a0a6290a54a0a432551cfc7c8a32ad23a09230f2438ab2ed2af306f4aa8e62254f958c6c1f30f11b21559217985e9f32524a3cd4f213c9624848ba164fc9546c1))
(br 157
(br 74
(k 7 11 0x1ab290fd88a433d136838f323c643990e21d6d355362c5fa1e4309e26745cd58c9a71f0d33982c4e655244f62c49143a3c2c5fa244798c8b30b378b4e2e34c578589b2cd0e4fcfd08d9fc5521799fc7984ccce98c552122a2a9ef25858f316651cfc8a9e22acc2672eb178c891c449f96278c94504c2789631927e1cca37bcc5fa2330b1463c56653c5da66f)
(br 83
(k 6 8 0x10343c81919879e43f55669bdc3f5193190f799a6b121e0feab3cebe22e7f43e8621ef3698ab1a679ac63321)
(k 7 13 0x12121d432621bc21ec28f90c2c8a87b1be42d321e2f5465888b2c437a8c8708669a3e43192067e89ebf4a6a7b0f52c8fd162210f0f94898ac62a06f23c7f889e75f11e22aab3fd0cd390cdc4fe423e5212ac8728cb3858bd7e9a650d0b08710f4334e6e7b858c667f213f8f910f210732ccce51c2c5897afd17a42c7b90b4e3e2c469bdc5190e42deebd216f91a610f1f3de168cc851f25)))
(br 74
(k 7 12 0x26c495a71721c8a9368c82cc9b3099dfa6aaac4cd1b27efd234d3798911227326690ac63ce7e7b92c8785a3c8c8b17e90e34c46a1e2e264154e7171365723e2ce7e878585651725d7c43cfc8d9fa8ad3de67f0f345820f23b79aa4853f8ba2e3226f533cc7bc8dfa05592c5da620f6334c51bdc43cfe166f0f3464a3bf43c6c70b518819e53623e610e6491e23cc95a69f)
(br 83
(k 6 8 0x13ed32465591b3f521798f345da7631e64f87e92169a7cf23cc79b4d6248cab23227da7177b9cc2ae3e1217c9e53e9b)
(k 7 11 0x2427cd7c23f2345d17191e6d324221e7e485ee4863f0b06f11ef327d627b879a2eb1156f70d38bc86c63dcfd1e6d3a7915484f9115afa3448d62fd27f0b43869c5c4d91a2b33f85a1c859a6b10d34f8d555a16f726cdc1374727ef342e9634d0b7b83c5a71728650dee194d38fc2e4325)))))
(br 77
(br 147
(k 7 12 0x274831e4974541c61af90951f2713c50f2307b484f243d234386088747c954622b0f2467f4ac2c8a92e1ed221e4f93043e4c187d0ca88f28da3ed59e87cc3c4954387d451b306b20a32512528945494f2c10f93fd0e42ab0f21064ad1c4aa42ab1474187155d451b34c29e465443aa4b31a39e4f621c92c846ad4438c6c46e629a886ada716a90b1ee4a797c84868a3e521929e5829f)
(k 7 11 0x264649aa7b12342e6e8710b355eeab0f785a3c7c9aa7b9233e47bb550e2543552b4b2724a89992c8616236d522a8dd6449617213dd571f0f24a83ca9c3aa550b7b86984a9e4ea5652192c7c3cd1ca1a162077fa3bdcf60858da0642de28748499a422163651e06797c879484558ab92bdd829f))
(br 85
(k 7 12 0x4d5150d5869418aa3210e6b0b27b09e8313b419bc7f9284f0e221a7b454c13e5066f5184492e570e28721e7b1194550bb790d6a9bd2b6724a43daa4eca6c3c8fa7f253d88dd04d54490f435256092514e38838d44aad57ccf4494f91823e6371514641c3430672544c192c2cde50c92bcc8a9f2833f91b24b0b8f8f912e4d5f3513061f59)
(k 7 12 0x10b1ec92a2af921a92a2a495157ca1c3ce7a1a66f42c6990b479ed2a25c3d88f4fe868da0d0e4647b12b4142cf922e79a172551af44fc8f9292342c98a4af321679a1d7611e7b6982b8ba929ec9fa3e8751b5412345d0645d4f3535469a561a48e32286833cc7cc6c98b062a27451cfc519a64385188f41b04973188f3dc5c1bd4669c2c11e7b8b83d9067f9fbce4ab1)))))))
(br 89
(br 122
(br 121
(k 7 11 0xa530cb13f89c965531b25a64c5416349958a521ccd2c49598c2c858b115e2bd92669622c4c930caf4ac2e2b0719a4392d588d53266a095a7ca5151aa58cb496c855210e57cb61652cb1486331713a10e669632519a58cb496c85520b1a4cb4254cd1492eac68e274afa5c96162949513a4ed4b21296b1a5a0bb219dac6330f)
(br 106
(k 7 10 0x21c9d0fe3261669a542a59a51069a1d4a464d35052a6121e47d1b08754c3d19618a325a92b3496a5616545350cda8cb5198ba0423f3932616c123e8788cc3d562a3254c40fe9564cd49a9532d1065d8a71ee1f198b843c65251772d23292c3e16b1)
(br 96
(k 6 8 0x82a7636c30f74899212264a1563171ee41451e1ef755a6cd31ee21ef7558f724a44a8d923250f05f95a1e9d0de649f5630b)
(br 131
(k 6 8 0x96ac46493d0e7254b562a91ee495464a89ca8c9537837cacbb588a326c57c944fcf62733f37a55930b24a4a95109db2562855489532425a8f4acae16c3)
(br 141
(k 7 11 0x42ac41068558885649fc908bb11e27a5f42a0d6224a8f29e43a1592a923243d3654a2e1534f21e9ba9887335f253c8758aac4e96204aa0ea63dca7af8952c68f19081294b1af8b1a39927f13a4a9929b12b43e423248358aa50ac3)
(k 7 13 0x11f05f0be651026f9fa3e0be4acfd1f64c2c414f78593b51cd3272879ef0b4391742d9204e98e6a0f64725a733dd52063b18e643c3cf78cc5c244bb96a6621c4ed7e1e4cdef0b58866a046491942e1eb16191f23f0b0bb246160ca912ed6264c5d4725))))))
(br 102
(br 140
(br 85
(k 6 9 0x30e7e529649501ca567e2561e7b12a0e24a99d0b1b11b136a9388504c2674abf45289f833cfd5587a74e232421cce8dc7c4e4ce185061c5933f0878d8713dc3d2ad5)
(br 97
(k 7 11 0x28f0f14a274a93888f4ac444a8874145294e4ad7d0a11f82d4c8fd7d472551f1b0fa5287d54841a1d2afd2a64c457a3f399195357e7e4550f4fc4888952dc438aa46489d215634912264a5677070879c53a20c9d90e71548348f73b11b64a1d2ad5)
(br 67
(k 6 8 0x494c223d226514623c88a4aa33285da8c9738ac45484ed1732a8d624ab2427e8304acfe3ec90e24ac3e76254a929ebb11f0f3262ed5)
(k 7 10 0x9da9e22e9da567e6720c1e3174a93b0f1174a84acfd0b0959fa1f3b3db2458c7f9f8388faa313b072ecde28d0713ad50a325ce33b85847b244e91e6f09d2449da3e4a6508f879925d9c62eb111223d0b0678b888a4b17879ecca13b44a9c164698ba54bb0614a90b44c3cdea5))))
(br 74
(br 100
(k 5 7 0x42ce3312168d8a942de72121e41cfe41d5223e87a1cab4d8811be1725)
(k 7 11 0x222a9262889e2a0bf4988f34c4df0b0de0ea37cc6162167e9943787e8fe673dbc62e0cb1143c1c4fd32c5c4fe630b43827f1b98bf4879fa85bc5e6d511b9891b444fd21ed52162374f4adfaf3a089120c6a9d49a9311be16f396821e226aa6c41cd53ce630b10e1ab313a90b4450f79bf4cac30a942e223c4a942de6153116a83c67a95cfc0ea719889c99de31f12ba093d0f72b78c3dfaab))
(br 68
(k 6 10 0x2a5353f442d353a90b4d5926a86a9e63ce6f0b1e6fd52cc42b30f9aa1654887c2de62041875f21ef3a0aa5aa1864854154d7c8b9e6fd242484df0b5299325)
(k 7 12 0xc311b45586910a33561628dfab1216618c348881122c954847c5cf3146fd1470b0de4ac9dc1d06a95885655664cd44ad0f3cd021026ad8487a7f2b23e87a6d564144dc84811aa82cd5869d1224e9361e72d20f052564da0e5161841ca35110f88aa32d6a89fd4592a90ee4fd0f95841cecf3839071e69daa495a0f0b969073cc418c317e7e47cae0a3cd0b32840a8c4ed1ea964ac4e325))))
(br 97
(br 74
(br 100
(k 6 9 0x36a2a4648fa7b590ff3142c6c2a49fc64f62a50b3790b47c1c908a912198c2e7e2a636f321e9f9594c636d5)
(br 121
(k 5 8 0x87a4227f2b41e4aa92228d8a787bf410cde3292121e57c96b229690cfe630b037a9d0b53e1f19)
(k 7 11 0x38a172b0b1ac995190653f8838c832a441a46f54a0d0b1b2b24b53623e1621e2451f2d8c89120c489067b54c443dc41a449dc3e322b28f25c6f85883216418ea6f54c1c2a42a67f053792b4c4ea1627f03ec65622c6631f14f8dbdc1bc5758c1d064643dd0f4f1635987bf4379560ca96d45414c4ea1531b418a942c4e89641c661ed5)))
(br 68
(k 5 9 0x2a41564a9d0acb5552870529febe648a787892a748ca1e928f6a58889d2a4a583982f7)
(br 62
(k 7 10 0x43d3a52c6cf32164db044650d3894a1e6839c55232523051e6871314e94a648a92942a5069d838a52a4c97e89d26d82f707f1e6609257e8633f50a834e88da14c10ca418f33fc95221070d2630b262fd2a23cd05a78f14e47312532992439dc651eb1)
(k 7 10 0xf7192910ea3dd361d522a91e664ac45889b41c657b89182a742c50a494f310679a62b110a92bdca7923054e8245ee1ec8523d629d1ee23d62a532c644b8f743d362368f5883fa14d554841d927511b588f72bf0560995221063fa32f720e4ae9e4ae8a48c1487a0a26a98c6d257b9953b0d))))
(br 87
(br 100
(k 6 8 0x42ca9244305452464a24a4fe427bc2e62891254c84861699378fd1ee4960b0b3d8992a505798d32a50e7d)
(k 7 12 0xfa1fa7da2a6248c8c255522249569c5c24a242989d4de7d194959ca1f0b0fa4a952277251213e92b3185bcc4453943da614719232a2a62fd918950f19292a87bf40ca7b9ca1f1910e4a946d38b925254518654388728d079d84792133a1c44a8e621473b8c91941c11e87328df314ace44652b0f8589522278a62fd09cc862e9dc6449490c667645c4392b3f98c2de6a5))
(br 82
(br 152
(k 7 14 0x9156c23d62a71e66a93f7e9323788bd7d4f6991f464fd0be37c2c8bb4d461a71712590c2dee2ecf3589f4464fd55a160ae47c2cf35183f47ba7f0b1f2d333ce488a4a91216f343a247e9e610e8b819def17889aa53de719087918d579bf41ee7e48439a732d10f3f3dd1e1aa873ccff0b3289121648a1da64650b2167e9ab1f55818672673cc1565a4443fce67f0b13f959e6fd053ccf398bb4cde95)
(br 140
(k 7 12 0x2c42d8de671630f12137bcc1228f92946890ce47922798fd23cd53cd0e1ec788d58a8e64b49d9ca3d6224339244f3519946a91e14efd4447ea2221e728f10e55b561e44496b5455bf47ea230f07f3d8813c4a9184de42c65438a955ce4ce23ca348890c3de695)
(k 7 12 0xd33f4196727988fa7eafaa4fd12b9cb4d0b5188f3cd623f50b34c8f12d859fa27e8f69a1d13252da558f327241e4a6f1aaab083c94de355575f54883d0432a829692d879e73d282156673cde3497e8455394851e6513995912839bc43e82908d53f490bcde34985885a7afd21ed5095c2e42589e248c95a695)))
(k 5 6 0x10e47e169910b5190b4a8953550ec909930642494c17b8d51926ac7d2aab))))))
(br 83
(br 122
(br 121
(br 135
(k 6 8 0x294c114a609e49ca3214a4fc6522234d3466829525a25a214a592d264e49d3b8cac455952588afa34d352858cee2a50452b4d8321)
(br 147
(k 7 10 0x90a0aab2a422aa346898c6cd34ab24355221e46aa566221642a5098cf62e8aa0a0f6a513a52a7e42c10c14569241abe0fa6320ca39ed1e0f28da144651b3db54a0a4298a92c17f87b5784a90aab20d3eb1)
(k 7 12 0x3051b1629d852e32a5304305633b9088cac62a4c49898351044cc69612b4d12a90d7e72254b1a3c6490a63352a636ff1522a62b0725223452aee62294c12a43e91a15f4b8c952b1968a98a8a930498a7a9bac45d90a8ca964317)))
(br 97
(br 96
(k 6 9 0x10d13a42c6c4551baf8c98f9fe1ee3ca0a854f885484f725a909e61e9b2364861e454274859cc3ebe47d1b43e9a45490c3e761069d2160ad3)
(br 106
(k 5 8 0x7fc641c61af70bb4a89abfd3f669021925da54cd98c6c12b513889dbdd030f)
(k 7 11 0x3fc5d9933f07b4a91b1f028c8427e7f054e94a4550f325622ec8fb2547250a590864ca52a2960a0c6829c59a1e5622a454aec2052a46b2546129988517ca742629cd7e42a50f794a0aa9156a68513e506b142c6c8da522631b06692a71206373916315af8852041e4cd1313ca55923fc9dc3d3a714d851ca427cc994bdc496be4b4c99d8f74b45112ac9948419924fc6e0a7108d64ac55307)))
(br 85
(k 6 9 0x9b1628323620c4563e4861f531478f92187c0d36117879174fc0e4ec10f78b8cd8da1e1ef172331f0713daa70f39860c3c7b96266c6d06d5)
(br 79
(k 6 10 0x838bd8d030a539d4cd320620a8510ab14190569c6c93a2e2c5068187b9620c69b82aa6a70716222ec954ce62c50669b5439a4e041a16a7054d86311ba9c15a6c1)
(k 7 12 0x9d94d0fa32c94c131a8d2228c93b047b15e83a34608f68541ac42c64a11a83838f9122b113b2766383a354660b245d90f2ece60891ed52f70f639ac5060c646a44bb127408f9102c137b2546d50418f6c907121506b18387360848b34464f6a99cc43ca8c6d1966883cb51b58a0daa49c82c6c2a6768da4460a324c4c1244bb8b898c5c4898e36d5122204896a86f1ed2a45494c6cd50c73946b2546ff)))))
(br 127
(br 140
(br 106
(k 6 9 0x2945d917399861c4969768112d5dbc5e695044a2a8164952a315212346aec536a2c3389e2cd01f67f174194625d2d0e355295e6b1)
(br 121
(br 82
(k 6 9 0x2569a416728108321242f1242b1078ce4239234d4a9398284aa574d054d028d4ace53b9099c3ca0a9096285)
(k 7 11 0x6507990a14388fb0520a10aa341586a90a38a8912760ac9146224456a661a04ba2622acd5151170538898aec243653e9e50abd093a3705117153883e9e50ab122a4b9e2324690672383cc84aa812469a2c44d192a30bb6499e7219254c84b12442ad23292e878af4a9236b14287d4c4f10aa45ac44b587291e45e93164aece295))
(br 81
(k 6 9 0x416729d09554aec4692e289074e53a4148aa6a63272a69459a9108daecd227e8daed86bd0fa1f44160e8aa46cd38832ce522b10bd8da721c60a112cd2362a454baa9b1b13f378f661ce52ac9)
(k 7 10 0x2ac4c4a244af44149ab10a52f4f21525f8292a17ca5588a52259ac30a52c6724f8cd1869509558c15923c4b124420d623349fc1587391053364619b2719b3f61aed0a414828bb4a99ac908b4f976414cd41af408b8290a7d2aa5e9394fe0acd41ac4152c92f52a5885ea559a19a57e4f3919219e733f82b0ce307))))
(br 134
(k 7 12 0xf91314551ac919295b0c3e8cab110591889214b124f05619234ac61891225932751864a8c32ac686c1146192a32544fc14e22aa4aa0a7121482a652208561c15821c495414855884c4916491a61a8cb18ac1c3252330d2a2625445593a44154c993b054632441e2a8328d62d5)
(br 74
(k 7 11 0xd522e878718a84494b5f49e42f303cdaaf12c458aa2ac99a719685b324519e6718ac1c14661c6cf30c9488e249de307948192a330e4f073cc38a822c6722eca30e242b0ea31b8285d98651c6c45e6a93bce433d1aa1aabb17664a8c5d9aa26d0ac38d819a6cbb1624c9cc64a8c38b0e0e45d2111641e97152bf1b1aa428e245521248712751b2fc9de731)
(k 7 9 0x2f449de7210bb216362654b8391b24f21799e46a8f94c8c35ea8c83939216369094311af38aac426af39089d264c90c9318aad512115515649aa8d51843daa4b4324f251c9e0ef92362f4a579c867a89))))
(br 97
(br 74
(br 152
(k 7 11 0xcd1f8851e57afd1fa4688d1e4e30719ad51073886f478839bd4650d0d0ca37c1daa9108d4791baf8719faec46d0a4651e2341e57a71839292adaa9f1298d88aa3339494378d34d5188d276949c60e19b192530721af70da66c6daac90498c9218aa6e13f2d25a8aa360ef3)
(br 157
(br 100
(k 6 8 0x4548c8379032192a8c4661e8abcc8cb5427f193491a1ac734085f23c588fcf624aa921a92c9c93a1e9fc64df07)
(k 7 11 0xa58c8d38ac9c2be4f07252909294867a1a4a58cc3c58a424fe221631f4fdfa6a9414149fa344e994791fa3893f549be0e11f193f4d51523885d8c8b1444715ec1e1e14a83c9d152330f485e65920e4b41be0f0f8890715645507329743895c88927839be4a2226a99437c1e1a23c4b8dea30a587bcc398f24b90f2aa8aa1f0d20b3f37c1e3291))
(br 147
(k 7 11 0x1294148c8715e86d829052ecc951c943791e529125786f23cb120a949c4db1b0fa528a52768216562fd11943c86a455646652d50c9588879764fd057a21f3d9490d054d7cdf25192b124a27e869bcc927ea27182c1c8a9290973e94b4d8c925252a6c65224651541c4563241e4a91a092521e57c6483a328ad25622243ec64a6a9469c5642f3)
(k 7 12 0x1571911b41e329124a1ec6f8dc845e89f9c5561c4bd2ae4a4fd1f0e2bd0f638aae331112d2be22296361aa88cac828549fb110ab4a505369c67b1b9f8890cd8d9034564a9120a8ab263e0df1b1ec26dfabd27a4452144bce1e12937aa4b11524da87110c9948a1c457a7991b829c60f59))))
(br 68
(br 102
(k 7 11 0x5e89117aafc3cc9319472502a6be5ed05219285ea14a549e322f4468c75f98c6c92a32465224949cc65e217a7114a495156498c9da3663070712869398c8d9889111a9a993318a84ee5af9135146bf258789f99c9fa0cb1a770f32632d5)
(k 7 11 0xbd32442c6c879a711304938c14561ef310f92a2210b1b3ce3208583cc4f120642842d0d7b113067a2f426d0f42c6c92c445e90ac10a593a1ef3909e4afa1e1199ca1e858893143454c951983886a1e850c618e8669c95824950f13e0cf3b69c449dc35aaf71824e92241de64641ee7281a4f2528eaf9399d9e68d27e2b3158fb5592a3))
(br 134
(br 62
(k 6 10 0x46d0738af423ca32885124e49e0f0538a7419282c1ce278aa43dc49e4a3267705839aa0ba4e9bd469112290841e4e91519297b8f764b0449492a2ac14881fe7e914289dc55052151eb1)
(br 56
(k 7 12 0x1077ba32276f73286924495a0f452562449f83c9e0a9d27e8da2224f232369ccfe0a514939630583a342f4b1928b13dc9193b959a6196868ccfe223dca321eb18d849e7305608c128c4fa1ef721eb14160e851823044891b078788d13b83a45eed5)
(k 7 10 0x7f23e0a276f76aa44888f72c505838f76aa348397a1078894778d15521448da4e95c15823dd0520ac148a14273056091a4447b94582b053a2356213b9ca224ea8c4eda685246a3a7682b04af8a33de761ef312633b64b552265)))
(br 140
(br 56
(k 7 11 0x92a6a175ab3f41c838a31ecd59f8fd8fc8c9c8d5878d519a5189d3dce42a4cd3d947239f90f1059ccfe0f3b24625d0a4fc9fcec5e99a4ed364a4fc2a33f6697a3ce427d20ea9828cd6ac9c4282fd0e6a335ab31)
(br 62
(k 7 12 0xa697b2517a853544e97a15f79a8d0228c23d9a5d215221e448a8ccd78827f4d48a8c829ec648552969a8f152855895f28c2743ca969af390c9c528b17e8cd484bd429ab31090a3c9c9473f928811066488f2167eb17e890c5458a944862b0f79866c3c49d3943cc958d24335059ccfe0e205ab3b)
(k 7 11 0xab2f49fd046a94b470fd355562157b230a51e248a8c4294ab11e2cda3866c54589230710547a94d5a08a31059fa14d591c9c46888b353a4454a2f4a540866a34a521e8558888a728f22aa33cc9fc1d233b13a488f20f2a59e896c4485588fd1fb55454d56689d29535215ef31)))
(br 146
(br 56
(k 7 11 0x2533f1374793749d3e0f29f3263f0319a588f94851e484794f9ee8f866d0c9daa67f112427ba3e15269cae7e306b25443d9832193c141ee7e565830f07ba0a85608f7335054e8cd25c79a15622769f885a4bf44fc9d7a28cf74149495182c6c20ca24ad494fe0a64b355307)
(k 7 10 0x3cc3249f8fc0c24582549394acf39099a2568f1f2939529158c54296420a94291e6d4888f58c14a6854a44b103da6ca22449b3197ac1ac915304bd2564dd3490bce4f0f0a8c167e7c8f313b3ba484ed24aa30464ac5fa244c919aafc3c64a7d361ec5b25c3cd22588a33dde24ad3f2c60a6f09b3db255307))
(k 6 8 0xc113efd23e4fdfb1b13d11a64bde523544fa6c717c8c128cf7334b17ec1c1fb3b588f39087eac59b15))))))
(br 102
(br 85
(k 6 9 0x2144b8a21b5335306d4c9ec4b932b113a4d522d50f620c73429aa0bd1b50b1114358bf443c91cfd3ad538c648f8223473dd0e1e244d54fc39c7e462631b3f48a8fd24b113dc3e0695)
(k 7 10 0x494ca448bd107274ee333f10627e7ec6482a4b0764abc4c88caab2727a8ccfd222373d1fa3f64b0720e6aa24519aa5ec65061c53149c3564f195d9bc3386a88f35632c9319031cd1906ac651a5287d0fb3d4c98d7606f3e9129915e8d08c919379f5629111937aec4692a12a469bce244b254717))
(br 87
(br 121
(k 7 12 0x69c85133d0bd264a523642518a52648d4a8399951958cc422b314682c4f72554915297318cc1c22d2a25452c84b18cc3c5894a2f48d11eb14188d0de7d17a9513246a25462c42a953250c9468909953a484b152c64648a53c8551e4a590a24f727)
(k 6 10 0x1062c432a3522a3162549312c4a59c8652247d069869123ec9c92a1b450b1939ef31649ec60832912996981951a911224551ac9518b12948c8b193c3cf717))
(br 82
(br 152
(k 6 8 0x8cc7c318c16984cc84955dc5c44a42465ee3f4990e648b552aab1761e536354c1163471aa60c5da69f1624dd0711a494f269c9d3e296791192262f2108d5d95669a5469ac6bef3)
(k 7 14 0x26cd30d358bcc90a4a3f4f33ca244d943264d53f5566985261efd34de69510f2c4f66990f3f4d555890c3de71907934d3e2c5e61ecf34486aaacd3252a4922588b19a7497885534e42f34a88f162d503c9e2909627b23cd5b19cc6ac8cd309541479274f66a922255e21549d34e42484d358bce3327))
(br 77
(k 7 11 0x2327e9ef1f09d43cc97e8794c9aa24282c9450e1f0d609211aaf71aa18353908d57b95312d3de46d54ac7e62ab20e254f64148daf50a4841c61b05246954c8956a9472241e6866ac35820a3c3582791254c9832106ac8d82f7091c0d1546d07355922142acf6735ea56629f)
(k 7 12 0x41cd521a8c92a2627d58898c35aaa31466090d494469f33d4c88f26449506c1031c95313e9258ca8d620ca44a8c112c95181f4899ca1e6369cf5ab172366a905838c11826a98da69f0b19886f146d527c8392ab1928954149f115254ba4291eb18cbcc162654c88912a3890b197990d225821123ce1e86cf5aaab))))))))
(br 96
(k 7 10 0x11b435fe7b146c9192c327c4165623e82cad8620a9099dfe24a4b692909e4f78790520a794fa943561a8f91b50c33a5aa19aca5878ff2d74121e7910fb5a748790f3ca96422bc99bfc2ca431f82925277210854e68f1b47c30d3342c3deeab)
(br 106
(k 6 9 0x2453e295febb085a36810833250e669c5f242cff25a64cec4fca60ea924e2631b7b91b27b273dd3e19a91122f919a7bcc63eab)
(k 7 13 0x1529f14ac3071a99863e4a50953e5921f2c9415529f03250ef9548f752b0c325f23dd8611353262c33e63e4f8a5242f9878999869526a909f2837faad0b1b0c98584e636bb0f9548f98db25fe236ff125254a99c9931f61a8c2a492abd922ec2355e22a9ca527b54b25fe2ec3ca944cc832a28dd4e0aa94f8949c4950879e4f746cc21e49528cf740a9428ccd3dd023dc64ce50f236ff20a9f38aa58707))))))))
(br 105
(br 127
(br 104
(br 96
(k 6 10 0x12924f0d21e5683aa857721414454f20c33aaec5eab4a5909214562682a5c94a1a7a897c34a4a63153c8ad2948d07317ceaa10ea5e95a79908b8a8e770bb56e4e9997c949c60a9f)
(k 7 11 0x20a9f13f0f20a10f0f44df24baec12b154c490a0a892953e2f4a515e52a3d862542152a15cbe9f147a98f94fa3d771b24e4f85895b8fc84788a58f8a593c652e415210b190893a163297097295e249ca510a978c88c89990a5e0a9f5e89f236908a99f890a62b1439b449e322562e975dbcc44c95578418e6af27d4a465210833c5218cbcd2e2649323c90a268a886a432f5e92658a5d76ad))
(br 86
(br 79
(k 7 10 0xa121a8bcc456e52799323cc3ad364e1069347e2f2121a909212424c62a6a92b1744b249887d2be4248412b1990bcd2e0833cbc52152af44c62e1c48bce5298688f99c5a91739936712523a8538ba5e26c7379cde42c1)
(br 75
(k 6 10 0x1371f50d079cdd1352c840c2631e717529629509ba26a5908b186b0415586cbe528c8f38a89fc65157887926e4acbc98a7a4c52a0ae7d294699b89dcc62a296838cbce42bd)
(k 7 9 0x1773f14a1e6bb325523247b2952b21176649830d089c566278851a96420af1325f2926f2160af4448f624c44e2ac954879aec78a6299126891268ba952a4c441c84952528c9179888f20c9345e42a5115988950ea52d151590a257aaf)))
(br 80
(br 96
(k 6 7 0x4bc8489a2a177217a852aec89bd52ef921e649764bc3498a1a2530d978209d4f52627aad47aa96429f)
(br 93
(k 6 9 0x2625292f2126287a26f90994f82566a90a7c485137abe51f1b01eb272f85f4ba7e6a05d93a7c4a84a94d3e979084a89552a7c29a5e2ef3)
(k 7 12 0x28cd51aa9f1ea3e5178d9e6af08f27e3625c9f6a83ba5c47d2ea9093c7e6a24e1752f1f90a7de6c30838b89b7c91e1531b3561e3d50f099938f9a38988bf3548442a62f94393d8bc6c45e3210f318688710f317cb553e21c8ccd4106a58cc5cac94a27e8727e9f7ac85e6b5)))
(k 6 9 0x13e25d52c31f22553e1532654b2179898a26f924f0d6aaec9884593e8ace48abce42237311324de73217cad482a1e5d9e62ed32146829de1a1764f2428b1dc977c84cc8490c153ec1))))
(br 123
(br 97
(k 7 11 0x4fb043f41930d0f70f54b567e4b886b549092986b053ea109f8193f25f3927e1a7e8913254610f113119faa444512222893d67e43d4222436cc5930d6a87aa7407e6d489922049d4fc0c3265e2533f57cee49d2913b514ca7acbd021ea9d20a854fc3582a7042a0d62548670f6830be41a7d4a12e9117a4a9125291f13a78cbcbe9f518b113e4ba75fa10620d2ea5122a3044af6222f61a4352982a7d82d1)
(br 122
(k 7 10 0x1ec434994a4f69f08f6490f21ac943897b261605f21c7364cbd254facc4f89f08759b2490a1e64898a6cb34fa642cd3ead97ad4265668682b65f0343c47864b554e2b4484daa797c352634447992b38581d49997c84a4a430f24b0b14d9386397c3454e3e2764a2069c8e75390c153ec1)
(br 82
(k 7 10 0x35427daaa10a12b60648490c9485a2f312528ba4ead4f8978838ba5c4452685a3c8b850d070593a7da2c11114bd2e42d1943c43e42c14451e3053e129379372b9e32f2324962290926445190af2185a3c8c9e29f56af41a3114f83d9fc78a1c2f9e217e2256a4a9f8b8338f65195a7f10e9f23e162b43f8ad47c2e26b3)
(k 7 11 0x1aaa7011f5192a5d5abd0ad09f3564aa78b84fc15a2344a12168f126a71a250a7e1ac117a40c4e65f0d21a9f6088720643497c0d6a93068c450d3558211e86cbcd55aa7e629b1aa21ad55a97a344ad30428582092a44f6bd56a5c608c1262d564a9c24a91588f63f4c943ace2e2b4c109115d7a970913f89295a991925692548af51e444fd43ace1713))))
(br 87
(br 139
(br 86
(k 7 12 0x25c932620973178926a50934a93eb504c64a9f44b2449828e2b1127e8ac8452a448acc64a0e68925c989ee2625d1512e4f9cc3cd2e6512e8a87952bc5061294b94b210e68c8cb312623cd2ef14aaf446d3e9b8c92ee4a27d259789f49546494979bc789ee2627d2ab3)
(br 104
(k 6 8 0x8344c2457a2f4f6fd1228793913e42d0f3744d661f443a26b31f2955da6413a52dc53e26419e9241a9672a3)
(k 7 11 0x4abcc12598bcd2a25532bb081328993e8991194f5130cf3b51502a344b240914492abd325fa27c8faf4488b544b25465244e52278d841e325648a5455255dcc4878fd28b2164878b264a22a92b26628913e788bb98a5532b308aa1d9243c24a534faec2ce8a27e4a8ab253213e1767559a2ac97e84c94b290a594cf45a94b194949283b974994acc5e6a1)))
(br 147
(br 86
(k 6 9 0x10d1773f49a54092bce431564aa449b445064a4949f9ee5e24b2127f1b3c5e621b2f24a7785af44a478af6322561a4bc86c961623678af5e69f)
(k 7 12 0xbb0f6c90a1869f25353968b0c6497a12a3ba858725272284956184ed12a71dc7a94d49542f96497a04a94ac3a6a45396888922a528a50778da55874d4e53ea31214f94e27d42047cfd762253f2f68a649e9157a9e21e3151258a9dd3f5484845a97499949e2a14f97af3))
(br 135
(k 7 11 0x6721c2a6f34aa9c479fad10ad9b8992b48a952f3538a93444c95aa79f87b0a194a426889bb46224a537345fa8759cec132b31a2599ee5e3f587130c910eb3978f9254d16189f56868c2c484d19c8c954cbd3212aa927e29d865dc85e6f5)
(k 7 12 0x2f4d12724151364acc1dc25e42575e87b2b5a24dc3d4d19c892c849556a647e82bbc55abd1454964278a6ec959c2c15a53c55521e478a8b2125441a4a4a9dd7af322a4b952174a95389c8977ea45a2c3068a64ad8d9053d946495ea618bd799113f45eab50b30c265a256cbc56bcd2e2f4d104aace1699097089ac8fab397ab66e9f))))
(br 83
(br 139
(br 82
(k 6 11 0x21d1324f2b04fc9de62850a1025095cf94c898a55ab3d10a254816ac644aab479843a243cd0e21d1224f194091942a85aab50f93c88b58a620c62b9f224f3d4f9e5421e43ca7d5ac1)
(k 7 9 0x27e7727e6327e62d5132568ad12a4bcf5aabb21a0f30d4f85893f0d82837be486ac44ea7e4a4f41bcee40a8c86ac5aac10d54895a194ad12f43b557630428e7efd0f128e7ed51f22b65e7e8916a9bc519fa24f2f1e33f6aa1d9313))
(br 135
(br 97
(br 96
(k 6 8 0x354f50b13293964ced2911e4be1a9489da5f0d242f540c0c9e842ac61a48489a428111e4e53a637abe410aa1ac84ec852f3cdea9f)
(k 7 11 0x9d21486b546aa5428444e069d2065da551e4a525434f52250a10e9f10d3d4da950e23790d3d4daa96acfc245aa4f88512a8f81a9412a7ea851e153136a89491f2179c5442939484857aa220898992b0d2569691b43a26f50a1324baa55222be5d19d5249d2942cf5aaf9))
(k 7 10 0xf943b54f33042c5aa43582438d54f881a946abe4909f21b49f13e9b86b065e14b2179c9c21a7cad4b36a91943489294142b56abe44790a4c8f91f3411f286d84554da9ac65aab397c4c242c14989912149d3243a3ca38f94853243c6d3e08f06d54b550eb31261f2a94390a56ad49093b265f249c90cee1a21b274fb065e22a5d92f24c4093a9f60c85e6f5))
(br 97
(k 7 11 0x8abccfd1ea988529cd431b0978cb5428d921ea73097a9c651579c845090a285fa6081b51f250dafd24ac14884eb05930327e8a8c9519193d4890e640c55e62773f455aaa910a2858229495479aa0449eb214ea3c97b54c6214d52546d1aaa5142c19484499252a3c7ab060a14a3d5836722aa115249d433513a5494a60c85e69f)
(k 6 9 0x3cab583531832f0ad355829b1832715a6a8a9c6d2f5a92f48493a430560bd4455367a8f51ea27e42a55a8f51ea1ea9f52c8582f3))))
(br 79
(br 139
(k 6 10 0x2247997d7a60b442c5aa5d91b60885162d528d6625478a8c46cf151acc42ac4c1688bd24aa32c495568bb13d41b04428835188360b4468a427888da528360ab64ea5)
(k 7 11 0x1592421299ea4a79256b33706abe489aca1c29485444f30f2c19b90ed124a14b29799290b597c35820aec36a8f32429794ac168894a1ac1182a556c9c3551b5d96a609e611e6ad349916a60cdc5a98327978b52ecad2a69793749cc6c12645d982f39086aacc5450a4855a4853279ad4214998d9e66aaed2a0e23cd42b5132479a2bb21a56c40d1e364652d4952f6aacd0ef5))
(k 0 0 0x0))))))
(br 97
(br 123
(br 104
(br 79
(br 96
(k 7 10 0x11a429215298c4690a26c1ad1ab912783a0ca152ca41432743e529089d46dfa751074364e4b8f2bd24e243278684897b3d506361c441d4352a0e52236234a139d04868e6910e24daf66e09152d1b291674691b107273ad057305)
(k 7 12 0x5ea242f906a51060ce3c6b33526d42b31055284dd157b110754144a53af55c89725296bd425ceb055497a4e45f10b49d19a0a0c50a32b324ebd09cc6c9e4a539504e6a942c1c42a8a3892a2f4be0e29d4b82831b2050aa11069d598598be4bc1572fd0b9256822157a2351220a7d2e49510a3e92abd4b8b9528b927e274b997a376d10b529522a573412f4bea3))
(br 135
(k 7 10 0x27a4aca45289720d2a12eb342c445c8af274b94b92d4bc25ea61fe373559bf4509660e24ad5496bd5523f441aa55e12a253551eb2d38aa454d2a254e242c6496bf52f07166528915792114b29253513f52ec1)
(br 72
(k 6 10 0xb32aa8288586aa45c966fd0f644a8c436726084286f38c9c96a0a1d61aa9272534e23c50d42c660e1668112a82ae5fa9716623689acdfa0ea32a0ab3295827f11b7e9464a50543582af)
(k 7 10 0x2cc21652a9152fd09fc660e971827f0a97e8fd445074b8295671b3f854abc710972a4af3dc4441d2e12eb911b82aa4ce13aaf3dbf44b9664454a57b06aa8311a0fe9d5988d2144b90746bd55212e5f528a50ca7a94a7f1ea875c883aa42a4fd9fa5c536367e8a5609fc60abd062cca510d5488ca948c87b86aa52e57c1c4bd2e579674fd5354bf457b04eb39))))
(br 89
(br 96
(k 6 9 0x12e7d11346dea1235f20a9f0fb4786a142465e4be1e2449790d486bf0f3f885284b54fa6c524f591888cfd0d9890f4e44f9479cc364a43cc929f3990c2c526525c850aaa759889709787d264afd)
(br 126
(k 7 11 0x254712e494931898a112d388a2a154287993298f84e8675cce50f3265f491564e936828ca21e94d3d314a89494e57c7c46e629f27ac911b66c3d433527a8c8a1a28a52a432a54254c243d2e5490f42a8652244488912a6327115243c9f42a844393e4ba555614b214ca26339214a98c9fc40a8a98a5c3e93183a329f4e8870b64ea7c828ca9720a329fc43d2e29552414a59c99d733f)
(br 131
(br 56
(k 7 10 0x9fa844beb24a69e19e7ea9152a705cd44cd1d6724663e23294d4e1e9710610a48a1e691314e92f869d52e3c43a99287ca5031395165f0d0b598a1654cfd0e4f12e4e97a215424b56a2844e9d450a54509928510e96ad66209b86a44bd216b29f)
(k 6 8 0x4aa4a5392f5255ea91421cd2a5390d2c6a957c6492a321d432ce4c99789c992a9273198f894894c350ea912a4b94f198789510278a1a284e70b08150a6d3e85))
(br 136
(k 6 11 0x9b1524896a1fd2b5112f868a71254e94a5a92a7f9fc648289592a1a27d2113f0d4d9251070d549254361613a0f70f27c6755906495e33f13997c363285)
(k 7 13 0x10d4e41948fa866a86a4423f3d3d66a47c4ac8632c90afa864a44e32324a17a895284f54dd4f4bc8c9eb5f9092f51d5f5361b0f1192a6724661ea7126284c9ac864d667a13d50913594c4f5318ab2d418cce78902a14d8a9cd539139afcc6329f1297aa4a989254c4244b1afaa6a3a63190835889564bd66a262a78f55588c9eb5f41ce43d6bf0f12ac9909534bc4652298878cd61e9cd7c7894fa6d1e1a7f)))))
(br 92
(br 129
(k 7 10 0x41c94b54989236a9fc518d53f89729c2ca3497a6c25cbea913f48daa7f33ce46a8d583836b0507538c124b0725e4a63ed54b8973fa447a9123d4be494f58f85064a88a2428652f512991a6daa49c41463978638d8ce9b6082c8b59494c7a9aa8fa344e46a96b2986878a82532864aa9038983290f325af9110e329a3a6e0e9f)
(br 134
(k 7 11 0x3a96aa915248a1ea7106489293d52587a5c3c505928f52d652414b5939478da7c3a89f92e6f48848c1c3e97d3ea3043e0ea927889153074893f4c4fe3d487a7254a2443d2307538832530f1364194f26cda5450f1525091b3f83a452e244f511a8925e9291b98891284b52ba8d94a4f074fb543552e09b28b554e08d9ca631b49497a8ea695682c9c234b516b274dca53ec1)
(k 7 11 0x1295c65af54152520e8289d0973e9148ca0f05294cefd0b8bd65a50421e8313283079286714c2824894d0e58d070794836d84256aa92a2492c1e22d50fa17c7f3a86f25d22225071ac5f4fa8c1225b1e53e0a99fa1c40a5c910e225d229f7e812a9748cfc8c85f83a7d46bd)))
(br 80
(br 79
(k 7 11 0x3d531129989b489136283192829b90a942b248c941cc9ef55496a4947aca45064a26c39aa65303159c1a0a60ca794c350b07145237319abf414a5acf65282855a6e4a25e4168673282ab1371b90893a3697ad4ab11b93a4a3264305083a873142ca61ac1094bd60e1eb0f9a83067b1b1279ec1c94922a0c960649c4bd07938852d637310b59883aaa52e2148d60ca61ad5)
(br 129
(k 6 10 0x20f292368384bca5ab0d0858da0e608a9255aa8288d929839be1a21c3893641d526f92a4417e36435aa8387acbd073054ec9)
(k 7 12 0x245aa3f487b552e1eac991a4225221453c16323d50f2824a541409e36392c1c2528cdb53a27a244cd8c9ed56fd25a92a1608648ca4545eab1c960e4b5294944952933a9c96a5292a5e1ed59faa43050731854c1e7e5782a49f070a96a8f125292922a983cfc6a82a67f2983848ca65e97a38548ef2f1528da4e2a49fa9ce3071464a494c1d52d511ac16484a5524bb549289290a6aaa653073061f0d)))
(br 83
(br 79
(k 7 10 0x434204734190564aa43d4959497a4960a9d0989b50738bf44360e449232243d65282c1d522228922278c1d7a41478a5282c84bd52a14445127a87ac3e6a1bc44a345490222522c986b542f4f28294310392a0b274482460b2704ec9e0a710c9a18c94164e8986842a6deac1)
(br 100
(k 6 9 0x4d446bd44693a3888d518a293b27608c120e916ac348396141daa252d57aaa45490d3884c64281c6c97a7e4c4712f90383ca41be9a9fa621be0f0d51841d2298c35aa95)
(br 135
(k 7 9 0x850f12c60e6a832cec97bd5830d1fa224f56a889464fd13b449517ab567e49488a5292b5496bd494c360ea927e92a3226c8ccfd0a495197e82a67ea99ec2759a549c494a4a86a328583842c347e84f4dc9582bd)
(br 72
(k 6 9 0x25c789aa8908916383c95ab3f2725198212593b04da78836cc4950a6a54e24d9532583c0c225525189d2a49513a7104a9bd52858389722423495aac1daa1bd5112f4a4ca812be24f55979dd830d)
(k 7 9 0x3f4788f54ec1c9f9124a5ead509d0e2a983894bd5aa49d2960c342be0e58883d7d820f5579ec91a0e2767e8521ad55495f4bd3f25e3bb044e90d608a53065f0307ac8d07af86a88583c3483bd65e2329d0aa42c34d524a519aaf59faa4cf39)))))
(k 6 8 0x146839aaa91466083bb04fe979073061f0d20e2a5aa3049186f83aa4a59cc0c12983ad4a542840aa5aa2d42466742aad829f))))))
(br 131
(br 83
(br 129
(br 126
(k 7 10 0x27466d14609631509f3c962a523617648cc652951452967a25e6696431a9494a36959893b4a62aa125e528bd4a53b8aae4918792753f9792f5057a4fcaccbe524a49fd0494a8250529585429c99c97a7e913267725)
(br 147
(k 6 9 0x18ca69c42867a21f3d0e3554aca4978c1564b10c1aacbcca304b15150a244b1324a14ac348797a2c4551c46493f77a68bd2a24e97b6b97867272913267725)
(k 7 14 0x1731110e43e770d0a1429ea25ca34aca42aa64a74c186a3e4f47a97b2f0e24293a9524acd87879214c14f833aa725252129a9cbe4b0f1829fa8a6c4961e97842c3e52434a2a528517315081504fa3892e1c4a27887d19a9d64c944291af509d9d8c994a56da4343265f2510a7a8879ec85438553d4855190d24b2f2b30f4aca6a2a9)))
(br 134
(br 135
(k 7 11 0x182429533b1aa42ca424e912a5aa2850a136389aaa92444889f2a54285aca1cac90219438b25194889149cf508d2a4de42d6542950a9274e2214d5489191535949cf550842c9de23d421692aac9d832f10a5489dd44c14b95eb1)
(br 147
(k 7 12 0x2848d0bb54a145daf43251e324bb9f93e57a1c5d992276c94886493d42950a12f43197ac1328713c4a9284c1429aa324649c4910e2429aaa14acf42152223e3628e7e6095eb12723053e0855eb05762546092a4ec94d564cbc5787192857ce5625352950850ca582276a1a44bb0a99c9773f176770b23894260a7ea305)
(k 6 9 0xa1c542bd2fa2a2abb119588a9ac85eaec5da1cb178cfc2ecafac850d652a0a92f6b34748d4626249522a32bd6227c60aed192a20e359182f5afce60b1b)))
(br 124
(br 84
(k 6 11 0x24e878ff4a88902ecb4c99397687a55ab3d0bd97a3241cd4295afd6636050a150e5182ea852b4193c9458a522c46a90f38d465af5)
(k 7 12 0x25a9507fd352a23e91335ab3114a1e52a12d8fa44c16acf41e53d304a32c6be356772527e5d81764fd950a4a9ab318da1e05ed949f98a145d8bb27e629508798931668c9284244bb96a54c19eb54a691f23c9facc964e7104acf4428cd6acc48f93f259385da54b123ecd23e3553f2517666bd6360971e49d3890a953d61e9b))
(br 94
(k 7 11 0x1190b92ebf458de6283251e2cd95c9c41515495721823c8ba496572779a8c8c91249de6af27e4c419e3298cfd9a1e53e2830533492a8e571b0e226ca913e1e6569f9c64a49c388854fcfe32444810f2714aaec28711253494a9720a995aa7592c6a4c9e4a1e32f0b94bac458a3678b36330f)
(br 89
(k 7 11 0x58a146693a6319a719dc3c276cd8790513a789aacd2526aa552e3355f3f007ace6a66f82cfe3621d0527ecd3cd5e12939a551527ad51aacd1295264a237254292a10aa1224956ad6492a929cbd61ea925e9d85c89594cee1e05c9ce770f9592941487cbc43cba4a4b99ccee7efd)
(br 84
(br 159
(k 7 12 0x1fea3115465fe245aa951197f9116ab3427244b34ce5d9154944ace48951892b24a35f0bb889592b2bb172a3a389d1eab910af11195db565e8724a7a8c910f38a22cd4e81bd22a35c8951132f11944b35ab3b1aa1c52a192f5255464943254638bd67219c42aed3f292928c9ea284ba428e2444a112e714e87b28c4f88325e724e9c57305)
(k 6 8 0x9f9289d82c9c978a2256522860abb0672764a355114bcc612a6a99a739d8a1256530f141928f5564ff504c62841cd42a3948b128aa115f54cde4dc9d50d060b1b))
(k 7 12 0x528a182c6c828fd878a106350c164e731252359214a7d3d4b93c87e91b2918d423248d11aa182aec7e8fd8d89d9fe4e98cf31e67ecf49289d50c164e13a18d29a8c3c3cd059b8f36a9ff2725225298a45aafd4b86688dbf5429112941636c95183187f9c51acd1464a5aa4952938b24469297e85931a857695)))))))
(br 87
(br 104
(k 7 11 0x1064a52b3920ac10b12748fa96924191f54ca34a89d2448f20c4197627d46952ac6449d62488a12c496a4e955d92f25441ac6721e29f5192f137a0c15830b0be4a52d13b114e506a91674fcbe4bc1d5e2a90cd8aa0a4c5453aa849da4927142cd2c437963054188d91fa9a3d2afd)
(k 7 10 0x1dc9f20a7aa8a21d052e9828d10d93a5af920a3d52579866a0a8305453b053367f253daa49f881286924a92620a66a0d250818fbcd522444c63e92a927d11fa4a8447d22957e8a1254cd142978910baa121ac1828836688f4acfe16b3))
(br 75
(br 104
(br 126
(k 6 9 0x21ca328acd1454399a750cd338f24ea143c8a69e42ee9a43cb5724c4b94ea541e56213b47cfd9b150bb4797305)
(k 7 12 0x41458c345d92d58c3c2733f43c3d673513d878915415727d25546075869294ed54f141487aa32d38aa4789762e4954149caa4719f9290b99dac52f27278b361f19106414a55c92a12aa305bde695968cd4ea3cc6334b10b952a8c5893a51a56721e458d444aa743ba350a28c9b9065cc158221c42a8ccd10ab1252950a907521582c1a7e524ec4893f3f8cc14e327))
(br 92
(br 129
(k 6 10 0xd51fb6126c4f9231f1222c93611e245ab298fa544f97a27d524d89f8fa8c3d525a882467725939314549dc95fab10a9546227e97a16487a6e52234a924afd499294e49cbf63e0acded674dca5772f)
(br 134
(k 6 10 0x1428c885a848dac88d588b178cfc1226f27d2a354a304350a56b2979252b2955882552258cfc9d3060b271ea6a92f438356529dd452a545630f)
(br 94
(k 6 9 0x96851cb482c56160bea30c248a2305548929742ecac9f7ecfc25515a692b7e82c692f32832b92c9c54892a5ab14be32244f12c5fb0f)
(br 89
(k 6 11 0x47d2f2550501950e58a0a71968b14162b0b16282c64928d5439624e49f4a85c4e27d82bf47e871354fd4388c9fb1f4a9193f5630f)
(k 7 11 0x43c7987d5296aa32c67e94193c1443d3627679c9492c164e27f15276176d528cc65654982cb61643d2725f317ea548290f4a867518f316a43cf36a9ea0ce7d3d48a84d96b56b2871154948379a5495a8e21d294f895489e6a325613a714f87d2552247d062f68379c167ea9)))))
(br 89
(k 7 14 0x335311aa950914a8cd789c498a6e08ad654287414456627aac692464e24dd0d262d54ac2c3c4959284a49e9d3c4e210679a1c88a2acd0ea41a55aaa919a525428c93b928aca7698c7d0b4abf48f81d5ab2f47d52284439632523e6aa55fb031294b423ccda9a1b25a3866a763e494f53c49d12a5aa4a711593d50e4a91166b55522922752b3b7e8872c454cd58fa549d84aa74f112ad5a3b36330f)
(br 80
(br 84
(k 7 12 0x40d0f13f92bcc8a9ea1fb031073f3a8f55a9253d53a244f52069f8bb596aa1c868ff1e69d9fc1479840a1a7f9c49fc949f97cea3d56aa30438693f7f8544eaf523e92a1a916a8f54ea547eaa2103152a32513a6ac667ecd)
(k 7 11 0x5d9e47ec147f9aa3889b9fe6acb5158584e9ab317ea548a9154667e878c12c4519594a96227e0abb93c3428cb19693112b0d13f2510a609aa92a6c2554a2950f588ff5d98c5d925589c64ef921a9285da6216a719eca4354e30d27647cbb31937259393114b490da2950325255fb03))
(k 5 6 0x7caec4e9527c8b14be1b0f1511d65e87894d1e3f03)))))
(br 79
(br 81
(k 7 10 0x751c4890b8cb52b1830d9387d17c8f9f9bc49e561765f9f8acc7e06790792051e4a95221ce2b50f246846d1c378712551b2912a38af5058d91910a2e60afd172a91fa455728d9e413d1e8da367e4350514a214e22957211b294ad9d5110a529294abe64ed1)
(br 93
(br 104
(k 6 8 0x2348511a1e45f304ea1e50b2f1825c88f1f449cc654a15422e43b91e5cb051b051194a42ac9c94cb5e61fe8d9e50a95)
(k 7 13 0x23c6491b5a9c443d1b4150ac107f9e240a4a9b10a633c84dc949e4fc94c0c81a4e60c345155181a4e2a67f259793f4b44c4be3bab31b23c286acc6cfd9485f28649eb31b31a14f34a8850ce9f925938951fa54c96372b1828dc360aa1092a84b53a9e6137033c8d50beb511b594388f09b3cb552a2368f43447cfc46b060ab9))
(br 129
(k 7 10 0x47d52a111b1e63eb916a609662927aca45155260c346086754c95421cc4a5aa4f19c5e89b3ca4c355fb1f5ccbc5496a598673047e9e44f0d53c8ce5498c2d8b527a1d433d0bd24d0a245aa3f45cc9ce6142b32e4931425e9735913a5cb549e95)
(k 7 11 0xd59ea0aa913d7ca94c112f4161ab90a9294a0b060ad123e4290e252a10a143c367a17250c7c489270d08d2a526d18282ba1c0e2b3122b921a54a8442b45270533c6c21a54a922a6a992a844694ad135926284b9166122d5152f50f2a550cf4498a1344d72f0e26a9274e90a952d8a123eb923e42a54598d6285272f16a21d5259cf4e70f))))
(br 71
(br 81
(k 7 10 0xf91770312540860a36711ea818684350a7a9c41c46393a17257c821a433891abb4aa842d6061226f06f938fd8dcad034a93f4ac95a06795eae4234a52e6721830514a950deb9489393343892a4157327798b10e2bd284464a2af4e2650aa4647938a148d9423ca541ea4f388f34aa3576d1)
(br 93
(k 6 9 0x9591a950f24291a17d1b25a8d99430a352ad10b1819f20db035ca6c414ee1d529819f219a82bf441a35a24b4fd21a4a494c367e24c489d529958ac9d6067106d21a4a6567321a352aa1)
(br 129
(k 7 12 0x2e4284b928ad43c96ab112a235625096a608b92c4a13c9274945c9ea2e64f2f3353b0f049a3eb93353a2d5427516626cb15c9429112a284ea25ea121a2564ab193858a844aacc97962b97e9cc4d9723354a2e54267)
(k 7 10 0x50be4bd08cb354ad10b54391966acc9e90d0e248af452b460a2f44668eb31194e54ad166c6c82ab25c9254a4b987882ae6361630f46c4e8ee565058d91b2761ea18690f0c69ec9df20c146e0a4651b66a947e906256833ce4e1ea9da7486d6446692cd87ac5a22a6fd13d4a89d4b4d1669492563e2771f7ec3d6673))))
(k 0 0 0x0))))))
(br 127
(br 83
(br 106
(k 7 12 0x19af9232968bb8da543593f4ad4628c51c9cee44c3ba8ccd7c828e7f1921e51c3552510cd2ec5da5c64942989ce322553e12e28ccd254669469ed7e7f1924e5c8cd8cc55521357aa7b0f050cd5eb1b7c819d424a9830f0d64a881324226be91285464bd83278698c2862a225154f851c9c4c4734ac6e56f3)
(br 96
(k 6 9 0x43cf524f051422144150b517ac8421e4e6369b7abe48da2abd095c3e862ec979630f4d85d143210ca318ee5ea8c2f4cab117a36c164f0d)
(br 121
(k 7 13 0x4ba8633272623f8e71b1762ed361eaa19a83fa1e579762bd2e7d05d4b9772d8c91913da69e498a74af93c848a94a2949aa42671fe360678ca9490c561e454a55da7c90833cd636464f54b89512a42a8457a3e93c862aa922a13544cf64246e6212d4c5213e92a42c543393157a2425e90d34ce1f50aa506328c1250295a692743cba42a5e32bd)
(br 141
(br 66
(k 7 11 0x4d450a5428657050a9508a14ac841fc9b4a8b10952c6567126df21f32b26d7b31142529292ac4acbe44d7d2a1464aca42f94305548512944f64298a257b190a11fc9b7c89512aa12ac23543054f84ad3f20e32468a227d432927295c1552f5)
(k 7 10 0x1ea794845dc145d8a6a6273262bb958c933436aee4295172448893882959a732bcbb8caf41945da56623347f7abe44c521649214545d9151c5221ea9ea55933f5484092abb5e83197a2ed2b3117664bd5f2a3))
(k 6 9 0x252814845d882c85929527e82aa44c48cc84f15daf49fa2a3b87713a637c8bb13148cf9939439fb252a20b233e5152328a94982cfd5339)))))
(br 104
(br 96
(k 6 9 0xbb1274de1e11aa15dc844ae4e2433749d770508d908578d8454f337878428ea52c14296428ad264e9f0f52161e17721a8a4e24f150a126d77213ca5c44905479131393bcdcfe293274dc90a3e16af)
(k 7 11 0x4ad1c52c9c2e4ce879762c4bb0e2770f22aca56699e8e20a6d3e482a942869a4ea548aa0ab91f27193a3c466362533f879052244e883254fe33a964e21e8910593a953e0712267e2ed270a53f9522c4e33f82c841fe7e256530f1767889d19c7112a41a164e87c652ef3))
(br 92
(k 7 9 0x2960b270c1878c193c344163649d46bd1aa6091b4542f62a5751896a2ad5304455aa60aee6e0ce5dbcc958f144a8c368ea79b544161ac193a7c13f49969e2122952a42fa7e720678ca7c49c9ac3e32bd12721a3ea97990514682c358224f1943451896c650d4ad348abcdaa97)
(br 80
(k 7 10 0xa32ec49d0f6a92760c3428cbb21b276083b9c438c9c4dbd636f91aa20b0d525823cc24f2133b061e4acf90f9939dc1c4e6570f91b4e2678d827a6d47c9c4c4a590931524a593bcc9b94993b05769f1461dc0bb1f3baa5e623582af21a958955d890a5e9f24e14690d3616f96090b13f1f10b7c91954a1a750a37ca1b4d6a9272571911f938bb8ca7c8a8778c9278faa5e697)
(k 5 7 0x44e36f91216084ad1e36354c15da7c0bb79c86ae2ec7cb54c1a592112b7cb061e97)))))
(br 135
(br 83
(br 122
(br 121
(k 5 10 0x95409625792e548b142c64a689d2a4a159cd49a9619da2a27d8321)
(br 96
(k 5 6 0x42c849dc344e53a42be49f06d819392731b7c93e9b)
(k 7 11 0x58acc2cd0254d2a90c64284da25d2a4f82aac5673516686a4251d4d8c94d13a2c59ab39a84e84a9c59b357c859a1cab0b18692b4d0792866af942c6c19a5d92f194a825d422149740c656607b4bd0e2a325af9199dcfd522ec44a7c21c6d1135f4ee7ea913a4a8734381065d4e98d42b39a94d2a24be32810a98d92f8ca861a4b4a909d3184ad44e213a6350cd5f2d5)))
(br 140
(br 137
(k 7 11 0x11b3cc8a846cbafd06744b567ea90858d9fa54c42bccfd8aaf4a9a8e25e4a6a615290d043391335afa16364ed2f7e8a929457e4278a744ea5a9715346cbaaf26a5265e9d91ba399de60a99e8a94b6c22a6825d15f4ecce4ecfe890a9274854086750cd5aab3)
(k 7 11 0x2235315e95c6cd52362249fd7daaa9033bc68e889fa57d478d88f25c4499d2b067508e3356aacc24b53888f17e84a966529134d8daf43354a214cd2f4a99f8cd0cda6a52959593f4acb08ba95a92b37e88aaa4456a6bd26aa488f27642b3798950cd8a92f08933b367ea912a9a82a67e86cbc33b36be0cecd41acdab3b2421c497bc52b7e897bc478c85e6254a8c35ab27))
(br 68
(br 147
(k 5 7 0x242bd09da6c0c9f22a3c66a18c9f90bcc4f53e95a1a4b50d7cb545257a81855c96424be1ac1)
(k 7 11 0x2ccbd2427cc6c0c6f15984febf25549f2d512f86a423e50d0d539cac4aa2a52c86863566b3b1e6236873cdaa4ad210c195a432511e6ac36be26c5583c9c57a85242f3a18bd19a42c6c50a2a90bcc152873344f636954888733542d59ad644bdaa4bde61e72100b633d05ab3f54c96be43479983213e6860bd42c6c52d2159a2af308dd7c8712d33bcd527cb566b13))
(br 77
(k 7 9 0x2f44fae413e795cbf49292a7c9c45497a25d2a40d72869eca48bd4e49f928f986a1440894a04659793e09f132c57a0f3035c84a52f89a74a6a525e8818a9f48986d2f65e2767d589942884f32a161ac1)
(br 50
(k 7 14 0x4ed291fa88c54938b98885c92a4e4db3f2527893a4788133a944a5425cc55fa102fd60c0c2e4b125559928acc944a9425cbcc50972d59a89fc952b4d5293ccaccbc4a549508875ccedfab322212efd5c889982fd09d609c64abd2224b5aa27ac107331b5542f92b2214f1564b33e6361f291031be522a16a93b25e4ae77431439e96997c9d830d)
(br 149
(k 7 14 0x1e2fd0e6d51aa7e95c505fa929ab5f2a210b51a6a2a2f4b33e4a50f9534e666976952163617a55a54b9888b9284cd11a4d44b977511f29faace29508d5092a94aa5aa284b960d6427d5fa69fa0971ed2b4d3e5aa57d8327094a45fa25daa2c294bf4a69f2d5508555fab15c88525e4ab561b3b)
(k 7 10 0xa53047eaccbd0bd4baa42a4bd9f982710bd4287149d822a42e92742b05ab0d0cd92860c34f92cca9428fd3354a1667c97421566cd6aa842a67e40cbd529821524b57b3f17ac138935294d510a52833a528535566fd094c6d0a4fc96be5aaa9509530ff210f303294909e6889aa252a17eacc8da227e87f2a5ab3f12d6abe52a41)))))))
(br 75
(br 104
(k 7 11 0x25290a75062544ea16ea57db43354a23d2a42c644f86716266a749a9eb2d5993513a3d48ca565b392328523311b48833c49aa3426f2d9a9fc274fe8faa67ef313a2e4f26692f1e433a72cd3a8789c54913b1307932ae66a4fc9d428794b4af2749c8fe23c9f4e63f3f4a87b23c2e50e7926a6699c8fa4eaf8abf44a62a868854544ebd64215f371eaab2e4f2c1)
(br 92
(br 96
(k 4 5 0x92a1a3f5671312b3d53e79)
(br 106
(k 6 10 0x3cc1b606435034fd520a73f19d3e1b48319d668711925ef54f9e45d92b1952256495a528cdd4496a28881fcbba8dd632319f8446333f29b2b96846cac94c0cf295)
(k 7 11 0xb3162bd1593f9ea176329502e92b3f548a929e9b5e95126e0617ab112b85a329547c44928b34d4bd0659a976260ce4ec9426d1333c544e97a599950e2cc4eaf562136a79b48ca7c454a58c8a632af4f2244792745ea562ce328f4abf4ac89d125449eb3f549354542a5124dc9497a6b195e83f4fa430e29d25e8999d66f3)))
(br 80
(k 7 11 0x40c18e9a94a54434c64d92185b048c89b98dea0fa439194a94cf54f92d47c329c42763e9b1e28fc649b9e30b5988a9f4cd0f12e92b193d433502788b34fd3b2554bcc23266acce20958cc7c599f30b3188cb34f154b5406740a1d1359889c9515549533542cd2ba7ca52a2cca9354949aa95488955281273f338f157acd9afd)
(br 89
(k 7 12 0x13a710754953a435827d09d465e67e90d60c4c0ca2a51313928c18692f1fa13b4779c4e325d2321f4bd7e8789f43c632b5798aca25192a5aa870c1868918cac44bd3542c968fb1947857a45fa5647ecf54913b19799aa950d53f47ed252a2a4388811c5e66a88978cd46ac2cfd928fd23e3c68e8f106275e2d58cb3451c9d588ab15790a75e64952d4852f10a4e9629b12558c2d82274a9305aaf5)
(k 3 4 0x27552f30792c502c1)))))
(br 87
(k 7 9 0x1fa9508d60a7c338679f93f7eaa429243a6f3f4783da1c43a4f157e84be17370834fc9d82d1126a48f59288f2449d24e2624d9a4bc4ac2c85b066e23e2f4b585a3c3f8f185bcc4891b4a94268bf50eb3)
(br 147
(k 6 9 0x3f4d51e67e9aab90b9798a0ae5aa8927af91fa345e6254b96aa9492852d249bc9442c357614b4949490a5f0d339554dc8a94b4914a8368892a1a68cbd72c1)
(br 67
(k 7 10 0x3e4891127cb44a5a2a26a8abccd544ae48d8738fa1612a5cad4feb323e1fd922163fa556a0b342c6c59bcc59912d5508d50ce26cdb151363facc8887f6aa2572152f33e442acda3590a159851df31b236bb478894543facde6224f92cdaaf5)
(k 7 12 0x9297267236215a25c8bb47826e529aa9292a84d12e4ce7907cc6d0a0a6b96a849529acaed1e9505719d723cda235494a5af34a9113cd1b9e9113064214a59bcc254fe122895cb546a9e6354f35c8f9295a2571425c8b9449a2354b9358f929444ae4d13c99c4a521243255097268b06b2534455768f29a50b544d94d978630feab90b049a8c190bcdeb37))))))
(br 87
(br 147
(k 7 10 0xbd3e4329461947779a54236789dde660a24548bb3cd7b191024896292844a44448eec95185e9948960c3407786b051a7e89fc94a4a7a2268ad253d20a3dc667efd54a8412a7fa6a725342569a9f09f4ace54613a244ee27454b350645505226755099c20b3f4192a8f7e848977151764f889c5441c1522bd21613f218a87720e0a899d48281bd0705aaa72284834fa9582d1)
(k 7 12 0x135464f911979af4648893d444a325d79aa47998227d1a7e844c124fb059fb247ea3617642237358a88724a4e8ee5d9fbcd52a1152324254a78dc650b478a713a45521b19398dc644e91f0b10e28453a743ba331b2eaa5e6608911225498219a81306927d047c65021944ba3d229503dcf51922666cc67e3ce92a17eacc7e9824649ca8cc110e4ba72fd488873053ed1))
(br 129
(k 7 13 0x1634e4329132727c4f8929b4f91f25991219b5936cd52226b3124e54a847c8654e64a0e72750a441f250c9ca9398b69f42c6c4e87cc9c44cd4ae1394aca44ac6c4492a9d64a8c489929c93e29b2513e36c164ec10812c4c15ca6220b494a5423049c866a56b24a4fa57182159399c4851763624b292e47e51d1e6d488911664c4da71236a13053e28592fd)
(br 81
(k 7 10 0x24e0e693a2aa18dcac2571b8aaa45c8b9274c1939674ae36bd0d54b91225c890a18acac4ee72919133f54893b5498c6df29125214315486366a866895d7d2b1b24e8ab55f202ea867ed527e7cc6d52c9)
(br 141
(k 7 13 0x1394ac9a885106f58c9314d512204954846acd672b30893d53a5c94a2626d0b6b33890a4858222b356aa7c8c9ea929259a89d909358a9531eb471ea4aca5059faa42462626ca0a264e989eaf90cd22aa91426688cb3522b30b39289d2a4952f9429f9a88ca7c12b318cbce4227c8a905938d51c63225e52d4d4acc5fa45552a122a9886a95695106bd8c95217b317eb36560b154c95313d5f273)
(k 6 11 0xc1355191664be56fd0d59aa320914ace5fb3f2422267e4f8274733daa4bd08f52a7dfa27ea93e49f6a92512b39af49f6092b27c3057a90a569726a46642274c11aaa1959cde727)))))))))
(br 127
(br 104
(br 75
(k 6 10 0x22e27f0f08f1743a262349f4aca44693612b3d12b2993c146088f46855a54a107934ab66a07d4fd453f0bec1938c12c5372104fa54a12e4ce0d23ea2f210854fc9d0f3c92143d1719)
(k 7 10 0x12745c2a6428c9059393d0ab90d962e6d41c589524c9195688b4d88cac4be12a23d1aab054693059faa48ca0ab136882aa4b3c9d1983a1c4de6a8c921133050953890b190858ccc64e20b5145c5560b27296254551e64f19839291372113793c15829f))
(br 94
(k 7 11 0x12712d4d5e20ce9b14b3d9082fc9e6295019c8f34a6240a569a12a4c4cb214288525417d2a6325e1e3234550734a2c4a8952fa7ce3192620e642865458f2a708b4da5e4241c4287d1a4a53c85129516a7122244d20f32197abc484f245a5e32ad)
(br 84
(k 7 12 0x27d42f514590a925087a9398ca1d7221d5a3d448683191278c9217ad254f230a14d86aa1c9b5c89488d9aa4361568a12c42e6c2509633f5249fc85ea11a4f9aa56a1c469474393ea70ce53a4f218cc549ba921aa875ca9414146a1c8f5c89fc5450cb62f07)
(br 139
(br 74
(k 7 9 0x569eb2106d46d1e53cc4968295432927f219e8ad15a751eaa198c9c98850c867a568a10a14f91a977acd49c94755e622964f963394b60e27c56a1c2069a9c95a6aa9d4a15f5b41c6a9638d24296a8ca3931a9bc52f19)
(k 7 11 0x4b8ca815a8853554b19192528c92447146838ad4a53053ef52a61fd624687d22acd11aa54093553d0710a5a94b3d2a29a80fa6da8cde42f50a552cf290963194fa840a752cf53190825e628d3566a263218cab41ea8d949278a8d515a8d1aa8127e6a49c58ce632b9))
(br 144
(br 74
(k 7 11 0x13105f294ce938b127d2e4d52753cf40be4ba866a2bd3f93bd449e624b843a347f52ab49b95f25ca59e8970ce4ca969205fabc6e629b1574389f2be4e54c6322d274b82fa7c234811a4cec92722069a56a954f19)
(k 7 9 0xa9a949bac44652ea12628c92e26c978984bcd66ead0a1648f50b2ad26ca995352e5f1952a9c9b852c649194a24e8560bd54e4dc52cf4456929ba6c9392349d4e54c306a21fc8d9fc166ef505f2954e15f4d93c65429f))
(k 6 7 0x1eaa71154da327aa544d92225515988978c88da544fcbe4bc15eaa11ea87a3625e3226cb3a3687c662ab9))))))
(br 131
(br 104
(k 6 11 0x4a4f120a8f13782819d2f293c52a9f20a588952c5054787514f8ca4e9505d3064f054fae48891147b3423c9f93a6227c8b885a64468cab1a490b2f88bac4e229aaca2f0b4aa3e5a27e93a7e52f5)
(k 7 13 0x2526a92f354c64fc9ca12b4f52e48c82855e669eb5142d1996a2a87acc2bd522bc57aa55a1297aa1c5489585abd660328e2878ac2c8d49c20b274f8979d49f5792925249e83154950ea95ccfc1aa953f8a14f9254a49790b4abc456d155e2544a8af92c2c479e2a166847cc4a1ca42c49fa885892a8f85cb5ea49412b439489f2342551e5653f0b98c557317))
(br 135
(br 122
(k 7 12 0x464465aa9729515304a91474fe4a1628f3565a2648727d5310eb913f1b3566ab31372cc9529e5a25cb3928a72e69225a950b396ac6331708f2e446aad2ed114129caf3291722e9ba7c60a9e363049f2b460b4460a9d5625cb3117a19179fc551f21)
(br 137
(k 7 11 0x5c95b153048aa4b3f24ebd22a608c12955b2104a97256d052f43acc90878af44666a0d2951f4ada0c862a2f582354529ab6126a7ecf45e94a2e5ab1959a9c2c5422d55a5c896aad2a464ad5e89910278972931fa8ca6a5e9143c5368c9a48cac5662553526a471e255d95a297)
(k 7 11 0x2c45745c454b34aabc8b89a8bf152953e59a1c236b353d425c92d68827a7f25b4f8b966a12e55ecd17a68972244cd2e4d13c8d1968b95783554e5cc5d215285ca7c50cb413ea12b6525cabe2a2e4bd1365295b213458327)))
(br 139
(br 87
(br 83
(k 6 8 0x5692abd295532628c972568654a9a43295a648ad2557a49cfd15b1952cbc8a825a54ad529154c523175ea8d)
(br 92
(k 5 7 0x2a48d12e609398ad9c2353e1b52b4f0954facc559623d46d4689511acd2c62a8f)
(k 7 10 0x1130f1324ee42c7f32c9421d4a478cb1914a5496246bd43c531a78fd2367a2aca7bc493a3e324c5212c5ea950a51622c69f3122a469facda4894957350eea524294bd62623ca9928468fe5308d338a52ccff4f11a4f88d5588d25cba7712e13258d3ca78b14a686f58aa3d2aa1166484795e8194f143acc5ea964a24f2923c11b454b925598bd2cc7752bc62611b2122a456528dcc442c8d98bc52aad)))
(br 83
(k 7 12 0x2552f11e4f919979cc97a1c978a956a32b9262928973044a92f27d42a59e92114a5ecc4c15686d172971aaa58cc9c5998252aa6254bd324a5348a5468fd49cc14b5aa29422d4a6914a8d1294953178a5a60b54fe25cb34784f632a8982fd142182fd9ea332d0ad60c9e5f130a9a98c93491a6a8a52ac4c9a4988ca55a3498a4e4c4c196b54fe49d1e14a60c84871495292160c9d3ef5)
(k 7 11 0x12a59982d1078a2a7ed3c60a372750a9449cab3552e529824842952794a562a1432946c8d8f250c844acb4c1688b12545a9425892b4f21d66f511598a4e1665298253252938b129c569e4d475255a24e53112f278c8244db294645298258c9c92a4e94c55eab9)))
(k 6 12 0x4a51b2e494a36a7a7a7a97256cfc4bcc994a36559dc2ad15294ee22aad9faa44aa32455194851b56af46088ac842562a4645f82ca417e6b1b508828f52ecd5729f))))))))))
(br 95
(br 105
(br 137
(br 86
(br 127
(k 7 10 0x2bc71484f522b0b12e4861633d760ef2124278a63173da5427694a2e7b5b88b9ed9ea90971de16bd11a1317b9ec90a1a4346ac86768bac458af43f52e3f66225e978a897297317badce60f790878bde2e7b115868d590a2eb12628ba1a90adc97af4fa8b)
(br 87
(k 6 9 0xd52f44a9661e2a911e318de3b9173dacd3223c9712e454f11fa88cdd1e5724e25e1a25c99789ed7b0b)
(br 62
(br 94
(k 6 8 0x25c42d2f3719e3d9151ee93c94a2aab1185a3c3496245d23554f622e5e545314bc12f27aac46170d0f69784bd544bcbe16f1)
(k 7 11 0x5db3c85a2e1ed6e1ecbb67c34588d521697c343ddab173d84ea5c3dd2e504d544c0c4ba2a6ac84289630d5ba2c8b90b06342c5c42e2e9d5883c53a4bc85322ec6aa64869ed9e24b492172120642e428f1163d88b8187744617452063f51585cdc45845c0d3ad512e4c4aac45125890b50c356eb307b42de242c3da168f51481a173707b50c356e1eca8a822748f88c0d9ea9))
(k 7 10 0x1171668b9ec598c611628567453562eb108f3788f25cf6bd097458a0c557a3546925ca159adc0f68f5e87b1a566cf050a1a7b1473dacdaa2162770d4a4f6a91474be2a8b242354c250acd6e1760f74323e47b56420f66ac861a9516e2522864a7b7bacd9ef5))))
(br 93
(br 106
(k 6 11 0x29cb510310e4c6af0d7fac41f236a1d66204909e298accfa14767acdea9909888ef912f11cc22ae979846725acd0e3d88719d9e28697a1a45e6242c859491b4972f59a1c9d9fe3fd0e8b9ed6295)
(k 7 14 0x9721a4ba140f69578898a1cf92630304a9ed43177fbf48690d3fd36c10b33461e49646021a62951527d81812e927d0ca3088125a55662067d2cda2879789510249531789f62e12e7d0d17e868865345668797cdc9887d21ec293888a1e6e8f2223453197bc6161a21f28a92e2ba845acc6072f081cc52a12e458f6a120645cc5a2fd7fa641ea995a925445522067d0eec149542cf))
(br 135
(br 106
(k 7 11 0x21e7e9513f18d4e14e585354398d42f91ea4e92a0cf2da1d43030a12650e5bacc3e99e61cac1dc2baf590a52277593d66af9508852c52a03fa850f3b0854a9434713221d42cf10d42add667b13b3d90e30c870f581add3a22a7d21a7ca1d4e13b59a1d320f64c9213e5eeff2067c9fea393f455031214cbe6768728e484f97bb0d428b)
(br 91
(k 7 11 0x9909928606cf4fcc12cc11a50c343fa74fa454f961cac1f61a49418d3b3ed851e3e4455a27cbfc7c88559ca44bcc63b93f0cf428fab39dc35427b10d5890d6088f1a244bfd324ec994dc929a3290428fad1a187d449f2ff1624148d68c355243490a247aacc1c5eaf91ea4950d3eb053a8b)
(k 7 11 0x84ad440881a88ff58a547c966f510e3e4cf9b867c0c254b543be65240dfea10fa509663d89b1ec8b7fb442cc949ed234c88aa858667c946791e30ccf4e84a87c87d8aa2da2b12064d49ac75f2a17fbf44a56608b7c9a2a115b978619dacd0e3e43450e4590310a36b448b4da85fe0874e87b20659a1d370d5889d2843b90e40a9c40a6d9ec1)))
(br 142
(br 106
(k 7 10 0x8129c81a6e1ab5086a2d032cd36b124a263172cc2dd822dd662dd9f033e9431ccb340dea9d20640cfa2cd037aa644fd174083dbdc26bfd0d0f66190d4396445e164b45843b04cf8191733cb70b72669099cfa1ed5e1347f1fa851fa6743c2d66a1)
(br 91
(k 7 10 0x4e9427b8a10fe43a759f0321a61cac2cc7c9a21f267d2e2eff5090d19e8ba5eff549ec5387d8b8c38f838a750d3d4589f5ee30486cccf70f92d32f548f93053a4cd6dfe8b09d3c487508ff3c5a22a4285ef0d928b32a4d126e9fc36230b)
(br 76
(k 7 12 0x369f210a9d3c5661ee5491733e06162a5bddf29d2063dd523ddf2f1929f41f49b7c966818f71ff034292f5a83e4b312f033e994b525878a8c97216af20659a6ceaa1142909033e5371f281bfd82f513a78a2e22a88cdcf1858751172f0aa2bcca136a13abf5fed1)
(k 7 11 0x10d7b9ec8713a27492c5d0324af93e8855088abfda2fd092a74fa86b0440c3e5424a4f154bde4a21a850fa42aa49192e7ca74b58881d4e2f91f2b10c63a90e7ca843fd4228d3ad17eb0c24a715994b2cd464456a1f481bd44dc35824bc434ea81c954249440cfa86c4552cf))))
(br 149
(br 97
(k 5 7 0x44453bf433d42d514eb72227e84dd16a16a89724a6ac9d46344a91d486c156f0b)
(k 7 11 0x3542254e2148d50adc3f4c114e51b562e28c8f4452f06750b5488a5e6089d519aa4b67897a9c8ba766abdc3559e2750d13ad57b92d6e06347aa4a309d7e982b126e4bde212eb31e2a33a9310f168bf459c9506990774c88322d6222d4257d553dd172323c5326f51b542750d4b90d3554625c992a5062744161aa945ade167d1fa6a87523c51b559e9b))
(br 65
(br 170
(k 6 9 0x3e4b31eaa91aa3c511549252d492aa5f2c3166cf0539ef3b5b87bced9f030f940dfa3e5036abfc4ea6a7ca1a2d4a92f4f926e9fa4f0d88844af5fa0999bacdab0b)
(k 7 10 0x789ec3f5253eac4d507d7c96a59b3c2cca97a8d53eadc5893a44552c3262449f23e4a2cc62e1153e47ccc5628b7ebfc7a8b0ace320fab3132f925421d668bdae622f4a2be51934622344589322649d688895ecc5fa2cc93af47a9eea9117988589f5669d22e59b564b0b))
(k 7 12 0x304d53f47e9ab17132609fa6aa2c304284a93d8992a516b7355ea4945b0d55ba2c254bd2a44c9e2f9928f114345909ecfa2a43b9213ea8c1e3253f47cb54f6a1618ff30c23d1167acd36f70d18289d3c6320d14ca844cace2a2844e87d4d542d17e8bd346222ccf92f4609f2264b759a764a2551709d9287d4852550be48ca222862a90acdab0b)))))))
(br 122
(br 133
(br 106
(k 7 11 0x12d2771959a04599073102555e41977317c8a4cb53159a6423a9712ec7388512cc4a830c9d1ac798ab4b483e84ba392543acd3249449567691672d4eb0487821e1e5f9f89722c9bc761a4760605d96c3df2a1)
(br 146
(k 7 13 0x98abda2991f2a11322cca928421d3ec19a82ecda9910a9f0a227d82ad1373690ea1142a98184395243c9f21d428506190e438a8f6956889ccdc5d8a92853f277ca3c305324c4c12866a48cb31333114249e922dc9f36b060627c98a733713f277c91d30c991669f68a741527d0ad2a4fb2721d3ec7)
(br 151
(k 7 12 0x152b71317ca064dda259a64344a95b896d253216ea9115549f25988d4dda2990c751966c19c9d413ab72c27fa66922a4a10a17ca644cb066f0f08123c7ca764e13a7120a3aa558e274a113b055b8989c443a858210e93a3c38a753708f1f4a17c91549e62ff4ca7c4de0621b2721a638611c4c1285fe4364f4d10da79157fa4e754f90d24f495b859cc532ad)
(br 156
(k 7 13 0x4fb1c389528ca46f72a62629f4e898a7d8e27cd1a7c9c1c52e2558f1f09b9861a21e24ec72f8ea6112e7f9314658e714f859cc532ad1465684364e831c42b61b3729e93a6e5f13a38a1d3e23a3464e98a3e83049da2a310e7baccfb490f95acdd32c11f204cd566247c0cb34355a166869f22ccf94ccc4989f2714e88f91e715493747d0d10d4293a9f1324eacd820ea46aa41f66e7fa65a2b7)
(k 7 11 0xad2921f4b5205069ba64918831c63e23c2b51e86a0c719389ba4e832627143850cdc568ff50c9cbe9f1525095a1f299284a9182509329f1274f95245ab449d3ed17f8a4aa4509d41a46d1f4759b8e29f0d14c8969c4d154a0c9b8a993ab51eb7)))))
(br 129
(br 91
(br 69
(k 7 10 0x4fc8a91561cdc19e60d4ce661c7c263210fb159b9414c46099f398fbfc4be924c9533fd0654c305ff1f0e24c8714696b2f8e92f1cc4dc7d47d2eff56d2c33e4233e4a1ab251ef1d9f87133ca797dac0ff6088d67c8446c56720a76099e3556721878d10e2689825d8e838a34b31455b3b)
(k 6 11 0x389830f4e93223d420ea9923aa1688992756643450c54b3548509a27f10f38a4a68a4c54a0c568992a62a4bcdc973b))
(br 106
(k 7 10 0xcfa18fb2114393a4623d32c1043d332f438bb4f821e8790a659eb313e2889d9332124c30a7d2e5994b1673b0ee4ba4ebb67ab490a4a4dd254d89327ccf5688b15b90cee1e4ec33eae33e875b1829f94b678cf949434f642714963aa1)
(br 96
(k 7 12 0x9d13a2ee6e87176ff24e4dc3890692ced1e0b590cdcf704b43c9c2b64e8ebfe8612721d3a2761e3aa8493a6e53ad4ad97a4c22c93a0d3a22d0d2754e22c86a1c24c8b3e8753fd0d43c7542568ad5db3c4bd4e21e8fa753723e9bbfeb61327923c8689ba64877f87147ad5362464792311f277fa15769f)
(k 7 11 0xa911d4d9766790f6189b4fa845da3a2844dd76572764623aa16789b23c9d4f892a1c9710e12150c566f0f0a12ce7626e8706d50bfd366712e4d966509d416a5095ca74da7e5e990977f92723c1de2b4309745cbd26274adbfc47ce67fa5e974f94b28659cec25c837f92747aed9ead))))
(br 127
(br 96
(k 7 12 0x15a4c91d2b4bb98d6d1f09d5b9321d4bb67cdc2b6964cc56d241dcdd1640c34264752ee2a1424ccbd230cf1d6973714b3b917438e89909b93a74389159ba861ef911d2654221e8ea656ed131c7b90d99933105388bf4345843a0a7117c1d55a26a9997d427bad868a1a8520a26ef94cad53628468a1a136a191a15769f)
(br 106
(k 6 12 0x21c991420998e9768b27e6208b9dab4a111687a66462845697687a559f2109093b989ed5ac712d15f2750be446895348a214446ced230bb4ab3e4224e4cd3b4b8f9a5cdc3e4cf87a55430d)
(br 91
(k 6 10 0x7caa4d11f24f9a21a35b549ec4c461418e24549968a2c47d5a15b194849cc55522a4a18684c89d3892f50c75f21171d2848aa3aa968d2c2648aab6ad9093953490c555243ca12a5a33b)
(br 86
(k 6 9 0x15b3da7c22cc228895679334f89f33d430d131093cc653433db1c1ed2a459294f9152d53208d1a57616a693da559e4ec2467b5493e45a665f21)
(k 7 10 0x10f5a85ac5459cd7235485099c9745c84284ea1b4a9152631428b8e8a187be4454ea15e54d4c8b8e811a6b54d249cbe51587b445ac50d6cf64c4909a3234548aa1e91be5369f1292663a4c486b3c38a1af90691169998a3e19e692061a0ee40d0df2b512e9189731e2a0e3437caa672a3)))))
(br 123
(br 135
(k 6 11 0x31cd53d89b6086a9ecc1a9a7c1ccf6b71aac30f64d80e7216aa1a7b061a85aa8b26e86cf0ad3053a485ab230c73d99e10d3daa4d15b82859e8b1430d31daa16ed131d833b)
(k 7 10 0x5999f2149c4ec8c4e9524c93f2509f8fa76b709d9ca4e27e3e27e46c1026e46c13553e48c91acc91a7609945c8ccf6ac84c756c242dc4db3e4e0be458c14db3c6ab0e6623a5364eb7a58cf0a99cadcd52728eb042a56e67ab6770d))
(br 157
(k 7 10 0x9bc843db44b31262cd9ead04ebe450b44b34384793af924e3e66e53c34c74989d132509024ebe44e9422054f0d67b044e84eb061a11f2110d9f9b4b0a1a7b549152849908f4c942c16884c86156a3c9d59adc284f6368bb67850b3d392ed16116ad14e33d2a21d3729d16a18683ea1aa70c321eba29ce693a85f26384cb3c4c9428713a50add66d5)
(br 145
(k 6 8 0x93d6d25274ad14e4d89b17621536a78689b4eb042b6a11429515e993d8992b4a119e770a167a9d1612b2130449ca790a6576d5)
(br 153
(k 7 12 0xa13449d31e4a18e7b2ec4d51e63a6d820a13da1daa11ebb1ec2851e5350560a6ea69f060a6d3e26459b5445936c143854a1c93d4d0d15ac73dcbc6ab0c1ecbb6a82ed0ed559822d42d5116285764db061acf)
(k 7 13 0x18e14d639ed5a26c872049d31d820a1439ec90982bb6a915136b318e569aa7b0bb9384d41536c1a9a7c6a88b31d260574c8638ae8560a6d3e24f5343456b1cf72f1421f2a16ab0c2cce62ccf94e8f96a8a90ad2a5070d354f62b447a1aa90e29d10e9945adc15b0d0e62b493a7ed6d53d8435424eb0450b546a93ab7458c14d827d830d12149d3224e9556b5576cf))))))))
(br 134
(br 127
(br 106
(br 74
(k 5 7 0x14d34c8c34b3c2166146cc48b93946443a32bb98ac41ce961ecf933e1ea1)
(k 7 11 0x2ec9f26c475464fb045d93eb116ba189f99831a1c8b9da84475462253e0bb4b936651364f9f5620ee8526621d360f67518e969f5094b4ecaf2768597650d165f56d244f9314d84da7d822ec5da5c9b27d6222c42c8b3bcc4b156827e4e90d645693e7d14b4fcc49392e306971d50cdc13f31308894093b0d24ccf34d33c4f9374691234cc55a1e47d4c56283))
(br 96
(k 7 11 0x26c2d696142852d6871d14324d430f162bb21624e87a595716b4d0bb43a0b4f9982850a5aa1d05a1a7c44897a871d4e95a09b21e868d21e568b15d9f62a13e9d13ead2a84e9370f162bb162ad32850c74509370f12645ab458aec4a6964d8a143a7d0b490b108742a844d942b58e8931428b13b4999e9b8781dd268b5683ea4cad10eb15d8509f28b050d353943c2c50aec2ed6b43a6d3f37)
(br 86
(br 88
(k 5 6 0x4dc8326a2ed0a5f2d63d97695137a19434ac8c1e69622c959d9761173720cfb15)
(k 7 11 0x2bc1dca22f4b727cf24697c214a21a6724ed4b27686830cf3c88b2ed0b30a542166922c7749820ca28b5b86b22c978619cc2d7a42d3f3712333e8a11b398a8b533d151264f88b5ecbe6e33c42cea46c548a9193a8695ad350622c7b2eccf2bc858f6694ac84a695e24c3aa8685a7ca5a7685adcbe08ba1a4c85adc85a7e6ea1))
(k 7 12 0x7d216951431d13a5e8613e8b54489d102bda487d33c989f2204fabd4188a86967c84136859856b310f64ba2a4ed9e7ca052b390895a93a549a2589438e82869b4b17b0b4f89d22aa6aa4a6885a7d0f42a849c90ab1a490f1174310b68a1f4d044ad66222aa9688f945563399b82168568a7c9c93eb507da681f67315535a2a90f2429524153e13168a148a9f27d9cac506b7))))
(br 133
(br 97
(k 7 12 0x4ba74a91275ea7c224514e9a21153bcdc454973e4ea4fc9d42274b588a3c4b89507550c964e495eea30459f2591129f4e88523a6d25c9d589050fa44d344dd1568ce43466f2b4746893b8887d224d19c836b4468ce434d569a835483e90a3a8368ef3795d348e93e257153ac9542b71465447d1373ad65310be4bc7542d5)
(k 7 10 0x13f10a5ab051116249d42d5068942c193c94589a22c4a192832d648f2de222c4a16a925297110fa5a91b3960cdc2f42d4891459caf66f114789caf54649d171279084a9a47998937888751e49578af55a26e8ba0c4b8c72564e3c84ac9c46cc4c2ad0bb4aac4989668ea85aaaf))
(br 123
(br 97
(k 6 9 0x13716254a0c9f27667c744196a27683475527b0754749f9981052a7524b1d9da8c49424b0fa19eed624a4523a9d0a92d5074da584ece5311529ca1f4d9dadc4f89b52c22e770f47542d5)
(k 7 10 0x2247b2cc9f11253483254f659c5c7c9662b4b1a6adc3e84f9074b4ae2e678a12b44ae8aaa9f676c119e4c62e2b6760959dac425c7b8ba7667ab4e6d51254785a943313e5aa43c688f6830be4192753965820d53053f2721e444d50dac14f8c13563b3324e9ca3a87cec3e450c95466a89f60cad9e9b))
(br 129
(br 97
(k 6 9 0x12b53cbc95c9c3393f3708913e1ac9b3aa864a8f11533c5265e7d13b4ad9f5911f4bc7542d5036a74a19d91f4dd1624c5496224d43250b112e398daa149cdc4ea9e56b7)
(br 77
(k 6 8 0x9b8bb97a4c4c65e93a7c495264fa3c194792ed0e49c9dcdc29e3a1f46d5dcbd26414a1234b54fb049184aaee5e1825888750cbe3a12350a7e4ed5)
(k 7 12 0x494a719f4323ca58cf9dadc58852e5e9dacccf50b544f93a4ed0613a589f64a29e7d5394b4ec5a90aa713b42c9542c103094234a4c459429f0972cce6b19799e0893992134ab456ac41667395a856e21c2ee6e9327c1275f959379dadc4aeaecf19e5385aa863a4ad3e26e53a4c53a7ccf56858a2a7d5dcbd8227c67ad420d264f92ab10d267923534cf3087958ab5ab09)))
(k 7 12 0x1a46d4f8b57cb045682cd0e3da85aaaf0b560c7424ad12c453656f95b88115e45a85aac313e1633b3d87b27d6614e930f695a7c26a852f94e4aac6466793b2c45a93b42a856e1428d157679949d936b5126284a743894a469f29a29eaecf4da15823044fac4534cf9089f58ab45d923304cf9584990e67a04b110ec19da9ca68c25352358a55ab09)))))
(br 140
(br 127
(br 106
(k 7 12 0x14b296a107ba1a1c1267d5893a509311f55a2b4a11d42c4fa50a1d234f8286b68fa5c9c977232765c4c6438b15dcc4cf4ac842da3ea96831ad3a43d1d50851ccf389069d0d65dab456a3aa14588b11f3dd2cbb4f9431ed3127625cf71f14656b3c98aed2b170895189322e9f13e71262955881a6769722e9f03eced2e4a9ed5ac7)
(br 126
(k 7 9 0x2b4a1246b10f648d3e679629515a52d5b13148d0e8ba5562c71622566213e56a2c9b9188a885519154c53e710cf78962951e258a6234ab696bd0a12c62a162953d8a12742862a98a145d92f4c4f695a582ed0ab12743aa845da5646d1)
(br 86
(k 7 11 0x13117a7d26a5497a16a83909a44f861a088f47531288bd57921038c5616bd3e8256631731cbd0ea5a82ee6267a0d2b2134842af41a6629558ce41d53e2dc3aa7c2c52a2c5173b909292c58e2c418c8a9ae42af2624c47d8abc57b2f131454754f85096298a7c4c53e58a2c678f13da562e093a2b293da7d8e24c499ac7891558a2d7b43)
(k 7 12 0xbd474388bd3e90b4aa7c61882a253e2059e11738a056a33c38b0c85a8661875679f55233c679a531081a488527d0b419f57a0f67d12ea5a771f0670f69f3ec8c5e98f151863e86720cd2cf18e8b8419a57b314ace4588b14853a45c3a90a5893a5ad2c50c2d3e276851a450d9f1d19e456427d5485a9a44fcc498820d9eb5349c45487122b0b4f9f57a42c27d0ab110a22b0b3eaa43a94b42d0f42a85a2b7))))
(br 123
(k 6 9 0x16e4dd5a7312a534b12f55ac72227e84fcc463c244fc7646054a7e6695a3c8ea56a367a6c5e89d6892913142d3e9d14f85bc546275fa13a9f07b94a16a910a78b456ec3)
(br 133
(k 7 10 0x27525152639a3111174e942d50bd21d1e2b58e4841dcc749ac42ed2a876ac2426e88af51e12a8b98ebd5184466e22a8f2558e78af55a2845688750acc4e87956b1c4dc8759a1222eb11768798a55aaaf1462a49f5b84aa848a9114baf51e17a68a228f16a4e95268ade6e1a2b70d2454fa13e9d2f6632f788a1255aac3)
(k 6 9 0x12b10a28443ac5662759f1d19e214b55b8957e8a6ad4952ccbd4783d93ead63867a7c890bb59ac44496667ab45891221d1759a55ab09))))
(br 127
(k 7 9 0x4843ec54509498abf4c113622a7557885a644b92ab17e98222aa90fa975bce4ada2a0ea99292a10979bac5fa60847a84990731f539ada5d6f1d0c73d8694b95b26e63a6e2a1368925c4d88e9d5434922a98a55fa0fb1522b4b42c4487d8a87d3dd6d6e0b7372967326d829f)
(br 97
(k 7 10 0xaa89d92c443aa3e11e9d1254796f1f8e92711f1111f4b94efd26e23e735488f9d44dd264b50ade570324a1427527e3e49d1f0893e64e214a37bc953a788a927c2628ea864a8f14d10b2550952b79bc2c3d94e7e96e3f4948a92862a7cade564ad1d0a147a531548e4b0f)
(k 7 12 0x11e6096222c672764b2ed325bc0c3048f4ec2c8fa4e0eb1d1768eced2343811ef992c9c24a4a90abb989258ecbd2648c92c1498926133314fc45ee0a9c462a91863a15827ca7c92c761e9b24a075a49351d66e992544c4b34c8b328d3a23e9887559a658e1769521e455273a9769924ebd47c9616af)))))))
(br 123
(br 97
(br 131
(br 133
(br 94
(k 6 8 0x892149728a8b1023ea8c4ce32968859282e516712143e9723c61aa39c9d47892308538c968a3c442c364e9f)
(br 134
(k 6 8 0x26e4192a85085a2905556664ee7325272355921d4a3142828a120d4978a153f2724e284b14c4759f85889f14359c186332a166e28ca90a132a2e771d)
(k 7 10 0x20425c409633925a74f111d408a17891146445c753a3d447632475ea9d232f1083968f58eae5533f0192a193d265a2741c542752d427ca34ea542d50628592d59882868a811315168e194b39ca74d592be40c69d518929259ca2cea2a42cc92a3288d54e24e50a9d4182169a4652549cea9d08593bc42c8fa98ae53ed1)))
(br 157
(br 84
(k 7 12 0xa710a83192a324a14633c95f22161a5550d19c3a8e242c76069b16e2aa96a1a929d68e344b93d45cc950d9c8f516a82a5a715a61e55d4117286d448697238db63a8b1ea254b0a4aa10833a8834a90a928e2d11395548368bd652284d10eb2578820e528ebd44ab244e60a788c61a7b)
(br 77
(k 7 12 0x19c750b1aa9e22f4b527487a149e2c4a12dcd527450a14254bd3aa8cc63c45196e19d0a6545c3458d2e1429724a27a74e26a8b10f644ad4354c6a13384a8a1319d5460a1329c4d545be43197a5897212aa349cbd2e4ea545272524953a869726ad7e3b03)
(k 7 13 0x9d13a3252aa31428b1461d516bd08b4e94e51b4428ca72c41d546b91f25e972869a29d2525c90586a56721029d2c4b928457d030d24a5896a50be63a1aaa109eb55f2950f64a9ab0d64c9c648a728c509728b8e89c894d461e25d2a7b0f632a2e1a20c3d90b0f162539473968a344e91d495424751617258a2e1a116b108587a85a2b7)))
(br 77
(k 7 10 0x11d51c4de8e1d49f33e53330758e8750ea851eef723067878851e2714f9194968e0e242c3e260e29d0a33aa0438ae646bd1254c68e879378e84e9c4751254eaf43d94638ca43ab5646f913988887ddc42830942854fdae52555192ba9c9522f4a143d1942ca68f0d0ea948bd4a4759194144447d7bafca4429025c9ab234f89cd6d2713a5c9aa3ac8e3b03)
(br 69
(br 173
(k 6 9 0xf92daa0aa428a7591d1c4152d8fa3240e4a2ae71234a90e21c572bd91a7c68a0609d68bf4f591ce47c8afd06071d)
(br 181
(k 7 11 0x4949b86a90a3893c5499e5292c4c2e57a2c494a4a7568896a4aa97aa123d6464b5290fabd89c3c465114947a90b296896d8688c8fa851c57a17238ca525818fd173093d6469f0a97c8754a450be6264fe071d)
(k 6 10 0x43c21a85879558cd4c33c3dca4755991906713d0b296884696e54a0c549d61a27c92a32755ed1c495f23e4a994a1f130e21aa4ebf5f25151914538a2242a345cbf5a24645cbf57a0d194bd55323)))
(k 7 12 0xf111250be4bd13a2a454e469d9cb44475470311a28289788f117a71246d14e875409aa9f28e689297c85e9a24a9520fa713454329a992d12b2959929344bd152b391850c950d0ac9eaa1688951fa975e84a9432907d4bbc50d54c3c5092a54a1ac999896a0a92bc43c5522a5424abe478af44650278b46b67b)))))
(br 106
(br 134
(k 7 11 0x485310a3908a340a540ce9728d0233e22144a1a228d98ae45188ea0498a2289102b94b8832e498a25362053eb511db588111240ad487a166a27e8610acf0c93d8cf45d0d1a5b89f4d890a4a774744c546485164bb2616a1)
(k 7 10 0x21e4c592a115d3aa1e64a541e22de829d449722dccf508a164c0c0fac94953a5550f1315592751b252a28c9b1170f1124a902579314e93145b2542f9038cc612246ab87848d434fc251319f0f2468992326e8988ba1b3e1ea19089f838aae4667a7447d3e26e3ab93244da6a8583896e92c752e10b1d67a8606f5))
(br 91
(br 137
(k 7 11 0x3f5251fac90b94d878c963a0fa44a759211219488a247145a743c6b6474c998a16e263050a4a869ed5243da2172a90f12e50d88c750f325173b24a3266224a9d7c842a8445a7567291421fe78a1a7b5484baa4909ea4d8f54b8f125e1ea168878aa49d21a90a4a891a292a5c5c93b314582861aa91361947145a756675)
(br 134
(br 133
(k 5 10 0x4e952752f8a9418755cce51109f2d428aa4b1a48a9418755cd34284ea0fa36d3475aaa0b25)
(k 7 11 0x41a7c9710a495424eacc2d53ea689d599ac49542598b3535527b24a2c47faa5062629d0eb4d5ca2c5993e4e54da494d2c50614642a849d928a6a629d29a755ca6c534b3999259f9364e4c927e88c743a95f8ec9492a9b1fa5c0c324b1a4864aa5062c4d1538f55c882aaaa788836ac4a92748ea864a1727ace4c9988548eaf11e3390589f506344eb550a790c3c1f5525b4a74eb269b3b))
(k 7 10 0x14f293fc8789f828eab9087a865240d0f7889f116a95cc944e8ada5c4e972894f844a2c789ed523c4b9688549f48510af10e24464a9d5989f2a43aaccb91314296a27ca9344eaf1044cd6862a4d1a6bfe17191a22a4d187838a74474b99faa49ca4ab3346162631d23a2e45c95250ca67f251252e52e0da712e516475394dc7e06f5)))
(br 126
(br 137
(k 7 11 0x1173f33c8e9353199e1c44da84eab3142142754766228433e971d92be487af47c9432899e22cea26a9b10a33a2e1ed101d54335075508754acc5f24657a07545cc50f68bfc33d0f6897ab9019cda3da867e5e95513587a54a17c824a8b549494653a710653389ab2457e6aa499d0aa125566ab)
(k 7 10 0x5cc3c0eb59598671d6625cc2c4153e56491ae61f1f172475561565ccfc38b3d7a26267ae5a20e222c8533d4c9290a1c47b4aca41069d17a853887b4aaad661529d2e4494b9548b34aaac3fce227d72bd17208b26c7bb3a0c9f7fb464719))
(br 81
(br 156
(k 7 11 0x2869893e5cc2c152a1c860a48c4da5c3e92acf8193148cd185bd42e60a17a68a745492a5eaacb9069254b91f57aff9185492aff3c47fc84bd3445e9562f5733f85c64b58978f8ab9f94d07b3e92acf07544a6267aac4e97a2544ab3c5cd35313aa6e662a4b91053eaf45497a4a9727508d3294e4c52ac99d94d4c4989dc5ecfc494b9256627cd0e170d)
(k 7 10 0x2d4a92e51911329d125a9525cc3498a46859238f9332f50b86a7c152789f45ccc454929274f17ca8626284f1868409d4f90ea4da170d21ab9135206067ca74949e2429410f6a13c4eaa98e9054352340c2f6b621a85a1c2d3f25))
(br 61
(k 6 9 0x13117a54c94255522a5f25ed545a92554c744a887ca4f110a4692aab5490f5ec642a50612a54ca61ed102548d42ac44a8634d84aceeaab52269daa50621442aa444ad63b0d)
(k 7 11 0x952f4a92062acf159c953124a98c745593a4f8ab4a90b22cab5490f27d7b1912e4d94e2ccb110b59d1d0633cb38784dacd0b4fb442629b2ad0b9b94e2ac82ced0b09b2a50b464ce224b333e874741858cc455acccf8e89b1565ec2d3f0d)))))))
(br 133
(br 122
(br 131
(k 7 12 0x4b51d08f274969538ec4c4e9825699250d5352d474cabc91840ce49f92a3a9ba4acc4f89317d37047ae52651cee3ac70854f84ca74328994e947279885c93a4ca0c93a7e5a31c4cacc4fd9e4ad11334f8c94e4278f69f498c92a4d12046498c428f69f51849946a8cec32583390932ce9641cc416298a724f1426549cde3b0d)
(br 146
(k 7 12 0x91aac28d274e899a4660a6d5649e6e9f1525689d2b4b1988ab2869aa4ca360b1c51a8610250a8d2e27ca58a3a8a058298c5c5b891cd6722661e18f311ec4eb053ed1246a19315692318f3117230557418e9231a3312824d94655b0673031054e533a3899c3c4cce69e2850310213265609634925a879359cb4413333a38d1878810654cb4673614e881a289988f81a929b5583eb04ab2c58eb3)
(br 106
(k 6 7 0x12d24e919494e63b0325a3063ac70a3534f64e5171431d4b893b251d24f3960c349b89b28d2a2663a28e2e4758f31)
(br 96
(k 6 9 0x1354c456840ee3374fc9c68a9227cb334663231354c62e2ccd191d0c2ac559b6064c50d4f9a215640c0c9ba7c26e6ec7147a489d206b61d4992ae9eb38e828cb93aa7c1d692b33464739)
(k 7 11 0x8f58c6486c9c5496668cb42aeaa1c43e9195696a83479a33107b13ab38c8a93444eace5a45e6227e9987b59c649ac8c0a33c97dfe18e7fa152352cf73156d0c2cc55606ff2322ad66639ee6227ca924f030b996b442a498a74618ca3ab35b863cc54f0ee5990d102b3a18b3102639ecb918e5c97e7f191528692e34663270a9a1881598b968c8d4739)))))
(br 131
(br 77
(br 149
(k 7 11 0x7d1133365a3f4d528a6ad263aa125aaa8a2be53a63850be5aa16a9f35499788d53c52b312aa9699a2a495a8a820e2810fa8f0ce9d35562264a29f2549d49f508994158325127aaa0a5353178c34304712c83aa0a92a7d420eb2d415254783aa7c95988c141451bc61ab9)
(k 7 12 0x9f2548ec641d49f989450ea4ccde3a2e41d5729f1325487d609731d6388ca4a750f193a7d7b4925a2c423cf131d326a9d47888b6aa0c3a92a5aa7e621aa5e8bd9c9d46a93a274d53ea0c93a7e4af90c60b95aa7cea2629d8b928cb3a39d43c8639caaa832629f92830478a14869f93852d67374ec4f8853194659d1e3b0d))
(br 102
(k 4 4 0x20c952bc255924957b13)
(br 92
(k 7 10 0xaf27d1d04ec9d3ed123a24a4a8eb3916a3a9ab1db6c344a9aa434ea4b4f19d9414b41d61a5abc69a4353b272acc9e0b2b13a1fc9d1d6561f42f9c4478ea3e8e3274f81968b114641fcea516228cbc55abd0c78e95a2b44a9d65608b3aaa56e4148290d3a97c3a8c137c9d3e222515e27d1e28f1e30d095d15e2ad0fa93a7d7aa3)
(k 7 14 0x52c9998a4af934456af45696e25a813c5321e3612b57aa30c927e5544bc769293af84ae8b314b51d293254c9194952d5eacc324c67c9a25e91d2b48ea62c9638ad15a8cd4c3e83a8c96a9f49598a4a4c48b56be420cad92a4e8ec3413123d0d929d672d112a92919649378eb1d2613a60ce43dae2ad24aa38929ed5a9915a2b68abd25a98b244dc494f74b4cc7566af))))
(br 134
(br 92
(k 7 11 0x1265593f3117a970ab22cea4f92f111193c42d69aff2f52655ab4254ea4f8ab1fe9f4489f136bd4ba8c988689e34d4c4ea0eb4d4e60a142971a24f9173192adc5591220c589031d2732b4b845ce436d2e62d509f27a560694e95a932ac9f9288ba2249c9ba6a7d6a2ac4d946816a89f2360ac1)
(br 77
(br 142
(k 6 9 0x2c4a30599956213225d6f6928d43250b149662d512544d375989cd1d4f0f2898b544cf74b98c444c888d9d133d84f966992ad6e272672229ca3e6ec1)
(k 7 13 0x494952cd431fe0de354c6b12ae63370829ed325e84598e59a6451a2693af622262b35b8c76a87b28cff12f2724a1a232c95324acc672751324c5aa609673d8d55184c5a30309998a2d6e830c1444297473c86150c9662494449f23dc445a88290d0ac193a7c1f32747939465055b8f91f3556a9514e4a8a726727305608f93c505465472b))
(br 87
(k 7 11 0x324d5112ad304648c9608bd56acc44892aa68344df260889139445259bbe4278ad7fa0ac149878c74ad0759ca3a56a4cc928abd59a3c2350652445d0268a0d254993944525598b3126830a94195556c9686262ad23b111f298b543a8a9264a18e95b2524a6a856c952788d5488bc6267b0bd2b4f634495989822f56620cad32460a63390b390a62f1a19553c626a3)
(k 7 11 0x7b8ec44c126260b54a111da5adc958f61e27b4ad16444f95eab4aa992485315681d4854cc76222f44c8ea8e8bd1ed5b4b92acc6a97a445e2a30835b9aa25c8b2723469ab710ac116256b55263e498a731951858b544b88caaa68d356e15b37608b52c4ad6aa4c2429cc669a7c84ab542d5064ac666260a8cd2ff))))
(br 140
(br 136
(k 6 8 0xaacfc2558e12a9b2e5a331474558d15b8c714f4aaacf6494b50f69559b3433566688cd555252b57b13)
(br 146
(k 5 8 0xab0c72a4b355a6c8b97a2f45e87d5bacd3a2bd57132262dca3a092b28e46147172f52eb9172cd)
(k 7 11 0x4d8fb1d0919c49aa253a2147d5487d5e87d0bd3ec8d314abfc27d2a22e81262952a4bd3aae43d97a262952f572057d4d1e9307d4c656a37f83d97b1318e5eabc9888b255265eae44f97a10abd49bfe86ad13a89859a74f14d9131c4f1669312f5fe4157216678956cd15b4c4eaff131368bd82ae67227cb33445e8a30e2b34e957090ad2d53e5497a68bfc4996624ce241b344ad313aae69ab7)))
(br 137
(br 146
(k 7 12 0xc6a11aa5e9f4b917a264b72f5169b0c157972ab16e1f57a55acc3e6462ae82264ab59859cd4f9aaa0c3e4c1479414b496dbd45598992acd513a16d566aa8a75508b36694911796aaa4b55547d8450828d02992f64745354fa48cc15ccac508a4d14ab59a2f1d0ab3b916478a92f4a5a2cfa2bd42246bd3e6aa52c8f1325eabd66ad)
(br 136
(k 6 8 0x2c4992accd2ca6a899a2855ac6aaf917ab928259662d12427c9455557a485550a25a8ca55cc566ad)
(br 126
(k 7 13 0x1091f44d5922a4b38e8429aa4b4eb2b1671d4d859a6475324d53e86a9926305999d9aab0ab598f9578fa75aaa845997a15259d263a2be6aad17a2a32b96a3ab90ff9ab44588d53a9322e4cd558992ac4c8992ad2a830cd558932bc9b509d445956ad7c935688b12dc8e95a992ad6731)
(k 7 11 0xb95ba0c28cb398b242cc91af460cd6123e42bcca78ace6248c988bd3ebc642ad066d861225b3b334f1989610fb491e2a1cc62e48c9b1167d0fa9508b91ab4648fa3c55a1e2ada18c909b28cbe3dbc44d8f7434acc642143354843a93233556256f12853628af151878a8c9ba1cc5f2d5))))
(k 7 11 0x3e4c11829d3c42c53a639e33129a7c89aa4d822aa48e6a98a6dfaff18e5bb34147317e8b728cc182ae427d1e2f53a1427531c0c66758a766220c26e63d0d323d8b32f44c67293479d55e2cc9d13ec7668498da8f036a6d12b703aa7526c128d7325))))))
(br 129
(br 77
(br 145
(k 7 11 0x1250a14fa3a518499573913210a6755c742850a9f6089f0a14f94c50495558712c4a13053e6728daaf5092b046aac4a11aa60ae6a21722e4c17ace49e8d5a48a1929731daf89888d7ace484cac14958d7d3b1d23ad5378f54c5451d4508794ca048e92a92a62c717ab91422831d444ea4251d4cb544c6f60b998d445097b27b195517b8bafca53f07)
(br 127
(k 7 10 0x9986cae627c842c7c98bd50d9c8554d24fc34d1a6adc50ac2a1a1a23aa6c352e7cb541564cc85ea354b12361a1264796e11b55414cf0d08d82b465626f211579b929a1842ca6970d4f8f51571f2aaa0a63134e63ac1)
(br 157
(k 7 12 0x8f155476627cc44d51ea0aeb529eaa23e5623e3ac11824a4588eb259c90d0d54958242d04929aaf10e260d56561425cd445c9424293238d7e3b070f9339313e51e0aac353a4750a4699c959558ea3d82ab0d55c8f54356a4451a3d492c1c98a0f0d9c8869a2690c184a1a8d182d512583d050595889a5d0710d0faf560a7221af1305319295f0a1949ab41839b63ab7)
(k 7 10 0x86ad4b925292883c9c949aa5cc7dea47d2752e1a9f11f4364e0fa86c9ca0c7deb3910d2e4ea41c8689d1d5671349933139a0c7c8985cc1c92be63e41e1b4b31c74227113e4849728e955898857ab04ce08fb05eb391424e9257c95711b4160c756eab))))
(br 85
(br 92
(k 6 9 0x54a3ca0a8c92a2286adc283255b91d435aa6d2225bcc46ac8c2a64a56838942f507f50a230d6a9252a4469ab0d14245bd56ecf1ea27d5a225aa5b8d54351ac1)
(k 7 10 0x28cb726a5b91ac1135234b7608956ac2488846d55354958219ead08960c35ab1308d33cb3568a10e2cf6a8cf142b35b8929427108122692a16d620c8151c9c2cd0ab760bd42aaf9222cf23aa16a8d5050d059f2b2aa788cf50c764a24f25355eacd))
(br 69
(br 127
(k 6 12 0x4c4cf14367bd44c51a7a88926a98be686ad0469f3398f93128698c5c52d2f1f7a83469b1f0c9585065ca9aaaa0b2b86856be626b716e7c92316f1d7a94d0a195b3e1ad5)
(br 137
(k 7 13 0x6a85cd460f1d1f2c913550ce24445cabf0750d1aad1e26a81f34378a4d5a1f28d2869ab559317129a981164aa99d83e64a6ad5541958f11e2890afc44929aaafd053a494d5589f41ab4158bd4389312c43abc64a4ec164c6651d6226aae63a1eb553c4145623d51a6a9310d523676afc46aa7d112308e24c4ca474d53a93146ae55a2527d1e3310fb0d3d444b5592b7)
(br 122
(k 7 9 0x94a3b071461cd5a285ab231ab170d59a92145e86cf11d4967e1949d282b98f8a9c7ca5c5ce6b708e9632541cde41c83d0d26284509ab3550d9e26317494a0c844e9324e5254b8411c59e2c54183c756f3b)
(k 7 10 0xcf27657c9899f3b39adca899e3556e2b4cf2de76049ced5a8d13a4ed5ab739c1c2a24ae77074986ac75312528e95191c1d3e4949d92b27d1d38c1c86b559e4a53149492a0b1f15594925a0a0b2b262495114a51d839cc1d61a4ae0f3b5bae45b91d13a958a12a63acf2564c63ab71725485cc44f15ba7e0ecd))))
(br 73
(br 149
(br 127
(k 6 8 0x3544de1a68b043054d4161aa30c119e252b960d5460c161b431393054d29b055561a29b0d50555415a2b7)
(k 7 11 0x1436090d6a8a0a6f511ab2783c24cd046c34d1608a89094964f4183ae46aa0e49ca8c1cd5898a13559a11daaa8282b04d50b52747fa0c1d72cf04a873569428d16f0e365988cf3fae60f2311d4a6aa13a58b56823541aa7da08ad2d4d5aac1c0fac1aac3612494d16683053194a3b551a34141572b7))
(br 157
(br 137
(k 6 7 0x304d52dc3887cd557aad26a41c58d444c962b74d4971d1824c456a360e14735235aa2af0d2f56ec9)
(k 7 11 0x833342f55a30460b55928e8469aa58ce42352aad7f83053b3917aad475730d0cf26ac1478951031d2b44ab25461926d5b941127aaa82cf1fe48682c1a1bd4554bd5693111a6aca4aac9d9229c354fb498e939544aaadc2b4968d12964a72282c984c9c2ab2993c8c56c94589412d4a1192a73689ca832716250d45031d7a82353a750b15eab427b5140c757307))
(k 5 8 0x4951341c1f2ad899ea7fd0c8e91d7a9631eb439291d83adc3fe1a22f437a891bd60e6b)))
(br 89
(k 5 7 0x3d507a582a60ecd95b3c4c93a1ea8ea5cfa27f4128282941414e7091254eb3656b7)
(k 7 13 0x91c1cb906a9be4654d2311b414f8a0a0493902d567bd44343891af5344956796e234d517a24b074356eb9098a36466a96e3449567bd67210737af4549555eb3d5a1ea9933c7aa0eb78e8952aa50883a5663130989a48d355ff0d0de25cc17f96e2559ef564cec554f19d87ca3a6a92c494d525d059e1aa86adc839aacf48e120d19da8282add72081678632dc8d608cf172c182c35ff2b))))))
(br 137
(br 85
(br 106
(k 7 11 0x2973526260c9c7887eb254219a5cadd3598857a8457cc64215e5ccc61a8b172919274d433bf6623d53114298a4e4c5facd2569b3d89b2e5122e495b359e9512a4d438cc55a28495578469424ecad3623f3d1e3550fd9587164cc59af9)
(br 126
(br 89
(k 6 9 0x2b442a849aa828ba5404a90b6333c8e5615275142858ea6c5481d4ce610f9aa9c52a0858e99c42b2542cd)
(k 7 12 0xad32466a3c19b3564a845095a23c66a84162673689b334f73195a544d8aad05114492a09fd05493ac7542282952859a222955caa48888fa0823c953db367e1ed1f91af44d53d8f838a74950ee55c3d96f4b45ab66208d3388b56992652549aa6275508988319527550cad364c44d5254c4eaa12555e23d5524618471aacc59af9))
(br 136
(k 6 10 0xcd2e44acc4b31365cc342361a750c12e61a7c93a28d2a1f2af21ab93ad545ca42495f22968d2a432a6cb986c745e92a7c966aa845c34952f572ad)
(br 146
(br 86
(k 3 4 0x50acc4a97a2de1ab9)
(k 7 11 0x50abc1426159a6c9aa422a67e0a14295230a6d674112a2a51e2c47b3c61a335662cc3d9630d12af9aaa0c478a0a74bd3e56e2ccf96083a91f412c57211e50967511ec5999e5bd059b2b03db367e11e9b335660ceb360866cd646136669ed9e33c304bd4d99a7b17a3d4cd59d056f0f01fe2eaf1f2599cd425c851abc2dd669b4e8b30a0b0419ccfa4a1aa159a6d0a0eaa116650d4541172f1548a92cd9b1d))
(k 6 8 0x4a51d43415a8d39be44d90d3e4c243423542f92cce7450b7868a093d8eacd368508586827a858ea6d66f5)))))
(br 77
(br 149
(br 103
(k 6 10 0x8130459cc42c8eaa115594a62950e260ae45b8f613a7d23c4eaccaac34960c1aac350610a5b9469d2e45e9668f434eb25050c9ccd7c92ad5)
(k 7 11 0x3547c9a2c12a307050ca53208549865142814cd460e4a4936089313a752644e972bd7e9312844cbf5ab230a112b314c97a2550d1e2a5be41d6627cbf5aaff052d3a52d4329265f24c5293fcb921f0d689613fd0721a92be57a1d45e9413aa74968509d68255492d068f452ab0d13a494a1264ca4944b946a1264ea43d1920f4142ca566b7))
(br 89
(k 7 10 0x755eca413b4b8ea4c28ca13d9292429d1254868a94a86822650d4a61e2143e886bc50b5f1254354275071929821d5432910a78a663ab70a32dc8fa08f6495f241c4a50a4eade1e071929fa88a74a903aa750d92a863acf)
(br 69
(k 6 11 0x41c6728c8ea6490aaa8eb5423af94c8755e931434f96abfc1214351a486826a9d68e17b4117a7ea5d078788894b98c363a21f4323b4b129496d6a5d1df2b7)
(k 7 11 0x9333c48d2617afd7f92927694b443daf56e242c11f3072469abf59f0f03db061a26e6ac8cb733c609aa5bd7df23450d107262d15b84c5fb354850d679d68e12594c8c5e8f960bfc25c4a50ac1689297cadc1edfa608bd3e50d5bb3e1e0fd4452524aa14347567aa63a63))))
(br 89
(br 91
(k 7 11 0x5493acd13f51c5ed4d0d2ae32ca6aa25cb119a58cb5410fd4bd2e8a2527ca83610e74b2c64a7d1252527d3d552498a09e2855182a67545cb5a9729429cc52c8586833a16527d509ec4e95a26432a74474b14e8b1569cdea32432832d4d2e1851ead2c496a1a3d48511f2594aa42592628898a4288d4d410e288c74ea9d3e894aa4959258ea759a8b)
(br 103
(k 6 8 0xfd1424c91d2b4a09f2fd4ec1c8c95266a0f2b10710b257a8732144951186a52a93e87ea229512b94a859a7b)
(k 7 11 0x50bf68ac92f49a952990cd4a89aa849520ea9648712a5332923a475323f5924944c962fd958952968c9e2ad12a4644ad2cf156ac42be967e857d2d2d549e2993dc5c275fa6681d4ad3fca4f6233074443893aad0754ebf5163f40fb4378ab47eb24ab83e9948ba187f3c4f63f5920f7253f63b4b0479e3193364a23ccd7ecae2e93)))
(br 149
(k 7 12 0x4acc50d3f4204956496e5e90d2b47ea55aa0a1318a15492a5ebf5fe7324e8c9fa41d7a49daa2a4bd5bae4aa95124c54b3c258ea2a6aa96ade0e11954646bd2469307b3e541938818c881129409ed52cf17a4a4b954ade4a3e4609f2b7265fa283273c5aa7d)
(br 69
(k 6 10 0x234d52f45c9d45ed543d97a4688d6aab47f9f26ab242dc758e8935686964a142ddea2dd727faa4839f247449ab4d53262e355fe1f3312e56ef1)
(k 7 13 0x254d12f48e83c5f3436498c3ea3a225921434d62f4726b1d21a7ab25023c46ad5446ab44b9e2c94a9a22b4c95e85cc44aaa3b255492c989428689913277254bd24a3c6aaa93e83ea04953447a8faa9418f11dc3566a8ca043c494adccf3eaa63a3548699e555aa78a54a90fa8caaa78af55a0f94097a6ac8c40b3c909f23fcf93ba3e3e54211ac13c61b6b10d409354a97a54ced927b))))))
(br 89
(br 145
(br 122
(k 5 9 0x810f655ab44fa7204dac4a19aaae1f2507b2ae6a21f4949536c115213f454a53707)
(k 7 11 0x125106568832b4f70714b498c9264f60851d5a31118e5892b49875678734fc1d3731055a6dfa26457c429d5261821d542734f8c74c99e9b83c744999e12a4f9ce86264953e4af19e737e9310cf266a3492553627cb12f49b98f0713a3e8ab428bd1429f156b14abf6330913654895476321264f88555a84558ab4f8c72acf6950895eb45fa04b94a54bd136cf1fa398509cc814da7e0ecd))
(k 7 9 0x12b0d20ecf050b3e4a7e8852d49313294adc1c53a54b3e0f1d05f9a96e2331708586ade8610a2c52b177e82850a9b0949cd0ab70855b89d282854db3e0f0902753f17688a13445092aab14227da3177e89d2a46113a8913aa99c487a0a4150a20b2954b456e2849b262928a9aa5a2b701c56e9d254960f14fc951d4db3e0ecd))
(k 7 13 0x4a94298a3aff424829314aae4cd2628ea125cab5251721ed9a19a8ba566231e3b1109598a2e4c65631cbd282589428ba5695848a92f4a12555e17a4a91a2f4a921298a54a133cad362f45ea56955c8549c4494854fa844acce25731284f69566bf438850c3e4a263096a871092a850a9b60925548c13564224ec126a93b562ef5))))))
(br 103
(br 129
(br 122
(br 91
(br 69
(k 6 11 0x469331f24221a46cee0e9f9214565e1f246d2c30d063f391a21ccb538982a0838a74990ca2cae48d04b388b2b5a5c741c4d15c860c356a4353214e5ca4ac14844fe86aaa3e714ec3c1c51a1c532c9)
(k 7 10 0x1671214961e4762f5b1a2a30993ea3e831321432517d3ab31325053a50886a64aaa829d23aa12591d28da21fc8f1469921a6aa8432a1eaa913496821f5429d59cec508cd4c8b9284938b99cb44a30e2689cd1a428992158249d1f2b49d846bfe962aa7139c7450ce239c3d3aab))
(br 147
(br 85
(k 7 10 0x25438a749091f554e24842f8aa5cd0686ad04aab49908f4a95b512a838a549906d3fa844a93250a14ce504a14ec944693a2b499256424955750ca1aab513889550b543c942408834e90a0ce36ae44e90a73388274ce8323c4ea044fa14aac1)
(k 7 10 0x5cb04d510a60d0c60c1c4e5255ac324ada0cbece15a550d52ca74c1a18509e4c109e3e6829d1930983cec30460d5460ce50227caaa05aa324234b59c90d285928113955506d19da8c5a95a5082a32983982a13682fa85a21f28f28c2e682ad2825ca1b07242a0b552a142a0a547107183982b9085608b9a0b553ebb))
(br 70
(k 7 11 0x129baa423ba2eab10e8baec4b9562e50f0ceff5d89d22c349873f27e559171f51ce43998634468d24a751864a9c196869945cbc5095a45d462e44fa851607319e3f5715a87c5d5645c43c8576d5186192813454617250c74519425cd0d164c45ca2643ca4a0ccc458b284cec84c8d7707)
(br 63
(k 7 10 0x28c28d2ea8cec869435689923c56ae64a505aabb055d5c55d0d5a19d5713babd0dab0f1424c95a5185195b519d8285aa8745cbc325322850f3244caee4a12fa5d4455a97435694315a274ab87d445463a2ae1ea16ac5c4e946358854c4164f3295d85dca45053a509731d4588baec1661c5169d2e63a274ad2864b4b0c92cd2a146599171d4e898a555a4c5294750d50ceea307)
(br 56
(k 7 11 0xd54bcc911e60c143553208babb0445cbcd54e8a725c5da1d5b551724390552d2343e4a2aec32ac87a2daa28c9193e8b97a845554611e554c9409fea3358aa992a321e21d92a108e92d3243ad43550e4162e83a7d1610a476aa8293b8782f9fe6722c4a8ff4e9ccef5713a4c9425683995d923260a22c7387c5d5641c3563a1425696b2983d542b572495216ac3d7743)
(k 6 8 0x12f050b54538755cb051614e5cc7d5610ead182a15dd5c518c91e4a1568731438ebfc45976b9608792041e48555a85ab17))))))
(br 131
(br 93
(k 7 14 0x8d24c419268123cd51424c840ced1346a4f0912a5a9293555a4a55216a329aa869a2992b4478d186aa45495a86a163a264ad84a1c13e7d4c92512398a222350329222d527644686495faf14a89522c84a2a92a049f0959491e8d50b344388f20438a4c3f9168d5088d0f13e91afd2463043eb5683274f846a7c45475254ce870aa504868f14148d3bb0a2d52b9)
(br 69
(br 92
(k 6 9 0x48d0f21e2a4fd27c8d9c832adcd50d14e952509c63b4b1aa24c750be8d30ce32b129a8a863c5fa4c45aca6e23c45496f4108d286a323958a913ab70718aa34f12d6724ee1f61)
(k 7 11 0x9d1aa7113ad114f0d21a4e8716aa8450853c348693e43a851a164835bc24949319191549676274949f35512f236a32316e50b543fbc656224a14f8929c444cc44e8a5d25516aa863acd12a19c6aa7d1d0e24ad45423c50d23a3c6da284d12570d2fa1427d43252545096a1cc9daa888a4b2b789c552125389a29d0f168aa487a55fac3))
(br 97
(k 6 10 0x1391fa54c8c929a250c9c53881254d151892aaa9d284509ace24688713a7328c5190a6754cec4296a08f2599d3a2550915524b4125a75462d49d0e24ea8d1a27c33a8d532b)
(br 81
(k 7 9 0x474a2895206a35513aa0cac4ed2c959312a63a3f4a9aa96c8688d5684b4749f08da2ab4599024fd54fb0911d9e89da59252551d13a78892a049594b2676284f112aa590b5125309262324a13c64aaaa7656cd)
(k 7 10 0x52c21aa76093a6d1424eb442b4a13f8ad0fea12d839a743564e7e96cfb1324e2629d356961431d14286b243fab67616e9d1aa274d55b96c4e95a509fe57090ad23a9d3f85a8d14ec9c43d3a68adc5b9fb4b2d8b509e9d141568954e9fe56b9050952679d811ea92d9f45b8fd2da762655438ab4a110a4eade122a4554e24ee4a9d256950d53fa859ab3)))))
(br 134
(br 91
(k 7 12 0x113172f12127f97a1e4c168a275506d89c3c5e9e2aaa8c27f5543e2684acc555262269d18244d3a556129322682a8c24c837f96cfa16c555053ba75732b24a554c9538c98491f4ec539074310f554d32b7f88d11a3aaa4446aa829e29d5ca2c64864d0c609a28d7f822e3a75142d523572ab)
(br 147
(k 7 11 0x424569aab928c6ab0c2b4aa1526761909519ac6085525947430ad304d50b68f3e8ad12e4eb04d55c8d5304358b6849f5460a192a3c5a942d527288a0a78a8d872b15a608d58489d23c2853a4aa8cd56187f444ad3546a873468dac15caac469826a911072284c132cbe26356122549f0d14c91ea92b50e415111114aab4468dac122227d8240b5572bb)
(br 84
(k 5 10 0x344f192d5ca1a2c68aec29d4655888cbd7713146ff13e559768895ab914e9792b29d46c3)
(k 7 11 0x2ec4ad82a710e13ac118240942d55cd5c21d32569aa276d587822d42d5176990875dab65e4245455a6aae45cb0ece2ed0913a13b1156850a1daab9ab9fc8497630c12ac97fce5462e46b172ab2ed5a2af09149ab92eff2922b5768723e8485da5c19d5619d1619c6d1dc875dd5e6ab9608bb2ad0917645ae430572970d261a132105cc3d161730f5da1daa8d))))
(br 137
(br 93
(k 7 11 0x3546ad0c4c95a54854ab572282ad6acbc4bcb93f8b9468ff2e5fa971fa2e66a2e65e2e64b1716aa1844525519f492a85022b4549f44a92550b351e0ce9555843a55aa0a9a0c45250d594843dde83431425051e2352e438ad1aa6095b4149cbd7327)
(br 85
(k 7 10 0x67444fd10f2227e99d9a13afd304ad39d0c3f8e64754682c5c3550f619112844e84090aa1254cf25668609aa56d0c2da3c3551e4a8d526afd4699d73270c132512235a215584a4c8d0ee444d52c9669d568991aa9d66850a4c8f0ea6aa24338fe15268d8c7139a3572b7)
(k 7 12 0x1fcc12b4a92cca1966d507d54a5c47547171425e8a168868c74c95187335427e7d8ea1e9d59adc5564a15b2f45cfe2aaa35484bbf47e8c9538d5474c98ba8e965b12f498ff51892a7488ae4d543d2f3fc979fea30d5518494d59fa1e7d4eacd6e0cec3514b90c3aa8c35cc4449511498a10b67d28284a235551b564f2b)))
(k 7 12 0x1e2a92849d0a5c753a4750f4588f25556021a1d1ea95dae4156a5bf527152479d63a1164e956fd87b0c29d6e255565047ea3446aad72156fd61925156c3878a31474b11aa185494eff2e56e0f13aaa443a74a711ab97ea2c608a36188d5caae3b1f0b2aaa3ea2d6e24e8f0a92221429d92c9ccea3618a91529749c4693a4b94ec11394688d5492620a8d55add732b)))))
(br 131
(br 93
(br 149
(br 77
(k 7 11 0x9f11696aa2b34c8f1102789f553250929519b9f5320f1929f55260c344090d3c431a054625a8144486cc466a62f14c9293fc98bc4e249cf14b5aa951f23a84fc250a2a49f3c62a214c1828858691519b2d49c40a4e66a3b5192a843a89528647a1a816a90d0c68d608454c68d2a4e2b9)
(k 7 12 0x49d313444a952ad0951263d946d1468d1938a88f68f5492d15186c9c458a4cb50543546a97f84fa343553f27849f44c9152526a9634b5e34325a1fde3512a298a23274a90912a474e34315122a951ba352750b344c6c6a884092a7f0fe19d168d5086312631c9d3e1ec8d24e9f0a12d4e28b07b89a3d52b9))
(br 137
(k 7 13 0x11aa92643da84f913243c21c1cd527d9999c184814a9424c8994d8871cc7b14b3d9f5532d1424c919408996ac269226297bf450c25f2b30969fa9541896a54a12a4509524a91cf625a95204a9478932c68f1b884a967b0fa4a932830fd0ad3e9428da5a4c9e544c10a1a5cb4508a140c24ff17)
(br 145
(k 7 11 0xf50d54a942cd0d596a6c6a8d532a33092763f6c67a8f54c53b58d721aa8ccec7ed8e1212aa3285193f4a97fc5c54a324644c5326ad44c14d826ea31d3d61e262a898263182305729f93899204a12e4205ab1913f2784c34435521424353f277a845aa5fe18238a7d72d1)
(br 104
(k 5 7 0x45516a9042a7e4e28ca146bd49388f4a94549cfa49d1a19c46a7c1ecaa8f20a4a8ea46a2d52b9)
(k 7 11 0x50cb4f51154652d4a942cd23309232464ad39822c6e39a35ea27c9906e4dcd523298bc4e6952859a4c5512849f2a5724c43e972a13f445aa5ff1707d4695227c50a35ea116a913e2851a5448b549657227caa881286a28d11a5a95a50c66122a4a111ab911aa32149791a4253e991195cb5423572459374948d1ea6d4fb05370d)))))
(br 97
(br 135
(br 69
(k 7 11 0x1c45e8fd13350da2959c5729f1729b1334ac94cec554d19dce4e21f2689c4e63f4d14288ccede29d0e24ad0a7886a91d42a2a8d1c6864ee32a103aa2a42dee9247c85688829c48595a3a16a5f16ab9254aa96a711424a9a286a1676a9)
(k 6 10 0x214c6a10a133a26a915259a664350a9b08d539361264da74a91527319ea613b1926c33aa5673b046ad4854f8851a24fa35421c4834e89f0fa20a3c54192d8d12469ed532b))
(br 81
(k 7 13 0x17a56da3331f2548929c57b3b2628c813b558ca4a71026d3b19a9a567249df20a9459474dcce1a7515268c741c6660a968cceb69f11a54a0a84854d14255369d968968cea97884a905869a28d21a9b125434ea11aa1161459f444525b0a24cea99985ea1a3fd0d4a9d440a8a869e29f0a140912434d14699c2549612a750e29f3183b33a764f2b)
(k 7 13 0x434d111938acc1f4b98688d68aa41c48caf4d14353a4d82047159d248a92546672d1139689e30d549d44d8712867e8718caf50d0b242b453a83033a851a1425c964754d8ff071379d44497238942215a2a0a5a496aa6754cac449724c4e223c8f9c454a15a22a5191aa2850a9b8683c97c284b96a8e24f1526795a7c3e4d14e8a75493f27)))
(br 89
(br 135
(k 7 10 0x7aa2c3f91d54cec2769212a8586a6c4344eb556e215362dca91027893a9b66cac409aa5051d4953a2a47f15a5089d8c9525b0f64e9ce761fc50b36561fc214fe810ea549cc0c6a1428498ea7f38a753713)
(k 7 10 0x39d2c84cec3a9929b03c4e254cec259e3636689d3c44b4ea4b50964d5d372b15a425023f495a3b2d4ec4c152673d89f1ec569ce127a864ced2b6689d4346f23c4b6920f6cd25331426564261ac94d9092a4fd0d537a6c4c4754dcad1733))
(k 7 11 0x18353648a1182b995c9c275525057a254f511d7aa85f30f07b3e9310fa4dc9ea64947f86313d3a84cc424b5364c9df26887b11d2b4fa152ad3251d50d2e2e0d13ea74ff4550912a6896e0ff3e9ed521d4aa9ed3733092be505a9c9e56a3))))
(br 93
(k 7 10 0x117142d109a98c5ca345ca6e9b6081e52a6326e8d26e9b6ac3411633b45fa204956a86aa544db45ea4dc26d3546ae4518b94db561b232320faa924e95232aac354611ab9136d1608b92b41a55a51a542b5724dc35ab2b21a7ca2e3e4d10c147c5dfb13)
(br 97
(k 6 9 0x2f4954ccf509b22d2b0d0712564e49e1b2b01c696971530f8990f09d4b89745c7c87c4da2fd0a17a91343c28c51c9d0f8ccad2a21f137c92b22c2e65651ad449e5645a861ad5)
(k 7 12 0x43c8b087a3a8b68bf41728d8691d0ce87a35a2c112a7aa1a4364e3d62ea304ad7a68ade96274853045e9f22dd4368bf4152569ccee0eed13e5faab8784147b8bccc233174088c937214ab5404b96e832b6a7315e85693b317c8ab0a9254fb4b8bbf54713)))))
(br 127
(br 97
(br 131
(br 153
(br 149
(k 7 12 0x1519bc35091a25093b051a25e9e2a091f2f65a11c5cad6522751f829292f612425295550586a5c5c83eae43a8cea15497a25282b244a6aa96a0a754a850a550586a8c4b5417ea122d652285552831f82929212a8a53374161a8b)
(k 7 12 0x11508b4dcc43350615e18d470b1469b3a8711749897267262789d516217313c53f492720f675bd93922a829eea64f889cc454875858a9a697b15075548e25b8b72a50b29042c551f4fc1516d10c94b8284ea64deca8d4c54d473a992a34d82bc5092aa3aa98c51a7e1616abd1434d0c25c8a90ca689428d4296f292172316a508bd1d48332d549cc15170d))
(k 7 12 0x226f90d12a4f620c3f4eb134583a92d41a2e16af0a17c89f2bda212a94be4f6434f928d3659c1aac998be4d10af31c342c70d3a8b5acf315ea7e1608531c2c428a9389312e4d12170d338a93d90c8f831a84d18e8bd84842542a8cf53986a0b631f268952274a914e2763ea13192d2ab0da684b49a4aa84d12aa24e6f0d3aa0a7315227cbd988aaa061a204a9509055c88fb24bd2aa869d5054aa8e5727))
(br 106
(br 134
(k 6 10 0x4c47509898d4645a544085104ac7b4da8a052e54499cc516b9075988c25c92b22d1225c25e16750b94b98d02b50772889bc0c85c9c4fcccea42c9bcccc61374d1159992e6345831d2c4bc2d5ea1)
(k 7 12 0x33d7d4214657cc52b210ea5baae2547e992a1578a187be45b845a862a0ce45a85f303051a24ada3e970a14b9d431850a6263146754b8a7878284c69793a56560c62847da6a5d230fa44cada6e899f4a6b35428b0a33d851cac3ac2d2e9590c649089d296a14844e885cb5430f7c8508ada8642971354e53a50be606f5))
(br 126
(br 104
(k 7 11 0x13a4bc9caf0a12349d3195625c818b74595e40d2f4909d2be72953a88b25d3f1f067458a5a5caba668b1f28aa63038e891a6c234a13395e7b20a275429728e8b87c4c1454d48f7cc9ca6adce61f30f1054c51a4793142c0cce29a7cadd160b95b8f6790bd988fa6705bc9e334d29a3a8b13c8b13388faa482ac5167125e428852f4509d4ce4650f47a752f2b)
(k 7 12 0x2467c9c4b1078a6a8ac0c95257052f52eb907b22e1e52d23958632570526a5563a7519315818328eb1d7ca844cc754b825e969d03aa5e96957c8a127433aac04b2ea5cb74e9d606123aaa557b3126225e462149549d0f17221475509525e8589ec38a8d0f03aa8693274aa5e5719))
(br 91
(br 166
(k 7 9 0x27c45c3c3aa424b8a9938971728b11250aa61f2b15243df247e06f50835a992256b5326622a4326629d2889592b87a1509103878a72e6569d50c3454899cad2e10a672a6061153accc999339c90595aa516d1)
(k 7 11 0x4bc6478c549392b32607310d18692bad87a96a3250b039892111627d0ad12970d8aca4116d1436664560695c14959155490922c8485ca2e6693cc61a21442c3c2c4a98aa2da243464c4d271eb0f7cd0c25d0f4f95249c93cc656115485319b8324e25ca2c98a763f037a8a92245c88b5a8634ecc48aa0ab1869150ea9f25c45516b123a434f54b823e7528a328b8aaa5a339))
(k 7 13 0x17b1322a988ce4bc344553194c7424f0da584848186d344baf6169f08592ef58188aca450c144e89b4ad361ac90a725e072b040ae4715e897858b9254a70fa5c92a9714e389724aa632795854c8c29e472115285be47c92f037a8a88274b54497c44a9c85a3254936324aa9590d348594f1524ef912a5e8954684e92a5c94f4b31cc61b39)))))
(br 129
(br 122
(k 6 9 0xa90aace53b31192971524e53af913185931649761f2710e2234717ca634355ab42c4f24e8ad7cb544090b21eaa89d5cd0d2628643a74a1a155610243a745590f4fa1536c1)
(br 134
(k 7 10 0x4a89529cfabb1314a9213454e9b1234e6422752398a8c4f92346a1627cc9234a5c2e62558992628d2c576ad12a22a5249591c84c95188d11abb56962d5082a7572264630f23ec2c4a53b6483ed7e928d5184ea1c8510e112a49ad0b2fa35561a28d11aa1864a35474902ca4cab27d0aa706746ae536c1)
(k 6 9 0x4dc8d312568e9571f0234959c99d561234d906990f24ea4c91a624c4ceab95bf408d439d446cad56c1)))
(br 133
(br 81
(br 134
(k 6 9 0x91c8444864a3a9b468fac10bd2b493a729d98a421e43e91b4b6097c48c648f327456624c51509b98a572390a5415b274e51598982b9)
(k 7 11 0x5e9f4648c1264bd3e9c43887da487d1927c97a5f98ab49687d8a8bb13e4c8691e57afd15f1598a544a8bb27cbd8aae4568fa354ad17a7d2f8ad2f42b642850d63e89f324ada1c54e22f44f97b155c85db5498b241c44ba06aa3caf433686ab4ac645343eb064e4be2a254d5306621f5550c9a48faaac551d0c93892b31839314b45cce63e3044c4f93067220471172c14fcb43084fcb4e227d0260c5686f5))
(br 73
(k 6 9 0x2622e4f6fd3041c48758c644c56225e6b1f44fa733109d5cd0d82f50b16a893a728aae5830d0bb17a9f3890d1d49f09958aed2a22b1d2e25ea7c4a8e2bb23a868bb8a9d57307)
(k 7 14 0x3d51926238973070a93049a3891629a1e17a85354993048c9c49894e9613e710714fbf4c15cd0c8c9a20992160e609ab4ba488b52d2a0e2fd30573230d51925cb061a3252d262a493e4c592aac5460c360f330997e8d58c9ea246952b458b561a26c8ca1a98a54b91558a89b27e621f49b2e61b3383aec2470d3d5824c5fa0a6712552b22a0868d43ab413946c561a4b5697ab0686ab)))
(br 93
(br 131
(k 7 13 0x23468a1a9f02fc9cf68313e2a527434f6a31323f42561271588715ca4c49eaa3255149e6226ca915258d461b330ad8499a162950a93dc15723443d9aa588cd388d12c48e95162adaa9190a93f656b90c22e4992a5026492d49d09464e22650558d2427e4e22d517eb44fa5442c6a32708d58c261a0fa688d538a6438ac4a28514e28d6aab4256b13881c6ba534ab094b592952e66323)
(k 7 13 0x1234c4a6a6213146846a66ab5191bf47e89328daa12a7b2b4d515a27c933ea8e9a0f6952b449b54568931ecab4aa8e621f419d2f58ab416531468588ce51c14fa58d514c50a11a34963550671ed63670d258cc52afd07d5883f45d2a25c3887d90a349556b56471908ed55316abd44cd232a4fa1a3234d8952e53951923465212468cac55a2629510e46ab44c66649c90a6e46992c5ab0d))
(k 7 11 0x14ec128647662fd07ca6d82262b12731d08d1d49d29e6af97ec7c6892a474555630956844c7c4690a4488d262b13895b5b1434c4cd389a2a72868fa12163554ae6220c9f66a55fb1914e2868d11a26a6c4da9d830d)))))
(br 122
(br 96
(k 7 12 0x21c93a7c93871a58a32c4a70a09f562275725398c539c6769304290f1f0853990f433888124c852869d28e4eab10e21d5620546495371c44e537a09f40eb414eae5270b053a4c9f09f92a3e93827e16a9d0e1eab4289311daa8831c48168aad3a9b)
(br 106
(k 6 10 0x10728c43cc959a547c96628238a2e875da161c48d2cd56ad02b5565120447d43559c5f2839669d2165d92721a929518ecec8baee0e23a92c2d66b1)
(k 7 11 0x9d2a41bc875dac48a9f29f0b98e976558973e53e0e35109f4b966950f997a3592a32625982fa8e1642d62286bb4390b4f88a88d7c9c423e717c8710be79989672512a2174126223642f93c88d0513e51a875884690ef9454e34355ab45d8bb11aa36483887146b241c51ab911a4291d32450e1e79426760852a9253cced76b124e1c45ca349cc9e764da7526282a32ec5c90a2e4c91932f38a6d3f07)))
(br 131
(br 77
(k 7 12 0x21223a85608408e3254e89d17664c252ab304a932796484c53b49d9325131436528560a9ca8a123c8889d53a2343a97b2f075496632338982b919a19aa714e7d17a7198a1a0f1506c6a9304bd92892d44cd4c466c252a17a58cea8f0ea713057211166a543c4aaa548966c940da99669255e983311251d51e1e4e260ae6a6474928e2a087119e63631e4869720f238a64b998d44262994a9ab09306469f)
(k 7 12 0x4ad3ea315149e5624eafaaa83474c99da4c10d4c676b1499274faec071499f4d5588146939db252a27d5a731925d8b337895224469274aaed3ecd12b0be18e4ebb4f83ac744a475259291d4e60ff51262fd91cac494f21d5254e94649492d84e2235833b13b588e22132751aed26b9))
(br 134
(br 92
(k 5 7 0x25e85cc51511543ab449d264c52342d3ea310b4d8156564e60a8aa3526c1)
(k 7 12 0xab4c44464b2316d1a32554acc2ce7685956c117a4ad1d4e8bd4789f27691c748fa4f0b444918b38e92529e632f4c91f49d4647493b25aa25ea727c42864b549f2aa86ab085b2485a7e6e27c92b265f3110e4993e27d4e2bf4311a42d5d571d60a6c57c875584697c4dc8c46843926539575593ced8211ac1058a4cab9bcec959765581e4ca9925441b0537236a8192939bcec43aec4c5326a8c960a6e5f09))
(k 7 12 0x15651c7c4ec9405592a748d55b044964624b1d4c65e4948fa4b1d1665dcc6160f2992748aa0a92b052623e469254e92a256626708e9d68633a64112408f3258e91ac155a6c222929e428e469d10b3a9051d656c149ae42762225f2b7e8a92764a24697a1653a6c8ea56a303ccc64abb4c89d13a4c51f4a99c988678f83ccc64a99125a89254ea8d56cd))))))))
(br 104
(br 105
(br 127
(br 137
(br 91
(br 59
(k 6 9 0x1d454a3491075ba8651d5fa3d4439d582a108dbd5f2284f5608a49f62a9906d24289455524d44d5158ed0c7d4c89abd421d293da151550c3c22c913d842a8485a662aad)
(br 65
(k 6 11 0x8ba7e6b0753d47aa1542215525287127645569ec3e4894c95a4ed4a8b11217c890a190a3b4f9f89daee060c246aeecf1b042e6a99358973e82363a992b66226a7517685a1542fd)
(k 7 10 0x1f494a6a7ea844b91b14a21cea4d51ac111a3abf5431d0750ea9113f3f8e640cf68550aec3193b45d293d8ab14a7b468a51fc4a517529ed22206bb4bab411a8954846cd47d4c897d0d4a1ea43a151522a42cfd421fa970ca25d1a991fa1d532454a51d50e3051aa18e89907aa64fa1cc7d3d51a114f542a85764c445c544291a45a947ea5d5a6b)))
(k 7 11 0x38a5c8735aed1b12f1ec3baf55e0d69baf52ead10e5581ce62ad4b8569dd5e1569712eaf619671f317097d9d17359151ec993e89926c55cce3da56628708b1ac989423e97e461f4abcc4a123a5d76fd15a2944893540c52c561e11a9b14a3d4eaa18eaacbb4389111a3a81d4fa6b11681a6d4b1d1578fa1a35835cbd7a4854aad0ab5689950aed2ec1))
(br 143
(br 74
(k 7 11 0xab1124c91e0d6a556abc2ad221a4b11372f5692f0f146536692c5e697112528798588f55882a24a517d369f052a449f479390ab4ba444ba7dfa0a54fbdc2ae62771534d84e4ee7b0be9bada5de6c3057956751569f4c8b1262ab156750ea55a7dfa03ca3662ab13e55a5c1213c8e2ab2622aa65367b1624f95698c54348ab35a955ac7)
(br 155
(k 6 9 0x2ac45956ad0c355bcc458ab9e72155b04132f59c9e6224c1454f245562b704faf4b730d1640d398589c9e72155a3c14af313ef75e8f308d558ad4f9e4528f36193ef76084bab452bcd629b)
(br 164
(br 77
(k 6 10 0x54b1c5789f5ebf42ac9f0f7484ea7b45490a958ead1525894a14a4bc157af30a54b98e3c85693f15909eec1)
(k 7 10 0xaf10b4faf450cf27b89750d62ad12155b04459052c482b0d56f31e65693e828266731558adc50582295e62ad0b13ec130c4fadcf22f44fade0a0ea9d9053eaddee8f12e5595e5b84cabcab14aa187d29616b7338fd07555b0485915a5ade3a162972dc5b98625cb752aade62dc972bc57885a2d8e1150b5ba945b92e7118e11a4bd2d0b5b85b98e8d5597d5a6b))
(br 173
(br 47
(k 7 12 0x5ebdc214793cd7a4849088dcd533829dc82c9c5060af760a7c79882a42f325ead5e8f358845a9479916c327c27e0aab60a5c7e84fa6c90a0aab6087b3dc9f10da2852a3642ab08d55ac55ac7094956c74688eb1d2e1ee9398ca0a73034788907955a34913b9210f2632423c97b0b0589dca14291a5b29a94933829ed3eb7)
(k 7 11 0xaf116b708510a4515e3494b21568c117af32dcfa970ad558a92c42346990ab52e2655e0975ebccad2427ba0ac14f91d2c44fc156e7717a2428299cf76095e3ccad142c14b84fa6427d4ac125e7b87b90ab58e9b0c15585ea24aa85d4ef2982b053e20aab152c32c52e2c49c922ab27c558d62ac9f4dab58e2649728a94a662c672770f7a2aaa8a89f2529182a3d6e71))
(k 5 8 0x4da2a44a7c478b14bb0c568ad2c62ac713e13e46c8556c12428c899828aace58222c8f1ae2ab7)))))
(br 155
(br 71
(k 7 10 0xa590aac90a3abb21e8a90b4393b2ee42b722a4be3a21f3b26cab2ee42c1156454975e85597685a1c2b62b2f08d9cc856e1165588d5d8a1235372113ef760c3442834aed2a2dcda2f4b717a55bcd2e152b70b72ee5e4aab62a3dcb715d30d2a30e427bbcd4b19)
(k 7 11 0x10b50c4baeca593158976fd1165893e12e52c6586f3132509e62863eab4428eaa105d9ce96a1c34f20a92968246cec46aec5094a54ab30b4384e662852947ca2a454859cc3562b703ea86bd0975ec355a1628722abd7e826642bb13e254ad1ee8598842b0cbd4b8852b54b19798f70a1908a58a830a963a8709f3c8ad27dee23aab27cbb43c35829b))
(br 77
(k 7 11 0x7113e2958627d7a27d76850952c53e2f4b13b90e7bbcc19d2a27d7a12a6722a7158bf425cf75e89d8a2a52768daad8ead0ab639214bcf721f0525e18eab17a9f2ee676d60c343d879a7c8f5286d14721dfa254b156c543dde656a957a27ca53f4255563dc9552ab58e115639c4253054f8873dc94c14e2c186879b0c3dd0552b05eb43)
(k 6 8 0x12b1b0e2c11ee46d1d454e220b1b41adc55848aaca95b83da2ab741c3412a9f8a88324e49de6953dd4a1eca561905214569ec82c5410a6b414f741a956f19)))))
(br 123
(br 97
(k 7 10 0xa9286a53048789f85bcc799258289f8889d31c63bd61e4dc7898f4f8c89f122a309151b061a9b1e64960a27cf3889231e6a58c83793f2713e9ccbc41cee1a3cd230c186cee1ea709cc35464f9e62dcd628a40d3af31834b10d43d3948ced4e17a9f13a63bf4a325281a0a879052f53ec111140d0229c8b24b034ebcd371f0fd14ab73785296e833f8a730486ade1f13)
(br 122
(br 91
(k 7 11 0x54d22a794c7ca1852ca452b1e5614f4112997cac9f8fc14b58c1958a5306761123d966a916692a958f0f0a592843d39a7c945494aa9cad1f0b0549c51e13e85244a903aaa4a1246565f59887a4f4329b2b4190f21e82cac8d53c344b966257416089ac3e1a28e95ace5313)
(k 7 12 0x879ec9f42c86a16a321e21e1644c9cc2d464150b28d3e21f2f12582a7c9ca4b0b4cacc4bd4e89a0a25ea78784951eb3858a749821d36a988763c8448d3b539370f087a0c4c2433b54d1e4ac9b29d8f05095c951f0b5293925f0d16650d232953631d530c752c86570521a9b898cdd1e11e86a149d59c2d3ec1))
(br 137
(k 7 11 0x78ab54a7f3da57170ff0b10f91856c2c48a1d663f43c5233dab52e24a9721a78ab546bd02b57a45d4a973da161fc3fd1c1dca72cd0b0f43b040f6b34ae9e276ad8f90f2621ed8229ca17c88b23e879ed669108d5683dacc92cae9e2b63e87a965225c3da16914ac214a99aa770f8684954a8309fc5c59d1e4a910f61ee4a2527b0f72552ab5e2b7)
(br 82
(br 152
(k 7 11 0xf15196f2b1e6a792b97a2e1ec1329b3dcbd1708b53a4ab714e5bbce3f0309b4f8ad14ef31369f8f839a9c97a863ce3e8f5b89da3c27d5a9b09f3ce963ce76a76395b22e8315b5bab4a5a7d671116e09f92b043cd4d41add1e23d4f0a797d465b89921d1f3926f2f4444391e53c8f39c95670b)
(k 7 13 0x286b398e828ad3ce069b097c0d17608735ba9c3ce062b4f388a168f14628cfe4150f42d1e1e6a70de82a1e85a3d8e0be3f8df0543c4b9468322ea72168f6090b43c85c9447a528312987a9d6f2b1255b882a1e7b2223060af34d839add4f1f0f321c9f4d92524b0524a9bc442049f9ca4b0b4789b22f452173708f85a0b2b0a779c7d82117399e28ca9c8291f2b1252d8959cd4e54d0535c7d6f27))
(k 7 9 0x4f92585a3c8b895a9e0a14e9327e1a26e9f85b0453492a9b3f1be1a21b2b21b0b479170f18fc15190c129a929b6570d53adc91a5e0b18fa5de6435233e53e09f92c4495a53051264fc358212f3da469f09f8888d4bc9f86b0497886a153eb32c6629b)))))
(br 135
(br 137
(br 91
(br 134
(k 6 9 0x8d13d5091b3b2764153b36821676a123a91598a160d4441552469422cd2329122468f51f494a1542f9)
(br 85
(k 6 8 0x3d44696446c7c21c9aa35eaa111a2876552a9c4491a2254a6b1322a50e1532524a8b26458454c96827ca254a4a494c741751240cb3413e522b3)
(k 7 10 0xbb1673b11d5987d8abf43f56629c7f958a52cd0314a4cc551613250c549ab057665115294f95089928449516a5206911cd67290ee264d64189113b7aa84f6214a9448830777aa84a7608a95281ea8550cd5f226a9115f3e4c69d894a84f6852764c87b82aa5671b)))
(k 6 9 0x1672f2b48a8775dbf44bcfd15750d2f52b050e2b448966fd14a8e8a57c9fac15587c9564ebf420493a0d4a42b0586a7))
(br 122
(br 91
(br 130
(k 6 9 0x99132890c71d64a46d32b30b348932264a0a9d0ac112b478c746c8dabe31e5e53e17255991b418ab46d4ea5)
(k 7 10 0x15b18f430a579a173729e23c7d9bcb4177434794342d67252b623e8623ca723ab39d855a575f11a3188d558f94cd4c608ab52bccd73d10e45a762646b958f921e6e0a9436b6875989910d42cec8753cbc4f94e1667d5488d8bb20d1f9b9f5321dc43acc8f4dc4551e2cce6831067d5084c939265533f4689592f506868f10eb311b35a0c9da36799668fa9d4b21))
(br 96
(k 7 10 0x24282921287055da3c2f90eb305d93785a3d0e2868f0ee43ace0a851024188724a41c151ea51279090e9d09d5588290e4150b4ecbe8f0ab3589dcdd0e56d2582a6d4ac7043987039089f21cc340d27978f321c439e682a7c9790d23e0a43b0d0a1b44ad8691891cf5e630cf3979ac19c559b64e5050b050f3558f39ba1d4aa7)
(k 7 12 0x4daec82acc4f93b2550561a9c8293e29d86c718e2ccbb4f8bb5585da72a72429ca9429e5af96188710585b1c45576275669f12a29566ab13a21d42504958a83394e63d7cab18f0552b0e4a8f085c551e27c7ca9e360f7254bd0b2421de0a9f24a871562ac9f8d88797a9d669914a4154e14f55a9d7612a9b86b53a958ef3)))
(br 97
(br 83
(k 7 11 0xab3cc2ac47a1e0611f058d9e74f15648cc12960a79d0c29e9dce48552c644e90a20a6d454f95b84394382a15830d1e629491bf4c13cd5614b0527e60d6636444b73049f98efd3ce771f10d444fd9d854c8450d59429527182905254a58a8c13f646294b110a7ea55f32b)
(br 71
(k 7 11 0x79accdc559769ba1cc724a42adc11d9bcbd4218efd4ac544a96e86be41373a93d49d375e9e455976566168711a5e977054f9051253a95942a856ec10f39e88fb1d3720ca7a4f25908639072b090b1e9e42e4f2582892cdc79a721945592b1d2aa5)
(k 6 8 0x60b1c52adc608b15b8c116ea579893b04c711554929508b14154ab795a0c82a362adfa798874148510abd2958208588aa442a9423e929ac92a3f0552b058e9b)))
(br 142
(k 7 12 0xb322229c8f31c4d94eb179a945790e1564c96243a9e461ac9b1034ea1d820f347b1c5389fa068f5b94f2168f63a1c3cd4e4dac54a15e4dcbc50853d8f0352a1c2dd4ab159c945689f60846be4b35bc345596e305e631cf35289926c79a95631f)
(br 147
(k 7 12 0x20ab748c5bbe42152f868ab45d2f10f0b9288f085a3d769f0a0c951eab25686a9e0ac10ab60923223153e442921798a70cf2b10b254a497a870d82b053e23e5690560aad8e9b125859255588ac9532569153e56eaf13625647d3785a7cab4788326c55a3e41656a760840d5320b2b92a3c216b19ba0c9da5624556a75b83591f10e282738291f35c96168f256358f355a9c60892c153e304ad55a6d8ea5)
(k 6 11 0x23e9bacc58a56830872f8ad4a91f4d85ba3e4d2228d97d66c7082accb18895a415822c49791a58c156e182798b15bc163e10ab18ca9c4796e56897c55fa2de1a4dca711e2c4f6c70f282ade3eaf))))))
(br 121
(br 99
(k 7 12 0x2231d30cf520a415ea0b19fc449fc15872b12585a3a20a85aa5ea61892c0ca38d64852a4962224e9fc84a327e4864e958593f24a5352b2724e9fb0e0b2b09ca56368892f4fc9293b8ca56173752a3c928c11832b829214748e96297c9449cd64ac9f58c4446423e9b2b93c154a25627e6f111219592508fa6cae4f0525e53c988d72f95c0d864dc8ed3c262c38d8a535cbc52921608a593c15eaa7)
(br 91
(br 143
(k 7 10 0x216a3141928c153c14539422864208553c6d460ca8d0a129e628525d622368925c56cee53b060ac30ee2f8c18184bca44492e9915b3b94ec182bd449c7897d25858894948d9e30b51842a06a75891b24e78a2430e9227e4a8f18658a9e0aa5)
(k 6 9 0x4444fc2c90890cde2229616224a582a3c528a5818a582a9c4450b9b9058d852c4452c154e14b21122a690b52c151f2b1313063a0989cd630b2172b24e81a9d4b17))
(k 7 15 0x216a50879898252888a064289f82a6c2369f82bd490a224be0aa51621629ea14a58da424acab0734ac84536569dc9c549676088552c6e0a274851b439a7297305fa4c5390c1294a935cac21662608c14c4e62d26d1252e85f4aa0a8910aa5304771b10211a5f4953a9b095a685d9893952982ab81b0e3ea7)))
(br 129
(br 99
(br 143
(k 7 11 0x56a3a9b2c4859172922f9174be4ab304ace6168f12597a6cf6a51822b495988750f3258e89515a60c9c4f64b1d488950be9294ec12421ed2aad5283aa2482a45eaab20a2a5ea2c54ab714e1122567247485a464aa5478b17e82fa4a9b13935a0a8f1254d8eeab122a76096ec3)
(br 151
(k 7 10 0x1eaa91253d89cc6c9cc2e6e2dc60a4c1d92a35b0e56a514aad0859585992833cdc35c95821332b4dc3d91d49a3d5256a6c8e93716243a1725528b77aacc182934886b4ad4a14ac14d91d24460852c14b214b053394d20ac135cad86a7)
(k 7 11 0x2cc0b72b56698a94c33d66e7f0c32acce14a7aaac3fb0e36091a9cdf1b9385586f52a9c2c54ab38bd3c498f55b85496ef5858a56184e54a29552930a5548a556c2c18305489214144aa0b2552b0c8592114b0595ade4e8f)))
(br 91
(br 143
(k 7 9 0x29d258e9e485c1411673116a758a94235325087114f2b25ea0a460af520a50891242752951e4151d05b82a454ec30ba175664152f0f72905d9492905d59d060b4748897a2c399e27b14aab5682955b4891b2906594a1a78a2c3d4afc952252aae3b13)
(br 151
(k 7 10 0x21d22f517652b0c45a765dd0c7a8488baf5296761d485295872b186236917a891116a5a1817d3b46bd49da944151ac395a9c22c8f95a6225247a94878e8752448692c4ad0a415225f21a47a1deab307d2843eab4fe2443da85762528dd1c294913d8a5459fd662ec2ba2d4f13)
(k 7 10 0x13f5391d2c566a50f92ccfe5d81fcf649576f124a2963aab9fc4c8687d4362620a9ba0c5d9571315a24c5da1cbe12244c948d95731378c32261be0a911565da1e1aa79f8859770d1253d4a58e8f52161b3d1ea42d2b52c84244a5a18c30e6a595c151f27)))
(k 6 10 0xb34c91d55a444148760a943055625e872ad77130a560a2e14a568a5a08a58eb055620ac13f47e9831d0ab0da52a0b1b478929b5fa25255c950560a45871f)))
(br 99
(br 89
(k 7 11 0x912b4569232515a46d214e63e414874e443946912b64a116b723c37a8e56a515a25f3747c21ca392a445885f49546ad16222e5f51a5f2b52cc45894610e911d61a92a56264a52c63e2a499294b19bc74272a4a3e21e5ea95b93946c9ca932f27297c954af5)
(br 143
(k 7 14 0x49c2a56ef505596e51ce4be2dce624a4ace5ea05f51ce63a0b79c912a393a945b89151b0c489122b52aaf16e7a8952c44764a99122b7578b728d867716e2ddea24a7b0ea56add5e0be92c844fa8c494e649d3f052554a20a51b041d52a1d6422449f82a95868f)
(k 6 8 0x8e9eaa90f954e4aa52b49d931578a5619397acbc30d5e5683ac954a950c14f96e2a482addea24b21276a306f56a542832593c154a4149527428a0aa30a3288953a92782a95872b)))
(br 91
(br 143
(k 7 10 0x1e4939662ce4aa328305105488a34143a9ad1212556c850547abc3a9053b9050eaa147b0c3584f8999cc6cab51a0af505f4dc51c963617d05789494951e0e693ab51d1e3391395593978d2493a3a9cc94d6a51663b9163f4e6474ad25a93a4556869e313)
(k 7 12 0x1214164f0d01d54252b0e5e8f04c55a48942af27e5655e8711557854ce646c5d4ab14184f1dc3bc94284a56191b455eb2f47cdc9b8ad4e48a91f2f92a5609ba7d627326e8dcbe6228ca7a4492a1a789591fe6e878e9154351b7aacc42976399253f556869e24442464a9f848ab55f0d3c64e2cd2d4548ac34508a556bc65f13))
(k 7 10 0xa50c152cad1f08dac4a3a790e24a52a8c92a1e3ab30bd2955a478ad17a56c34569464cc942650f37598912643c50d15d7aad24a49532568b37ec5e2611748917569ac8982fa5525989dc9890593a3c254913b89ba4e256733f47b0c478915188f5688f2b451a26915e8fd2b492a8d3e3c482d2478c4c8b8ee47a3725227374cace3eaf))))))))
(br 103
(br 121
(br 130
(br 122
(k 7 11 0x2151aa108b10f9ea151a4da94a593640d42b312740c75216825285096c529ac9b22d1ab713e4d892c1c2153647cdc969fe49e531350aec4694a4d8b78185b91b41878bb26d2993ae4968a9c9ca9cb62649ca113626d6e1372753a16821423fd3647d4e8514e418ff4da9642c1)
(br 137
(br 141
(k 6 8 0x2eca710a4ad1ab71365189b2356e7d0a08c1a99cd3617a572dd471f14628d861223ea8d6e4fc9b9dd76a11764288924d521f4bb07da0ab2a8a1542b3)
(k 7 11 0x18296a5c1ad6e5c8b351cfc6197251429ca160ca44bae4d6182812e6560a31ccaabd2dc3cae428d025c95339b0537271862a5662e4b730c5caccd61529712e39972a7152b33d82dce655172790b62cea995c812e52ec14dc3c3e83fcb9469ac43d1a775492d1e44296746b05363fd294dc214c19ba532705d3ecb5422a496a8566bb))
(br 127
(k 7 12 0x93a369b24e31c7353e36a71762ee4e22c38a6def371222dd4a25c25d86bd2e4a91ee8d916b74792716f1b12e234e25e885242975b850c8582f74d82a642c749c306430306f339171b53cac998bb93c1c818a7618c14d84d9e44cd36c14b84baa44dae426d1ab717a5c96e53c6c529725496e53c0d171f)
(br 97
(br 131
(k 5 8 0xbb31d532d25e9bbdc22e6e294a141ccc22d530f050a7c50a3d7727)
(k 7 12 0x10f042916b326e1e285358dcdc23c1bd52b3136a18dd3c284bb4792d46d4e1eef146d37271ee99a362a68da6c41d0c2e53646d1f3793c642969727e8b31c638b33fc6e6e50ca90a99bc6e8a136599fc6723254b1e9e11b63a94a128c8da6c4b64a0cf1b50a9c294b94b8a763a0e4f2b09ba141de365caa516236a7518a528ca9236a739a062a4fd1729b137454b8b91729b13653c6e4f1f))
(br 92
(k 7 9 0x4dc6c4ce230715221de226e6611aa98d8a98183e9ec52a6d2f1f0b37895239846a9ca981846aa4b324a95a6dee0f7070a7499072b08d9bd52b363d3c46d4e838549a44ba7c8d9584b9832b4184fcdc4648d4fc1d7612e958718c9e48f9771b038a46ce9289795bdc50e3e52b053727)
(k 6 10 0xc112b47d46bd11e4ad4e4ad06b712b4788f24aa31514293e835e96e2568360a9413f199b93711f6783aeca091a52821523375d91149447e8a1c4839b9e2551e2f715337c6d7a1cc88cad829b))))))
(br 120
(br 131
(k 7 9 0x3fc5ba94c3127529872d04e952c33a85dbfcbaae52a1ee51d2c51cec53446ce6767fa2d4b190b3069519677badd4a15222d4a117674ea1c54a549589d4189da3d1622d2b59bdd72142a9152a313b54bdd8725)
(br 135
(k 6 9 0x2dc3885c9c452ade869b14a4d49ca94957fa4ea70a59dacc358bb09959d2d0e13a9b93c9429d4a2953626d7a475664d49513e539364acf5731f)
(k 7 12 0xa72cc16f354d827c95accd5731f0c32e53a136a93a859a764a136bd2ec9ba3e4dae52b19172538a7294c70bab98e846d16b923645ade3e29629e365e94b4ecd47508dadcc331e42a512e46d7a63976951062e4b7478bd2e4b74dbde32ff1275385c986f75991d14abd11d52acc494711763ab90b311aa78e8a990b0e560f63587b53ae445adc28c878eace3f03)))
(br 135
(br 137
(br 89
(k 6 8 0x65aea96912144287fa5a744287b3f976252852ed022142ea429fc944293648cd6360fe4da143eaa53aa1)
(br 93
(k 6 10 0x4b52912a13f439ac7746ab427eff46cb9358732e4eea92ce20460ae42a9ccee21cb7172773ca6c2e4d64a52d3ea5c3f8949f52e4d88123694a447d3d4eea1)
(k 7 11 0xa52f4b917a1cc472a5727b0d6304b93da9c0b9a58e7534fcd6b70f635952294a14b83da5d4ec308c93a5cd0ef68d8a13f842b04bd0915063e5043c95335b3ae4b63dc42b041ddee4d582ff0a560a043d47acd58247d7a9d0a894b1d49535b387aa6ac18fae52e1f4972a61c4eeb904f2451a4b8853cadce69b)))
(br 122
(k 6 11 0x9b136a71374189d3fd3609d4ba6d4ec10e22a25d0a73d91635ce51a0f2713044bc9536b90c726e5b438d6106a529d160d73d48536b7142242ff2e536bb18e43a4227542b3)
(br 131
(k 6 8 0x46a2cb30c7a5895495772712a92ae44589f2857610e2a52a2a5ef2946676c32524e829d8e6b468f22ec50a2c52ca461a7452ae50f1d)
(k 7 12 0x2853b14a50a2c5289d568953e942274459ee419273cae445856cd5eeffa1a6c8e8ad31e764eca1bfcaa242ff2e4c3328872426b528a1b0d2aa7172106ad4e54a0bb2f21e3ab3172619424588749c3da36c35389acdc4e87ba5d73671734307ba1586a14d845ae49d2843590f1d59c94468c12764e0734dadcb38e82a88d52cf412ead4da55720ae9b1661829b5ca1c2548539a9c2044aa74b94da5d871f))))
(br 140
(br 127
(k 7 9 0x14f4b2269b98e5da54254d25297614b2b63c8415a53d2eaa19cc34e49d5289b2ec619369d4ac9cba94aaa8b931c4dadc6391654a9e6a30c89aed431b046a4c97898b70b995a5d1e2f4b92b44592eb74d829b2b52adc52d3a1164911695ce54ab913695811656b7a5ab506f7)
(br 137
(k 7 11 0x2747ea6e972424de5abb12e4e96e4a49d618975c861a76562e492a75365dc9cba9431b14a3e8499371b5b88d93aa92958612b46a4c9b2564d94b54d2b35a5d72244a5a9413e969d24a244a33092554a8566f7)
(k 7 10 0x2558f330c718e9da5c9c5295d53d726185ca6e4ef723e9692b13b67939ee97053a75860a74bcbcf75c85d92f2f3dcea4dc5c9ee2764e839284b93725d769b23e29d2763a36c30f725d3626c5da3e6e25e3eb94abf45d8a525ec36388b16e63cecb289522d06b9106c39992f2cea992d2758ea316e5c88363d2c4a89549542bb93845ae498b0c5cc9def07)))
(br 80
(k 7 10 0x4ba3661825e6f21609771d12554c0c819ee304c32529ba4abb938b330c7badc49586a918261c9cbb96c1c4d860bd64e8d89aa4c9b09b29642b311b90b0dee07790bd57649c9abdc26ca97bacc90aee46152a325c3f952b30f7948a58dadc24e9d7ab0426e657aaee5b13)
(br 75
(k 7 11 0x4f5210a9958fd2a63f0326e4ecb930c9b0c34ac9e563f63f11051bf4b628aad1eaa3294d64d4f52953626c4dbf57a0b2a6b674dc9c52a8a889fa59e4af75c96726c7e9dd7627495cdc9393a304b72ee6f3147e5b13)
(k 6 9 0xff052a8e3b0720626dfe1eea523a4a493a0d4aa3838295ee9b28aa389b0422e3a3de2631ca2bdc8b8384753183a4c3590745a9e0644dfab911d3d47a8f5949fe6b838a309e9b1de26bb)))))))
(br 129
(br 130
(br 149
(br 91
(k 7 9 0x2527110761116488a12950620c52972b3b18ab106f730452957632fbd4468ab156a71566397283a0c9c94894a44a550846ae61a28c833e82e4f65599c245573f0913dc6d6713129534f608f29e37294688912e55a3c45a9ca6a0e82ff)
(k 7 10 0x8f28c5197220d2152b0460833aaca75c8c17fd0c598c77f84692e235568f5c8c729c5592f1114ea361aa414a2a9ee8fa08c324a5351e30cbb29d0b418d863a94a0ae42154e294ab47b0e2218652c84358a32ad252e51e538b941d058327))
(br 137
(k 7 11 0xc12dc4a541608835baac2ad6eb31294191146d663f422491a094a46cfd46adc1d6821d48346b0557471fa284fd5989111ab91225291ab71434491ac155c3c2848daa50a1f4952848d10a4a8faa9236509419291b2fc9d462358246c3ea8ca1aacb37e891055d0d22831527d2c60ef1b3e9257aa856ebb)
(k 7 9 0xb2a82bb21ea715653966b921e43d66c3182618ab2cc46a9d730d0b73055610655c9d7630486add4e03dc3e4a97add66f51565981ad82b9055d056ef51fac3878b73f493c94928ff157278d87b4bd6e286ff49d832910a15727929255b8ab23451956b760d05231f)))
(br 120
(br 131
(k 6 9 0x5552abd0a38dadc147275e96628cf75b8b31462cc837bade4aa521a274195165da1c41bdc9592ae414f2710aa99488551453c9c95aa61a4c5fa28c28d3afd176509462766f7baa64ac3)
(k 7 10 0x24455a94c72ecb916e5c8852372713afd61a9c878f74e8a321e8eaa4439467badd4ab316e5d966146a7619250eab75cc3452841a3aa5518a52ec5594ac32e4a39eeb3172296856188552a9e36166a51ee97ae44792751b0e4b2b00ce6553bf57221c4bbfcb9294a75b8b711b93a445bc75462549129452adc2b2fd4aae5562e4505525b8877ec75671f))
(br 135
(br 89
(k 6 8 0x11d1fe7743226fd05d21e76b70b716ef530e4215b433f4474fd49522b789aac4362613b1321e0e15b1d30d5244c898339ed0f0d2ad6ea1)
(br 85
(k 6 8 0x24f250c13398e1e56e1ff430cf272dd4f2b0b77a88ebf44ac9d4e24ead17261bf47ea4ec135c7c4757222a91242a55b8a5608ad30450a52a0ade4a24a6b47dfb13)
(k 7 10 0xfd53b047e88d11afd53ae421c2e50f1f1e4ee4187fa1a8d1fe7953adc7ea262a416d3aa10a154a2e0e4750d257270214b69d2360ea90d683a3efd53b0c9396e11d439ea992a4951eaa1838831fe1dc9721d7286ab4a920e6088a9ea7d5ba8626bb)))
(br 145
(k 7 11 0x1462e55a60cac4595651c7c498c75197628e72514f59485cbdd0d0b931e9614e41b1d471da8c1c418ab18e8d5690a305ea0c12b51a931825690a63942a310e5188350aee0f2721a2856617261a9e5628e3e1471d43449586a183aa45c986559661728b30c539460ceb945a347fa3a61aae3e2ab1d14e5ccc60efd)
(k 7 10 0x1212554f271825b88fa1bd43d5822955a112a39284aa3c3c92aa78d89530c51a96222dcc10ea4ab0c5195a235825ba96432b182474f52e68612a2464aa30f25cab4aa9ea1126b28e4ac193895186a354853972795bc7c51c275864899dfa12abb51848acc4964e24686b95687a91f92c9c48a4afd6084948a91091278b3399d447e8a7aa349292751d1f398a344a956f13)))))
(br 123
(br 97
(br 131
(k 7 12 0xa1a2939515e3232263791941849542af879ec428b68784e9c4854188d3f5313d6468b125788a13c52210aa52850613afd0f645aa61f3b139a28b998a1e55632555e250e0a7c85193e4e952f1152519054fa361a234a950854a85671b)
(k 6 11 0xff8c8a93d91109bc3d4286c6d0a11b50d3f0524a46e6f0f609469b09f8693710f86a6ca950a22465fab3051a6e46106fd8c8792844dacc2855e4b890a4aa54db045795259bf61f13))
(br 89
(k 7 11 0x56cc4f51fa8c824b194e9ee9713107232b75c90720ab77a8b74645bc1e272b11b257072dd724ac4d5254e90a52c6e62f10264ad579371b988529372516e5f48dea0574d92926b0f3dab45065a94a33070f9a5891296564650f0af246524ed2cf64349d4dc949a8910ad3fd4cf9091928919a9ee9649552091a9848cd5f21f4f70f42c6e26a1)
(k 7 11 0xf1294828f15e9056090516ef1528a13c55f0725656a6c245425e8a126a8d2f646294bd2b632304b716e7508d285824656e911f21fa8d918771fe4e973678cab44652d4ba1a50821682a593560a86372b1fa11aad5c8a53d45690d468ad2149d50cd43d897a087b50c958250c50dfe8698d2b5bc3d3713)))
(br 131
(br 93
(br 80
(br 97
(k 5 8 0x28c8308f3a91b4ac644a88b13e3bc6d0aa91ea46d0f28c8fb08654158243447c150a8d)
(k 7 13 0x4988531c9cb720a20e1a4166e10b0504749a46951274288ba5a0dfe1fc5b91a9316e1eb2d5151a2645865a879ecaf2920452e2aff46e267d26e8d90516e6523dea2464fca49593f1b23e4e48c9320dfe24c498eeb70933ba345b87aa0ca34687aa872d46cf65712641bfe269105f3190648e5e2cc204ff2ce973348c838287b264818992aaf))
(br 70
(k 7 10 0x8344c21e3a48dea3d49513346d1f055c92f11e23d730523638a55869f091d148543a263fcc30fb130ee47ae60a1f4ff30c14c47a1ae49b9fe8f4aaa48d965898b92cb13878a292a832263fcb9a5a1a434ff2e6ce8791ab420ac741863c8e3a4162623c63a558625286c8deaa3)
(k 7 12 0x23d4613747c9d3ebd08f1f53eb92368c863a8e4e49e221ea9f42a54568ad4a927475133d5321327d1ea952e53f0f2525c8a5a1c94c4d5a474f523a94c4d322e4af4a82e4ff1e5220f74b0ffa5a4e26ad087568c748a8c28c7ba598e958c80fab7286999ed224aabc1ee267aa8e0a830915787d22aff4c8579867d5489127c1d50e82aa5722632311eb93fd2af1)))
(br 97
(br 135
(k 7 11 0x42a0c871535395e2156623495639ac20c38952469ac428e25491a67538830b93c99d3f2b04291b052554e0f24693750cb342c153f1b1677e91a508216269d598732144e92ac7538912744ebf55e095c954246cbc2764b130de11b42d654246c1495549ec284b34ec7e95295ac87d434a148d3b1532b1526b2ce5e02ba15532b0b37e9533310b433d60a8b)
(br 130
(k 6 9 0x13f2731c999ec2a65a7e96327c42a0e668b0a125471496aa48c5b14246c353f1b2364cc505e31b4681bde2a30de96b1c22e6e504df1b5481ad3e538a547906c714237a8e4f2b)
(k 7 11 0x31c31e5e898c70954093a63d9d135191b31c4a8c746d4aa38ca348c9528a95e146a9999190954948589946a98d89da364963a2366f95a8e4ea10af2724f8a995b1e5e236a508b49646496768da448da7c3891a2948554cad46f1)))
(br 89
(k 7 11 0x23a9d29696a30f5878f5518a9578af8da845791b16e549073b048c9636af51bc48d88b18f2b0df1b5c8116b7216570f4cdeb050a9878232814b44754a9da5a8c09d3d95b4b8c93b7eabc2154a4c8854aca895f4b4888524a8cd2d2b04fa590a7b4ec3d061198aabc8c95f3307b3f95e1fd022148c9527b4ec3c2160a8a8a9578a9a154a2b48516e54a332548c6d4313)
(k 6 9 0xa75bbc45ba845e892d0657050b750c74828952dde2a51274889127de250abc14ba9a0e322443ecae0a46c95c9c82a340ca918dadd4313))))
(br 97
(k 7 12 0x789429b1e28294287a9c909e2176950bb4ac86320e3192ed2b82a3c3d44d8ee53d0d1b8e8a78a93747c4b956469432b90853c3c87c6e2609b99a375544ca1a270f226bb1274792725cc74d846d0ac725d4f2b82b04538a78d93d41495a189e8914ac65058f88786755d1c57819e873587a9c8f92398a5e26fd)
(br 93
(k 7 10 0x48d1b1fa415236096e29ab741890a0b0d47cdc91a1e27e958c91907d9995305243395b84dc844dc158212aab1570521e7888582a6e372b0469ac46a6c14149d7cbea7a856e0b7a9cd51705bcdea64662e7d041ade6e918ab414439368d9ad9c25491a5cab236fe8dcc5fb13)
(br 85
(br 137
(k 6 10 0xef4b8eb04ad11d5bccc474a0c55824651d5bc3c15a8eb05331233f4b96309badceb1d57891853d0cb79a9ae1efd01ce6ac13b8735384895b410469cc89879dc53857c74ef3f126234a154cad6f1b)
(k 7 11 0x18e8d4742558f4318e31d1d8fbf48e91d1368d9091f4ae0ac10c712256a4d4e31c8f11663a9e862354125431c95504999e239a3523050ad99c844abe63e14e9315a52cf431ca752c84339195058e95141788935b86d60c16571b))
(k 6 10 0x56abc0c63bab55e82ccc1dd5e1e43cabd6e474524f31560c3c2e4ad304b74cd2e5781ee6b671f4608b93c91b4387bf44ae0a1dca1a9c3cadc5ba861f1b))))))))
(br 121
(br 99
(br 131
(br 120
(k 7 14 0x1acad2dc13e958ca0aff13e24e9f1414edeeb79285bc960ab908d254b94f894a5a27e4a9125a0aa9f92a656ecd1465985dade4a4957246487c144890b2554b0c0a73d8d659954548c34699cf722e5245d2796859859b0cd6a9276458c335adc958d727928c31546722c0ab633d93b3fd169513b358ce0bf4b25b3b45a8c29b4b98bde3214993cb44dcb97b92a2552f9dc6616a5)
(br 130
(br 147
(k 7 10 0x58a3c8329c294b94985ca4e965b25a1642d8a596a3e232b24a1625ca4c172c3478fa9f0faa3a0c2caa9673e8a6cb44faaa8c9e4a8d9c9b84fd055192cfd1ebb0e2928554a87120ca7152a9c96a20a9a8c967e2232b4965a29d826b)
(k 7 14 0x27ca9294a0ae48304bb0cff3b827d525bb34c33fd075512e465066b0a9918c38c9f44955209761c956e85a328f2521293e91f3b5157211b29464998a99fc95864444cc419673f5b836a0d532566bdc9485c87b668bb61ca41cc528e7517a87b66987255481ae9e61cfc2ed9a618a52ce77295bc3cbc9665441f46b52adc3eaa50b618a912554c3c59c2dea1f45daa28f1522dd2252acd9b2d))
(br 135
(k 7 11 0x968f2bb24b1d2228c88f24eb12de4ab908b5892f4ed27358a722c94a5a938a7272b18e9ad1aa511d45820d624a9ac234d6215624aa9c20ca794bde762c48c871464f24a52d46a5576c316630cb32d9250a92dd071d08d5496f29358556528e8959689792aa4f64b49288f50e227923a96a3576cd2821634107b5491b2f9682ea345451a7911a92ac63af5)
(br 140
(k 7 9 0x14b4ec9713e25c8347ae44b8a7ac506c307fa74d630c4ea4e5e1225c9e4498a535a76962cea8a349289f4a9e57727097a558625447a8c85a2eb113b4ac444beb60d71d49e969da5d4b2d15d858b7a594b2954f5c9392154f20d86f7)
(k 7 11 0x2ed1e4c86b60c749d99b1114a588b12959a0d62f89953c751b5123a146589cd3b7a8730d73b6687b61aa41f4b17a86b52838bd51d4442c4cb2566adc41866adc28c7347ac656256cd2d8a927cb71eab1294d62c492b34588929c53e955dc9c2d9761d47d3349d14a66cb552254f70aaaa506cd1274ed2a538f724ea7d95455c8a793e8366c4429e5e5185f3fd6213e8366c751b23)))))
(br 89
(br 122
(k 6 10 0x6fa7aa6368587f2a290aa50b97c14066a749192aae162143365b39053a0c976184e922449ed5658c955220c5291248aac90a4a96a5d6f0f)
(br 140
(k 6 7 0x56a1c7e8a7c6e0a12eb14eae42a50a2c52f11d58c3c87bdd3ac30429534f8d85f4dcf72427bc3de242d0553c43c3d56a5)
(br 149
(k 7 9 0x40c5899afd2232d121528b122285cfd864b4c32221165f85cfc88d3d9aab0cd30c558dea585bc478a5a9f8b71d423d52a55c89f9ee8f1ee2c4a59f97c16e9720e7f3b1465894a4452655d3d9a1bc8d903b29fd4f12f2f0fd4b94a54cfd8705)
(k 7 11 0x43c4fd560ab549d46587832a65e28721610f8ea1687415561471d3dd0543de2a50b12961e2960a415e2b916206d49aa442a76b1216a58291141456d6f0f4b891035c3d6ea57882045d21cff3715288a0b3f12e4e8a942d230f071548935290343d3a40c5b8e30f48d3d56cd10b559e22a44590aa515685a460a04ea0dee53d2c7b83da146f53c6c489fa51d52ab08922c9155c2e1ec3))))
(br 149
(br 71
(k 7 11 0x95618a949d4b1103f4f72352ab99881a52ab11fac34b8969ef0b25a9752c6461a2e30c52c760626ab911d4b5464a93f909eea585bc45895222d2d4b853c9f54bd47ea4e1ec975486d5bb34b914f58b0e7e16c6f2668b2172d06f16e9f1b237270b72d8de216939bc88a353f3f2168cbdd4b05)
(br 83
(k 7 10 0x4644c632c324e918c3475e30313e469316192746422ebe93a354b1118228b235c8c17a94d30586277191832752c143d63a909212a4fd14b40e3a296428d9182b68a52c7452c85e246cf71ee276aa652862c6628506798893893a5cc4d6951ee90a9a3dcb22752112e55d34d6a58c893a94948a58c8a59096412e952969a609ae0aff)
(br 127
(k 7 9 0x5553113a7ac75211522acb97e9213dd1b2323a334955591d5692154bc47b89d58856bde6a1213dd6ead262b14283ec8c1a552559734d15a55963314ac642cf1b549414867e4fd2e2ac7ea32b12a64705)
(k 7 10 0x1e31724698c6498b34c3027d2b318c94f3044acc44949555cfd8628250ca94965b3f27f2366c444c4fe3c47aaae9f0309fa68b9918b930c619ea9f6084fb3453d274fae45493ec30be1534f49d3e669ea61d567f05))))
(br 83
(br 122
(k 5 8 0x26f0318208546a4ea510ac18dc142354a1ad822a6b70f)
(br 140
(k 7 12 0x4142965dbf51b9195509cde52e6bad8ab095349ee860f255ab455a544a90ab198bfc5893a4d50546ae456d2e0fd4e9947ea5450cfe46a1662c3042b0e3612d408852ca34f108d165fe23e1f5b21e43de3433d93121e3c5ff4345842a3496a1f3b15a4293b4b0ff43c7fa1f4b46d0c234429bc977f94f286ff4ee1f5b35853d2711b4335c3c90833a052aff41556a5)
(k 5 7 0xab4150f13e58ae42ae2281a0a87b0c82a860d7051e288a1e82aae4ea5)))
(br 71
(k 7 11 0x7b0f785a941eca58187ba9632f117221c3dae4cd176c321611a8730d76f59f8b90f72509cbd4f68d52c3c1037aac52e5284154a932d9050da8310552b0e363d4b9105469e2a513a58839ac44b4e70552b0e161129f2b490a0a66adc4bac48c919829e2a5458a94c43d4669ea0968d61d945c99b3958a5d7737)
(k 6 9 0x5893eb913e58956cd30c1eea9618a92c59a25d725916e589273f466c0d573109f5c87d4b89598c6490a625560a4b5414e44713ac11122ad834312e609f61ef5))))))
(br 91
(br 135
(br 131
(br 93
(k 6 9 0xaa9dc7d14e7914e650ee27ce6a111d3d56230cf58288ea4a792932d66a3c142c382a2613f47a659b2920a496264959af1)
(k 7 13 0x852aa7aa6497252ac8f73ea5a1ce86a5122529eaa111f4bacc2530533496bdd0633566173194951d24a8eace965b24a3dc8ea4acda98cd14a2858625d673b948c32524a5eea509994b35e26b078c151a58894c15720598d6a52a6530520a2945295248c16522965a54e4b59618b90ca5cd2c25c8d52ac63a2e492a5ab124a4de5b057a9650a79bc74a3854d05e3254b41e33b59ca6268b))
(br 89
(br 137
(k 7 12 0x53a828314a3ea8452c974587bd2c9707d4ba2e5214a509fc9122c4893250a14cd8d994458a92441d47d54a2d062f47d4bae41a44d93729d8622c9b34d964294921187291224cc754a505298294b14142922244a53fc6c48a829b1522a4d22455a0cb434fd4a8b92bc43f92e1d48907f2e8ea91a08913348f8913f9d4224fe45a963aab)
(br 122
(k 6 9 0x2c516831255089cd3d071b022e4b0b4750e4853d4b453e9739528a0a459aab23a21c66a4458a0a8b25e4ab9)
(br 146
(k 7 10 0x871d47baa4116a53282946d54a0c975c8912a446c52bdde285a7b0c0ceab067acaa4565567f07555a5c295e2564ca8b4386558c74548b923d06136910fe48a95e252c4490a9b4b84792ea910619d0e53d633fa4556cd)
(k 7 11 0x20b3b328a18db0c25e229494a9a89da2c9125e0ab91525c894a94528ca91788a90ce3fa455626c4a6aa82a5b5b20a9ad8d3b4bb345092e1d4a55589714a8b32a7a5882947548aac529959b1d10a23683528915c8751628510645a949e962b99d852a2c52cf432ac63b19))))
(br 96
(k 7 10 0xa19430521655a1c55850c85059ba6c358654848550a9c5c94e2e4a7458f74142354ab94d8a514182ae43a93d52c74f555c7c284d61ad1b418850b93c93c974d8a724294a142b88935a3e9745853d0c7d09b1f4f53587d3ba8576172489d44d84f25d7248a343aa7e4fd1b0523af52955713)
(br 82
(br 137
(k 6 9 0xf718d3f0a141c6c3b87f1cc97a9a7e6b04f7884f334e64ba6c54a3a33467142359fc97a99210d68fc767eab23a94a5a49455cb4418ca559e33fa1846c84308b1399534924a8ebc63e8b)
(br 143
(k 6 9 0xb13343baac4ba6c439ea414cd5587887755d24d619a7320abd4d9344788f194f14593619b0b1594399b1d55c943586b4b84750e7726cab95d329ad16b91563d516a7)
(k 7 12 0x3dc5c8672422d9572d22c7fbdd0743085a0c9b22d0e26c3288b7fa0d633725a43a6e4ecb152c9da2cf7a1ab6a7042a6e9e22ccd40d3f0c38290e20d622ad9a8f10e20c9b58a866e10e5899a8319442c8b41a3c45ae430cd645936f12162b2873363aaba1c946193e8590b43832c94855891b1624b60b0b2ac82a2c20e5a9f90545d0d1e50c42d6d3626f254b442d6d4ef5)))
(br 75
(k 7 11 0x3caec5c8751e59aab22c10cb1334b645a0c508f25899a474f513c7ac0eb69b0cd55916334f513b45ae4d64949115392d6454e4acd3d48e9eb5b1723cc0c3d5728b4dc7c1e31f4d91f2529684dc7e6a92da6a61ea2b4655cc7d1622c3c4b9238ab8f9ae7f13)
(k 7 10 0x17266aac334b9559ac11a6b559431311354848c4c475217fbd5428323a2ecab6698630e3e0ffa4aec23576a9285ea8f08b1ea50a0e6e1ea5c9868b2ae3e10a5489150a0c20d528b2ae261526b0737aa848992d7aaac3c90a11f4959af124ab93383ca142f4753791acd39a6eb689))))))
(br 120
(br 131
(br 146
(k 7 11 0x2942e67e931865199a1729314a50b0dee5544994620d3f312842459ab3a596c9f8a96187f1521fca94a67ef75289fbdc99669ac9d93b7b93e1417bd1434ced7215359cfe262644c93b44c47d8d4a6927d9a27c1ad4a44d533f61a2c21e7e2a5862659abb)
(k 7 10 0x974fd3b226bb2268b276f714a898ff10a7909f529fe8ba5861a14a5913458a9abb3185a95ef1909130cca6689fcec4ed3f7b9ac4fe268b11607f22e273f7b893a7d1f51c2d4b2d06b9f845ae63e1165d8a3a78bb22c979fc4e5a4ec8b2ee5305))
(br 143
(br 89
(k 6 10 0x10e668b982a26089669724fc152f3f0b97ea0a14a851052d9569166a271b14142e6228e3a2448966c0c6686b26d0a44cfe458cd2e4b6085a0c4d2ef7)
(br 82
(k 6 11 0x1366925296a34157450a7459366994953928a33363b0311db190345a3626deeff10a4dd495155924b294fc1424493a267f55898c0c5ca273f45877225470b)
(k 7 12 0x47b34b944c2648f66972ab0992ac819ee9b92890885122cd9ac6d031034d52242bdc40d2246cfeab11a42a8cbf3119a19b5f51913414a0b34a094166c0cf728c0a0c0ccecd282f73a90b314d87f28c3f94745414459d55689066aad1e3fccd24a3288d82ae4d61eeff0a0bdcea1e4f742c0c4890a46c153697)))
(br 137
(br 127
(k 6 8 0x7ba5c908f794a948e84b84cde54a6b14aa190cfc26dee22cbb16554d5af7a293f46c594c33593621d2145bdd4b31)
(k 7 10 0x14a98c9c26c929ad2e485251432d5289729c496769b15a539fc8b97e6222d1b59bdc4b5ee24a45d5396bdd4a11b418a59688d9fc8da0e4af759d3c12642d06294d62245097c85a95567f25e4e142c316d195061ac8345a944c8459ac45acc8352cb4214a54ec54d04d64ed4145c95ef3f))
(k 7 10 0xcd2cc2ce3625c8d91f3f13ea593c14336365393620a66c6d1ea1893a9cb37bc0c5999a29c6914e335671d81c5c2961626ab313629ea521567317b92708553c6c29d0af725c9091b4e445d07437ba95ff19))))
(br 130
(br 131
(br 123
(k 6 9 0x45c7d2b14552845c459a8f09f5289f6693f27f3b61ca44ee3e42e4e20c5b22d490b645cfe4a22e5227616e4f414a656b9)
(k 7 11 0x5268a7310b4584b916c3948668a561a2d1f3f1ea899294dd3e1967e24b3f47aec4784bca422cbb4fcdc5d8bb22d2e8f61888cdc8f0974fca59a11e8fa5ca18834f89747a3e8b5c9ff3311e23d293fd061f47f97cb930c506564fa0c7f9ad2e0d69f4ed0b26e2e5113c8539434160cace64ad29141958fab951817e7e4fcdc9f93f293fc26e794face13e2ecdd259fa3d7727))
(br 143
(br 75
(k 7 11 0x1867145a3c30d124f8f5819eeb314a1ce8a2349f949137f9ac245ee33448af4751168d2c4e64b4a28e2f74790322c46b04a4935506b6f77fa6c1b465266939d5221ea8946aac067a0a257a5288f0ce9b09f93a669f9ad1a0fd9facc93a669f9acfab9)
(br 85
(k 6 9 0xa12e42e60693a445caa449cb348af42cd22cd13f899ea12341668535122e49160d064f0b14629e47b34b99f899c454a4dc51652a0bfc93c4c81ae5828d)
(br 55
(k 7 11 0x294c14d44f549529835f27e335ee26e4e294f52b254abeb9336369f0669cc7a89f668a95c9368b4481546d39a6cf52e58219b1b40d67411418d8b32268b206739b91b49d730b0731528b44854a2d6656ca70fe458e7372e5821ee6d524819ee14f218dd7d4ac3)
(k 7 10 0x17246a2c3d4cd304a58d9035ca8c3fc8f7b8b32964a235725b09f5c842b0cb96087b982ff13b61a32304b3a0c6d42242a493d51622a528a7f89b2068b5cb051b5f11b3f96619a11a898199d362161e5370320648636a510b46d3e11a9b81b04e62aeb94fc5393648972c113f5289b60a351737))))
(br 127
(k 7 12 0x1165d867305433729f1b09f2342f93e5b529820832e69a8914ec1a089b20c3dc8bb39ac419f4a68ada5e7e8f14a25c7a8fa52a0e7e29d821f69aa190cac958a6c9d1b256f752c644fe56042a3652a526a28682c14fe3713)
(br 123
(k 5 8 0x6199a529671b14ea192e5291b59ae446d662964f1913652841c6d9a5050b0b3a7c65732b)
(k 7 11 0xa11366f20cab3d45ca5a0b9afd06372b10623d364b65689a5c61841cdd132372b3f858a165fa791b26f634789b20d43137374ad3ea511b4fa821424fcde420a139cdc2969a244afa6e831b14e0f541d069eab11a23622b995967284a19427f89b0442ca0aac3d4ba4faec5583e942671fe3650616839b8334a1a0c6c52aac88ae414aab3f92e294b68f958bb28650aacb946e273f)))))
(br 140
(br 82
(k 7 11 0xff0ab51cb447851aae3e22e0f3315625658d2155bfcce2c4a341c39c4c46aae5b271465892185a262ac42a0c4194f210ad9ccafa9739468485674ae973941ac442c4dff1b2169392730ca5c4e5213647d6ca72842cd0ba7a0c4f69f138d88b13e44d162272b54a0c89a5d720d6459368d25689a5c52e2e2144e6a74f8d94b49e860695690b3d8994322e246cb391234d95a0dfef7)
(k 7 13 0x2e47526e49dfe3fdee8523e7f9ee3a8f79a8ff1577fc6c256a5a0dfef74297c4ae4e8f9274dd1f7e8b2c9e2623eb944dee2274b05f20e97211064d8aa9e6568fc9cada260e2751361f46924506baa14a5cd656f77fa5c518c32e6360a18db0c1fc9aa9e838dc4cb97bacc2e6660aa9e5ff4b0be4793e948797faee4e2e5ef07))
(br 85
(br 127
(k 7 10 0x1357ec5cafaca529ea2b4c10ba999ac843d6428ba272908b988336668b52850a1c752268d6087f177139fc741828d1746698275182f58e93d484cd8d860ccca6a6260c0d1b8f921116234cd90cfc98846b04899ac6e2741)
(br 143
(k 7 10 0x7a893c463a40d2785a1c529eb2107393a3713166399118e8911668b8591b4fc9fa5c88a951acd07aa36264749b24489bd493a428987751a9452966cd85cb44d8a35c8a96693f09166c6c2e67e60c9e161473f1829fc9c46c6e2613f92ae49f9831d33460bd43050e5181964a9166cc60741)
(k 7 10 0xcda0cac19b3f95866d05219bc0c25a8d529411127919a52cb45c94a13252d959b3f92c443053f4b65611e8709b98b366f0b18225b532349b88b41988889eac1a787f42c2ca8da2c4429622296172d26a2268a92d067f130929e5728e9ea12e3facd9a2ec5dcfe2624493a16a53346690b52c4c8e8a525d1a85bd65b17)))
(br 80
(k 7 11 0x1250f78da1683a266511b8984fd4689ca60ef524e85889ca60e42d297b893c4e36a509b30e4a1ff4b8e8a58a596e4f0724b0312581c2d0e24ac3294304baf50832d903959365dbfe421fe98a144b833bfe42a51076183f8e70740d4b252168da0640c98c6d0a27e96c1d762152ef55893f26c8593642ce7270989ce6a7ac6cb29314fe6a41cc10bf3f7aaee2737)
(k 6 9 0x49e6e14b3795c442ee6e22cbb9f83d4a539a6e3f1306b8b87d0fa9f47e562947d2266696233566659b8cd16665106a59487a835976b13288b52b346692552bdd1f07)))))))
(br 97
(br 123
(br 140
(br 89
(k 6 10 0x2748d8a929453a76970f09d42a7c1fd222367f4ed3c54854a9c9f42a84296264f89d2167fa787f14b2909d3f90f4f87bc44289b085a5c3e2697)
(k 7 10 0x53d1f37906a710a1067f4a89f5c83d994951e220cf68553cc41163dbc5522628b5c87b5393f072263c5362633753c85418a10d70726e2347fa850a9b1437fa0d3e11a9d2369113a7b04d4f51a2968dcc4a5d0d062363b50a154ea515f3fe2641d1f14b7fc4cf60a520e1e4c5ff134591f1e24de1f130a6cded6adbfd3697))
(br 120
(k 7 12 0x17252a6c9392752a9cb312f5387f59c0c5389f25c9b0a5274ff4f59c3c28cb3a293f10b9facd294c50a25c7b28c85cb43f92e9680be8b349fe629492494a62855289d12eb912ea914790a9421e1e3facc294fe4ed533f92c4c4f94e9683daa65213b458973daa64b07)
(br 130
(k 7 12 0x12ea9284a50975ca6c4dcca286365ca9c858659494f8d8975cacc51936598a92cc59ae50e1727f85b152b94dd6caf8c1294b630536215671b4f85754542a063064e6511ab90f6214a16094a735383dd6c9d96b2429ad6dfe304715ca6d2f1f11622c9f1438fa4f4539815d528b1522a52e53cee5225c495528b42d7307)
(br 135
(k 7 11 0x4d53f26ca714352d3a5c8a52769e2a4cd509372b34b4bacc4b8a0a6a9d2e53629cb38d87ea1c9726a7e93560a9e771f14a2529d598b92a4c12cd0e0859ab0450acd4e4b426d420faa54ec844a8a9276a3a6d4a2ce6b29054d2e524fd73254bc4c50e5a29c5284b94e7b22eaaa994850a2e4b07)
(k 6 9 0x4ed5293c1c57cfd4e824a22a53e93f5988b1ee3f1309712e5f12a9294a6f8984a94b2983826d83131314fe27210a72cd524da0e40c98a4e9f85c966ea1)))))
(br 131
(br 75
(k 7 10 0x10547489a1e8f94e21e8f5dcb44a61e2ecb144e3a1827d0bb38a3e5b5112d3c4a0a23059590f3fc38a3c3349529a7d77271668f896a4b474cc7887d2560a71458ff13fbdcb496a4af112d19b39446770f3daa44e847ccd0f3d892c4d334588b24e6713e7d04fca48f4acb57719)
(br 135
(k 6 8 0x2943dac4e73b2328b25a50aec1e25c9e454847cde4ea112a2546a60a35769f04b529aca0a739d84a9e4a125a8ea2618c9f82a3576a7)
(k 7 11 0x12540c2da1627c8f5dc9c23e1654885a3d4624a9f2168f5d89bc964f2d09f23d7614241a7e6623c2851e2544aa853ebb93c6423d4627c8f5d8255762ed722ee6e4fd069f142464a12357642d068f998a728285a7c5381c4f32b42d1ea30b91728d252a14f8b391c27ca19fcdd1ebb93c1423292a848299aa50852963249e4aa347895a8d0311abb5388cccca32323364abb10585c9d3ef1)))
(br 127
(br 83
(k 7 11 0x1130c150c8430460c7e0a4ac4acce1ad0aa58cc9c4dd278ca26bb04294af1958a53042a5eaa14c66e3c63a4163f031133292a53c50c4c2f8a694a6750cac49d423fc7e0a294a6a627944de2142852543292a42cc42c4cea58cc6c7a842a96324153523a908859abd5830f)
(br 75
(k 7 9 0xbb47850c0d372118258c7487a9654c8b1168f5dc64788f1478a124e8f8289f983370f266bc63a1fc4850547c9e332b20649c55c0e6e2ac9b22cc182a331f27e2a4923898219c491c498bf487b048e20af115660c851313)
(k 7 9 0x2ec4855646de24ad1f23f1b82a1e8911b3b90f4dccea526e8792b24f1f82b0447e0648429636f143c0cea58da1f19a3882905449194154b2b20a55c7e4e40c3fa6c81890c0cfeab11d9fa0687a2c90a3a8caee6e8f)))
(br 135
(br 83
(k 7 12 0xd69d13b3b044a949d3faac278ba1fde25483dc4d0b1b04dc0e4a7a92d2763e216264643faad1b11996a864b93a7b24a7aa6ea18a1c9626671372a93a59e3685528851ec9d0f73b09d226a53faac488fd4288554842c4c89cd4ff1b59da4214fe4152e12e9d41446d2982a148ea5a90a96262cc8fa6c4b91b42cd5eac1)
(br 75
(k 7 10 0xab08e9faec1c53a60831a74c19d8b4c65168317a818f52a681c96d22747d60a6c2acb1a6e8e28f257aa32136559fd199bacc3d8b1459561173b5988f1e4459672d095b49129d10a3ca4282b05371f106495362a4ab3884d9f4a160860a6d125a426d4ac1238713046091c92a4296925548cd9aa256713)
(k 6 7 0x1073710f1f11f93833a6e6ea5042a0e6e2e45e8815290a9b8fb0407f3aaad0e42c788cd559fe6eb3)))
(k 6 10 0x96c140e658d254baae221e4518e6c182c9c232fd50873558652acafa8c12b4d294c137850c9d567382c6c254a5304a0c95561b51b0dac1829fb03)))))
(br 131
(br 75
(k 7 12 0x10f12566bc422eb127d9b2d2628e847bd4cd09978c4e5a3352d414f525a87c7432a1e415e313a8a345e8ff2e56211e5c9feb13884b53766972b126e5ca4cee4dc43d1ab9818a74dc97ca4b920aff318cd0fb450fa4b52b290d62863a82bfc3eae53f271e24a4f14391727c4fca48f3c5220954fc9dfe11e4fa557319)
(br 120
(k 5 7 0x2a4465255c88d66a3c5e91aa71194a898c64f24151a41411b394ac65fe15f1aa344ac2d9a9f)
(br 80
(k 6 10 0x3fc12d49d0f39a548597dea2c44aa359a8f06091f0512d4aca64e4b5250752f90539cdd297a88591a2064f37095a189517e4f29668668be60c9dfe9f)
(k 7 12 0x8c8b926e5cac64e8f0bd93a9c5c9fe05547cdc1f632ff24a50c7d8cae64e9f24e5e8cd3d562538f519aa8a5a60c9d3e23238a7d730f1674fe4e82a323347d1c466a542559a8120a415ea21e7d25295669cc5153238a322660a4c5194abfc8ca1e174c182ae53e194913d452d054fbfc82ae54e13eff12ab925a27c9529cb993c145c894a5a8ea7d9a2932d7ac3d1e8d))))
(br 127
(br 137
(k 6 12 0x2c47eab445cc115a54a1e82cfd1a4fde24c4c10a94a8511b4c146cfd566b2a23c66260a6c22d361c43f6468b2f88b45d3f1f4789fb311324649b3f562a123a5c48e2e156c1b38992354246e62a7)
(k 7 11 0x4851d24248543311561c5624e51a97043cf24a9631722d2f1904860a9f6092e4dca88854fc8c978ca6c9aa0a237355690a0d650c8d314a8850672864698a553e1a44acc57a2850520a50a7cab2b69889aabe54d9c4cd548dcc4a191a35eaa7))
(k 7 14 0x8c8f51facd508cd78acc49d3140d22235723c4bd0feab8989891391a35eaa71726693607943c74b9538cd49c93a9c5ea6d2e10e58c74215424bb356649c8ed6cb38c87b304b30545628f9ba5c1e4a12553e49d5629f2346a9dea07a90e5ca34a254d9c2e49122d574328455b04b317213f35aaeca1325895c874a449532f12e48e244cd1f4b91faf10d6ab91a5e270f))))))
(br 99
(br 129
(br 85
(br 143
(br 96
(k 6 10 0x4c44dd0e7509156c54aaab2a0835c9d22127a0a1c438f2ad4d851a75872504dd053af511a2dc8d3b92126e48e4a874d94ea5092a6ca752853d052305)
(k 7 13 0x91286ad1f22b5313dbf443866be566b70957f9ea2648d2559a23446a554a19a9923aad132a52348aa553626c21c7ca44a5a1936ad04950ea52648e99a82a4566b710e2553623498a559afdb199c0f69b4c84ca6d6e50c1ad223e50b48d3725569453351d0674a92356cc5fa7919a12325518911314aa6d5a2aaa2ce51d0a319e47317ea744c616a389b28cada092b22a59a460b1b))
(br 149
(k 7 11 0x2b683311673729a6087a99a832ce6f5f1828895f8d91b4c4c193d3c0a93da94cd88846a955a30c59b35fa26c66acd6e09b3db0c26cb7a0a0a85bd5830f091a625299d1b14b435687941498a0d6e0f25891b4acc5fa4850529d82ff)
(k 7 11 0x21aff121608c1869530c17a99b0b92c3c6095a2b4c115348cf6a1c3e4b4f24a496a220b1b938cd294ff0a53364b0fa1a9c1fe9e7a899a461eca9a7887a187b6185ba94912759b250915bbd61eb31ea668cd598a8ab46099c4193620ca937c6e9e1365299a9919a59adc0f29b9894aad3f8b3334f519a7ad0c286f54353659ade1f37)))
(br 120
(br 123
(k 6 9 0xb9276a51669917249586a30b9498a961c1c4bd0b07ba2bfd3642cb326d4aad00f6ad97c95364956627725838af897ab5397fa6e3eb7)
(br 60
(k 6 12 0x19a4d9fe61a9c51898cacc37ea0eb905465f233e4859fe2565f310f7254dab419abb2b51e43d2f0a8aca4ccc4f997a1f254d892a62495f29b8f82b57266c960eb7)
(br 51
(k 7 11 0x24c5295a8d12f8e9fe61aa4334ff5d8cd3fd26256a961bf42951f0b1864961e42e3e30c92a945694a8d97a6c4d84389166a6e3eb71f2598b75c89909b8fadd9a7f895a0ea961895c3c4dcdc28e728389b928ff9596c8590b959bd4b750619667b17214e9966986bb25e1332341a6e4a3fc669fe9930c66946a59584bd26b93345492946b0e0f51)
(k 7 11 0x66bf45495a2b54b2f4348785db362e176cd30c9b136a597c942659b07016d36a5978997e8b7868cd26cb3136b711759a9454b0e4a092a6576cd30e0e037c959a7faec43acc9292f5688bc950759a947e8cd83b0c2ed1e3fd0611e87c94294f71f5990f19b1f4dadec655))))
(br 130
(br 149
(k 7 11 0x26c669febb2cc1ed72166479ed9a7fac44d90b59a949392342dee2947ea9cb326e5e14b1b3f5fe9311e23c7ea34ce1634d1114dc8cf20a5539666f8db0ca6a2a5287fd3515419152953619d1b3dd66b71fe3d4ff2e49b49885618991661849924d36855b848a6ca306b9486ba0ae51a11a506165ba3c3fcce4ba6d4ac1)
(k 7 13 0xc34dc3c53aec5b8c12dca512625475295874f4d89329452b0d4f5510b26ec34890b182c3879768f091618bb12643d6e8366acc92847c94b74b8a7a3d4a29c52a6d8246c8b9762dd0b87c952f59bd45d8b74184baa4b90b72e51ac14d8b124cc30a7c6e468d5392f2e448b0d670d07925d6e5988d92742d82c309b4692eb7488b7182c33f61f1f))
(br 135
(br 97
(k 6 8 0xb712afd20e47d257ea743e8ea214b343b0448e2229d1f7e89b11f35a958219a4a90d475628f1554367625652a783a341f24960eb1478aac441d5725bc953611d83ced4e79)
(k 7 9 0x8395a34f915a929fa5ba5c588b15bc1c4790d495074c92519b075b9e46694a264f62a4fd43a1624221cb1a89833b182975bacc48e4a1ac876088fb051a21cff15a60a34929f2539e5321828d26e3052e50c60c351f46a1c95a4a3e68647c8f99d1acd23e868c1929e56e9b))
(k 7 9 0xbb177070b12553aa91fe1672b23a3ac7c5da5f0761bf42745c9e5fa5187d608c152a6c3fd2f4d92f3fd4e099172754dcbc2665e29dfaff9584194e499866f1265d94f2f838fd14ea308ecbd5a6084ccc5397ea6e3e8d)))))
(br 123
(br 97
(br 135
(k 7 10 0xc12dc609fa2956f3b20c13746a154a2956e214a1a3e8d10d46ae4a560a6c8d93b7e9253d4a51eb3920aa18829e5368560a9c0f65bd2c4a505488af98d291d4f54ec6d06b308d3d51614e669e48d282319413a95312b4f9494182a0e361124aabc52a2c4e871214a1aaa869ed52831fa0f683548669ac852725499a7b46a9e7707)
(br 120
(k 5 6 0x86966b71064f87b9189112554a0e7624491a7e1707)
(k 7 11 0x4bd1f9c8754fc1c236853f533988a7918afce426ca74fc454a14e8529429cc6912629f838145fb231662752529e7fa14a31b2b62146309daa86f42946370741c641ee4653ccd26e2ce9ea98d8a92560e2cca3166b709baa9668688d8fb042768d9bc1ee7683548b329d9a0831ad52519bc20d52afb1c1d2247c8fa941594da363ec1106918539e4a094e8d20e364dd3f5045c92a359e4a08d68d85c1d3f05)))
(k 7 12 0x8598c648394a106b91073790741bd5530504954a3c5732b14a989eb374793b2bc78a0ab9256f58392b2767a895bd60a2e5e307518c115a609325bc3c296322b656f1056cc4ff8c9ea13147982b909f98ab66e20aa51e24ccc52320ac195a35370b0f51eb051eb2b8b827b4f5497266c147ac3c2a4b93360a3361f2b5b8cd2be462949313252c8c04399e72a52b49998c2de2b3))
(br 97
(br 131
(k 7 10 0x23a8d2552f2aa46a3a94b34255762c4cd255fa8586692b552aa22b395559a4aa0e37191152e4a5a6a522959af124ea288b1acaaa0c35906bb998a711a37a7c91aec3e8b1aaa0e3608d9c55220d6f290bb106a98d88393d065705)
(k 7 12 0x11f538548c67b14507190794d94f0f14e20c419f6568fc143c479a188dc163e26c1528528a0c42a5ca543c26d4a15283a6c1656b720a4a8594c482aaa98c6c31957435383a957234163e464f109d41936510f1549d45499a0ce8d20d624649890f9e9ed2aab0b923695a69190e2a79fa470595bf44d94e47c5291b215583cbd43c9572b256a787853c344cd1a48c7c2428d2953624e8553cae0ac1))
(br 93
(k 7 11 0x7ec8d1b09986855c6636a712e3f54e1ec414a6c64f6466631b1190f705a68b198bf48e93f878569226519a4c562858c848d360ab74189b16297ab416266a0a67419052e44aa0a66a354efd91cac2c50605d41c6c5b91a2dd2e2530d41cce0a454419272b2522de2b337882a5492e60a4152a9f2c4415321e495414cd46a9c254cd1529391b054c886a149528b0558a0e4707)
(br 85
(k 7 11 0x86c7456c64609fb2b182255fa33452ab4c112afda1c7c42e568f8a74fe860cda1a9c66905262954d9434c44a93250d1acd53cac58a0a4d833cc4cd4a8f927cb147419d1acd53c7dfa4143ca4282a6c90a0aa760c8c14a4ad0e3233429686ad3d54e24e5299aa7282829533312a244c111aa514acd53a4c9e836b367e505124666283958a7464909154a8a982cce3f1b)
(k 6 10 0x256321c4b90ea9578c1c16e529345696e712545bae686236ad3050f0872555a5cc8d1a12a2728ed2e86256471f09f48ca556cade29b))))))
(br 97
(br 123
(br 135
(br 131
(br 157
(k 6 11 0x2c4a10446f68321a8d3d916a904a911419ed522e5fa971424189d54dfaaf07b20a94a1a85468851559488d869ed522e5faa72222361a96820c71aaaa4a70fa42a8454eaa35a9652b7)
(k 7 11 0x2551346aa454a5c1298998d42af12989adca7082ae5fa16658a5c9f388b95b9254292315291c15ea4dca0cb45c9e32516e38a4a284a92dd0b2989a2c4893a509fa2844e6a6835498224aa114a4e61a2ab194e529a9a0d6e2beb32735353821672968418e35594941828b94364b5908d9cbd53f1b))
(br 96
(br 137
(k 6 11 0x9aa6c2748d0eaa113a50bf4578fe43d0e6a0a721c9e9d1e431a5243a864b4b10e0ff16643ca4d641a84869297fa6d6e0a194d2d4e850a50f69d2f5363fc9d495fa97)
(k 7 9 0x8da9c508b9a182e63767a7a6c25d368d8a18591b274a592eb9acacc12eb7599254d9058d85b9729b26ea1a9e770d2360a142c6d4e42c4f93a50c6d6613e495423cd0c3193f374dbd453859adc4fd0c92bf6962529c95f42a9e3607b9a9faa79d91b2cc4687942a7d371f))
(br 91
(k 7 11 0x14f11b43676a1a9c2a445a9572434b94d83f67f3b53c7c92846906a90d6a1276a79f929143357c8a1c852552c4c244a114a509964a15250c961a464284a92969f257884dd3d72494f185959106f514f1f125488a52450627a83495434f8d9250cb29125a592eb92425052992bc415f31885948eaa925a9ea52a5418910ce8550c6e26b3)
(k 7 9 0x3e44e8ca27506b326e3e63e4dc8313d31a85669f1294d6be9189dcd5f2a70b38ca3e14a8309752a6c20e86a712eb342c440ea42c6d662b28d972b39281eeb29d2e4123354e9733b1f31b8f85ca1ca717221e83230a626cce274ff3da5c46d4e50be44b8974e972143358dace26fd))))
(br 79
(br 141
(br 130
(k 7 11 0x29c9b94e2dcaca8aa0a9a858fa2442885539719b8a728c858fa94214a7a1846c366e1c47f23442a9c4690a9b8fb04428c1294bf8a1a6e7360a15060e6c11297a84527a5dac941b1a1542b329aa294d43553349272a32d11a42d16e24952dac8b3d1441d0e521bc42a0e8307)
(k 7 11 0x2cc3e8ea49d313fd0aa51464288552875918aaacf2914a1c6ab1983a34609072cc1856737428c120e5990d9ba16e220e59adc83a4a283072ce3220ea92ce6e8524a24b0b9bb04ea214c118242c1e52a121a0bd86a15660b35ec366e03aa0d6ea5083598fa98a1a8514193c960ef1))
(br 133
(k 6 7 0x14a82adcc10a12868360cdc2750a608b95b8c150acc4350a4351a2150d50893ae48cc360a46448c8342cc48290d42c9de307)
(k 7 11 0x3045285cb060a8d182a135c7c4191914b82b048fa32fd1223c50ab72dacc4360a7890541842a5c6b075414a55b97142a0d17071197e8a123eff20ab93c56e02dae50d46850ee30d42c15829b0b93fdfa0ff8cbf446a964a536c182846ca44b91a872f429ce65cc162210546d14514e2f10fda28a97aa2e0f23)))
(br 65
(br 131
(k 7 10 0x51d5b0949ed522c50e53cec549630b05bcec5bc2e7e5f2762c4a92de164ed531fa98d7cb78d9134ec78a1b3f295166f0aa8d91b275fa25af11e33b105249e24ec6d52217230df0560852c6485893d5677051426688ca535352bc56eaf)
(k 7 11 0x3ea945293a2949daf9e282acc4ed5f86a0a46531285fea70972948dacc94cfe328290527e2955f193dc442ccb98289d2e47521caf898b32e43d842d7d671b12e48cf6ff8cbf4858af8d9131bc85abe46434918529fc52abe375582b042160eb4f8dc35e2127166a7c6e1a2c4752669fa964b558287b25c06348bfe3685a94a78294ff4f8d83fd3e16b38c91b2e42a4a1166a592bc626b7))
(br 72
(br 131
(k 7 11 0x29c8b13b538a75b96c1ee76970b681892a6ea18696e4ed4e24af12330d07b86ced2f2f125255425b88c91b8296c9dc8d4e56c4a60b3b4bc7c20b0d5494209554ced2e4ed0b5b9193c50514282a1a414d73b131435e212b5550a0b1b539bc9393a1f43064e658287b4b91942c929527b2dde2af)
(k 7 11 0x40caf0fef142c378fe14b1b5394f598b3b1c1426d82304609671b2c7251660dab1a6d832982853adc5bc941a46d3e54e59c6de30d1334b842c6d4e23685adc91a36fd59c644b903434fd508b714a59c6c5992efd8c8b31ec5289b4ba8c2e52e2954e59adc49e7654cb38da0649ca1d2c93c0e52c1146172b74d89759d8e0b1f1820df253f4af9191b14259c9426d2efd8c91b0b759c95e313))
(k 7 10 0x29c53a950712953c8c5b852add661fe2161b1b5388da9e0ef111959891c1c8caceb6465032222e4f18c9ff234da5c5092e1ed5e46cf15b8c13b8b74d8b72bc9759878aa4598f6a1142b72163d9e2af10d0ef25788fd9191315e7b8ca5e0e11983aa4b70b3839078ca5c5b8af83bc67275)))))
(br 91
(br 130
(br 149
(k 7 12 0x19c8997241a2c5393641c6c7e8539374b14252a0e375b21e4b90fa188f0f6a724210b297a88b19ce2838d9fb3f14e5c88d9cc6714b3daed421165dcfc1ccbb509525cc6d0624359144489d52e20c47d1633a5d4b4d08b2529799a4e20c398732ed07418dc1c4294a9397244cb958d374689726e26ce28d948a513652a3642c1)
(k 7 11 0x20f1b23e46e0e47c3063f0314a1c63e83c6eaa91136838af11a8b25e3e41c8fd2c529ea83a0e369f143868295161e5513048b4dcbc2266b1b0e32989c3c8d886c0e6e23c834351b8388311a6b4345889fa0d527d25e7a8c19ba8626bb))
(br 120
(k 6 9 0x13675214cd10a9099aa50ea4299a52c6c1d6165d852c652966c1c5288a94a4bdd4fd3a852a2b431153aa52a1878a91611fb453aa857713)
(br 135
(k 6 9 0x9094a29e7e10ab1285f32b11b90c4c25d52226855083d536a126e89a15824ac50c4d4a6309ba185291ecd9b85094a4851f3f9584555225d4252a0c52a2a9b899d414a285826b14acd9590d2862729)
(k 7 10 0x1e43ca26c10909e6569714d95c0c1d66649ca6c5616af22a1e4c60bb15a6a521e460c4ceabb27e2ed4b2273f3da0e29b4b4fd1315e44d76a18a93949caf5281e5fb4b49c5291f3f1fb134b88394b5f12b2ecbe0b6852954e89a842c535328ea29a29b3f5d9ed0a44cb1162cd8a8b106753a16cd52a0e3719))))
(br 96
(br 130
(k 7 11 0x28449e5687a944ae4e40cbb9baac26e6e8fa0e284bb8989aa4e7ea3c5e94a9b1fb0795a5c3ba26af04a64f4386899a6e6e08da0ccc93c6e3e43d3349c97958508e249d1b2ed1b292568dd060e9f21e24f2b43c915288da4f2b0fe4daec4ae36a1c3d0aa7)
(k 7 10 0xa7a585da6ca79085ebf6269724247d0726e923f41d5faaf8994e40c9aa3a8a9e52115e23577139ba844554e13f1f12e93cac93a9c46cde42176a7262263237ea5e26ab2569b92b1e52e4ac3d65721478f50f32b53850852a850d4da5c4d9fa45686214bd9aa9e270f))
(br 131
(br 130
(k 7 12 0x99a5c4cd06af086871b8a3e20d0a9f99a2c4fd4e3f55e23e47abca7488aaa7f1906f14e4a96c9fa0d0a214a938ca5414fc6c538a9a084191e53c6ce62367ea7d164ccfd49d2f2b14225cfa4688313f46a9c4adfa973d87ea841fa5f50a7c46d5246a1aa7429274ac41c6d1ebb)
(k 7 11 0x21a851762be1715162668bb42c9c4a59a2ed4e113254eafd579272262ab3966bf52f2312e42c3a92a89bf55e9382152afd11f0b10a7ec4d7616253d543354e27cbb4aa26a12264a53f2e22bca339669552f562838dc642173f49d3e5392b4b90b57976256972bc07b3aa855e53aee2629caf11a42ca429c75aa8479bc8552c659af1))
(br 126
(br 137
(k 6 10 0x671221d542a39dc8288aaad05338f1416065782860a7b0b6414cf2326af927f1587833cad76a715e3c87d338579ec989051d542672d8419d4850fa9899d3a1d50547ce297)
(k 7 11 0x46c3dd0c5dab6a18989ec2f8f73f8da9c2adf219a8dbc49fc644aa0a19af113b0f7cc9d1e2c48ca548ca470516252e3287a0a8309d878b110acd2563227f1982a3d2e19af10b12359aab135214cd78c6c534bb3d8852552f190bd91855cd5f30f29a91a361b47f29a38a5e7f0553cac2bd4e2bc9d01e536754a9ec27672714b85593e53c6c3dabc978c88aa7c57a9c5248b95a5e0b1f))
(br 71
(k 7 12 0x19af914f2145442cb91c4ee4564e1fcaf53c7cf52aa1e47cb366a3354af105c9566729450e6af926aa77ac3c53a420e6a738838c9e3e2a29aa9deb0510a4aa0a1d495414579dc8292aa73d8a11bcab24e8312a66a9e2a29c0cecd378cd5585941d345393d41a1416290d1d063355620cab53ce54b19)
(k 6 11 0x143051e51333a6c93a0c8fa26771e24f60a416267a89ea963213566bc50f41452c6686464f198a3e5341eb2366ca48792b5dc142e92a43c19e9b2b0a2f582aa542a7)))))))
(k 0 0 0x0))))))
(br 122
(br 105
(br 89
(br 123
(br 91
(br 137
(k 6 9 0x4851d08b1ee6a2768209d679ee5343087a768219e7ba3a161421653b4142e8a5048e889a0b045290ea12569aa4556285411034ad2250b3e5325)
(br 133
(k 6 10 0x52483a7ce443c8717c4ea1a55d3e731d099a4cb486a9f2f14f3990d28a86d35064e460c142461b4d2fcac978beb388f958594d4558514e86147d269f25)
(k 7 10 0x121424a4ab70d21286d2c436b6436971f0434f6a99cc87adc3c3da3a52d214965e1ecab8fc0c43c9f33d061230d538414fb6b21f5324a539064bb1887a1a4d07d216a6a70a56790da9a0e9e53c4250d4fdac82860c149a53cbc5693260a1a2834d87d4ce62448f2750d28a948ad2a442b04a107525a461b2f1053e90d12e2d9d4734888ca134142dacbf2b)))
(br 96
(k 7 10 0x438834951347c2c3d840a1a7f31c89a3e16c921a20a9d25f0dad945435364250f29b0d28a4861aa3a46a9c16564ad2521c9597e169f10f0674d8e69f21f4926843d0a414e72b10e33c8d4e13f232470527295a470f08fa7c2e4a42c90d048793d3f88547c74a488f8582ca92851b475a0c9626ab)
(br 86
(k 7 11 0x99232858c723d29649327b2422564dca4c250a7c908a24889192aac90a922852115618451285373312a41aab2b868c72427310d4868691a6cab18e55cae1e4352124a97c7439c8e064d521091284f72901ee6b1948a422ad2150c9626cf)
(k 7 10 0x10b26695a26819131570352b3c879218984da7c29c963990f43b2490a1287b3e5e9919210248c149915b43b265e2750d08182a1b2b4f92b3252510ea7ce6162945ac351321a506268512250c4a9071948d022626910681102c986ce59ea3))))
(br 135
(br 91
(br 137
(k 7 11 0xad2a4f73b11625e75414cf3d88ca426913548482679ee769d0f948686283219284d542489ecf9b0aac9d91d4d42863b3ba189127a67a865f0d10d2a33526af9428a112f428fa438a748d442868e9d93256c85531b081889ae9854a4e830916a52ba9d25aa990881a758204139a2439a0c3f952870afa1e6a8c935a0a1542d5)
(br 67
(k 6 9 0x51c46c50952d54191d06d25b554f3b1aaa494992c2c14a6aced0635490c6c6092250aae4b43029d0a91485524c84be36631ab3f509211f290c6c2452192b1c5086190b554b5b)
(k 7 11 0x992840c32ba087350a941aca79588f12250a9c509ace626486a9e772f15b2a72bb192b1531ba78a12646315f569524ca3c27b1b4ad4e4bc53d4cd6a5398528fa2a49d112c1264d26aa9c5089d3554e5d9dc8495a4a2944fa6497aa642609391cc95a361619ecbe76a7216832062766a54c952305)))
(br 99
(k 7 11 0x6b1364892a47b246a94a2442464aa5828d54ac2c46d3b4790b24a42e72217393e50b1b5298209dcf521ada4aa51219da16956aa1c4a8a721d224855a6a8429129b0671ee0a9121d82ab052d0c7ba08489ee5e224348f69590897a424ed0ea52429d13b504c24ec7b40a55aacf)
(br 83
(k 7 9 0x1f28710e9f2ac14fa9c6d3e3249155a3c9093b4ae5e2ac9f8da644ea3610b1b43882d4cbb10f1b4f89d21556c11214c85da42994f88b12d1b13d5d8973b43839a84c15588748445885958899cc859da0425f1342a859ed5)
(br 67
(k 7 10 0x858ab42e4a8f1225a8915d8255929109a4aa04a14293525e89be456e7218577214cc6c10b1b2ec92a9f0b47956c103da5f1b2ac254c2bb4f88198481053a1a772109fc4d434ee429910a458859da859ed5)
(k 7 10 0x4c9aa7b1054c9ab0b04dad8c19092524ac1828ab06342c6c54e3655a168f3552a9f121558a1122ab56889a42a52429925e296421ee26a124695a764856747c55c4e8e956ab3c6a8ab1fcbb11e485324e4bb106929374760c153e050aae860f69d132ab90ab4284578e69990890a643da86a189b559e77)))))
(br 133
(br 99
(k 7 12 0x811d50595d240c9244f73b1d4be8289105f9ca94d53050f5b15a0df1b649314652b6aa545193a5495a1d4ad4adaa21c15a6f9d9394395f5b2761bc972b5289503d9348f9d95ea364cbc4aa5a24aa3256762b53909ca448151b244ab555f1f)
(k 7 12 0x1d54689b249ca6547125479aa97050b549d434be1428321a5f3a93227254c6e76156869358da4a910e627484a14bec18289d2ad098990d0a23a91343b544b53a52515868511d450a1dab7f22643843d6e360bb3b1d4876a9849a9f2304a18693a1d4c96aa8e5eb7))
(br 103
(br 106
(k 6 8 0x16e9d89889a949530d048f94189a044c93a2ed4b48c5da64ca08740a949d256832124a1dc672de262269099d4a25e9092b5725eb72f92144c45c750ea1)
(k 7 10 0x20a9118e5127655a9428992508aa99c6492a92a268712264a9e5e9912989855d06422767323e5e2bea0d0c2ae87133b941095a0c84192953dcbd8ead23a908274f7298991d4350524b139f905157138f84cab421d8ea5143908524f6ad28a745385d21e4a13a7b89a4417c48c4cf610b0d43a865eb7))
(k 7 11 0x60a369f182ab0ae1853d3f90523a87a485720a439219d9fe4a0919dcf54e292a88a194d5454583052526ad0626284bbd041ecbe25cbc52977425224bd82276830504e8514887f1754329414f63551d05091248d7e974155c4e3eb715a609aa18341356be4156e494954144ab24294956a9928708f2967643848975054ec8792ade5ec7)))))
(br 83
(br 121
(br 129
(br 143
(k 7 10 0x8d28541283051394085f295422846d20495a08a5116cf90ad45588b26e5e82b244fa3a46e5e22c9b274ab8289f2aca9a9642c112a1534510a4a94329272a29ae562a4c113a631424e9824a9cc1b49598879262b4975421b5823b8d84c53a710d63cb053629436b050514b211125292e284c936a5556c3)
(k 6 9 0x10513e1833d4169e1864fc6d219b94f1826193d39cac8d88d959ae5ec71214164e284c12429d618a13054745863cac63c9cd6cf18e13d2554235aac1ad56bba78a50619f46193ea160c866f0f))
(br 135
(k 6 10 0x2845dc8ccf1428fb0422cfa4793d4549eb046099f3726e97d6cd6c724e5d99e176950e6c71152958e6089f355767d15205d39a7d76a1ad80c34aaae8315116cf11545b063f21)
(k 7 10 0x49d2f061cbd9f2b05a852cdd828b67c844866e8d95b2433b14a1cd5a60cad1b262aea571597921182256629ac6d3b0a319f215692160cae4ec7121959210adc854a4859e1ad2160b1e5e06b60b1c5298e608c767cae4e30448893ad68249d832b12e5289d116b5678a560c863f05)))
(br 123
(br 96
(k 7 11 0x11250b551d30c10664b56764ec4265f2b498a8a929cc75564752f61a0423a8f4991f9188fd044ed1e8fc75565051d54d6e61886cac86a441ae1ac91928197c0c9591d2570d2730f9d92b2770f47d561924363b2f1931f43d86c710f285215592f23eab8195348c87898cbe1b4d142992128790f28646ab21a91927a9c16569f)
(k 7 12 0x4352f4993e43556ad12b848ab8993b27c449422626d48aae1ad50a96489f56ad44ed0f6a8a9cad3e23aa521a87b5556c70a98e9921428fc349dc3c48d3f54c4daac325e08d95cbcb6558c924448490ceea63268212186cee5e6aa244890947e42a54584a50d2629d14d48b54da26505449293554b2b4f848c344861a24652485ab2b21a6b09dc3ea64861a6aa2552b7))
(br 135
(br 96
(br 144
(k 7 12 0x10232a9423e0a6aa748f926b50c7a09f433cb6905b2d4c49cee5608167cacd61270d31c9f4d8791b44099d254e443b5557270f232942569395a8772045b90e8b31cfb152d6a3a762ac50a9497a3e5095347a76b221b2f0da8f498ab11e8f942a533823d261e5865bcec4da1c33a64fb0308722c368f2a1529aa30c434da45adcfabb)
(br 124
(k 7 10 0x13b25a9ca6e3bc6c49d2d9da460c34788533cc3ab8855b9ae573d276136459f4a11ac9d99e49d0f0dad94d26c19536994ec42a764db3e572f12748d2f9e8718e9418a8a19a8b70fa9904b97a1c26e5ecf238b51f59313)
(k 7 11 0x11b25e47c0dac32829cc9ea68f82cac9793525e8e961829b51e23b130cf9acbca092f9ac153a4754920a89cd444e3a5064a6d559134bca0a730540c0c4ad3b3391e8d8a4b0c634ec1872b35b3e5e2369791e9d23e4bccf23a160ac71566793e2dcc333d233593b48d0e30cd58989dc9c4f89f8d89327cc395ce60a08142cf410ac34ee5613e67a6c45cec87adce449c87ad88719e8189d265f0d)))
(br 91
(br 144
(k 6 10 0x9d264a913f3e53a6a9f45d86aac26d5488b2a62a44c266a72b7ca3c2a62a2b49d679394ec95ab72f44c34274993b9052653e45836cfd1554c7c5286d2a67e495618a99e2c29ac6c3f8e654b55f2a1)
(k 7 10 0x8f47c4ebe433c6d81897d84894555225f612251513a45b3e1a236872c32f15122e5f137c9c47ca0646e1a3e55b06d3e51f2b15b43c365e1532b23f034360a112a94346a8d54791d3ea1af989a4454a0640c67c34f99e881cec7c86b1528786d6c7c909214bb2b9790d06d9fa2aa90d64d6360ee174c7356abe626a1))
(br 106
(k 7 10 0x4353f13e255572310e2844f4ca36a4556f9090c6c67a432b4f890a7442a85f24e48da3e959cc33d42854a9212549f9f287246a6cac86a3e10af950a433b54b0c242c38d890b0e76255215592147d2f12a908c397cad9ec712a30e262554a91844c82911515867a717c8a5036a651ef948e42bb)
(k 7 12 0x4fc9f9564fc34f90f95593ebb13e55b1c5492a4088725542c3176294a12ed86295562d42d5264faa44faec27d926192163a242158ea512f16b3b498b52ed0e48442a858612b3955be6368f0909429f13e44c96c85f31b5da6432526133214f90d2451322a46d12454a55d91563c855623e954849792f90c3433895a76679089b11a6b97b1d9ead))))
(br 103
(k 7 11 0x9925e1ccab6494152d210b635cbd8ead27609182cacb644c36c7d561058fa4497a3ec945adc4be1a6392f31c4be1a0fb2f63cacb621b2b21aa9c7d1612f2831f40d4c4fed6339925692b97c345ae4e1872b97b1cd644c9089f82836c165689c9c50539288478f29fac9214151333c7d56c1)
(br 91
(k 7 11 0x435768994182cfc5d92b82a7c18e8e94a8222cab8988da24a5236c130e0b1f0c6234a99d9861f43ea449312b324da549054f9cc0ba91324da3b8d9374ec4151b2b2d8b5324174e72941427a46976573b21c488c946c4d172f)
(k 7 11 0x31a0a54d1e4855a9f15aab0ab56b241372f264494b64d93d54d17054f8ad324324672b8c936d043ca821b64a9cc7498a424960a9f55b044a542284ab4783caac42c158264b0c559864153e4c54a082a9636c34784dcbc47e9647e42ab56837a3eab30c9095347e0a9f0c38d93630e56244c930cd64acc39d84da7c9382cbd82c7))))))
(br 77
(br 99
(br 127
(br 143
(k 7 12 0x9ca94475520759caa59252a8c549314854ad50f27b86a9e6424c47ba4423479adc84be19ea3262f719f214192907b9ee9b1933d1507b9ec9fb8abb3115667c84e24c44564298a34c90f652c64488cf30d052aad07998a4213aa31213cab456a629ca42a52f8ad19e82957551e4e2c1)
(k 7 9 0x2544392aa9294549154651d5288a89a4aaa592a315e4b50d4751954b548ca2a678254f78cb3d2219f1d4644ac568214a67a8c8cbdc8da1a7922a8ca5662ad0c94754623acf27cab5691b147151493ca5e51c754ac1))
(br 123
(k 7 9 0x10290c0daaa504763ec351921435aaa90a512f81cc53e2955625f2b09dcbe6e1c555466570d25658551486870f67ab44be422ae3e14b0347e1230c9f26e27e56cf23eab86852b3c9f1564fc7e0a2924aea28512b5592152ce61ec1)
(br 135
(k 7 11 0x893e47caa423282ce502a5082a7c38a4a87548a94954a8f0c9a6838d353e485561ec186834324a38d644d46b254c2544e248cbc97a561063d86b46986863cc859ead04fcf50d3ca0a0659cc85054e89f242cf2ad5a256a197c25ecf358f21945943cdc20b412ca43250cf4bcd64ec2c8cb43439253cd254ac1)
(k 7 10 0x12523eab0ab27cc38f88747aa497a3e47e424bc3da5497a1d520918da1a90cdc3c8c95052b1f55b549b85f2bf251e63e4dd4712555c7c90a3a30c879b91d92cbc82a7d4ac123e11f928793acbd3e2622452a90c7d56ad))))
(br 123
(br 96
(k 7 10 0x21e95a3aab18623aff57d5650d131ab2b679dc3d91d49889d1d564750e10e5911eab4087f8356274747aacef0326e56850bfd0548c87a0b43908ab1398ecdc5ad0e1a30d2326492aac265422b2ab3564b1f125979ff438183561286b3c4792333909435aaab16a86c16569f)
(k 6 9 0x4e50d139869fea9054c4e420a250aa61a2d21c6aa5093ea913ea581b5448c86bfd261fe7b48d3e1528b4352b15b0312b989314c93147a7e5eb5))
(br 127
(br 96
(br 79
(k 6 9 0x3cc26452bce6e09399c779bbccf3210a1ac8b53888690d48542b5242a59ba1c8da4e0f30d5a94a2d490a963f05)
(k 7 13 0x4c90e16452aed9f3705db550f132ce3254625ccf0a389a1d161271431d1c50e82d0c23aab9090f3250f372669ac4cef0d23e9ba764c852986498bb4c957379091f82867176571de2622c529573725f134b8a51c4192b53c94a5dcdc90a3a97c4d0f031271c50e23a979e42accf21272528a533992879b8ab51ccf25c9b91b19315486ce11cb5818a345a1c26f1d266c9559de26f9))
(br 93
(k 6 8 0x9924ccf2a495091868a92469913e43a94cf90b5481852a1c29606972ce45b3c9894a9f90bcc23c4ca1df23e50310e67c85ab13)
(br 90
(k 7 10 0x1311331f09ba271547aa44c95a47de68b12356a364542854b3779a7c648932ac3c92a9f56c34564f24a895a1890a64f39b88aa627109f3ccdd1347890cdd131431b142f343c0c2150e4aa2625450cdc21d43134c88744d46f9)
(k 6 9 0x2149512a89be4f31aa7cabc28c3a9163bc4d422867922a99a566225e4aa269781ab4284a5479393254626f030ce4b89781a942431f4baa5e626e9f25cf90f390c0c2431f4baa5aac3))))
(br 135
(k 7 12 0xab3cc4c956799dc414955595a2945094a8f1375494af361838a3c4365e2ae42ad21a10ea17c8438e33990c6c9b8a0c7d3790bcd6a20a4391e4cc6cf35d8f32652713747a1a48532798434ce85485567912b55a1a2ac8f4356a2365952c147ca42525251c51e55823ce2b586847a1abb07147ad4a59ba1d829f05dc85e64849f21a955689d105485569f0a1c9c7755be43b8855d8792267756c3582cf)
(k 5 7 0x1772147c13ebb15a52b0642306562ec90b060acf)))))
(br 86
(br 137
(br 91
(k 7 10 0x892825094390c549f87b08d264e6aba18a11425d6ab3c485121c4a18a84565290d0d9f0d1fe6a8ee11fa09451e0a2918691f3fc4693b28cfc47e87151193091aa590a2c46cd58c9354ecff909694bd2e2e29dc6425c27a84ea3190d28d44a3844c6dfe9dc867e26494a84a1c862aa9)
(k 7 9 0x1925d83baad824fd032423248eaae06c14bbfc609924b8c155bdc6492a09f9ed42c954abc3557635494a6b435582357643d3755d0e1a2ad1f23c578389dd562826721a775dd0c4792f2f0ce3bb552acf))
(br 143
(br 99
(br 133
(k 5 9 0x24b414c4234d72f055a4531282c12fa4a17c9f2ace2a32c2a089f2ae6295)
(br 127
(k 7 10 0x60a434b46c45956710f73d846d1b2155d6c55a5446e424652919e46c84e225e3da5c8b242b72822463a46aaeb61eccf2ad2a6b1162826ac84f6234cf242b71213a9215b9ee960a3255213db3cb7242d59d8894544acc498c863683)
(k 6 10 0x13b2aca0b3c8d91baf95f5ba76295561ecab4ad3b67c8411ba9a0d2f4f9215b8504f695c843d9074b679312543c91a17e832155c0c54d3e57c41d4c929214c5073b5b8913548d1dc1ccd7534ed56f7)))
(k 7 11 0x2ac5594381887a06ab4ab3c558833d90f6787306990a747b9e72b1fe79c6cab2fa7c1aa9781881aa4af1fe9f9790b0e2ff518cf12e679c52a3fc22d3b0f7037fa5c48e569f2adeec911e6795620690bfd1628c8188f1dccf49e1e505ff2125655bdd3ec10a93584cc0c226364a4f69f1068b045696ff548a53cca5bfd166b908710a5a9a0cada569f116276833d95335aa5eeb7))
(br 71
(br 155
(k 7 11 0x3fc81adc5a90b7f9155b98267a7c8aaa49d93b8191b798294c6af85b1c87893cc5157f8a50792627385a7d8e67a542dc9f2958e12795b1d9e2772f4544ed6ec7818a50994ed6e55c5455b061e182184515ba2c79982ab1325486a8d2cf4aaedff211264ac98c2ca684d4f27585b053e55863c249c8be93a7655c359ef7)
(br 149
(k 7 11 0x152f32072f09dcbe1624f0b13fa0922952128acbd2179b1c4bc93c858e16c6b13e638c7a0c840d2792d642184c7a0a5606cf149638177538a94ab72ae4231c48a952b0f18267a1684a1a24c50a7c4369ab72ac2561acf8c94d2944fb061ef7)
(k 6 11 0x2564ecf908950cf3db1c3d916b797c0c5b93b1ed8e2dcc72ec116835b98f150ab4fb06420913db1d2b0f1278688b9791b49c612452aff1294d521252a931cbe43e4a2452a27cb73fd1643e76f7)))
(br 149
(k 7 10 0x27de6c718e14763c8606cf0b721a6a98ecf90c3c4998e1830b4f90f2a49f276c75b85f2542de76c767bdc212a7a7ef31470b6384aa4303678c733c46cc14f96e48d5667c861e19260a4c0bf31285921d5829f18e60aac5ac86a4caba7b3dee77)
(k 6 12 0xc718e678c798898bfc8da7ccf86a541831b4f8a0ac3152953b5b84aaed3b6789da5217d76b78185b99f0f7985baec4b99e22c6b5bb541ad6ef37fc848598e678ff42d3ef7)))))
(br 137
(br 91
(br 84
(k 7 13 0x435030ff2565f6a9259089d12b2764a754bd6c40e524a52590c548da5e474a3a768ec6ca8cbce246c476361ae5f514288d9fea3a16979d4a3a5e85a1c478bf3bb0a4a075909edab3f11e496160f72997842c749aaedfe243612146a8571ad6142cd61ef9)
(br 124
(k 7 11 0x3faac3d9568597619ec919ebbac8ab2ee868f25223d9e831294bd21252474bb9ac6dfe4bc67cfc978fb2b879ac87a365065e11e1ad0b0f32446d0a83ac91b338cf0fe2ba0c52c97a15fe6b3e841b3c90bfca085d27e9d106859ac3daa631762832585929354929ab3f6783d9574323a2166b1b2425ad5f51c429166ad58781ee07294844750f9ac6dfe77)
(k 7 14 0xcf4d4ff42c8aca495a365d91b03ad65414a65e67cacbb3f88d1fd5622a7f3dccf0c71b23a52922ab097a7e46e8f5950cea5861e4fccf50d227b0be61aed1e07586a531d2347f91e7b4948f85d7fc6d064fc3d87355c7c3d9566ac3c156678f8ab3fbfc1ff354a4f6559414764a1354e90a489ecab6ab3cef03)))
(k 7 13 0x3e4b5042d1df281b0c7caee3640ca96a8bb1563248e9aa7743c341d4ab186bb4792f031762ecc2518ab3b8a54b88b09d3baac8ea8d0ef960bfc355861570360bdc176c39f8ab85da3bfdf29283b8757cb254611b5dbe5324fd0d21e93be44fd5248490a6b0f7cb0daaaf023d77031275dbe64a2ac558c31ec5749cf7478ab3bc0c1ed1e49d56318ab494eef9608f910f4ad2a7c819ceeab81b0daacf))
(br 143
(br 91
(k 6 10 0x28c48529a5bfd0b0c314d33d232f4787330cee20def032061e72b46e42083a9cadee9f13b05f9fca4f65583ea0c485fe8597d464fd534d52f25f4d2567fca44553f79c84d6a9)
(k 7 11 0x33cf714627ccf4a97c28c4bb561aaf0f36784bc47a569a242ff948af4cc6c17cba4ad2a2373749e42f34fad4485e66a85767841b555e48446e1a46e4281cdd1e09f7fc6c485fe81b54174a92b72157bccee28c85a06d521681bcd2e355eec31fe8689707755b3e0643d2f075478735a87952c841cc8f55bdd3ec1))
(br 149
(k 7 12 0x2665f0b11e30c42ce61b5865d97c0c4f861c94f33544852f8690d485aac1242b781b3c22abb26ec317661c6d1e2d4bb4c841b0daa24297cdc90c9c776083bb04d56786d3e430ce21ccee41c844bd211c49ea0df24bd526b5bc3c21acf2ac55a7d822a4731525f15325206868d592a0d6ef7)
(br 155
(br 71
(k 7 13 0x48413f2f5bc2c8da165d8bb9091b2ad0b43c0c1f28aaad8625f0b1217cc6d6a4845290a3a9563e61687608c34543ab057622a7caad0b57885be4a921a819f33d21a818af21df32f0af55a36304b0c5577215bc3c818d53ce7a3cd2a43c42df315217039789d976c13545a95633c731164a93e5f5dbce42ff10312785a7d82f7)
(k 6 11 0x46c2365799f0f29690bfcf761b547ca1a9ea42177216789f7bb045a9827f849d6b2167bcc42c3fc565ab0b9faa44fe16f914b42dff034384fe365dc3c2a5e6ff10e9494a5dc0e42b7))
(k 7 11 0x1265da424948ecee5e13e8e9e6b52dc484bebb67c0c928ee548c34a830cae8b08761c6c9ea424d521928c34aaac909219287349d2abb4f90d3e46190f2109f90a0c548d546e43255bc3c304b781a1a4551b2eb1d7c821d6f031820f6871ad6f0d182618875bbe4e22074749cb7418f909f8d90379ad48db0d2aff092a7d8240c819c5254ed6ef7)))))))))
(br 103
(br 121
(br 89
(br 135
(k 6 10 0x7b579171920e7f1324299a83a6ca589a9ecc61dd073f8a15b9369d1132ee6a4d88b2456eb9040d2c4e94b218c80619aabc8ba5c640f74789925839fd42d512213b4b12ac98c89d2456ec7)
(k 7 11 0x4fca38a3d2cf64dabc08f5ac868ebb0af31d925154931e5b070a5c4d6a4ac2ee6b13648a19192144c28e9663cbe33090b720e812854620f4b26d5e44d075d98e4fd2b48ca598f2f84863cac0959fe7f25215432f47e4305043c75215a94731e0a15183ca44552ac76493f47c63b256f03))
(br 99
(k 7 12 0x1431ac4751a234794768707041cac47c1e4f05143418d612795c151f19051cad1e484ff41895c244a94707648a5a426b25e177414ac1e1ead192828389ae1e4144b535484d70f468c9137090a4d834b87a0a6b0524fa98d2e0e7b109648c182cae4e0d74b2433b04725e127f87b0e66b87d6c1ae4225ca3486121c52713b2182cae32a7)
(br 129
(br 83
(k 6 9 0x43c8fa1e47d0f5088fc150f6088b1ad0f11622d3b055c8ad64cd43d8c1424c917220c6d60c1657271053248fc3d16b7)
(k 7 11 0x30420494a1250e428324294a564eb51272554148c8f83aec41819dfe832eceeb70a1c856a1ff0f324ee1431c65250e42b53252aad20a2132713e4bc8c3b89d1c48d4ba4e5bc165614182a0c2b2714b9ac4f8829c48d4b9ec4ba865ba2e3e1028d52c2ee4f2309f284e21e450e83154688b5bc3e0eb9))
(br 144
(br 74
(k 7 10 0x12e87a6c3b92e578a5a5caf09d3563e50c3d4ec31fe21ea19b92721e6b8f9194151e19c57a1c958f7270d6464f697898a595e1ae1f190d63da572753ad48788f414264f30f9b87713f358ee47a343591e972d49fa6e2948f26e77a9a8626bb)
(k 7 12 0x20d872b0c32be0a87c7c4656a5dcdc9b828577377f8c12dcaf0a19baee0a2ec4eb048fa86b787a6c52d6a6095e115a9c7e1ea7127958a130449d42b508f50aee6e4fd3749cc130caf2ec2857660a6ca782857a6e47daaa11829ba6c26c60a2e3eada9e1e9f))
(k 7 11 0x14e12d4ce329728d42c320a4554245493c143563e47943194bae425b27a088aa6693c6542b5033542bb9b84dabc4db0426e6693ae42866ebb828a711f6694e9b905234a115a609e4cd5ca6c9baee1e49c4dd3f4592e518a33364f09093a856a6093325d275cc16569f)))))
(br 129
(br 91
(br 89
(k 7 11 0x28444a75ab1319b1f11d4ae26f70a5a0a42488898d552c842a32589a45560feb90ff0d22642b549084992cab0ce279ee269d50c3c296425c87b2569c89a8db4b9295123f41a1aad224845c93b2514310692cfeeea3ca489a3e879eea690f92d04a585cd052112242ca6572f50c145592f4c87ba150d2ad4224a97c4c1cc5736ca441b1c7b9256692589aad22c9)
(br 83
(k 6 9 0x66b25050db4b14210ac186c3ca319a2ae7320a6699c338677fcac50c4cee0913060a2459b2b0a187c4cdaab14b5a88323e918288290f1f24260c361e3349110d38a34959f5928b)
(br 80
(k 7 10 0x878c951957130ba43a0c0ffa5c4cbe4783051f135d844a4c7f1ee5060a8f5584348f5d86755c4c1f4f60beaba0c144ad56a1a0ef7419b413b4b06d6093a244cf0f898ff0d560892d2d3b132127f21e67958a183397ca6bfe570510a4e94b424fe21b4333c4d564149085599e528385d92c4d7677)
(k 6 8 0x1dc3bad4c911387aec2874195a3e7b8a1a4428873389de26ab0ee459061068b8283b8f74151f2b12266c7c282674891e1fcc13bc4d56b9))))
(br 70
(br 131
(k 6 8 0x21ea1146b507bcc56a52d4132498b1d46ad24648d4b2d92343d861131e5270f3d90d21f4345ae46a98e23a86c3d235c8cd1064ac8c61c348f11691ae542bb)
(k 7 11 0x53a8c5186748433a8cf795a3e0915ccac64a1f1319263a8e5e2d464bdc1ac83106c764a8c21cb931e1ebb2428b8ce15450551a5a42793b847cf34b03c97e832163aae86ad23e89812b418faac9090f89aed5a2127b90993c4d1f033aae3f2343d72d5))
(br 147
(br 85
(k 7 10 0x50642ad254609416aae4a08be2e45cb04504beada18b914256b04545415097e4b13060ae51f9c8504cea10f950543131462e4cf1f92831c63d0642ad14189a422e60ac1a1a0c5a828546a198d136091f1ab095c9250b55cb060a8f08299267172649549d929411f286d346b23e91855a0c851326a9e91f5469a928831b68229e939cc1582a7)
(k 7 13 0x2161a4bd8f0f414d620a64954f6a720e0aaa760ad4878909ee9f282955a90d64ab456913154b511387831e829ca0e0a7b21e4e60b2b609aa48c506562d47909da8a84f70f83ae427c86a54c7649050c756b2582084a04c164a9c5052a3e53ead5aa8c31d5a5c8a1056a55074389856955094151e2e44a8f284ad4c911323cb91a84352a5723cb941a860ebb))
(br 63
(br 89
(k 7 10 0x2b490b550510d2b49db561ea11024294b43cf620d4b5189d43d4b56ad44a52a2548110ea1518612855ac908ba4521568a1485aaab20a102c90be43a8546122ab156a1142c9568ab08787a9e2ae26a16acd449626244ab21aa110d50c1c17c874ed42d587850a8e0a28495142a32b59351)
(k 7 10 0x22eab24a5c8973dc325ee5d9213dd5677192c756cac5d9050a0d0d56d55c81e686bb077a1aac94a42a0ad55b131aa434a89e57224b512a28b21a91aed422550d21a63ab5921068795f43e562e6969321e8b1425caed6b07))
(br 56
(k 7 11 0x30cd52ec478f72f87761882a42ab8f8ab89b044e8a108382a75826aae44bd1f1764bc4e1e1571364ab455890b05420ab2269d50b061e087459564f98627c419ecc34eb060a11355ab592a708b4e85dc4d211e55a2ed42182b9828afa1ebb1073dce6106c706b63d7c4388763d2d46ad6482b696a30b987aed6a2627c88b23cbec10c9338836385aa7479226733bab419c609de1e82ae55743)
(k 6 9 0x354bb05f9588b9eeab89b044acab828a392f2b15713608a12adaab920a518ab226a10ff30e570560a9c8f94e878c150d2155992182ab32626ad))))))
(br 131
(br 93
(br 80
(k 7 10 0x5f1279ba3c43d278294348d9ab91365cacc96929a190fa889290b4193a548a8ff11b1326f0906d2969546ccea25bc5c4cd599b895d661e918a8ccc94c9e0b0d12d282a5c9d0f9590f296419462bd2b279992743e26f9)
(k 7 11 0x18e86c3c30922435830519a1c6524a8ff7c891a561a20c4aa4c46a8c38886a35473363b2412b0d11d3cb1e1e14b98a1a955aab48796a4684da87415448f4aa2e11a3cd0d0563860c3d0586ae44a9223554a02ea565a615a8916489526536b3))
(br 97
(k 6 10 0x2d463a747b88b87a845085ca2e1e518f717250c3e1a21f2b2e58e8d12b50850a14713060a5190d7b8834ad8e0814e8795cb1c31d3a4343cb1d727113a31d4a50a147c87963b061e9b)
(k 7 12 0x28c16b2d4ac5c93a3a84840c259224eaf2664964ec90af408c14ea3b0f4dbe4526963551625a4952da8d2e262e421a8587d44638b987cec7b83d90a9d2e61f1395887a04546565c84e902a307b4e9730f3dcf989a8412a89a150d8790d24a94d45094b54644d5e21e96a558ec94d8c70b950992f70d52e49da0922274d52e5430f0c97b850a74d587c4d6eb3)))
(br 123
(br 89
(br 137
(k 6 8 0x46487929a5a8494b244d8286534b26b0f3dab40f65bd2c5ccae320f67f26a90a6c4a535a5add4211948ab42459a8f091398506c6916689d26aa10da8ba6a91a5add5725)
(k 7 11 0x27284c649b5189b56c8c5186492550a8c6490d87ab4fe14f17ca532672a329e43464b1cbead8c882c944c89d4355a5ca4aa14d84969694a1a5f0feb9122434bec924a43672414c722ca317263a449623250c3448943052fa0c2830f489211370f436722825060a910da3f890c150aa192aad6f2b))
(k 6 9 0x56a332b182908c195a6ca184861f436a884a1ad50a1c3d8e86b0536c309b15687b561a26c5c9872501ee430f61849d43295052155b552b13))
(br 137
(k 6 9 0x9b2ae6607755936c12de1f0d0ab5188ea6a4dab4b787be4296a12429b57850a049551896c65762d6a72ee1ed5)
(k 7 11 0x6728d432352aad1218eb046a96e478952670d4d84dbe443d36b70954855a243194db54232c713f8ca555a11951d4451cb482b05373995aec1572b6394e242712e495a9c95897414a399882cad8e5d863cac63d0e1e9b608a121b230bb4a8539432b90c642865619a4a9192358e214c7334cf2b53c3daac3))))))
(br 99
(br 121
(br 89
(br 135
(br 84
(k 7 11 0x4380fa7b9684d64ce59a4945cce60a8112e53d5614e5dcb51b495924bc92c16a22bc55992954be3291292978a8d0c8a87ba8cfe4a0fa50e321f6937b0922047d929ab4f96ac4a4a32273054b49d8af9cc66b6186892ae8721)
(k 7 11 0x112c1061d2e869d2b448912c915a5c94a192912052a3265e18c55ab4a590813ba5a750625f5b15a42ced2e6312220c972ed2a4bc90ced0a4758c64a49499a8545233518741928951264b52a4bd24588ab25f0252c96b60ee8730c2bd224ab26870b04eae68210a972758224a85c1485925a0b352210a831072d29325588ab1624b93a52d6e42b7))
(br 130
(k 6 10 0x61adb212ca61aa43f8c3242b15b89c925a8a42592e5531b42c5c895887adaa6422a50b409822e48cac458982c34b91b2a50b2131964cbc2c4915b95154a1707)
(k 7 11 0x2dc9f830cef2f12a2fcfeb70b0cd6a8a958891334b15b84ac2d87071092132f4bc648caac5b8958d85892b3146c378b1aa895afcae1614f1b08a92e958cc24244975249a9283791ea34ac2e5e174892134f8b85bcb4578b1548334b19da0d6f1515e5b96112f96d455325037a567e60897255865789da97250969596c2e0ec9)))
(br 83
(br 135
(br 71
(k 5 8 0x2c49da4e1631916271162a9a7d344ed631525e4ed5212c7b2ee4f07)
(br 62
(k 6 9 0x25b071215d93952c38aee0e2ee2b5f1628a92f25427d5a52c841cc853dac6b7191820e2a4c1c2434b49b04d60821cc8558c1cf6324a55dc9c2352a25ca8c1e0a908469ed62a9)
(k 7 11 0x15a609e44ed2f49ca93d91656d1ab111a4bd3b8c8a945449b069e2829ea72a4a349ca5aa98383ca6ac11273cac431a044d55a41d3a711064baa415b9c9ecd540962454e28daa91d14b21454215833510a4ba9e4e52f7f8a561c648a92ea914aa6a2a1274b0aaab60c9ece6b)))
(br 130
(k 6 10 0x5455258c6d272560c390cbc1f642ffada5c15f40ce442a73214689ba7695c844850a15681486731b8c81f4f6812c49cc864ea50859aa421264f89f09390bfe5617e9e6b93b04548a8d4e4f07)
(br 100
(k 7 11 0xfa49e632d151306569486d24e9598c6c4aab611aa312eb123696a5663190246371935a6315036cbe621f5318ba2b030952c44ad2e8aa362e15b3522a8d12e1b51f199792f11a56a8c23c7d40ac44783dd9c9597e629593c245885dc241c5772d29695a5e98c551a0d72d058d44fb25455521aa8d25425ab19592f3d9768f2562c4f65d9f64f07)
(br 140
(k 7 10 0x4ad1e15a4bac6631712a58a432709d8e661cac3d8d75b4bcbc455621358dd6c52a2b4f08d388a540927455635512149c90957395291b2ae2b673591522a8312d48656973e8274ada59e4a323623696952ca296ba52eb72124e8d94b46d064a94b90ac662ff)
(k 6 8 0x12b22e97cd495c9c3e88d98a3aff14a58858cad1746835b0423e56b19395307236263358182366f318b9370a53067a4de4309939312a31b0a59691b2b090b04d698c9dfeab)))))
(br 92
(br 130
(k 6 10 0x1274eb044b8a53052625cc1418a7a0c93a173f11a235629729427e4e8596ec135cac6191a495195894a08d54cfc97296568f07b13a94a7260a4e4e42d0f0919c88d0932aa54858f69da0c9d1f07)
(k 7 12 0x1151fe970b17f8ffa1a0c4ba3622e95a5e124bc831632b8aa3c4f8add05126091daa8bb42c46a24a511685976970b18a827cb12a8e27b4fcf24fc40a82525631546d0d1e2a48d1760b1a0a362a14958a34798ed0c4751549879234933d9161e42c63a8d5da3e0f0f))
(br 131
(k 6 11 0x2a325046ac6931d13e2929720d625b84752758a5f492551b4112a49515588988e63ea5c4a91558a3cf64a45050b2a62a94a4a6b23c8ba4e4551785cc546c9)
(k 7 12 0x1fe8b1096a9fe9727e7f8ff45893c249fc2cff51b243564e4269e4748da43197faac49d217f84fd462c52b0904ac6e62ff648b14848da42ff8c86092eb11126092f21131a593190c0c2835b9091d1f52e4d44fc85830f9ba0c456569b8484955296e58cad2e12ab12568ac850612f2f2668dcde162546122ab122a5555f9f915a1a6f0b64941484a512a25562909ec2c59241c544b9065dcde1e8f)))))
(br 129
(br 100
(br 89
(k 7 11 0x498958da14d52b41835f30e3e30cad3061e0f64990ec149451a565e9b10a6a92f5188522e97a8d222145190a6ad256241c4d45dc969f170afa0b253b86f51cbc2b4d58ea4b0fa8aa460a5e43c6f12f6a94626d83492684090a9b25c60a44be25d1f2ee4a3548f8dea34ac2c47cf71372f23ea3097a5ed6856088f89a855889cc3c0fa972ae3e5f27658e3e8309cd8e3e94c9522b7)
(br 83
(k 6 10 0x8d2a4b125e24e768b892a52a9235867111210538902c311f9491f829ed2a1fe97ca45565e7fced1746a8c7f8979ec9f4d879224939369555ab4419121e53609b97c9cfac1)
(br 77
(k 7 10 0x10728c7fa3e47c4a99a916aaac254cd838d512a66c1cce4e49c9f2911f227e0f618d89bbe450dfea324a8da3ad513e4a65f07a8aa433487a3e873891f41441ea24bd1f8db3522b71fe21e5e20f2f0f6a3308ab28ca8898bfe361ff313cd2c3d9f210f3dc1ea20f70798cbce2ad12f47d463e887a3e43a0aab428ab13b3c93f2f28c47d3797a1d5ac1)
(k 6 9 0x1ee8323e9707b25d6238a544fa1697931305fe1c498a829522e831068728242e621c50b6097e3e45c8ba7e0ea3))))
(br 130
(br 96
(k 7 9 0x47c4e94a8f11b2753e5ba0c478ab11ec34e84286f36906931061047148aae4ea70b995a3e1bd1e12e47a14929729d5bacc5996e15995c3d1f55843964b72ac834e89f13e24b414e5219584fd05218f9654a9b)
(k 7 9 0x5489f0fa8358a9c5184eae56e9723e0b3211fe8fa8c30add365384bd351ea5083548ab408ab48854a0d62162831024882caa50b58c951e0de4ae16b1518751f4b90859587ba1506b11255591f41a456eb3))
(br 135
(br 96
(k 7 10 0xe2a730c1f47521d6eb314a3fc7b35897a3ea543a6c4993e439620b19dacd6e21d36830e23b92141927539662944acf6486866b0929654a874daac47d435684292f36957275382ae8630d3b83c7457d8625f4d4f8892869f4387b1124fd0d57250aba8c345294355c853679)
(br 60
(k 6 11 0xb105dd256205947cb4d0d5725a085293e55c952fa892f054e3eab7cd0e42ad2a223e420f98fa874148556d513e276b92c5262e492a6d8707)
(k 7 12 0x5493f072b4d52dc7c8569631d83a34a18b36a96eab16e2b55646883ae43885123642ad0c63896e46ac52e25ead355222e4da26ca720c2429b56be46a96e354b755acc1631d46c1cab511526a8a9588b326d6e13b83ae4c319a8392f4855a9b46848accd508d5888d90ab556671364954a23caab54b7599211c4b30aba0ab459b55f224a8e8c326e835f0a7292b18ecee0e9d)))
(br 155
(k 7 11 0x2166194d7cc7c9f0a5908f938866be522d52dc528673c8854fb04589f24353e2963e49c93c7c49c9b3ca7d82a7143909621f3212c4419bebe0b13f91a671f29382fa0d1b1ba78c11433cc84b14f88da9c19c7cb56be85a362174b22ea9c86866b1221ef551f28d388c1485313ca6c4854ba1a365ba0e3ead)
(k 6 10 0xb13048318241bfc305fe27c5694960bfe869b24e4ac95c9d82a72cc144916a8830b29cc95823044f522b759860c843e4c190a968318203ca6e96598ec955a0ce469473cab52a0a52ae794db054f1f)))))
(br 123
(br 133
(k 7 9 0xa32ac2354a609468f046ce61a1472b11b39478989d48ea635f64c1c2e60e4ad822b4a4b061e2945b95b3141d1a2b457b541e4ce4e636c114a43d6e6a89360cad569b0af488ad52d5f1821ed5b0fa482b61e8f0c157a44be27e4791d2a0a4ce6b69592b0cf6715a7792c3d56b3)
(br 97
(br 141
(k 7 11 0x20c9ca1f0713e3fd06304ff558a5273073060a29454c1c1569d9c91f1e4aca6eab42b061e9b0c18689f20e32183390a8c34e260a7e0a0b142d349c93986c1c908859ab061e15183a624a983393340e3294e50d83aa592a705b90aa91471835f4e98e1e2a442ac4c1828589530f09b87b05562a4a707f42a5592b3)
(k 6 9 0x41cc1182b310f8391f6a87914a42c148fa1eab60a6c418838388fc142dc851525c9c60e2aca52e5830f4d883841c1e730521a3063e23e86ce48faa60ec925e26d822728d0b18ea5aa983c3d4f3b))
(br 89
(k 7 11 0xf631c3d531b1828da4c54c932a431a2e9112287878b18293f4a4569631711e3a8a8a44c111eb18bc3c215630595adc8c9524988f2444897c246523aa0a1634d8ba0d6e15e2552643cbc214c612643d45531729e28c2fa1e41a46b6b78db24608a9c3c43e9a834956e10e52d3d1f119428a914a48ade9e2dc42aa50e24b1d4dc3e36ab)
(k 7 9 0x4bc8308741bfc41ca514e41b067220e6f20d53051073fca79c90754b2451aa63b91947c891ff3126ac14189cb548510a216a29cb0449a94cd538891ff3129490844ce482a16b2215aa2bf3749b0536ab))))
(br 83
(k 7 11 0xa307b4188d32546d508d64c1c6a8a93355183905608c1356420794db061ec320a4c51a64866a343351ac9418bb18c8316283983050f94692b53d528c8f9256622548aa049cbe438902a98fb25461775f242588512259a8312b3ec3c4a51a4a52a0e31f54b245494a588549519cc1ce260c1586162ad14a988a560a4c20a9d2628560b0d571b)
(br 77
(br 97
(k 7 11 0xab1e49543c4ab250512b4ba0a1f27123499a2a8da5592a30a24ba0a1c53a4157228c8dca592b725e958a31c66621aa307121546a912d38a55920e31b82c1c4c6562563e2551b257218c8951533312b1b64b541e61e649215591f12152cae0ac1)
(br 133
(k 7 10 0x7925452d5a8722aa320e07595a3f2d51a5c10e4aab456935609e6870f16e098d2e867956815a87d2e8679608ad4aaac4ce7630447692a0a62ad3c8ad2ad2a04b55307409834908d2b4c64552d434ea711768a8bb8391f4ba5546c9)
(k 7 11 0x14ab7192145218cb543250599c1c14a8aab4bb51906878a5273073060a1025491f7c8894c482d4cf94191523f07177314aa8d922424f9f31f112529829313548490be63f330c10ad38982f9438f93c8ad4ad0d571b)))
(k 7 11 0xd52c63e83a0d0f2623b898962838f825458a0ebf315060ec911f2929c8a5d241bebe9598895a0c1d930b1215b8b72c63283aec418909f2838d846e661c54677242297195069a1438cc6e628395aac518529830525d86162b70518c85d9ae0b1b41882a2a8325c20c975b982c38f8c3096a1b2b46d8624f0d5dc160eb9))))))
(br 97
(br 123
(br 89
(br 96
(br 133
(k 6 9 0xc910e4f820cc6a19ac6c41a0a1f5930d0754b89f5aa1e26b2582a745254f44cfe46c5264b674faac4fa3a20c4ba72829fd3a284eab9)
(k 7 9 0xa12744953eab1438788582c6c27443a849787993132862d62626b135589d2acb53244e89350ca1a0d0b058d9fc649253262621442a42a113e41c144493542b2636b703190eb52368faae3a246ab10ab54f8a494757e270d1134ba74a4ae492a928f8a59fc9789aae1e9b))
(k 7 10 0x12327247d062acb50c286a853f1910614ea14fc14254fe4fb243096254542102589fc9f29e1a12a7f29c50cf450986430f10f8d90f3d8970a14292f0f27d36246a125c5a99250a7e1707049a15622e52152890c6c51e3685c65055492f47c274b992c4c4e9625cc2d2e1292e64a7512585a5c4963a237132969fc961e9d11b8289aa7b1b87a154210ab10fa4b92911320e6b1b42a8592b7))
(br 83
(br 129
(k 6 9 0x54983052ac91c7446d42284b72364db060a1369bb05569f2364e51b4a91b236868b0a847194aa60e608549f494a356ec9)
(br 134
(k 7 9 0x10520e8323ea688fcfdaa47d82254a8aa60f0f20e60a6a4a8b710fb0c1c4a6c2d50e33954b242a5931320a558a18e8549829cc1506204b1273073061e21e8c907829c442a845594282b053e4644a983392a5931b)
(k 7 9 0x2ac828d555942c19a93112342a848799282942c12624154a5090560c86369f1aa83864c1c50a1e64b56263550727305129839136ab245ca9a838a89433523f216ac3e76354419c464c7c4a646a120a91c8636a9)))
(br 77
(br 129
(k 6 9 0xb724650b541bd43070ff5494a468c1828ff47d573918246cc141d6a4e4c1354afc1e471d1236a8b55b85cad5052ad82284a5142d50855596a1b48529542c19b892a5291a8494ad60e9f)
(k 7 11 0xab28450a8c8f92e50b54415524c5426a96e11b47d568560a7c2a4a53060a1fc285ab1d89889c748d8c191ce5fe2dcc1878b506182a9450d4ab714a91b54215425a91b55a0ac14fc841fc7727d5643c9f5a93951889bfd1f43c9f5b84bd2ea16a83b9bc9f2721c4a14fc143189c9c48545a6609e5c9c4854e6370f838288cb0f1422971d5aa0a7710a26e855aa7d830d))
(br 92
(k 6 8 0x89adc2a28387942d51438791f419515091d85c1c4b9135b8a16a84b93eb5275822d49727c9cc1422e764e6370f83c34142d55496e2831d89827d433710e4f8a154c8e0f03)
(k 7 12 0x8d91b21b0b4fb0490a167f91b86b54286a54f854c9454b2546286772869f6089f4349ac0c12f0394aa5aa4fc9aa7d035bc7c15325325464fc91abdaa4d464c0d82046cd52fc7483326b63567ea95bc4c3563a92892cee524a44fc8ed455223b515bcec878a99b93798c6c27f378ec2e1a26e6491b4f8f647537a8aa42365f64ade0707)))))
(br 127
(br 83
(br 129
(k 7 10 0x2725dc14545525448d9cb249a9390e2215429f08550aee0a64c6c27ca91b60a19d1b21f4d5088d64adc648675586d82844cceab13e224a136c166a53419cbb36c14c95bb041acbb9091f08d90cdd564c51f25e8fc55921832b14a60cdc304a195a9f1b0c1b6a6b1f82a1ef3)
(br 141
(k 7 11 0x98bcc3c86350aec398fe8799226a42a85772b21e828953363243d2323f051122154b199088fa629d33441433c8d0a5da843ca0ac19aa7c469921067182a322c65620b3f20b23909053263e20b5b48c91c843390f19e9a4b50583cac13e91a1576214952d842c14cd338c94ad473f50aa458a6a548a99192d5592d157390639ac4d2b878cd19a3eaa45465a98a5592f9)
(k 7 11 0x3b952242d5418c1648cd30453592a39589712e57c844549790850a5e56a979d2c4be3a648a6b5411aa964a8e46464a9050aa65a2a4638c850aa60a2a51964a8e573f14a5092120f233cd3e41c1c592d513790bcd2a1f4951aa79c84839e6a154aec14b31b56260c923553393e4215434d1523e466d34c6d50429766d18df2214bb4fb0656485e70f)))
(br 92
(br 129
(k 6 10 0xf3142d513682b040f282a6d824ac183594d9531f799aa972be798c182915305561ab134ae1e23b2b1831f13560c4d0f23f054b889a0ac19ba3c1628d4792b253375084b94260cac87c4ca0c7e0ab7)
(k 7 11 0x1392ed0712d839e6285aa970a3354c2414a39c8ab13b056097647d2e28c99a1f4120e4b89738d443cc8cb54b74b976a10972ae5a16f0f26a5bce60ac195a7c41ce26a91f41d464ac839354fde66aa852e54443e56146752367ea15baa45898228c82b04508c15d9392ee0a8f105839aa415829799897055c4d0547936c108b25cc195ade1f0d))
(br 77
(br 91
(k 7 10 0x2941c65689a5c166264c4e2b507158a0c2c52e2c57644e1f0d2564163629482b061e9f0c92ec95a5e962d451962c98d8a1a575f5361ef90715a942284710eec182905176a12d497b262644c4bc7d461167d3045a9c56303)
(br 75
(br 129
(k 6 9 0x479422c663219b8792729d8fbcc8e8a190b5457d47388b1416b61e4b128e920f25f1052c939649c63e246a50ee40ac66e4851d4be26c1)
(k 7 12 0x4ce3ef3354609aa13747d52632667713199a3e89a2de72105895182cce0e4cdaa52c589473344d830d13744d826a828e533383be46a8958395111f96ce49cb0490b56965444a66e4a682968b12860b0720a8e90590bcc51a42d5105868a52acb128df2c1998a6be61f2b))
(k 7 11 0x1131773711360c3c519761165dcde1f0d1372acce326361399bb061ef90c1558c1829138785a9fc67354829055d890c144e4eeab33b066f0316a2d4e21e4950ef0542957052c8576878892960737798b541482c6c1c52a82aee0e40ca9192bb6a85abcc26ea12d5e60fe7755c843c8998af3741d0a26f2152c15829f)))
(br 91
(k 7 11 0x216a5abc20e5657a1e5d82160a838da7c2969fcad373b9054b5378382ee560cf2b20f3f8dc15061271b04935506af25c3a8be1d52ea312641d06bb89aa414d41c3e5656c8f962838d887a36631768dca626f90e246d514fc9352cee414c123c978f88599c8f9b84bc7c8da4c8daee2703)
(br 131
(k 6 8 0x9ba2d1b27c4f8bb86a3414d4ba565a26f158688dcc42c5772d7cc2c9f84fce3058d9762527c95195ccc256f6416a24b6173f4b87b3555ea9)
(br 71
(k 7 9 0x4aabc4a9063ce268b2ec8691b7c91b236bb40e564650d40c9a91585be6266714642c4a8f989c6ebe12b1b40d567708b2ee2643c6ac66563544acbc60c4e16970bb389138589fa2d0312181aede62169740dab37)
(k 7 10 0x7710f40cbb9bbcc7993754b541567738a6ec1079a54ee51c27ea9799824b479c85aa77898418ee66952d59babc89a56217136090b40d2b23e85a56836a9131139082bc86571912b8f9354fc99a7f2b41aa5e697)))))))
(br 131
(br 129
(k 6 9 0x544336a2a92dc23b5f4d91f2856e54ad4548813553625f294dd4e4a56ec925e2dd1e4cd394bd7203ca6d4f533541e67a1c56297ae63a22c21d42a9266a9933bda6e4b0f)
(k 7 12 0x2c44961f5107b92a2a45652a121620a8b096a2d2ea90354b723d072d45889a932d4bc2e7e2dc4e972272b9355533b0d69b87acc4b63e1bca95393e4144de16548b94dd3ea1172a3044d3a5cacd6e4dcd51aab32e616162b328552979f90b21654a5c5a82e6169726ecd508a182a7e672b))
(br 135
(br 89
(k 7 10 0x1522a59b4742c55a925ca7c858fe061509531b10b5084a98552d557a1c4945cc668e4d45cc96162422a66b47136559fe2627e5cc2c6a9733b8fa5c508a132822cfa42ac51e2c4a112f134e854905459d425d1245a7572b71394d53a4646a972a91fcf6083a9a74d52e47b9d84e935609627f55841aa41b55242a8442b049ec8636a7)
(br 83
(k 5 7 0x215524ad3442976c12268f854d4c9dc7e2b2115292852d45219b860db460cd63f03)
(k 7 11 0x14a60cdcb726a2dc97908304979a8ab46e429f9ba0c2752e5b8af25d53130b712e2dd773f16e89a8715908b70b792a433781a3c22b3f4189ba3f3f4b89b96e8f8184bcd440e6e8f20608ba0cfc4ea5c82b066b1f4fae440942b484eb051511f278c14551697908ab272b92dc369254852f37818a12948fc545c8b98f842977219bb053e9b)))
(k 7 11 0x1529088b09759c2c25cb390c167e060cae0a9f0a350aa464921334a982ace364ac82c844d439c8490aa60b1b53842d13968a98d94f3525a2da8dcfca782c8482935153058d93f46e16b35790532482992a913a60890c6c60aae6e284c18286d64cd446e4226e9b5a89fa852102fa84b99f89d2e5834182845ca44d94f1b64ade071f)))))
(br 121
(br 91
(br 89
(k 7 11 0x2269746c89a3eab1038fc144891e41d134e8a0c7d5650458c850782b34518899628591744d168f9f91f4a60621c85d3c33616214a958c7e36c9135484ca12f134e9052aa874849095314b25cbb1d9ac4d5622d0b0a992a92b120a4393589aac96a7a244b19294e0d33589c6d9225a90ac49b1231b14148aac486269d6693552d0544c44e6a9d1624953948b35730f)
(br 84
(k 6 8 0x87c4cb516b07226c91215aa0e16243cd65dc1d92a721e11f3982ae427f0b8293f1cc55abc97898852354613f89c549693f94c1d76a1)
(br 79
(k 7 10 0x588b1818851c642b50909a4715aa9c106752960ab911b2564dbfe4212b90bfc3aae49aa431b82a844851a4856a3048d2d54e14b1703ec0e6eb1252928a79ac1487887a3e86304a50ba732628f14a60a6e6f2150aec8396a41c898788d09748c1572cd)
(br 129
(br 54
(k 6 10 0xa7284538a097d42c116a1567fa430f6088f91f87b04c9538ab5ca1c55976478c1418ff137878577fa3ec14d8285fe8fb054f0508f41ca0a0a5056b1f24233c3d36cd)
(k 7 10 0x2c4bb0b9668ff0a3a0c7d82ab14a50962668559431d2c44d9432160c3c519565394252895a872743c878a17fc84112ab26e831f60c144d9829490f398a1224c1558a8cc51514e4db05fec909bbfc3060a334b164c7c4e864c956282a430f4d8a0c7d0f23f055c85063f0523f0f21e305358fb254e8b))
(k 6 9 0x8cc4cb1162c90b55d8c1455923061ea721eb91197f9158785056ac1414263375dbfc23d438a94313b1f60c3d362d4a523e87b054f21)))))
(br 131
(k 7 10 0x5aae44fa846a972a88b92272d8586a9432520b2954858a6d0b2d496a52264956ab2692b310b478ff4a53e2344a9fc9f84823c9f84cdd6a2bc94c5423d2b09648a1c26465444696aa911e1ab0b4b96ab311352c8da889f54889a3e16a196c5c5387f0cd50a7e5228291a7c928872c63b0f5c85c93626d66976a8b10a992a7c94836c7436c9e82b5141928369e4d5152b18ec3d1f03)
(br 127
(br 83
(k 7 11 0x2841ab672ce7191a6243d1b509829f1361426d468d5284c6142a5a98ab2948d1195288ecc4a146cdd1611a50c8d5211a50c8c50a622854a28583374fc849088d3585298250cb6262432326a56e7b0f4dd3e4b4912464d519ad8a59bc853112d8ca4e2951aa14a8b5324a154c5c11a6da8850c166a548989b5352a69e414989312854a2a6939b49f60c866f03)
(k 7 13 0x464485429f254a9232485031264f89f3895246cfd426d0e2469162c48d4aa5c4164e8789714aa90b0aca50cc498a5eae87a2c50a62214d510aa152879285829f90845983231429894a116b13552e21c9f60c86069b08d0b14551ea110e9ba462c52e9b90850a3223d1a21c974dc852a48cb92849190e9b24243d3f8aa3d5313))
(br 135
(br 89
(k 6 9 0x2d4a1135439358b9949f2429aa9c12ab54f9320879aa2e91649628f09aa85174f94e438b14bae41fd0b24258c652ed5)
(k 7 12 0x26e4ba84b92545c942a91032e52e305374fa6c8183c96ab9284958b9172a443a7c54c4c4f82fcdd13509b67e2c281a2e0b12a495a9abe43431474fe43138a8791368b034c65275893f46a5445c4d2e8f24617250c8cc14f8919833514a91982286b73d0a152983378b88b0a59ea0b5124e4166ac1818549f44fa848f1192854a469234a9531309f8c8d5468d53e857a354254d6e42a7))
(k 7 11 0x10526ca72a648cee9fc4c9f0b929e0a243231433f89aa44851a8c9722528493790a5a775083dc644bc4d37478b52852d0d52e6131923212b1b2e5423350b35592af598af1274de7a4de429f0e2488973266253d3750a549a8d58cacc4c535a784f86d2951a879bc0c9ba321427f11aaf9182952250a548cace12484a12a64e354649827d23c6aacc07b329fd4a5591aa196c4d4f17)))))
(k 0 0 0x0))))))
(br 92
(br 131
(br 103
(br 93
(br 134
(k 7 11 0x8d28427d6a27c9b6a887a3293a7c5aa848a9aa9b979e44d906136713051a2345493675788a95aa1c619336a90f3c90f468814456a24e99a373748c5367693c3d42234888872ceb27b78a54939272a49b14278a3666284f18d92743c549272c98f3346cf624e9ca6d8305)
(br 129
(k 7 9 0x11320c8d2132710e4552aa915225487528a52566249d0912ab34c56a174c127a669c454c95432312a4694221d1610e7f2345093e713c846a9446a7ca160c3c5284ac8e622549eaa6222849512afd0872daa64af1)
(br 139
(k 7 11 0x3c4548c1579334fa343fa848da861ccaf99893899dc5089f5a88b6aacc3f96611a95335058d8a112639a34c7998a10a996a12b589a3c2866623647a18b52343da86260fe951523c52ab5066c96a241525548f14963238a85674b296849314aa0a35484a362627cd559c8ca194b8c8a5284294d58c9fab3898fd15e50a360a354509e28d2964ed1399c643c51a6abf52a83)
(br 149
(k 7 13 0x2348f29448d1aad087a358649c4692343ce2c3091a1ea5609aa9b3c860a6c2c8b52351e3e943278285a943271aa9b66a7c4b6868283f9370f3c9e223cf14688f50d315a84990f3d9fc1b4ba20d0f23ec28d50a549d8b58982059aa1388a14dacc828f11dc8f468713c449a0a1ed2b4312a49e0a5855189a3c23e264aacd6a094abf618a92392c4c48e5a8a92392a54a6833d24ba92c1542a9)
(k 7 12 0x1136aa9418632952a220632388612047125552b510f54447525a591387aa49d887a6696d84a5c9627193d913334e2a10f61ed1633919495e691bc4247194a895136cd4691915a52c3cf214a793348c9197985999e4695788b1c8d2711999a3cb3828206329521e7907b1748f40923454e28d11a4666691c144551999925465e62347191bc692c7)))))
(br 89
(br 90
(k 7 11 0x27c9d1134ec0c4e93e21ccf1b13e95bdc4e90f2054e0cea143a2c3551613e71226d58d91b11b4fa3a95d2c4af0289c3cf652c3dc4c899ef2b2969c9e31ba89fc354712267ba5879abc389293da1b0f9d9233cd1613e8f8dc644a60604a89533cee52546267b879ee12a47964439d454539868b0c4e56678d8753cc1c4ea79d14388ea3cc3499d2a222753cd9b3b0ea38c7516a9)
(br 80
(br 106
(k 6 7 0x33c3c21ccf1b07b81896a56367f2068692a46d2d4652366a2c8d8cda8936115a4a1a755488da54cd44e32af)
(k 7 12 0x7d25516a926c4ad1da58a4c4e1e43ea224b0f2bd3625411e26753c4a59e62be668dc1444e0a2b24b627614362a44e4b0f5494b44c2be8f3346c6692a1fd15496270f8c9ec0a92ea2b0f89915236819d50e116276270f116489524ec6e0a2571b0f70f115438f7036684ea4c7f21c8c96c1950e8b1024e87f2a4ea9b7b9c42269d819031659590e82a1b1b3f8871fc5b26deeb7))
(br 120
(k 7 10 0x11519481a942a481a9295a764a2568f12579906b752bdc26e664363622e5611723246f31532ba2831de74b1e69b13e48c6e9f051221f45ba7481a564d93e6d1374992892bcd1b1372b82b343cd0f3d90f1372b15ef337823e763dc643dbf50695)
(k 7 9 0x48cf311387a6c28313878af22de74b087a735319a7b40867a0c6c22c1c49e9d4d88da1f13116c354cac13b13388a55b8356474b12a6acedfa0e2799868b1fa5bd2c44d6f2b828578f761a2c4e66644e1e66cec7b9aa2bcc7798d50e26a96c27492a455e7b89d2e3283))))
(br 97
(br 99
(k 7 12 0x2569e9e46093998bdc951ee4a84ea5507191ee304f20911e5364453a7b4ac3c514a53c88b24a9b7bbc44590f10d41a1e7121ac123d36272fd12222d1a4e8f24e5829b9188b7990f11f3943636454f1117390c1469063c4f29b11e4353a3cc9c4352646aa65705)
(br 129
(k 6 10 0x23d2710e458f6a9125116d55484f90e45aa56a067439ef1b1ee4396c425aa424ee8b46c8c285262850e9584e952870f2a73d84aaa4fd45c3c28b110f74ec964e28b0d10e7bc955209d43c95faf1)
(br 134
(k 7 11 0x284b53c45a9429512995a73051053dc9c3c6b24a8acbc418d3a459833982c6c2849d0f68daa49b27c469368b438acaa48b15954916f13060a041a8516d54ac3c274354c6a924c3051a2a5425aa7e3641454ad4772529da0c2a4a187b5516464928eaf11524ec14d530536f7)
(k 7 9 0x10ea93e87d50ccf0f038a74a94993e4dbdc20e1e1ecae9529c9c48da3e0a4c4549f48f78a2c4e83891b0f4f90513e49850a9cf70f549153c50f26e8d8d587a54ae8839c9e24691b1c4c14d86f43d1b54c15172b))))
(br 121
(br 129
(k 6 9 0x9322c0ba3c96d264750914b3145a341433b41854a842a6528d22a793d89511a2956e7945c3c0b68d2a5261c5272a4f618252ce3431615062a88a3aa945ad49385b1ec9d93b45adc2daa64af1)
(br 99
(k 6 9 0x47cec49e0a11ea978cac4e8fa3347998846bdccd25676334f116e11e9d93c16568309d4a87987925334952327978892a32939f48f829ec3c5055b841d0c3c9f48f8c8389e2f74149520a78b351a8b)
(k 7 12 0xaf0b616e8c96d5e8313e20a274c7191e2a9579ec7b892c4c89c643dc143dbc55e9b2961155b9e61e1f48f8291546447d318a8953de335378a2c5a895335e211fa2a6cff8283c4ac96e4e9f11a23ab512af11414ec164e5b9529305f469525ba2c33454a86467892782a6def2b)))
(br 129
(br 69
(k 7 11 0x29cc121ad52c225662fd1aa0cdb1c96a2a10831aa608e21c6221c63b4ba187527ca0c7552b52228a87ea2a8d1e4fa508a1254798682354aa109f6a91a355fa1aa9f3888fa956e798ec3c3a96a4a87f2a4b78889daa49ca1e41ade4a2362949591cc43292a66c95faf1)
(k 7 11 0x11b20c1648fafa35272367baa48e88ed0c8ecc51a1ee50c751154d2c2dac22570914b1db39273f495988792561a49d6a1532550c8c509295a94b438b50ce4ea852a1f48ed0c8ad248ecf430676a4aa30d3c949474468f27d11a4f4f25a9648ea2a92a86270f12a48e624ed2386847cec97a4e7b0a92752b2b888a92569d21c4ed0695bdc5087f41a564af1))
(k 4 7 0x1310f750aa45791e1fc3d8b72b531a9abd06bd))))))
(br 99
(br 130
(br 121
(br 89
(k 5 8 0xf63adb4a50f6c313b8ac6430d2e37c2c9f89fc969685a761be56b7)
(br 71
(k 6 9 0x11525711b685b2ec7b92aa49989fc96764ccf795adc12e41a93339dc644ce4a4cd3f8ac2c16c9d95825ca39f95f41496160f246cfd7727)
(k 7 11 0x972ec85879938ee9309f0a6979f8f285911505527b2165ba2c5b8ff27e5b1ed521ec7116cc12764e8324a2a6528c93924e38ca519b891942c8ca168116e28c837ba2a71b0853e4aa922a95adc99c6492a2b0b09d3da56177259fc9e8252438a344952b5ba4e8ca0d6222b2b14192aa4958f7271498ac2de27d)))
(k 7 10 0xb72a45bacc59a1a59c8f2cc236730d488278fe16d1e931266f95847a1aa321a9b4fc2c434de21b452168dd8d3e2669b46c2a48d5390d4190d4dcee1e26d231493f4fa86cec57e1b1b2920de9186c2e72c306f959064f48309fa0cae3e47c9cc343c9161fa83b189b1167d9cc8c5053e119339f6731b0830fd9cc8cfa0b196d2420cbb418fa1b2b618831067b10625c58a0cf62565b25c83519f458c3576ff))
(br 120
(br 121
(br 146
(k 6 8 0x11e7b12abb11e59cec24cb658d6f29c9ea96933dc9c9d866994750caa0a77491ee6d45adc6192614a67518a54a9eea9)
(k 7 12 0xf71e69aa5046cad27b688f50e7a95057d0e4693d14ae9161b5624c498d7452e623ed34f211636cc5ee1e48b2ecaf127a4a3c9dacd3108e479673d0f627d7624c8b7fa635d4ac645243eaf51642d2f293275789896cb3292938af30aacab6630b4a89525e95d85190fa23e1659d256315))
(br 129
(k 7 10 0x14a4a99c0f2bd91cc42cc8d26d2ab2a7a26c97d0c97a2e8f2ce8b112462b6be2b6763dc795e8a31265b93e7925e4be76f73a84daf45ec8c23d273b4ac344d87b8f29b5b8bb14a9b13727498959772f3dd862c44b93647b0c9783cd7d1e930f27bade762c67b15197aee2f25)
(k 7 11 0x454950ad528fd2b52a9b1317e87514b2b96a2aa3026e46859633903ea8e5a98cad4a8ab0c12a8b9f65a25662255318c898cce2abb10f21e9b2624c5372304da967287ced862325161a912228ca6286a7c51546ad028ceb4586cae16f7)))
(br 135
(br 121
(k 7 11 0xa925222c8f50e228d03d91cf223576534fa1ec8b11abb478932ed67190f24a4a49ee525631d469113dc44686791162754d2ccf6b18ca9414d26598a5c64a93d94b1627badd1649c795dc94548a6a3cb38c8a1c451a16e38a0c8d588831ecbb2c2a4a359b15)
(k 6 9 0x5b87148d362a63629676c31622749da55265053e5b84eac42c53a954b88689b9494323e2295183154681269b9ec441ed1a7e96e13b8ed0d1f4da945b986498b71864fa6e523f4b75ec94f303))
(br 140
(k 7 12 0xb727c8aaf45bacc8a88f26d1b0b2368593920deec310623611a41ce64685a566213e469629586aec1e4bb939ee2768349cf74796628626693d945dd7662790bb93a724786d23d2eb1116f7529112c44597c27c8e94a0c1628d2f9061ec67177170f7a59775d23cc4ad8a62c51a419f42ec9720e664ecbb84846aee4e8f212b34a88f2cc5ea0c1268f4191a950e24793b22d2e2768f41ac62af3)
(br 145
(br 70
(k 7 11 0x3fc9b23e4f89b4ac3d9fc9f49c0c7b93d3dcb15292a182f7254eac321a16331434fe4f858a94957faec2c54a27b114a860d252928b093e85393a579ec4faecf719a49ccd2ee9309a18a5a5e0e256a2dee66963450bb5698222dee3fd62a513e5787b2eeca58a5662f3)
(k 6 10 0x17a7928cb13341fa9d5889b3f4f279c948e93e5d92b27d822ed5a798bb3cc79976ad588791371f1527d51a946193e26c832449f2ecf64353113f03569e695))
(k 4 7 0x13330c456928f86194ab117aa3256630b))))))
(br 97
(br 123
(br 134
(k 7 11 0x1d4c114e26d22d511b42e3a1836d137294fad425d2a11b438a3a6d0b46d3e715ac644a9525993b42d2e2c69b42d1b4f8a72f426c979793e26cafc6c566bf3b15931a7f0b37a4673051259f8a33a83acbc42d3a45cfe720971de16459372f24a2a89b3a9bd2225e9b40c2d632414b593c2c2730531c6d3ef1060ca5362dc9b16a5b9aa8b9d86a8d554d4482a4af14e6370f)
(br 129
(k 6 9 0x13e9b79c9411f94a1de62a44da5e3a445291524dd053eb51368f898a3450a6d3f231227993e4e49f09f4bd361b4a99dbce4af1)
(k 7 11 0x11d12e2851f87ced13226799dc79a3a898b79da0c968d58e91d8cc2c25dfa0ea3cd6a873883293d6e12d4751927a0c5865a8e8b52563297858fd0b54385a8ea87279c4414fa274ca3aadc8793e9b0831e697278f1284b5141928718287d79a5d3f0ba4acc29c93a7c46d3e146549f67212245bf49b879e66f82882a1c598859e4fa9f788b328c49e0a5264a8cbcd2ebd)))
(br 121
(br 129
(k 7 10 0x24e2c52fa8c9423b5f479272a52e9bad425e0f28faf92f4925e6d2a64af1050a9cb33d8b74588d27c3da9c6a8f21b49e9e51a8f5d89524f111625ac74254a11e6b297c5419c872552e21d4227c566677b3cc95370f)
(br 149
(k 7 11 0x2552e4fc9c2866693cdc2dca316658616979f88b17a8f1169f23e13ea123d1fac9fe979989f07d2848f37a8c2764a609679c84ec96229793c144153e42c9f20a47ccd162f48f27d461524550585cfc416162da92c15533320a9297a4fc9d2ef1)
(br 94
(k 7 10 0x8f10b4784191f3345c144788f11947ccd16f11153c51620a8b4f8549ed4f0f115162a4c94f113a49ccf054d9154943d85d8f87b22cfb055491507d1e693058588493a7b2124953a9b2668b0fa455021f50b3cd263297)
(k 7 9 0x494b50f64aa262eca70f09721e2a14c4bc4e4af1252a191550a3e1e34347eda0f69722cbb12e41c7ca0a864b051e2858b516e85c145bca510ea992bc51609594a4b4726c256522dc2da5e3e53cee1eb3))))
(br 134
(k 5 8 0x8b2ed42952c42c67f1909f998a313ebb93c8c95976183291165888d60ce66705)
(k 7 11 0x107192d4f104aa0e32789f45922a456262d5464aa8489913459398d9770512916a6acf4f24b4f12d54625b131e24a56aa35485d96a8f08f94263968fd94a5d2a0fd4bc7d270b241c6c11e91285465d927142fd4ba543c4fa4b53d509278f85b8ce8314e6f8daa60b2b08f4fd16256a311f389154e51e8b8288f13346d1e8b07d4f86f47a8de213347a2c4b5199fc2c82cad2ebd))))
(br 121
(br 93
(br 129
(k 7 10 0x1274a458833a6d274fc9438a4e94a2225f154744251e4fc9e82b50be1368d2d48e89b92a853f232464bc3a8da8f15f33a7ca992bc49383551e66db49ec9e521e49ead4d58e8790a4a1e868d0f260a6c22d0ea98a8a89e413e8f3ca6c50aa64b0f)
(br 139
(k 6 10 0x7b4f94e19a27c40a36128f9bad484c8c4f95e12e5353ea52ca56a9a9508f40ad425e5e99a62d584c641fe4c53ea515e99a621ff659ca5447ad63211e4f92f318a9392a64af1)
(k 7 10 0x4fa5d0507194ad41c56a09f38d464627c38ad4388ca4a8fa978cc24929625788cc8d3ef105a9544f962718c8b12869f4d9512bd530f06694a4abc61611143c543b828d051147c144be2a27e4af102e92a7b2c26d1c51eb51054fa85533f)))
(br 94
(k 7 12 0x226af24e20d312ce9649e269726693871244971e62aa33dc3c8798a83cc4454d3f45d064b0f1ee0acc9657394892b888770b326c8b4491f489bc12795966977b95e185167d15e42d2b4991f519114951679a0c14479061e526263150f27bc64b60ea3ca4c5193157a0e162743aabc3abdd364640e2f71e68a8a84fcfe0b1f13f28c798acc516f1)
(k 7 9 0x13e81a95150a4a7b1d81843a268b2ce2b0f1333dce64d9fe9387bcad670504e9253ca6e064956645c1b516a486d4ee061b4349962f25788b124f1112b88aa4459297b90b0b192a2e7e25cf795ace0acd)))
(k 0 0 0x0)))))
(br 137
(br 103
(br 129
(br 135
(br 126
(k 5 6 0x1052343d8f22ccb0aacce8114e294a74088d2ecab3bb040cb558e8559ce4b51)
(k 7 12 0xb5475154d45ad550d1513baeca88a945683430fe2a52e5d9572517a43424a2ea853a7b3b8958b099c496c29d3da856619ca72828eacc5463a7712216691284cf2555adc55871538ab156a736850aec22686ab1355d9568d05d21a8d4e956b73bb043b8772cd6e3063a2dc5baac739283b9e41dd565999c1dd5628566b7055cd4b73bb0652d5))
(br 130
(k 7 11 0x5b98288aac304d63047ea74973d83fadc2956e93c44fd0e246b0556831062dc49cb7419eeaa0759ab04fd6182ed843f4f683599113f49ad853d0ea4a95324f4120ec72555a4493a4a03aa4b4147c9e2214e4bcd455c9d8252c8325c3f91154aac55acd6f2b24e54893c9454c451e445fa1dd82bb)
(br 90
(k 7 9 0x58454a4e3dd272a51f1126a93a8646cbb54ab421ca725e6a93b042ed1e23dee2a45591e5b2ccee2cc54c74ad20c54aed0ed50755484394f350559dca78ed0d8212b46966499dc236b38e906876a9352a43b95653d0d5b4b)
(k 7 12 0x115a39ef611529aa3e29f634ac3aa264e49def2515293844c9ca947c441d6c21d454a96220da8908323cdaf792adc3186d5b8770ef4346b049a96ea192aad050cd4468952848d9a99e8e1dc47912b30b344cfc244cf1f5b8672ddee2245b07b2b8a9254cf631122da3e4ed5))))
(br 121
(br 89
(k 7 11 0x668a154c1466905549358cad48a82a6967b829092331b509195aabc9b91b0e3095089ba328f152875aaec408a92de822748cabd0622a6aaa4b716f3d16e9b14e438af2a4bb195087110e5793b46ccf195ac3c13b2b8c9294744ad531927e2a6572550847cad6af7)
(br 94
(k 7 10 0xaf26a137539389b0ee52d4e7b57c14499414d84ea6c5b092d46a6a0abd070f0f7958464ba8323cb64dc2e95a426572728282cfcf73589fbf42a657271530f15e4ec64f6119a99052229dbd90995c9d0f10295bdd3697)
(k 7 12 0x9d93a5c13a9326e32f71611aaa1579fa2ec9b938a091b0514eb50678c8eea18d88d8d63da9c3892e50a6ca092e2ecaac6d514692517695509de1e13b272bf1b151aaa4a2928d5063252d518e936f7959410aaab4d69708dc5505a0a34a888fa088988ad45262a3563a0ea4ed064aa112ec3125578af878772570515ab54b9ec56905478a124b053baee7ea9)))
(br 123
(k 7 11 0x10d2f42355a6a88d2226a88f7ea562e354609aa5bc3e1a256237371c4eed506ad05123f4d546adca08b1d064a6a892d04d548941444b53563a8f54aac0e256c651d1528c9825b92d4651f250a154b56563041d542d518250d2b92c3e1a9b11b5a88ea2292aa466a228dc655621e8e86525522ab7e8524a992a845299a294499d55224a6524a7548aad6eb3)
(k 7 10 0x2a5566085ac555aaf0775485ea1a9b5689b60c3c8784b52a54c6576d508f15196a32955d90f0ab9fc655215a972a30f30d7afd10f414558bb5aa1f61156508bb47c6423e333f0a123d6f2b54887b0d7b1b))))
(br 121
(br 91
(br 94
(k 7 12 0x10b9fa2c98a2284a5c25caf22292cfd15938959669fc95ef411fe4c55e8d8a52cdee2bc23e62a5939310af98a83278a8939ee6b2cc7ba3c7ba4e8aabc8abfd2f1924e8591b4fc9fc9e8305092d46a61670515b152a622e2a9f8488c28b59c96830f09e89727a8b9fc7d2788893a963212e9f90ba4c9e2a27f611165790b4bab422ca2a46a685bf662f1)
(k 7 11 0x11913f92bc487887c94a0a3295c152e528ad21f614ae2a23a8891149515a0aac1d4a58e9618a951236559174192c3c55525a0a230524e1dc898e89722e4af19faa4495e20832acf14581f60a894bcfc4d60a78c6e3e1d5190a5989490cb3f92bc5ee23f054f51527b1d147b0aa20894b9b41b512a9a0c9415667548359f52e22a97182549d478a95174911625d3a12f412829166cd61eb3))
(br 97
(k 7 11 0x49d1b1352a5662748aa2d3f24a7e8babd02ebf4ca26a92aa5121747129e3247d36b34bc3c3c51b43d7a2f54e115a5a1e9faa48c9317eaf52eff08925c778e8ab25e4a1164d9255494e12b294952f0f10b22d42559524c5254bcfd6623e8c93f92a5d7af7)
(k 7 10 0x4fc2aca14561e222ab28505125354ee43c3e7eaf2360d65051e8729e2a22a8f9fbfc6a828516fd3554e464710bab14bacc4254e14a8d0a523d424bbf66e3f5093fc424fd3b966af918142a55392e48cb357bf45296635502254d52cd5f098c847a5f194c4528a957c95e317)))
(br 123
(br 135
(k 5 10 0x92af433acc494a5548fd09b509d4a521a075afd2e932559adc0872dc7f9296b4b25d66c121ad5)
(k 7 11 0x5e8ab19cc12dd673f0d55591178c0c2ad822232578c3410f116a8f1217195b8c10ea94a3eb7598d516ac186a0c6a9824b8ee5b8772f46ac34de7f90304c556d5304ea770b53c61a8316a3c56eb33fd1c5b81d5e2b7929fa2aca16a86707f5ab04508fd4952e78add66354608a96aad41d56ef1868c13546aad43f8ff5bbc6071d))
(k 7 11 0x454f12ec6a9768a8c187c3451d0f8a8fd78af4ab9e25a8f123871304fd558d50cefd8789b4d4d59bc0c10f82bf44694287b55521fb0f28d7a30487a0afd81a9c4acbb8297a455050b58ea2a82a6d35435821434f23c20aa143e928caa418ca57881c61e5dd260b03041a751ebd7ea5c234978788ebc4608a53049795c143d93626d170f8188a92ea13c4419424bcac3f8f641852cac7f1128b35c3d52b7))))
(br 123
(br 97
(br 106
(k 6 11 0x1dc1fd124b89f60a6c33c4fb051a1527525460a36da20c4fa6d225383393ec133c8593697508458753b89b4fdb4305314dbfd6b372868d848a244fb063e1833d2254f0f)
(k 7 10 0x16a78a24970954ba6c46de282a9c25d66142b312e26d43258784dc94757888311a41c44f125ca79124889120d0f14f48963393e848a84eab382adc92894a6e1e28685a0c892729b13e31c9f4187712fa5a869b9487f89f1dd229b9ca360a2369389fa1c7ca1a16b30234ef2f46e3a8794346c6d25e8da868d4fa6d6ac1))
(k 7 10 0x10520a28c958b798a6de30b04a5392dd368d608b71265bcc5e303082a331b499055b8932dde2b31aa47449e3278cad1e4749f1532b27254b55361425b98224aab78cae06152ab2a288ad4546568dbc45590509b959d54278add66cf))
(br 103
(br 129
(br 130
(k 6 9 0x92a849a9279c8ab49e4af10ee59a561d455c9de2b708e419475589591f4f5492b13a8329e1069d09d63ce6568f9392b5bc4494927117439c81ee5641ce53a4ac0ee41cd4c795ce51ac1)
(k 7 11 0x13d23e539672f16a4aca797b042ae3e59b544bd255095a0ab96f3d598a92de56a10a159d45aa50ca1ad493a3ed54bd830f29e95a7a9794f47ca3893cae6a9516a4acf5250b263c448f95f25e572f47845cbc2acf56ef1))
(k 5 6 0x304d518209b4acadaabb031e57398290f17687a55aac3))
(br 127
(k 7 12 0x1032ec5e9628ca0aa309b41606b71264d94626d1a087468f29b8784e5368d82b046394e58a6249ca75096a19d094b91525c4794b3b92b4bad499a8695c16720ea8ac643aa2a58c3c419622754211a4ecad2f055b88aa84a30ce4fad426d3a4cd1aa184d82ea5c6f95a7429ea1ccd3631c7795a36730560843d1a509ac50850a334d4ba5447d2b8c9235088911e810ee755aa8daac3)
(k 7 11 0x22260d54519113065e589444993e5b9e4568751365691e95888c326d1560a345895a167511668aac56e09b2dd0e2dc9b97a5c7925e136878aa35830f0975196e2cc59ce56253cb388820e4f2918653d2641ce40ee41cae72618359072b4f89ba9f11276a7ce5368d60c144794627d5a2cd6e4444fab4b72a91125ea30f64fab45991f4bd36b733897a8c4c65ead11e53937111314dadcf2f1))))))
(br 89
(br 131
(br 103
(br 80
(br 140
(k 7 12 0x334879ee274d5a5c743354b9193779c247b8ad252a30714093b0f24af74d93721e8ea743cd1d57b56971326e6a8f3848f3788cd22caf999153348a9528111d2a62666a74f187cec4ce7612acd22a498f67d2962619a719b93b78aec42496c4e960f71399933424f15dc5c3544a61ec39d91b3de623de3a45451aee130d)
(br 91
(k 7 10 0x1092129d89d3562621a871221b54a21c92a45f3138d9fc46c9d1fca524626122494ff1b43c0c2751b8994b46d0e2743dc6d2222678d2c193257ca1b1b4da8c495225291b43895d2495c95362067cc6c4884f4da7626f7)
(br 84
(br 102
(k 6 9 0x22ea987b4e8f34ad03250f62a7151e6958f33250fafc950349081a4a4a21c92a0546192954944ac3cf72923a40de621e1ed5)
(br 97
(k 6 12 0x910495134ecb4f13d91d6aabc2bf05339137c86786c6c1228b2529299e4678c0c495e641525488b52763af721a9e85b246264348a91542bc44354982a4a9d10a254f6d5ac845b563b0f)
(k 7 11 0x1d43a93a6aa6c4963646d036aa1c3d88ea4af98d85da0456a4a9d355361d4ad489033dc438f63e4324de7b24aad2bc6c19e0a8a85d9ee518cf5f92a040b64949f0f3da74fb131e213b1309d89c94f62755a1d54508da1d133ac75aaaf)))
(br 77
(br 137
(k 7 12 0x2830f4b42168298c6c2b5761c4ad3f875518712b53a4c50a46c9d10a5d92366a064b511767b8af19a42bdc1fcaf568e242cdcca2ec389fc8a8fa25b2566a8c849257ba15022bd33092a14ea56bdc13ccd3895a1ed0b0f4e9ab490bb21636264ad215ee2161ef9)
(br 146
(k 6 8 0x12d2ec8e99b0f246f719a86831bddf31b0f752cbb9192352c36992cd0aebb9987babe9ba46cd95882c6cf743cf12ee1b51)
(k 7 11 0x4550f4b491bdc5188ed2d2343d1615a653c466b555e4c5457bd0c579763dc86c6ca4882c6cf786d0d51428af46c870ca4e90af75688699b1b2bdab3714682a468783de13519b90f0fe429471b1e2f77c89ea0b1b43c4e87527d0af72ee1a29642646a3032c8e1278aec8499b0f1e68ea564251d91bde9271)))
(br 63
(br 168
(k 7 10 0x5249124a4a8bb46e9e9da941095dc8c2ee4b03a792d4752921278aec8ea47039db3422e4646e1a4a4952968dc9606870d51aacd1aaf12ee460bb86c94958dabc426964747b12394a6f2b7b88523b4b14b2b1ee1e4242b9094990f3dca4815d8244f729818951f4a540e3713)
(k 6 8 0x1aa8da1c4a8874ee92a525222a959883dcec458f66aa1e92cd21a22d4b2ec949e26abce92af1aa408f60f6af4b576145988fa48be63713))
(k 6 10 0x3da742baec91a8c4291b51887a966aa2c2161a7cc6e3a870ca4e93d8d9293dc7cc6c81a76269122a4551d4c4f64743563b4943b348d91b7b91b21a8ec3d16c3))))))
(br 100
(br 102
(br 74
(k 7 11 0x2147ba2a24763969fc7125af11e243c95bdd1b204f194cf44b4a9c6ebe13f5f7886518e3fa043fbc40f6c72ee66819538d9c6a32524a1952248ce245489a368a9c6863c4c712378d447898f2d05727c6fa98737cc6d37311ee8d9513dc898751bc7b9da631b3891731d2319)
(k 6 11 0x4089b16e38af52224448d4431d030f64ad364392b54d1f1ba89c5532504d91e71548c7125228eb1b22e1ed8e7d1952319119206c24948d98f19489e20cb554948cad66289))
(br 137
(k 7 10 0xfd424af232244af92c3cf71369d9332330912b2d5d92b7ba3c4adee4c44dab55e46423e5a955dcdc4d87b2a456a6d5e0af4dd252b8792b7b84d92d2930f549f487a127121e96a557657c1cd0a48adc5693b504b5d464aa981ca48ca4a454859887baa40fb519296e9115a4a88e215129b9580fa5496e91a0c94244855bcc6060714a96a2bf6542cc426ca926291af93b1f422523417ec95f31b)
(br 132
(k 5 9 0x2149596f0d0439c56a1c5231916e308a32dc51a6c818c74a5463990a5ad44e2ad)
(k 7 11 0x95246a314b31d2af125686c54246c7246f14ad4492851bc491b1d2b2d0ad2150e1537cc95462ca91c3446697532a2af81952351a5be52b1b09b2a4f1868b52a45aa2444a8c918c854923190fa19522fd92941568ad2249115a2d51248c64495469b98abc479258d8ada081f31b21b032a91b2be2aad11b38a145250d38ad6621f32526292a15231d))))
(br 90
(br 140
(k 7 12 0x44d3a308a728c6aa94c31ab0914b798d58797713409948e90f9d8cd2368f9b86aa950646d4e28cf71aaaaccc3d9ab0f46e26890449855e184a989ab4978613c44734a622be2622c7b46d864441a4f6f166a542062617681519131026a8bb86c250e28ca923687976956695509545c3c45bdc3dc9586c6d8671)
(k 7 11 0x13129286c744353a3dd0f4ab0c12b78a63114ab3444949434e21f298a5626292a32370d26288ab4889028989f98a555e107315254a4c41c50e3d891ca4257638aa5b4940a559a0a327626ad2262ec9da272b66a54475094350e669c6a27f2228e8f32ecc3222cd4a87b92b1d4e24ab0e1a524a89c440d2946e8288c4d5aa9))
(br 120
(br 102
(k 7 11 0x2f4d510a354429aaf998a245b9fa2dd3a3f4a5368959fa891c5020afa04e29da4c9463a922764a6a8912254b192224a5311ab2d040c9577513f9111c444502f91ec79976d54d87ca4a8ba46bb43dfa43cbb8c89da46fd2469dc650646c81a0c0f73b1f31b7ea330f15e87bccde95)
(br 97
(k 5 6 0x10a21444b55533d24a1c49d21ea986c148c91926d3a52952f7)
(br 87
(k 6 8 0x2769d232bd1fa3f64a8ca945268227c992a6fd98a5420d314ab543f4a992953354339bd2a22ebd434f917637a56631b131037ced2b19496a6232a51368ca544aaa692f3)
(k 7 11 0x21479c95ee9d10e4597619546bd2567988b1fcd55d8f337a54089afaa43e8cafd518a995341865a4a8e3226c958f354d7cfd1fa54d242ee2e34aa60fe45d2c836ac652a40c41889a4a8cf70875d9220fda0aecf3354fe378a31fc8b2ecf741a5662a5))))
(br 65
(br 140
(k 7 13 0x1cc8e9e66aabc4264699b0c4e99a335176b095668274e7133361e21aad146a508e9512a52ce5152a6cd99cec57913528296264895ead9b94f4ed1d3cc24481a99531c4f32b4ae0ea718e898d4cf7134e84093a5692aaf6a83d9aa56abccd63d2c578bd488cd4a8a5c4ca58694a922af12309568a4b554abb)
(k 7 11 0x5da1cc3335130cd9d92d89844ce248ab495296a27f2121cc43b554a1ce2666adc24713a59135d848881a4a548ea824a522ad9dbf4296a32bc2be96a502464a7b7ea744aaee2621e9d3f586545494ad9b05))
(k 6 11 0x46cfe5195e232692574152887a36a89fb252668dc653a3cd0f22223689a0cad531322225711548bda5663a1e12a5461b398da748798e8daa4e2c314b46d0252d1b38a32cd))))))
(br 121
(br 99
(br 140
(k 6 8 0x53e969da0c255159d864a55770901552b3b78a944a9aa12af1528ad64abc43c4550f35a92a79d8af4be16c3)
(k 7 11 0xcd2be3b4b15a4acec568b784925254b1085c967687add9a1314ac2d86970b11c4244e2a9618b7204b103daa58625d62716683da9285b0d2b052167b92a08954c942aa56762b46aa5425676a92630b579252c4a507b42daa956683dd532561bc45687f4a8a914b92c2d5e12215551216a89f553252243d87b5da1625a559a22a8907d24553251154955285a5586c9))
(br 93
(br 120
(k 7 11 0x27ca5087a79254a452cb6de204871154b69e7d47856a1c3d9627d2961e4b498a4a96a3e2e1f498c2c8595226292a54ad4892524a5d3ea3e7f1327e09b58c946aa551e09b92a84954fb340fa50aa64a334356322967f2a64b138b85294281064aa4f625e166a8a14f9f6921424b9f48ca046a830b54ca509fd2aaf)
(br 106
(k 6 7 0x3350b0b191a6ca489b4256319038c2427a8738d2632b50b12a64a25a57d263208796c4ccd27e8cc252ac9)
(br 71
(k 6 9 0x9284aa272d858918caf48c99a4dac45691d0e3098c93666ad4a087d4c4cd19b179687d2bccd87896c4d3103ec4d53259f838a545ac6612c9)
(k 7 10 0x11927e9712e0e258c650f0f0c113631ac489a12934b861125a8a333d439fc43884c646691984a5466a84fe0958499ab519a4da853e19b2da2a040fe87a854a254849f497a459244cc90a49d492a065e9b12d97a1f194b8c925489a4a4aa8426536324ad8c9955e0cd4aad45791543d034da853f29))))
(br 97
(br 129
(k 6 8 0x16a4a52578a7c5aa3c8f9ee972525551547542192a723e7ba5e4aa914219a43ca59227e9dc95e2b7)
(br 123
(k 6 10 0x1424b9e3498c84b9432510278d255224a9d1259fbc56e8b10f25cca4092927de29b26e465e213a78cc67f0b)
(k 7 11 0x42c928529532578adc9592a4ae4a1c5131e26ad249507d788d54ac951625b2b1523e8cd44a2d6e4551d082a5a7d8aa3b490889c65a1152e90b13335e33185a5c4946ad265a27f257886a9e3498c864a0a1aa95968356273178cfe16af094d25194968e47d494d9192324745792f19408950b145c651e10238a5453a86520d71978d26770f)))
(k 7 11 0x652750f41426e524ea848789b08f3ea3287c4d2e1259fa1f1382898a6c7b95aa578af410b78cfc78a8c78c3c94bde2621e7ba3e12c91154893a5899210b329933125af144858a3c9fa744dc3c7b838a749f2c67ea4c1447b244e8daa4bc64acd))))
(br 123
(br 97
(br 133
(k 7 9 0x3c4832324663a4c442c65e24761a9708ca461a5a846673490ea465230d4b84992ac7435932f1924883ed250d4b87550abc1c56a0e7311e3490670ee7342cdd424c42166f25095988958ccfca29378ed242166e5165e4767e4c6670d4b84e9c4494eac113f8e89d1ce62590d22590d3c486c6c9e4147539a15069f)
(br 141
(k 7 11 0x20b3d4c44a854a150525506214712d57b19092a84b52dd3f0325a3044a9c652324af0fd215425aa7e620732153f5f3c64af920a64882aa55e2325b90a830c65ead7370aca8aa8a166e304f132672324b598d7d3e494af8b7a9887a3d540e3539cd6457d539cc761f0d)
(k 7 12 0x25ec919212ac94763e3f4a957c8c4668e8e91d3c6264765e15323578a149509213230b74e9e20873890aa92de53138788cad4578fd1c542911625484f3884b9c56a3f4439c5431db5a2caf9334ba462524947178a1a872dcc71e24b98f23050ca492bc50f1387891a143a98212594ccd232050aa1103434f138ad53e9b)))
(k 6 9 0x424cd2bc84a642a54b57a4c66adc07f95a96622959a5b8cd2be16f11314650a15a7510f3d87b91a56122a49112997a1695668153493dc8c4c4ea82c2d5ec9))
(k 7 11 0x4a962c30b78e8b7668b11114ea55870f1172dc2c64a3f47f16c6f4aced4a2a27f1bd172dd9a15f4ee4ab1122cd61bc45b9254c47b28c97a55361625bc344dab44da5612094cbd3b3d8a95bc9424a94cbcf6956684352548a6c4885d5464aa907ec950ab112249536cd2a28d8974da5586c9))))
(br 123
(br 97
(br 91
(k 7 11 0x851d636a913689a5c46c4bc4d8246d6265162489113894f8588511d3aaa507190fa4cd0b488485112469ea9085d3cfab141c144767ea7a1e5494f18c514148924a43cc6829953af124a3e91d12992c3cca2268dc3cea4bc47d0a13e85196be43ceb1ba988d9e282853a271b87a167aa129a94939252c13289ec6d1f23f451424e5234f82838a445165e38a84eac9)
(br 96
(k 7 12 0x4892f1308dcf47742a844f91387a2497a1e4a69e8f8b515148c14c981a2614f0f1123ba7a9f8d81850f0f0b58da7e867116a5589d194ab4144993eb5326367f13e50850a7d6a23e9127e0a27c9c99c972be8ec6c19d0e4bc4e1e9b042a1caf27d424756a29f398289124c972d5930b)
(br 136
(k 7 11 0xa94aa0c274a7a3ea941c148da661369d92892a74caf1106b50339fccf3288327c8e93f375a88327c3f93654a460a23a9b137858918d91d899fca191d54855c76173f106cf13785a7de21e291129a7a0c9f10e27d564fd4f85c763285)
(k 7 11 0x17a6546458c14328a89961e2a43893d48d660a8caac33d4b8e92154454b3c90aa27f8787115938af53eb51228e9534f61e4750f5383b8ab4167a8c9c43ba7a9b15946531b68a8cdd194898d3e13f372a250d37acc3d9ea1055a448326e274bd9c8f9495235f3f89ec4c27491a793d899fcafa9e1e274a9284285568799d9e4650b26c6316a5e942244bd31cdd3ef1))))
(br 105
(br 137
(k 7 10 0x4895b1112210a9b23e9133b04192872f8bd1822455aab3fc5c4391e182870ada59fc5ea3e4a26e8f15b3f88c2ca290f42917a191d43c85a4485a1e8913faaa1f2b0913d91757c42c7b2fa4496ad92894a7e9ed54af95f2145599522ad88adc4d89d2a4ad1522631d56a6c3d90e0f6ad4da864a2a49d2b49b95256a6e22cf)
(br 132
(k 7 9 0x2c41ce2e9f11f43d221cd3e53cab10b2b29e8f91f4fd2e2ec10859991fa58859587d122ad122509d48ca1686b712e27d0a142751195894b0e72b50a156e2f45e9943d90e5b93e8509f3250eb5608bd4a4c717a8f292b7050a149539830af5294da7c1c4a14db3d5b2f)
(k 7 14 0xb54fcbc253334ad5acf0ad3062e859921174a542c14f842b044b9253f91ead55847d5610b2fc64eb5b2aa97a4b2b04b9589a90a3fce525858f60719ca4a5d558b8c6451a84eb4f5b8b708ccbccfad9ec6796e8b09a2864a18288a14e2ab16e97c0c2847d6094f5bd2c215622c4a1928852a438ad622285830b4385aa7c4dd255686760aac1d4e250875548a92155a95b3d371d)))
(br 103
(k 7 12 0x56c64a13c426e4dd0aa10cac92be87a6eb58d89d0eaa90acaa28587a844dd3ef104a55b37509e32b4dc744c8f15a942648c92855aaf09ba1ea14da0709222284b5156ad8d8558851f4559371d50c94429525456a07da39ecacbe426e9ed643e9474dd450b1d50c6e1e1ec5b8af9a92154c6d9313)
(k 7 10 0x638da13172aa32a5684adc5bc650516e2bcad8ad9bc7616f105f858b715a5492b1b4384892639cbc56add03848932a4519821f42fa6e654c89956c2d5ec904650a3a8992dcca0ba32adc92a6e7f56a4457e3e51e1e9b8ea12ab))))
(br 105
(br 135
(br 132
(k 7 12 0x43cec21d6a5ecbc4dca745c50a1cb14f8b510ea167a14648ab1554aac58e117388c29510ab14f838a6c8987b1d65ea167ab44f97621c9f42b04122ad1427539891226c12c403fa3f3b319cd624bcb2cee264ed0ea142adc0e244a1d4e176874f844a1d8213f21568568438eebb3ea7d622aab110ebb15d1b4e65db252ad5)
(k 7 11 0xaca1d42d505ba844295a4db065e908429aaa91aab510a3eb046083b9d456d3b97a156e33d3b4bdaaa14385b9948c850add0e8513badb55631d0879795a0f6a16a86092f6aa1c21491609aaab5384f50ea1544ad12a21d42d5678c1224b1112a907f328ea47457e3a7714fac9050aa116213a549435f8e8add265e15b51484c113ab10f6a19d9f4215357c8414f62b46558cf67620b3d97a456f13))
(br 129
(k 7 11 0x2129f2ac8487d23a91898754ec8716243c2410ea18e8912259220aa79587b47d5b1397adc438b14263e0829ed22b1136c9122b723a64a1e5ec70a79c55210ab725227b295667ed5508548aacfd3a4752f50adc8da226a89529e64a865e878985688750cbe12cf)
(k 7 11 0x4c636715a9828714f29f3f8b8494cb1758878aa432ac4a78d59fa850eb71175b9560bf3f2771f05696e5f9fa3e655893743b1c324f18f9554565f13040ce4bb20a9109192a5ec9478c928abd31c5e88924aa164c5d4645c51492a5e427883aa3d8e28d138bb2448a263c68a245138baf55a2a41ed8e4bab49510e64a85aaaf)))
(br 103
(br 97
(k 5 8 0x31e0a78a74789aaa11aaa3ad43c4c74e96a7f20a51de21e28299e222842566750c3daaa9)
(k 7 12 0x8dbc50543c57c832ade282890ab4d587d0c20cab43e867f1422d422daaa187a0a649111768fa7f1b78aa419d1b2754282921285922f49d78adc20d0e27e832ad6e236870fab7af91b4bc3f9531115264841a5e7d50ade0a19250cbc0a1154f7434bd0ead10ed5099a893a10a4ec743db54979aa1514299c27a74f67d50ade1f13050a1e6a284992b59244d6f09))
(br 97
(k 6 12 0x32aab2f47c2c56e6a8b726d830f222609aa8f89b2a4d587aac47c5bcac7543ce2485115491f4ad0f589114890f0e29d245830521e19c7d58bc446cfa4a921255aa25e90a244d9f582c9)
(k 7 11 0xc947c15a6ad8c4a94f1b0fac164cbd0f1562c4c111235492b04b73e95b2f6487d10692ab5e224cab25e5468660a1c5888960855d0d2f49522b72423050e2ae8697860a1e4a9b87c746a96e97a4626c7f2dc255369196f1f0e2255362b49b5bcbd9309))))))
(br 103
(br 93
(br 90
(k 4 5 0x237314abfc4a8ee2a4777c9414c60687)
(br 80
(k 4 6 0x4d93348d5f0d23686be489889c6d224d95ea9)
(k 7 11 0x256a4aa48d9ab0313d94951504a8d263a28d4984883292a325662c72621c44da8c95a8c340e24aa6d09868f31aa790e2a31362629b38a558e12b0d15e84af44690999b1d071917a7c8bd3e65225484be5aa122954258e86848a12f931c898f931d2210a6abe4c7254e35111b7c87786b051a44c255ab03236bd2aa8d911425aaf9093a45064cc4aa93234db1c4d92a60c34f30f)))
(br 121
(k 7 11 0x255331274a952a312547552f70a5bfd4657a1e26c8f15e24f3151bfd92bd10f152b58e86ac3d4a252c984c0c51898a8cb6109389ec8484ac9c4ac56762863ea62af24696838c87d1ac8482c9e55e7b879151064c4f6af1468ac2592c7)
(br 129
(k 7 12 0x3549d3064e21cc18e873274d589c3c1ee50636a943ad42a65286a362d4549cc2a294a8273aa8428e74b98c6ca08b7989429d89889d5612c92368687114a5b63942236a95a854ca48ea631b43431eaa2ab2786c2592a3)
(br 81
(k 7 11 0x99a2a26e4e3fe96c92561373164a54a89ee3fd92a92a64c4ff109989828f64af4262a72a49563a1a1c50d8c942434f921a710af98a54285fea95a8952bc5492a9b262578c10ea42cc536bd0bd262952a5372b21292a63172122bc9b98c3447539aa8c113693a864a49d5510e18ce6899391cc854dd7c4958e50cd61cd374b98be5931b)
(k 5 10 0x10ac1878af2aa928a9c9c4dd4b57cc71b989cd92f92528c898abd92bd)))))
(br 99
(br 121
(br 120
(k 7 13 0x5b84352d073f08ba4a2252652928951163cd26320aa951e4a39384593e928be539e48c91a85a8c9f91624e85d64aa9510b4abde62a50f24586b1624a9ecbb16e07146d2c83a1a2e2a091276a1a9531a59e4a18a4cbd31a5a2e32ff1062344c51a4c53e832d929495311eeb72629dc6429cf22352a2ddef43458a30be7f29c92a32f73d92f445194c616af)
(br 100
(k 6 8 0x114d5ae8712c52a7323228cd512e2bb3139a5612060d2d466b262256127b8abfc3de623dd0623c4569685cc546af)
(br 140
(k 7 11 0x52d255d0855763a292ae9ce128b088d754abb10f0d7270d658a2d4a7f8a522a7d12a52562d584a5c52e4e294af7b95584a2a548ff294a0c248ba2b314a857a12611c48a9fe4dd0b52ac69208b98bfcaf2441ee519881e696a72562248a96ba8d0e6578ff12a5e9aa58c26b62669eaf4d51fe3551584ac6760d28e8613e92298abc8abfe9683)
(k 7 11 0xff1aa3ec24a91764c47d41c9c574a9166a2182a514360abc589ee7da48a30c193cf457bde520b10f6f75392aa512aaf88852c0c3d9772703da9d4a50d5ef79885292a3ddab5d06aa86f7ae8a0b55434ad543dcbba19823543de8a7d3894558d26128d22a2dca59485295e7b0f2bb9393d4a45b91b410f757d747baa43c9ee2c54b498e893d7446a543deba2828d49d2b551622c52a52d26130f))))
(br 129
(br 77
(k 7 10 0x12a3fd3c0f24acc5fb1f27a4ac3c468798789292b312f4494c23ca95e247509079a5a473164cbc86a627b92a07d3ccbc3cc761e24731109a898224af998cbd921aa792a2354f32f17b9ba9629725a981f2a7b19e4f791cc5e29f10d4965e436764963a13192cbd920d59da5f2725e8fcc5e24edeeb7)
(k 6 9 0xa5086d15558494a8d098a343cbf54af112aaab2425e3c94b0f087d0e5ef13d81dca5939e498bc56ebb))
(br 93
(k 6 8 0x12ea312258a0c2456242452d0531106b14b8aaa9c9514e5192b311223eac51b2325615545c56660d53ec643ccc646f1)
(br 81
(k 7 12 0xa9053be662ff04895545562bd7fc642551917a7c92b550855e89b555f21c49b4acc5fec909b3c98217d1a15f18c978abfe325153103e4be4aa944ba46bd9888b095a5abe2a14a51079a5a2abd8cbfde212b310851d5360d26b26ce22835523a91d248acc4be0be35937314abfd930b)
(k 6 10 0x266f148c8694b788d518d4346e32464f94349390d99d2646790267498aa628c9cde24648dacea5cc646950a4c744fcc64646498c8de2f7)))))
(br 93
(k 7 11 0x12987a328d25c7fa848e9fe84ad47f850c962698bc4479fe4253f2328f3fd2e14b190b73c8ff99a5f15044d6f318acfde2bd2123fc4ac256a09546c264616a4dd317f9ab098c8952dca712e495313f85bc967e4953f47c4c948b798a32ff12394a3216e54c4e4a44cbd25662af78c5c183274761e22258c9d3111a588b597c266e2528ec3c8ea12b5478b523a848b1a49094aa5daa4944dcc5e303)
(k 6 13 0x1064d917031ee0f741c2c7b9ac8b89aa4899ee116579233349d133dc44e823de230f262c9478579173142493c65fe137270579174989c543c9ee48c6415e8b3c89722c17616af89cc5e2bd))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H3_R1_H2_R1.H4 :=
  fun r h108 hp hmid e1 e2 e3 h3 h15 =>
    OMA.W315FirstRed.closed_to 118 (by decide) [] [107, 119, 101] (by decide) OMA.W315FirstRed.r_bits118 OMA.W315FirstRed.b_bits118
      OMA.W315FirstRed.closed118 r h108 hp hmid
      (fun q hq => by cases hq)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · exact e1
        · exact e2
        · exact e3) h3 h15
