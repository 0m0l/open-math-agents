import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H2_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H2.R1.H1.R1.H1`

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

def rootR113 : Nat := 0x21400000000000000000000000000
def rootB113 : Nat := 0x200000000000000000000000001e000000000000000000000000000

lemma r_bits113 : ∀ x : Fin 218, Bit rootR113 x.val → x.val = 108 ∨ x.val = 113 ∨ x.val ∈ ([106] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits113 : ∀ x : Fin 218, Bit rootB113 x.val → (108 < x.val ∧ x.val < 113) ∨ x.val = 217 ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed113 : ClosedState 218 (rootR113, rootB113) :=
(br 91
(br 139
(br 130
(br 117
(br 80
(k 9 12 0xa4c7448a1a269633951a4653b4d08ea74e5c084eabf494668b3d05ad263a204919e9711fcab57e1b390ba3e84796656488489747d1029d6488f2049d0c67d1228d72896a575f0ff230ba974fd843993e1caff4384bdca732751e1354921cb94bac428b5f4ce7a9089fa668e91dbd8f723ae5afcf429d570d9c93f55c9ece427553452c64e8c927c679fd363213e478d6538c928a2aa7c9b3d0c99ea749f8a75196623d2f2e69b9573f3b95f25d3f1d1394889cabb3f8ec3692852564895b4fc1fc9d9ed7d920b951855dac9f2f23a6490348cfcee29e9c99c51972750f63995f5467a3b9471d0739e93a3eb25021734928a29cfa25d73390674292f2b09a4f4fac914657ce61cd3a14f1948457e36b1a7f494295f4bc7566214970794b9ac479cc39c8c268912e842cfcfa7b1491973d122b9af85c9223edc4a0a8b2b2be25d62136831dad98d3e53c4f5227b28a57e3a2a93d4887f25ca33ecdc8e9334ace657cf655a9c3994d53d0a26ea79f52ecb15f9e9333eae5ca6f)
(k 9 16 0x1fe77748ff3ea74394813e93a54a5c4e8b1274e212e9d17642ac4fa9f11a4e86f10258bd413e854e963193e85ea140e6519f56a81222a9039a7d0a43ac427e6f58a461a27c34d0254a7427e37ccdca8d2728983faa67e9174a9c7a89d4944ebd4d6574592ba5a93a6f053a056a4ec644ebd4fa12e81a742c922a923abd74840d842f63a4f97751444545529186a242acfe1fd1a4f8a325c4b91a9f358911caa325c1cd1a3783c9ca6f4252e9f3e8505ca2e8fa971614b4ba27f3d4e4fa911520e7074fa35d2b90fe2a497ac41947d5892b5ca1489518268e20eb4f2fac437ae52e3d5250f24b89737cac9ea82a887f0b26f3986f44c753a2145cd7cc9092c0d3a2f49e8c6b1429bc0e23c9cd3a0f2730fa8558b4c268fa448d33a4e20f25f5887d5ca5d3eb30b34b82ce82892342346f5ea4546204c924a51a44974eb142d49d2a4f627a86a329ddbc9cd3ce61cc0b33d1524ec66661529d959ec4e8a92756a63af872ad41c4b18e9226492b27f190c73d72a74a285992a1a749eaa92d84646d72902b5091215621627d3a4715aa7c7a8589233f8183c9f448a244666697a9e514f54f6be5939a74de234748e2b51caa906d2155291558b3204b12ec4489d62858ced2b7a8813eb2446656e52452e8f))
(br 122
(k 9 14 0xf91124b9f32d2764b9f30915259850d6d3b13a7d30c4f952b93d82c692b0cb61612e5481f52f1d90d6c409664b9533b054a465b0b51cfc10635a7ca13f94613a5f1bc29d224e942632465989d3e65f81398a113d918a39fa044f646284c6434589f43da867e9f13a51542f90a4cf53e14964ac5460df494f53a147512a33d50acd0a11a5f1926328f3f54c6c37a9a10a7b9f84067a9d9185b09d3e9eccb4b8479065fac42b741308a4aa35b42a242145fcecf73f0c22569ea0c7b4298139c8c2b73b31a7e974f8658f6b127f2124a29c890da8f20e9a286b61ee7f5154bdc5493a4852e13b4f51ea925d061571f06d2764b63488831663e4971b24a8da767b32d3e1b4489254b9f59211eb1284a8a828927a23e769717228c32a5d625093ab305994341107519d8b927447ac4a13dcfe3b0304b68289628545123ea7c969b454512f913ec54884787b3ea7c97589492c436913510da46c8552bb)
(br 92
(k 8 13 0x10a1f5432ccfe0f659a14979cc729667f5082c8de7f4fc6c091559ee7e23a505caa10f6658839da7e2a59c0c2a5064244fd14e62843fa7cd65585ea9c35a7c5063ea944bdc5488d5391b3948f87b74aa42f9525eaad22d3085268184fa8310b2e95d4e5033ea44728ffa1a3e859f81e6ba9f23e812a5121ca4f90b40c74276e94f480c75024d13e424d30df3f40880cf49ed05ca7d1497f8851a67d80af62a1d48106f34e3b0159a8c4b5ee0ff6340441922ff3d9018592d65869a7f015985d234244ba46c7d5225a5d1f43e8792de47ecef735cec4cc46bdcf32b32d3e2849da04a0cb49ca831d13f1fea7ce67a851619691f3a46b4fe7a5d04d4093b32d3e28c830c27b9f9f5ca97)
(k 9 16 0xf72ed4e10b59a0546bd0819468940a7440d1246c859caa340e2a838cb28c81b952e13d42c6d0359a84435ca839661caa1266b34bac42725092f3d0c59caa32529a56d3ba8c34284c53d88fc0d122852f497b93b162974cc9cb4dd213a9f2045da0e1ecbb2ae7e1f62abd80a4434d224fc4e53a24552d31465d93f5ec0450a8a14280a8cfa17b014f45d9a70d48be6662727d27291142274a13e83ec94a148be607130fa1f4065afe6681399031ca40a5cfa9d0b34e81cceab35184e8da7125696934874bac40fad325d0358a45d20bf518659769dd052e1769f468a0d753a7d07b2ed3e9162c2481a123dc25ce258cce1a1464f92e47ad423e2abd0b29d8082a52f3312f03748213194093386ad4bd176a2aa4819d280a75124cd151ee226065513d2353e5244693b3d549cb451124b829cba812b6e53dc7542152285ca809621cb33ad9ec21281142a9648bd80886a5ca70f64ba85cb3b044a760669b2c538a94498abb4384283db95424053a1ed5b20c21603234fbdc3d9962329e9ed3a13e4093d729ed430311265842c053ad309f204f61069d9ee7e4062aa30a172909408a14fd3e970a31029727d6a10144a7c5867ea75e84b8674251a9f62962bb3e87ba0683112d31ca40dd215ba8b95398698a8096c4b8509cc5b2242da5def2b054ccc9ec0dd2868549ca3f93b3d1ee3fc354228c9727b03629ec2a28929e1a27d8abb48bfc2a49d244a116a488915087f15f2fcb2734ec06362249da173f4b880a74a10592464b9f53ae51239d8448bf48964858da7c2461a4489fcf542a97b88929c5a8910fa48a358a9f21a44aa576c3))))
(br 105
(br 127
(k 9 15 0x21290ae48e95a45543490b99ca422e442a862a4e5f33d1f2266832128aa42b972cc51913e2b6924e52d0b19eccd062b4f72c4e24e6270d0b95193e4e9392629c94599a1543010894e9422a4a1438bf1ee894f85e9cab92254621a890bd519424f869465533117e548a95182ecd543154189d19286a0220ca572a84b622a8c8a12a61b3908a9f4715a90d4493d435429f12d989318493d8aa1aad15a508b9274a140c04989159ea1a242ad28602405214f572e53dcec234911212c5ca9756aec436924e4c913f0d7b951465311923e52172a3b3d10a4f5f24548ea2b3d72cdc2733d7ca3a09122ce51d86d2542444469ac9ea121234986bdc9ba93210734fac55a25c910fe4bab428e7a4c53d90b9572eb0ad52880a04a9509014e93d424f940450c35220f9435ee58aa44c5eea510a408f754a8506214810818e8891f576a52029d4383ec543c93a48afc8c89186ac42ec9d3ec853ecb)
(br 117
(k 8 13 0x4b92f1fd431d12d74a4459942c909faa4f63f962ad12e29cde1bc588b9749ee7e23286a2b5315a2c34f50c849ba7ee93f8a10b9509fe5ee50ad13e7d9e89f9282f95a53a7e624742464aa924a9f74848952a7224a125b2b15f5387f50c749f8fead14e1c4a74ecfe9f86bdc5989127c6d1962d54f313e86728246a7c4eb24a7a7f2d0c99f89127dee97c951212e51cac4fca953a449f868518c927ae543cbc4f50a3e889ce5220fb3127f3d64829ebf3d729fc3dd2f98a1a5b4cb0cb429f4a79ea7d42f90e5988e586853b95d2244a3074b95723955a971663966212f2b2441f5724891ae574a1a6fa7852922a722407d9b922e972ae426e4891ae972ab4fe3dc2c4fa25c7f56cc4598fee9071569630d14a1c47d58c653f09)
(k 9 14 0x29e6f1fc53d733f11d4c62b0b2322fcfa4255a043a0ccb9ec75421f49123e588735fa5c8a8a8cf63aa15c8a11159bc4441c652527e8aae43da1624597270ad5289d92c4c3952e3954a4893b32d3e26f4d12e469133556c25d3030fa4944fab54a28f2515252ab62648d7247c96a7e620a90839da7e4aa5152b910210648c955313475d217ecb4ac12f6948c7457d8223a9ca467f13868e92560f6a325c8ea95d23061a810a4ba456cc50d9d92314a504fa39cc6569f84bdc5e860afd3a2049390221566bf508bd41c5eb049ea8aa7840a7485a8e7e7d89846b04176449f54e5187d4fad417eb34b8599e4324e22ccf2734fab6122f47b9d247565506273f13a729020aba0a7f135e9bc7ba122f6267f0a18689fc9dca408428e63fcc57abf0f72fc792863a9f48855a361f4a12ce773d0b39dba425ca13d85ea1d6344d5615a262bd55a447292b59a5cdf5f0509fc4890aab9e83e86b3ca5c9e0f6359fd0228c4890aab5ed3c4687b1d23c9fd4244cf7102e9488e9204b34b87d07d3da04b323248af5473f0794b8815388ea04bd51825d03331031d50afd7301262869ee9e8ab5383e91b4fc3eb26622ed2b0bba9a66c986a9cde2029d2852b262869430b5f9252849692f3dce51973d3e872cbc65cf543315284e923014940ab4ec054e2449d5f85597664c9d39192504b55e86f46d1513311064899232ca327602294912764a4accb9e9f4468853e8214fa4f2727f2fe7aa10aba467a17e91a4a661925da467e1f455d3f53cca508fa919cc3626089a459227d6a7d1465d93e2ed824c54d64c3612f9)))
(br 140
(br 117
(k 8 13 0x27f0d1463bd2e435426709d2a4a125dea4dc9721ab127296ba5fe23c8d1d29784cac51851c354e478b52949d20659b05561d28110223cef59ac52e3d5032154929a5909d7f9517aa04544c19c89ea167f0d50c7447862aacb518aa53b8a723c29c7d518891f4c552a344798a974084790d23e7e8d54aec2c52e519524e850912a312e4b51eb10c55192d5154254c4dea3148f2ce12c927e4fd52818b58e8a364a724b4999e496898ba67f0713f50bd41f5629e93574c0c3256274c26be4e5073d4909d3091665089acfd3974c0cde3d50d19309918f540c5cbfc9e9d2869e474a74448b1509732d166449215cc252e9f0a9274e2868977489fc1c1f5414ec845a84e9e606274b51bc9783cf425ce232d4a235521c53ae9478a30b574c1c74c254e27a975c90d23a2144dea64debe6f9ec0c4b5d227e852a66f9ec1d42e5)
(k 9 15 0x72a94c317f012c69d8c34ec4fd8d7e30c85d8dd240642f5162203072028f3dbfc44e020a6a632d4197f3b7f825c839d860c2d3b44d9244e572d7a89da17350bf7a9fe85095a76834087d599ca97849092e43eced1322644e1613e16d02972a676f502a4be839dbfe7ea31de166a52e5091ca4f96745059a967689cf440859d6ce627cbd14a8117eb342c74236122fe8a0b942cee7a8ea5e03331495097e4b99629ae932e3a2a4a332d9223ce913abf28c5f9d297958bf17e970de1bd4611eb1282a6ba52f2b2b65f92e12eb12a2a112e55b061b1d156196a9398b3196bf4b92b2ad46c97a847a5c8ea848e93f1e67aa524a4be3a32e7a9d07d156850853ca967a25c7328c55cbcbf8e8ab28295afd3ab313a2849d15bafa5c428dea59eb944753a2fd462e556bd80c9c8498230c42502729f56a44d7a4249f3954a0868fab544982a311e628fa9725aa51463147d909629f21a20e5aa9060a1d4e4f946bd7f830912909629f16290855907212c65aa97aaec4e9422751e274bd5f8c120e60a85ca41cc10a1274f65d9f6263049d09f508ab599e459a8c3e86f1fd4247c4c4fe7620d3ee907d0e6658f2a19e9d2e55293509b9673d9f97e8503ea3e65a5cab27655996a19e8c125d7ee55c88d17e90a745fb94748c550c5fd5d3b351435fc741f6422349d5f88f16a8327665a7dd34d8489f29ac90bd9aa7a4269a8326a4ed5b4fe7a14d33a7e839ca3a7b13e3a53f1d2894e88352b2c528a524297304fabb7f874867ad850a8cbf0cb4fba67e8d18228450a36ea588c15f8a9023e7683549b43d9969f74d341494bac6a22c513142bf9f949504408db5160c749f8a123c51acc59afe021eccb4f9518ea75eb03))
(br 145
(br 123
(k 9 14 0x52a128984fb248d284bfad6977f9cc1cb310c915ae598be45f942938ef3949f98c044093ef539892b0c29a5927a8580cec5354a27ca961cc498a7a42bd5071b0f91230150850a448d53840986a12b52e424f51df3b30c202e53e542ff4196c1f34550952294648afa24bf80a747c9ca14a8180a84fe424399525311a5a8e7450f54051f9d9fd3e514f5424ff0c97aa12808a52e5cb3b4b9ac98872bfdd24c446a4e23676a51cac30bd2a55b13888509cc98b0c72a7b27256285222427356c4ca2a5a26290922ad0e62da867aff7c8731df3b30c1caa14894b2744c5085114252cd43fcf53e1433d408a12b5caff8089f13ee913ec513a4fc040534b9cd3ead848575430114248602ef1423fc1c46156942734ba7c2b51a50aa5ea7b1121eb2b11156cf47286b4fcc51a1eb4907356a7d924f4e514598a923fc6f27c5255fbf9fca79ebe4778fef550842cf47290995a7ab921225a9ea84c52b5f215b5f7ad245fd3f250a4a868a4c622ef4bbac2a5ea202e53bd4a1ca7f5c83f9dea58986f101b394e7f07f5c85e9ca6f1ca7f48afe4e1ca6f17a18a50be672649ca7f0a148891569ca4b8e537bbdd6ab)
(k 9 14 0xbf2125fa42c31969d865ba613011219d9213a596f53fc3e45298701988778b9908b95fc06761d25fc06122c4143213a4848d260afe027b2721a592809adff33272648b926290d6dca2fc90a265fab4e51ca2fd22ab7c8a12fc589d25fa5c5f8a12acfe4fcbf3a4b14bab455b25ea11a508a15f9ec2b4b34e852d25423a4bf1d22849d2457f499d89d2e43967aa52263967a91559fc598b3394d69088113d4d502cb748e51ac40b2d7e9780c9c212618c3424e6bf7c83fcec3f8f2b929ec32932711a285721e587210a15c9861424eb0c2869ab909f86c24e6bf80839a34b1252bf05089f489cd7e1069127d62c90a69cd7e167499ec05eb1b186908a52462627693a94c315a61c8457e4e4367f138088aa028d25c528c54b93e7944c5386925d5a6289720262a7cfb212c5fe46c4891a54c4c2b4a946c844bac5eabb07cb253a2ec5ca7cad468b92229d1f2e54b90d3d43fbe5422b486bfc1f55a274976284fd8542f93c84bab4c528456942e513d508508fb3d6289d15a97234778c6a198be408d32662975698b090a14f88d5d8972355af59084e9bc9088d5da727f0c5928a4a461b3f18a23455a461b0912d4894115b61469921bc7f50bd49c85099cc9a2a1a234a14852d7abbe262845c898a5d5b091424bbd4215424bc35622a440952a125cab4acad27c4e94e4f8fe5a956172e50fe9f4bc244b872a5e121228d2849786bfdd2eb))
(br 150
(br 75
(k 9 15 0xe510d4f9ca396426f172262ad2e5ca2461ab111dad84f9ca6f08f4088f72ac5d6e921a1bc72a430b27b0d75bbc20e98ab475ae642244c52fc314864ccbb8fcf62a13d47ab4b90e52e563310d65f94695976c5888ef0be43ac45f95a6908f9c4833be7a4ed7e20cad58a461a4cca0962988b1488b15c8d32b0b9728ad2e66a1028f58badd2ff1723acb5cadd230cb93ac5c91e62a77250454f86f2c4da548712b5cb31888eb0a92b4e25084fa24a1378eb58cc45893f228de20c9d94dfe32d861bc56ac5d69186bdc435864487bab4a126250a9427c914489ed2542eb3787ba849587ba2485a8662c3024692b6bde562b576ff8fbe427695ae50d17e90b153e242ad7c8b910d11eb356972b109f56c85d613eb9039c7d314fab495b142453e225030d7b8ab32c478ad5987f4fbac298b9409672b74c240be5cd3d662cce91ad3e7c8bb176a309f17ed6f706f56ba45090656ac6b61533d4dc77cc4759712c6630d2622069e4c4c59bc26760f98f8de84a8c8f8de84bdc37a12e917241966548b3284b940ac6561068111e5493f075206928f59ac45850211e8193afe16f5)
(br 93
(k 6 9 0x4f8e5434b147ad44fc2441912628ad11e44cc42c5070d5abfc489314241947155a461a43475cbd121315292175a12ab56be413e895195258851a42f92a556f5)
(k 9 16 0xa4c353d186216add2522bf7c828566bf0ba2457e9ea26ab7a8a11f223cb17a9d23e5425b25e7a9bc4c4c1958b37a82b53a509232b7cafce72720e868bf294c37c87f122589427310d2cd4e5097f272a5eb1b21a10d28522246932724e86c25f209150a0cbf0bf9998a4fc5e9533127a86a631541cec284b6294f99e9d2418a54c4c1ae8f9548bf93cadfe08926b249f8f964984524756485f9073b1930b9fd743a50295a3a284892cd932714264aa5eaa3064c4e2230c54a4e91868a9545417a8e9152f51eb09a689c95283091478a941b2c1ca915084ee4e915f9ec49e1a84972ab9f8b51ea9d2729111a5082acdb2748b9430c913089d9fe722fca139a7c448c94391e0f6cbaf832d2b44934ad091649b51f0dab1418913d4b955aa66207f7aa848895272aad4a10d518f6bf2844c50d3695b4ae92ab095aacad28662a517e29491658488e6bf12254a0e56ff0e247d1250b0c958b52461a49c7356c25f2f708d245ea49c9f15d7aa8d12628479cc4f9667f5681c54e74839a7d5a8d0e94e8f73a54e4c4e943546891314493156a1a74a3d6a0b657e4e9cc3428dfe1373fb960f150ff4391eb10a31f29197846a8d82474e53f8f5262f93094f05d7ca1b491ca8ecbce60fe27d230d27af99c88ebd49ebe64e0e913d224bcff0727af98a9bd420fea116a8f1ca8d15a8e992891ea21a7ca8474a24b937a129113d4c5f284984868ad2e4a121a8f72843acdea3d50d27aad112509ca6f7cc9c4495a50a1223d6a224a15186f42451a7a86bbd23150ef50862a94a1478b521aa33dc7b946f9448891ee4ee1aef0ca4351256942f948ce556eb)))
(br 155
(k 9 15 0xc31f274aac1eb211eabf3a586cb0bd5ca267c8b93d51385a8c44c358ceff958bd226f9559013e432d0f0930c3e50935bfd2f3308ea8e2a838b50b34397261a849097e424b9294d613d43a8566166c92fd867f115509220fb158485ecc44563aa15c94aa3808a30c55fc245fb0df21fca31f2a10a3649310a58ec04f950a143e542a97ac6c5e9ca4489756890a7d8a3244bc4f44e0e52ad41f56a30d3e226ab5ea243fd2e5297aad809eabb0abb18bf2ec2457e455d2ab07f25d7e07956aadd2878490b2accb2ec3a557637a8890a12d50974a94b31ea324a1438809ea892d4ff2f0a314674a0c965da7c8aa9a1fc975c8637aafe76182284c5514670c53d6c67f7caac488c92849d438f933b2cbb8988aa84c5212212c58aa0c25d5a62aec3387ca850e1426741b2dff031f27a90907f25d5af998856be50959903206f53e509628439124888d244c2224df030ad275662e4164fead72c25d20fa5687cc4c7ca3aa344cc42b52e49512e95a83ea5c28d257c88ea62a37aa241acfe2ac6b18d2ead0f94252eb307d0f33d4b835be53a244b351b159213d83b949f9fe0859cbfdcb1d2c62b47d0d6518fe8d7291d3949786b3f9cb070ff030f228dcaff428e912c913243fb950b2c63a5cb0337c54909218ebd44e472d15159794589856b16421cb154849f983399ebe542eb)
(br 160
(br 85
(k 8 13 0xb911f130ad47c948e84bae64ae522644c72c95d6e911d2e472a94eb74862a62890c944bac911caa50da0deeb5eae622f7044a7592568895d9310b250cf45e95b2511a5e93349e7a206ad92c4d223dc4965e7b84e9bd4f3de7b271468195a2b4c55dc4d4a112c515a1e5422ecc944d842b662274ad9283ca9493942919e96427542495126f75be4988a12763a0b29d13b133bc5694247b948987547af52227427f13818469e43c8b29d939dcef1273facc3dcc220c41966761fc793dc3ccf64ee55293f3dc598f75e891729fc7293f5ea8c5987972a5d73010e52ce021ef1d1ee6d2357211af96292144d5a15a4eacc818b94b9d6e574c24245d63dd2e48576224609132fd22449b43f92e4e912b39384797e6d0569fd12488972248fa44da4514a4e94213b2513b2f44889a4a8fa5e6d489be06f5)
(br 95
(k 9 14 0xf30113a84be49898217a4ecc4b3808c17a90149460cadf32704eace02324ad395251662e51d50c06367f09d1272f662395429117a1369ab98087d3144ad232744df249c425153050272cedfe4253f49deaa31ca4cd962e499b0e6a7c856d153c983331cb277f9ea27ef5263011d23064f2b1029fa66cb84a5c44cc19583ea747f30676142c3112b91424f92b519f4c207d509fc89972a307f61a74809f2919c83fa24910917ca843fa745c92218a915ea8e4e10944d34284318da9d728912753f311222457a46d2b4e9454f542f908940889538893d53a3e4e550b04e63fcc31017f9722046384cac729624049f84cec424da2e51d3d44ec2502cb4bbdc598da27b113d5012c6adc74b2848f51ea809642464a11eb37aac5092d90124a1ccb380c750909f284e651ae6362841b55a9107344a748e9ea1ce122046d93a5d9703)
(k 9 15 0x659d73d50c0c50a42ff0569e5d64f6064f5ff1515a2569d3ac3eb0ca59292713e37bac394faa3083b193b1303accbaeb94faf798be44495b091064b81cd76a72843e847c748d529bc295767b9468325ec6146ff30c23dee2067a164fa2045946a94b6424899bc7f87cc9d03899cc939eec307d4086f44a941f5ee974ec043e8528e575c0e4a3fcc31caa580875ab54d84ba47b9039281d6ff9ec75423dd251ee2baf772a7a13f03929f44c4977bb1425d3d7f89f23c9775ab6221bd0318a8fbfe2a4c49ecacbb1033e85098a8d073379f68a2ee7b1307d628bb44c95996f79892b32cbb9ebfca288928662314a12187316c536629ed7cb224a9e9f44eb144be62899139ea84deeb0da494a10f240b153a4951f3e9312447d9eb0df213ef72c42c662ad15a4e922c58489ea273349c2353e40bdc23d3a56c2427dee40cbb898f7849f42ce76274a34263625d965da1c8d8f927dee27d760fa793dd2ec38093b32c27c891b52260bdc65c0c284fe0e69f48bac95889204b39d881244a12248d75a8c2c53ebb11a9e884a0475212ad588448fa9f0cb9fa046d7ba5deac9)))
(k 9 17 0x3fd093d52f304e72b051d261a406122527321aa37ac6c3fcb64252e2127aa1e06cb2121cb3d7f90951503305ea0974093f013d4fabb01cc6b3ecc68a9a87d2b6222b6128a83ebe67a4a456c25eaeb08328c7ba024061211a519bc7c98259afdea738d996424ff3d4a32129712ef73583996243bd4ff5d8478be730f99e89e946f9988b311e509cca37a9bdd76b06b0697f9097aa8e5610e1f2877b96c3de4e4750943a5d9608948be49ebfc5393f011254a60684bd5761fc5189ebe4f5599bc4b898be4f54f4b14783e95a3e542cb4396c13a1bdef317c9498a8f77a931849add7532123dd0923632deef5399033dc8dbd4868bb98c250e0977aac43d596bf196f7938972ec8192ebf0f91533165bddfe1ee81b2e2642484bd42844ea3a8913a4f9f662f711d4d47c9534547c4c50a2a888ad0de7d7c8f77acf5d6631ee819033dc2ecee40d67018e89d206ad848f711236be47791314f277bc35225442461ac112f49c87a89830315a48c2454bddea23b1315d7ca13310ad7ccf43f85763aa1244de84bd5d6ab03e57e97659011424953a7aa02bf8d89ebe4f513f015d84c5f27acf5d62024e498cd61b1b1124390616cbf17c9993d2ecb04f8fef9426627abadeec3))))))))
(br 132
(br 89
(k 9 13 0x28c56b4c82a762758643c6c5690e12ead1f677031291d43a95b2d858518ad4bc2c2027956a3da60f243ab47aac592224c52b4569fa7ad2c475725693b2155821b0142b044bac442d1e1a48710f0b4bab41ccf50e7019d9569d5fc9c4fed6918a9a8f1d3e42e5d323a58871fab19d8589729f2b5197584790e1c5013ad2ead1192b5d6b1648438fea50ad75a5c8f69c1c94869ac61617e4c5a6476327d0d352982891465257ec5058cace54b8959caa369ae5fa1630b123969932512e28da6b97a8438f2ad087224712064b9e55aab0c54e8892227910e969c55abf021ce29756b25f2222970fa7aac472a4a222891c58a7aa744f86f34d462147d4bae60b1f13a10774885ba6029d0859d5d2b11d2ad2024fae52e192569728fa5c56a3c8fa7da62247d09f7eae49f92506f1d69693a7eb98e99248519474bf80c2d4620b1d1d3010f2ad07b0fa979d8a32941f5469b378e92fcfc4050a1d41f53a529733b3d9369f13a2b456c2c4f9473b3eafe06e7)
(br 114
(k 9 14 0x17331455011313e95af91562ad0e0ad3ec5677030d3439621f2a72b48081cebf317ca757e26ead2e501246e985826e1a47ac49fba44995621a3ececcb4b9f2bf81c9c998612ee7e276468a94b48d2b0fa4d87d5ccfd2e14a7d09728da648d7e205238c891a442c2811f67e9782ae5fa43452c6425d7eb916a58a1a5c8bf56ca43a67e2b4e9a6c2c26d3a29a9d749150fa975cc160615f5fa740c6bfb68bfae85fa74b5929f429b215a88729a25eaa6910e469c481a457ead7cc7c2e4adb887cc96be1364f15a5ca7e7654541172d314e297254c53ac94382b51b4d3ac56be6422470d1a6ad1a6b9588ad0438c6a569c741374b4b9a616a9b5dc8dd30714613b51a757e14b53c85311c453a4469992b10812c5060b281538b138ad61a34c43642b512e25d234eafe020f24b9630512e48c95a5d3abf0fa4d9069089193593c05213c9625153524f6d4343d93146d34e2b5748b13a48a9463fa0622aa33acf22071f1744ad1fa09f52f0508a9f546bf2aa9385d1f4b149858d4d034b8b10faaaa62875291d1748aa627d51b4d7203893d1b212fc58a420fee928a1869b21468348f3215a8468f3210f241ac5a634c369cc27da67b25681a5d7f3b0f2202e926e3c8e3215a89711e1e52f216990334c3893b4acf2975f98c81a1d5aff)
(br 79
(br 129
(k 8 13 0x22b3b0bf948ad146c9091258e6bf7cc7c7c8c9465375052990919589d3070a594883112bf34e7615a41b24d33d94b4dbdc47521868c92fd4d8f8bf18a86b26564fca5a7e3acac275126294d434e24354d419733b8c8ad1f43eafd21176e91d48acec8c85dc65d34d9bbfc3e922454748faa5478835688ea4aa541d7217e74c644eab3251071d448b915a55572592aa486324864a7d07d246770d8d890d0c83ccd1b1257b9465c92574cecf65d90d4849fbdc8c8369f64a86ac41b436cfe4ae94db9c235367591227e7116a58a0ca6cdcfa1eceb26c3d9d689058cedee12258d3458cfdce7d9287d1d6b12369d99675a75ea1ff2b13f73c944fca69b5624ec7dd21f51d0e28d0e29d1259f846d262a916291525c3d95d8a8cb4b9d67d22a75a357305)
(br 123
(k 8 12 0x3fe5aa0c7c1c5254bccc3eaa64950130c8c98a4a262a4c8c56c7c47cff257c85a9c61b4b1ce9985890738ad6960e623485aea974591a6c16a4152e51da72516a18da70d998a72e4749734914e3fcc49ac9646eb24698a9211b2380a4a07f91cc480d0ca0a0b1f90925475313ac64c1c5f89724592244eb699cf7108d699ce5a883a9d927f86cec4745cd06762d30d2baad2e65213a7d3d44694948b147586b4bae60a20c39c8c3e55e3e52339d2cd3246296919c4b994844922c50fa35ae60a97298ad07338b148eae42b696b51221f30d39b247c9294892947572bf0f51c4ad989f21d27aa0d4a29c892b5d6d318a5cc16e218a5a9925fbfc749722fd8b1d1214b8d38e88d2e483919d45f9a624b1d4b839a9c5f94e41984a4a344bae6473b24a7a897568bf25d73290eb0fa975cc168b2b)
(k 9 15 0x14d4ec51c1434ca33e92261be45ca1a34c9b0b990cec5a9d2bb80823662b9434494fa5cc1636e71253e8975c8204912362aaf34c408fa48912bb1113893a97748bf46482a245fb145791951891a325160a454bae458c35fa162c934c4bafc25cbb588b186c8c20cb94ba4625e43057a8972fca30c54b9965dc14868c52b642518731861ccc3a5a5ca35f84e91ac582dc4568ad9094613a2ed1ac5829fdf31f15f7c8eb5894b2ed1d48dd23e4e70e67f236ae873ba696af29665a5c26ca6a527d5a91abb0ad2e52e2b592eb90c1c0b99aa1b4b5f85dc8dd214eb51013ea764234c86ba45c9011c53a1847156c8426b11568975ca1a4add21734b34d7e1c4a59767d18a144fa3ac9738a743c8d325ce21d6d30e69730ab44bae643713188d15ab5123a2862cb6e28ca5c7494626296dc4712969fc65630d15a404ad5a87d404b97385da5d8a1d6ad6992d0b1a5a7f0d1734d8cc84ea25c3a4c5969fabb12eeb1d29889bc062a1fe462e428cc45fc04b18ccd49588fd2c488b138cb6e21c4e928cfe0e2b53243e89f9d64b38ac6330d1d6405311462e6c319a6898b4c649a6eb0fa8fa6297569230bb91d740e29d236632d628699d6732146295a80a5c28e6275dc42355a7f0e2538539f5623251b1986c8676053d3676a59f4b908d2ee46c50835197618a44aee46112419114853f38b14505213e8d61747db894b8cae52e2247d196e90ae9f52eb975cae0aff)))
(br 124
(k 9 14 0xab15648a749689741976b51225356a13a63121a98ee1372731d35927d0ab2fcda17f2b4e84c4dab510548a7512274304815aa0c2757e82a445f8c682893a0660a6c975a90707389a0a4397f5f4eb24fb25089959761774d40891a344291aab095bdd4ed314e12ba5bdd06b50fa1f522bf6083de627d0e243a3455831cc4fa9164c344c4591f52240d3a2ac282ab89a4434d0a52aec4e956bf1461f4a0a3e262ac8d5fb264e10aab11a96a942ac136559668305156bf48a741b47d488a346b263ef51560e29d82882a7482a1a8d2c81fe95a8c977e8da8907b9b582a51564155e3ba35062ad0520a8d5d8439250899ef5331cc4a29d64b14648c99097e48492aaa96bdcb52fe5249d1f42c435fe16e3f5324e1fe4b49e06bf236938411c49e32ceba9849d5606c94382a7214b941141a9c86071f23e3f9035f9239083c96aa09fe27271239090325b5348e2226ce248c4ba4f2d48bdd5623f251569110310d96dc52e559c493886bfd1fa990314bafc9c4bc7c25e96ff64a1c141819fe3e5a993130b53489fa3e7fa6c92a5cf24b4e3210af92f2b938ff12bafc447181afcc6ad)
(br 129
(br 54
(k 8 15 0x22455a3c628e95a9629b2e4465299f8a54794d4a5058f8b91829b1723a56a971257b92574a96aa8315611ed35287527e8f8b95f85ac35fe834b8ff26ab52acbf1d7054ecac899ee47c8f3fda642d29216ab5f87497f25435ce24ae91ea1dceb0ef3f92a744563e4eb160a9109b738d30fa47b9dee2247d5f873a44b182838a74a517ec10fab18c82fd2244aac4852e48536b51194dac61a34c2c63e970f773a6c7b97e8faad731d0973ea1a245ea2758ac9226908f2a08f73fc31956791235513b93a3e32dff415f81d3114852e0a6a3d56f73a4bf48d548f91f7fd042ad221fe7b2ad2e2ad1e79698e924af7434888e908f55bdcbf48d542fe2674d0474915476921f48f928b112e4d9c61a79739434dc209629d11f3fe420faf72fcc25883d9f45f9cc8738a5d920d34d12e4d9c56aad)
(k 9 13 0x3d848afd827d10a4750d4491aab073c35222e50d42882a44c14687392582a44b115f3fd92c13e87d40490921404f258c342ed013e90146ba56a9b08a982b90878ca0a5aa263a17e5a992ff112e786895bfc60a1a90a02b51fe49c9b2e67ee7122bf3ea8c20e9a8e8e94056a558ab1624952774d35cea51fe404e9738ab414e74d67e15701244415221d2e780d35122442adcf015284ae32ff23655b9d824ac90cddd61215ac7492b9e0e9d0ba2fe1a244fa12548a3c2eae44963a4051a8688d4493b5347fa76f72fca696192c14fab54b83ea5cc11fe73841ced7e1d67fc3489a027d5aa2420b3f2e8ff11f82a5c4767ee712b82a768eafcfab951847d3f8293f73ae4649cf0d2343ae0a7388360892a0a89a45927d4d8591ee8f1ce891a673ae45c94d809ea4ed4d74a344192e2eda623b3b739194056a7d528b516a711924b9f439dd21fec939cfa324e727f0537a6c0e63fa8d6a26dce414e733a243e91d4051221c3ec94f560afd3a81))
(k 8 13 0x53c8c2ed4eff0a353cec3ea4424c83a9da67389b2a6834b8f220cbb1c65a12e71649073acff15e4297626d2f5314e1493aa6d2f2728e32b10c97b858a269b29cbf918649c4112bb4b9a65fd242567328d7ea77fb0429ca325dee1d453cedce404388f7809125fa5c3adeea710653a8dfeb5252192f50b53254e4d957019193f3051d1222ed37238f82edd323838912d41f576b1738d316a7399250cb11929165c9c579473f3ac969062c4318eab58e8a728d934b1d6578b52fcc951cadfe77))))))
(br 97
(br 130
(k 9 16 0xb51d6910e65793f10aff75a842246d978b93d42862aaf2ec285fa978f89fa5c6292d44aedfe224b923aaea92a114925d42286462e6222833f8cbfdd624a2347d80ad47a9113e8eb2351138a747bab2185ea2224692e714eb144b8f520e759014bc74ba3dcaf10aeb25cfa20e8a9d6af46a8475838a34759f52eb990897224c9027bdceb38ad426c717b9333dd92910e6579ee48c4fd0b072b6f7758eb4ba861a9f0972ed3e09f8da3e7bc3522484894343ec056a4ac9f4844f53e710891c64a9120e46d237bc053a23707236f71ea44d231f20e41e362bc978f8af3ac75a5a7e9847b9d73d91a7c1065d0919ba027d579dd42f91114b875a7c8507d4fa3e975c89799c86a933d14933ae40a78e9de7e4fd3e4ad5d23b490ee5cc865eeb13f0b94fbae0e4f4b98fa5d4210183a3e97141406564069288c6c4760eeb4eacc53840536791c43ad3e2ed361844a5ee3a67e714b9f56a2964b9c47fa3607d7cc6d237bc053a27c3dd368504fcbd1f8d9ee0fa9f75a44428ff47cfa975cb9409191a855e5d8b927e95a842cc8950bd6361b49d1124ad3f5ca349f93f4ad1a4ea85d627c3da5c285924fc974fbac869d21073f44aec0e23acee41a4542af83813aeb3893f44c64f513f758e54bae41064bd2d5e0ef1911b210779fcadd6a123227eeb4b65672ba4545224cceb50844cce220ee46a86430d7f8893d49f88d90ae4919553d642a10911d74b5393b4fd0646d114492f50c35ee2569f9eeb90fe7b88d5da24578e93d47bae51a1fd228309f7b8871fa1851a83106234fd3ba455ea112b38871598c920c75095cf4ba1768a9150896cad12244e5234959ca5d5ca5e3ea9)
(br 123
(k 9 14 0x244a109750afc4051d4bad420e911274e6bea5b054e0f6630c6a5bfd2ec91928093d494fa4050d488649f491a68a110d44c65c7ea6c9438bf0975a94a832445393a5358a122a786b24da11fa5a5c8da8450a442451b5097f392365fc0407d9892723693d7e1a91538809f489a2246e028923689b153a23ea091343496c7ea77112d8d93510b3d8981ea44c186d7d42c931be4749217a888b2d234b91341c9f9fe97c3448906f91f27a9fb235090d1f286a0d6a3fcf51264fd1f4b83fcfd062635f52d4e0971eebeff4bd430d64aa45c8e912eb97f818d9654c9d93c6353b252514ae988846d3abf13723808bf126102bf4b87130536b513125d522a4a584f9f92752d829153b261ae51111931f41c396221fe032322286afc18ac92fe222261b4b358a10f983a0252e1ab54d9071299193564c445ac35d63950121a7c894be646a110143542b50c588a02152a72461ac926a2525c8fb3172a1a4c448d35297cafe369f)
(br 124
(k 8 14 0xc152c3cca4328a9274e244cb44c6362461a8590d455217f8832369f8384193e97083244ba4384198c9f3cabc57966c18f89e827e0e7d90a272991847d0e3fe42971feeb115419299084ae7a838988adc50109f3eca4f245489ce44ea450143abe6ea110b928aaa850190857a0c99a3693c04bb21a50ca626b522624f3d4b60e227410fe26d77538f89d09d9e9e46289d3ec85137f9251157fa3e49e0f3d44ebe47c809073ec869a1431529e284c54050d20367afc6d1304ea6cbb93893d7e37070c54e865d2d2e5dc7d0ec92469592b32c64922728b5285974b8f93f85891202b5047cc72b1030b4ba84222739588785a764e21a4fa44b507748a8449ce62727f1cc7ec9e9a43a7636bf)
(k 9 15 0x6497f1b27e2fd670b2969f8a92863617e649232a44f54e732bd431b97c3442d0d50a4639632246a10af50aa62621c4b982a10e53ca272318225dca598b312ee53c90d3967b198f84f92b2ecb9549cb190a9256b312333a7e363049f22691aa55ea197824636a10524b9979ce369f18a4ac49c27ce72f8d92f4950acc8d813f3148c6d72e55fbf4394b38d850abcbb149204de11252ce4bb2c84ec8e42284b53241cd3ebf868b513abf7285fa75671b9783ba84bf07791ad43f97e60b2425e4642d6a5fb942472f50897a85922369d5face4f0104f92e41c65d240480c6cc923a64bac809d64fdd29759919142c90bb4fc045c89f2bd425a88327cbb54ba6420bb60a34970af97a845a8915091d48632eb12e3ac9fa5a9725aaf50854aec9f5aba61b0709196a7e608b528474cfcc1a68c92d4758674b95ea13184bad41d33f4b52e57a84ea136c92d4a1060d2d42eb142af3b822aa1a5abd331921e56abb21a5a992284b94bbac4b897232eb508e95a850c85925f85f9d3192669fc34508c54693a16aaf274fb2128d341d2973ae3a2eceb8c8e92fe1a2bcbb18a3ad42809737b0b55d8b975c6642754f850c54508eb1943495976418eb509926b041a855e25a895dc4c1c61a7a8975c89d21a7512b3261b4d50c844845dc364614290c356a08120e7f3d43495a363213f86a3339044907194bcacbb96ba552242b53245a927136bb25d930d16b01242b908eae52e40426ce30d5aba44ad4b4bafdcaff))))
(br 90
(br 127
(br 130
(k 8 12 0x12b22a9c8818ec0c0faeb8e95191b9427e7d2a65617a7d9094117b452569fc747587744d3a225a620436ac4ad90236d067e7d81c6499895a765d8514d9f64223c9b2249582d93e51cfd761133f4d9f57a1f45084ba6cfb2372c049185dc8d7a246eb2a4bd9592b4e51f28a1b4bd3ec6606206999ec5da6707162a8a032372ba4545390a11c69b212a8204899ccad231424ace32d12e4fce321ac939484eb1629b0eb4f92e40d2f06327ea33310a4ba073f4d9c41c52e4e5d6a1133a8a263a13f8cd348ca033d11d9f84d98e67511421650258ce4979515366628cada5c469cb239d8add45612b7599fc84fb0d)
(br 94
(k 8 12 0x28e3a1a61467234d768e9f62a28c72a6c61225f3310714f8989c4898f2519f5771918220d523e54614b34d76714f842a424087d60a8cf7538a30fb210a5bde3a7107b9c47d2263ac14dc3495893a0627ca8a5a9b5d9c632176a70e65da3c578d28314e7d0bb3e9062ece29b90ba44c43891234e63153987ba9c9f28cfa13a7328caf958af28e163a43ea7ca35d9370fb2322a5dc4c91ba4f72261f5467bb047ba253701)
(br 58
(k 8 13 0x136a59d64cd3f52cfb1d1de4de4213f212724fc51abe3aef98c544b54d77a420a34fc84fb1913f5494d819452332d232389074d90ba48e8569334fd3b3e9ec9b908af04dcfe3aa37792172c041d6b19c9394fc4fd23b0cee424b4519a497ac501226589467bb26621c52113b908812c6727d12d13eaf106e558872a5d7e2967725e99bbce55189f7bcc6e24052127e39697310973ad0254c4bd2d5f58ce63a09720d6238cb43ba023ac41a2502589933924e7b8711469b12e4ad0b41ac65a49e46162eb077519ee8921638ab677a5e97311365793b137232f841cecf60e34b1de3be4696ced2f21ac85f9468127e95a66465de5f8e574a84419de5f8e71cb4b7bcc420457a7f194189f23c579ca9726ce224cbf216a377c869b0d)
(br 49
(k 9 14 0x3d9d63b86517ea5abe7d98c742fd5a90a26f90792fc718f8bf9ba2623f4b4de420fb210d381a42a19e82bcd338c844853f56aa41f6723ae3aef98c54508fa34c3ec0d06284388fb714f9215d993191357592d54879276061769f3942769b0390ba490a2615eef1de1e5f2ad1f24ec57a6e427d8a82ee6e99c84999ef2b3be3b0129615f590e94853657d4ca1c764e3dca8c6481a4e90d54a9cb47b98227cf23a47957d2e561d35307b8f271226971d9994b0a715ea1a596c47926cb2ec2d94356dce176792bcf7306969b978811d6930c13ca6c2029b3c8971eceb26d1212e9b50914508837b895a66a10d2975f9017496c808f2395ee404e5749c44792e4db26be4e5352029c84096ea290954498bf4b8e54d9a48c8a12fcc99c871a8872d2d154fcb0c8e427d1153c8eb508c94093f3ad234552d388972971524e72c8e43591a63bd13278e57b8d325d7f319d88f2964dbbc50936cb10223c9b3889b0e29f3e91d4ad12f707d5092b394e2e9112224a229d8240872a04891a67d50afe9b0d)
(k 9 14 0x13140498a03151d627a98a727d2d8ad1d723398c94d89ec05510c15f962749933912b2c95a28cb1112f7649cb313dc342b6424f62a15590ab455617317c87d2fd218c8ef32c46921112c1348eb2ed02a31d624d96f710220e1665afe1a40d0d0da469234ccd321748ad0da468fae924215b0b98be490c541a6a107d5fb06721ca4f977331ca5dc9d232db2ba889b12e1dcf74d9a4368ee34d3e7d9092b13ed30bf46b9495bde630d28d3424614662a93949f74896aa4a6a5a9f8c93114256c842b6633f0bb32633032324d4144fb2198a7e2a4542b47d8ac8490bbc91a42e58089b24c7305946869164fa484f2e509b90872a6ca760872a4d626d072a84b1398d2a905f428da242b13e8564bf213ca7c429194c5063e8388b2e51b4a9469030fa3cb94a91821f5626d4986d14e568b141aa44db94d22bc578da73121a5a46969544b94625d06690e629cb14192640483519f5023f0819c94da88409133914bb6d44aa1cb5129b21349511ca408c94fce44ba4626c53a7cdb213e895aa446b94428da26ce20fe394e74b48cfa9f989461b3b)))))
(br 117
(k 9 14 0x11d02ae5e8f276a18c81f57b3129aa12631d2b62b0b09f3a57a03eaf6631d77874a5f1908f389414644edef313e89d995191ee58cc4a0a773d50c75cb0728252d3d50847bbd1d27655a533d28e322044495a3ed043be3a56a862a1ca4793e07d8ca3e7f2924b2f74c0c728b18e8ad5c4b13a45d896ac53f2914b3c836cfcd308f9d8eb4b58c760e4ac5391e3e89b23c9738b945c4e29f27e479334f83ed342d8c69b1364b9bc4babc389028f06338a7e971d7b856c9411e75589cb192b289889285472d026e06b19fa671d0713053652d593c8c14c62612f1d14e9f395632377c344a4ad3bc979df3125f258583ecbcad15aa18a8649565e8c93ecc4a122a49c8d9893155ab626216afa8c85c4c89bbc5091b4f88f11e4fd2d2d95bde1af91252a8e95e8a3a7c9faec204b12867f1d86850427d25431d26e9988f26ca10c25d9f67f19728e547446dcb3d11e475122f44fbe4fb2513e7293f46c1c4a122497a8cce3a4a6570d7b8476328f0bd4764a890f940e4a0e2e58c9f42db033951e2f45b683034484fc0cbd394fae923a549f223a3e9c53e474a58de7d72a865f05)
(br 87
(k 9 14 0x90a7cbd276464a2c8616e50718689f508bd22a83a7c1f53b83b95d3051210fa4ed431d728bd20e48dcaa18282348f279b4206764ee4e41423ce24eea298c76970708f0fa1c51f1d0fb2972b048292b948a1252319c67614298cac38ced3e1072b32d029786bdc26cc19387ba5d02137070c24ad2ef714a308a59ca2b1b4f8909d327246f70cb978f73a6764654582c1dca41cc12463992341e4e27e7d8a87124644ca39f9f5829b5ec04908b10a19dbde3a15a41cc192a3321858ad0ea5ec741f64217b138c852d7a7d988409d54256c2e2a44c9dc6c58872b0472a5e42306261f4752974798c2c408c13c933395622b427b96424862698c8c3e8da838909ce462c4f74bc761a2773346d232468da2a7928c4ecab8e855c2d3b73860cecab91c8441eba4b9310c24bc7646f780bbc40a620b28d1364788f4e84dc9e1a792060224e10283166274117b210e58585ea0c85b9536c109cc4d830d0ce419ca30cc482a166588aa4e5117ac14dc04fa09e31cc413663939e55a20a319e43b82ec6c6b13128a6d3e25f014c480c9c4ec4cc67d20a4343ea1b0193a0542f9)
(br 82
(k 7 12 0x8a9de464e972c1c72bdc65a92224a18a850b963213627d1e41a32b1285d30307d2762642c419771398942f92367c9ca25f1548d1308acbe06779caab1de4f9cb3b46816606779ca7cd144ed027cc949392711f0389cd53a4544dc4c93a27230e593a269198c939de72aac40d3e3dd0346dde2052372cee7a02fd7d3b7b98c25f270b651cfcb2ab0a34bcf79da7c40cb893627676f73183cc0cf755bbe3b01)
(k 9 15 0xd328caf9dc9fc148ebdc436be4365e8e890a86520eaa18284063b5f25e5f91f3b41502274db0311b80897c05767b9014c51530546bd2065186711d8d9cca386bbc80a822b4c99889b992a728424ec992a74c646cf728c41a8450ab65246c98a0241a8d7a5050d284a0a730182be42ecf71465d9ef015e91f4148a901afb9c2862a2b4bb748c12b2a0af6032f8183bcbc6717aa307d649422425093d5a0c65ecbe030301451a5ecbe02bb0c656a02f77c9032b4a399248e424eca12c4c19cc34339462b5eef9778738bb4be46afc04435ee41c144faacc8c749ee890f756646c180af4918588e260c35ee1413e8c1acc8e02e50f74fdce0bb9fc649fa4a90b9dd241cc10f744982bd8083dd8258ca5cb0311544e424847295f64b064a3261a0f289ab4e55091311e86aacaf87d2765e631373e8f744af602f9938bd3947292e2f6164e485139325ce899cc72a5c2f61642e8e72a8e1aef13f739ca48c9fb9c4fc895d8898dcbd7a25f1b4f81ce5f1b28ddf01091bbe0209793e969f8684b9c480c8dcaf717617a672ee364042ecbd8393e42064d7e4e7317abb8992f47c41a02ef0fabd518ad27ce513e5587d31c05eef9988bd2430d2363064e2431b4f91b2ec51b045da257b0108580838d2e1a1c444a420e24f60c349187d608852464f44c057a1313e84f50c1c4b85b25c1f4e24fa5c35caf709f5092506d5898290c35ee0591c61ab10a0bdcfac10a39f92e60a0ea17295f22651cfd2f1073c9ee9f09e7b98213cf744af60303133909620ea5ec2d46097b9ca3428e748471284e70d12f39947010bd80c563604f89946a10894565e51c048ac84368754bac60640d0d12e4f647017bbbe3a9b)))))
(br 83
(br 127
(k 9 15 0x32c4acf939682735088709d319624eccb21a72d2d0e73648e52f4659dc32d3a630a6b061a2757b2b5fc9c1ceef998c941446902bd19327193334d8a92f4e50fa48486c5454c65064650d73cfe763bc7790d14286a45521f57a0779fc35924fdcb15115778811f5ca5eb06964341526744983191ca54cec1f6228c919182bf122c986944a58e51422461aa99fc145f9f260af656a30c97a8a17e8bf272c97c9015e8c92844c54a18d2b5f895a973164b944ac632d97ebd8e860b94f92f4e714b7293132df2c9888399ecf9098ced224283e90a48cac39d2d82bf0cb4ec48cac959279d9b4e6244871529fcee5a4b42a4f7330b727af822672888a9989b4c1a5b2497931263219d82469a7395b9e1a2669fc741ce7b9fc8444a422261b2b0a1908b9137015e92b54c8e0af721a74854a8c9f8c84857286a332b3960a4644893e28dcb152660fe39d2e761cebe8ca470d14626ee543c74338ee27f2b548429ec909cd3e0fa86c849bc54958e64992b3dc75cb0550bac21d5210244cb43a4d23ecfd7a4ad3f10244a7ebd82851054e5a87548875ec642461a7a8870c27d5ec151a26220a918689174aa41213ecfe0a305462048974af5ce21d230f54c5f24fd2786a443967621ae543a344c5ea06d1c696870ca9186aa592bb)
(br 123
(k 9 15 0x1de95ae45fbd427ce548d7e73cc426af54f84ae52f5247312471d779317285290f317ca84136525ea9dbbcbd9192b26c6488550cec64855a149d9ce46ef0854da825f9cebd8ec0426df27493b17b27808e5018cca9172c742033b77c8d420910c64c53d43a85cb1d649a70709fc8dea7e81fd5673ba42fe4673c057a324d30fabf0ab9fc8c509523193d4952256893a473d09d31cd6024f53564d7df2156a11572317e64956948399ecab272909f42a4f655a8646f50915f8ad4e6464d53d64be5df1317a4042fe7731728eb0b95597ebd13189856993314064e0eb9ed7cbf91be4157278085132493aac5fcee62e5b38eb1962632744d562b5d6f905fc9e0224409f4b48b24bf98b9427a74bacb95597ebda98809722fcf94d6631b26c6997f3b1a6eb4f9010912b49e4741b4f94890b554c65e2744c4da2ca4480a1646ab1235c860ae531236214f67d89afc8d88d95731488732b49ca967d89b25df110e64392924ef948838ab4a11d63e46d9ca4e915584a6aac11f29494d9394b4ecab8ea448e982f55f8a33043bc57ce67d6095f54c4c14b9dbbd5f888c1949331568d88999ce40c67d609124e483a5f4909f3136d2e3a2ac659573393a4448a62525820b66d4b4608db4b0b75f2ae5e152489b652f5648630c7114a4f90cb27d231d2569f8f965957132561214c65ea936898cad1260bd44892b07f50c75022b49dcad521cd3eeb69848c751373c349593641dca1363ec057a2c4a111246d3b83a461a2f42f4fb2b17a54c8c548a91cd3e4752172c1d720e669cac4f9392249f8da570d10d8d92195a46a97a93f3e43f87f9fce45093f5ec742670d9fb94436668d8d39d8f50df25286469f058a7ca96993f91cadd705)
(br 131
(k 8 12 0x7c9ca3242e60b5f599bc90901434a11ca90ae60a9f12123b1350913649ceef10d8ea023e53b27665cbdca087afbe5932711d4043a67665b95426487cc4c325f2870f989890c750129e9db9573058d9fc9f88713f2327f054689893f89be5924152114ae973aec434e53e45290eb323a949137c889a4459ae60b3f8d882b9427e9189be59621c0631de4ee9869137ca4472a9576d307d43454ba5ca0e98ca7c599de8687f4ec8ca6e8772c75424a43ba7e23c8759c741675f4387f2a68788b95a61621fc12d0b3f50accbd0a1498771533f86a444367ebb23286a4212d154e70d4843dcfd422bf3f37a7c1fc8f59830a846f4f9411431d1425cc84afa77199fb960aeb)
(br 119
(k 8 14 0x911362a5727ac64434f9488f554b24588f52e4b1a79372307b42922bf10e2e52125220c91476be9dc4c7ea1a476be3e4f54365e1cb2f8c8fda0a1d422031d10ef50c186886d7df313649312e4175230d7387ea1a910f94365e3e460c36bf1310e55602b909d989f253e464bd2321b3b60bd57e7305ea02bf5c9ea4747aa3b2f1eb190bd405727aafc17b314363ae78d87aca47ac649497abf39e26a30a92b4278cf13918206731d24689be41cc9191c35422b44fd2d48c4d56eb)
(k 9 18 0x17ab91ca5ebf4f91057cbd451865b4d1b7cc4c1015e9f29b51811a55cfd7b010bd46956fd20a305564348d64be5761eaa909122a6d559961230d5dbe5a6095912b3395a65fcc47292b11ae59885daf627194345992b46898b94bd5f848cc472acda6b91522953e2e44d66221e931d59839a95caa10bd91839974a31ca59a1d4222abd05da257a2cd431d1ca0de8559ae60a2cd921ca91081215ca0e6895eae57f01105808399dc6998d421bcc90e6bf122d386891a8443b2439afc438913188752b4e62f90a17e83e94321828fd415310fd44a855207321d7e64c043e84e9cd43057c80ee73a487e9ce621de729117e0ee7350a143b8a17ca8c0eebf34d221b592c1146508a321d92234a321da6a98689f247011724e83e8e66727d4305142294a14fb4c22546c959bd6372f02953f3b2f5764ccd389858b4cbb16228d5208998ae57a86c6dfa2f4a1051af4a99fae469a2b1382b9c9486f324bf2ac8ea5ed31661a6ad324bb54c8c205a634e5e2a6475d868e548c5eaac4bd1348d524756612f43d05caa1098ae57a1b439b047b72afdfa17e55af421d662765c87743afdca08516572bf5ec6e02242ab24ad3142729a7152be55a4669c3440486b2431b4ebe57d46284c934e5e4049f90e94a457f1b123508a0d8c4fe72eb282bb5581f682afc6c48cac48aad7e1768718224a514e9465dd7cab6484aebeeb03bd7d3f9891e86aec9598c2be774e931434daab69c4df327)))))
(br 146
(br 62
(br 130
(k 8 13 0x1030a6bdd3e27e4281ae4434f913e3acf94dc0d222cc7b9d652d393ae7e3ae062fce790a7d721672b4842067e28d67035895448897a448e8d31bdd69f15e1033f5d87ba46069b5e89326cb323a9f12289c0d626d0f91d61e5363ad8b034890344c7cabc4fcaf489a6eb5e8eb24ca327e75c0c4052eb30794fe0675888a433b12eeb7ba7d724fcf707b7ba7cb313f3d9670358d747a9d623af73acb3958f51074fbae420e62964bcac9f7bbadf23e413e48be6be1dcdaf523e9f9ee1034173c749095164864a3b5137bae069d)
(k 9 17 0x21aef1d6f9107405de41dca3adf33d3a4296aec45de4c4eb7c856c450772bdc818af28c39a94b177888c0c17260cf5ca90c1c529214ebbd2f190a38991112e4bdcab91264e947130de588972ccc172c760612e60c75130b13063b0d2067793e5e93b49dcb117b82068d9eebd488bd5193b137c851a16ef2162b636f91621f35f4753a2cc474b665d055b037aafc7b856c84f5405661eead2c61a0659774515b4193d7c23c9f7bcec0bf9d9b64e8fc2c3d53a5295a598f54fcbca097e4443de235d436be0a57b96676274a5439515043da7d631d81843865a1dd70720e8ec0c2fe0675ab480885a5e06b972897ab49140c90947011265193ef75e8579d62572746d0706395c4ebe0f2e543a744f90ea51464faf5f2d31d62064bd1377b05364f881bd562048636935993e7f0809e61a7c8eb908eb4fa5d5a1eaef12f40c0c81c342fe06e5081c4d36f94889792f80c0c485d6276eb8190380bbc097b2d0eeb83888a1d2f2fe06e50792fc8793887758d324e49da61ce075f89be53ac90b343521107579828aaf602202bd1625ec35ee48489a8d1b24240513484b24450da596245536af7783da375f0b3292f47489d809015ccec57d264b8a6ba458c344b983114891113b015287493f979bc25dee3ca3d372717e7b92f13f3d9126094af72c9271ef3f4bcde4469625d3f202a092918d227913a5ea8d371d08a8f6915694a224c15195f4ed3a3dc9d23a791dea34dc4e06e7))
(br 55
(br 78
(k 9 15 0x3ac23a6327c26d5d91b94574759374b91bbe22f70eb778d32b5cb07149182ab12eef85bd472895d7e22859133d57e164910f53ad1e599c44f87348a25a64acad1398fa449ca5672827a452b93c2c4ace5a58e54b8ad2568993c455649ceb04f55873afc4c98ab442e4e1ce2675b1592f9266839ea46c7797af78e87392e9b57834e0e8dd7cab1a65f956e50d347847a457e4daf483ace4f010c911238afe3e216d339d1e2f58a748b3156c51ee2ad228916701529211e48fd051923e62b242f5d2e74d857eb63260f11055a457e69992f9899274bc97c1ce50ab4492f165361645faf51e25e9b59c063a18a44aac62b25d60896988955d05197ac0c4fd227c8f94fc9fa460613e71103389547493f4ad8a3160691758f72bceb1d6b30a09652213ce23dc7583d4dcfd2b40af44883ba45123ac9b38c0e3a11f2b0eb47a3ef91122bf3f47c0c1650244acdeb05)
(k 9 17 0xb31669b1669720e82a7c4d9073dd3e6d1721035d891c055ee715e5dc1536bd04163b0b598bb40cb920a41abd3e0658590325a93c2deab30f736ae52e1ca13e599ccbb23b03869d47ba0686889c0dd2829b536b10eb3c8819eec11d67aaecda1d27ba0aeb1eac12e52e20a7bae53e314989726d10373a0abd21a3d4ef40d2f3dcda3dd7ac14da243dd5e1eabb478794d8ef3dc58896acce53dce221a6321a7c93c3dcdb1d3ca6c3cabc72ae447e062ce16f54bab44a5ee83a024056620d011ea45602a320256a5dde4f51d1b47b912164f260879304f736aac20c60a3cdad339e062b444b4c598da968f7224809e55aab7ca9480862bdceb8290511e34e3e23c712253e1950234ce7414b213e1ec158b1d2b42b4c5888a0cbca0c7dea24ed339dd2829b60623c5922242deb2d272ae8f74b8e7818f7165571d1ea6d0da40e222ae3a7aab5de414711a664a0a5d25e8997e829126d10e7b9275f847e062ee7f130f298a3f273dd56ad7c8c91015c9745c9b42062c8c68f1f31f938bf4bc5597ef93de62ad7286d40c4dc14414da5902fe5e91d7c8a4c5074a6162fd0e26e0a651ee698f75597e3dcd32fcdac11363bc4f975123e477aac5196282a6ccac91ee5f9922270329af7738f744c83bae0ac51ce898e79387baacbf7c86990b55c9dca2fcab1571377ab61a3ac8aa1a89be501089ab48992797a2683031f2808ef40e2286bdc81851c9e0244c4bd56897c844497c0d56892e44752f81a56ad7bb4c47606435117b91d11eaac9e021eead15a2067ba247155c9df2bf1033de1a2fcf780b9c95a7e40d5d1b63a8986d2e444c343dd2f40d36c575c157a91))
(br 48
(k 9 17 0x166a51074f890bd4414f741e4241507a0ae5521ea74aa4ef3e522222ef3e54a2c4a91de2adf2a526cb47b9019a852c056612e4fae44f9029123e47966b10e734c7aa5818b1156a577832ac4b972c7451873ced054f9054b96219282966712e552528729f274a0c648a93e60a8f488b120282a0482d7440d075cb963a1c4478e989838a3d5ea91f2a51d27aac45990554882a7e4272ae65a5d103206eb608838e781a7d721729f15e41d035ca5d6212e47abc7b95669bac414f74b92169bd47b8974fae5523950311177a06c51117b8f93dd5608923df281cbc4fdf313222f73a5a65043de569fa068f82aa440dd2b14888fc0cf93bcb11035587aa3da72f07c8cb81a3da63e557131723d51ef7529b42e5463dc49b4d055485cb4c699d6ab080c15729f4488293ed3075c165a23f05699eeab0f734ce780881a7f4347e0ab91cec5206454c5519434c41c5ef1f55afd22bd15e25dd6324598935e9cad312eef8385e869bad3e2fc4baaddf117b889ca5211d7413948997e277557b87bb9c276f747b4d4a0f2c975c46063bc599df0b16612136d05a650593037a88f2bc48b945c94a1e55e9f13148af452ace02ad)
(br 72
(k 9 14 0x1ea445eea91153de02bd1117b891bdc2fd3a56c9e02e520213f3b25eab2d647696395554b6764fafc27f3b4bd524fb4c5e92b4ed3ee77bc3458a663d69611262c2cab518e711347aad5e48c91a26bf22686aadee1ef233244450d449154450d56aadd6ef0873dd5a275920ca44cf74bcb28f0eb5ea25a62b436a3c13d121e51f2f13f89a1a44d1ef70454f2ad13a968f289759eeef13f89a4e49d137bc7d5613952def1329685957275fbe494a3a3e65e23a9726f1521a4e8dac19d91f55474cde16274ad6591d41c2fe4f0b26e0da8f9385f91f1d9fcec448a52b4fe4f89d96cbb47cbda625f1d2744ec7c93c34c56484369b2717794c75130da1663a568b10b136ab61b3b2262fd3e51af5cf030977b82e8899d67aa3cdb3f5493323e89cfc2263a5c8ab2e67e95bdc699565c93f62bad7a44c89ccc2c63af713f54889315eeeb86847badf24bc7cc7cb59ce275ea23cc53d4b99da273f08f4ebae0705)
(k 9 14 0x892c4a310669aa4ad0ab778c9156ad7ca7449e02729de15669af4e53bdee2244bac4ad15a44a76071d1de818da28c42e5a975881630b969344b95623da623f21829b552206c92ec23da6a910b93a5d5a40c8720640d0e2cc4791959c0e76bf09f216b325e9fc0e7625f0343b4c3dd2789aac9f869cbd1f8188f225ef054ebd41f277aac0daef55b04bd448325264bacc559a68921a2e8da8f548c912f559a68f1039e8819e642445ee21cf71119d90b559e5de9756882cfc4b9a6649fc3159269889558c9166d33fcbc1f327648f741d054b905192a9192f9216e569a3c95911568ad7289744d11558c564bbd3aeb11e1ea6d25c4147baad065da3d5207c93e7182b14405a68f4e9110f323202d307980b9d5aaf20640e5e7b85d44883b94758ab2fdeebd0ad7397f030f755aa526296811cb1d0b38090341dca5d1ee2fe06206f7729b472a06ad4b8af12f0717e4fdcf031ce1746d4b97ef74fae4778f940c628b156bbd2e04fcbdd3033e5a6405030ef808811e4b10f301306073b73875a02ef0bb0973cab62220d8280be556a5)))))
(br 62
(br 153
(br 130
(k 9 15 0x2aa80be448d42e52f48ca02868914057a27f1f1414651550c1dcb3b0b3809ce2ccbd434e58f820c973d97665dac65cbce78189f3148197a72cf44887b5087b58c34224974f8895ec05ef1d13e4ac9f7b850b94f99784bb1427ce659a744f966b12f881cf5190b10e5a8a861af71664353e4844ed45cb07388e54ad0320e9f658b33966eeb12372840c0ce59e91f4445551b21242bd23a8893790c0d8a47cbd0eb47d2350b95d22423949f246a27113e5ea068317a4d819c734fd454227d635b8682ed124ba2210aa190842a861a9f1a648d1550b94234d320d3e5191522536bd80bfc9c87906d4d9473f1ce9f9d69d8189ea4418e029d048cbc80abcc6a17c85d81bc9f1b28280cfd222455e9b1f29fa8d7b1307b5189fc7d2e07b9fa8d7a4847392b8fa8c8fa5d660cb839d62cd0a5654148a842831f206ff8a90347d66a37292b1caeb1ce9f91f72a067b0d639cff3d8834f5192431f9da8c9199675abc3d91f8191f9f857d2c6f2771f90a5d3eb9)
(br 94
(k 7 12 0x5db4c830ff405a62063de02e7222106ff3de1a3de02d3088bdcf6bf48ab45da320f2ff0af909ef017382364220cf2ff202f7699033dcff5fa7c3dcff6989f967017389dc0cf713b8abfd7ea3176405ee749373bc4565f012790314689bbc89c06329b)
(br 124
(k 8 12 0x8ad4c899594f5fe1d693c553da998c8da2a47e7a18e275f22a4c6b224e7fc567b4d2272927a98a1a4f6022032f202f724e40515579017f91175cf4a2484f794c8c75aa64353d7f889d14406235d0eb88a273d09f7b8f74bc36be13d42a849b113a2a7a9d111758817fa5d0e2631b1ef0d1d67fa0321a6b249391352dfe4365e44d010ff9cc34455d67fa273d27a808a18689d106a18998ebe3accb1fe7b12f5093d4053a632cd0e21b273ac909018abfe9ad3)
(br 114
(k 8 15 0xaf838bf939d7531197e8bf81c74698eb8c8bf34cc72f14627ca3699921ed7e26ceb09d90b2497a42a5b4c5093abf31bfc5f857c1ceba988cbf4f711f3be33038e8a32eceb324bf065a84b983b4e5e3acc12fc5093ac92025c8a5274c6d37fa1c8aa1a8c88cbf50d24f019185fcc50117f033ac64bde221d6a10af28cbb8cbf46599221cbf28e33030a12757e2849d64bde3a1074b10e39bacbb1ee7488aa857e7b2965d8d33da8c8a9011e4e991911435929b7fd7c508ef4189b29413d5a13d364fa343f5013fcef3587798c9f3c9d23f5017ba864621b0310d5093ef720686bbc2861aff6483c9471f4044f62a0f6a186a02ff69888bdc51c0c3061a27ca38abfd7f3b10d465fa2e4c914a51c6606172bf325ef29)
(k 9 14 0x232fd3dc5fbfc8cac4c91ee2be46978af28dfea11192331d8f931474b973a027b8988e780c75117f8f727a4dc3cb4c41a6ea111ac52e62aff064bdce78e8e79d8e74ec73d3434e9b557fc06424c5010d33263af73ac8097e1c5010f6a10be41ac5a60e280aec5db4d92ff86a7c868232d35297c95a3b371464b93e95ae5fa32490c1c27e42e780acc485fe0da31bfc86cec93a2625c9d8eb2d7e314196918ea261ee60ce5ff0d23a16660a6e5f01648c12748f27cbf1277ea1b2911e5f8b93063f1d8c8ff1014653f3b23a7f93d22a90c05199d96c93a3a4fd722433d3a5fe899ec5293e3a53d243377faedcf030af738bf46489b9e063142b6433d23a27ee3317f8aa8899bc4f94659a0b1494ae4aa89cd5502a10589431d3fd7e476462fcb122a8da8dcf311234a6621cc36902972be7628451a0451ac63a28c518b2274e71d89c65fa097919ceb9051a04e628cf7aec747b93b3fd2fb88b93fe428525e1ef23ae8ff0e71d4087fb251911b2390a6c476324bc4ec84a37384da7592598091316224582ff1d628d2f2c63b191227588d2855e2b4c14bc8c1cd36305314a5221371d182ff4bb261aef)))))
(br 160
(br 129
(k 9 15 0xb944c95a4289ba423a90bfcef89bd47397e44ce777911485fe172ff2fe3b3d11320cb97f841a8c959ca9777c647a97a23690a3ae72fd72232c11d65f8c173ae5461a72117e1d71341e8a34e7b1127a2fdeb1d568830bb28851c6676e70793189f23e7623a8cbfc3f5772f43b4d4a3fc7fc451b484648f76993d738f51ee9f97d7f1d1fe24e4e8d8a53d67675cdc648e9465057384798da61827c92d7f1307cc4d1d699134744f4a38ecedcf011924fca541da65fb2d3a5927a4067e4f5011019fb9c4f522ef9593d3a452c645dcdc4be362957701938959de93c743bd424bd83217a89797c83b2c4865f37050a8e32ef7582eda6a512918c739a6bd48ab44fcfe51a8428e36415d6414f69d899bc34c3aedb055c8e73f475c167a24e95c45d2414276c15fc7459983217a8931fe9f05fc4c8349b04bb0b97f9de41a8c7f8ff3ae6e2fe269d8cac43e6260f251cbe2a226f99493d3d6423d489a5f016487fa5f3d09113a319be5f131fe3fe7a7acde0a28c89ab428d42589213ccf4e924e28e3b0173889c9c93a3c9f1138ea0b3f0794793e28e7ee722632490ce49f9bbfc484e55087ea7e73ce5625e8908f33b4b872ca4ff60bbe329b1131669ea9a36bd6524f40c6a19ec4cf57c87abe4284d32769a60c645098215abb6993d72c55fe028546ef8c8b5a8cd3182bf5cb9436897778d389bd63a32c2ee6ef513a8abfc9fc4c8a9664fc9f2cc8e9fee54bae60b1f)
(br 124
(k 8 13 0x1fc2b52641abc7588357af4569134eb2493a362749497aa389afc2031b4e83ca944ad1b27b13afa74c64852713b1346d0e405135eb4c3148da76270523662850c6e0244439c6e627a915415d646c8dcdc285158dc064e122ad1a6a528c48a025f9922bb2f82a7443a0a28cee27e2b6be7f2be2b65eaf31a86266f1278a86328c56bae2620327456361ee89d14c118257af64612f89bac8081cebe6389c9ca6c6d9244c6293980c6c4063646c8aa733f89cbe0a9b236939278394b49cf77f893cf62625c50abcc5127579cb3d8a91b3d60b1f)
(br 114
(k 8 12 0x245933122a0b237bae324864610e7bcc51912e69abae9888af25c2867aeb0488ef50b2662f717218c8724e9fced42e98ec1c5f94a26cbf6091b1ef1d508a513b3c90e97c1c508a32969752bbe32fd08da865e1eefd5744daf47b8779e4e91de9fbdd373b91c0423f3b838e923e4dc8332e0e7ba863a464bd0319be6e4bc37c1d96a17584fcbc8e9d6f712246ceb5088d9bd3e4852f071074fcb35093e4892f1f5cc1422b31419de1a715475720ad6989d28cc15fc44749731d2c921147151d69dc9c90b25234d8ae9d234d5b11172748f73194b43c74508ef56897296a334d73158f90123ea12968aa428fae60aff)
(k 9 14 0x25c5f2e6322e48d2849782bfc28437ae5d6166031b23644451976a5c64a592e9fc15fefd1fa2bb1d8085c8de5884bae6971d145419731f82bdc314b97b8f712e7bae4f50b97bbae0a0bb74abc7bae4285965cbae0e3d515464839d68a98cad9729e88332c83a3eb974d343d6322b48cb14b98acec65962508592758a25c8fc6573057fc8427d722e49e8b983bae0a7a90723b1b2372b7e90749c978a34167f1b80acc57976222ad7580af1cd731b4f94615e225773f4db9c9e96d5c8bb246261369127e0eeb8285f9a71118a28c75a7d73057b882cfc8e94657936f70a326dcf2724e4151328e7e22651cfd371580af426e2a3f4e619311404fd2f488b05ee4a464c45151eac17588dc051520252d1b103137e91522a20e733f3ac304ea4f9074b7fc647e9ea12c9497a7b8984ad834b7fafc26c8ad2dfe47636e7518812ba592028aaf43d4b24dc844e5625e91522b4b46c6441d1f4547e9ea80c8eba474fd2031540891bd642a12022c5fa2265697a9b8ab9d5e1eeeb08ca42ff9b9219d888a02f791a6c1d47ecad2188a2a41cff8cd2c52dfe7bc7d2eef))))
(br 130
(k 8 13 0x25c90a729793c28c9790858a8e732b0a325eb73f13a23e9d09197abd02f913f1ff014e897abc75a8c959cc4853995a7e9720e918839ee978e895a5dfe515514e5217593d4204f83939485d6a112175a8c9fa568f9294844850ba2cac9e975cb94a583ae96934889f9454bc6f27a444bd020de4f48abd360d31bcc595bac484c2759018acfd46bd09dabcf513b57db43e55ecb1ca276a31ee7eb98f848696af8387b10d172e51732135d2c8a91518b219da56a321a32e42d37f9011f21bc9b80abc4550772ae486a7e2a32f7cbd6363d4a89ca7c8f590c8c95a462e50d90bfc436522e6430775a7c4fdce7a8f51f24f5ca90a8425e523966f077591b34d3f3949f89734e42e70939092183bad72b3)
(br 94
(k 7 10 0x4d9cc13e0277c6c5698aeb1217fa02bb1f28085dc06422ecf2af10d3e636245ee45489c34f714b8abfd46bf1278689f28c51bbe2a136af136bb22aa380851c341963b017bb9c7f84855a9e828a8c28a7e62ff8a8f7242518eb4fbfe1a1fe9f7c9072444891a37ab48ea2aa327e02d3)
(br 114
(k 8 11 0x7cc6c7c9ff2109fa8dfe7cc547e8a37fc743990648450ba4ea1e4e90a18694b3acbb7fc86761d70d3e45cbf4e994c8c475272625cc6dfa7c9294351d24e9dc45ee47d2b48c8acecf725645676a37fafc2171548450c75d223691cc4a88a198c75fa41c83c8e024053112785a36877c89dcc51f2029c850cec8798c551d14243850c353d9dc85fed31fe3fe3a3dc3de223e67a3dc878ec1c88a3aff9884dbfc489ee4fc279ff4b4bbbe1ac9)
(k 9 15 0x89afc51b4ce727e6997eb1136c903ae56d3b8ab644d011465e578579fe7ba0c3dd370127e95d6d2ea11152531b098c6d7f117e8649a71b808172e774c1c1a715534a219c2848d4bcfc9d34ceaff192699077393b1768d8ff69d364701908971d6792c457a3675a84bf1762ee7e57b9c236f5978909d42862a286433b7fb4c2ec9db4dfe8db261a9f0c934e721d7232fcd324ec99e88d9ee90b24d32fe9a25cd313d4e92ec943921089bdc1ee272756afc98b4c4350e46d0d4869ac9368192739797f1b22a86bac8d9926997f4d2465fca53ef910d6999223b5b23a95cdc918a37392b69ae5fa1a691c345f931475a70b7a84dd425f8c11e5932717e64c6cd312f69a6eeb7cacc8d91b8e92f0eb9794680dc529204f98a91512f1d9083ca434b13613e6b2568345696af121509293c894a84ce2355f1b1f28a897888a13061aeb918455fe85d2c95a164a494c2e96a30b25893a1ed0a1ea7ca1b5f0c186cec305ea4363b233985925e94bd50d1eb0b51c6c26294d7d3b8d860c44f94a626f75f843696ff129489013d50a484f94351d21b1314248982f539c6c4892e435ea444f94a626f7216899137a9312521e4f7afcf622eb6484a4f28ad2c436972122a909154362613faac8616a309b808a18692b7e89b8aabdceef))))))
(br 153
(br 48
(br 92
(k 8 12 0x1de748d34652372c1c4b9418aa321431939e3b0312e728528699ed42e58e92113e51afc5e9cad315221dca4fa862aff0a93954210ab32c2a194869af448e3627cbd8ed544892e54cb4599de54923475caa1988ef0dab320494906a912e398779ce7694a7c5093ee58cbf41cea311d43a841acc69777848cfd42a842b4ab91a45ca2ac9792f42a84699cea31de42a5d662473d3dd2f5344492263123464ba56cec569d53e02f9675542a8c28e3a4c57e48d1d6985955a457b0107fc752e27efd27e25e565d54840cf675a143d9fa4f4ba91728d323e83106af246a1a3eab2021ec859fa8d7a1d42248f9eceb9591947e06245ca316425d05f9ed2244af53f05)
(k 9 16 0x5ebfc548ff5ec44599de12b7bb9cab548ab5ebf441da647cef3fd4648cd3294ab7b81775f7eaae26f911d819de3bd5e2a44facc4fca9306062a49f83a3c81a0a89759033bcb32062769f2edfa8952c6439d2f7789ec844fe7aa923aef7f827dfe39e3b3d8183ad3b8c8af91c1c10f198ec0c4b426cf62a183318ebfdca242af196eb1133fc95a7eeb46aa44f5fe41d5e10a4d235d6e5828ff1d6485fe2a6268d14d0ff43cb60e89cc441d5e1c5379383964f15758830638ad6c3590618d0f377f8830f69121c21d0a324ba6389cf5f21067796c778837c8ef3e5fe72898a32ef3963a871317789ebfd13549ca1deff27a25e87aac4df29122627d9625c72c65dea57ea84729660ff41d5e48b95421cb1127e2848d72c1c899d7030a2b952b8f93f899034ac4651f3f75c1450a2239496a9a9ecae0aff5497ae90da3dc7ba94af15e4869a4c6767e8bf32452cb46497f3b8891f445034860aff4f883baca55988ec0c1215098e3a5353eff0ff4b9225285950bf5de1fa890c927e7a21dfaa10877f8ab759232ad0557a3491956a57c8eb2bc57a7c3fd1aa31ce5f88382a457ac5048af4e515e75a7e223a47488f75c847597a34dcb11839110e788a948e8e588a46061525e88d72c844c50623c484f27375863106e52f472a425ea7cd61533d44d213dc5440d2b11b3d4c473ba552728732947523e9ea633b4f8835ec45fead0b36097a0f777c7542146bd1ca7789f39a8427d2e5dab5fe02cbbc65a7d1aa117a1ee832353ead578ef11af922a7eb9418dcaad0ab2c8bf2ad124c55abd4884f9de72c644753e40b9c9194d739568913e2adcaad06b0e67b965de1ac35bdd3e4647bc8dcaa11ce4bd5651acd4b01))
(br 117
(k 7 12 0x13f111d2394d33262a0a543b96322cc90a7cbd948e588c1c62915475424ddd24763303089d7d1e2429f4460e25c4fb4dee23b1912e305432377c3444d3a5e849e7b1527b135085584ecf5931317664c558a3bc27da6f786be45e93f72872dad664f8afa7f3d4ac27d7a588e55095f0c64f9c5230d7b850b945cacc9f062a457a57e071310a5d848b1472a86064f88559cf45988ea84b972c665f05)
(br 92
(k 8 12 0x25c72ba4246bd88bdc47ce73de5624497136631314663a870b26291d53d422148d23a8798ca5de2ad2b27c4ba522851934d0e55c75660a142c6c43887408a142c65ca1664491b1120425f6d8f88d4b66247523aa98a915ebf47ba6a1d6420e7233dc8e9cea324697778bf2ac4f9364c69a55c8dca28c1346b50946850ab42a5d66234a30b351a144aca65592f2acb2915ec048f9ce7b85d236422148fa8c8fa5d6627c2cd02a31418f8f762a457a26ca109b57946810b350a1491839d160e8aa45cb05)
(br 137
(k 7 13 0x31cbd0509d4d9053d89b15a7b9059fa4473a943d956415369d36c0c0aaa127491828274a555b1424556ad368af20a55c7c2460a69cbc41869a0a9ea7602569921929b2ad235f31be429473a4496358f64bd191f2c94d8c528546ef06b4e9465588d2b55e2bc9d15eab051c74bb40a03054d8ab26c55a3c699054d97f0d0e63d93627ebb1f2d33dd56891ee3dd7e405a6405cead1ce2ed0382b1522bd)
(k 9 14 0xfd415011ee80cd446d075098af92324163e27c6593c659ce0ee515a3dd0762af42257a236fd3dc3ddde3a57a86c1e5215ee507ba6dde72bf477c34728f74d9213dd5f019185997a72c7d011cb070bf324ab72bde2210e51c6d1f15e2be421a75343c1c4452e649a64a4af2529b9190d44556f77ccc4599ca44448c35ee48c1568948936bd17e48d42e514ab37e8c94dc62a63110a172993070c16484f4f74bcc67148c35f21d3114349ba22142e58ca94242f94466e4450d648e91d3118ca6e0627a9d2b50d09d4d92240d4a8114a5d91948d3626c2850aa524556e515a57cab4e8ab52acc48cab4d869c347ba249b1ce8f156bf48af6032717a274b1284917285ea45ce262599caa1166176895e8a172c648288159888a631f5eb15fa2f427c4dacc599125faf65f1b809311ca5ec444ad8a2f4e59ec1426ca13189e5e891324a11c53e10ec9414bd09b82a7eb62848165c34294732bc9b4f87b2aa4db04489564da257b017b87ba0a52b144158b1f17e0f6b5bdd2f829cf3d19610665b24388bf054880f75f7ba5f054dc343f53632d0e17c71939cf1913daf97e2fdee32c43b265e17a9173c0606232fd40c31c04315fa4f6063261a07328c7b5faf60291080a74c921a8aa863614a9125d968704f246732031540d426488cbf41d647011230d4ba6ddf1d)))))
(br 129
(k 9 15 0x2b4e94645095a2b4e92a919528fd48d24568ab509d2222ad285222b49ca84894dcdc9f9f2275662760e44507488e70b388aad4b0113a2755a4550709d3199655be5421faa11928d1d2bd17a56912bb0e9143012aa75361564488924e97a3d7b0120a2353d8a8318bafd2349ea75f2a12024bdf247e2aad488e711256b4c3fa847e95a4e8daab52c4c5894a13a60a6c89a95123bd13394778fd95a2693d253d0c644d56a522620a970eaa31e49a20e8fd25134ea6c839de23655d7e4e09d4d996e58fa1d42122ef5684dcfc558ab112bd48cac9f8ab52a0e59c9e031d08f8e91a5291d449191365893b057490520a526428acbc77c7542eb047cae3a4fe264fd2144c95897272919fc75de465219b949484569b44794290be42a74da4a031d9394b182ab1666088123a829b69a275f35f0da8e8897cd4c9f93f0dac1418ab77a276b8f8d31973f1961b49d55be44688d5093aeb25621c891f236a45563054b4dc7c5253a56c865ef5)
(br 119
(k 7 12 0x2e425ea18a8b92b4809f21cb2f7ea84e6911727a850c6c9891b44dfa7a8b94c6234b0fd899ea3d63b3948bdc2e62214255bd4f91565cc444bcf950c5522eb23e1d7119590122a759158ea84b98d87e887235f2a12e446922c50a175a7ef589a8c2e6223d6468fa0e3f50123b079f91f1014dc8dee41dd697)
(br 124
(k 8 14 0x20ea13148f88fa474b83831a1cbf09f18d42f711a569122523190efd50cbe37312364ac5fc6e6e17e7ba5ea114a48aa61925692291a86371509b64826b954227b4b56c1e924ad070c64397b1b80c9c2ae5e7ba2a8289bc6c9bc554262bac2f55652849da655a44c94e8a508f2ae4e9d12745522bd80855a248d27455a958a29427927a9a1d05122275d620c91579dc2e8af0f7328ba917e8c90afc9e7a914e98d422947346c29556bb2bc958c64dc8f0ab31c7e2a9156c4c52e3e2849cbac54d0e9489d2bcd33189d1226d55c9e26f5)
(k 9 15 0x15ea18dbf42632f8dc0447c44cc5218883a8a157cad1b80bdc14b8eba55e5c88cae5d707155579d66285d1d68d5c9ea284c52bc7bae4f508d5c9eeeb95c1412750c6dfa296b93d51b1495088122572eb8291b1a6a524e0c1a5c752e9b0d374ae425e3a6484fc147488a982939354213b0544c769220a4ba7d72eb8390749c938a526e7e14b27a4c6e02b314b579d622462abc9111241d1b48ae44fe26e91d227e916289f245722245ca7c9183bae0a2368726c3f97669c4c4085da6d13190af838bb28c48abe26c57e8889073ae0a48c55c4626c515b888ab89ba426c9127e220914dc1c44cae0ab97b9070af34e2a26c57947152ee7f13139899231724dcfe3af71132bc9b2e67e2fc5fcbe6226d671b15657891966e713a894d8a35c87f2369fcbc2c91eab48c9e02bd13f5797209a65a84b97581672f4de4ea17e857a4e25e961ce360972be0b1d65a840794bae441abe96e90a4a3c9b7484fd274de3a4d20a4f63acb5085092e48c1572eb8380c643d249b1d1498ebf4197078e9d705041a863a32e22e912310ea18e84d9231f46c97256eb82ae5ee49d23050c9d2248c1fc8797a854a27ca1245230bd2b5232f5cc6e02e5))))))))))))
(br 95
(br 127
(br 124
(br 147
(k 9 15 0x871ec3dc7c48a03151a63992e292734787325cf71707745c634789d438914550d27ab0c5da60fa489ec870e54398d2efb11e0eb2d3f4812164b49d9589d6489d8098c16cea3da552ec312624d221f43d91f171230911efb39810e6b849f66310931a4c36869424c63ed2a7b4bab439a6286a020a2a74e701478ef4341213498d263dab4b089d2970d61c052eb50b53d92b3ec4a831ab4d23e9ed2e14977884d0cc73b0bd7ecac1ca84d0cc6fb39a9c4bc424b572a028f15a40682405862b6126ba58ad4046323c8fa034105b86ad486c26761dc8098c80ad5091394051ec3858849872d1fb411015a89915a6324e12282536964b2026b61a3e56af102504b5426968585ea4c817d93b14996c2431657172bea4bec4ee82525f7014787a98b37064c34a14097b4910d84862c35f618b2b3ee2e95256ef16a435328b8811dd17265f7013c84ca450b04aa66132b7ea8c244808e2995784cc05460fb439010f6714c9b4578872bc7d9a52e635684690e3d9b47da1a8110d4c8af1a51a21b2f4498d4e11e62a1b1718a4b63e5361b090ad43bed2abb)
(br 129
(k 7 11 0x4dd8a4dd419ec5456c449a84252ead88cac2b6aa0fad39e82ecad4ccd450b4dea25c4bcfb550a33ecdd8b2105da1d1a20ccb504fa4dc42d5a8332c7ea1662a8c4b8f52b50ebb4c831ab56a2173784c7c8f851cec8b32e6f17)
(br 123
(k 8 12 0x1514e4469fb2d1012551e65d2c56831a9e771113d263099da57210fd554c99898a2655b2312b4867a2d6629a895d149ac84e618b2116a4e95a4ccc6ba133350631dc8b4c8d35acc6961314c8619d49950bf445b4e7313071304d61cc8328c4b16a63122424e69f9d87ec26561cc91122ad11ab5106899094aa8cf61321cd1aaf28d971f2624c45089da8cadae9cc4587d244f6974683ea5d8a276509cc4893e80a5c4590d1f54627c4fa447d50ce5a717)
(k 9 14 0x10d10b9689930dfb1f48440586488fb150ef988859de83868909ce02b510b29911212c53bc31c2ee21f68498cd2217090c6fb4aab48a90924284d75152b8fb4b89bc551325b177793b13f15424fb6285a8e7211230b31484932fd16a2b4c584cdc3e94d1d4bd2a89f778bd1223ea65fa4552113309629dc95901498ad254911fa7d4fa5e96a3050ce495c34286731f7e83f6570d968c52ab0b9093547c3f4c5a0cbc28597378a84c96a4c50d84cec8a84bc45159b8fd898971333521afd91a2c7ea1221c4596a8d246569de998ab2eae08d3be1a2d4c385cb49a85eb0d8a778c512ead0efa390656cc4264bd3b90e4bc061721022d1b012b66a4361644c50cddde62c548591f4a895a361a0c638cd50b5692b13731ab58b09a5abc29c7d916875692315b154253210ead1f684a541562a84a64c623e37c5c809eb2126286c245a869539154269a212af4c89525e6322c5162a84a64c143cd456a7a7aa624c622222ad07156cc6122b6ad4062b5f46821e1a9512a4bd2b52d2386a65fa265171f68b93315132fd08fa2443a353e434fd4ac258abb21a2bcc5978a10a14588b2725da6662fd8983a97a42d32fd21b2d13e4cc26460a197a1c9718a05545a1c7d50cde2a13ec525427d16bd0fa3d50145a743e93e5d87d1d4bb12338ad70157a64274bd80ad4235323ea86422024c862c852d4f8909f5475d0e55094650d3b4fc544589927d6a434912267d5183e9227b07b39a7c22ec28750ce44b5f64852d50a5c224954faee2ed3))))
(br 96
(br 114
(k 8 13 0x5da9c49a8421a95578b91f42ed0e2870d64a2486a554e4743d99243c35420a1a054eb92866a632420a153c769208bc3d33a1c7662809c425e5a3e87d888b9284989f62a808af25ca318c8714e4392f3b1467b29a4ce2e52cc64bd3343a2e1aef07d868484fb311167da2f010892569a2d47d9da2f0d5193113145c045d88745c355e45c8b1167da2f0122e3e8a37d8911f5171505798e6628e2e28df621d1745c35428d1422e4a11465790f0d37850cc43be63413e88ea848eae488a2625e1f3129a4c50f0d458a59419593349cf66314b4590d5da1d4efd)
(br 119
(k 8 12 0x5886750c0c4356216c6b24e7b50b4c95850a2280a1b3b3da9c438abc04c931880923172647d1227eac44ae4e436021f592a73da5c9d88d9589724448e1a9935abc26496a727524491c05a6265354dc508f5435332f1197ecae064c421e268bbd450c044888d80c541a6021f43190ea72c59221d230d9994355c2360263266870e7ab8fd5e8b1168b895d3495c5d0242c45a2e4b11a6f3a939243013f480c550d4c9172725ae2f5749c7ea022461a0fae78acccf6a3)
(k 9 13 0x2334d06312257b165b110931eeba969320fb3da863ea9caea5aaf31c248c919444ea514889f45395f092e4c64cbf418c29cc73b1a6874e85da57090af47c0469bd6ba1cca72762ed0f099688f43cbb0735dc7c11b09478732e54301a687aa029d0b998a030b12e404ead313a8c89d286162849d6989d46a1c274578d28d47602176d37aa641f662247098c8579726d21669a749893350a36034d45c844b8d35198a23a5da9c96a3a9711d3ea8e320913da5ca37a8f70ea48a5c4b5ea58831bdc1ecc727539cc28602d318a4247d46a8c3ec7d53888a327d23546bb4a8bb157809eb0f12b87976a19c429d7614e4e9b51d87c6432501999354561e5da34a491d2ee628c87da8ca180b4d171703289aa304d84932afa484cabca393534dee8ba8e261ecfb4ac95aec5787b4b9465dc643992b578c94b864a257663538d312f0f12f2d11769ce4518af18aa34c96a53d2c5185798d6a25ca38b89cc4d014c84cbf450893c75124c98d4f2b146324b105548a8e9211a14522a11a6a38090f0a3a68c72753becee2c4aba8c269a622e915188722e915095f491571dd321f4af2850e34e2f131428584890ea169821ccaaf2851b011263d90e224c61126321dfaa74589915f0b1328799228d76324af84a342be121467b21d22c50f64990e404915185dc5c8758b4c325ea4e4fa4ed4b2774d50c879925dbd47d5394b2565dd7445977332769593b53577095798d2b0d08e8754bc650d5a87e89c9267d8ec642ee421fb418c87d1dc97a868b8ebd44ac35621ac4ccac7e89986a544990d45d1a4c8468fb153f50d0932e93b1d43a2d423d423a7d2e464a3af543502550ea2550d4cbf4958994ab148690d45812d767d4aa354703)))
(br 138
(br 129
(k 8 13 0x5d916970408e2b58c869aec699df211de91868cd2f53d0fafd116ef03e99d76245971f097359960e28711d65c5d17435c81c67a4bc88a42679b90948aed8a9f0bd3c87d2e52e435192e51646486a34c5848b972a8c22e2e2ec8b998a6cde12264e522c77ce5094888b1a645a5c4d67b0f23e7787d6998b3790826a79236c22458b371a657cafa35173d8888924c3ca1c990b29a9ca424b9246922868b9ea3432d3e27c939b9434bb4c52cfaa1996efa0ab4398ce21da65254172869cf50d0cd2e66b4121b2146450d0e5c90b48d25161cc670cb4393e7910ed33944ca1a4ce928ca2d12132699ca396766b42c439723ea2d2ea1)
(br 114
(k 8 13 0x86a3415e51a34459a653a266222c47b4c45a9c48abc48a8e02bd102498ef488912bc52cc69725e18e8652dde8b10293aed4e0fa9717a26271a1829d2dde8b2ed3e25ed351ae4458935792e12e791710f35b4bd1624c871ec43bed2e719a845ce65d89731a1c1c52e7b0c693938ad86321e968b7781c438ae47d4b9ec1e4fa9f24da63ed3b12e8f29a446767b2b2a095352d3b88891a694c34c973d8d325df621c7b18d761f73510f334dd3145d6c4ccd618d764dc8745cbd1aad05125c778973196e9614e8bcd48d0e6498af25cc7270fa8bb4e760c72722e3eb4c4b9a75b3d8214c62a85556cd44ce5eef0fa8b83d9347d43b4c3da35160b926845a1d5b35043972634bc9c22eb68d12e1eca60aa4d438fa5cb4df6a1)
(br 94
(k 8 12 0x3eca72160ce9f29df70f0b94054321afd4f8a1a7c6711b015383ca5b350b99aa868d569311722e66a7ea329f12f9aab47e92f8ca86a787a2c56888a6221e02fb22e43a2d3ed308f24480a6449cc53bd224c9ae962d41ae0299286a79d83bb0e163f4a4d0c8087956cd5190b911a3cab66aa1a334b26e73c2d16af0fb48869c847791a69cc5193e89127d2f4657247442e3a45cfbb1a458a1a6511f44de4298a3422e6e889e4314ef3791a91569273bd1934e02a3)
(br 119
(k 8 12 0x43a84a70f213e79a5a16971324b456922793783ca653e2649649c3ba6496c5d96132e785a8c0ea4cb9c48d3e43a5e9626e8ba7ce70b928672284b98092f5683ead44fae4484faad2728e95a25c8980a86b66322e73853ae4ad1cea1ad9ee668b1322e6022853e5681f66ead12e43a8424e871f5420fa97569eeb628c4392e8ba58b522ead10e21c9f8ba849965b4ca183bcdeae285012442590131a3448a868715a18d2380a6696264b58594d21c49d37439013ba6596af)
(k 9 16 0xa14045688b34d422860225e9bd2c5698a1167350ccee263101464c5519012e4c55d9a73b0fb4b8fb6982ec7480ccd161168d5c899a2d5a1f69734cbb62a1c1e466a843898b6318b094b8532033326280c3d1651846c04c55d8c569a645097223479568ad4f6c625ca31725aaee3225ca309b9f532bb628b5132c5284ad0f64dd762b4a1659f5a60ca2691a992e4534873891a4051316352d7bbccdd314cab421c9918e7a6689721c4ccdd5a4050f46a845c84050f43a347d50891a6e9756b4c52d0f98c2c3347d5a8a6902a09f57220aa6a347d335431945c8439880c252e25ca75d946284a36981ecf29728c15a4b5425c9ecfb4b9462b6b95dcd47d8f63ed461ec7d12d38a4576c50a12b4c5404f6525017d8891f43db15761f4ad28596d34f898c3c4f666516ae284ad2e61e2870f28b5731cd44cd5722298c3eb62ee8a8d07d5a97207bb1a865309e1b9434bd155a266a194c809f665d1542d345c5c4052d4252e43c43b4c3399280a5d4224493909265ce8b954d35189129280a648597697578939ecb1a7699a864b86333946fb11a264c6bb53841a0297048932cb87897a5a9c3ee1e202fb4b9a6a108ba84c92a891629a6a31228599611acb2730b4cabcee1fa85d2c698a17eccc69a161fb0fa989318c751ce9921e9618c7ea1e6610248a9e86530af3b9ce10263538ad2850e1dc8739d332f053a056a43cc950c65160f233beccb10962a96405f6971fa2458aa312f46891266a17e8b5286328b1327ea32264892049162aec4b83d996a18b880996a143b4d3f0d)))))
(br 145
(br 75
(k 9 16 0x232464808694ca0a8ca2e4226a628a6cc4c75b46493a6a34a33018b91986880cd4318bb8bcc434cbe498fb31d6c3e9d2524e211a698c70956d15ca404ad3943ed174a8ad2d5cabb2624c5094d6024d456b4e4215b8b86984cc44a8d301262fd728958690d486328b1fd5c318e57d8ef0b1a2b9484a329f3590d186c91024152661b942f8a12c471a290545e329f21a5a90d56917435921848111d172fd989c4a1728fd17430fd34dca2ed2a778e510d2684c8d24d9aa168c9fa8b618fb2326b212828fd42505a2a328b07d4ca0a9b9054345ac66aebb4f893aecfb15b55d161cb277d9cc4c8955dabc2ecfb22d1a2ec8b3ed02b90e55d8e914f0d45893b95f6693199c2c5de7287bd2d3e4cc90a6a7ebdc992870545c4ca0a930d33bd19909ca424999a8cd2e62e4850d27a98a1b6f21a82ddcb5cdeb26345880a1a72c9df621a77a66165317256942ab9324660a26a405a6ad2ec2e5193150648976818b8629faf7173351726998a8cc845c8e2629a655e33174f94930c4f9cc9114e6924f198688687980c5c8bb4c4ca2f277790f49d4316a45c5aa134d569a42c5d21f54256d141c56a58890cf436d351d13d909f4fd5c88bc84319458b8712469b09569214151d3f5435b7291924f0d42455d278695784cec2447d9c55a404811c54e22ce534d434d101a6a427a8a1142cd1a450ae4c619aa12b4f25dc5c5898648972284a7acc152a7b)
(br 87
(k 7 12 0x8ca048d0fd3ba6420d3a48b9420d3a4893220e162449935af411982a84236025d95a9990851542f7728fd46485a322666b015ea2c3b9060f739e574b4989d0cd42656953988124429a5e93264d6264ef0ee41a559614e95265761dc425014347e4348124e9a4360a26b015ea9c4a880af4a6f709926abd8088c9fb2f1335786b9d166d)
(k 9 17 0xc32d5093ec729de7b0da45cbd7d8ef3da9c4d4fd4f9275388b94f2b13e0c6a74a9ece70f0a72869a98a4a943314a29f39943286a720c93958930316421cce29d29291a2a7cd63944c8e229dfa62a7c27885218389fa62a7c7ea9ce6953dbdc3968224eef4c8e52b612434e55a84e4cf57202f70611f4b52645a9deae485ee0ef6b8b9ec484fa488918bb2d3ed322e86882a1b55142e50ce216af01a884357aa717ae745e6a39cb5c5dde2f45cbbce5435fa213010f6e527228499426020fc7b7284255a80a7321202bd09580b94569422c52b0d33d5c90a727282b53e50d34991fabd33cdc10b0123339abc5da624298a1ad321afd4d42c4da264f627305162bd1d45ea1a99ab9dc1a4e64287acc442a36b61c48d21ad34ac5c4151d436860c2630c71712f80af66a41498af5faa7878a4c1495c24748e984887a3a9945dea2860217aa71d2b519aa131cd474856cd5ea4c49e84d29e9b5115b25469a6aaf358092b2024cc84988abcd6031784901203512a34382a3456a0a485ea1436b52c2e4739097b5b1a49580b4c142959597a2c4a172bf5ee8b0d38b8434ce73a2e8b4c873a2c869ecb14a88cc9c49d098cc345ca323f5193d897c3c4860a6746a2c338cd4247d1030d3da554e41434d2b0d464396ae484fd4cc3eb4ccf371fa9a8fd25f3587890c64a6933353f47ea6b3333a9c4d44b5094ac36de095a6cd4fd2431933aaee71961ea86cd4d331519abc5d3ebb)))
(br 152
(br 94
(k 8 14 0x15aaf1162e6170f24e2b5a6e50b5728ef9989aa2d0b879a71d0b129e1e29d5f1909aa17214cd5e2d71d04c96a45dad57a5c85a69386987346d3447aae52c8b3ee5f3587c04264a7879a624e39cad0b5784fae516fd1f65385393a5b14e096dace29f0b59c50aa77d9ce1e0c74321afd0e6308a19cc569866a2aaaec2d193f5621f4b914e5acfd4f9c50b0f4588b11745ab49d0fa4453750d33459177da7da61f48545c22ed69dccc4851945e76465f7570fd95a17275197c3952f19d4e067539ca850e519d4eb51f62d8fb39a761e13e53bf44285398e6a4761610a9f0cea78c89f0ce978d2a77ec3d162029d22e1bd2d45ab44651745a7da689)
(br 114
(k 9 16 0x12748a9c21d4e2ed3eb91261de289f53eb510d3f5221c53e49ac455e6a43d17a68aac9dd2474fd3ea749a839976870c6939389f24da6ad0fb49853cacaa8c6fb8789327dee2b443a749f6984fae4b52747497238ac49aa8669ab51610a9f5d85c9f49d1925ca147ea4495a268ba768d5197c508875692f5387d9ac6310e429424e96c508875694e738784993f570c629dfb4316a8f7b89d24c8727da61a44f9444ce6e285ee5398c751574f87147c5d1652c3abf4d30e68d5188d28c18c8746ab49f5da24699174591d22286a3a89a1946222d3045d6ca6d2d2b4ee1221d3b88a36aa13e618eb0f0d645921a58ad87a34ef022a1d169d8fb8bb4ed608d5ab0d1e07158b4c3490e8d5d850a4c8d13e61944619d443d16877e8234e244a74234e221a6944ad47ea3a42ae41c6864f95749d0e144610af889c4176715a9a51aad15e5c90ea131a5c1428745c469faa722645dde29dfaa39985a94256a3450542fd7b8a14d44b8ad284a731d0c4b9624cd42fd878a72843f54256a444692647ad4af836c3c84d56b61425c98df697938b113b33a4e49c7dc7d2e25d138bab43ea4e4387da09f6215138ba84318b9a692144e76939138bad5a60613e91238ad45193eb92c488a129aa4e0fa9769ab5767b)
(br 119
(k 7 11 0x27689abc27dfa1332157895bf44ed0bb5947214bd2c89a7644e9644c80a724bcec4f9324bd2e4247445844ce54b4cc4dfad3116284a714ea33d84e9474d4f445946f58b87328c4b9ac428854384499cde31a2c2e4a12c51610ae7518a32c52e7b8e84b95e519ac2c5a67b0f63187b18cd28b86ccca08a7888c932e1a32c32d3a4b98e2f27)
(k 9 16 0x7b92e990489ee1e7b8fb698a74052ea10fd879ee4b89769ac445d8a3ed17508c54ca8c5892e1b532af0a324caa296f72bc5390652e02973192146893abe160c69369ad42d6ad8bb18e970fa68adcdc97d2caba5f0f44e6a26443933010fa2655b096984edc452e1e95d363208725ed60c24bd36b70f132439ce23d2f4b8585ad2c96c2c50bf443b4c52d438787b18e6651d4b8994c2bd3234d6214e63234d35a9a452dfa2647e9dc8711a7ea9e1f2f16a588b5c3ccb50c661a0da476bb0f02b4c74387cd42035d214979991118dee0aa63878b5c3d575da342c42c6d6a72849d87c6415acb4ccc655e2615a509ec992c48725ed62029925d76d38ba2c87a1212db8c468625b0962828c51a5e962e6660f5ef1d444504509734db8a5f0f7e8b9146971fa968dabb1417ea9b0f8c82e6971d23af729608d1b69b4b55e330914e5c9967d92f21319a5830ece63266570f9a85da1c3ea644ca769790139c52d09388fa50c3e9a5121e5d90f424c625f0f46cd48789dcd612c510e9d8bb4c89d16a6d236021f612d313b14b4ecfb4d84c6642292c5256fd196d3296a1899998c534e7653099285fa4cd0f52c2faed8a10f334eda77121e296a1c3cfd459a72f2569d851cad3b419964ad4352cbb53c661a18b2d1965cc640d6970c68b4687b28d8b331f63d85328695c6446a335b398530a68d4d429cb9a199656eaf1945c3c9d8399c4c54792b4ec3992e3161f5b31bdc65888a028c8a68b21e80bec7b07d9c90acbb58fb2a69da027b10acb31b4c369129a95b55e3243d0912244cb58a1ec6d26e659f48969aee2e9f))))
(br 75
(br 166
(k 9 16 0x3d4fb1f6e514162871244c52e47292aa17e846cd50b80cac3950b7e8569d30384c9c283333de0a3dcfd4d53e132a10992d577050635da170981830e92a8a8305425cb1f29e206928f80fa5caee8227ce5244bba8a345cb4c3dd0fa0a5ac58288fae44f9225d95b490f6b5ba6124ccef09150b4d0913a43d423a4fb46cd603170f7628911c41c6e2b9285fa3145db4c285a68b101699b47b9a63d4c54050a3a50184a062e224911c4a11b47a98a811022b52250d260626693d6d0b142fd405de0c30e2b58fae44eba43d885ad903958b5a5a85cb1d1f64061252d0f07ddde1e93a565634d271422d51e1b495206d70f07d20289212714f9014a90940aee2e49ca0bf5de212a3116438faa10e25081f5065dc2502b581c642128d15e858af77a6457b141a6a28ca127791a29cef3ead50234cc508bccd276295b4929c6998a9548893a66750e530d0a49d333a9347e8c6a726652e4eef0f630c67629a60cf3531a554234c46cd51d06946cae030d0c624d46314ef466d620672a4cc318c8698a5188147cec264c649cacb61467d18a77a642e61243484c05334b10d779ca314a12e44698466a6446c247d4fcecd6213191d23191e466d7172024066a699df331de5ac8f8ccad1620286ccc8f88692ac534cef99dac6291987845cf5019991993d6c18b058fa7a80a1a34e333b21e1f58a778e593833c9e332b3d9010fb0d1552aa8d80cd4748632561b270da5c9014355ad312a20446a7d721c4815ac644c8fa57b157615b5ac645aa1245ba45091e4e6ab0123e95a32a5c361721)
(br 180
(k 9 14 0x2771126f1d21287a771926a809fa50e0a109b5b14588e250bf63a2b49a8911f6e2c58887d52d0f8ccac828ad88909939334f42e5fa244409f58b2b8e8b92c484ad6330313340418a9995bf63a4d52d55501316222d632ef0b93f65a13b0d26356cae2215b52d4274cdc5c8fd509d32b8eb9450a3a244a128f0b969110a1699df1d998859f6770c6808637d84398d7652616810c6ef938b50ad88831ad4c54089942d228311a7e8a1a24a131a9c46a170195c342e5624696b11958cec72aecda12d69bec389723eaed0222cbb0d37d91653438464e2730f26b1199dd5c1c6336b1f62e4a19d88ca5a8d3bcd3b5976530425359d9acbb469a6a34f850ce246a2c8ca4efb618f723a9aa1b090dad3394204e5469de21b334f52d69dac435422b4a14388d25a93bbdea1b436a7c9eb94e2790e538a3c7291e464fa2461abb3d8991d29d0718c881868cd748cd28b0980ad488866c466a23ca4ba50d1123096138d0e12ad15a2af2d7d8abcd48d205d2234ad39686b91ca869013d50d2b71d4289f21a7aab4e59aa84c717)
(k 9 13 0xfd4143d93d10f3dd54fa0c6ad478e5099a12ad31cd5d22bc7e9f4c313e4ac258b112163950b808809d2e540e12213033bc84a0274b9623271ee8493713731bdd339a8a123c88b143898a82cf4859762ecfa142389734345bd60606399a2c99a4e7b778a093716c7ba1ae49ba5634ca098e7a1fa8ba4a8493927274a131ba5cb1d10911f6d3343dbf43da1e9f959de14273142872e4509f44e9630917149e3a18e6ab581c64629f64d5334597620c7d9ccbb1165d94d3e22c46b945323d861f75723c21667051ca9ea8b1109d93c6423c86205012850b1d24e474bb8185cc05111d303729ef351725694152456cd5d26291f0931862a0af727b0f111405093a68282ccc2b66a8ea12888758cc9cf71715a888f620ab90f6651163bcf6adab9554f42ec7b6991716c7b77bd442d9b193e834d0b29869a168733a2c3396c395723e8e55684d8e99a7b1723d53a3d55a10b6b8e899a2e8b24e676698d4228455616ad11772cf4398d22bc5a9cc69319554150b61c049e8a166c651e49d0b13d4d4e28593746472c9d0b31dc49aa321cb27505193dc5dd24745f1f44aabca10da2aa7b4fab58b21)))
(br 68
(k 9 13 0x14195c3c395431f0fd316564ccf7176e51a7038f8819768d34c4b576c58bc142ed036295150411703a4a85fa1434972893c5cbd142e574c7434d1d15a5ac9dca12ab911f2ed2b4924e49cd2e98b9374742b66f270bb7494156c7e070926a1d3330fb4e8bb46943358b8ef8ec043145da9ca314eb5408ad14656d249529d223942a9de28c539de73728ef699172f1df035093347446cad2f80c3420683408d306d5ca2c819f61f4b93362e2e612bb4f89593a4b256673242f53a45c4e99b2b3984297266cacce24cb698c8321b1d45c3c2e49595a2e2061abb53853c34a4bbc8ba1b0f16a4e8cf030b5398ef3eb4c4de068b508274cd4f89512a8d30d04459dea122f0110d08f25c5e4e27606434235771740e128151c642853514341899132263de2f35808818a134e731317662c5e0a13a394bba8a03271766288d3168a40c4e93ef72ee6b178485da346993545af4459355d9d2a711653a7422f27a28d313a731cabb2125ca2e6aad889550a19aba477c04569423a54f2711624ee98b8e972c3c3a4a13188f939fa27d8af7045c455a0e64ad1745d254227d8b0318a819ca2e4c54faee3a45c336569aa7cd326e66a7214f4d959374762f0f14209d2c9927317a6722ebb53c9c2121bc638baec8ba2d3e1f517126b513566a3a8b50c0e335b)
(k 9 15 0x48ab43391d72a844a9223954210aa7142e50c6950b54ae324adfa9f33833a547d96ae51caad09598d2aa71fa4392b53a7ce70f0714a9012550a2455a12790ba440c356af711f24f0d45c8ea3e93a6626693a730d465018ba15425689f11d2e542e515a50c356ad302b4a19c9362e2b44a96a56cadee14372cb44f5a68ca17212873514e568a72b4da4ccae1e4d52b14f0d1ca868a7285df1d0b91c56a2e54e5042891b01568611bd431721a80a6a435a62850d77c86668b1579994e4ac957b8ef2564e23e9da2f390c534cef338ef53a2f331014f67612a678ca3e4cc90e04779a7398bd5c4a90d40481255a62558af71de325021a70d4252b2726846a7685c8493c34ef7391f4cc539ef2b1de4ac9dfaa3119173175187d11946c354e16a4850d46a9c2b7358ba56ad4585ca9cad7290123f0943418b2199a4e95a2ea3202408e286a9d2a254969c48f8b995bf4485178096a4ab4c8ea1a9084ac152d8bb14538a7408e220572204714ac653ebb))))))))
(br 97
(br 123
(br 124
(k 8 11 0x13d0fb310d698c0429e370d0cb4b88bb254e1cc8b1ca64a9c2448fa5ac982a84e3431014353243486c056a224a39ca714053a3244ec050d50cd450e9639486a84a79d899324b50c986a84f612267086af46d489ed5615f45cfea710d4892543602af8dc9c4c8998682ad231f093cb5230d4a9230ab32d224fc7c48a731307b1bd220de49a44ee4593f1b50bf4236612048d9d52a4e84a93b39044c44514eb25564341ed2e1171333ce421a7b4b91343516c95094b1cd1b25c5ea0a84a2e8da2d3ec5)
(br 145
(k 8 13 0x50bf4a0a621133155c2456c954c89d55c042ae02a183a50b1b2ad1a10aab62882a02a29eb1b18aab156509ed2a20a8490980a34808a1948e94c8a13a4234f70155cd413ef5828b984d0c8287b55b1517211421cc3d9fd4e0f6a10fb64a02a70cd234c53daad2a09da19cc972ae1ce86336368d12ec54f8c919255e03351567f262749437a9094d6028d0f650b15171714312224b1d38d44aca3ac58295523a7f15f4349c5588b244854fb16222ac9f12a89b15fa06b132e93fd4489ab22967f8ecd445e363dc9c8e8952649d9abf602bd21e82a024c5014e8bd111a2a63432028d080a62915cbf53e13a6b17a4aa2d5e13a7f09a9a5310ca91809d28d12a2149390a915cbf556e5)
(k 9 14 0x38a7419df656d169f2760ff177d89943446c5d96a7212829fa26a7d9c64a3f5721174d4c94ac258a2461aab1d280888af4203353251699062ce4cd4590a950bd388fd4aa4556202649351d2bd4c838903171933f4a9fc408819fa154e4142451717089a3a775596a48891324ab45c35427b09ac057a72842aac3254e7f8691b07b8fa3b3f202e51225467f0d82826b1d539564faf446d3e49d56e58888b0eeab0c545a7c1fe1a8092d49e128121213e812861a56e0335127215562153e1cd3b112220e6a746e1a80b262e8904cb2e268d8a72ae2e15e5087b55c341227b5593532543174588dc34648c94451a3251162c5c1c56a4e90a314b52749936888a1513354f911244ab13eb908d4fad445d11389113f4fa47432cc649d571144a75cb3107b16b9a98a4450fa1a2c469054ab2e42314a3c9d434ec4a89da55425a9ec3492a16a692561e8b24efb16a2d51a7eb2e1a262fd0d264c347ec7450e1e8fc14405314ec45ca20535075172e532516205110734f9cb357dd0c4c8c520480cd542235352056a7b1113268612ac92d4a19a8e5324b9202b546b2e2e97)))
(br 124
(k 9 13 0xc50a133c2c2ad0b142c59c8c518aa18ac5c264c5599423ec1dd4259c2ccb8f83fa164ad3531448c2cfd50c7c648fe284c98598b179fa5c19d8a14267142cb8587725c95d5ca3aae0970ba5a3c27f0b3f542cb8fabc4f95e1fc1d52a4c90b1c522af3b89d1fc264a1244ee59abd0e28419d428b2024c4fa4a87750abc202af309c40fa992f55e4e53a4e5155384057a95275667f0a12be9a2bc9f5e93ac59b864c2c4f942c52724c93a4e4a8b254e7f8bc6c508949bc9d538a12d43ed1e40636404da12b091fa59c6c47c5e9262a74e63944cc0457dca45c496375f8084ec04e528a72a5ac94aacc0e216471a4af522225011c53a48d32ab1222829d255ca46cfb8087d2029d10d45df69564a9cfe51c91394c9424729931f52c3d8889ee2f2b21a51d15434ea48892ad5ca4349d808a162bec5a93f5854d508b50ea80992b347c2d2e4aca5871256568f15348d5713202868fa629234b54217a86c044a9432d47c2ca4a4a86892a1a7d3149521aa19c89925493959254c496c34a14892524abd1430d80c6d5f27)
(br 126
(k 9 14 0x27e244629665099e168b10d262bd668bd8a83361a3357b4785abc5084c94248c3466a2abd578ab9cc3990a669358a99d3e3949f13e5ec545c9ea86a0239480af439a7e626d538a110a991422557a871ca15e80a64ee11142a749aa849933d5d671b1424553e2849d255663f8911229509136a2abd196e52cd5e285111221d5430d1f620d969f2463ed3eb3091a0b3f52ce25cb952f1f1ca24447abd7a4f9231733513127d72e52324bd234d60240491a6a7113eb998af46293a50923203354cacc50898cd53e2e5ca2e5010e24d6025ccc57b473382849f8697a27c9d2e5cb3121a2e57b150e24c9420e222cc3350e63f88b30c452ab34393f48c2472b3e8a14293506d97a2a91cace69f232868aaa1b23808af2649d0ca5c8e28598af41ee7e2744890ab998b954e253234d51120b0912949a228c884c8d114a8a11f665a566a9f0e21c491a64a1808919d52ab3132244a194c3447491cc4e207dca4fa4aa7d72e54bc3c88829e622be02990e65790b4ba842be462bc91a852e958681c4ce314712e5013faac202993f82c8591047133cc50a4ea9c48ca24c485a46912169aa470136abd7a2bca7123488915387b4752eb92629189540491a22714ba75ca0499660225672cc491a231928a9ea6b0138a748c92342ce24652b396221c47980a54988930f33512f2380a6412aaf8583990b498e9264364656c10e738ed249513b019aa856727)
(br 125
(k 9 15 0x85a22b33945993e0718cad4b97294720440a444d4a69f07b5a8531ed72e58bcfc4553e315663f8b321c4c632a711917b35539354f93531566670a7729667f979114c498a14728f54c53f3513e8d1924c93a3948ab254e7f8bc6c3944eaf54e24697a649d5988b89586a845ea1a1194365e891edca2328ba469da489d36a9c22a80a1b495093ab33984e92b01156132910f636889489324052ac953c3445c0f70d4692a45d12c95391748d09247014eb94232e51499795d4f6468b9179ac053a39443a2f014aaccfe09d80c5c4c88119c84c056a18c1d52ac550c3443915434ea3343aa749a9b448d174ea1a9980acc5c884c8d175ab952f270aca9e1a42d3580a12122bd3941c5012866a29d03173d8509564f99c3fc5c3d9353392f1eb173fa9e7e4d436c5c8c8859a99c9294e45d0b0734ecd60207142a9c9d88af43f839d1d174f893c05174e89117a8522e1c66a9d53b966228472aac8ba7c1027f8ba9e2a1ea5c90b1710143542950508e3299a83ccd62e9f0e25ad72263192045ccd62ee54b89f2843fa544a9429703953a5ec64e2434398fe4bc652a2d422e7f25e9a9529a0e3319aa76024122e14780c5c86cbe4e3d50185925254989c425d6a0e3314ec066a6d038a03353390b0e280cd52e992824bd1525a9abd5023884ba550988b15670f)
(br 122
(k 8 12 0x988cb262ab368cb4bc3c27d012728e93e4de47058d9238991d2650513f3112a53865a5e8662c8e1f211318784ba655e2631b13248d2b0f53822e1e7b19287a5d430d0a3a7d1d23248e6b01326662849d07b5093e64a145393ecd8d87f13a508c28b1424e9cc3d81ee7b21918a127ca798a1448d2a4fb361e314754749f32432516404f665ccc1727123596102a185c3d2f171424f44d5325099c31532778d83fa16958f864a024bccc6289d3fc6e2e22e81282990a240933250cd50935283174ec0421d173f91785a561eb3)
(k 9 16 0x172e54bc7d170a159a3e9f8bd396ae27e4faf4e55384c94950acc9faf453b966e4462f1b1154c55e85866915afa343351248d42274bd15e48d11458f2cd59c650b8d8999358a84697a610eecd85abc1cdca45656869314ad21a88890bd2549f66964a18c9211163bc361619b1905e9de4286c2d671b979152af09464a691959a4628a8d8acd48c83da361222c5a9427b23c4f5113891acb9aa5c8a8afa7ca139a16274a73fc6e2e44452d6698cbc9e9ca8697b2312355a37171214f50d14e86d65099190d4b8a5cbd1798a342f62a59a224262f19050a5c27eb284a9cab0af53af484c5e465b44697b59142b98a9570ce43cbc5a8abc5d2a55d3b095983f96abd0ca990baa11172f4b212f39cac2265f4b318a138a7445d6a25c734f831d5d6b0c28acbd1627438a2caf5ea36633512e25d2a3353114f51d1e978b82aacd4ea962bc9d9acc57a19a95d345ecdc23d7b4752d670b878a711d39a8497192212975a8975089757846cfe99132ab12ea112eb522a4ba46af3bc34216a14b8a19190b23657c8e1a951224a92e3688ba5d6a23c44d54a98c688a2f31157234eb9422f1b3f823c71488ce48c47a2447a45ca7f5588d9fd6a23c338d639867aac8c1b4e2554398cf3544cc53a4d424499254ef234555ebd11e44840a5d6a19c85a5c434b58583bab22d66b0b48c9a11eb538abd32236b5272aba5c4090eaf5081e51b8bcf4578ff0d2f442d2e21d5ecd4a92f4acab0a096d5b2acfe47c5c9782797b5547890c95350892057b5533c2c39897a465914997abee545cff1b4eace4f01))))))
(br 87
(br 115
(k 8 14 0x23315262f723a264da44d0b48d1b011fa80893bf491c04da1194464efd1094688d95c058295123808992562657680a54859579190511a998da2cbe26b01226858934d637312373f09558845a66032336c3420e167ea022650b1279a88b4d617019884a94e4c93143516fd21639899244d62167ea6b3145c0646122c518afd08b4088d9a8911fa8ca2e47018aaf4116bd8c85ea5493938997e89322c4589993bf420475458bd11f09a58a31325aa3e4f0185acc458fa56a3607d2b696102a11f67ea324b1b8a93b52d15242a584ccc4ad599219f93f8ac2c85916244ada5c8c488d62ce762655727093204912c49936c6e1a117230fa53a22284998acaca0860a9e6a58c6dfa4548aa8488cc4a58b59fc2c22e97230488b34ac94c224d6a475234cc9e02ef)
(br 133
(k 9 17 0x3e4455164e5672f22aef059c064277847d2c45cbc599174f9ac3c2d49fc26ee3e4b32b90e254b387852e2b7719ccb77a5c5981b456acc52d5598af6426110d2f517390b322e4224e7ecd11619a87598cd2969fa6b315ec3e0212609530db4e9142d34389707956a1a614cacdea25c48d330d19a4c532bd7e81dd325a917391252d69a1dc8b828b31228b4393221c2ca4d7a610bd2656623c4a9dd461d50520a8d0913ba64de32cb343c7df2232613354b14b9296b2d09922e724c496a4af53088766c3ddf47036ce4cd25dfa28484a045089aa85314cbf4929394c96a13323097335024cad613015993f0c5ae932fd1d221f359884ccc567015e9252d425e22265257ac3c264932b830b0488acd0f1b07d2857218b714468a244a4a85118e81f57b1116a4ccd6631577837aac309319c8c58aa8c55899254ad284decb0fa4c5154c96a2649511ac584b4c494b54565e272ab12a598913b95d474b1325e85ec04ad244ae2cd0e3d4c528498943550a1aaa445ec04c217b3126299155534b237d3c1be63259c8ad8ac6df337166262b30c1a4a550d4c935132b384812e60d1d23aea6484874a064a0de33d1ca492b2323a3395b354cacdea1328f2846093125cc148d3225c775ac3426b3148d3223c935aaf4568955e8953789d24c87849354349a83d86d543692a51c7ed653548cf30903a8da4ad551e51d75321028f4bc4c9bc478b2935aace021ac9312355886da52619cad5990d07550ce47aa1a9107959ab486a7301aea645687d4892b2445991f01b485ea1a3ecac9121b010dead3c84a922569be5b2513a4d4fd46a5a494f52552211e6325ab356c2424e621661a1bd422855a09937cc446d153511f2580ad5f327)
(br 85
(k 9 14 0x18243c2ee1e8b9183b89593c8cc186bd44e66a46498a2a91cd66e4447297a50a1b239388d0e52f48b8ca4e4949906d236628b9acbc84898a666a1327793c8e1f0121266a4e19a5dc26461832f0b197c3c255332324645ccc24e9591c261a3144a91f435233326e87a2d7a4c42866e87a2c256470972bf42e5ca14280cd4c518a9524a6285380af44893a5c92a4051d3f542e5918991274894246b9582f711588a2608d88b068e0a1d768e773de4613150d7a444b186a4480a223de469d10d91a564a21f0d21b1524e8ac74879277e82746da5cc5274760252d2786a2b234cbbc0e59a88a9bdfaa1272c59b91348dde315250ea389ea1c4da4a8ee9911a4e89d628bb4ac263e11f3153a3151f4352b25282499410e24aaecafa83019a901436469913a628c5435234ac264e435090954ae131f14b9a862932271fa20d8a6fa98389435d1cb4bafc4c31622116a108d28516c5899134c602256c584c8c4053257e4a84c9deef9)
(br 73
(k 9 15 0x22a9ba4e17b3749dfb2b09acc60248dfa454f519a8abf65e8b1fa455313f44ae1245b166e2832b93be450d0105cb952efd4592b1434d5012025cbf52e8b918166f53f6ba3d4fd9ca2a8b24e435822825ac9d66434c110eb37ad2c4c4fd53cae5f0f1667c8f98986d40489be6564ac1b54e43d2e8b91891aae92c9c2cd5793c040a796d5ca0a4b2788a26f99dbbc609277c8a1a5c52df313459291b482a5c72a52c114b49e263f61a2650584be6563bc6d10da1a5c445ca07d31d561ac1084cae6a7790925b0d93be6763bc98909a1cac3895a80850ce3257297a779ac0712fd147e3bcfd2ef6b298f524215b317297b1128a7ac14164ad90c26868b91bdc265019f882a9c234ad91bdd162027ba2d2a2027ea4e1fb375bc7ea035f7bc8dde4047a8d320a8d809237bc8421c469a67ea9e5e4064e7bc341d26f2825949e027baf440445a9c80bde46ef368809fa951234bdea7e84acedef0d609274fc80a1aaa8ad9abbc15a579b9011fb317b90193c8c4592b18a8b9b93f938ad1fa594d54f2f0f51ead31a67ed54b21a6f5494fa2128d3f61a5048b4950962d1df22032f17a16602568fd15a80ced0f371f2315ea2f438b3603471ea28e752b5f27e8b5496022034784c9d671b)
(k 8 12 0xfd4c4f547ca721a466021968dd44c534df22ec8b7ed1c3f48a9faf9659761312cd7b0117afd1324697a7ebe637371010997ac34b326286a02f98dc9c1fa49e02bd262f98dbdc167278091b04cc95672724e318a0ab48aaed662353565850ace371f7c84ca36b311193a36c10c1888c12ce370112588a2656453c4453cd636f97787291b45bf446cde44e6b01089b950d11689cd60222cbd7ec545d88b226bb72887a370d7a88d21ee50c645c3602c104ac3dea2ec5db048da848d90d5da65fa2ec8b26a991423f5331b80acc9d8cb0ad3149929ea6bb1358a9fa8b8988b11659d3c50a6223602628a1226c540531458614ed67418dbe65e87)))))
(br 102
(br 89
(k 9 16 0x4388793cec43a92929252d66e2ed0f3889393cbc2229aaad5a4fc5c4e9422761e21d5b0b222978bb3262e43c4c61a29eab12a8788cbc2b4a494938a862a2b4952861a0e2ad0e29588c5e6a1c488a550f0be43a772f1768183dd8e1f178c8255464bcfc4b90f0f8589d2467113b25071568a4c5d4315262254da1ecab324bb91c2424d6a4495a525514a83fb24324fe19cc69550c364efb0978b9173f88f25c9393a1621e48e4e27e2e49616814e94249c1857717127918a1aaf354662f0f043df6879792743e4643c91aecc98b9fc54433ce50206393a2ec943d430b4abd410f03978c948c91c2443957038b89dc6c4ec878dcbc2ac9321e5f0f09f5a9122243faac4f8debd4e8871ec4388b3d964a3a4621d928527e6f5087b48c7312e5d98c3788b4250e3d9fd2b178c84fd02a30a2cde064dd47878ad15637926475029d22e959f97c45d2f3f8ce8d87b5192f3b05ecde062561e878591b2069989d92c445a87f7d83fbec4aaed0e4943fbed572f0953d9564992f2309daa8afa54f24944a9424b9470d7d82ad3b1d8489328c975ac2c558f62ac9d4783790e558f6a10de4250e3da541f72f379569d3f8955d840ad4205f66f51884a04874bc5e4f010439c6024488ccbc9ba4f2327a8c9c433a4e5050e49e16283594248486fa0c9e47011094f9564b89f53e6e1c50e46d0993c452a21e93aac23a8b0df275587f0968b49887bec80a3a8b43cbc938fb22d0f0b14f9b92e93c8d42fd10fa3843c9c8dc0419d0e19d3f039d827c8781cec43a2c3392643c6e5e08b7ecdc3fc9c4f91697919214c51b04fd45021927d2266224f3b0f637c6d430d0793d9279d9162467310e8b28e37018b843887819fc0f667a790e8b29687a5c4769e3da8e16ef)
(br 119
(br 138
(k 7 12 0x10f40c4c90d4594e32c8b5088d9cc33a8c7ea1a4de068b4f9130a745cfd2740c9ac6d272f12227d028784fc6ca3236458f28180c5c1231b5388da4546117355089f112a32b4506364654945a860625f4b26a8bc6e1ae71724654e509218684593e59434a6a2ea180c8c0e28b9892e2444bc855a2243ea644cc8439d178697a9111786a4a8151857d1622d3223a8b43d3c87c5d430b)
(k 9 14 0x89cbc1428b1427b7b84f94253d3425c7f3da661f2313113e6b13ecb2428ca627b87c5c54448e5291568879ec87a5d421ed470b0b93d51991891c3c2468b5cc6e622631d2369f2928c9131131b98cbc113318db9d4643c98c744c4938d88dcc51944cbc23289091224e7318db9c398738d89f4586109998a32713dc8d4e51c4590346d3f1d1498da332f0591ee325051d4d48e9419a9ee36e711b4f81eb294a9f494a9cf64751345889a2c7aa55332350bf49385392e7bccd0346d3e13eb51ee8da9e760a6c6440c7542890a7116399929f16a932821cd4e6f8dcc65e137a692f4f21c2f547251265192eb5858a28a728e9a891464b9ac46e3a43d1ba691d534f64ba8422ca343ed622ca3504de11631a8593318b88ca7c22c9dbdd3e22c399164a9ed4e5908b25c2992af74f8673dc975a8429ec1ce364588d254f65953d54498591135b4bd3e0852f53b3d9fd2f53831a9d3b3111b3991b9d8a7a2c45a36254f6a7a688dd362ea191c042062e85822e5e1fc979da4c325164ee36e70e71cead28516485322a280a24975ac2e7e0e71b0731fd121f5322366f1169f21c9d93b8da4d22a70ea52e5225a6f8b8915e8e74ca8c4f88da169344932b50b68587f19d1b4387f22d9208765c5d0b4b87d2643e8f713dc4429fc45d0a45cfb193da866219c22d3e4bad424c9f25c8ba2e0212e25d327b9092945c5124c9948ab439c8dc5d1649d2ea104a93250a5c733da362375f45a9e470d))
(br 129
(k 9 13 0x7122e7388b39c405170b37909404f739d26ad073a7693259964dcf721a74a32e70c98c8a0ba66b17459191d3355da7c254ad2e68249465c64e221afd4892f22f6b25e4ab2602ab27610f3712642547278588cccc37c948ea4a812928c8a380b2474cd62e063a09fb352a2505d22ee132524b1d0bb22d3e51899a6e9aa2d43197389aa328b0ad4e88b6498c26e6f4588151c2c2b5062b486a328ea851632486a4a8ea0546e71fa8c919275379a91964a7c9da1639d2f45905232c92030b51a4e7e5044d542fd0fda495192c142ec9f40927a0c244f8933244fb2d431925e4de1620428e32c98bc069a8925e3f53e58c8fa7eafaad0b0935aa832f3b8a0aecab0fb55a170f1965ca4a142fd80cbd0e116a10f2285163a6361b67693084ba51a7ea7c1b5266488d88a6aab056c4456cd48174c2e6e2849f15b1132427d0f748a12ae028d42c2869221c9f74cd62e0a48b30d3a522ab132489923248e9928144a8c8c93586841a35d29f0891c66aad08d26e89a2e6a292c95643190e4f91718d173544839a7c4fab2474ad27e6a4bd928b21a85cf15)
(br 94
(k 8 14 0x2331b4542170d45848632859ed473f1464c61a888539cc1238ca173f33a2c8ca223da2aa395839e66ab10d4451585a8d2207b1ce22a72169aa22ab87bec38917998a6a2a8b8d89fa67171234c65e8ba7f1ba88554fb97c6c22ca39fc5c88a2f0f8c83ee1eab07b9fa8e160fe49a9c23c91a74fe33aac85885cfcf62362aa393c04505354c5f604ab9df689cfd162642e49539c6c226368b4f8979233387b1567f9fc3c25e73a24e71b10d13f97c04c210b31202fb3892f096e744a2d4e3ed0b2362173146c85cfe4e7b1231551bf42031d44d160911c51f01558246a30d13e53ba449e2e3f63b0120a74905476027111d80d34f64150d2741be2e15125c75ce07b37c5e02a71fa9f44838d44a8ac2fd038d45439ea4b1109d27e22e907b9e93b0f6559fea22aca77e8ab93c0646f7)
(br 79
(k 8 13 0x4b8955dc5c4a8bb4c9430f098c3422496254c309446ee425119dbdc2e49aba5310a088b1ce93435cc14164b998a6b117b88da4709029cf755c8e6b0f08b2ed3136884aecf70be39c3e46144814bc5dea57c28c8425c5f226664c4f5414da0e94c5165f236872667b8958d9cebf1780a348b8b90e6a18d9054bc48c9799a131f1724b861518b95d89750c5c1cc64a5e2f0f7a92f43c4488d224d62251e22c2ea5d431780c645092f39e6243cf7236e749884c7c1cd4fa6c6e8e2e49588899504a2d750925f4f212959192f3d49508d98a22b90990e6a7878289cc878da866a184146629905dc3e5e91a443dd0f94a5e91a861afd)
(br 134
(k 8 14 0x45e628aa7f0b29c4b92109785c0526b507ea8d229085194449d1742dea2adeec92d6629922e325f62ad1b3dc46dce3265efb0f6558ab64c5d4e192891fa7b8987dcbd172364b8979fc2e02a10a3c2d322d4a1499571fb3f1dd56464fd12250aad4e14e50c6c80c550e09ad5e2a42d63262c99fa36fb10b4891350bd5018b90b053ab4a19a88da7ec98ca16fb0ab21d4e4c942fd7381ecff170fd1fe62e712264850cd4fd98aadee8b25e3fa1645d0b4b8112e745cfe404972028985cfc4d5ce85c55460f64bbdc1fd92fb07b7a9ef1332c48c3f92f17938519164bcfe170150a043d88131a1639c972163a8a14c9294bd0b55bf43edce1d49094299858811bc48a027b8b9fc40864c5d0b808975098e7e14288b250b0425926393a17011199090f0c943cf69750bd41ee524c8995388b2ec424cf2755bf64695)
(k 9 16 0x48c91c441c646f725e91893bee1701044cbd2628e16216a1445ce0f7459ec990713d932a7919472129aa227b05f84a272355bf485898cbc45c8c256471949c45c2e0241480a1f2f1193ea861330f5093729d1345c8deb212324d5490b1d0c5ccd576262c90ad32663359fc540b598c55119a89a993151d25cc451b1b7d8a3a4637a1691286184a12267d9c66a46d2d85ab4245564c84c8e33556aec539564c55a0c69750b25ea2428484bd8e6626284a9cab3696342491a273f142438f71b0ab36817e623dd153d2cccebe8d2122867e14e5923c918876487b37a8667190c99884c4f7470da6f0a34766250b267f0b80882a12889ec56a0264a9e1ee867f1ea9599209d2acb3314cc4c4b250d2489a626d80a343a4a18e8a164898a226f111289ec38aad5b357b89707b4942b4f69788bdc5385da42710de9125227f3587a84f62b4bb142c94b848d043ea87210909ee1ea191bd4448a72ae460de569ec9747846ea28d4650b19291c9df629a391419f9bca8a3293a832311949e4643a5d43014a88908f80a5c9d1927b82c89764d260a1ecc97a88b0e63f916891167b21631a5e02a10b97da022ec82925193498abed014492e122fb3d493a0a4fdf7013da8d0317)))))))
(br 92
(br 79
(br 119
(k 8 13 0x8b91729f2322ea3117919ce662628ba4661262919ce37011199194626291984919ce36fd13b1cd1d8089c91b39c8e2e13d50ce72311b4ec3e91b1739cc622f70d60f591984b53391722e3d64661458ad9ec3dc5c489013d6b64ac8ce70f23b0314614246c5cafa2e439e63646dfa48c8b9cc8b87853eae0fa50d3e6f2f81c548787b4accb2d63a88903446761970114d4ee033343c28253515169dbde4603ccd6670112326b6b7ac3c7aa0288bde2e97)
(br 126
(k 8 13 0x2569ac6c5187d5dc7ca3a6b0f2367b8879ef1d23687cbd16519355da2494a728d9ee818a8a028951894a5f0f52c87ce49bc0d173f053cbce64be1e7b8438e71b26a1cc6d97c3cf7458bd2247b851729f54639d470e31123e2265ee506d46cd57731058d771f1170fa9843ccc9aa36a753e5f1521e26a88c7c4a66a88c3e9e4ac45a122331d72c3c52d2b84c7c87a0a88bee8e9710f3dd1611684a34e55d8f7082d74c243e2a8b196426567da5c84a6a72aecbe2f52f4747bd143de8a4ac244252a29e5f35067a392e22cfb7bb94e61cc97a2c2aee5a283dc152a9712f2889594aee9f23)
(k 9 14 0x818f69122e7388bbecf58786d7ba06731239f9177a84462b177d93722317818a3c5d0544439c8dee8b22a88a2e123237a88ea2440a231581aec9f92312384c5dea21e9fc5df621288a0a8b246888fb8ba0a7320a1cc919ae1288cedee47440a231726f3b81a5c13f4b889255771780897ccc8b895225764bcfdf60ba2b62a791151017a8838ea773f3c9b442682556021e622898184bc5d2343c25f0f27f174585d22a7a9b5762e30f21e9fc5d2efb06d4b845cfd150da3ed5a973c91d5088ba76975ac0ce335084a234b7b9174590f42455d4384a22f722e9aa43010e78d8f58790917b5f22282a13437bc8ce622e8b21e8dc0443d1b8bbee2a117352242988b9cd6a21e97a1c9ac5d171581844a0a226121419aa2298c5e2afb043a26660e723456be4c48b90fa894f4ee7f3536c044d62e1b5214d646f55d8809237ac3ca190941656425119dbdca792144677032468890fa19532231f9abec809ea0c636a2c7e3dcfb2eca28631b47e8ba19090bb84a7f431ea808317d8db35299030539ac0474916f565c5d2e8d0aa448894fd76277370e24f5029ac5c5da7ee7818469cc46a1c81a1f550979d9038ea860240ce747c91846aed0373c2412e8d9a9ca52d1528d7b31081c5d2e1159fd35473b7d8369462548d5dcfc8e9772308bcb4ba2468ba3e7da04da43d1f45cfb46a5deb19)))
(br 85
(k 9 14 0xf53ec8d3f448dfaf71277ea8c469ea236027e9f6bb1fa809f619cfd3ed220679386f25e48d1aa79fc04fe24e42e7f011278fbf44064e24e918abed46122184a73fc8caba25eebd22e18c8b86129e1e0a19ac5d23939fe0246487a2e7f0875d9173fc9df60bb28d133128443923848a125e8953c3c8792f48e4efb7e91722f270a78ea46fd7bb94978508c3018b8394c197c054e28e45cfea78788e93188a9c4890a3fc5dee3dc3d64e7bc5d46ef26a45d09a19174d63e1fdf64951d4d4da0875091b3521311212938a877284728da911fa93235830313f9a9ea394a17ea164150b4d460c460626719267353d49fa66fd42c3d6328894e43bec23a93067a7c4453e6ea0cd62a474fd29e8d60c0e5e164a111ae926a445359794f4e68e3f6466708d26272bf4395fb43a388d3f53558c4c5fb1397a9c4447f23446cd436c2e9e1946d9ca1e1e44d0b12342c8ac76022471d0a78ec4dfb3f1233692310b478ec3c3046d474ee23b433050f037793327f4f263130368c7019a9de61046c066606d1cc067e21e1e8520a4ce021b5f73910991933888fb08d9fc066b1513523662247437a91511546d244569e7a9b5f6bb202748a7a362a6094f30623038b8ef06191bf4222ef44d3c8886d77911263237ec4dee8b)
(br 73
(k 8 13 0x15b1d87bd48ec04919294bbdc45927146e73d8fb4487dc04404f73f656a360a5456885c74fd2b5122123dd6a3ec749390245c2d2e10b8e9faa322a4bd354a5fa22e3aa160c0c5188aab4a33e88e923291fab122aad459015a8fd504bba268b129518aba7e87ca516a73d83e9d47e93580a9c22e2280ab51211156a1f292033b16b0b4bbbc899f68490f1f7197e81170f988fafd8e88921e97829033ec47606ef0ef8ebde761053bc3c53d097e9de972121cc977dc9c89a02828fb7ebde4614656c045894efd40c3e8a72c5fafb0fb3f54e56a2449e06465f61f4a31293ea9dfac197b94879a67b8f745845c05033dd5a0fd87a2d4e3ec93c2c7da17155190f1dc5188b87a9c29e027e93f48c51c2df7273d9033dc69bec8b10f729ee203351f71928e978cafd45a9d12bd)
(br 67
(k 8 13 0x4a8ef2562245d0b12d8bbed02972064d57688a9a404938fe5d91545c5c93b948ac0c117118abbd223bc84c5c7d9033bc8b858a08fb969b43ecda1d2516864d459e62f350468e285a2e062168b77c452ead087a367f22a8b5e813536a2e0222dfa2ec8ccc5f72f728394f67d8bd2044057a7b8d9fc808e57db4c98982203114d62a8b08d11b31809ea4d4e520489135396627a9b5f6bb8b87f2763d93518298c46367313b2db4c4062a1b47d6091543e2e8b77a9c0f54066a8b8b8a6c04fd779ca56440497bf51642d0a4051b352062a40cfb42c728ba22c80b2d03174b9010d322e031707322dfae521e2172d7a845a36022372f7ebbc3d4fd474ba45c8b9ac0d82a1)
(k 9 15 0x7bbbc809eebd08b7b88b58a54405053f66e7ba84398735ea9c5e8d33bd1622d2a1018aa35421a71b0b5a04bd8d9ccbb5385ada693a443ee4e3eda62f5df151ea3d5277db05462c44cdca8ea8414d93bed121fd1a1f68d5d87d3d49f9ef1d44c56ac44062a3d5768d45a9c203231f680cd4425167dc455a40d275d8fb1765689ec15cb230bb2b606395f73507956c456223a8b06d06da6c9dcafb2027daed029731c5c4a88bab411b491031d8ba85162242b87a9f72d4762ec122abd5184191751a0445d272c55a634bc2c3952e287051ea7ea544a9423f52ee515a3f54ebd878424fb4bb947ea023faf64e2b443e8ea1266a7a7693a5c2f4ce26687a7e8b2c92746d0f21ea17a88510b311648ea9a7ea8602a77785ea8c45946770fb5ec9c424fb93a5e161d2898e97a888c552922b3f1eabb23a2c809f622d62951ca416923d5139990510b013d63aa1112204891151ea36c9e028d3f8fb3d47d9eb29113809eb331f67aa530f1ea1f7191f73580cfd1611b313d576a70fe42e7e4d52742c2e88b8e895569315eb4c17543198091b12272a76d30ea4895a4edcb3f1025ec9df623b01779012ec4593f49d031d0fb4aab5eaa30f5404222ad7da54609a6ef0ad1b60234df6e59d87912b51e1ee505d4aa447a95784901424ba25622ad398f50912ed030107980bbc26aad8089a93538935a69b5f6e593a5e2e7b0859237eac52a508415098d9cc304e6f72027daecef0fd3dcfebd53880c5c7f3f44ce0249dfaef1018b90b8291d10b8ec0cef448ef45c476068bc25828111942e0a1f6858fb93cfe021f6917eaf546e7)))))
(br 122
(br 139
(br 93
(k 8 13 0xad1f28d15a4c51ac513e09a46a64a0a5aad7c893a656624493a65824648188799a7ec5b59bc4b9f612e1e2b4770874cacc849f696a564e2541f53e4aac63222c950de9f24225d2a7cab51a3042428745ab452532b31321b5229f62d1c4f8d222c4b88f9c4f69512a1e50eb3568b49b480acc1ecb384836cc636874c88b27c9510e9713e4b90e428554c8734aacd6214e852645890d1fc7143a55833515a4692722cb31b532404b14a8990f624e7b58a5446a322647162a7cfa1624f8f6953989f11b4255a558714fd0c55c9c5153ec548c8c1bc990da7ca343e90e955383998c21cc697588b118a3ea6421cc69559849d226d06d48be41b522c155838a147d0da3ea64588e2950da1f52e8d11d368f9468a49ac7d1c46d62a453ec9)
(br 75
(k 8 12 0xb140458a0c318794b4f6ad2021ed6b879031972756a1c49c5f1cd5a12287a02a121eb127e4ce76234e64b5094fe4ead3d8a11427321e1ce6a7121eef0fac52353f2305ae3a56ac449d1d43d62733189115a2b4fa25523271425894512d4aced5a733d89522c6090150acc8fa121c4a116651516799aad6ad439011411de735698425a7b7d9c44cd034389a9c4ef39a844590f4b5f62461ee6a6339ac477a453e5d1462c47d20273244f617c730be1f63aac4e70f143013190b22c87beccb4381c4e645946fb0fa399eccb4fa0428650d5791853b5a2c3ccec488ad234becb4f855d6255d5a53cec56d3f2b75750d165f11673318b5a2c46a0693b2d0ec9)
(br 129
(k 7 11 0xc91166f27c558b5a34c54f89d1279ea8602127a09bd5a07f22d5b2564be442d062443eb251623a64a1c4750e8b5086f23ac95193d1226f23a3693b350918eb2556c10a8c763242c4fb1456a03271fcde314509fca4c654143c5093b0127d0203fd3d570f283011163f87f5590ead27e6a13e4a9cc42a8c53e1662a2c15c874a9fd92b3)
(br 147
(k 8 12 0x10a7b0f64eacc142913d87b538853043d87b4aa4556f708091a99254a1246ad3d89d0c943a543250ea159859cbcb1a3a2ce0213a50acd5b350a72661e80c8c4c89947b25567f0c14a8f9147325f28756846d828706f4a9027b5091b0cb4e98c2b48db25f260a1c2b52a7b53846c7b80a843ed1b43a5437a7566731221f7414744a890a55f259ab5013783d966ad9a830706fb09560945525f259c2c608957caad92a3)
(k 9 14 0x3d86313e7b2032345ccc1933126b234f89d28450b24fe48dde26aa146c6c4e8a72849d1de4693a9f9187da46a13d8fb60bdc18d664d5622ccbaa6a7b50c3c3261227c4facc244de9a9027b083379924f87b27cfa8b9f87520ab1a7c8ca0b1d0e60b25d43c0427ce61955743b24379663da8e6627c649234f064a8cde29ca33d864a8d3e5f123778c92cc469df234f8ef3d9cc598b3378b3408b364a1e3632448a0a7b1f6c10a71f646a7a9f39c8dee1ec48c36b25169f27a98a445994e1628b4f97c509354f4ef2348b26afb4f81e67a9aa84f673166608a7116b3408c12629aacd92878787b0a1319013d85f4f8b327c3789f4066a409ed473f0ea8e87310287808730caaba1d921ed47330fe39839a84a73d85f06e734f8b33247f43c6c2e93e1ee9e14e7b27cbe4f531205350ba5b4389a9f69f18c1e5427b39c3c829f6918c62468b262fb4f86d305565353f0dea38a140cf4a3cc44067b231f61ce1f353dbdf26850ad4066a315924d50b0ad318f6259353153f09048a648132448cb61605f649bc7b0c2325229f62a8e7e475011c418ce643a26ef0fa2b4be43b14378f61bc9f3258aa3998910793d97c87077c8d3e3d87b488ab1ec610f64fa14be262c90f26143a2c31891558913d8b32150e7f2463d9353187b3f8cb0f27b779ce1e27c7f146c528298bbc0613da2d5a0852b4f67f5388510a8b4f96b4d4c95197c569424a9310909e687234f827c8799295588c1508c14ecd4c6142569ecfe27c5691d4ed427b779cdef5d)))))
(br 145
(k 9 16 0x1130235eead404a198b0f2f8c589a64232735091958c14879ee18b0f2faac24e7b5695611b0143d4234d392ec5da0b0f3ea544a83d98327499474588b18c43cc6954b8970ce938589227b4ba555a22c458879ed2e955083b88545c3cbb132424bb4ac9d561568c9fa8b34c55899226ab7e9a70f12a1ec6598d3255865a36932acad07f25cf6c9afc9d4f0d14e4b88b0e645ab4a78d8a7699761f64c90b4ba84498256127b4bab41a6938d8324adaf9fcf61ed76a7132539f6848915daae4ef9087a7e7e9f4f634c399ec3ea5d2651c971cc48993292651619cf707393927699ee930a29ec6f3383dc4dee8b21643c86cec7349cf697569470f6f703dd1cce28e8ebf51b43cee44dee8b11685927244f69758849c6c8b09922c954290d4b8264a133a149722cfa21a95284e67b538a71324bd4f2721e89bdd56ef08c9fa69a54459a65da64abab91b464ef216629de8b116254f6d32ec7793a34d2a73a3817e1e934b8ad14349a5c1ecfa80a843791b499569d1261f4f637956950f61ee360ee20269339eda624d2e212a492a0aaad1b495809ed769993acc185166990d485761fa77a2c2650533b4c435fa778cb69a5c90aee9e3dc3be669715d4e496658973db4c86aee763dcd32ec5392a34df21570f46ddf4f1df3b488464fd53a2cd31a65dcdc25da6ef2b62ed2a5587e9a6672ec5d99697bbc3c515164149ca0a7bad9f642676f72f834e8eab94f1b1771f21a698518dbbc4d44e6b6efa68a1c860b0f0ad849052133b699056291b212fb0809c55a5892b4d4a4256033b9a82854f1b77bdce69f)
(br 133
(k 9 13 0x11b4c4c1089a2e8f3f25c32450ce52a1829513f3053164d75325241a74d3d8b14b93960a55f7270ad2c44dd267d1269126e5f1272724a4961e8fa4e874b91f1354961e872121f64b370f250925be8879a8ab28d932760c0c4893a1170f589462acda08522e8e2150f0f3d89ba2ca121eab28c214509861e4652581a1d8210e8b09cc3e3a9914343d6251c952eef11f048d2e1337518a169843a84438a322e72ad8d8872128fa522b64b378183bd0ea12b456c9440d0f1f4b83ea64648c91a7394abec1fc972452612a31a5cf6ad07f4990112d3ecfead9a87f24592ab122122fb4a901408952b50910d4abed92a393be41ec3dc6c4961e46e9e8b2762549925b4e8e1df3b1f48797d2e147404c31b10119c7f9786577c0c4c942d325e4b44cc95de2b4a1254329a6999ac3d0e475294c44d27294a5434e8e5566a19c9764897192a326ad3aea649a87ca6a9d14699324be4e4c9a49514a460869a1d433927264d252afb0612c55a4d6024c52d46d93090da254932053a135809e55a274975886528e9a9e53215a3ea3c97292950fa9964c964eb3)
(br 151
(k 9 14 0x81c9c45a9c6987da9d169f0872ae1e0a73ee6b1b06123516399a60be851ce6b0f4f864962fb32c22df624ec936a9e1a43422d623689f1b5323254f1b77cc440ce64348e993034590d24e1ce36ef0e63bcd7031de44e1a46d21476068b508318e70d080992738dbbc86a2d4e43c28d3246d134587712b277d8fb1931b0b645c3d4f0d26e3ee4e21f413256215c871f67710e8b50c0d264e47d891215170d086b24a393bbc24499369413ec993b86299c89939bb89d2f9dc778e28745c0d56c11a68fa260c95195a53956fb44e4e3ec8b116ad1a63bce64d516a71277d8779174f3ed4249d5a34d3553a4c629a60674894eef34e723ec7789d69a9ce69f8d93749c44d1b9ba4e26b39226c92370143a843ee4e0fe46d2d1b122cb24afb0fb9aa2d0ead13722ccb34e4234e369f1824886f438c58984ca349aa829d08da0ab64211337d04fb93aae06f913b099b5a771b18a69bec1165f81aacce43d032067da365f1f6733b89d2367d9fc214ce3faae4e0aa62c6c939df032768d8957d9cc8d9035588d99287a85f67f0938d8471fcc53f61e3bc8ea02fd81a2c43d2a46d1d43d32232fb46c18df70f24eef50b4d0eb3)
(k 9 15 0x18293c348d8bb8f87dcd4508732ed4ec993be43ee6a284bb649433046491b50be66f0305534e067d869bee8e424fb9a884c6cfb648425760c2bb3fa563eb30989827ca9e362bb0d938c10a1264d625ace06ef082c3d1620b0f0f6369823ed2f27868cb0d393858d344590a99879edde24a77a0b0f59834d0d7dc9d1318a69a4f1b7c87cc6c6092546df30313729e3625e06ef097306061ec80a1a977789d13c849f67f109a1a5d660ad325f70d0712455a3146d64c25f32718230495868a1946970fa69b060614e6d2267b25ddef79da4c65903459032589b92c87a3ec94d5761767bc7c4297682c3cf60ce5dc3d661311054aacd771f07da149aaed670f4388ea0a7b21afb1a64250d243050e24abe5771f12e21e32162751de69a1c993d8272851cdde7bad8484fab104b368e22fa65761634d0be996590d0c534eb72182c3c1ccf79aa7e242c510ed35987312abb7cc6e8e051be66f1b0ce988bb9f84aaecd359890c150d0c54667f094b8bb1771b7cc7c4fcda1554b4fb86a0b393d828e43091330d3ed2ef706b051b16428dbe66e1f6977bc0e769f0f743c48c9e1a0fe51c9dde43c22e1f2124e87c342161eef988a198a9cc3c45c341de3e2664e245ef036090310e314efa3c3c2663b27598629df131411333b90a4b03084a1d764dc9119237a1e071f17644d01436a611e7f28d262649d0fb425531435f3f86951ab489c04468714a8631b532bb9a8a328451a5444d0d424da9164c9df2ab)))))
(br 132
(br 67
(k 9 15 0x12708d50c3e4fecb9b847be64f0305d9dc8b868399a65d9dc25e1e8b728bb1771f1193f4d3729298690129a5b662fb9ac3d3e404628b6cd61e93bed6646c5dc7d277cd1c27c8a93ef90ad3f9a65dace361f43ed348d2744d51a20e22ad818fb21a31be4435f2264ad1f2411a68f7dacc2ed1d32532304955583ec95193a4a492b0d588aac4464a6aa6aaa695682455af94ec0e4e3ec8d864ab464ace4e24e6291aaac34a3a22ad5dbe63f3b15a7480f67f18e4e4b916ad7c8c12c426a8d0f9aac466ead8183f66b0f1324ac0487a0624e4e45927207114bab5670b0ce8da4222c2564ebb5982ed672709f98c6e1a26a88ab44450b2222028b46cd55b15064c9450593195891911f0155b049395a24e992b4aa47445ab4e2b381b9c5d8892cd1526697748224b3a4ab4275822556672c642233711b354f9ca4449bcd55ae981896aec5d93a64cc45db145d92d64c345da06938bba3898c9d9224f154b622ad7c90d21aab12ab307f2ed4e435669910d4c94d4352a29d1ac90d647a6274a74648bb22c9746a160f2e51574592e8d9a8a0b949508da2479a0992b393ab60317)
(br 72
(k 9 14 0xad2c4868bb32df2a721a3f52a43493b947ba4ef9569ec22d274c8992b5f22b5ca4752915a82b948d81f533275189949d5af9a382b4db0308d34d275395af91622075556b96769325225c6992eb182849c9c46a025889356cde064c48925493932ad7cc2c5388b569621fc519dc91a2d32080b0489858c146a8cb113224e6d49ab606e724a2ee7648cc94c87322e0a3e5013a4539930d468289327d4050d255fa41486a067d20a91a54388f93ea65a63dd0d48c819ef3b62a7c7e893c2cfd4a8f739c7b9ce8d12a25646fd49e1a1fb0f0ff2772842d47370fda5bdc648e59f8fd39657277c84687499e17373dc928a1c7512495823a50d42e2ae72222b5f224cc93692b2781aac4e847c9e5a25455915524df0312796be55a0cb28c69a7cfa0caab23446d3493cb55af99883dab4ab1928d0f655c9cd30699ed2e156c993bde1a08b569ac93a3c5d8963d9561774d4693e235272b5cb3106f1ecab93856d351a15a7b27da70d8088129cab11a9f20693a747283f91aab11a699bc7b45ab48589769ac5d215a22c95519bc2b5ee7b1037ba7d8b17)
(br 57
(k 9 15 0x2b47ef929a609252b5f250ca34bc0c3063a80858c35923e55af707dca61a4a5ca4a5f20fd95a5464ac4458717cab5ee07e95b31728ad2c61b294161f470c53d838ac4698f94c4e2ad2544a98b0595834e9ab3253311f69715a2758a46c972ed2af98f84c48d12ad3315f67eca5058787c99c4a9f29702b686712344455ad324a95ad2c54b9114d6623144952d38ab5f2f79da7c2ed2a524952ed3e266a5949a2a323ed2a9f4b93509558bf505878a70f93952e2c457cc6a74a9ec2b4c9868b12bead729f2930deb3938ad0fd1bcb11a61c652ad95a54648949ed5af91fa2427d3a562628710b14d521a2ceca191a69ca55a1a67e98a7b286629fa57e6afb4aa7def230e94053a116975685aa5c6092aa720250cb374a7502192f708b25c8f7295ae958895a54809d29d12a4e95ac90ad7b89d74ac40fa81255468d378bb3dc5196701176729028087ca2480a054e103014bad45d89772ac4a09ee444969c5f222c96be491c064212a80a5da6ad3d89d2b49526243e0274864ab45aba6867121a4348f11e71809d24a87118409b2b3895f30a5d5a8d1d2516020da428fae9588974044bc0d5a435014ab4c11e8d2549d8093b81c653f17080a056a2768ba05821018bb052a45c43502b511780886c8c31a2ec164a554e48c8b88cc74c940606c14e8fd04ec960686b24bb5884ee029d24e40858bf57645c3ee4e6364a55660fd3e8e946436cc45dacce2b111a45c2376d495f73520292c0ce2b511b8c83ece30359a741fb1b2ee4618cfd59a553ee7)
(k 9 15 0x2ec4b97651916fb1ec7c9f6222fb8788b18a7e9edee5f1ee3ecf72792918a51c14c22430f16333c7d764b1277c84b89793be53249cfd0e54364efb242868ad7cbde5224b0f44e0a930f98d9f62b6061257cbec5699272a3b039390d1068e99256c0c4199249d5af97b833be462a528892534c51b15f3030fb3e4ce49462be52f1f12e3e4a3262974683da5c88a3aa36292b4344b1ecf969bdd3f3b1324e976598cb2ed4e24eb30d359976990fd21a7cc9cce5d8fd3dd16a70f79d85a9dd3f93a5cf63f4f910d7ec3c2b5ca395f327056a2e42324ad7cbdd263e465a76698e5494cb255771f1fb0f0c23e4469fa69cacbe12e8d3143c8f6d39dbdd3f2324e49d469082664b270973892b3f09749e56fd598b126ead819272d49ba4ea326e5aa0cc91159b888a4c7b4b94d0c72593ab5f30b1374f90210264a7e32223151066495a25658d3b9ba8d3ec5146698569ec9fa7d2e5364f310fe939a70d7c869a7d4d28a11da09ec9f51b14326ba11a25a7c45996c9a6cc446931699930d7b84092c83394318814ca9c728a325ce53dad42748b41ac445ab425d1a28d8a14da625e324de069f74c5c176fb8ca4e15aa38589f7e88cc164227c74a62f72ee2e4842ee327eac42c4b54f927568995d8bb64cc61a21b2913e648b3568a327d77431d22874f10264cee4b0b08eb05462b5261bc86a045d95a64a649359c9c4990223aa36084aacd92183411274ed934d58c6606e7))))
(br 137
(br 72
(k 9 16 0x12755a2e304868ad62c55cf030c524e2f4ad698a362c5c2ad830309324a98aae4ee588822e668bcc4559ce22264aae2f270f673b142d6a32b4a13db4e1af720615a53b966240c8ab95422b44c5168786872a1aab2064993f40d572f17a86b9c86c8c508e598a1b179392317a2b51172860a8c3f93f4e4dead86842a4e9c9ed43176991785c0491a0a48d562ac45843e628aa2d0e0c25da2a8b55cbc4c9170b13222d572386828516c10da284b145a4c8ea825052a10d60cbd16ab8191d41445881a2d272f143230879319bd7516475111172f53aadca216a30479ef01436664c50d45aad7afd2622b40f6f79185395c7b609f4918c151b141ec58a4cab7bcc62218a2928b50b9d0b8a89fa631d0c5182a145836cc515225272f093458f72326223a8b12b4150aadfa0c14390349cec9d93b4994952d3b455cf1b11748cde265262d68bb050e8b1470b16b8b9ce8585b42c875687924755325622528b4cd17509ec4761e1edee454c12660643c9fce51525f0316b29d2d1639d1722a6f51aae1aef09497a4c9052f4997e89977a4c2666e1dd2593c2c4349ca4e7d3d90b3bcd321b2737c5d463dd1711687176918bb439233d8872f49949c9c1ec9321e1aef24f0b5682be8290efd10eef37d04858f73d89bc15264bd0e8b12740d0e4e486a7b273d89cbdd0349cdf17509271168dc143f4d35d9963be36871ee9392748da624e3634d9625f2746cd35d9bd4e3dc81c450b045a866e2ed4e505eefd1250fe2c87b28cdf3952deeef14e8ba4a455014c48bc345e92b25c092572c9d56f9)
(br 62
(k 9 15 0x11512749888a24c18b9414445095b1518a28e32c173c0c48e4e3042b646bd18303246e50c93954e1ed39395460d33da2d5b1788929193310b573a2f2727298b4e1af7182247217b83dd06c11828b0f7418c14c5169d11693246ad22e498c1214f6a70bd9887b60a8e2214656942e742e2a4bd0b25e85c543d93f45c8c8588b29ca1438c926491aaaa711742e72a128cf6c10935885b1271b17a48cc9609ec608c958a2d4e24c7b28ea5a2d421579ca8ee752d473186bbc608a322ce58ea0a18243503589428b10d58aec5190d3bd03396362845921436982b145a4e5e07b22dde2661ab112a869ca45a841167b778832661aa791822d4251c3616fd126988fd1fa24d3b77c6c4592b22f3922ec9779faf72362d4f7271ca264de43b4d4e49ccb132275030b2429ca4e4852718b391a6e58b9ec314b272a4d46146990fe699171ed46499d422ed32b8438f73d24637cc6bee5116c9508a31153d90e8b10e40e2e1edeec514629c878d89cc45217bbbc8ac2c919464ad1b1470b498286beb53dc9d5af9)
(k 9 14 0x18a508a172bf48bc047e9414458aef11750c0c698a745dca22e7f34d7a11a1c556bd2649d2b485a6aa1458589428b14e0c24c994879c516bd116117474bd4ee57e84c912a72c41cd129d0fe3983f9170d3f4f6a177cc45e846b151617b0108d22e5e7e92f77c354e39486a2c22e6b0321aef5683bc044ce5ee51353f4d3979cf0311b7387324cab97a16ef0f6858813247ea03351ca8190e5e11b9a91b21c0dce8b50c540eea7868a77290b142e54351649c53aec5388b50b4e2e25ea725e8b0ab2851617645d1c45cbd4ee57e814253b965efd12a5593551c45b254221f6b46d2f53c35de0fd4aa1ab108f234c245aac5591d4ca2e40424cba4ec7516a181b04858f615a64bbd17558e607f53bbc1fa9ca2b410ada0cd49397a2e361168d2549d1358f91ead03faaccb97932145282559a8e57ecbd1632cc98ba86064c50d08d8093b538859cb2f4583daae65c0440b962ea1698315168d116951fa2666286a9c4be6a629413964e1555581838b15168bab576f9)))
(br 142
(br 72
(k 9 15 0xc534c69c3425ca769b949fa361022c5170b34cc59cc5c46cfe46ca38589f0bebb62b9c8b89f12e13f6b5d885102bb8dc5da645e16274918a110ea7264ef0d0a32acdea0aaabd93c0439c40c5cab868a122eab72838aad7a1570139517125498c91fd5628cab73c364e1cf0d22251af44e49782a224945f86a7d8a0ad3dc8d0d18a8090195853cee1a9f14665840cec146851cc972861a80dacf71769bdc32ca73e9495083a956a1809056288b0b22ac59aac0417e1623749117374fb157a09f21cab1bc9309f289572350cc5cafd08ba495a1bc93025d25165e906e70be9f629273dd179e8d313e55bdc1470b9f8ad264bee7868931a69f2ac564931bc1bea30d4451260b9c3f8e269b964a060d550efd1a6f713215689304df271163064e25e8b265fa224c185b9c379031780c0c22c6f7e8bd3f58a0734590349cdea180843516519bc8191651b9c8093b264ad29e1a282bd44a4c12737a86023261a40453906379170d36aac39d3b156c986a02859ee7e42d3343c459ee34cb5a8f0f39e1a7ece48792b1473322e73c6cde731a60f6a399873ccc64a64379931722222526a78d87b0f71742cab87853a4c554f69f22eab7ba16624cd0f13d4c5ee0d3ae97b317ece44f9424c9562ad4e8523627c7b7b8ea202f79d8739257ba7d7a7317a4c89da4d4e29d57279182c4a79d88510b86ac532930ea4c90d4067685a2e7b162871173d8fd40e5640e7622ea165a7d2e07d5ecc440e86524b2ad11b3788b85845c2d03a4a84518a0c6d3e39e0607b1bc8745ab4498dea385b14328a32ad7a56845b9cab48d2f22f1b50c062aef)
(k 9 14 0x59a1a72c6c869cb0f10b314731427f8d845c2e1e2c5a62052f1722e858fe2f4c527c8aa8636102995db9c2153526abb25e66197150a165ccda685834d67250f24e9a63042ed32b3928a1274599567f132bb97c5e4e2f4b342c4f966d321a59c9c214bb3f842a649d285a616699274a193c5e370120243d1b508a123e8da4e991370d346e6f315254280cd5664644cb142ce37015e8539124e98319131879318da85cafd1fa1fc508a18689d809cc58942538f6264a159a14539014c95a292e714f458ff0b0ef0150c56361422649d28603176982862e7322e558ab598b1264a13da1515099116a18ac2e1e2c4a72023f9a69923624c53933353f83d9a68dace1a0a7979fcd346e02a12029d939014342b4a13dc3c284f624ea165a03172230b4bbbc508ad5d9410df011965ed6d3a43d1f1df3b162509a70b0a172c5d2e0ef1fe02ad10a298ce0868b2ea841df0d4c91156845c9b491c48694972bbd42650ad2648b2a8ad3f93b46ddf410e28c917266023f89ea327140516bd097589324bd272371750b4d660e7779433d22e13222d434f97c062a10d40532b32c48086f448e2ab22a3f6823888b45446e2ed380a858303))
(br 85
(k 8 13 0xef17a4953172a064c5df110a1729333ed7a42d234452afd08ba466d7793f48d2a40d1548c91c5c23d5a4c53b1172848ccf331255042cd56226f12f28e6247c5c85a468abed7b0110b60926225923f448d17324fefb14e8894d444c98bbdc929297dc0dca22e225f7491f67b913251111fb7d28923aa91b015e89fa46fd4a8929238bd2451cb645d926d265df0d2963786f8b888d7c8692691d24b2247173ec8690d4950124a71af8ad9f691c5c7dc36926f5e83d88f3dc86a8cdf5f1929189d4b4929c4fd37d252a23f2517685cc5011770d24d2326286b24daf9)
(k 9 16 0x7cc6da640454e5ef95da9c7b8e65da3c3ee1a276020c97dc3501609011025e992fb8a90d4c50112cc921a992b6b190d3ee8e64d2424a7995977537ca8c35977231a607da64be80c34812545250d494a4c5d2af951c2c808b139976495011014cc3480a0495202bd0d68d91146d8225bbd46e72023f43b9159dbedca29c85c049da163bbee1a1832f39d0b12e60c460655498bf462c4460c351539c29e1b3b77839c6c69b2d030a39933125e1a3262afb11b23cbb3788fa38ad88c062e1a6a48d3a3993170713b93b0bad34abec259f645cef9d8fb46da6a717a36ab28883ee2e4b2233b39ab41a610ce32f8b9178d90328e88c5d5abb7ca1c7e848dfa778d37da561a45d1115910b45d23a8a561afb14134e2e11f17728e75ec0443bbc51c5dc462e0fe4bcb61691be55a2468080df4d85a46fb4ac347db94ef28229a868ef0b7dbe44f4809ca4a9df0d21a9e8def9a394d91c5d424048092b0d3bc49464bec810c57da561a4057a21a4aa02fb495f30b0953be1a2edf22f495808e91f495408254817dc3429b492c90d284def91637da823cc068e2562317519ec8094e929231472f1470b7d885a64b129d0244421ac17dcbd0b2046d8191b2764cc0480a6262c44979cf1510e48d329dc35de3ec525f7230fb74ac43ed0e3ee52ad09d8b7013ecfd978fd25e8dbee52a772872ab4a483ecdf49509d47d91b34d4e56a1c2034b8694e56a65f225f010ef8a9f27d21a88a2ac521ab1111404f948d2f42e9e25f3f22355929011f303a08f91f32527f017dab57a93)))))))))))
(br 87
(br 115
(br 89
(br 121
(k 8 14 0xf22d4e298a3b21045af4b590c2c2048b9f9254c485c76430f262929161c5274652511643cc576314ef4bc629df4b2333b8389593f988959e4a1a7a2c9917b252d617151322167d5c87d5d81f63a514657a51451849cfc9f1d5a93b26b2f23b232332b8a91d12b2323a52c2f502bb4acde4ac25536a5bbcfb410fa204a55d84a946811bd7b2507d206769584d9e43ea8e3a28ce94852585ad64f010bb9392a0fb275184cc9d1943e7a43c98a031512ba0c665efd0712065a50e4222b3b18b4b13240aee5e1732125290a033f858748e2508935ca431d878b915262d2e5705093c652a2167d21e25e169190b26e4e815c8205373f0959ac3c908634d5193f52b23081748974a899254a543c9d7709)
(k 9 18 0x2e47908b5e9332f084c3576516569511dacc2c2ec43ae67a1164ccac43532bb9792b06f2667b274252b0f1fa69a6a7490e16b0d0790f240ba495a0cac5e90f35938a590f358489322c2064e1a6b5284991a449b0519908fd47527979ac7ea129389709d33a067650cfd27ad327a4f692868bb90c9d32790a11e642435fa1d4bd2664e2055926a699fb4129b192764c9e6129591898af491a3a15760d76423064e99146748f2878b92f6432512a1f451a05730911e0ea3e9032751847c9dd228a7526460af642b585c04204629fa54a4e560712e58b4b8e925848712962e67e812842068e9f99c27f215c9d495884c864b0f27e87c0617050bd7e91d2b58a153214251516a84d0c90c8d3613f2144462c744fa1e096d3314a0a42b98ec145e9214d88ec8490c8da701a588ca12475fa564a52062b494344b8fa0954b96d033f9d8ad115a5a422049724c2e60a749bc829d28b9fc744fe430185925424971a64da64485324853e7d0a5258bd91a2c0996998b4b08acf5329b8e87492a63266121368cc55090ce31cfc4c92a84c367681105969fa4ee2a4ee122042ed644ac4642276814461a875dc1c9ca3a485314761a48531266909334852a4cd4b3ccee024451d0952f64a4c89924c811d56b0d1365051148e961f433a0490a3c2594a879dc064e22c43a6286d2e1e09991a6cac9579ea5a4051d7ecec91855e7725486028a88788d2e0e21e8ad649888b43e22808ad21f318ad2c304b93e96a4cc8616ef))
(br 94
(br 96
(k 5 8 0x858aca05317787fa9e327d14e24f1b4652afd0fa5a846a4eff4c83e97699538652448c9f52b01)
(br 131
(k 8 13 0x10b0b2438de11e992d6165b19a549fa14f198a9231748c9de4b9983f66274ccd251d3418d886a54908918a9f616830614a90d488912968f8e8b526690a9695809014555a2033346c2445162d2d3e6b131868a7968e90408c70d41a9d522c48108192c6c38932fd0379c47d24a81828831bc8174c859a11a334e22347d4c9226f16aff23a80a062a9b12a4352162848b144abf6ba25474b14c220480bf4262ff56c2c4f95a13e86d6522c58a90d262869d23a52b0b07d1d49f58c648692afd668ad20a32b1456a9f0d0f340ba5528b0e91d28aab4954c88c9fa6b4c48dba5164c50108723662749c481538c50992063ae9405151165388b1f53f199f8989c48127622e474f4961a1d2a90cd515318ca344c90d0cae94087f9033d3e91a9b28a464cd1aa544f9364ab1642bb)
(k 9 13 0x45c2c29c9b4863aff058a9d7262bf4494a78c9193e88cbfc8da6dd2494ff62c148290f4742047d4dc9dd3011164d61642d354644cc75fe12b74c3c4c91b212662366b138089929cb1172cd7e88b1164cc2c93c3490a72938e925893a366a44c93cbcf337c042e90d2e5621c4b966bf4bf312429384a94f190812354eb912a45b14458cd53c35fa234459368789b93c4c5c845c8477c9d366b14e3e8d64592f27c8b4dbdc45913ae9762646f1f64e9580c8c798de27695a3c46cc54e08147bce4a2647fad41accd38a6c408ef046cbd76ff38a9e1a48d1308d2454689cc45ac344c891a5e1a6770d25f3146a9c4886b26cef22d3229cb505126a2d028f80885a62282818cbcc465318592386bbc5a90f2ee32136b508f23aa3b58b8a6eae29e5e5198bfc4ed02459193bd4e13e939de6b1279f9dea34dc04fa1230d13da093542e62f309ba2d33a4871b087114f2d2344d6ae1ac8b34d0bb5a5e5198bfc10e6f939de28891a64939de91a088b276978619aa8c97a6a9da1d1b01568f33fc41516a920a7f87fa1e6290a3420a799f48b4da04979137983e9adde7f84acdf4982a458b15)))
(br 119
(k 9 16 0x27b1d1314dbfc46cc6243233a8909626d9d9570d1021372341ca5957153c92b4ec91a769b11eab908ff51c049192e839075387920436a1c4ed0ea724e91a3a2048d90ad424c7921c9528cb6147218584090cd67d8084a946f314635ac435d3c5890ea77eae4439fe21de621679a94ad10f2b50e28a952b617111131e52252cab2270f4ac364a13f4b3fc98a430b2e298893a0bcc98895a0bf44a92b42c8642cb21414952a730ea4893e6ba5c44fa4f4a7a9713079cc69653c94d5e2623aa1236430b2824745092256d050ea6a524f51352de707226244f229691cc51dae95741e9f0d12a9ebf444c56d2e5a5ac89d5c948a59950f07a787520e872ae831145b14989194790b232ff262f33e8799f44c90f2929113598bcd168d50843906a52048d141409f41f448a3616266a7a1c5294946c4de68b628c5216950911652a2358a8b1724aa9c879fe455252635d859f6222544aa422569a6d12a7f899a4eff4385190e592554a7d13349d0e5186322c23d6a4f9082d9f49922d2a8d80858cac39895a0c6c589ac4aa648c8b19582329ea55e6738da9c46ce64ad234b82c9e73d28e2a8b7eb04a094a4c4e250531262993e87fd055a059a4a328b23a94c1c4396a4cc2c22c99116a598bcd423cc8dac40e236ac54f1923295095a369f24e622354eb912a4088311b439cc6353840a6c6b4c9191353ce571541c79c8c2894b1b45a85fa2c443a849fa4642d23a7a2c569212052b250e243d1b1ff07439234ed1b43d62a72168d92746ee227c819d89da3c58a6ceab51251e8a72b52e58456d44f226cad5a86b50a661acd)
(br 134
(k 8 13 0x20a8d2848f24626dfe9f12520f09588ff203230f22067a46c1d3220a8d0da1c60e870813fd0e99538ff2027f927132fd0ca58c24bf23033c8cff84a5c7e9fe48ca5a7f3b84c1d2a09512a9991c0420f094a93549d0e4cbfd5abb12350881265fe2a499132951164f932f7414be22c41a9c2c53647ad4236834990ea90e24794e990ca5a9fead1517fa7e953690f14e286521c64612b4f85bf41c4a9a59562b64e4d45894240bf4a90d69d9c656f72125a89915a3aa2d1e2654eff4b888a5445aa4414752ed16b10929c5212852a4c4952ecad45a64458a92653647483509094952a8107d589325a95a2b74f20d424ed193f49b4aa7e0ecd2628e843bf44bbdd07a784fa4440a5c4ba0e25c8da770748c164ac5)
(br 84
(k 8 15 0x41e0a14a597ea543fe6221e22ad11908753cc4a57f840c65154860ee912a1e6ab47905464839e67bba50609526cf312aff90ba53212b88a548389ba1638c8d077e8829fe83a7c898e244d07a4bce2aa11fe88ab47f89f839072171579ba5161d28da570f1fa23dfe2354241dd283222ad53b343fd0743897828f33fc5d9e7072627ba0f112369f9312348195bf428656284e983c154eb9107908ff8a895bfcf7889214fe0a4843a5138abcc88bdd0525698bf516c5)
(br 79
(k 8 12 0x1418da844c612b91722543c92b3b91c04808b98488c9d298c263631495262558955dae61ef31254c612569427488ea631162bdc84a662866d14315319191431511948d7309a6880a2a2e633099dbfc3fd7625450a351929214a6b9b92afd6691111b0116a4451b0520b19091236624753f0c679cc491d3cfafd5c843dd2ff1021bd2afd11d7ebdc43cff4ba2b0562cac405fe405421f5010dae92c425c8d83a557613526f197f88b20c41a348a9d29b4660ea12124d5197f89b4660e956683e91a5dc044051b312127b83cd03238089b14d197f9b421282d0ce22ac3eaed1a43cff8ca5ca599a07d3cd0c3ec6414c63464fa8d5d8669bc66ad537075c91b22282bdc338a129a66ff0ae9f4a29c51a50874d152a26c3e91abb5cc1d8b21)
(k 9 15 0x1d2991e63e87d8c8f317699748830b241bfc41c14858e942e0ef350b341f6322648d8091911d79c2c3e91b0150b047ba0a0970550b14157015c901232ff5d8ff668c519a5dc248cbcc368995dc06463152715653d770f24a2e612a7c2c8ca02ff10979846ae6027fcfc176f38c846ae603234b94346c92c2c74a6c3fe0a87b142643691b55132e931436901316ba7d7f85d10e319f4186baa7a368a2334d0e969a872d23612bb2128c89b42d0f102bb0e685bcdd2cd838ff04b97693bcc939b6324d52742eba286f3286bb968a1bccbb46c2449cb936893a16993e9091323ecec53cfa4cc2c3eaec8b46c05822ec465117eb345da4e2edfe668b91fabb336466d1fe23288bfcfd1ff05628408bb0516240c94469f4948c619e0a799bd7242c8cbf47ec459a972328893b809194444c956bb232cd7ea94172639691907d85d753d2429ea8a514b92227daea360222c6328aa79bc3fe235d2a69da463fcc6bb10f9e9ef277eb065695)))))))
(br 127
(br 90
(br 134
(k 8 16 0x759821b4bd3ca4c3c8e2750c2608e28d0eab1085966e242cd3ad90725e32899192327d165de3e485a5e0230ce28112e758389d438b947c8796092f01a588b3ae1e9913e1c51624c9f69ab420c9f698b1083749eec37588b18c4c8669c481318eac34b8518f29960a84409622c59a24c8b10695865459d68122a26261455d68d5ea9c1c5ca80879498794f8673ad0758921202991d6b1096a43474760e455d6715e8898e31d11a5e8a31e5330107b9c51a58932e560a6c458418ea9b23c26c713aa2d6229c4b5f252cada333975a3c75a85021847cc043c9c428cb23ea051a3dc1c4fe479b43ad4220ecd38a047ba0e8b03198701a59019181c4966d0e2eb879dd32cb)
(br 124
(k 7 9 0x5ed147b9474d19623493898592f451d36166129a9689d2da27e9a7d98a843dd32ad24634d45137859a73911a56cd6262b44695a2970b4ecfb5d2f6420d389a3ca124e57cd38984d93c79276a39b9f62b01)
(k 9 18 0xc679ae531414878aa8b9a5c1de6e923a8289e4b846c1c50c8d9b010ad9883cd5750cf5318a879a5dd24cc3cd2c4ba46f326603352b641d0f748a5c1e6219a6d11e9720307aac2c798f34b88392ef39e83cc75838754b93ca3a694d0e22c543051d59b191012e6862e63201345dadcf5314dd4315464e90cd848f38aae43de3a8c8f791a2b019a84f5173512f1934c9b89bcc5a6ad12e4ee6a4ac25ce28b8cae4808b936833b4e2a4560e9b90a7c51a2632d9a4de4230456a722341b51666a05e7615c83c9322cd0446933210b1a3481a0a421f445a05e6b99e84cce48993751c76621723ea04b88ea9f14e91a3e32e4ef38c8f320493052cf64e0a32328a8ec1cc1908295973d08fb08b6a64ef4b8a9e44cd4b4de2aa31338e83aa7679a5c79c1c3e94323908633cc47a0452e661d66e29e468b11acb8ab3602ef23a8781a6424083cd16a726ce315306320e28d07d1c51a40cec50c7d91a6260cac18d9a8b09793e624f483a2a0af154be7e4f3e9314c809e51cfe2a7d60a6c9399a9889399a1024fa5c860e0fa810b64d89e669c62a07d8aa3b4b43d828f8092140445a9c90a4e9b21e1a4b18ca03311278c92742c9b90c1ceb74af49d9275ea123bcd30a35ea6e3a41cc14147585118c7598c754209936a0f2156890a3aa11f412f21304fa9310725e7a29b5505d4bcf64284a0a815c883c7c93c2426eaa9693598887cc69a14d505372742e0e4bc85d23a44d4972950774c9c11ac19a89b34d3598c4c9a8779c9357b84d9f434c9b3ecf60b2320e4b87d46899568999e9231279e861aac1cc15ec8602e5)))
(br 105
(k 9 16 0x15a3e50747d2acb12e1468123a9123e9572ae44b9214f90710f137cb141624aaecaaa7a7ab2d3e12643c54358ad75b14889278e8f59089ea949f296878ab2dde20c9f246286424062acb7c8ad12e518eb4986b2ed0eb9729f447e0a242875488313651a0483a1dca0d6877789ba0e20a909f286bad2e63121548837c863869214550d475de87095869f26f1369f6281fa869311230d486ab5322b3f4dc1c4d8918ae83a6c4fbac9e13f2ba6c9f8a9f420e83489462b4834f89e93986a5af94a9857a41c7c92a970f91224bc358a3e50720f0d4aa1c8f17a43895319f44894a4b9bc2427d10e716288f99d2a9f5dccc21c43c2c6b2468e8ab9ce429387d235058aa6e0220f014a82c3213cc544a8d7015687cbd44dd3f011ea2046d80a3c4c435c057a40435c85caad242529f248c1f4c72183a5576143152a4203278e8a12b493a4636c062aef09f13ea113ead8a83bc8dea24707276b59b41b67691a7e032104686d1f6bb0120ebb90891c062af965a644f90d5891e2655a294f910e15b21434c7074a8ad254568eb15b074ac844b48713f3b58c34f96588d0e2488973ac21d770790a544868e21a955dbe45d9963e5214a85da347ca54e248a7d8a0613bbac5d95a970635da9b07097829461d4971fa9158835a5d0e25c91c1d26247414ab957309)
(br 130
(br 75
(k 8 12 0xe522d36b125445890a56e55393a464fd4848cc354213b1907195bf48d4a838c34e90eaa10f3459d63ce569554b0c13f1990829e42f514f1954919090cad4ea986b348aa468c84b612710a63587db8bf484c6418dfa46a544594ea99582344f9f59b19909090a18f5029b2a484bf5cab903eae576235691acbb26e0fabbbf99c35d0e5614220d4948b0e1a5c438906c354888887bacbb61c343a90641d3e23e9bd7430cb5772116b37a221bc639087d0d66fa089f8485d9d6531d68f61cad2ac5)
(k 9 15 0x4dc044591d4dba43b94e45874a1a8d2a656c309645b348991e4a88f20c953383e92a679b89b464a921a8d53aec24c834a95226e3bd2c612a4b650484c65214d9375db148c98a50a0211a4e88d66c044e8a727d9b192ae2ee5e65b164229cf52e4c526e32d4e4852b61a8552728a72862ec8b3e86b50c7d4dc0455522a4a3223602b913790b157a0e580a641f602bd0a1af6027a8bd3e8cd86a9c9089986b2c469fa54921658a75da5484937a88c31f50990b14db2318a29cc35089f23b370a746853aa59b199087d11e8c89ba1c043ea8647d43999012868c9f54eb92422469261b157a0fabb286bd28454a86b972c5430d419683ce92a18a8a730e322024063262c542e4a597695a4cb41434aa44b1a4a2280ccd7a334a730c2a5226199a5d848b14cd1064692abba885dcf6233386899a6d010b629d362472d454fd45ae47e9725892a435524350146aedca2845dc3454886aa59609f20cf345a850166846c0446a55775105ec04f3a58b5a35762e6822a450b345093a4692acb2ed871923a2669b186cb4f87d12ac35db16430702ed7a72d46461532b888a950c54c86921532b2424f552c3508469532b1437288d2a657111ca10238a6d7b1d74848d155ea429b14ea908b1f5ca5e888af52b46d0d7213620d4f331064a8a953aec54899aeb2c52d4248c50cb521469434ad2154b0e1a23a95a9d0909f2364229e56b90a92554ebb041a2c4191a9f509392ed2a0ee8d20d52c38c8c34650912b20eba11a29af751cb5cdd075d308791868d5dc844a89120e9561c340d28361aa44d867419073789d23490a5486a6e1be929161af58aeb))
(br 80
(br 97
(k 8 13 0x31a16c148c49e1e6092efd13d12f4d87c047e99a1cc61a69e649d82758631d4f34bc64878c53f63a3a49514a75d2ccd19a978c9713cc45a5e6a9f12e43c9ca57237e8459070719a973ae320ee1d43bbce261dd9b3f8aaa4338eb4185d3351641ceb19b154085d2547d4f92d474ea08d66c640a2830fa66a7e32e926a858953361e0dea59f42d68b28b363301a687d13e1cd2a8d13ecd4c860a2b0f0ba468fa4588b8398222d2f1979c8425b073dcc641cf73a9234c8a689521e5db888319d02631ee23d2a752652e2e26312a9960c342a5398989d90857cbb3d1f62a1163f32c869397ea66463dd4d2aa42e729598c7ea4e47cbf897318ef4b2ab21859d65af9)
(k 9 14 0x43d234c4a6c8446a1e23647153f51d1237c885be43e5219bbbe2acb2468e9238a91525d0f1df2390b34485159da561627d22a8d459d622a8c9f42e94b2d0e645bf5823bc8ca2b3b14b2b2424565a242518ca2d9a21cf325479902a92468abe59611a5891543a2c3e90e398319e65d21e8745b049584b18c8745b3406321cf345903199087ea055222b3748df2cbb5a9c588537ba5e4853d3f47ecb60e40477c747acb47b92afd4b9d614643b9443bbc9789b3388b1aca69f8a82461a951073992e20e6b8aa7c25d159bbe454a1a0d69f908a6cddf26162839c8c8695225c79a03077796c3194b2b246838950f23ea7d2e3bd4a6b23a3bd218a9214750d1e715968a4c550143480c1c83bce468b6690d29a7ecdd2d12d43886d2d1326e96c84c6ef0ef438f71ac184d68731b94909fa256739681ce469921e1a951de7e88abf5324551a4751522b3721b0f43a2d83332428a88aa2e3a0c68b969353bca923ae51521347d72843c4ca377c54a21ca77a1c96a545d1de7d4b8e546457dca235df1575821dde4fc54a6be425cfd4553e44d157c9bd8a23af54648d25a465fa95087969390fa4d88d45bce2a1674ac651544dfaef0fd89a2af90aaa364208b439468d8a90f7e87d8eb95820d69f1de812a4a69e68b1354f88b549df150ef2d87d254a93bcd63f477a6f15465169708098c8ca7e561ac8ca468b77a959a13f190a990bac669df0106327c8cbbd4a83bf4236323144c8f3354f853a34755493721c7d26e9977c5490a3e1529cbf62615a62a7b378abe59741))
(br 75
(br 140
(k 7 12 0x588f34ab04bb1063be7618e5645838a5576cd1fa668de798e9334c60c2c52e53e25645b355252c9e89fa5ae4458facd778c105da7cfac50fab9162cd90d043a92d3a4cd319e62ec4ab1495ae53e12a27d734d09f5c92b2d2744ab364218266a543a90eb186c243149d90874a0c74a9d520de611c46911e11f3540438b36e233501a698c47a1a21a7166886c1c668811a461a6a3e42750bb9094d95bcd2ac3)
(k 9 15 0x38cf5f27288d90ab4aaa0e8f8a741e1a95152434754ab0c0fb014351a5887d4354e3d446c04a4a9a90c352ac10998690d504aaa1b2121b015690911a9086b77c050d4ab3450ca2454a74247e13f150817293f099d87d1caf711a3eb34236029088d84a569a12b090de9b13ebb069256862c6623f53f3ea2de6b909f29921839150ef8ea2a90d36822549092b4d6185d95af90d69f09f9d921504ea9584b143d45ccc414d722ed8a4aa7e6a1ee425d2c51864c4c52e5fa314e988aa4809113a9395050928647c049aaaa9ec44c695958ad0f35ca345cc2c0a6b946a7c3c861c9cc6858e917661a3d1a9514e3cd7261aa44a8de2558684b1642202951314ac8d80b047e898bcd4e1024fba4b12628725612a0ae5ca23c468c6950958494e11e909c4a74cb345388498d2ac109584b1466895a428f4ab0e1b0f18a136e55c8839ac48e0e9b4a8435de3bd0d4d4c612a6b4fb144386b4fae44366a27d0d62aec20e6b3352a5c89f0d695628f33e50d4d9be660e2b1242308e2ad22286a5452962176714a87924288a1a7156b348690d4ab043bc8d29843ab429a7e8610f31242e983ae5161c4cd0e2c13a49091627c7166ab44884798e567989d99c918684786327e3f493a4438c70d5d885a0448e9274a1a7166a542445c45693b3b35976714f84698c7510d308e2870c238a7d2ac510b0c72b4a862dc4a19224851a5306131a553eb9848205caf72c454916394c6e916223d0d4ab044690d4a9d2bb1622a49522cbb38b354e434e921a74a9c2ed3e256771ee74a0d52c50d2308bb3884dd767594c859d68f1770731886d0c86c1c42dea849ca7ca4286a3cea47d2179a55872d))
(br 135
(k 9 16 0x2449f122549dc548f34fbdc54a9c1f4814f8bd48829d1ebd0875c98a9f08f27c879e9418ca62a917a9128c5432cc254976668a9334ce14b33479d05969f3b86698c74a028caf54e3f47ea132b242f50959ac0453c364618aad0f34fae427d96b10c24ace64d50b46696bd2ec2ed4e484f761aa6622a498a32bd0a78cc8462976872028ca1acd8a9b4548b93151940861b9461aa49f288a92ecc513a549ee4ab0cc612a7718af73a8c5438a75ebac26ecb2628c8c54653161aa66a13e511965d99a30d52639589aa170172a94919d60fc530eecb529824b462d04eb304ea4f5093f5323f466c643acbb4a8953cc8aa65963cd73354f8919b4568ad4cc542b4b93162a25576eb306424248ab2c4d52a58b34bb135659355da6462976eb3061a1119ea331518a74a326d3acc15e9e484872bde6213253bd6422e4bd1e44fb36023cc85976434bd2e516872024fb345d99646443cc5523357a72901464b5aaf3113ec5909462a31490bd42566b0112a90c3484a1a29e32196c517aa730895196e9549194850114f0d5d941404a0c649a9194069b2166cfc33602869435c94130d8b150e95e84350ea75d8f7152e96585d9969f2f58a2a4cb2ec8b5ccc4da464e90aeb2d16618cb4fcd41dca74a8e919b194069b2b12ae5529114648c88798c342652a4359662874c844a94f115e9849585cba6428c890b2c4ab0e1aa92429589584823d2aa721e1abb121434f243498a1abd3150f15759011865dc34c52e45562280a328690b9390d10990a1a875da55828d)
(br 140
(k 9 13 0x27462890ae4c53a9e68127e950b933642779f458863528a55d87d5c99a8b14a2c443aa4a566972262968818ad2c2e8818acfc918811de4c6a6334a39f9f62a5108f328fa1f4e9b59b57aa71620ee7521e1a0ba36d2c51a74a53141f46da5ae458972cd4f8eb1cc9690d21c86c1d9662d2c4360e43aec30b352b090bb5e93f5489d19a4f93aa9288a6a0e9521a4eaa5d62029512b79a04288e940aa54ac308a97266a7e4226cf32e4cd7783064f2b25679a7cde22b3712b2b8e92560e304cd3bd342ee4287043c557225582f3458950e979aa477952b91169da46246ef80865d34a548e56cd1e6808a23a4cd3689e8fb018aaf423d0d548715e85360238af59a41ca53ac3ec8d0d4aaed4e1dc52a9c539440ce144ee53aa5d22a59a0eac129c336424be03074ad3449e5630642f311522ca4a7e1c46990aee0e176959d2a72889560af586102a53ac33b044ec9da1cf39aa7c49d7222ca69e74b49d823049f2557648d0766c8412abb60c36128d)
(k 8 13 0x1414c43d68244cf798bf496a7a569ea629133de62f90bb2f55a6285da6453bcdea2b53172c84a48bdb094d227371373cb2e821f64222c7d3343be8290bcd722eca0bcd8b15121568cd19b215c8909eef96292b176ad161959e6c520e3090260d54314cd2ece24acbb3cd023ccbb60d252b090a755e26176ad3141772f6290730d7a4f908ad2f4c5132cb3c8bb4ac810e35105da64da18755212bb83c852a2ec9b17684a55830d083cccc35e84361261828d74fb216088b2ed5a1829b2e417265bbe2b431965c964779f23043b93e99909f4659830d3c85e90929d76591279e95d909f4348fa84c352a425ee4f477883a0c85a545ea9e43551094a91553d0c3be7a176a70b665bbe2a1165d93f071165457aa7909f59b01))))))))
(br 119
(br 121
(k 9 16 0x50a664f151f28ac4c32d1583881294cd226ab929470cd85a5c50d0e4551d50c1d160962e845c4d4aa12f54f2d13d9380c150bd6434729c4c93655c9e26334668cd50c6c93c4dfa11d4b85999699136659f64e7924e9507d0fea19387d22d2ecd808a092799c842565a9085b1429b93be44a99a908a596c9b0f2cb93c060f23147918c189a0e1265b1024ac047e8952c6461fa8d25d02c122abd3e89712e49c97609f448c975c87d294a3a1d825ec044d87d4f5724c49e9859626d7b0799883c848f20e3eaf64a21c9710725e422e90e8d1fa1647d528814b85d12a89a9542c1296918b12371341af54f1904ba4f196089742c4ba2c8eaad7224295658a72a428662cd2ac9e850b3662cb1662e4e644d52163314ba2dfa284c111a509323151655c4c928bd2b4a11024695649b1445ae682117138c89930445ae642790aca6b31508a58c1a7a2cab5c90b2ac4c696205352a69e8b62a1ca093292925858a52343ea84569429965b362a21c22e831314e12b232428ca5d16b92629084a90e83132ab9ca4e0752b90e8b2ad2ec10b19881324ad04ef470ef27919250ef275294123290881a09e4504fa954bb2c496421427d14299988972cc919064c51a264814bb2e82cd7ac3c8994b2969724f0f28a8e88124d73079090b41ca308d20583138c92724a9e8b955a3b2144c4c9424bb344bc2c8c849d351d9088124e83078a890ab489a85f223481091873a5c868e48d214551d838932825b2ac4d87f659561f4b39ec8c4e89d3f91f4b939e4a391b5388c96c2dd2cab93a8c11b21a381e52640c9c59c6c2064f15a088ea5d07136498ff2791b3602b5)
(br 133
(k 9 15 0x11d4548aa1c4b8335368d296972bc8c4b8469294a9cc932b91d485294c51543c3c8ea2a9491b297154390725ca5a3657918970c13c9214a52a570f58da2a878785d15c8708a8db21a6a1a8eb1440511484a1c551a2c4a38eae55620f2321a988ab21deb2d1424552d43cc6498f907f154684bcb48ac3d0e4351510f98c851d55b144365acdaea2c334c222a873348aaf4fa254b13345e99a60a1c2f6968a8932559a79878a52c50d25a43e9690b14cd12a66862996953354a5719a9318a4dcce4de0e4b596874b8a50714465a3cb14222eb5e88f2424b622952958a2c4aca429565985572519622acd5087d254aea1aa12f48db2c4551a50b36462028a9eac1162cb131509eacd87a647c9d619b015282c5d68343cce2c66e5dca2d5cb1101ab8cecd4b8cd21e9b88f19ab32b68e6724258c1c97498a38ba529dc58a5d5643cad40447828a98a3e964fa391909746957451828a8ad4bae6af2124a286321333798859d5c978689325ca580b34aeb5)
(br 85
(k 8 13 0x51cf707bc45d6405114e5f2951114886d52b04529014e8873dd224450d4ab2c4793a4a927455117c92d22238a561ac520286843e22eb21a4b63ef94a8f72c421e02a50f948e1a9565891be44392e47c44a5093be52388a558a61113a391351c2e90d3f4f3235087ec3c1b68f1d11da1a2695931a3c444b8a1d1c7725d2a3f5625adef235c83d4fda3c4ca39fa2963a88c3c51d1a898a12e91525cf24352a44cfd2d7117bc8d8a8b1014d8fd4354204b9ae46f54543dc52c9e3a06d939e6470106da389712a3cc9e470d65a641264bac4589649392e7108d25d9723868f728f2709749cd6455273c9ef2380891c05f2b5)
(br 79
(k 9 15 0xf9659d71f02859b1d808d388cac94a3a8c96b0714a8388d2858a4c529474cd658419970d2731d12a45931494fb1175c3c8aa1a26719838508d6cd3ae1e434f743c87c1e3a0b9358b975c3c87c96235321a04ab1623258387ca3b074050d5090719a5e8cd7ea0283ccc52c972f4cd83c96324051147c7ea02254877cc6da60a53363619b1b7bc0466c1c86a0ef95acec41cbd419d620c792f4d62343c9ac83a2a83658cb4dc1857b0718af715a4a8956597a790536286b2545365a5c4052a58b4e4a12a58b4ca117a830b92f4f2086a5b14b94b8f722acd509ac468f741d9a9b046bdd7aeb05320e8e4566e4cc469423cd2ccd838a297c530509d6b21e491929ad2ecb3e886a844b9426b14a8a8f55152e79142b112e284a2a35ee58880a22f741c97454f2b9097284d625c8d285eec520e46cf741c5cc051a1f4b9202ad4b93725cf741d42cd4584ab4c4d92a8d26e234ee0c2a18392ecb12e48495468fd4351550b353217a4ec8dc75153c93719c9766c0466c34474bd05ec6e3acd80bdc4059a8e8f71e68228a98d2ccd5ec1d6b23)
(k 9 15 0x3061af918a658c5308fa53c443f50d4063a46df24343e60e86a9e5aa10fa41c83984ca5e911097889f6821f43ea5c32d2f01928183118d94b2f42e94acd83a0d4f1912529ccb8884b3accb868eb3f4889119cbe47cc06363f4a518af989b4c838a722e262f4cd9587927244552eb8792b20eeb69890963074344c4a595c0486a26f95a90720e3364a19a8325d4f1907d29e22315014364e3f5013e636d30b1839198692120ef73360244df2b59d8ad20e2a5ee8d15a9722a7e9ca41eba4a8d31e4b234d627d0b14b8eb1524bbdd1aa708890790964fa22a83a349745b14598f716252a9d063f50f06d5393701468808fd406829296c56a028b4bb34838c52ccf26984450146bdc8daba237412c49b93c1cfa15a4ab4d322c419a712d8cd8d90d75a354ebd0f7484b1839312b5f244c98b34b08b24dc84538fab186899172811e49d933212628e92e26d1b93bdc5694e598b9b0936cd80ad64693)))))
(br 123
(br 145
(k 9 16 0x10f14243d86fd24a254c37e8ad08d38b16122aca180a7c415013f5422022ba7182a134323a84bf5720b9a0bd5051494686b4b88d55c258a212cd101669c480a348483ce126f6090166bf4a0a0a182799be12c54a855c4c62bf4669630554cac7aa0243d010f27f21e80a347aaa52a44c54c1493827a2d1b015090114d4b91b093d582425011073ce1280a5c8488d25c2360a84bcd1642482d74aea845751684a34b50eb46a5d3f430f541516234f353aa44d957275c90922d4d12b050a92560ac3109ae92e509114252a2570544552ab097558ab8888d25c3092eab849092b22763a84d560a9f62c84808809c441aa448bf52a11b80c9caa89f2467aa920e9c83a96eaa98bf54211b0128a7e879cf43ea13554051a95018de71341e7a7ea85820eac3107142fd988236235fa2a1209b84a36769f1396195925630c253f0512a468425317ed5d060d250bf450a767244c7ec2656ab09888da0a2e268281dd3aab28298a3612f362be41e68d494fa23499808a4a4a972352a484fd4749b20226dfa6f23a7eaad4252454c94a191a7ea262ae4f0161907087a5d6b4349c1425aa6e0e89c74558ad4d8ab93c04548b5a1c143e8ab3289f2ae66fd5cb941f2b50f323f1d38c15362345589f46a4b113f43e93e488a8be448d268a5454375c152a1f229c0c238a9d261c53f3d88a355a053d551a4955711088d551653bf4244a9236be223557e8a70e325a1c157223a9b14e29d861164ca6ca730c8e2e4a719a4ab0c53a6cb20e63955d31ced1309b90c9ccd3ea343e916164158e27d4dad45a9724aaae02048c7448bacdf052264860a27c89b0e228d1fa23b514860a22c951728d88aad8abd)
(br 85
(k 9 15 0x97c3486a4c2a642728cb16a8f86d1c2a5962a58b3515232e1a72c4423e93c35865c8adc458a334445d2b92224852b87b16d62023ac344452a54b151e25487a568fae5e643d2b13584a4286a2295121828911d61a1d622a92221de1e28e771be56e565a5c21ec5888fd202cd3141ea7797a26a99591123a3a62280b2dcaa520a47e2286905435422d70f11f888a987d4489a0ae55c874cbc8289f5150f24622950e987a0a44d2547e22b95e88ec3d0923a4bc87c94a097b3790c150d62baca3a6a2365e51d2f8789923497c04b923aa17290d038c35015aa3d7ac10659c61a16a9b0da5a94a44c86cad1acb80911434389527ec4c3f4a679c7d2707ed06268692543622cb24e4989188af52a26b134345290d226fd37b2c13b134366a47dfa3ce4ec35093511a4fa57090bd0e29d4f8bdaa88b46c447994a4e56b142f337830a349d3f61211a9f1fa7588d044ace22a6b59e71f4bd2b37c158af9)
(br 130
(k 8 15 0x2e50119630e670d051e86b9499e72b0b98f92547e1a10179b2c3cc9fa1ae49db164207d5ca4c6691f5cbce574d172187114758a122952e501a4880b0c11a4ba54a16183aa4cf327c975cd0c5caa4475864fb164251c8ecbc5450220e22498bd2d4c54fceca1a3654d9644676c386847d2123aa179b2c5484bc86867eae5cb071ca5e9494349ba5f216289517a72952b9498979c44693337a549793daf8a154890d644dd1d11a1ae53e3d446911a1a544a5214451a1c511a1c34a19431be1aa11214a9ea48438c461a50aa48e86f489598695925e6f90b1586eb09f8689b3e8f30c28d1e66f4a890a36022848091f4a91f50bcd964351f12a50aa42863efd6193b20c1bd06c323651c494ff599d9334eca3cae129f0c30a1276b3418f88192bcd8af9)
(k 9 14 0xcb3147cc1c629970d1f286c2439572931074457212240cad0720e9dc458a9f21223ef914a254e940c2596f321a2347107586aa5961f3091d31122294a770d4a832ee220c9f9dc458ac3242475ca4d4fd3147eb2df22428ec1d3e11d83c849ac04939019e9019abe586065cbe0ee512e75c3486be44ce1a47466cbd3b83a7c196a57e9f223ae53e60ef324220e973ae1a4c493c1c18cba24f473ac35f2c396a845e82e63b0723b13728c1183290949f5833b07d60cbe1a4c426e963ec343ec04ad7c8f92364d63b0124266c246693551c83cec4c5011c5372fa5c353e12f0d3e498a0286b94406421bc8118335869277ca85861170705ccad3f0913e3057b01093c760ee515a509252973580be5e6b523675850ca9909cab94593529450ca9395724d5311431d62a2c4a572eb0b9316128e92b3154a18b1d838b975d4d3e236771826b3ac5e907294eb62a2c609d61732b19aa71728b468475ca86d2ceb3356a9318a485725096a3154a22e0e0fe46952b975a7e5e3143d425d2b11a191d4458a1d71154c847584a9d747838255174765848942c58e85f41c18e96c197c3450dd6222eb4a8a5bac4aa02a5106a909545a5d96e508b658496229529ac540435a854a32c41942a91429f038a34a96292f50a2e6228425ca1254c74b6087121aa721a5497ac51ea848bd88a55d73561884cd412ecba184c6868b32dd32123a41c3f57331458a525c3f51b3165b95e70f))))
(br 131
(br 121
(br 114
(k 8 12 0x242ad23e90a54e908d3788b5293f27c8b65a8426e421be4e027aee42ad242954692747432e4f2150c8c24aa95c98211d50d0c8d22aa94580fb31469744f6429565c3c42626588409262e5174312e9b28a8e8b9496970b12685936205972790885885a4e4f2174ad41f596455132931d5091f14154cb51d2edd247d1d2a48ea8290d0d0b5cc144cd722943eae44088154af44094a4ab050612acb13d4092a22d0b2ecfab9095a0b052e2544ab2c3e9053a54ebd1414ab051a29c4750f410fa5063ab90de23a812954e47682cb5091d19727049d2c9e848cb93c8437947909824f50250c4c99c1438ba56b19)
(k 9 16 0x74881509133a4cd87c5430d4230dd262845ca5415c8b93164b0512a749425050906f66c048aba56a2622e63a4264b4b1093caee1e3a495252a0ae454503254060a24f0915a103094acb45492b192329694342d198aa8449ca5c54f27483fa84711013fa4e8166ad416b3b408cd50874aa49521666a865b05a4acc3153113685ad62a09326e4eb5809330df2706f89c5444e2b498c941233152333325a11a37b168280cfc204b17490b4a92328b19999010deb98ad260abd12a56837902cd2ec23a89a2d9aa1748cb109a3a6d2709b74cb484a3a11d809728114d5ca4e860de2e526b3938931458094574a2c4984cd14deb385d2d6a08d98a9c40926b924a5d997270b9a18b92eccb93c2497a8e2e6822e61208d5cd0ca94589526481212939e576e987893a549391aad24e4d91ab909e2048d6683c99a8b11abba182f6673d93c064617b450cb5563a266cb0992d4ff4966a842167d66c9451596235762848d6685e84091aa166a2c1f4b566a6c46aee8619b2f4fe170124a24caca3a0e2b5a2a2c4ba465396a9b15246aee8623b4949616b98290914e4aacc12b2d84a2c5ad474ba2a1755255e16c3282a288b24e8498c50e1298dae9a2cc9b22e7ab909d84a3e9892711b3150b2c212814b90909584d1c84c8d1abb2621366f0f2932062a13e91a0c655489196a9b938952468d5daf633212a226e4e4842ce4f25a586596aad061c9e3e42d2759a54292c34c61630e4ea19688085dcf55b5111a14145c4e12c50c52d8c54c52d04f3e98a44d7b3d4d88d5dc9e461f485a5490c044b616a124692b160af9))
(br 124
(k 9 15 0x80a1a950c254b2c4aaec4594e137273e95a3c90b203274aaf44988b5682f49b32ebb212553e5db142b4956592627c2a64a49e12879d93b10d9da5586183250914ab0e1618b451bc869278095a629e4266025698b210b34a462a167ea4e75618de3153e9591a5c938fd4390d4b61613e27e46fd1330b65848c8745ab4908fd486469f6292113b4f6032718a48616939137ec8c91891cf5fa1226f21d2185a4f2d61a848095a27c18280db696934d90102f64b2f48e0256a4cc3939254042b65a2b50193cbd131555095a2f6032185ad442cfa27c911852a808991bc7290b50a1c25d42285529f6583f6762349748d3e955d90d25486aaaa10a148a030b06f48d42fd6186f246234a0a86769f2761853e61aed8b050c52cd2a12abd4881f57a9b32c9572859a644d9274aaf6021674b12d488a172b2c52d66bb4389b254939f42634724ae53ea02b5315262ab2110f3118a2547d5ec9449872c8596990fa24e0250ad616d3)
(br 114
(k 9 13 0x8caf45096a52ce98cc7426d724cd9622a8cccdd7051765e89b3f474c663a2969b172eb2667eb2c2551abb829191a6bd1fa8c96a69c742e5d61fab996c1527470978c96a4760a24e7ea845292e24ea7508a7101a5a0c9788c6447d5247dfa2e45da827d266a5a9e3305438e925ca12d412b4b3a633110b98c91d22244683193e9325ac153f3b0b98c9fa3ac7495a8b12ac12021f4a78c93ebb2324650ecb4685b3ac8c86f7ea2c9e9d622dfac12428ea4e21ca713a9ed0632cb509430b9a5c64468eb07d5cd2e320b73b06b80d2e4e935a850b2c32dd66312565d4c254a52657675acc1f4b524a5a8633eae5d69369cbc879a62328b16ab3a58bd18c5aace4e43c98c85094f90546413cb34d88d26596d306b5e89917b52eaabd4dc9cde2e4b322c4597a1430565899235769f0954b8bd4d882a5d966f7ec8c8ea46404bd21da64745cc860a4147ea2b3721a5ecb5164752315590b4c65c153225c127215ea02d39292520b19242e90b9516430121a92a324850580921749bd6b0b)
(br 134
(k 8 14 0x27cc321e930c34b8cd19ac38c861aeccb87d1c27cbb8ca1e69cbc69c2c264a71630949884d1c5e9970f0952661ecd378a14bc3e871ac92953559849229512a4c942cd618831222859a12e5d9c4b112e9184a546199a2c612cb4fc8c8c8cb8290f2d410637a6d2b050a9252c58796a24ac582a4e8e13e49a232d0a7888b54f9271909192951a39022ee22315261fc9516b194fc1676048b152f4744418a54a568e3163b0f223190864ed262a6224fcdf05619254c49fa8e928a3d651528e976196b2d1871924a5ab4c4fd864b525488aecfe3aa3c1616eb0d35d88491129d0941c645dc1676253054b5092d51923a3ae535321e6696b2f15d4ca1220d6b3b4f843e9e49d6abd498b585846ca52f4ec54888a0d2a51c93c7543190bb96a668dc1586e9)
(br 144
(k 9 16 0x284569434321e4760ac5464658992a566d318a698b892ac5828c518b054641d4ad5e952d397a4c88a5e0952e57b114542e622a98785ea552508b1f686b98282e62b2f8ca7c508a14690554850c7423440a862b0f23a2eeb24991d37c158a1965d8cb4f92a8d13e5dc1632c311569a3224ab928e834760b0b0934d9a649d86464a599a9b0d350d72930de1be66a1b0e0a08d61c3c5c986669770518626d4b49ad4878bb08d37902cd82d444961f2719661a4f199789f059b4c26d6727379860c32ecf34349cd38ea64288c350a32186950de4d9764593e31b351a1bda74d11a50cb9a7846b0caca7d9a50cd38ec146697626d6a8c899a634b24da62964da4c358b317b33d55366f93af64626430af44ca9a2d57b2314d668cd5ec645994b16b3f5eb4c13a50b365e2f4b516acd9fc161701252548b54657a25d192d56643c62c7422d7b1117a2eceb33462d16523163b474f8459d6a111d459d65dc3c132b35db4c52c8ea2c5cbae1e698bd5aa4c1373133422d72eb468eb06f45b35421728b52c9b5aa7e5e474629524bd47475432d25eb51d65dc658624cbd16ad313f61c6616e9)
(k 9 14 0x8c98685ba43353e4650f33586978509072d85bf4499861d2b9314a14fc143f42663ae911d5ac04de25c42d2f80ad4389415c87d80c15260a17e8a182837a85d31d23675c3d8640480b341fd1940ba425450b35fa1fdd32909b3ad421d29b3ad6b2f0b926602454973887d1fd4225c759bd2a264b519a8d9d66f40c153e34c34e3a85c540deb94f830d6a7122a4ba863a2e577050d35c90b08b3792ec3508b925c4c986a14f8d35dbf44b4d3948bb82840c148589bc2d86a134e3ae90b59d9272d5196189396b19978cd0b59dc5461c6e0a1055ac6c3a56b27858d30d39e869c760a2548166c6c66c243a92f255332791c0692b31a64a52517210f2f92b4e222ccae9f41bcfa59976888912ee92951a6859434fae424c8a9bd2213f48a4e82c58285dc144896223a81244d3a490f34e62b909109137d060a69b149193ea0838a7d2f19b234593b4bd235387919a8323466a5587197e89f1d68ec44b50836188edad3e49c45c3ea71912661a161d75d52e3a24e1e4ed0f3ac51e8288d2ca94f8c35dc15d224e49e5e85ad4d304fa6c6f8d88ccee2b05176668d3998b51666f93c8c4988cc145a838c660a9f9d893a2a93232829bc49d26b597905464b585cfe02bd))))))
(br 135
(br 121
(br 114
(k 7 12 0x2cc3b92e59ae4c130c9188d98898a3460c669648ca5398b354860a9c54ba428632878a88ec645c9525892a8cc942c5722c583314ba2c484e98fa322cc4a9355ca5e4b0b0974a9135089395450bf44baa572ab24298915295422e60a0974e94b1909acc5214693ead09f4bae4ba505214652729484a5d2a4c437c542ac54a7cba234de2168cc752740a5c2862a29c9d4f632464a18ea95d2cb)
(k 9 16 0xfd3150b0a5264b9494f2509dc459767e91f4c6169708f20c4c8c5619b4b3338a0c4c1762a7ecc47aa6455c94ee4948fa5a3a64af50ab66855a832574cc52ea9116829317e85c98aab42cce282b93a48a9fb3118b253b91d494e924e1166fa0892c14e946502b33049e92792a3315a9af43f662262f518a4c57315438a517298bf4314b9438b92854f1589898c5498bd59a10e710da2ecab4b8bb10eab8aae40817ad05093bb2c22a84b14e219b15508849ea79142cd658b542573574f8235721734162a3220cad2648d98c557a102a11279289f24d72791252e61629d250dab94585c9e576870e22d57292b35660cda0cf445ae46089f2e54225c40accc18c85da7e82f5166a0983094acd423c85a54a99f854c8c58cc4c1458cd186a908d5c92aab42c4a93ecb10b669825e84c9866d5490b59d1cce3d4749633127a74a32177232ccc17ad04455317480c3432a64698b2dea9926259c945c8b9398955d9312cd9b093b8b919a226a16189f13e6d5cc548ab042ecad2e4f242c5ca2d42b34388493e4252abb10930d2aab32c329d24f5318aaae3d68e8b0bb4252a09532bd498c54e3350cb1728b98845b2cb9255ea8d074b364a3a66219a74c94c37aaa4167094564a45662475091733174c2c505ea2752d84c652e11930acc26a9191a6d98966a92325491546915296a391b315e81f632971318cc55828b098a3497548b11ea1525d98a3516cb03d52b354652e424f510f3146aed4e30ca7235231724791a50c5492925858b955996970fa5395a5c9d2bd0cb748f5919829512a5c8618de979283c96b25858992545692a49532975dace4f21))
(br 122
(br 134
(k 7 10 0x65a7c304cb4caac25ca750b0c2cea612abb32c931d6aba38711664ba85870511a30c46cc4da30c4ca9c53a856610ec32ad832f0d628499668a75894f286a798634d4f0518a61aac618772b697a185d9975d93a664212acd32cc115a489624a9d458d3446a64484b14aaae1323)
(k 9 15 0x3a461c148d8ee34d4f2f0fd458cd1a7398d977230993b9573a52f0b1164998613166b0e16334952864618692d44a5ce60aa907775956314b309746a54a9618ab1665488d40b0c9c822c6150ce53e295533719a4e4de928cd4c8a5559dc3e8734091a498dea79784c9273933493a9493b043794a19b6541461d35022e52d4e6b2972624b8b152aa45287740a4e24c4092637d652eb3859254c44ace4a91314c9318485c8792c45365a7c69a56820b350eb3251564cce531ab9dc2e5fa628fd315664c541368c1409524e46087123603595052a970fd34d2a54a9e472b0de618c112e60c2c4b94f233188d182a14c83bc8c58a5d56494a7264254b1458952c4cd4cc2c294eb97a1c18c874193146942c32a2509624941dd32cb98aad52103092644a93212acd85853a0499979bc264f2930a710297318794cb0c6186529e28479abd64cd8591b24b0b3ae5e87598b91434b9773d196b1156196ab256ce162ab0c65593295abc8c559d614246d34992acce2cceb439319b8eb2ad250cd65a64ef2f4fcd46296621c991d6172795dd4d3e26462a2d562642cceba094ea1618a9a7c4f92a54b0ca3acc5493e314a9618932ae8eeb828c3186a913546b34275563351a156a92646194e8d36cc49293249ca74995b438a761acc93b043e8874e49a98a21da75d3092530d52eb9789f22c2ed3e7725c37c9c1dc60a5e8625d57142a79a8bb32e4e27cbb69a6453d8a2732b53da61dc30d2a97a1c1431516334a933837a564e25454b152e0a1a195262a2c4a91a4ec24993baae4721))
(br 126
(k 9 14 0x1668b0a92ce62459315dcd445b9436982285670d1521cca917297458b31ca7d1669906f629728b1354363611b1333656a797a4c5c9762963621ab1255052823eb35960534bae40e30520ab9848670b984a5d9b2b0e24158a234244299c612974a8358ba244a6975caeea6314a1464166794a9724ad42cd0bb3e91a22d433197a7c729664c866a4e952ce121055ca5d162122f6632b19b0d53853c4c1d5054bc249592b97a36b317225596e514e62895336022e4a798af425e5645976336362c4953349765c34de19b010bb3e897458cd2570584ae44b9762365dd3d9a21abb84a542c505334fa84905334a6414cd3f8a0b341c52f094ab2d3f230b9489ca5e862973273352a2843164e66a56822f45ea1b1514a314872c662a9131959012e45ccc66a4c61abb0c58ea5d1619b0d28466a553219ab93142944f996970c54bc8e56950955cb942c59a17666a56470d84aac88a5282887599291730572825d152a52b5ca034f16331459014c89726acd20a24ca526a9566acc25d72e584c2c898b38c8a917a2855267196a7105549394a53d4652a979f91130460a47410b3294cd9e8b398a844a8952853e42d67019a82cd43391665ec544be62a91662cd42cd0a92860a40440a859a1d491a230525282a23094aa5c89a0a2f59a28497105aa9bd2aa705497a4ab362327958cb25e89c643590b43c04539522ae4e46494a473d4ba55ca21c4b98295142cd0cb898ab49ca7212aca5d2a26495252a166c8c4898a4a8a7468b350cbe1ac3)
(br 128
(k 9 17 0x873944aa6a305155e8e9255caab059a74959a895728b3254cd5eb0c2428d34e8e234486871507facacd870514ba1915468a5accc114f159a8a0c5472c649f88697b598acd62648453d0c909ca5e861b950d43a3407f559dcd622a8d2ac5087727c39a2d1b4b086a9c8f46aed0f3598853cac29e568694d0b559d653190d0c9597a53643196685ec54c10ab157355e85a90315176c1868ab32dca6317614ab5559dc16b2113a3c96b35436965dace4f2f1093b8955383cc24a70974344bc858608b6193e55a5e9e988b5159929e61271a18cb2e41f4186971deb284d0e42869e457c2ad2f4328721a7a262434d43612950a7908a1a9d7acd46865a64bd17252aac5597a4ccc5091092acf218c5caad2a9710922cbb4aa9c4f9863c8c311b094ad5e6a3944a93e264955999c264659be2626495849dc8292aa76982acc12ed2b0d196e512abd17613250c34bd17a95559dc3a9325e8750ee9935976b393c8c5c92725d8625cab24a25d874d668a69b484a5c4bb0cc114f9f9434bb342b46d5c9820b92b613574ba2e4221c4d52192abb27256a68951e4879ac24ab84b8993ca766a49c82a5e56c3061a5c5aa4e5625ca12d642cd5993f13fa386143cc42d64327166cd1825992b355e89aa5c4392a2d566286954bb0c398952e4b3a58953a4536af214bc24598aa96ab392828566879ac9dcb0b)
(k 9 15 0x27c8e8629e66a26a7985acc38a32254ad3a4b98591ae5186a388729d478e86598a7729e470d062c8e1a2330d0c586aac8d3690b2ac4aa35ca11a951a6cb0ab24da6b9186255564d50ec5ae9844a8c315661c444a90d3cc8c434956189f2ad73353889a8ab90ae51a8c8b94844a9435cb961648c21e6ab34342b51624d664ac858a972463b88d1750d2222ea1aab157234a9661114d52a5cd0ccb4faec2564ad8a5d9969f1522a58aab10995865c75cb0b4b8a90859f572e58a847509a1a369f1432f23a84c2d6617b4f29c48891d44e288b0c908b51c56612e7142cd34a8b3121859a67d0b3a59c57a54511083211665e9c5532512b484a961a849587d25ecb72855d0c30a34a942d7ae91a612a5eb4ca9498234713b92f432a53e34c4b9093bd0d5617a4b5cb3749616b912630d522c284a82930e291b0e5618629d2c339bc3786f48ce44dd8624c6f0ee2ecdf5392d442ae8e5ad4737927415e8c30fa498a1a2d095582a62a5edad873717a25cde499022f68f2590b14929434a8b50a92d51e62c955614e930a9908954894b25ca9388a950d6586176495527728662a5c4a9522552637a9e460cb94a428d0a758aa4928dec5a3c35d705)))))
(br 147
(br 121
(k 9 13 0x5ecc4c13d4498a1378a190be41dd425cc544c5155e9f30109d629ca554c52569718af94ac240a4966a18ab0e1629c628a92cd42c37e90b1ea4aaac5390b52d314f586a17c8c50cb479d29718698be4b384cb49ea6216662942f98a8729f29b06f3baec72a42cb060be53665a847c8fd4a8a14caae260fa50976f919a4a956bd0cd2568233542b380853686aaa347aa6244c9562be4156b998b94102cd2d8cd25576b384c8c182e517a256c14a9bc7284aaf4df330a15989772a56a717a44e562944ab05cac37e9234ac51d4148d2a06f4a90ec350acc30d418a87d91956bd808c1097a6c8448d2ab31662054a204ab5cb9613191d20fac14fc4acfa26e4660a9c5589596c2dd2cab8aa3e0224a4652e91923899622347d1fca5535d309728e91d290c949297209f2546642518b907f40c959a1e47174c244c84b24cea334fe06149b3452d2626e47213e8990b98e93a2e59a575213ea4cf20dea315542d2e52d1ecd40c05662b43ec94478a0c55253e94228c7959c05f2b5)
(br 124
(k 8 12 0x10d07d80a6c5386f1e55a435014aaf48695a53aecae95a5db144a8f50b323d2b250a4a3d2ac3859211869591a5c8d94f858991018d9be461bd8a4aca5a5713043d64ce4064652e5b0b1011bc774a94143c6d86a111a5e8a5424c3203414794148c4b61a37af48691ec34a889d053308f958919d67227602c350891a841427589d044a94224c973c91aa0cac4a88d2562691aed8aab0b34c852acc9543886a55562cd0d1325991f012168086f86a5424e460f325859f57a42d2524b1328250ce4425414992111f1355cac46d0e2548d55aed8ad3226618bd26ec185861c4c2f4ea95c2e621d442ca7409661a26286c2c89b0d425683ca4c3eb0c55e1a08facace4a24b4b519252af239085991e3ec3492af65f0b06f8583eaf52661897c34afa5e8f55c4e02b5)
(k 9 15 0x89cbc4261aab0ab28415590aad32a98988d9bc5d8609de12ab86c8c3a5a69687492366a655219a9986884cb4a110e40932d359c2c729262ece597872a944ab05861970d09b32e1a9117a86aec4ab964632c4ac4aaeccb8cb0c4242461ac34a8b95890d66c2d2e46d3b48c919234cc2c122c18690b475664bd1d8c8811d4b312948c3646c3508bd255411ca8692a990bb919232232b4a8b972c248690d65843aa58a50888a5ca50ef234ab0d56fd18619ab32f466b0d6a2cda630c3789561aae22182bd394b324c5e9ca59b0c7291b5e9661dc86acd86b50b57289fd04b55eaae5e264ab1422d532304609bc25d9a6098cab30d2a1d40d665c4d869911a508cb4c92aab3bc345a8cb6189318c774c865a6ca12545752a7755b9453866c6cde2364f255861bda624c9b5a956bd132335262849543586b3918bd14a9a9ca5989aacd86a10286ba9532cb32f5320ab65b94b3848951424a97a77142b361c8c4fd2372856b95721f4995e8bd4249959b4c34e7e918cd3a52e608c12af231822bb239cc4c3bcbc2652e52ba5ca4fc4cc8c3eb04a584f60a3d7a55d250d347aaf21132408dea312e1e4408f26b1f526cd14a0c679498a5a3c794cba490a62564acc353592a472f59ad61701)))
(br 121
(k 8 13 0xc555c54454f91dc598cb42df21f30b2aceea16196a0f50b37a9f2a16196b0ba38729f22847c92b0eef94fdea956196b0b4bcb4142997e81de275719a978ac8c3954a609664852e5a88725c2865e4389712ec14ab0dfb191592062a18af57c8fd54519919635048dbe4b30c32e8cd2ecdf3f1365d8cd4c85097587572af233b8a12e4e5176b313d899ea2a4a12364ee2a1c48aa8666c5acbe50e2acc512a62aec55b3466ad42edcb231524a9966284ca5576f91024c90e2ec4db34deb3a3899166b51965d9563e53fa389f0e2b33e430dd25ca4aa9ac9745c84dccd3f243253e93211a85ae5195aa04456c63e66616b0b26e7e6f16a928f999c8d2f05)
(br 124
(k 9 13 0x4d4c5759dc971d65e88d07938a64ad5d99c759772f20a7e8914566e41494a0a954bb2c65932848c132d2e26542132a11219284ac8612c51323eaf60a06f60a1a2f6627d0ce32cae37a8431ab56b0b137658cb97871185114252a0628e29591b2d2e4dc9521a26f3b8ab2d421f4952ec4a95950b2c308973e91b4cdea06f4a84b46d1a7184b160a5aa7c658cb858fd42cc522a99a5aa0b2d421772f42c32c32c4b4fb142352abb9da175923685976282a16591b0714ac258b4782a1c628869fb291d52a2a44e9c486877396169596848c34489f454bd427d3ac52460bb1b21d0652d1b32cde121629849112232d3e48dca714ba560a097859f56a27a89b2c959967598a7e94c27a912e98a4dd050ea48cb61605d48c15fb710755490d62921073ac88f7acb6160fa25d23057ea5443459cb6167eb0542c317a5d89111e659c61a264c314a4db05ea184999fa89a12cb0e232e167e87721d52c3052a1261468869868754838b0d097eaed2a0de22a9f4cb2c3f4ee4d50ec3508792129511a3ca5c9593e4ed0e0e230a54a13795128647052ae5da721be0a888a58a830a349d84d043f452c2596274950c261a867230d094fcdd8aab)
(k 9 14 0x21a72c645a865a5e3251da69f16a12aa58cb0ca3a228e8952e53e18b4786aac475566996a4b8b5598d31025892eb572c2c5c9968996219caea5aa6a5d2a19c18440a352a58a5c62838b14c14a9de1a34c8d25ca888d88a545cac5cb230ee3949f9b90e3946f21cab23684a7e8e1872d4250d12b84a1661b94a389f1bc84d1d56172e5858a942c549cb6b1ca6f61cfd2e12295a22ab30c0fa488e240caeb288a7c9d8cb4ed114f986e58ac1430d23548d313e66a56ab12a2cc8c9a69595c8e1230c2ed1ba3825d768da7d873f10995c8c438b926434e56812853e264a928586b3829472729714a6090546460cb52f09041cfd2b61aa44acb9509a6494952e52eb38585992e75a7c4cc2c75982ab18223250bacc143875a8519a3894c650509547c2d2ec325a9988344caca52a6a56132386bd432d2e12f19888978293525443af556304b39785e99cab2ec86a5c8690572b2e464acbb21a2550572b2c32d2e2cce5414af0b119415ca8712f12f118c911698cd19a9b0956991abb32e462232b0cb91b960a9f3e872a84d31430521a598cd5090d143294e52b234c8d3414ab0cd2b92e3343892258a5d561cc9fa5cdf2325a294978ca0a32c66ae46692e9591a7c414d38586f2769734d3e102b909f5cb341029795a5646b30cd44c6689f4b8d3235760cebb335569512ecb91c344152e0818290558a5d72414255a69f16234d3f235db96124fd313045989fa550d2ce7254a8486a3a85a5c20d13216558ab5da54ee14228596cd2ae1cb0b434cb3a9514449155a552f2312a11b2f08350b3488a4660a54ee21a72b04b3438abca51113e729773d0714452a44552cd4bc642458a48d2a48cb3508b34382864688a5488aa4b31524452ae54bc1586fd))))))))))
(br 83
(br 119
(br 100
(br 102
(k 8 12 0xf791c4c163313da2f0f07b9393b1fe2c6764dcfc91a768bcb52e25273a467b878a58932dcec9d9edee1cf2f27eff2671703dca67e1ee67234584488759cbc3993f4c516e70739d933230b39c8988e6e748e93178dc3422c919ec8721a96246631b48793d91c84fa0db1d45d1e4fc45949566361ee7f238689b22c7f98c3dd1b4983ec6c368faf74fcec8d91b45c5d6a24f3b22c0de3da24873988745c6d6701)
(br 122
(k 8 15 0x8d9cc4fb4c46d4b79a2c1fe4eab08ba2e660f996ced4b1569ea962acff4365a7f29639b044ec54cbe1ad3938a591660c042a5662aab5cbd830d8d88dc5c55a36608a945bce1e871fe22c6096655c9e2e0b392891a96b39ec06362643daac9a88dace7b1727a928b330632f38787b3e455a5c810a79f566a124e912361be5a45d3553493a1e324bcff9cb061a951271b5a61c491a72ab4587b5482543d9566d47838a55432d0439ce9225e873fcab9cc358313226253238691723aff4ba4e1170d8d8a922e1ede6971317995d8ea2e1eb10c10daab8b893aae3a48ca0a022ae6317878ab45c3dc8cc18987b12eb1049d4b36cc5222452eab0b6559498bb061af7)
(k 9 15 0x44458c344390d1f49758c1c4383ec35631b2364cc808e71b09e39c3d0e58891a2f0114b25d57117b89724a8d93346cf78bbe452c4aa7a738d89ec6c39c5def0107f1ce3618c932ac9e9849727a22497569cdef119da949ea4a1b556838b12ad258883de2e63276871232d926b10ca4a8699ee8936aae1a41c96a4a4ecb32568db4c4a9317ba7aab8bbe42ae5e4ee0e55455cc5ef111560f91b636559fd0e156974a91724c7b2adef01528f92622744ee4a7d4c60f11083a1d3a2432525e79a465ad54fa12f3cd1b4ea1e63012461a4c12ad2a25c3d902488fb2358860cbcab2a50f0d4dc9c558ad9092746c939272ce370105b34e4f0715a2849155c3d0e34c970974d8a4b4c69a367d48c356220f31097aae624f55b1113512e93aad4b010f6559161f41b6725564eab48c35ef1d2623cd1722f210e71d83855c75ee0874db4c6083694b4d53aab1f66226a9ea96a527a7d56bde22274989f5350951827d4ec9492aaaad08f4a95a10e3d9e6c13ecf5f225e7d21c1f4dab12ac3e50ea9051989622acb14dad44fcda3e4a5a4e892529388b9c9b556911a6458f62be0b74b7b8a4aab1b69cec4e52769cbd0e2249b08332927389294e52736a4556c186c4c4365a26c869a47d909192c44dc843192a58a2e7e4044a9630d1f28ea0248d5f52c9522eb121e1a8b9982da1c4a962971552ca1a4a883c34b14ba6c9589748e7629696445014348ca1ac14a8c14ed4b439ce4eff)))
(br 92
(br 80
(k 8 13 0x1032d11796c6416289bce1e4b5fe21e69c4c93a1cb1276f783c7443823ad345cbc9099b173ce0e1467b14666a2c0a33966badff1523a19a9722c2ea8e3223290c5c3da371d1218ebce1e08d339232d043e46673d92345dd6cd0853d94b1d89bd42043de2e91a2b5d12f43b9413c40a1e9b213e86990f46d1545a1c3d88b83c84f746869a3687069b9c9e39cd32ec848c9a673a8c9d956698ab91bde3a29a90c650f08b0fe63908b32366c041fe89a9a6311d66a268ccec1cc7b22e2651bcc7b93589aac72272d30b32965e39e6b1b2723366b0f1fe34c979d8b39793b10e51bce671910e519ee43ce76693b1ecb325cba34c8b117133dd4b1db88919f425f314e5ca855883fcec4b916631a64bd3b4d6361a72f45a1c878e64b91945899c6546f34092345421da673a471b09f3cd531910e938b133487a7c3e52fd)
(br 89
(k 7 12 0x1f6428a8ab48c52c5cf37ac3c34e3a7990f888f31a71d72c1c6991d43dce48d2708ed0d0f0f55bf411b69a1e91d544b91755c644986d55ad50a2d4d325c871cea34088716a73a8ccd44851b9c43b4c458a33363612697974cd9dad4fb01)
(br 62
(k 7 10 0x2443cc9e24280c8d9a8b0a31ee2e7f8f710145b364628de6971e643e3a45c4bbce42146ff11651bce2a23663236f32768b9e763045c8d4b31c844996e02b521e518a3147019f87b28d820b8b34e63cd46fd8db9c318ba589010fd41e5e631197ea033b4989dbf501738a3202e70ba405ee5898e2e475174bd3b25e406765b22e454e597a2d0ed3)
(k 9 15 0xb51d71108d79c5446bf48a91b34dfb4921e3fe2a39d1543dfa21475b4ce708b528f675a36233d10f34d234587f22d5639cf611681234c1116a511a7b9ec047fa32464798915591d0da9169c4c919e70f7a8812329708740843c65626d11940b05fa12f7ba947e89136b042146d588932adef230daeb88891aac93860c665e91d2c48d9a7bcec5a9a6979e6336471b80891982fd1ee21443bf45590e6d6083791a55bde4634cab75c442ace734e3a87866ad4d38d847557274eccd91c04b3550b534e0e878b534c79c3e4222d2112e5a88ea1da707048b352e28d6aff8a818cf391a5cab0a38e89119b1d8db9c21e368a8872c63ad323a2ac8aa1e730f7e8d3484b10974993ef711b4893e7f8ad7b8878791c7b95628d1b73852a4cab11d83a1da659888911a65aa0466a428d0e7519ee2d59a8908b1fc73b1891234b623642651fe25e91a2e9634e7648e3634c69c9d56471278783da8dce2ac2158236a1da612655a1483a3a815a87b8ab49d3b27c84459a687246cd4696603430f71262459a1b562fd12618cba66c06462c5fe294809ca7b8b8465fab17984ba4efd24f012261fd0e1c56210e8b79c3c2146d88836c465ef75584b9463349698287878a32ce7310a449554896c669464399636fd2424391751c05ce4b46d47496a1e22c852463a4bc52c5dcb07085224ba1128736c047388921444ced263dc3951242923132c55614a36a14912761b4913965e4710a529650efd6991d454428cd44c056a43c10e8b87bcc4b84f335160c6559741c646cd21d22fd1a62367589e91898d31a645c3d0e10e6d22e55d8c9f22f0f7bc4412383964a69b5ee43ca6c8d9a22c36b4d0e19b2343ce72e25907f22e0e554da45cab3cd2e6990c051b31))))
(br 96
(br 127
(k 7 10 0x4a9ee4e7327e5290e8b08786bac0fe93d2ceb438eb1d695c64f6a3142348fa3cca52327b4a88c9ed461e71943562971010e552a2cba21a8aa327d205461cb0d58ad44552208b8accc1f4bd99a8e02e7)
(k 9 14 0x43c96a1080a1a638b92f11186ced0ed325a9ea0287a2a4944e8db01888f71c48ba5ea3a228786aac6988cc4448c05561bc20632f311940646b534cfa2032312f48aae1a11140636d34bc4065eab232f3055c05ee0d33ebf50d58c8e629b0d37ca1e21c72c4448da62c48773bf6623cce722e7eb4d2a4b41f50f1524e9788da1e873de62fd5088743ce509b9392787bcc2c9ca3ccab9384b942f3142e59dbf63239cab22c2ae4e7391749e1e8712e93a548787326c558a13dcec4ec9e46f780a9486a4e7b90d1f47ccada60fd434fb0f0f721b0f9194aa13d90f12d72a1ea110d8da2e4e48690d88a4676d34388acc44394a2730f28cfb19022d03193ead443cf613945c3d0e22d4aa179845c3c50845cf4faf3445ce4644c6221e67294148cc5fa8905d116a5245faa121e4d94748c1b5a71148c35571320e50849d230d6986f29486ad420c43b961b192221ec8786c3c21d124953d3e93d495f22c49113b54d2287a1e1ad38b850be4aa9221ee1f0d91898c44f91559184a523429a44c83894329429561e44455729291394f61e96c5c89a4f111632348c3556eb11346da622686b4e5e21a9b3ac8790f4052a20d0f58d3449ceb87a64879131ee4e52a90c3c4853949d2a7bc0542226eb10d58a5cf7419ee4628ceb202868a52027b918a596a844b6560f72380a5c598c63ac90963273d88343c3e2e4e51728e9cc4cf712d89896cbc93c8e1a9111934e4e7bc044d53d42921938b32430d10625c7a7b91c3d5611b49e4696c5c10e52cb543130fa25aa189873106559034b49c5052a49d02977ec641fc973d84b1431321d164b5351b4599432155c3de6f5))
(k 9 14 0x1f3170b186b9c989f22c61a27ca212658c36764044842163a712c65f0d55a6c8a8a122ef744df2a522a1ef3b0e258aac2ad63230b59bcab7b9460a3379f563178688bbdc55c4df2eb08b1171d15b55868eb25c45dea86a2d4248ca10eb94875c6e468bc343ae362a4f68bbd61e51d3b2767590d45c8c4fd3b75bfc3ac19dd69f3d9464bd171d6ff1fe435d72345a8441d0d91a2e19dfe978c90f46c5292e22cdb1912e8793f4589aa2d0748e370d7390f48c9309f13f3b24e4fa3b237e9172471d23675a7e1a49c8dcbc9dc5c8d91b9d87b93c8e023ac1ee53470f61ce37231d68dc5e1ea1598e7052a2dcf1712d7591928516ff1fe7388b8b844c6c96a473b4993b2142468b22e91bad627d0a25988ba467d75a853f0d1fe0e6939372f1372325652d16ff3187b9238da4c19e367ba7e7627c4ace67b8738d916a58bc056acd10f21b1b739110fe4ec3cf75590f10f2631b86b9c7b886a62893faac28e323ce1e45410b3186c6dce24c988e24b2467387bd04b14996d6a7d898731ca80a56a37f8f923b492233d127475fa7fc6449e02a287bc063b5507fa8e3246dce1f325465015a9f4202ab938872c48d2d4e78d88aad480b9d4731051a0e321ee7f5588993147636a3738f728cb15ac353621f313fc8788dcc5ce21e46906712c632fd23687852e630f919232cc591627d13671087c8cde545fe49a256a1ed0f04c91331399471b73c3416e3626dee237233fc51a363211b23878236b39ea628505b454fa8d1367104dc8cde3dc91c6d267fa256b0166898be47bc450d08d8892945c12671669632308798a361b0f155889234547bc5d137c8892342a9ee8586aac4c4fa8a848e27317c8ab126f728c224de4f926cd10a4089f24cfab186ad5d6bd))))
(br 127
(br 93
(br 116
(k 8 14 0x12d04ccf61b231724a8e74c96b210a8c1646888e78e91196896c4d1d7292f1229ec8c489032d8685eb9c4297ab590a6c4a90d9184b57b117d90d48425b2f8eaf5ce44c38c3442c856b351ca434e54b818e1a4290d44af56b2721e8286d089a2af65a0712049196c344cd0e96c44a09072e53196c85ce434117072146d4f8f7215aaa4214799c53e52886a5d2a21c814b441c3410255868511ec41a067e14481969b552535315445ac9c98cb44187d36834ad48383c84428fa18d374484292a69908b55e40859e9a56a418df6b29a87a5afb3883e9bc8340cfd7b19)
(br 134
(k 9 15 0x2248c9f502b508d26d0254512bd0ca44922a91172f61e24ebd7d8bd73830d12bd2b473aa491968630aa48aa51a26248aa59211248aa60a5d0991ce7b54820cca991d68d1827d5e83786f1fcca9b1123ed82257051071924e95bedd6550571bcca9120a7d9ce2d4bd8c9f502a329641d7a418548da2a2a93da5e8d878890adccea29915144aa60a4cc31c9c8787298e4f2f7d841d3f3b107968549448d45cbdce4b52f4cc2c93121f2f4b4e2a915248438cb51b190992228d729024b4e554c9d92870715a90e39cc90fab54f87e8e2850a8bece738a644fe0216a71a8a257acd0c11c532408f93ac93c1d0e4b50924241e5a2467e27f0784995ce09fb365a8c9c431a052e4b488a4248aa43d901304714c9174387b12e670dacb27e9da970731c9c8883dcfce229a6321e41e96876084fe0f0940c659225a7123291a5aa889748e42f50839c5361c46143c24a8a3243d2315d91c9d19909f51a95)
(br 125
(k 8 12 0xe522e728e551cc488cac84c8c88880b948728e2a9b0cd84901828bd878f94ae224b4988f52565a8d8bd448b88743dea4b5238284391a2352b3d0a5a1e632d8884b50ead10eb91ca8b947318aaa44061e4062e22ef30bd80902a33362a11a9512acd28c43d0e5ecbe23350958b9077c85199a9ec5e022c6a5cb479b9479a8ccd8a8564f331b947983191b49a6a56132710540840ad48d22e874f846a8c4b50f49d1a8754897a469fcd4534c193a5b1704fd34e215c48cd2674684699cc72b4a84a99b0f038a3489254a39f9832714620e712259a4acb57b19)
(br 152
(k 7 12 0x192e509b5aaf45a992a90a95a88b9e6a91e68b468e52a5922f48516b3549ca913548c34cb4546d70f8b8c91a5e68d9090f17ae72761f57ab53265e5d1354853e1128d5484b6228d5e89aa429f12d22d1aa913e448ad9831747af61e153211154650f97a0ebd7388b484a921296be49391a1fc8aa2f2744b959287034a3448515464f6b53241fc7b9fb9d521193ead40fb3f8ab9d7aa3)
(br 71
(k 8 11 0x242c9243051215aa1ead11643d524fd0f21e82a5c889277cb252b3d0958b8468714a9531713f1d64896a7e9513f96aa5213061e23490aa60af5083d2d0f908b59a85e902b51024ab264e45d15484cd0ce2972145e7e2ab2184b24909ca0d3219fc145361227c66af43d8d225a567f0f46c041467d5a9824581f67e1859ab54f8829ec9f1928710e8d54838b3421ccd38840cfcfb1522e243053367f0720a2350e11b0166a24c15e9073044093f3f27e839d68d27e236568ba5d2b19)
(k 9 14 0x90c250520a2056a3351b1522a829fb131fa82cac5a895c24f94851aad21239cc98a9231d6b9828c90f64ac16274914a7c87ec8e0a5849392246d0438922ad8a8cd0f6b949e433d13d9184a97ae706d5c94ab512f425ce2550991a1e8d9a866ad49e92ac993c041a4a54688d4593e3f46d23552224c15e9211129f112bd668fd4b4849825b25a28a16e9b011c59ac92923d8cd3694a75a352b1917a39446512bd829213e4e51f2cb24272bcd0e08d908898ca7cbd668b7c4482c8c84a023e44acae228d10f8089533480c861239e233520288911649115e84ab25cb2708d4a972fd08d668cd4f85b0da66b2444656336428d4a8813057b192cd54415fa11acd8c865b24fd0c7190f6318ce8d4a9014f49510521ccd459054f5022129faa3014aa344052a2567b271053353e414a34087119c972352b198b85a8829d66746a7c7aa7a3251a3250e234b966a2c4683f9370164a542343cd0780b252b270c92344fcf641d1acd458b92d45a90746b353e25c3d88133b2483a352b199091141487828d6a4852f19ca382cfd3615191cf5214551a22b2327eb593c04a88953351645458cd24550321338851c480a43070821a602254e24099ca39f983195e90947483a4f213245c92126c90a2a8d80c15ca7d))))))
(br 94
(br 117
(k 7 12 0x1352a47493f8693348c28e733f4d844c34e924621539485239fa6c54490cfe1a74aa5070520a214cd26c2c58251c9c19a711a67e544caa986838d85318a9354c52b4b55588bec436a243c86a8ce9989554c419d6b87c3487ba6421cb334ac95899d14cefb15533ad6a1c3e228d08aa8e620e35121e8ebdc26c87a5aa8a2ce2b10e2cd08d95a3a2c48141a8e1a48c13f5138c35d2b5)
(k 9 15 0x45e4e733dc5a882a333f419cea30cd468b5499062d5ee262414cd44a0c9192d9890d20323202c17bb9c40512174b198843582b193ad4e6414808a92361a8cad5472b0a312631ad4485eee78083ead5ca4647cccd06146e72321f48986ad4246f7468a3738cd182735ac048316ae50e720286a3298a365e48d3122298a368622a445014c5126098d1f0fa58b120a435013f5ce5abdc43446c0646174b19890d44466c0531449830f16a7c982a39596c0e590a0258ad64e0cf330c15ac9c435068288522a7d5a91d2b50173cfd4621a9f83995542c06470503ec843ec76024051d86ad48e91d2870191b9dee9b13d808b53061a8a9011d2f38c8953a429b1980b344051144888a1a4fe3285222a998a2a465825b20288a323362a22ea1a5e872c48cab6a187172ba6627387886a333f0594061b2724e4b456a032786a22f921a8cb04404c1938e511a8cc067f1551bec43431c4666247019f931254878790f28c80c1c476a24350123ae99a90f8c9444491940860a3e1e4d519809940fb0f4788ccfe0e9f2b5ce2042c483b361a888cd8a8fd3a5ce434e926cfd82ccc41e1a8a9157d85c9d2a916251a6cfd8283e974a31522e50a3e8dab1112288fb5ac63388919c46d58b36333f0d2464fa2a5197491958c3d06043879c4439eeb912a21e99a8b114c5213e83ee670125f0f439843a572a915a72a0240531879471520a8ca2a4644fba64288933246416428ccfca19f71580b351a4040d30f38871809150e331040ae33f8ac64fa5d08132840a33153ea8c10f4749648d074f9c61a2a50f21e7d8cac4448e24c5333988cac4fa0e28534ba45492b15118e1b1d38823a719fc6562296630c68980b356a8b))
(br 96
(k 9 15 0x1011ea21d433529a3250f191f61630f162973ac478fa7da8e324b45894719324fb7a83ec651321ca311d8cac5171712b969ce49df688893c3c509f717087cd52750c85ea19449e8a9a89ac3d21a6a8449e2226d2790b26022121e67b21c93b268a3edea9d095becde5092e43c4e8db2764d3414b177d9423cc4d99d2e1171709724e7331cad932d8c88ca5c879890c7418ca85fa95093a2f2d7d9921172566393aab2d3f5423ecc97a891a843ead449cfa1f52790a2ac922afb80be44869a445150c988a2b6d3e8324ba88cc44a9224394aa10a321cca90ae65a2d4a1524388fa0f73190e7d6483dcc67d5a83dbdca30fa8750cc63a43c89843cc61ea17eb9449c913187b2644d9194b4fe6f4a8992043fa544ed024c995460a272a6d621321cafb46502a30913187d3dbdc328e538ac418e1e26cce729171026348a552e3dc16cc69514622cba4a8f7255863dca3254fa7b095a78957da4c1f52a991273ad228c85b3ac8b87a1d424d52724c9b0694489b3e9260dea582cd35f65540a8c22ce24dac56a22c973dc4a9467b9fc286479cca39584a962730a4a04aaa37d818d2a730992aa8c87a472113f4eebef73dc9c205460fa8b588970de3d9fc1f6426767393a96634a87328c8aa72a5a2d0f1908b5884fd27408939dd326551831a5c4852f3f0634bccca687daa89728e7e25cc7274aa6d930d)
(br 97
(br 117
(k 8 11 0xf73e48a891334f786aa4879d2e509d235ca107195490d13e7291954ba446552cd28d3498a1a1f650c359a121469430d4a92109f3fc3450c75d2991725091944472a5c729524ba34a14a87d2844b9423951b3121f0d7b93d2841652a4fc644a9224b9430d6688ea5aa13ec142818e841cfd3f1974c5c4892a4f9ca3949f255433f890a7c953951a4fc21542334714ea7c4ea56323949090d879cb6b02dc8d19a1a0e39486c3d2b3dcfd5305)
(k 9 14 0x1c4ca953a47d8a92a854c651d4850da88e91e695968839f2954ea844883961a848f941d3a632228ca1aa94ab24404f3a58f36590d232868f980a5472a2ee912245e02cd7d84693b2107da661acd2328b919425f619b492646d86a55927f0fe4c4a15491710a3ece632cfe9f21a4062a2449d1f67f98b942bf3131a2e79aa4ba3f4cb0a697a562749f9fcf6e505b1ed727a9514861aa9828509ea80a328d1cc3fb2c3990632c9fbecfe29aa0c65123d50d0e6464cea13daa59a23238952c914aa11fa54871142a93dc8c48c4ccfd9623418e333f7d9fc31a7e50d2f0713dd35f64351748c90a2e435333f6596d2b0f0714e95252d428b9e61933f1724ae1e11a4dcdd2ba5b9486a1e484e54ae962430d122959cafb2867ea9828fb434799051f727338913ce5a1b4832467ea923a909179f853612fb93b95d21324887b64c9c3254248cfc20d0f324f62850d9592710648cfc86a330f7daa59a21b4d45d05117102634e88698d1784c0484a5a82a2e91109a1886d0cb610d21a1263266284719fc14f6484849219fc3536c90748c9869f66393886d36569083dcae0a202fb8bb9421290cce564cd3643c84c9df6f34aa5ca188d2665e19297192894a888d0c8290d64cbdca4e51d10a8e8a990a470524629a1febf0d9392144d2354b249684fe5b0d27f21878f9192a991dacf621a50cc679a5c475ca90a1b054d886a62a91530512a549f2a112a3e493c352206d4ac34f93f8f93d4afa970d1eb3154b2596f7))
(br 92
(k 9 15 0xf7122eb0c68ca5c46885758e93ac235d30f3f850c849fc1433ba52e7b13f3ae32474fea31057b90f4767e16a50b34b121c4fdd22d4a16698e6a1428714243b34fe3cc8510af710f8aa1c4893380b351a27ea321e9ca5a4e5064bac475b363223479962970834051acd0e94b8815a8f321ccd4689750cd436a625091a106a33e858a02419f475a859b1990a2c26dee22a8286733632b57585a942286429a9ecf70a120e2e4860aeb3f8b11426110f46c541f54227e6d0519f8f72573f9199d1acd45a7c1f7155192114319758f343c748e99ec448cbd6a23a47ec14a32468c919455f7271133f4f70f3387b0e926d023a54b498fd256832b4f6971171213f965353dc3c45d19a692b45e628aa8e5a2347ea8c0f70f46a1c1c4569ee664448bc5505465d6cd458a0a470506382c5c988da26cf34b9d7217b8a0a5a7b2342367a96a0421e817487b50a42f50a189a1efd1430f6a1126504f6fb6693951c5409f459413da84498f641bed9a0f640bec3ed028351c643a42e903390fb2ecb519b884b68e95d24408f739465425b519a08a146643059faa41ef318ea2a90831c7517748fd28c1f62a8e84bc75fa8b22aeb20e2c52e1fcf6455d61fd4b2d5088b3ac54893a1cfe7b1262c4e93da5cb88fe548f37ea0e1e26b130ff1703ec9dd309061102979a87b93c84518a10fe939f67a28e631d5a824e7f74c5c2c48718c7f93c243f88151c55f622c9fa5c3d9fc44e5a908b52163a9b13d2eaa44e626143498ebf60ae5)
(br 90
(k 9 14 0xf744df209b8eb947bbe4fb310a345e6284a422262a5ef31485f2ad0e626e424acfb28a3fa2e2e287157cc041628b28e2e1f64254c641a47d4b8262714b9ec8b1f5ee0d28d0166768d34a054622c970e64b916712a43ea6d630d1d239887d34f39a94d4fca38c93f3dc7b9d2529633522a8d27e3a4b187c6443d2780875a3c528e6a18ca062e1629b214759017ba34469461c49b58a2c22c22ce2eb5887d135879278ebadee2354681868a33ac8090af77c91520b3d0f7568ad3250f8acc490a7e82c64798734fd2187ba45090f28cb198893234812a8afa8c49916b134c3552cb04b98c4492e713d8975884498d2607182c0474cd40e250cfcc61433f82c641fcf612d4cd3f3d9c519828890f6a112b4767e7131c34508b1869d214a7f2360247501242588e2c914258bae33174588c9ec7f07f3dbdc236022896250a2c28632eb4f850cf5052829087113ea19f921256eb14238cfe0b1911713f3fa087b23642e9028ce49327d4224c9fa888325c4ad0f38c164207b4b9167158c3552cd)
(k 9 13 0x20d2e711ce9690d50a0a7e819d4241bac22e675090541cfe328b086a567322d421428b0851b50621542eb8ca7c4188f32883256879c44995f418eb1d65b489961a25deaa904e62e9592a4fc65d62549f1cca320a8699a1cc2abaca5336324d50d7ea2d422548aa2c90bac3f915459530f56b2c4b9464551607145ccc4a9473f4d81edee7f1178087322e9788a544b5094b9462129722e389cdeef90c68b912808a2434c210f0f2d6f719b3f38a2e861ec4b87d9fd0e6310990a2223cfb8087f26d11137011c61a9593849e9296c343de2e898f743dea21c1edee22d0e71868439472d08738a2c51cfe2b311154791549e621ec9921ca5c9e1b210e23e6c212ecd8684b4e645a1ca310e32e2ef798c455210d3961e91a7e8b10d394f64fd169712e45ce651c9c204954b946090956630f14a52cfa0da2a9f6721c52e15f3d9f47166cfd17191464584ed2b0d4ba6c4167a22f2d08b38b36324c5ea0e64b9167127e4d88bcc522650ce7b92e6d13648c2bc1ce625d163d90e9586aa562c9)))))))
(br 135
(br 97
(br 84
(k 8 13 0x4351124a4fce51744867e8d5c838d45218693d2370d50c1424a5cd0cb59924f525759648393d75a860a48d07286eb0eb32e2f31888a11d6acd452127e24dd6325972919675c5c4c5972f86bdc4be623362a3dccd1437b99b311074392b2916683872d0c72dac4c8db4b98cbe1a08343a533525e41e32bd1254653d758cd3dc8398c5e22fb11a4b866ca5118c961445724a4236529186894a349497a4c9944c9064b9c44697a43ae6622830514f4c6d64fe8f2909594c8c4a59a5ac439ef714be633550bf44c8c9256a1a68a10da8d10ec99895f262999184b61b51247218292120523196c924298a162e2628d046992f798a6446e628719a1ee81286a227ef719246b366227ea190c5e6af5094a43054557207190c14a0a4315928e5485138c850d3490acdea13a8744cf745c235eb21083235124b8f73db9662f3)
(br 74
(k 9 16 0x10d2b3011e67da030913a184814b98225cc10f640a7542f503ed2ef3848142cda69cc50a748ba5deb1917672909109a6a0e60c35f641d093944453559a0e9d30603271213ac90d660a12f051ee82c861a3dd3d889170a13992e5dd3c0e64bc950d4869759808444ca3cd922760b2524286cb61242427b297dc342acbb4451792860c5d239ec064e3acfb2a27bc34648fb86c2425c6d84c0445d2e3261a10ac125d4213b517dbd66a252fb252eb1112da74669922cd073ad42731025590764aec948f53ac42bee2e29b09395e6978c9c460a2243a52798812962e2cd0d0c121e5e948e579becde26a90bcc3ee52828fb799bc4a5ca4a50586d7c3d5828487b758817dc5d2e2429ac349ea32f3246212bb8b892d0d3d8687b2ee6b0111b3e96686bd4728f58b8668daf5445019a9174a61afb649fc9fa0e21a7f60a221833d466527993f534c141d1121c335073065ebd27a8cca460bcc95c14de27e3d87159a143daed562ac306530d25a94b9491a5282cad2e1829184b983475ad2394c3482a5291cac25d9a0f68525c31a75eb3550bf4212eb43890bd47a9218dc04da22ef514b191ea3cd1784a0436c443d67e9187aa65d72122e26b174be9a1b430a6647013f929415213950d1517aa32808f543501426de90c5d2e8d)
(br 94
(k 8 13 0x21a893f415597cc5123882766286cbe4e215fa21498a0e87112cd8c84c50ebb334889317e8cd8ca14cafb1e6224eb828cd22af313a60c066a3ec89bce3223286a628527427626c17ea0c8c8c11fa7d9ef0d3897220a7ba14404e2bb0729765e899e64748ed460a7b9fd121013fa243ed05928fb8c92733602404fd989c53aab2322624f8089f2622c8433ec90bacacbdce30d1117bae50a172fd21af704497335165568d91525f3148e970121a4360aeb3f901203212030521a3ecfd9893188a02875d9314643f889123a6a7a714ec059a8d)
(k 9 19 0x1fcc11ef1d1ef2f1ee9798cafa5e991f65d8a175a1c8a8fb6088abec60aeceb439192328abcc4257701142f590897106648eb3ed2e1f6f550cd4428fb4ba34758f57d9fdef171ee5d8eb509562649d2841b5768910a2ad3a719a88086d4d521989ea8693141df62626d5593c27485b886d55bac4e87ba2a7aa0aa14299a6706d1c50e1b4c6334f3414debb468a12ad0507d3d51a50b341cd3a13a717a88d5c88550cd44c92f48d430d7e88d2943f4f53ad4285262a5a744690144837bac8d9d67350b36321ea8d14d4f6027ab247a992bb262a1aac8dbac88992758a50dac97abec468b9558fb2aceb43875a367dbd49894b01055c04c242a25ee262f566cd42aa9d809ea2e4236630126a91bd4da4062a156829c49914346ae5d72115609a38aac8290e8d4c8712444c4da8d1ee2632f7da25930d3fa7c18dea7ea563d4f33f6361fa85028bd67e2249d989fdf61fa8510a449013d53a7f55855972850f542a841e67f55a74276022aca17a84ba85e65d9082a897cd5faa110ac1172649fd0e4248527a486029d0f54053a7f11142942fd828894041fe02448fb404e29d10193a6a26afb4048ba6af58c84be6a857ea859ab302462a7f5585caadfa13d60d644667a2448d8688d2adfb317d88cc547e9566491b3179845d3a46c044c53a468fa5cbce421533faac2ae62262ab97bf454cfe4c49ef3898ab08d8d87f55c049896660bf497919085276632f398995641749d326632f3fbec7dbad0e27432662890c19a931649c4a7a8629480a76ba4c50d429530f7173cc98cd5434b9fc2632f8693180a34809295c83ea943e95525d22c12522ade697ae662fd7b84853248c345653b0105d3f8917eae60ae5))))
(br 117
(br 139
(k 8 14 0x4447b46cbd0915457660a321833d88a5498a7a1f531262a92d6d38684a94a5c9ee32b12824d6622c455e6b31868b18c8ab88da3cd51988b349e93d888b92d4939a66f92829566cd8cba49aa3a4c491cf45297a549a725748a0c94a0a9f310824187b32ebf3d889294e432da66f0d39ca045a9515e8856094f66cd61af717234dd22425da3451d23a6b4c5c89f21cbb56cd66234c608b5305ee58cd61a27e8125aa54d633090a92326f16255cd566234b1658f733490a842156266acc9392146952e95c85594d8ca14254f648557276088ca129512a46953211314686f96b3576f510d3a4de265762232d50488cf4435775146941444436728527a86ac5524f44e61a4950d55ad45993d55ae5a705)
(k 9 13 0x9934cbd18226afb5ec44162a9868e916260c35f62e50d84ca45c97a4fd2510d9fc845c9665097b5b61b2954921395a7051726690e1165da357a17a8cad4d38e9090b59e8bd2d61af711a8c99a54c1e521fc4956aa910749a34749253eb4e0a4d4871354192d3ed1abd16a69c742f4bb8690d549353a50d7d8b984ca42ec9ea1b294851a4845b61b2916b25549a705a3a7c7493534e1a7d869a6ab91a69ac36121fc1c64249486973212ed0cd382825642728a19c57a412326d889270e5435825e9fc4d4878696621d7a4f9c45ab4e3a24efb17309106478c1334f70d0fe38a4e47a871d1725997a72c46be1112a286a4305a189497689c24f59a9c4848bd8685ebee224b45da872182a344a51d72a427a8215cab982b4e8eab12115f9ea4aa1af5d22ac2b48d4c9569512a163319a8b990a7c0932ada6b15a8ab132955d8ab1567f15649b4d830d848a91bc698fe9f13e5889f2557660a6434e4212127962c186aadea254bd27c22c855eaac5461a07d4353d37d457a7f0bb86886a7b515ea34458b0aa30d5a972d3090964b13d87b1427f4faa60b23))
(br 137
(k 9 16 0x8cbd45ebf5291527ec149890d608e534c3061af517228f3172bf63a82aac304f59a8c1868c90fd86b04bd459352027ec35761cc549ca5e9825b2823954a988851faa99f9831b152415cacb11580952394bd8c8872f4f59a8c12f5fa8b4984fd7a465ca86845cc4c1294b99ac043061af5044cc57a11331728bd122bb26ac186bf5572f0d3559013d48d202d320aa0bf4142f53a53255c852a0b5304f665a0a26a4aaed3255c043d996828bb3053234d3555bd4608bb4c8cd55bf61a22c45b2c7e9ee41572264a12c5217a9ed523dc93a6b011315cbf57b230a58fac11828b90905548459562a59ab515752e6222e02c986886bdc2e553051158c931304b99ac057ae71ea22d722ecc10b9988f560a2a51d071ea5c8fac1456328b1ea22c45ab572a990822a8ba9c6445458cc4e945ae57a29413d0a5497a64cc4c128e7b048912c127898942c13faac4c4fa4887352b2c5c85cc660e135a5c6582173358a843cd53d0a52e4879ad2c5091a3f48da59534798a2dcaf3)
(br 147
(k 9 14 0x14b32cfb19a23d0e7a8464b97289186bf42c61a7ec74728953360311af83bc347eaf4172777eb947aace8eab1ca434e52f4b37d8b3404fd0d386bed761fae5101729a6cb0b334cc18682da94b972bed2619b0d0cd5ea1a33566304a50bab972c049ea6212244b0444ae5ca3361afd21a055339a68514a2e4c19a9927f59bd5572f0bb9087b2ee1a1673119a2c4cd84c35fa4344aa643356686aacbd808bb0bb3b952599ec5d90d6598c2ee422ecc1868bb59a6424295868cd1a6338ff2f43452cde97c8566ab7ac8c488c60f73d5287b6684eb344259a8f1ca9e92a66a955650ce9244cd0e972a95963052112fa98c9206868718284a54cd5d872a94648bb529014365e871926094a950c986ac45c87b34d4ae90675588f294f64545d95e5a2cc59c053acd7d8609626698c59858b24c131bec285665c87f0a55892a97609ec25d926084bb252a27489085339549ea422859a7f59aac324c621a9555b2c969829092d29b093052a66aedeb170bd12ab30b90959eb05ea2e5d317296182a522eb93d8b959898ac4bd1624bdd2464a943ae4e6e57d85094a1fc90b05ea21490a5d72b3036a1cfe244a5608853f572e52f5564845892a74c5c4a9d248894a32953a54ae565854a1c60a12952f4439094ac5c7a9820fab329a4695a9584c8576f3)
(br 167
(k 9 16 0xe940480a22f72022c5fa9f1e67eacc558f78b9e6e50bd3048b2ed0e0ab304bd8bbdc82898b04cb729d2f33f905064b9d1745bdda61ca39d7b317ec74394e65592b4842cde725056c5def3108b7388b2ae2f0d043a2e2e55c059222c799567f0214feab1e74b43cd45589580b4c5992386bf58212a90c8c3a5caf3262809d23a4a569c5d961e6b345d0d2468bc8491a2e7990d7ea5448cf33f923435a6e95dc248e8bd94a46242bb7388b2ac559fc48d165ea342adcad308724e364fcf6a911a548b369b9e0a2ac5e8bd90c8c5a9428288b1ecab748ab2ed0f1722e13f8ba2cbd828ab29a2acbb9ac5c45c16422ec8b9159aa2d0e8d1162adcad380854b9c8d91634d57177b821c41d270545b942532b82c8c5d90595b9dfa08d2a5d3171054555210e50cc450a2dfae508a9faa12351645509305773579ae4498bd22e953d89197b015581054f97b019184fd6b013dcbb8b9ec2f602ab3f85dc0427b175da547b8ab2ee02bd468ab2f66a1ec3dc144d5113d87b73bdd5207b548bb4f87b2ed7a1ec436365d9bd67230e6262bd3d976e77eb3445966485534f87f34c69c849aa7c69acd56434b30d3a9a7cab82866cd4162a93dd7c3f4d34a8cb1d24aaed3e0e637b4d6648552991a7050bb19a8d19a7f9a8bb26a86a15a6ab918b30bb59a55e612e7b2accb17264a2c4aaec5592e236a55c8a55d84b1e73d648ab19a4aaee6a7f12a6488b5c921334544e280a42955da3465935166c9a893f4d523908cb2ec1b50ec998aa62ef5)
(br 177
(br 102
(k 8 12 0x27e8697afd12b7b9ea142737ea7c5ea864463222286bdcf59a84d67e7f17a86d1dfaab1963dcf53f4e64385ec045e952f70ce2dbf5260da59bd4f70b32d90d33bf43f53e5e8fd599fd572f1115497a2631107b9493f157319ac35ee2a4398b70d12b4d552b907f236959ce62bd7eb9c549311cf4d1eaa98d931262a0a9b194d498aa5f63d429a8f8c87f43bed6617afb112b526290a2225d3128f4d8c911464f53de6a711013ee7e9a888c945997b314d6867f1015ea34888b110d4667f357d9357aaa4f61ea8507ad1e62254b5a6884a5e86222673d4f79a9c47a92a4c4f74057a8d04e94341536322ce6a16a5ea1b01a19fd5717)
(k 9 15 0x3a4b11e66496a9f1013ccfe3ecfd69acc7b8fda38f7404fd978f78b88d08764983193f5e6e51ee7ea2222274bed0117a43bf68e11a8b1caf705d5591b01152728a92353e5e85b1422848d9aa2d0e3dc3f8b34297442ac556fd978f717b010ab2c487598f721d522c57afd738d314a50e22e90e6908369fcd34388d74c043994d25956f78b85352972a6a712342362a235d2a910e22c509cdcafd79ae43f9a639d7a16222cc143848542b92f5d271039512ab2850e749fde613172a1a28460a1e6a7f21a65b4dee03ea1d1960b94b3232bd087156b15997a14b439622adef31465cab97ec74324b9445f611934d627e9d29f08b0fb389cd92609a687a384a9d2a51ee74ae45c96660a1c2e66a4a8b13a5ca21d1d86d7c58a027e9d347558fd20335143a5a362e5572109ad2d1b64c35ce29b2114d5cba49a8f64c49a9930d55bde2e11b3116274c649888ea9ab5125649fc8da192d0e62548247d36332115a4a9d2464fd5c91964b944a9316496625531609215ccd5e7090c932d3e0e9a3c343f9a72155854b24cb0a934d26991663f886b04b342aae5e1829507f60c85e63dc52a84b312554ba4478952c632484f7254fec112e3dcb1398b154b262ef5))
(br 67
(k 9 17 0x80c84454b341e5f0d1fb35176598699ccf73cd15404c1236979e64d602bb8b88cbcc3eb05ca09ebf455bde5f0d08d2865e7d8a1c35ef35057d768d8d8afaae54c6c9d08d8da15f62a4fb1ec99aadef1766846c04f73cc608c134e86065234a197dae3622cd31174b809471a61b5172f7d8a979cd423655bf48c87322ce23f952fb0fb3f516d397822c8efd0baa979b948d88b4688b2ed1b69852a2cab7b8545a72f26b1b0fe7b7d845976712345d916a979c5d73311428c8bb6987f1765c966d38290d14b988a14358335172294c155b4dee11671131465cac114390a6abb7982f6aa32859916655c8a1acd43311471432f0c150d2e628cb95fb1d0c19aa1a8b895394b63047296660a15a6234711a67e94a612148d9e6202a530b24428fda5b051620e79cdd311e743262a1c5c8bc3498a1a809f62ccc14c5e7355dc2423c3da869a324bb06d64976a99898251d1b28e262bb30696f3098d2d1634df64c6372f598bb0d3a3a5eb31e669976c19085d983531834716705045cc59246c8b34d662ac8b34d832f8683facc5988d26a7f52ae43ece63f8398c2a545836cc552c91354587f42b044b52143531469314ce32548a8a4298c6d339aaee2ef5)
(br 57
(k 9 15 0xfd4d49f0fb54a6a7ecbc41d52435fae70f7699fa598b12ce6a404b13a4f78b8288c72f163173cdca1232f39c9a8f75487ecbdcb291cebd1513a5f650def1703d926e538858b95fa3a45092e5d54bcd721fa3dd525e8f73f53f2f05ec6dfae71ee50df71766cc4738a1b4e0a4cd5b7b8bd050cbe628cb95fa45ca1c840f6715cb94459ce7eaf5e71d2424860a153312945c8fb1f73527b2b64a7e5e485e6464b4854b2663512623253154866cae334d8bbd40fd599ee463a5013f53e3dc54c1486bf5ce1933526a69c5c749fab30f78b9e6e51ee1fab33947ea7e521a701286f78b8fd5e8e513e3a57aa912f72bf5e6b92027b8fb0c94f8f6f754827e1af79a85eb9c50a7dfacd988e734c69c145ea6a69bdc4845c996e5a1898ae66af309f2f42e5e6e598bf63a2647eca50516620a8b4f85a95b434d4fd3dc8c69899416864066a26b4b50e1ae726a20274d05310c97bcd6871705a9925c95b4390851cc992d0c64cc5ca1ef319abce121665c93564cbc6993e2e49ab24f7231352a642f30c9988951fe82a39312052332490a634754c5deb8b)
(k 8 15 0x1013f4f72c4e91929f16274acc97874c04f78b9433f5e6e50b37388b4f822d1ae92c4f63a4486866991b013f5564553523425dcafd79ae45e85e87f48c9d55c04f713e73c16861ce7b2c55212b3d40491a530d7e838bf66a0a922a86cd62efb054c5cf6f74042edce51c5c8e33f55bf662cd1ce69822d72d38293534dee20a294b9728970feab74d0de626a5e8ab72cc5fb1d21a3cd239a88bccc9a921adc8c16266aaebf2ba08cd474ada36e726b170669eccbaf901435fb239f83f91655855a2d3f231ca22cbb90bcc828ab9a8bb2ae4216d1d4d61ae710d989213a50533682484f73366b17a188b2ac86aed35045c857266a34728cd86bf68f09)))))))))
(br 115
(br 123
(k 8 16 0x1fa9f2a44d9163ed1b4acbe9b66227f2b4bc348689dc361225f0d27ca94d9095291d2b4a927c0f6712863a156715686d0a9368fb314fc359ab50fa152872264c59b1756921098a2e2ead84884a3a9f0fe4a88745c5c52ad6022631306d25c9fa2e2f090fe21ca11315aa24959a9170f73f0ca4ad3b45d2f46c7b38897bec7b46cdb3154b361ac9080c4c809214d593094ab04a1874c75012032b6989b06d55936911cc14a732ae2e7f4f88ba43051313ee2f1154ae4405824fc4be03234d90d48cc18987ea02891014dc8d7221a9f10da8c759abd)
(br 132
(k 8 13 0xbb1767f20f3f23c48cf36083f9a7016482fc8c9fc1d769514669851ae4f68d84d602c114d574e68db252a15a20602b5043cd602c107d23e02c945866931439fc4851d41686405193ea0427f432468c9f4fe955dc5c9f95a247015a89544d170a39fbed922470753c918a3335f683cfd770d20e8b8fd1925db4e9e11651c0445946c926a8caee7eb308b9f6c94584850d3eac45693586b24a587f4d43ec84e6b98d85a91655c5d1b698f34cc3a5218ea9218c5f4c8f63a52179c8c9092179a0b170b93347da5466ba66a4164286c6c4aa7e8b8cd3a61a16a4a91a4f90c1d769f)
(br 126
(k 7 10 0x10ea92365891b51af42552b5d898c551146566a5083a1d66236875ec744bd2b1473f25e95c45f62ec4fcfc205769f97b1d83a4626abb02ea7e6295a7ea9146588b128e62bd8dae48697a232bd20e91c357643491af44c57a11b2f27e5648c55cbe1abb45822e1ab10419c516bd9f84fd0650c34b921abb098aee5e4fcdebd21a5097a434bd2e45ca84e61125ccd50d5da7e36cd)
(k 9 15 0x1369704fb351d5ea2c435211cd3e08e9fd3f215c84da7c5ca3a7f5ec6c48572d30815ea2a334a527715040a6d7b1d9f89111b10f2d488e224622cd868bd1331d10e4fae44a9513f8994da32cd90aec5da6623abb908909d2bb8abcc11a9ac442ece99ac545dc648d86d4448d8c99fc5552087458b14fc6c43aee1a4351921b1b4557a9b9892d04fcd4a2c5e3625ea92cc3f9769f96c457227e2c73f5dc648da56056cd44690ea998c6e2f1113f9a849ab41fe7ec9548bb5ec5445897a8c97aee5a28c38ac68b17a4caec4ee62c99f88b8e24c5933f0589325e99273272871929b98cbe370d66bec54446e1a9b34cb55d86f1768da04102bb9f95f4bc869d33f8da6d7a4ac8383ec662abd898a92370d1429f04850da3a2e0e4bac4117199984351925a2ca39f86f23286a7e36bd0898c8992461abb6688b966a312183a2ebb090aee0e1f62a676a3276bb8bcfc45cbd449172429f8389f146bd05f26e8a46676a99fc6c9597627e5d22290a35522ed0759b4d73051134588c92f4fd36a35e98217b2f4fc26b17439d2a51d24393f4dc757645c9b1931369860aecd304aaee4625e9185eba47d8eaee0e9b17a608c169c4c9f8bd518811079fa357627e8169ae642087255768d05e97660a1e6a30452aecbd8cc746097a0a59ab048ca6abd45c4c9f89ea3b195997a4fd3eb922e116c1898b35cb4e6701))))
(br 123
(br 79
(k 9 15 0x4346f21aab1234d50d7ea8426d9a44488cf4e91267dc3480b351a11242a6c889d210b117d88586bac74a1acd55af44bdfa3f89b8288b9fc8ba22a90fb05418fb1fc45d2c888459370191b347e9414860a3acfb88aa51a243070fea502eaa60aeb508759c46d117444da911119787ddac98c462e184cd919fd56b9121838e984a22184cd80891a649d1d64461aa92422971b8692146d2621aeb889110a230c850191a347e8eb1f31b3e91b869be0a4452341c21b05afc6c274bd9a84898d052f5fb2f10a4e9235489faa60e831233d53a2627a9b55222298a145c93544911989317aaa4ce44498c6c8322291a7e4349ac6e5e215358b92cfe8d7d8911fa851f291aa41ce2e86bec4687354bad4208d279c4388de33a448ea1a8b897c3531888771bc5099e46851358b90d2233121a88a265e0c3550592199c21cbe467f55b0c486467c8e94254a2a41eeb29a909919c5363a422cab38c341c6121bc9dcae1a514ab8bb4dd647475c5c72d2c6120aa95c858c2450c144dd1a4dc0426d0a3ec359ab5117808d34d53b889014c41572f46e6252cd4808918694ad38e834e761b69622e7d3087d9fcd339ab418473918738bc044a48ea4487a989134e76276d32ae2f0d8487f15a468da4e47d9ccff3523a1572f86b4c1b61aa97a844c342ae2e4ecab869fc8d2227a836d2c2633b36a0e1aa966844a747d9c413e02435228d1213e47c9644c6bf0d8d84465f31435564451b20a809eb1711746d130d7d9fc7c841c6c8385d1b662fb8689186d8bbed1b7aaa586c9)
(br 151
(br 97
(k 8 12 0x17b010e549a229184daf4e5434df051058ba1a32d52a10890df0710237b061a223171521bc894894249d830d9c8c10fd49d830d18252c5e023053114b17152028d2e4e6f60c35cafb02cc44fb3a4274fe2aa7f44983015e931182771113ee4e7e9bc8b8e94c6227f7283fa2493b061aab0fe50c8132d5f2ac3f902fb8b82966d27e6f93a4416c1be4efb0ef4b38b04234da2458215677448890fb378b6c14a9fe1a06f224712362331262445314492722522091225561fc6f7dc9d830d72850c143ee2ef51317dc3552c9)
(k 9 17 0x1730519a0b70152ad43d58222252a2d72fb12b4754a4ecfb4ad72d31821925a9a6f90b6e5528bd22283aa452d6a7db95724050507764c34a511a4050d5a90d649b59a0e583ae45c99abd1215ca34295721cc729f582a11114355a2a57247582d30a57285ec76023351d82901474cd86ad421ad3a7886b4ca99d80db0d9fcec1f66d86ca64ec927886b04325f272a945497acd47872ae44fe02bd080b357a2f495aa5728d1d22461a4450d5692b6084ae0aa95cb4c3edca49ccd808549cab9828853361ab507d868f9528588d360c35ea4359ac92fa4c5e88b247055c8c1116b950880a94499362952345ae56a0f945e02a564bcc14ab93054220245dcab920ebd7d860c344450d60898c44fb5cc5c8ba1a5c84dc35831d698fb0e51a665be4a9888698fe5b32cfb86d4c57e3646d466588d1fcb628df6294cb3eda7170da7c94a8b64a1c44492c75ca324b58685aa0a0fe7364c5e364d45cbf42e60a3d61ad3958f533422ee54364e1229c9930d7ab04809ea0c68bc9dcab919abd7d87c99ab51ead3658274b58eaf50d0bd7d8b93360a1f286c056a7711d82856a02b53ee1b3f4d9bc224aab044dc8d7a3348912a4dc8cf982856a4660af4989313052207f64cc54ae50c64064e0d352b2662f988814b016688ea763ed73392145eb34ff5111d529ea2959b35262d325a32501508f998852c05f7278b8891a6c104a87136b264e9108923a855e8895a9012451d60a6c1fc989b59260bd4648829c4c99fb361aab))
(br 159
(k 9 14 0x5a9f654c1c7d97c474c98391d1930d2fd7c34e3a548a57c81f56a4bb968a4a9273ec3eb2486b4d823f0cd86a3a1f2a5336261f30940466922245f25363b0d9387120c7f03f4d389a95f223aa52e5ca3f9d8608f610aa52459664c4c15acb4d922648c994c342f4c93d8e565c76beab2be2f87c8b55ed145ea543eb047e12a295f2202cd5e8fd5611abd23a80ad445952c91821d2ad4742359b015e909649fcf612560be45691d8289b80af4df231393952d0ab9686fa5825d4248a541fd2ac1afb261a434aa94126a7ed562686aac8689bce626a12122a6261572786b25f2157393250991925272728a964c84488a92427f9c8a964c8e0a0c1938fec910d5599282b944e88955af63ac31a62d489ae51630420602b97d82963a72ad448b4d9619b011063352f2d19b0515a729ea4054a2b50166bec568c117acd80c8cf63ac4899b2316a608ad4759b3529452886cb43054a66d066a8f052be452b95823a57a394675c8a8a6a8b202bd669fd560c654886aad0521a82becff3925a82c7496a0a1230d295357db95862f4cd0c12d4f641546eb19a758eb15acd9a8a14348f93aac46886cd65acb072a0327608cd5e96b28d72fb1f60b99ca3aa3758ad4750165b4cde34cb588f89a2c668a949deafb24e3d552af901435a6cb24e23489b4d966f0f911f0d9387ccf434df33124f015288b0e28f21a7f66aac1fd5613154bd43f9529a87fa1c35f621a9765b0d9317)
(br 71
(k 8 13 0x4446690f3534c4365a69d3c19b0d9a9a72b296969414b69f13064be61232436cb61a1cb311ca5ec050d88c9c1f2c9474c63ec5a8fd474aac3582d3958cd3245a8809b5416089164be4bd5590534c34df254b24234d355d3c6990d3e5926343cec2956a5e84acf993c247c8f9939531364bcc4086f7599a474e54054a21c9ea027a844cac25e4e54ceede6311a659bd9217a3d4db4f2343254a1846d66cd4649ca4a97b27558cb0de528a966ad455af4295f2848f5224c632d0e32cde14b350714a8a50e29136c9d56c996866ad4bd324759eaa950e0a4d480d14eb192f507b4094a435932719a1ecf53ad5220480a94123495361ac993dbdf717)
(br 63
(k 9 14 0x394bd88888cb61a4343ae5ae52f48b89aac96a0a64927a9b0c20a9b2ad7a20a9b20cab7c82866a96c4c3e55727a98bd32516f30cd3d880c6c8b6484d59a8b1d250b94bd558c90bd3d9bc64986830f69710d6491621ac92e5ca4357aab968ab14264a864d828c13248b182eb2ada7171055c8d36097a1830d39493be5920928cb98c45ca212c97c8cb86c9c2b5015e8cb22293cb5ca10e52d75277cc4d560bd39440682f989aac86bec3acf91be3705065c364e2623e53131c3636c96191d08eb94f98393184c9c24e61c05317cc6c30492a4ef92f5562f4e524af95ac4de6111569e61868d19ab51865c99aab80af4284914e450a7af324e89c058224f013ac799f57a46c8320b016184c4f655a942b663091563db0d92f991822e02cd2028296a21aeb33556bd08ea85563cc55c06463d472bac80c9df62ada6c120a504a548d5624452b9452c05f6c3246394c37588745888a0b390dead4044094ae57d956b906386a627a8f5263011392dc358645898a4e63202869ea4e5294c4a2c37d8f355b262f5f)
(k 9 14 0x64a1c4750d69cac64b0c57d6a3e592f303ae6a529ed6a22d5f648295cb2d26ac94b8cb69c5c899114364e3e50d698325058d93c3acab93d4d863043f636326263264ef90f989a0e82b9411d44c9e9b5a91d82af5e6334eb15628c7b2ae5b271013a56a1eccb96a0a8d2d6518c921a955592b10d60ce5d64c4810fa74a5596d38b8cb4451d44d27122255922463a4ce0ac316a5586189b8ea4e89c8e025685a95701156fd1234dc15e6bd22293848b2e2649d1b12764c4de621a89aac24485899353f636a14142022466286c6e4ec961850b0460a4461ce4ad0f68dc044d982f391be426274a1b1d99a4e09b4490a3f522cb89899c3464c4c435924350182c6d8649c83c751b1f2326631379b944b90a3259a46ccb318eb182a112e51ad479aac318e5404f651bec204a321a6098e36c9938cb2264054a6690d4c5d6b5146bd2e51a0b9255d6a31d24b51d10f3123aeba9a66cb69c5ebe6f))))))
(br 131
(br 79
(k 9 15 0x58a0a465059fa3a1f6b10fb05136e95c929445234159a1d22799abd10e52c9fbee0a455d24452366ae51a33446952336327e94f9fae5421c43ce4274ae448e02cd5aa2c153234d8e95c9236688ba42829d2b90fa8b87d91b351a19a43ae54212336b356a19b050fb5c852c64a961a0c415fa549193f4a95c9193f59aa10a974890a6ca966ad4335368c8cd54b24e6284c908d2327ea858685091619d315091ba5721930512346ba586a91fa5a90546992235193f4de2a4486ab193f646cd3387d92d3edd282ae484b241d2b9468b95096a45cf9415933b090b261252882af4b53253627a96ba549203215cc8cff1b1112950e4a99a203592e444602cd82866a0b173e484986669055cc8461a130d9188720ab9236455059fb0c4ac25f6202b90fa48d363cd732108d07d2ce76815cc1491a125c87f52ba42952380b356a3353f13199a362368aa359a1f49584c5c3e92a19a84c8d1b2104ab0c97cc50991be44be6221a9584bed92bb0fe22e2a61acd3a56a3a43f8a14a9630d1d31711a4b61a2362f117d8c32d45c8de5aa6c5085e9733f379fc40894a425d508669731141aa42e682889174365a4fc998e30d948b990a360a11a03fca5059faccdecd0e582ae40decd94a0ab50cd2a61a9081bd9b290cd37c167ec31863950d5d861a145caa439b3542335055a866c34e541cec40a221773f7d8b9222a94182ce7ecd37c5e32eb)
(br 151
(k 8 13 0x933ec91887335f733048d7a6f1f279b253665824dca6196ccb2d47c93b59b24e610eb30ad3261a10ec97c8b91dc64acdca737dc9c3e4c321a72a1e4e22252a1cc314af319a6193f89c14173213192145c8c668f94d9334393f618f94364efb4688d08b5ca048b9f272a956a484f93ec8b9f6c3072bee4e3ee2e1fd66f364aec5ca3a8989b1cacb3ecde3e4e5064c34f9395f72747446445ba492a4efb72ae52645d0d2cc5ca440da3e94b7ea2c93bed72e53242e4f94848ec351647432ae2a4a42b949d664c4fb8baed0ed3)
(br 159
(k 8 12 0x26426d6abd226f90b17e9f675ca44da3a8985c96a9b16ad309192a42a975c141528cac5057585cc152f3b06f3ee1a152eb1d297a3851e1afb1f68cba576648eb127508a12f632e98e87d8c690a5c495214bb247d896a1a9564aedf225ceb2443792e13b1975c744bb242e8a964aee0ac30749f6b9698bb25e762024654a8b324d3898a91fc2eccd759532d19a176a975c145d92e334e5106bb75c640fee95c85caa5d666becf63ec48a3254bac7da5c829f6bb1527db258625c7f14a5c8429f626d3091394cd468cd10ae58c891102215671d0615a972e569bacdf17)
(k 9 14 0x12e64b0c9188d79a2c469d622da7171d61caeb8b8eb21a7ca46974d8b325dfa325233ce4e1f265967231d24c5962444c56a5cb95d717698f9394404e57eacd1711d61992304b5325f2728fb48d672721a43486be4e593a5c16b1d5e9667285c982e50bd72a362eeb101434f9919093ec74c6c48a3a1633172bae2ed3af9bc2e4bd2ed1a14ab350927434e523693be5922127c8cd426436f2127c8b942642a7c6c2d57b2720256852c9c59b3592212f95dd7c2d4c17c840537275e874c6d270bd93c05666f9188aa1248c91a27097c9154251d44dca4749ba470990aec649965d87db047daec9ea42c97289b3ec485367db247daedf21d29b5e8649d2a521d67277984060a3ec6f2032374ae4475d2a512a828b343b24186265c8b94382e4974f18c8097264a1e362e5f6d30b98299a48c66ad497414f644de6223372bec916698a8650df2d319afb43aec69a6e394ad2eebe1424bb94bd2ecf617b1d102529825eb94deeb8b9fc093278c70d24ef90fb3e592b39d87cbec971f646992bb0af93e1a59bad8607c97a632cdf72722c908b525d161928759aede620a8c92e42479cb6be7daec102bb468829f6bb548bb182e58cbae2e8f))))
(br 105
(k 9 13 0x226ab11d609fc8c858b96622c61a16ae5749bc465620e2e95aa7c4256a21c8d11a439671b10e46a2c4692272aad7212a6f27c2348c9394fe1a81378b121a7491b3ecfd3eb5146749ca4ad6639556b975c140b137b04524dec98692f2d42ed0e58c451513ee9528b108710ee54ecfee927ea2c14a2a76938812628710ea572cbd720e51cb3f828e574858c35826f20a465d29f75bec25a9549497c34379573d6082a45d86cbc955d827556c926286aec2ee62508bb10e55b061a91090b2cde21c3250f3d27e43c35827d898226b53ecc4518876089564c36121564fad44390d1223ecf4dec175837cb49685dc9e4a1f4508b53ed152598cbc1421bcfb4598a4b1304bcc6c15089390e648dec10febb4acf54af91825d8c11662846360859a64c15da1e3a1fc9f484e913e90aee120dec90cb37956b514f37aec3fb046584e4decb3ecfe260fb22c6096644aed0e0da67559fc46ebe2ac81a79bc4f4e944c8d9f66f4090544c42ba4829d34355cfd7301)
(br 125
(br 147
(k 9 15 0xf6e510d588f39e9ccbb0ad32652454f930576a314a5d9926186f30cbb06f60b24609caa59e8bb0b95da0479b25460e561a95d22ec6f2a24eb24a5668a30a54e9ca17652bcca360cf43d8c67290129ae561ba44eb36be7f1ea304eb86872b247588121ac948840b04c97a89552d24295ca608e558a645d8f59a8bb408f964830df2c94e8a31bc5d8a318d22812944a946c9608254e6c919291102eb059254e63fa95cb5f9e875992548c959bd45265a2cc6f14335a8c34648bd2a8c9a88b34ec059a2cc206c6968a572b0cbd74a3c609866481c4c961a3d762ac7b58891325461934919331272589479893b0e237a44ad2eea20ff3164c342ecc63dbd4478fe1433fb24c628d23294f60f651c94b2abf1b37c059a2c2670cd8098c2b4518ff01668a325c56a02729fd727b12272b0dd33f17a608735c886b355b5d820265619fc809e6a30a12d4c673060c35225caed021762ed9b0d3d5019a8e51e6b30e527602c30f3405822d5ca73087255f24f54380aed4a11b43852c0412a66cfd12599830d618cd0da7290d567f1f250ccd8086d30437a448db361abb0c121a91334de3e51b2750ea3122529e64358621c7aa86f32021761ac32885d2947a9f24e9ca879d9cd932f)
(k 9 13 0x3d8b9439fc66a3c4392f415724152f4c5860e543cc56308f26a7fb1b362a4c4cd3d43cedec308d1fd9b6396aec589d29d82f8a39dc142352d2fa76e95c828d52b92edea58c466c6bb0ab2c52264a025f1473b6688319a829d29120a74b9497a0a4559abb61cfc589d210ebb46935176873a4fe1ca568a95e91546a5ae911197888db54982d157227e2028d3fa543395f3f8c99fc1488a032f0c926b114365e25a7f1522a4e53fa35d331618649013d97cc329288a024d48d4049ac36632f1154367e2ed1a6f6689e93d5db24215864c4a38de64d45768d25e11a3fb0d0a116c9668cd19b315dcd425b494a57221d764fc98c8c9894335205861cc61cfc7f1629f64aa5eb1b11b55ebe3a423d76cd9f8cd4d45da7c829d24157666cfc7ca0a2ee222223a662853363613f1b22ca0a62e58a85ecf4e941482aeccd9fd7d1a20c5c9ec5d8f68f045cfeb622305a2a7d524e4182955d9ca968812a4729836f105336575f9ca3c33ade968589776f19e729f0e94f450b36720dea32e442952c3728a316d40c1437b35773f8c84552d7487484b46c6d3e2947499b3f9c8e913174cd4a572b0c4e4e5829352535122a9cd7c4e6a29a88d54cfdd20f73f66ae4465ca39546c115fa98a39b8a309986b3491903059faecfeeb))
(br 130
(k 9 13 0x1731525c3f9ec23d662f51a23d5218c2fa26ab1622275f3d9568f0c97aa7d16212232c97a90166884b25868f4bccc1ec66972ab0ab64b0d2e19a404e51fc72aa5727b51891b34c91ea50d726692c247016684ba46e95c8f56497c668a13a5722a5931345cfc3267e424f52f4b91011675164b0cfe0bd80b342031548d16b9222c34690d3a4cd17a468a12369eb928e54592f554c6c9e8a9928a986a26848cd30c6199a46e768ed0c1cb3b9086f99a7f1910e9d891ced9a48d8689a360228e91a345c993192a290aa5eabb13f4f9ca4458627c3ea0c86c74e55e9253d448c357630c72a5ccd21abb11e3a4c32e50648895a7b234453e187371870d7289ba045ccf4f55dd7d1a1767f1063dcfc88a3c5a90620cbba390d20e2291a7d52475392ec5d972e5272425767f1332063a2ac67277519c9ca205768f106173394ccde17666d4466ce472d16222a284aee469f07d72966618a10df1d2469f6681bd66815dcfe32eb)
(br 124
(k 8 13 0x44c5146f89bac9392789a949384895a7f0bb439228d88850d768d176899fd4aab1d630d42294eb5acdc244a55d96a3ad2e2f44894a434a543aed1a1e650b0d52434a31822ed466f1e6294c35089da95573d14a5a97614abb55cbe4f2d05e977317582a53ea1618bb177277a87a94a93b04bb21a80976c30bb93aac0eb3d94b27608a961a845e8a55da352a212bb2a4559772789c8c5da7e84890c053d11b2ee5af50289f642439473122a9fa364853f46d864c50d84d0cfe22a8b28c84a5c52a26b5113529221ea0b631dbe635f43aed1a21c5092ac32624c6363ce5af554839946424b68730c2be8f37837a3d2e51cac0de73979471b08f4aa4627a7f05b43a3ebe15f43a34469124bd0ea506d98a1a9137aec27a5d922714a90e2b46d4f5213faae4ec9)
(br 128
(k 9 14 0x9f204a50a574a266698c2ed278994a5c99a8d00bb3d5dacd72669133a45db354a7f12f23d3f5d8cd2ee4e19b3f27e9727e4f88747aed1a4242c8ba8999b631d266a273f1665e8b92f4b32e8e52767a8999b273faac14a66a26ab9f81fd4ab9304c31723a54a66ad63625e4bea24849fc4c879acc417321334ff4322627c50cfe810ba8d5c9135289f2346f2959ab55dcdc9f9768d88a99a8b28c9fa5c4192ebb468a194384aec5da871b3f8950b72f0b32da367f0b38d9766f0bb4aa5c3faae4e03fb35573f46c5366246cfe11b312ce6a1fe86bb9b9151cc61aec3999655977270a58d87d0fe93c748d2673d5da1c2ed1b7a8bb8491b2acbb93a542ae7e9392727e8d5dc4c1fd561439fc25168d89f22444a9411ba2a7a594fa349fa4e8da12955db36bec9113276979f97619b3f0c94aa2666aece219653c9ac4d173f12b1b2266687a99a84a7d2abb46889a2c9d8cd848b93350929b311865ccd54390aec7a8c3424f54a89eae4c374c6cfe12a5597c558cd5d9bc4fcf61933d1499eba636335560832111a64a54a8a12cd5d9fe4f2322647852a267d19a619ea13f233943eb0676306263041bd9b4db1c84534fa6683e9667f11a6692a8fb1c257625c559762ed6622cbb60cbc2cd235da7c19ab52ad662f51d14a6195f89cf5822544a966cd4ba3e662ec9194a2cd5650cafacd767f19655976284c914a4eaad6611d13b3d3faad832f12a25cb52ad4a09566aad662ec5eaad828f9388b29a5c9eb2114a7aa54325ea5ca8c5d8cb0c93eaecab478b950c4c25cf644d161ed9624e59a944fb2493a266f5d83fd8d2714a3252a8f0a53facca155b367f19)
(k 9 16 0x11e4fcb4899d2ab1d2b505cba5567f10d4ddd244d31435764c5132269bba5728d2de4b8e98e83a54ac32e5ca3a4b14f83ed35130b54091aa325577191565a99212389aec38916c95688d97737227235c8bb25c89aac90b266225cab23693ad5d21461868f4bccc28cde4b95665c9c4689e8988d5194d4b52abb8cbcc3051e7488c91ebb4682ee5a8cbad271d6e95581ee7e4652d75ae4c326675a4293a32c15081528f45cfc54aec22d4a2ee7e46583331965597660c9d920c155c9c6694625e7328c18ce654ac438922cda4c6c52446bae7e235318d89fab4bb0fec993c8c50856a5d621564bab5962844baa5862263fa0c916081fd2260aac469bd7624e95234a91528124425ce2b10714a8ab93b042ec973894258ca4af86f11eb193cc5932d1d6334955d83063a418cd5d8c164a3c588b12859a9f4be662c4c12ec255562776196982c9938b1186830a9618eb66a7cbb16266b267f19868bb3cc79977270c12c51e2ecfe4acbb318254f6b129465a064f2d08b918976190d19a4ac8d768d09f6688d4b87f235d64348f5d90d2ce4eab0b90fa47a1ac14187f23de618658972eb3353e1f4b92349512aa55dc644b8b3938972ccc15d840a5c86b04b3518710a54bc645987325d2a40c9d6249c4aaee2612b190db3107f5588d0fab145d5c236631b66b2612f5))))))))))))
(br 79
(br 97
(br 123
(br 92
(k 8 15 0x234ab4044693620e6f62c1447e4683bf448d1b171fa3c956e5089628e52f49b3f41c54b7ec3cf24194241497c3c8b887d4487d0e4273468fd315568b11a7e97a728e55288d7584194375c3c449d70520a5851f8bbec46aaeba222ab1d705a5844c1411305ab9218da0c44aae727f08ea2e137079093eba26e96b514914cf3468559f667629451eafba19011571f0e2e91fc4690f415d74305f468fa55b164210f414e343055cc4fb87a3efd72a5c47c91a0f2174896c5c8b92d1b48d90c3dea2468fa5225271396630f7e88f9f697234918759767248e52a111b7588da3e5dac91f7fd042e97a46c860a41c6d1d6ab2822ae7a82a5a4f51b171561746d4b83ad432ca3f3d1d75546c8622a9)
(br 84
(k 8 11 0x10d41c869eb052464be1a2627188aac749312627186ad41448d9f72d414fe20aeb222829313d65a86bed2e1ff314150d13b45c3a5f68798c451a43c5064b052d64c65f0d09192a1a2352d4be631155a24a58fd444f58d91b445f63d60a22282d6c3d62e82a22fb4b85461b6d44490a464be1a3e6235924690bd48792f868969fb574be2331558714c41b49e9c662f912290c14529220e33d4b663110da409063e455c7d2d444279ff313887148c3592c500a68d41c5dea0ba8bcf5f25b41c67f3d27e49a463adfe8d3360a48d0711b98be5fa19c7312e758989ff2d236b1becc926d243ac98be6364a60e831f256cab7595b4b9c61aa1)
(k 9 17 0x1f2404e991a649a91a22250603354e90109d80a1b3564a2448a123f5ea45c88c7d0d669121c49b23efd7c9111c48d75841184435927123448bf52e951214150d75a46435363e66a246f97ea847c8834691221aa107ccdcc289458389b438be4894e8a48ee9bc84849ea989b48ea2286a244263e4466e13a4c5fb5791be50a09a990a6950611746f125a09b4a68928e99a7e3ba6e22e9194efe192f92431d25a8791b11b59c52ec51063ecf24c501649013ec4d602c909dc45019aa0cfe1fd1a0c2971064b84268288a03357d88ba6b01649fc206124d40b2c99ec5e220613ee7b172463ee2f3580a3480a7640636405f6fd4a8fb4d8831178491788a3445df69713b8890912f118b89ec5d1b7cb258a12afd0f38ec04234c57a846cd6031718a7ebe542a5101529f212f211d64bc35353883ec84a11019194748e0e7114209e6d38d2c7487da843fe62839c61a8533536b52027d901468915590110191885839c56a10a308eb48c1421eeb388a1a1eeb3f9fa792341e471235d6ab4a833537050e2334fe7922238925435013f8854daac66a351211d449228b09ac450a48bec3fd5982a1a28b2341e228d042c7646274857c9054351d10b1144aad8abd)))
(br 135
(br 131
(k 7 11 0x2028ca2c94a4aeb0cd425e63351d1f72f7e91b2ec46952eb82cfc5088aa7b195c846ae576464a9658bb11648d2f5da1343466021051154590539a3573431055caa45cc65d72119632ccd2129591a5e2543894298cbdf62a519474a1c15d70d)
(br 75
(k 9 18 0x45d352ea22fb062cfcfa44aec7e8fb628c522462a0c3acbb25a52e6a98bed0e3ce7a4aceb829c6da1f666a242a60a7da841b51a54942f51767a8f5425f64acbb82b166e257571674380879cf484a028d3f44d5f6870f3a19523d5013cd1a62c84a183988b424e23cd0e563f4c55d8a925a90d0dd7055cdc422482ae4a60a6892cc29ae4419e5f650dd67f0b9728fb13a2ebce6a1faa11fab92829abccf23f4ff172bb3eca1bac5c9f65dbce7a2eceb13750972ff07d235721f576f390880a24809fe75a859b191fa7aa0a132415214e9c5661e49a8f2247294460a3ccf5909c5723cc298accd5e68718a20323202c94468679c1512ab232464949fd722243d67a715587aa741c5eaa91177aa021747d235e6b99080a3317aa247d2859a31462a1a710fd234c5b8a2e1f4c5236421f5cab9172449423f52938aa60acb0ff4a576444295ca1c4b984ca5f61c4f50e2fd558f511182bf417dfaab0fd314bebb20a84baeae1667326a88888c2576222ab3ad66631f6759761d488911469fa7909dac9ea32511849c5565f1177d88bc257618a892344e8c91fb11849c55653a19414248fbf459e86a5c6438aac96a7e59e12bb798fd3143f5728301c6534b21b232132b7e94d9695)
(br 139
(k 9 14 0x82ae5194ac47aec54916cb2128aa32173310cd98c24234a198c566a32dfe27a98c55094654af307f98845c642d636559fe72167351fc91935988649433d52a2cc212f988795994b2b12a286622d4795994b1b39845a347f8a8a6c659a1b42467f3c9f443a3452a5454662848cd3c9316488da1d1a8911a8f5dc0452883465520f2b3262a90799e8a6a2d3197a96561e43c942628feb30f24aa949888328642a98d81e48d97a9419d1a64aa5964c46707f59cd459912c90cd2a4cf2355847972234794a9b43348746898b3592891724aa9576f5176598bb1cd4a18b150bb4aa943f94f39ace7a2baa897480a9419e1a54602c9444989518d8a539bd65efb0fb12a5cbd65e4343d6833d213311722e4e6254b95dd451a4342ae4a41996f50fe2364297ae42e5f684838d45217a88d86a566a4bca10f597888cf60ab9121415063d65ecb5485499b6325e5359b2b0f5978ce1eb2f2392510a4e8f29547d4e32eb)
(k 9 15 0x4d4fd4641e576951facd1237aa02172a975c84599193e91262875c64f5257051d63cd673d38854bd64a1fa82a844d65691aad96464f3036a3656fd26af508d1e4ab7e8ab7a91579cf47a88d79c8444891cadfa62c157217250c8ccb16690c6c1432f7e8b9284b51e66a8ccae022d4a11d65aaf42f91eab05ecbc4f4e2ab9a9fa8c9e42adea48e024d5d7212027595665b368e6707fc56423fcf322b218c8e554c7fa034b1eb2b97855bd42a6e25ebfc39662f32e81fe79d2e32a51432e25ec65ff153c8e54fca198b158292122b0520b431724bd8a17b358090979d2c8ab2c7a935485e682c6c54879a5a2a72bec1e512418f3559050e544bce3614a957d844a2b3539596573f879485053cc90a0ac514a951159090546cf36292b19b354491d76314728f39099b310ff414fb5c9194d54262c548da562a5f618abd2a60a66a244d63646e024c44566a797dacccf370c92acfe3257617262912434e5469432f1cb1d06d2255631436ae43f9094057689469433508d80846ae4897d9cb1106d434e57da02c9988b93945ccd4143355cbf42851626e8d558b923d77012629ea6a4d66efb8a83250a3cc6c50897a6ec93fbec428feab598465ca3d66a4d61b6d192599560fe891c57a54c94648fe2aca13881c65a84aecbd46a55d687))))
(br 131
(br 117
(k 7 11 0x2d50532486bec868b941642972224243ee7b111f62f49596ba5058b8253434bae4c9173059089510e4abec255770586a34285924550d3a5f624a891214693f484bab9064cf62e8da5290a1aa182aa42e93a668712544ab3420d4274aa67e29420e7eff1f6468a94191f4bc449e87120e7e96a12c98b8a10e21c54240ad48da6620e7ea986864c5c5ccbc8fa5e9fbfe4319)
(k 9 14 0x10121a7c890be5159b9013f646a1117808809ff5b909019790166ad41beb2137013ce9e18a7e9bd23978a12e501a28a10cd9097b01434b97fc148697a4152f8a95217b0166c644192133490952e99b854c84cd0e254ba56a0509d345379377fdec30952455d2455217fd6e0a0ba3cbfc455ff0522a54ba4224de185064dc7fa0d42cd8ccfc669d22860a2e6423a6b648505142cd14ae98c8f93f59628449529466127ea54379267fc14848a98a8a98cba5f618a549057cd148299b191426692a4648cc04fd5c866a0af354b2e66970fd2a5064050506f25ac982be6be11acd3f462952f918a54ba6463a4914c44a94750972285524f7d866ba4748e93e68aa109b66854c8dd2b50f957c932be6f1d323a2c145ea5248e0b194585a91a8cb342862e2a60ae90a154be43a6527c8f9829bc4299a2aae954886ba6327ec8c415178a882cdc50ca531428919930554beccf1b12d26df648444512444714aaf63257c4b5338ba7e3ccff90cdc48602888aa86b2426762cddff05242848957e84252b170cd4252a5cc86032310d45d058d8954167efb46901103191f6710fa4c5d215b74c8e4224721808e93fc869d290c8ce29b1d24bd058b8a19d33720a74c8e42b95a84aa3245d2162cdc314958492182c8c46d124252a0fa9b2468d90c04435364495f48d8a25b234abe486a123e498c36364bc84a55059fbed9221a8d4648c8e22360a48d2d202a1a341fe71468ff3ec6642b910920a80c850d4684465a8498e327ea5412aff8290525a1c496a461295868957c83e87d5c8634abfc1029596a46e990b152ebb))
(br 127
(k 9 14 0x20a484cda39238b8f322a90d5c50a4226ca98299e6e1199199c658cb91c5c41542454f21f419e32a16685cc245a943210ce65c65d3379fa2c5ca32265927d90d325190e98cbec909218284697b1911b0120a8920ab991d5cce0c56496b573cc8ca6618b154d488a2ae516a2e4f24551b21ab91c485154690182890a2a992d4f211540ad48aa0a8d5c8c91214162a8d6288d32447515a0a0239623054499e6e19c5abcc8c9018298a5c880c144151ab933c8c1f4b912d33a248f8292afb8baec5a95224286a345acd5193393510a5ac642a9caa91cc4a972979967f1199199c5a92146953470b53263e416464d633573b888a12828b511e4aaee1a8d09ec1596a91962e56a23df735172418b93389ca7efb27283478cd2b6ab8839faa597198bbac3363282a862428299e663a4cd07117552335057e879cdca1cfe32a112129645eae799e632b945879a5479a122a632e903c8fa38ae68679c143ce124b5050f3159ba3f4b7d8b922f1907118d424a88c98d055cd0c4d5195c99dd63a49aa32cd2324848b871b8cd4fd464ce11a38cd4fd08d1f643197983ec14e929ae474a0a25a8cba4449213ec14ce25ae90fb0529b148c92d4849ba7f1945c3f8c71f29a557697)
(k 9 15 0xf90cea18ba50cf564c1418b097a9217cb2c22b43828295359c9ca534c479bd42953529d8dd2fb1097a85098b217c8629427ab260a8b0a132466aadea15664a473522a52a424565e66a3466c66023d4c51921c47955cf5f24048c98a54b251182831bd4f91f27acf4cd414628c929482ae5ea4d60279a2cab8b9314ce79aac3150d7a8c52a5f205f55a349e99b1980838952c94460acb4bccc254b91e4a58092308d91c04f95081fe461fd4b013e56a48454bd43f8cda888d1fccdafc0592285513943f8a8a7a7946c04629521d262c5523469013cc44628c527ea154b260a0e227cd48d2a42d43ca24a12e66a284414e946a2552454a13258a670e91d2834496a11b355c88ab2566404792549eba54a7f7dc6c2ac4aa5e6a25d4a24323246ab0cd84a5c6692a84b25ea11a2566b410a54d66eb52424488d4ac8c46c4551acd4492146d094ab2490864a4666a24a50fa9799c66021562be7f64a542544ac8d564f484a5592c57c901046c04a2b912e46a54c51564b91b111120534b9227f4a98ac9828b91194b9929512a82cfc82c545c92f4158a545193cd354acb43b8e21c5925c90d415120fe31b248d4ac6df6bb0495124ac460a2e5f620a7aa24956488da629691b868b988bec86a7a4f50d88c147489591a0b0922a86891ba6125460b5f468325964f542f91154953d7485cc465efb242496a23a4b9888a164c15521929089711eab0e2b574c2423d1b9e846ae45aa3c9fc6dd223696bd44b6b71197bee6a3344fce9478e52a4bb4e45dcb65efb0a1289415445cce5458885a9f4890fe951527110a5499aa164c1474935276ae4d474a042cd2ac92952e1928f5dc2632eb)))))
(br 93
(br 115
(br 92
(k 9 13 0x3151d4848ebfc2d643071418393b4d64b031fe14f9e99b172c68d825843438c7433c9f6065748d0a7cc6568bcb5f7111338c88ccd50f1079e89b8ec0d213c83c9743ca0690c7474a426d09505135cf66641c6d90a36a229f171ff1907f26cf31d1023e91b219fc04484629371d2661e62e5aced022368cd14409633b18a4dc745491a4758b21a38a9206378a92ea450123e8d8c58ea042a499a368620e6162c86b20fab32430711783b362216a46aa48e83dcae5a41e42c519a7dc65ff052060ce8ea33631129ac6d2d0ce4c636819f42248d9a831ac47fc16566f99882d8c47eb28299c9a911416572d12298c6df6fd136255058c91f41d2350d191031d3f6922325892b67335058b929495192228d24acd0818299b1d818950ff4ba341e42ea547d4b9362d52d38835a5d1b4319a334fa25d1b1990826a3a669e47e99a1f6972ea048ea328d85db38792da7fa825da593166a241743ee5a7e9852e3ca544869eb68677fa366b09)
(br 77
(k 9 14 0x24b09232455319083cc542fc867647482c5498c8410f318a83ec553190cecceff109a1859a2a9fc144ca12fd05ea1ce998becce27f050b5a49059fc55e71f05f86890c3425642e9339f63a4145325aa324ac86022c4cd1a6957e89096f86a3aa486b0913a67e6317d33431d26692a5889fc342560274c853267849012930979c8c4fd9a4843cc9676454cd11a66c24849098ca4a8ecfc484fa928cd236133b3389093f92b349fc741e5664951d52a7f09a1c0c1d34149492c742964b3b81831495a4d05fa2250d1132512240c760a21a8721ab127e9aba5f646452c94e911b3548423b6d9fa3f0d84c6c19e125a88b4541c5165acb4a0a4a7d96b1b5e9234a428cc44c677151165acb49d88f9fe970921298c6e1a46ca18b51649b8e280946967f08d988954959b57909473251110d94c251d2521033d8e8a50fa5899ac992cee061c42d4966d025cc51d36925283311d3092c9dc3ed0942916648712021c5d2855a90d23b213c97c7481c6dabd0e938ad4b12591d485fe3fd1d254b133466ced92671190f31d485fe2543ca6498bec1e6022c49186a427d6498e7f07)
(k 9 17 0x26abd1fa911d28290f0910d26a8091f86d650e2a5464b5191335ec060a2a5d2ff2024960611a7ec0696445093f41ff373587fcdcc319494476064748d8bc05465343fc75d2a510d4c486a134909acc6133713b9b90e64c94fe4687f435fa4c440cfd5ed0632cd0f234cc94c83a56285264389328716a588a69c6327e890a6486a6292ac5a67d848e92247d112fd27a748897eb4d4ab32061e602267197e88cb24838e63e94a8d26a27efb8c9e407b1b4fb2180a320db2186b4dfe1fe83c443247f9e4ff0d111276b1986067fc6440a2244636fd668b133492a9a26ac98690d52543969c48694a33430a94f21f496a94cd4b9fc1c4b125e9a0438e767b8a05210ce398c2b1968811c4558634bac61a66c649a9294ee1a43556fd07a3c8389234d3d91221c8b9f52e43d171cc8f94d9090191a4a7d5985f174929854ad310e1848744853445012026152a3612950c220a7e98512325323a40de891de4a204799bcbf05488874444abf4819f6e9528812448a88d156a2990677d9324dc526669b97e0a4b5d28912b8293d4fcbe4550723288a2a679b90734c4699e427d08f9f70d438871f52d9092d749c4119444a6fb9690d465114848893f909f4ce4351969a55fec5)))
(br 127
(br 75
(k 9 14 0x1018291a7e9a67d1a63691720b1f46a1c69919a58d382b2486a6a7ea3280b348f9f61ae123e91f11f8bcb4a60ce408e27d4683ca5a3186114d1aa5212cd9a841cfa868f53363f1725afb0e28790746c26321f486c25fa1f47b1f69094d8f886a447d8b94da69522e45e3a0f27d2d6424848fc5e5a45c8bc050922f110fa3590338887a5a7129c851a13d2f9e4a599a892123ca5a951124a82e944b526f2d299fc1f66d3c8539696a711f68192a2d6ae2434d2627dc5ca60819094de68d9a8950f32ba3a7d2ae3d9e70f1178f92d7dbd44092114e5645e228d8c840cfa674b4e511aaa88d98887335053ea2c4c66a4eca4c1657097eae430932528308ea36cdd2212d425359ba1d1241521030d74811024cc84ce242675186711740ebb091332135cdcfa27a51a427d1467492d1099b91199c0e0a892f8911f41acfb2121296ba47d9a643cc920e8d84883bed1711b0996a1ce23ec6110e40a94829fa4b61a9111747e82888818c905909f422f41484a520e873088d4b4e23f50d0e32d48c252a1f487a431723a90a3228e2a4860b3f1218c8892347d22a9fa668111a574fb218299c908de18c87103057d87141414d1b210da30a562f2d135a59d24443da460a1f48d90c2572c5)
(br 105
(k 8 13 0x424b1266628703c90e992c6422c61a435318b9f465838c65372b87d0e30d212294fa2428a9b532cb43838a3480c145e952455328710d5a81f6468ac0532790712427d98ac4ce9b2427c91909990bd68e424fb1f47a86d4751543e029943a3c3e87326c279f64245e0a19c991328f09bc5419d3331909f48b8be4ed2f11a90cdd178a9331f72f7c88bcb4f67143b141f65e435013d480923178293743c8693b98a6f152131945c456621f4fb868fb8ccbd0e891f22650917a7d918425f3212127dc650e14a3d8f47ca1c434fb7c99e2e95)
(br 90
(k 7 11 0x4342fba41ec6d8b921838add1c7dc1cbf191355461a4352143d07748368f7471d71729645d3f7dc1e327111741d1a45c90c1e33010909630d3a451e32710e91f50d91c04ce1f4e92430112f464ae484fe465f63945e89f21919c60e242588792c4e31920a485553ecf3019ba6c464fa1e4e93884653d909c49ea0a519f5022040818c99e0f211c51a0e27f06d33921839e419e6a8290790a3536b9)
(br 100
(k 8 13 0x3e52d20315099468fb1f47410e4ccbd1a4ac3423deaa920223a8bbd4e23d426c8d90c04fa23a8bbd487c0512123bcc5d092467d2471f22efb1327d92341cfa9b20e223073190e405322951f1f447c3c80c8cfb8ba352b5120e22495319210fa8b4389fc1df61f43ea9483a3448cae27f0d83a56120fa548eb46a3c4059a890da5153d4b4e229496c1c89212969c4c614a531f51a958bc6423a86a1e66445418a85066f631159bc0c0e315baccc379154c51d1f66f213390520a9ec451d1058bc3c8ec0ca2a628e8513ec86a20de3ed353b26419c6f999f705105488fb179f8a6a0a6f11a32d224091e448e20da912952b17968484fa86a6486a444866e38a34ae91a8687196a5612c5)
(br 70
(k 9 15 0x133066a0ab945875dd5333e87140466a245461a954cc8c1c521878fb29632445212131912d8c8bd88beccf471162f4e5484fa314894c90923e91c1519173217991517305082a2d72484fb416589fa12b93143d5194d98a465215c92a6d0cb3e93b415721f58b150d631a76a52b899254459117d91162882a1298c7c62c5462c85329b08ab15127d21245490c263242511455f60fa28c5462911406668982ae4cf370993e9191d6fb08cc84fa66c3d1e202cd44835c3d190da1f6468cc8429a538787d8cb3448633055c88929452c3c2a266a647d33c8c26b3f809454b6223d47d2e6a2fb4a833c544560a89096c142052182c54ce36ae428e0a9106b9e946a562c5c4ce222670d7583eae4484fac54062a1d7210b99ba2d1723e524c59bc26320c54ccdc84a328a9154c66a90bcc3892a80a3e1e2324de627ccb488ccc38a2e2e4890cec59bc54435193892aeb1157991f0f7da1c4c8c5404b99990113386c4472c7c3e98a5cc8696254b922e909f490b166e1732116390c5c29b21a5c2632405054352d095869cafd19a4ac246299a265365c83f8ce992e4a5c64c53ec86462327d21a8c9c4436a2524718ca24999154667e2227196a12c527eb908ca1271a891788a55f707)
(k 8 11 0x8fa6cc50b9a697b194dc3154611f1958c5c404f512266cdd1211eb12243eae6321cab97e84499c4fde62659617a8933cdd362244ad3d659220f68125a895cc5c2427d4c90228d222224d9726744cdd8b051124a880a1a9ec5c4494b37879f61328721b0712a3ecdc20321435335127a41e5a86bed362645e9328f2242962e950ab9fe2e43ae45e8b129536448993ccbd14b174a91510e8bcb572fb9a91d33441d1e529724a9f4a3a6e83c24449724a83eae49532c758f51c67e8f87c5c839074d8955288ba0f2d5c907254895ebee3279))))))
(br 131
(br 100
(k 8 11 0x96a4af922a46e7b011123e9213e49f9f27288dc8d2f86bed373123229481a429b80c74464439630d3884365291becfa1193ea4721808f94858a13b92d747d91b4d4b4408e2589230d4ac249089b819219191b0fe8ccfcafc0e7625484c644a9128d8bb34548b5234b18c8e51cacb12f4dc94818714962e908b5235cb193e8e5117a8c948299a1f6e597a2f1944890937054243ed361f7179ec447d9099d89727efb8bc652aeb)
(k 9 15 0x10910d4cbac8491647529485113eae486886c45d65752d5cbec3accd295123347dbad2a22d171d70f24696bed723341f57275c3c5cbeea27f1723e87492a8148d3243492a2286bac96ae5f69b1093accd117759f5623357a4cd174251f0c2b324640e227d11196bed7228a9ea5afb52c64919233e84392f279c5f63e497c35234c88aa1e9f87da25cb2f08b9ca61448fa87021e3289232953088cb94fb3b52871202909f48908744a9490b1424238c8ce656511439362048091921e826152a56122249508bd162282a1e12b2191c059a2430d46444921414facb21222f0d7da327120a3ee1a3ee32957591724238a2c3350591a0620b233cc8cbae427d1114be06454889d7058bbed728d0c548923234fd6694a0ba3eae42057252c648496266a0a2e49591bf4529723a45cc861248646c52f88d046a5b1184884963198e9c47cb146288ea127131502336222129552c5c4087d2554af3438c50c5488fb090fa4492acd1194a98aa520a8ca924262e8194310252c64fd20a7d72ae6764ec9dd0c4492a5ca349d82556247d731788847d2b1752c65d6970e22c479c84e93e838a05d61027d4659a102cd2943e92f759c4748fa669d62054b19598fb1627d1d64bdf67112938ba480a943e8e52130d3892110d84a434910d849c5d22f4f9212e517b2180c8d3612180a34748cd1e632549364151b47075d0445d3b9ea3b013c92974a94335058b8a09e50525ae972929416432311a455190593f91b0197891c5cf3909014547f6683e8bf3b232eb82a0572b5))
(br 139
(br 117
(k 8 14 0x1f2649ea4161a2230592a2448d0f3ecf20f54164a9e9f51f3ed929521225b117dae4435121928f3890d21e244def565838bd50d4a87dbd57241443c4438997311f63ee2284a0ab91724a52d4f466cc5961852af5afa3443e4a5c846cc44ac361217255cb45c855ac5214ac8c84b2413f90a5646256570f7a87121a7aa3c234aa52a5e891ea95115b3a5eb97dcd44f5f63ed05868fb325ea325964147aa35123d4fb11b055caa4294b23e884ac4e216a469f41bca97ad25250c95496a192f5424fb589c51e10e8d146c91f697a94cd448548c947bd4589c48299a89658909ea7dcb4909626d3348294d7d8e54252e7d20a7a93d3887d90a357227b0f3ec408cd8894a9719aab038c265a3699a4bc8f0817d92e673eb24888a6a04fa30a352b19)
(k 9 14 0x1193cc6997a34d9234d23011e6225f610e8d030cf5a6951f66993d64b15f20fb3d1128d091a352a3e846a547d9ecec2253564a331d80a943e8954344150ec57c8234fb3111ac514a2950e39c65e64dc46b251929a2951a86a544a92329b19246a6b4cfb2180c2484854676b521e82992890f21e50964a543e8a548d2a4ec87236a2a2ac944a3459a46212a512a44a12c9438999e423d933f426771980b345aa3212e81829311563351a234c59b94d2351d8cc25e612aab2d472a122255629f0f3c91d82859a04a8abe7d5a9fc8e8da2559a1bc8712f3b3ec6491a0a416f253c8dcee6e1b6420ba7d43a36024051511a236232f0de9188d88c147291958cc4236021f62b4f7dae42954646562163191325c86d48d22c5828fb48c2e6464f4fb529fc2e4fe12c734a8a52c5f7350cd5c9235894b193c8712a42a60a89123668e295112c50de415124ed0f4850918a9dcb646b95587d2c448cfe8cb343692d26a7f25a712eae448cfa5c92348b145c92d1e484a5a7f4a98aa54b84066e48531879f6484cd1ccdf6b12e12afb7c821e8305262cd44d1c908b92259b3511b35a428292a668c52e4954844ab369e314cd0e24492a991214c98a7d9d901484771c49539c8c808fb09530cb54618a5c92b2d9ea951a25c891f23e8e75111b0125a25e1291096a244b5128d309191128d808c548a8c4b895528950953ec6566b108d8084692af9968a52ce3610e97196164794aa9462ace1f3d08ca56022547d5883e8ba9531523050851f56650491405122321651b014ab3592f5))
(k 9 15 0x47c8f236658b9334a597cdc4d5727e9f68e99a3ec3ca4a7dd4d23121a9a4b057a894c35212da316a735849dc47531979e642505474f34b89aa1a84bec4bbf68e26284891ba5057ab1498bf48d8c51163cae65e315e7371d25c8f33f63a668ab20ac934c9a9e5ea10d7e90562d1e12770717a9411728b12b66a0a4ac25fa47448e0a90bd50962a5eee5f0e217d215c9093d52a02365eb5809f679cc51d24679bd45994a2db35a3c24ee731724a8f52fa4618b035293540d530579f8a8a62f59abce6e404f505cc45097d890b15ea255fb47212388cd252b97ed4c4a95612a5c9c490a344a97335242c57a81d612957ec8d2f4f222404f5424fb9a869c0c86a6e4252a2ad035cbf4389a61c4c586a6a34e4218aa8c352182bd44c50d8493142622fba3846a5a1c4f31120296b3459ab22e992f50f65993262a1a1668f1ee6b090a52123ca24849921c5a63cacd15a19251c47eae4f60fa4ca12714951f1da99013f4465fb1d1a6236022e50d7dcc65e2e4810b37a84ccdc4cc95124258a12f094a83691a8b0e2b3c25733579a1c4392e4368e11a234da4321a55a88494ef530ef2f21b473c8e916b3d4344fd5325828494f23bd4ca199747147a0a4b0506f5c8968ee7f658994ac8dea143a3c443ca5a0bd3ca5a7788cbdf61724ac8c4d6868726246a3221a5c92b23a18b99aa5c2ac7912a8ec3535a1890ae49546d1e12eb)))))
(br 101
(br 92
(k 9 14 0xeb40c988cd91a2c8a833c8e3680a06a12ac48c9dc666626723808eb889292ae06972460f3038290520b033ae82454142cd1e62b2307921d1a2859b191d622b3781c1516314a699b7708acde070584bfc335161fe3e3347d12366a2d1a3ac3eb960a51d230fd94a3b0320aeb10548c90d04fa7f07d3c962314e58291514b4b40d0e1e6909bcff0ff90c8d9a8b50879a468297c82a2281882d4e6679a1c4cdde0c2475233bcfa1de7d29d2dcb3b20aeb4bc1c7aa021df0150a0a4548a8a9a0aac66c643cc16064848aba483a027a9fecd07fb351b1920281915465037fa843c93337a22919ff05458c54c48ac142462a4450544aad463fc8a91b230a99891a50c6422d1a235530575905212315ea12191a3466c66020e21bd1a7982ccc315ea1431980cfc142629d34f9b93d8c83ca051182c0c2347abbe5a394394ba46c84cd8c8a91168d82bad2f1709abf4ef234ce22ef575842556628669e5de40ccd4699c45dde46bad220829d2838bbac408f6335561d2f54699d522072f1053d50797d8c3f53541e474f2123952183bac484fa84bfcfe3f48c90716274c5ed62c505918e95c51979a0c5287f3bc58bf4faa10ff9b8ff3ac97c55038b8f34dc3a94f3ae2a81c5dd28d20e3bd193f4c220eeb22eff8a90720a94d1c75a9f1720a4d62eff819e5164149a86d549def313f4259a1fa81828fd3a50513f74c24e21031d1e759287099087912b7aba4849cb050fd3d67e3f612cdbb87a9213960b472429a93377bcec65f105909ca818514a4ab0e2728c590c16462a420deac50a6ef8b8e90e9a6c8c7eca4819ca91c144aee23bd313142058a46916e9ad8e948607170f246aacbf4f2524860a0ff094164651ca548c6f4d5098bbad2f0f)
(br 88
(k 9 15 0xf5285df2310a284793bcfa3f47abbd221fa77a32791357a9faab2859b0f1fe1ea66c3cff1ff173d8ff45d4a3243f59aa183c0c48e3286a221ea50a32a5818f34242330964bd47ac1452c0e2e4243bd921f52213d42953172fbd49b91d42477a3254bd62ea58791907ecde3a869928c854b2420ca15299b198bcfc2a62e3f4fa4884753d8cc5d4b0f7f8669e4669fe4da0c5293625291bf59a7fa860e8b1fe559923fc40deb173254aa309b2a60a4263246488b25de15223af5445df4787854c3c54a12c921b050831be6645a1319838869ea7921227a857ab2410a3cbd61e262f564bbc7a8e93d60a64aa442887bd4819c4f206d459c495648535ea852743690b3910a3693aa921c7a8852746d74a950621a2967a855087910aa166c662eeb206262fd528e9849097583e94b0910d3895a514fa4a841ba4950631e67a44539869f60aeb8b84663a2227d98bf426e620a94e6331775c35de4353b21a870fa75c149915a50c958ca622bb3b21e1b090ad988a54c622828a1262872963243d2d48c4b5399d92da9bac488fb3f86c5dfed3)
(k 9 16 0x22287a0e3e4e98b88bb4e76a50c98692112191ba505878e928d050be4652d52a5c9ea0a21a9151b262ef520620d46698d34cbfc40e3a133037a8971ea913361e07b50b4c1f2d362c249110e2f899b25462442faa4314be978784490e48b2606f53362eab11525c43c0e3a4cd1b04bc86470d25f037a84b8fb1140c91c35d620248e1aa166864c05032064594621cc54b87928da7090f940d4240d924054631499bbd2e69a940c254b25160c530952c951822e5ec9818548f2324c2a305f9685f91c852ef51de5590350b341eb3514aef4b8af9de9751446a56463d42a6623ebe5096484a88fa5e430969bae2e10e1e54a202ef6691775a5c132379fc8b4d91525d4a1378abbd9a22d1775a84475093f877a9462c252e4bd09819091de25e2f1175b260e405213ac86a4248d378a9352a59a1171714a66d0490a2ef98192375a844866e8b852c5c87518456433725e4866e8745e0611711455172870975b249090948c84cecce1332144452932282792764cc84fb15243099b8a2c55030f252939454faa3254989030f257274fb218bb4dfe1caf311d978f2394951e52ea524225e7952825d1b212fbd4484a59b8ce294529e446881b4cfb212562eff0791ff2120f2f4593d1ff210e54860f2f3e8978490725d3221a819e48187d1e6b7214bc958bbac444f20ba88a5c88cd4fe3d521404a17787f9851127a88a5ca154b361ead)))
(br 105
(br 90
(k 9 14 0x1dc3ed67472027484cba55b171013a566e720a40c51ace2e214f92767cc0dee2629dc348ac0c415039dacdce7d22a8190d588425d30110d8dc14404b19294d909053a62a1019f9e63b0373817d7197c344d662435f23e48591c244350153486cc480c8c9e43491c050a2767b81c75ee9b23245df6849f2425ee22e73c74fb3e4f750850c5c73c0d093ddd2a52428e9218a861204718c83d9c4289f6414f73d9f61a2623ec7b456669d9f6021172121a8ba42f91178e9ec7d916485f22c486bdcf67d1178a9f2a550898c244fe2e91c0491a62296514587bd6d013dc844ee427383dc84a38bc543389d8f7218b9cd5a277010ce38cdc4063a1d61a8c89eb9c97a7b378a93f3e49b90d585cf15909e43895b1ce7186886c8e030526227e718c89199c36b9e1ab12622b72123a718692348602f74dbfc8483eba43bc360a778ad0c92328abbcfa4c55a3bd424c51926296c34e267071869058c942777f8829c43e65e20546829f4e907918546979d2ad21a8aa5e2467fc356274a862e0fb0524a56c2484ba43d91e518ad26ee24ec99bfeb61c49b55c35eeeb)
(br 94
(k 9 14 0x86ac47ea02e70ef3dd8a09697a36ef236215570f13317598ef39c3dbdc28dfa81a0a22c5ad5b37a46889edeec5488b1048c0d1b82b9c80880a4b3f47c42cccf607192c150191bdd371d1064a83c92a738b87ca0298c5d1f18a98c85154c945464308f74890a144e65311a3c99c39d378aa8cfa232711f4918b1988512c4fa18471242889e486ac4bead0f7289373c9010f30d48a25161ce43921454ce216667d21a1ee891ee71278269c50e4c438c8d628b23e416422026d8e898a02878aa653646456a0286a333121a8c852d0f3188a2496a2ef913d88a0a4dd464dc4d58b11233014c50f157dbfc24b4716643cbe220b31f4df258281f64b1124a99c35de21c4550e892548a9333ee22ad10e4ceaf0d7f84450b0d0f27d06f7c925889494e4488fb2582a24116b10f3210ea3c8faa37f84f623454bdf6ad1624849ea45f2184b12a29496b3fe729186a562e1f43e87da447d4489ec5cfb14748d23254ac142447d448388793ecf43ec7c38bec1e4fb2556c440ff445228906f48a549b0854a9f6662553b7d855a245882192d25dad22958bc35eeeb)
(br 98
(k 8 14 0xab88bdc779177c87ca6b1145dee444e703fba4a38a88ca22e98192f0c2a32068acf5f31722e4d47d1f29ac94418f71724a8b93717d1f9abee22f79da94819fa21dde0854daadef1d242829d220a7d29452ba62e1c48925442a6c8b8979d93622298cec38933233986145d4aad7bc249b8992a4b32ae4217c528bf37475237488b2ccab8288b3ecab43903246599572128c877782fc3c999f70d23e909570507186a0655c744595609b54c860a242ad84c8deef51065c490a0b5b3d8a3119b59054894a7b8b89d4c89688b9ee2a8713f96a8c9fc15f63ec8a83ea5d173d9372110d4443889998c24f64dbdc1f6767da8d5aff)
(k 9 14 0x404f742922a1086a452b0920623c892545f112878790f40d092130d21deef51ee21e4962f2d275123dd421f31721e8ba3f094abac9b10d39c86bbcfa117868434f73345cfb82bfc3ec0cf3d3e9f71782bac7d8e79287b9fe9786c252a12f0d50ac443a3a40612414a3a547720a97a1dea2af530fb43cbc426627a8f54aa4b477587ca9492a1a21e031d3ac3c94725d2a25f0328f0f43bd5de2ac2767d80886c052b0901f6773d7c83e4fb317da945891227af950884a0a7cdb4ef494fa4953d0bb450b19e9f42666f0ce429f67af9147094abae2e1218ec0c4dc0445d2a2c445d3b25a56070973acc809ce1177d898a2cfb45c20e2e1e47f1b4737dcedef1152851a4317041cf492cbe2e2ad33106fb0a50b27d9ea63177bc45d64043ec843ae42630909f4fb86886cccfb88a2b3b2424862a992623dd213e83ec8480bdca326286ac5167d8a2cc441cf41e5471575c5dfe3ec49642eb0978684b98c9990bfc2c5160be1e5664bc84a3808589473175c5c166790791f64ab181b9c368f64ad3b4b895a5c80c8c4c90d38cc4e644430d843e8b3315288bc7d2b10638cc5d6f78489728c475fe156671573787cbc87a468e91d27298c3d3243d0d999f626b2384bddeaad))))
(br 89
(br 117
(k 9 14 0x4787721297a182566a8cc26af5323216a71233252e4ee4943fbed0f2f1117da1241464c2492a1279a1d1c1f52e0fa84a5d924152f5a8b9324255930920a0df0f222fb5c84a9bc254e27d64d44fe15324acd37c14fb0fa928fb12a6f0979c64a7d3f95f3ed0ac91d28e8c924e0a494e94565eb54d8848fa4bc35c156a710815ac947d9251ca9fa668525cfa84a544a91192b3450511284fa22b2f379054a43e9cb3b4b9055a91166ae633071053787d8892d143056686f0def521f0921e0df2d7dc457221295066a54de284fb6d24b41648848cd7aaac25deb2d24a0f2559fd730f2122c4cd12fa092a7f7ab24455113a4ce28a79398ad454254fef56488a97a790e9969fd72fb9a86140c97a7a82ce437a8cb520a1f69a21e799e8589b45d96a5c50925448b52c4e220a849c5253e86d07f339f4a6c244252f2d4ab247489796d52571b59bc5c87958cd44ab25ea32511829252e464a560ecd8cc5c8b9071394b61b176690719b1706f4d4b98bcb52e45d5620f5319a20f29505253cd1c96a7a5e89cd4c8f142233353cd5c504f31b66c5e1e0464cf2f8ac1c14240c5d9b0d0faf95a91d1250fb418ec1c8ea5e51c336823366255d1b9ec5e1ef50a59292d8b8a590b0725cfb111310fb4116a4bcb43c90b3d8bbe592ef)
(br 135
(k 8 12 0x3bcc51013ed927f2365589712e42aad8a24b03236ef648799fa77c6d4b1d11910f357d8a6a6a73a2e7321e0224274a14529113250e7f1cc74874c45f69762c242563228e9199d177792b07977aad2e1054f62f4f22e732367da1cfe0e97da047d885649563ed2f5b242ef62bd42471b0618b9ecf21f517508874bc988e9a7c5df60c2875583bcf267232778ef39a04b1a9e7f5a90521cf32066294f425fb2b2a68b8fd79bec7e8e220a3950e5d448871e52aab4bae43d850a1d56262929730924a2852a3fbd66a41d094045583c9932b0feab8bbd63248c8091b9b8508de5599c974ad0441ce64fd2f33083c8c9bbccf24ad2e0c29555c25fa3cc51cce2829ea5a798b9ec5aa4653c64d5e2e1317aa031739c6ddecd)
(br 115
(k 7 11 0x1573342455919314809025888182bf5f618b0541c445f72d1f6fd0e212b1f7ec26964047ec24809fb2b2027eaac83bee66b914a41572848a5a76b97e87eae5de25a5ea7eb909dccc8ccfd72fd7da8c8c8358f6c92944c96a9b8e9251f63da1d4307d5892b1910a9b8483dcfd091de475fa7914f95a2e848a89767620ac53f5f61b43c975569724a90a123bc9b8ead57303)
(k 9 16 0x1055c9196681e48174ae5f62430913d8cae455b3462be4668cd6482eae63221cb962bd666972b69d8f30b94244bc74cd9993b9fc044ad92f58c8971eac9628f50c58aae5f6a30f51727abee6a16a7aa0a4d5f6b92122a2f94054a7ab24fe1ea7f10aa362c6c8487da5d720c919a5c94b379d9ac2e46f4460a7b1923d4a14059a089286833544572ab1057a83ccd572fb3f851bd49d8a12d4f64f5567dae49d850a76471bcf6202852545c9427f55b36321eafb0b94b957191ea5cc147a94ac962c0c11964a1cb90fb23ac948d0a9b276919234d9237eb345c8fb2847db250e324b51426496a42c8d367f0f96491945cde2e5177d880a3a12b015290125612c916ab91d27eb3646738d88ba32cd27638866cee32202a50f32f0791c49f474dad439901232e5444fe26d172973b849252760f67f4383cd7d37018e91d1fc338e63fcec9791d446769b66b243f874b16122d572fb8187309dc0c1f4959dc2592872128c9facd0953990e247094444fcfa45e5b19102414fa4b5094ab149da46fd5cbed2f07091c1d172824dd238b91748ce6cd09dc944d86143d05173f923399010a186923809cd9ac90f25288e99d075c90141c48e1a1cc9b2473b8099d9ab58d89d93b9bb34ab232496228e9ea1ec33a372f4ed9ac91155c99a8ead606081669731b518f348c7991591b3422e81b25ea267014448c96b035c9074cd9b3b2ad2eef))))
(br 92
(br 123
(k 7 12 0x11d18a8fc24849014248ebf68e4b4ef88cc447c30c76b245d093ec7d93b8fcfc8ea2e84cc4ba1372f3ccde2a445d533188a244851d9ba2e8f8534c62213129c4676970a962889152717e88b7787f2a27e99c3f8fd33d5e7605ad2e5e7f152674dc8c4a52d7a8a94844be42f587a121f76d828fb11a548a938c5ca0916ef054c95d28fc8622eb)
(k 9 15 0x1ea7dcb5151ea82895669d30914648e0a12e2362ae9247057d8cd1213a66b4f11a0da90a364648446ba66a9726a8ca8e033f19a519214f52e82a2228c9185d82a5dea25c0f3434bc644383c97c874ba3603330e94149dd1c808792347174cd67e405053ed41212728cdb18e4458e97dc462b0303c91a38cd5d28c9ea2331f26a2565a46ba61228488ba491a2319829112c48ca22a34141e4719a95246ba48c919378f59a87188cbdf6eb2028891116b1545d4675821e5f154749b9d71122ab581bbc223171358bcfd332328893f8fa2e895191f45c8bc04fd22e8ca66fb22e2621748d74c5e6b092127dc452e213350e93366a4941e48d1c5d3358b8613ec38ceccd42632122cd28c50d8c5a9c63b3f81b9c5a88bd3e2a1113a8daa92543ed521dc710e290a025f5aa3415c7aa0b331b5523ecaec25fa913385ad5c84d2d2f112379155a836a0c82a246f630ce414f540e2f4f06d174c2873f8445d258d8c8a879448da3388340e2f4f0f23a4b13387114f8a9f6790e277ac43891ae98b97c1fa7117c6d9883c8da46cd43a8afad74f46c462a874585d2545318a770a74f02692a613588d11a712986b15a4251a711b6221093894c1c4a65452d424e535cc4ba870629dd2a48862c15123f4f21de4f4b19a8f33bc88d0e42ad135486123c974e21c47a8e290c8c7d96a4d52184974565f65651648613114697d2e3bca91c41c4959a846cd5472f99c9887f1165f978ef2a4f617ccf1706f449211f73538890a527106d38921469e4be970a9928e94c62e5a89aa8697849ddd70f))
(k 9 16 0x81ab4184fe890e21ce8b1fa77c3c8b9ce77c0c7e9def744a442828921a81a448510d38ad5ee9b16a92854c960a125a3c45f63ed5a09188bed2a16b0d778f93ed31435050a998ba43f9454c51a77ab4469de958b888923251230d0e2ad122951257d842bee220df3386a6deeeb0fd3ce661127f2748b11144a5e1e28430a243885344a5dee3cc4868282be43cce998935243114bc3c254891c52e22f35446624d43f677117cbde1212f33212283358bbdc448714bc3c45d4614199c5d2e3a4fb4152181838a2c91aa437a6a48646978797dea0551b5124c8236470942952f74db144ba2a879178188b40dde11671116ef22ec57b83dce2ad12e9521e23ef94c5eec584884c3c54bdc508a12730d7ba06ef489362450910e5185498a874bccc4b8568ad448db4d15af98bc0c448713bd1e3bd2a15a62a2ca90952c4ee3167a972f89712f093ec8b43c3c43d0d12f17778714248fbec448534bc5d0ef77a8a123c5697c4a6069a9c4275122128890f354855b2513538a32951221c55a5081555a4aa2afb4245692a2149558bd66a28552214891524753d42a8438a56331715a50838ab4959a8a154bdc2b4a19793b478568ad9ec5c98bde224c4a1a468bbd61e276a18f5a3c747acbe06ef75b24324509464bccdea1fc8c88da3a4664cfe0246480cfc569431581848c6f8c992f524a7aab40c98cc149aa1255d626af326a25486ab4a19fa2b03738a7c553f0f556cbe2a64a809015095a3f52a671018b8874d55a7f25c749ea24b3556942235194abae1e162f54047aa026d2544c8619aab499a568787f3f63a8b91791a844750d446662c480c751f43511368bd1633591a6c263177a925828e91358fa55258888fa6c1856a26d633586badeecd)))))))
(br 115
(br 89
(br 92
(k 9 15 0x2249316a4997c1faa526d7624c499371d81a4f2f12d829fa1027ea8c51882a05769b84c7c2ee5e4748ec5d422a485952b549c3c4052a4d819cf6a10e6950b693878ad85ec9e029516a9b6989b5d91f4bc5dcfc7e8fd799015ec9c42533809097985ec04576028490b465097ebce4e95202849fa1fabb0bb8ba4f01998ef3f4939271034f9fc2c29f3f8595b4664f0921693b4e3a85519bc7d8ef80862952ab07942616738786718226ccf2f0673ebbc3c8ce474fd609530f8185090711197c0c7ebbd4b1d041d433312b1777c045285d20284cd511212a5559254254f85c3da63ec7e9278ec2c7e9363f52d7dcbc7da123f4fb54c7c4cdfa45d3380bbd4625b2f47c42a3f090678f84499e5e6f0ba4092d41509212fd32a54445522a4fd8f89b3f4dea30de26cc53c8fd9684be23033f5a626cfd34e12a55da1c24c439ae963f50595839a049324a84a1c84d5e1621c5a98284a14a78ba7955888a3b0342454840c0d8a4ada70510595bf483a12475fa17c9b82cfc4752b7e8998ab9fcae0b1f3bc3f505959053f5570f3384152626c5f40cfc425fb0f24e3ea66204ab5a8ab8bbbe02040ad49b8085ad0d0b82cfc85842c9b2ae3b3f055d8d3b50e3aef80c9c1b64a8ea0b0f0be93a4610282cfe3efd1623f47d4985a97c9b4087ed2cab42e1f097987ec7d0f22e26afd4163e879bc22efb41e9e41cc58789adb5418fc4444519414d342484bf50a4f482cb4f2b111d80a124760a42491bf69e212f34144b6227ed3cde4246293b69c1418e667da12fd8f8f320ac5212fd87a057697)
(br 132
(k 9 14 0x529464d9bc51d0f8290f7495a2ac74a4299206028f04f34e0224d3121f25589250df015183792f1921e80b4d2a28c9512551c74519194ac04e64950f1192561ef31564d61f0143b042c63248409336d35631916226643253e887a1c93a2e9fc744381ce164764e43da699909f6020f29b28c28e4e23ea34da6426d463e89738ac61a25c4da3c4cd0343d16871034589b4bac44b91e23e9b43a8d5a10b26cd3928db5d097a1a4e1ce32698fb1a70136d348ccb44594621d2ead0973893f47d3669c352ac9090a4b43818f393921277253a4fb48d2e0f6292993a5e61d286935472734c93a0649de69b3f4de12b19099132a337c9c464dea5162568829d25899ca31018e9213e95af337a6e7e3f44490ea50fd43a64588670faa33785295b494350e9b1a63888695ab14d8ad292894350e970ea0fc5f4087ec44969fa4094a653250e958f87726a8724e7e9214350e9910252a6a649330969ad0da6950f3939fa50c83a866343a5e1ebb)
(br 82
(k 8 11 0x10f21ee90873cd0210f0f08745bce621254ea0487cc483c75d21a62045945c74f323aa08ef98c3dfa10f0f2062ae1e9d34c7e95a1de878ea2e22c524a818a3988d310e8b5088f45c7d84d9a71d81a1e2203bc756b0310e2a87d24f1d3c9cc4393325e43c0e3a8b10309b37c9e5e1362564e6f9fa8e02c91fa7989b4fe023ec87bcd0110f45bf6623ce4e4451d11593bec6291228d32fd1fa2664e27e4ccbd370105264e818a9fa26c26e7f2780bccde4650723208179c564efb22a2a492b4e23030be4a93124e8e8658fa0692fd07911d23b27a49279a9565e0f32787c050ebb)
(k 9 15 0x1fa77a5c25e020ba3ea5ca344b0420649616809de8151af406f444e2bb1dec54b90b3bd4621e819c516ad07125ed3116ef8184ee0693bbe025249ec0ca4a6afd25f0160a8434e9634ed620e81dacf345869dae1628c3198a7e9a6accbc90bcc7e9a76b5d8609a66b18a79a2c4064e7e9a63f50562aed0225c8b49899a4f0164a643796227ec94b88abed0b4044fdf680b25464fc5e9623ed1121ac943cbc88844af4b11f4997ec7c8aa461624cbf63e40444451629154353258bf65e6f5d82c51f5dbf5010c99791e7790137c1da629e91a0e3f63e9704860e7e92180dbe5e3f63ebb20a3f64623ca59bd0d484ef83b4c2f5d213a3c8798a9bda60df01099378799bd03055d86f414e94b80de812860a7ec7d0b51cfc51892a3e863bc4c96a8f9d9012032513ba7a4a67978b516a6f0be1ec92cbcde7912517b0137a8e7f038e822576fd2228ec0c2b5921471d25e4ea257b0108e9d48725e8eaf6062f60279c947e925073a7c34fd14197c044fe02f3379030d35ec051e43451c0425479808ae9e61ac9779f4496062ecc923c5d9bc64bbe1a19c504debb7e80ab415e9dea31ded30a34bcdebb80a6448606285210326428f3c946ef8692f3bc69946156d33ca3c748f63a51e26546145474f23ea8de62ecbd979be02b51fa28c47c0c4bd03498c89aaec509e4509022b592a315ae98a8e94bc748bd3cd0b51a5e6f09a902a35ea3e021772f04ae0d0b518bb979bc519928f86bee4e9b))))
(br 93
(br 74
(k 9 16 0x10303fc5d1981c048ca3efd20248e1a3e8fd27f194043f89fac4bf0d7d860c44fd22301097564c944488c064a8b85892d1e53f9797df70d489034648bc441e55a0ff179ec049588746e06fd52c9c829fa4850343890c1490c04628da4455b039292108752962a7c0cfa5154f07d4690f69921515273fc044093f4468b058b85f2234f24e7ec7c4b62e81a1c4388745d4a45d23939fdf6b920e465218184d87f52c0c46e2e26c3fa9606fb8889fc0c4fc9e2f8fefb869194351114a3ecef1b23248d1988a1a8b7eb344367641d0d1a64ed36908ab93c0c5590d4b855a5ce22b490b34589330d4dcfcbe41d1714d12f237ec363e2944494aab11a7e8a1c34be2870d93a5c8b919405439a93586a1e1e204435021948d2651247cf660a8c20f3bac845d27809ee6a41e222448b2344da6646ad2324ee4a534a6ba4cd93835d2519061a6c051f8ba94ff0925a40646908a51f68224f0d485324450d7d88ca1a8f9ec5293747d82465219fa8d0784884c9c44c6486a3296a12405090c3195290323e93c35213dd340fd84c6562c11092772d8688b3043a5533390c1d0e213192023ecb18ca2282cac53ca6c7d4647d632112349df624e9aab49d90eb184c352eff)
(br 84
(k 8 12 0xad2247d9dc7d9fc7d9d25f21a4356a27f192470d1d243c55f610e4c96b073f4588bd748993f844cd497c350efb98a6c3ec96c4412796bed471908798bf5121f6889fa8762898c551174a94519057481d5370d136e95a93f20b2d7d88295a5d10d4894ae9458e93145688aa0b216292149c568e32f4c61a991278c93125b358aa1afb21a10d4c4a31556a2d0eff1055a82e91b0512d51855a8dfa74a0afb08d82ad4fe4850320b170a2c0d2d88a0a237037ebed0eb9)
(br 94
(k 8 13 0x10d3fb34c5122ab28c8087dc9c7dc341fca32b28793c05220a31fd2224f3143c349892731523150fe5193549d0f017fab42d4ee19a98becb521e3e24e4367efb10ab52f89910d3a60682a02b53f84be1afb21b033f491a5e9fc044fe0a4fd2f81881d3c51cfc4552145a7e81cbe031d08ccfe0a7e9197d88981b340a39fc5497c35f62c5fa48d274fc93a422246da99163ee7f2f80cc4de40d3f1d24652358a2c404b11632f27f6b28cde21b3141d1543a6446438c365a8abec988b11c61a43471485d20e94c9126f80ad5fe9b)
(k 9 15 0x25e82a02838e92c5fe9b07f528424fea56691140421e031d4243ee6acd5698a12ecd2124159aa307da027f5187f34d0e66a94c520a47cfb58880cf4b11a68752825e86476027d9fd46b940c5c12722ec298aa27f668204fe3fce2cd4b88484d669fc439dd465598a4048707f34d224d50f0933425e9169bfd5a0df3f031c252e1be7eb112f8aa7e9919219a9889fcc65efb27f0958901202c92c56a7709ea6646a791b41e7e13258c8dfe264c921c7eac51d107b69facd16a4c962262b143bfe5e8b4dc341fe7499a7f5289ea958a18a9ea948713574c244f4e9888888e33d8a93586bfc88a6acd5686f0decd3fc839d2669633f06f31c6c8ea0e3fc74a1a92b362a2c5114054b2f4d893a1c5c922ab0939bcff56a648e8b17f87eac572970e9438e9698809d3353f874a5c404fd979d2875c888ba58aa51724c8875289da94fe1326722a86cbdfe2c45261a53d1d9291d80cbc8ec6cde9b368970cd3fa8c212cd3f87f34d0ea51353f83f9ae7a2653b74b147490e1127f518873a4a31fab110584ad52eb91fe2228e8998aa0f2f14697bfd0e434848f2a9bec8b0e93150d9da64fe4dc436a73f46c4954f3162b2f37a6d0203a67e975caac49d72a31fa4bcfb3a64e0e9a692c8eaacfe4684756a84aacb1a4f1721d722c693cbce962a9452abe14a1f50d37d4c639f8b92229291547672a508eb260e8a94ab597a6cef03))))
(br 85
(k 9 15 0x93bdca908f3693f3bc0c8e91d8692780bbc849d2a51528b90f34dde3bcf31e7154588792e69bbc12e8a9c55a1ed428b8e90d2a50321a81bed3640c459f614b43a830f7788b81c544c552476064c48b13187d05defd03f9860625dde1ef173ed523bc81c74476071345c454ac51f611d9aa1c3f91ea580a12404c59088e88f84a2407197c7516a10446026d479429108d8087e9dd4222e92a4e7762a96061428b444509fa8891780a444ed2780813589a351715116fd508f344443d16fd62a95dec10c52b5018a91260844d0460913598e90115a80c5531304ba41480b4cef1164a8fb404939df155688f07dc550d96915a0a0a5d44d6440425c35f62171345d1d223dc1a6898a83dd131d869d227f1d4c44c481c74acc9cfe8980ad536bd0da10f38c349b2b52e0e24d6061c52154ba4909625483912ce30d0973de1a476069b116ad5a81c4feb50fb116fd9885a9594d516718aa3c955eb344bd4a4d4888fb80a94fe53c58cfd2e0cf0f22e11a7bc056a84a943096a2d61ec111d2949e9d3358b892a4e50e3b013a56a3a6133f3b85190314af734ca38b874c3d1f849dc3ee5634e2e81882a124d6034f03cc054a1dcba5f9f87ba134d1fa82a133f8f88bc9c4691162d3c46882a6b438bc261e974a887a5c1ef317dc440913f9767e4451222e8fa45214452f050673dc17d1f48885ce4913fcfdf6fd5486994717069a261e203312ea1c565227f5e85193d8784692f2169c048ba1e1473f097a1c9e3a3049790ad5deb9)
(k 9 13 0x7fc3486c24a1206778ef43422e1a779f5fe24b033bd4aad22e4c916244997f82a5ee74a455a223033bc8aa22a952b143f612314819928b3bc84a554ac12067ea022a60a41482c5c8486294f7497e2f5712d8bc1e163fc4151f1be56951fa80bbcd6203170832467e7fc0c80bbc4162ea91014a8a940dd2ad3dae45690d2b48b87f9dc4fe0281869311fe8ec3452e2b01779f477a956a44c50bfd17113132ff45c9180a540fb15465fe07d8abfe02ef60915304870fd41501379de23a93c0582910fa1f60256834922454fb0125582ff5e84bc140fa7b9fc044b837c05820f637c062e9520aa91024893f809fabd025c878eccdfa23b2745e02ef5ca8c809230eaff4595244ca921a2770d80a560628422cf311405de0fa83bbc3ea4b0320e3e891bfd170d09512e7722e1a436070958888917032264caa58a4050550480bbc838809b69a4ec40c7456a3a7f3fe07095c92324707123809017fc543fe5e22b2f89901918508a149c74899fe91c04272757fb24ef0d12f3791e1731d2b44d493478df01369152028e91d64c1c479fe9f9ecef0310315aff8aa0a2b4c986aa4292a18e84ca855a2c4649453b23a9c91d909d61a24e2662a7928c91923475329dc8602ef5a89fc150140c80bbcff1238988715a98a035d7fa2c2b5fe7e91d23a90bfe0a205230144faa38abfe029911d4b64a464b947458cc5fa23a9ca073f82881146ad8a883931a3a9f1312a7bc8ca093a1ed4727809bc8e91d828b10e31d8692306d7f87f1cce3211fe1fe271511e3dee227ef744eb727127474df0380ad57a9b))))
(br 119
(br 85
(br 67
(br 139
(k 9 14 0xad7c8bd3061b2f3cc5c97a3d9e719056a0363978a5a19e741091504619793d405e6c927a444c132cc5a08f332e32434c53cccb64a5c60a3a3e58a4351d8c860c351d0ad86b165aa3232509f27a849d232d8691513988be451c357a3e425dea51e1b2d5058a49d2d11f968ad2249ece65e1e4c14b51ef964bac48896aa29ecbc4a98a5332d9224e9139450c7450c48cf64ec98688aa42b92d2268b9284b33cc9e02d310d9390d759ea192f526a64c356228660bd4ad95b3d9374c5e629a8e9ea8adac8e8b3aea2a79a1ae6423d46494b1d21a3d58a324c547bac3d931475e63ad1e23c8abcd8b5b172325ea21ac98e83c916f54754b439ec3c4449cc35228e898ae6021d660c35313145e9ec23b3da9a3e1e4c4a394af54447c8eb88af47aa22b9131888d39d86125eb6cb9689523c3d51250b04cb131146a58093188ae44e50f88b168210d509133b2835b21a5689109e9d25d124b454d058a531314289521a6d4887593c4354a3c474f54c41b63a7ad6cb64c53b69b2d92f7)
(k 9 15 0x14b98bdd1f1f27589ccbc315fb4769848a3c3e672a37bc4c3d6528e860bd65f030c54b8c52522e63a9125ed61e46091d4c57a91478c11fc9779c3c4888897a913051e304c551836b04369824c5015ea4422b1d5c91162a8ea606d98a2a3f6334b146759a7130f5404db03978e507a9b61e7ca02c9146c5305e72703d65f031d652c2c7ac3c97a9e3f50da3c4d4221af71114365e0ba75a845295a1945d1c542b38ec0c759ea2b4a1a863b0f21a40d0d56881cbd1d50c4d9222a88a3b0309ccbda6a5c4c98943889397989cd0e3b0f0608da88a2b2f47606879034e4f789d04888f53de26858568db1515b210b397a831d819291669895f8aa5a0f6b336c44444f6b591121715a1c74575398e9314a5358abce1f4f5c80c2a588bdc4ddd70b13997a8e5054775898d1dee3ce97131294c6d62230b476864b5310a9a0bf4a5a9f1579c3d8a8b10d9393158880a1b2f2268ec3c3c93a23cb372c0c7c8f956a8ca08952465a244f24e9caeb0a323a435232f1124a9864ed323a283137c91125b0d75bdd7a4342c97a36a449d10f7aa02a526a2028694181cbcde0eabd274938c26d88a2582226eb1f28891d276022769734e1b27296a3a223d5e61648b4363b0f21a49d13888b328693d65138e87f2449d0a55990d44984569668b97c0d923ad0f1412961ef324e3ae1649cf789be442e5a64860c4c25e631d87c3469a1e9393b28e8e95b137bc458b25))
(br 75
(k 9 14 0x1170f337893ace464b447c3e2ec10ad16280a564a4f44aa7b272d66591ef78bb2428c878918df0f8bc858a1d4f30c52262e5d6090124eb103cc3d2b3d6497c22ea322f2124648d1790c3c5187ac5e42ad628ad1ea1be229508b9e55a4ac84569eab11125a888a5521928d355c9da7a4f6ae8f8b9a592eb0da22f274a8f521a896086d0997a9278687ba2f0d659c43d47ac7447c35ee8924a27b2508f96c5dea49e1a9564a4422286c7c589e7276489d608b1196ada0891880bce4e8ec84b106f8ebdd6a9b07bbd5821eb0f1114749dc5e02f7648c9202b54d822ef73687bcc4648f78bc9cef011177bbd5961ec7923e445177bb255a22e929251bc8b8886d1e602c94a8a88f5a09e4953dc88ab47c89588b258aa516b1ec91b2e1e0f665c8e02079b18951e64f0f7988ea162034f91b94254792c686ad21617e1ef34591d4845692179c541acf7919e68ec056a2a488859c9e029511d87a22b123a7aa220f31543d2780cf4968792c698b942e95b3794191bd61e143879a7350d23c9a72380a232112329b318092d88bde2eb9)
(br 59
(k 9 14 0x1829d182f713ad31923dd274c582405134c51d69a6440e32475231932f23a60c0cf723ad386860a47552460c9b69065f0d25e81923698cb48def1d1a64bdef3180ad48c8f79888aa3a93a8e0249c23e4f01226a160880c9c8ea4e89c3c44e3b031137c88b2562245c8bc9e02f76487e8fd455e6a33dc8aa1e819ef1d22a1fca3a084ec464a3de2f2762a947b94617c258be93a6417d174125a4861e14a7f28e4e4c4a57bc5d8a0993fc3d031322a43fa962ef7132d3086a54b114313879ee23aa581a2d9249d0f40c89a1e486068b1121ee6d5293b251ee2746d495419390d428c981a641fc52a8e4f1760bd44062a48d3187a221019ba8c36ac4f78e921305111fa8ea8531898254f2d312aa30f54748ec0eee43c97a3b03b188d272989b51d89a2e8223a9ea2c889ea89844d052d93a8c2548d90b4c7aa3a9888ebd6264064ef78b8a340d0f1318eb9414a859e92f484f749c6d4693124f5520624ca593d0e3b015aae48b93945df24b62a1211e647478690d8e9412834b25445dea45d412ac8422e82484abcc62e45e1af78784e9124452b2511a4490d4452b175e8a3a068bbd443511a390d143398ba0c0414cdad2345e1a5056b10b177ac3c0a1a3c5e1ae560911088a467ba2e1e40dcb411ea3de1e72c5d7240c9092b0b4448e9ea9920626289889f2116a1226c17ad04448893c952485114a9114ec94262f74492a254c52984f2c6add04951417cb144ea3a2154aa1978a90ba4b6269e830cf5eea547c5d9246487c544c592f911d3895723cf728e6245d2360c356aeb)
(br 63
(k 9 15 0x51a9469a06f5085a8d1640c97c056ab906097b0b51892c2c72c0e5eeb072a02a5819d63ac60bd45aae642454a5206f5053e2a8197d164056ab90b98abacf2571720eaa11e5363cc3254a5ccbd1217af315b2f48849ab4890c944a942b57a64a442449b112c121ac914ab314ac597891324c5799be4a4d52331436b0480a1ac94c889be4919213065f0d0799e8f39089d3047997c0423cb380a944f491c748ea9ea0cbe02b95ac9c224ad5053d938a0a24ad434d389893c4d8249d3d64891c9c91a430f13d4044cbcc2ea464ec10794f64ec97a83d58b2d34c3169f0f0a0c053d64896bccc943d8b275282a29ea832f28e0327242d30a116a8d90c3d7231496a724e52da9c4c3e58a5cc844b5418990d3c90f628ad485928f22a8c9922b4c97a85098b392b43cb25f32f1ca3e50d628ad5e8f55ca8dd7170c55292f32d224042f513115c8c50e54495a628918694b808a581cbc304bd44856af52221e56b154a6192840e3aa5246f53ac445135292f75b141d71197ae516112508dac110f435d6262a0c754ac508ec3dea08f36c760286b253223a4765f0d098c365e9192f48e3b0111d80a9425f318e897c7602b95a931304c910d449422b57a5052343d8a2848f64bac475014351248c4452396ce55a49c91a15822247aa1a8f64a44609014c4ad28423a8998a7a7aa028f6493150443d5311192f962a947a94148e02244a32628b88ae62ef7)
(k 9 15 0x294f544c183133d6824756b031163062644d4a49460a64629828b7ac3c5290f7a9362f4c9192a51fac189b4c758792948ea45a6244eb122368f2d3069bd4a9bacf2095404892daf488b25222f5466fa0886b14c92f49b196f521a264a536b0439426ce2c9699d6a910f25e7cb4d7a445824451d43592910ea3c8bd37a8e4a4744f0ad3251d86a02243017cb4c325f2eb202a55ac9c4b5ea0dea53d5190c17acb64e27b1d2946293d649822c460c853d45bd61e4752d43c1230d9c896c35ca111a9cf61ec109ec3c96c4dea2b43ccf44acb5f2c975c5c19317989822020df1d3e64a504a0be62ebd0bd92a2e3f4f5a0b040f536c76824749ca6296c362ec9488bd0daa0b041ca6d60a642b32f25f31486022263ab54d8a0c5d0d22f0f21e45e1a43622c12d47ca3a87a220f596a462ec9758a0c452547480d3422d8a2826d60bd4476261171d8088b8893d2c7310ba8e8db4116a549172d8bb254af7)))))
(br 89
(br 75
(k 9 14 0x1cb1932434cc986a02496232715a72a3a34e22435110e5b3a871d64c0c8e9d64092d88833a6c1f622eb64c1c4450192911a0864bd448592eb2e6060b59e962eb83a4c9493221a9b33845b34809ca568ea9b8393b43d2711620ee540676b927645b352723033ae4cd0d3b5a1d1640493b24b9202cd25a64a1e763345899a753e4a98b134e1b1d06723cde31c3c21b354450ead0637a896c844ed5319d0e37cf5f2c975c5c6490321e3a162c910110f0f609926108796a8dea12640cb458a422872145892a4288ab51d3c89516a4f969191114aa432572b25d645d0110f8e96ae55c8ab99d1d25aad2aec915a55d922e61ef527e4961f01081284ce8e8b98792156c559b0b01f4568fb252d45693d3ec064ec94d89908787d051709b9389e97c8787b25ea48c1f6428a92727ea5c8e0210e8b87d0443e171703ec8526b55c9172170f16a64a4616b3b26e4f0121efd24a5694249e464961e24e815ac559af3)
(br 67
(k 9 14 0xeb1d645a4c458fe629192170166a943163a7a8c53d50d75a641467d378232a09f5e66f9386f45d411e72d1e68bc3dea25af543c81a16e51ca87c35d622e4ccde7d2671d25efd26622e0e85cb485a3a3951d8a8a0a2a7d2371d8091546d3323679a2dfb3708b79872c76163d5158bc3d724741be664be83011492b4f3838ad86cb422cad838b8c7616474f37e88bc54938a319e374180cdc859417990b3ad1b8bc3d9aa116b1ee1a283074bcf3107a59e66f1ec9d9ce4e474f508b86b340c183c96767993c799ec25ea5c9df252c8ea7b2711639b3603418d841e964466f3b090a23379da3619c7f4d8afc75172f818a0c652547497897c75cb030a5284a9a0be440c1133ba5c1e4a8b8b111245a94a9116ada0c45d6474eb1ea50636505d71709ec6c496968b7abce1ec924e52c72a3a444f504f12c5d50c76076b45886a073947422c939f6221fc8b26681a4e7d86b25365ac324faa12949921a9b8d91123a64933494bd72c1dd64944a9424cc049a8a12a49b6489592c34808a592843592a12221fc851e5929b294fa4cc6c29622284a58e8a54de4a4052147533039d828602b921b1d1015c90d4063b1b1f225490a86033b1251324f52a50ce498a4a2967ac97c89ea54a12a6a386bae2ed3)
(k 9 14 0x52cdf2729f0b1ea12b4166bcc49a16919e623a87c2c5c99b233cc499f69e4bc41d724050f66c8c43d9af3a0a840e55285eebaa59bd370791b4c49e463d49b283270fb3b2762831b5287d4d90775cbc48e0286b35263344d9d666cdc52872c95d7078583e87d80c9c3e50193a9493bd449e02cd79b2441e9a24e66a6d7a2433b1015c9031e5372f10143e4648c4dc05039db352624ca51013960eb926e83b361613d4860e24cb1aa66f80c9c80a948393741c4dc9e02cd79ad450887a4e9564869a8c69a548e8f6a15c837a545186f4ab4ca11421ea3e98c6f4ab25d628c25aeb40a84a0a024e8eb0e6a79ed430f0a175b259a202b534c8087ac6ceb9e99b0f2361f2889bdd693a7a3ad274a99ac952c5c8b8a0bcc80c5d9a13da9c5dd63ac2334781a1e3ae2e43c52e4f0179b356a42d3306696e763cc6f4da972708bc2dea66c3c878e54ee0e14b92c1e1612a5899a6314a589391cd2a669be2eeb649a68f)))
(br 101
(br 90
(k 8 14 0xeb202988fa2651786bfc699d619b011f50d4c6162033122a809f43c92740d630d7fa6c2432383a160fb211fe85cc62a09b3ecc5f21ccd3136669d428cf78ea66023dcd314669bfccd21e7fa46eb86a4c7f83c9bc519ee3cd0d66a653649c791013e676f709ba4727276d3908f3404f226ef951bfc4ee027b8751ef3b83ae448e1a24679c3c79c9e2acd499fc49e021a72786a1e0c980bdc7b94d87b344e52d325f2264b12a66f86bae2e21ea58584064ea5202cd79931263154643350258893cc4668eb58ce4ea45d063acd38e92764c3451919698990ae31d2c9d932d393c05fe8f172668127aaa0602cd7992107580b3426e7e9093f66c2c7b890c3cf75c90f3dd9a2a6e528ccd21af775c5c8e88b08b99a7f0166bccde42c4059a435ef3b13f9090166bcd2697)
(br 88
(k 7 11 0x1fe79a2c52a8d0f20e939271fa86a6e468b8a09d49945dfed323a7a87d9392721b034db248387594aa31462671d3cd16a18c888a1af73ac3ae2286a2d9223a36ae441e4a1ee93d746d989f48c8aaae43ecc5198ebf43fe0e2166245dd70d69a1c51841c5dd63cc9988375c5d164c479a2ecd22e3dc793dbd43cd16a5256eb87879a2ef50f58b9fe8b21af722e7abad928f)
(k 9 14 0xeb648f53ad16324d34ca4c3ce1e3fda614b111ff0d22ef564a3c2468ba444b52242d1164a94f6265269704cbfda6264839bd923fd463fc3fdf2455d737193271a63cc5d9092b071923ada6324d39dbdd261fe669bc83a1a7fa2c42c45bfe2a3acff08b7fc55f3370de26cfa4c83ec453a4450345b250e24af733483827b261a1f622872424a8f540449e524cc359a3ac86b352621af520286b34df230a37a99b0b216095a092790bd61e15245b362a19a93c8e02f30f77a99a26a48646f521e91923445353cbac2866acd3d87aa1a88cb43e43ec45d6c9438872428792d7bbd47ba1ecd3783dd923165a871d62861e2865a699ec7a8cd879a634d0f29f2d515ee6f52c5d2ead046a2d4a34d3614149bfd175187ba84a320e7ba6c34c83a85267d20e41dd63ac9b9189b91d83a84404ada68a33ab4dfe8b3f88b072a8c8b8a8f62024bd17729e68b52a841ee8b3954a41d154c44c47597a2d3622b2f14a49e2aff1fe0fb15226031751b4d0e27612272bf50794843ceb45ca5261e440b34254e57ea0f2937c8c8792972c2c3ea168721e07b809018ac8c41cdf1903ca4f593d87358cdf0f99921454102cd1e647011021eb593d8cd498df0fa0bcc5ac794094a14681062c3ceb9e887c45017ba94de1015295b3d202284ce475ca48cd34b55b2123287a5acd3d8f7202d343c5d2eb9)))
(br 75
(k 8 12 0x4351120226ceb88a1b2345c4752780a224a91f1f43ec0445a770d90bfc465fe1fe8bab6220f621d16ff26e1ab122241c6490d489ee46192eb2962e0f6c97f8888f53ae1b2314a75c5c869464ec7d909414343ec85d6ff56b144d87ea1a9b2964625664a962e1ea4ab244d8f6a310d4aac5fec11113e82b6528b0e57e91d3960e2554d4ee027b067395fa809013960e6f919232971f0ad8a84895a7b26e3a1ee03330f69d90e7d0ad91db5cdd0e0b19bc752148dca56a2dfe4ad072b462a564f52d488a2a2ceb2867b56c441ee2a9087b3ae0ee525621d1627a2b6433b3dc062eb9)
(k 9 14 0x13183ae44369a3a9153e5014cad4938278ff4b16a4ec9e0e4448ec05eebd1320fabd0bd3eb04a90f743563250fd58a64ee7b16241d723dcb11f458a657a40d073e53b1213de02202f72c4a69332183c8c474ad4c4a18a89dc8444a84b186cbd6a9311622c993f90737962465112c58215c6f5c87d162995e828a34934ec0e545662909be0e1825ac6f98af475264ef130de264ce202993b9e441e1ab15abfc4e9161e4fa22e1a3dc0fb1346df288b244f5253e9fa0fb3912f3eb261ab16090d274a95e893bfd2f4cc89a664ced64ce0e22a60ce41ee85456d71d97a2d7287062c9ceb888673dd273ac4450d488f93d43ec36720fa1f51d86a6d7a22c8abad8a304f70c14566645bf57287978304c5a9bacb9172122c12e62654c315f347759dc3052252886af47ca1ac5758eb263015c9bc436265e90d6297223ac52e5163145ae3ab98d854e730d2f40a19cd1df286b15d6878b8304b93d92d4e537262968b99cd4dd7170b93da6622e7bb5899af5364e5530bd8acdc8f7599c75a2e2824056b4b2a6eb9385c97a5abad26113a09134862eb9075a09154c96b44e2ec13d9dc7587ca6c45d8aeb5e8e52334d13345936a5cc428444cc498a827d7291d2f47d808590f6a12967d9cc55724851146444475c364e911ea5c89d509153d5193e9174cc9186ce48ba4e2965922e670160a1dfea3)))))
(br 123
(br 97
(br 75
(br 84
(k 9 15 0x8332488a0e8b25252993171257c8508c962c84ac9eb23828c5414fb196395f65f8b84a9d44da0c38a44e5071559214ab2432e2e82838d1c40c5df632d925f86cfc18b51486463944a996c986927888fb1cb4312a7b3ce2e7f0f9434a0c442a6cb7ca1a828a512a692a68788d55062b22ec1444942f90953d9971720b0d48865be50d2470526282c45ca0f996c1cfd17292c15e65b5592444150d445963acee41448c351138b148381b692914860a22e7ca7694a461a06d488d3611c622951968b9ea32e0a32e1aa164c7c7c9ea3e4f53d9d645d1f18a7ac860a325174162222f2d23e90c1449d1f3db261aff091a89ea4c494a2f0d388fb222cb1ea90a2232d0d3f511989c58a262f508bbacfe55c3445e6311449214a51719a4d5177a9294d5fb7150824ce3293d50520a7a9e71706d235d650cf36595721038cc5fae55c92327ac927aff1fefd1174d6a2f51353fea2326530d21a174ff5c9eb2122e2aceb8f9f645cff62c452b0f)
(k 9 16 0x77080a75f2305ca9b0e243c324ee99868c97cb14868912628f9174458a86b25f21967f2630f72a243ee12242c9868c51923264f0d37886a22913cc415094450d389094458ac98f886b247da1a649c48d3f44851150612c587a545088350c64a1ecb6292512d48992c542492ba487992f50f350d1a3fc052a01fe7a7ea44f30fec98fa547ea2ea111113d65c5d92c52468bc05f219701222e91fa8892780a55caa5202404fa405423cd013fdd226241501a1901749c4a12062e2026f196c92863d9d64dbfc37a6a64a0e4d4c98b841a0264c5dfe286712361e8b0c61973f8b8837fa061a495010ff64c3479a02a11e63cd561f5967f21a418a17990d80a6df23a443cfe7d098b248f9be1a809c43f9014364e4066a32901287317f896c35d2890ff86901305124148ea1aff38a6dcab518a2ae1e3fe027991d1e73f1e6ff1e70f50c4fd078ea1ec54588090f3fde68d0ce87b14a190f659e6951e67590f658f5445017da062e1d6ff10f414ffa19c465917416867f23a0f337c7d2382a6c8e848c163e4a46591731262ab87bf5cab9))
(br 67
(k 8 16 0x242728c150ae443d7a7c8c51123f572e518a44af49390a3ac64be49e4684f21e23ef964a158a95a987110f88a343e49e3250ac511a5c8c9449fe2e11ac12223ae3e37992853b897c348d2e47ca844bd0f758f3226c97cb1516ab22e4d48bc463e4460a1ea62a6272a1a9aa2f1b262fb2224466a51e2eeb87844c3c5c97443445e1f3144887cc47dc1d73114687147c44c3c21a899890d25e87c15d65d11222e918f8eb9793187c4556434eb21b0710d3e5223e4fd415e63ac419e6f9408f99ac7c8ba6a25f0d83894c35d70f50890c151123ef93d444491839f30d087bae0a25f078689ea1a431d68d93df2a122e4860a4c62225f31223078688b2368b9fc20cf67595544d571f7cb1592a9)
(k 9 17 0x2f482b9443531405122253a080bfe6260897b35170d1e644dd23061a1124cc8c1f49ec180af47992780be40fac13c8e21dc4f93b9536b50f54061e6488d324c2326722559a4048098ac97c8e913301202890fb80a543f5f649d6ab972a947293f395360a5a989d3f646798fd436968b14b1b2629fb2c7aa223fe1aeb26a87a1a88a2efb15148646485fe88886bacf91d6869f73f49c15063a4908a588a548910548898bf5054452187ae51a17305242e91317288987c356a21e7120c87a1af51f2828a520e227a93f3e61a9520a8893186b1592a91525e9ca14b5f4bcee3e42f626e90713d8c197c367e1d227662e50e29f90d44662a910d549321930d48be5964e49cc850d1924c86b0a2831c53af90889c53a46af44c4a0a0b219c87e9f313415e63ad232961e4150d648a54e44ea6252b250f88aa58a4847a898c3dfa8292188aa42028d2464618b051231175af444d234d90530454c8d22e55c8f90da4eb9460a2280af43e50d629113a472cc464c3479a5e4e6b7019a9843cdf24450d26aaaa1b015e9134051125e889930d72c9c36a1a41498c4474c750d729115e90d3ba147a82464b137c91f17523829351232f868cb2444966ee511792a630f88aa512ab)))
(br 85
(br 71
(k 9 16 0x32e62c51018b82552e54ac48bc069a45ca998b24898265a66d81b04314bd2a51222e64aa66222ec90ad62993097c892a127711a23a6f425a70308d316831760a1c548711a7011fa3e5a7131f227e81cbe4a4965a22e8e9f301a088b9130d22f017dc9d7a1bcfd24e13dfae5202a3a22445fa40437a2303699b438a028992550486bee4ebd608e50da44d0d728f94450927638c352b2720a849f2212939b493a129522e1ad32260ca45cfb36c9e1a22e6d7aaa592911031e6f92a58a3ec7da028ea5e21a88a444cc747dc04db0312280be4e56091d12f81a44122c186bed7a4245e9ca7cc4c898898e9ca7cc0420b3f80a3a26284a0a8ecfe8e2b27dc0469cc4304ef1d97c3410160c765e435094843061a80c768f035aa6c869f243d17048b4e1af921e8ba224451786b958225f0f41482aa48789fa1e8b8ec344150d9c95af90dea08272a145c760a1b49521a92dad3587c5d8a20a88aa488a26e50ad88a1289be42566a3949e92d7aa564e12b3d0daf5548a92a2989a58b1764bac7493115284ba47289b8e91746c05960d336bd436c0489a02f923a4451780b958223a44495968a12561f1740c7ea22a9282f96284a9531712b0918a1533d2b4c58bc4498a22e512f47c22e5f3d88a2e89be445c7f9aa4f0164a941c4da2843a4f5969c66a16a6d051ce275589924da5ceb05a9c4c99a9fa8b86816aa0c067e6d296061118ba6a425112123ae233538b252a07da1e7132c34f50717487186ad43ae2e829177a894cfc22f3f989b44a91138a5e1ac9548488e3011d22447186a02889ed7acd)
(br 63
(k 9 14 0xc518aa50ad1b4c2b915a508a53ad8a2b46d5cce49a90150972cd0a16483089928672eb628ad1b57321132315d632c60cbd3625c992859a12243b242850e13250ce5d6c5142cd45c345c8b94491145d1d1eac94054a4fc5ca2494a223163a314a14066aa54588715a9b2e46599a628f5335934d23a12f5ac760240480ab59a5ccfc5c9ea8892f172fb80a94db03089c050d21a48ca58ba8582444434ad5ac4c2234b40d5b096582b6224f62e22c9ec5e02a52222629ea84ad8bbac47d0d24f311c55b09649092268b24e988fd24ef32b61248d329b10d9c92356898a7b1742592eb1111e7099b898c2484c7d17419392b4f3898c13cc88ab64aa562be491a1a445251230143512264fb23a86c5d424450d2428293d8ea1aa164821b2740d6a9b24a4ca459623b1348c4a5238787da8291c05218ba3b512264862e8ec9c7dbf572e5226868e94359a1ea759054359aa1649171f28b1234ca6c45df24852582a1aeb10f9a90f91992f522625af33262e3d4fd8790f32622a56287ac5c8bc4481a2e48e42729fa1d48f9760a6110f45d057590f45d4a272cd919313ae228b12345d21879ca82ad572a91174750e24e97d544b62f0d24e2a481b95272286b2ec95221160e3210e31130bac8e87c9d63d9290349e2e915682b622f90c238bad8a40c608f3474e24889166cfc24ef344d049291374a1a0e240d3f44c74cd80ad53610548bac2465e890e9415d6449840a3139191221ee94151175a2d72bd)
(br 75
(k 8 13 0x3355a3352a659733b1961930d668ad25484b154a18a7dc5c4ac2573271729898a86886d1d237d82b5f3091cb1d2021ee8f0d5aa6c9898a15b3126e64b16121371172927476064c4e910e5cb162e09565a6d17136334ef2786895294cd31472ae47c9ca8187b5accb86a6e7e334b91929507ac352a6592109574c5d72d31f2819cab59969b1365c8b94585cc145c94b17173113252ac5a79bc629720e24dc75962e49b3b875a24cb09b65ab42b53652b15f22245299a4db2c3250ec5111489e6b95484d9a7093348886f48d11489174455a79ae45c8eac520a888cd0e254bd4eb8b843522a6b4cc584b252b1f19a3d44ab3552628951175ca34669175caa486a2ec54389524254ae48b94a48c254cf175cb15d70f)
(k 9 15 0xc15097224e89be4304ef1762a8c72a0626f0924b137c8d38bb2c3cdf20f92f66689b14d31f2518f979c9ea6172d31f2c54586728c529f2cb818a332c609c45c86d65b4c4a916282f9304ce5187cd05e665b162f4f0c15e831642eb3e60a3a4c54c462984628eb5ebec629213e4e5928eb7d9dc3e4eb3355a4c5723e58a8b8887c9824f1f2609bcfb1dc7ca2e1a4742b622a5192f911d4497250847537559292586b06063ac3aed7350fb988ad75c447c982314a1254629f7497593b98b249898aa51423253538889254b9698893e425592eb3047ca958a6f8bcbc325523ad7a276c93cdf2534649727daa460af432cc55291349cde314c984be6a625e649e65b092a12f94358a3ed52a33b88ed04c911d5e94a224712a5934d1ea84b0484992f9818569e68d0f94e8c2222505f29d306723e4fb42b143ad2d223419c9e63ccb9528a53e40e33d7c9eaeb64aa62f1f116669825e8e521abd7e8c11d666972bd468435d6bd1d63ad42c911252ae552254bd0899c486a8461215d652a2c7aa62529d6a96287a9d65497a84d4c5e9425c823b539bbaca562a2c75a9f17050c4c3d9824c55321a38f547486c26a68b9dda70f))))
(br 101
(k 9 14 0x2655a21b0147454a067b5a93b206649a63e56a4b1f26f51bfc568a9226e53e56af31d641c3fd0687bae4243c75c15ca1168d1ca7ca84759fe4a8575fe8b86b4c868f9758f984b255a1ca23aff19a97901485fe6d86cfc548369132fbfe1a44d2f72cc45487d2e5ca86c1c848f3899fef95aa4c40d17698a550845c3419b0d40d370521ac91074465e4c5fe3ad318ba064bc324ee45dd6ff86b4d623acff3e47fcdc45e5ae50849fd2a40d16c956a1c75886a42997f9e63acf58294269886bfcf3087c35227a8f5415d64454b176490d21a22c959a90d7e8f33fc869eb1754c3c434a975c147a83ae2ef54aa1a43552c9589053e472d14548d344df33b0eb878cd86cbc49c87992a97590f10d40502a10eb87aa59a0e52dc9c24e5b80a34a91432d11a54c3d4b171ca395362a59a425015283ec4df2f327a45c6494252cfaf9989030fa96a1f217488520a2873d4d61f173e60226480a6c87a9a7b14b8e8fb313e443e6a29b0f98898d363aeb86bfd6a8f1094a9ca47ce55c882cac436566f21a2b4b972905297294d5530f1f20feb57292b4fc2d61a7f54ced260eb8f852c7e5a444399d7351d68d1ea75aa61ead19a4054ab514a21298a2d2d56896ab48d3163e872127aa1e968869caeb5a8cd13186bacad0ad406beb9468a7a04a50be25698c269ead6990f0610c34f5290e25b093d4daad629be2e3e50112a459930943c528812a59a3e4a923a82b9536b51172a4e55a8485031f8288d3f490a2ea987ae5e697)
(k 9 13 0x16a5ec0c5a91d4450d5e8b581cbc27e6f5c96a7c8b516a7b172898b944e728093f8e9bd7b23172202f923b035a8992d57aff02a5039289dbe50380ad486a02203038eaf5263045683ac363a434f980ad42d61a5688ead602bd7fa3c2f63a3fcee05cc445ec36722f63b2f4584be0eb927624b1d97897c75fec181a1c3acb997856992a52e62e12a5ecec5ca2c5e972eb7f86097a5ccbc6088b5c85cbad7aff14a6484abad8215a4abad7a4eceb095759bd73179c8f90815cc5c8ea02bd428a53ac435d6b50eb4252ac12f44a8ee548b545913404c15ebfd1e1fea90eb7f9dc5e98a5ca2c1d6776097a1d6bd0c92f87b21aeb7faa58a1f4bd2a452a2c9894afb5cc5d0ea3045bfe1a116ff5088b1170922284c8d171213d92a445524341d4fb212d652c5d16ff5692312220d4b170f61ec86bae2e4cbfc45cf645d16264435117f9ed52ad6288b9fe7718a7a82469241a8e1a81109918a510d3dc262e40480c248b9630d7fa558240c5487dcee069324254c8c415012a448d373395a8b90856c8445c7606ff116162531fe673187fa028b3ed0e3eceb29e8b15b6b102a337c5d7297))))
(br 127
(br 75
(br 97
(br 84
(k 8 14 0x3d4434ba4ea843269243cc92eb140bac5339e6b913f8690d485ea3d488c35123f41d97438a754219359242f521aa4a458a3f43b93f3d97487921799228d5cc14a89418c8918683bcdc4d09a415264e9c4409054653a8350b34224a12427717c9b9f850c7b95b147a92ba2a84a3a6e5a3344e52b9fcb5064353f038c36d69fcb5224ad2713486a0a26f394ae421dc5f20c9b8ccfcce4149ba5b21465e648d1f4444dc35cae91ca82886b949fcb4ea1d445e22c920a86a22e51213a88b878a142c9b6491172d5c7e25a4b6427520a3ec9b96a4496a0a86b260e1ca64c351943c8ca1f710da34d349692d27296a44a1868a18c8a1909d4489ca3949d41c5c47e66878e57e891a569121b219fc14f63f50517283c647aa3e27f2d74c85e695)
(k 9 15 0x11a236627494d414f34a834a54484e92565a633cc1a64652e3f05729213a41f6428b12d319057ea5542b90f531506808319e6b9728a111a4ea044551762831a0d4280be45cb967a6690922c29b2784836d349b91b95d246430b947ea024b612336322030f193091fb1919311b8887bf5010c319a688fcb44de233d7c880c3d1127284a231f7298c84a32f308f9f67f7c927396022347f316224b6321fd0946484c059a4451974c5d2aa504093cfa52c45c3d191574e4ea4cc2c9b8088b3e50d23a26c9f01508388d28b23e3eb9572404a14842b7219f8a10d27145c3413fa89c61a1f572272a1c8e02e582821a1301050c86324252180a2c0ce991179ea6a969357da048ca2ce21d53524e9f9065dd44a1a72b0838aec83a8a049cc051222e3b99c8b50c359a1d44c8d2834044066a106a14061a202799195d9c4a10d2b990a2c91a3e1c438a3612868a5c8d1704698ebe434da51485a3d332780842e967126438a6cb990b95d2b5))
(br 93
(br 74
(k 8 13 0x24246a2cfb10d848669fa4d95d0208f47e2e406127d9a47d4684b69e2e4918fc248c9f4f6a32129a8913f92d3890d4242ab0934c85a64248fa1a47d0d8b9172d0719a86393bed0e0d2530e24350e5ca2c809851aad1f20c7018787dbe63e12d8399a74c9c96a9f1f0f679c8e1225a872124ad357d98e2218d038c94923e7f46496b1480a32cd135466223e935465f60fef94451934e3e4458b3d8ba948ca1a3cc7e9a48f9d27d90786a1ce210743c3486bec436428c87591a2d364650545d1f3ec22f0743c35a6b1)
(k 9 15 0x1e67ac51f641e961c43cbec49ce32d9e8692d52d90ab414afb264f22b64217279172d34145694a4c96ae915a5cac6066d2020cd869c56219a710fb1922e13d38c5d9b015a9013a44b505589827d81bceab184c34869f53603ec650d8284d55131c359ab54493d3a58a25a4059a82bec378b531896c64d341c7cc52128296a628a3414873e9d3035ca04334e23f4464d24659a715888cb3512038a364274ad43d6421d61ab14d8f926c7496203ddc61a716689b9e48d528792c536136792347d9c50f3503ec5d0d9e911435621629b1f642d35687d11934d4a0c51a6b10969a32b141446a32cd06b9e9621f60a74c0c6683a60f2d4d84dcc679d5446cc45aba66a11aad2c5a64ae33215ca2c3483890146ad4fa0fac1123809d2a513b388751b5d2b11d2588e92c4e2b54d8870a2c060a74ad51221c88a4280887484f248496a1ce258a6c1c4b14d8589b41d3014c98c1c6621f66380a34d247d2d20323101444f246cdd4a22efb43cd4a59d250642080cdcf33d1325ac841a5321e54ae922e56df68731c9c294999e9091f44d8fa8d2aa3ea66421e491a2c7b58b4d5a2429692169ab4b508b429464d431c9c98a432d56a1c0fa8720234c63a09e6960fa1f62b410fa30cc5019e901475d2a51a60c74b115a0cf42d65b210fd84a83058f852d0e51c55057d8a0c9c9b74a047da5a103093ec8b4d9171414b62f2123b0910b0569923263097eac572e5))
(k 9 15 0x28d2103ca2f0d9e85f0fb370de848fa4dc06428b14645c3aa2c9990aa445d0d8491f0c75513b84c364210d84c851780a5422f1d1173ac35422221d51786a2d5a45c8ca3f05233092a645a2e4cd434ee130d4aac45292145d0e1eb2d3a845e5b054448bc35225c55b1d7172659226f2122245d4626642a956b144252a2559218b374048bc34810c9869013241ecfa7590848bee2e95518649fa10ec92461a9558b048ca228aa0a06d1748718e12831430123ead0f6a9105aa8c6b58aaa1d059989cc16464194d56a2e4223a90a328f9ec3392156a2c48a3a56c260611608340bee232d474568832b4f62b5398a9019d838c45d73d16b8e88c9ed3b0c61f4f658bad068088b2c4a78fa98a3e7b56c848090e3acfb4091d588489748d54c162e24c871431314392d4e563378e841ea6b5a1687908952c458c16468b23a90a464c4a9a971f3793b23a90a1d053ed040f2a51bc9da4c47d315298c98a1e9647c43cc56218d1d1034d90a0b09096c163e28c93a1d058abec96a3a263154eca0bae7a4e43ed050127ab1828b0a62b5a2d3b1312a73d3d92d4f562eb90c5dcab9)))
(br 67
(br 93
(br 125
(k 8 13 0x13114a75a631112f96c6456971969a62b479ae51b151310c6eb1314b51225aad255d753888898c8890712451141b148091162a8c5166a98a02ad8aaf4294ad318a0c1c4695b310e22551b4d0a983c163e2b44087fa0ae431937a98ad1367145cc411b5799a4f018ab9454d1e5c44abad072a71599869d6d3141e5e2a4ad04ac1eb2979015698e4f0d12a3162a18a5292d56d4e5e59c62883548ab9c55a4ad4c256ae97a0e638f8a4a1a80a24ad2129513627a86c1d2a4bc98c1d5a6393be49a8ad988c518b3d15269cc4809022e59a336b7358a931878569fd1910d2b506a934e722e4c50e27a98a41ca35c912a9232628a35ca94869524458aad14a1a6b10b1a8c35114660e2c5d62a5f29596901293153e4396ae2a4b147d6e4f17)
(k 9 14 0xfb03040cb54a14d9d931a990722445ab886c1ec72d54c5c5894a2c4614ac244594625465c0d4a2c64d25496a2441d2a8b54a3408ac85113caf4950979447b46a2d5a2e462a04952aa3f5119e9ea2247d8c91974c0d4a45c8bcb4449322e49545a35530f08b8188972844a2f153ac5cb9475af5461164650d75a6d6217b1712a990a4a1b073ad2a5c9128d54c148487d93881a1a7d22d3607f4490d4da054611f3f87d4698a9509b7a884a56330308b4d9124252a1850962be44ab954a3d420f1796b147a93186a648b54b241bdca8189788d90b05074c51608b8681c4fb0d6088b98a6c426328692145c99a2f0d83a556249c5ccbc8aa128c96422a88cf65e7d1134a9ea2266244d1549d8af91154757225e892268ea2ab998b94449151159e9ad315c9094652a41c9ea62cb3e8f92129562c5d4a3d4889f290b14226a7311123e52b0d2628686b4c57241cf94352a1f29524e909152ca6a4562c5c8692a235728b20a485ea20abd62a6552d3))
(k 9 13 0x3e52143475324991ca3c95229516b1089c760611d8cc0c254de255133e9170d58b04728aaa62e523b038481b62ae57d82358236c848ec0c4851544e0ee545ae44c8aaa031124f19455f61d51d395010da1362a83ae516bd21a23aeb5087cd1c86b249921afb0ee1350d41c5d8a1f48920289a1a3ae2e771ea3e89d2667c9f602869152728ac4c1f62b0150a2d824c4c1454989828a9f43e9157d8a14c49c90a4e62a4d1398e885999398a9f5171712d98a2aa923aa68aea5a22dfb134743da767dc5e624c48ba845049afb2623fa5e7d8ab9572474771728b1f7170fb22d17172468fb012fc5441a1a23e0220d8af921a22b133e83ea6e02c11068688e9231762bad7aa302862a8b22a40c5da611d4594650c5422da6a5818a522e4351764c9c4dd1622e1a11950954718bbac20e3226d92414c91278e9931975c0c14298c7498b2516142eb8b91d8188b41c8bbae1ad35887c881cd4819438abe66e8b1151159bbac979114866f0345b255acb))
(br 97
(k 8 15 0x3b8739388b1d6fb24ec97c80ff013a49593bec4492ac9728a132445864cf4e91d24ac65d68312a66901748cd254e975bec409ca66901464cd11a8c87f649eb3d4ac3e2ea50bd3944d8f67132c2f4f9a58bdb94f945df701142132bd0e94cb94e21f27491990cac1de970b0e574bee02659ce4e404335330d1318090d40532bd11398a1a13c9ab04a580b961e19a50c34f921a265d2e57583361a80a0474a021f687c350138af480844e7e6d13dca1c57a9b5d913256eb4cd4b0cda388a99b3f839bc528714c8a5c2c5292b75c65428328e3ad15485058bc3d16b5)
(br 93
(k 9 16 0x20a4ca0cd323efb20a6496a204bd254a92668b26a8ccfdf64b20a6496a41911153197d9a64148b204569b48ea228c8d39090546692418e2bd378a912a44c96c35214655244d1d2932107d26e430d464db3f121588ad728fb2d57a22c87a64b554cc47d8fb32562c1095b2622898d390be4af470958484aab4a98782661a813942c6124ca5443532a96486d266bd2543e52145532a969854c55194344a9f2808994e54d868952a6332b7d8334f66d13258af458aa44567a9893b3ee1a2f4a98c8c9486b61b4812f43daa656205218197c0dae90be1550236c35321d64c8f6e9549c44088cba44cc3552cb0da408a35ec056b2703ece295588e53ec1edca5eb4d5a3ec43515466da89ad5523340e28d265ca1c57a9b09b7285ac9d195e92ab108d729f6485012647d932bd1eda6ad2427d9154847dc353226d6aa99f9212328307c9ca7b898714869699906b511979bec5495a4c890ab44aaa4f6d345c1c398a8c359a12a711f7195890d404468bd62c142555f4698ac91d66097a4ac648088324f014090d46493c057a2352afb5189391b410bd41a022352b0f1012564e2033d2551afb568c92d40954895d924f5314656b5f232415221eb05464d220a553da0c4167e1ed161ecb1414ab0f07ca550525bed5317)
(k 9 15 0x2ba0e93c84a9314c103b9ee424360a485052f8c920ae538872c9c369163b89f211cb0580813cee7b89ad44c9131332156838c151312182c056abd1526287d22c4a909456928992780be43b837a564f0d6087cc044599d2711d26e02775a89c9528a99c5a9f677060c056a4341a4aea18b1c351542cef017dc9d7aa31d63d92652a0a87942649a62750521a4eb24d34c8952a48cc0c8b1522842a67ec9132548f70f45cc454a06107191eb0f0f554b262ea5099938649c45189c99b2b2722863a64d4d164ac648693a64aa62eeb58887a2c34e9a7cc0c1d681868d343d523acd37c99c3e66243c81a7e1ee1f2174a020f651cfc3ac0c95bac9fb4c335524cc3e1a1f25491945cfcd31a64351d4667f03242818a986c3e8e2335f19280d2c40642d31d28ca064149990836aa49892166a661b0fab9dc879318a8cd4ac64cfe32075a6c64a69d30981899133150992d86496ebe1ce1e1e5a67b25a69881c3bac3c8a9265d22659a6d86c9c29496b34a919b190a58ca8e7e2a4a393874cb5054e51d3245499a2063a16e7264c65d63a4276722842cac452a063b19818732330313d75a049e89eac4a58ca2c2c4cd8693d4c48ca634d485d2a987c5d6acb)))))
(br 131
(br 75
(br 97
(k 9 14 0x8c8fa5090f8090b3cdd2b51764160228282bce7e11b1987ae443cbb404f35ca5480a4688850b3479ba54a0fa509f6295d33f0c5465d6212a574c7c232e952901202cd5aa3d0212279a02a111999a5a525013a423e5b1931612a54ac5c41442d020e26f205d6cd3a56b0d0fa5098a4f4fd21647d3618d2247ca16488fb04a179cb52a1f434a6d055a827ac509b96c7d2aa55dbe43ec45c35066483a5029b1197e9f674921334e93ad1c749477da0a9124228496c352ac90fb4a92174bce7e14b6313fa3a744084a99a42dd33fa39d4999174167e1479fbf4438fb58d2af922ee996a4432e424ea5a25ae94167ef31424a8c528496a55f275b263e3acfb48d1147c12a8b32e42f387aa47c862c25d60fb94cfdd23342e60b3f2161729b20a8cc2e7ee91255251e8fbae3a42c23df2fb0b52551e8125a859f66f21212a8f408e92c6224b5b58e924305bda6c2e60a224b574c2cde2a4859f6e91255492185c14bb3f799230e9a4c2c4da3e0220b3f1e637a760d2a0be666414959fa6c3e65a86a4266a7f0b1213792d8fa12eb648fd232f32b24368e889e6fb11549494a0ab922282a56a654c256534786bae1eb3)
(br 89
(k 9 15 0x19b3b11d4085692a6925acd64bac7d864bae2e4c890bac64a646699249e022e4eb47c9b8ea04af0b1f634c62c746287d27a9569b25d6464c522cfb08b2e5a74f074b34b92d8cd395f7270cd3a8ad395629b9184869ee529ecd11da791d96a6225a90b353116b1d22e7e9b16212192c05925c8ad404c966c9c96925525378e9ca26ea4c54e5149afcb592eb859bc1f66f938848fb9fcec1093f8fb47a0492a12c92b83264a8496c5ac2cfb37c9d9a48c7d974379529d87da166f93a057248c5a858cfe12c92124784959a8ecfd091fa0448d9a60921282953359219a8912a98a1224b7b66b267e6f4dbcc49501908712b462882b24e27d7590f152f3090c15cb4f05d799f63ce17270b11e68091d72c167f3b12d415caeb5ca4c10192c9e16475030d364bae2e0fb69c5c475ca304e5939a70ba79012b47da6ee523a49e4a2ee12f3222648ba3052d2b2e59287cd2d03a7cec214f319288c25762ecad2a64b6bec975c5cfe1ca3ee4e395d70b1f6f321242c62bae3a1fd3b18d763ec44aede68119a172e5859767583cca1a4b34415cab97d9744aa0a2b5f711086c2676798e545dd6c98f91d3ec62bac32612458b949d095d9197dbce1e87)
(k 9 13 0x27a958bbac8593645dd6ad1114150d4889b3ad9222eeb2428192345d52e956b144252a45c64be54ac10ad4041bd3614f749bd16e591829e8b56c848ea4224f2d7d8b192b96160fe37ba40e52b69ee937a2c1cb1574c2c2c65a415223a55a4c5cafb07d174f60fe7b18c6f488b15683f974b125a8127a2c65aa525a529bdcaeb8bae43254a758396761a71f8bbac48d1645d0f21252c8dcb011ca968874866210e9b0dac584be45493113f4dc25f224b27425caf3568f32022a5e72140c234d3809e71710f2433f7994a414f30fa7ea8479a94de45c50a548b90f79c848fc14f63cc3ec152622f3128482a071f43b957245c549caa5246858b98b88c93693c2427e81729522049eb979c8421ee55c91775c143789fc5e0245ca979b356acb1fa318759f48f98dca295f253e06434f922d3b49e462448fae458a9412aa57cd3c2e5ca23cb9315022952a47cc73b11a4158a8c82965a64a331f31bac2e484a554a2547dab44a9f63165a8ca963e878b8cd0812fae48726c6689b84848e9b0993a545c96247d0f172122b53613196ab44b63e7da554af915a43840c9c91a3231c7d722624a9fc3b874c24c7274654a24e40a3c3b8c71f0810c6a57d8fa2c56b3f4db95e6bb)))
(k 9 19 0x3043963a7ca0ab50b58eaf46096a5e8ad2d4a923abd49cbc3acde3a4e519af37d8cd2956a1e619b0d7dc9c56bad921d652c2da63348c96b0334c5a9a71d0eb97c3c3ae16e521e5abcc848d34d8f36682650e85b9454c5dd6c919a75879b35f63356a1cb0b21da608589997becb586a628ea6c8c8998ebac7d91775b3593493889d9e7091f624d6a1fd923eda69b192698d343962a510f40e5e8b87da6c64c9d0f79b346485d18a791822a592264a5192a969a1e5e4748a99a54b262e15a72b4c72a4282949484e53cb2616eb928c903fbcc8cbed9269c248790b698870c52a4d343cbc378399be4b0b15239c5d92eb0f321f117d884a22fb3ad92cd4a810f4ccde9d66c14126793a5054d879a949b66ad4136f32961cc6696ebf3b24b0b93a1ec927ed380acc2d53258875cb50f34d5a20a5a992eb548a91a621ac934d36569f481a0a475a63950164a6424e66c3466925465d693d25664950d1d71181bec548b3828425f2b364cec3ad522a60a1d6a964919152eb7dc5d0e2c49b226909670f22a7c9ca2c67e394f922a8c9f28193849d25729f2ad8482064a4a895a4acd1766bec0c280c252a54a342425992572c245ea42cda38cd40ad44d96212a7d25a484e53ea6c4ab356626c45e5b1354b25e6bb21a3ecb57c8c90c14abed660fd19b195e859cbe1afb87899c147ca844d9018c91533445616839fad446642486022cd1d7ec3d1620c64a544099219a812661ab516a54d193148893271105378f295878398f3251c442911304e69564acdd62048b0869c5f664a6d76c3))
(br 97
(br 74
(k 9 14 0x629faa11e6395fa395091934d48e024643dae4f51d67ac863e0e2f53f5014448ca023187aa021767b1738b251e1fa9126b0122e75c45f6244713261a4447eae42872175923435fb0962aac21662c45f60c70b7a93d5360214d8598c7aa1688aac60a1684ca5fa4f47e9e71922291c05ca444f30cd8cc243ee5a4b5519ebd4a699a4d67b018ba9448ca57a9e60ea3dbd67e0c986bd450a22fd458fd3d53a28288bf4f320b1f12982c34a8a5246682fb72aa42a5ea7d917445d67e869192630fe7e9bcda2ad2b3eceb62927217592474b13b3514d858ab91c248ba161d55231bd43c8ba4090b438eafd1ca88a0aeba187a98cfb156319473a90e4f1d619269204909d4565f063889594260226a87174919d5fa48cc97a8feae424f5314fd2027ac2c7a87180aac5652972947564eafb06f45e4213ce24091788bad1e48525212729fb191fa8b242484e2ab1ea92a3249d0990c2c9a9397e925848818cbede6b3)
(k 9 14 0x66ad4232a13c880ad43cd7675ae4809eaa190880ad4a521a7aa02a166c5c508c518aa5202a13c86911e62aae0a10155c161a07162aac8c8fa1c48ca167d80ad4a10711f5e63155642cc53051950ae6428b099276024151223a279f501203055a94a3cc7984f238e34b2ac8707113f279f5e7210fe859fb055cb941ca7aa1b594490d3d4fd5086722d17395721438ba46f590898bd44f5ea7122e79828cc5ea891e61ee7e3ccce1c53aa1668869c47ab14a0a22891fa4693f2eae44e8c91729e976e2a182aa49a9193163a49529445f6575352e5ea27491a82e513b358089ac04b97e8b91724ec95e64442ad72fd22e494b99abd4264fa246ab4ec04509721c4b9559f6f39e8a1bf4808a97eaac7ea02405cb0b24a84baca5935396ae1524cd64cefb1724c8a9558a91c516f3438c52e42ad175cbd4132711f64a23a36a2cab42d72f313255a2e1f54d1ca9d85c064248511152a12224464a86823d43a8a22eb9e9c454879a1943728fd33890975e6b914ba18e585c060a1ea9d2a444a33371124093a1948954c944c51945d117d931799c4415199ba842168984942204318e240cad214ec059ab3))
(br 85
(br 117
(k 8 11 0x15a47c0c445f6222fb3c90d45c86cd612950b1598b3388f541512485030b17a92184acd5a4652522e50e4b0522ef50f524325858e28cc252ac90710e32d071589e42095a748e29d59890c5c88bed2acd04f6a2a0c5e0a4a437c5dd208b4c93b1d06f8bbd428e95274ee45d1b09909211f70d12a2a49529c5c389661c52b094394ac51664948b11a2352d6291659c2642088a55f66715a8b818770ee3c9168494c254cd7d9d27b1663691a2558a678b892d0c186867f2a5cab9)
(br 67
(k 7 10 0x324e52a46488699271459caad1ea43517848f54247aaa59266a543ecce53c8ba9e71459014452a1b5ca3ec7a9f75126a7d8fb8bcb48b0fb4c4bae554ae45c8c956843593091012c4f27eb3453cce175e6b9388394ba36ae496b3552b323a848b9425f67e88b2429a972b30b95987154c5deac5)
(k 9 14 0xcb3b9667f2a4c512a54a447495a658e9628cb3152aa50ee05d3bb942eaccfe214892558a3cce53d552b91664a935254e24689eb25523d464996e521285a54a9489011caad31472952e918a7aa554a13a3ed5a7f0537d9c446884c5d1111a7dcd4e2951f62748bcb5eaa96687d8cd4b5d2952cce506b1b5ca599fc3692ac525a459caa95cd3c728e5474951ca8eba54a254a584859ac448d673d0c94a9532b23a2460b0312d82858c26470d0c53b91a7984589d4cb16472113d485822827941498952e911b21628a8c146292b3d64c5dea20aa903c99d673508d4a8e9415532b22a88a0a415ea8ec0c42436a2d2a1c4c53c83a50191a2c54ad51b210fb20b097e95f48cfe41552e5202798c57a89518a7926262a364223a2e91b433160a1fcc52a44a9528d74c5d721965caa4434f2389f643446c84649c612202c98b8fd1c4de950fe1f65a9a4b12a4ea0952d6027d96379cfc5aa3c25612fd388a0a6aa3c24a3a6afb0c62550d4d4e26f3cacd9a5f25686a068b8324f2b32a464a567a18a37c5c84c8e4215259cf45492559ac4918b38bc8448d762a31721b0964a54d2196a91254495ae513d8b9013d48ba470d4b5095d88bbd481c359295488629dca915ae51095d901648fd62a554a314c11b479837c5d099096218a671254f4e2f33cacc90aa480a223eea23f65a52c6291b2184a543f925476062a5e67d8b1162fb7eb95720e29924ab132c38a5a6592d5caa4798de242f513b018b9f648491c04445764d517435927184a547d9e6548799c4f226290bd43c8e3014e9173ec38bce5a12558994404ea24b013cab4808d29510ab91e6435fa7184acd9b27)))
(br 101
(k 8 14 0x10543482b943d4eb82aa43f52a3f4f5549212130d3964e16b0d21246b942b4e2951fca9758f520ab916b0d1055cb947e88b7aaa42d61a415ca54bad260b9336027aa347acd47ab1439572fd0e55a98aeb37c8c3ad6a56874c050514f80ae4cd15af516aeb468eb62850ad49099ab90e51ea95568e91d2eb3356a1d303414f55c9c47a8a53356a2555a3a490c05053d5728d072cf5d674a0a19a2b643357aaa4f717036a960641525425174a840c5ca57290333495569030a6ae60a425d2e55a83a5cab93344c866cd62ef554c2c22d5a23246a2d72173213a4334e95ca042b64e958b82948d74ae4cd1211d298c5ce6f519a908e98bc9d5207174c24939254c612ad14a50d0924274cc4e616a849c4a9b1893212a514a771024f54b1793ae5caf3)
(k 9 15 0x1727aa2c94bec54903173294158a49484ca6aeeb1fa808e63f47ea87055c99a49c6750d571ac8b4adea404808bef52b69292780b3494a0ab949c8c7d847e0c42592669735375862a2c66becab884b16a6eb438cd0649cc5f95bd449c9faaf3566bec43888d4c88d6d9a23c671e55b4ac9e87995bd495c2592eb31c5c202c939881162c10b12f8b1398b193b25ea5c9092d4fb0fb426ae22f09a19cc426af2766866972811312972547a861eab1336aec975862bd4b90e6cd1ea9299a5c98aeb0e6315ea20a7492ac575a3cde0bf4f49c3a64e2fbd4a78abc264ecd0be9483d3960ab926e3364a5c90913584c6525abbad262127db34b92423d66ac526e9c8f54265a182f5334568b93693262c266a3347ab14cf57135848f5424809fac1308cd4262249517425734343c2c24a8ca16c923222d92878488ba6a9097c204be43a5492a2e3e90e42cbec97a81be4f0924a49c43cd6126b212242b19290e49452e630993c2c4b5254c616939fa21e6afb668548fd26afb1f692a1245c2cbe18284c2e4e811fa39521858a9b19213955f2125b092d2e130b3ee4e9329626afd1b5f61b516875cbcc1ea7e909938436869ac25d6953d84a94a5c884a559b0105c91a8b0e246a54f6f50a52b6cd31890ae44092aa53050933602162772cc3da55eb272a622c2ce0309a188b116ad0a57aa54f6871664aa6a294b33796218a8ccf5350a52e66a379632d0f61ea69294b99a8b3379191c4b958d44f223286a043da5612eb8b8ad2e42c5ea939354652784a544d5194252a2e484a564f171434664251e6a3d447612cd2e64e1ea84d0d190e21c4b9a8909939098cc848e93222f1d60a133543acde6bb))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 :=
  fun r h108 hp hmid e1 h3 h15 =>
    OMA.W315FirstRed.closed_to 113 (by decide) [106] [] (by decide) OMA.W315FirstRed.r_bits113 OMA.W315FirstRed.b_bits113
      OMA.W315FirstRed.closed113 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e1)
      (fun q hq => by cases hq) h3 h15
