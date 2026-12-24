import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H4_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H4.R1.H4.R1.H1.R1.H1`

Every 2-colouring of `{0, ..., 216}` with no red 3-term and no blue 15-term arithmetic
progression, with `108` blue, the next red cell at `p` and all cells strictly between blue,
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
    (hr_bits : ∀ x : Fin 218, Bit r_init x.val → x.val = p ∨ x.val ∈ xr)
    (hb_bits : ∀ x : Fin 218, Bit b_init x.val → (108 ≤ x.val ∧ x.val < p) ∨ x.val = 217 ∨ x.val ∈ xb)
    (hclosed : ClosedState 218 (r_init, b_init))
    (r : Fin 217 → Bool) (hr108 : r 108 = false) (hrp : r (Fin.ofNat 217 p) = true)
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
    rcases hr_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with hxp | hxm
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
      by_cases h108 : x = 108
      · subst h108; exact hr108
      · exact hmid ⟨x, by omega⟩ (by dsimp only; omega) hhi
    · dsimp only at h217; subst h217; simp [c]
    · dsimp only at hxm
      have hx7 : x < 217 := hlt x (List.mem_append_right _ hxm)
      have hidx : Fin.ofNat 217 x = ⟨x, hx7⟩ := Fin.ext (Nat.mod_eq_of_lt hx7)
      simp only [c, hx7, dite_true]
      rw [← hidx]; exact hxb x hxm

lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 218 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 218 s :=
  reject3_sound (by decide) hk

def rootR120 : Nat := 0x1000c00000000000000000000000000
def rootB120 : Nat := 0x2000000000000000000000000fff000000000000000000000000000

lemma r_bits120 : ∀ x : Fin 218, Bit rootR120 x.val → x.val = 120 ∨ x.val ∈ ([107, 106] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits120 : ∀ x : Fin 218, Bit rootB120 x.val → (108 ≤ x.val ∧ x.val < 120) ∨ x.val = 217 ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed120 : ClosedState 218 (rootR120, rootB120) :=
(br 129
(br 103
(br 128
(br 142
(br 91
(k 5 7 0x5885ab4512a3166459a234512a515e215465aa84688609765248cf23ec3caec8b28d1295)
(br 126
(k 6 11 0x8b3468e9aa8c5d96624c6f3455e95146688a344ad44d449a8e9ab04bf519352ed6612637a555e2249a9956a99232348619b52129e953c8c12bcc31b48b176952d5321665da5512a5)
(br 140
(k 7 10 0x66a841e59aa52d42cd422c5822655e4ed475193f5a9643e8b54485aa1c5aafca34c89fad45a8fb4b916bf28d421f689176519f563350b31765997ea34c87dafcbb2aec152851a249f9465fa656a1669919a60a7c44a123ca8c7da5d626d0af126a3a46a34c85aafca5a8d4ad1)
(br 63
(k 7 10 0xb31a2af08728d12b50d249d4f1f6a7d0cf21665da54d14d512a519a3ec8b5f8791947b5793d2fc592256aa119628d661413ee8f2916a7dd66869aac45f9620dab124e9aafd4632d5e1269aa46951b5762fc8927c1c66a7717e449b56a99)
(k 7 10 0x25cd112e498f665a7c578892656a8b0a12259a2245fa656ab30f627aa38d8a1294b5458a1658b12266a63049abcb34a836aec12b4390abd320f690abc49a6abf5084c8f2c333436b0433642af2422266abb528d111221d334309fa1c45afcf74c8f7132bf84cd56a71)))))
(br 145
(br 158
(k 7 11 0x11ad10cd8c99624e7d51ac441a360633e9a2a33589a9f4204faa1102465213ba6596af12a468954c90f53d460fe7d1551958aec4c8995d9471a3275191924f4166acc2ecde7d8a368adc938cd13e5b8c865c9c57a34b7b18cd16e93a46421272bd4681224378fea126566b5)
(br 102
(k 5 7 0xb70529b67e3ee771913b519194245192b41598955dbd484a3325)
(br 166
(k 7 9 0xd115ef709ab2d5e1fd76b109f18e6a29e3d8c8d162a8c2bdee3043c9424cacc6187d30d4a811095b672a08c12147946676d151a3412ec32ed4a599352cc59a941f4a58c8992266ac10a560b15461ee53e12a307d265464bc6451b15626d)
(k 7 11 0x20e2cd4632cbb2cc2da8d63350a3b68346da7aa76a0a8c9ca82a8bde4a1667aa8c838bb7a85a95e5dc1edaf79aa347b9621dc28d1ad19c8c52de767a8f70f75a8f54249151909245626d1665d8b57b831bd54609f2449957b2c4a93247aeca3589f66b5d))))
(br 139
(br 102
(k 6 9 0x3dacc37a2e33271fa5b88b93a332114b2514217f3f52d3e378af23244a8c5092a5147b46ace8e2cc4669637a2c44aed4a08b51a2445a44458f637a556f29)
(br 126
(k 7 9 0x106af488b32ed321166f52c4ed5e5da0d4b21037ca52157966242835da54183354f8b317645cd5322ccc11063faed4abf24e048abd073b908a59e490a968b12141abe7250ca52dc8fd1ca394b4b948c10b545982891125f8c17aa666aa3)
(k 7 10 0x22d4a1625fa86995a85fa64b117ea55d884cd448b142c4a58c8b13066a162488f2a562d35466d08b578bb4a8aea329aaed62295410c66296cf507952a324e52962d340f632d345bbaa9735519f4598af2ccbb4a93b16a4d5834b2764d452c64d1a5acc0792eaccc3a5bd5468d)))
(br 121
(br 141
(k 6 10 0x8c9f42d5ee8d3348c8af0fa295a2a362d34468b51465ad3e32162204d11156a971595a96cb393cf42ce7a224952fc37abcb313248912b50bf2256a61a9652fd)
(k 7 11 0xaf2cca324e2c4b549e132503c8b345a8c20d4658abc9a9a2c127a10645cd58257ad6762ccb13f42d5673d93c645a8d12c4c313d46516b50fd5aabc5a84cafe6af79d848ad41228b5a9a2fd3364f210c19a8c12ccb57e87d2345995e5abf4f615eb52c5971f))
(br 102
(k 6 12 0x9116a59a34b12842856a59a7c8488da84915ad6424e8b509bca5a1206f509ed5e22d09112b551851ac451a24a125450a3567470895a91992a94a091f4664a84a4c499660bf2ca44894586f22d2ab7)
(br 126
(k 7 10 0xc35195e912922252a2edf6484bf14b519e586a50fa17ea57d986c118261845a36bf3054623e955d95e1ac9512a791458fa869daeca359a64388fa116650cb590caa54c89717ea5116a3448af21c8d916bf0bf1169f2bcb224e8b32c8522b5)
(br 158
(k 7 9 0x2bcb30bab1242b50cb52d3b87cd42e8b13e8b32c4aa264892442d9667d5ac9c284b12e8b328451b045d946b13e82aa24598b13450e7d5ac6416aa344922508fb46d2ab72365b97622c7b9bc254de995785bc3ca360844cd44c9126f0aa489656a8d)
(k 7 9 0x52431546589b451b44519627bcd46095e5a8849b42ca12d15190946dee8d0f752e4a2ed4b8f8a30a346abcb1629675b8aac3c2eee62ed7f1f28e9dc1e6b5d058cfe3246468d0e36173a5cd61e50d4b28c8dbdd1a28ea321e8d887b0696a5052cfc4bd0d7651ac4db4d))))))))
(br 146
(br 84
(br 74
(k 6 11 0xbb32cf71974b176fb1662dcaf2cd966f03fa42a516291968b38e891474488ff2d37847d0ebb0fe1fca343d16b3469ac578a0a444ec85161fc8d5d87f4f521598b729e68c8d471b0c54588e9bd9697)
(br 80
(k 6 10 0x9d1264b916889f33d2369d861cf48e24c94a3ab30f94754f338b6c3a5a1c23ab545848beca5a2d8623caf25d96f713d2e96a1a48d3f834a8b3d4091b25d452444bc74eaa3)
(k 7 11 0xb14845d96a9092352c97205462eccb58a3c11a49cf4d622c8d2054658acc41d668e852a76422d4bb7b9c4459262473d358c32ed0e11b4bbfc5dc8dee14aa31ee51b04b70b6378f791aed1e22c9307fa8a2aa367a6b0849ad1b46a8c2534b4f4de0d74b46a1d66d11164e92d0bb3d3596224436a3d460ba4b53d35a2c4f4d6930d665a3cde4f4b1196f71968f0ea32cda6b08b7b9c52ec5)))
(br 76
(br 140
(k 7 13 0x2d45a9764685aa0c7d13ab3a5a8c96869294f54ec84688bb38a5a344688bb389b63a3e8518fe7d1652ab449da6a998832cc9323abbab8bb22c93959fe714eafc4e89d3e8b31465d9f4dab10d225caf28cea2a91a2bc8d2745789d59955a22d51d2422d50e2bd66553285d95e2cd463d17657966550fe51a74fb3d0a30e23eaecda2673517eff1cc38ad5162fc8348d3ecd)
(br 70
(k 6 11 0x19a4aabc66aec1ae7a4aacc5185d9467d244f59e8b5196af1f2bb7b8b52bcbb66cd4368af2ecb34a8a36885da54a31865dbdc5db366a2ecb31664a9a2a3afc8c1c4d128d765a85a93a51cf566ff)
(br 63
(k 6 11 0x28596af1063e92a33542b120e06db0cd5ea68aec3b83bc7451916cd50ad43ed2646d464b5761bc81458f314b170fb49c76a20de8b24e4e1767d061a74cd53c49bdd4a22c619dd6a710cd45a866abf)
(k 7 12 0xbf4eacc2fcaf599f4659664993d33516a108b59b449a8bb4a8bb2d4a1a76420da245214ea86bb0a1a0d3a4d63ab57b86d23a1ee6d9aaeca1a6a94a3ab5126458931063e526bb22e8624cb3109474915aa2c2448f4af221b4917b89190aee6a9d5f82d516bf11649abc5f96aa1aed9a71))))
(br 140
(br 88
(k 6 10 0xb523c1f502a30833a9022d4af15e8da8cfa9f0cb46d6a57946a10773a94209b3d408da970878fe90a5cee59883408b30cb1ecf59fa05422ec5d8ff1b17623a04fa9d)
(br 80
(k 7 11 0x1fd3343cc111d94ad499a1e4b98225c811a2695acf42d4af9e8f54ec842053a14cfb4ad2e4acfb46c47a36b502da5c9340a75860813f9269d5988ea529e97487a429d2529ead516bf03ea2d86252919fe698d845a3657a8a5acf4349f29d40a8c4ed2b598b32bc94ad51616a8b28e36cd)
(k 7 10 0x21262a8c5f95e22d6a25a690d2f351a94518a55f8a32c8378b320d4a2ed3b3fd2b49afce29d1212fc24679d44daa35286889728cfb3d5a8a51765ba1c3e506a32961474ba888da574f798a1c6d3b4adfe1f5f2bf4ea041a2176473ea74a543849871205769d0971b5261c46d13a815da957e274a56688f20c9d0ff84a343166a4a451368b27c9f47a89a9f33d3ea0546c1)))
(br 124
(k 7 11 0xb70a2a355ec504ad8a3e862c25a28d51b04959f64acfb61921458bf07f5f96f2d0ea3ebdd461fc2ec844d4b765a449da5641a96a3578b74cc3ea8d82a108b5f849a84d159851acc3dca35d966d146841d4268acc68834a049350afcfe1a2b3048cd5437baec93894db49ac26ae908c324c50d26bb48afce2116c324caf13d4ad821a57e68a8d8a12a50cf425522909dc4392b07146598489c5167dafd6e9d)
(br 132
(br 88
(k 5 6 0x334408779aa744894f51949293353f88f27c238b6a3939f425cda28cfac5)
(k 7 13 0x256c50c591a52d151b044089738851a35a2b50d14686888d7babc126bf36849afcfaa362a449393f5ba520ee59902b7918599ee51a047b97e919a87f3e8f728c958b79483ea7c2fa4e6abf08351b058a292b52932b07da0c8b30e6a579355dbdc3f85da0666cd1fe24cda40848a7c2569fca5229312b7fa066abf38831646a324e62bdc126718ea527fafda29d))
(br 148
(br 104
(k 6 9 0x5f9eea509d498bf2874b3dd4a7f06b7b8a36096a2742ca8d762749186952a8d668d034a349d5189d578a5a8c4eafd4ac51424a8284ca34d2c48c7c5096546b7)
(br 80
(k 7 12 0x6087b22d5e51a343e99a544c516651adeba39034abcbf0694e92366accfe07734a758a4504fad5ee174488fe3b8de9d12e49966519167d5f8bf2cd9a3d446bdc469222bcb52ccfb3d166cd24cd41f67a8e87d1fc57a34c5ae91b6688d1464eb144eadcd2951465788dabcb5a1858954236f75798691186f508b1ed5e1fd66cd9a89e946af6283facccb2bcb528d6e59)
(br 72
(k 7 11 0x1f4711645246d3e8b12bcb22bca54a824d3abf38d0c5797e2ecaf2d4b13e92a2d4af176334c6b12c8275765789dc1d6af714a24c499169f4eafce3350da414b208b4eafce22745d9168db352ab71055796283824c6f164faaf0955ba767a2366d05b4993e34a757ec5)
(k 6 8 0xee8d057a4ca546a542949234b142569d8286d1ddee2952a1269d17649a957e7106d6287f4e8a31352c9fcc53e82bcba2bc9d2c9fc4bb144eadd2ab1))))
(br 156
(br 52
(k 6 9 0x8ea944785959a745a88d6093a13a7f589f45891a2fcb10a32368b5fa756e952768ba3a2bcb52ccbf3f8af2cd3b468cb46d3b1472345c2c92b1d5ba8452846a455e0da5b518bf18651c5d234ed3ac5)
(k 7 10 0xf52fcb50fa4aa440d641d454a28cbb2bd2ad109f3e9022d481318b3102bf3f8af46a84104bf3f942b10d12c5462c420a7d95865c8e7a813455ec516a1f45985b5bbd53a4f45b98a9d0f55ba558224e4698a9d6885d8955ba7413a8157b152213e39205422851d2444f946146f70ef433f85b938a3629f56259))
(br 52
(k 7 12 0x4145996aaba562ecaf48c8c5d851a7566ff0af15e4eacca3918bb13a51acdfe0af1e8ff66a842c5fe9d3fd441ea7b1ea6897e918b8594e2cd8884eaccb113abf7fd0c2b6bf4e96257d652c6232714628c8b2789512a7aa74f617e4aa74b1488b13353d3d4518a32788328d233b9193d336224f441bd48d89545afcd17fadc5883dd1a915786d106d12fc9597e6896d46414a30a38b8937fafd3ac5)
(k 7 11 0x1469d146b5146c109f5a9274eac428d660de7f16ca35b8b72758216e9d58bd41433d5a8af19647adc1dc6f5baed3a13a31cd465c9cb7588b10f71acee48e56af62a44286221765995e2ed3b350af7ad0d2740840a549d5b8579ee1467d31cd5272dd62cd)))))))))
(br 140
(br 101
(br 88
(k 6 9 0x1fc6d2bc16d124c8c51951ea906d4c94d23c8123a5d0ff449b612a311e1533d4751250ad4478ee4d5233fc90d1c81419429d)
(br 81
(k 6 9 0x2841032359a745095e1a5528b06d1ea8d2756657a64315522ccc54ec2422c81235424f43ac748d44b0c4f50227452cd28b42512043916692ecf51d07f34a7542b5)
(br 144
(k 6 8 0x15e991861fe659e83f502c362aa42a5fa2867ab527a4f64653d3d1a5fe266a3b0c9ac8c20d165a88f61bfeb248dea9d)
(k 7 10 0xdabb2844096e9d06d23a654c89d50ad494a4642499916875b8995789908b8ea856a2574d3f43796e30dff2d54d2c22c815a85b96a2d6da8ea253a2ecb51765796a654c8ff045bfe966518630d1dab9fe30cff628c32d48ea64a3aa63fd1da5a2cca6b5483786f619fea92bc9d0812528b5aa1d433d))))
(br 65
(br 182
(br 88
(k 6 10 0x2d4668a32d5420da669acfe28c6d2d56f4b13a369021b4a52bc9d8b8359fcfa0b29d5acec368fa2d46d4b87d1b4b55293abb0da5093e2053a0da652852efb)
(br 90
(k 7 13 0x4fd3313b3b1424ed2c4489ad2c68902368812dced8229a9ad2c40ced5e224a1276814e94b4ed3305b13e974745a8ca59299f8bb1028b99840a2c2263ac111226aa53893540a7676bf26a9488b44b34234696889d448688727d13b57916695089f3048b0d6af0bf2aa75033d)
(br 78
(k 7 13 0x848fa4593351d234eda2a32bc91a76344f622c12ca5449421fcfa45d4748da34b116308fa295a33b519094cd9ab308129ed14388d2948151852a259abb0f222f3b2ec8b4485da97354ec52ccce224c8b126bb14b3b6882dcd479ccd02bf)
(k 6 11 0x2124587d3451aa30b72ecda3ece21b5293e9350fa459f66d6088d266fd1f4519350228c5f8debb14666a2d1216e57982a300e4db3b60afda2a515e21d822dc7d102688c145a3546116b32bd9aa1))))
(br 61
(k 7 12 0x28c11a995185b4f521334848fa53d474eda2a34eacc2646d2044a51da587d47676d151b04408b34c866a42b31b490a049ea42d14eaec518a5a8d218b840a8e124841748151a75a2af0da4853223a3ea8c9d8b8814d44e92e6d84836a5df6b11a29a85b276961b436d349d5889d0be27abc9ac25469093f4a59a25c5511d5193b2db041024f5192e50abc40a3a2aa767ab5)
(br 127
(k 7 12 0x5b9622dd02a32d458966284a52c459a762e2cd3201f96d669d688ac8fa2da756b3b02347f51ced665b8a333565034c86773d5aa2c318589332db582047e4c946b52ca44a944b4dab10a633881519263447e9da98b3ce53f4f64613540a74b11663f502991164ead44eb4676bb)
(br 171
(k 7 11 0x1e509212cd146c1212b516a6891d19b358496c1462c4c135d3cfa2c4b3102c14c859a7451b05a20da408b69d146344b6c15acec1b5622c4b514acd5bbec5a8a3588fd3443ea053216294d349ab3494bf51d528265eb294744c8fa5a929475a33b19a5669a335ea8ec8d3abb)
(k 7 11 0x48c5797620547170cd919477993347c79d1d47090711167da266a3ec9f28cb22469d295a31d081295761f5620814eafcb11825887e9f502a38b9f6146a10ba919029d10238a95a23449ea848e99a52a242957e9099a712aa3e8b49f67a815acec28d8226a409a2a308b3cc84cd5289f212a3096a3aa38b8fb3b14f52aecfb588fd26b1d022e8f4b486763367f4d13b40cf56a65)))))
(br 164
(br 56
(k 7 11 0x2769d59bf4468a5a94da252a9295fa0fd3ad651129a7ea97295aa1c295fa1a261bfc69294f54ec841f5421f661a5c7eaed4a2534d12e52bf56a1168130cf927e95aae7a9fb2916d8d84f4ae66abcd455e6a95bfd3abf14a5089aacc99a2d3acd)
(br 38
(br 80
(k 6 9 0xc12fe56205f63045fa5da29304ea062e5a896c7c96bcda2a316a1e42da1d522fd214f52e4b496ccd292363dcf546c317e30cbf4492126b3317e579833da789e9a45d51d6a8b)
(k 7 11 0x102a512b549162a4b14b91ac513a24c58a5c45a758a29a9090ea90f240a744869a96a95a27705fa74d230c8b5289d84860a74a52c5ea8f14d4f49eb0443982a35a828e9ac55285d9e451a053a28d627d0b730c6697ebb4e8bf3354a1574ad86875484baed621eac117e2da74588bf8b8c12c6124251b5a9b45292d53612a91825a8a3ad4c32d85b9029d5fa2d4689))
(br 47
(br 80
(k 6 10 0x875a8fb96d6496c843d91613a7b22d6a7dcf44596a7db34599165796a22d3a811294e99a2af6b9e8b322ca3689f71b0b528cfa46822cbaa92d67a4ccb548445a8d3ac3)
(k 7 11 0x60a942ecb330cf22fd029d27a528bb30c814e8948eaa3275827d1463054a204619e53a3ecff54b142366098a59a354606994d352d528871668d2ae235ff3d548bb0fa3ccf452c843ca8c3c902bf4eb44919231165bb38619f6a90ff619f69d1464ead67a2126096aa316aa5081458ff61a757e1769d116a508b51ad59a89))
(br 80
(k 7 12 0x8d0fa9d1620d2a34853a0faa30fab594d34274f2274d230cea163474a4bb2d15e0f66f5988b8db3451966458a30fab311a8ba785b97e60a4ca78ba8b1e6a30ba3eacda220431c6cb322c4b9ed6a08b2eaa451a429d0fab5618c31edf73d)
(k 7 12 0x45ea294a943b8b32ca746693ab108d5492952821cea55e52234751767aa9252a51769d3b8b527a94aa4b286994a9452a129d47b44182930f28b5288b548fb345094e834a7434902a51a284aa4b14786194d4b5a25945d45a944ad2645aa4d6c50a6b05464f412334b44c19e88b30652a35a86096b290d151b154a2ec348b6a33345d966794e8a323c3fa75627d)))))
(br 56
(br 182
(k 7 13 0x14a932dcaf12b54b0c24d520f71d3e53ab3176294a16087d9a26d252fd5494d4753509b592369fca56a8706191697508d11a24d586970899aaed4a23ca127c408815da5c286528b5a91d127290fe2049f2d9765989f20516345273b2b224cda68903330815d8812768d9fd662d50f0bb334587dd5d3f0731cccd27354eafc529355085991699cd53acd)
(k 6 10 0xc31f6a6916b72bc7e8b52ed3b211421f649a5cbb5289f204bb1298e9fe8b5a88ecec22e3b334a4586673513e5d88eccc99cd5164f26aff4eafc5293a4985093a2d5133513a50ccd16cd))
(br 95
(k 6 8 0xa313eb50813e9a228cbb44a94408c1204fa21c30a4c9ea05a214645cad129d03fa053a619265183393d546d65546d16a1)
(br 102
(k 4 5 0x3eb045a8a55da244f445d1cb22d48dace6aa1)
(k 7 13 0x52942c10475da7459942a92562866a51e66344a19dad45a8af116b5508b31126b0b330c8b508c344a1d523ecd12cc59b0c5b844aa586344895da1d3b3d0651e48d608595a8a914a4e891c24a6a7a5946b45662944e93d14d21d3d3488d2cd1d6ad10c646b04fa46cbb26a4e8a51748d54b0c2a58684b0445aea22e7ab5448b51e6d122c16e7a48da31b11654b0d42a3)))))))
(br 122
(br 101
(k 7 11 0x122af102206121fcfd2349090991a04939217fa521868d919e566484fd2357643cfb4256e9d1430714ecd57624e9a8df1d1294f66a4853d93c8d5e9906f266422dc206121747d4f92a4cabc27a7d9398aa30fe5ba76462527d1bc4ebec3fa663ab1)
(br 74
(br 91
(k 7 10 0x274418a33d9231124a4c2835dc5c20c4e5298f9ed4647caf5db445962e474d245cd1948d14750f9c81074996a6a19a6f52e5317475128b07f565299182c46910689a4cb41ed3b298b8449fd0f4f63afb)
(br 93
(k 7 11 0x94ac458a24949290f24b95e4ed663a24c972bc9d9a9c42c63a8b9290a551d3258c7452c5e862c4892666a7f0993463e8ba0a2871713268c7e528d1331a24cbfe422644ccec4c913438e84cc84349124ccb53528f298b83feb2991ff3925a8bca63efd)
(k 7 12 0x71116fd26a282a4a6b170f220d331d7ea8c47517519f64e5592643dd17a1a0f2915b0eb4331a8d16bf20e7e88bbf54611aa39584852d4d6924b5354cc5d1d4a516af2c42bc79918cd9d86f3d9291e48945848d332d22c45abc8b837c5e52cd4692145c8fa5222c7b8e89d4a62e790de274cd8b916890ff9694f4588b57a65fab3)))
(br 65
(br 144
(k 6 9 0x129176991623d8b3458b12945894a631294e9c5774322e295a229516b722e14aa32bc9d6885ba4516c515e1bc8b5285997659276794e88b146458a39dacc53d160de9d68aed32fd)
(br 142
(k 6 9 0x1b452b445d95e2ccaf14abb2c4ff430bb2c5121fd33352962949da6468aec4ceb2c15185da9468a745da657efd1623448952857946d13ed42b7)
(k 7 11 0x28d66997e844932fd5d85196f0982c7c414b11fa5ba8c994242760a176a55f8a5a94b7518b758d265a0c14ca121036b16e60bf692a30b12449d84932bf9ac5c588d1518d1828b18491734468a7a9cc145189ca8cd7093ed8a52483d6d1f3dc205571f65dd3c2ceaf5b669ef099ac8c9e866aaebb19ab78389d28c5dafc16efda487ba1d2e2e3f48bcd457946591665b9b43f4b245e6a36aee3f29)))
(br 56
(k 7 10 0x23a23e979488ebed42bf094bed3ab721248d1d4a5a2af09d9089d9491d4a5215b92b4d5214747eca55e8b04ec743693e4bca44ec41cb75b4ad3b2152b0c4c929484908bf3de526d529350bfacc744b9267bca450d323f5439486f22cd1a4c853abb)
(br 164
(br 139
(k 7 10 0x2ec9f03cc85162fc895da944a5665f9622ed220feb317e8b2ee6607b59d0c22cbb2cadcc59085d83d9e56721186bf7ea742c4fe16660d2dfa0d74b48d8a177230d6344c526d2d1a0b193d6d3b16e1ad8a23c7d225fb4b2d83eb047f94a790d69124e9aa057ea3)
(k 6 12 0x5f96e186102b37fbf449d16b74e8c31354a5889d6887924505146ff62c845897613ab32c4fe1a2bb03b17d3a66acd1a1665dc24d13ed6e2dcaf30c1ae124ac5291a6b68a8d8b23))
(br 47
(br 173
(k 7 11 0xc312641d4345afc8e9a2b70d6668c543d16af03fafc89528bf2dd3abb121252cd5083d91a7e9e4bb4c80f6fd3cc843cc144865284b349388ba1afd3ab304caecc523a9ab04fa2648ba457e242a50f646a656622c4d5825b9b51226487a2e9aa2d4243d2b23a2365282c7c4696e62c8da2a3)
(k 6 10 0x2dd3a8117e913045288b5788b51b14608a32bd221768f07f3cacd3a591295285da3cbf08e9e67ab34eb441fe9ab05465b85ba74a55da248b8c350e7650d16146d12bc999a2b3146c39591d4a5f6a1))
(k 7 12 0xaf08d68a8c1fd4a1417ea65462c4a51169932afc52962176d121e8b5787f4d48d0579ac674c982fd26a94b15467d09ca1268aed3a176459a54a2bd327713908d51ca54a2047e9e44d6129c962186fd3c9643f4409fd7e3f4f2d14e8af2344f55e242af3c8bb5f90f4d48151bf532b30b15d8b10f643e0a9d335662756e1fc59a3447582fd11666cd48b88d68add4689)))))))
(br 104
(br 125
(k 6 9 0x5da54bf96c5c2ec7ba4d52176955b8a984c8c3154a2357614b435a87b88daed2b2d16d8dcf55225a954f56f2917e272fd5d8fd5a85d9867917661a1c4995910d7695548a510e2ec8b4aaa56f1d)
(br 131
(k 7 15 0x8b88d91aa42a49398a25723295529da69fb210bb2bcfa46893a748715e23491aa576f716a14a4ad26714eafe9b2904796b35ca5522fd4a2ecbf1235d9dd3a06b54a4cb72ec3b942af126bf07710e895493a08b21d52469ac892fd4a30c9322c5b9ed4349268548bb5b98b2115e5dbdc5094abf2f8bb2342ccaf8bbf42454252add0630452afc2a4f945adc9092349abc5795220d6e242b791aed2b2d)
(br 143
(br 74
(k 6 11 0x1821ad524ad5e9311d7e9525f819d272b1ed8a129a29798e9ed6ea311a4842a269ac83dd65f32d1fe245f33d0ff4b97f397e91d23b0f23a9ec8d5206549abc3d92333a8d6ebb)
(br 164
(k 7 12 0x62896afd4a5b89e98b2b1ad523f4829f46b57a4c18b2d18a5bcf4f240826adc268be34b14f620b5f48c549fa5b935121828d0b6c51f2fd3e8fd1527ead4bf35a8c10aa13f48d51851a34fd5a8a34f4713f53a0a31ae832d3f448cd73d54acc235461fa975a8fd4e8a312648c843b92335cf552bb)
(k 7 10 0x11d41494c84358af0e2975d8484fd4cabc90aa48e9fa1fa7b9097e9d5992d0a95bc743f5fe94c85051fa5b8a5274e2bf4985bc749cbf410a44cb56e4e5fb79082acd1a2472d475520f6a120a1ee3a895b947515397e8a2a727b6297d475b)))
(br 74
(k 6 8 0x28d0f1472d1470515e5188b0f2a354c7451afc43d2145857c852627a96c1452c8546c523a46896c8caf96191c7552bb)
(br 56
(k 5 10 0x45bdd0f42417e24c7b208af4894a9da6c842449357c14126bf4e94a25d6a11647d2c43db5531d)
(br 164
(k 6 10 0x16a972ec94a8c28cbeb38d8b52ce128d2523fd238484eb0c8f2ce42a91054a6362a49d848af2a4a5908a512149916a906b90abc3488d359053ea8c9ac5)
(k 7 10 0x2848ea949d14a55087a8d824256a21e91a8d668d08d28cf721e5228caba1e3aa9146578b32bcaa10f51b04b510f48d46b34693d4b4af5488b1264b95e5198c5d909518939232fa8d668d1239687922c898e88ea243c8d637ace7aa929a127239689317e82a5caf25a9ca52a3b6b149b5b)))))))
(br 98
(br 125
(k 6 9 0x2529722c4b6229325a949862da88a4d7ea514a4a49308dca448c5d7e8b4eadc4f92327b294bac496a52918b14f87ba5d863f44acb41749588cf5160bf3d06795a5526a9)
(br 131
(k 7 14 0x2bc60879255524b4bf84a4c27d7e27a5b13d35a4d52c313a484f7548f72fd4204894a795795321222f71ef6d2fcbe3dc4a53abf15321388a92dc5665a8890f9489190abc50afd2a8b21248488a5287cf4619169f54887a2c0e3354b5224ec255ecb)
(br 149
(br 101
(k 5 8 0x13e7d11145890a5c8b0d2a3618589472d84aa48892143d160fa9127612af)
(k 7 12 0x5497e84a4c274a984a8c6094a5795244490d3d428b13a518a6a8d52c31212fd094983da5d862a4af4589315243d5e8b094a757e54b0eda711212fd094994f0549365a4683696cfa4ec254628ca5aa4bf14690abd16274a50a126a8c90946a961d244b511484bc93a7d518176b3054a494c3c2beb24894b2125a17f2da7c451695))
(k 5 8 0x304a90fa45c7d42506a346c5186513a898b841a8e127b1053e55e25ca3998b125a4ea8e12cb))))
(br 158
(br 74
(br 125
(k 6 9 0x932ec4884d63696aec9d3fac44999646c3fc8d1147576a90bb5891b24c1e48a43aec8e87ed1e368b5494748d0f27287c753ab7)
(k 7 12 0x12b57a4c2c690a3aaf2dd52cb19a0fd8dd651d54acd331761970f2455e2fd46163293f8508f2b346837ca46095e5d9671f7e9f4579760ff96a365d95eb3468af2cc1fe678faedfa2372d2567fd14919fe6947552991465789c9970f4691b0d248c4499c7488c3d522bb29048cd4fe7e9525bc842ccfe5b94754c4416e91152fd37c6e0e8b))
(br 80
(br 101
(k 6 10 0x1162533531ad4408c67c8814c8635a9272349aa4f0745abc2d4fe2bc8fa8d1ab316ab70599be6612e459756a174790f29f25c33a8d86222949e5f6a9)
(k 7 14 0x23461aa43e96b1f222fb26a468a32d5524d48d23a88aa66630c6195e5a9355fa2e0e06754a4c5f96a8b7d93312783a2c4587b59ad4468438ce1a5472b54b0c4d63618cb72a622fba4934598a32cd3228cb35a8af2d413551c3d6a5f98c8d2a449d355f87f2a56b074588d0216daa395aa58617e5ba4c21d52c31edf65f0b62d4f64851616e7b8f84b9fc9aad45aaddf683))
(br 101
(k 6 9 0x3f9fa1328d5d96e9d06351ac49387d4766a5b9294688d1032707794cd482add3a23e9d28dfab52467c8fb0dec394861974fd888c31bd1f0f7228b64ebee3aa9)
(k 7 11 0x813e52713a5896b35055475165a8a361aa44c93a22c45b0d530716e4a56a5894547552fb045ad52e49c8d16b1f5187f06945a3efd1162d63e7dadd3a2234554d2421e7ea2d8223e9d5d96e1fa8b0b75d8bf45a74a35a80b69da0aec8b146b511d5dbec3fd2ba292346c48d0f2acaeda146abdb4fb8eb0d525f2522dcbb9182cdfa9913ab513a3f5322756abb8f84766ab526ab12ddf683))))
(br 80
(br 164
(k 7 11 0x30c28d868296b2db4794c6c51d295aa4e1869d54c8466c444b5963e8225467b8b84e99b2916f055ac7c91a2e2be16b1ba1a4f4d9483d916cd8894d046d16bf489f29d12959916cd9a894a368b08d1fcc12ccbf45c5c46952c396c1c162549075bc8d179684e8feb113a9512a5897f170bf4883ecd56b1b9493533622fb)
(br 131
(k 6 10 0x45a659a4ec851129a17e3fa2ca92553a0fe8b2cd9b29126304bf458a9618b31ec3f9528b4a8b741cb45345ba765215994a766a28aaf186a916e61a465acb)
(k 7 12 0x205213e4949f33511d16a4d9ad6c5f9669507bcd56acb242484f216b1d4c9f22ccc3242b50b57b8952fe1f35949c44853a4cc90b0e5a18333196b50cba5946c38eaa45f96a2d45fa4c4e96a9aa427c8b594acce207b51c5cb55b8b5548a31f24cabca92dc8ead5971f)))
(br 125
(k 6 13 0x16e2dd3b2d09a9475ba4451d6e5fbf6531b0a928a0ea58c1c892fc9d48ade5a13ab72fcbb9a84493ab72fc2dca596a529aaedfb170fa668949dc892fdfb11)
(k 7 10 0xb32ec7ea0cbf0b719ab344866952b3a797e6f1fa1fabb3b87eaed7e7d1054a4e24a51a24c57b2c54accde294af13a7123496aa5172b1524e99a52c832fdfa334fd2fc29469245fa835d857a4c3f55ecb12d3f5521a53a0fe7b66accde4a4949623e53b3513a2ccbb94bf4fa113170b72cc48a762f2d1fa3f4de2dc579666f2fe2f292ba2459b1113a19b292756e4a5fa0df292741be52fd54c851707))))))))))
(br 128
(br 121
(br 95
(br 77
(br 158
(k 5 5 0x277212663467f1d0c19b8c199c6425cb3408d11a2c10ba9faceb31b)
(k 7 12 0xa5304b5236fd3349fc7436935448c3344b54b84756b35608c33448c932449fab506d344d6c10da1ac7f19da29d16acd52d4c26b538f8b5274cd9b815e3b3f2824c9a31f16a3f95f17ad89ac7ef623aa52543354a4752e811325a929529b6361b4991214eb449aad6764b1354c899648264d6b340844ad4a6a3ad111ba7a6ec31331ac9e3fc5d4aa3))
(br 141
(k 6 8 0x28c59a848ea9442512aba829d0c19ea9b190811175293e519b69ac50b510e52ace7e9e94d5066efd)
(k 7 11 0x26ab341c7ec845366f190fe3f47ead67f1d09f2743fa950613a771424a93a7f599471714d2b69d908994d63a1fc93049b4582127074e96e333b14a6089ac9519839214666e41c518fea50feb38b8a50a34c89f2656a4754a0de7f4ecd44893a8bb14146991325a8caa58f8992529aa962efdad89d3147b93b2126b1d1465a8b5345825345a8ff074ec66766b)))
(br 87
(br 102
(k 7 11 0x2d4939fb1b0de4994f252909954a11794a3afd6081bcca7f83a2c4e927838409fc8d91b2c5091a09d40c7525486be48494a3449bf506287254a527378812844f5028d49e467b081324934188ba53072b624e86b3304de4851d2769fc943c8b15acf6469b)
(k 7 13 0x1eea52d4b107f8e8713ed2c5898e4d51926c22e9a8d5189524dfac109abdd1a485fa2356605a98f35485ee589ec7ba2cfa2769d13aa30773eac536c90917b95d5154d5892a22f4d5194525445992a329a3266a92a12f74687b1357ba444d646a34e845a2ea37eb148f9232473d13b213c88fa5c9aa4f077b9254754d102a3c1c4e87da6a3a49d199ec8d62cb))
(br 89
(br 143
(k 6 8 0xc1344b523a92ac43e8d17e87f26c8dbf56a26acb4ec847e935608a0c74fd68a8c4d894a256a4a64a236772245a84692a7937a6e82cd)
(br 79
(k 6 8 0xd6224b69d24e9f89ec9d3f4eb2c9e93db6919aca124f426eb649cfe3ac106d3f450c9e52255251fb173c849e53174489b49e12cd)
(br 159
(k 6 8 0x3f53a5acf4cd0b5274ae5153549e8e4f1a2658d14e8c95a852e53171122956b1d12652895649032548d9a7f)
(k 7 11 0x5aa6491a3ac116a7ea749284cb1c8eb049d9e9e41ad32284996396a1549b4ec842360e4da548e8c992a4e49d234db348b84853acba3947418de2430728228e6b17a591b142669bc8b8d18c8a51a3598d89d849ec1fb598dd066e4848eb344a9422849525cf24599b750a53c92566d444e4d21a32122f393c9123443c9a27b8ca76be7f))))
(br 88
(k 7 10 0x11e7b32c11b669ed3e4249ec8cc1519231236693a9f65c9c0da894f9256389f2d447a75971913e518c728cfa22e9f1264f8a7c65467da6b144087b9187d1b58a24a9d6493b6096a1827d1093f87f4494a811290ef3f2792524af729b093f9b427b232956a24d5948cfa48d1d0db2584a7d9a9b)
(br 90
(br 77
(k 6 8 0x14a8f14a7f112608cd839bc60a4223a99225ee669b451923296421bc1acdf239e8a548deed119a4f5829f)
(k 7 11 0x28499102898ecfc485324ec8c2259632d3229ea1bdd4ac70a1378fe1434f438486bf0747b0c474639a26b9e84cb2d5f47e421ec8b27e23c92a3b3f4084260e44cd51d36b2dee970305fa8ca0cb60c293bdc3fb34f61f4832851648c46c1c832464a509839f49e93d9a9fac135a7c4493d91982112f7425233066a2952313ec18c88b1026894a44c6c4fb05faa3))
(k 7 11 0xfd464d69f11b22cfe27c8f0f29b4ec849b8974dd1e1e51926e2da253e4d51d29b37a7a8c09b4ec96365349b90893a6a8909dafa9e9b8ebdc4aa666891d6684f1bc99345ee3dd866388e9fa794653e1fa2129348c84cd5124d4fd2652a22c4ec258a9f23a13229e7b3ed6c439329b9ac7d46c1))))))
(br 139
(br 93
(br 82
(k 7 11 0x4ce9aa2a726d133a68897ed24448ee5fcd4b5a0e5acde242a315e4197f073187f2bc830fe57c8ca899a6f26e4a521ad939a7c3cf66b0951fb2129ab6ac4fe2c55e112cd1fb21379513f4a89fa6f5fc6cb48519122757f35a488d274fd09d909469b13a46921a69fb4f0ca628c54eafe722468e9faa693c1f96e8990f5189d5fdb48e9fa4869a6521e588a7bf642899ee32811f69b88b8987990844a8e1ec3)
(br 91
(k 6 10 0x588910de892059a9b1822471f1830f44a8c26d0248c349ec3db04ee44ca322c878de8144a744a4489a5091e60e1e4656093f43c7f20d120ff3f18291abe361fa8e99a4ea241fa913369284c1d0295)
(br 145
(k 6 10 0x2351e204993f84e93240d34a7cd6eaa30f54c899a68910f58c98a7b4ec8410f53cfaa3318154f69d8c86f4dac43d51a8c88d204af1bd36cd)
(k 7 11 0x7b04a5fac1518fd4ea1cb10c11ed3a4e4c12823dacd3227299a642ce32b1b59bc4d9192c4cd132589462434f4ed34f64653b4e45193b6b44851937411366f0a36889d8c9ed6616c92a428313631afe0e8115b4496643d8213a9120e1ed66999089d13a810c13693a4fdf651a657e0f6244c650e1e43cbf9d9dcfb13a60a8d6335))))
(br 81
(br 96
(k 6 9 0x7ea3a6d34499a4a94a735d11246cd40ef3551c9a89b91e0cae26e3e4f19a4a5fa4ce9a2c436a24448ae7aa135d1eafd9a9944a9122355e19b0f2bcae4e44e535b9a6e3d6475d24aae9fa8ed2e3e7b)
(br 89
(k 6 10 0xbf08d35a7c8fa1e2349d1f41e4d62da36894f90f2fd1f13eb11fc9d5bdb43f8a599a8d296fd4f83fced1b5bd04ada9656e1e4f8992d468a755e224a112350b34b505d4e88d52b44fe7b)
(br 82
(br 141
(k 6 9 0x832256e1fa62d2c9ba6d867f095315922dcc344a7c4192a13a7ec8495628b7315a2af0d630cfebf)
(k 7 11 0x8940adc1fc64b169626489bab0c4d98a204955b87f0fd4fd2c44b1c36a6d860c536d342b8fe6186d35bf57e7909f1fd6e56c9b07f3164a7e8c51fc89a6d2d868b16a628c55f840a6c8f8bf9a902895b8a891a1a34d6288f29a7d7ed2c3e91e5f94d448892feb7350f24797e9b61a7428ec5458469f46520cf61193259a6313ac5276264c92fcb5adbf4d6af))
(br 145
(k 6 10 0x3eabcada9f0918a56d6e61a74648fa3687b1f45ba44b38c3a59a36d4e91966c946684fb35624d49ad758a6196ef507fa78f6464c54f86b0cd3f98a314d64d9443458a26d9a7b578669fd6f4d)
(k 7 10 0x1350fe810a16682cce5294844eb442c4fb3562abc3fadc9a99a6489accd7e19445ccc4693a7f5b816e12cd1fa40ad440afc26eda7e87ea4ebf8eb245a98623a634249d5fcd44691b6688b255fa26d1f4e89f47ca0afe3a23a4edd4bf9aadeb689)))))
(br 89
(br 61
(k 7 10 0x304c71fc638fe4a5397e87f304af469e49516a578619a48c9fa56e4e790d6994ec843f95e608b72d446a4e7f13b8c94b9cbf53b1318263ac443d1215e9d24e6393e89a3818f474493a6f2bcae136af359090b2b113a24b234a9e440852e52f508a5154d2cc668ea1102284b24a5094aa24fecd)
(k 7 11 0xcd224b69f0af4f9ac5ba2c9097e58892c1d9a9b0d65f8a126d8e0d69f236871364f88952afd6a2528911b43a848d889358852348da8484a36892da7c224960d63fafe765352591a6d9a4edb48997e4a94b26d8e50d132fd6a1e48dafc5fb0c4cc7f5f89d9fd62b74e826cdf431fb1b1624e92a26c378fe8b44add9b41))
(br 97
(k 7 11 0x2843f8a126e429d0c722cfe4f8839129f23cc131e2626c1e53e479369d90a944788f26c83a2c3f87f4dc6c839369d9089f14a4758283a3e26b526a5b9353f60e0ff1b529355341373327c1c4d94d4786d3fa953abf)
(br 77
(br 102
(k 7 11 0x379ed5e58a044091a5a88dd24810da40c954d58c8c24ab52c60e44982c90b18c83fafc32ac4f2236bf2d5120de894849564a942d4952460e3d921252914e8910ea3c922770793d94a8158840bec11efd515164aa3b5b0f2378e61537ea9abf1bd173347d12b7)
(k 7 11 0x468c14aabc18e895290764ad4314c98389aa46c53d92329446d4a83b256a254b53149194a254f69d5bc845364664a3a4955d4756a2949087b295024aadd3a09d9f6ba4d63ab54cc4f91b09f918df5d929b582b104fd6a4ecd51b1fa4eadd1213ab716a5053a4b83893cd4c91fa4eadd8223a7e8c536b0447835d4e0ec7102204d127a754abf))
(k 7 12 0x16a2951d60a7cb7064b3423b1360c642859b075a86b08da68f20f68d1be0e0f24aa34fd52b147e8fd3c92ac11fa5a82046f509eca58dea53fb355e0fd83a64af10e17d4d48199c1cdea111204a6d65d99bf535839354cd829f5f89511d609129097e18248a3c7e9228966a7c4a8951e58a26e46c8137b3512a52423351e244c15f89cb052a06f7e96a3fc4c48b343f84ce9a9a9a522bf44a756e8b))))))
(br 145
(br 166
(br 91
(k 6 12 0xc134461a661f661a449fccd0f2c89b40a7430d3b2115e2be3a5745d9366f424fb4eac47d8d157a1ea30651e471ae9025045fd3733378274b21fca344a7c7aa061257df6cd)
(br 98
(k 7 11 0x68abc3d90f3787b13b53c9348b455e2661b5867952c8427d860de9d5d84eb455ef70cb4f86f3ed263ec7b9826f4d86f126c70a7a6ceeaf3eac41373db455e30c589f53e879211a290c647d8fa61cd69ea3)
(br 140
(k 7 12 0x4ec844ea8c29e9f51b044e87b498973599a3340f6794eb0cfe07f3ca429d28ccd4fa7eb307b5184cb2c2c93ecd3f8669942658e689ed26af04cacc66a6cde0dac10b651b344859a5198e574f866a7c5994f659bcfe4246394631d3efba3866c950919afb49ac45186d5899a34451a64ca2c49d212a79f41b56251a42990a34c93ad13d921057a7a8d8606d58a4266d3cdebb)
(br 77
(k 7 12 0xa3618b1242c39ad3c5997615d633f06399b099ba7e1f4589469098f35a79a21233f49abc578cd16335a79bc162639927d2355e234589b58242453cde2bcfa0dab184db59a9f2424f5213c8bb0c73dabdee2ec8f2bc579ec6586d60a7c609255d9bd621f492929999bcfb1492044f8de6d58c259b5f)
(k 7 13 0x28459a745d9b483861a767a811662244cc94da1766f15f09409a2296c3196af1961fcf618668a74c135894c959ab309d358af7b9091bd9abbafa3453d7607f43d3a60acc6484f54f87a644ea4596af13226642bb3582253ec318eaf13a2455ebb7b8b324c9f1969d196639766d18e5d8995784fa1ec713f1227765abc57aecfa3698d624dc2bcc14f9874f0633e932a787f61c3d4735)))))
(br 76
(br 158
(k 7 11 0xaf28c1ad5ecb0fabb09d2bd965d8b5618cb2eea27f15e5a9860ded15d90f0f75f59a342be0ea88bb12a2ccf2c72d491afa6c136c706b40a42cb578c709d4fb2d625656a1a26b1ecc359c9c2d4bb196b3378c131ca32d49d4f85a915213288eab2b5162c729ea3484f719)
(br 142
(k 6 9 0x14b0b13de4b5d0a38c9364649b9fd645995e639ee2bcb32ed2a27d3b51d447b83faed2a23e9b5184f8fea393d04304af11ebb4a9610aa9093a8f589460bb7a88f28d375b0635198630d365dd85ef35)
(k 7 10 0xb33d535232a894f29e87d6551162519617bdf66a9d0770b13b9b44a9ee8d92895176f728ea226ea7aec2ed3a6b15e5da545d98e6093a2eccb26c7736ac4a309dd855b3d8b52bcd628c8d16a6d4d8849eb5b0db615dbde6b5d)))
(br 148
(br 158
(k 7 12 0x43d665a80fe7b1bc9f5ac1d375f142589827d87d24418cfa5ad227b27d6a12250d7d0f61cd47d9862369f13f3f5a89d68c644a89d5986f589f60879bd3ab3688a107f43d669d6191b26c26cdec3146275214d8af19a9b63889599ec1ac8da6d2250a7d6b270895a8b528e6a2c4cd0fb30d22518bb87a7466ad4b214248ad6422ed1b1366f3ed2a255a2b7)
(k 7 13 0x1867dd242dd6a849f63e816e4fad50930d3b57518b547def6d23e16e4fac521b9a0f5d061a8c4ccde28cb12de12619a29db69095b59af504d53a36ac417735344369a29babbdeda27eb741c28d8a5bb44a582d4f75f5b5ee9bae89516d4dd759b25))
(br 157
(br 142
(k 6 7 0x1f6959ea9e891619a93d545024f5a3190f74f95e24c9b9282d4fea30fec30af4f85aa7cc33fa6e9ec9)
(br 158
(k 7 10 0x16e4fad41e46b4fb0c2dd5ed115e5d96a2d53e1fd874f0c34886b18c1ad8618d769107f2bcb27b5ad7c2dd6a2d586a78c32d6be2ccbb30cb72bcd22d487b051b29e87d0513691f66196a0c6c10fabb344c321eb7349331a26196f0f3cd642ec61a8c6093ab5478b50b36196e3da74fe49440ad44e96ad1578c1182468fab52beb5879aca74acb353f19)
(k 7 12 0x28e329d619a36d04e962c52de435d1465b89d5989d5d8bb28c9f15e608c1519774f574fa7d864a7413e579f4c6b109f1ed3aa30c94fbdd6a3049d13b210a54fbdd87350af2756e53d464d49d57562304b52ccc303ca35823253a9f10749abc8c992a3a59ee09f4d96ec94659b25)))
(br 175
(br 49
(k 7 13 0x3ec9c8b12dc7bad66a1f75d0c12d4ee7d8b546bde4a0f76095e5acd53f8e85b2bc9995eb706b3dcf62c4895bad67a4fc478ce1bd6e5796b3d66a6c27c2447f9eb356219a58a6d6a1394d4fab133458925509195acf55ecb2929c89fbdcaeac49fb364a14a5abdc53eba950b9a9f5d3eac66a14a26d624492b354fe3a12aaf0894992e4aac437a6e7abb)
(br 58
(k 6 8 0x574254f7136b1aec94618b1658b12d53626c58b2e7f1d1a23ed6e112b56184eac4c727c3f96e8165866922b719a4cd6eb10b12c91268ad5373d)
(k 7 11 0x4e425427d86f7469514e53a12ab326e2067e9b66c944f89b27d6216a2bd76f7468b31ee58aec65a7c90adc5d96a3264a7d84aac4f7849ed3b35079345364a86193a8106f4d8f695a88304a8b253665a7ca89ee6b1d1665d8953445da05362d45a8b5409a2af08d5a9a2bb12a4e96a68accf619a5aacc58b2d3e1360fe7b59a744d912b561866a7c619121ed669d186275022d5a29b1365da556f3d)))
(k 6 10 0x282cd1415bd74a7a824febb251462d63227eaf2d5371d15e3ec304b531a8e4e0fa379a2af1a2b54d8335594fac4519364fad632068a6cfb93d245a94689464608d13dd656f3d))))))
(br 142
(br 91
(br 159
(k 6 9 0xa12747913a8119a13acb12abb999844d912225621fc5b2fd3a112bb26d2b090fd448898895fbf53a2254a2be7b17e894aa2c2bd2a52b442849b344f62ed29528bb2be4f50e5f91512b5)
(k 7 14 0x13b276fb12a5896a66d7c4ed92bf08bafa763449594a942757e276be2744eafe76b30bf3a8bfa984acf5539485acf6be26649afe76c11214e93b07da8d3e274a3459a222d2b2909f5188b2053b4d4480de894ab349487f16ebe37a75661073b21c619162bc8b4a8af68ca54a276226535d4d452b442daae4ec3f5f668ca4f69560d1c13a9b0894092abb528a3275662521a329a38b59a9ed831f))
(br 97
(br 147
(k 6 10 0x13550a5c5f9ee9084d57e993241bdee519355fa26b6b51024499255c63936a313264bdc0fc9d4ca5227592bfada9407b3ca76be09d28d7cde2753e4ed7eb309f5989f7b946c1)
(k 7 11 0x2669da9414b5baf84f97ec99dcd46094a1829f0a352afe769b08f16a28d3a9f8c82d51ec113e2651ea57e8b529a9da5256d32a53fd1c26ccb2ecb4a9a8908f18c997a89b1fa9425d1e23c8b2ec9b37b066604db25465d96a891024da6a64a5c2ea6a64b04226960babf1124cbdd214d8c99aa96774f))
(br 79
(br 157
(k 7 10 0xa52c49fa4ab32d44a444da64e4d88b2744d91649cfe32bf05d24d163f5f63f47b97e51cd4954c89b94828cb1ab8bf2c67f358cb04598a7a947d98c4854a28cc75b4fe6a5a45fd54b4d84518f75b939555842d4af4588951d3dfa116c1162af0cd484fe35ad536c9)
(br 163
(k 7 11 0x16260ab67da4ccb13d9493d4cacc5996a10f35609c4528cb5896a19a894f49316a849ed667f0a3608cd5984d5836b3d83891e518a11c6d6c145836b05f62bc9fac597190cd45a3665894a948ccfd6a0994492aa31424d5128b1464abed82fd)
(k 6 8 0x25ca313acb2321eccb93b1c93a32226124652737b344d9161129b8d89922d46bf2364a44db254a2849b9fad41129b116939f8a33ec359468b112428daaba6e6622c7b1368706b4586b4da666ac1)))
(k 7 9 0xcd192a329e3dd369fad447946c109aa5ca5a7840a6d359faec12e3fa246895544ad67eb313645976449355a81ad2e25ca53fa6c3f96a8b26a52aee9ebf1666095e1f769182895f892da468bf45d88f5fa267e2ecaf0da3f91e518c10da26d8299abafdee0d18fa8c47c8f0f67f63ac41bcb64b98e4ec8b212689ecfeb325246612255165047b9ec654c8991fa6b254a368abe8e93))))
(br 97
(br 135
(k 6 10 0xd6b525c5199c1b54a31d66790a1a684cad45aa860e2d5661134d3f54a8b26a1b69a7e87d3467ac11125f8b1c64bf22689a68acccd3b838b52ed3b14abf224da68857d4aacd2c9a87b5bced669d)
(br 95
(k 6 9 0x2d4225465296a6d07922e4e244a58dbf427d6e9aa9a4b82d89e710e2d10e23f9b54a2b7275988b26c1229adae7b271fa4d96e3f6831b0b21b53655c919acee0e9d)
(br 175
(k 7 10 0x13ab320e608deb504eacc37c1e7a7906096a4ecde3283a1c5a92783bdc508fd10748cf56a1163cbf54a41c6149c5bcf53b210469be0e5d859a4c2856a275666f0599653ab79e84f916b714a5bb0452aee9b13)
(k 7 10 0x1471e49ba8ea34242285ba24b236c4c84a361fa5bcf4f246c4ec9d375195d1f48c837c9cb79ea746d899277ba7c93a6e9d883ad68e16e890790f2b74eacc51a4289a94fe0894eacc7ea26112a31ea9d3f636a52da93a6a26c893693a7eb053f6f))))
(br 91
(br 102
(k 7 11 0x18259a349d2c4274de5a916891122ce6611b4d899d1d1b37a251604d15516895ad249996b2109b5891a26c8b4e85a8de9b1534ea2d222c48d16a913d88d1332d9464ecfe45a756622c51ad50916a46d175d4496444925164519071b18244aecc20fe7b26cde2245f8fd9fc6d1695)
(br 78
(k 7 12 0x2ed3b32c5d9968da772517616d9709051a25761230722596112bb08952a8e76b517e3064e4d54d54d3b87bec424f67d87da25460b63dd7cfb65a7c6498221cbf2c921182bf38887a8c4256b4cd1b574d2bf44a2c9d8f624c7b3087ea1e909ecde112bf45acc7d8c15190722576598c11091a4f6b3378c1324afa251695)
(k 7 10 0x1424a8a12256a12ab128c48ad47d96a68b04bb3d0a55d9674a94d21f5d518b307157c1c2bcde848af22cb268d36262d4575167d96a26da2c19ea34608bb378c122491242a5236954588d976a517e4ab05f62842a7079097e9117e51a256afd)))
(br 79
(br 157
(k 6 10 0x274cd4f459bf49e98b1313a57ad2608fd3367f191279e93d7ec6c4e82da757e0b7256095e304af4d8b10da7eb04af0b65fa741fe4acd598c12fd1628e5917f3517e9e99ab314a64a6d6b07)
(br 163
(k 6 12 0x11356d1b32cfb11aa111a6096a8b26a62d742ccc1468fb62858bee334d0a12755e27562638fb6096b3d1167d8cb578a35abf4599166585791b59bd45acf64e2d6322bc83ad5facd)
(k 7 11 0x9d46cfb26c3360e8b23645a8c9f8659e45528cfa494fb1f6c719262a8cda0fecb4e8cb267190c93e90746cde1b6129b66ac44d89d336666389326c7d916a53693322cfb7e866c648fbf4c551b04294c1519161826b0da3eac475192cd4d852a6d42b5)))
(br 73
(k 7 10 0x2cc669762eca360a3c2edee2c4cd8ccfc4d5824f458c1d76464a0cf50759c3c519362c58a41cb3162973067a14a910594c9a3572ae3446d48c1d3a26d9abf0794c883d052a304bf465074593d1229d68abc315192d6a59a31f5188c91e8f98a3fb1d6216c7b0f683a2d3f12e6393a66c7c6393a669fd6629483a54b318a28d9a8b29a9e8a34eb455f47)
(k 7 9 0x9b324878a541ca4cfd36b508f4db04839199f94320efd26cba2be4f61f079a90720e26ab58ccfc83c3d4abb0b699b251fa66c667e4f51920f351359ebf61eb320e16a45c1eda13a5d19aa58c89d4fc4ec1e6abf)))))))))
(br 98
(br 121
(br 146
(br 81
(k 7 10 0xff1a2c90c9244d1568c91a2ad13ea90fa54ac4a213ea90fa3c906b1368a78c9ad98c8fca4579e4d13dc8c95a46498ad275a25b5422b5522b457a349d64be416cda22e8f2bcffb394f03d9fc2da7cd717a587f9e456cd7171a24f8ff1b5f89b2fe3e246793e4a9345eea5)
(br 87
(k 7 10 0x1234d9964f083a4d7e26c933de472b29607991a05ee205627b04ac8d961924f9034b1ee82a966f15b40c8cf67f2560ff23658b114a793db1ca58c9588813260a7b8cb0fe8f8637ba6c47e0a588797b9ee4609b7ba7b23116324f649d2c4dafe0e24c952c449afc4e4f645bdd4a91)
(k 7 12 0xf707f1226f23d860fe7b1f24a4f99e891be5ee6f4d836c15264fab427a938387f7c9390da6889b40ccc9ca4426c9e489fd4abf091c14f727d5a24648cf68f19616cf69f0793d85b20cbf36a4d623dc2d8f21e57e9352b1c24c7f1968f27e964b44d8834f9b5620dec326a7f94a1fe4653523294de9b1271dcde41a7deea9)))
(br 140
(br 101
(k 3 4 0xaf11657cf4b1)
(br 155
(k 7 10 0x31c63cf41092da7d821ec9f24d8eb11f2534fd52895a4d8e0a568a4c848fa68a6d82bf0a3d3cfa3fd86344f61f4d1426461a2619e456a2c3ea75f242424e7a3fc93a6a6a7d6081fe2e274792a5860d27f68d348b94f4587927ca96187b68cb43ca361f48b6088b54bf54aa3)
(k 7 9 0x3f457cf496a7ab109ea6d82bf212688b1548f948d461629b27c958fd4f536bf28d825b15e588d130c918b6a51fe948af3051ba39f5465fd34518fd54852a8c7eaa45fb04b628e7d17e51b4517a684fa123454aa3079224d12668152afd3a83)))
(br 143
(k 6 8 0x9b5f95f351f30517e658548f9609bd361f27d51ccc4a5462c4a9946bf4dc5c14abf14ac12a53624c12b59609ec1dc7b96a9546d1)
(k 7 11 0xa37f8c31c5594d5294f88b57851b44c35fc6c578a936935449f24a451cb45794951cd58231c931529b0cb16d629f29e7f8954fa8ca48829ee7b3889b4a95b65abe470915257828e7157c8c7b8f75797f358484f84faa4b11627ba8eaf849a3231625fc5e5a14737abc2be46b14f44dafe5307))))
(br 139
(br 81
(br 61
(br 143
(k 6 11 0x5b20c13a893465225b4784d6c96a72514f55793914952d5b2d9eb2d8490946529297393453b2326a496727e8a512a16d1a4ec249abd65a294949f42765b093d6bac104ec968614ab6bf5259ba72f9)
(k 7 12 0x1e49ba244e66e9286d346334d176c114f92c8c8c87f9bbe44dcd62c53e16e0da651e54b4d1f69b8a5a5be43d69292a6f233fca4908fd1ff4d9b8af14b2141860a7ca69f21e54a7f7d8424fe4f95ef908b3f8c14f8d157d3627470246795693768c94328f9569296889544bed0921234652f53f889212b13053e24634652344ad7cc948492394bd55f5b))
(br 82
(br 127
(k 6 8 0x121bca4aa926e88a4292b2492be4969217a96b8f88fafe4a496474914d3c98252d3a0da7ecdea20f27f23483136a6a265b19)
(br 72
(k 6 8 0x17f2d25b1117e1ac774fca47e8a5ca53996c4c9aa4226e9f94bd49c93e9192353c3ba7eb7251771f)
(br 50
(k 6 10 0xc923f2923225a94a6b5b7da3e5f1199d91fb68fb47c60c653e832728c8a6c667629b194a5ea4b4449a3391f729b6cdc2267248436ca519a688b27c8923f395365b13)
(k 7 10 0x8d9fb491fb370fa46c944b4d21f483608835887f0d28b20d9247cf544c9d4493c419394a4f20a936a0c7d17e579e6f21b46908336ac436aa41752394923969e6922364ea6c20cda46883234d32d0fe545294e4d7256889b89f41ca49489d9c8492dc5f96c7c8f88b8889d9491f176459fd5b96c4d136d))))
(br 96
(k 6 9 0x13732a348f8bf47e1223e897aadc4dcda4693a20dea9f11e0da4ecd447e127aa272d448a4a6f09468faff)
(br 124
(k 6 8 0x47ca2cdc4593b2513a3e9254de8a8493c7e8fa849942de52515394a6264e63e16e4fa2caf16e4fa764b6d1458ca4aff)
(br 145
(k 7 10 0x94a7c12a415072db0c7ca2945a6c644893a5b6a29692d0d6afa2c9492a32292f5ada363442a49fa4bd519359f65f2529692909f419332fd25ea276322ec5ba6e3e8913e484a2c2499d244fca5ea274a6bfe325156d15258bfcada464a2ec5ba6e3e6d)
(k 7 11 0x5726a649fe6b25222e327d97c7a9fe2148d1ea349b56e832668ca5a27c22d3ec9176b794c4c236229a8bf648bf17c88c4d861131744b94d1c8d9162465ac90917d9eb35227114f93516d3d51a2376d369fa2456d4eca447eda47d220d27f27c5f7acb56f5b))))))
(br 93
(br 95
(k 5 7 0x122ad0f937a744ed060f29b0fe89318830f250d029b29e948499ca44a19397ca24dea5)
(br 130
(k 6 8 0x91a44609f27a8b78fa6c204da7c87ca46794791227e96d253948ab49c881246461a539424f6609257c83d91337cb5129d)
(k 7 13 0x136a524641d22b73fc515020639ee8a7a9e51e4a95220e811ed3a0af3dc8c3c8af91c1d2229b190de41be43d652910ca37906a90f9929ea2334f48e5a4669a7952c844782254a7f13a8f6184492a529fc256128f11952a0d6e2a422e9a9d1524ebe44e63222d12a537819c7f1bd12a52322bda244a742e9125366e2d822d129cd34f937ab4f713)))
(br 97
(k 7 10 0x8b1fc3d49190936810812da7c26cc91e64222483a7c8f89a943d91e3f93720e7ad6e423d60a0fe7b22e26b71361ad1e1235b16e2060f33458b71368d922a53fafc339213f83ecfe83c4d3e14a44c4c90c6c4fc1d16a9)
(br 77
(br 74
(k 6 10 0xc10f65bc8c3d94531edb291524889d31dfe274f75b2da3d86093a7b24652fb14a588528a97c9826f18e863d89d2bd6f1f0c63d8c92daaeca52307)
(br 95
(k 5 7 0x813e44f8409b47952b1c8f8a563841a95fa0b6b71bc6399b042bc54c9ea53788b1bd6e9d)
(k 7 12 0x7f9eac7568ada3f23579ec3f69223c7b9b87f15f452464a6f2b6998af8fadc3c87a9bc409ed3a0ff4464a7b4886f5b8adc8c92c1c5087b3cbe55e3d4f924b07548929e49d0ca409063caa54b21036a74c10f2c792892b1cb7ad83da7491abc6093a48ade3f0507da683d9f6461be0e0da9f11e63246839bc1b64a1b4df4d5488f96ca6ccd82b1)))
(k 7 13 0xa92c4b705d23d075485b507a2aa55a05d52a0ea990a0a2264aa942e8a52464242444bd4ad91291828449a483a452a9d5b90f0f74509183a545481bd4aad41e8a0dead25307489197ec4c7ea9a609f3050de3c8489be0e2dc7b7c82ea8448a0c5685dad9bc7952c855e15a579bc112552666904f1bd12914eadc225079992260a7d7e8b)))))
(br 127
(br 130
(k 7 13 0x4eb2cb113d91a8c9584ecde424ad3744ca8d265a1e4244a34fa267ac31232b5762b642d102ec4ea8e922ed831f96c2425c9d1622c4f27d14656a7e15b5b4b88f936b710228ab4b1918bb4fc26d6e589465dc8cb29105f9b576519a69228c56a5d920ad26e3e95c8c26d5a518a360d0c57468d464626ca360cdc25d5a16e9d4d8915dcfe1325)
(br 166
(br 146
(k 7 13 0x28a741555a155520d2a92ed3a6b0c719249a5d5a0f2ad2757627435a369754895a36a93246489b3cccd4b21152295193e4c12a452b1d266589d2a48d0b27943c529bc68a0d771327a3e84ecf4ae2433352a8c4792e12e63cec47cad260f2a531c3eb0414b21408f9464da9d4d86918e791226d0f2609f5462b41bd3a810d23ca9576bf0690bf48a8c1bc2c9ed22ada485da7468902ad7c86f09b4bb0d52f7)
(k 7 12 0x30c51e92958524da4cd7954b0e272d1a20c31c522324fa971ec51a96922ecc3658a525699a7ac30a549b46272114628e6e418bf1029d09d448773ca8c4851340aec52e6e65833cdccb3589f24e2629546a961861aa4b709d89aeca52fda319))
(br 157
(k 7 13 0x4845dc4c9089a8bb9ecdc5d962838c913999f44b9821e4811b4908da9d305361ef3f2947bb04242814ebe5763043c9932308d60831a6c593c93af95192308d6093af9040a75f2bb30858b1c9d17e58b0431c9d266c15f9ee1e4f7569629b2463dd82305f2a30d23ca32bb3ec944993d9194a2b45dbf47ca473d8c8c708d1ee975693abb09d9e97e7b8a590a6e4ad1)
(br 58
(k 7 10 0x2bb21212426ba4651123e91c255b451470a968cde321a3374cc99be642fd112153211a3194b8619a319918ad186a32ec48586a97ccf44451360a4602dc7c8fcdd46c11498fc8e1248d872d1762a4ad7c8bf256a30b13dcde9b2ed2e4b58226cbb15b9ea429717654946f913751b06a6176518cb549f33d1465d936f70a94d9964f5762b55d0f33d51e0e4725)
(br 49
(br 184
(k 6 11 0x5fa6a0a37c92ec39ec451f1fa4fe7b1923e89a124ad132273f61cb41eeadcdd863e4a599c8412ea92e8a52a4da0f2a53e8f919226cf2a5176bf122177213ca5d5b25)
(k 7 12 0x4ac2425fcad2ec324a1827d30c60aa3252a30995a8c47c51a432ba48968c33467aa9121619a256a5c46586a39b88fc25111a3214a8a312e51cdc1eec12a4de6196cc925b2192a6c1366f242c354946cb079909210a399a1311959213e45265b098f83ecf43d96e51cdccb8c84892a7f12a5fa4c1e57e2427956a5c9e9ee5fa429b15248cf93c87d60a8e4abb))
(k 7 13 0x37aa4b7133528b727b23478a54b8d11a2ad3daec8ca42242889be664b61227b19485a209d529bcb70b14b98212d90a5c4e9fd4a5bd4c484f756897589ec5889d2a67a7bc8e4a9b26648cb70fa7b929231828d176b712396a4a7b84a8c3f52d1f33d9084b93ad11364b93d4ea0426e7aa98c826ea69ea744f536a90913689b54a8e4ac3))))))
(br 97
(br 130
(k 7 10 0x24c378649b44d8f9459bc36a4c2ae659f5929f56836a442251656cdb1310f44bd56e9d0fe46ca69972b109adc4d12126912252e43d090792767a424b794c4c3c9421a53b257c94f1299ba56929b487b449f91a8c26c1bcda1ea6d91a3d5a26d134acf54e887a8c4a4fa4fe12ad68837cdc9f93f3692f2544d220de48cbf370da236969b5464ec4d12bb)
(br 148
(br 95
(k 7 10 0x22688a6a16509444c95693714d9694d5b9931336a24488f244a941d493489420db3927d4a9708e24ca59c8936484fe4a734886f44844a9493a424f6ae6f6888396e592a62596e7120eaf96e69133839bd161f43ea4417cda378d61ac6f2da243eca5489c53e9d)
(br 81
(k 7 11 0x14b28efb2ca65896c45133719244d4a46452c4cca48cc9344893dd7c48e6e4268e24c425a236c8c48912a5afa3c468971b552494972952224ecb2133713a36a5a274b21b46ba594b2da131344a7c0da897c88952891964f24acd14e85bc4d2b16ef91a24dd1344a95170f)
(k 7 11 0xdf0f12243d3abb0fd1965b4f8912247f22c9d3789a8de8b87aa41170f1fd522be37a1ebb21e55c7f3f50f37aa67a7913e275960b264a741be0ea9123295ea32e0e79afa1f21139498d123c8b5290f22d6e2443f8a52da243f8a52d89e714f89306f36a2447a1e9d116a55d90f13d838a51be1e8b13a4994a449fc2b4aba751241d163e4a53fa7d5313)))
(br 124
(br 166
(k 6 10 0x9ecac4ec4c3c89d25dee5f837aa42fcd228cfa9d89c94ac8fa0ad2dcf25f8b751cdea21e51328e8f1914213f2b548519f53b21)
(k 7 11 0x5144cd3f5253b2515a3443ea053a2044b9234d9bd533d12b7e85fa7b2b0fb25b593726f2113f4dd1725a989ec844f4bf28d164bc943ea7b35af98c14753568a3aa5217e8ad12354e8aacaa67a75092d74fd52913464a1125ae92b465faa524aad5187ea949eab57606555cfe1ac5f44d3e15c7f1ac5f44e1f3d23290bf552485192b290cf487a422fe333510228cfa2fca3348388f23f52c953b3b))
(br 136
(k 7 11 0x11352ab606f27d528b2ee0f3317e87854cf60f2b0a895a96a8cbfbbcdc4f85d9532d7b8fd5fcfc325ee25aa55f890a267bab4899eea55d8971ec52a46910774d49b52b244d53e368fb2fa268951852a464b9fc48e7b0f13d3590789891295467ba7d533b)
(k 7 11 0x9e92156aec90a4a3de5a41ccb9eaa48ca123d65a4264aa32329084ea8cf792883bdd219688caeca320e6585d51aa67a5117621e3fa75520a254c95190ad54cf4f253d2510a1fd4f3c8d14ec654627d49153257b83ad64c92a4cb46428eb69ecae434d1761fd521fc3fa1f3d3c83da746b0fea7a1e79908549fc4dd255286b54a7dee0f6958799bc8417cf227d3b19495473b)))))
(br 91
(br 130
(k 7 11 0x24427e898da42f50a11f29d2a88b26c56936bb079117293267e7b1465d91f1298f9bd372348c9428c579762548d519371fac8a12a8a32841b53647d46897a89f9ec1b6520db299292d8fc8c4a4da8948b441b49fc8e4a08d274ad92cfc65a4737949232721a35d94c4e8e11ac127f231364e8aec8d2251ca4518a3a9691a8cf60ff2348cb63f09)
(br 148
(br 104
(k 6 8 0x732948f8891b57e9b121568ad4892d4aabc0da48c4d5a23e9b4aaec4a94a2549a224ba095164f71f46847d3792d74244a55f8918fcb45fd34daa3)
(br 69
(k 7 9 0x7b12a20f454255a529e44aa2644c34afd3a57c41a7cbf2db0f51a243882fd468911b5fa74d2174691e54a0bf4eccc44a8e12c112144d3f3d88797efb06f4ec4d1221ea32552144d4a484909e4378af31a5434afe0e91)
(k 7 11 0xcb2ec2fd3a4f4aa1468d10f28cee9d1365f9b6ba2749110f3caed5a13a48c7c4692a48b2c89aecdf251762254644c16537251466dae883a54c112abb246a39684dafc92a8c4a9766f4e836d2c9b13a48b2cbb56c242fd362fd0f4986d17e4fccc5f92afd0da41c3d821bd0f44c955d95f2fc9b909324b12442752284a268e9f2ba20c8914c3d46fb)))
(br 124
(k 7 9 0x254609334d43dc953a9b24226c7b4aaec4d5f668a4a27612a3099bf44488515e5550cf44857645ab6a6112a32b33d1132ee66fd2429e93d5dab6be6312714622ca39bb46324ce4222651a34ad03f34a764b4d)
(k 7 14 0x3f48997ead091929f62b52d8492d42496bee8e751135d98214b193264a25ac141e1220e60c95f75f0a35d8bf4589ec64c9928a50a34f97ec17dcec5da3e3049d8c84d94426c5d176ad2769d40cf43489b3c992950f64884d9b582b123229a8e4a2b55d0cb588bb26d464b52541d2b5f848a313a254fe255762750913a849fd475f7d89b25a9509548536af2424f52d4aaec8ca7a9ba8e4961e8fa8da323))))
(br 145
(br 79
(br 125
(k 7 11 0xc694aa49514d4f5374fe4a4953d4b52a18e60d345498263ca50625a7f29a57cc61fc7d24652c765ac4515354b5514f69e12d65d3cc629ac14b49d5292d4f42767b274de52a3182549062be6329546f7)
(br 132
(k 7 11 0x518ad65d145195d58c945886308fa56565b11e56d2b319ad461526324ab1162954d8478ad31a8c292759691fae95ab165d7c4891f4ac834dc54b2c56c9562056d6cf62b5971f12a65a4b2b51ca44693a15d9ca5b2b4a88d2743d93691578ae9f495a6ea4a4a659b5624e492be458d255b05)
(k 7 11 0xa6a0e3244a8c90a0acb0a32d82db04a335839b05364b47acf490d344f632969d49fa5a4eca5973306b9e85d1b47d5887b0af3edb491828af304a9294829627ba44488a5608b114af7549bc24482b255e7d4d9290a12455e245533d15f050649f55e5486d48ac59615e7bd14324c2a515e4e8a97ba44589f54725)))
(br 73
(br 130
(k 6 9 0x579f43795a5d88157a443ecec1b562518812555e56db495a4a28e6e9f895578b126ea494b5265aa38fc2413734b04306b24b6131f51848a12bb28d5a0fa56a455ed1)
(k 7 11 0xb16095741d1f549bc495091252eb45528f1527f024a5d9e9e495a555212b1ee529dc94afc2562c720e0f2d190896aa43ed25aba1e9d4aaec58a9643d459e8c73d89e9e4b1488b1256120f2639233d0f64a52783c85a2af18214535c3c29c7e4a4ad251fc5f12951e56af1454b5253a9455752d94c7e121e4634244dcca18cf2af2531f689f6a3))
(br 55
(br 93
(k 6 9 0x32c7baf87b2469e2a4cb879ac1e4a6a769e275a32123e0d1ada4a7bafbdc0ee689ed2224448adad11a2a4c255a4253b05)
(k 7 12 0x2664b53d549290da792a52e4f47911a4b92a47c6b162631e458ca523251230957b2c2e8949ecda1623dd05484f26d23e7bb455a1226d344a6a0a814e87d12494a0a6d0924e8da4ccf2a56083ccf43dd5a32d25968790d64ea668f3467b5f24aaf925424fe8fca44f4d61b47f589a2486667bd3552065a44a97a93b0923e7b87b3f8f71024a9e49b93b2948c9413782a45213db455e9b))
(br 87
(k 7 11 0xb128d0526aa694da3a7b210f7a29462c4829ee9128cee1224ecf4f741424949325227d4089120a3e5ee8d23e7b9e58f250a34695a15f7ba0a9109d94a8cee0e28d1627ba0a9163c242a69e9e490a0a83489374949ea435b20b1f24a9b831cdc4893b25afbdd3613747cbe3264a912764669a8528e7ba0d46d1)
(k 7 12 0x84c152156b2c7b8369f684a5d621b4244b136a5c494fb3cb1c4b8f747d2263b455a9b0ad424fb3f83b95a252c13ec94968b0a932d3a86d2b4c6296a4cb60a2b653092524f60a56c4d494ad97d5ad18fa8c5193a57dee2760a20a8f2531f11f4f3e848c148292a9d29e25b595d4514f5baca496c163ea384882c7c53d8e84a3c425ee90a741dc5f4a5058fa8da2bb)))))
(br 79
(br 157
(br 125
(k 6 9 0x4f4bf17e9eca451e5313060c957e20d624fc7b898c113af951c64899622c49fafd2e1ed8e44cbf4589eccc3db1cfd609071edee3e4a515b52cb44b54ac1089112a596bdd4711)
(k 7 13 0x44c908838c8a320c519ac9b999f4275f26085fa0a5b9f8af44cb12fe0e27425e0e25cc93dabcfa0daa92443255e7d4d8a52447c9847d51c944fd0799a4a29423d5256be64215290a5c90a942da667eb0492a2647be42464a89c1cd64845494b2524b117b854a942b62289222c10892b6268c8c12a4ad92be546244c112e609259fa0f2928a9088951be57e4845fc4c8d8f925cf590d3c648c948c960a8b))
(br 163
(br 130
(k 5 7 0x4b9f2cb236899214ae9e8b07b46e3e292ad89897304f922caea9296a8e5709)
(k 7 10 0x7b3ec5495ecb1091f684d5519968a9305fa18224552fb9e9d45495e3ec95c254623290bf448516465f73d3a919099a56a9458ad3ec869af910790829522af3062644c6093a51cac9693acb23241e4215a295834d89a2e66256b115a95a8c22e0e56c4e12236a92542373d5489d56c4c65a26648adcb4fd548410ee52ccaa542582a3083368fa5092d534419473d3aac5f729))
(br 130
(k 6 8 0x11f064d3e3689a2c60a36056a2e228989865cb63f090974893f304b212eb1136c184857cfc45a3665a5d9325)
(br 148
(k 7 10 0x4650726c8ca0ecb17e2fe0e2c4bf28e3e2267b15e60a6c47d5ecb3784ba0e5fa446394648ac4fb25096c7d374956226e60c7d463050789c242464a9384891260a8c4492ecb9b92144cbf83a2c2fe4a2447f9e856a5cc71fc448ad4bb2e6e09122c58a5d263fcfcaccce0efb)
(k 6 8 0x2268b4cd09242899192a67b250a92467e9b9eefb2664ddf61f491929254b6127512551925227093d89f94b254d889a8c92c1c92a26754582467f254249eccd960c19ec95f75f)))))
(br 157
(br 104
(k 6 9 0x14a60a8cbf14b2117e3055f130c7284af2757f0706d2757e1fc92afc4fe4a94abe261468f4fc3dabcbf8cbe4284ad2bd2e1fc51afc9fabe2705)
(br 125
(k 6 8 0x152444f9519fc2551252982465357c8ad25caaa94f9306530f14a7c883a1eab96d820a19a86d58ca456c452e3e48893d94c3d46bf)
(k 7 11 0x41d130f24e9825f91332c642275f3f913878a341d7e20f2912d82887dad0794c4c5797e28e1f21aea2c3d907af83c9833741c31ca92760e4e5835f478b1414898ad82aee7e12f2b18e175167b41d5e2046d0da9115e4e94a9fa0e31ca32bc3f8b651a75f24e5827d0ad2852e26f777c982305464ac9183a2d7f25)))
(k 7 11 0x8cb44fb0a6abca38c8af9092d25b093ee22751a2424d154895c25621a27b02cab4f6fb1a284a3c958ad226aa3052b68c7d461a32120e95a3e951f68482fb463ea30a5b686f568fb0ded19e88f1be9b135d87a89783c244f4838f745898249ed079086551b455f2922606d56c4c2b4f64b5771f15a588c13e48f51897304f957cae120f98fa2647d82a313f89a12ad23e1ed298989795abda305)))))))))
(br 123
(br 122
(br 145
(br 97
(k 7 10 0xa306d37aec2657656d372254a50cd44e8c12ecde4945193240ab4fe2940eb491332536aec40a922664aa37f93e9b17625c83aae9b378948a52886fab8a6c953d32a6cfe0fe9b1ac4da9a26c6b9d84497c7194db4258d61b47f4d9953e0fe9089b51cf45d8d6264754dc95fea9)
(br 93
(k 7 10 0x5246d0c27d87b4ca1295146d1099345fe1b468d5d5f37a6c47d5f4982464b5f379293ecda127294a844a9437ac4c6334491842f9617fa8c7f8be478de6d4ccd4244a396a7e9085f20c8f345fe2369104191e46c966b57484dea9)
(k 7 11 0x2120f283292246d3254fa6c4944a899425027f4dabc668cd589521528309f8489f7dab546083409a27b1a2a357b2415f350daa9498ff135589bc495095896c7f95f1329513aa93784ac74cd4fccc08f27cd74d92a3a2d325529b53612a9f0589f46d92cd4264d1578997fa6c3681b6d3258eaa546c1)))
(br 127
(k 7 10 0xf6bb1762ed322ee4aa5010f394ea6e4ac11769c84c94961d365a3042fcc35296913aa360cd46094a569321869754d364b1b186264c3132bb9a89b46d522644ca6ca952c84928cb5882ec5da254a225826317e608715da666a31cbf112bb2661424ece64ac1182990afc96669fb0d36169a8a669ec948b09b608c11bc835d996990973899632c8da5e7a4cd3f92b0d531d)
(br 97
(k 7 12 0x4844dc6c4c93a5084dc1d5a09d8d9c5370da4ec954a4843ed3f1b41c9a94b3f54ca41c52552852b24ad90e29ea531a243899632e7a2764a999a9250a592a669fd7d364ec2beadafe892f86f65cf413665d7e669dc941952e4ccdf4f0cba589b4bcfd531d)
(k 7 12 0x3248e946c109b8eb1c4767e47aec0a5a1952bb9082bce22bc8f54cae3a4843f8419f6c147c74296424f451c963abf9da4c4d95e277076391b64822e0f3b126459c49b5f8af31c0ad2c4f651c9e12c91924dafc425464db060a1fc7da6c7daa45895e20d52c90a3318e24dafc25483494fb318fb38925276fb548fb4db063a9f))))
(br 104
(br 127
(k 7 12 0x56c7c4f51b4d8bb15aa0a7a9b8fc1412f3d54c84568fe03390e7b25d5aa8aed1a294bb03ad351ab50f27c9693e43e47b25ebf093a92325cf99eab45fa727c8b52ae9fa8699d36129d4d875304359234db1c4593746d234db0c418da60aed5325)
(br 121
(k 7 11 0x47c20b1f51b04479298f87f2a64a23ca79bc27b5982a531f29a2be6f9192952c9536b50611fca356883cb449a461ad4b2554b1c03dd7d027f1274e9bca913a3fa964ac3092a429352852c951f46cfe08151c7c7c92f2523e4a49d92a9536bf)
(br 145
(k 7 10 0x1f6930ad92952bb28a9e9571ee4a9b0a926d8626d773f09b0dea95da3c27a4e6b6306a27b2a54656c930d6ad9bc51d4437aa57613d495825a9ec6096a6f4dc7c2569ea4a31e5a93548134713dc7c498ad2d49d3dc9536af)
(k 6 11 0x1134842fcc1898bf31e0e31c2b4de46952bb03dd362683abe8e2273b7c92547e0a930bb17645aa62625cad226a53f85493652c967e136a55f81fc3fa8d171313a0ad45dad3b93c95f212637ab60ac3))))
(br 146
(br 97
(br 80
(k 6 9 0x13282c9c8289f94a349b10ea90f925d364151d3e64e48cff475527527226df22529741c1bcff4d8bf93946f9459213fd529d)
(br 86
(k 7 12 0x919e42953e4cb1c4c902247490be48c9cbfc498df293d96481afa34444f240a464453b48cff0de91b683d9f2810da408c7204f7232945aa7c99881919bc9f86f998671b43c932389dc4ea0646ffafa6c4c8a53e5461e6379b43f8de7b15f3f93e5ad3b5f95f5acdef94ec9c20ef34587f4f85f4693b4a52626ea5be53f438871f2919fe7f1f27f87f919bd3aa9)
(k 7 12 0x12eff09a3a9320fe37d7d114d6524ead44ecf37c87f4c93a1fc9f94a94918de7f8ff1d65a0de4d4a63a1bc52a464b9fe7f4eaa4252fb49836ca53a2526d07da5d0245a756abf1763fd821fe9b0bf4da8d3a223270d24ecd448ebe2466b295a83c83f9ac5fa6d33510f9389369d08dafa6a0db514d55f4dca54a7d)))
(br 127
(br 84
(k 6 8 0x28c3693a9b093958d62b4b54db1c47837ab5f2cb2a24e9062d46f4d860cdc3a9514f53323276834a8f90be37c8d5abb)
(br 77
(k 7 10 0x9d2c41ec7591b1c0eaa1275f231ca32754abf0b11be460de38c8d321029d2c52e2c4792654a27437ab44ed23afa65f2bb16218e7b294389b532b52a21f24ca94a32d49a2764c95f4ed0e7d58834d243892b0907d51be53ac1)
(k 7 10 0xa52641847d51b044a87d52aecb519a608bf30a841f295a4ca19f28b5f8a50bf4ca7576710cb5888b32c3353d5095a995a9fc638639024a942a360856c256a28ca513252a544e9c452859254813d8877cab5768d)))
(br 121
(br 95
(k 6 9 0x7c94a9313b499fc5292a4e9221f5323e52b28d422647ca524ea94508ae93af952a4ce33516a1333519a4ea060e2052e27a7d28c9d1024ea85f207f4ca52cd2d440a744aa8d4a9b)
(k 7 11 0x1ed02529495a6469b1624c95a49c7f5086d14236c8ca54dad42c49d4083fcd60e1fd690ff29528830adaf9ec5a8813fa6e46af10225c2a52ea15a87f0ea6f10e11a54d7cde97568469526f14d1849d4b941839f2812be25d3b3557b2c5087b4f8a541d624ed2b08d1c4f7235783d9fc51881294afc8cf68d568ad1272b20e529ac57b2d52c7))
(br 145
(br 93
(k 6 10 0x4cc7caf2545a94a1dd3a41c654c9c447a3e2455e15aafafa34548469365495d1e0fe3e26c91578fb26ebe931222343b9c4ad0ce9b8f8359ec7c8b240952ad06d33a6ebe6f)
(br 99
(k 6 10 0x14227caf0c2ad46952a311a4ad4a0f67f588389ed2b57952930b53f89b95a38d7d5e032a6453b1a6e4448d38abd26294afaaf291529307b5a8792845b14d5a55c53549d53e9b)
(k 7 11 0x3fabc378136be6f36911143694f89913250a7d6a252791323c92a0f699409fc50932b557a6c23446a847c952712bd262847d234a9518518af9dd6b1f23caf14257a4c27b054a63e0cf5716a7baf9bc1b48d3885b164a10da71498849326d58a7d36c1)))
(br 73
(k 7 11 0x7f27c52abc83952264a53e50757b1c4fd1e57d5ebb0c728c5195c4dcfd1e4d49b0c28d28452a3a714f8388833eb1d5ec124e9a8b4a8cb150c50ca350933354b81b49d9aca60e2642546d4da6b29528949f4368ab2714215cfa9b135949c58207d88a6c36850cf4fa4ecd5f2bf)
(k 7 10 0x7f2224094ab11355886d5a8b516d1e51b045184a54a7f4db1c20f359f8811531129e9fcd51ebb152142af2b42866abf459351fc60a34a951888be494a9415c5bafc1c2be6a4a6225283dc44a558b344a60e7c8b152afc294e258b05369f))))))
(br 86
(br 158
(br 84
(k 6 9 0x27c7da4c1226f5dc8c5d899659111971d5abfc44e52888af9fe57cdf138ea467c857d2244529b69be0ec3)
(k 7 11 0x24c6696a9f07c9bd164fb0c2fd2647de67f8932fccb1127cb0e4e07d9ed031d1872308744c4432e3ef9a89fc918b547e0a31c5922622113afb0c1bd234c8bb20ec77da5652196c72edf28d09741c4a60f113e67624294c1c9706f65986f9798973e5fe52529244619e4f912118ef99ba644c9f661a044ca56469b))
(br 164
(k 7 13 0x9b32c274b1a69238885fa4cc724e4da7e52829f4909118392925aff89a2c9186f51c28de64fb24468de28c1b477afa6d273d89b4fc8e521529f1372388ad4a3a0a8887cc7dfe798234f61d536c709b2a4ea5449b82aee470914d96a2249cc90de7b949f224f2113f48ebe939534ed6b13f23a2ca45ae52245e691cb60ec3)
(br 170
(k 7 11 0x44516ff242f310922cfb5f8f9213295da4c648bf0dac9498c97984ea7d872708b4f8949f2bf2128f929475f6c94991f7f894b243252ecb2430779844ca44ee3a94bed867f2224a447502cb799114a488a5307618793e50947dfe9b0930af9be52c34882450f110c9498c94f8939bcf941d872984864a4c9f3cc57c6f4fd871347c4bbee3aa9)
(k 6 11 0x49de67fc8454c8ca399265926798794d8c92eccb54c749689fa682a6772d8885daa4cb8ebec3fc9f4fcf982854bce3a1ec5da3aa90e219a994aa6e471f1f229b2d7f8f99387fcb44cc6fa6c755313))))
(br 80
(br 158
(k 7 12 0x246fb1236688fbe50765abc2428ea053612e7ca6dfe18c9b4f8959f6971e707132f949afc1ec9b4c85b2469b998a313ec713b4d95311475f6c12423ce521bc9f196871967b0f61f683308c125c8dc8e5210f294498e6a196f39389f3cc44bfc4fc8d3621d52b51f61bc9f12e8393b7cafe4e4685f997074d84392322729476be6f05f7da269f2be7cbfd52c3)
(k 7 11 0x6191a66c445f96a13f07668fb16a9b3364620e9b23587291239491a24661ca53a0b583ca59b350bf459f648cff20e7cafd872d1164fd235a9870520e3cd9a6385292e83a4c3e5fe798f337a6c41d264fa2d7e12b26e3b336087993e4e8659370766ca4389294d889659522a5298fa271d5a894a7422d7e1969154cb49489dc1d1d54c4d8755))
(br 74
(k 7 10 0x83b1cbf136b112266abc6097657935589f43fd7657a2c304bba387cc7dfe79858952c7304afa0abb91c2427e2225ab12ee46fb12e7c82fd26799f44dc75822347fa6d761e7070f32307f66be4498dec1126485e6608933ce0e2569319a9b2ee4699578bb1f66391d60a4c37c8c63bfd533d)
(k 7 10 0x89b0cf33fc6193e7fa744fa0a2349b8889b8eb043fcc34d8ff46861a6d3abb1fe8fa468e88d1867f1bcafa4f239489b88879b2d1106f919e622d87299aad426e66519f60ff48d226f23a91bed76474bb32c4fbed8e3fd6a46d1115f94c4c52c6f5ec4f8fe7f8df5f89c7586a9)))))))
(br 93
(br 104
(br 91
(br 86
(k 6 9 0x1054f494c4c2d60a2450f2d6262cb132530536cfc848a2c851394c1c8e84a52a519e945466424a43d926489371f82c8c4a64a06f48ca62610f94c4c48c7e0a23e89a467af9)
(br 84
(k 7 10 0x25a8ea548ec4c4a91e1b48d2d42565a5d94c1c4691d0de87ca50e44c8728d064792545ca8a7b1d2128eca52ac124220d464948fcb51d051b0a3e8dcf52b2325a94a3a4a51d43c94a3b1f5192d25aa6ca48f8de4b6c247c6f94c762606fa0c741551a2eca67a89)
(k 7 12 0x3691f9e93d23f0546a6c84a1e4191d1417aa128ec7d12a311251ad484816b061e4a4a2923051594260a8b88e9ee52c1159426be879592dbe4adc8e3e1e492a7a8324694c1cc111f9e9faf9579231f291abc928f99ebfc238b691c7d3695)))
(br 127
(br 158
(k 7 12 0x44c745ac6c5988924c44a1e3aa904d256468f89913234a5cf902a9ad3234ace4a12b1d13b210d2599f3254d81550e3caccb0a25535f125468893e50f4e821d2335acc599131d54d441ee26132b3908f98f8892cc978dbf446846a0c8f0d6b3548408872fcd2975a8358be37acc4c8f29712131cf235c8c3cbe55a0de7b0b73f102498f61bd32b3243231fa87be53b19)
(k 7 11 0x8eaa4227398e89790bf4479faab88daa49902cd356a7ea76263f44ed36431923a474fd5f8f513afd9083048933aa4fd89ccc486a649492c151a4951d54a324cc8ccdc17cf94ece5fb1f20a24b054688c9fabf08d92c153224a8d1534ac7552464834dc4d9fa9524a2f66d43e3221c8fa6e997eafd3b51))
(br 145
(k 7 11 0x9a6b0791232d2528fc255b051269507b19e3e31c4aa4b0947a8c4252a0309ee3ead8290f14582c7d475103ca3d1f4993d15115e6e4164a8f618a8d3d1f57c2373d5466e8fc149ec84de9b1864b51d24a96a3b674f4a32be57c852611e6b484dea907ba298e1bc2756a7b3582b55e4ed343dcf6421268f47d4719)
(br 139
(k 7 12 0x7f20a7b2729994950e528704e93948be63e27299416d66f2729b939929250f62fed7398f88ca3abf44e66810a928cfe4784aa3c254fe4711e113a6ab4953f83ca64912755f37090a755e833d89b85d419f68f1464087b2ce6e7d9fd0e0f7454e42665b0509d59c84df47)
(br 97
(k 6 8 0x53d0f11ac10de7e93f4d95f4649b949197ca748c9059fa0e0df197cab40df13448c127a51c6f89a263aa9)
(k 7 11 0x4851921e9fa0f2951c43e522a63a48460a7e8395329ac9370f97ea0e8e5d0fd82a4a27632226894e4a39829fc663a812268289b44d199f88988ca757f298392144c4a913569fc1fe268d1135993d2e912a9147190fd8f88728d138cbe447a3e57884ab43d92e993f88728c9cc4e3214699225fa106c10832f8de8954c74425135686f15a1fd671f468609f2af7ec168e93))))))
(br 122
(br 145
(br 84
(k 7 11 0x2672d25a426db290ea948b784847dff2d0eb1d4cd649691d4b6b2515172663e23d1f94a8c2455e0af172651e255093ecfe4cc488ea3d37899266a39be3a266879bd3ab1037d3d32524ad2762e26d87210651213c8fe2747f9abfd321d49d1e44951e65844a36da2766a6b37894a25873d)
(br 91
(k 6 9 0x11305112a321256c48b2c83309f6274a493a9137ac41f6511a43362e7dca52241494b35126d252282a4a2456ca62e57df60b6488b13fd1c3da8248c7e1295)
(br 140
(k 5 7 0x1331f13230d174cd3b211253e921568a34853a20ccb49566b113a4991a264dacd)
(k 7 12 0x8286f59d242660a669b4949394a4c2185128489e8c6ff0fe7b4ca54499f619b4920a66962591b4de1b5864f4609625906f1f5629ed25212922c4378f29992acc318cd499860f321334de6d04f532ff3190749a56be9b12a1065958494a5532908892529d2c24aa667a244498de8915e36a659a24c6f07d2256645c994a9fc4491f3e85757d174a98d6335))))
(br 127
(br 84
(k 6 9 0x2cc92a3a2372d476b2951124c88961a8c1be4a166a3264609be5a1126f8eac41fa83a788722c6f59c844383ca1d32196993788eb0d133d)
(br 140
(k 5 8 0x1b4a50dac118eb10ad274a59089d0da996688332cc758d1c1b5831f)
(br 76
(k 6 8 0x1212a651c7d3d0da47d2a8d2422764a3368e17c4ec94cd8f8b39ecd48e8b39092133495a3921ad8599131b9e8add6460a542face3efd)
(k 7 11 0x4f42b4f62cd620fd8b8b79ca7426cb79ca55825913a2fc2c8e2147252de7228c51c5e929d6088d8b39289b2de2f49589a492a2e272958f84ac751f45c3189318cfa379875f4d8a51b48bd2457d0592a3a8ba56a27913d7e8536932d19b358b9391fb2d4d6364163e4153d1163f6829ca563a89))))
(br 139
(br 68
(k 7 11 0xa492a8723c27871478953f9860da9d1fa468fe952a50f470ba26e4aa1c879ec8d66cd41064666f518f8832c446e3a7ea5a953f91987a945488ea6b515047dca52a2a42827f28cc2954690f1627f21e3fc1506b712d4d4a926896934710e2276b735669494de0a6f)
(br 82
(k 7 11 0x1290832a265549513c919879298fa8c1363f96e95948b70ba969fe928c89507f4a9232d27552b10fe57943464f24b43dc7cb687848d244d4943b952713789d3f43c9747ea32245534f41c84389361234346cfe136389e499438953044d92a79264c6bf)
(k 7 11 0x334b7091569621347120d32264568b74ab344e9224aac67e7b1322659a4a9625486697e992a43e93a66ac66a0f63cab412a7b48a74254c6b12e84ec84cd09541ac458aa56f0705fa64a99a8ba2c4993d8a90f641a4a9937acc5b9360da9ac6499d253a51c66cd532195522125d15284add2ac1)))
(br 97
(k 6 8 0x13a529e41feb6992242b73d44aa451d12225074793d28c52a0f21af859552879fca44fd0f4693f4d89ba256f05)
(br 91
(k 6 12 0xa52545892ac11f6a91f689107908de3341233f255627b29441830cfebf07928891626694750d2b078493741df7292721b48b94a1225325255095882ca749560887a2c9f8958fc251305)
(k 7 11 0x574a4ccc5fc9490a3241d3f9494fa383ea243eac4a924a9ba666a4b0ad458ad274f21f51260974a78639634f998712a4589fe8e24b5f29292cfc1c4c24cafe52a5099c667e838adc761e2249e9091fa994a9622259b1f0e27ea67210b3a191a90c143f53244a6a414da90952184239e43096c1fa998fa0cfb4ac768e93))))))
(br 140
(br 127
(br 158
(br 68
(k 6 11 0x1ec634189d1fd9632ed69913a9f8b6a0ccb8d91b588996684ea04a989ad44dcd655d5f31e26c309d8c6835ad322751b5aafc2fc6b33532132669fcfd17e66ad4b254d3b53e1e8b)
(k 7 12 0x26c59ac46196a22cc37c88b59aa422c7959879549232ccaa25d233e4b334822c8c89ace3a9909b408975a84dacd6225c40c8c44dfab34c9f44c9029f8b12652e08b438f6379e446936810cb37aa41ac6f1ee4a898239ec6f65a656623a3ea0490a6646186790cb4cb35f2ad))
(br 143
(k 5 7 0x10945c9b9969912d8493228e2ec126a4268a23a9aa65624d59b2309996a6af9)
(br 168
(k 7 12 0x274991824255220c9b4c863a9492840d34fd9ba644db04fa30cc744a8c4089b9667d4c8184da3069e7d29e8ba254a3050f2cc4d8de6d1371c69a8122e95be53abf0895293a0c738be532cd25a4fe3a474cd448598da40c94fab1)
(k 7 11 0x10647566990c241a944fd4d418eaa909ccfe3a96ac45a887334b34c8f930475549652d54a334a6c853a7114a1653a1b451932b329562474fd14644e3b394d5827d0cd0dab19f9f24dd1314b210f2cda6ab44b56215a8b3f45187f22d868bd3422e731d898b31b459a942d47f3d9262373537a2d9a89))))
(br 139
(br 50
(k 7 11 0x137514b4c1247091024d66f751523f47d4c95a25a7e95b6552c8426ca31369a4d4b72965a102a38db4d27e2046da69671d0de5b94752cb5061029196e21d4b5192ac45b8c15188f2c47156843ac48952b344cd6e4fd393f49f87bb1d368f13)
(br 61
(k 7 9 0x1a4408df133349099aa51fa5a99a106af47e429d1134854a44ccd2053a484cd28d320de9923d627d26e418529356251c598f9a89c59a4e52989a249b85529426cdc52c95622647d2964209918e79226a24d1321b4f9a89c59a4dc6f4a626ad)
(br 182
(k 7 10 0x99a04438de8911246843a251ea910223d6e3e4de9d29421c48eea815689bd4491c7d1211f3cab48fa254aa315a2750213a8103098e0e51a254abf13a52837ab4870e28d06f9a8871bdf2a544b344e9074d91e5183785b1bd029b23c408da87568a30452da9416d3720d4a5198c6f0831bd4a36add12b1)
(br 39
(k 7 12 0x2642056e61a74418815fa9428e462c440a74998389921e7ea7461a8d821466305337d1c4d90e1475131a0428e1ec3529f45b8de4394621d3a2fc6f52860bf66e2944e94acd3889d0de2fcc6a5418a30de5ba74a589a244690216f13449f224279204710de895293f11e51c8d1d27e48ea252c9706ad)
(k 6 7 0x19a7ecdc52c4c4c94a295862ccde7d19a335320f27f2fd4a44ccd2fd3a71058cfd23a4a3a544b32964aad)))))
(br 145
(br 102
(k 6 9 0x9d0dea50da579464e94ac106f4d8ad4991eb113d4a56a17c36a3d261b56e26b4f26a71294de89020c8fa79bc65837cf69e7b6383891e7b0ad9b9bcda99)
(br 88
(k 7 10 0x15a4e8fb2515a4ec244793ab51592c93d9aa429911e23df6848a3a0d3215e4a9327a8e9092d51256adc5b90953e9a16e65d7cc6425590fa56d151d3a851eb2594d4a929f214c8a51253e95b6d1471acfb59516526f)
(k 7 9 0xde4eccc2dc6f1ed5b4504c995522646f1327b56b1c4c8b53287f6182b4fe991324ead4f66b14fa6a662d4a7ab45a93a29e4f4c9f67b210ad3049d6185a9824eb0c2347d2b6127faf89e93da693a1fe6e92b0e9e1f5092d52907b9ea663ea3)))
(br 97
(k 7 9 0x21e89887c1e7b3b0895a8895495a871824ce1e9f8e21833d929334fc9f9834789c748387120eadb2852aa56a15a4e97c87a8c2de1e1645494a6fafc4d13291525293a22651a75121e4a38df132955af9)
(br 91
(k 7 11 0x23ab111e23c8b65aa49d9362c672a51521532952ad41955221d4a484cd32d3a5a9c4668669bd4a3351623a89c3c5493a1bd4b477da124f4335139fc7411d36a76265894622d9b295aa24226665a93b838b15299a2a436a94224b236b3652534336123356b3f8e889335f2ad)
(br 73
(k 7 10 0x2529ea0c568ca17f5719b3f94c944b86697e9d294e257d122c4cd2fd5a1170f16266cfccb3310622cb33045688b4b4ca7f0897c8549c5828f19b3f998a320e121623295a7f19a3fcfc38a7244a3df747)
(k 7 10 0xb1274448e2a514b2525241d3f10218b06660eea512e5f8a31a5068127a28d621b4fd5292520d8311a79f44e94a549112950f21ea92055a8b26a2a54a3f50244d252a49ba4b35112a59488122692a95f2991162fe3651e9a2bf3517ea5117118388ec453523a9ad1c9aca67eb5)))))))
(br 86
(br 91
(br 158
(k 7 11 0x2548112b071022db294883ba448191824617ebe7748ca60e59186a68fb9187d98645ca60e7913b50d1148d1f83aa4949054a66e8790f445238392947489a3c1e63b0f7d83bad63e57d1f153294442750254c752337a2491a3e47dfe28e1549d22cafaf9be26668892ae879e4459237db3487a5a4fe4a9186f8fa46daf9)
(br 146
(k 7 12 0x19a6d2469c89fc14cd0f74320a2748b66d7c1bcda1bcf6b1949642053f4a491c7cf64a458c8e0f0911e6192945882cdc5b20a94c3c94d34f64ee4642487945af87b4a8fb36ca60e185512c49ca46105234aca54a792464851383aa437a422460a29b1399905133afc4e52f9)
(br 164
(k 6 10 0x578b6afca42d4fe57c8c91abf2125214d7fccd299b82ae3dd34f9296535f37c4c48e129487f48456e2f139693f0def92125ac8e0b1f)
(k 7 11 0x3e523045cff9686f8ea24f999c4c1be3a82a7e21305919f31f07cb365a21ecd949339088eb35f6484474f9378f984ccc5785a90c658ba5ac26be22c4387845be4489126d0cb44aa4df2989852ca4f92127c89112a8994b344e62e8486f2d44aa96527cc4c204917c86f44c163f55))))
(br 84
(br 158
(k 7 9 0x2beb33e488c1d0f20e22e1e2647c9bc8ebee8e932be0df138ea2283837a1f6d7cb0c1fd864842761e2455e6b37c8c45986409261fcc64383ca3b4d1667ca1cde16b1103ca1d667cc94b496644c74448893e491a3c9a47c7c967251f844a2c9b659bebeff)
(k 7 11 0x9491da3a1c84a3a933fc96a3a849173e5237d817d87233fe4a4247dc7424df291c7eeaa310722f1f09330e0f29a2a3b211454752d245121338bc44b6a9a225618ed1d0e43c4a51d2228ea536da39fc949f26f619114a416e233b29a8ed1d2623f2d4752529222526659bdff13))
(br 77
(k 7 10 0x26e92a943c9165ac4457e4a9326e41cf94a5f613c7dbe488c1ca531949163252cc92be4df1714a839072bf257cb0c8f95e20e7d2652624492a041326d92c14a4c841e4f9206da3e4990f23fa06bf3d6194929eaf86d668408db5182c94a7cf41b5971f37c8c9292590897133233e40df23408b348cf27cdb67a24aa51253ca129714982c8c9ebe63eff)
(br 70
(br 158
(k 6 10 0x4452947c24e2687a221329594cec44b0c3c882984c344932378a49641bc519c8c31be9281256bf2324a23e812567225b130f3252471fa4bfc379123fc499ff1306f7fb2d22f9)
(k 7 9 0x8b9ff25030a56124265a25b1fa4923167173fe4aa313743e761ec8fa52929be2e3e5114b42cdfe7cc942ce225289347c6fa4ca6bf13226212953e63e4a44251294c4c7fa2e28a898496b1fa48f952448a86b6ca440d464b05))
(br 161
(k 7 10 0x33521242af47c898998e91d1f31f849fc4f54189a4a4a4e217e8b226b0a7a99495273b07d92cf232895224a52d86d0794aa248fa921947992a94c650492be49115192a9244a94de3e4479e49926e890f2424b6953d88b08b449660f289529bc4852949532252795288948a1c494de4959a0f27cc7c3795f29909ece317)
(k 6 10 0x4444751fa3a4c3c9f244861849254f532212b11629949893224928f99ea64df230cd0c6bf8387cbeec241e920b1529244396623c953d895529e4918f61bcbf52a664b170f22660a264893e67ac3))))))
(br 146
(br 56
(br 102
(k 6 9 0x16e13663918a50de9d7f8b2a945ba469b0de9d0d3518bd245a92a2053b090a58b8532fdfe07ba8c1caf837a946da8a6e4699)
(k 7 12 0x24c52c5c5b487d44544cb5f49c8cb098e8493691bfcb08c13e5234d95f3ed2383adc5287d4ca9a07fbe4eaa90379067faa49a30a965a30cb716e2dcf7170a525c4192ef94dbfd3b21186275fea1929256ff54887ca5612bf075bc4c4749d9484c94a5aca50e2742ccde9aa64505f2a49432c7359496553ea2a58b8755949d13b3506d4c82a8c236a654a424994ed45febf))
(br 74
(br 91
(k 6 10 0x10509d30ca43c8f948cc31f1f248cc1ae87cb04b182d847c8811647960a6c3358221d057ccf41e499a7e911f71b94894cfebe2273f8b8ada742455f63292a29639ed7e4627eafca67707)
(br 127
(k 7 9 0x2fc3292e5fa8c2c4529e499a88999e9fc425825453d598a89854a27aa8acd328d0874e9622c434a769254d5f848cb458752c47ccf443967514ca6c3c9065893a2cc84b044f6bef9151329369ec8cd65453d48e36a9)
(br 139
(k 6 9 0x5fa944097eb3182195329b1328d0d68da0ea9246235f22c4a98391d3358213683ca42bd0fb399b510c251a524e6a2bf5298c668790cd3cd44fe204790fa66a651a7b)
(k 7 10 0x5741d3f13f0aec141c994d8319a4999aafc4ac9b2fe7e2ba4eca60f5f17e2c4993f92922c2c3355fa6536469528719a27e87ca432a64ae1d4811e4a920e1e5364251d32a647e1523c9514a48146cac2c42bd3699ae8cd40996be234aba6e0a4f47f04a492c13e8b34ca34f723))))
(br 77
(k 7 11 0x82cfd0727a20f3594a1c8391e099bf95eb118294932cd11f36c14df23123a7a7e416bec31829190e294c614628d3a2fd82589a414663919e42c4cd9aa4699a8854d6248c44336c73508fa7e5798d6218d9b2394c5c4e98258a42212a0c15218f89d13a58932b39e8a31e448d461b4f29d17ec10da59a645196636ac6a2ff)
(k 6 7 0xa50af488af49ac466a7a14657d857e99252a89221b449acca5588a50a58bafc8b8b133647074c9fc28d822467facd3244d4a8d))))
(br 74
(br 158
(k 7 11 0x54c3c3e8c14c8a945da4f905d948a988c1c22482b04f98795d8383fa2c195527ea648ebee8e9311a2347f4c8589823c9f447d074d952993ed272311a275fa246591a4793e88daa5161668d2428eaa420b233e63e152b38ed447ccd4335f2fd4cbfc275f24491d608f93044ea24a3a370745883ca491a3b5f11294c3df6b7)
(br 125
(k 5 9 0x12b2272910794adcaf95f5bc8c4d45049144bf45b94a2dd632d3f94f41d1e4b48894b294d57f17)
(k 7 11 0x58c452925282a4c9aa0b2309d9a89d305fa82bfc5f8bf4988915f20e53075b844c45137fa2c9591f5b83e6bf1f7f80eb2d3363e0b73a93a58cb60f5f918918f948d6f1f82c242dc4fd6e7f1fa96bfd123f57e2dc8d3342dc9d16efd44863246b7106fd3b91448cee18d367d10e28cc6bf8f82fd4a5898cb70b70c6a5968a57ed047e866c44c6077969fa8316d6e9125223e5b20d4a3f53a589ee0f17)))
(br 127
(k 6 9 0x4e96a0c69965a344451b269969b2368895b32e3aa90a94587b4ea2225c4c9526f8dbf41971d2645ac16461526f19a997cc7c379022748b5b92d10f1d23b5f54846ed27ca640de8ba49f29d2a5fb13)
(br 91
(k 6 8 0x24683a7e8fa6c3061e2d63ea30f6474de24494a3ab53ecee21e6f45a744a6228da4606fafca6268f887a7f1347e3aa9)
(k 7 10 0xf99ac3d1105490735878b588c1c4451a445fa54c4c9b97e235352a61e3f444d1d7daa68e9316a32c5f5448ecd5322349b2a5261327f16a4ea348fa9e9b1228eaa4df2311346891a224d4d88da3a8727487a8e6a21ef94a42f8de1350f1127eadc7423a87878de1578e9f26fafc4d52c3)))))))))
(br 88
(br 140
(br 101
(br 145
(k 7 13 0x9d19a9f1254f53f3f96a9b13a8f28a9e93ea3065428cd4489d478ad3349991e9fc753d3a88947cc75f0fe31ca32d68f4d13e4ce4a8488f5abcc23c368d62b4ca9f0f26f9986b2b63e2746d1ea66c8432aa68e99032aa450912b59e95a0fe99bd53a265254cd9b29)
(k 7 11 0x23e99cfc9fa67110fb3f86693a7f838a3266cd44ca42765283a7e274cd13a9a95236c753223a8941c7b7dd1c4cd9a3356a0b5a39ec3ed525aa24b38e8cd274599522cd3b333ec2849d83912b594adc4c8895aa8e14263946870a99e8c7a3a6566ff2122056aa3841a672951e0e27566f3))
(br 65
(br 127
(k 5 10 0x2cc1852e5493a66c946399a992d4599173ce471f18f47)
(br 61
(k 6 9 0x2dd3b3cc919e66b1f64c9e69323615e633584f98e36c94fb49ca42125ab353e27ca32bd6f471464d923639092d56f1f)
(br 171
(k 7 11 0x4742d5362d637292363ed27470a3bee3a4948dad652b711e358bf99a8e334c12fd2618266ccc8e99a990b36698e7d182b54f8cd30452982fb27e60ad56f3b09d3353e4c8b53ec8ea647dd368e8f94d27492a8ecd94c8ca3a3e3053e4f43067aa69f57ef3)
(br 182
(k 7 11 0x8fc747dca48d9f649d1c2d51f1f7478e85ac6c1b68efb94adc4985bbee8e2d45ac6ca3a7efb94c8c838c72d47d96a2ccfa9fa78fb27eb594828d0723d3f4f0bf4b9033f99866adca79f45b90eb50c14f87f5bbee8f3b1074d93b3ed8e0da9b1473fbed6f1716a2bc52ad4fa23c51cfb3b639092d44d9f582f3)
(k 6 9 0x8e8fb94a8e4f4f520e7d9da7c4f5295345aa12cd4fc8c608c77d8814dc5c123a7cf494a8f4d3ebcc45cf322e5a8fb3b1514f53efb6382a54b2d22e5a9f71d5b89b2dd3b48c498fb5bd1d9a65)))))
(br 137
(k 7 10 0x12909f2dcf74716e3ee8e4b666a51173fcfa43c66a7cff44b041833b3d932305f60899fa0e60cee663ecff14a608a94c89d305f71da385287d60cac7b3ee529323a9984f8de4cc768e0bf4996e16d3f339d8bf17ea3a4c3fa7c274fe49a66b79493b265fe1ac3fcd73b1826687f949ee2eb3)
(br 146
(br 153
(k 7 11 0x3ec60a6c9f982529464fc35afd664fcc128c66982b34f9073053f2fd273b0b33ec9b408599e49d56adc4f86b18e4fa94654986f1329f5982051e4fb041e53e1fcdacd4dc8c4b94a9184dc1c4da957ef3)
(k 7 11 0x2464b982a316a27d23668cd1f5824fc79c1cc1b78fe9b0b6518fe4ecff0513fc8c63bccf219aff48e7eb30b38e899918b325cc19d8977982ab1ccd3293b25dfe0b327d9a639833b16663a64f33da4c21d6645c5aa7cb74d843acc444a5438fa9b1324786d4d9ecae03ecee6e9f1663dc5c52bcc5793e47c8cd62949726c4da7e8d93ab318e284ad1659a7b3f8cd1e64fe472b0b31b49f6698e5b9ed2729))
(br 155
(k 7 11 0x4f53e1f53b47b1c958f384a4c4a69a11ecd9193316e0f74d9dc5cb55286321266a244f4c67d60a8c9699a16f2d334ca1025b1ed5a534fa22e9d33431cb796a7a14a8724d9a651023d9334392645d093fab42850e49891b34fe7d1dacc3f9465356a3350919aa9947178f8a31fcb59e896c5ca28c19ec8e669b)
(k 7 10 0x1092d51ec722e7995e3cc4ec8e3e7f96ea32563ce122dcbf7da4c518f38f8a314666c7e2e1473d7d923848438fb3b0df2317e6099b173ce663345bd349accd1f4f56a9b09b8b9f6a383353717999230cd598cd3dc5c51bec3dad5421664d947170f3a6a67095687b13f47d366d2468b9feb30635191f11e37ccd36c114a5191e49b1cfa3b))))))
(br 122
(br 91
(k 7 11 0xc127456e529189d2bc94a463e9b04aca55ecb10649cde348c12bc9118259a8d924f437a755228c9fa36cd1664a9072ccb29d13aa994c942a4a4a529d2d89d3d8609663dc7d4656c6093a57883ca489489471f4dc5c3da36224a91071ecb34ea56522cc40a6c66a0c3d89d59a5441a263f090892a5829182a63a5b23a7fa381644f4ea44968cb4e9fc4fa8e52fb)
(br 84
(k 7 11 0x43c8b96e4a9d09b3793e8b9fe45c8bbfd472d136255328ba4a1268f1bc9f7dc744a8a32684d917599bc5193efb8eb2406b519f717968928ff45d666f09730506fb8eb1c4ea3a0ea9d13daf88f2bc9a6f91859a65fecb)
(br 77
(br 139
(k 6 9 0x1669d20e2cd46c911d99b0457840abc793790927e6e2666f48c2cc8994b269203fab66f3dcd451a93230a364c7e4acd)
(k 7 12 0x64c1c1099b9ec999070794b34c1094b24fe9f8a51f6973057e305260f3253053f3b05727d5f3e95f378cd7d8a3304cd4c8af2120faaf2764acb0de0919ac953ecd94832ebe6f21260a7e661d41f55e51c942664ac1252206121648192b363f23292295922cc8ea5c99b04de2cccb28c28e4ac13e899b0532ff))
(br 63
(k 7 11 0x1ecfb28c274f63fd238d8a119a592742d9f676b313b638c9518ad1f449b3494a741e55a2c9233ed25663b1f6528f627445d3b94b1d669528e919fe8b844c7cff45ea224e9622e83cb44ca749693b4323a8bd46768d88bb1df6830cd448cd564c98391da38892cdfe2644cc994259a9f11e3193227484a4acd94cd646cb)
(k 7 10 0x12305b43d3a7b27c3d9296393b9289da46b31259db1c9a9315e1ec4ca662d9f7470ea4cd9b234fb2c2962e4dc4fd26464943263a25e533b266426b628df7234981473d3353f2365831c5fa5cc19d8c10cd35abe469322e648896688b9f582a320e3351228caf91b2e6a63)))))
(br 146
(br 91
(k 7 10 0x96c1ca523a36b048393d8daa42d9f63d83dc8d0765848e526f4d86959a744a60e485362cd464f441cb3295a93912b290863da53070d29c87b1fe52b34ea844ecb64d99624e4626e0e19248e131f12b293d91d524794a499a5309598599bc4eca44cc5b408db0913ac913a4f836d6c4fe7623c6f91ccc91c7d361fe91d2529659e59aad)
(br 77
(br 80
(k 5 8 0x7f9e6971174a53ab31e6918f6cb15f9182af1fafc8cf24c923246594d652cd)
(br 86
(k 7 10 0xff147230795994a242792552e41c7b25c6f4eb24294fe1bcda1ed07294f227e7f22252992870f29f9d82c8da6f27c7f14b1f8b8932948f8fec97991f23c1b5267f1323c87d264fe9f2121665227b5fa49be46cd)
(br 74
(k 6 9 0x9fa5284a747f8a927646cb045cdf2d54891ccc1bd6d8391f91ca43d8933feae99cfd3ac90fb1bc7f9f4b606737c8c33bfe663fc7fa468ba0b1f4a4dac1)
(br 148
(k 6 9 0xb3246324b3a18c90f7232cc9fafd248ba46598af2d4914fcd448e3e48cde48d9a4d57e6d0da599113242ac8ebe15f11166c920a16a579467baec8eda0af3dad4cb236adb366a59)
(k 7 11 0x19a5a9ec79a47072921e59ab30b591b0452860a7e8727e7614d2669e306be6f099424c966a7e4613f23325e62ccc9102c17fccc4e5490ce31907306a6c98b893294af8b3a0b25e6192a514a3cb05fe1826d13265ce4aec244159b491412c8af409179ab26471f)))))
(br 84
(k 5 7 0x12ec718e931e645cde7f8fe1b50eb31667f9e6cb)
(br 63
(k 7 10 0x284951074f89713e369435179a0c1b456a944e95a979d8bf335f62b4953da4c2b4a19194a64a8c5095a51849bcd3a284a50d63dd45096387fa749f24c4f85b4e85b49ab4275293da859ab30a13d9298389f0a8abe799eacdfe15a7b0a140993070a16687d4eacde65244e9b40f26d5253ead102a12524e95e9512a31a524ccd646cb)
(k 7 11 0x6d16a2e87b66a841b44f863954b52455f23658af276c14985a8af4259b232948bb05467d1468d8f641c829ed9613a2fd822bd499ea4e768b87b24d330f65994a1664716d26cd23ec90af27cb3408af64b2de727)))))
(br 158
(br 68
(k 7 12 0x2a50b1d16e0b783a472d65a4426ccb888a91e4c18eccc8ea52cd18e51936334c728c6099a9b268a349e261354f98c518aed453e7f26d967d14615423b352ab2d8e154954d4919469b6091d24f2905594cd59a990c1519362dc4d96f3f16f1b65ad424e9aa7c60a4c32e4f23146b79489f2bf232dc2560e2de4660cee2224cb713ea7a1e83153132542a53e2d4a95bb2e3afb)
(br 74
(k 6 8 0x26646cb3047d8b3166c72c9327f20e4b90713b236584960a6c579822cc8eb066648cc17dadc30526919fe304b7166ff0b34c893d06532337832cdf2320e60addf6a9)
(k 7 11 0x9f1fc7da6c579362423fabd3ecb12991a262529d7dadc8989f26cc72dd060c64cc8cf30fb4fca597071f64d8fb63a5c3f8659fc9b3c889cee6626d32b30b38987b13e4eacd961463da7cbf0f33db1c4cacc0f74748d3ecb938f306fa4c8c3ce0e4a46f26646cb4d8cb2cc32e0e1e48ea7567333ed6ead)))
(br 164
(br 86
(k 7 11 0xff49c8fa6ca38914163eb71472dd23949073fc83c8e5b3322294826723b6a8693ca69a47c8fa6e0a7d01cc5b5b8fecd0953fb1d6651837b341359b1f4dc5c9192396923a68b31fc8dade8e137171365bc8c48d365bc163f09)
(k 7 12 0x4b465936cd2745198e1ec1fd6eb34e83facc7b0de4d63e9b66c5c197274d49b66ad49a818c7f63c5e5afb0cb88923574659565212393ccc48d363ee4f29a68b326e0a33422ecd2d513299a9f4948c19aa0a1f49b2deba45c2462e41df72911f4d96f054e82be82c8cff8fa8e20b1f5bc244ce0e829fe32d2b41e4626e2e6f05bc1cbf948c78bbee5a95))
(k 6 8 0x4cc9b25a8ebec448f6599470f717939335bc4c9087b2ce26192b32dc9b4a9051465b8379fcb759c74829321326d28d365bc8d971f))))))
(br 78
(br 143
(br 101
(br 91
(k 5 8 0x1ed5a4a43cacc668f32315259a84a72525282830a54cd4164709246398f68290e44c87414dab5)
(k 7 9 0x1f4952cc415921fc334fe99a3ab44d89b5a88ca644f6a3055789eca499415664f43ec951912251abc4c9528cab53f2307f26ca32d6461ec3d9fc7e91b0509e51a6566ff0fa48c5b4f86d12b3d193214b883a0c7ea5c4a923235789287ea267a8ca5c8c9b56a1fb3d0fe54c943f91a224f6b51055a89790a6566f3))
(br 77
(br 104
(k 6 9 0x294a317e909bc2d6fa529ec21d422fcea16a59c84a9afe4a3f5257cbfc598c14a8b59e91724a5151c8c2b252c8492a6ea35993d28d820eb3d4956a4b4949fb1d1597ea7b37254949927cc957ef3)
(br 90
(k 5 8 0x3247b0da284b31b4f6ff07b5193d82c8cf30f6918dab7)
(br 62
(k 6 9 0x9324616de649acc9092156b241faf94a90e24d9a1ec9a9e67fa1d46c11072594612d5328dfe4643e52b3d0da5994a246526484b2a69edeca37cc95e6bf)
(k 7 11 0x15319a28d055bc8cff19a5f96e0f940afcb750840adc7cb255a2fc9baddeb170cd91850afc91b25e62fcc117eb37f8908b651a04908ff8297e6d5bc94908abca5170929fcf244bcd66242839f2ad648b329429507a9c5c3e6321c4a19284a912b33e67af35f90910591c9445cf3aa88152ccc929b479a2efd6090515f170af408bf36d4c92a7a828aba049166c8c82a2e3e6a6919232d8fd2469157a556e6f))))
(br 89
(br 61
(k 7 11 0x2ae5b43c1c64a50a32b528c3796a2d4997f8953d62efd11789a421471727af33f844cfe45d2351cb4af87f8b8506beff89c947995f94cf51a4de3226e9ebfc96a729bc5dfad10ad9288992a51c944a94709948f51eb250f5224fe51c260a234449ea4abf43892a7a8f5adc8444a8e2eb7)
(k 7 13 0x48cf322e3364623526345e7410d179bfc3e63216d2616c9f12e2e1a28d46437aa44f8d1544a9466528b83796a8d8296e4607192c8c7a91dab95784ca484c147a8a11c6db1706f2c8792055a494e24f43c8de4b4ad056f4b05b66a0a1bc37c156e5053d265fe26aa111a7ecf44c96b1925254c94a08fdacb45e71b11a4a8e2498b53442a67b2914699416461fb05265fe2326897c8c9a271255e72b))
(br 81
(k 7 10 0xf929414cd156b24798d152868a351991ad43f5e63d47f5287ebcc4cbfdf2bf03dbe52a1ec1ec9112d496976d8bbe5420f98496a7b44adc1ee2e1a27b27e463fc7fccc7aa644fad4464f53dc5c1ee2e4755979b45fa27a9f284d14682d4f6890f692a2ea12363da556ec1)
(k 6 9 0x4ab043dabc0e32546636bf20a242ad344cd57895608ff0951c656f35f892a84369f2ad060d049ebfcc2950919f25382895849ed6e93)))))
(br 153
(br 91
(br 140
(k 7 14 0x2b47116628cc324a38accb73b166839f223abf3344b51d0e6378d3558ba521a677134496d13c34afccd38a2c899424a466c8cf9498f913b89a245f99a7145bec96a7a1b45fa049a06d3cab4819292133440afce29b066c1c43e2666ace5219b5f4a646cb)
(br 146
(k 7 10 0x305233e44a59645c1c7d916bf0ff45891d7cde9b16641d522fd07949f2a11664589d96cfb2528b8393b252fb2528b5f8256470912a54d7f2912a90be5367116621eb788bc3c1cb39489dacdfe26c59cf46593695192a4a52cd9183ed0f091f64d85b45a45f2ad)
(k 7 11 0x11313b89c745f8cb1bc279228b839237d843be4659367dc8c7dc767a951964a4599366593c918391d7da84908b6c5d239684dc2466a1329aaa7a0cd94a422465a9e837acc9d8de898ea2c4fa1e4fd0f8eb2e263e52319691c75f6ad)))
(br 97
(br 137
(k 7 10 0x125252d113e41d0e43d161bc94a3b0f08945bfcce2b47f91daba24cb3faa424cc91bd5a1167f688d14f4afc95f28bc9c9c9527c84988d3facc45afda2fd10252907496521555661ec14fe3a23d254f5f319)
(br 146
(k 7 13 0x529f23fd7c3fc8d0f11d0cb3f91e1fd364654723a78658a928cd72387d2c1667f26cff133239ca921acb59e4144f3230d6ff549f209d9e5661026b60c74f90b2d3e76afc8e333d08b1ae521ae3a0839aea6719a9093264e41c4fa56a52ce320e28134440a123c9931d26a64ca484bfd36bf05694f4d9e48f295f21e6a94d5ff21)
(br 140
(k 6 11 0xf90d6344814dafc48da220e873ceb220e8b4ad7e4ecf39e92326a23aa568883bcd02bf38db420f3b9e9464f435c8e9e4f67e2d7070a326d4b175fd2491929b6a5a9ecdc839664844ccf646cb)
(k 7 10 0x94c3c49de67c8fd7fc84388bf24ead3453d1a24da8eb6224a92b53d65c7426b1706d38a9268ca57e2b45fb4493d24cb9084d997239ec1c4f4a39187ea8c4d60ebf8b8958e36d0a99e8675f87f51d6e3a1fefd4dc4eeae2fe0e136a551d6e42474598b6a7a7954c8d96f5))))
(br 95
(br 121
(k 6 7 0x11d7ecac16c9338c942d92b6093556441cec1feda6b83c640e2a58c93d1932512552c65024a88124c8c88192a95a29b)
(k 7 11 0x4744963a28d298ca0e8b20efb11926b07458abc9492c1d3644d194941c66a4dc1c8cc752649492c9c16e7e05296d5938cd60f194fcec4f94641c206329f04f246d64788cd4e0e6f45841ea66f4dc5c309262124cc95434589f2cc9315b7a9ac8ea26265ea8b7e859a3a8bbd4a4890a94b33c99284c9536ff))
(br 89
(k 7 12 0xb5b344a85b2be9b66c8c464de19aa5ca4fe089a0e5d1e5a27f20f0f9d9254653f20f0f91a4c2325b226264a8f5518464f5468fe6b059409073c88c9846f4496d9a1ea8cca43367e1f4f23d519496524cc8d969f1ea89921127136884ee7a7f1ea92a359aff)
(br 96
(k 6 9 0x8b4949e99af511345a249512545d0e3348cbcc4a99b17378565ea92a55fe9b02868e46a4d1e21e1e23492a6dfe1fa830832ae5b8c88ec6626892553ea3)
(k 7 11 0x11319a2a6269328c4fd0e48d2624b217f92124af941cde9b0a691983d1cc913d9fc74232549e493ca4d6494475199e9d4cd3fc8d3e25c8723223a5b46502466469f79b2c2b4529fe2250ed14d8f33fc1fc9b0be92a32f368a9417da24fc8d4624224b3f41d1943bcd96b5))))))
(br 73
(br 104
(k 6 10 0x146c11192a50e1fe261535f90946c322630c2ed1d5f3f85d0ba7f90acc4ecc990946af093c849138957485360e2970da3896651b0cfebf)
(br 140
(k 6 11 0x256bf0c12dc0e29f2d8711acad36afeae51a1f251465b8ad4ad7efb17e16689d5cfe1ac87256bf7e89f518a1256a593b52e26b32a61ec3)
(br 122
(k 5 7 0x27e4ee0ebf1079288397e918485fc1df6b71fa519370fd95c1e42c3)
(br 146
(k 7 10 0x2fd411ec9dc1c5784fe6b075f93f17e9fc1d6e910bf84a8c4d9521bc9f28d82254cd5992b41c44d52ad15236a6d860b6ad11356b0d6e4ec619359d9c49b2dd7f5719a336da1c48d4d452e26a9618ad41d1356c8ea274b0c1a5bed6f0f)
(k 7 10 0x22cfb16e549833d1665f8a312341cfe87adc8792ebf7d883afc9097e41d2b2273d87acc9082fcf51387aa586a113630d5216e93c845496f3d0fe5bafe0e1c41bed65ad872709f61aa464942b78991317e9128c6189120f3d5bc3df6ad)))))
(br 91
(br 63
(br 97
(k 6 8 0x5fc640d25924e22ebe6f8996d1ec598b265d5e328910528d12f50413c92227c6d11d3d49a6f4494b4dc5fd4c8cc9c7cbece21d43edf2599bcb2ad)
(k 7 9 0x9194df6892545aa8492a76494f6284712332317e91c6c28489a495a7b37acc48df648cb31223cab4a1928712256acb0a92452a0b2a906f2ca455a1257c921254bf83a44e21a4c90d2b504f174e23ed05269bc9e9411ea89c5e9244c5fc6c557d945128b))
(br 163
(k 7 11 0x83a2c51bec30cb5839f6aaa84246428299a29a93d7c6f8984588b369f74d2cc5aa4307aaab44581bd16895a848ab4896184ab2c4a8b544a2ca37dcf432dfa51844a1ca35ac64908876184a912fd27e91458c33ed96f5)
(br 173
(k 7 11 0x3797e83a2c7ebec30e0e28df618707aaa8422d7e24e919099a30c48a1e8b8990f245f6ad083a441bd22ad06f87a2516146a106f45a256a244a113e5a946896187b048afd124aa2c4492aa311651c3df73d27eab848c141c516bf5a946166a10f645996951661e4953dab61f25123379869083d916952fdfa2cc895184a9bc51bec5fa2d22f5)
(k 7 12 0x24a7d96a9b12a569ea9285fd4e0e20ef59084a86f44cf51929725878912245f9c56a8b20e9ba92284899e8897a8794f5050915694222ce2bf92b0c9ba7e27c953d986cb112508fb4a9372975f618a332c2452a8b232509121f73d4a9eed63048ccfe7641d491134492b3d07928d871912a458954d84dafd6a51841d2acb87c949ba464ee0e3f67ef513d2564e9b8a322c9587bef0657))))
(br 97
(br 63
(k 7 11 0x166548df130da9e8b516c1d4f927b6b939be26ad0a3648a352947127599bcaf86f93a9626d10c94d97e26a52afce21664f953230f6c95681c57e89a95a3251f2564aba97474fc44e8ef92588ea247b14789acc2af13a3be4de1e4a391852d5789a2444d52713454b190a92ce6a224ad11a1eccb9eace8e484a316668afd4a27cb32a646f5)
(br 163
(k 6 9 0x29265a1c41d0e6f1274656a7e946368a368a3c2a4b6518fd2d4a38c8a91c51924251b2d5a3f454c85ea9f)
(br 53
(k 7 9 0x8943aa4b31123895a8b056c9cde294da68a3c9dabe56d4b8b9199b8ad3d519ab8a32b45a9471993a7c3d5fa3d468934649a3254d86f08b4ee0e495673513ea538afc5489a9c64a2a55a294ab8a92cec7358c93d14a91c95a30f)
(k 7 11 0x549bc4fa428989b5fa942a55a4db2449444aa50e284f50d3250de715fcd422c79378fd28c569b4d14788b1cc4495a3896ca34f8a51166f12b4956aab88b48cd422cde22deafd1921ea92cd4d224a6899d4a37a6d7f5b0879f827ad51e1f4890e62d9c53e344872326891221d428b2a61e11efd1a24d4a536a6d7e3f45fa6d4657))))
(br 79
(k 7 9 0x1825f838c656a8316a232715f893b255a8b0ad648528b5c65f2fd5f84762e7dc649560a8c1f49522e897e85b232929ace20fa7f2121847d5187d3fa259a2d52522e9ea249560acc147097a89128e4a42451a643fc956627e7f1164c8a37dd1c92a42518cd494ff231253fb255acb)
(br 121
(k 7 11 0x68946b532ca38ba379471746f344f63454ab30918a551b456a8f0d15a8b56587ecf52559cfc2d493997218385092acb9e8a30cd839fe4a8cabc2d56634435acd4a7e8a193b9ac949ba2f193f836a2f191932519252b4536bf)
(br 67
(k 6 8 0x7f68ad487b0427ed1609070da68cfd6a3044494268ad62e9b32c7e85653583cecfe14a7f14a27ed15aced36bf)
(k 7 10 0x1828394a8b2bc2fcb5528c116a60c942452b0764a6c1fed652d47c188d29682b3068ad536484b524224a6b5ad7c7f24a1ae570f59c8c6598209e369a29b28d6a20a90b2c28d36d15785b19c5acfc136d15aabc56e4b0f24a8496a7f59851b0468abc8987f4841434b3fc4da2037a5512509fd0f66ace2e7b)))))))))
(br 73
(br 143
(br 77
(br 104
(k 6 9 0x909fe91acc59a46c709eaccc724646af043c748ebf5fe24a9e9e48ea564624aab8d723948bf1673d798564b67fa46b32bc9e8da7eade0ac1)
(br 132
(k 5 7 0x20ac9334c11ea3052a31cc18295766c8c2a58e60bfc5692a12536c15823e43692546c8d9ab7)
(k 7 10 0x1e6cd13d79b04578a5224225e6b3668f525583410f3598a52cd8e3cd5e3cd827d1215682b64282b255e252a53fc2a67a82c8d8e1e69194ac90955994a2cd4248ca59a0fa63ca50560c942b646578b324a2ce7a15f254ac8d8e3d4a10fa36c949e84d1646d3fe4a956088ca7a92b1c92abd7e2b4af15a57c8d9a99)))
(br 149
(br 74
(k 6 9 0x2fc28c7ebcd7e59b3423566c70c73ce4e3e4994a5fa28d33424d146b04608599ea8d848a3bf5323f52368abc6088eb04ad4f53231e1227b293fcf31469ec8da2a9)
(k 7 11 0x13d2847d518a182b040da8951942578a15995acd1fa548a9568a331c51a0ac1335ea1668d16657bf49082fa2546a968d6c6097e8c8af7a8cd568b32bcbf689c44f5822ccad2bc9e9fac13ea1220a8d20a1fabf305e62a4ad91a8c2cd1a7e92354cf5a349))
(br 61
(br 96
(k 7 10 0xa108d82c94891322de0af515e08917e5aa346929147055b879a0b2d7eb448c8b32567a31c8c8892556ea368884a327aa8c4f92a68cf4ea12afd4c8af2cc284a32bda2b782dac4f435c9451b451a15e47546d126632345fa1470905b20afd50836ca54657b456f4b)
(k 6 9 0x15168a12a3568469f482bd4898559087182ab4389fad157b244aa0a254794c8d10fa9957b1c2b6123e56b56c4a4b5a475112a44cb6b7052bda2b7))
(br 53
(k 7 11 0x51b046098eb315a2bd32264ff60c6451cff60bf49198e3e44f533235992927a68a524f533231ea68bfd82a91821530944a0e1fec10a959983610c957983070e2bf9286741c6097e91a8dea33484932a956825d668d09cbcd6657bf47f91d1332d9188eb04b37992d1131d94aa5a35b)
(k 6 10 0x152a31a2c72fc11a8cc8d9a424d1548cd82acc20f254f451966d14643467a94aa6462a4a37fb0460859b342b652a923a82a52c19287aa54ad84848d5aa91055088ebfd414ab05a2b7)))))
(br 87
(br 104
(k 6 10 0x49d3f2265fc1c5692a489528c86b93a0f230489768644cfe28e32174b5a0e6b54d1c4a8489955ab7)
(k 7 11 0x16649d4360cf4909fa0c13ed067b070f2378fd4587ea64a90fd4c91643cdec19ecac388fe41d225e59a4256e1c5212a41f4b238d2592ad2271904c9649528e5bc8523a08a32fccd1525b99b2384bd45f8bf488b73054610595c8d3b638b3254a30953c932c7668bf3341e59a264715fd145fa467e18f2316f3d44c46676bf838599ec4a8b29a9532b2de1f25))
(br 95
(br 96
(k 6 10 0x224951f6a10d11f58e254465467d0fb259a89528436a6a63919345254ba94e231c7d92541d8e6d4dcec0db3334632f31f6458a3688fb1d5421a27da8c84a2d2ab7)
(br 102
(k 6 9 0x8b26c7ca7e3e47f1f2c73c889a32893e4b345cec0fe2cc6d4dcfe4af310922d2a22d1212244a2d5ab7)
(k 7 12 0x9acec8cbcc27c3c9b4e227e324edea464433cda2a51f62767d94eee12d388bb070ca532466a1fc5b1fb2b79a848c8868491979ab44acda3cd2a2569dc1d0525a95a5d420da48cb4a4a324edea5351d5764a7952b1c9a9fa3ed6e43d094645bc4e9a26463a852d4252e1948c9f496916a120a952b46895b097c87f0fe3d5fa1f4898c9e54aa3)))
(br 91
(k 7 10 0x87a247a9a2950f630c44bee1ea115a3d6122b4b3619a24fc9685b9fb4456966c39d8b311344a7c2b56644c3d1628c8f27b2323256a7af90ba4f8954f4ad3fc1c4f5130f7daa444d0546a320a97dcf512235a20ab2511e8793ec313e2a61e51becd1508fb3444f5f6929a31d4252ac10917a889a2d124248b4a845a455acd)
(br 96
(br 79
(k 6 11 0xc32d91663c4c82a27252265199a154cd9ea248ea7a7ea0a20f3318757186c78999aa11492da8e99a83937254f4b63987ebed4695)
(k 7 11 0x12a68c8c1fa9595b1cc32960baa12267a51d2aa920e4f4d1475072da66c668e46463cf44ac94cd91acc465673f13948cda4e52363868a8e91b1d522341f68c9a2899bcec3ee9231c952a67a6887d3ecd18cd1c9ea4a689255fe332351a3c4d45b646a9928fd24b3525430d42448fd4aacc508c344aa67a1528930e330f))
(br 89
(k 7 13 0x713e89f7ea844acde21e7ed11a2468714855ac908d929237a96548d5a3d43f67a9086789919495133fd7c9e90f3f256a590789c3d8628a8b4fc439472e9fda2a90d612b51494f614268934acada7120b25152959584f4f5a09a33b1524a9429b0d1529254252a7b3f92b0950f6549e64b230a99e9078ccee1ec715a294953c88b27d0f4489f43c929fc3fa2d42cd)
(k 7 12 0x44d3ea9136cd1097d85b66e93a2c36c253e87a8c3d4d6256824745d1b412b23958d66f92883a5532254f58486b1fc3586da3a3da2c711943c7ac848cc4d8e1121e53f190653fb454643c68a342c9927f5689e95789a2490c8c284892b67a1168989c1c295234d923569fc2250f3f05f9e8ad909092bf078989ec4c45a12ad51a7c4b8a32f889cf5121bcb6a1ca31131356c3d52c3)))))))
(br 101
(k 7 15 0xfa4f5325186f66827d9b2911b0518e51a32999184ca8ca9335fe335e6b3037a1d9a548a94145060af34b884bfd4628b47474f93cca8a332307c9fe8284c14a39fe91b1c2527c9e4fa3fc8cc8e12a30a113d1b461a89bca0a125b3fb349e891a8e12a94fab4142b3414cd7991b20a66c25feb511d23b3da0841a561213ead1224a4fe95073af90f3307f4ac259a21ccd4156ab7)
(br 77
(br 91
(k 6 9 0x19dfb170db0911d998da7eb44122951ce8219e2e1b47aa5612cd17e66ad41ea958496a1b43c91dad909a4934414513d87931a55a2a3)
(br 90
(k 5 8 0x48c9ebfc48e0a48e7a751233fe7a4d4ff7ea3a344ff82a848ca92919e6cd)
(k 7 11 0x424d11233cca9064935e613646a3688ff07b51a7b23638259bc19c8ba52829e4df230fa2827937bcd9ab318e15366c1c4d4a5326b6a38b850b4496a7ac714a4ca8dfe344a4a7acd14a4c8a568a8de6bf1fe141525e63d8aea391882bfc9ebcc82a7b2327aa90c979882934957f87d2648eb4646a3a8851a0b2312d4749a82bfd421fa51c5c4a4df2327a0df35a4bcd9ac1)))
(br 81
(br 141
(k 5 9 0x26509193051a24260ab7182232c14c96d1497ea6acd2956a3f5a2f3066bcc7b5992d4d582ff)
(br 61
(k 7 10 0x233171f3093244699225a8d3f5a2b32d47ea3a3389552cf92927ad6e5a5a91d1e47e83ca563b51246a58f50ff4723a489eb05adcb5a284adc424ba3e868a0b09468f54745251b092d4968958eb456e3fc96c5d05095a8c75352924aca5fac1)
(k 7 9 0x22e84a7cff153230c125866b043ea5a84be460c8d3e2d4bf1a2f307d0c32d19a5fc255a324c1335ea9fad9ac84982424c19193d4142a613490a98487aa3532957f8d115ac9232255fabf2d413e46db4d12f8cd4ab05e72b)))
(k 7 12 0x5aafc254a99188d464fd117424fecd4f8f912d83c5c6088ca949f669532313e7f87ec1456b35e75b3584a8e25493f231fa414e2097434abfc4392e414cd3892af3958c10b682b34b7226668fd9e9325047e96b3d82bfc9a9fa344fd2d60a1fac1106b59e8b566bce36284468ff7e8b723a94a6afd5093e22efd4ab044ab1cf6b3))))))))))))
(br 121
(br 99
(br 98
(br 101
(br 132
(k 6 9 0x24e91a4ab11224543bc8d621134f87749aa49789327e46b136d749b95e5583c92a36c94899ee75548269e45264675224919266d58cb42465b4491621d22ad)
(br 138
(k 7 9 0x1bc8d3dc235eeaf2923d8de43ab41bd3e09343cfcf755a245794e2348b8288b2bcba22c9aa9cab7b8449f2ad43a842e891568166daaeca42dd24fa2a29fa7c559069336ac448825c4cf7378932c54e25a2aa7df6a9)
(br 140
(k 5 8 0x2b4b11fea9a2c9427cab83ccc235562467f9553efb1f248c2368af989962a7)
(k 7 12 0x1b562578f3250af1b696a7063153294f81bd532d0de795583e4fa7f5785795a48942255632915656942f913e4bd4b1bd26a992c1c7c8f956889246839f2af0fa3dd12ab2a427d5e45ab6821526d0a17ccf41226f2055e1e55654c1c48e929495227c438fe40cfdf2ad9289fa5a5495a9f2adf64f4ad15e96c8c23420a867a7bbe54f13))))
(br 87
(br 69
(k 7 11 0x25b274ac405493e5464a5093e65e0ee3d964692925d95c543e54628e56454a797c644ad25404f22952a2028cdcc2dcad47170712e8933c895ca52a27695c95ef070818a87b9bc932328183853c65070a78ca0ea1102ad7c82b93ea39741c51a254b69327a81609293e47d1a46f204ae8fe1be8e7b9e54b13)
(k 7 11 0x182528a74249620aa720f250e2235830949cac4a90946852ac4fa2132345d0641cf90a98a8a595c9420a7560c25265b12b538793e64a494a48f992c8c53a4b2b8a858a9d258c8f70ad234b611af72fce32b848499ee7d1630913b5f8f9a5c960e2c45193948afc80840c95f34b8b9ec5491545d421c52641c50c5d0a24b1345c91c241be5b074a850883be4e261468f9126a512a49ac4faab))
(br 73
(br 132
(k 6 10 0xb11255fa8c454f9305462c43fe56a9156495636912b5492b589dc95a5e9ba8cdb5d1fe1a2959b54e1c48955a34368a346848a9cab0daa90ab16c832fcdab1928a7256a92acea2ad172d)
(br 137
(k 7 12 0x2a46089fced62559f47c82d9564197eb11fe83a56a9368790fb3f4b54b2508955a2c22d3e22cab1832b97896cadfea703ca85f229c9f91aab25a9faa4da25aa927a4fdfa96aad121f47113f368e3251169fd352d528a70d6a31fc2348252a7c262fd509312d91aff03fd2c961a67a5287d51afd82d1)
(k 7 9 0x3e436ac460a9c4b54e1b53f55b443e90506996a54969e5a2163293e41de5aa992c1c99880ac458946c13e916293014f4519295260b2b5392920ea927a5fbe64b15096bfe5641d019988114b36aa4409547d1523ca964a41c6092f7cbf49d8c1a5bfda319)))
(br 80
(k 7 10 0x13b3ec3fe2e68925346761a28910ec19588a982ff7da8c234815382abe437ab240c1c2f85d4f8f943903155684a90e29e5f170f243c647bc5456a8e454fe539254b5ef1352a2c4fe264fe463ed172463f68e7bc4d1223493a671945c4fc72539ef137c8854ac7d8956889537d5e0e214439f242912550871165d379a62a22a6f25a7e9e54aab)
(br 150
(br 85
(k 6 9 0x8d22c388be890a941e5e2557e4b17e4fe128c8898a8891a29583cd4344a7978be2548914e854fc8c159839e52a20e955485b1a483d45126f11341cf23451a1eea9438794585f44d12a5)
(k 7 14 0x448f26f45c7b85badc24d147ab47b8fb45d7ea50fe42a7c42a9c7d83590afb5488c9f68553a0c2254a3fcd217e7ba662fe2b2b08d2d89f17e7b22d6e122148d1ed4e0f64b2562d85b4f8f723295a214a48d0a9f0899a8912254abf11a52852c669a4ce462444291a6910a43aa489a262aff7da8c2354e12c6f1125b5688920e44cb6790f78aa32899a54a8b))
(br 66
(k 6 9 0x53868a634d80844aaca77ec4c536027ec5c246b1519521f31728efb4cd563f43594658d34c153c64116f751889558f73f5520f72b1eef9102388c122cf7a6d254f15)
(k 7 9 0x20c15f37cae2a52a2c3ee4e2951510f099587d344fb91a8c11245c549fc265611a45d3445c5509938794550512b09212f791aac5887ba455a4188aa95161f43fe8f192a24587d609257bc5546116a52a4346263ed3d3f63222c305fefb8aa8cd33b)))))))
(br 128
(br 101
(k 7 12 0x1b4e2484486471d1f55e0f27d1fe9f9b5669911919b07389277e8336465f0fe3e99b075793d465130fe1fe4b2707f3e99b0759a8446646425194b89ac552141d3d33522464875083ea3a7e93d4748ea5d9a8112f4ba1cab44890cf43f8f721d131d4cad47da6613d49cfe4623c91a7ca724c8494728f3d28ecd4767e7f29266a3a2052109f7dd267a559387d96a26cf440c74a49b632b1)
(br 87
(k 7 11 0x1d4b10a0a55667f24ca1a6a2c4cd0997eafe2e1fc7bcd6462328b8b393c742c64e389f41fe2e0fab12d64ecda59ec8c91d3364e3dc7f83883b362e4bc49cfe2606566c5c22b3d226fd14acdb9c9c499ee1fd9b07b58c141d130c14564e83a327d1133fa331d0933888ba948bc1cfecda5a2c2c4fa18527334e22644cd1cc924dfaab)
(br 80
(k 7 12 0x294b307f59947171196091259ad413f1744b0c3f9fe49d192e8b3669270fe53c5c90c4dfa1f49e974cd22afd24c335153fd66294815a9fca7a484994e9f093294fa7e91345d9a7fb9a2c20e456327d126cd3892f49c51d3544c5dfaab17e3893d3351d938b119a8b3f8348b111260974ab3d26a48cc19e8a32c69a7d4763222a8ec9c49c9fcc68f130a3254bf6082964e94d248117f3544c5dfafb)
(br 73
(k 7 11 0xb11632514d4752552b44609fa232b114e929a2a517eb32324f5195391968b06966b0589667f91817f1d4cd7458d048ea32d127e4fe0e93c96967b0d15294e1a2a4c9c7f3fd668b14ea48a56892319b271fb2f2464264e3f65f49379193f57eab)
(k 7 12 0x319274bdfa8960a8c7eaac2acfa27b277dac43f5f63f6b63ed621fb1349cd630c8b3fa945293e518a728c9ad6cd62428cc1c90a6b2349cf6294b129ca37d88accc9aa0b23156519632722a3ec8b9a8c18c8ab0a529d828b3ed34247513f845ad4ab2cc59b064e1f6b1162c18ccf43f91715659cf64ecd22e1f62ac8b8ba24a7528ab14e671123594e8b5abf69285)))))
(br 123
(br 84
(k 7 12 0x29695997314945252d476562472b12aab0eecb92c24112ab15acb4ec6592f1bd4f2b988558ee95a4ca1196ad92c54215865586f658989d44c94f1d4a92d47542276652bca132c7f8ab9f9dc8a8da52cae4a15ecb568949ad3b09f9b5272513e9fcb5a3131a20de9293b235a29335837a244b4af92a54a1558771bc57c8d37a4c848839285691a7537abd9707)
(br 70
(k 7 12 0x55a562a29f9ed5b2513e5a95a53b44579562bc56d24d19583dab47724c91a56af92c245a95a1094aa4c7b5789f12aaf5581dca145996ad132b51424faaca583dc8c3a9272ba8abe4b07129568a70dea38b591992ad9588932429d1264cae7a294ab29c5384496d86a114a7f897a56af4ed9240ab66207f1ae927cab42bd5a8115a712e2949234edf2a192c545695e2d4a70ff96ab4af45898a527cab59713)
(k 7 10 0x32c2664b0913b50c545788b32d430715e56896ab43dabe4a2bc9695b218383454a9315e1fe6f56a2c22d5acb8983da94a10f61bd16ad8a9311264ad5f2516a579564c6422da9319a6192c1d159a9c4828ad84a2a0ada49f3150ad658ad91c249d996ff92849d7c22c7d508a4a2d5b150f665c8432e7e526462d4af9ac960e0d152a4c5a85b5695e8b27a4485b56b2e267f)))
(br 138
(br 86
(k 7 12 0x2a4b10da549f217f07426924fc45d24a989a244bcbf388549f32dad88b89889b0c89a2c9597e89c2692293091f684c65622767da26c31928b3f9dc7d956458be30cfb22e261f7195893b1193e50e8b3fa847ca4a2d67623292a0449696913d9050bb134587b081325468b53abc3fd0e127909ec8729d220b55994e8d5490922c6f1137cd1c09f3fcfe272322621e7eff4487f05b368fe8924562cb)
(br 80
(br 140
(k 6 11 0x14f3ec9194f9a88b7f95c20ccba7913618872fd137dd1c32df232d0f331825f82e97e552947d92a4c5796a7d845a26ff3ed0e4ecfb5f9fc2e8a4d44af3eac47d840cacfb5187d9f562a7)
(br 164
(k 7 10 0x13549c43875518fb5f8459f67f9e9345fa265884f9fe8b495260f92a8d3279e9744cca77d8e2174a315eb193858c1d1317e22d0efb3f9f47d8fe116930fa7d9167f29e2614e8f2bc44bfd461073fa2cc329e0a8d0bf7d9278991328cbf1478288151a9c53a4e56fd)
(k 6 8 0x20e7d9fc1f7510ba8bb4a2461927538bf29c7f7dbe4538fe1fc9a26a8d949351468d102fd44846a9cfb0fb26a1c29d1e3edfea354cc41668d175524f4a949cbf29c5f9fdf325)))
(br 68
(k 7 12 0x14689aa41accb14689bed531d27665909326da14a6f28c30e771396a347d94ea493f548a928ca760bf42c6922d4b19d85496a60cec84a4d1a16309276425268d16a29ca36089dd25627da68a72d4fb7e8a5a5e89aa4b1051b0cfb26a965a1f684c4c469fab50dab165c64524a727efb5893f22c9a9169fb2d6a205351355052e4f92b7e8a3192a77dd25833d)
(k 7 11 0x1224a4a4c25622bc8d2d43e55e49a94175264bc49c4e5aa938c945386529d4a27c3ea94147093ea4c1f67cc4d0aa7608b330d3b3eccb12d92836b2e12931264accb06b28d272d36857995fa25665d34b346a9d524b457895a665f4f47da574da48b328c57a7c939d9f56319))))
(br 88
(br 140
(k 7 10 0x2b4498ad4b68f2b32c9d9961ac96aaccb9984cd021ecb5a4cec428aaab0a124e4a4c96acb9ec1c9d95a4ae5a16a4b64b3b1325a94ecb9ebfc32d5a8e832d1e3fd1e9a304304ba224aa15479304fb499e8890f6a50552968f4d29a8bc1e5afb)
(k 7 12 0x4b5254249ec1c4fe4a8e907968cb1972552612fb1178e92d4a60e32c65849bfe927d1fea192d4414a9f1fe5215a1fe8f2d8b93d13b4b59325828cb52451e93258481fd9649c940af91b2cab2d4fba4ca4126c992864c969212a929ecab25291b2e433d83c9c22e89a0efb9691d4b64aa9))
(br 83
(k 7 11 0x484fb04aa43318ebfc9787fa8c95a552615a9565c241f6a35095e12b4995ea312b4992b578ad65a561215b23256fd49e0a2bc6883e4decb56d0ca6a5a4b5a2246cb56c9e2612b7e9f6a32964999657a5b138cca449c0d23fd2ea293c8e0a28c6b4bcff0ad304d6fb8c896bfc142b32259632df2292ff7dc649191259982284c12bdf3271fe4ad122bc95bfd66196af7c8af1172f60bf6273d)
(k 7 11 0x894f455afcd1a18d152c60d5e32504d193c4c256fd4a92744d2b50a4a2272768c146688d3352a4ac4c92abf928b312a46aac95aa5a30912b4a89d9973f59846b44939bd56464a125f2515d2e896cbcd6d108daea5a9554846c947d0a9a0860a34a995a555e4f5511334ee4b3507d9dc657f07)))))))
(br 87
(br 124
(br 98
(br 126
(k 5 7 0x7d29c4d9960df2b53c7c6594f1925649cfa4fd274588b4ad4f1313f94a728ca564e62717)
(br 81
(k 7 11 0x8ac7d1312b89a2b2509d95c24495459194b1715a8c89ea9a56d25259593d28f190b6ad89a2c8a91544d164ad4e49c5b64b4b247158ba8424ca53e91345c1f6570912789a328b46b040d3254e9134251722d1a1d4459e55ac9)
(br 63
(k 7 10 0x22e76f714b92c2452d17191ee496124960a8cc8c5f89f7b841cec27e4e9fa6c4fb2e0b1f09fa583e8df414d90913f253d892d2d236581e43cd064b4b45c1ca49063d92a52d7f1713e0e29f13f41499232949f09d2b64a52e2e53a04f62342b4de53a04a5a7e9f6594d08da0c1c378ba40cf48a8799385b9f8811c479a5ab51713)
(br 45
(k 7 11 0x1971f24f0711b1320e23493899f48387d2b47b94982a34959589d236270920e156260ad2aabb13458cf116552268a84e9a4a540bdc89cfc40845a04aa52c9e4a4acad276136909322c9293d89a128ba54fa4ad1941d3d14b92a1256e2e950814f5192b8832548ba3881212c124e7949c4c2064e2065622c40a832b8993128240c960e1372328f2b84bdd1b45)
(k 7 11 0x107464a713546c24458811e4719283ea54204f61268195a3451e569e93daea2c6588345a9e2612b44ce244d928d8484a9f492a628c8811c6928d8b84ad1746507529f44ad0945c92c1c53697193c864cac22cf295c542e27992c1dee3243da04648e28b89a346f45)))))
(br 103
(k 6 8 0x1471593c9484853a4aa18acac484a3508951364964ea182c7c4852a5085093a939534b92c1c4693a1e52128d424bca352cfb19)
(br 123
(k 7 12 0x12b14f4853613665ab6a23264f1f197252564ad5a32e4b150ea5255a19293ab6620a995b2e4b0907f53c47e6a4d59626a7d60d0493c252a32d42212c913622cfecd32d5a07fa5cd454a6acb92c1c8aa622b64a0ad48a8b2519664cc67a4942626f65ab55215ac9045cf52a56b364f13)
(br 83
(k 6 8 0x50cac8a8fd89cf41f5471911f3e84f64e54c843a8939649e98d02a356b244aa4645519978951fb058f82867afd063aba3626cb)
(k 7 10 0x1fcfd26292a6c7e8ff19262cd12583a262663242513669134251960a4c3352a4146f5684655a3f52abf12acd4c8829f4ad26abf929354648c9fb2b1fa8caac3ea2e2064a9b1362a49b56b2422e9b56b353b1f11a3f97e3e9251827d8c88122644d9645d7e7f50825f4b4ae4b1912128d2629652e4f253fb241be3e89b2d5b15)))))
(br 139
(br 128
(br 102
(k 6 9 0x27453d732ba8f2712a4ea3460bf49ca8213f32dac32a834b4595b13e599034b3d9fc608b3408408f325918c12cd929b)
(k 7 11 0x1fc294f62951713135264a53e91aa32c446a3a14f297ea542451622c7b40852a344ea04f20b6815890730430481a2a349d4a85b28e8fa342949f3ed344fa75460f25192aa5272817eb143f48d518a34d89b5981fcf2195468d0571fcf253d46fd45b2446d4b3f89b18a4da543f936b34e93f0a58da55fabf))
(k 7 10 0xa314a49502bf15a548a12fd663f4cd4a85fcc5258a8cd484fd8fa7428499205464a992a70c1969421929b928c18cac428e2a60a3248cc18991328c51a7ca925a959889b22c4a952ab102549294a96c4d9169117e1e4951ee967f839150a55f89551c7c52c648cc4dfac5))
(br 89
(br 128
(br 159
(k 7 11 0x137213f4b511a19a4fad54227c66a36460bf48d9b0913d6689d5fad50222cbf529927f2122268d4f4fd304f24a8794f491a6d9a1c4a525489c24993f57e9314a19b255093d5a8fd4851f2971b48d32cf)
(k 7 10 0x8caaf232331b25216acf1fe470711a53866a14519f4669fa8119a8d5ac7c5199a1e4b507d9e96ac9a0a132709b93a3e55d4b8382da9633e47271371f5191f5fcd42753232d4e41c66c7c4e99b279281f4727b294a4a0e5fa32810fac91fa4ea656b21))
(br 103
(k 6 8 0x11f0b53ea431903e93b195192566c249296a4a92723693c9426e431f24e4964249d6b2b50c144667a1295aa860a12750c959a1325aa84a5c964224b294f47f13d458a992c852b07)
(br 83
(k 5 6 0x1478cc4c9523e28e562563647c326bf3d89bf48fa923f4264c99ec9e5705)
(k 7 13 0x8488d4d4815ac645295325192548c92a481a4a42ad0de9aa921e596294815fa844952b8493f145484fd9fcad2782a261e52109ed5d2ac112a56a4abf838954850520a465fa9917e9092182c963e494848464c2815fab62a931258284acc495c96128989f9fcb5197218389321244d2b8ca048c8f24693ecb8a892afccd2d466a4a65c843c921949214cc144c9195abf63e9d))))
(br 84
(k 7 11 0x14e45a433109153cac1bd9690c9445462c952290c4c569356284d597192b532197153dc455215092acf1155691396b15162b41fdee4e962cb090a84918de9565b3c2d9455589d9a85d25437d149195b164b070cf4a8cb33e3233d2b4551928229e571362bf4454f7568ad1358c87f56c5456bdd960b6956083c963196787933c24e0e67a44659167f1074a92b58a265b0fe9d1261bc9383ab58b09)
(br 144
(k 7 10 0xcb0fd80b3c20e7f65d042028ca0535659011649966c9441d42568409f449cf6a12469b808fd1fb190ba66906a167ad44c491b2ccf828bf3360219a9ac945599633ccd4da660e20267a64a77ea548a8ad15a8126283a65ee1ee80a054e16a24e7b41d43016688aab4668fb0164882a0e5d20e9920a83a028cad449d1b80a32fd094a860a29695a860e24ea180b359e8b)
(br 79
(br 154
(k 6 9 0x1641662a2663efd092ca4994a852e4acf66892ca438a4a997bc1c2c932304c5519394a4997bc044662a2743ea8ccd67866cc5257b8c128c95276022ba7d16c712744650712b2b1167146b058b09)
(k 7 10 0x4ab042125b3f5969d12a16d368cac42125b142b59385b4d89560bdc928a1255258392912a798289b1c6121c632cf082ce41bd2329464fa22a82d24cb22a949ef134581ef2333e0a83924839664a20e8a9bcad99e1edef232c45249546b0612c5))
(k 7 11 0x2964ac51164c8314e22dd165224ef7296cf3164b071362c48393a5896d9624c7b94ea316d821164928d9e24a9d146489e43e8c133d164962c1429c93196abd0d359493526c9a92ecb26a26a812db345193526c30a928d2db05ee28f2d0e2246f724d472d9230711a235461ee49a34a3cb4b6c162c24529824e894b054e2958afd)))))))
(br 123
(br 104
(br 90
(k 7 9 0x839ed2ebf226a320a9b13584a0a26b094690524e89c269a137051930114653c4e7a8508b1ed2583854c96264a52524f3d82a849e894cd53e50d354f48d539250ad9f66b0112346a4f05518a49239489fcf5130513f44c05371f)
(br 96
(k 7 9 0xb69f12b51c14538cf11aa4a7d4624d4d93c2427aa18293914f4907d274ee53cf6031b0fa13b4fa8d1a2fc16d1a9f29c9da8e9a24ca70a193a8e7b1320229c3f95246a4c82a6c4d60282a8eba26e2554653c167b1f)
(br 95
(k 6 9 0x1012762527d8f8611365b0712d83a364da844192547d134990744ca13f98a4da742031f44c3bc6cfe47c84cad3612b34992296031b048b260b1f095d1c4ee5ac93d81a6772d52c4d8aa3)
(k 7 12 0x8b24c9892b84a26a30b64d8c923ef925b095384fc4c9289f96c2552246245923e4c913f2356c1448d0a4c4cf24a95c8e5b0904f52d64a465298e3e4fc4d46c515a534ad4b418aa92765b258485b25c1172d4ecb6ad096a449dc952145aa60e4f53549505064d354b018d864cfc9f112a525a53a1445a8411a6296d3ea310a9d89f9fc529dca1928529fc52a7c52cd657d166f96aa626c3))))
(br 124
(br 137
(k 6 9 0xc118214a569fd86126ad2857f430ad558a160987270a7569822b4a16192508b378fead65aa46197e55d5647cda30c50a9cbf3f8a7608cb4548f94265c95522fc44a569ea148a8bf92a8492c7d46c5)
(br 131
(k 7 12 0x4d89b4ec940c54ec957e13b2561a946489f32412a2bcfc84a4b2b4dafd3a6684fc8d2513d496671f62aac30e624b4a19288f997351860de9d2ae3e65c958aa92126693a4f45095325629255f87126c92a841be5a92aa58622c9b5441bd36cd07f25ca3a9a6f92aa596ad)
(k 7 11 0x2fc32e4aad0a329d8b2319a29d921467f14251a6d7e6089b2fcab29cc10faa362c7c628c55597e65832d5ac9304a494265b154e14e5fa8415251caccb53ab4274fa136659fd4e1dc234c6a751b163e126a90775693b50b0c4e9364ee3ebf14a8f84d9571f0dacb5493b292a0c7ca3a8546c592c5432d5a1834932d8a30cc515a62c8e6207796ab4bf3145683f8eead54b2e4b09)))
(br 84
(br 98
(k 7 11 0x4acc3196459870708b1fd8614ea395c4c0da52cae262449aa464d4de9b0dec323eab11655b2e0f2513a8f845b2e0e32cab06d55b0c3fa2e7e2accb244a322c918dea795c542b6924bd2b4942ad3b356588b24a659564cd173f0cb33d222469b13e37aacda3fccf51cae5b09)
(k 7 11 0x13313709126a729a8ea5a2ac8ecd50a4748e88d8acd596c3084837aae0f2d649829511d5396a2429fc744e89a2467e90c5496826d262b0744d86a1107285964b49da5a7722a2760e4844d91d45bfc45c1d9ea161c94455464244ad4f154994b12544e2a83c848aa0ea16193f0fe4b8890de9795c241bd2629c7f1bd13130933f8934b92137c1c458fe29d1a1fe3fd2d261928d0fe934b9431932b37c5596ad))
(br 144
(k 7 10 0x9b01e4994ba2d5acb15614e459fd5ac91324f9051ec4e9c49ba1883a5499a8426c3693a9f99c044cc966abf0e2294853e95a46d421c4404faa5136a10c965ab516c310a4f5270fe9b5088509eb249e93d8399e9980883a64c956b2c29d2e529291a62a8391d1222a8d33d67a8516b5)
(br 79
(k 7 11 0x30482a120b695285822856a9b1422932566885292a15a8a3212952858327113524b24cd1207d5190b494b612c5066a864a0b5305429918261a263a0ee2d5429911d2757e1ac7b11a9b60c7e020b650ad5290a14ed0161a262a30c2663e2664abf1299993261b044a4858083e99b2950ad60e27451afcb52921369380b042750a22d0796b161335)
(k 7 11 0x14e51b0451afc6684151d93b2d5a11d49a9d824150924c49957355f9c464884a8d828d1fe58828d3253c150960849ca482d246f10551a65095fa6c22c7fa9c51c962683892a62ab16cc12442e9fe91992a382855a742fe923fcbf96a8e12c5))))))
(br 81
(br 143
(br 141
(br 104
(k 7 10 0x2941feb264a4e2b25b3258b0518a64a429a8a92649d102aca6a7d599351024d53b3dd65820f74723281123351324dd3d4d53b3d85996d035967816cbf2aeb25d0b659a04448ba25d824dc955fcd662fd)
(k 7 9 0x3f44d91a628c9304c58284c94ec1252c57ecac82862a55fa16afd908c1314fd9aa7c25d4e5a862a9cb57eaa43f936495522d4a78c88cad4a74966a49c226928d0ba449325256a9b828a71368aad5218084499e99292113498ca021f4cd50ad49aa9dfab3))
(br 147
(k 7 10 0x60c0467c84608325829582cacb5890c050516a92c567629c4a94f0595acc5999e4ed8233cc180895b24b333c33d3695b060ad112567853cf52d3f49d688a70ab82b45921f4d1256a709f3e89f68aad8a14e3eb143e94f1920a26d2b7eb4582f9)
(br 153
(k 7 11 0x18a9f2a44862e9b04dafcc13152b2b0c1315522fc95b04c54f8c92fc52a2ac513640b062e33c95b05a2fd0bf30426d7e818b87918a9d0b6c14f810359a8891a253ab52ba52b147e91d4489d52afc8b93ec168c044c51713b156292b13f1545d82f9)
(k 7 10 0x9b2d4a74043045fad613ab54dace0335152264a72d537210a7264b54d98b2b11562905465322cc6098b2b53be419260a6c4693751246ac9499893164b160a0fe31cd42349d4766a629ec1e49dbe91da8a6e02d1))))
(br 80
(br 127
(k 7 9 0x3048db1416acf45c842fcc1808c16290149531102a5d262a1832b99c5c8a8fd474a4c55822567da2ec1628c329629e371949412f2d8da3b2b67aa4202b53f88cced9e4550151c7f29c53cfe5f9252db3e36b3)
(br 103
(k 6 8 0x1270b393c94468fa494bb2b242918d1938c51a31b49e4a305152ae9b068d6636c512a68a72305f32795c144588cc6c4867a8c9362dc9d6701)
(br 95
(k 6 9 0x1264abf4232d149ca4205664bd177cc542062e102b52651759c048b88abecc345df2296f94c428f053f4f71b1563f4f7170fe1fe8e2972b49c4da2c5)
(br 63
(k 7 9 0x9e87d8c929456261f71945445c4d8af922620a7dc6cafa53136091b08b49c4d8ad10f62347b9383dd1e3622d2746d02232a4c554f91acc33516334c17d8b3344f614b7cb14c125880b04b39a9011f2c5166cd91880b350317)
(k 7 10 0x254538fd62aa429d6a62b443ed52314a70fa9368b0422a7d4994e1567d94f271a27dd5d8af914e62a424d4c54a8a745d150933ec64459577db15f229c45956465f62ae36c56897c344a95a8225031704bbf54ed10fd5393af9618d11157ec5c8a88b8994d274fd5b62e45517998a71e49d1568b93be58a8f)))))
(br 73
(br 104
(br 98
(k 7 11 0x12f55d2714b978cf4dd2f1013b8ab2f99e4fd5e464ac4699e4ecd467c94609374ad9f2d93c24ab855d5e5e3f5673e64e294c12a41955797c05f62fca69f4919822759f0926e53bf6571917e4f8338fb2acbf2f256bf0653d8d62da7eae1568b1fc2c8b632a7e4f13)
(k 6 10 0xa997c251307989844e4e8cca426a630c68dabc065e12a44ca44a91b014f90524e2a48d95c243ec659ec10fe7e9131f733202405f689d5c1f6524ecae32bf))
(br 124
(k 7 10 0x4251f274be2aad13d898cf8cb047e9252aefb8cafc4dca725e4bc9f93bee324ac91a9c93bed258a8bf1f73712f7d94f57256458a93053f2789852d1b2f12f7d8a727ccf2fe5611256cbc5692b3eafe2757262a4a4a2a53e13b2b67c9e12c5)
(k 7 11 0x4551925e9bc2480a322545fc043693a46c6612c1089465824650962aa48c8fd13a2055b195f9333ec8c91b09609154652544c4de925264e17e2dc4c5898337abc258a49c8d182fd0c122ca78985fb24890b65fb0612c54a9151fe4ab044ab3c7d88b29dfa89a2a2aead13e7f99f2d84b15532b1016483e92afd4657f21)))
(br 150
(br 98
(br 104
(k 6 10 0x51c9ad6cc148c2fa941a434a0d4b19069a38534d347326363262efd1929183fd6d4b130ac9a496226894c5920d3494ae470508297f479887b27c8d6084f91b2767892a3c5f33cad99e99a7e4709)
(k 7 10 0x42430dfea911556d1248c7f93f1554bec538cf262ff8d8a52fcff89923266ff2fe1222aa3a470926a1a487a3a46cf0a7a8853d463699bfd522b68ac252322a89a9499bfd3f2b22a4ae8e48cada8ec114f15a58bf4be663242f86945a95fa122ada2b3548c2f8774f97e3fa95f64ad25525314cc16c59a4a128c8831ac2694f2b44c8abed524ad2dff17))
(br 104
(k 6 8 0x1825fc5d131f3191f6304bf84898afcc17eccc0fe996088d25cf91293291a696188d64a9c2e8a91a63246c95b060a24a95aa4b32fc4ad124e92b46b0612cf)
(k 7 12 0x46aa49903f90aa754b0c54a427fac433ca79a9f2c127a454cf8c87fb04b1a48cf9a833e56c10cf29e3289b0d52212cf19ea721253cd43fd4e33e1349598c1324bf4cc4a53360c662e33c3262b3d186274a55fc65f2891335f8fe4d94e4842fe36ff4159e9522ea49527c93a5882a47f6187f64c548b90964ac4eead)))
(br 66
(br 171
(k 7 11 0x1095983fe3ac35488acf5f28914e67a54224f92a62a5384493b155fc645f8b59084f636b519b094848e93a49e133559c042629ba261254848d354fc265644c4ec55097cb143e58a89a0a2744c4f913f239ab144da369185498b6d27656cf8492326a46e7ab507f4f91b67acc534a58c862d353d8dafe02d1)
(br 164
(k 7 11 0x7ea7ab530c2a452afcc944c54b11091fb1b4492a24f0968b3c5889f5a8669fb172d57e17f1707f33d368c8a745dfb1b10967c9d663248913e67acc466360cf1ed363fc6e7a1931b7eafda301246988d1938f93f62e48cf98c86949c7922e45d4f998a93264e8b8a9152361213e54c548a9a33d0449627d4f95268d34454cf54898974c968bf636c5)
(k 6 9 0x7ca248a83f52b1b67cc4618895a93a58c64d10fb9a919688fd7cb14598bf0cf45ad64217e59c6459c9caa8bf0fe67ace7a0fe4d98abfa6c6da301)))
(br 157
(br 52
(k 7 10 0x67ad44066a62a543f4956798aa90fe1258cb3c8ca4b157f8ff17e67a64678995fc9602b32268c8609f4898a91567830dfb190195168f2fe971311649d1e9799f1562be446e9a59829489a6c6d7e2fc8da4e7f608a69fb190bfa5c4c294c93f94d5fc6d8a304c518a20d6b192462ccc19382367ac123262afc5b54ab38dc059ed1)
(k 7 10 0xb311298a3268b04bf1823e8c13ec7cb0d1230c3ecfec956c548c8ff3264a7dac4608bf30e422fc3fbfd665351d46cb326a27632bf28e9aa461fd4ac168c046887eaa492be43d90152b4632183351f6a91f692be62a0a580b4636c5))
(br 98
(k 7 10 0x1093fc829056887d2b6127fc8c8ccbc6195a2b4ae3fc3ca945b15a7eb24d60d252b24ff17212958fb0fa56c2427e12d191d5c9594d7da027e8a68fb470d13ec8c7e87ed1e9aa58c8ab0f2a5324a93e49f8a8ad84c9c4bc609a2bfa391522b099a83ea7c1f53ed19192513f154044a62efd5289f2a5ff1b)
(k 7 11 0x49d4b46cf25f992ad11b4248b569520fead1fea9618fb22d92116204c97dbf47d60a244a82fe2efd0c37e99a6b094a4e79619fd4a1a27f192952461766a7f91764a25830127a3ee0224f016690956859b04fab1))))))))
(br 75
(br 141
(br 104
(br 128
(k 6 10 0xfd1674d0c95a94159cf45994a17e599934d07d5a834a35673d4285ad65fb4912a619392751d5f8649fc7f93e6b598324d73d5acec2360a064ad4b3acc85fb1f)
(k 7 10 0x1f6a3050b52acb3a48bf98bf428427dfb2d9985f9672517e193353e8bf98859a7cb5acbf63e9d20a0a1609925abf65e285fe2cc5a98259bf43f5923f582234fd59c163ea71fe8492f29dfa8287e9e5056188fc156a14319034bfd4a9b3f57ecf))
(br 89
(k 7 15 0x11922b492921424da4eb129e4b052628c9494c5198a94efd04dc949ec65622fc5267b250b129e93198abfc8aa4a8c8cd9a8bf3356a4d519909492927f48414f49a889eb264eb58289ea24293598c93519b4944ad4a77ec7cb489bab9093f8ac99b1f17e66a856a204c97e84699b0929cc30c39e8fa469096688d359625b1626d07daca0a182c39e9fc668a19ead440881ac88564bf692264c913d7fc664301)
(k 7 10 0xff29c4656b010a15ab3c14eb119f2718284cd45397efd95a547f91547ccf938c12fccf2c6321f495225fa13a3ec043e92a2fe0267bf6421866093347cfd2668f9c57e9d1865a9093f57ecf9aa7c8f91f4a94213a53cbcb18c853c647d94ea114e957e884a548fab59214f192244e94ea1618535624854e1fb2f484e3192124d4b57e9628912558a54459f65a92f25692a332161a859ea9)))
(br 153
(br 104
(k 7 10 0x25a8495949c4e9fb018faac558ab438ff41d0190b0c23a8fa56b241d1f13b1911f8ec04a797a7ac113d8f88099f19202405571f4390711f64c0642b520e80a3241d09464fd9584ae32933584e84d50c65f63f450bfd091fe23e9d52c0536bf)
(br 124
(k 6 8 0x8fd449ec650909e459528cc544484ad3b074a91f32d0927b1556b249e87d19e53a8642c30711f4a129e32c1)
(br 84
(k 6 10 0x19e30ccf5095a304cb33d2b5923e11349838679262b597090c932d3b07929093ec136124eb2e332f1094a896b3e32b118619ecb8c830d429b4acad7f84eab4c312630c9f4eb2e0f21)
(k 7 10 0x52942c30cf5091940676b511941c64933015a88ca4d5acb25a1254da74b18392d32e121925fc042ad925f9630790a542856a41c458d719405821266b13f50bed7e464499ac2856a56a2cab9084492a851195f88ca25622c55a931358aa320fb5fa4dfaa195890ab5969f))))
(br 147
(br 128
(k 7 9 0x304588509968b5a93b0cf45a846793ecb61c84378a0a4b1f4d93f19b4914166c7d565041fd932530c30cb69f9d8932422d59b1f125425267f24a849421ad329f65acc29d821268fb255611a3a8c61ad16855a89b1262763eab13e9091f1ac649fc9382ced66d1)
(br 138
(k 6 10 0xb11825a9c42b6827d8c39096349121548116a19eb0456b25f21571f59a9c548c92c56630cc94bdf20a161992f990c943256a568ad4f947112569429f599254d430d425689392c8552cb)
(k 7 13 0x182f94144ae1224b073ee7ab10668ad65cc6121966b13e27d967f1821ada22a4b365a4e0e34497be6332916a688cb0274de95649974113e8ca42b5192276425899b253460e192950ab64c849296a192b59592590acc13a1b55aa76484aa9d82f916a2ad2b11d38a2444956a7598b511253acc538fd44aad92d182c7c6596a30df229cc12d5a216b2b3e43f5825ab460a4652b34454b2e12cf)))
(br 143
(k 7 11 0x1f2ad0cd59c044f90719b010fe82a02c9598ad09d33d36bf7c953250cd558a9658ab27cb382865ace029902fe0335142fd3d9562529d2249099ac9192fd055d24c944c144d99655c056654ad42ae425f8b32acbf17f1d13b59956fd8087b2ac3d8649267155d0c5a9922ac813251267a6c192895989355bf60ad1)
(br 138
(k 7 11 0x2d44d071679f4fd09a3ec1c5f9fafb09384865c24b522e0e7dab47c9fa224b51128b83856be5f73d17e6196619ec3548b3186a944845b247db2d5b3115a90890a4c648b6659fcb1598ad1265689b50afdf233c56c84b154c9417f092253e4949dc1c4d95665c8d6701)
(k 7 12 0x1314942b4b32a4b51fd97091353247f1a2b592c1c989f6928b32fda217f2515a4acfb4397ed1848c92cc9aafc68c860e931094d92554ac44a925549a22c4959a2b58285ab4612cf15b839262d449ace766585aa12b30ab82b46462fc1967f91acc9db463a4eccb07ea654265ad45a966559367eb464301))))))
(br 69
(br 153
(br 101
(k 6 10 0x898a88c9e450c859e46497c542545d6793e19f2d37c1d8aa9066cae122a449c860e425191f7157cab433d0141e42b5)
(br 73
(k 5 8 0x45417495559071fc2ea7c2e8f24ab3d52c50ba4a82ea8489255521e46b3353e142872554ec1)
(br 157
(k 6 9 0x10e2559f594bc62ab44bd52c122a48602b511960898a3280b04b542883b3c839318aa02c10bac550a7c11533d5252c65fa83a02c3)
(k 7 12 0x13d0cd1ac895a89f60c045a88925552cf29c22a67bf552c50fd628cf1756a232cf1faff29c52d0f15608893045ab3d9a18b070cf2ec6467c546082eb0d3a2328ab047fa0ec36791741d8a5bb2a842acfb97a4266850a7c3fd17988d64aa9d822ac449216783e4baa120ed127a8920ead4eb0c529421fe9d1fc97a7a66b3d360a152d2d2f3353d4fb042accf3c92a27eb29eb14b72d))))
(br 141
(br 103
(k 6 10 0x1e45b7eaa448452632fd54b0c9590129da22329b9f64a9fd522321dc69a4aa4d17eb044ddfa2860a4a8525378cbf5523f59ab30d116668c050a2a44867b194144064e5493d8c9749ab3542b5)
(k 7 11 0x830fe4f96cfd2332d28e304b3378fea10c956859952fd0de2fb0d424644d5073d44c60d25120a14fb0441a26c325a226a9a488750accff1503fb458227c4f986a15a94705b4e8ee1bd427f2929dbfd67010a53f83faa58628e528a99fbf556152852853ec51154f5923f5820817eb145ab050a30460a5542a7))
(br 147
(br 103
(k 7 10 0x32c9583a121a3197eaa4424fd1fa52e4a65cbc11d2ec55432154b0c41da23f4955494e50b0441d4222432d2590a860a41d2a1fc65bf49520e7ec85524050920a83a859ab30d18382ccba3599a1accd9dc050a48507242688bb0520a83b3542204406426b2430509ec85425497596b5)
(br 98
(k 7 10 0x508de3444993ef92dab46499650a9c3684ac5cf9345faab07ea854ec109f25ac13e62e4b6124a60e0fe798a88a8cb3fa741ad2627d96ad1074552224ca53fcb62625f19196304a58cc4c65a5e524cb89c55faa9)
(br 128
(k 7 9 0x30c1a27f9d82d9fd961414997ca49bc9d9494988b9ed42285967f66acca38ba2259a538b33585d0b20deb344b35421ac4c9fca70c9204feb365ad40fea18b8a768893142345267f0fe4995fa49bd66c1)
(k 7 11 0x32cb507ed2626c123268889b45227e9199d83daccab30d4248596242cb142c11a241e7eb349860a844fa4c59b2d4f291125681fd532d92852e26ad0a989a269244c3e52123e269d5089ea241fcee49ab5922a49329c8c88914a7da49fc2ccee29d26fd113a4ad44151329c89d25fa5aa85822b450acc3f87b32642b507f619262242ea42ad4faa59715))))
(br 103
(k 5 7 0x12f5496b091fe14265ad6031d18212590a85664947eb155225654a856b15)
(br 98
(k 6 12 0x408b3074551741465c4cb6ad0da127137eaac89b041752d12acb83896c1cfb3f62e41c2e9dc95bf443bee2a49465bf44f9967dc5626a9)
(br 128
(k 6 9 0xc113e4d91219a9f5087f65ad47f8234ae44d217fceccb4e8d112546bfd260d33b18266a4c7f8839ec90bfd9aa119a4eb2cfeb3)
(k 7 12 0x24a6927b2d2568b9212d47f83a845696683b2c4961232cc183a4c136c9568478bec3508a12cc90aa4ad65865cc479262a4c1451d531316b3d448a9304106894e952b32d408d17626c33bab43c91343a8421d6a18713548549742ec1cff3ed5acb3f843ab4c90fd59b052715)))))))
(br 141
(br 63
(br 89
(br 84
(k 5 10 0x344539866891f90cc453a4258c6467a3f2542494a2a4a6328fbf45382b69315619a313)
(br 96
(k 6 10 0x14934444cbf8acc429e931920a2548cad4a77e89dab29abf50568c7c3463e13a3fd3ed19d94d0952e992fd0ba4dcfa42868a153e4a94f3da4c0457535344722fd3d405053790544dfea1)
(k 7 10 0x12141543250ba9a909409096789ad4525284debf2762265ac303cbf47f8bf448f3019da5a3fcacbf63e0f2ff50b444653a46427b49a888927c9ea6e77014289d112a51354f5fe0d351829fad12429e89ea6e0ac98f82b33d524830521cb69fa204a580afd42b5)))
(k 7 9 0x14917e1fabf60a5462852912856196a3144754301202b109598a329ecd5829f18a4b5862957e1fa3b1298988ec057ea512d42a3e41542a760835a9c429429f10127f1f3d94a4153e9b5ab4458889b0452b153e33cc50d16098a9548492a32b14d844936454cf225f6871fe67c842b62a2773f62c4d86a9))
(br 51
(br 84
(k 6 12 0x1a24d91f53b24b325e43a26284262fd50c544d9a250913334e89793d4ec314e25efb1222d86196243a0cda4b5f6ff0fb4394afd4d897a3e6d14a455312967e8fbf556c51424494e2628cbf566cf)
(k 7 10 0xa70fd26244a6d7e2ad8a13680aad9a9508f942c553862a8464c7d5623eab23e5088952a6d7e0d6a72ac8094220a5fcfca58fa6d6ad11fa21245dfa8980962254fd67837a3e67c9c9a9a290c6410a44c057e8fa6c378a119e8fb44ba47cbf0b6cf44bf53a2fc2fd429d0a15fc04a70d19391919b278089d252204a5a48cd9aa25fb1f14a4e8fd4053250b3d6ab3))
(br 84
(k 6 10 0xfb9fb14588de9b112648898a96225a4f262fd13a369fb3f62aac609621b4fd2147fcb4a162a7c979fe232c13443ecfd4f9fec54287db0cc150a9c629831f10e4854e1f6c52c536cf)
(k 7 11 0x26c60a9c156fd26d7e25a8faad8a2ad9a26c3f542a760a544e98a589822fcc5334c12024d63256ad63e1fabf314cd304ee162950715f96a29a9aa9d831916a60c0426aa742582c54287ec84b129ccd087254fd53b05429f0a1538c54b51f558890fd9fa631f156a15f84b5574289550a3ea760867a7ca72845393e27d7e55c7d6ad1))))
(br 147
(br 63
(br 89
(br 101
(k 6 9 0x1e5194245087d3ca134b12153a132324a849214d5865b18684aa44a60e808b14064a40612cd11a205424853517424b212da053ab5)
(br 165
(k 7 9 0x306029f1824693a690cf29315404de850894e853a24951928ba1301428c14944059b094988bb0480a4acd2d5427b22a4252520e84b459e2856a2c48ba130124a84b3d9a4951742492a02c322624e02d126e92b3d3a5b)
(k 7 11 0xc33449bbe6d624a27af9619a29d20ab51099a91f7cb34b619b0920b3d20b1f29257e4b151822853a5050966c06f69b0cd306024946093ac3344861269d10541d9b25082c95014eb0c4059a90a0ab524282b44b73b)))
(k 7 12 0x25583173e425453b150a0a57e99ac150a7c5487c9f6a92c43e4d17db053e9308ba9c808cf2528ac4d012da7e96406762a53d1a27cc4df6c3053be4d1628f9242d1619623152118ab154852b456a42468c047ccf4b11a30560917404ad1018bac480ad59a9b1254d458b353e0c34962a4252a49562126565234fc56273f09d83c8552cb))
(br 84
(k 7 10 0x24a6b29c3153e3159e930c54f94f2b0368a11c582934f88f1f32f27d4efb292314cf9289d32464b15f632642212c53252a4652541c96bed629b18613a9564962113aba3e9d125979624a91f89cb48a8d189bf58aab04f47d5647d263ed1f538894c4a59f7154790941d9ecb)
(k 7 11 0x284cb11f12aa17c9a2c513661889b4430d428fbe58a65ab44f936b1192628378bec923e4cc82c7df2c54a93e4fca10fd62cb489c7da2ab13e12a6f1a44b46f36a143f52a64a4c6893e3f52aa153b04182a14f90147c83aada2b5)))
(br 101
(k 5 9 0x20e20e67d64b120f21a9883ac5219faa42b6422c59a18ab11fa83c85529f)
(k 7 11 0x8ba544054ad15f85092ac1162345823356a834f9865b1176897e304b54f852e5b17619ac688b121460a853e17f3f095609629f49bec3fe426891f7c8cf41c838ff41e42a920e13ac53063ef90bf17ec18fb46a622a30cc93355af917e47d8247d6ad10fb2c468a56b24550790aa67e2c5212d41b44a976b21767ac124280a12cd4f87ec7c40a8450ac45a91947ca14ec84a48c1988a180b362e9b))))))))))
(br 125
(br 99
(br 127
(br 98
(br 150
(k 6 9 0x9fc44a1a670744c9998c99a264ce2a870cb52434d662a21cbf28e325251989d348991311548d4669ac88732c21e2a8322aa354858a0c1a62aa38ccec44d7644cb1418a3d351548d4717)
(k 7 10 0x1094fc51c5c9d84dafc84a8cc61850943ccc534a78c93527f3d88cac8094d8c8cb84865ac48488d60a8e2a465159ec8c518a344c4fe26ad1193e5024885554cf62227a830f94391aa3509072b421d5b130a17c9521f2a33ccf59725))
(br 93
(k 7 12 0x15229a7ca0f5120f3d4cc644c50e9508d21d520a561c653d4492a5b052b364a0c643cf51224a9ecfd074a851d1d330893e4ea3e50f3d28e4967e9596d27b5f998fd5b110a3878a8a8c9e8a8a34a951b0e5608941ca354963518b82a4ea43c445296218d12225531d99bd427a990a34690e0e24f4e645d4d3319898319fc8328c18cfe5190127f1941a6646cb)
(br 128
(k 6 10 0x5196323099ad53651860d351345c58c8e9285019a63a1a2cfe30ca39a8a7226a1a2cc314ea38c8891fc43a3b334da844c94e48c9fc6562cb)
(br 88
(k 6 7 0x1b52329c4ca0ca32326489f2d896c1dea22b1348d967f23a50c4fc1e5a20f2d7a8893d54648ca31127aa7d96a9)
(k 7 11 0xa4a4a9b99a1c5088b3e55a32d53131062b42a50665a1e7a0e29b1494dccd7e25a9da462a6664d20c2766354b2d4628c5191743276a6c6626892266688d0ad889427a98d4632c22e8125a7554889267234684494256d0c50cccc6a38a86b11aa30d61ed9a11696d0c5691b335198c48cce45a7e12a48d46a9a88549f2cb27e3e517114b6867525a334a365a667aa7)))))
(br 139
(br 88
(k 7 12 0x3d4aa7bb19cca3889545152a8399135b3ca7f4313b284fa56a5a2859b230a3a22539fa5b1315a15a4a9fc89a468f9683fa248f7aaeca68a12333b3ea3a1e53f23ac17a87f20ea9314a3c642a6c6f596a0c7a8da3e99a13e4661e632a4c53c8f560831a3c7a95a3d4a562a7e5aa3)
(br 98
(k 7 10 0x15a87096a1d52830c122b35183112227aa961e24652cb4529eac14fa8c509254d95622d254b422d4226d4b4331860a7c5350a4d65a7aa227b1823e9123d4f2a551afc528872ae7e12d4594c968a560a8d3e13e8b116ab28d7f13)
(br 128
(k 6 10 0xa72944fe265fd3452bf45294e518bf55b346187ea24525397e8a7a6c6626224a7186c15182991efd28d7e051afd028914331936a52ad9aa1)
(k 7 11 0x8d61a1ea312d9392d56a33130ad285861933118252e5ad10b6648fdb7a974914256a96a7518a52acad08745956a104da4a8d7f151472a444a96322a2a96892a0c348cf246512ad226a90c33f97ea52d8cd14b1914a8910f2fd56951461c6864659a4a626ad8889513fa18f2ad2a4569530706f30e961bd9a890795fa95eabb))))
(br 145
(br 79
(br 101
(k 6 9 0x44ab50124e9f92aa72121fe7e4a856c2546c529a426be25a574ad84b1484c66c60f33d4b4368fb4d11d285012acd64e0b6a710733266154ad2d9fe7eb1)
(k 7 11 0x5894f2741c56962f722a89cfc5894e266a3628af9528911a4da541cca34693654ab4af956c57bc4428e2a0ea55cf451d36021f51d255010839d9125353b3ec65621627b41ca3629012022a58a688893443db16931512a15255cf58b1125b077ba145889b2ac88d7dee23293a7e4aa9cb13dd1e2c4988fa96945afbde0ea1))
(br 159
(k 6 10 0x2b4c516a4555a7f05b3fac415456c645f1fd624f50166a9c15a7f4dbdc0a99ea9c4455a7f7bb0c4452a315014f51958850c659a18a7332ca718a22632a1aee26ab)
(k 7 11 0xb1334f727a6685ad25ee9b149404a77bb0c465094d55d58853976a361a3c80843588a12124656342562445194259acb53827a893354e2c51f1119a58b2d7614222ac448b34628e2952222a4c51c692f7559bc30e02588a35d8b130cfe18aab2ec315569511132d76cd152464a9659572321a49ab2e13630a965ccd5623c4d532cb5dac4df4f)))
(br 97
(br 123
(k 6 9 0x25a294b59bd431509f9fc1d130d19a84693d9dcd5430f1ea2367a4fd5a20e9f843cfd52ad9694315a5ad4e3fcfd3b92c444d9131ea2248328e770f5487aa7689112a11122628950c3e6b1d)
(k 7 11 0xa908335cf49ea1e43c9a4f4bea323a4649eaa5f31326e2b4a99d84f5a2a92b50e112a90fa449a2a525aad899fc648f95488560937143271ea88c3d46050b053f9ebe49fc44224ada1a4e87ca626a70a58ca0e8993741d139689fc650714a54c75ea14af50b59ea243e50e41cf99e93f89ab622bb07ea6b0f11349d1253c754301))
(br 85
(br 136
(br 163
(k 5 7 0xcd8c8a98eccc84cac112715f9463247118abf99c541192fd5c92a32cb9988cc96273f)
(k 7 12 0x27b251f24962a13d9fca60f4313f1599fcf43991715a18a4c55472b1ee4641b5ee66c953d9f9251c62a3353d7cccc4a61e999ee7c8c517e095544de4fbd563333de0e27a3151989a9c9e88789aecf72c28ca4a21e7b339fd4c32c834ce7a26707454466673f58887a7e5708a9f2a3879ac8a93d7ca0e2b67f3362862c3c92cfd1509f9989f41c1def3b))
(br 142
(k 6 9 0xb122489bdc2262a7ba845497e2a66614b4da9cb414744aa6669394d87b2c5d9624cc5da667bd4e1ef50bf989353267a89935325621933508987aa5ef3b)
(k 7 13 0x7ba4ef524ecb26628ea1d264e07b62976871963dac4bf9fc6427eb12fe862932751811696afe8651a844b68ecb99c542846f0e65dafe864fcf7a98564c94f97f3b99c1c9399628662d1d275fc4c41ca5a991327ab10a344d4a4f66ac527af79d89fdacb194d99cd5970f13b5f946898cd44d4e4b57643c51c9c4554243d1965ccc4ce3287a275322a1471544d4a4545fa7b0f9aced8af9)))
(br 79
(br 157
(k 7 9 0x7bc1c8aa222fc9b83ccccb03dc45077b89fbd5151529ac1c1f60f1958a0c3dd162a426ef945b14b14fd97130a9969821eaa914a3c9831958860c5460c6414a7adbd3360c458a044b051a2b55262c45eea3)
(k 7 9 0x5f9ee3dd1e2c597330cb99a0c42854c55964ad3325a94a5699b1622a308b50a224c5154fc548549548b62be59713226839ea2670744d963d42c66689b2e3a4f4b125632e6e41ccb99933afb14f71421f8f627ef78382b5633f65ca62353))
(k 7 12 0x44c546d2152839fc4487a9a4b54a152839fc645fa262fc5697ef912d2b4cb99cfe2228e1ec505b4c5accfc8b32e6607f56a2e2618aa918a54ac5062a4b11634f43d4715058952830a947a8e2a53d1515256cfe221528318a4a51d4c418a6d126bb1554a8e1ef7)))))))
(br 104
(br 93
(br 122
(k 7 10 0x29b1b051d3d6f2927a25ab712d9ad9cf7838b728c3789167bde132317e0da9509cd5d334da744f63627a9921e66a97f8ab2dc4e8ab21d524ccc46196ec113250d3acf87c7420e874e896a0e87549350cf9a9cd231074399e4b5295bd2d2a24494a74995f93515b43d1222582b748d4717)
(br 73
(br 137
(k 6 10 0xf7247570969b4c1949f27f11d13af9a3afc4584e9beae1525f12954a24c13e6df2f12f2dd16ff1237c9fe3fc96a465f3f)
(k 7 12 0xb2a5b2f152af99ef7096d5d2a424ad08f33e5aa97bc1c998bf838bf9f8a32fd3310e5fc1c5fcfdf2919574c4a6a5b0997891cf45693a872fdff1914611e5b6873f13b075f85b4e29d2b467aa5ee15a714cc2453a56cfdf20714e95a0719499f6d54bde4620e872fdff152562559e287335f82dcf24ab3e6e97860bfccf2fd6712b232032f2a6152794b44a946c131cdc33d528ccaeaf1d))
(br 150
(br 45
(k 6 9 0x11722e871069193348d52cf12945c879f88713643aa59e135438de9d1064fd0ea910ead97b0c4766e9191d4665e296a92b49528e2eb7)
(br 52
(k 7 10 0xdf1721c1bd063f50e3fb0c9b90e48d2acf2461f32f4388f53c425134498291cbd86a3113918de21c37a0c51a468f5488d6285d48c48e67092ae9592948cd52aab1462aca34689b48827cbc45d36cf23d2a4bc97ca48ac5c47c8c478434ab3d52b7)
(k 6 10 0x45c13b1b45ea691b3cc32261471944e5e8ba1c4692a247594bd13368bf53c2ea6a314a9919f32f518a91478ea25faab0958b91b48c51c5e9e2559e2264f51454bf44492aa3227572465eb7)))
(k 7 10 0x898b70c3a3b3e37290c39a8989235330dfa52c305fb5929b098c9192a4abadc274defd89cbc97a624fc40923394c6fa1be8e29648cbc4d94648d34fd5b91b17e67d8e6b170a96192f5b92f14d2765f09558a90ab97a74de4248dcf44693a54bdc9aa559f23))))
(br 81
(br 98
(br 139
(k 7 10 0x4549d07d2464f4d048ade4e97bf48a87ca2ac39385bc5636850fe17c35afc9f14a349fe4e4d4a088510a69226a31587cec2b68a13b4d9a8ad8a8a4c55faa111b14b46cdb4d94bd427e961ec618f75b4566a252f524434b051509111269a48f51a49194d6d6e09135a7e46089adcbc3b85b35a7c44afc11ac3349fd4b2d)
(br 145
(k 6 10 0x618772dca2213572ae8dadcc646cab89e13d573ba570955cbc428858c92f8488529f2d3d6363d4535267a9cc7d13a1f6928ca022752d849dc9d8a2859392d3d41dc858acedee9f)
(br 151
(k 6 9 0x508f94ae767ac3c18d6e6192d3d65242497295571b1423052755d26126c12965a55d2d8481a56f4d3e50b1303ea4d8210a499f4697c94d4b54b19)
(k 7 11 0x9f9bc5426e934fc4c9d844e9b494ed2da3ccc45445d1d7e22a42512bf55901525676188b22a772128a9fd6e4b51906596c540ff6b96c253f270b7a7891284691864fcb68f1b2770f051d274994329898b730d3b0b72ac9393afc3e82fc9e769f8a93344c5f8854fc9e322dc50b0c21d9213aab9acee1ef9))))
(br 123
(k 6 8 0x8aa1eb5182455135fa4c1f62a969159da7c5f91b44d0fb391546c2a677134fb0c848c387cbc478b512d3d6128d0ee56912424f535aa53f23)
(br 128
(k 7 10 0x9489d9386497e9d9ac5c49d3f2316e44d1b7e94d3f4d621cab4ecbc0f7175f853637175ba14475235b88ea256a24e8cafcb73c91d23b4d23aa5455161122c87f40ad44fafcc34e84f9744fc8cb7132a50fd1fcf6455861fa5f8ca892356e6960cec4cd37183274f8c3112b708e98eaec197859e3b33119abcbc29515649154ec9d7e93)
(br 138
(br 73
(k 6 8 0xa91826316e4a68e2dcc19d9fc948c19983fced2916f339b889b0c44adcc193a7c9987f898c94a45594994d1c609924ecee4ebf)
(k 7 11 0x55a468bad44fb044b54a6495b4f66a4d88ea5a9f54b0c7e87b29452b0cab26a26bf08bc3d06214a3afc22e770f898651352e90b3d2f88bc3c2962e8eafc9ab70854f97e2924ed93177e9369d10a4b485252a15b8852922fa26776188b324c30a11de964286514a8b1532d9aadc9390a9f9d8812dc5a9923c8a8db5314e9833b14a2957e295865bcb4608c1a693a13a4d648bf2b62fb0e361867da5d262e7f))
(k 7 10 0x96adcb6b0427cbf5bd2ca48a6afd1660a5b2729659d4993c6497a96534f525e5fcb64f090853d53e304bf4987eafd562945f9dc1f57e931864985f305427aa344392b1431761a6c1135fd1d263053e284f51ee2e619fe529d)))))
(br 123
(k 7 12 0x9330c61c6c61c3c27c9b07f8aa4d824cd432868311350a7c9da6d6a2864db3c14b438a8a1a7626935f8368fe0fb1543d2e44c227672dcb4f54ea941fd26ad11544d1b3f91b2b53d23689cb52287aa58729033d529b62854a4c54a7c8aa6d8226c9f13e9d12983a2a9713ead0cf9689f99f2d0979fc54da4543793e67cb522a96184eca19a9529f11e4fa6d6b23)
(br 75
(br 95
(k 7 10 0x2d497a04a599a1c20231cbc31cd6669f18a11d31a6e66ff04d31935143193f56a46d150711a666464c6a54db3c268814e87ed1c4a6375b6288da1e4d6789d4048c91b43e52c50a18d90187b3d4ac314349c9250df28e8454fa368e33f11d38cce322662665f12f4d6664da4c644ccbe0f73526c554293)
(k 7 11 0x4bcff1069f0f2932463592324ca59792acf1264a88aa1e8722a8d916cf27a4665e935488724d5a21e8da541fb1b31cbc9789546d9f23099cbe122472f8da1ef527e464abc265e9355b144f9019790f1072f679010699d94210f4ce32a141b3d0eb518a43c8da1f2f6787ecbc8ec548e91b43e5ecf5489345467c3d0ec3))
(br 69
(br 103
(k 7 10 0x9523646d0f97aa44b6362247123a9599adc3891b43ce6102a19988e8718cccd26bf17e2fe2a4748e9e4952528ea325bafe662672f25f2d0c62fe66a18d8b787b048da5e10e5f86b41c3c5fcce7610f319498cafd42b5)
(br 73
(k 7 10 0x9faac1ee2623289aa65e25f2712a454fd2ecfd56c507b89a0e14b3397b0456838b053e455fe2b43c9829f93adc45494b15424651528e7fc4c60a2a9fa4e7fd0c314fd4667e3f49193cbc9392999c1d3abf)
(k 7 12 0x43a3aff0c12d66689a7c89992ab15641c9f142ab99afc21c2d50e9eccdfe0a189b04b54f81a676c9558a49073b2664b53b41cf47fa5a43e77135b89d10e559337fa857f1512f5a84cdfe94b056e2372f558c115642ad406b99a6c34a9582b79dc0497a2a5f844d427aca4998838c93f89a0f3b226284f599cbd3e3d48d8a6cbe669b252a55b90f2844be3687bd48790f20efd97aa556c5)))
(br 63
(k 7 12 0x4a5178db0489ad4509521358aa02ff12b171eb298d8a912aa113b60a7e66b704a9154057f17202ff0a15fb3e362369f17e29582cf22a8ebfe669b14741d1d5f89ea52c522a838956793eb75491d06327dfe9523abf09f5bc4d820f241d3ec103e53a9fa968ebf20e8a8792fc8aa8582b793a4c8793e214f58b88da7e2656842a5a7ac6c4fa0227e2aa5608cf45494a1c4dc8387a373d11b94c4d52c3)
(br 135
(k 6 9 0x4f5354a58a27a6727ac167a84a91521531510ea13d53a08ea85528767b0c314cf0e630cbf9aa754225e33d7e62a75eaab)
(k 7 10 0x15248d823157e9309f548935fb0c649236282462b3d09364c4c998a1a394749afd3a5aaac4187fb145f83aafd869d17eb54d896a54cf17e678bf7a86f17f3548d429d2d55612d3d53a6299e9f1337f97e67a6c4fc9f6293d6789fcf51333c9a9ea51d42bf4e89d224cf5aaace71b))))))))
(br 124
(br 93
(br 101
(br 86
(k 7 9 0xcd99a273f11a4b85d232cd3788d314ab893a5c650f2f27e4cc8ca2b5737c8c48d133f889a129155c245164393e5e18c18e5f4d1272987adc25b1124b1325a126879fc668e4441fe7f1343c10e51cc697199e92d48e2aff)
(k 7 12 0x9e9264396e9511a22448d2f31a3546c510f11b13449139ea4a21c2192331b34a38ca649e84653d4498a4ade4969c5264c48ca3492a332d095224ea5cd5348c29ca391d8cc6255333d7f92d1c444e622345d9ea244a65a44d0f9ea556e1c44450f9ea2487a559ea9))
(br 136
(k 7 10 0x2a42fd4b25099a965a14e872467a8909b2fe5a13751137230cf4dccd356685b96c24512871235ba6a21d36cd9ea544598244c8728e1228d13b682250ea910260a367ac52b2978669c632213474fc4fe27339292b25692afe2a15216c873cd648790f3c954438b726d02cd0b244a467aad)
(br 150
(k 7 14 0x12aa597e26cad97c949e95a122abaad2a48c33e8e97a46a913d0c72f99ade4b070bf9294748c92bfd5b150a3448ff18cb70ef5348c4d96ea34a8919865b0794d952a356c5c528a34c85b25f574cc979177fa8d5254c2a4a54399a5fd1c95bfc6697e1fea661c5d2f093a3a5f33388a529c3fcbf498b63fa667156826a949797e4cd9a7127e67a2e978cd4bca37fa0c9794666a9d1319)
(br 73
(k 7 11 0x466528aa941e51327ebf92a743354a8914748e7e4265e18dfec51238492f4fcff89a544ce2a5be2622a89ccdfe117338391513d15b255498b139f87fcc45b58a4d67a5b55b29296999334d6a71987d9431419e952fd3b35929358783ba753f13a3887707521d533f568bf2b58b258982757f2517e18dfec524aad8a8a91b43c9468d09938912cd0b6a62bf334e29d17e6696d9283ba753f89ab63357)
(k 6 8 0x8d94a2aa519a1e513156bf92a745288a8ab89d5ca34ea2461a4697a2a84852d1452a8e2ec50cd4962e2de262ae1295)))))
(br 98
(br 81
(br 135
(k 7 10 0x4a432d127d11295a328d22ea0a522576d9dc543e92918c50a2d1a4a4a54ecd4224609168da289aa52890c632d168d129b6a74d20cb3c982933ed3421cb730c4bd3b3fcc645a368a2ad2f3fc4392635abb3b30cd2156304c7110f260a4c3cbfcfb3d)
(br 132
(k 5 7 0x3badc9b860d264e9f09393afcaba6a1268d1269d0f2ad92cbc48eae4ac9f18e66ff)
(k 7 11 0x12716e5f8cb4fd2c3192f4593e2855a24c45a857f251455084fa4e9d14793cec2fc7fa5a864b1713b48dfe13f130a192c5d2f0cba6a7affa589f10a6084f27d3b2f9984ec953d0bf0d32f27d262249f1a56f4d93c64568a8cbd2b3388d4f582304ff2b43053e4bcff31cf6671113b93a66ab831b0c44add17b78a92744eb053e45c529424ed27275f81e49d3064a4ec6391d5c4fccdff15)))
(br 75
(k 7 12 0x2229529a88a120e243c2511a281e69b194251136cbc524a2b2e322ac8748e2a1fc43d16233d13e678a399ea161892c65114553542526bf13e91853c8d5620e84cbc276328aa12bf49827542bf61c9c45495ac9190ad32e4b0915b11978cb14e65c64ab9971515a33e7f119eccc222cf20c3054e9307188aac2b52650d56cb97850b0c286da935f84a986a92b4ab29c9d99e6187955b2e7b0f)
(br 96
(k 6 9 0x17e9324627cbf4989b29c4aadc89a7e667f0952856e2345fc545094f4d16d5496e53cf5270f0bf8b8bf4992f2fc284f697c4c83a5f334f94720484a4d1112b3315253c3d9e33c33e67494456e8b)
(br 84
(k 7 10 0x24c49a7c13f334eaac4453613a9eb3d2619e932129f6589eb0e4e7f22633e8a45d4344cfe24cab9389f212cf4bd132b445519679079d99613f67976233d99a2c4a5265691325f354e86596d2da9d67a4cab12614e694eb0e7b0f)
(k 7 11 0x44c499b449893899fc1ccee17eab498a72dc9f13b4598649afcb644c9322ec33fc9c27d561fe67a6c933f8b72332f4f45b9571345ccc2dd9e9d9060e7570a545ced560ff3b10ea16184bd3b2e8a62b58644d6e872ca1c4679daac559095bb3d270f)))))
(br 103
(k 7 10 0x2229528519093444e28c911287152a71950afc3345098230d533d888bf8a861afe329712a44542336322548332c32c9ec452a11265aa49d336328b5bccc5b92930d522a445a52b74a84e99aab2dc61aa6623042dd269d0c35393d65aa63209aa4cc34eafc22d7ea6830d7f6d4ec641072da1d5206f2ea4d824657e24c9d106c15bcf5430f)
(br 138
(br 86
(k 7 11 0x7f22249a2c4e91124d46c909dcf5133f849aa61e1429d15293126a71267f51b0c9d956619272770f49812938c9e8e9d871a1a4d2e2271922e7f51afc9d893878ff4ed1627691cf52e0a99ba7d0f27625a849fe868cbfd46cb)
(br 80
(k 7 9 0x9ea75530f25c3ea5a4ea8c4b4fe43d3a1265d1ff2d0913ba7546b727a878fe22c61c3c2dd3e7f8985d1369d1161fcc68d07f319f546c114643c938711fe63a1a5c5ba8d261348b9f4fe43c3f935879467d09345a453abf)
(k 7 9 0x17e2456e9d0ba48911196915baa444d822268b5b849d269d5f83f9469d146146934eafc3f97e538c33fc31a4e9351b04fb2502265aa36197e28c44d3344adc0faa33b926bf4e8a3063aba4c51a672d21ecb112224939fca39693ac35487f4cca32944694a3e90f28d3a771133f94e850a78997e29ca693aa33ea4d8319)))
(br 83
(br 158
(k 7 9 0x631fe22d6f330fe32d533f182458c35089f4fc8b30d0b271462259a49ca361899a2c27542a35b842994cd1267d60c642de5e324518ad33516b707597845adc9fafb0666324c312a3eb0460b367f110a9618c32dc8cb05262a461b04a98c6b75082b48945adcc30cd5b986c188866cfc5ba2d970f)
(k 6 12 0x2128c8c189c9c285195ba8c568b7508ad65c3c12f84a266f27d528c85199688ab5921168d4b496ab48ca269d2464586d31a8d6e22289c9496c658244443d6f3119696ab422d6e60c659b33))
(br 78
(k 7 12 0x1862acc32129326d19153499867f5fcfc24c499fd6e1cd13232935f9192333d2328bafd1361c9c45d428c889c648ca4d7e45d134658622e952856e525090b79ec4c49982618a15bc664ea309aa7a59632935f98654c499861dd46a15bc3c89a7a9291343d56425193fc2851949a8c9f6084f89b4f52a50a8c8c919968ad49a2d6f33)
(k 7 10 0x424c31278ca12bf109999274fd8608b9ec9d6ea924e84927898a507fa5a66a11f632c12962fcc19386096e65dbc32e972f050ade9b278c8ad84a8c284ad276a35f8a96185b5433d6089eaa44f582a12b56f0f)))))))
(br 139
(br 93
(br 122
(br 84
(k 6 9 0x50d2920e609cd2316e25287a18c110f3fa98529fc8761d2c16e892952323e5206343eb68916ec1a8a8c91a1e2263a18252a467f28e5ab1)
(k 7 11 0x54c48d0d3a4cafc678c6558b7a986f2dccf19eab15a63a1b3446aa6a18b741a463f4a19fa50cfd4cde4a18cd9a9fa3f4b1a7e4ecd5136912d5b82dd13639a94b4fe864b5fb49678889e44c6a62dd11a1898add4689a887e96e8f0a35b93f3193f919fc58e0e52afc58e5a9f943a594b7eb3e5295))
(br 136
(k 7 10 0xc12947114b1922489b14a297e6688989ab4469363888d3f63229c3f6265fa958a224a2c655a812262272d3f5122451315643a8c97a26fd6289fd1496a7f1356aa44d9622263048951cb452982fd628a921e43d3fae8b12955b299296d57441cbfb6abb4526a1e6a2cd0bf5283f97e636096367bf69295)
(br 150
(k 7 11 0x2ac6316e33d4b5318b1310733cfd8c87f10efd10ea36293f33c3f99ec32c47e92261cbc97a8d133b8b118c7f8c6a325e314ad19f19a5b0c58c8d132daa424692988a509631adcf22dcab18ccf548989b45464698a8c2950733e92fd348ff1fe8328c5f98c9fc8cb695)
(k 7 10 0x2dc5bb3ea69d10689a942fd1344aac0b67d588791f497bf480b354a0a57e99b010c67d518b72fc7e9bc7eb3d3a811fa274fd3889d25efd62aa45b8b794867a5616e6d48d743494648a745bb364a17e2459f6319f1b9a85296f290cfb1cd5fa95))))
(br 81
(br 98
(br 84
(k 6 9 0x3f44fcb448c4488bd4252fd0be3f86d4fcb6b6a507f5293ec10ff112418fe9f96c8c4ec21cfe4fd25fa27687568ff13e910fe21e9626a965b15)
(br 74
(k 6 9 0x1231b7ec4417eb748cb4326763f622149a797e44d6e5aa504f1fe9e4a52d93c8cae94ba38fa4e496ca54ac1)
(k 7 12 0x2fc2ae8e6483fa0d135b82faac3fadeb68922250848afe9224453e926964834adc2faad13150f60bf4e883449a56ec115b3d48ccee1e1ea8d98c7b3fa941fb155fa724d4592743bcb4a4c44f5948528fb493d44886d52cb56222242c547aa95921fa851fb1109bd1c4ed6d220b73752cb42f90614996a6b1badbd5122343ba9444bd5829f)))
(br 128
(br 80
(k 5 7 0x318febf09b7fb048e93a918b7608b716ec15fa54449623f4a76187b23a4ea256e1fd7e81)
(br 157
(k 7 10 0x40a2ab507f27d4ac31363fafc27dfa1a4fec117e2d4b12fcb610c91a2a7f6485b9024fa952313e5fc553a4748aa746960c9c4496e4c5825f8831f4651dd1913a2dcb134a242dc7f4eafd022dcbf3052b0f)
(k 7 10 0xb10cd3f512c90814d84ea7d123f52ab704fa748b1ee6a3f63632455a764ebf1923256a5f9823d8a530586182ff1fc224594553a66adc11260ade52fd8d8b52fcb108aa25fac916e305fa1643d956fd8aa764e77)))
(k 7 12 0x569423053e7f11247542b7112a9093aad7e6084d0d2955b87b156609235ba54ad9681ed6e95508a52fc25512b77a8f51354451291b0c2554225449d4b44a46a97aadc889925b85ba85521ec4dadd2ac153856cb51124e5bbd43065a4b5eaa958ca40ee3fb04bfa48c913e54adcbf4487b2fc0feb72fe92811865b8b73f8b0adcc353aa5422fc88b2464aa55b15)))
(br 69
(br 137
(k 6 9 0x60cb4a11825a97e324a116e5a8b72d54a608a4afcc150bf64f010bfa4a9a608a92b48c95aa72aca3afe7ec5)
(br 65
(k 5 8 0x33ca90a562adc5385b94ec1808c16285bc3d9f2f19e558c533d6e95)
(k 7 12 0x304c52acb73342acb74553a24f4762afc87887a8450a7e2861e9d5f855cfd9acf20246d8a6785bb042dca760c04294b721f43608509756acf2863d6363d61ec597867a84568fe808466869fa859eb55f844adcb517e464895acfc2d4a52ad0a50c059a631923d5530fda3aad7e292156a14eafe2a32442ad40f63799b63087206e69d5fa86023d4c1142cd538a91224eafc5f8a7668cd88ad59e73)))
(br 135
(k 6 10 0x67952730a97a95607f33c893d52ac122a58aa56e8320210e9d509ea1430133e5e0f53fa757e4547f29c53b3d52c3)
(br 141
(k 7 12 0x18aa912a66aac1faa96292f5aa0c10e7ea7421dfac529ccf54b0c618f54f8f51faab26d7e0ab4eafe2a07e964854fad45a89b5fa8602152ab26d623d41eb3f54b0cb50f558b04cd538bf10a3352a54aac2a4fd60925405629b679cc678b12fc953d8a9202679cea6095a4a4a286027aac64618a5ba544d8c54f90723a96d3d6e2468e93aa97aac5061dc54cb4f52024eafd867f)
(k 5 8 0x7b16266c8c54862cb6262757ec3095215567a8a760836aad7e4bc4eafd8673))))))
(br 84
(br 149
(br 103
(br 93
(k 5 7 0x4b427692889c44b53da4a2443d1d498b1c8d1b4765a4f62295)
(k 7 11 0x8911b4ce22951114a84ac4666c106316e460da638d91199b1448d1d60884c8d8af7095628c5222954b8b50969b646c57baac4f61e2233d99888ccd0f4a8712242e8878ea856a25f494ed2d4458a8b095999334b89512b3d87884c9515475ee25e88cfc8aa2284a66972964bc954e85d9ec3d8a9314e11d44542878d87911243d1b50a1d2ec3))
(br 97
(k 7 11 0x1eb1b43c4394687a4c29652e1e935089356887cf5122b48951c5421e360e6938790f2367ecbc8d90f49a1d2e4bcff0d73714a8aa472551b144fc88c3d0e4248893d7ac6c94c3c48e7aff51a9c8c86f8e89ea249e9fac5a4851bfe5a112a315a44cf483a7e878887913d7fa8c88a1deabb)
(br 93
(k 7 12 0x7e98c2560f111ef230a3319310c7074384ce0e87083a56a2267079e98e2248ca8a7a235466326283a1deaff1467e9193f65e2764627f239681b50e44b14979c44ce0e23a7ecbce29588888c1c87a95237aaac7a93388aae24a305158e96f88d1d234788391f471594f68f1111f239f84252b11879191094ac4488a128c9fb499792f0a37ac9460a7f11149162f5928aca547927e8788c1dfe93)
(br 98
(k 7 11 0x94925838fd97a7c3de5e9193329cf74f8a714f1b1594f436a1e2227a4feb2878dccdfe9b097a7d1627d2f0b12233d9fbfd2e87a4c12b3b8792f43879294879925298c877f83a9ac368753287535cdc36c953ea31ee1ee51a7c7bcfc4fe128d888cfd1b7ecbe920f234cf49fa1f2f3de4a0df0712f4ea5b090de3f67f1127688c3d2aab)
(k 7 11 0x13643c9d20eb127a8ebdd569513d475ee47562f51ee48c91bd54e10f39946475ee6d49ab429ca37f87aa66f714e8b16217d12a34f89794e8b25e58a5c9ec3c5b4f592894c96128aa3a87bdc3687fa467553912234879fe75509093fd0f4aa8d26c1)))))
(br 154
(br 103
(br 123
(k 6 9 0x772da84a4d1d10749a748d8cb87a3a4448eb2e7a891114d9562632344449c3d769523a65911475152228aa444750eb50634392e49c3d86a124a878a52462a2152d32e1208761cb622c5)
(br 74
(k 7 9 0x24b3308b9284ec8d770724a9e9764948ecf6671113d4589b2ee462c4ab10a62a2cbb0822c5290fe7ecf522cb318c5222bb0b1a9956cb39c6c5d8894588b65855c4446956cb3986299c3b9128385bc75319ea2c4f63a98a75270f)
(k 7 11 0x13a7113aa111646d0f6182d9dd3d5da24093abc253ac504d388fd475194498a11b2f8b1c3cb1c6d96893167a6b24a11b2ee9243d4f191273d448b52364749d0de33cf61ec350836ccc268ba8b038a5e7e27b15465079989d4f61e930a18d89d4f61ec362a1c6591d0ba09a65c6e3b3d4492d0db1b2ac4fb2d8ab1)))
(br 98
(br 78
(k 6 9 0x9f13f3b10f499864fca49e9ee4649fc265e109abcbcf73687acbe1eab09ecfd338c8ff8d87fc6d258385dbfe2a4a5092948cbd61e87)
(k 7 10 0x10f14687c244fe2a879ef3b11b454c645556cb246f504a99707456b24542550f0734cf4979337f858a4cc30da2466d51a7e52146c311551bfc93a6641dee465469f9d86d4641b6333f2767f88db0cff2333b36c54277334d9762ed2661c1d0e41c9f9419793428e93a8d3e12eb121e7e1bc9f7b919979b5572d))
(br 93
(br 122
(k 6 9 0x1ff1d46c1b6364f4f787cc48d91b7f8f787a953f1ee5596e13d9fa1e873dd861871b7fc1c2dd07949295191d2669d589074fd1b9e9ef23)
(k 7 12 0x9fa0f2d20e9194624d62cb25e7b89d8389d10794a2a878c9c423a8728cf74987bc7529659331264b5574fd3397a1c8e91aa314a8eac63244488bfd0f23632cba9105bca597310379265b93b5f65c767a89149528979ff1b0932acef0f9891147497a37490cb8d8cb8ecc512474a4c264627b1122227b3331bfc4ccc6b7222ab052a133392a4c5b9574985f23c7755c8e0e95))
(br 97
(k 7 11 0x10f25c4690e890930a79fc6d0f4389f43d4729146232a312743d1b31a7f3d4491b43c53a8d43152528e93a1968d1969d27632e1f1d22a8e885252cb87a233d4491d224a7a7e4fc544c5124ec1c4c67a4ba0e47431a533d44c3d4227e6d15694c8c3f8ab18d694494a9fc442369d2368936c1c4194e46838a76978e90725e7a1069927e872ad3a21c8e98cab44c3deaf7)
(br 91
(k 7 10 0x3fc4986320e3624ccb999fc2c5064548949c3c034a56669d83894a5494cf5122262a8b21e27b2307aa3b3d31a2487ca54e294f511b9e9ea89588a723a14b2d8c8914767a890c64994e18c8d3fa862aa3)
(k 6 10 0xa70f744aac27ec62d84ec1d2a4b51d11b2e91b8ecf5121fd071124787349883bdd0f5582fc8d464d13e55a75eab1087a0e93083cf5ee4746d5890707383c3d3aab4a85290f2686b36bdc8eac5eac9))))))
(br 127
(br 103
(k 5 7 0x10e58c552522a496228ccb432ca18d8c58a92529ccb8c82e9cc5d98c9330e233d)
(k 7 11 0x3044b58243860c965e89863254879ea9c60996112569fd862369f24c4f926cb14e338fec3898ad43c544d92629c9f24d96b12365399610f3329d360ce65c3c5890e974992f4952d57d86c5226619074993d0a592a54c60be33a4c9287f2567a63af8929199eb2c928ad4f6268ccb49ebd5321365ad134484ac960e8c96c92a0e9324a3151996925569079ec448ca2283bd50ebb))
(br 136
(br 103
(k 6 10 0x1ee4ac943dc44d54438cb7bd858a2c2accce332d0871fc77628cb328472e8a2a242d4c3aca849a10f59266879a40e6b12ea452b3d0714f461a1e321364987161a1d8a13655b152afd)
(br 97
(k 7 10 0xab2ec21f29498ad4f576791771307ea5d8a4b4fd4f48aa529ec3d2625a9eb15153f9294f494a7b1b5395d06d62cb4949554965e89ab444cf576871ea3d6ba10f2556887112ab4a67a08762d5c5587f43dee5af7)
(br 85
(k 5 7 0x224b1048cf52ac927a4b4e24953d4aaec36832487ab9767a254a39614f6668744dfac5)
(k 7 12 0xf744c630f77a8ad64cbc5393d3f58a3f453cf47bab5920ca4ab14f72c5964f48d5dd7c388f24a8f57b92d4f5632904322cf72c5973b0fe22ac14994e3f49ec4d8a23262cb44644bb165a6d588f527a4ee5ac515ac97ba7c29c36a4d5a0db333dca71fa5694e8b0fd9787f9da6c9362907038c96ba31436c665a122899e96144d071235556cbd7687))))
(br 145
(k 7 14 0xf715a9e84caecc327c47aadef250498bb2d536f7929131865abdd4244cf707f7ba74565622adef2d19f3d6289d9fc325ee931263dd8665a7d5b15156275451562c4f767cb58a4b55a05b5574ebdce24aa4ccb15667cb465ab64a2c40fec392bdc7bca5eb0916208f4932e7b19)
(br 148
(br 97
(k 6 8 0x9333cbb1fc3d6361fc938cbf4678fe3153d49c3c8ca2a83a1e24c53bd5928716b4994a2d62a849254f61ef7)
(k 7 13 0x14a9b1eac925abb0c5324c61426294a64ccd360a12eb14c9399191dca114ac532506266b165a7c9e9199689d9425d2958a3dd9212e4ab14f72c596ab2369d919969154651b51c2ea6cab5088cd1c4f61e8c8b18a97596cf07a95b258487ba852510e1b562c52b62a0c5296cb7e9e45da1c4b666b18c8c52b51915b2518afd4f61e93))
(k 7 11 0xb1122c533c24586f72ec30d9f1b1864999e7e8c327a33eca58a4c6189d49992cb049bdd86f592c3c1933d928c130cb111652b1452aee5b131ea14e3d6ae9d0c37b9766299f5d06d25d96ad928c5126f518b1315330e8e16cc11ee6d33d272596c24588ab6297632c7167865ac455b1496aec84ab2928e265b3c9e30cb1065cf58a930939e86d96aeccf328c321ccf1ea7e8879ea044393d58a4d4f19)))))))
(br 79
(br 154
(br 81
(br 123
(k 6 8 0x16145677013d48aa92889ea40512c31324751144afc1493d557238493b0b1224c7498a8bf2c4c922622c5)
(br 141
(k 6 10 0x224448ee969967aa7425e63658f52256eb109cab259a688896c7732d279488c9b4a694794927559f56232cf5648a3a5e7f9dc16d4b2d44494956cb25e9b92fadbd512c5)
(k 7 9 0x4ee031d10197c644045ba24c59bc542653a224c50c9628c5404cb44a762a4545bbd4a4997011562472d94b161327112628893162a1eab10b244a228cb165a2241974f91c6432cfa628cb44c553a3151905f62bd51518a9716e4bd1162a261333)))
(br 75
(k 7 11 0x678d67bc8c4bcf74f6227a9973319e43831a02890a194a95eec307d6787d7b897a7e8d9297bb3d42b50c50c6cf508948fd9f9ee2332f41e66a1499190e24492956d8a49c1c1c53a4258a4a527272d64a60ef7112628997b8a167c6d86bf0c628489998952323d6121fc3fbd5ee2332f99a0d9e1199f9ee8d88326693849b58ab1)
(k 7 10 0x464c51dc67a667ea14628ab5fbd43255661c9c2ad8a4cd6e4cc935fa2c27b2346c4accd6e6183d59e830838d88aca4419b666cb589fc7a9012ad9224d7e2ad8a1125b3d586f720233e363f81fc9d388fb497b91911701064c7602f74288cccd1b26619e9161bde2211b0ba18e7b3367a2c4cc9ea0e83678cf61bdd42b5)))
(br 81
(k 6 10 0x12d3d61288892ced494462a8d1621ea9d2c64a27444b04b1a4c6424d498ca22182898abf425291bd6128a831cce22247094444888d244d63e8ee922124894a3b8b13ed2452c464a42460c452ac5)
(k 7 12 0x9d3143fd2f60a9c60c9c3988517e2fe928e9fea13d433e7a33d7f11998c120ebf49a2c5f9861eac34e893a66bf4983696b195885a8c35f96319678266b1499873713f58a5a4253388c941871b979154451b4257e1b563492558a9716a1829393850a7697a3a22a84d24f591b053622a4b4f584c8d8af7)))
(br 93
(k 7 11 0x67c6c55c243de13231254c61e8e9253f509a4a4c2ac4db3e4624b3312383d4535315ff2d23a5599e3dc5159f079191b2367121e4d6368d14948e0e0c1accce369b7fbd4518a314751062b054683cccc61cc41dfe634383aa52c121e19dfe2fa243fd128d11d4483a96d82bf129529e526314469faf51079a866c3e1271558b12249a95671122368799192619a492446d1e49399a6d9f11)
(br 98
(k 7 9 0x11649b3c4b52eb10974ce2233d1643d26bf1fe8792f182ff48e1248cff0c6cf25a9e9fac188a9c8393b8792d8488988894c1d0f25e87c253aab030622bf13b60c3d2621ea55587bc264622224e12c148dfea3)
(k 7 11 0x7322c9d53887cf49abdc9d559233fc7baad46c910f28d335589b5884a60e9d10f7ea8d2628d1d1368eaadeebf04a52e7ba66b14d846d114dbfd4e3fd46116879eebf0f784a22252713f61ea7094c251a7ea8d26c115622d26156cd319361ea11b4cc9236c45369758883a227b88d87a4c8d91b07a98d2f3388a6d82cf)))))))))
(br 137
(br 93
(br 104
(br 73
(br 91
(k 6 8 0x4689faad12c50778f82fcfc17eaf1f55860c747ccf434bf55e952522360e47d2f7e844a2c9ecfdfea927e82a0e7c8ff3e51a2127cc7c124611b4912fcfd56ad)
(br 84
(k 6 10 0x23f43143378c157bdc57c1c51d3b8fc7451a0e23ef73794341d5f230be558eabda66224c1b78af8396506f3b974a0a25fb2f18e1bc4499eae06f8adec8ac646094144bf65e1d60eff)
(br 98
(k 7 11 0x5fd5d3f1f2870bf3b06f2a6bf3885f2a6bf2cca4234da129424f938a74be0be37a2c6d1e512ab28e979231ecc113af9a98c10f30503c8ba34d5d2af99eabc8c9292488cc1cb21ed07415234be121944114938c25f2ad07cd1d7e3e4918897cb1e3e17c670fa44b1e5ea3)
(br 126
(k 6 8 0x1a422d568911f5591f57be44bd16598653e4bf5191f1f259cf55e9917e5989557b04979fe25655d66ff2c85fd4d2b2cd3212a10e612649a1dcb32ccc5f29d)
(k 7 11 0xc70ad0daab3bc7c2ccf94e891bdcb3122f9569bc29b2947448be53abf2a63d98215b2926566af0af4a86d4c82ce53093e45b1bd5a7f0b32769d2ae3e08fc255b2928f053f8b31667cab4de2ac36a749488fca612ad2cebe8d0651666d1469e9f5322cc771867d0ee8d2767c8af3fc824cc36d1d7e714e82d8de7f28d5b19)))))
(br 87
(k 7 10 0x9901fb153a2a5332318a54d324951912240b1437bf53a4247909e4a55a910f2992424853d4cc6440a4227f692569fcf4b4d4d22c5919ec2e90f3f53a3f4a94887d4c8a3a53071075488362c8d2aab10f3f62a8e8ad9483bbf45d1164f4f63287b455233e4dead488879fa4b646431fc609f28b2ac83917919f2176c241cc13e69684a0d2ab7)
(br 143
(br 91
(k 7 11 0x10e2b71d2b6fd51a249198298a123f5f2305092b72d131514cf638b83faa43f8cea79fa343aa76558f9438874ec3daae7e146671fe2e950919f2a74692223a4c54996a8d121ec7ea5b170f73f4a9a42a47ead5122ae9fad4a9468ad4881ed46471827cc3c51c8ca091babaad2a77)
(br 85
(k 6 11 0x21f233e48a84a9dc73919f20e64fd5743cef230aea124e9de46f946d0c1de628a91243e46a90f94e9313e5234a89f9ed233e51a0bf231bd12c504a93a7706fa9a26622262a2744e9bdf2fd)
(k 7 10 0x3f5327f14e45d3a0f98ba9c7fa2eb34687cc5c234fd8ba9c46acd326f1454b62e13a96a9d663b91d15a7f17da2a344c94e1dca746c8e863fc2354e2b52d5187f96d2d4ec5d8a13d4ed3a4e53d4cacc968f99cc5dfa7b0fd7c8c13e6a62cc7ebe482a3a7ed1c569093898a7ea062e4fc7ea7e4f4fd7cd6416e8651a06763e4abacc4ee628aaa45693a4c552275f2c50ce60931262f94ebf5fe87)))
(br 150
(k 6 10 0x1fa549744167eab27ec3182838c141d8655cbc57d868b915979bc45556314f626462aae5e122469332f37c8c468a722ea9348a9378a3245571fa0de91aa4ab27aae69978549a67eb7)
(br 59
(k 7 11 0x14707f2355a54b0c4268e2a49d37c5c212ab9fadc11aab1224aade7f2328a2ad1a23484a763242552203091bd6e15255d3a6f7ecbc82a5e2a43f65e9faac7b5a9192a4519fcbfa388d04ec64f73f918a321e3f50e9d408abcbc4a9524555b3f0c151844cf5294a8552455a243154a46089fa1d131d54c3d6f3b)
(k 6 9 0x4f63246a645f87e97445ad6b2918b5244955baac559fe5b85f2dc4f56eff41846bfcb73f9592dca69fa8a9152ce7aff43aa47ca468a8b38d83f9ec40a1c43d12b7608872fdeea3))))))
(br 84
(br 86
(br 73
(k 7 13 0x4853322b4130c30ca6c24be752563dd0f458f921f538490f61ca4a98739ea6484884d35f259a343e495cbd2384843cfd865b1fe116ff8a9419184be625f1b465a5eaba2289958ff5982455792a8299a134748c98a127526423e8e4f5fe97a1df26f)
(br 91
(k 6 8 0x1332124f56b3f45c21c449fe2f1f0b5918de4ee1e7716a4a6123e53f539072773f2661bd0f94be516cb1f23e47c9be8292929849073e62eaf)
(k 7 11 0x25a343fa64458a715d1a0ff3d0fe4b4cb2c8f95e599f23e6221671f1222a73d4591a1673d4cb2dfe5044e9d447c5c1051232d668d090cf55e65a66466f06f3b8f98f9474b51f8b85a9dc5b9d85a8df312cc37be5fe42459cdc7c9bc839097ca765b88a1c1fe460fe8d1bc1125b9fa1e2225e21e7e5b12246c8c979bceec3)))
(br 98
(k 7 12 0x4444b29ca68ea2748923e462bc4b113118b9bc29c6f7f8898f9472baa6bfc8b9d88941d3d23244bf622870ea54c448899eb1c448899e93388cacde4f4790f9979bd1618f2f276129308b2f8fe116418fea548c6f10622546ff968871be224ad0720c2ea2526c315e295114387149883c252a2942fa4c5292a38abc7ec451645c959bd094786f27e84c4484a4d12ab)
(br 74
(br 158
(k 6 11 0x1112762590743bfc20ea1c84fda38486769499662930ff9f92921df2b7049ca511839317caac9187ca0e7ed1c32cc526474f913b21cd2659275f3f5fe9922207f65a6447a1dfe3e46932d6ea7)
(k 7 11 0x88a470908941e5e29e467f883bfc83ade2f2d0ff99887538529572b28f072262efd05bc5d233e43ba562bc9383ca51a2651f45c9988753a2e20e754cbfe5a24cb73fc87aac49a569929d178e824dff3311f43a9c3aa65fb310cb24cb73a84996e55a2cee4ed232222da1c1336da3a4c2664652aae563fd472c431d0946ca4499fe5ba760f25))
(br 68
(br 158
(k 7 11 0xf91e47c94596b70be3ca4c2eaac0b6ff0b711438cb5ba9c27f114389fc8c9fc45564456eb5065c3cff6387e9ff491ff2d25225b5f7fa46cb446560ce48d045d59450533989231f4440eb312468245b2df26f0f93b93f1bc16d0e2f8df0f2beff4993f3fe22c3)
(br 140
(k 6 11 0xff2524b5238492d04b478de4767f478b88d619dc6192d8b8fd476671116a37899cfd6ecb11d0de8d61a1293)
(k 7 12 0x21c43cecab45c3787eced0e4246f558438de61bfe5a5b14a474fda38b514d4756b230fd5aa2e84d1d5645c2ea2ca6a3a7ead56e4bc4b48f7b92d84c8cf925b173795d0db4d4752d619dc5a8de1bd6ecb12d29a96bde820be558f92bb2f379751611e37a361210e534bf0f3fc43a527c9bd8693)))
(k 7 12 0x21cee4ad1525729499b43a8ff0ee88c1c9b2d2571d2562dcab24e0e0de932acb73ba7457996b2a3a45cb57e965446660b532d16fd04b24d117ea3b333a88bcb51d948934b4979fefd8a8c32dcab15e3b9bc6184cd1cc33ca4d3a48c459174784ccf65a14e8d22ca6a3a1666f9ea6596ff08ea2c8d9f9f24cc98cb47eabe2eb727e3fe5ac30ea9492f23a7ed1d290be7c9673d4ca4ccb19)))))
(br 124
(br 98
(br 64
(k 6 9 0x8d05b2fcc317e8b49ab445d1f20acb0f6af46a9c3d82be8a8d0b637906fd8b888ab44cd172dbf50ea508b96cbf438c34986f20a3da9c7ec5d5e2a68724a53c145fc5e3e9d)
(k 7 12 0x9347d562555e8d1261c46b46a94619094aa746598e294cb45ab447c934e83f9264190f2529c439071712657a2d4a2bd0724a9d0bf88bf44594f3d4ab04439563f434a762e276120ab34a231712688b0cda28c16d0ea524c529334262249aad8e274cb0bf56a4d1689))
(br 140
(k 7 11 0x1fa234e2a522e24e6628f57147a5a7eabceca592a74529fe918fd274cd1fa65498cd3f529578cd65a647f8cd49996334fd5289fc5d331dd3a890559e8938aa2e18e30eae8f15e52d96992964a1129316e25e6f49b2e66ad)
(br 126
(k 6 9 0x23f5349a7a99059c7d3d4c99c24d3252a2c8f93b47e629d0a78f89d4466622c51e3ea71173398889244ab95e9908b7f956a70ff2dd3a6095f4bcff45cce7a95)
(br 91
(br 86
(k 7 11 0x23c23cee6f30c88921579968b08fd2c8d1bcfe30eae22c9e8afa2e52cb2131f8784f45c88a2e6689087a2d261bd5e1bc7fabe878de8b658af95e8fd2c8491fa5aae6f0a98a66fa0a130f3ba444ccb2849178f882a4c9eb2c92a2eaf2128bc7e96416464c4619173d879092748bc44275227732c51d2fa6a0a8babcde81)
(k 5 7 0x11aa50ee9d14a27b1f4ea244a64a4e82be0f296693315f5788955a2c1573f8f88b65a9e7a95))
(br 70
(k 7 10 0xaba749288b2469929e7a9506f4ec4c94e37b2c93988918de990de53a669da767a8923e45a2e47e121ef3142449ca69a29b29928458de4c95455a775d9e92f14f234ee2aad15e4ad4e20eff2bd665154d266539333d44857cc50514a2950e47dfe295572514e4388fa65fe29d1155cf52a4a494d3409959c8e532514e43899c45564445389145b2dfe43d3337cf437a122ce3e2466f57c555b5f)
(k 7 11 0x264a51824590e4989366a5447e2e16d8620449afc659bd164549922a811862cccb444de898482da231721c6f30cf2ad049b354d9896f4bd1f0ab28e934eafe4a32c43d3398a422fe529306f4894a9d8ab212bf1bd2624c9d54c489de3e1d6232508b12252c95093b86f0de8b0ef0949c555a71))))))
(br 99
(br 98
(k 7 9 0x3fd128710944a4c32c23596ff40a9c29d1a246cb37865a447919688a250ead0fe2348b11689444de1e44ee22894383e86f1f9e452494d74de8949a948382fa56464b497a46935288484f1be2e690de9322e4592d848611b48b9fc4512ab)
(br 126
(k 6 9 0x8bad48ca02a522e5285256a4ee2ea5438a4abaa54988b116b555a243fe7a9690113b7f957318f889464599133d4052699)
(br 140
(k 7 10 0x22e81222ab13b28e408fb252470949ac4558891c50e409111127fd2424acb7fa2e8146ab48b96a46879458619f4619c5264552d0ce9f917491868144a947f8ff9683694a4f51238cbd2328e61bfd264ed2f48c80837ab490994899ebfd9699)
(k 7 11 0x2229da1c212b1599234054a9311156b0c585074f52a27e7ba1296cc49f911aecf512295111bc2d8ee39aac0ff491e4812db0d5a8d107255562ad6a4b4cb0b3a9a4d3230c968a6aba96a24eeab0bf21a1c929014965e889254053249652935288ba2294a768725284a5a4263e88aac94a5a0f245d95291168988b0d5a71))))
(br 89
(br 126
(k 6 10 0x25444a949918244932930a49652a8c853926438df3d0934588316d4e274df494491f4cbfc2231f449118c89cc7c37abe0317)
(br 140
(k 7 10 0x4448489fcce76930de4249957865c249924e7f2313f88837a1e9965911102438871bd32cb5a88d0fa3895a9314a2055a4e859468fc5295a2b47d58a1c499969ea664aff07b378a5202bf27eff9da5a4fd3388899052c051a165214c9214e9ed5f17)
(br 70
(k 7 10 0x4142d63f3b1058f85a94f052667f23040a0b012b5258f8ad2d27b0ad3dd155f1714a88892c1529498cb2bc92a033f24c6f919112672d089368994a843da559264b33f7f82665b3113294c94a295f018b853c8c94c5c3c8939fa5a48d17579648b92d3050e415271f08fa1cfa2254eff0893d996ab9be935f)
(k 7 13 0x22c3354e2b692378c11e5094ac8c58888a9d1256845a7e895282da12889ed2b170fa52860964829e5094a909212b156a4c9d89d09fc050f425254e93b4a52a7b24a84a4c40642999193f2953b0ee84c7d110993dabe2e71))))
(br 139
(br 74
(br 91
(k 7 11 0x1ec989fa670fd259067f27284ab484848e72949e50956884a3484ab4b0cb4fd44c443c89f9ff2d3f5124fcfd2532d839a497a3e182306131fa591f23b010fe48c267e77182918a5306c2569232ac7ea0e0eaf)
(k 7 12 0x44484a227b2764263e578ad889c49d90988901415252b63e5794927f2507930491c263e424a4a262257d143da52424898894a525ff2dafa3460896a23332231f4488180bf43fe5a4e5098895e4260e21ca52ac1e54a519ed7e1fa4e9ec7e93a872ad12c5))
(br 64
(br 87
(k 6 11 0x7ea941c55a212ad469fa1453fab48d274fd8c84ec643bbf483a328d808ad1454693a7ec64236027ece58a7b0c5838fd2763252c6f47c8fc255ab7)
(k 7 11 0x11a7e8de3fdbc27632212ad5bcfc5b8b74e8cd2dc97bf54b011199f85bcfc1ecb79f97e9d808c127e3f9197f97ea51199f8897f97e9d34cec1fc82a342949d80adcc5272fd448c55f89fc145b8f70956c7c3f632112225faa562852adcc54648b1394696e2963279162524c52c95544a333f0b13d8b744c255b11))
(k 7 10 0x464890895b94ac51123fd323fcbf4e85bbfc7f52cec0ab44d1c3786f44add3a06fa4d1c4fe9294add5a4a4a5c64fd296a4c054a7711222556464c525a7ea254a20e529e49b97e558de8956c44568949ec94adc17f393db15222fcad1bd32608ab123013f47e87962c854aaf)))
(br 144
(k 7 10 0x7116a4e94a43d5ab714a43caf0decb48b14389fa5bc745a94a1c4b7568a562c444e94a1e55a7e89915a9313a5690115b3d4cb2e32ff11620e9949899918a524c2b5014cc8c4751139a46ab3893b2ac53a0e52bfc8091f4f5fe997e8ff2ac83a46592467f9e58a4fd2522294894c1cf28b19619a6534a9d6e95)
(k 7 11 0x1494b443e5325079264c14795e1829313253c8e1e196997fcf45264a96c244f53334860a4c274a7a4bfcb21568b07b7f956a74487fcf532fd14e3fca51fea7438ff3d8af0b2c11e457a2d262255625e8782db055e17e97b053a9325a88aae12c5))))))))
(br 101
(br 124
(br 98
(br 87
(k 6 11 0xe29f045cf64a53a8447dfa27cb72ae7a9508f92a6f08295a0e7da08ab1bcb720411f91a8e5b30a84c9928409ed4e8d0919bcb7469252622aa2c7d4253ead)
(br 99
(k 6 8 0x8b4148c820a367aa109e9bd09499254fd094faa4539161fea34382dcfc979379da2d094fab44990a4cc7d29d1a1ee7d223330fa56c2512ab)
(k 7 11 0x2129f1862548f558a71fc670ce30e7f3d425270f14e61956f727e4f53b8784ecbb3f4f8a3a6e9f27b5f13d3fbdc1c53e224fe2fcfc4c5fa3269a3267b0f61a2c22d1a1168d508a12661267d87a3e790fb090898f91ef75588b09f44b0c4251218655bde9a6d08b61bf55230c43bdc791f49b8931929fa58c387a2c448873cc255aa3)))
(br 123
(k 6 10 0xab0458ff51a34499257f9867f56d0c4ed5a15b31037a9c9956cf456c95fe534499164c45d44cf443d263fc8a85f9ec3d164a44c9e4fe131a693dafa528b37ab58606f4a8c344cf556a9)
(br 83
(k 7 13 0x2dcc30fd2b48d24610ac32de7f3d33a1227aad0679e93d48add9b0f0b79782267acd2b67e27ab787a2c4641950f49aa41ff0f45a355a42586a31194c8fd509192328d28efd27f3d54846bfc54a7c4492246aad5ac70a2ca53d087d7e7aa919a58d3d4551a56c6646af)
(k 7 12 0xcd16e1bd0954c3c26e87a2d0956a8c59892a848942552c70a1639520a163accb71314aaa67a2a42a612a356849a66b3212a9212a31527eb1d131f09984f96f470e2934589361c6422cc39ea255222ca327e3fd16c70de5babc51b0d421335ba2c84916c7212a30ce43d1629687a2c8fc25469308b5095e1867928546488579bc8b122c324709549fd5b15))))
(br 99
(br 127
(k 7 11 0x92a849ea02990a6a254e4cad41b52659ac42654e588458df498a92d4c5257bab421ca3a656210e7f2656a16b4d0814867a9953c642854e112a75abf427c938a8897b96a12ab13dd32204890897bd344c5257b8ad8a88905544cf4ada19311133d7e9d44c5ee2ce7a9953aa4224fa56893548794644fab4a9928ad27a691313a92b4f4ada6aa4a6c654ec5)
(br 145
(k 7 10 0x13f1f1fcb113ea711527f3d87a4c27aa787887a24775593f1013cc3d0949d0c8089ec05325a90153915406132724a19b3f53819b3fa6c0613190f25695e5585495a559e4a3abcde1fc2a4da9392836d3427aa94a4df0f15f055384792aa70fa4495a9f16254a4c47d120de8949aae12c5)
(br 85
(k 7 10 0x23e8915ab341c7bc748fc14b1a0e1131f3dca79fc44629123dc3eb16b22673f2d6222243e8a9465330f49cec828f27b8a91fb119f91557d1c2b4da21288cfd121019f9b449c1c96a7e53612899390715a404e26d26684a26332f)
(k 7 11 0x9fac4b511f7eacc58a320dead62cbc3693b1474ecfb1512f93a32424791bd8a6d13319b098c90962a25624bd3b06f979199d9b443e124bcde895493f47d0f0df4759a4c476020dac5988464c597c251225e2526f2855ec52b48ca12b1212a98a9014a45888b4cd8aa5cec9997b37cbe0e9f))))
(br 89
(br 159
(k 7 10 0x13dafaac1533dafb0c27453cf6beb723244a3e8abf49e8b54485b92655cce33011124f54e2a5631114e3349eaa5264f50916c53a126696b013f8a72029d27d5f23018d527f1cc43a2c548a73fac67a4ec53ad41fc9329cc6a98a88b26453916cd1024690e4cad602ff)
(br 144
(k 6 9 0x4042debe8ac3caf93d186ad5b95f8393d41e032914e58c4457d3a5185a9274cc055e24e29ebf3d15d49d5f9ec061f232321526f8d919277154061eff)
(k 7 13 0x58a7ca3bfc0fd2a6beff48d4e99a2a09d49c6448d4e2748b49aa6530f0a94654eaf09330e5248ccd212a34f880a5327af853a547d246415095b90954923668ab5a89f48d46891465a91148e12ad8f9250a937c6dfe4049d2022d49f4e852ebe93cf51953c8d5f49)))
(br 84
(br 159
(br 85
(k 5 6 0x25439a4cb112647b142dd112d4e68911223e22f7)
(br 97
(k 6 10 0x1127f04f458ff3309328e7fa251610f22c8e98dfe8908d26e637fab4ff151113f91145b147f87f17d262251115a4b53144bfd16f7)
(k 7 10 0x1ee632643a93211262bdcc6a712f8487fc3cf75387fbdc235ff15222c5458951eead4ca4c24663539328485698b095793d1ff152be88b15169f056c7c88cce121238a9627f5a83887f24d5a24c6321f3b44c55164f487a467fd344991654cb1399d44bd1d48cad8a8398fea1102ad2547ea1e899e98d4eb7)))
(br 144
(k 6 10 0x13d13dafbdc8f8a713d428fec36293d0de1446f4cab4534dec57bbfc3de7618c2b5173b7fc54558dea38f716e7f13e5b9868baf95f15eab889ff07146578358fe4995f53cf61f23)
(k 7 12 0x8d9074595ec515a43e4613e57916c5839112be7ea9a29a7ea9e36ff43d133d062abe0e1170748c8929c425463985d4588b425129387ca422d3e55845a7c2f8df0f61ccc06f45b0e1e8e8539270f918af0464be8b49c3e5f150894755623aa6cc5fef7)))
(br 144
(k 7 9 0x29c3354e7b0b7539ff3116207f5bcf54e4f58b230c55596e2acb757c1c30cf213358cfc9d6682b5ff193f464962c55185687d62d052557a7c4fe02405fa4056e3dcc541e2243d1518a57d6f079488a93a21d4eb507f22aa75abf48a89d80addfe8b)
(k 6 10 0x20ac5266939274e98aad08d569195882c62a7d2124dd232acfa8925e22d1ba3a666d62a8c568e25888adbc3dd1d8aaf0a75195e28f05939fa1ed230e67ba1eab15691a8c558630866f91abd8a95))))))
(br 85
(br 99
(br 98
(br 68
(k 7 12 0x47d3b13b45dac4ed170742421c6f4985fdac45a9676f91a21f519282fd3c933126d19f84991c4995c6f45a5a25a9384cbc378a3bf52d52c5c214fa9693f4b62e4f4794fd2d688469cca327c87a2a932dab2cb6132309fcf52d9992d8b8a3bf4ad458b6a92ad2469fcb61311)
(br 82
(k 6 10 0x7915e141939bc4bc92be672496467d3ca4c15ea6a4a8c9f4f268a347c8d1548933ca1c5091907ed1d5e531ef072b4f28b)
(br 124
(k 6 10 0x578be7d15f0746407139ac7238f838c7d26d10f2ad10e3f53d4286d49aa424dfa117070ced1468792343ca2d5aa1)
(k 7 12 0xd32950a2c4587968a3442a2a378852368e8889511f4b5a28d919449d83451a45c1ed64568e47c68cec1a5a22848d8ad1e0a2b48d117078ba221a2a120e9ea54688f28d9197c48d2a41d234988f9294bd234986948e5a9512d349264c63e8d6888717e83a544fd0f8c86f8383cc95095fa4d622144b5a29521237a4d526d))))
(br 126
(k 7 10 0x444f90889548b44cbc9ea624c4b307d9ca62f96887ccf446b454e27245e5b5b23a29e233f0992963b310689e6729ea62f944c7c6887cb447ca9d422631d2832f0d10b568a7b5d97a2d1315053a84af47e2e1444fd326d1493e92aa5282504f22834945a265f01)
(br 140
(k 6 8 0x9fb0d334244cd4235c0484a2e224d6a395951d1199ac436a122266643c95ccc5f95ed1948d125e39809474bc549432542427e6d52952d18aa4c3e5119fa1e1624c9b4a50aa9691684a265ea7)
(br 147
(k 7 12 0xf91f32f4fd094b51f131344b3829f217ea0d24a699b31089a0cf48486f968a557b46521f4892845094a2bd52d18aa4c9691f8493d2227cc7d0fa192db5866a853d222ad11a45b44a68ad96a7a8997a9c499070f242acd424f52a4b496a4694cf5122128924442512489555ab10af94a2a3450782857a7f2314944cbe7a22ea0a149122ea11c59b01)
(k 7 12 0x43e57294f5074a94268a4c83ac4285ee4745341e7e0a37bcee1e424b58fa249f856c263e254890fa45a840fe3ed1498d111268a0c68a2d4e13fa49f2ad15d4b5a22230956c7c2cc8984836d75f226307346522947ca8452b462a9308d4b51247d115692d68a9c68aba1a32f4fcafa692341d9b01388950dea13444fe2a23ad11a3098fa244aac55343)))))
(br 87
(br 104
(k 7 10 0x7ea443f4ea991235ba54a51293e87c9f532548fd2dcf94a88a9f54a9314a24e4e1474724e321271547c8fbe5fa2b21c4a5a3c64fd2456a0918a87d8fbf4a964a744592620d420b6459f54a3f4519fa3f65e87a2e6b24d3a4248f92d8493d4b4a3230a94a4de84c1c4ea7a47dfaf92952ac5)
(br 124
(k 6 11 0x266327d0cd2de7a9519a5b8bf8a81dd2ab72fe3e9d19249d9af708b254fa2949320e529267121295071829ee8b0c28b916a14689f28245e9a9286f9eaa53a2b627b53499bc24ce2aea2c8fc5dfac5)
(k 7 11 0x5a9924745a9231790c043ebdc83883d14fd5087928cfd529110fd1f4f2a590b1426451a4248632b13e8b150880c84fd648b108d4864a1ed078ba858a9f12145e4e7e9432428bc9cfd6690141c80c5d6e1291e50995c8c8b87995a94aca524a6428b92d45e130762a542553a6484ac1c4a94b2b27a4860e95c945292f4460e8b13b091077ec5d8aa9)))
(br 81
(br 124
(br 123
(k 5 7 0x2a4c915f54cfabf142478c922456a7b114f9112857e1123ea7e3ec5)
(k 7 11 0x22d091fa5b99284c7c84a3212a6d5b8ad2dcbf8a85f96e7919a3e95b098fa4c46868c7cc31a2c97e91f23e952856e9d0d122e1e9988b8885922f4b1164eccd421130f0d11f48b978691f61e594987d274226669393197a1e8b4291522456a67111295961e18c22d13414ad1597a4e1254c2fc5c8b8fa2548d1f5a2670c94f8a54c47d68a74448d1468d14e84fa24d13e8891129f56c263ec5))
(br 104
(k 7 11 0x123424c92a45a94964bf497a1e84adc3f4b74487ea2c44c6e770117e468b525a50afc454eec97ea745f8bf43c5fcb4d222451cf644afc5ba470f50b14628b20634558a5f8496f4bc84d5c0fa36a2d0982c9d7e9304ea1e897e89194a895a8892a454d1745512fd6489512a254da9308dd74ee4b51b426a68ba256e1131b07b2266221e5f91d4c9f45d8b1f)
(k 7 13 0xfd2b4b11117e98664a24f70851f5620f791a144b6131144b147e9921924494a8b1f44b5130962a54878f764852a2cc30db0962aa45b952628b70bf80bf63a3dcc5888315530f18af791c842a56215b45a24a510a9f2b6bf14d22d092fc42a7e8e0a944a568f27cbfadc9d8a27c7e98abf1fa50c9e02315010a962a944f92a535194b5116289d1925ba2e024b51184a26664b5092942258b3111291d2e3f17)))
(br 69
(br 123
(k 5 7 0x50afc9891156b35f32711264aa4284528999a5933b445f2c5)
(br 98
(k 7 10 0x24cda24df25922e4f4bf7c9a42524a6127c9c526d12664cc9992b87cecd21fb173e50a89117999299088b9a5fa4ee1e24c999bdf2a12224fdf24b442a133fa29113e6424b49da5b0713b4ebe49ec46663e4448bb3b8794713b24e6234be424ce2594d25f0ba4c68e3e52688a244c5193486f44a95faa9)
(br 73
(k 6 10 0xc9334334d193cbc6490966cfc254895496564c3c24f0790838ccc97c9cfd689211fad136837c1cb7598b749d157c86d2525bacc5bbe59abf)
(br 83
(k 5 7 0x21eb70d17eb242b42793d9fa2622b52222b44aa7a49d5b1164942cd)
(k 7 12 0x276d116623a5d61887868c767f3b4b56ea91923456a13d130125e3f4a51fac99f8c92de1e0a19493e3265f270d17e8b780cfc9dc3cae2147e92111744bf50b3f25e94c9c4857e0d12d6325bc04fd9fcec9082fbf586243193f57ea1a3895224bf0b744844b0c22632225fabf324b72d0fa4a94a2dcbf598b707ea869396c4f8bafd128519a13c5f1bd860731922efd5fa86669d)))))
(br 123
(k 6 8 0xc50a148d119392162a7c324afaa6bf9384f52a56c9d9a4f45f9258f9b44f48942a7d8af912b8ea7a285862566f23c4e861a169a284699ebe49ec458aa9)
(br 135
(br 84
(k 6 10 0x13f099b0d420eed19da74b121202f9ce7a9564a4c61868c8d4209ed05f2959bc4ec25269db144a9429e8f94493f2473d6289ea249d18a9e93b2327e4ec75a31f)
(br 104
(k 5 8 0x29d1a27eb744c7c5f9924ec91966a72b29dccc98a46c550846d0d273f439b163e9d)
(k 7 12 0xb7246273234a53b95b142de42cd091a854e0a1254f267498a72256a23f5323e236535f18633cec3891b2310949813d12a747ce6494a790add3ab315a2d8e64248515b1f53830dfa5b92b2858b391154f64e5bc8c44942505310ee98d0ce2468c37e8c38c884a4c9ea558a5b22a324b79e8a74258a3242854e99adcc5b28c5166b78f9cd3af9)))
(br 141
(k 6 12 0x285a3270465272dd66285a29da3afc152b7215fa2ccd1828b1316233f044b460a19ab388c7c628c554cbc6296e3f59a2d48c8997e96e9d5991d05d7ecbc2363eb5688345fb2f1a31f2c497b155267)
(k 7 10 0x4ad1732495b148f98a154c564a7c508bf20b1f5bacc286be4cd9227d8a5f95f314b78fbe4598c93167e1227ecb53e24d7e2bef98fb4450899a3f0944841d3a956484fca51f688449265f12b449bc9f62aa44f8895488947da2b5))))))))
(br 97
(br 99
(br 69
(k 6 10 0x3464e2247d4bc44c3e32a507d3444b64e4b632895283fcfe775690521c28cc68950c544a54a132a54990f27cff27a474ff45e328950c0434489529113fc711fd5af7)
(br 53
(k 7 11 0x4b4518894f94ec110145512404f29696a29d5a12946a8c8aa02a529d8319093608c153a02fd13e2261e1fe3fd26d12b494a767ca1e4b53b43e5e4b5fe898a851bfd2f27d4e1f27fa534b0a387cedeea9)
(k 7 12 0x276a51faa12a487a33294986d0a17ea328511a42926a90fa305fa5491aa353cac4fa1e43c51bfc60a5a7f08cca54a10f3f4b55220c3aa84891467d60a4e2a3fd3f1194f5ff2d0fd3aa0a948949a49f1fa759eb054e126a514a44a84498fd50b060225b4d4a5ee27d2f43c2a50e43d464653e14268bf460c6487aa52630454cfcff153de765b)))
(br 123
(br 84
(k 7 10 0x1dc4f9473b568856282767a89051cf50ac50ee49ab5f21469f0ee10e77293fda26b1426295a27c53506ff68c6c41d4262850a7715568893fd1111288d0d079f824ca53f848a432d37d7d0f08dd262aff6889eb1443e7a88a244ec2698cff9ea8421e651bd2621f3b4a54288ab5f28b)
(k 7 11 0x25288ab4711172714645b1417e4495a7f4e946274a52842fc6f494e2ad4582fcfaa32741bcbf1fd2688ab42fcf627516a19385f8bf4593f3b0d24490a50a8d8af91274f90e22c93a7e523e47f9f2a74287f04fca4f938a9526234c55081fe769324ea7608bf09d2957e4edf27f10f27e528d05090b3b7cb1546d1))
(br 81
(br 104
(br 135
(k 5 7 0x13145b143067a8927a2762a8518a2529da745ba26661ed4ea1)
(k 7 12 0x4ec7c9fa24a949a4854b62f4b1053e482a4d168bcdc3b90a3d89349c23d2d175f11214b013b82a513153150a2af3b11a4252d328fb290c193c15269f27649d16292abc6445c9cfd2d8a7454c50c199bf4aba6709af92b1476294f1b9b92b10535b15012132791cbc848b73f47f08b46d6e898a889296021f47f142fd4e891094be505499f48525224df224e0a890937c90a55d1b3da858abf))
(br 124
(k 7 11 0x22cc18c9f427d0f42552ad2120faa160a9c528c13e854cf51210954a4d5a2569d99c879128b30543150bf1269f8c91921512568bf3f4b750a7443cbf458bf4e8898889d10f0fabf4590f424da8902bafe5643cbf459e452d0f458f284aa52626e6516d0f424792750a133319e49d093878935fa2d42c5)
(k 7 10 0x9349d193f444896a12894990ac522a1830f3fd421fe87c8d4e4bcff22a246a194c3d1210a9f2470f10a44bfd8aa903c9fca956894a74a7049c3cff45c55420fa45a4c4757e2ddfe772860244464a7c48e1e1e51b7faa58b2105f93e54a135b628a18084797e3fd522153ec50fe7e8bf9d8bf50c069618b2d284809114b58aa5050a053a9692d4461240516892024451250b066717)))
(br 69
(br 98
(k 7 9 0x5f88942c5cf922e21f294144090538be526ad0891a6524b62ea522e829210df337c8f9878874a50545c909fa87be57ea12be57cce83841b465e41c37cbe4e4452f8d87ea0c83c5cb2912a193b83be4968879e9fb119f8f90b5d35f294a847ca521262ebe4c99ecee1ea9)
(br 128
(k 5 7 0x4a51746d4b05bacd3a45d213454b3b1fe908a549da29317e7f8ff2fe2e232204695fa7642a1)
(br 138
(k 7 11 0x3e87d68a94ad1f24b47f8ba776892d56aa40baff1f287cec3f92f9993f7fcb552891124cda2464829fe9d9f2893482a4f9998a987a247e952d142a741f53a1f4893454a3442c9f2913255a0ca484ba3fd66d120e979fe938879f8591f36587ab43fe7a4bcf9938799f89ecee1e8954a4c1755251c8c9fa1bcfd10237c3d524cd0f2a4fd7ca1d054e843d528711a7ec1526a1)
(k 7 12 0x27c44aa4224de2d7074f97f27165284ad225530f107969420de6b0fa525213e4e2bf09168cb40de935fa864e0fa5955a93126a1879192244bc716895a4bd2945cff448b32fc8ba24d32d0b32797e3e82a63aaa974549f33d448f9152235faff68a145f8fa2ccbf6885b9b45facc5f8df07286648def956a4c16b072fc8d24c6f9488f2fc2797e8120eff8b8c11fa54c1cf943a86669d))))
(br 63
(br 141
(k 6 10 0x1494493e112a760844a32ff293054a4448fd464b73b4eacc22aff4a63229aff1fe88cfd124455a10aff27f1162aa48aa0a27aa6a1529416929689f294a927676d1)
(br 61
(k 5 7 0x538892b53af90a742b442b4890ad224d19dc3d3ab3)
(k 7 13 0x15a44a7c56be4949f27fa2ed11a2344f94a6ae41529a48893465ab34e8b314af90ff539174a54ad16082ce421c489314ad7cd5c7fd2491a528b9ff2d5483f5666889ec65f29d13f33aa468857cce224d11fa75660ad4eacd3f54c3e765b13e3fd6668859a769d13ec17c8851a23fc46add532d4462e4a5211524ec5c82b446093af912945e922531720a94b465b4b938b30b76883496e9d59cee1e6b)))
(k 7 11 0x7e96e5fa744bcff53b44979fe21d3a4bd8a10644cbcff53aa43155216668a669d1a23e4a93467aa7152c5428c513a6895257256599a27cccc3e4d1608599131b54a9d4230423329596969d87cd2c8cced82b30b3a5a56a94987c9a2a11a2a71421928724e7614287142a76891540446527291054a5424a527650f63f47cc65273b59a7425299a849db14894389f86f3fe36a15393f49aa4b70f))))))
(br 89
(br 91
(br 69
(k 7 10 0x4fc4eafc53a3622666ff112296020df5f252bf4e9dc4fdfe999052669fbfe2a94cb44fe7b1114a0d34b548a521e43d0aa9448bf43c8d2143351d448d29527e87a960243c4093334afd3b3b079445054a6be4544c51b012bf337f92905d94b049d5f88aa0290cee1e93)
(br 81
(k 7 12 0x52c5093b99a74b109d4a9422529d7c8b147d018b98446d0f2fc13a469ee968dc7d1309042cf4ca8c89e9131f3fd0f3d887bfe36a714a215422fd0f1829692d35d7c87cec2a69dc3cd609a7e99d5743cf64f5058dc7d1227a69034cee1e8fa34a58090f1124291b5091b46c7d4ed1)
(br 141
(k 6 10 0x854fac41cd12a70fe4a9422147fa0a949293fa85a223e88a249513da99a2852325267a215a2a153b042531f3787fa7694a25a244487ca487bfd4ea91fe9d8bf43e52424424fe7ed260a9d)
(k 7 11 0x42912a72a41126f47c92a2ea13da74bd929a592511250a9c82c244a697174e850a9d09203176091f22e1be4a68d6c9ea2a949294163f4b3586311742dad3b999fc6895b4987cd4d2356c4a552d18f89307f538a168b044a6ae508494ada5ca5058fa74f6346770f))))
(br 73
(br 99
(k 6 10 0x24e4ae335717f430a1cf5193465282a572311695bfc0b6ff4cc7f95ed11578aa66455a3078c8459a3157e83fe321f57f2515e9483f8fb442fd0f8aa2e873b)
(br 87
(br 157
(k 6 11 0x9496d433f47c8438aa3e1f3192a69725119a5a6441487ca48cc04f652d0f83a2c13b012d8274ad8aa7b5722b0707916cfa4ec0632549014f5fad1)
(k 7 11 0x4acd1b187ba5ca47c893be53251521232ad88c96e57571093dc9c334f9ab9193dd2e5250c2b5f2959a32782d1c839a227a99345524a4949334b8c8c924e8c93d464ada5ca46095b0524e8ca64d13d856a7a4f51980d3493c142b6b650d272a454ab519a58a946657292524a632252ad2764e54b44b723))
(k 7 10 0x304a91333b0f94ad9a608538df29548cd305fe119609f6765b0cd306528287cb042323f41d827d9d93b688cd19a60c944a59b09344f67f24e9f905445653f89fc6494a0a88c9d7e0bf83cfc7e8f683c3e764dd3343c879ec7ea0299c1dfe8b)))
(br 127
(br 141
(k 7 10 0x21ea14442757f490a53f94e4ec994eb441a2a79e84e94f49276d18a868ce468cf45a89d68cee03190a14eca4c7d122654929289464d10c95a99b3d53889285054ec9905b9d932d14ebf4538de18c3fcec4ea65a2a9)
(k 7 12 0x1072dcec4060e3342c89d29d0b1510a9dc04f612d45c994ea770799a2c1164ea9cf653499ab813ad13f8fc3453a45850a024eb44fe7b9dc3c8c83e96b154067608b2d62a80cee1e1fa4b21c5492d275fb2b07ca92897ecee66a300d15094a51c54b6890a128c998c89954ac67611d4f52d54ac65628c9dc548cc0516c7))
(br 139
(br 128
(k 7 11 0xc71024a90746abc51a7c518fd8f8fd49d5e6b0de5f86f2fe9241d5e8b1193f97e27cbf1427f518fd232a10a13f9fabf939192344e91a7ece52707ec9d7e68d6c6891d2745093a52b36329388c8b2cd46d2d5e7b1fa1fcbf4584487f68bf5192fd462329f07fa59ed5f3b)
(k 7 11 0x1ac20a96d2d1a54860cec7b7ea8c7eb1c22d425ae5a88893a7c1f48d8c9a2af9486152c8911a0f74b7eb463ea72320f6a14b64e52d2b24e9f14b689ed5e1ec46a8c25a9c9eda2fd8f91941c45afc2327ea8cb69f99a7412d1fd82669ee4e13f27465462a5274658eb1))
(br 145
(k 7 10 0x13d8f9422a48fa75a30f14e464d14e883a749935abc53a1ec7068a74939ad5e454a5aaf1906b68c9d469f09d538f93f8892747f13aa78789d10164a9d5e2971f09d8f8d153901304ff0f1424f4d1539014a49da1ed14eabe860d180825255a5b453a264b1af6a5d7d3f53abe324a49922a80c244e94980ad4525123363252426642a49f2af9ea9e4e7b)
(br 79
(k 7 11 0x1824a4f94ec9c9da0e44529304f64a53b274204828fd106765d68a22c18d9fc344b644494842a75f288d1e32404274899d84493b3b68c7dfa05b4ebe51154e4ea31421f2205fb3b688cd253192347ea321f4fd68cee0220a94c9d191fa0b67ecedf251c7f0fb2794b453aaf)
(k 6 10 0xad102b52a431d166896aa118e5a8f968a9443d46638b531c12d1aa307f5a98e3444b51bf4a98fa244587f6083fb4547010c78c952b1)))))))
(br 139
(br 98
(br 165
(k 7 12 0x12d4ed230f94692c7f8ff47d4a47c46552ff6087f3fc344ad25c7df2870bf2bd162bcd6b7125368ea3044ecad368d6a548e5a25a84a24f9428c13e4529f26b57a7c464892b4508828494d3494ad13f8f97f856c7ca3a153e11c3e63e4f14220a12534d2529fd7e464652fc7cab43295a9f13a968912149da6b455e7b)
(k 7 11 0x1ad3f2b08531a2c9c93e7c89d2447ca15a27b0af1129f2fd160d69f21e564e52d13e3fd0623caf27cff2ddbe76c715b2bc2fd168512d445233596d3e1175f48caf0b69f0854268e21509adafcf72711625a5b4f96e0854fa2c4f86096b44cb5117fcac962247c9114f84f9132d293117f97f2b13e536be4acad9b8b63257e8b3184f94afd4b4969823f5128c87f27da28311e4f8897f96c45afe7733))
(br 128
(k 7 9 0xb52bca5b046095e8d3441fd7e4e491abe0b270bf9d95e91857a771d608a5b04bf296c7a6c64458535128b08b305063057f3b998af2fe4eb708b5f86b17e8b5b89395ebf3d8b72fc1949535abd4a29c7b2929dc6582fd)
(k 7 12 0x96b2445a12b51191fe8945adc5b91d7f850912ff2de5a1fa8946622c10fd5f84fafc345fa8cb044aade5a1f2c111aff2dd4216e60bf6769d1425f95e2be12254a15b86396ea14443e4d13dabd4f291527e96e274f63f460ccc7ea76760f6d112a3f5a2c11a23451a2fca15b87ca84d17ea74608c1468c725a8eb055206b96a0b4925a8eb456e5245bce5fa89a5c7c2dd421fd5a3fe32b1)))
(br 124
(br 98
(br 157
(k 7 9 0x2568c8952757e27c4fd2c4fbdca72503dafdee21c57a4cf216c8d15e7b0b6870f24652b2d86331d7e93609f44bd0f438852bd3e52cbf4bc2fe97370ad4c43ea2682284a90fa98a26bb0f49a2c5787f18ebf0fa254d23cabd26274c13dc428faaf4f8f714ac10fe9f05796e9615e5baba4c1fc9f6094b578aba9aae95b157b9ee6ed1)
(br 69
(k 6 10 0x52c3aa0aaf0ea5be0abf2221ed5e1d42c9130549a7c3255e44487a850e1e4579f53707957c3ca68ae9f4699487d828eabf49cbc5fa1e43d0a21e22214952355eb7)
(br 149
(k 6 10 0x429a2af21e8703da9d4288bfc42622424d11f55e9f0792bc3687931a962cb04fa0ea368fac15389f20abf129414fa42abda24bd4721c0bfa3d5edb290af43e465265e49c4f97f57a3c161293)
(k 7 10 0x893458f2f25e57c8c63a130f0af68adc3e9a29f10503ec958f47498609f5fe4942255b093453e0ea3ea463456eaf03ed1d3e2bc9f3fcea27cd182a4cd74b1fe47cff1fe3dd098f8a72155f233182fd827d0a12bd1f31a9c56c2424d7e48d5e3dc9e9fb4b8fb46a61f42751256c24428652bc85a3882a4caf27a8591b453e7b))))
(br 91
(k 6 8 0x25229e7a95212891265793d3f48d8fb442261218d4e2469bc54a5a1e57ca446a7a4c5397ec7da27b13d12657ca52a12a5fa4da24152924e3fe6749445128b)
(br 95
(k 6 10 0x7ebfc276327ea7c2eef79d845d1ca0a2b2f938891f4297473e95b2514d514fad113a5095a4bc3ed1da3158c94125ed12a668c7dfa93)
(br 96
(k 7 11 0x24cfe18e95bdc93468a7091c956b8a92f4ee66938c9f42349d9291f27c46882d1d23939527ea4e7a950f79d8468fe4e94f233d8fd3dc4cc8b46c548ca75fe494771fb2b08d3f4d2494a720cf453a662349d1768f19147938a3c55fa8c9f526a113a3f8a713a3fced0e3dc3ba753e1432713a22b2f3ec6426f2f47d4212a3ecbcb6fd12f949058fa3526d1)
(k 5 8 0x48c92a7a22d098aa3423f3142526a956b240fad149853a355a28484a2453ab552c7)))))
(br 104
(br 145
(k 7 14 0x498f6af80c64276c97b83dd09afc7c9f5a91f079225269f60a34225290791de7635bdd3ea90be31e3e1052d9f479578a70416af2ba390554e3e29b2b18deeaf3d86b15e7b0a4dacf6f715e2bc3da15ef4d02b4f63ed5e12968ab9ee3e1f47b57ca46087d57c14ab85b215ef3b4fb1457827ebb058f8a78792720b2f11d80abcab99229305b1c7c94c3cd6b7)
(br 91
(br 130
(k 6 8 0x23ec1454489832911b0927613e1757f5749846cbb295089f1de3e89212325290dac59888118a912862a4b5091ac27e3f4b46d1349)
(k 7 12 0x63534871012bb1510f62a2b5f3190e454c54069a8b112454c54048098e9b1b087a262a43d8a4f48dd344494560bf6033b0898f88d9933b8a91b30444c7c44c561e47c529133b80c74939069ba5e244a52257e57a3e1746d04fd2d268fa361206d224c6458af15e224d28b9dd7423635cf582add4e1f29))
(br 151
(k 7 10 0x29e5629d16b514e29e5615243d337ea2676c110a958c71830f9db14305fa17e60c643262a1dd82fd4e85fc9ca9042a2d7e47d82fd448a54dcc920c64a158a9f1fa294a963857a2c4494b5f115958c745cdd8a0849aeaf2b117370abc26be5487d8c880a2ac77e96d824644151641656c510545bf57e93)
(k 7 10 0xa917e57bf460a3e1955e2928b464c55fca4608fd0f2c557893a2c62cad7f0511f7e8a532462abc2b592185825fa4c3d8c50c2c118abf498609fcc557d1e5211280d4c60a343262afd0c1225262259230448abe8ec582a7c629827b862a74f70a9314b6c18f84e9eeb514ac5256c1878c523e80a2afd1fa3258b053dd3e31cc51fa22b0562abc284809e66e2bc629fa63c7cb6c11ee8c84b6af0562afd273b))))
(br 99
(br 127
(k 6 8 0x53c643062a47d4efd0a6cb444b04259272b53aa420aa6cb4c1538934149693349d343ea1e560f2455ee49519609f676c5)
(br 79
(k 6 9 0x49422c5b44c244dd233ec0456aa484c642262a80bf42bcfa9289197f2b848bf25288a244251a44b0516c5)
(k 7 12 0x112fd2a412e5645b145883eab4a97b8aeb04609f48b62cec2d82db063e07d60a342528296d82c5578990aec265282b157e2a487b1453bf42348abf4c54655e455193f450692aeb157e8b08ac158a8c8538c122516c5455fb2b9790f2a4fd464232c12261e5f8a511689304fac59d9294148fa1f3b082cbd0f62cae4693)))
(br 144
(k 7 10 0xc93144ca563f52944516bf045aa58a152c9232bf116c549cec2d4bf7e8569fb1162a7c2bcbf808c514b0194a22b71014556a08b26526bf7e853ab5524549993b45c04a108b29e62955b8589929f23695aa58aff09f629322dc50992c516ea95384652757c04f72a56b23)
(br 84
(k 6 10 0x9793b48e1e9315a9f1eeff25e27b5748c4ccee1e14ea1438894f83a82dcb51144943333ddfec11094ed238793b43c24ca787cbd0e22c56a5b094f8f710ec148dfec5)
(k 7 12 0x252a7649093dd828d07fccd82fd08f21253c3c05ba3c24a39647960abc7ea2294a0a51e12bf4987d1821ed92a77fb142d47b8a4c2512c1469152c6323fc44c55fa03dcf6bf44962579f457a528888915f5d82a2c304b216d632501ed5f478289b87d5f90b572be5e25abf306222521ee8eadd5cf791c258a9f))))))))))))
(br 123
(br 97
(br 104
(br 141
(br 122
(k 6 8 0x4bca1ca45f84ecd4a94fc1c13d324c53d97c3c264c95393d6097626cc52b291a3547050c92654a14e9b6089aa653a275762353d2469aa744f532a6cc42653a9ec8552ff)
(k 7 11 0x2472519e4ccd50509b235462b53d5493b2920a9a94d98a1424682b15461169ac1c4692298bfd523fd050de91ca55a2e2ff1257f9358ab3c4d60f2941542152ff4550542d244164a21e5fa2c5fa0c249222b4b69f8383f91a629361fcc526ceea309ba6a96033b2929aa52828a9414cf2fc16d3a19f2354a7e0f2d))
(br 145
(br 77
(k 6 9 0x52450952754ec4fca41b49da4b3c27ccfa4c044b52910a1b5524ed34a21dc6f27cea2a4a367c242158e215825d94624c770eec728d5b05)
(br 93
(k 6 9 0x2129690f7a884a4c87bd66a9d2b47a90f41884b3d0f5195a49437c14f553a34276f54e86911af55387743d46c5083cb5063b841c3dea20c41c5467c1d26a9)
(k 7 12 0x3164a80a7c468de3a93e6098ea70852be4cbd54e0e24698a5b4f838a9d825252d13f5b43c49c9436a1ef51eb075482369b0915146c144965a7aa7c31612cf519ac2754e56853c25054fc6395a18ea782bfc7ac3d1a14a9728d8a7b11592a1e28d9e49451c1448864a3426ac9468f94e9c4ad2dc1d3f3b)))
(k 7 12 0x6295294a6a152832fe4a8b2929a83fd4e9d25a25c8352d2619e93949fea925aad92c2413b2545833d17357ac3c2844d6523149d7ca942d98ead12e4d506a983827c771fd47251366295a52850e4a9308392a9552314a964cbc9a8c9628c71164725c3ba0d53078a841e536d2529acdc234c54d54652c061f3b)))
(br 124
(br 131
(k 7 13 0xc52224498a4a4cf50aa4444de87ab5162226f27ccf4d8889c40919aa864288d6c93d2467c955606fa7a1e26c87a2d9ea965ccc4f66a18e50e7aa1136ad888ad938a913a97097629525f04b9c54a5695216d3a22c9d1429762a7c2ad52cf18a4d4409169b4eafe4b3b0774d8c55153d4944ed255613b9eaa44bb161e1259d89d5595a7108928556a910a16d4ac518e2da6d3f23)
(k 7 12 0x18a3f8c54fc8c2a44fa74c50bb96ab64709055a8646152a11524e946c513751ab6763142765d9eaa451ab5970f1525684094a294fa2fd421fc9f56c5456c467625a24d3a9b196ad09a136a12a67a6295b119989dab44fe762043ba455a27d429b142a91564fc9f9db144d8ee62893132559dd5b090770ad2849d27cfc9f4d98b050a918a9f55c464725))
(br 99
(br 145
(k 7 13 0xab26ca904fa6caba4a8426e92ad1368385da34549772d8495d8788d20eab1057fa6d422242449b979fe771564da855b3120e9d883b069215220ea546a4c4b4b54d95682a0e7712952953113883f8ff4d9dc4687f4d953115688d26a54aac9b50c9429526508fe29549149485fe4fa853701)
(k 7 10 0xa9305369306d2355256bd44066a92a53071427ac3c848485429b80a5a294ad1924495735112559fea918220d5f7fa6deb1d107568834dd364947a9425696d525130755c44252a5304608839fbd6222a48926ead0ad54c962a4f41b48daea6a892b4529423891a1136d28697a0d52f58784fd244f92f7a88d0ab46d254225f4956c44948a11eaa941c3c0be8daf89f24cab20d529ac960f3b))
(br 84
(br 122
(br 144
(k 6 9 0x23aa548c4bc97106a58d89718aa59da470f09b5693a21e4fc8eaf071164d89b2ee462f6752629ea6636ff)
(br 159
(k 6 9 0x13d03f8cf3d4dccc20e670704192c8d9984ca524f075bf9fcbb91c24474979d89b4a4475073b99a471111d4ed1614341c8d763fc9dc449dc75970f)
(k 7 12 0x20c6348c42897318834f5331b046a8c7f089ae9b6364ed29112ab99c4436a662643b93f292ae4709088a472f1569f999331294fc8d1b36c1c29a8b106ab0972790745b2e661133732c18d97319d86309d43836a2427a752e29c830da53912633f89d225177b3143899641aae3622441a653b04f41aae470f)))
(br 131
(k 7 10 0x197151225aa67250ad4b5259d9254cd972913d15725998c99dc445098a284ad3159632c65ab65224a9ecce2224cc518b2d4f64721093277113693a20ccb21f6d2448d9299d9973144846d0e9092165cf4aacb46592533d592526793e6632e1e9d5082daab33e472d157111162f8e292cec55b2d8b35)
(br 146
(k 7 11 0x9d8a12b647150a19654b65c3c19e934d8389dcad0cf498713ba6e462b5970919e5d8cf4d95626c62aae4620c974dc328714d95b330cf5d95723b2c4419ea18d867a5245956a1040a859ecb878389dccb848328871c537330cf23cee233521e0cf5088318a973bc6dfe0c54d95b330c54b94a67cee2321)
(k 7 10 0x4b4a14cccb0cb2859e29e9eb3cc50ea4cab6431b19e948ad13756c86762762ad0a65a2431a52a18dc5494a661292aeae8991c244992108544cd6762873b246ab11d9e88b2533d9ac6d424f4c519e50cc694a249e95a2b4639da872112fa1cfd970f))))
(br 79
(br 154
(k 7 10 0x25255c4413af58492988c945091d7ac0429450ad5164d862c44f5285570713d9499e19267a9529358cf2d536315253d515146509eb011ea50c1d572314655d6b648b5c062a49622192a50c962aac234e264b043d556125949c4b69d0a194ad60f3b085448997f8894a4ff508999288925c44b04ff7a83d592a50ee7a8b550ca60f1b)
(k 5 9 0x48d0724a2841dcfa509373b809110ad38a032383c9c274b248c8890b1b4ed92c5))
(k 7 11 0x10120292997350ad2fe0a2fca12b62a33c4eafe0327122284b23c90f40592c50f532e02316224bc5a89d19e9150cd4c583ccc27a4ecc5075084ea8498ab68393d7fa65ea284911225920a793258b1b1367a8c55187d0cf65c056a1ea7d3154a2533d14b2d034d660a94a75424a50f1261c4c526c659beb264c143c993111291e4c965c555b43))))))
(br 101
(br 124
(br 86
(k 7 11 0x2664d863ccca3629154450922a84a8e8622a88a3ea39da1ca99113343788924622c7998998c995b1546ab18a3348aa448fb1c98c3e8614392a2a84cdd0f51bfc10236c7d0f0999d9fea2264b6c950913d4965f3316d9291f43d333b54812e5f2a66f8490982cbc4550995a771f1379294d1526f84bfc8294d7f8999dc3e8693)
(k 7 10 0x11a2361e43e7a92a6466a5420e4d656a167abc98883a65254acc64cd3641d1f08fb1d433d20a2653387cc444499b1d432546aac8390f2670726653a841bd22899e8ab267214242251aa6855a2455a867b0f98909115a3a767f99e23556a192aa422428546a7438a14ac46b1c51aec29b4337aa5fe1472b10f45a1250ca9cccdea967851c7c51c949a921426a6425472b1526393587a1288ccd56c5))
(br 99
(br 127
(k 6 9 0x4945aa1f31126495471503da9d8a4d9520a6c750944aa5264c5472b23e888498ad2a69b250a324d521ed5b3187853942b52c4a4ab4a6aa62b43)
(k 7 10 0x212889114485a96228d5b438a840cc5111062c4ad112c551c567687092cec839fd621eb1d263091eb1121e4c6128913197892cbe569dc5437a770754a4c88a2a4563e454f526b3187857a0c9383883a13531122a4c58aa8c54e3e3788d2a61e939590f475112121bd3587a2289057889514d65e13d5498b2f37c1e66ab))
(br 84
(br 127
(k 7 9 0x4ac51cec8e8632ee37530ad87d0c4793b54c37cad764748ecc453bd44ad2618c93a1c967e6d29a9d88dcc4c64451d9f90f16b1d426568914da1898ad677150a35a88b24d1b21e9fd0e4a24a9306787a8e56cf)
(br 103
(k 6 12 0x2528ea4250e6b0f4244fc102a19e91d328ef3587a1212343242458a1254659fcce23250ab9981bd57339ac1c4992512729879258a8c584a3b2b)
(k 7 10 0x107092cfe6711131879253d4ad848ad8a84450f7acfd07998f515b3124292c1c53a4b150974ea3a54c36a1e7728d5b0995cbc8383fab62a097838978a97c12995a42ad2fc3d163d53125a94a4b074ccec8aa0e41d3213598a256a25d070ee2d525b1cd5538d9072128893c27a6f83d4c9292584a2283cfe6627a6f24292cbc24c5aa8e5f0f2525ac541dd5328c39a751d97c2656ab)))
(br 74
(k 7 13 0x10f3fc266764ee0a315ff31064b1556971325d89b266f55887962b3c4d59e18aab99c1c9a8a31129397828c934d8979a84e8c951aad8b2f8492f05792ec549ce6192c551aac5da4e0a12f2bce699aac5da4e0e24c5192694c3c37976498c551c159e1ecb111a4dab449aec31864b161ea333dff2b)
(k 6 10 0x2864da7450c26a659eaf099cd488a2a32603434389954dfe1434cc04999534ce6a4f686a167ad4439fe20f3321e4a4c98ad0d26ad13b1e4c94399ec5)))))
(br 93
(br 145
(br 104
(br 73
(k 7 12 0x20d2aaf12d4a890a5b0745448c242462a4ae0e24613354e86f1dd090ef07569c48288f8483b99e47c1c3bc253a164f94250756a3433e120da67a74ad8a83047995a547c8daad82a6c368519b4ad4883f33c2e883369a6da174c728e120c71b4ca9ac7c8f11e8d24a9aa422452196b3e0ea9)
(br 103
(k 6 11 0x9957887bd5152123d533354e9c41cc25a7acd60e4b4f584a0d3a3d487cd50951a34424ee147097a8952129d2655e9b11e3b95ea9)
(br 61
(k 7 10 0x9547ca71fe2447d8fad41f532af12a4c84f1fe87cac774e8a723e7a8ee9d0778fab41dd3a54c7756abe86712be83a0a0c7af95b50e0aa714625b094154e4d8f8ee21e8f1dc8329c87a8dea8d0a33b882cfe5a275ea2b44692a2548d82a9c456be12d2fd6e0aa38f87925c7ca1290a749d8ea2b60a31a455ec5)
(k 7 10 0x2a49b25c8f18e0ce9b06746a9cc71f0835493623ca72a47320c46d4e6346bd44e89d26e3e2b43887e9d57831c25052be2b60b2d20a7f8a987bd42127ca9cc643d019489b0ce56a9e0b1f46818c9b1f2629ea028288d2869eaa61ef507d8793d80abd326f))))
(br 84
(br 122
(k 6 9 0x11f0f08f87cac95a421471d485fe05f49a548f2429fa0e1e9911a4851126a9ec3cdea715a4694611b354fe1f09)
(k 7 12 0x10f13aa68134dec796c24b529c96a3e889111356a4454f3d2ba96a3a2bb0f243079e91f53863cb54984a5423e4d1dc8491a425224cabcde242838de9949ab48888fa226f53a12c520e8491d4b48a4266e2ad3a0c63a9bcab6289309d23c913796a770b57f8de67a6c1dcc75589d67c1c21e6f3b90923b574ed9f2b3880fe223b95e6f13237a4d5b25))
(br 99
(k 7 12 0x1069912223f014c9f44c96a16b492bb1f80836a64a52768fad662890ab5a8a724a9352895a0f25127014c95a710157154456a899e85a94f0f16b0915653a129598881265072943c93295109958a5839c64a1ec4c8f9929cc0c27b53a8d5a8d0a713d44ad418e3e49a65fe9b0f652895225560dead294ab928892343dab44b52a4451f4b512ab8487b44434a454ec5)
(br 124
(k 7 13 0xa2a0a87a644ec247f9058fa9c4c86353cf466857a349b9e846cf5315389d13a66cc6129507137849a6d321ec2da3437a6d4ead06129c57a651a4d89908120a4ca44de9b56826d332d25614531a526f265362660e8d0778489383a744d8931be86ad38c9420e8d26283a745293a56936558ad2760a6f92851a74378c68d0c24e95aab8489d23e8893182a054ec5)
(k 7 13 0xa8ca52f33e4a4c5250ab33dea4986357d1433e4a7a9b53307132265362d26929d8b0524a265ea4d5293889929c4c96d5e65325132f5468ab62c3c2352d28cc64b44698b1f0e246bd4f609d2b6524c9c49b06e8d49897a1f3523e57a5ac555c24628839eb5d1eaa19c44f5fe5799e9b4c89e831a65eb3526c2cb154f21)))))
(br 141
(k 7 13 0x6290f9aaac43e6a51b3c8790f318c518cf551bfc2559e0ff4cbd43d49ecc532959a8810ab295167f9e58b2113116b35878988a72d513353165e18a4acac1bc88a3eb544a0e7aa4b3555888a240ef3587a229567834cc41a5072525b2b08b29ea626b0f3194626292cd506f57faa42a49b1354e936549dc54a6a1cc63a1abd9e0e6419a42a44c8de46a9ea618c9a8a9266635341bd5fed1)
(br 73
(br 84
(k 6 11 0x13722c6f4942ae4b0709da5ead92837cbc37b3da315041d4398a54ad3d5162549eab53292c3c468a991a89638f58790f3fd463459f09)
(k 7 12 0x1154243462a274ad84ca419e84c953a4550f2a70956be4a4a4a68855c246790298c3d2a3d44ec944960e2535d3349d878ab84a548a867c542459f094eb44e33507a92b0fa08f51fe87a561215af921e30612959287f99f0915a4ac7da28d132929a23e48ab455e3457e494306129508d8493d8ab465e265251f309345fe4949509d848298de9d8ab459e9b))
(k 7 11 0x8aaacff1562a4c510f1f10f3dbd5fe21287aa423e57b44f587cd4848ab3fd2f87b14c7531158f8a52561e1054252b1f20a18e134997868c550f20a3462a8798d9f4311f1a3151378aa132f052aa43458a54cde770f438951f218d094acd43e64a25612c505d84a1ea9558a91a3151a32d3d59e2128ecb4548a76282d98d2b1f11a29c994d90f63853a4b0f54bd5fea3))))
(br 85
(br 145
(br 99
(br 98
(k 6 8 0x20e809f488a0e8090737ccc50a9c9c830a35f25242360ef93c89554c944d93f1413ea5a794a92b524578ef25469110f21c62b1f4b51309)
(br 84
(k 5 7 0x10f4241bd6b3d27aa1097cc61e25a9ea660e4c6129521241c8a5092d0da83a4ce325)
(k 7 11 0x1224f47741d321335d809f480a0ea111541e7a4ed074266223a2b67daec7e028926226509928891de021dc4a895284a5ae9256698426a260e711125690995882a127d2d60e222890992d5124a907079e9050954c96b0715b09988792642bc774ca5420e0e24e56710f92660ea10e6ad92a3442931448f92244453d4493e3e112852024053292a853e1f2a12d44aa4a80a655e9b)))
(br 84
(k 6 9 0x2d44751e4a9432527a83a121350f0db097ab2483a2241d112630fa0898a0c36a3c1dcda4b53183a2213a369dd2b879be4a3d4494db2d2664953587a7612c5)
(br 124
(k 7 12 0x43e8284a5498a7a2b53d4c64ec913d3e87d5688d2b4954488ac7d253c89590629949496128d0426db2b41d3d2af253c9f55e4f41e63e7d08fa56570907d57943255192b4c53d4548fc14256830727e051c5657493cc2428d5e3b93150c953ac5)
(br 79
(k 7 11 0x12b24e9abd50106d1f66b250af9a8e21f47180ad40f516e532541458c25362c47aa644a9ea49543291eb099ab343d44a83eb3458c25ea1ea6d1f602630da4a8fa5783ec056a719ab244cd094fd1210a4ac247d6493f3253a0599299284dad5e07d95c244ae128912b84b2546c5)
(k 6 8 0x2569b2524c8358e6998793526e12cd0cd14e4254643d9a639ab24839070a33494f0523e9693a47c8f5184b8a27957c2656c5)))))
(k 7 12 0xc54c42b69799bd5250b598c54a0a4a5a8f599c1c14e92c9cc5829290f531cd4324cd2349b398c931c1c648a33258b054acac989ea9287ad4e0e20e6796452916790af3e8a74a90145b258b2124a0f58787a9be0e9564888a2d8aa9))
(br 104
(k 7 9 0x4d8feb515e468af4d8fec12fc80a0ac51524dcc6919259483e93b27234a6b16021fc8d09164b160a9f12b4de6a2be4a142a924b290d23ea47498a85fa6c8d292286b2c50d325828c52142475d3eabe02cf)
(k 7 9 0x2347a98d8262bfc2361e3fd7e0d30562b3c2fc956784ab3e6a33cc9088a847967a2d8b21192608fe9393d4c525125265825fbd66a2c45f962609647aa568910545b258a9f095b165e888262a797b161e4453e2b4f514ec10ea438c6c57f8b52541a43ac756aa111145b159ea9))))))
(br 127
(br 101
(br 99
(br 145
(br 93
(k 7 12 0xa70fe9531444936b518a4d81e4893e67b5f1461bcf2c54651aad051a354e5a8932346295a44cf4dea912a8c88925552b126258e4a9a9454d632254598611952b2511a1f27166c66a24d415d063d8fe9507f1bebead25a8927e484f3199e8b128c369e60299)
(k 7 11 0x9f19ab30a984a8c4c8a30713c93d4aa65529316a495522255b1507f2644ca6d6b0112624ca38486326ca356b141f6762a5194ca0a26566264c55192513d2aa650549ac4848b12545896ca3a883369a828b1334ab510718fa7b2da58c5404a69331923e80a324659a63b19150999283fb36333d132089219fd1966c067ea7))
(br 161
(k 6 9 0x4995af90999e926b30b52b50e24d471513221c9b2656b0125a424de28d5ac527e9893d5988126493119495318798d461ed25133194051f66a9c132939f8878a9090da56a647f2764caa566b1)
(k 7 13 0x27a2d6634ba9aec18a6fa9a9c87843d1aa72ecc598a8c3141bd8a6d07ecf54e84a25522244c8dea95d836aa4c558a4c13254cf54e0873891a950de49aa45453d37824d533d87a657621c8e95a99132a958acc2cd76106b18c8a320d8a18b21058a0cb3839f31f45441c94fa15abb4591908392a1e20c568691f243ee25532cf5518caec1f293a58795451941c7d322ec49433533195da0c448995dacd6b3b)))
(br 93
(br 89
(br 145
(k 6 9 0x2c49512a4ecd42b52624d3b1919a6787f3e96a3784fe328db350553a346788d5a94e27a932368d37aa47c8a39a9510ad3790f484f33d5485f2c5214f63299)
(k 7 12 0x5f21c2d4bf574fc5695211a799296a0b543c65324710e10f152789ac66af3723e22d252d4999a8897e9521524ec944ead44693a998ca0c9085199ab58cc3c4c898a329ecec4d51a4c98e1e234b11ea8ca644d532874184491aa90b14f66a9937c6c4588b152930f24f61e992f88d2648290f669ed4e2329eaa2992d4a884cac67f5f0c627a7f37438ad2c41e505469212c6329927a58aa4df2b))
(br 124
(k 7 10 0x2b4a908d4192656a2c9289328c838c91987a641cd0f4a8894659a22c909bc52ea67324a848cf1e4de935486f06f9ea4437a7a62c850f5688c90e5b2642dc94a8c3d0951cac4f519538a76286f464c549458d3f53cf55221e9fa9c9e9bd5a28ccd233510a34495a4853f8ccf53323)
(br 84
(br 149
(k 6 9 0x54c226a663046d453d47887cf4df23044ad42fa66621035118e46a30a3849321b4848f258a24de930e24f4b116aa34492acf)
(k 7 11 0x4850f21e8aa3290a0c3ca4c87a4233d3f8ca642c50651ad41bc98a32928decfa9898a7a37d4cc62428b4fc4aa7e4f64263121256621bd092d513534193154c6333d471b11283895929ea1252d67b4d27a9909598a7a92a32cfa98892342261f3d14144a8c84a54c629cb503cd7d199ea6642464588cf4ac9418c5697d325acf67f23))
(k 6 9 0xa9936b51068ca748cab4275010ca56cf6329916218b492c94f494d2116b7314f24d53214e5b0c698d4c46a4c4ca8c29d1a4d90929d8b2313646b3e5695))))
(br 81
(br 124
(k 6 8 0x29c50c54466764ae1ecf12548e2a4650f4ad9ec315f48d4331854a97098f9230f34b8aab40a730e1f2b3392524611f0f95b0cf224a8faa47d2b612c5)
(br 89
(k 7 13 0x10f1f26ecf19e26a67cde2b3b089318630c67f80a3e16a849fd9f23246486769589ac8caea433b4ad9f0f2a627c58b3e4629ccf1333509d29c8933c999a934679e51a4ec58a6444a4a9e8f2cf549152771f33dfa4d51f2471511b0115250b3cc71b)
(k 7 11 0x1238f9622128910f91a558a67cac8098a315019188b8a8142698cad49567c846287e8c71b2371f11b61b16621ea9921e18e36a723661a12c547e465353b4862a43c4656b3b125464ce9692584c8ca99167e88d31c6c5a93d13d3cc66464f4c506945c663721033a3e962548d0f33d87cad9ea9)))
(br 135
(br 84
(k 7 12 0x892cc063338b651918512568d98cb144895d85662868b7ca9c4991630d25a6a461262ce628b9dc5418cde2566d50495c25264ad861ccc32567513d4a98d4ec513d90839a9c8b4a92127e4d68612b3f91cf64a1f29fcf459ac49dc863224c4f4f24aa2e56cf)
(k 7 10 0xb519ec311216e9d9196229d8a2dd9e950c6f92020ba8b2659e4ad4e11b44a9c0ff3f50c059a132b124a4ee331526a07f66d353b2667f010f546562232b19a93d3d51990881234929ec8292a8b95b3d3ab3))
(br 141
(br 89
(k 7 10 0x21c8319a54962539bc5a8decf14e6798c4eb0c4e94e2d60204c53d26c84fd549bd9e8b037a1d424f427cfa5acec48cc3a49fb052122d8abab65b91b3d3a12aa6a773d2c4589254664230c4492a6f9eb3d527f)
(k 7 9 0x40429c9911961a856acf08918ccf48d4e5ba541633f1e646224ad2427f6199a9f16a48d322d56e2653e45837d4c9fc8c48d2a635381fcf31527a1fc79a6b1586153399329b13f39a9c2d632378c68b09a0de8b5098a2428b3cb0d9ea9))
(k 6 9 0x873343c90e24cb39dc54050c659b3b59c04598619741874b3f632792555246427aa950a023f52b8cc856acf))))))
(br 93
(br 149
(br 122
(br 84
(k 7 10 0x22c8f16699a1c224deb124a21ed621e6321e870b1449be3753133438c59088958c4423ca7224b34391b1d48911668d452a8d186838795988f10f8dacc61c1ce61870713237a3e4610e61944b11fb1144cf416d0e1cc4a9e48d4c8651128d5385393d2fa2586a3)
(br 104
(k 6 8 0x234fd2688d3f67a99105448fd4a93d27afd4c8872542453244c151aa711a43899a1d1223414f3d3589343bf53223a92a369b314f29d)
(br 74
(k 7 10 0x9927283a36891124e9c49e8c2a891b4e446cc63da9d121cc1b6be87acc2731f9191b9899ea34ca343194624699d260e8d90746d162254e1254e6666729691c1c486a71b11a3ca8d329b18234a7221c43c5c4ba2c2353d318f6a744833a375328c46e1f3d2829ca3532fd)
(k 7 10 0x79414cd132265fb2107b3792e0f2870f258a5c8d9be921e4b11214f5fa992f81651a21d36790791f632b1051cd51a2c53d4da329992851a0a1ec8d66a24468fd2350e25c9aa35469953acc2343aa6c51b155a292c5528a74d49b31522294a74f445e9253a8ccd44962c7))))
(br 136
(br 98
(k 6 9 0x4951a1faa52b50244be45289fd24a74892f44b1c44a66498f91120eb2d84b05460fd424c6971cd4e95212539214f4dea9)
(k 7 10 0x2a4b514a4256a54c948c8b5232a54590919a8d27e9b0a52d6a258c65667d23a978b55f859ad47eaa67a89059224b321e51922f99e8791d4b118e1e5667ccf5364fd1f8c899a1ca324c8926e31cde1561e3e5072cebf3d54ab44f4c62a32501e6beb366cf51a47d514f492a7b334d82cb055114a894f5fa49423ebe8788d53cf55295))
(br 143
(br 73
(k 6 8 0x569c45995263d047e9215653583ccc3158e41d2f15aa354c243ca422757e2b60a27aa91fa9d20aada4b444385b2f84d9fa3ca6428d52628613350546c24a8abe9a91d7eb44ce95)
(br 38
(k 7 11 0x13d2347e8a72a56a3f4b54b88da6c7ca1ce75323610743cf6d64f5212fca71f233e3615a8d2fe0e8712a4d51d4853d68a5cc73306894f63a296a63c8c9e91a265fa09946a5c5f88d4ba1e0e21c829bc8292e63132fd8d89d46c9ea0a8d12a4153d2fd32fd3dacc5995221c469522cca95698b09166639f69211ab32464ba04a9538849324258a7b06129d1254932264c52a4cd8498d2aa3)
(br 52
(k 7 12 0x1467d0fa68a6c2ccfa28cc7448a96897c4d92e0cd44acd0e334874699e7120a3344498466a3425d3254a8e3210f1d3f443a0a8d6888d41487628c511ad19ea9c4d86723633a9c338b621282d253d918675fa8c68a5cc654c630c73317e4bacd0e46c51bf451b14f695)
(k 6 8 0x254a712a4d84f52a7b53c8c9e871254a731ccc4f4de6789783838a74953dacc449521f6920f631a24a95391729c57d1a66c2446909629ed2aa3))))
(br 150
(br 73
(k 6 8 0x13d47428d52ad31461c6433c6148e0e2a27ea663a84a547c85b48d5215262d1e123160a067dbe42638c751d1e3325)
(k 7 12 0x24263accc30a94a8fd465122a4c762a8c12f234a8a90a759a24c50cd52c62afe2e95518bf28c28e2e957e88d0c58ba32a363d44234cf54c54a92ac98d2a62ccc28cc71329b26691a36a93f52a2a58b3d18e5487b4a88d0f68959863863c5d2b230f6b324a152c526e53a243194b3da562ea3a88a74967a0439094bc1c6728d2a4498e665b))
(k 7 10 0x2b4a99ec949e9fb211a22564a4d9fa0f32162c1483aa22fd2f4142551acd92c247e87edbc92cfe8f1924a8b9250e228dfb518c9254f64204aa8e6226ea38cd444a96a2cda33d8780ba91d160f2507962c84514f25f92192c642f8e21e52a4f5161123f52b3da0c3d273b)))))
(br 145
(br 122
(br 104
(k 6 9 0x11253b14468a49a436a256e9510525479468492446d1e5369908d159a9c752a90846c6e7aa913659ca98e89127e59ccd1b26a629530f9e8a94a84f2369b1173cb1449aa6429d)
(k 7 12 0x8dcccafcf5367d29c3ca6a990b746e624c52d0ce51a362668099c7fc4a6d354c8b1a668dcd4b7a4c5c3e8de1eca3538a49f46f3c8954c8839fc972366f0de994d81f692b114e51a7a45d6266a24276424a96225c4ea3546999a84e99a8da429fc0632b309d9091d22f4b14f41e5a8ed648e94f5265a4ea0e8dc866626496a97178f93f107afc844e8998dcd67aa9))
(br 73
(k 7 12 0xf283ccc9920e28c953189ea64c39084ac967ea90ea4253b3184b52b314953d46532f92ae5b8484f241d574aaa484ab4c62550513b2653b01243199fb440f34d80a4a8c8954c8792128fa4a955493d465625184a9843452a2267aa927ab183b1c4a99a4151a3fa32132b124a8cb343453a80a3321ab93d25c9ea43330609627d3fd5e0eb3)
(br 143
(br 52
(k 7 13 0x18d3b26451a0a668c5548b71369999d2b1729666a7a0a746a8d3d14ecd31a7613c9527a8c8e2634c8a33362ef912f416ba26c5ba54998e9332d67ad124a8c9a25a84ba34a94654641c83b353d998a32c4524c6cd0d1aca64cfabacc4a87120aa70ced14687f2cc714c8469330516a5394a4cb344d89959a8cc6232b118a9518aa34f4f6c7)
(br 38
(k 7 12 0xcf12a2254663125549324953b33d05a4acc4153d31813b574db3c4dc16a659b442cd4628cc628cd1147359d9091094096226c8d68d260a23292d153d27a92cb43348696cd532c725a15b63518c5344448f651ab456c64a4c5410735a5451ab6932da5945132449a35109d28ec7498284c9fd9b1725a22e4ccb52a9791966859ccc4cb1e7af9)
(k 6 9 0x146630c6f90a726cc6d11462352e33e66344cfabacc3351a52e7a42525518b534676102689634982b1c1458ca8c95b182dd2a4ed260a25480a2519669414e462cb69717)))
(br 52
(k 7 14 0x265f33d09ea55325acc4265361fc8f20ca3274b4a6c2766a958b9354f4610ff17265670109d1463ed362e4f53259490c553d5ac64519364e52a0bf3d549f220e9ecd4a919a9ec641fcfa9b59c94265062a51e11ab34b83f46c8f2429eadd36d10cf9998a0c74852a999e882a7ab331c63b144cd3d53890adcc25453d4ca5662147512a297a7aa93e45493638ace4b2d)
(k 6 8 0x5444ab1461cf44252a4f4a314e95548abacc45d469eb1c9ebe5133118e598b39629b41d3d549f325)))))
(br 141
(br 122
(br 104
(k 6 9 0xd2911fa468835ba543d91a3aa744f4f227a835b859cf49546aa492a729e93d13d3597e9d9a9352772117e4acc43d92e44853906269acbf59cf5fa99)
(br 89
(k 7 11 0xc23da5437852d743da5437d26a2525218c9e437a7a3f5194d59a10e3791b5182a2422495a8a32135a99bd36b108745854d0e31a354e234b110e4ec842347f3d37aa454a32277214f5fa13b3921e732a66a99)
(k 7 12 0x911e466a249aa6426d222031913d41bf49b4cc8441a6a17e41a65fa26a9914626d7e1e4892c507498ba54319214f5321fa90a2c4aa64a722ea30f2c3a59334f444cd4449cc53a8cc3878a70e661a6c9a9629ea24de29cc314a9918c2652a8b1864c8c322c45aa69dd3d4a13a9ea2e0f2112a53899a741ce6b3d4c8a59e5873f2424b69e27521929354b452a0f21a492198c5d06a9)))
(br 52
(br 104
(k 5 8 0x2a499a6c26d6a2353d54a0c4f53254acc20a0de9b679cc2d52e63a9899235671f)
(k 7 11 0xbf26c8098a52936834449889b80925404529325a9871990a2c20e45a0d6e4c498a0f497e84b42350733a4c1c20e4b0113a96cc62e9507127ea713fa3883a4b2196a0e324945253d41c1c45907314a8a730d8aa91331f495446922629ea55524c445e770124a82a7a0fe36a265b49a89071133d1172d677312764f553259a890cf5350b59ec44388834053219a831c56a25cbf2a64b3b12590cb632b3))
(k 7 10 0x79264630b54194b0c66f12d4954a98a0ea6a90469cc2d52e63a9b4482a7a54d3b20b510dea913b449a2fda4899908d126437aa66ab30f2314ad4f55226c892fcad05fa54b23c91254cf56633d3f2ce3311)))
(br 153
(br 122
(br 139
(k 7 11 0x13a3f49d609355889125425516a5274b13482c4cd88d44c53cd2420e8b2389099b1f2024a9070739a648e9375aca4bf4a494996c1e960479be933566a244b460c7d4908346c1e96146a52cc41c1e42a9)
(k 7 11 0x14931cd114d9eaa42ccd25893254cd468952166992a66b0f1592a6ba6881329dacacca99ac7c9f8608f254c95661532563c444d82f946992266a2949512a8912ab16389e95333cf29d17e13abf67a7a996883689d609668711f4dc89a9d2c4cac43ca6aa31664d428cfd133d54c74244b12c85893b353f4d2314f24b409e9d6889d5990745cd46896641d16fd4c9314fc59a7f11222ac8439169d9ac1d5321))
(br 73
(br 89
(k 6 10 0x2c43ccf492b344d9fb2107f1f4799e9014959a27479908a8c752113268c7c568e268c949c91547513011fd5c9293b25c8744515ac8831fa979e834a1244cd57e3f64307)
(br 99
(k 6 8 0x18a589254c507345526d05899eb64f4a39893d2c60e80a24838954866241c9b0f2bf0cd388fb21928cd47602a5)
(k 7 12 0x1e490aa43163e2b4c592be4d10a533cf24f433d0796c855214a84b14ad41c90cc44f58a56c95f21e4c123a97a7a90aa4ad6898c3c932243071364f58a5692b257c93d48488c1c9792d274ad90a7b25549094f5154744b8da67c85a33f12a21ea94065e2fcad29848662952b56e3452125c9aafe0e8b)))
(br 136
(k 7 10 0x182cd4d42fd82fd18e5992b3d16e1bd5245cb32929ebe4f251459a2b4984ab48b98e29552848a4ab4a4bf42acf5f260b143349a45cb63366a2cc21c4d41aa454a567a18e8bdb55a3e4c72a496a7a9562c1c1823cd2456838cd59b09599091e58e4f46793620e0e9520e909c49fa5e908da27a8759ab5520ea9b25aa525a9ea542a67ac512e1e4910ab3dafab5f325)
(br 143
(br 52
(k 7 10 0x14c7ca8c48552254c57c9a263152136cf14c4ba1263689f35312d6291d4b52a475a24059a254d190c5c4c91a4b93d1c521318a3454f943b1c1529d9089513546c0446b46b21a2551a24a9e444a767ab3)
(br 38
(k 7 13 0x518c6a9aa419e73a985f9550931b445f89b2a4fd18c7eb3d3ba48258de9d4b66a19e4ca752d90acc25d322948d25a99319314550ec725a8aa72345fa2360e2b43f96e956687ea752d90c5c6895a4b52a12b2d3f69618cc754e5e2b44a95b2d14a596629d908632dcad669313367af9)
(k 6 9 0x4498a4abe4d1152254c57c9a2630a92058a3e5074a9a22559a25468a744acb6431708d2586f6789528c9e89ea259a8d294c6b3)))
(k 7 9 0x29315020d52d18acc468a4214ba4c5428c8da4cd44da6b398bc045489b7c89ea6da2344f926a5484ecd67ab383c94113494c62e4c44dc95f25253d27e90a2f312432554858a548959816e2e9522ec50a98ea2e2a643311f290c94d32d)))))
(k 0 0 0x0)))))
(br 97
(br 141
(br 103
(k 7 10 0x2349b50a8c5f96a4854a4144dafc4b49d8cc85428b17e5388b026d25255fa5d42d1045afe92136bf689052fe5a21e1bd7e8b5082325d232bf45a856ab30998fe7ed267a09ea1692d113624a774bb1405d9ea04794b92d5953d1252ea7516a19081fd36c512b9ea24408c68c8a5d265692a8546a9)
(br 128
(k 6 8 0x146c10909fe9aa520a0bf4e899a6d47498b89d14f1931642a11321e49922d3a2629d1439894399a8e2e30450e0a9d598a525e9cb041e62e4ca75a2f5)
(k 7 10 0x9e93d5f9214c6aed111256cb45984baa4ea263218ba84a48795487928cbf4c8a4c862ef51122b4a10f218d468954905599314962e4c49d1fc9e845d429d5fa0b4968c544f4b6599a2444a13d44f512568975092b2573d7aaa546a72425f88516c5fa0a9724a64912a34f8a145c1d57e82a5da212e4d8f54f50626c972ec8445cfe1374d4b9e47aa6207a9fe469b8b84bd244890aa712f25a6a8d52c5)))
(br 149
(br 103
(k 6 8 0x152a72421c6969b8549e4bf99854cf4f587a2c828c5908bf4866627b113d61e9709d509ea44450d2487bd51627aa126c50912c57c8428f2c52228905f3ca8552a3)
(k 7 11 0x1471d29b2117e3f6421faa38bd24475175092192cb420ea99e84bc1e4245d46f527a4f58e1a2971fac78284b91ac73e425cc1509ea44aa4142fd87850bf58e48c8954cf546a71ea19ca754909465114f426d5253c850509eaa52653c3c24b0790ccd2e24431cdd2514ea48852849ea2622f90ea29523488f948d0a4490f4baa546c5))
(br 153
(br 69
(k 7 11 0x444a48bf989499ea24525523455a9314241c34953210eb1517f17a493d284ad0a19ea4325968878a32fe3a41e4299147177aa7423c28553079084da6aa113550ad57e1f290a8525137a5a42f551b3c50a422762e4d49ac75211435197e90c5deb01)
(k 7 11 0xa314680a7c28deb1713e275668b87aa76423d4529214f5529363862be4d127cc740443d5228e2e182a763bd6966b04fa7ea909d1e64ab39e84fd524f9675716a8f909072cc6289d929ea68cbc3193a4751568afc688c519e4ea84f554892a0e9d59c852e24a7a8791eb1d80cbc544d63ccf480c858e3d44965b213e49084ea05ea3d60317060bd54e182f580b1d469b))
(k 6 8 0x3f94e828a967a6c92a021533d09d68967017ac3c454cf4d8cf152a71ea4fc0696a3136828a6c662a18252a4c295267b0794989350a6e02c7))))
(br 89
(br 141
(br 103
(br 81
(k 6 10 0x1f6deabd250107ea551940676466221525b9254d53d31975430f04ca152a508a19293d26e02286332302ba65362243da543da856ebf)
(br 102
(k 5 6 0x9d2848ca92495194e871292fd2352a7309d25446a32a13789526a8ca857e8b)
(br 84
(k 7 10 0x4592d3f52a22c1bcfe7ea5662284b18c9a35925a7e925b296226b2524b190fe45932d14ec8429d1221e6f4a88568895494b506b468ded13f8b511ad129cb60ba4ac999fb49b592d526a66f0959dc3d173d)
(k 7 12 0x7e9366f26292a7a36a432343c496a6bf2628ca4a4a9a245c7d242d123325509fc508a12927127a0a4a84acee1e4b4a10714c96f3b5fa2c48d362c6324951938853cf5054492111749121a4a631729c5252134a33255091914b21276bf6896c4e88b508990fea1438892744e4fea18282324666a7150a2d7eb5))))
(br 128
(br 140
(k 6 10 0x4ca9b3904ec869a3d44494f4d66cfc1464e99b25509322656a68cf419b219296a1162da429ea75a33b)
(br 91
(k 7 10 0x4fd334285b4ac744a9a28d0952163a184ba29c7ac5d1aa30a74a844a9ce627b3b485162148d13b45dea952928951b3416e920890b6695fa2e764ec8929e0a0fe51c8cbf16c458fe4e4791a4b73b0692da8444bd62e9d)
(k 7 10 0x92c14378fa21d174913ba4845d26a6bf2764ee0a274b59eb449e9056090945c82d259a12e6b11f4b96b05688c112a3451a9713b4fe0a28cb59ea246897e9d4d89cc142352a829462d67ac909dad60ad13fd443d44696282d252e22ef52349b5184a9bc870f54a98c213494d95d7ad644e5257ac15822243d6924f5414494e8d6689d14e2648d4bc15a343)))
(br 88
(k 7 11 0x525eaa31514d496d25eac10a4bd44ce465fc95824954620a6f4ba6c4ce925263e9e89ea9dea142254b69d142a392adc9e93d928a725b17265eaa904b9523fd1e4a28c9f946cd538a489728e8e3367b259d93319)
(br 83
(k 7 11 0x6312d43a84d10c64a92d2850f311323050ef526218e4a689eb21063a48c92864a2929aa34fd7ab3445d254654682c5468942324a919b19888a12a44ab2431b365a344c913ab74d464932fd1463453228c44a54c643aa5eb3d0974a9461827f4389728d3220c5b192a191a7e8c92648d31a5e0b1f)
(k 7 10 0xfd1062652b3d276cd282688d13f4cd28e93050ad286922d468aa67a20d2514349519493460a107310b528cf65253146676bf08728ca9a48a910eb541cf4519a220e7b0544c54a4854c965a28c37d4d423d5218b892cb45fbd5323d43f693312923f6622de4b210fe4f88908934a2d6f3d9d8a31a246549519353457f3b24a5fc5d058a84dafc7f173988fe5b0a22da5c2426b4b9465fa642dcfda4c163e9d)))))
(br 149
(br 99
(k 6 9 0x4f692d12a2710c21ed3254612951fa4a8fd2b4e22567a2127ea8c9321d9a8908d6687ea8d2111acd4163e26496a7e324997ec167aa70a54fe4a5392d4643794ef54944ccf552b1)
(k 7 12 0x50c88d84852228b2c42327b9bb3c2fe862fc5fb3e0e14f3d334b108f9eb3d8e818d7e8929cb188d0c2fccd1c49e99a95448fd25b2524a994e89549563074b89ba4ab110e3cb3c2236b5399e8d16b5396267aa44e89921d4efd17e136bf4a840a5d4e6798d473303e99b113d54e5349d1473527a58c44588a751bd6661ea9d0f5a1a2c2a6762a6220ba8d7aa8d9f0f))
(br 77
(k 6 11 0x80a4ac158a429e9074942552583aa59e06b68a0f3d484b14bccc266028f99e0fb494f4134954ecc4f509d1e67b251825bc0666a30a5286022033d44883ccd26c7)
(br 157
(k 7 11 0x33cd14ecc42dd3b0108bc04b655c80a4a57e7ab741c27c9d6687aa7d824f4615b9ae667f2c64fcb60cd46a6a532924f5f23366b0799a5c2c64acf47b4483ccf4cd41515499070998c9ed62c71258aa3e0ff0f809190f30f678a4c55313d52527a9a844a7a6b5bc0666a3)
(k 6 10 0x1013d479669824eadc9704ebd56f0f09d9e866a86023042dc7f80a75ea1fca747d4627a96a9c3f9594f50546c7c2549913293809058fd6d8e7b)))))
(br 84
(k 7 11 0xc12d54256841a2cc111741ad5131513d448997aac4569ea49432cc53d2468ac6445a24f55b8f509b2d23e7a9b498a327abf582a712b2348b5391914e4ad6b3d4484866292a7ab74a8a707553a4ac106348431cae7a8ead542cf0ad2248312b2b15b250be41bd62e33ca69fa31a5648e2e3f59e7507eb04cf3a90a36a1d4ec5)
(br 139
(k 7 11 0xcf17e609622fd9f491094a8cf53692c517e16e832fe2a17e40a845fa559e21464a558b310b7324bf8a89517e4da859e1a448d2ac962c941363fd25825f94962bd46091a254770d667afc895b98a2628aa0c4ac8c3389e6796cbf4d867a6c1dd36c10954d9123badc3bb1433d335b98abfa489b17e5ba045fa55421fcb4a433b2433317e274893256e62cc5eb01)
(k 7 10 0xc12fcf50997aa748f96e5fa24296327aac49991992a12c513a58925628bf10f3193a1328d8fb044d97ecf109828691e48967b152b2b17e58880a3e67ad63212acf2d5fa2842956a295170124653818d4f23808bf47d9e955b8a11e452b2464a7d8b21)))))))
(br 131
(br 101
(br 145
(br 99
(br 93
(k 4 5 0x16a972548c8fe9904aa6552464af9fd6293)
(br 98
(k 6 9 0x7912f96c2484a7c4b53d499bc3d93618d3ead252243633186f0f27d42526b112a535621526f968b18491f12e3bc3c4b97c21926999bcf2ab102489624a83187d94a7e3e2529f1bcfeaf)
(k 7 11 0x19a9e98d5a9f12a4f4f2ab21e28438a563e43c4c92b1f59892a7a79212951129087f1bd2b2954a4c3c9214c99a265661f4993355e136264ff3d09b3d956cd5ac0427c4fa4e4e0a11f46f59d25210c694cd4fe0ab3d13e4cb344cab6324f552b1)))
(br 93
(k 6 9 0x7d26a991261329b67cac4999e318b53b8cf2d6421329395aa42b6120971fd5a9318d32f90588fa849fd262549312141a659eb3)
(br 87
(br 103
(k 6 10 0x99062d8cc72b16216ea26285893b092527d2666a90a7c358c5588994a8952652518b099588ca6642a90794e93549d195088d255521ad32b3)
(k 7 9 0x27cb3121242b754966237354853f2913a1f49d908509fc909214fa756701049637299a84a64e7d909294ac4c94194c852a27a2653af513d37a5552b10c61f6522ac632966f5488498d2911f10cdea911f31a56564a47d9080f33da2c95091564f895319f5f2c5))
(br 75
(k 7 9 0x7962aac628930dac556be4809574cd214e84aa432962862be462c855a9f13d0ad90ca52624cab242c34e909212ab12194a7c97a429e93d486666f0f21e642c362aa4878794f89aa7c939481be7a66cce3e1fc6f41437b3499cd49ac8602b3)
(br 63
(k 7 11 0x58a36236b167867a55212c52619e84a548d93ab13e46796b215baa42668dca56290827513332b44a66690ac59a0de411e44a6668dac44cc85529f09492d1e59f3319f1b378cf84925424508794a53f336696a19f092d494a430f1294f8b51f59f1b11992a6a212b707d3ca7e9a0a6b70a63ea7e524847967ccd3ab3)
(k 6 9 0x15227566cf12b5596e7c84a8cf3b89512ab1274ceab1f290879254b195a4d5219ea903cb3cee9d094cd53a1869d12acf27a935499d670f))))))
(br 153
(br 124
(k 7 11 0xfd3352eb318e9f12f4b98eab2dc285660ab195698e2b4fd4448d11997a43291333d54a4c4248b4988b4253e25438a7d560931bcf2ab6391108b9dcf437a120bb3b45a7c848deab242c354b1454d162429ea2cba4b4459133d065969fa9ec644993d3f516c53c8599fc37a1e8b4ab3c23eb39d859c7d0f0833fd1c25d5b2f498ad2a44a6d68b5b88d116389124aaa59ebb)
(br 151
(br 99
(k 6 9 0x949bd8aa90de2a506b11092648caa26f5486f58a4c44879628d61743d5131116244cd4a8a4cae2c4506a2314a94d6126b4f82267aa915a38c64a0b14deab)
(k 7 12 0x62a5c62aec678ad4984e99eb56189d2b56e8b15a0e33528264b1462ab52e9f04f4fce605f9fa4d761022ea74c505d87a4c2ec9d27adc4e8d64a4ba3ca7c6f05713e961c61ecf458c30508e24f175869d05d2986f558790ab4e97586c50ca314ba4461249e429aa4d2ea9))
(br 136
(k 7 11 0x8d8fa5c47d354b9fc5484bacc968eaa93f8b125c45aa458b1e76931532428b548cd59adc59952c31224ec41ca59a1eb21335164a441ced8e10f6b18b5324266ca41e67a66ced2e9f0c54b897598c54f86f484629121ea893ccf439ac552112b506694d3e314df5363aac4a96a2432d079509124acf552cf)
(k 7 11 0x9309d59a7c37aacb733c15a509fccf15abb5987f1bc424614ea7c4fd6f0f17654b3d2b5910f2dc7f19ebb5984aa75521069f26a2b6b2ab63ac43f8c75583facc0df353fac53e162b35bb341fd66458a79ea7f18a9aa5d3e40455bd44fd56a6292953144ebd59f21))))
(br 149
(br 97
(k 6 8 0x54c3c3f5425a90f22553150a99791b94824d6654ca61e9d12e5690f21f2f13e37a1f2154b145480baa15a85d27a7954c3d16cf)
(br 89
(k 6 10 0x20a975588d3f53f1f1053352e4d61e4fa7454ac4bb11f4b9764246f6384a5054c9173b87a4c4e96a116b59388b12aaf16a4caed1a1dc16e1e579bcafaa63c90f21e6f4aa2d52cf)
(k 7 11 0x8b23e628a2922909bd9eaf0b115e63b14265094a88931552222893150963c7d56730cf2124bce6a98782547987b3c9f93e3784ed525d2561ead4584246f0de849758aa9087b15f24f92154ab52e038a56529924a2a67937a12c50de265210de95949252648f98b0997aa425489548791bd254258ab16391f12f2f12a588c513584e0e5f0f12a1e49554b3d7693)))
(br 141
(k 7 11 0x84d4cc30b12acb74183796e4959e950de5aac6a661aa4152fd4d49a98aab1165aadc24556cfa989f314cf61c84618c32ae8e1fa9516ecd0feb10b7325fa334c95ad2492987359d8b51fa5aa245593e5ba7454ac42753e5b9fc1faa937956cfa9acc2047f9d96e0b58fcedfa54c284c57ed1e4305)
(br 99
(k 6 8 0xab054ac5561324d4fab14fa0c8facc59962284949291e64ab13e9164641f4f24aca41fd2a4f4f31f24a8cac53293)
(br 124
(k 6 8 0x7eb1430d8a9715a558cf598cf61c3c22c4b4fd4952ab367abc1e49511687ab52619f0f1532528a87a6566bb)
(k 7 10 0x2a652e4a4cabc57a2cc31622ec9524ab1418b11294a9629922a3c92a8b498b154c4c94b92a4e6a22a455173f43d86a91623363e11a8ca1d7624a9523e5db343f87f2a576b1948117293fcfc3f99eaf252459192a64a1031f33d6abb22a94c9e9225caf52c87a028a94b43d9e8b0b52650e24aa92d49967aee6ab3)))))))
(br 97
(br 93
(br 130
(k 5 7 0x444315224cc846293f43d5af9048cf34912f91a6d5ac710f469322467711a91a4d5ad1)
(br 144
(k 6 10 0xad1069d2d488d3c1ea838bcfc968c588cbc3d43d4934d53ad141b3c3f529a4a5a7a8c588cac4fccf3b9eb1b0c57c8ad1ea1ea4f9aa3262a75a215a794b58e26c931a27aa0d5323)
(br 151
(k 7 10 0x222ab02ec967e4fc225073348e5a25b25224c521e95a2ead8881064f99c944452b9f91944666892be91ab692a9266444ad2a43ba967620349294ad2a4ba24a80a9423e92ad0891faa4f20d29b2644da9441aa44dab49ec715a9182ecce9225d334fd0f15ac79d8974fcc71564d4932dc4e975073304fbd95163c8e5ad1)
(k 6 9 0x31487ab443e571113f33e6687b443149d2b63299a56f922215a44c461e257119f82fb141350e2ea243589e87bd66a089548ab56c442349b5690f54c8d8e136a91524ea244eb1499a4687ab5f33d))))
(br 99
(k 6 8 0x20a8d1429dc3c4d92b21e4fcecd6a9149494d13595b90a940d6839786b25f2b035aa65f3b415271514226d2609b2acf22ea8452bd66701)
(br 141
(br 103
(k 6 9 0x2a44d5521fa92aa4b559cf4548c54287709b54b165a12396aa41ed664a5169d50c84599a222d4204f50a2e2e2144a516a15aafc2cd3a5a9291234916668d654305)
(br 98
(k 5 9 0xa155a1e213175fa2c5fb44428891094a57e712da7c41452afda22fd054fa5c48d359ea42a9)
(k 7 13 0x68c14508b35aafc2856a2fe2e688bf45cd144c0421f29599295493508920dea50a1ea945d0e43c7aa7c3d53e80c5c4d4b75093f27deb299085ba03210deb310a7aa7e0a1427a93b2944d666286a66f2dc284e25bd1d663d53e1f49d9431176d7a9c5a32910913e34ca66a3d5fa5b89b3f4509eb3512938912b745c5d7e9d)))
(br 135
(br 149
(k 6 8 0x67b444f526444f544aa415256a4e524a53b4450562893252889ea8b679c427aa949894aa42851654b3c54b162233deb25)
(k 7 11 0x18a274d12a59eab222978889eaa99a9a27c8b30c554c44548a0cbda2f555ccc8aa523044993a67a033d16a1c53abf9a849cbc08b35a242247aa74d6839ecd5522529d0bf41516c514a2cca54d52e4ec0459916cf6893d0714165224c8c952839ea742d9524153d4b84153d49db516c517e2a44653a839eb3df33b))
(br 75
(br 153
(k 7 11 0x1154442a51262a46494c57ccf427d262a4d1404f53e5234e89b0e24daa43caad8b210f52853a629210f54e98a44aad3e2847a84d93d429d23288a6aa49ea890ba7e95649536c554852a2c7aaada32f09d9796a0a145cd43f54288cad3e222891269d5983ea84a53146289da569338a7445cbda2bf)
(k 7 10 0xd11522a4d126cac14268d6e4e262aca4ea126a68cee2a9d277010a1928bf10992cae8e0f264c845fb449785d48e42a9adb1420a9f166bf05b5f89aa9497aa58a344469fab32a62b3f9d87e8a122553151054f97ec51054f8c55fc9e5693))
(br 69
(br 153
(br 95
(k 6 9 0x4548c873594d24cc8420542d109f346b224c690d2a13d643290ba42519485021427a9766a25a714056f1713a4281a62e1a46f94a744a4e2cf50a22b5)
(br 144
(k 6 9 0xab2f8de92b14969ea45cba4b52f928871412eaac5ba4f2915717a4a7422e4389e9d509eb010c516a7116a51d114d4baa1378711e5562d506cf)
(k 7 13 0x11113a05b26aa59f494049a9a28c862cd4d118a549a29a97479ad854b3c5085d2da7692284d108b9754335808cf16a1753b1719e4653ad10f54eaa5060895489ac547ad053a5d55cbc20d5215689156c516a05f5098a449744493552cf8892524ac51522d90655b3df33d)))
(k 7 11 0x4d4b79dafc27cb65fa4c558a124d115f83f5272f0fd49c14bf9dc54445565f8871e5052fe76c51054458a4f496c15116788f0d61746b4564a314e280a7c498da4896abf0f94d67a1f29a96cb55fb3e7727))
(k 6 10 0x2fd114f8d12a42a49d6898a80a7e475b09f62a022a4d12cd9e0b367aa450a7666ab0a962a228287ca757f2b)))))))
(br 93
(br 145
(br 104
(br 130
(k 6 9 0xa49e4c146c524ee31d262b44bace3f5118e978a8aacb38f99f2d12607787a3f5111a4a9132d55849a449557b144490f4692a48896a3c9325a915689512956a455eb7)
(br 74
(k 7 11 0x6295e24d1f468a4d652956c242b55f211521a56e0f284aac4a51f2daa51a47c932a4244ee4985b1ad5eb75683caac9315649aa53b25236848c524ccf18d5e212a94681c4ee7b112388731dd52ab10938952934ecd4558ab26a934e9092bcc64251a2748d5496ef50ad3d8af99c8fd5cc72bd260be19e971f1232f077aba4248abd5613c20c79308eeaf5b836a3457adc2bc7724ec64e92990aa59f2d)
(k 7 9 0x1268d19f2b15a106cfa6c646291a23c7755863a3caf498ad1268d2456f2515e2bd2623caf558af5b8a92dd9f2d23e2753524aa29e5262969124b0f15b45579330cf2649e33d237b156c796cbc24d523d53224d5a1327d1265b8932de8aad578558f6af24c3d9273504f67a6a62952f54e8ad264c519ea92de5b21)))
(br 139
(br 87
(k 7 12 0x1251532d14a4c8815698a54d147ca447c95140533051222469a4e952b104cc950140880a3566cd07d1ea62d6ce21f49d418cd80c840e6994d9523155148454aa262d14c61ac2465a835b86b10c46a0ca0922ab039a6c7f4c952484911fe92cfa589699432a829ac844192d31a463695)
(br 103
(k 6 11 0x24283264486329d15146499928489f49980a6c3349b0809fd6266a254a1dc674e8674cacc1956d8ca4aa903ed249a123252932d348891e42de932d0f29d2a4ee03c9fe9699d25291363fa65ea95)
(k 7 10 0x3dbd44d9224c84c9ed2b2d25a7a8929dc4aa432d0b75b52af58dd3c2a4c70ee34a565a16e957a9638884aa42b710128a9ad24ee969eb4ba7a3c2651a1dd565b85bd145b683250fe629565bcb52a24b4b16e9d1ea92ab42acb73bcb5622dca492a4cd14a487f4ccb60a0c72796e9b0955b9fd9b1f)))
(br 99
(k 7 13 0x2b487a3e7d096b355a5256309119b18b1a88cd84ad42551a2ce7a4648fa5b3d34a64095849de5e1dc1f489254839e8ee4511a4483cb14a94252a5b0993c84947e2f9cd2a1cc83669c63e1dc3ba0c30a7a4b8ef1f27a92c461eab24a5882aac49e94992a0a793e8792547d4b40f92aa5a65268a91fd2a3ecf5322ce2a454c3eba1d56796a543eac61293)
(br 124
(k 7 10 0xb718a3152aab2cc5994a4e8a52758a18aab13a96add2b2513a2764a2758a5690f5142453392a74ad16e9493355cb52a254ad66c24558b3090cb52aab348cd2b45453d398c6955788c9e49895a4c5459ea552699)
(br 89
(k 6 9 0x7157a741fe129512157a64a587f8f87f8795e9313a4a840b34b1848a50e29d0d22347f4acf2953e8a50e29d5a857a54b14ac4d92641c8532cf)
(k 7 11 0xb73141e526558792bcc67d0fe33d363d4932bcc69910f9485799f4919e55d4587ca64a0cf969a419f2d55936f50cf3893693156498a291b2954490cf4c6af4c8a2a4c19e3e3155eab26a8888d3163e2ac8d7ac3e132b0ee1ea95468b16794511b0f2accf958b10e27aa544f65a579eb210f27a95a2353d33c1e67a934acad321627719f2b4856aa9))))))
(br 153
(br 73
(br 151
(k 6 10 0x4b49aaa4254ad314ba44be4496ba9695ad125a18495212897c8895482766b6568cfc678a91352ea5c344ba4aaacbe3457e8b07e1ccb14797e3146297458a252ec7)
(k 7 10 0x3442ad294abe4254b19f8b18791925a4ecd57e17eb331e222333d13d87a3e92a1c9fa3e87a55f33b2969092959911478952c47ca229ac867e254b313ad10c5958ad4587146567115fd1c599a221f674a84eb457e344f590895a5444acc4aaa622121929c48909d43b44a29513f4d225a7ea2c9d98a55f2cf))
(br 103
(k 7 12 0x4189da1d66f90ab39840c653141c5c204a54190e1f5362a4549668908f225522ac874eb465a5b12a116ab2a5a20a926cb1a4acc2a49596b465225b191524cb44948a52de5a958b8929c4d113a66a247e855906b796a55f26919a3e8135533d44859c953d4ac445f99a9092b1111625d11294a9507174a8a489544a941fd2a4dac48b8839aa656620c41a5221e6a9d2520e6959aaada2f5)
(br 91
(k 7 10 0x9525f17122235524ab44909f21c5521f290a2e834a846aa5a20c6712b44255aa91f290a2e9515a4fd2f4692ad12dcb44f4cd25e9e98df21c4952ac838bc7c568c65589ea24ad5489e9848498d2a5653d10e55be5214596d334c52b441a562f11)
(br 85
(k 7 10 0x19a5fa2c2e94a8314a6318e689197ca2e4565e2128ba5447aa4ac88d9ab44b72d10e31e5e19c9a94a878bc7c4851e344c75f88f1224d6d2bf8bbd44495a628f94851623446ab4c509a7aa242465e71638891128d0e67127ac54a8f5314891169512a8ba3d5311)
(br 139
(k 7 10 0x10252c7c4091f14af50d73b59838acc39a5622bf0ce14b192542eb465a46521102612363e13a4a97446a95ea3d622830f52348fa045d1014665ea51eb11418f526a40a54992942254a524ad4ac457e63)
(k 7 9 0x83107351065ac445fab29ab4487a3e43c61889254649934506f91359f97e4d4d226b0f47df212a54a0c1c69e334b58fa5c4ac3c1fc8b2d6929aafe22b310214a294c6f92a42e8c6d19689712e398a90c24cbe5064f8f86331456be4878b541aa6232f))))))
(br 141
(br 139
(k 7 8 0x6787f5facc8317e59cb46795616e7f419dc908a54183dacc5296e833f899254a509d6892b432da3dacd7ef505bc84e6598770ee39a5556344732cd7e294b7095344ba9114a2ad3a54c849489554bf506af)
(k 7 11 0x5aa0c3d54a8287f3f4b5a485aaa66ab30b59a8bf2bda23443155e5054f4ad2a17c3892aaf5484aabcbf68d1e86ab1060834aabd0f4849dad55212d41a542bd2215e834ac15a2b709a8c6950ab4a97e15e9582b468626a4d6770f14abf13a4ac1566cf))
(br 73
(br 68
(k 6 9 0x4f4f5424d11fa345525f0d1978f933cc52b4d15f9c42fd164461268d24444f58786d3f4389fb0f4c8a96892f44497c3e1295)
(br 57
(k 6 9 0x43c3892a68afc689525f152564f54252b11047578478be5797ed1ab8951f228b094a9a2c5099495097ca22a99fd1c8487d4258a47d114252a2967d4269205bb1c464b2f)
(k 7 10 0x28e67a54ad07e9852a25a9567a6451d2a4455b092760e2af2fe8e2559f250ad9491a67b443c8ad15aa915aaf22a88afc21ea94ab3d162b438b1494a5ea3a561219eb325467a6c87a1335314a389d9789567aa64a4d4fd20a97a3e8d0aba766a4692954b3da25d)))
(br 89
(k 6 9 0x1254447e96b1f22a88a4a5aafc689294ac3c4aa9611b4b5785292a92985115fc5c52ca5468894d95213ad13888d0714e9525d13222c8754ad64a57d4b08b4dafc45c3d2acf)
(k 7 12 0x2dc447b23e5797e2931f4084ad7c23ebf4988c5c222ad548f9112a9558a96791111fa597f1722e439174ed7e3e59a33622ab1a2cf389173456b4ec23e57d2cbf8b9ec3465e8b98ca387318d1a3d4891127318cee0c6ad8882be2a5d235a2ab1a2cfa491145c88dac889ec2363e47d3d4a4ba2bb5925b0988aac5461e47d11978a527a949743d5163d6131155857b459e8b98d2b43))))))
(br 89
(br 145
(br 103
(br 87
(k 7 11 0x33502f53443e8fea10a13443c9a319a5a0c5363223268a6a9d908d182854692a113b19669c4549322849d8293523719095a76128166c942949916c9b3e91a0b6a166c0490942524d29487d45cf225b2927487cf5174955228a90a6d3295)
(k 7 12 0x1e44f4f53c96c2dc7fa492b2712a5ba4a3383ed2495494a13f80fb3d3ca0b49494b71b12a9292168c3c908890f2a121268c9c909631b1433da4a4a25a9ea4a7323646e2e26d1b929fd2aa924e13e54d2636274a19089d2860ab509520cce2ac2550142c6ce614a4ad2c2254a1f4378fb4b4e94920292a934b5096c848508de9d4b458c247999a6cfecd))
(br 128
(k 7 13 0x2d468a5c0ab4b49b1c26c9eaa27b63a4e7f0c12764e1ac60a6c2d66a4f54994abe82c9c60c6cfe345332ac8496a909a31b4ba7c2c4cd4b90520a4ad74cd63c7c25cf55594113b5d4d63e12eab13a4b9bc4eadcd62dc7b3f89d3041e696c749c3c688cd8f84a9366f09b66a7c28441669ecfe09f5a94a4a9327d2429d16a90a2ecd35868c841e4fa4ab1d26af)
(br 88
(k 7 10 0x42943334f9332564e7309eaa52a126a992c3c7a95a8d854c6d062529b43c54c6e4a2a48b92746e92c14a9fc4653e1292ad9b33426924252a4d52b21f4192a5c2ae7a99892a4ebe4961e3f87b2ae3ec7)
(br 78
(k 7 10 0x3fb356306896d3e24d5e3fc9c25c5b4f95e27c37adcff1b0929ecfe49c3c27c66d5cb5578a0a1295494d187c7c398cd4b835adcfe1fc9324e3fbd452a522dcf26896d3e4f48b96e950fe8b956cd8f86f2ac92ade1f33)
(k 7 11 0x60a553d13630676cd25c66868c14cd388cd12937b05094ac3c2ae7a668ab4ab1c5798e558af4c860c3c99a5caf15f92b1e7a43cc12bc425564953d4cb1d2a43c57d51929a2c78290f13d87b044fa6687a5c415a24aa4a3f8425254ad8e3e4f52587b1c93aae27a63a549928a63c94d1b1abe5293)))))
(br 141
(br 139
(br 103
(k 6 11 0x98a840febf6892150d241a69298a542fcb63fa432513e4e8bf52a761fd42b5149909621fa671fd2aa90f69683f5134916aa1458fd33b345250166852bf4cd37827692d11532540696af)
(k 7 10 0x27cbf0a992a0a29498a857e7f19a1bcb72833f16e7f5f82dcf721334578febf9490516e55afe2a9d0a117ef5998ce2fcc11eaa93fac40b74ecfd3e0734eadc3d666fd5f8a54eca1262c122a3da74fe0de529925f9fd5f01))
(br 130
(k 7 10 0x16b1f4ba24b1192608c95a9fc688689fd023f4689fd924844ead4fd1927fa98689927fa3a7c669275a8648deb544892b35621bc46d1d3aab09da481eb4944a7516224a168adc4f49eabd2a80a4a08bac8fd3ea7492b342751250ad69216da4ad5a2cf)
(br 103
(k 7 10 0x2c44593568c845093b284e21fe4abf09b2dcd21fd429514268921388a19286f0de43d16692852aa92924d54220250a9642264a50fa52a857eb51524c94226b0f4a9493450114a9590abc2d512508a192844ad5218085b9a4af07b37a852acd)
(k 7 11 0x5a9523252e8912e54ac4508a55f8f5649fc3d53a4d4a14b8cd578d1324fe47c2dcd4c92bc9a9a216d927f9d83d4af1125b4ecd42852e5784e912bf334b71915e27ac14184a96ca13d52e7fa3a7c6696a16b3d2fd123d44d92ecd12aa95893524287b341748f9bce64588b9d8459c68ebf4eaac4489b588d1508a116d2a224b1668b15486697e469cc0f6a09427ad4cde7f13f2d8de55a1e5fa2d3ab7))))
(br 103
(k 7 10 0x2a49d2d466952951115496b252422e8a49c57e21e714a8494712e913336689ea43492972527a4b5119993b4461e955483451a54c949da92889c56a8b1426896a0cd5aa844eb44e2174b519a2ec3e4a22f4b24a909bc45c3d2aaf)
(br 146
(k 6 9 0x2fc549749f21e4f5055797e2bca92e82dabd3f2909316aaf43e524a6669d0a98785fa4c5692aab27d2e2a58eb1)
(br 74
(k 6 10 0x87aacde84a5c17e7b8bb1c5798e21e8b17eaf0794251245887a2e76c794a4c55a0a4cd0f94a2e9d1524252e0deab45d8eb1)
(k 7 10 0x22ebf05faad8e20aab4bc7c468f6334939bc45afd569d088ccd568bac44cd093452e3458e3789731d7e252d157a4c3460a09b49222ad5f83452f0518e4b89756afccd8f905182bf0af5fab48ab4431d124162a3445fa2c3797ec71a2af94d252622a1a29394a2ebf33490a0a4a57e4cc90ca5054f84cd16bf5587e96aaf8bd253a71))))))
(br 145
(br 99
(br 98
(k 7 9 0x11aa115224d5e5d12d4252e4950915e7d49ac4368688d139ca4a957894933549bc54b465a1a35d1a32d84a541427314243ad8969be664b53d0df2f2da84a770f2bd2620a9e96c94a0a425455b64a969c63e79)
(k 7 12 0x9687d9e9e43c8d196a129512527a95878d114a7d0e25487d1bd4a955789681f6db4b929259e9e50513d415253c895b465a3461257a563e930ba26c57cf52a57424ce24dd342bd373d3c89166c04404fa449422433d14256d249515f01938cd53497154ad8c93d25552b1))
(br 87
(br 104
(k 6 8 0x1f64f2940424495968facf07114279968fa25290d75450e2348f32d4ab14628832e8f249d0133c3e8f53cb16421747d1e52a9d)
(k 7 12 0xc9334359250714698cf2c5090b36022929392718e6a909f4a4a6a90b35624ac1f5625ad24588cd0fab194cd52167921284b162a7c4f5924e9626785f25a7145d0911e24cf32562aa44e901668992a452d231721ea5cac13a918b8cd4cc859e13af948454a2e5150f7ca4341038d661249509a5894c94ae93b0987cad8a95))
(br 75
(k 7 11 0x10568ad4959337c93349d3e162f5255521093693b0109599c7da2c91334a4c92c66a908c94843ca132b4a933257250f536a570954893424274d63c92a84c3c4e8f223e799293d4accdf23d52d25b2115a44c14a2a1e99a0a3d642790a0cce3e13f3396a55a2c5)
(k 7 10 0x18af918aa90c5404ded10d15a8d162a7c2d53e255524b49d2d5a2cf1a22742859ab1152c54f8c518a66a544498a4b4c54aaa45aa5ad10a94a99d9f1b14124a47c7784cad8a6684f4f224c9e9cd2ac57c83b992254909dc4a9cd8a9d6884eb247aac42759248492a429e9e44ea558a5b27a4989567962212932558a242c533d1f18af54e9cd530f))))
(br 139
(k 7 10 0x20ab50a654b1454ac4cd1bc628cd314c99fa7c4a8d14e8a18fd2de669d31516bf26617e5ad24a1a19333384aa152d39b3c2553a2a5622c4c50e743a385898b53359053f52124266952688fd484734ad0d9eaf)
(br 130
(k 6 9 0x714944e96264929325596299e95162809fa5b8c915eaca543ca2d8a50d9f211273f5925b8a4c7d6a11ab5809473240f3594a52aaf6294904a4e7434aabd9ed1)
(k 7 12 0x16e9d31450b3c648e29a8bf7e88b5b8af22d8a22d9e18c5799a64884c7caf629ce56950cf0c54bbd4a19984d59aa49cc3258a970b166916f528464890b35623f521629214d59eafa9a7c4b49d4a85a916895b95d24a5310e4aa428b628792c44cd1639a544ac859ea918a6788f9ea57d4cd62a457adc9a8734ceba4ce5ac54a8459471427ad4ce641a757ed1))))))))
(br 101
(br 124
(br 140
(k 6 11 0xc5046b3d4666867a8ccda1a9c29d562b4cd4996b67a6428dfa1673b2dc4fd52314a145966cf2ae7a56849a659b3327a4849985999c790f23f511358cf2ea2e773d5484588122d42fd2b546c3)
(br 152
(br 98
(k 6 11 0x2b44151aaf14d41482d0d4e29d099189eaa4ad9da4c415124a95e639095490951aac24c8b5695eb70815395e29c8b225462673d3f552cf022cd62ecf5520fea92848506d95a2456a2d46c3)
(k 7 11 0xfd19ab30ba4aaa4b716ea8ab42867a568335672308d2a67a7eaac9e8b366add131f19a3356e4cd3d2b5864f45bd0e5e12a82a342dd12cd2b43351219caf4a8a895e6356cf646a725e918a95b893116b74a8a1846a2e76931325450537c8c91add5abb11a08b2ea8d5215f455b44696ea1a822de673d3f52a1468d14353a660baa961cf542cf))
(br 149
(k 7 11 0xa967d34fd16619d2315299aad1213254a257611a1bd532353850a344cd4244aa59e0a77ea843a94e6785d44aa5873d22a4541bd7648d4f3d468acada84a4c28d2653b0d52ad15e42453a13234ed26414849e499a129511a4aabc84aa4225333e8ad84a8d562da812aca92bc53ada34a123ea8d9e039a4c971128b9eaa45086d4495a3ea8d86c5)
(k 7 12 0xfd10528eda284952669dbf47d14182a36c22a463aad0528d12c5276918a0c8d3b8aab4504fa5396e18eab9989fa9cacacc59ccd9e0cd59a4c31d56578cf599f433e6a2a526999d82dccd538a94ccfc284ad29d1a5487d62b1c54882904f25797653d635387d2655a24ca75087d16ecd44ace473d))))
(br 99
(br 145
(br 98
(k 6 11 0xa91121e5627d424414daa7106256b69e64a53889256506ba909e4fa1621dd2a44d744bab612ab2624a67a1b4551522c53d10e52af20a58c2448a0279ae8552bc4aa0a58c24849e6561e6426f)
(k 7 11 0x45420a8d3dc7c2b489318a1252894686f1271f54cf49a8952cca94991d33490cf454a542a52a4d59a890a994aba90ab54e15b095dcc44c962508a72ec50ca4669464fd76991e51a2c4369669354c9490a4e174a3212408489f46dae8534fb2927a992aac66b01))
(br 85
(k 7 13 0x28c58acc14731425121bd2e19d669350c66889b5ab2405199accc06f44aa6671d14e8f84a53d49cfc53962b3959194f4f51c43cacc38cfe671114e56ca7629464f51526284b15262ba4654e8928253a12c50c54bc042c4a79f95f15a189aa5d1515a8c9014652f3f99cbc2d66a888ad4f4f5133195889e9ea7d0891de622267a8ca6526097225269a9f58b3b)
(k 6 9 0xb12a4315627d22c9e8a998a32990896294225c4c9b4895391918a14f3f8c9b4319098c90962a25622c6a8954794244761289037ac6a23c8c5849b5532f)))
(br 89
(br 145
(br 144
(k 6 8 0x13d04ca844c92aa72ee7b310b0a9d52152a72ed322659ef504cad4ee1869d265ea13ac3192b52667b01)
(br 154
(k 7 12 0x33c44c7c4254f4aca447cbb33d292752a6692b1dd63250b14e84e9632599bd4132f54e8812648d51c046696a4e8cd14e61a751229e92a8489948af274584d6554c8a32d4af64846cde411562ea8446e3a8915625465b0bd5533d)
(k 7 11 0x408a71fc53add2a255533d1422ec9356a7a5895f2dd9a1fc5b99e66994ad4ac9450d9e2548d2dca99ebd4a18f54696e2067a5889e82ca364b5f13ab766c0498a2a23e9d24c4a99a51a9c51b3c37aed1a24c949ea92a54a32c41750219ec33c89333cee44529089679e4bb37cf5532b)))
(br 103
(k 7 11 0x44aa6233d09924aa99e9ea2a6224f6529516e4653a49444c6552b109daca228e89ec451daf85bcf4f5466772113d5495f1164aaa446c66b249c49879aca360a2d43ea84950459e481254899eaa6232b1524c8a12a49957c549865a84f4ccee42284a9142810d617e7699518f54a4892644767a506624764aa94a8631324aaec449254aaa492a327aa756335)
(br 157
(k 7 12 0xb1a5ca893a3caec8aa021ac9ea32792565282a2c98854cf4339163cc147eca6563d6434111911633cf66b3313a5a849cac648e254c8438a9e99cd52eab0970891e67aa98a905485354ea02c3090a4c9d6191527516b7)
(k 7 11 0x4a52116a405511552e339294ecd458a52888b1162cd14e3352e33a766b3316a669125393a588791fa952c4b5162a9162cd2b224a5b19e6a9d94cac58a5229d9a415294e84a4fecd27a5653a2759b3599adc12695ca4f290853cae0ac3))))
(br 84
(br 149
(br 103
(k 6 9 0x91a6ac523224ca362d343c8890ce94a85464aa34315259198610922ceec50f2a1255269d06f22cee0de459748d916a31294458679508619bd11448a72228b0af919bd2b3d)
(k 7 11 0x12f292642a8f20ba5f45a1218a6d348bb117151766d0c584a5d3b2f09313d37b152e1bd1218a97454898882d50944844ac4c5ad9cc2256262a8c0be9d84946212c54ba4e5eab0a344844a8c9762817e5f1507944ca52625e94a8d4ec30952255618d1e2c4c551897112a38f894a8c2d9bd4e18d76254495eab106f3ca5c618c33ca12a305f4c87937aed2723))
(br 144
(k 6 9 0x5898a4eaacc3252232ab8acbc22d6e12e8b49856a331561cecb09431873b9e89d8cb3c678631dc5da44678de1bcc6a79e82646353cf5eb23)
(br 159
(k 7 12 0xb192a7b2308f29cda2f85f4588f0ca5f5d935424794bcbc92897a7ac52c66627b2546526254b14f63eab15a3d47acf6462544994e5dcbcb1368952c47a90923b338ccbc97a465a850eba99cbd2945cf512b712e4589e97d2624c48e7a7f3cb0c4496a849861de4a1c49e95930d3a8aa2e3226684849ca51161c64f23148958873133948938ecc450d233b87324d239ec952acf)
(br 103
(k 6 10 0x31448c22e534b4bd12254ef3124650cef250b1d0d2331837a8451986aea82892829598848a5440a864b3d0e66194331892d0cee0e3331ac46a8d1719)
(k 7 10 0x8b44cf5154cd3b27a2d67624d1f456862251599aac2672f236a1a6645cf5124c5198aadc9498a4a53d3152e4a431cf51227b3b4662ac305314e4a98b3d0a34f4c6890b55d8ab1bd8a779885317658a526505131cf49489d1b58a779285893b251325595d318993b8774ecf5eb23)))))
(br 144
(k 7 10 0x94cfc4c58b2b18b2f4ec2bf4353a62b71351327f2de7a4ad3d62c8c92834cf51d2754e2ecaf4cb3c2ec949198aab43151556ced2618a808ad8ad0c5693b3b5b88aa02b508ccee2aad618c524c5a98a5bd8c27aa12655e5b939265195ad0c4f5428cb0d9e8b)
(k 7 9 0xf2bb314388bb4688925d8b2f26a24d334a4e229d1a224848f21cd929762aac539625d8bb388af0f257aed1a4243ea12970fa849dc9315610d5e6f62c8c5793a2bc9d9a9292ece220a94a4619d46af4691120b6911148d5e1f4691e5464ece44e86f22d5e51ca58acf))))))
(br 97
(br 122
(br 128
(k 7 11 0x13b1324e8c133d425b844a8d92193354854a26467a84a514a9d40c5c4d582485051314d4f61e683174eacc4f6363065e28cc114a4266a9d8b87d4f41b5465da3449422547351322ca72b4cf51a1e58a9d91b442962ec7)
(br 103
(k 7 10 0xa71199da56a30bf4e8bf5082ecbd4a1436507f3166e89518c5286428b0bf8ba46232839da56b31358b879284991124ccd444a963a26e9ec841c54b1d9d84592e5d85d51a344e54ec59585d8a7495462767a8d106538794f52e51b1646d1)
(br 153
(k 7 13 0x5f8e228cbfb6a4b350a55f946810f20ff175facc4d50e4fd239e827c965ea92465863a9a8e22787f3f471a083f93d548e31db6a6e2a428d5723152426a32f92b44224a56391d48c446b256912871133d28d5224618244a1e6a9d26a91aa48ba6a91a8da2bb0a34494a2fd0228491aaca3295a228d2f4f552c50d147a5e34497aa50e304894ac97a46d131c95c5d46a7)
(k 7 13 0x20a8914a14b3744a8c972329892e8125629e62d113151a221ac9889795a9e5ea920a3c98e2349d68892a623c8798ed2c469374ed2b44a8d52bb1236891148d5231c4d5322749991b4430427c8d0648d1144aa57631c0992250a4ecc4c197b4407b3197aa482851cbda20a360cbd531b16e0d651d7cb7315a228ca69764be566b54c8d4f3d))))
(br 136
(br 146
(k 6 12 0x59d532ec60a2a67a2c6299e55976568ab9e97f3f2cc2b576c7038aed8e4f55323046a84b327aa994860acc5691ac711556a7aa95388cab456aa57624445a84a967852a2c9eaa58b2b)
(k 7 11 0x26a38b3c8aab433d420bacf176ad225521265da34498acaa2cf50912a99b87d234fd15a44aa54f3d0a52ec6796d2db3d7ca8c174899eaa66e146f927aa953b1420456b1ca93e5760fa56d64c511751844aa4c143a9e662b431552fd948f9284c11531d1667c8a754bf59e33c4194f3f0a96794eb30bb9db1c5d94e20d379dbe67b19))
(br 80
(br 157
(br 128
(k 5 7 0x4f42fe6a17e9d09d4488d67a8d031720a5f82fd269d908872fe6ab3)
(br 103
(k 7 10 0x344f91a24a451be516c51f208b7ca757e7127a0d28b9b88738aa411651cf5524a4e228c7b0f68b9bcac7c9a2296aca6aa913af93887ccf4689f25647154a1c24c8b4e84ebe4e2bf2b29aa8eda1669d2a416d5268a5c6887954a8c2d8a34bd215653d2f87927a5d2ba2e6f19)
(br 98
(k 6 8 0xbf9a94a90a2c4dd462952ed106917f314e89a9273751be44c50e24c5d978939084597e7a12b49cdd46a9)
(k 7 10 0x153314642e91a27af98ca0c344f92a451a2caf3708b26b2b2b8b70b72a6623e4838c95e2a45cf916e9a9170b35f94735b6c66669d1523048297e9d2a566146a94dc71459154f58e2524fe2aa92cc54894cdd6628c8aa1d16f90838ab1e324d4b30e2c70f251aa45497e518abaa228e9b199bc565693))))
(br 149
(br 171
(k 7 9 0x274949f2c522a5987ccf43a90f1505f399472954a4ca6a7a948c11fa60b460a1529d43894a2b3511b23252a913af951a9c5353d3189d5983da749727a408631ee6a17e46a3688909294d67aa599c4a5359ea8d52cf)
(k 7 10 0x99a742ccc72a65293314234f627af92d7294145f88c9f27d51cd516cf116639524e98a2528b679c4b582ea2c2ba8e6a4144f553294993325ca31ec82a528b4e8515f2a31294492e5b545535f252a2d8a1ec3da2c458f926ad13da8d9f3709d31e0a438fd1193e91a534f97e99c3eb043e5029d518870633f5f2234fd68a8cf6a7))
(br 141
(k 6 9 0x2cca955c27b6d5496733117459a22625f25d52c522e59c042748741566253312531925e4a6473d54851ca5a2a71464d4bf233214581be6b3d26b195488ca749eaa56647519495a2cf)
(k 7 10 0xd13e4538c141a031713a60acc7c92f45c9ebe4b6cd63226a639a32f9296b474f945c389179b93545edb190a6cbe6a4d62f01b9a2c5389d4556d29e324bd3592aac2ccc7344a9928c780851a9d013d8a707992946d108d53b1c9292567aa55723))))
(br 73
(br 149
(k 7 10 0xad047494a762a8cbb0a3538bb56a044bacc5688967898cbd8a4bc8925ec51f297ab62a224f99e8c52b44b97617ce67111a56ada9ea2652a9051afe3228c8d5685195b3d5488297f29388a912945552ad1f2948a5274a92b62b191f227a4754b166f3b)
(k 7 12 0x12f08b8ccd4b3232c70fd2b4a78cbe4909057c966638b331e4a07136a7ac780c8c194bf27a7ca24909f2ad459353e5212b56627aa963856844a8ca508951ab516f90f928cd6328ad1f2894585d2267ea927a3e6da27452c55299bacc6087152841c5552c78c93d2fc27a9d90ace033b))
(br 66
(k 7 11 0x3456d1a27c9353893f2cca5c5edb19028e7735146a9988890a527676f98c8a513b9eaa49587f106a99da75a3150f98c87ecada22a420a6f95b467aa7047546a9988469527ecec91a6a82a2a2a4a79e854a8e772b68b3c459f23e55623695b454e2469db44f95185399f1b14f2b0714388925e9e97c1ae62cf4593751ced52c5)
(br 128
(k 6 10 0x17e9d2941333532546112b73253a4648cd2cbf484325465fcd54a1125f992a307b8c92f4497e9d40c5c608bf27b2117f354eacc11a9759956246992242366ac15194ad1)
(br 140
(k 6 9 0x63a94b52a45a883549fc2056a3e552079639f54abb15222b4d3f54acf14654b14294817c952599213e462977351f28ba04a92ce6e08b67afce29d)
(k 7 12 0x22a679773714a519523f8992a5761533d67b444e844be4d15193d54b143e4a931cd62ccfe99846a428b2cc7eb1ca98a85293af92a445b1d763e4a96785195259a6e2a5067f26e2a506bb152469facf6888d2946485f4484dcda897c864a2d3768a8c9a9022049597e8b7ca74bf99e979469eaa58b31))))))))
(br 93
(br 145
(br 122
(br 84
(k 6 9 0x13113b2108f4a892a3d6211b254753545d473324a8e92b989314d49fc76b31f09d304b34989d2bd1b11ab76882567e7518d4e26a5b91e6b0a74ec84df3d)
(br 104
(k 6 10 0x264679569514123b593c89990a744f4848e2ab4a8ab4e89e9f49d4ccd44f60a4d6368496d06f4ccf4f224a9aa8c0de6b4c91206facc04f33d4ea342123ca7482a7a8955b1428d12468694252ab7)
(k 7 9 0x26467c5c126cf4c917849c45787d264f21136d848994262e8d2724483fabcc146d3284cd4505354c5098badc1ed12528931ec3cb3d2a12695212b11416093a33e12890fa304da999a84c9b4309124ca544ea1215f614ccd51ab3)))
(br 143
(br 104
(k 6 10 0x3f1ac7733c559bc424afc951a7b122518774aadc14e8d256120f651a766a28c2a5566796e958ed6433c63a18f65b8469ecb75386b92cf45194e29c9fab4b629d2528b43598989bd8a2ba774fd6f05)
(k 7 10 0x29cb68d26229ccd9a9c453a12c512a9298a52d5a4ad3f14e5b2767aa903f3d99e0e2538a74aa3656494679473d548b113aa333454cf66ab313d2b5563349524c7e31479256aec25462c43c92a8d1c4f6c719a2560a21253c155a4158a2dc6f13a568693352a990de518ad254f63049d5ba9e7af9))
(br 128
(k 6 8 0x1dc4a882a24ef170eeb30fa4693a234b79e9351673d34b4427a7b13284d0d661bc9ea650963a4c3369e29c13b35a7c5d2a2949d11a4ccf56615d4a867cd53d4c9f42566a62a75a2af)
(br 146
(k 7 12 0x2652913a3716266acc1baa41c66a3144a99a716384ad853d2b5676504cab6ca29e56ca456d9433e532b4a9352949d08d40ab44999e950792352a82a7a99598979624a9dc33e3a652a294cacb2cf426566ad5484ad453d152254e259ab45493267a52254792132f1eeca9d68abc4a484cad2a102c51c58e0f284a35662cc712b55311)
(br 152
(k 7 10 0x63a6463ad4c51329512a9087b59b446295a2752a2a482a256a17c2dd468323660a547ca3a2566a9d689dc3e4a9378ad182954c866a249584a4c1054ea7af94093d54884932b30a79ebe4484de53aa55a19a19b6530c24a711a234e63fa652a1331d1742f87b53ab42058a9d04eaaccf548ab628775ba55a2af)
(k 6 9 0x7c9531512a29c948af4c94e954684a96b3b14f1154cf43893d4a8a72542566a7119e9eaa55ed122e849a21a3215b4e21059da22ab24d3d4a85b60a9ec454ec5))))))
(br 149
(br 73
(k 7 12 0x2a4950895492b1118e5492a4454a2129544813509b6a24ad18a569c41fa55f3532121fa95496ae152ad24b0988cbc225f227438a65664949ea25522245b622225292766a710ee8d2a52acf2729491250d661e52a3148917ead1023c8ad549124d0a92e97e5f2421765e08ead5f9c414a549135d9788d3da55164649e844bf6b64d08728dfa5497c238bf3351271066cd4e254898a2caf0e2ab7ea55333b)
(br 103
(k 7 10 0x2a4d12541a3354aabcf50d11eb2523e88939116897aa54c743089256223448888b9aa55eb3307ab44fa26ad1222a94487aa34a94aa8c5293a4c9521a2a9ad8af4466e1324ed3b1913ad1388f5153119288722c889ed2ab3)
(br 85
(k 7 11 0x12a3e5a3530b0a3351528712a295a18d11526893452a55473b13b7c8a3999050634aa942267a52889314d12566af9a9c7c4c437a6a8926651a962ef513d7c8a9053bd5121e48952a5462a6a9ebe4c62a53f1517ea7af915a62a4b15a18448e2c73e49eaa47c83f31a56662a55b1532511a4258a3ea554711)
(k 7 11 0xd1254688c14a9ec5488b3052b4303890c8b11695a181e4e29ba9445a54f6b316a68952264b51fa40a6ad19ba8c519092134314e4252a7324a53a8e232f14a9a9194c498a32a54d6a22cc26a8e2a4544d65254c94668a8a66a528ccdb6c64254ad2a4a70875fa94c62348751b162214a2c495a18b10c6444f6955983da244a91a6097544c445492a25512a551d4426a5d44498a32a5438b137ccdeb17))))
(br 141
(br 139
(k 7 10 0x266690c550cb79c8a194a5bce4ef012524a56653cad26ab3b28cd26a950de9aace62254d114ab380abd1126248425687318087909598a6a8924a9a884d0cb34a9374c53551962a9a8837cc511222b4cd666f5)
(br 104
(k 6 9 0xba9a931263353b953579538f91d4d5eaab262808a334a3e1069557834a549ea25057aadc519662ccee5753d08d256b3058f84a98c4c93a4a9cc4eacd5ecf)
(k 7 12 0x1190ef0115a628ad316baaf44462a6a9d96ef52764751167a6a62841879a1a2c1eb5334a9d6e9504f48ccfd1256ad67626af5116c527a7aa548fa224451f3d66a8955931465254f48ebd43ba7a8c9ea4644fe222d4ef3d3d513350f52554b215b8774449e81ce7aaf445169567aa44c501465025293d3d5198884c67a265eb5d1eb339a9054d4466a62566aaf26280a324c5199acec8cc459eb3)))
(br 122
(k 6 10 0x9fc44479473511d638b39aa4c21335639a2ab0899a8a34d5a2cf089988a91523f378a94c441912594db19529092c3190995f96238a024ad0e6a4dc529624ad0c4ab362317)
(k 7 12 0xacb44f945d350951c5a2b713a5987ca2a7922d061548b274cd38c642dda24e5198bc044948cb1e524666a7c8f912f2c552638831c66a1c5f31940676930899ea7e59825552ab63851aaccf1124aadda23f429da25692b593349d8a9add4f3d7cc7c7c98a31cb33e67a4f4ad152b30569c65ec79289e983350a7a28cdb6c5c5699a2cd6223a9e95aa9278cd53cfc668cd53be63311)))))
(br 89
(br 145
(br 128
(br 104
(k 6 9 0x828d628d9e7d0973d5120aa429ad333d12e1ec26aaececd6b7236cf51a3446cd61461acf59ea34f647c3cbd5569d)
(br 122
(k 6 10 0xa33046693a4999e2649d3d93d334c7271826686096d1b379414984266a8bb048bb34f6334a3679fc518a3678a6cc54122eafcfd9a8d14a6088d27e8927e9566869282894253ab7)
(k 7 10 0x3eabd1f0cd8faad3b0b1294993684c926631267f3e86096b05469254d48ba4a84add3a7726245e7645e2a5749c8338b63fcee6317828b104ea9676a39aa2460895668cf1ec66aad1b5089333c9a9aca0aba7b46d5e16f33486773d)))
(br 146
(br 103
(k 6 10 0x13361162509333d0cd1424cabc9da5956f513a12938a548d5788d51cac5793a23684a3546d11465891b4ad2aa9)
(k 7 13 0x20a668d111b050994a58295334de11aa30c746c146398295252cd3d84a4d146a8c953356e09746c149533556a71ea66835cf5a207f94a844cbd51f3d8548f59eb45561e4adca51f3d56e9d0cd7a9421bc7b3f85593af5548f513aa1152955bac41825b2a44153d2b4f52dadc9e93d94cd426686c7a5812a679eaa49726acd27ac75591513552ccdabca65693))
(br 122
(k 7 12 0x18c7f2a4b71bc9902359268d7cf6236d1378cd2755618d052ad6ea704ee7a674995651853aac6f8dccc5195e668fe21237956cd0a353b451a2646f1a2ab548a742453b456f1f068975124c88d3ca122948d2655e272a12c4891e50966851a347f2dd3acf)
(br 152
(br 103
(k 6 9 0x13b0514ea314a53926cd27a45cb5828894a59a4ed2b46d46a11524f55e1529945e76275562253d8d8a395a545091a235525791d2b6a5a368d5188328d3ad1)
(k 7 12 0xc133421295639ecab14655adc18455d52994252a3e50966a0a41460a54cd94a4c8f91f52844b3446d2ab79493347da29d14213a9508d50b36521ec55b35050f93f85f46a8c9a8a368ade3e0ce6f18c609ecab46c8fadc8fa24252cd3da36252cd558f94856ea111a1ad1b379565bb467aa7))
(k 7 12 0x1ae2a2354e11aa367b4424ccf2f8cf4a8a9224d111a54a8446c454f3d23a8aa0a4548eb347cc14e24152a24ccf284949563e6762dca93e47ccecab44a0c0de8933d1a3f8b0a65521bd6e95082ade7e94833d46639584ba34b755a9e7a28d0513a12e89829c446846b3cb7518b727a8d82a9da31f)))))
(br 141
(br 103
(br 157
(k 6 12 0x4f4d1094cd546669355fa7a335170d63d8bf334e3354488b3f5211333545d2a26b3d4dda33116a2fc2ecf5a31914a5b8fd2de2f01)
(br 169
(k 6 13 0x2fda33540466c94b699b192325b9254ae6b3d94959828a98ea849e9a234482a04a5252b2cd64a8cabc2567a529411a33d5b93d27b253466a2049e88d68d660b1f)
(k 7 11 0x12b1fa5d2327e92133556a51a2b70a9508b74aa42928a168c74254a19fa562b2a3285a305089549255092a2749925468a4aa124b633d8256c71f55cd40a95aa843e916959e8b58cc44536629a8b7253353d8cd17f251465f93566cc6ca2572508d66cc452c044c93ad157a2317)))
(br 139
(k 6 8 0x4c42ad3a18cab53853cd53166bd450a2229caf92866a9c53abe632908d40846ce54a2359227689344998fef5a19fa2fc5f91268cec98bd56f01)
(k 7 12 0x589334d53a232cd53a842a66af527a7e89e97f253466a3f44ed647eb260b1f0a95886691b3d3d51953c442b643a9a55a9dea80a3e1ea334ab9ea9e2220292a8437a12113350cd44cf54e225a31f94adc4b9354396e47c68a948fa6735266b74e93d1339a9525bbd49ba67195884094a50cfd64a1c2751668ade033b)))
(br 103
(br 81
(k 6 12 0xf53da741f282d65114d5423d4a13447ca13354288127a794a9114d44a9e5094498c2eaa47ca6a4a56152817e767aa2c92abcba8d)
(k 7 12 0x959d9ea8b20a9d9ea24b190f582a34829c4b67b1ea4494a688a71eb258c8893899c3c838a329a91911335949ed3a2548ba1292a748ba12894d51933b349da22415110cd389433513b348cd50a231933ad42869a92a224ed11a18b5212539a25babaa4255528c866a84d113a66c64f60cd2551b39152949a25d2d6ae27a4a99b110d23cc1686af))
(br 139
(k 6 9 0x989347114698ced1122a99a749d892b36227aac4344f619aa50a3334c63dcd5421f48d3f494b362228deaa7)
(k 7 11 0x19d272904ed0e0a1fa892a4cd1a29d7cc7cf512a498b53354e24a53b34a958c448a8950ce4ea9e3e7a959294c919aa119a939485498e9316aa7152b1252538a758b36235f0e24a821ad4d116a5192b1f438d11a25f1a2712553a4dc9526a995893d4a494a2c88889828fd134959e8fd94d05273b)))))
(br 85
(br 145
(br 104
(br 143
(k 6 8 0x4748e9c50111b250629ce96950c52dd2a2a44aadcd73d0c7468af2456e25d8b0511231d1a5489ea256e1e463aa6959cc4a9dd8aa3)
(k 7 11 0x5189731ca33bb143bb3c5a98e6299f2b0629dd463152e3153b0119e33d460f2a30771be629d628399463cb14a763a84389520d67d276022022b69ecad2a7d0573ba564953dada758a122830912a4ba9512b1d18a809f44aa5692a759eaf09d5393d2de02424af6793d2bc3e9122829e9e51aa3109648fa46a7a971419794151a429ea758af5))
(br 99
(k 7 10 0x14e29d1b1f08954854a0c54a563e53cf411a5ad52952263e27a66a851f53cc4548712344696d110e246a854e1428d1c42952aa949c949e8498a38f9f43e8baa12266a53c77224a1b34e3011094994e8083c952a124e4a4f454c962228c498ef2b9d90507d589253ca134324a256ae9f2793e88d2b55d84a8e3ec5)
(br 84
(k 6 9 0x274274b74ac7c4492acf16a508b72652b3d095648b74e9620ee9567c942c592f52ca9da3e485ea4ad253d69a253354ad1f2364a8534ae5f25242f54e89d4967ac5)
(br 124
(k 6 10 0x13d26212e48a9e7ac90cd2766212b1f29e7ab714e4a9461467727a954e95e15e51d6c0faafb69354ea7a9529e564f49ea542748d2555e4bc1417c775b4fa84a8e3ec5)
(k 7 12 0x2565195e7a93b351c48d12b4f4f59a8cf404e24ad1acd22e4753d0f51b54e970f553b349d9a8a7404cd38b24538cf494f513a66c062eb71415783b9134151a425743ccf43e84ed1f949f4f284a8c84894a4a829e4fa9eabc8487d253254247e495090ee7d51a7656c5)))))
(br 104
(k 7 11 0x28d052763d6668fa747aa9c20b1f14aaf5a992224a55bc0422c17d468d13a5ba6a839888f9ea9d23e7a92f45c4ecd662a34493b4bd354b91f45cf52da1eaa34693b3d51f4ecd54ac505d2dd4628c80d0e764f44c92a730b7508fa2dd2aa314a4c93a508fa414e218c734ad0d5e16eb1cf4848b5acc163ecf)
(br 84
(k 6 9 0x4f464a74b126a3d62e1ea28e631722f2529888a2444a9444d6c9dccd16c514658a32222b59e8a35088522451a4a8ca7a95a2d8a2249a94390cf44f4ba5193d88cad2acf)
(k 7 10 0x989eb3329c648895bc04648da252793254a4cc98d6d12c510144a564449aa857ecf0b7808c9538a16792914a7920253b258b2119e50ce229ca1b3d6e14a64d753d628cf19eaf16e538bf6798b3118a5b9fb0105bcc602f58b899a74b1334448cd38b24589123891acf26a949298f88953d091136d88b165695))))
(br 104
(k 7 10 0xc14a47ec047a8f552b1429d1a1fb018b9ec8290523f2945d4e2d491a54852a68ba34fd808aea7b294149d9ea7ec5d8ab71059e890c649ec067657454e6a5bcf43051a6296f058f82e91a0ba7b4eb041f66a46502b531454e7a2263ab7509294f47f4641e51940932fd1291a4794aadc52b155ecf)
(br 139
(k 7 11 0xc133e6aa14445085ba865226a408b754a845b8b75fa559f3126a5b95e17ea167c946794210ec1294cf888cf14a4a52aaf929234d4b726a4aabd3b98b1426aa76097e2a5622630926a1135d98b245894a5353143aa58af51825f992112c9a18af46859224508bf22676812556e15ea53245f99295629fa50d21192a18c9628c912b095bcc5eb01)
(k 7 10 0x14ec10da9db1426eb522d1230445a252353adc4f52a29c8ca7ab522d122d5422126d62b3c628af2342965288b14252b55085acf622a967cac628808948f2a562a2d6e29c8c88ead552a10a545b1429c8b5b93d62a559f21)))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H4_R1_H1_R1.H1 :=
  fun r h108 hp hmid e1 e2 h3 h15 =>
    OMA.W315FirstRed.closed_to 120 (by decide) [107, 106] [] (by decide) OMA.W315FirstRed.r_bits120 OMA.W315FirstRed.b_bits120
      OMA.W315FirstRed.closed120 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e2)
      (fun q hq => by cases hq) h3 h15
