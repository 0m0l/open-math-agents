import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H4.R1.H4.R1.H1.R1.H4.R1.H2`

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

def rootR120 : Nat := 0x1000000000000000000000000000000
def rootB120 : Nat := 0x2000000000000000000000000fffa20000000000000000000000000

lemma r_bits120 : ∀ x : Fin 218, Bit rootR120 x.val → x.val = 120 ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits120 : ∀ x : Fin 218, Bit rootB120 x.val → (108 ≤ x.val ∧ x.val < 120) ∨ x.val = 217 ∨ x.val ∈ ([107, 105, 101] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed120 : ClosedState 218 (rootR120, rootB120) :=
(br 103
(br 125
(br 102
(br 89
(br 80
(k 8 13 0xc32d98c404c6b52022d84da171d46c95c1e6642d6a8b0838cf2ba491b0304e4f25b27249512679a895ce49ea5711475311133585c3c11633a244f549319e66a13f9ca149c912670ee439e496a228ea0279a728b8583cc74458f3014db1c19d078887a8cf112a298a4b179c92579898a4b17808339e64b48b99c79ab92d7fb1c2cc0e3a42c9c92544cd61e7f20e41c9ca033f459012465a99e3641c9199c51ccf2b02d9e49d1feae1fccf1d28e19e460ff3b5162f018192d4fc7926a8fa569c853ce52b9f8892549da1eae6741d8e0832d98e791351e4b69d20e7f061a769d9c91b2773f4d56a14f354499e1f19)
(br 68
(k 8 12 0x45cb624abb7aa6c465351fb1b398a3a469a9ccff63916234873fc45a4d6aa724a2172d20701103afc950210346e4b5f3f519a483f934ad8ff552923fc33d5d0653c641fcc79d92646c678f841cfe830eebb13fada3e6781c966aa52320adcd62e26cff8cd5d762128e8bb46cd44d6ee61a77198182ca071d10383a0c83aee6640c8199cf31e630eae7fa0e833f8574813e6630b131494ce3fadc3d6e23d4fe81cd45396e16ef59a93b7cc661e9d08c9a481398f523b033f885a332d1e58e13331cd2b7458fd2dc42c34c64fd879cc8396e7ea2c96234839cc5b9fc5ba2c8c9fa1e56ec74184f1fc1cc6d8da1d762dcfd46445d6e859fa0d2c71273f40d1b8ce5442d19a29033f90b4648fadd8f2d0819fe6a40d1b43d6e1164ec878194425681d5e3a698cd1c81919a28fe42d1908524e633587be4ce95)
(br 88
(k 6 10 0x1fc84a6c1fca70632d8fe87a749b3ec643f885538b75282d8fe8102ec6cee269e48f8fd1fe2e7d4dc04638a70fe9d41935464b78784191947a7576f5)
(k 8 13 0x11d13ba3a0e061c55d51d7628f032ee663f8aaa9a7caba1869d91c5d1ce6a7187a744cc7f2728c9190fe839ac3d3af511748d1ba48b30122296a3a445397aa7a2ed0f276328093927288cf47f90791a2e31cbb4ae23490d249c06ba267492028d123475267f21e8e90343e7a80adc5b8fe27667498ab8b79cc3d3a2dd075ac39d5cc319a385d8ce39d5c39977332330f27a47602fd8da5416c85c3d3a294879362075716f331fc5d935878818ef353983fc1d2b91c24e29d92841e663f9354c52512b42cce5bce61e9d7a885afd2b27e8ba3e5ea6e0219c9a9fa731fc9d0853988ba172d3f9013387f9fd3a2367319c93390675b819e73014b616690fd25663c46724ad0f12b63ce5ea46d1718e3fc44fda48fd0ff8dcf6027920626b0745c370f239d5c675d85dc5cfe2753d87be52a81))))
(br 80
(br 99
(k 8 13 0x2228eac4bd23487a461c6228ed0c4c97a1e47f58cd45447fcfd6a0aa97246795ec64525e626af39287f8e90118c48a3a18e03438b841cd4958fe4e4c7438881e6232b4e51d11da1a73013ce1613f91cac928595894e5ec7453cffa185357b3f91c044ed234792317b3b9fa0e50ca1d2ca1cfdfe838ca2c8ea029b2025943cc052e4053649431cd43b91d43c2c19d3f439512573f47c656a2644f65a8e9e49f91e20d014b88f07126a0cf3195e818d13351321f4859c86344c2c20e7f1953b0c48c9e92b11476b24944dc753241d012031707126ec60ba792a27195c46923d48d1fc8882cc062e9b09b30cb227ac33391f80c2e720cf392033f0679a9364453548d064a9e4a7a462574f96a7299853ce491cad019fa2e32ab)
(k 8 12 0x31a5cf71e64989743cf731afc0fe5fc05360b19196c48e0240480afdee7f24440480ce49ad251931ad51621e80a5d87170ee439ee1fd195a88b24a41a02a79fc4690f22e32c1559014748723af721e808f718d2aab2324891711b4966af74663a466028b5f901095a3a713b94931cd43396b1961c0c96a3a4d4f212e8da1f3105b2d67a1e4ff48e164dc75322349b4049589ebdce24dc469225d031164b881d14b533cac20d2e1171721c6781c744593f4b96b0109d4392e0ceb54187925c9a9748d8ceb549c3e32bd))
(br 83
(k 8 13 0x3f6921fb4944c6c46582588f57e96a444f548cfc2251624c1397e8d29139c5d7e18c9b24c458fd39c5d829508385a2e888c130c41ad63244519459110971cd83199985ba4448cd424d6a24cc32dd2331049b04b530e57198d91147c2acb78f9861c4b730d27311871987be488a3a0e7470fab18c87ac25012465a87d58c667e464fd1ea1ce33332021cd338cac420dea994b81166324cc395c647e963018d884932f509939c6446532932324284c4719abd44b8419c53a39c6532c387af43d9360bd7fa2c9b9187aa2c891363d51691319112f444a027a88f8cac410b4cc7cfa42d2a244e2245eaab26ce63f51924648dfa26632730899a8bd91a229b071a18998cbfd064b5250735ec6488a5a80a444d50b4665a7aa2586c7)
(br 95
(k 8 14 0x631cc0e688d0c54e3e88a6e4a2949b80aec809254056ac316e2749924556224995aa2c0e3358c88108b09643aece335928f522448a2c4451d0f749cd4e253e32bb4e83b9ee930fe43aec5b8489635d9de6a890339773544c64a48da40c054a27448c944c922f51255293a06d594f792cd532495227114a2dd230155c0c5a84ed6c5b96b4944840c9338a6440d76077499c61e9d2365d8934cad632f910149936116995aaf44ce227f9364389b4090f49887a02731fc79a029b0811a479224c60e2611e52612e3f98c738b83c9c4f71fc44a1e06bb5293340c4cd167ba6c81a4d6e22c49aecf71763183743c8dbf434a44e717135444935d8918d87387be4a4a324f5254744c9f335237193885266a8eddd6310f4051d3c9cdfa404525ee915bc0d5695)
(k 6 14 0x3dc7badd231725648858a12832452e7baf40eb114a90244911488915bb1c888306132324684c449aa7f195e98e13548cc39b8488dab792a249946458d24c7232bd0144c6895ba562ebb)))))
(br 122
(br 99
(br 88
(k 8 12 0x17c8ec2c7f2dc4648ec2e665302fd0e3a6340c2568b2f92aab0f20fa798c87fc747f9f4fe4b4f75ba0c20e41ea68b3190b252fd1071ee6a8cd4c4a51d85a3333398fd41a9c88896d262e4ae32055448b29f246524ad0f0fa9f5582c65f9687d17e33170915e9fb1122e2452e26681dfc7b23217517432de8f2941b140833ea2c44a154e1170f10745aed4a43c5bc745ba0d4223a7321e5dbf420d16b71768e9fd2ab3)
(br 123
(k 7 9 0x4a58662a948baac296161833d2f62217b338e8bd2945ba0c52b0c98a5252d0e2e9b029c46662450fa190b445172228eccd360c69daa71d22f29418772548bd3c4960641cec8b93599a6d562349b21619e2e4a494906799aaac94af586a1)
(k 8 13 0x1132962aac5597a475829b1291a52260a9c16e8344868c75119c88fa0e8330c55c0e52a112d4744592946506bd5089b2cd4a18aab2cc2f6228ea52a19e9e420d365997a26cbb10219d123cacd4a10f40d06b70b233a7a4f64a41acc26653123434589b8e279619294648c9e506bd50a1c4d8755589b5d929294a714a4f97a9b0b39e54abb11d6889b3c8799e89e9c49b29aae662ec5da944da9c09ad8e3e87c2d1768aace60469ae520895bc741b49119d6f2968aae060d1469fa4daac4b48b305361ff3946447d1733a5b2950add060ce8907f2987f339e45b888a167fce51d3fa856695)))
(br 93
(br 104
(k 8 11 0x17eab27c246f74d88388bbdd232904d523237bc24794faf41752ae558ecf4f24750b439290fdadc75175f91743dee9923a8783b8cf5ba590b4750f40d0e05f1c5331d1331714741ce3295f848c24244de2466a306470b09b968919ac5c50e2e9ac3dee9d2167e8f23f42473383a1f354f92345c85a2f77159475177e92385c7c244566475783855ce7678b899a867387cd55645d361a49106d858978ba6d6e95)
(br 89
(k 7 12 0x494834f49d10e2760e33a54a88be8783fc1d5720c26d1952535ab97d4a10f398be9d5e91711a3fd1c116a8d262251e53074a9e4a39474f424a1e7ea0c9ac950e51d0f56c45d369ac957e0ff969b483c2c7f907398ff43a3483a6c48e0e8bbf52a9903f9fb172983f9fb170ff474788c9363f90b26ebb3f0c23fcb421d3255136479e43b8fd4651e9dab89693a9542c256669b24a4a895969fc41bf60eb1)
(k 8 14 0x1e4870694894a4c982f70894666a4dd2520cb21747d27692b11119b858cd60e20f232472b7b92d4fc91bde2e9f22285859e66b1aaf2383888a3e7fa5c9f93f859ff674dc29bdc0fe1625cc11e49d88d5c85933948aecce225649155d4591c1e56297072dc5896e4cd5c83aae7328a9f8f7abc8c14a77ab8449b4915bd4c8e9fa0e757b383c9ac528fcb7a5894932571ddef438ba544252922e8ea644751738a45ee232fd12499252914a9494dc832542663a8cd5c419294aa4494a6a4a66efd23243875254834b88383ccd62bd1538786723d079984d14a710a54d9297ea54254a7530992453a495622c46927e3c8fea526c5887f528b11e536631564a42ccd5624c529529cd2b438b88ccfc4a8e243c7c4942666a718fa86063abc7d2b1d099378fd4647f52853cfab129427c8b25496999ac5e06bf)))
(br 96
(k 8 13 0x25d633343c47536f708322d4a11183ccc4443c9131d99a5c8ebdd36950a741829dfab12fd3e1624aa0c7ea7d2e17e538be26292afe868b0815892a8330e1e5252309b4acc44daa32512b1d7bc5c8893343cf78e8499064bd870f8c9190e661bf48487ea54b18ca2c2328b589870f5384fc1c4fcfc1fab111958ccd06972562663af74daf44b820eab27cf24ac8c4bc76661370b14a5bc25177b84f94a5bc744e4fa448e24ccbeab2168b8acaaca52de3a83041a64898eb0e1ed116e7ea1e9289c8b13dd06b71564993e55c58a5cf71eeb741b146892a8cbf6461064a89fa4bf5250835892a43d7f198b8ab25c4a86d2557f19097a2c935fbf412645afcd22fc952fade3b03)
(br 75
(br 94
(k 7 11 0x97a667558afc588794cd3f491330c70f5082c6671d2127ba45363144ce222661ea14990f27d87370794661e232b17e8466671d1497ba453695058c64ea4ad1d998589cc978812666ac387a9c43c81a1e555092a284f22dc9495499216629e67a119509035b9a42450f509e44cd0f8c9fa99266488d187c265e2750318a4dccc9118b0f0998c9193cbf56283)
(k 8 11 0x3a9229b0f711e168c88fa6f3355cf74da0c6187baacb1629331429312587b0d7e9f18625a4e9fa835889f13ec35f8c50fd27506b10757f8b139afc4089d27d7ec3878419229b0914dadca4b14bf0c54fb0def170c63f87f418716181225d4aa0d6e3dc4492938aac7badc26840bf506b16289f12c3f63a87ac458adc4965e4ec5bd6d438ea4c4fa3a4961e21e8e9c542c35fc0c8792f43c87a958622e879292763aa55f84b50717044a2e3a41c3c96a1224483948a1224949122869ed64d2958ec0d6ed1))
(br 123
(k 7 11 0x1172928bc0c4f89f22e8343da2c31114249489120693174dac44961e2ac939992968822e671d81903039a450fa1a2c9b13ec38bafc4d94348d1649939474499169181adc918f24ad49123479373584a3a1b44994b4da44285262451d4dcce52bd)
(br 129
(k 7 12 0x45c41a932f1a2344509a32f55b0c5092abd087c954922d0e43c9322d2ab7067a3a0e43e2e5b92916f1d9e86d43c0be792268e409fc40bf4b74aacc5596e55d0f1234769e51d5741e767f21efd21eb759ac49289f244c39489abf494a444d6330f8b82a92661a1c9a8ee1547f5992f61d5c4a519528a5c666b1704bd16919cade3abf)
(k 8 14 0xa7438914aaf4b3048c5d3659ac48ca2285854e52918bafc6888c94988d1ca39254fc1d660a14392abd20eb32228c8bd4392f5389127e0ebf23a84a32a38bf43935167494ae0eb145ccc30c15653ce5094665ec507939916498339c4a761afd3e2dc5bac40e74326516bf17ec38b8988935fa645fc245ba5e2fe8625421ca65bafd2629d0608343a84bf29d87195e89792aab1561372da7c7f9788343b0c4cc735587161afda223a4ae229288ca0ca74966a6741cb713542cce8396f3d23a9c89a99cbe464b792afc4962e8396eb127214f39858793f8897e8539ec2ca9ad2d02a399e325ba55670f)))))))
(br 97
(br 123
(br 104
(k 7 12 0x7d1c66b0f5149d3049a98a4da44969294e94915948cb48793748ca57aa112696846cd49b5e9031273112287c253abb26a314859374d1233584965107b6ced03948834050904fcee6e41ca62a0ee9118e9ba7c9ca524c8c5849174252e8396a945b65243d3a43e7a4c53d4ec1de773713e5d923498a88742d370fe41d8e9f13642eb24889b63aee5aa9)
(k 8 14 0x9d24a80926b503891248c953a475015ac0c202a5112494e29d0949332538ad66a9f2f421e80cd480a6d2e11d18d7e4749498d6b354f84f89f3193a4889ea7c8093e635acd6061825aa7caca450f4744e96a4882da466f290c12d53e25a9aa8b290d31548d244d56a4d52226d2f015e846c3d1147438a6ea4c2c406528eaf49ea0e3191545d0746a7c87a468b84951b6320e2467a719a94985aac8e8f22f5229b6392517a5b55920f3163a7c8a81968f499683dcdc719e89e974b1a364a911294de7a4d64b0f09a9498e8b90f31c638635a85f4de1f3540e7a18c3a8f44d4a49d92c7552a1040436a454a97818a122e5166a88a250911744512226129d4f8a129284a757a42496a4a24b093fa7c2169b90e771ac9ba6e5a1dd371c57a9126a92c3d52c5))
(br 95
(br 75
(k 8 13 0x27480a942764a38a02b509d87a8450a6c8511b8c8858b897c5d1916b25222809113884c8f28c9c5430f0e224e4a3143ea3a7150c6e6a9f18a112389a53a0fe4fe33255a9114644f923171e648c2c6289f8cc6c3186327ce30f50be427e3255d2d8da1e23216e368793542d118a5083a9e63cd1d8da1ea12682a903193143a83ac3ecaa1538a10a8ac6554ccd50918a262997e8914dc6e02bd1fa62862a94a12693511d4486350c6448942c592887a3aa50b592a3a751a24a4da9124a8ca364961e8b93d494fd3165e9f3885094a434248b94556450c750997cd60303)
(k 8 12 0x122c506d4f8bd489c424da2fd2ae27d578c84f96d5713e91628b32f44fb45fa671a223a92d1d664762e7f13e4990e10244accd13f8d12f44297a9f0bd8c8e6931664756d103318b9fce22229f0feb3928224b69f26250be41cd02bd53c3c8ca4a213259787f87818e1ea14392b4bc3152227a1cd8b292a31987cee0e4749127c8f21e489358e9fe2f030bd4c9420639aa84f909938a02bd438bd0c620632a14f82f4e29f398b33f83e93ab327c4c942bd0132879a99d661cc8897b194f9c4a4966133015ebf4275667f8d89ea844492920f0938c9423e2e84c048d932fd04fca53d9f847c5d074ec6606b5))
(br 67
(br 80
(k 8 13 0x2628e85f41cb648aa42ccf9202bd8c888cf51d54ad40c7310c68e8832ca67b6c657a0c7352322327118e6ab3031db632f9098a7a999a93552e32bd5a91d4f49aa569891146e7b6d13a9e89d8ec944654e41c893466e9292527e8dcdca79e96d530f13d4042d93b195a9354b4246233d087cf62294a3b6d22243d1da5c95530313f46e6a13f19819f243cf327c9b5481561e8dc042333587a0c9b5ea5c85a1e5b5452446788a3a42ca2c3eca43e622a41be53370673ce8f190ce79c3c8792d9ba030b1690ce3caa30f9a8a9a3c743c8ce2da67268a9968a98e9292a54910626c657b11a591d1531114b40ea296c64a49498aa228ccfc4b63a88cdc958bd29885cae02475a250d319e8f34041c4f2549514fd6b7f8cc3eb2c7)
(k 7 12 0xb68987aa492ab21e4859ea02203030bd338bd24e1e2058e40606995a88ec948187f8da1e33cf4474b2338679ea2552b30710fe7e9228892f84853a6e5b25eb31b2324489d3f4bd9782dcdc49a225ed167b0f54b141761e2150359897a1e2eaf48e843d06bd24e32081175064daf49397a069d5d87123294a5e4dc4d25e5f9689bc7526bb1591c61627b154766ec707142c3c8ec0d52d1))
(br 60
(br 98
(k 6 8 0x1425593d5999c2ccfd339230315619d3d4dd6614b3b2f5070f0fe7e8934ae0610794a6e9387aa48190f5489143d7a0711fb0181a943aa1ea92f65e97)
(br 104
(k 8 12 0x10343c8ba6e8188cd1c20e33354de1eb33048b8ee4d481a771d3887f9baa45e854d5cce11ebd8b89baf4a93baec8b8831365a264a92863204d59a649baa49b906a18eb1c4f93a21e832852e46c4ec0c8091b3ba0697558fd1e72d2b625d0f9bc75524645ec24516a255d452fcb4a89268197b1d5dcbc166671deae2ccab919a3aac1fe3aa98184753a5499c4f95337878a92074707f55d527723a27ca98acdc9bc3d7646481a2a40e3a8d9fc5ea4481a36fd08e2f5070f4b92313254891a0d4319142284a981c758f3d)
(k 8 12 0x4ad1d38c0c41c3d010fe1458cd1c7ec1e065b5014dc8cc1e1f3d21e1fc8ec0c1c4fe449270f8caa47991e549321f50680843cca5f20c71225012a67ac71522448e89f2f51d20f3da2aa6062f4318e25b6329d27aa98790321ea92368caf448854cdc8ca0e1f3d4b9114a44da172d23b01136478bd41c644fd0b43e529684faf44d6767f9f6324fcff25b07918a917b2927280c8caba1f19b284d91e41c444d91e41c645e9531da5cf58ea1)))
(k 8 13 0x68aac5ea9cb509f3389aa5667629a2304731199aa566753aa4345565096a10f33d1d0723a87b4433a1e0ce9327e0ec554c0ca3a1ebb07122552215822ac87aa5a21114a4f96090b96a1421e85a2329a5a6226f0b96a444450f464e24550f4a5194694b8599c87a3a4892b4753624487d954e4456b41d3ea950b1c1dc4993e6721296b14d118a5153147542a754833aa2c113e23b2533aa43f5561c552d120292aa296a12c5819031dcbd08d2457a9f02dd24eea95d8548a94fc3c2766a25b4911da8c955303087c653e8193526a96c657a1d4489c48d9474acf39f9dd529717a44503294bd4b84993f031270f13d329fc8491b4253e515099590987a5d52c5206338fe1070f40d3a1dd0f40c87a3a4750f2f91d3891d4b50f9b9fd522444b5125ea7c84a74499363f52d474eea95db44bb2f)))))
(br 127
(br 95
(k 8 14 0x1112cc8aa3abd23ad103e4d15aa4c9b2cce6126a726c4dadc2dd26368712dcd199a743992668a44446aa68ad5171b0464e21ceb692a75662f4608b74ebe5260ee539ec931269d18d0b23659aa7190e2346ce1a367438388c6a18b8f922e7cc448caf54f430c12f54e4a9224647ca54894eadd170f08b398d12326283cc657a31471689d45e9a29149895936bd136d17980c6a112b1112abd1d6868b18a808a7284539f6321c5f2938789b14a6309b525424258a26d2abd12b9a8918a871136958eb4666970c654e2e05b0a669a9a75f212e4388726a75a241c8f20e2674945eae9b14a4c92a25a99254d2875984cda2f346c8d9f21371d465a35711968a5c256567c8448e2b30489c53ad109d99a566a8cc1d26bb)
(br 88
(k 8 14 0x17a549cc3cc8954899a6d2a4644aa6d7a971014647d4762e548b520e2212295969010fa4ac657a8b0222969ed0739c2d1641b1c25446536bd4b89fad50f16a87c2c7f13f798fe99a6d1623a27e8ad0e025323a1542acb632f30fa1e56e8363a8426d524048ba0c809220f248c2506bd4b81a434a465a3c81365a5ea5e128363b148c8b79989b2de3646c833ccfe0fe5bcf43b96f198788dc748dbcc9295712b34c467b0f5493322e43d5c4f5124ac442d86d1fd121b47f4acb455c954d89d26c958caf5762af014944c8f350c54448a4a9cfa4ad74154b72a4958f895889431d12a1fca9202859f87f2dd16284f223e990f23f916a12acf41cd3226434a9c5da9512629192dc7f508651b4419cd1d29462952694acb58eb3)
(br 74
(k 8 14 0xf31e71b24a24a670d31b9ec3d264baa43cd0f474959a2a5499452573343d4e474a51164ba9d36c10a7878a74584898aa12669b4baf48e9068d86920e1e4cc3e48eb4666834b93313d8897b0f2368eb4516b726620cf33f85bcf519878acccc9e93d8dc748dbccac91155c438e71b9ec3d52b308ccb54e2c61365a27a8ea5a693cadd0611a85a9446a9cb745868adca90bd809c41532d3a92d488bd80a3b0b4d8ae9e428aa18ca228b222ab8f31d23a2dd072d111ae8798e84acf3bc9341a4f2c596d645090f5492d428694fd2d3992d20ea14587d2baa39a4f33d59b1c638a943a2220279494abc7421d524ecf4469521b9494655936843aa58f2d3483fcf479a36870ff07498f9464309014f4e6991079ea32795e84ea6c8723a1e77546e7a6909d8c85bd5e3a930f27ca323e5194eaf5a2bb)
(br 67
(br 89
(k 7 11 0x2f4e243d1b80a648c8fea10798ff2d47542475a262aa45a85ec64d112655d1b5ec053223ad154aec27696c648eb45014c94d21e4c5e71522a3cc9b2d4749f94d476570150b1c46e3a4951155cb746e1e1e70f26a839e68b0999a9531b5a82496a9692641d7a991a220e5d49883a36893449aa95d843cf39d90a990e2a4a4aa90f343eca98a858f3d)
(k 8 12 0x4d4fce67c91145ad4404e6087a7eb538c650145af44643bcf61e2449ec3df225687a4cf314b46d271d29a4ebe56a0b52a44e96b1949c3c29a324d8b726d194f5069713643d1b41cc620ea929646d4b5a91b87c65268b5e88ea02bd286203435e94cf32564963a80a6c25d192a8ce3c96a1f2554b446676795ba0d8ea121e5389ea330f0455f28ca0d42975e89b1e64f4914acf38d92b4653d87a4d524f52d232bd294a911295a029b63b144ba1e09b8ea32975e85663a1425ea0e1e975b84591d27f1941a5c4062a2b3338ea32935a8a511947506a114223a8ca8506b52a58e2a49d1524e9cc27aa9274c7331524ebcc27b3341e2a2dc5493b578e8b511e9d8ca4c419324e9361069d8caf576d1))
(k 8 13 0x1a2b714248af42864650f79a2c41add422444291639af54ec72ec87826c9150c6d7a46d0f6298e5daa426d525e88b20d6e5d820319798ee8b26c5e96e8363845a369331cbd1074997a20c4997a8f4eaec20d424dadda225a3e94a4ea0c2f53a26f0f54a4c3f90163a6d8a1e64989143d0697232107073cd16c708f5e926bb17a638f920247d194750f41b1d4210f4191d23a8363a85a2b70c72eda243d8a23ac72ed36a911d1e71b3f8799198d9dcb78788d96f0f548570ff075d847da280a6487a3aa928e59502a163ace7a79)))))
(br 132
(br 104
(br 123
(k 7 12 0x4d441c54276762dc6393abb96a0611a9f26e9d26d7b29083ced6a5b84051abd04d17d0146ad4a92dd262162db3546ad452add0640c4b91ebd1525e9cd7620d012a42765e49a5abb042b0692b702d89248aee929b93580af53723)
(br 95
(k 7 10 0x4db044f956910731e67f498711f46d4d4c51e69b4ba948c87d3883ec645ecd448add2e216b30d2449271d52ad4489123b8932948e8bd9a9cc21c9b5dd249a1e6629333fd1c5e9e649a072f2f885135599e67740c399354892923735838734ba4ce29d)
(k 8 13 0x9321e7326d660ce879cc839353ba449ba6d769d11d5d91d5996e4daa424c8ea1eb304d8eadd521e68ea4c59a2c4196d474bd59c3c1528f106b78ec0d6a47c1fd1d2e91a4b51d26aa479a329d11e8396ebd5d84baf4256468cab363a948ca3e206711a6521c4698ead41664d4685f1e6c51e64d9689b9363aa9aca1c5d88ea9a9f0718e919a6a6a975a8c12749aa3aa6ad55629a8ea6ab504eaf66a1de160bf2d1dd52bb152c515262add2216a930835bcb411d266096f1d0834b8c58188ec3d039d9ad4a2f45ea06419191fca949ad4206834b952b70bd4f8469dc8f26a834e92d0ee9593552bb438abb04bd2dc5b97a971524cc914e897274915eaed372f)))
(br 98
(br 94
(k 6 10 0x7d4f83a9cc9b4bac45390f25687a4d0e266f731c25c99bdcc79b8c753cac1633345bcd36a90771acbf458549ac25d3ebf498b1418bf10191bdd3691)
(k 8 13 0x27d8eb11362fc81bdd5659881a5c44b1d62206c10f74590ec7528c716303488918b39b8973de4a3cc979ef23a49dc31d3659c7c9786707f38c3e96935485f92252c0c81b04295ee14c81a167b3cd62c73ed747c8ab2960640c5bbe481d7481bdd8214949556f763a3443eba4d96e21f5d598f910f3b93653aa50e12ea912e3ccfe99be503055a7cee2a50a21e38936a94994f4ac9181cd65e24c49cd479926f926651cf38d8959c52587accab8a59593e16e9348c0d7e48d1107755936a912b27c832464b037ba742c6661625fccd2e2c5ee266bf5994712f257073c84d588b113653a1e7e8b0ea4892f99a5c5589f4ad36f7548c12cc20d2eb12a42253e4ad06a517e2dd0691818a524479aa44b9164488b528831e64194c5493e7b438359123ba2c8348ac452952559234dbdd8f2d))
(br 95
(k 8 13 0xf37c87159a7424e6a274b559824e1e9d2d5f25e9f44c922608b308b4f97648c0d62123032ccfe13af92cd361667ca6c11649a4606b70b54983ba756614a3faec912d43393e5d9229d81cd5120a527622275273504f89b5da4cf34ebe44d56a1769b2dc43cee49cd53ab30a513e4fd76b512b5289f39a743de521ee934ea466a09da7516915bc0ce32510f9a8939985d96a4ecd5e61f4224fa2263ab511d51e561dc55ce2939aa929d5990f3cc53a5d7a1c607191358e93f798b55986d0ab92f2f9a93b5bc7606136812644c902b52457b01)
(k 8 13 0x1f2c1232136c180af4c70549f2731f254a2d6a4057a870f35498e157117333ce5aa90fa39b1c4d8b50e6c7182535355aa2cfabd8c8859b5352168fb1c978458e7358587d8c936bd80ac41f57a1066523a715281ce07574cc3893b3e87139c3d3a0738e9c5528089aa328911a3ea4a8091d1b6329923280af43e97a8093524a38c6438c05322069ac7512b505dcb51d44aa443d325e8a5638811c56a5490f21ea52f43e94ac70bd40ad60359438a911da898e6d18e4d4fe4d9f429cc73691d25a5eaec153478e8a536b1cca1dca3a0ebb20e3d9034ed1e4ede6c73ec6443cfa5e84d487449b48ca167d63c0562b3))))
(br 142
(br 77
(k 8 15 0xc19bb445e88caf54e5b85bb44689624aaf66e8b0a754895285015e8b768850962a90b21fd3d54acc54af46096e5eb466e1a32d0b33fa84bd8bc6c46cc12fd174a89522244636893055216248c0458c64a92024de66a15e852942266ab9a52ab716e52afc80a528caf5a29708892624eaf2b4a8588992a47943d5c2ae99222968554b6ae8da266a4acdd66095a989559c7e2e2c4955e88dcdc152872b2799b8b724c5b9a52b2d0a92750e1e64f2bb5725cf2266023cd570d23cadd2b1f034a5d2abd68aec304952a6562862e26aa14057af70b75092529d5260a6e2842dd3d9bb4450a3f013c8d1111549115e92d214809a2795ba8410a3cadd4214cd149552264809e4aea62a159c7d0e2a655e468bc2c1dc5b9a5a33712d55d322632d548f2b34a8aea633348deec7)
(br 67
(br 104
(k 8 11 0x5aa4c54acc5b495a384996ebd9ba2c4650620d7a5f88b2a65553bb3a0d6e9725e9b84ea0c54cdc95968abc64abcdd2f2dd7a2dc5ba5459893a5935b196f018faec2cd6e152691345b8bb2cd5337968831578ca6eb3508a92dcb38fb1c5f85320d6e294a9598255e6bb18e5296a13552b38f85a86350d7e8b0b50f2c75ba0c5b8449547f5a952b3508a1d646f099aca333516ab75ec3c5f895132fd5d8a1274935a8fd285662fc5ac654a176711762f89b472555214b0f4bc94a7a284a509aa9a3db44b89754a5497c056f03)
(br 89
(k 8 12 0x819a48d88ca4d7a0e250c3d1b9a90181a6419e1e4060619e3689080a94f220619c92c6e6aa5255121fa8790f0e35749cd4499578c9fb03262809578caf532bb2324f5194a892aec24a9e934cf0f27b1b4485a9130f508b546c9292abb9594709aa109e91357a3a3695044956968fc9606a91014483490a8195532224449fc4668e44add2a4941134788a0696a55525748ca6a5509acee8e7f26e9284d4a52aa904666b3b54e8e2a535988a9aeadd42c7)
(k 8 12 0x27c2552f032a426687c666a4644993e4650145cd6061039ea2cb68751764a9354ad44ba361de1e7b852e4aa927a8ca548381adc27ca62229f31919406065b881ad48c8b55ba5d064649727aa910343e3254ad454bdd26bd0533f9353191957431cd56a20719202635e9525b847af44d56a5e98c114952f6a624a892533d17b199dadd06c708ccd56a1270f16a8b5487306921f195a8a154a2d7aa70a1459115d8970c68b0226ae6324d2abb9590f25c0494a8e319998712de362a71987a2d7a24a80cbc2c52ab7142284954e836c945093244c056a9309911e4a133354be022c47ea6a89265194aaee06bf)))
(br 82
(br 104
(k 7 9 0x23681a4c9ba2c87a069d9ac1dd2646506206abc04d6c11224193b40d1635adc1a53b40d162a4b716e85a0c9ba4d822dc1163badec64b55785aad8e9521e5a92621e5aaccce40c4eacc933f93509dabc64e64049d9c52ebf)
(k 8 13 0x11663ac44ad822168c9cd8e950c1499565b935174f7304b14582328b58cd53e10b46656c14a885bdc4666ab12547baad8ea104ecb7a3a744ea0e328083f90333ca459c92a32b3d1d1f33a248d898a32809674499eaebb07f549013c82de8e6744b1d2a2324d5124aaec495122367f22d2aa9112224f212b19968a146516c758acc2ee3221f1909344aee6a1122ae6324e561ce2ebb4a89a93e25c7136c645ba320bb44a766a4653e1c4db251323c9121767158c9f9a8fd36c043892e0f2631fc4d602449c5769581838c642368187387cd513250898784653b1781a36b51321e52a101494ef57095aba8e6744aed66bf))
(k 8 14 0x206639528918e8197b012568198e5d8c740d6e5ea540f27bcd6064a84b9752521e8da073d254819564dc5f49bdd521eea90f75484ecf52b035b84f4f222e9dd3deeb722c16e959e9eeab6385ba54f711b2dd2a7bc04ac8b79484dd26f754cf57aa11e6275261ef0b958fd42c9c93250cd4b78b839a2c80a4d7a49495404559267109992a021173dc9780a64e33509f5d95649bf4a9a76116955592540526b781afc9792a156955489313e23703559266b5a87ea5d7a2a423a722f49331c774e6962029fac9e42030309f35af477a78bf2f0794b53e558ab81885d64a93497a955d8a109340cbea91427911658c18e5fb1a172d4eca111b38ac70355903252a141a556e13e559cc4b976f317655c0c25c97c05fa38a4c49add7ed1))))
(br 82
(br 157
(br 89
(k 7 10 0x41c8b0fd8cc0c1c63268c3c8cac481929345310ce554e31987afc7993746446a1cb11317ea561ea90f39f8fe3385099cf3405161cd030734ec650b10f3cd3a7f5fad415262cad0e2251925b2b4a812d0e25516b7119438fd4a99e1e1163fa544651e4b515495193b915464feb1095ca6168c949495198aa1de6c7)
(br 104
(k 7 10 0x22d0343c969ac232932328b5a8832028b5b88b3cd8e871165b88b6390146582206b723285b0479b1e5a9510f3ccfe0691b4718ca4d2e20f1543d1704bbcd823cd3b1939afc8b8831070b0b741c3e5220c9ac5e022da2d55293404a19825ba0e2af7)
(k 8 12 0x2671996ac44f83f9f516b51ee4594926d194f90146446a33250ff2d4ab04235199191522b0b12d5892b19798f755936c70974a89fa1e973dc43d334bc648ba6d3e4d4809fc4bc641dd194eaae06bf1ee0923691996a0d2e1628b43cf713b354f8f72ac91a2c9792b13b1987843e332f232b14b83b8b750d3644ce5ee838b8793dcbf0774984a963194189520f4b16eb145b049ca229597e25a7eac632978187726c87a4c4da5e0679aaac9b7ba744cd033dd3e41c8b79cb427d0f115a4bce7e5251981bf55248c7312b25aa11498a96d62f31031ccce12a9299deeab26d8ec5)))
(k 8 14 0xa931c63a84b314d8da1ed12924f952599a25d0992266a5096e5d9520bbacc2cf36388aa2d0f31c41adda23f445c2c4c902bb2328791f4b61643d1979b1c4492d26aa44b43ebf532204d18c9535959a1c2a5255151a1766391f8783cd42c72ecc13eca6ba31c8398e54acdfa1671948d171824b8f324489639770b96a544f8b52ee2e0e71748d0b272949128d4b58e54841a848aa4c20d6f2d68bdc499e65d9194a4f32321e649aed13354f8a1aec8c935b1a86738b87d4b424cbe9d68842e1e7d3f43ce3605b214939a9c61e9d1153e9fa2324c9f492a253a24a8996aed66bf))
(k 8 13 0x1a2c12ec45d02284bd9a8c15ba46c70a73f6365b879a0297122959e614297244fd80c6d7a2dd174dc8ba32835dcbc4e9523cd01026c6de6809fd66142a940441a02975e8bd2a48aa32d15d8bd2a4f945438907191525bc2d8e870a72dd822ccfe2dcbd45848a66b72f52e13b1f24c4eaf45ba6e275578c8b78592d8bb457616707167190bd9f92b838812ce3f0b45c9e9fa5e8bd4598212b59c1c8fc2e5b2363a542f54e8396e8b98245cfe17a97a9cb7085cae67071229fc5d16344b7122345e680a8424602bd4b883a2e690f91f259c94954ec7c4e8b33e60e935dafc4f89d0915ba862e27280c8cbb22eb763896926bb22a214bb2462eb7688c72ed52f7))))))))
(br 104
(br 121
(br 97
(br 131
(k 7 12 0x20a8b21e9f1167ba94a712141a4e05d5ea2c5fcee1e21c8f2ccbf818bd284832fdee9d0a712159a2e4e25f3b87837a1e061dc7b0de6b21e9f2424850f35a2deea908b11646c15424845091b055388b28a49529ae90922e9a14f0b969ac469161164d96c84358859dc9d9ad16f7528509acb31054686f96a9d52c7090cd57a40c7d23d3a40c2366a22d252e9dd52bb)
(br 149
(k 8 12 0x25c84b1c85a12a318a314a982811c8f29e4ea3112c785cb414ea98296d2752d848a4c9c29eae29e4ea308b5992d53b1e16850bf4b98e12290c9c4dcaca3aa7ab860a9e4ea308e49cde5388b28e6ec785893a8cc72ae2a58e939bc1a54642d8e3e8a331cbb593fe0aa111614e4fc144ce32bf4b91b18b0526aa38c59bc250b082a128f9b88f8090921485a128153c9d46bd14749d4649ca58dec725d4a24f2111643aa41ecf25294254b1d6625d7f03)
(k 8 13 0x5997f1b0ff54c142cd375493b0943c2a4939eea534cec57ca91eec549e132d08da3454974ff828b313abf87a8462843aa493b1d67030c7528ff1164ba9f274d89d294859fea918ea113a21e47a7cf2bd14a5097a0ba4693a2357b094da8e6e4842ea1c9b90f49c87cde429d13d3c94a235520ff419e4859fe8b50b1d662a49d25c234d6c711a1030b5087b234a990bb3a057aa353853af42f47d87a843ea941a4812067d5285d12e9b9f5422649b9e47d26e26a057aa3043c3d4252c84a17330e253a6f1b13b42d064ed312633540c3d7a25c8781a757f19216294b38d84d97ea32cc518bf4b9eea59d87ba8c52ace062ec53a5c49c90a3aa9917374d84264e8da054e244815fa8d7b01)))
(br 127
(br 93
(k 7 11 0x24cbd04cd0e7ba4cbd9ba6c4652646606bf125484a5a43194e86b54c1c2353d4c9522742a50f25818c741c9b85496b199da1d260991e49d90cdd075eacc2a490a760e2a4ce1fab326c469fa9292a3f49aa917e55d369d4383f4fabf0fd0fb195fad4226a625521bda6d2f1f)
(br 89
(k 7 11 0x772a413b13e32929dd3a4ad1f495530323648446c8726e4b055489ba0f214e9fc8293b40d0f439191598c9753a13a40d194decb211130554a2c8ca560ad9e48b8ca84464f2999e84f4d2a110e9927e4051945a964221495aa495a860ac7)
(k 8 15 0x89544d7070f635a9c232849ad8e18ea72329283594e3490f197e80d65b929b4fd82a4c93a36495ee9b54b1447d2618f072063f52f1f3586391641e967ba4d4a11f8e94a9541442602f74d88b1fa8ea5450899c74fd8fc154ec112247c8ca0d2e20a9712182bdd360e6c112a35a2ca1a3e1194aa2cd24145251f8dc85369753af48ca3a5094e4d9490fd8dc7c4daf48e90346e324641b69b1b47d1d4da948c91b4da852e1199d96c4ee3303097819ee25cf78da4c8d9ee9b4eafc49883a066392b7ba4c45a3250c81c66569741854c142a6068709acac49c9612f7478a1116bd47c232a145a1d4e1ec4492b84cd48dbf416e061ec95c0d1b4bc657eb5)))
(br 132
(br 94
(k 8 13 0x41a8c9f1069d12751c049384097e9d8ca9c9597e2ecb54f8b32fc9b96a8e937a2d44a2b1441a763dcbe938239ef452688d42d27308f749d8b2b11d25d579b9274dd1e49d6701519f423d465f880a8cbf2168308f1ac8351b16564d443e6a4d58a93a7e0e9112e4cc2cc7d0dec59bd5ca8a63275182693a1bd8aa37b92713abf14640851964c54ecbe32475352fc9a9354766e122468fa42cd64ea31279abde029b)
(br 89
(k 7 10 0x10193863a358aa31035195741d2b5fa740858daaea39b846a8e4e9b095a0f2d4698e40c935a88e93449881cacde6d10392a35528724e87895d2e0611da5c0d6a4dd2b6388ec9c36a3a95b1c852569b9374ae4f2d14d4b6325952b4052593c0d4640d0f206b528d7ea5)
(br 95
(k 7 10 0x3e92596a441372b5186d5390ac123224e3a15149c64fab509bb164a46d2515751a3681c669a12e3bced038e90b1034b9471913751b165aa51764ad0a2571925698c2c97a32988f795a6c51b165a28d072771918b258184dcac46d2b2f95b4dd2b9dc644d91e62c95269d)
(k 8 13 0x13b499ac7720e10f031a47b27643a4e568f126a725a27443cb6561269d035ced2645cb60e1ef2b24e7bc947b93a09aa33de5b374d88da4c8289351a349d048c158e46434cdc21cd32b51cb54ec509d917193150b528871a44b9031a5464d5eea59590f3dc6b10e35a2c4d5ee31cd6930b64ecd645aa60e4dc4bcac80a572f4142a656f725606962cde5aa34d81bcc536a4c4cd164b98e1b49d51cb54ec10ba4693a1524e92d48cdd3610e8d0d62347b89b2d398998b6879750ea910f3b91e43cf21dc7d1ee8f232872da760ebb087474d64650b3e96d24c5351d3ecee6e5b47b21410ec70faf7498a310e8d12e63a4f1d276072b4781aeaf2b1194ae3a46a4d4e4d481a3293d344d4d6438fa22cbb18e5da066ba6cbc5d88f24e7d49bde0eb5))))
(br 82
(br 142
(k 7 10 0x2cc359171917e59cec35c7c6097e49d461132d4ed8e31c50c3e3212aa38fc2c639515f854a1cc749d6629651acc3b90e4bafe322fcb317e8725cc716727958a3304bf2ce3f030b5304d65984bafc8c912b51363b97ec19d85fa5c2ccc193a8e3e20d19224c11464bafc4394663ace0701)
(k 8 12 0x608a359a349d5352d06b5f96643d82638a931e562a4b321ec11ee4ab1d17070c7508a38f8c72668dd269a30490accbf28c5fbdc3dc9583a6e5188759b1e5b0b2329aa4a40c83cd4fa41c90c7c81c953a0459ad6a13b2159c1c95862a2e0e29238c6490c956703a691f1252b32b51acc608a359a3f0b06b5498e12a8b10b459ad8259c1e5b272422fcb39286392e41cac43accbf8c85f8b32fedb19878872432716a09e8328d7ef712159b1c21d471f08da8d6a106bf3b94d4b50e25ab363c6616304f716a8923230493acd465f9ef6d23608e973dd7e465834d8089785b55d49ca5eeb525a49d033dd26c1182153257b8f725516c714b43d16b3013c7f4ec6606275198783fa17297bafe0f3b))
(br 77
(k 8 13 0x91ccd3f03ba5b579b88725e3ebb3dc17b1f2fd2e23e972fd4e17a5da552111659a8c4fafe6e7bc6c2ec60bde462cc5514e9baae9fb045e84d60a5c2a982bb8fc1429e3e9ba6617e97ab22266b378d9379f851afdef0b0752757a2ec978f8a924c60a84bd17a1e443b054624a4aaa5771f8282aea350a6b3714e26b575dc7e1628cb311f51b049b895ab95712b3f8faec2eca34caf6031d04e9bd464b41266d96c1429e32fd5484b9471f12d51895a8e3f0b050a8e7a25ca9a56a38fc1423b1f51c05824847ea0aa923e52440a6337858a912b9ba860a23e9980a8d6628c4b5024de6b0b12e27aa325e5612f1f7cc142552e31546204711653b191350d2a7c8c3dd199b96c206a211e62d3d166f51847521ac9a5194bc057b27)
(k 8 13 0x49c1c8f31c4f826b378590b8f89e9a6028f51af42849307ecf6371f35881cf49d3f4bd47ad41168da4d6a284378d2a320a4ae369362a9c40e568f850cdc81a3c40526a747d6a06b4b8fd42c9d1258292aa93bc7d76080c9eb32b1261dc975d90142c6b51c7d7a103ac9267123e80cd45d9124e9031771f80bf420cbb28e6e53c2d7e1771f02ecae162a50f0a331e570b508bf0695a96654cac5996b0181901167031662cd470b075275fa4fe162a52a25426a6602bb8fd642845993b5cd25255771f878770c19390f8ca8451957255771f858518995dc7e03350255531f0b32d64e16a6d095ac975532b828b3112b58082ee4a80d0c5f9665a8b52cd532b16a548fd2a5771f81a4d0f1d))))))
(br 129
(br 131
(br 97
(k 7 12 0x2031921e37ca451d564aca9315279482bd8a9118b2b2ec4894249d194e8a12cd454b5534914a48c0647211251259d9ad01152bb9482bd4538a4a9115f010a6a5a6b54aee46f72520969ad527ea44535532b1fa3f552bba48a51faab808a52844586b559775149c3b92b5095135aa455b164b2f276237294bc62a333baa93b8789db1656bf)
(br 122
(k 7 10 0x20d3b15e6b15f2b17e5b88343d5e8b0912747eabe429292b84aaca5a768086b0d70125a90d1d560ab90d1cb75dc5c4ad56598b70f2ab609012dc96b1426642fd5793b242fd12ab75dc8c255562ac2ad22bf2cd3a126245172306b488c5959bc5ba0c2e92aab5785eabc5fa744a9fc43a3423d1f4aadd7729)
(k 8 13 0xb5094b14d6a916a5b9292dc4e9fab55fa2c2ea424a8d64a57eab12d48a022ae5e2ac17c954589555a45019484e8c52dcbf2ae5a2d4c52fc8b2ae529124a10ab7948c12763283182a6c0676a525648cd6599294bd0f25b2345921256951417ea5aa69ad562a295535290914ec943f57618a6b48cab4887f18f19232fd41cb6763dcc50c5b1a54599062ad235d93421c953de527d12afd0e21c5263e893599191212de529141862cac90a3294a2cbb2322de52834aaf68aaf16e54854d1462a455e275294382ee4a9d1019da562d4b72bd1641977290a935a562a43e98aaf4582be5aa95dc8dee2948ba52244bb9da757e1526b51c57c0492cac528a6a45523155e8b1222a4c549656ab13a0d72d0d74d54aee5f09)))
(br 143
(br 89
(k 8 14 0x1472731c63abc8720a235ea9e97c711ea578a9a490b48c91aa4be2bce2085a94bd5193b0914692bd48598a1bd237eabe726702a4f72948c92a172757857c8d21415257ac3c23ce63396a4e95e41419c734eafc859473d91e2dd12a3ad85a93a712dc294af21e9655aa64b1d13a2747ea648d7a9fe11a991fea943843a6424e429d57aec5788d2f61210ebb10b242fd4cabc629fa5e91aa37a844ad45a95e51a945787951a663b01)
(br 93
(k 8 13 0x2faaca32744ebf43bc2c4951e3baa4258ee2fadc465254e946495520de5aaa4955ba1c828b55590b235464e8771470b0eea90ee2fadd2228c5fa4a9d20a1ae4aa943c242fd322447e92c19dfa5f4a8448992252afd1233590e8d518971dc5f8ee4b17c874e96ef50494958e9fa1547911a7e99e7aa912543a748292a97478fd4943f52e4950e9d5fbfc51456e72fd4c8fd48838bf4874a816f1d328a928a8eade829504f4de71a1a363d8955ba44eeaf)
(br 85
(k 8 12 0x25a5a92d2929292933a757e46cfd4b4d6910d65189d5f851adcc74a83cadc13a80d664e5bafc2a452c2d8e6b48c741f65e25c8d828b50faa316e9147844a94c124a9d24e5ba457e14ac7112528fa2032546b04404758ead431e1693a44d7090e62f92708952b1cbf12e60922b7929291e50f4e49d244b70f22347135b1d2a314b725c1a4891e52ac71598ea72c180bd43ca421e5325151d16f414a8b524c99094d250118e93a02633ea448c8e20cf1d54a54d6af)
(k 8 13 0x2a4b72d45b8975aa131b05bb0463aa4b58ea0218ef53fcf62946298ea92d6568f071488b78ea021fe8ea0b2725e5613a38a45090ea49522ff8dafc4748e91ac15287ec748c91b095a90909710e5bab9fb1d212b50fd4f5fe087a5c94958eb1d521fab5119a5b1c909fa23254d2d8e95579ac304b52f63a2f6024043398e5f21cf54742560a152954063b279584e5ea8ea550185860a9442ca92028d6096a42d015ec242f8674a9098090131cfd60bd45296a14b0b1faf56089125c48a548ec057b270954863223b0128443c6f93a56162649123a8792f48e0248a55faaf358b714a5bc2c8e892a450162901246165bc248b98a5ba16f509d48848c6e52236918292b8e880a453d14b4985c9d7ea3))))
(br 149
(br 89
(k 8 12 0x18a8593d47552c31216195e30caf62890abc90b0d534716a579462948eaec80abcaa28c2d4af418a580956160da7f95e9915ea5388495febb28d1a1461556a36c7482c3c7fd241b63a82a1e7fc95528724224c8f2393343c6194abf14a8ec84ce17ea521d6a16d0f4144714a670ce87548828de42d02f52164242e8daa925a028729a96a3aa551887102a310b519bc51c3d5f270f518aaf908a6abe32848448872faa63a0a93db0cf520a2667aaf8793d4b44794655c743c8af5488f62c164e21c8315221c4767a794c9edfec7)
(br 95
(k 7 12 0x15631546c302abfd1646586528a1a2d6a1fe156329d5da1c5291d424ff8c8ff04d50b0c1f6527fa12a562a5c85a1209d45c2dfef710e2952e30c37a442453aff2d5162451d29a8ea9423ad52629449850a447d294ce9d558318a12748e24c80d658ac30814aa0213a96d85395ad011c86f24d8a9125a8ea954727)
(br 71
(k 8 16 0x10b4057aa32ac859529398e2d45aaa451c8e5a92751d8249552a32321bd52bb43c74439ee24f0510e9d5a84e91ac124e0da892748d43ad4469472391942d0680af4202915eb154620ac510593ad556474495261749d5da1d5309216628378f749d012c880bdd2784a8d7a11a0def785a757625c6098b4706d60c9d56f528e147094b9ee9389521c475478490993a8c49612f760842546871469749c84bdd6a3148eaa44265e91a3a9363a941097ba4d8222d7a1ee935a91928e4b9ee9d24a4aa8e495eea95dbfc3c90e4664250885b1c6392f215283699ca3aec46844b160a97558a8c95012030b202c521211e3229b0162d1c13a479291d80c9d46c3)
(k 8 14 0x17a5dbd42952e4398f1d424ff10f3fece43cff53d674b85ac74338bd23c868e7b98eaf0bb31dea849fe8d1765596a146878491d23ab55289711da18a32d49094647a6d1cc7578972ecaf2d457b1dff191ea529fe5e96a294b55597657887aaef5424a53fc409febd212b52b2518de409febb29eaf4381f4a37a9febb1225a946af7bc2c3d54631c63bd5561199d9fe84a5d4a09d2f6434f25e48a1e17b2f53cff90a5c91923a39fe2473d9792f48e9ec724690bdd5ec5))))
(br 95
(br 128
(k 7 11 0xfd909390d73d85a8c28d7b09166245562531727a4257a7ecbc4a891265fa2129126484a057b2751bd42167e9b42132f408fd48af4c551b0c2ac2d54f7ecbc26485a45465596727ac8b521c974bc2ceb7274989506517546915bc749fa1621242cb731676a38ba5e2ad0b06d1949184ceca08919da5e4264e6b0895aace3aa5)
(br 122
(k 7 13 0x1cd3f3fd4f14af725f2103de5284a9499519094a53b171425ba16458a196f1755896a1255c5c4ca93210e224e932958a2961620c975bca6aa912524bc4e9fa5bbfe42146f715659840d3d472785ce42753d9089992c3c5192e56cabaad0b3c855a4e7ea174f4c87950cadbf52742c48ade7224ea30559c68693a169d12e22d22b794c744a91725b0b22efd4c91d4a48bbf42663a94c2d3abb)
(k 8 12 0x24e727cdac44a727cadc2868749d2614222d1b94a456f1d18a13ac54882ae2e9143e4e0b744ce45a92e4889d46cfe2ccab5bca63aa504c9131d4e8a12947ca764e13b0f1464ea458ac32762d497126918d8b52dd1611d2464e8b1231b4e976ff13a275664745288f4ea464e2ccb5166a52456e28c41a943fd069d146294934ea458b0909693b1741a1e13b0f6184e97717848379269d0bbac9265ba1c5183ca8d420abb3aae7122eabd6d3ac306b5196a4ed2e157a7a643391ea193b2aeae714ea963a13a4b93d4ed4345c3c22e869ec74498935a8434252e2369320c43cee41acc4392e1f4594264e8b4ece44eaedff19)))
(br 89
(br 128
(k 7 11 0x102b52ac21dea12349cf2c3639271ac4750ba1a1c49d233ea3a45d237e9e55e992968594352e3a106349331d90a947a852ade763d5092bc11a40d9e125790952cee2e29a8d95f3b24694c248c96f1da3857ad48d2648ea942b25f9d8f51f6722be7abd50c1fa9ec8d0b40899234812166f2947ea3a2be7b2335d9e4ea3)
(br 146
(k 7 12 0x28451a949d20a2bcf58b84ec85057fa0c5a90e093a4c8736aa60a48ca52a4b751c748284693af50a3528a521d525bc7696031e7aa97f94a28499579ac54c14275ea57a8eb70f1ea57846a648e88d7faa50ebb)
(br 122
(k 7 11 0x4ec743ca730f2ec5d836ce4a52763b4f2460f249d469914642c7f3ca763a13a4cc744c93b210af4c83c9dd3b3d8788d5d8274a34cc74bb1762742aa663a272a12729d24e9987cf4bf5b1774914a484a5a43174e887b1c94a3b571214e96f479e88bca422ea35094a4c8a34ec746393a57a1e1324e9ce2f21a190548c274a3858997ec741e58a22e997ec869e83)
(k 8 12 0x10b213234750f1fe2a50e57aec48c55ccd3b8ea1e2a49d5d8bba490b13b518a12767b1d1324eaee9e474bb43c3398e6b13d87c841f49d4c837c754a0de9d23612a3ad97c19d3a2a4aba74b59e8b5438276af5b0995794a4ed0e1e27aff2bc875d9c41554225aa30339a5471d52849a467d29445e8656cf645cc751cec3d89d2968651d471d07b5094a28c7b4ed3d5e2ae3da748723a99a722765a0734ecb44ec744ee9b23a3a8e124f49c8af1567a155474ec85fe83))))
(k 7 10 0x2acbb45c8ba94ff0951756e28cbb4386f31c3591725d2ca5aad4a7fc745d8b2a58bb378bb638518b7a598f1d5291d0b74aa2c837fc645192145d0b558b51560baab5ba463a465171572553422d6a28d8242d8f1d52c0447485c054623a4186916602a35e96e49c972dc8b8a38eb055612ef74141bdef0b095a3c74928ab27642a79219dc5d76f5))))))
(br 133
(br 97
(br 128
(k 7 9 0x5fa8c812947714e26576639232341b6528ea948b97e1b54e9951bd40fa91a64538538e66a8d1374794e26a913d42466b095fa0546bd14a0bd909dcab8879ba0e831faa748850e42771463590ea72cd32af)
(br 149
(k 8 12 0x14254a1c508bd27af54ea0c2349d509ea5ea9c2fe7e2ce1e9b8ab2fe0e23c9d97a968bf486930793a2c54843c9a8dec143a75ea25e7926c19e5e908814d50e835eaec4854a2cca72265a22c4daa4a520a4e4d6a7428a7295ea21c2fa6c8f25a2f82699e929ba2c1be0a2736335a9d42c70de33a92293275f8c71565f8bf52c5cbe0bf330df2755cb7959204a5998bd9385710c5d986ae8f21ebf9b89b86993cb44b5312a30940af487bd453d393784091a6b91d5d4ea31210e29135863a0e8b59905096a850a58d226b102244de8706f428651bc2b13a6309a5e9ad02a353814eab8cf3d508438cf3d232438f32f4ec3c29c8ed5d0750843d5ca7263074e86952c8445e86338a719eae4860e26a9d2f44eeaf4d14f3d97a4506af)
(br 131
(k 7 10 0x48490bdc7e8a5159a1a7642af11e5787ecc5150af62c84a18d72d5389d92d4a6861a52f98abd064845387145c9d1b0a14192d54bdc9aa52106f79687129c4a53a175168390abc9088929e5ac7aaa444590e2bcab3e82366a24646a93b91e165352ac992324d65e908f57ba7506bb)
(k 8 13 0xa790abca331c5094e116a1121988bf84af53a51890acc28d3aa75788d1f58f3915e27aac90f375984389bdb57a9d5f821c51a05429d1468d033cc53a51af54f0f17a2f45ed3d3613647a744e93647a1c5e91ea39baec9ba2e9f891af6661069b94f438782bd2d3ca643c90ea16381bc791965b3729d462bc4c857acc992850631d3631d1e792b22844194e9d9aa1c8b91e21d4ea3abc7417f358b9ee4243fca55e2bcc74d428d4e2bca39b8837bc8e721174d91741d0c2f48f518a306da18a6832e28f4ecdd76262bf29c9acde1e55cc70eb3713f9ba744f5066394e294518f29d9bce49f8c75094b291825d8a529d8e4dca751a244dcf24388b43d7e0f25fcdca751a663af5))))
(br 89
(br 128
(k 7 10 0x22d0ea72949baae13b348875ebfc5f8f2f54caec474ff4c91d529eac71168d89929434af64e0f31f2f63a2951f07dab957a6a140d73542830cd51a21e93cd502bd8484266b4b2ae4ee971f2564ae7a1e5099ac3c264815f895a2c9a90309468f3277aa8c7f9020fa1f502a35a851c754a21c1f656a306f1ff392b3233e9e532af)
(br 93
(k 7 10 0x1494dcbd026a1d5223e919a5325ec748f88d548774e89d10220e2e10e819ba8d7b0910e04d43a7aa927a8fa64d24844ca1d7aff05d21d5221c4661e909e532465214eabc45d46107172fc794e88720d32f5)
(br 135
(k 8 12 0x2644391aa90bf8ea9452a744c952529a40aa878e89d31c8b7fa8426aa32761229c9d7faf48489914687294699d89ebfd422128b26aa35ecac5195211aa90898ea8c9d84851a741431943c754b1f0a129e7a0f67928d3a2b28e9e46394ea34c869438a34845ec14176b23e957262a3ad94355cd33d9582fa6ea3132bd1315664229d469d0a1d650e55d471d16a548418be7d26e5d5089b9f5324dca74ecf632af0beacaa3988a32fe720f29d2667a4d45197f391464e5422b2794e855cce9d4ccf4be16e5793b1d2631722e43cad0621d052622266a1a67a081578bf5b9ca8d4ef5)
(br 142
(k 8 11 0x93cb5571575aa84bd17a938bd08352a4669aba8c52a764b55750b1c33a4e5a8438f2996393d486ae25b3726e41d5d2751abc55d3a2866e2d5334592d2845baf420cd75751852cb453a858e4dc29d3743ad49bb1c276964dc839ed5c52d064c66ea357c641a56a57844d6c48eae5f06d43a9d4611e44933232ac4ca465b8a125cdc44a9d8f1f1275f82c8f27f57927069528794e92724f234c97c4e9124ca9ca5a0d4629c44a958ef5)
(k 8 12 0x3d47aa747fa7e8b1094c43693b294b5574cdeaa303cbd65a9890794a42284a50fa5ea7ab514b51a429d8cabc57a121470904d29cde91abe3e15b9e93328d7f27044d6d4663c7dea2127fa2c84a8c5a942528a33e9212869ba8d3aaf3d5073912d2f6127a9fe16a879f9212a45097ab5938f51ea0d22f5033719c8384d5c1bc53a042fafc13a3497b0940cdcb3275191f284316b32d04d96cc44ecd30927aff1564b542f504d96852cb612295ea676381ed8e1beaf3d1424c93b211571032737a465644b6b284a066ea31235199c43a424f52118aa3aba0d5f2b)))))
(br 81
(br 122
(br 95
(k 7 10 0x131a5a6652d332a7398ecdd1f27a9aa721e4990bf398ec3c09548907332733717622d234394bdc94a72a99013790254c87a028ed9d4a22c948913790134a144069254e72815b89108b48c244890a3e9645e9e419516991018494f47e72819ac9c204969a6924d52d4c532106a52f420d029d17a4e820d029d9a89d96a46122dc419768ecc484a5a7b9ae5317)
(br 83
(k 7 10 0x810d21a51225a650d66d4c895a0d0f40b0450932425293081ca3441a64699193152441c253940af42748d246122149212d469bc49d0f4252d46c8cd2c5036ca51747d22123291a4898e894a3b3747c96c5eae12a4086946c043691684a464e10f3747e1eb7)
(k 8 13 0xbd1562254a60b1cb71324d25608ec72de3a2dcc79c8ac87923672c72de1e952525666a2dcc79cc049b852b049ba46bd9588d2045d9a52a49cbb14ac1093c8cd242502bd80a3c304de2f646304bd2f89ca52bd2d29cb066e1125b1e48f97c950d22dd124e48963860d64f3378e82545f9baf4213372f92ab748837c5c255ef2b47c264953c8958284e9226f98cdd7608fa5c5d2b11731e971f099378bd4095949e0a47523aecde029b045bdc239ee3dd1f17a191d48c4397618b575bd4c5b9ee8b13b879352057a5d9293052d4256e57c5e6e0c19cc3c0bec12f4725798a43d5c42443ce61e5d850a1d825789cc3d8b372c626b09416ae4d61e5248199c5c528988fa91a55765749d4142053b0960bde5683)))
(br 143
(k 8 14 0xb72042549aa458e5b9ac87a36a50af63891a9c10291abca596b1e560d72d16e63896b1d2a53d8c31d2a2bd4f4b14f1b4884ea5a4d4dc955d83f495639acada56a787cc427a6b2961e4143e853abeb33d06f204ab5794b2d9582bc7d9a87d9cbf6022fc4dcbf9aaf4358c6fd063ce537157492f8c52dd4e0de9b1ac9ccad2b2d0be0de9b0de40cac6b4a837964812547e91a6953cf5232705d92337ae9375e887922bd988a714e27489a4cac4d8c5554652f8c52dd4e91136bb96c242ae790ae5b98f5b4d8a9aae9b17a5b88963d6cbe2243ea0a18e7daea6c5ea3e021bcb729452a3c1a4de2dcf29b4a89a92a7b1365ba242596e8716e9153863a447d16e891324d29c4787d4c9122f523010de5297a15eab0892a556a5638795ba54d71d)
(br 149
(k 8 12 0x2d45ac24488c18ea8410252cce2e48dee18a5fa44a5938c52fe13491ee1ae4e8485fa44468bf3da6c41a1e6a080c9d7e9b425022d4bf083a686b20e3a6952cec304c54197e17662a0c99afd36182832fd4a18e0b2c1316af092b282c766e0bb4d869254428d2a55fcc45d8a51a57f097b8892ac1a4875394ac509b29cd2c10694c4954089914e4e52a814888152afe4f2d22e4d48127a4aa02255014087943c3c932bf9aa464e4dd1948e3a4c4a4c152d0ce5385f0be9b7bc8c4290e43c9bc9cf70d7573e95b4bd233511e43d5741883438bf2ae833e927107573dd368184af431487aba6e2af4f4e4b53162e1094094a472122750e1a54ac57b89bb1c9ba475713911d0237c9c42646102599b88141bdd36157aea1f3512796a3a4e9bc42c8c08f279693a21f31263095ea054eaf)
(k 8 12 0x25a4dd7abb43c1a6769ca1ea509d8793721f3141abc4dc4eabc468fa3c91740af43495f55418bf09d9689b5ecdd7687c2456c4d95f438b841d5d2d9b8692f44d94eaf2b28bcb66212d529574d95f1735c7423ac1529090fd5766e9b5b8b723a912957e2fc2454e2957f2714e5f8bfa6c250a1024d4d6bf123a78815f88b9ba6c4885b48d331d1672dd23978b748e6e8e835a34164d68505b20c8f2feb6910a72fece2469bc9d1747a066b095e9170418df17a78bd314639f66e9b12fbc98a3166ea1a9d5f01))))
(br 93
(br 77
(k 7 12 0x2bc2dd06bd15e792ae5ba5417a96a56622ae63a563b431319695e5a5574cd7a4b4af3c91d4c52b372fc1a52a2453750d7a26e7d034c752b4357c042751d4c46996895102873dd7a45d5713191824a0e86f757cac8b98e5b95718e1e56e73a980c66fab8489bdfa63c76862ae7731c828f217d2ab791c7c8f9173dca626f334784a4b2448f29da186d0da8d2527ba44069488db4341a556ef5)
(k 8 14 0x958879bcb45baf44784aa744aaa4b743c7c8f97e2348fa6e8f548872fc23d0e23d7b2b10e5fc7d3b090263074ea0c10e7bcad3a8f5e88f8fbfc17e9905f1cc2ea466a47c45a5b07918915ba555621cb1a0e918ab1e6867710e48dee4aa3c41d563fd2a26a0b25daccdcab9572630faccad0723aff4390f55c98cdd0721f437ba0c4cd434591e4384c8de9120e5f21cff41afd3af50256628b9194328620238d0e469107348e3e1e4aba1a743f6461567318e8650c559ccaba0e5bc8e3e953b9433d53110e7bcac4a6aaa184bcbb633dd4b98c1c4ee0e41cfa09234adc7bcacae97a969fb07988491f48392b4a43de56692e91c0926923ade86952ae8b8988fb2f7b95525f319b9294643e5227ea4331838aba1e8b90f7bcac7ea43071314761f19a1a7506af))
(br 85
(k 8 13 0x18e234e71f07348e3e5b97e14eb514ec723eb7348b714ec750a4440582404fe4049aa472b0ea2563a80922474919a8732456e424828734ac76471f63a6c48a0241a2aae8839690f31cd623b55152c523eb514d4689196a3ac79082465a4ac19ce71f8eb1d2a1067f11f33a1e9d5fa9429e4e29e1e45c9ac9c98a870f5f8998a720b2b4589b41ca739c9c19d0622c835f88b2254f0f609070951fc912b2794dd0c9594e0bf2b83ccc47e7a4694a4882e94b1f41d2a7363bd4246911573ba563e2472b1324892b01838952869112a2dc958ea027318e31c959d52a2dd23234d84d6871712ab729e4162f2b04896b55a5c1d06af)
(br 99
(k 7 10 0x4247ea6284adca723ef5272a5ac63990958e46286af2ddea9105bcddea0f3430b6730b73c92b238fc74508a926ea19982da9c3c8eaa91023aabe472b14e4753723b1f16d6e2dc4d521474e74308f8fa794c8734ac8d5f01)
(k 8 12 0x2567aa2cf7052ccdea1eaa7459eebf1170ff3729e6693a364adeebd1270def795aa4ab8a72fe6626f337b8fd55c4ad379697a4dd427acce3a2dc5396e3fccc5092b7abdd0627ab70da7ec9c7f0b749ed249dfa8b80b043ca424dcea26e7b46d224752123a80bf43c8de91a18a72545bc745b8fd4846fa1c04e61ef3755d212423ca5e4abf47ea431d1217b82d9d6af2b1324842b3573cbf52b011014aeae4e45ec047bcae5e12b378d89512b1f4056e919187b4bc472865a48f4b1013d5639787ad2d63a1c5c48a42a7081a787ab14ee53d5c45e8650c7b95bdc629428ca6214252c5b62d5c4abf66e12b1d12b210ba91a1add06af)))))))
(br 123
(br 97
(k 8 13 0x62c8c316133b08b1ed8a0fb0131676af13abb12f50c9f52858d37509746d27d522632329e98c6c91a0a8bd0d760bb13a62af6470945dea1eaa30c128e76a512245c4b8de4be6f1b1172351af6029b18a46d4a4954209b3aa848bbd53a2771743c45c9f9d8a131426d231727e372517a17b174d98a2f4c58dc0546bf0d63e98a27c4593560af54218e8da4c0d7090c74693b299d9298da7c23735319294251a62a2d4a48441ca42530f9d83e9c49143e37351222460250c9c5294243d3a4ed1b2766b48b155e122930779898a50a7c24a6f4ed22879ec4f9232352287a2c4b4afad84748d0f9d9ad52244990fa46c3bc8d1a9f090a0e861f443e46839aa749184725a59d4318e90cc51b233baa57707)
(k 8 13 0x12650c945ec0492a02a52bc8294f142bf8b894a5f1517b051375e834cb4bd5f9648acc6562bc9794d8ba46bd26e5f94d53cbf8bcee029b0633b9264c507579fe262a28bd1f602af0b728c4a4694a84aca57b054dbd47f84ed0d5e212f513a54bfd1e414ff42446cfa7fa13012864794628e12f54dcdc5e9354e848cecadcb5522773507723ce68d15b0d73b9aa7cb77a82dca94a9ac4e89527c819a95277040cd53a8357c1e464ec873d4ff20a839074e84bd3a8357d0c13a872767d49843a3d7a46cbd7f82451e2fc8c84a1ea308f849238382fa0e1e9d7a887d0c35c8c43d2a1c484a6238a4438c3d3a8357cd424dfe57aa42549d5789d8c6af3d6864242128aa04d33b10245cfabd06f8bbd5460fa1f68a4ed2f98c54238fa2751e97c25263d4a2c547f854abd2d988a323d437ac141269d2f51e2f5470991a6e56bb))
(br 127
(br 93
(br 149
(k 7 11 0x2cc515324892aaf2b624d7e3e52a9d091579074a9171eb0f2ccbf14b2fe67074e98c20c8f4e887275668d17e47cbd59859a6411d06955782be8e92c8495106872fd3b191214cc8e17a47479334384aaf49991990a752e13c972be2e63a6c4796626c63a0e43acc438879f8ce8f4989b27a4eacd5e12a8d4d50547463cf63ea9)
(k 8 11 0x5997e10eb32fd263f48f26c8ea2ebf1174c93ab37a8bf415251068297f151522b64abf5354ec860e24c8720a8f043926fd4eafc438634b98e3056e9b0a94383ca649d5face3f3308cc857a031d4d2e9b8f87d15e9992623a560e09d83a4d7e45c828935fc1d671b0af5b89fa4cbd3d51e08ca556ebd2624850547834a556f374d84aa4c1fa95579ac2449557921232954ea0c1e4954e9528f838255058ba3c45d524b95e6b0954162e4152e638c115e18d1d3ca556e9b8f826d1a47a6e638549a60f2113620e9354c156723))
(br 97
(k 8 12 0x14eaf18e3d453abe1f2b16611e8b26e46202b38d9332bcc746d0f9588f256a9063cad06afa59e48ea1e276322b69babe020d662d6d018382cca78ed6c175173707ea0d17079990129c59d3c48a03078d841abc3c95249c9eaa4d22f49d8cd2462bd65721042af48931c91112c15384ad7a970694693652656c75092b11b838c595a449598aa157859c3c4dc750718e578ad9d4c54f6932b54c1441d162928b9585b1cc9b24c8b8d8a123a8bbd44748cd254218c6749d0f5ecac52887a04755e834d252521f1950c6d2ebf)
(k 8 12 0x26c87a028b101053d6d330f579ac57a3a878528794cabe032118e579014d90145c148297e2fcadcf4a71524e93d57c961e10f4c9e45ec15212fc5fad6031b20a5f90e5a93d21d5224e87ced493d443893afc879dad487a92a94585ed144057a4ec3c4650680ad4a296a13228655509528787cf44d96a24f3d50887cf553050992944390abd8085d4749d2c907215790946501474464c546a3b2118b050a1c8c5d578550d62ea2caf1e5421e58a1a56a0d74321e7b54cf58f2b)))
(br 97
(br 130
(k 7 10 0x11abb0712254e23556c107ea4c9f5e8fd0e241d0c12d919be521a6b2c548abc24b0f468c55782ae4695a358ea125aa4933989314b6b20a153a44235425788996cacde2ec469153165b2b2561beb31b4986b244a2c3c57cac50d313baee46a9)
(br 95
(k 6 10 0x639a8baab4644a499495eaaca132f12f4d516122739da572725e558bd9593520c732329aa2e770f04297a9f3383154e8524ce62450f25afd13b38ca5171b)
(k 8 13 0x15f3b4acbb3e45d9019389aaee671913595a324ec6f94c3c2469f358bd808ab23c4548aa329d2ea0e6613f3b09d7aaac5486b5284e974418d6a57a8a95088313541a857a8b87896aa44b646c510691bf43590191c9c1fa831ad163f55d9d841a749a98abd95c3d5e203234ed2b2a43baac4b54222d4a5483d542831dd565d29aa488d7a85363246a8449aa4494714fa1ea59d9ad8e07746aac1dd1a9f0fd48887a353ebd0af2f4e24b51a7ea641e51e21f19091848bd8790956667353f5069d25a06b96c8ceea95dcbc1fa94a6a834598e1194d53a835d8af234a93145798ef528a7aca6564d5298d88ca4e20c9e8b0c5b1c6d2b0831e5eb0f1638da568788b5169296aa44ad1a7ea5ac7119122c55e8852447a9227926a8ca0d3a12253d1c31523017eabc1e4834c87ea329aa0d3a1264d54aee4721)))
(br 93
(k 8 12 0x5ea7c4b4e6a921e3e93548a74a6a5a4d53a5e8bd13348d7a9f274fb2f04bd7b3524d3a54859906bd166a911e4bd1941a76668713e5a85b4d44cce28ca4d3abf1435493a488fa1cc934c52a2a4992756609126223a75065989898d2b3505d59aa65641459926a907920d7a25f353ea442427959a64263353f506908f29d07d152919aa5a4d5fa08e832426b0fd38c7e8a4aca19dc909ac8ca0e629591abc174934694b9a855a549d20a17e9d94d0c26642fd04aafd3e2555608e3ca542f90e0e49339afd3b359988d15656d3a57cd457839ac68d15b35bf53220c2cd6d3b214141e53a10fac9e55e2bc9d1214e95f433889693e734683995e990d3597e8af5ba5646f5)
(k 8 12 0xb52fc90848ced7ea5095a4d7f092422847d82848bf4959229d4aabc4aa12315ea8d88b9389da95090f260bd61e21e80a95096392b0fd41a4422d423b907210993e9226b1424a52224553051265087d4c93a4888ca849d419e487a02152fd4044ec3e821ac7ea0d221c4458f2c595a555f2307f43d3a13e87a74e609f24e369d8e69d5f8a94385352d2764693c848d81cd3f1b4eafd4a4ac5fc3c4698ac77a90f17b012030513e17b45878bd80d2c8c8fe809014261e90a0b1b0a982923908bd2d455314a9348315f29ad2c564a993c16e22a4c509f2d523a5a0a7d26a9398abda2cad5eb3))))))))
(br 122
(br 129
(br 89
(br 93
(k 8 12 0x8bc643d9fe41d267f147308de3e87b85a7451a424a8652527d20c5f4049a98e953fa943e89a808c745d2a8d1fe91a4a27c7fa362e1fd163fc9f1bc8d4e88d1fc63a2e19c87b3a8d4a8910e21c5d4488710e7f3e866a247d4f83ea3a496ba2265a7f3f54a22ca49f43ea0d3a21c438fafd14a3e9fd2ab10ff8b836a568e2ae2f602b12fcaa41c5192b1705192b198bbfc4aabc495fe87468ae9012aa1c295064ac5e160558fa1c2548391c1c1f4af8092a41c5dfa99)
(br 99
(k 7 12 0x43c831068929222e8599d124652942d173ca544e44ac661e42e022964a99d1208d5197c4e4fe950fd448fe62c04f2a511d43c9da5a21efd314f284a0c1f6130151892c750f21243cf3015287f10a3fcb48c9fa4ecfe5b99d2ab12321f48d9c9394ae520f2338ff3323294c5d2a22452ce4334cf2992885b0c429123fc5e021bc9492553e327d03e9e63294c5d06a1)
(br 102
(k 8 11 0x13a465295097c4e91b251129192523a54494958c85f256166710b958274ab2bab96e4ad3b15f2383889424909fc84adc84c668e831353c84ad05254484d4f29d2c49292a898cc3c24eaba1e9d3c9294654210794a327d26a8cc25060fa40ac4a105b4e8fe89928792251928f291563f49652503174aa7c48d2784a329494107b94a83170398ff1722e8e891498ba052a3f4a39fd270fa1fe124248ca4f173ca7c49d164ed2784a8d6249d1942c1bc4ecce3dd1d238cc5c48c93d1e2e42c3d9168d61ca54301)
(br 87
(k 8 14 0x10b12791a161472342cb33913a2f50e45d2a286a59015e93b1751c642031713b2751c2487a021264fd6c45a0d7a23280c3cfd101939355054f50c80d2e2ea30fd62c854a4848ba8c41a16fd2b661a2f0f4e92b1fa95d043f52983a2c4f90242cfe46c5d2a7914f45cfe2462ca2ca39ec918f67f49c80a4f0b9c89292a6107b3e8531eca346c04519213da763227c909ec3fc9490b0e52a1117878fd284599087e99c9a43c4f49b211279ca1e9ebf4d63f48d1341f4d619c5926c9d46242551464fa364a24e87c2c45a16fd2352a11d2f6425513d2f61e27b2751c2c4ac7b909468d11645eb656d4385bf60299)
(br 81
(k 8 17 0x4ed1f2569ca3b4f2767f08985b148591a20dfe106809e442ece8b87a1c4b48ea1e9d928a1889576770f4590b52e12b707b949019181b4a51f6726727c950f245c041325f2563b4f0992252aa48529e603412d652c944ca564f8bd80c24d60f69542c85cac9f12a92c3c918bd84c05022722736b48e675b12b53e7295273252570982c9cb29122f8e67fa9e4d440a9f2d9d8296a2928992fd6c5f881aa8f2528bfa7ced3e295352dc9a96f4b0be4d52a0e74353d070b1125889d4c8894654a5bcee3a08e484be9d2244d53b239e5252661ccff17e862dca50bf439dc661e216a185d3169777145ad88ba1c9c2c4589031926489459212fd431324694b675747e91a813c85eafc16cfa5e91b6784cee0317)
(br 135
(k 6 10 0x475215648ea42990f3394642fca19ca3210b33afd3214c7b07d266b6673c97c8c932266ae3d84650b4cd5cce243198b8a5bf60e832328390724e839bc1ee33172396e952322c54b25)
(k 8 15 0x20a5f9b49985f496ae5b24a45cbe8c98a52440c964e5bc84fd1fc485572a921238897e8fe11c7f284992f9571b47f9281fe2e474a8a11a4895b91708e4951f270ab571164a8be61bf44a8be2c64a7f0898ba4ab72cc742f9864164e2fc9548d0bab882c9e6647cbf102957e92347c56d4f285164ca4b279085fa2cb71212643f8f679ad97c2d8fe36c945b8fe47d4f7ea563a2c49524e256173323262c8656672761b52116c7f92816d1a45dfa79264be9f0e617c5b216738f87d22c85a65fe4ec7ec8d0b3388c96c45933211fc629218c99e8e2327f3f47e8febf0fd258bd1fd5713240bf4e74b4147ea523c94702ea2c7b40d563246533218b839a767f2c6459179dbf60e83)))))))
(br 95
(br 93
(k 8 13 0x13ec108b8b9ee5193e9112d49539524d28488725c53cdf570971712eff8c85f1f44bc647fc2c3e9c4f22548bd2494a2efd22e13f351bc9394883cd6127148a7424b29488772548ca52849c63e21c7ea44d6464254fe7909f4ea52713ea944389f3a88f0b2874e90b3f5221573f63e49686775283fe332520cfa164a7a3ea193322f297e9a4a787d528877fc652ab10fe8c88f8588bd3dfa25d0729f173de860fa0969d38cd53e0fb353fc7ea868c97c1f4ff8cc94859fb010458a69f2766a5292653dfe4d5437b9c4da4750b0873de861f48f21e3f3524ca53fd2a99)
(br 85
(k 8 13 0x2541ee6d809063e92a9907d928ae976021f52aa1132133253e88ca53255088b2644c917432324cc3c9f3881ce871d22ca09f52a1ee83a2f7357419cfab123e3e8b29941a748790f4a90f2322566a9f4c89512a9f10b0150b341331dab9177e899878852653e20241a3c41a7484a144ea827d202993684d64e8b96f7322f5d24e8bc1516c10aab98b2a5317a19173de161f5fa22e839ee71129389742761241d17949f4559a850d3a595b835cd53e041a9280c5cf79ac2c2929d3ebf422e0250d3a7102ca2e5284adcda23e3e9168bbf4949c450cde23c4e6534345add2a91)
(br 69
(k 8 13 0xe29126a9921e094d561271272287394a9211ee2ec5e925948adc24499aa90b5ae9e47491a198a18a910d69920281339012444050248974244998e86f17a814d6034f27c1bc9f48b162e1032750c4d5434c9fc23b4f50d3220d230b1170df3548b15ee04e96502690836285d3dd392ca456ea30d63f47ec051e1a52a43c4abf47e929525224661e9d2c85ea5c916284a5224661e4d5fa9d3eac493a2e8c89dc743093b19a790f49cf745e8613930c9c8ebdd0723227e5317ad84ec849e93b1d13a4fc644f923293882c69e7bc750f0ff34a523fce52a33493a3a7fa6b3926b291fe258ff9c93f1992885a3a5d0aa26b173dd46bd2528cb3602a1)
(k 8 13 0x107284b713523b434653209d3fa944e4fea19290156d0784862a948cab692a8484adc4ec1cb73b02132741cf736b054a12f25509ac314a4a030b528c5203192030b5088090aa1668389433b10e47c2d3ac318a23c8120e2e20d6e1f481142b709f14a48a0e2ec5132132f745c20d498bb14b7ae8bd12a1e5095e9fc50adc8b89184b152e2f40f3019a8b2849fd024b9d897a52c510f404f218a9ac061317031a5e3e7b88ea65254264e4b44893250cd42454a5250940891284999ac9c9ab0e2f5b1325e825a4a80a644d532bd05ec2602813f89127c42522bd62cecd62dc41a94c11fe2fa029909935a022dd06911421f5094881c9f42f9fd0120d32bd23a49cf79988c9a480923298b95d3dd3295139878939323dd273ece52a2dd0622e939e447a9e979398fa4f0980a0616a3))))
(br 98
(k 8 14 0x1162ae2f4922e45a44908ff53e324a5198ba0c4589da8cab8bc048498649c0d28b55d3c51c24c32692918721424e217aaea2c5595d518915ec244bb0e024044055658880ce55e12390922af23290aae9e8b091578aba8e4b2bc979c50155c244494a2432f57b0cee0af90d1c9095ef718e7b9217fccc0afa39057ba2e4225c90abca331e334f028c915eac4f79d84b98f2f3dc963dcc757c25072b21222e2f61301519010fa9f0578794bc062e406127755939163190ff4b98f3316226b55518c72bc57a8e53170c728e5a2aca32c882aac5296ea3368b15ec25071f12615ec3056e469143d5e8b2acbe09f15122d5f2b9ac242dcaf459562bd8729389174d41e4912c66b090af558b14584591a7961ca60307)
(br 131
(k 7 10 0x1591322555645987231071718630cf21861c49557b3533210c397a2e9e811aaf4c91615f2361d666b0116e4d6d230422caf9ab35332513345d7a5784cd179a90193af491906af4589292acd13b92a2ec71554062e92abd560e21c5254f8af80cd58729)
(k 8 13 0x2f4c7080c5e7623a80c5e16a316220d012457a8b0cd45aac12287abd1625e87a2c579214598f4f18e4a55f25558671ec85cbc6092f57233210ce42e5ec76184664aa320240546b112a809464c87125425e42519230145af460aac6084057b19669164b92526b015191942d8ec3478f721e8c957252f785ac43dd0f9aa16334a39644ba8e958cb0453d462168cd3c87ab88c99e8e0ab194baf4948614848f4a51a3fe32c741cac5888c8f685a0c609ad7a5b95e21646a0c3191a85b1c9518e494990c7170ea1f502c735abc2652ac104b1ec8d1298bc2d062649c9324d51d8b9e449d32c135af44a4af8badd460bec711d94abc3b9062be52cd0855793a668b74a9bc578ee4a9354948ca52951dc8c9192c7299aa0d8e7d182146950927757a65571f)))))
(br 133
(br 89
(br 93
(k 7 12 0x9d0274fa83526baa514f22241653338398e8ba548ba9222d2a2935d28c8b86745a554a892120a79f6ba873c88344949224839358b9e5361064b6935d5288ca0c99d253a20e8313a339f463a0e8b0739a94b174aac4574554381550f570de52c5ca2c1d062ae4ae1e514aec3e7e8728b071623c97f1780843cbf9a82b19d4a7fa1c3c92d95c1c5f93152c5d2a99)
(br 99
(k 8 11 0xa525453a851f112589421bcab2c4be1bd1722d2a2be4714e4a9bc4aaaccf2b15d29d621bcab10a44a9d420d2448f35d09f91cde55ccc5591f50e97174ac742b279528409e48b509391631d23298c5c4694b09ad8b10a39ca84895393313f50ce4309631922445d02378f6469e52b0f0794a9092249fa6a10b354a6968498679528479e49fa9c8ba529596b93a2c66c25624ac2250a49d16a707d1365da586f2059b1708bd2cf250d4b45b0d4301)
(br 87
(k 8 12 0x254a2833c8d2751cac256ae0a78fce5fa213572571751a0c49e7228e3233613010a32554e45e32256ada8ca519a51a76130f21e55d2745d7a49c61c752b11741d86832569aa4e619358bc3d3a43c45d0187d2c938818ba8d4a4752b22c95a1f174a9e414e61a2f574188319a9ed5e5614f3f45c46a969e9234fd1766d5e0241c49e3b4f23a80c5cfe49c8f939a792795a9c47501a5c5d4619a33632a745e1ea11459e91da592747491a4f2b518ab9469ecac1e5fb1d4a93d11a950673e91b4527a1bd2afd123aba96a38092729c8089ed6cce7912b80a1c95aba8b840d6d4ea327e29eba8ba561e99)
(br 81
(k 8 12 0x29d3323a8086703689b4533a649c82fce53a1028396a9c95c263f571354a5098089da521ce5b7541895a0e6647c7307f4666b4f4ec26a6b8ca531d0a5948794ec9b1673c9ce6b01a5c5c2fe6aa489ad3d178e8994cc9ca92599581bcbf458f2990f256d2b3797f171355254b46840afd7a2728166c2603272ce21e5613241a02872deba4e53509d266aa62cad4e20421d2349e033513955cce54d6755d0e53cae12474958bf2dc40a9677190738c833a26560be464f273a1cd49d873a1cc62f0f)
(k 8 11 0x414b10f2950be5395b3ca0a4ac74958bf8e9061572b939390675590741cac8b94f1d9993927e8b9124a85958c75fa8b14f45d099393f49c2fcbe4ac5e3a14a379871741d067f17e4194e45d2a17f0917f1923284ac41cd2a89be833afca123284ac49ea6a5fa64be0f70921277233170abc652b849198b986673cc3c254aaa0d013f82dca79f850d6d4f93ce43688399cac9587929c952867f014588b8c31fe7ea10812267e45cf29524e465318b8a72dc9aa631739898879206724ae6b09256c333a761ecd)))))
(br 99
(br 83
(k 8 14 0x10533466a44838ea489cc48ccc459122133548907998850fa4292ab1107444ea8920e33a129139aac8c8af3063a1353eac43aa848ca128180857ca50948888a44aea8450a06721d49126d121129cbfc9c86d44c441f562489133507d3f484a72bd80a1e48a063e47c750899ac74409294266a912b2245030fad8811d423542589094892d465094091c1d5424448d488a140ce4889fe26d028995a8c1099b86b19e56a35e8958d681215824ac2354666c644690b2927e9b88121419cd68d95ce54219cc133512c3)
(k 8 13 0x424839cd434cc123430f234cac48cdc12745982691e62e4ad3784c051ea31078ba660fa5f0b794a54465294e4fb0104aabb379985ec062e8f518af2ac4de5e8b0719582ed0e021164e4f2bd9ba3c579564592980c1d86a109197a6e9584bd0c44cde3a2f4bb4ad0725c205115e94b370bb2ad2a2ec48aae922d6bd2ec8ea966e7d9985298c52a0e4b9cc40475245652266ea30ab176a53185da94e616c3c9829728a46529a591337519f45e95652844adca58e8fd2dc40af50516ecd26ea3808a55d94e2e3342060a66d4c3dccd55a6f330912f85297d4925e5655c56d2f1f80880a04c12025da245ea466ea38490112b2c90aab09bc0502bd1391d6564de3a2573922e116bd9bd2e02a104dcfa13c5315d9b91e86795d9371fb2f1824dcf34b80a95869b))
(br 94
(br 97
(k 7 10 0x13741a748128c0fe458fb354c90f46423e031740afc348e20bb4062e95a649591780a05469b0ff0cd578870ce7d5193127a7d87cd53221e99a5caf2028794b4dd0f8ba56a340a9c4dca74e833a750626dee4dc833dcb6a6e41ccc1e66e5fc3d1614e4dd073f08153882cac3ccdd073326a1193ccd66e5383ccd57f0f4b90f21f3721ea723294c0440c5c2af3743cbe8093553cad46a1)
(br 81
(br 83
(k 7 10 0x35a12491a41ae461844ae123496c608c2833eac448d1f4acd21f44593a698c86727652a110f8ca1226a8b24693d4e7223f3910111627a0e9699c648088f41c26f6811064050f40841cdd459a8309ec7d20c80a062e0fa41bfc810259aeae87c8e5699)
(br 95
(k 7 10 0x49d1f2933740c2419c94bdcfa202818498c4a43e8d727489373dc84c9d0210940933272dc948998ebde6a8b0a7c9cf73e840c9cb723a94bdd16103273dd335310f8ca523c84b8d7294887ba44274879e563259ee999a820c7b94a456e2129107d8cc3c8c893dac8f84c050317)
(k 8 11 0x95a651726e25448cdd018ba3c45937a9899cdc3e93357958608470e4f24ec6458c5bd3e97298ba0c22e91034d24f32b034c9d1684c051e257332a621f370ea9dd5e57090b79ba2c284b12f95e0af2eac66a2456f1741b14609ee49cf727295841a0491a4939aecdd1612760cdc8ed9c49d5d4ce6e7ba2c4de72919ef2b4c88b18b532a6bb26a49ea701262a2c7c21c3ea3e97ab9312eb399389acdc17e8a11e81a4c8def2b84909257190835087d48ca44a509488404833e975621ccf74ccd448adc233554194926e41c2499c665646447d37b591f0980a062e9b)))
(k 8 12 0x7bc8c246699f9ef3923a4b9ee16334a5c4a4baaf4188e8af10297809234339c5c27323106316473f458204699fc8c24d8d2e25e16e97190e6206464957a9c245ee08b4fe0248a572357a647b99a1ee55d5f239588f9cc6687f25d6323809372dc589029710258abd061cc26f2f5792e4adee5bc8c5796e8348c24245ee4b87bcaeda41d0625c4a5228b9b9075243992948d547bc744b85b25def2b58897983391cc3e8b162a5d4f331622ce9711e29cdc1628b94c1e6616329163352de2e0fab116e91848733dc7bbfc8385f7bc8d32bb)))
(br 139
(br 64
(k 8 13 0x18c25d625f983331cc579645f982275ee55cfd12b5897f33256f74b9194248ca13573f55e830af13ab72c6920fab184a4419ab72c4bf4b8669cd5f012325b95e26eb13044aa4447e122763211cf7608488db555ba0c8c8cd8496e4dd5f014d85550f9ac2426f4b43e9b192324489b2d3f443cd248adc3ea1ec15389d03ea7692276129106693b318484e976330f14a2e99b015fa8c4b88311a4ec655e3dca34d821f2f57947195090143ca12741b4cd80a8d7e20d0f21ebf0754b95726a9bd2e0287a8d4ec3)
(br 74
(k 7 11 0x9952b04458fe0b3354e88ed0d2eb11624cabc0b28b41adc3dd7e1ac971eebf10fa1abe6a5296eab1321ec6f29420e6a0cdb59bc32a9662996088c9d480a3a6f0b23c8aec04f74ccd44c922a55f850c6489232692024191d5093125d23295ba8c4192e0972eac4999a84b4f751cc4a1946975296e2c529156165624ccd4a48a323294d0d2e2649198a957ebb)
(k 8 15 0x2bcbb1224e942bf02cdb652a28bf2865a4b6ba17f2da4ac420d8220d625d883101349220af2c6d7094652941a8d8a334bb0b227692b1132608f758a8d362ec4dccc53d628313a5093224f4f489eea35f9bc26ca78e8c529e12252c329c24652c5368892446b176629e46090124452cd28362a8c4ce9ab1a4a944d8a1aed01058d24de9129ce62442260a5fb04244b2b14184766e9b08348afc48912a751adc334a3608830af1f506a35892f334f743ca361861cbcf70798092215e394a4a1bdd06a30ba3eac58a2ec6095e224915bcbc2ee86f71375db34959228090609960c049130e6ea308328826a2480a6e419f4c63dc8937895964a1aec1be8691286832eac53616e46a8ccd1190e4fa1f512b1538288722ca744063294a84418558e435ca5469105d975362ecfa2744197522b118628cc3a79437ba657f35)))
(k 7 9 0x12e9b22ca30494b8997ba1e10687a2c52a5e661274c91c2491f44932a70979994e49ca73dd329b51b043188b4194e24448c92a72653620c3dd329b1021bd32a751abc0f741e4687d751625c47cdd0799851bfc8ea5aaea9532bb)))))
(br 123
(br 97
(k 7 11 0x8b2bd2131c50d7a10145d0d8e10f91a669f31c49a022466b4f92343d0145af66b072424844eaf60ec50a39190127c4caee424cd8e4251123b330a32c8fa6283ac750150c8d7a17711129246a32960248d7717a19234cc265772113e5daf45d8bb88a66c783a6c21e9d83850c444ec1e6614262a8c628a13154345a76422054909b315473b117438b91d081202999ac5c242c5116715091d4dccd7abf)
(k 8 12 0x4ca4aa110184b145098b2145c25e7713307578b10dac1162954d9170b11c47957c243b906478771213ca0d5e8b62cac11692c144784ca55471d42417a975189720c6fa1c5c5b8b69b545a185756241d3343908a29828f0fa25aa2cd5214cc1d3e1243584998a43072dc8b92b839467d22e2632b2632183a652a445072226f22ca1a531707d5886f0a2a8eb67d48c244ad4640484cdd1e17d5d1ae0e22d2145e86995ec8d36bb))
(br 127
(br 97
(k 8 13 0x284474bb4d97e484a333487afd0317050d3541a2d421428b5f94e177211331d4daf423b4341d36c723a8799a63acc41d422964d917012ee2e041cdd0745a8435a9c4b901519769b5e841d16af59c8c66846a9c9b518a348425d075d91751a6d1606720e6687a2c2659a31466cd499a6d42972ec4c88c9e58aaf0810d28ca354e23c79628a725d36a35e93f43c1e5195093290a1eaf5988d224b30809e54a12ea360a6c225394689728c909e53648445b34a38ca858f2b)
(br 93
(k 8 14 0x83946951074ca2ebd01e6a27d51b1c4ba2e5b83c935a4d2c588f24cc860e2630747c5260e7d22e45d2183a652a2dd071623489aac633170b18ba0e995ec8c4866e4147ec860e12f2b2631722f1f23e98c1d2a11741cb229a748b12ac111141e92b122e83a657a2958f33149589321fa9d90845a6c45bf44d9fa4cc5d2abf1174e94a41d174a89d335121549fa6d6243c9b28e8bc65324648299a52a241fd460ab5747ac447946991213c87f5889ed152112afd4cc1e4622e83a7490a9411e2e63895cd4a8d260e9520a22e83a559a89111a7a0e293172923cc1d367eac49091741d3641d177ea6666b3)
(k 8 13 0x8b28caf099578a32bd364cca749cb745c743f9071b47f4853f459271175064e795193914666c64a1a729fa848b92741d16791464f6429957c043c93a2655e5189d28e7628cada4e20b5b4062f430b1adadd170f12708f6692b1741c66a9d3a20c484833b94f3f49c4fd06cd11b0f458a718a0f28d2f90e3154f0f1012d84ece4de17c80a4a8729e1f275192711aa724249e7259242669471924e2354e19a90c949093951a9e32a108314b0120e51a568243e2e7924a4aa1e49487a54b257d1911c90c8c1ed1b0f80a655e31453602a510f24a9b9c88b28e32a1232b127e12b2d4fc8b2c8cd41a24294be1549b316024183da349b4a9e58f2b)))
(br 93
(br 89
(k 7 11 0x9d0fe41a02a511a4d8579fc8d26e4614a7f20a8d0a69b99a549aa92524d252925247170fe8b4aa24242a54183f5065fca52a2541cc7d4a94a7f17e9ba48952743ca6e5612a7f13afd1013ca6e46b1242958a5cd49b12afd8b89b243450248ae732bd1a1b4794da564699)
(k 8 14 0xc745c11631cfa5d13252e2f434187d424994989d1e4264c13693a31cf33718e8361cac66a4231cbd4860a2447907d95a549f212bd31e2252c888b14854b371052f5628307318c8e4c506958bccc5293a8294958929252651e41647946d259a1e4b1079268da32a6642485351f4c32941b512c12c4669575146d958468fa36b366a90a653e112469413c9ac14b959ae821a479226bb4347c44cc499a52348f27d0f29985909e6b15e45cc642263458b86d95a652a18658ca44c533a4a52588fa619a50912a4c5094a59a588af90a657b232227e89d9a8732c47ea6a9d4582e8fab10e63186927a741fe7620c634d858a525d294e6958b895444a54842662efd07da485f0c64da54b23042f8e69d38cd53ebf))
(k 8 13 0x8b1fa14e8b90c9c28484b153e4ac3c4052b62893a8484b153e1629112295ca479256994aabc2124a9093ccd44cc861e213011123ca130f6684c84a9e5170f12a849421429b2daa0a2cf2255330157879044c9d4e18a675592a9d21e9089b127929a4ba5892a26d2766a2c284a54698a25450917424f3014db1c26d2a8484d88346d154248480d144594531e2e953c90f485712034503cc8d36954cabe56b30a12cc7e8fd90d550626cbf0a13053662af53e2acc116628556cd95897cd52118a20c892ccc545cac7e8a19a8a129d7a27566cd0a19a8a75eb061e045c3e6aa12cc45902243013cb142f70f5e845d0d35508a2a4287a356604045991a2e42879e58b2b5788911246cac80acc3ca025e91107999a7d010d6828f32b60a6c88a424bccd44888a43593c921334bd17b3b11a1ac795e899cd59b2b94a858ec3))))))
(br 98
(br 131
(br 97
(br 87
(k 8 12 0x21e7121f370ee43d7a0b30f3cd0159a34909664992145a945e90f4dd669d2563cd013c8f32ae87cd51740c2f60287c86321e65b2570f7ca04234818194543c80c851621d210590e51b294f84ae8a2d92b9ba1f3d10e9d7ca8440e8a2f50314f239081dd175b29dfa515211644993d48477458b323958459bc5b798bd157211024396c2ace2fd4f89f0d68506b9ea56485058da4c29e3606b9edee568727a2773d3f4d63f47913b9e97a5d2fa2e1ea922e90884bdc795e9092a64a2a5032b681c84fd02d8df63948f2bd3883cc0d211f490bf44852f94af60225681a4aa91f49092948606fd0b648c91cacde212750aa24a2c424f33b9b840cdf2942602bd3581fa6b91aa54e91)
(br 84
(k 8 13 0x1e4799749f26e8713c670ceb30ab2e90e3c97c359565994e798ab4f937494b317a7e9ad172726e4ae7a4ac2849e9f2442d956679092324c5ea452b82c6c9a9259792b27e7a0cf2b3ccf227c8b2ad25096a7c8badc8495838a4a5b3f53e22d2548cf4d70302fa1c6b9e85399e5626335485058d839a25562773d206fd081a22719eacc88a765b6062629d9c57a5f45c3c2450f5085ea4417e765ec3d1643d562f53524af34d9114b4f940cbd21e4de5a5ea8438aad3ef7)
(k 8 13 0x488dc5599c5093c870a12c9224fafc7c8b313e424f915637a2656bf45c9c2fcce2f5222f44496cab07d1c6527c90244afd3f1b17a2253ef70da2d9fa48a422acb33c8224b69f2adee49d2f4cd6304a6da5e91926b29abd54b73b05b9d91626b294264a9109192bcc11691484e20c64f9168992cad7f031032f526112bf4f84c542bd0910be38cc542bf458f91032857e8b24a9f5581cc8b44afc499e5662f4ab4ad4f0f)))
(br 121
(br 87
(k 8 12 0x1f525256a5c24a710e4a8872555250446c2446c0437a54f2b31053dcde494b329e967b07bcd41fd4593be52b37884a4a5b12a7b9093c8b73591a6c928c75387959894a33430166967f31d67271ef2b3790507ca6b0993a4af724a175674b2d87bd144a52a404f20e3097bcd42a4e22cc950f271248bd3f9230325284929424799a92d4252920279aeb1e464a5092135d232548871e4f784cd50308db694ef91f298a128caf61e8b)
(k 8 12 0x1ec8b84c0c7ca9c425223dd36bd084be4fe426062961eb311952849a961224e8b959097c88b1270981b045e85ec144a86f9292d2754e4b4bd45c9c1be624ee4af74d837c941ef2b96a068b5293329dfe24cf710e7b84396e76496069d1ee1374dbde56496072d0f74daf612a9126538a12c4bd45848aa4b184884aa43da9c4ecd2b37f8849ac7924a4965a9512d4aacc3caba29b27508b12bb37494959d9090f28ca1335069aca132b96a2d4ac7))
(br 89
(k 7 10 0xff4246727c9d839cd495afe130f159459fe848ce09d929114ed1684a961ea90957f8954d94a48d274ed098783ca9426c933cbfd0980b1c8793e236022552543c4ac06322370f4adf248c2549d92a1248d4e3f5170f5489512a4a68a28a4ac8e8248e130f12a282957e94145c9aabb0946c04f2af)
(br 129
(k 8 12 0x2523f5528b2764ee4a43c49cda63c05565b4954950109ac04f27b8914a9633b45a941e4a61bcd640480c5c3d94595c95561228797c879ac7cc944fa02194ab7e8929ac1e4d7234892987cec2532350887ca5013c8809e6f21ee58c9494c069a1dc91cacbd11a919081bcd64aca4f912a1569f2eaa480923489e4e34545abc3dcb14f8715142f8d6234e2915789d5f8af4bc2453abf498928468fb251c4d69f2da578c72a49d2be4b2b0fa26ac146c055709)
(k 8 13 0x2bcbd26257d76a691a2c9395e63a9d170e67b9274c51629d8f3302bd52a705ec9d52262a2c8d5e8b908a7639f28bd8c91a2e48d4e3de672b045c848cc5c91af55e45c5792260a9d8f011824ad520a191c04449523ccad8e22c49d3b87aa44ee1e48e02c7528f913e4ad525752b4058f238490f0959aa7c4a89595a126312b485168bd0c4a9524adf2930c780c2c27e4209563a432911692aa49ac261e12b1718f354860255d0f25222c9554cc4928794a88b495534508d8088d274e30995c8d5eab)))))
(br 128
(br 129
(k 8 11 0x17a8f08b7eafc1faa3598a35f858acc8cafe762fc519831923327929255149288b9adb44b94655851c5d7f4d12151916fda7a94a292143c7bd14ee0aba29f43ea0e9e22cab18e7ba0e4a2169283f4eeab8bd163e2542362e7959abc48925146458a359cd56212b458a353d1e7d14610628cfb2b5897e91ae879216a30c15590b5187757cac51acd1a146599f4858368a2a347885a8d7e915ec249085ec2479518a6a8a909567914d97a42af3b879598a10793f54a50a5c22e8d9ef4d5188d894c9d16a37e847ce437ca494a13355ea457ec3)
(br 121
(k 8 11 0x10ba2abc5189151424c832490b519f55f5d0a75288d848bf212c114a849872b5191f1863de1226c833ecad5e9f08d8f90a5283ea6c539093fd273ecad622ba7ea5428c93d2d05469fa7957acc08b4dc9d22236a77f91b4643dd365fa45860fb2b12f9aa46121fa951154dbdc1ef2b3b837c9cf74da4445a124ad4eb157af41a5275292f0f68cc9d0b24eb308b1ed4e59915465065ecad5e2332b7f92b2c415f2b58d7448af612c7)
(br 133
(k 8 13 0x9b294c30b749d364ac51d3d4e50c246914dd3dfaaf08b28c28d4eafa28ff14e2ae9b20c53a8cfaafae853abdfa9514a284fd2628da4e2c612974d81bc81a29fa9b024ce5022550546921097a0537397ea0d5e294a111a528fd40abd8626cc309b5b94d4d54b3b13661a845389b8defd20a5ba6a8d4dabc98982488695293106f3ed7429e9efd57a5547170ae9b61210b273fc236bb093c89528cfd0694668a829454150930c4dd74f28d57acc3f55e09557acc93840ce6629b8b847ce61feb15989a89ccaebaaf519f426d5efd5381dc438fa57cad635d84b1c5f82468b639a4539353f43f672691232945c9d3629dfe26a9128c9592b9f9319b8912dc41a8e9e8b1624889b2c54659c5c7f9312cd02a75782a946a1045a6cbf5187757a458628c53d4685047cad461b43e8daa309731cc72f4d8a35fa4612bd)
(k 7 11 0x45c84a79274c4691f693170d222f394564ebd17abf13b18263a6ca513b426460ee1de132346abe56ab0a14d97e284912fd7ac315d4954d9589b122bf29d7a08595c251b2128c9362fe364265679136958bd8c84d9054863642451c8e568d3cabc1f4f214642ac4aea9a7995b1d6607946abcb3142579462625fc6d2b48af586ff))))
(br 143
(br 121
(k 8 11 0x14a7fafc87acc93a1ea709327d4a4d8f953b042cc9b3782166f39c9d0f53aa42f4b3465fe254b3528a53fc438ffab8b32f4a91f30593a6cde2cc48983310ceff17a2f5361bc7fd0444c9567273e8a90a995854cd45e9526f4dc9c2332b46d7a5991b4ad52ff53a8c4186f20cf60929512b274d8a33fc2f4f2549f3052c23e67b0fa08f90f67727a54acc3e64e9b928a32164e9faa912a8289554acca2946878a97eaf40c6a151a1e26c85cc4837ebe54eaf)
(br 129
(k 8 12 0x42d3349546910f65589f2448ca0c46506b38b848e7294952ab49e4aaf24a1255fa443e5193e97f2b5196628c611f419d463e8894885d579ed0b063c64fb2b41bfc4ae5e27c549dd2b82838a7c9296e915f83e505276932b2562f6730b112296564f846cdb2548afd4627c0be792c6724f9dcbf15e4144eafce32b558a30e2448bf0a544a8c51ac672671629f598599565155e790b66092e48afc1b6ba1146d9697ab111751d3a1fe7b18f2b598b725c1fe672dc52a5cda5ed1616a313a4b8b1638aa9cc7d518c7579255255548c150709)
(k 8 15 0xbd3e45e890afd2a910bf4a8a93e54f53cac21c9529c83246af212968894253341b1e56b30ce4b82457a7ca6ca29fab35792712795af415e83438ceb351823658952752452e1f2832452b578752458e9b18e25687a54a957acc31d224ac4ad5263a464e3e50553c94d744a98e2558248cc55e18e9118e93cadfea3538832c69128cc71394198e51a944d9315152b1fa90a0a948fd7cd8c5169614e37a6a5ba6ec7394186f0fa254de9b2322dd7a835180f345a59473959abe2e2f457d141cd7a910892a4ea1639196f0548b1c878af43d5226c8920a8d63aac448a70a795cb5524c49c891d26572d06345e7295a1f455e92b244224a93a9229b0ea3e91a23522a763a8c578bf4ac44a724ad45aba0d466385495d2f5474587ace130b)))
(br 121
(br 132
(k 8 12 0xaf2cca91262cd5ec70a3a8cb15997f0316654854a4c54abe6a10659a8cbf81a749a8a5abc9b93726e53caeae4dca728f4993a8d664dc53a6f3505b5783794e6d51cad520b13b907470a32c68eb32fe060a9224da2cca746a8d2f0479164d3c88b1fe8336ac58f2d08329d374549bcb430e6f3551828e5681cb43b9069b94f354e88f26c479373707551a9d5214663a3c9b0c718e578a745d1e5631e6f4508ba381d5468f7fcb562bd)
(k 8 12 0x14f1b4cc29d7a9587d22d2529df32724e14f2d63a1e7e859b1c9592559c9e06a51360a5a4906792556620c4192ab32ae93a6cfa4bd2740d0f9292718ea2c2cfd26a2f4f94d68a93c3d4eaf0bd518a38184aacd8e40c59a8c59abca913d4b4af59b1e4a0e6a917a59a56af14b46d7a5992d2cca90fa53cd2bd95a8ca592d95b1d4eff0a710f5fa85f210f40afc795e8bf818f917f0317e2766e5393726ebf3caf54620c3cacca75788b25e2572725a5ecdd469b2cc43a9d52c3))
(br 129
(k 8 14 0x4e62e83106ff0a349d1e418a924a3ea8dfe424a7a134925493c9492a12770a325e9e7fa0d4a42490c9425b4790a2c7f8a2a434731e9e28cc784a0d5e1dc4e8af2a4ef2129292a8d872b117146af3fcc3878af4f845ecea78bea52129d4ac5791258a7e922a452c84528a554a8c27d2d52ac64a12795cb4fd043cf3175e92595abc87bfd2a16e792c42c62ea328e638a50f347518bd58c241e52a0fa79257095181e546a51f53aff0d645d2a13a52c5d093cabd06b32669284f9069d25ca38b89f2b692c3d2b938bd45e1208141a74970979d90944925878a512e7d95a8dfe116a114d3ea245284d49542972b6878ada053e49caba4f491032595a7586bf)
(br 133
(br 135
(k 7 11 0x1662cd074d8bcec2f48d2745ea54a3598a307d235474553abc26f6551bfc5995e1373ca8c2aea70f28351d157b0912e22cbd519662845ea5c988a1458af409665ea7506146bd15e19d3a8109d40aa54ec3)
(k 8 13 0x13312e5198f17117969179da944869e514a2a434f8babc51bfc2bd670908bc85165482fd03173e4a914550952bd4b8a1c855e51b0c14258a5ca35e89728e2e6391729c4cd2e51a0d4a2f4c720c418f2b3051d3d3741851a0d671711751851c5e8aa75793729c20d4a25c53abd031708d2755eb3117518a72bc2fcce9d4094f15f453caf5864b45195eb331c4e9460f33558af6133914e529fe8498617a96a6c4397b0926ec3998426469b17a831094dccc4b4bd90896a84bd99b0d2e444bd18630e6e7fcb48b94e2cc9aa46bd848a92f58757518acd14618c353c84a322e2cc9189535a8d4e14f2128d862f6135757859946ff14a57c5d3314e28e5a5ec258f2b))
(k 7 11 0x12b4a9165e93ebf21e1525ed3e56a72ac15f2515251a9e1e242af29a96b1c4a8349664a5388943d06a395acc529420ea29c832a8f2a15e84bcac9f17e53c3d3a2cd2b25653a84959e55e13729d42bd27d4643c4b64251cad52c3)))))))
(br 128
(br 89
(br 129
(br 102
(k 8 12 0x49d0791cf52522e9ea4a6912324f3b92c2449d29aa891c1c24e5fbf65217efd2de3b410bf9494755e33174a9e45190b0d2b75283ca3d2522cb2246939fc3fa8c938797ea7cfab124e49e7a48c9eb0c8bd24d242d23474f241c92a7a494ee8b88b50e0e8d07d30e7b2728a535454fe5622c875f8b530e7b0b9494547494a472508d5788e974ab98e87a4cf22470745b0c918af4692345c5e32a10b5c2e4e504959192324e5bc5e4a24e8b1b48b916958e82d4c383a4f23a489fa47250a3a84b2c31475ae4e5c49552677178c83f91b472dc7ea165bd743f91b469fa14a8b5bd24499b424f171455ba2e8e95948a324e9f2961289)
(br 87
(k 8 13 0xa50fa5297a871170b23ec9c95c257a4643f64e595aa8c5ea54a29074ae9a25683adb455351a1f48ba563a505fa791238e8b51564e45d234693f287470c32466bb3c9e7a11b47216c7085d667a8e8b537a1f27958908b2fd0b28d1f449d1a2d4958ecac2547a2a8a327a8e9c56abd8c85ac747d07d9ebf4516428d3b84f4aa7d16abd26a3c959516424aa34939239dbf60e9924e928555a98642d5926a938c749e172b14621ca3a6c644ac1c8791b48ca2c668e2563dca435c8e0e43c83c8e4f3d3e861d1d272470713b4d64a516ba61a1c95a54a392593a2ea3469214f49f98ea392593cac8b8b24ac663aa1)
(k 8 14 0x14751ac40baa392a841b5121558e51a640da5e9c5321273f46d12b51073f91741d1a4ad071625fc5e9a22f077e829658a2cb39e6325fc5d4622444a348ba3283bf56a28c1e48951a3428cbf8b899292895a9072fe82fd9382fcb59f8bf93c94254bf4c8953c9352551341095448b10daa32563213244ad57f178ea945885b1fc8d528a507d4c94ab163842d334b17abf5a85eadc4d6ee2242f6cf1914abf9dc5c448239b45896a5e9f6321678ccec87468bd5bd1c4ed478e91a4d57b2751c2493a2e22e0e1640ee839c516a111627a66422ce83a6445a850e1199dc1c4087f3f54b17038a2d3222d43275f8a510e20e959f4f29908cc744668e11e4f3d41c49d0b9ea3b2b3ca858ec3)))
(br 121
(br 87
(k 8 14 0xb508c9f56a870319f65647d470a72c8fb275e884caca4c649391f49d474ee3255d470c727959656aa31075a87d12b5a96672349274ad2584b34839064664a3788d3f54e950fd31e82334a4a6a7d0fac3529e41a4989bd1a1ec6f11a7726826ad45aa2c8d38846cd446c840ef4b9a93d3f51d909347d3c89aa42959bc5a8b58e8fa46d2d0e0fb1908e1f43d8d2379651b2b2569b51831d07aea3a49d1f7e9e42f48e469362cf271371f7e9bd2a991fe838a32564e6196a9283fd2c528d3210fe484d3052ba95092abb2b34a8d1a0fe639195aa1c4d58605b48eaf3bae9e43f98e9505b4d6324d8ff49e56a33e82d6568ca1c1656aa31867924aaea563a49d0b236859dc9b05ad0e430720e4e5295a94b49d8692cad9aa1)
(br 99
(k 6 9 0x79618cd84a943f5274754a7f99a851fe43826a1d6a12a99212795299a9324e8e88b2932b7f895a1c85a4e49d1d959e48c9378581a4bb3d93a2d8641d2b08b61a4b271275a88b61c2d9aa1)
(k 8 15 0x10ea110e05d95a8ea1618bf5288923a7fa84ff1b0102379ac8c9764ea1618a15289923a8ca850e8b2ae4ac95ad64e24c89255fa14c8926c9f8f33742492a13073f80b349225fb370fe42cfdb38ff1425ea6e6f3f14a4a884a16924997a0d321273251492c94944ad5432745b3485885b345ec266e47c42633470bd8494a42cfd668fd142cd2f49297537378d85aa944ca6c8db3426d3b3ca36ff10a4652b26d7b09ab88b1e5092245087d5ec641329b109a4a250a1f51d335424257b3711b8c8a09e5371f0a1a8a36458f222446a64b637a6e47c66af6822a2a19291d1a4428fa1f63234af6132b93a8c294ee42d0e4edfe2d4cd1dc26d3223a7ea64b55fa1e3e4252109b669fa1fe9934c7c5299a2ae909fa99112b543a4c66a12529dc8e9197f88b2d59a2047d84af66e22c4d676a508b91a76ff33448e925ec260ebb)))
(br 133
(br 87
(br 76
(k 7 12 0x9a9f41e66e9b21e48eaf2b1199f8b9d5d070fb199a90f4e4b59588ccd4aea3a3ecad463f447e0e0de8d476575d4ad6463a3a5151d8b907ae819ca2987573c9dc8e917ada6f1928b079ad2c9191d49c358f2c39a88ca8b430de952ba799f82ec9d9e61e9faaf5d2af6b95cf47e97a1c4349651a4ad3d45c83a7ac30ee8ba3a0bf6b9ea0f452683feba8d2f4fd4752b21)
(k 8 13 0x45d4645d9a232a3418a5906a384af4336563360e2363233612a50d6438cd5285912b524b33d0fb1951ad41469a9f495529e4a6851cac9b41eba26a7926d1916b07a588128b5d8289aabb59107aea5455d07a2883b0e9a26d2b41ebb2115d95a32a3095b0c924ad0734c151a2773741c06ba2c1ef650d3f41c1565345aea9c13f8ca04fab50aa1f56a3cb0e7a5744748cb58e863c649ea32b514b48e0e4656a41d872117bb585921ca528a815a8c755d872b09ca048fa6f593b93608b9c8f28148e560f3594a60f5d16a26f2b1dc6f0cea59cc5d9aa1))
(br 102
(k 7 11 0x2247907994a73172d509136212815283cc5d09428a50b78ba54d33b0898ba1228d09155514a2d7512a758853946895a837a9d2b1f061a6c951370940af445cb59f88bc3d2110eb58d93f24f173f894c5c2193930cf21874b33d44a189bb58ceabcfd8e103172331b5191716a45d0790c6c48517949174ae73271173f93b5acfc91a529394e49d237f90745d27b9b1d16a1)
(k 8 13 0x22d0ea70852fd12a50a530cd604d4e28b5eb0d7e19c8b214459349a8717faf50e9911b618873f88c93246e3a8729419c6f8db0d16a10aea373755c50a3e5ec9c1f54245957257273c88ea845faf637174d91f2d41033b534aba371d3483ca6cbf4ac8942c5d4a2641a57a5ae4e8b2aeae9e51b7f820cdab12944090f2bb5736826d5d1a294b5137ab9b63b1f1579a957a684dd2395d5e3a850abcad322334b1360ce7d8cd5c26d7f4d40af612a316a3f51d4c91d8488e94d47676a51178e890bfe769913b525625254b09349091124c4588f33b8b91b84a94ee47411a5aa1d32ff08151963095eaec8496a30d09528224798ba9426cf2992d50a4249aaba7e9238ea6449d4a4daac22426a650eb58f822ca33ea6d2729a9ebfc10e5d292aba967d3c83c90e7d14341e7a5d45b0c254439373fabc7542c7)))
(br 127
(br 141
(k 8 12 0x992844caf4950b6878f230d424ccf4348f250c141651a154bd8cc844295e508a11be925757a8f9172dd7e43c9b1426395a8c28cb22fe12508468b3050a32ccf5121c48d28cbf4c8a32fcbd0b290a7f3d8cad4518f258912146630d28d16a92c654218c1a4491e67a8d2dd2a0e28b24c38a3490a92236723c9258ca843ca547a0852928d12546c655e4e42a8bb192d516a1232235195791695272a4a321134329b194684aafd6ea32cb34264bd4da322469b4acbf8b85acec26d7f5708ba4d7e0ebb)
(br 149
(k 8 15 0x1e4234da46642334bd5a80b2a19088d36cdc29e0e4796c50afc5ead64e21cbd87a2c528f22f4c6254bd2645ea928b2825262e7923a5ec264ea314a1b53241d174251a4d9074994522f358f84a93687c5d09136b1107b7a7e87a657abb2c65185b9f8c345cf22c65514636a3a66c2425499388994d9e63e29aa502e9c51645cf2a1091a2ca5254e2cda4b1c5089531d2143d32574c3424f219a51af4951e4466d6a111d4a8254f2936691ef6119a6a8ccd2f44286351a54575174a9e43e97a43d2121ea346a6418c9b3e89528d1a45d3b47d9aa19c8c70f30f1430548441d1a2351950b348789b63a5418d4e63a8e46334a30cd8ca8409a1e9c50e51a656aaf)
(k 8 15 0x21e2329527aa113d90a655e3344c9261c52a2548ba8499358a528490a64b6af1198b909359093f85ec256ea39d85b1e43ea8455d0790a641e532214af27a7950b1c638a10f2995781f44d4c9625ed5e12a34d8a117505242a4a3a4867a0894f50a5ea3cb79fb34464b5cf49d9425ecdd4393a8c4d82353d93d9c1e4af37232a7b589ec3e864f51926d460799ac9e0eaf0f24a99a0bb3d2869ea0ecdb2851a0e7d294b12865ba0ecda4b1d162324da3ca30d29a9574d9578cc5c466ce4649b8fb1c22c9990c1d7723)))
(br 145
(k 8 13 0x33a36c34245ea0a7e8a4b0e7b2713203cd2e6aa69fb3b528bd26a5eac612bb0a11e5363f4a0a6e4e0f2990f2a161a12c72128c9fa5a94a4a4692771949d4261c69465322944c52746a84469fa1348d3f6624f64e99908234d293a860a1867d1594247d9aa42991faa53c93d24a9eaba8d2f42c95d349333149c3c932fd4aabc43c5b9371b2be524ed278c89dc64448f3297e830d435949c44cc48d94393ca60a2bc63a84bd24e24f2957a9c40ad449d0f0deaf156c75088b2045095e695eb0e7a4a519928af31d2b5244d902bd49612cd)
(k 8 12 0xbf17f0f3340f3359e99aaf0ce849091e4676690f24eb54588ba129da9424b3b52b34458cd3ca129b5d893a94a48828ba8b0fa7950b0c93b345299a19a8b1e5429b6384699aa12649512a668a182dec66ae22841e4fa99a29291e4994aa7c08d38d1652b557cac52a126189097ec32956a255491fa98c855e186234c3ab8897e83794a895ad248796b2b4859a2bcc302868b50d664216b430ab46d1e52cd829090fd528bf61ad45e96a7e92a90a0aaf242a182d8df574d96e7eb362f1b))))))
(br 95
(br 129
(br 102
(k 7 12 0x934a9131906b22d2244bf49e89396e594889310b489bc27e6f22d22b74aaac11691224818b881484489124f5030b9382065e9d964a0c7d6ea30871e4913288724ce2448ab4ac92c6d2a4093b1125520495b0d1e12794a2f49484848933c9b493a168135a949293d495172b31d22e22d87299387919cab102a32b24485d1be528b8589320e8ba2c0b35743cf241d1745b0e32a1)
(br 97
(k 7 12 0x1b63a7ea945e90b798879225d2f66aa111d3293514f49cd610265226ab0b36845995fa3f493a128f52847a7a694241fc8135a64915e91d0c622e165d23285af542a3212489321b51223a890e240a7c49849a6b1d20e3bbf516992c8a524e7e94a9122485a7a1b63a123355e89aa2dfa993584d57b090fd938992062e2660e8b478859548592245cf7181464aa48a2e6abd059939199ac7542b5)
(k 8 16 0x5b94f50a2c2549f4caec22d422f46d1bc45cd432a4d321b512b5050a2d6a3693d26a50a2ca35e8b528cab1675a8adc2d1e4d49328cd68b7e89913f47c5dd3d0b147274c92745893a2d6b5916a49d1f7ea4c22cca22eb3350de5a916b78ea444c919928bb2165b91ea38b8369adfa26a4a91936c94518972769a9ad771709aa4e6b3692a990893b89936ad63aa50a32c4528ab295820d6910caa551d34da26a25cdab11354fa644486d2ab3543ad436a161628f9a96e9111255c8f9a83887195a1655a3c28cca2ace26b36a963a2644d532b508fa6a8c51a457b09)))
(br 121
(k 7 10 0x8cbfc4d5197fcf442d4690851a666b1d14efd334284cd7b9762126d4763246dfa23ea306d8493b2129b8ebdc49a761331d8faee6a9f18666830e6ab57b8b52644c48ca8636c309b094b8a125e8f91995a1667216245fa142c31fe98a9c9ba65371b23af71154d52b4090b48c2546bd)
(br 133
(k 8 12 0x2ec47d4aa316a50b0c2858642546cd1625a9466189b334c316e06b166aa5bb362ea39d81031766a8c13240ad642c350a2c459760ee294998faed064ec66a847e99b1f066a9e3f2b11f8e93b47d9b1751a544b83fc93a1e25e6513517354cad44d50e48921244a590f9aad5164bd0f46d2ea16189b30ccd11645c98a2d361a5316191722d9a45c9388f61cd612811099a8308b27f16b4bcca84a058626dfe991320d7178d895458854a48f84a4546bd)
(k 8 13 0x1473b0cd132957fc7c26e0e255fe930912559a1367ec5d765e8669ff212f52622e5eadc099b9ceca18b88ba3aa15ea6c285164a93155491116a12727ba657a2049523f210d28fa624888150af56eff51c6c9585a8a3294b59089aad4a58bbde761fecd19a7ba7c26af78e87fa2c2c9368166c5d4224e8b07f519021c49b4896b4d48ba6d42f7018e4e8ca8dfe2649113533916a187cac335360b29b489323fe6223a9ca52a4a2f5b4ac0e28b7fc643fd2e518751c4694a5229b50c6d7ac3))))
(br 121
(br 99
(k 7 10 0x2327e884a3b2f48ef62bc8ea848ca12bd93a2c30d1d0719ad3e5e474c39b8af242ff1ff1983890abc1f55e5e9428b0aa53d828c9ae4f4b23a9097a4742c4a350858d355e7d2f632052c6509359f457af4e32b040af58630e0e29651b0e6e2f4579424e57b6b1355ec264f0b)
(k 8 12 0x142b50b51f46d3f64e8d946c12bc142b54592e26d4628c489463d2d44da8a4890b5196a7d2355f2b0ff8d946618127489652650a2d6a0b2b52c49512745a3efd57c848d90b1fa9b2628fc6d82162204b184ad51626b0b1872b212589829b07d4d89b8f89b30e571b4b91b4ac1f58249cd22569bd2d1b8c98c234c618cca2164d66e7d8c855cc67d95c248da1646e6e26431a048f2328da128d95b0c3e9551ff1f4c4b1256998d87d848951168fa569b9f5829b5184dac422d62b524e18e4685a3ea324e237314752a5890b97bf442dfa48d1f42d47352621166913699a19594c63f2112a2d5620d31f1f43493260cc546090d2d2340a8c909469512a3e902b131cad5ebd))
(br 133
(br 94
(k 8 13 0x10263040a5e9e2dc812629ac7ea6474cd3fe867319a3fd2e3fc8157a1e8312a5894f9392915e639826918e9998863a663a26aa6ac6124a4b12859b2329e958a7a56691294e4d31f2469a9f5361824cd3d2b13260a6e622bd192dc4cc8e3a47cb1cad19257292dd9a46c6927a164609f536a7a573914d95a6431e9650e37197f8918ff2dd23a7d344096723cca11f4f2af2b3ecd612a30c725c43a8d4210eaf31c3046d3ea8d3225cc72f684a8d02c3)
(k 8 12 0xe641a4666abcab08d3f55ec32126188c9375518c8d3f55ea316a1f562608c12c490b354208348cfab133466c84a7a86408329434f90a56a357a2c22d365b99a25ca1608fd334669fa909cc669fa90c8d5e28466b043362e33656af51a544754a7f95e668c649cff2bccd918414fa2563a254af7e99b1f39825646af29442a7a8292ac13353619a8491d3f44d9f5831f1223e99aa123252d360ca8c9ac4c9029b9b866dac1f6524a647579584cd8431a3a91a1abd46264c114648abc359461aca1a56a33e88966a8586c7))
(k 8 13 0x212b512ac10c18792e5192a45b34af0af425273ea3a2bdfa1fab107193a32a166b1cbd3fc15e58942cd90a2e5e9461431914250d5e60c5c4758223f215ba544f41a499a9cc44dcaed64c53d07d1653739466aa2549ca628f8b7d26864154d95a0495a84c69faf5ff1b11b236c14f8af2845299a33692578359467d335432b6389b18e4b95e51cac408a34c9431b5e8a333495b1c28cd64d866a5caf31c4d8909a5094651aa39584d91aa38daf5fec3)))))
(br 95
(br 140
(br 129
(br 97
(k 8 13 0x2cc9f2fa745291b22c5f5a88b43c5b19c8ba8d3a8113a4b917518a31664fa764a99146528339495993ea566828e36459f4cd4756a524479492c8ec3fe3a41de616d3f5b1161499399d472b07f266aba1e6792acd3a890fa958990cea5668ada7c87cac8ea568790f2771d4ae4e8b93b3cc9dc3e0eb34e83f92b45a644790745a748ea5679a5c4b8b656d2b41d169f5a9c41d494cad2e5a99a24f2b4e86322cf316a4991d45d463cd2e19d1d45d6c9a21c43a74b520e8b22ea32f827d1d2432b3cd0f2aa5c22e8b4b4c6a323645ad445845d6d2b3192b12ef32570f40a764a4ad0f22c2da1e9d1e64fa5c27cf34b92b4750f45ad4e2a1)
(br 102
(k 7 11 0x7720c7526455976790bb22d3221e5dccd3a711662ce76858a79ff1d27d1626b3b14b4f3fd768913a2ed322745d916993883fd169927c59a947ca6a934489f2b64ae4ab313eab2665aa5645d254fa2d42551fe3e5119392749492a553e3fd251fe9dd3cb510f075dc6c5454a22e20d7aa30a39aa7c5596a714c893a2c9a926a31179aa7ca54495749c4596a22e2e4d64b1d43c4a64e8ba7d426b)
(br 127
(k 8 13 0x8496c928e624b3b2d84ace25b4795745d06b30812d85b95a3616e129316e84b0455c8f4e82da75060b72dcec40cac2deb692c6d26b51625a81e655276b6a1256adc248f83ba7b255082dd6c833ead5269714212ab10cea14b80c717a1ad65bc3c12f438ba9efd4e8970b2b707e8d96e6927a4392e4e9c414d1b34a844391b509261d47120d2e7d5aa2c3e86b22d1b7e86b4ac27612509173ed2495c9495a54c616aa12361169d106b53494a895ba8c4c8674ac33cec24a5546e9e264b58fd5d0e16b1f0b58f9a45a94a7125427b1ba7a3e46d1fab9f52e2c4968e2992745193b47a544ed064ba948fa769a9f62ebb)
(k 8 14 0x16b2b16abd09722d424e89d2869e2849a96e891c56b6d26a36a965d86d4d657251165d97a22e56950c19286d12e792d4c19a845d06b311e22f55599c43f90745ce27d16623cb3388fb254e8b54947d20ef30aa9c47d4193e4d57717a68994945dc1c4f97717968b3166359570f146274b559a7c96cae4e2844e8aa8905a9c53a2ec5ba74b513b1744cd4589821e52e53d172d4e26d0f2609760fabb4ba563aa52762ee2e296161e66da691721679d3420ce64787359cd53a1b5352dc35a963a2d479a3aa513b419335d859cede695a3a25c8126b1d3cce69d3887129a9aa0c9aaec1624e90e4bce4bd419355d93595c2c274bd9dbcc4c9354e84d5471749cd62b73514a499b4bd4bc74fb09))))
(br 121
(k 8 12 0xfd2747ea948d88da6d464b496c95764ebfc25ca37fcac9a8bb4d84ce6b071422d67690c3d4a1dc4ba858628c4554a5a8934e8609746d0b69d4484ea4cfb3584a7c848ce1270930e1e28428586849ff1b5a8a51f4849fe692854620e9b21e16a92cee0ea51354c91b27444cb64a24d6aff0fa0e2934e87da4c2576b313a07d51a840fb1b50ad459a5a46c31c3d429d61be446d3605b418ff0f6180ce99285870f1871b5a899102a709b4c96a4ad1b53bfca88a78ac2443d024dca73eb0d4614e5abfcb3951456570910f4085aa06363c853c6d0f50b0d2ebd)
(br 133
(br 97
(k 7 10 0x1472d2949692d445161431f6230f7c833ccc7f26e88c3d669d14a2747d4095929477a489d3e622b5099cad1d459213e52e3e5460a75189d4bbe4b32da09d7ca1c979ba2e1ea112e204795196a27e8d88b87ad499a568e8a787a74e214b33a2c1d63699a5c8ba561d63aa3033a750e4b819d6a7145c3d42bd)
(k 8 12 0x26499a85160b799a2d2acd1314768629cb7418bd1d4348b65ea0d2e8d8971114ba545b8832565a889428b23a668b12852ebd99a6c1029b0773ea5aa58b8ff1174e9325ab35f22874f08fb351d4b54b1714a88ccd2abb04ad0f34a9dfe6687d25acd2844ec5dcb54a4242ed2b96ccd36818b89d16a5089729cfaff03acb51f44b35f22569d26647e2f1d22e45d2b96a3aa514e5bbfc3fd179692b88853cad178fb352a22a811325a94e4a8a718cfaff22e3ea124c91d50a6c7f85d1fc339f542cd5ea8c84a364242f62e5b8cf1d998ff10234a3e5ec261e21eff10e991fea121ea55a8419fc2f52a4746750a2c4e92a45c4dd0eb550c3d9a4750f0a53351250adc47483998a12f61f175188ba921b49d3366e11e9d389374ed11524fa26f4f14a8e99b3345d2a6919a1c48d8ce89529dd76b3))
(k 8 14 0x3e427d0f52a125a8a166acc2d516033d1d3a17a99285555a8b519aa10e2bd4fa2e6617a2f53a2856a1fa9d2d5f29f8d8b33e4bd22c27cbd3e6761429f8d9111359ea84508e2bd45ad42f5162f498be63612641916710b327c5ea2ce33508b2688e166732da5ea2ce2f99da761ec3052b356612d8b87d13a96c5c8d826c93a49c53a96ace76a504d94b2d8bc2412b175284fc7e6a25622cd99aec2c859518a3878931f24aa8cb35d84e8a12f52e5a85087d5ed45472717b0f6184da547c92a9305b936f912a3eaf6a6136a72dd162f656a305943d4225645a7444ad4147479584ba2e1ea17c8a70ea4ac9a25ca353a845a89aad516715eb0c2568e5189d2d52521cb78784b5324a85ad4d2687127075dace36ff))))
(br 80
(k 8 13 0x10f5aacc495eef329292c0c21eb5599e61668b1eef34dcc417b33859661562d47cc95169181c9c16ab324516ff1661293e67b274f84a4e2b33e61e7b892c9e060949c6ba7d4b4928be2684d4fb2938cf51614993a166724e859264dbdc4f4516aa98ca4e212938a449fa4a2d7a2f4b30b655c3c5ebdc488c643d5556d49ac895d24245f32593c0c1c56a56438cc4b21a52524217459a4a527c9c52224a63049cd6525353d7c9c61e8b4eb0c2449f99824f3395a2c9f559271fc9399c9f16a4d64b0f5989f038c2d2224b354f8564e2918d8bd4849f26e92911a4cae4e8b11624b354fbdc4852b938a72cc9f9ac3d8621e7f13e27e6ac31224ad2a24b274faac9292728a99a4a5acd656445274d5228b8181ee6b0f24af724a61c0de6cd)
(br 74
(k 8 13 0x4ce165985b87355a4607271365992b10691859e7310b345bfc206935289f3cd36c107da484c913350912763e59a6e4a24a8ba669d1faa50f93f9fa1fc99a753693988b31664ea4c2966663034d756608f21446670b11b59921799211163ed249999a6c0d24cc8434c5e66126b38dbf5febb0f340d321a459af44451703ae88d8b742e5a4ae2359998b31213f5671b0b794a23033cca7095aae0620c9f599e626b115dccc27e063f53513599c447e9a445963318ff035dc5e9225333177171e6bd98826d3599aec448b734acc9abcc9a84caacb393855a450f5bc0e4acd)
(br 68
(k 8 12 0x2d5868b2222743fa9498a6d02bb088c9c4591b2dcd442b35861ef35798f314a935da7c46d4e5587ba3687b0cf34e8f35a84ec24ff33576f91fe49d0f6192746c9a9f30f9892b46c95c3cf392833b0c3f9b47d3f430cff1fcd29d1faa55a8878f33fa744ad359291ba4a959a274992d4cd1262929d34cc41fe6a0da691fc95d1537255dacc2229d459325a8996689d2d5276190914acd0914e859a754a2949f2cd9a16a668bb2443faad3b5513a668feb384cd48499ab702acb147a2d223353e274cd59c9e4b03)
(k 8 15 0x2649b5d8d249a0426549619e61099aaed269f09ddfc834dc7e8ff494e96a2ed32b30b31a4934e96af913e5aaf4619e65d84c96248c260630cb3091849327cc0e4e163032ccfe0b126576b30f34ebe53617661a2c798c3888c126a13b3584aed269f0bb30cf34ebe45d93213f092656a444932ac7f1e65d9a53ab3094c256a30d274c847be4489663e64ec327626b5524eb34f9e65d8c3959112dd3548c253a212b3156c125284aec1b51e59a4e4ac4fa46129d5285da740bb998fe814ec24938ab2ec5aa2e6a9966c0ce325)))))
(br 74
(br 102
(k 8 14 0x4594f3d494116f39e93a2472b2ecf334d25294643ce9e2ee2e1fc8d9cc2565dd265a9ea748b99be442e42988a722e7a9288b274799fc4e9a6922754727d0f8c88799cc72362365631e16af22c8587b42c8b2c9fe52a1095c46920c71fe474994a320bb88ab249df33d17b2913ea387f31d77190c75d92d4a5e68ba7843d2b889028dcf4f911b7c9239689f4ac3faee23492565d86f286ab2917a4fa1e2f5762ee361fc9d20661a3c666611b4ac26c7f91aee53490d6a39230ff475dc662e7914e2ee2e2ecc792916177191165dc942ee6622c6763cb4d245ca721eb727c879e66f4283f9fa8b0bb8cc5c8b927464b79da6a94c960689)
(br 87
(k 8 13 0xbd1f24ca3254cb4fd11a4b47988d2f577458c9534714f799770b24a17719a28a11e485be45d9e7190f34d91a99969214c5195ed94465052369597725468831329f2ec81a16566565dd143c9524f9767f31e5a7ed443c92541545468631fc9b42ca2a0a15345a492b257672a6628dae842d4254d24acc665a28a8c9e57a17687c6454cc5fb2907d4b5054843ebf69245e321bc878fea12a6621fca12a64a9d0878f943e566f4e895d6423635c9d3e3f646091d14febda79f44a559ae86fa7a2cf213b4ae8b25246a70564f995dac41ca51a8b5088b246a7262a29bc6724a48d4e1cc959741bcb32345c3c24c5d0bb4b2770f11b2345aed524ac458cef304727e5737095a16c7799bc26de6243455d826d0baccb5212534595c8c2a71b4ae52234bb22de60e68d2a4fd91c3d333d)
(k 8 12 0x79a2c6708b29eb212679284fa43cd29d13d95a1e79b1cbb0f393a36878f343d52638991a44ea4c4caf5773111a49531ae849ccf2b27c81bce5a2070f7e896cc45587e99e764453b45c3c2351621645a4b274ee5af3638949f494d752d3f45151a4cc23a6434c5e5a24dfb1911a2a51996c944a5fa1a4992a65b315da942473345a36419e60e6833cd3a0a9968f21bc96c8d1641cac0d28d45869968459a67af3638a51064790e107338893431e568d8a51327d918830c247242a4c8e66930fe0ca38a2c614383f9e4fabd1254b6ae4ac8312b48d1a8b1e68a4dc92cad1b42c45c8e4211c9b22290c2c2648e91aa6661333c9173d12320d32235172d639a576ff)))
(br 80
(br 102
(k 8 14 0x1551e4894a51925a90aa29aa164f4f24d5124cd0f10f40e6a85cf43fa175594a3283262b4848586af123959e68b08b79a56c727a9a9e6b24d45798e31e163fd5487a4f3d9489f1359da370f8ccdc11a45c8d0b9e90baa9122175d2564ad1b87cd48d85798e8d95a173d217559489f43e32a70af919114a6068d93313b94c0d1baa8af0ff0346d3e1179aabc15f292c8af22d068d09a9b09d8293d40e22719592131c94a43031872779d240fe81114c7a8a4e9a87fa23270f34595e2292b256f363cd6d24acf326c4d8fe1e67f34d441fd5e4ee062742ca2e6615e9f8dcd419c7f94a8b1fde727a490f40c4dc6c8da564d88b511578193b8dcd6520599dd5440cfe4a55e9f43e3325)
(br 87
(k 8 13 0x11507d8ad7494a2a464a4ca5153ed349d0c779a6e5385b1fcc71355541cb52522296879c552da48a78c8a494ef33e6623cd315155122aa2c643e53579c9e4a4b44ec6422b5d3ed24f34b08ca16834a442d06494ff4c5e64d96891a9d2543c2964a16662f327c3d84f4592595a16834686909b9ec8361d64959e61e6859a6ab314ec84949214e92914ea91e64acf385be6624c4595f32792825745a1a16832369f2c6a5bce93051865a8ce30e1e4f9e627c5a986f3a48175165a8790d68b0ce2ca1d870f0c33c90e1a47da4bcc3f93216d865aa7ce243c91a76a5bcc7f8fb3521e959e7511e727928c716d455954f2d435c8c9199c5a9318d84c9ae470f246a594b43bcd4e296919711fe7695a0735087c8eb230c174d2b529e534312324731a588b206b52ae1e61ec39dc645a88ca52b5abc2d073d)
(k 8 14 0x5248329ca28fb250f345a3687cc4a513320c90bcd16ff24224279c9c134799ea428290733458908799367b4909f3ce7b258192141414f1b2d93b14f1b338874dc83495173d87b0c1fde687887c166212534c8483242f31fdfe40d050673cc8313d1649607211253394e5648d9e691cc642222694c4459575982c3d869d0bd27642828fa22d0e40c8d99c1c43893d3a2928ca52715ea2c418524d2f393a362a519237291214d5118c86b21e528b8788ca4f2510f459c6073d1524964e8d8712a61f056194ab502ecf454cb445a36564b45d1168d7992b43c3ca0a58bccfa2c49dc3c1ff2d908a749562f352937495360f3175168d13b4ad0622c8379cb479906339163cc45a0cba0e28b19c95a770f0389a516f325619c949567683359490ba43cfa7126a8ca0cf33d0ab48e1e22de64a4a915222d1b4995c1586c7)))
(br 68
(br 102
(k 8 12 0x12b45c9487f969293bd743f83fc248d88363ca50a8fcd45387f4ebe413b3513a8312b8798ea7949272770f47df33d12db88a709d29eab2d236779a84197630e1e9d09f8da9df31917695a6a2ec1777196caec6135798814d576a563c942949d26c8b136c7958851fd3e2948b12b4ed4b49e4ac779813b99c64b69d2aa3293526a321a45b26c7f16b5f46426cd64aa55dd24524409271fcb7a488b17495a969d9de6b255283e5071905dc64b63fd24419194d52724e49e6b572d8fe87c953b03)
(k 8 15 0xa4906538a7aa85dcdc83106a4d5676a52065da464b5e7093fcc34c525125338fe21325818879cc7f1fa675a85296b313fc3e91b095da1c969fa14af3638835d895879906a581cb4969fe84906bb0fa2ed4ac792ac44e96a2a5862573346c2d63652666bb7f8fd1772d2d4a49272edfe61a76630513a5a89d2d48329e620f2c720c2c49963bcca485b4c952236875a93abb7f833ccc5b0679da22496070f0ce818f246d032d87987a744589d33ad4548833cb1d873d))
(br 140
(br 56
(k 8 16 0xa92d4bd27457a7c424ff30d3a084a4a5b4e89930d7a5aa7d5f4743c09daaced4a8488d2744caf55e7faec40d3a5ebcc132bb7f84cad4a9275861033cd3eb50ba4e976a90fa5aa655e176ff0f343cf94cabc21f455e9523cc3ec3d3ac33ccf421f3521e469faf94c84f5870f5e894bf45787a33cf4f3548f31168da062655f3d5a903234a929242606a52d47f887a655ebd5da1c8d9764f5523fd6a3f54a2ed7a3f41e5325aa342d67a8aaf55e26c98abc40de687b0c48d7622cbb79bfd3b2113a276aa2761e26687a7576cd)
(k 8 13 0x29d5e810fd90a7a2bd3e15e8753ad4639763f52d908bb21e799773725a7e976833ca94798c387879638ff1fa90a943ca6c26c47498ff4257a875d85ed2c9a8d62f4f33d4844851b2529d5e991763ccbb9ba4a538af908c329c48dfebb9eaa452a12264a5638ff10626d7b095dac4524835289b9067958b3427ca75a93a2d50e106bb14eaf09e9555e874c87faeca526479a1e9d0c3878c77984c93a5ed2d3d5dcdc6394a2bd3a833c85da1e9d66881a7cf32130f07fa3841c0d3e2761ecd052ced0379b1c918ca524772f66e40e4a41aed627d))
(k 8 12 0x2d45aa1c5ec1443c7f4eb344dd5e08d42e8a7ea1eaf43a649ea0a24e16d363fa759a18e57c9c9b4c863b344e98f270cd276927f079d259a5da6d62212b50d2949f28489e3fd2782a745d98e1f327578c32bcff1fe276633513a57c9e4222d1b126bb2bc43d5e5dc0d0e99242828f32ecba43cbb21e16aff5d9767a2ac87903799765d1fe618f357c153aa914a0b687c0c7f16e939a53a544b50b63fa1e9d84b34e325)))))))))))
(br 99
(br 125
(br 123
(br 97
(br 104
(k 7 11 0xda524fa56c54438ad3fcb450864d35ea101529f48d9a84197c5494a569fc2a54a448be9f96c5c145155189b9f8a11132d4fc8c7a841a3442a6d6e26437a44851f44fa1e60a35464b4969b43b92d41d068d54841d1aa925a2dac141d1ab7508648de87a8c9b16e7f1371eab6c4d1a3d4fa9f5283fcb48394aa140d5b29)
(br 86
(k 8 11 0x20e206a98ea162f44491b039188911354c7489ca69e2a48aa0f2911a5c553111562448953c2e7e6f22e8e86f294b72a65220ca715325475ea157250da54ca62220e3dca57b0f20e448a7af84c9b4839e53620c5320e6b17aa70d6454a68954894a2e6b13645cd6811073c87936a0c8aa256e9f02ae173f112ae9025b9691d0894a67f0b25a2264a20446aa453b2662324b729653177a85ba4a891258bc552309d9e49da249daa65a0daf594a4b3f889290b7a6a2492a228ea52a52761e4a54a5364fc8e067f)
(br 80
(k 8 13 0x80c8c85a0f290a722aa39bc7444d0794889aa452982b78e915107112724d60317098a1d5245d363d47ac5d6f1d2fd3c4f65241e4a17e8e1ea9ec451708553c2e733f17a2f41d4be44c7552272f54691d445234d91328e9b9371d08989a6f1111a54936235820a6a94488d26d4b17bf913089968f52251a3057b1108acd4a99bc74539124d8a91848929c8ed623a94c4c2d9069491dafc8c608f54b47aa34be58c92bd513175b93726a52cfc2f66e9dc444a67a92c8e0e9f05f29c66c5e622242259b1792892a34bd2222266a518c15b853a77352de0f3d9488910e28e6e53c2c9891220d82a91ea928c141ade3b0f)
(k 7 11 0x12d2f552bb4744f15257d1d529fc2254a1131d60a0e23aa905194a94bd9b894912a52a4bd9fa7c456924b454c464a0df1d1236099266d244d50b26acd9f89a96d3f2d0c1368a546a3a4748d11b292ae7b114492326a40af60243c4a51daf898a344d50b37a261e54c60dad074fcdc8890742c4faa442d1ac994cfc4449aa95124b42367f3144427c832367f35548892628d64c5deaa7))))
(br 133
(br 137
(k 7 12 0x8897a509ea3d6dea492914b2d4c62e8f14a509393254e21c98971969bc84a2296a629ca3d5a244264873fab536444bd4c4314d1438d10eead1124ca9cde3d44890ead47cb5760896294256d5c25a989dcaac455a7f55cfc1d51e264a1474c91113d55a245426f458989d44ee2f1d1025295d3614b2d192225492bcec8ea634725b17518a3a7e6714945e76a3a8d56bf)
(br 122
(k 8 11 0x284a910ea512aad17eab0a92f4a52b6522fe3a9b0ad28516558569ec5495a872dc5e8874755256957334d94c5f8a197c8f5294e294a75d85fced56177294753663053d4d338e899a9c4d9fe5245c87478568ad54993314444d86f325315387f56ca67e14b2b14f1d1762555653cc61e7323a4c4a5949170be6f21d1e4b43d94b294cc528a532452a44be4aced7e0be4aced370950c94ad0e6317272a298298cae1ea3)
(k 8 15 0x5fa1ec515d948bf96b445fa2a88a52ad07d5f8a368851c555a20eab0e6ad508bf2ecad13456c545d89556a265a2354d115689dd3b09fa1c5795a7256a848ba472d4dcc4536624558a4554d6887317e17f1556a8c9585dd7d4d2ac55a6e47493b8c516191a2aad88810f5d568359a4b72b4bb68a3c2ec9b2ad8a2eda24ecbb2aca521c91a6c3888f4a94e7356cfc26e661325f26d46bf96891a2aad0ab91b157b0906495a50cf6221434cd239f97ead9692d28662cd14e09aa325a88a9d12146bf277314a8a30874cd234797f2d22a91c445ba2a2de46bd56817e2a1475b29d1260cf44c89b5491754c2f92b3b9ccc5431d)))
(br 145
(br 77
(k 8 13 0x2025f0b52a44b66266a64a5339471f2028f23a8091d10b013f895a02b56881d491af97b096288f2067f569ec1ec809c44498a2f8f8ad4749f931afc04feab202569011c4318a6a4d8cea40d76404276c51d6728e83ad5e025b0d23a8da224ce4954926aa4c051e2f49eb4480a12c52fd8c569764d602718fadc2a58a19c8f2de2618a4b4ad4a96c628a956af6122f4a112aad8e84cab52d163839a28529258e2e8096383a86629f)
(k 8 14 0x2a4b715654841a245f5ba849d8f65596ead037a9ca117aad9f86f27cab5488912d51b44ad5b8a31165197a6f2dc51a7d8a17a6f089559392f53ec53ec4caf97a55841d1b1f4b6622c4992a437956950ee9123e7d928bd8093b40cbd2061ecee5ea443f88125a1ec8992a54bd4685e9bc9f549cd5a234b7176a90b78fa8c9f6882b5475f01fc7d4657d4e4ed5a7b2dc2451f518569bd16bd0de3f93f11a4943f4ac7ce6ab15a17e062d8915ea7d8b0923e4749aaac4492abb9294d4760218c9aa7c475314066aab508954c53b27644cdf432dd5a2dc469522256ea36882fa8c8b0bbae98c8fa0256aac28e72a69571316e518559dc7f56844a8d3f3b62a945d844aecde444bd3d90755837a2c83aad4213f3d93b559fc276838fadd5acd))
(br 139
(br 122
(k 8 15 0x224a517ac10c5369432351252cd45092a4d8899064a95ba8a256e545522a65628d032b6899ac74304f21fcb4adc559f48d3349aa9c4ecfe1fcb7b4ab42dc816094a9b448ad286a51368eb044687327625912831ed5b3f54c9444d8a0ad27d0217d6f5ba893f1629a96e0be9f2aca362a26921cc5f14f9ad24a5176a4cfd532d1820e62b50651a345194a9b1473514a1bd5b4315a31817ec69b284ad4189f23a5f51add120f6558a7a99cc23b575b8692340d2a726c95a8c745bab6c6830daa4a9e2942fadc819da8c5451a2dc6f56d0d525345b9527517e4a8268fe835355a17ca99cd4f510ab398ad418b723546a1a2593311365396251c48add5a29c3f96eb10fe5b8b736ab51216353b245bab42a4649b55b5198817a56a6ec6730adb1a0c5e87b56d0e7e17f4d06d2547ba1ab4a695b3f135a6cb54b29)
(br 102
(k 6 7 0x22452881cd556bf14a18d1255a84888ab1ecfe11647c4d035bab44089114aa19c93f202a53c826a942850250e6b314c881cd481202a52dd129b)
(k 8 13 0xd2429425685599c7b41d8c5fa8c318853dd0c2b6c618c7b0f6bf51885284ada1a0405f41a34adb1a86b726a5b62a34427cbf51b165a2449f1529cb1431546bf20631546ad928b710a50d0c3191a5487b2ad36a98a1a19cc4d92d6889b56a8e62a5112225015f8a514689508fe1152250ea122a448f61152249a8343ab55240c8a9150ba8948a0ca790e21d4f2fa8c2850e1ec8729606ad5b88717a4044a64a80a854a405822fd3b1029cc7c1a4ab2dc81a8a86636315a27294912a5929294d603034dc7415a9915a3c94268ce498c0450ca54a09fa255a50c94988874494b2d548a5535311424d93f5697f25a18418adcb52289304a513b98a6c23f31245120d7394a54aad29a136a52265ad15b80fa9b608ad40ca12a54a2b4528fa569227f44c944d92221c56d6e91448a929b3952cb58b13)))
(br 91
(k 8 12 0x11227e5a27ac18991541cbd20f2d84b149d9368a91f4959a40d4a4ecab89ab49d8bd0576c73b41c1e3ef517a8190f47d0e47c8fa06916888a9128722a17b4d45522ad29a2862a53522d189816c8951b44888a189a06ad52888ccc4788340d3f3b0a1a5a762765fa7c4c68a028393b2b6631f4d820e770708383c7c5694d4b4ad52c4deb29044cee06898f514f52a1c4890e24498a1c7aa633b2fa8c4ec9491254d4e2a2622ea252210a2ea242a676c17aa0c81a2699913305154c6769b5093b1ea21e3f53028506874484d2854b330878a9124ed292ad4a22c2251543929529ac7a94283a9c4c4789121d1252c0d5b1d)
(br 85
(k 8 12 0x20e8f8a12b49520e207355f95b259da944ed2d13b92c0cbd5f8a9c1ca340cbd56c2451d1f8493b83bd45aca54dc4c224a139a668184c8c944afc4494aa11013d57e454a5509fe6a224c15484054b331132554a4566b3b4dc742957e2951329c9b448496124f52566a273f19a1ce7664c1d2a44ccd2954221ccd2349fa66455079da6d5a43cad23e2b64a41e5b09056d5d12608ad52c4d8a44caeccc4f552628afccd36c109a9cea609a954a44fa0e760df4f21f3b99c1deb11)
(k 8 17 0xb12b48a962a91426287f56a2c4688ec54ad345522954962a8c2b2ad8a840cfead52856952810a9aea06a54d63a474ad4542d50644d5b3f88a6c05f87d1ada256db61e8aa0e28456c0e4b3b528ad54d2d40cbd8481074792c2426681a6c56a0e77077a860d64a52a6262b4568ad44952c5107089a98bf41e772d25a83a2abd629031464190781cec41d4d5b0915225b530ce51ced8b132668989b0954967e6088d2b60e730954dc4c3d8b6ab60e8328e7619c7b14cc141c5698283a0c9ba7a5288383ca6a6f5888f52244c8a544afca11fc10687569534ed42a91252566641a261ec8f81a6e3a9f)))))))
(br 98
(br 127
(br 150
(br 121
(k 7 12 0x2b29549410f5154848cd351a4c5c508a1488a10b74934949448b30d2a30ee20e9e8754c5410e34db6b22fe922928aa7e5f224b39ec4c5368a1464f94d53a149512a81ac82a4a1acc550e28ca72ccd214989d4c21d7ea5d1d4b1913e2cd2a4ad3348c4692244c554610ea32cc4a96c16e2a9fa0d624942f52244c557f09)
(k 8 14 0x11317a5329c5e92529cc6918952fd559985e94cb789a7c5f8a6928a92952a254bf53cac10ea922a52c6626ad0bd4a888ccd0e50c466768b9ed628983cc6444c4e9a15b131520aa26aa55a870ad43ac62a0f6254695bd8e46831361cd2a4385ba5c954181dd4a4d9e44391352a24a956acc1ec489130b0899998ee25e8a78b8871a44950e912b4469124297a9f8a91322a3d46989d64224d289a2a1e4c1224690d29185d24858d22b54b19a684aa2e912b41ed3642d2217b0b3494b2b91a8c0954d8d3233a8692124fd1541cd2910a59fa0e790aba66a5a1e2a0fc679fa0ea91075f9072dca3a5a2620d1356a26e248c51d2c2256651afd138b852c64910aa52885a8d137aa2452828ceb137a9e45294e224a4a454669a686946422a1a646a3a489584a444b923519e4146838a8a39189f83aa57abb))
(br 132
(k 7 10 0x12513b3ce4613651cee4a772569dc7c5990b51a762c44387521e822cc92a8e775d8f9f4598f324692a3f5d4a91557495c448a83ab0469aec7d468d28a928aec948a9465fd163e23f451465fc9622ad12210687043a0d2e519e495a3e91a468a2169109520d464b9e49f9018aa1e6abd)
(br 140
(k 8 13 0x28aac9e69544ca310c7990e89946672265152551b0427c34a8d123044d9e54a29c9f09f44a8c3398226cf2a53e88727f130ce3d4f260a8d1b4d2569393b92852a84f5a68873449599c28d6754e7647cf5959e68a1e441ac492a1e7ead04aa8c5b9628327c89906ad9d89f1768d13e7d0aa3eab4c623ebb44c9fa54348fa8fa0c3e68e3e8a12a97725438a308d25546539a45194e85285e73d0aa49d2b1625197723a889529c4392abb13548e8633a0e7e12a2dd2e831f21e74591a8cf2bd)
(k 8 13 0x47c33ab247ca6d24f3011073041a53354415b635450622576559ebe63e4d4598879fcf6571115210ea99e8519a4a99a850946690a3798f328d3e2cca32c50647d76890bb9e887246835eaa6a24ecbd3cc27de7230f3938285e680d3d3d2af1399a1c41879d2566b19f84d949519f451a3583150b1a244d94a79304b64f4ad54963305f23e4295664d8c151d9c43cc62a6a23ce7e43cf33d3b8f944c9fab44495211b457ccf6221e4910a93e67a5515a5f87cab6269b1f23e4f260a8d4325))))
(br 122
(br 139
(k 8 12 0x3053fa493554c442a34f56d0689852a8c4f906b116b41e9751548892273f256295762cc83a3d3c48afc8982f94b5b51a7e932d29221d0653852cac4f95b2716e52cb48f8ad20ca737d2d4613f4912d4f97ca72569a88fa1c5f96a0d6228c5f0814fd2451a9d7e0bb2b49fadcb6271924e56e3e26ea51125f4f84fbf451967271638f8a54f8b320e9f2d16658d073f5888b20ca32dc3fd342ecad318a3a1d062b4f73f13618d1651a944194eb3a5828d0a45a7c3c916ad0a551a457e0de17b9683697ec74f5bd345689127d16a5a5aa528e224a956ace2729)
(k 8 14 0x47c20e333f0bf2c4589eca38c858946146912c57b6b8494706db6a9a1526d96a96262fe0e9f212898fd2275b8f84fac4bf83aac8ca0e56d078f8a511727163a694a59d3c2b5671f89adcb48b32668323f139f9131076b1ec526664fe26418c151cec7e8834f4b12fc8fc4e7e2568fbf5821625fca60f534f883ca4839831f5b89ecac449831f1434ee52998b195c1d57111079484895aa3938871d489a442950ebb0912b56214a875d8b144c3395a87599be7e29c9b176871565890e730be53acc2ae89558c14fd364e484854cf6222ce733f43c4c1e6724e44e52335ad92b60a8e3e1164fd0ead14abb22649d4691182599359383190e8b10e40a6c569ec21d4a56ace7f395f8a349d2b13d4e657110bf9c92b9ac2453c661f0b))
(br 132
(br 94
(k 7 10 0x43a5c44d1a4fd0710b2fc8d2aab1e6968bf43e6a7c82fd3c96c7e46a311f5191f43c9f4b93615a4ed064fc54a2be50ea91161d4794b891a17354a85f93e8b1064fcd4fa1019acfd1543ac4438b727e87949e68589d9e73f1e7079689f17f0b2033f41e6a2dcb10f3a7a3ea31e7131e6bf17ea987d51a2679a7e2a27c4593eb126e1359b9be9e4dc954f8b0a932d149bad163ea316e4f95a2dc9f4dc4e4691)
(br 150
(k 8 12 0x4fc8391fa3aac8fa6e83828e6e89dad072da7c8a89583adc26b4f5b851a95154f84f97f3b8393344ca3a66a9a269f12a5fa26ab9fc448f85bc7c9f4d82556e7f16251a7e764fc519622b4f653d1f5b8899468d15a4da0e6d4fdb6521e4711a41ce3ea315ab10d31355c8c3d9563786fb389c8e61cd3959d650e1665590ead588ab21c59916559be264a4525467524652aaca4adc89a1e3e07b2ad47270f655889254a5244ad43cfd7f0b2260b6b126f13528a521c528dea30beb114a294be28cde69a793749d3e2449f1625593e3784d52a543794a870ad3793b42d4b139f9354ec1bd2a4893b4951352cfd7ef3)
(br 86
(k 6 9 0xbf13e5596e2768716e4ee27257c859d64a52de162ac92cec9f2c51391c7c27c24626b7949452c6470311321c8990e6d48847d139fa1d522c4bf16d8fa6e878a82953ea321c44922bf0919fc4e4b11)
(k 8 13 0xb5a0f290fe4fa0e2c67f234949489fac646163234947f43c2565692afe767704fcde5259ca32c647030549625296d3e51ca5559074556e16e89295f214a4fa8c4fc4c92ac6461562cd0f5717e7b166b716e52a8e171f1235592242c9f24af358855c2c58957238f8b11629f10724b234aaae060f344d164da94a30bf95a469515f0f358cfe465253725291a55259d9dc1a556295f22acb328c3d946a58584f95695083244f61dd564fa8c2989127cf651ac6471f11f5589f2ac4fa3ea32c64703ae9f420d6e5591f5994f1dc9b16e4f95679c1c5b9e6c1344495233b84fc8e06247258fd752a1ad0322281d3c4de069f2230f21642eb65255d9193b48e4a25723182f98ac7d4643c9fc450314726edb1f11f4dc940877cd1e3f1514910e26cd14f96e3e81d76268d))))
(br 137
(br 82
(k 8 13 0x13f2fc913cc576530f10f4fce63f4ad3c8fd2b4fe103012b4398fe9f4d9255345363213e5394a4aad2928c9239cbf4948a7929498a91914f397ebcd16a124a3f54d1564fa033913f258b8468fe4fdb49194c0c8b86745d2308716655c5ccf3f7e9493e62a157390298cf3f30673171564ed0e5d8b19829b4f8791423cce54156be64a51c28cc13ed143468aad0f242c9f60887122791225399cc192d76531f0f95692313f9cc7dfb1122e1033f858d153c0df17a797ea3489232468b855afe17391122448b369a32927e0ff4f2fe2f195692327e8fc2c3797e8f9161fd1f5bc5d7626f294ec4657646436ca5171711f2987f50dac45adc2b4da45d3b48cca44a8d3e27d4f13f370a797e4fd26b62844fa2e531729a17f0b9c8871fc8baccfde72d)
(br 72
(k 7 10 0x4b50b10b96bcc4fa171112915b2d378a695b2908bd3d1fadcb56e2b6228913e43d6e4fe1622d2d292ac9533f79c549688b08b88d15150b71466fb1845c5de72da7893cb48b4f815d465b9e442d365193e13641d8d6f2d8f8458bd4d98c6f27c285164fbce7f23)
(br 62
(k 7 12 0x115060c7d0fb597f2568eab06729a8544a7c5193b4f956f923e80851917478c8306721023cab5f31f929032f4a696627df260d1e53170851f251e32bd9f8599827cce4b5ca63f0b043d1d462cc58a8ca4a9c94aac9f428f9117195ebcc1fd569c9e628c3ce7eab1169fa769f428a31466f156254df3f27d7a0c69b139abaac9f28e3f23)
(br 77
(k 8 13 0xf2ad15a80a041765695d0215a8d2042b51a404ad4095e3e27e404c6815fc2c5f856a72f98f93911f88ab67e1f31f22a2b48095a2146d9cd6502194bd2b6233f8582ce024fcf98fa042b67f118ba1c1159fc2eb223ef923ec115b3f8891f1823cc048fd8e46ab09fc44888c1b5c5c25b638fc8ca61f35913d27aa2a85f25051247d174dd831133a7c5d845c9c33a5a4586b60cdd3e2248513910b6391cb4224857c99c2b6520c757129564bf63919257c9e421469418951e434a248d25a8533b063eb7)
(k 8 14 0x8bdfc889e605dade5a5eca62f4f2fd0f47ca39022a4a12b6164b5e61a4a9888f3176810bb20eae79d1c5d9571144cfc174814f8acab67622d3fa38a15b93f85850a2d2d1423491254cfde7150895192a5488127e892a6220f2a3254a94285bca4f344446912a309dd5d2927f119ea5a952529ea5aa934acc88a1e5fa7e4963e214bd222673cd3e15a8f9e488a25464f488ab451af55223eb70f24a50b4cd1fb185ec467eab0678fa8c8a8ca5f88aa2255568acab49f5ea2d42f9)))))
(br 147
(br 82
(k 8 13 0x4a51511f40cf3010871fe76f327c2ce965192228d3e232948609ae934b28de68d2161474742c51c55e645479c66765089f81d343ce7e3e61e5f8f98f90b48c91a16531253ca6c3e57eab24af3508f94a606ad14d8ca7294881c8c9c903a4c5c5994610b3b9e469a487b81943298092328d034f84549fc2e927727252e92a179bf491a0645d1f216bf51939147191191c4db293455a48d03206a34f90b53ca310ea7d641ad165388aa1c8ca56b2455466f25283a328a9fc3586b50a7de72d)
(k 8 12 0xacafe167b0a385a1c4d57eab2dc8b9391465f2fe167505b903170a194c2d237e91548c91a057b011464a5233e5424088ba16875491f16e8bc948ba1691c04f2ad16e7ca2e9994d154acb0606204ad156469f081c5d2342c47cf2b74d8f345d0b05e97f358585fa73474a45fc2c40e530fa6a4679518b712d51c2c519632315a58bcc8aa7629cbf969a4468a321d5aa10f339a4642cf228d432dd070aa28cbf2394af51691))
(k 8 15 0x146912b4f310e4895a45485acde73f12a4396248892be47924ab15684590f15799fc599462cca346aba147297e842cfa42c812c4c136db428e175d1462f8b34abf67248859c944d966872c43ca8d5b1f12a558875988ca2d621ac7711643934574fd94a32952528c97d470f1361829b4a8224b650a2d624b432b04608bf0312a4b5125b51a7c2ac87339224f9e60f3858950db6d8789512a6d83ca51523e83a2e1dd0336c96ba0f327cdb194969a1f288a527123e3e4aa45cf2142ab2ce7f25568f346499c44599462cde70b13e79c1c5988951c5e5abf))))))
(br 83
(br 127
(br 81
(br 49
(k 8 13 0x98a6abd47c4d5432d2027a8812455a22d424b442d1596d2d3344dc48f97a808a97a88fc2446b2446922a95688b5083691a56c4445a844966693bd452d278594349d239ea672d26696a1248ec71f44d1426425d02bd80864a3491262a97a87ca2d4225a235926d2122365a19e6acd449a44687d4c9423cd7a568f32b45267b639382048b5ec04ada193126a45c541e68d1b4ad3365a45a2697190f54091d0b66d44898af499bd4fac1)
(k 8 12 0x7cab4c1182508ad305034d0895692d50889609d44d65a9910a25d021cd32bd12d42502254ad6483252a7b2058212d424c12ba057a4243263ac106d14db8a6a4d449234c49896d2b2d07d40586bd4ca6c10b19348429cc2ee5a5092a2f5ea69244de12a44c74ad3d88510a40a8430696f52b4338f64b48eb04ea8961aa43348c9ea692b834cb42eea319378c9192cd08cd1d4398b0c8c9ea69b28f31e68b2924263e26517969eb310a18cd3456be672324cd0be3dcb50919a2b94b4ad86455e66744819489989154b67a6913d2c6afc7d124ad4256d148483ab349e9a65a9508abcd42069a6bcd7a8fc66468d))
(br 102
(k 8 12 0x56880a94c92c47e5e88895a5e98d060992f67a73097508bd4c9494495444c24568bd3e67b2d61d0c918c61ea8d17a96a649684fe172d31a257623e992f5062844b6169113d5ea5a9910b293194d5424d5ea42e5a896199c398ad918c64b5511333517a8fc650611b2b24a9eb2566294859d441a66919128d07396a644d4bd4b5324d4f527e466972d4498d7613f9a8912328996c2c95a5a4942b4319337144c667e524bd4b64f3d61c1c5888d254b1888ad2c456a665a08d92b2456a1e8ba168ca25ea7b)
(br 88
(k 6 9 0x5741d0c91a162a5064b48332567071ea5687320cea16c1652ab30fe8c952f58b8b30d32d4c9ec454fa49d199e8524b39ea3a55509192333d5e87f22a52c6441aa49e919a3ace5af3)
(k 8 14 0x30c548a950d0611d8599c83cb586751225084d235524b55a63093c649750bcc3cd073494341e327c8671074341d52bd04fd2d8b932a909b3a8d70b464ce22f3f3052d0ad889821d4ad96a6c6086085b44dc65ac312d285064052d30536bd098af5164565a18c75202bd609ae8616322e333d22a9e93d8cd24bd045c66962928cdbe8650e7b2d79c4c5e8bd1162d91f4053d2185b5ea6c4b4bd83aee462163d576265366725a45d0e261fc445929b2a452982a1a0e3da27170bb41e5a992f4e609a8092d9e9ec2657664c1d664f4a10e2bd26649d199ecb5e6950ad26ca5264f626e2627c8caec324bda1ad654d3e9b0b5254ad2694a7b39844a6c7b24ea98ad284c913e9927a56a26670723a648752d4c92b48ea8456af517433188ccb48caede6bf))))
(br 97
(br 102
(k 7 11 0x47519247072132723a88909af92d938f51124cd4444cb62e7f212889110bd57e7b23838bd4b45ec064e58d2d13234d445ec062e8f20246483a667a449113e44c94244cd45ec044690a489130b338f52f6130f0899a87aa26321eb17446a244ca3913190679c9927c97a284bd8cc8c48842a85565ec467a0975ec6488ab42626d46bd44b8594e50a48a8450837be535969357aa26173f)
(k 8 12 0x28e8f2c6a888f60d7c9f12d7ca2a23c54a7d83370a12a62a23c9f8384fcb5f22a4852724f8f947a858327081244f9569527a85499c478cf1525288c1cf9508a11524a5277ca15830f24e475293ccf91522f6124a65a23c9f6090494a727e98296c5c94a2e84850a3d8327b78c108f60af4f5879194545e8ab2f62291cf4244ad2ee5a284891bcb895a7fa18a1244b8a24ce284569427a9d4bd1929c98d1f0b9fc4c3d612609093064e2b4a1142c1182bd18c455423d592326128d07ca865a848bd17a3e523474eaa160c9c5e88118c44a35423d5921ea969a4a11128c9ea8160c5d1e2349910246a847aa247c9122262222a7ccf4469033129695c657a7a99c2057b090fa3d5023d51144b061ea3))
(br 121
(k 8 14 0x2fcad8bcb44588f27e5b2707ec9d1d5091d253279692d09291d536328b50851d1e4fc665a27cc124a8cd3428e859351e4fcb6932758887a2f633048bcb4508a196c757ea512a5897e28c8cac4bf969372330f1824a9632708123c53632b12564e735ec24405493e6867e84094a64a2c1128b52ca42f51747116f993852c64a12f52d8b91751c60a5a8504a896c13e88912d8bc654aa13f93914b2d4dc3794920452542a545c9d3e4c4c14b57e4a53d11a7ed1c9ea3298af61f13)
(br 139
(br 137
(k 7 11 0x2528099c8c9fa2a919969192b452bd50131a3c2328b47a7c9288598840a8d1621480a6c88a2c40a8d8208185a8e5abf0fd0f5224a531d151e14a7ca6c3e6730b3f4ce28a4e63b0b3f5821574dcc4859faa509cd5d362a55b2396c7c8c91e5943d4ad31aa4a492d7abf63e285314641375740840ce4ad23d4b2d85812a7d1a4cd1025592aa57ece46694d5094d5ec66033f)
(br 102
(k 8 12 0x404ab2ec9b0be9388d246c6264915d90b405162650b404648993e9222945299c8392333d15131f4d98c4e489112fd2348f98ec64d5233246f938c90c9264c71f4da8c1932b04790b6358c64f52f8284b2b132450c064eb30f64b4fe07b23ec6b18c84e6c7193d5fa4647f132bba88475355097a58e5b190a5265425ecc44d63264bd61625498a47490de5594aa1232bd8084796216ca14c98c464fd54491cb6ae19d079f891b1aae3e73)
(k 8 12 0x135204a53263e9b0318ab633052d39851c7c0e76328e3e7d14b2d2f536bf1660f6286a13190132566a55885ec043d8c7435f8813249151c9c6092d59847d2d59a956215b2d26d461372d2c6732a26097b430c94da8d7f1d0de3d8b292c4a4de4099273598648c993acc325494664e49c4f9921555b3f949479690723c3a95a7ba59cd6226c2a67b8c9920f763949cd7e20460b24888bf47d0224e87a3e89305926321e3057e7b0c15964e4b4c1399bd46f5)))
(br 133
(br 137
(k 7 11 0x204c637a8c19259a46449f2a31f884983394b53d558306723067a96d5c55966671024693248e5a55d5b5254715b45848751368160a8caf1f1663993645a863392d53466a644b4a14caccde1430111ec917e9b12db897a225193d4ad47a2cc6244955544463e96cf5190de2227f1fab496a622032312256c4488b247f4322227a8ca8448ab49ea3295ab99d573f)
(br 81
(k 7 13 0x849eb5f26c399554a49a85f64bd45e9324695c7a99a56cf952491d161263b18566c6b5a1281089a5b24f91575147e2ba5a5254584c8c22523324f632502c14dc7c84844c259a18cbd7a8b1b345ebd47a91151c815ec24e70f0cd3d4ea5690f10264afd16524808c97a9a40eb2d408f56492d3d4de958492d2f42fd02809929b0753787564bd58327)
(k 8 16 0x9b091559cc0f71f4d86f1ec93a3a0ad59e7f2d8487b7a9d4990f6bd24e848a548d0713e3e19d43878f5424deab3991d19c8b2532d23e88c2449c36b265232556f559a542cc635288b2ce3a0eb2d23e5ec048fa1f19088a2cc62f51f39ab61224441c8920f539fa2c51d1e878879ed07559cc0c68f8787ecd53d1171d4a592b37aac412d98cfd0720e33c7d275288b7a8988817acfc2a331a5a5a9fc7d274dafc4d91948d2743c58d7628a8920e4d6af234dc7c2ee6a2ac9b8f88cce48996911176246232da185a935448894dc666611256cf456c645ec06473f3181edea91850aac7b8c855c643dc8cfe4f5230a155c64df3f0de214892aa123d8cf0f17a4c8919f25299d0755c7ce61ecc91131d192f514a589434d11a25b3f47d274498c13f3999d421169564aad66cd)))
(br 145
(k 8 16 0x1571f09f838b19927b0398b69fb1993071fb018fa6c1ee7e4f864d260f271fa54936938324f69b8fc741ccbb3a855c7cbd8c8bd80acf0905f849361192b6126f9385f1099b8a89831d15b0964a6e3ea32225ea3e4b480a325352da4a964e4b54d2f52527e8f9275ec048f91d4d49fa4f4d5ec6612b10f917b0949cde3f45251f274f82f6328f4545591933899232bd47cf45594d3f50a12afd50837d0c8ca3d7b019f84daa4fd8fc4c2f6ba4f5197c8f92acfe2f50749cde444bd083a864eab21283909939bebe0675597b3d424a4a4a1ecbd2ae7b11222508bb0f7475ec64558ab508a6c657b019f838a6c4d8afcf4ad464489929bb199c64c1e3ecd)
(br 85
(k 8 12 0x11119a95c3c526529ec9c474264cf35989f31f22221311213298384f6227387d0c7a88cb35f24d452993573d42554a0d231a6d931f8e8f52c53d3343354a3367e9b88ccc8e9ea12ac958850c742cc444ab259ab321224a8cc459a4951912538a3311898bf42499a52f513f4ad3388b360e2528ea6abd09fcf59b1113d9abd61e41cc912aa544c8c94a12a9b64c74898c966be49985f92a66a6ebe20ef5336a227acd3d6331112a1cc39d8d7e1154db263a4a4c958d2d7a83f0e66713664c1d9b358fd4c23ea69fa735f8bd15b1184839c45ea2c439afc8fa86fd1667f8e859c7c3996613d494e28c9cc9a9fa8cd8e7f11668732cd4328659933192334aab39ac764e07ecfe235750e2747)
(k 6 11 0x23c7b07aac4f7330b17aa0d13092a6e3e0bf8f97a9b83a120bf9fc642fd37077a80e729569073057af58890f115305371f8e88fa6e2753))))))))
(br 88
(br 86
(br 91
(k 8 12 0xbb0ff84a0c4bd3436c541952e4583fd1d5096450d74f223f0312d8ea129536acc2265a848da1423ba1cf22123ca5c206123ca1d7657449c8cc5cb72d11940912495133cc444091218652f545a941e43c8dab343892c447fcb5161e49d95f51d3b8183cace2291d743d51609a2daccf3174795d24a20e3e6d4bb348991d44d098186f7a90348c94c4cee24a8992b1111294bd516425291230db291fe9e4ed2987836c263e7f9dd0691)
(br 133
(k 8 14 0x11d4b50912ef51164e48bcb502a51164b840cb4decd19a7a848cb5093d51e08b28cc63dc3c426ba426e28f1fe76040a451e3d4df711fe4e14a88a2484ce444512551ea7f43cdc4e53d669fe8ea3e2471d3fd095ec045597e7f84c922ab28c225ea2ae2251a2cde23e8bafc4662aff12d4f42265b192acfd0e224439e6a508927e8ba968616c8aa85e68b11144aac089968fc40bcd42b33f852922b897b2d2765097b152529c8b32965b17096c7e5222d2d25b3f9c9013d4bd84d751f1312e3d5274ecff458ab157092227aa2d2221e8fc744586f96bfc2f61e7fa3e47cff96c24a886f948ff1be5af53991f4443b824a94b72d2a2ae87b4fd0796bd4fe95)
(br 140
(k 8 12 0x66aac52c5c4b6124b54af3106458f54b4fe4b53d2abfc1f4a38de55899ea45d9a2267f0b3439324f955fe590ff1fe998491f40cfa51cf31bd110aaff4395b48d255359a0e4a6a4a790773ca1c7fa5a88a2d4a6d0ff27dea3d48b98cfa3fc6325b1711396bcd4a3cc8fc5c4553f89a027f43a0413d3ca2caa4b491d36120aa977a83fd166d0bb4791345954fa4ec5543af43ccff11f8ec8e123fd3f7a9091ea8b4b54a1e70911230a9440cda16cf59fa1cfe95)
(k 8 13 0x1093d43d62e872128e9ea3d52a80d3c84a2a83a068bcec7989ca2e2e057799572345e7f1309292a41c443e94a43a84f545bfc24a7324a4aa1e124451d246830f38490f25669072551d444256233b112649024ac5deb5115624b3b27a80c8e0644c94d6d018b859bfc7aa5a5ec5c9d8c98b8a1a672517b017f8509eb1712e4590e3dbfd6622692cb44f9fea122680af5e7710f643c0c4b53d8996b51cc992aacaa2ac21d66ff2032305b96942f312a495015084aacd134a5eb170953d90e44d0155c0cff27))))
(br 80
(br 102
(k 7 12 0x59c64fd08b2fc2c7f956464ff598a32ac7f946890fe45accb31d1570f095a331713d9fc2c9ebfd66232bd29a8ea4a18c7f9cc5c5ec2c92bfd16214378fe42c8d57011fa5586f1fc9fa0e63918997fa0c0ff234adfa0ff2727f0b25691bf67a0feff127acc063a28f49113a49fc564bf0b968632ac45eda16481545497f9fe4af3)
(br 122
(k 7 10 0x11342e5a2dd0b2944b6165bace3b591fa4d4fd045964ab1db4a2459899a5c4a96eb3095599663a255352174d3f4bd8788f2ad3e2cc7fa2e970fe5bd1d07190b225ab74193e2cd07278599073f13e9f89f83956599565627c31a0c41c1d7b29)
(k 8 13 0xa322c631fcb71549a8fd4092a18c555ea5c41a031505b9e4ca4a8b716f3b2a88ca049542acc42cb7969fa5ea7e11d42d5c968b74b63a65598205e72d232fd1fa858aabd8a8a317a8b0fd79cfc8ca9227d0b3ce7f1508b4fa2428e3248dfa4061649cfd42c7f79accfb1310e3f8b78794d10a4d5fb270f31d80885216870fd9f83d969fde62170f11e3f40fe53a791e638b91d85c0444ea63f431c651e83a7c8ea4a96aba49485cb69225b27202fd11f0b959194943ed262af345a944b9462f51614979a2c45c7423a79acc7b2d3f859c7428cb33494b2d5b91d4b4bd0bd80d0c4fc1c929254b6924b4fe4753d22a83cb632f324a55e6a79901057938fef39e892a928c8fef3968812af358eaccaaff)))
(br 95
(k 8 14 0x11d216adbfc9388b122ab859fb1311f8ea1217679c4cfe0ab81c764e42440d57271038b956799fcfb2504c9b44b93eff8e8f38483facc9f1fabb52842d473ce127f9032f6269921e109a6d25e65da94a4a2641e064ccf344d7a9f3ec645e91f12e59c0c93a16918e8859e73f22c918985ec2cf384840e3a7ec5c9aa930b292f35289eaccab9579ec650b2f5ff0121225af35288b2ec9ea5ab37f8b309137aac52927425227b2262f5228b8583ce32a50f33998296917137e8939038e8bb2ce27171762ee2659c2c4b6268e92d84bccfe9507318cea3f47d4f8fd07b8b9fca1a0f0b4a89f13e0fd0ea508718e2e18e167fa5d762ecff42c43cc92ecc6324fe871025da5c1167b85887977177e8bb22ec93fa5566226839f4858929f60e910fd398458e6fd83a5556f5)
(br 122
(k 8 14 0x7e91245c43e06872691d42c96c5ccaa923e43c42c7d6e05f64c7d0f8584ac4391f35a8a5abb0de44d1e43cc92fc2c5058296c7e2e276b72a5fea3266206162a4b7a385f16e7fc4d25878ff2168b0f242cca875d88bcd4a908b8ec2c89bf592a519a26819632811e4a92263a3fd0b13531a1621dfe895d831c5c54bfc22f2d3294942add06970ff8e8c943c7f9772d0de3dc761613b2cc74a9a1643aec858fa3063ac93f86f27e870ca3486f60c7445cff4194715137d5e3a5dcb55221d294b445a5a4b50e2d63dd1e52182459ec459a6771d5b8398f71f13f948a8c5cab8fa172b2170f2edfa95)
(br 74
(k 7 12 0x8ca571140d3f2228b4b4c10b72a4fd9e8abcfe32464fb131fa8e88ec45161525bc64bb0fef396a9424a6dae91f4ad012068fc663a3cc79d2479c665b0903ec96ba4645496e60c7d118e9110f342cfc21e228b9e85dc2c5da0e7f11d3da0ea9106b73ce5aff)
(k 8 13 0x54a92ad934830ab292f342cfd3ec4c2a8558e8faff0f342e5a524a4bcc7ea0d2ecd06d848ff0db0910347cda40cab1d43840d1f2ac745dcb54a1e72707fa7735529fc64add9a47c264ab2714a7f3ec9420c2150689bfe3a1fe838487ec4cbb5285254abb0ff4ba0d9a1029fcb44ba5a44c972ac748590e79c244290e3ccbb4f48b9e71d4b88fa5b1d4cbfc1b63a2ec4391ef396a94a390a21d4a24a419b5494bb34ca2267f8ff4d6763fc838f91381a648190aa492544e1e5d840cec40d25e6a510e3793b7e9492931f31a8cfb190891e6859f6125354a668a5265fe474cd3fc8107d7fcd42334d4f6267f92745c7fc659b494282254ab70cd14a7f23e4f2308f8ea2623d9b178191312e4cbfc899ff5d11789bf4449324b8ff2665f49452adcf22043fd0b2ad126d848a32649760c74449461128cc5d2e55b363f01))))))
(br 93
(br 95
(br 127
(k 7 12 0x26c528a54d83ca952e0d266a5c80a4a9b4c98c529124a9329f05a9325292b352c61c6a719ab84cc54f9294ce871132a72513e24a899b513194c826c64146cd1464d8ca254a13e2ccd27110e41c8baa7314ca6d2a56cb44654a2d496a95122cd074a838a1c408969c496a250f1956c4421d2a56846535309e54af5)
(br 121
(k 5 8 0x4a616a509f4c89fa1d5a48885a5444e16ad6687122644e168cab49511385a0e3e4cd8ba254b2d)
(k 8 14 0x11112a3f54af511d81a22252a57ad4c88888d0e0e12a4893358d4a731f2878f9113d44d6628a9f258c7ccb54b1f23e66a2612acd88cfea64b428d4a89c7cf51138f9eb1d113448189c491226890e29552c468eab14a254693e95a12a52a6e5a28c21ea2b31312a9364c4c7631194acb44652a4a551928a8cd603038e810e898ccb44b8a526aa34489b4c89555859d5c59a3d0f1f102207254c92513271568648d2b30e6ab4ad443c902558b343a07016692940444653430cd88a5b193f626131559290db5164a543cab494a5a0c3254a4f2a57ac5c50ca352838a64ad112a505590f090cea1b367e3360e959684250ead1365590e958884c4e280a6c14a4a99c4aa3d66878f852a2226448ab466a965b3f08f43c7e262acad1569112a0ce8725255a54f24252948a95eb0b)))
(br 104
(br 122
(k 7 10 0x12989a7c61a164a5318ba8c4f885c4d5651a443c88d1b4468db3111746acd0e0db1d26f0b0b744967175192d4752989aa41ff3143913474ff5acfd41d3e25c878a3858698bcc48b92d94c1d6e45c8ba5c8590b87a2f3141d5695)
(k 8 13 0x10b48c4a52354b0c91c244a454bce9e48cf39fc4c8b88309b5189f43cdc958e85ba8c4fd0794a561228c98a2a8ba0e5653d247679faa4a78f91f2879fab58630cf327c94add1704c9bc4c97e1679cfe272d094add1742d0e45cb75190b4a891c2c96877b1adc2dd4616ea38092a9b2665192a28c51c062a1526916b0159a1e3a3e42dcab91a5412b6b5b8f955a464b616a384854cf48a93d2b5f227b5759a1c83833a129b91a55fe3fc25b5325b1798a2a7ca46b70a5ac6abce63a48c872de5b0b1564c52da9a168b89f2dd2d91bf6271f1635b936439073e48eadc5589b51c8e122dc4047cc7e7294a5b17899074751715a96be451c8d8703))
(br 86
(br 127
(k 8 12 0x234750a34091a6312e4dadc1f2794d88366a641532d8a8a32cd5345e624f4465072d27b257ca1c21d523e435937073c8a942d1952d1252c92b345496d7ccf4e21d4894f52a294b30919ebe485a32898982269b859d44d9464ad7c96a2666c5cb48a98a866cf48bcb5f29fa1c9b11085a326d11a3aa54f22dc89c2c28f2d10f3fb88a527e874ac651212d4c62e8d1064d9d41466244e7e8754bd447491c650195889a03150b74bc766620ca31171313295988b6a32830ea4c5198ac4c95969194fc4a91641c1c8ca5c4191a4c885cb5193c95b48be67abd)
(br 143
(k 8 12 0x1c501202cd28c1029b29546244892044da659b1702a566f5a587ca6c224f952a2319668994a4f92627caa62611e73202a314a445f313065269094c545388654a92b55ca5c7602272969f35719626b385a1c244338eea54a87c911449cc44a94915189524441a659a0e26b20ca34386714e26ab1634252a2554a1e53645c4496b530a98ea1299c54f9438812251142c81c5c2549120537230e241a7af9669294c5153e4889319493d7cd4c9889b294917cc5c3b8a619df30b0433b89b33c8e26b7)
(br 135
(k 7 10 0x21c5bb34a384894b293e56f1310e3e51ea8b0c528891e4a943a120ab3990e7966889234a320c8f0a98a9f28761c442dca9438731f2878481e5f248adc1ce62f3898a320c87122464f28f61af4618a9112b78e8cd0954493f2cd53518b866cad314dc39a5616f5)
(br 159
(k 7 12 0x2272322a2a626f31864392a2ac8722c7589837c4d9b0b14a4d852c2c52bce2621713438448f93c9fc876196c1195550e92d2c5590f3d618c345cab0ea4f5230b8992d4953d28a9ec659b1108ca3c7ca1d862a5191e62a50946616466464c5f28f89af4336a221e522a2892a4a8c64a191f298b929464870decd2540a31944c4e16f5)
(k 8 12 0x33440c8d619152cd4540d0f3722e11254c5dea14a66c5e063cc88a464b6a6b73b879a46a92dc7aa27175ed3c4c515859e657e2244c88b0c98c2dea44d1148e061234c912cd44c66a27112529682266ea7d44a7cb59b0303692b293c95253ccd25296c4d12f58b90912a9b11727b11669eb4f839fc438f52f58630c6190f0b3cc7996c21e16f51e6204b78591342646bdae888b0d23818cd1ea48d9ab71124b45bc0cf24459ac38385eb0cf51860a943acc897ad2c949314a4f95e8b72cc94be60616e897a8b729a98c2e5b13112409514ca224948ccb606225197ab362e8f)))))
(br 89
(br 127
(k 7 11 0x6688d5198c318be4ba64469521a5325144695269518448ca4f4cd3892b514247e8708d21d524f451a2638c653221d3d02dc653254c4c8cb351221c2b90e9927af34acb44695221d4a25a870a92d50f3d44866c5c44a1d2b110956485192a79226895288d07e4b55151a1d52f5)
(k 8 13 0x99294cd0a513254a1d2d1365494aa325a958e851cf251a941bd4614726d2d0ea911e957a8a90abd4d367ec7c33a4a7ca3c3f54a549be2626c25a81a264a8c9ea8d1124043fd4592951193892a1bc3f9353f51943c7d1223e9b46602a566c5c52a1211b090fa44a02a55191f2943e91252e031d23247e030943843a2e8f0a92948996a233f202222529f35744899294cb1f8988726c898e28d11f4488780a959a25288cfc25c33a12658fa22874a844d1aa92921134789a940d2a943a55eb0b14f22666cfd4a112a9254329134492aa51124ab365af3))
(k 7 12 0x44d1d44412abd336233f25298c7d0708994a0e8fadc2a43ca96520f32983864a2241ca9294f3299fb0c2f4a947a0e12ab1a8d1341e3e21c4399a89b0ca6a5243a967f0b054c1c8923ea5a588909f94a3ea5898c911f6491f5ba259b1704192b4b4f496a669fc4d125e88d22499a9483917476629564836a1cbd25aa541c43a273f2969fb0d52ff)))))
(br 128
(br 80
(br 68
(k 8 15 0x59a94ff23ab884da9652c31360aaad61856c9d3123f1d59a1c216ab2169b939038e90b0f21e56e1e43c8aa5d1ad1e1e53f2716e11e5b9ae170f6184d966871e5ff3d22e2dc91938b723c18d0b439565bc7e3a22eb723c8596f0f6181e67ab7304ad7fa8c21679a95fa1fb1715a7ec2e4e232519834da071709ac5c98c2d3655c7e3a0c61542a9a49b3d0b328cf38cc7485a32ad7fafc48cb727e56c2eba2175d2048c93f859f69a49c3fd1c87922b709fd1e4ef327f23232ff1497fa7f0b9e86f2944deae8fadc99bfc815763a0690d2a5798a52ac609a6174916621d6a817ec4c7f9e63cca521669618694392311f2af3f3190f0b0fe4394352493cfcc6ff0534d91e14c8f2b6a226e7e0feb33386f2863298c3fbfd171727aa694dab93d22efda4bcd02cd)
(br 53
(k 7 11 0x8ed65133349ca533d17a558855b9fe9b2a6999e651afc3485ebfe322dd1706993bcc8715051afc5eb362e85927799630a38fa6d6e2fcb72f43197a79a2c5ba9a797fa5c26c9aaacce1138b9fe79c64694584aaac22c44e2e7fa6d034d3ca9426d562269b5b8b78e8a51565ea6e1611d93a95e621e83093a56759ea528e90b5ea3d865254d2e24ac7426cfa22a6945af5fec1)
(k 8 15 0x151519a49916e1227fadd4644c8596e915585e9fa5ba8c7961898c74a31fb1323a4cdfe85cf4bf0913493f94af5365f14626d7e3fcc316e619fe9b3ca5c2ddfe20c8f1323f50b47a8c7ea3a7961b04438f342d175f90b3cc4392a7d0a53cab42ad7e48d36fd93855d3c9b27c95166870b38b95679afe3a17e5596e5f2168b949558812554945a9427f0b45d23454ce10f0b45eae5b89fafde6b313e528ab3eb062612ac109cc662621e7ab30b33cab5fe11655c4fcc7230539caaf172468ea264fd4993bcc4e5e6ff59a04919578b9e61e5fe4d90b3fd17272f352516a50f3598595264652aad9a7f)))
(br 94
(k 5 8 0x1138a913a687fc54d70904d96f152274d84a449909b42e522129b0d29490b84a44d6bf)
(br 129
(k 8 13 0x1661b55a793046094d19cc1558c15345994aad5bc4c49d5612aad5bc248993d3f4ad938d128e35ab61ec31864b83fb34d12fd4a2dc6696e8f2fc43887619567f5985b946d1254bf60844982ab05ad0e55a256660ade3f1d1565a94d4754a1e48914a295361e489295874b16e52c4c534f26488f28d12cd5689724a9a89299a9b28cf2a55f92709b8f9515fc745bc4c1bc7b0de47d064e9bb348999a4a866a943da54f21364ab36a27f5992744ca1c758317166568fd14f47d571d0b32dd5b094a89b15a60c9c56b0ca7a3f095189529a8ba244785b9bc40a3d1225444840a6d935108f26e9b093fab59b23)
(br 143
(br 86
(k 8 14 0xab2dc0f3394659a324b789c5c294cd39a261e4810e60f2a52dd0e66884d5e26895985d2944db248b90e45c87aba05470b0f2b18832cca384884acd3126bfc939fe2acff0f21feb3648b744c5d9b25051c25ff15051c9c9b7f8b328aa30448f2b3a2d5e1628d56244599e56e0734094b0b079399ec9f0c63fa1cb72164f96e1d6469b2d8c9204992245b88bd450255b34a794517598d451287109409323ca6c4087fd15514489b3c9cc9b1d)
(k 8 14 0x7e89cbf626b50c189860c4dfab707e9cd234a899c749cbf626ab12a52895212a55b90b2dcfd055c2d124d94a5bc7582a3216224999a88ea25fe42cff4948bb354a1317e99a58e3b6b5586499a3c983170894c89931bfc0fd4ca6c91336621fa66a254a09944a6ca560c2d46bf04399a97156438cd64a6d6a34452d92871fabf1e440b354a294b714a4d9ec64a1d2a425130faff09bb1a12264a514a28d32ff2ac3f8aa87b38a5a6e4a132ff17ea5a6c4ca6259d9287a8821ece951364a94b135bc746496e16f0b2169196f31099204c9a896f1d4d90b28b1d0b733cc54a2630b48c296731789bf44d8a57f8ff0c6a58b8ff45d6e54c95a3a9892bb1c5c25d2b0b12a1554aff43b3512b3))
(k 8 13 0x4a946b7079a4685cfd2aab13655ad43f8a327f13a69fa66a941a4c9252793354a44ccd079c4dfa66a94256cd52bfd12b31e60a393a961612766a95febf04f5fe9b5a89ea6ca322f1327aff5b866a947fa6c3362ea35f88596e9b16ea5079a2e6f4ab348993344d678e8999e89566bfc4385f8898999b3f528c94a88ea55827f598bf0598b328d7f0b9e90b17ea57ec9c3f9662dc5b95689304254feb39e86897e1fe7ea51364f94ac1a6826e168bad45fa95fb1313d5b97e1827f59bfc939fe5347f918a514aab28ca384d99cfeb38bb369285)))))
(br 133
(br 68
(br 137
(br 127
(k 7 12 0x4fc2dcda55cee2dcfe07f5739cb55a64acc5b96a09596a94ce25ab7489494e5314f59229a4cb04528bf4cabb2d8ea6c17e3f17e6706766a65425292d1024ca8450d7f9cbd452c455a26c48a9452ab56e8b09ebe55a5f91d2334d3c91d14aad15a632dd165349891d7ad758214a3aafc3bab4a6d265aa3)
(br 95
(k 6 11 0xa1122ad13f11543d1cce334a54555a264cd2959222a96cfde6b30ce54c4094b178e92264a6c1231f2b93b56c64c9c64c5cc6a322e4fde624546ab)
(br 143
(k 7 13 0x43ad433a3a6486d2629548adc2963a4890e4752d3344c53d4e4ce5c65a6525a66a456e17c9b1ea474c94d95d8245c9119a529225721d5aa31324382b9e4655b8a12dc50a1c7ea643f52dab95d32a94a593d22f39abc74ce4f44796f4527247452cb6c21e6aa9ed5d5a15c23e7e6364acc398c92b44455a732222bab8ad2456e09e75324912b546ab)
(k 8 12 0x7eb32ac4d84aa0455cabce62ea55999c295662ccab50bcc34556911113d4a63b8a11094e6aef559956ad14a5baba19cc9598c15088b2ccf9568b31e6a115af9938850cb2d1825299232566f529a7ea5a8e92d474ca475ea48a844b448cc4398aa52c65422af197aab62e8f048a3d42458b5244c94d957142f332491558669bc8f14b572ae4553d3f51ec922a19315988812965af359848a2c55ceeab12d7989c8e450a04559865290f1125a55632284cd9c9beaeb312d4658621e2a48a3d5b3f))))
(br 74
(k 8 13 0x2a4ab2dc2de72671d43063e304a57fc749116e55b24548f529491324489eb0f518475fe9b19248a1ea35b91d3d4c927a292699690f2b691c7e3a9155b444d90744443bcd562447ea9452a5a8fb344c63e295fe23a64b05313da6d46bf109438bf1318f97f1d4d93d475fe1bc7fc750f7a91921ef5668989faa50bf96c2410f118797e21c98a6e3f1d05fc64d2cd03f6771f43cf65b8cd43cde43d1f43bd4ce1ff3d474ae8a8d9e3a4a67af533592b31225299a3f97e7f866cfc6692252afc51bfe5a19a529fea30878ea12989feb38f85fd542a2b343c7421d665fc24a28a32ceaa9ebfe22244a50757f8de732ac7fa8c43d3f3987b3f90759d2b378cd7facdeaad)
(br 95
(k 7 11 0xab2b455bcc56acc15a8e93456a3aff508a55582965aab798528ad3dc9cff5989da94cd127968911a2a59d97d475b102648c9146919385199cf3246120631d58264a8dfe28c7fce49132484a5a7ebcd4b49)
(br 102
(k 6 10 0x26e61a8464821e8f93662a51e6a1ad825a8fa94ce64cc440a624c4b2a19bacc1f27f96a3225a8f9dcf508facca3ab8f65153d7f936b61666f2dc7b0f65bcec47cf959a1c43891378913fb0e6ead)
(br 81
(k 8 14 0x18652b44a13d42dd364394a3a922305931f09eceda2508fd5347eb45eb0f1227a94a43d1f4392d3d4889eb0f61ab4529861929b15256a1c5092b56b0e6e424f529454a1c50b0e922b71d2462de621ecb7608f5ad92d5299c4d9d43053652b2452ab63e1827d15aa50675992b56a1c4552b56b0c263177ad6e1e142671d4c97f934528a5549825247fa1ef50918fa1e7fcf54230cc1091559827ac3c558915b94a2dd831f2122465a3063a3d61f6715b87cf5a25f)
(k 8 11 0xc35ba6c0ff3b4754a47586525eab30a515d3dbd4ff459661fc9ba3d86ad1ea3d55a11f8ea6c4b44d5090f4fd5ac30d18e88ec7ca198898aa4a12c87b4555ab39b8618a129566672445093f52bce928713f61864acdea2cdfe2ac23b0f55bd447b0cff3585b9d4c91429124e2acb321e7ec31564fd5219cc959bd43256624552ffa481325495ab343c74f50f547552475665ba6c3caa26089121c88d14f59f9113cc50adc971424455a8f87b0e6f3d))))))
(br 58
(br 86
(k 8 13 0x51bd447946c312d47d32cd14d4c5150fef94397e1fc9925c2aa7fa2c9796be59a7110e27ecd458cd21d4628d2310e22229ccd233c9468f19a439fd3627e87a1c368f21e5468f11513647be65a7a9fd873727e68a627f854cc50e48c84a0e91a627f2b24fe228ea12146772f662ff4d91d20f2d25a326233d19331668324ff45b347fa6ca306d1ee7e326624c529839cdea95262b0896cfc4d9fe5ecc4da1428f2fc4b4a1ac992ff0a9b08c91375998cfe2a284bd3fd1527e27f317f83c94c7f28cab8fcf5f313)
(k 8 13 0x20ec9066cc592b710948af49f9fe25a8ebfce6a91362f41925341d1348bd4334f583a6295559492f448982f50c998a5546bf11a6093d3f491c752a2fc6490e5b97e475fe3fc4d6a30c4c5159e9fa48e3a9b54898cf44ac744f4956496e4763e6911a4c9094752a7711a48887d0c7341d2af555b4416e952c29e97d221f31f1f33d89825c5e97e5b497f87d2457e2dc3c85f54a5dea07da4bfcf56084ac745ba0e60bd45fa3e0df319f91f2473f7c9831355848e5a9888fa8cff2fe561febf9cd24438795b8bd2dd4737098a471d0ff98a7f392f93d0ffa6a7b397cc4d3627f312528ea5b3725b491834b0475294b52e60bd66e3048f04d96bfe92a31fe9f8608c147c9c43cfcffa493f12e28c8f60c3e6f3d0be7c9614f4f56092d7f88726c8f9fc4d86a1))
(br 86
(k 8 14 0x459669d9e459b34799668717e398479e586102a11234595661a659a0f29b0b33e4f2c30f54467e16a9dace3e8714222e9b4087b26cc34cb366e4d1367f9860f53da6cb32522665ac304cbe5873d3c9272fe79cfcff096d567f110c39fa52f513d0b526d55671f43884a049699223f314b6135d23e8893f156799dc4c96c48d324d96be59a49c2856679a1d7e7108ea1232662b38f843acc4d9e6770e6919e65b968aacfc296764dca45567e878888713f29a6c731023c91f4c49a3087b94acdea95045d367ac644ccb6ca48e5229b09068d841ccc532284d11e4999c82fc8f96c5e336523e57450a3ed11c8d148ca54a23f0915227e96a0496a84799ca336513f8c952464a99dcf493846c7cf52847329599314a45d63e9fcf5f24fc5489b10268a94b72d1fe3fcf9458a9464f99fa862b13)
(br 80
(k 8 11 0x3062e2fc609967f133fc44d323351352a6c7a99a4fe26ab17e9e88726e6210e94a55ea25a4d14afd27a949f6264d443cdd172629d88189cfd9ab308b2262dcbeab9ca444c90e9b915294c1898b529452b05162465f44d5614cb730426c87a5aae9b9133362e6759c745f818d674b2fe7625455cf64e21c59a54bf8e85a956464d159dbc96afc276fd988810b2b449aa59693d2fe2b3f8988ea4eb309f964395997e4ccc59af3)
(k 8 12 0x5287fc4e3a44de719091558f332515528992d44b47d79a9632bf040c4d1d3254a548910c94da957e12947cf2a507952839c4d531d129528bf334be2948d26b2566f515226d7e1eac11e43c9524a4871eab7204b31d19af311f989294467a47466cc49e96f3b45d297ab2566950c326d522948ea6c2a47aa94ce295e6b343843ad49927e8faac455921763aa99e85aa6cab1363256610f2d27f3b79a957e25aa526406933a6c8b5285fa95331d15216e5f5594a911524a51d0aca9a4c4c3b2cfc9b2d52bce2644c911831d3242fe5af30c94daa47fadd2ad1)))))
(br 138
(br 68
(br 95
(k 7 10 0x2922b4c992acca988cced469f0c94d852b24ad5989b30547170ad528a32232b21252d1c26b269214b3b28f0949e4aab09a688a12b4c6325362649b0c14db248cab5661922b4c99298d46ff13f1569aa332d5287784829693350ad9da5b197fbcc569924d89b28d3e15aa5325475592d146c10a34f92d56c65fe1ff193f5e713)
(br 137
(k 8 11 0x23ef93fd0f0b7a9a7b1d27a0ffa4b056e7eb249f93d1ff199d85499252c9c52bf6924fc2954f8cbfe5af311d61a467f94748e4e0ff43aa4a327e87aae861223249b3d4b4968c92ae3f1d5b91f48dfad116e7f8ff25222df3271fe5353f193f68e0b79ebe4a6bfe1e2dc45a534313b54e62fd8e9470de478fe693e49e9f30f0b8a932d8c952ff14d3e64e549fb3f79a841fe5ba2e864fe3230cb749c2047f2a5e73f232ff9692712259956b78f83fee2a94a422dfe9fc644fee29e93d0ab4db08558cbe542ad)
(k 8 13 0xf311d325564756e9b0835095222d5aff1fe87a6ec092724b0f4dcc647888a5b3720d5a5247fa0da2c30675a90661949494f3152474ff5ba0c465374968ec35084959214b2d285e72712d79cc49692d98c74324799927f98a323ce9292ced662cc9d9873713b599451fd872528a2c28faa63a7f8ff8ca0d5a1e727276324ad93a1e4ec7f2b42aa85e64fd0f88b0c2dca99bc744745ba0d42569331e664a5b3b59bfe7a87106294c1649e610e831825ba7a41c7460b263e5448b304a5878304a5a4bcc60b2454a0dfe12d48c9c0baa9439561353d5bc745ba7a47951152c187b0c47491969161e74960bfd4230c21d525bd1c969431d324438c961a3c30d0a9f08b306770f05496f1d3385b84d2ad531d969821525596f1d84c7da224af92a22965a84a34529ff1926e489fe1cc8fa1e1261aa55aa3)))
(k 8 13 0x3fcc33cc7fb44409a230d5226ec364845bfc88a5ac37cab42a5e6648ab2cc9f1664ccbe4de7b1d24e9f89edb42cc93be54b49a79fef35089b30c29592b304d935928ecf5a21fe7c9273fde64ec7cc9efea111199afe59c7c45d3b4d9111f2a15998737050bce4e6193f9d9274ec9fbfe7b2556a1c54a3a0ff8caa5e616ef93fc5b8874596655d1c40aba10e4d54c746087d305f22cca9167497f80fb49599067ef3508a109127e92508b727df2166a950dff470b7509320ea2eb052d54c75a23fd3f1e62a5fe187370992a5e73f2dcb42dc8754a1227c4da1cb72adf31f2528c92948cf33fe5a4ec43d1d233ccff458b8bfcf39f93d10e7fa2c43cfdf2a156c4c3254a508b344d5a284ad0a564ace2e096d0d42911a2265431d0a5135a2c9132488f950ab5562ac25b25388faa508ca94992465aad2768e8fd89a85e6bf))
(br 85
(k 8 12 0x1271cd5a48a9426cb73cc741ceb625b2983bd44b52222e9ad6dea244c922ef513549255a249c52c655aa30c94a949192f9939352cc1e64660c943ca563a079888c94ac1deb3d0a5325474c50913192ab71dab8476233319256acc8894a733d864a6c39cec528631fd9327223098384955aa5464fd51afc8e848c74f247582474b1c8e5a12d4f6d7299389fce43467264c8c968d19c95398c744f6ae9fc45fb13)
(br 89
(br 91
(k 7 10 0x28c951424a91d3387912a6764a6c272fd4752a8987ca264a9e55aa5032c75424a88e9faa50caa13384d285062559224a8998c8ea82671b489889bfeba8bcc47fa1289be55a8712523265123474ca953386921d060f2544ce956495112a21d1e7920c31a5d5acd)
(k 8 13 0x1fa4963a56992a51319ca3a2c9929b1928ecf420dea23a5299cad325463257e14b393262614226a7ea33395299cad06751892d1536c96682952b1d0672b52af50fd474ce56a8c56afcf7170ad52992324551e48c99d098ea22574fd0f6ae95a3d5fb119f8833253d12792ab4cd7c9313d44ac75130fd4654a4ab348e99a8c9fa590a12a4ce830cda8a32ad1f2668b1b366a3d47a96b58e4acda88f57eb262e870a94388d4a92544c958e88d264519a49a93d4755228e328714643b350658c8eb052717e0f29b2567a10e3fa559b516483d90ea90f54ac6438a4a4ac9d5aff))
(br 81
(k 8 12 0x45cff1fe43a844f93108997e5aa58b89f91b443a9226488c9faa54f89ca3a6498c8cbe5febf1fe294ad9f33b2272345cff46852c5c8314a958c87a9ecff2447f8ff7ca1d52ad11d136f58b93e23a64a6dfec11921b464c5d824c445e628ea6c45d3bad93b60bd49ea5a8ebfc56c48d3badd8e3a2465d96a45423d5092267aa135d2273d13e48c89c5d232d1eafd1820be91296b627c3ca449da2ec94a8a110e790c691a766589c75a2b7)
(k 8 12 0x873fc9f111204ff43aa4183137a89ea265d48913212f94399ab70cda8887336323fcb1a5b13227093d4438318ae2ea8494bd626912469d9fe7cb356ead092a271711d92a26ff12d7f8428f3173fd92a515381a269f5f9133fc7ea3a7fa7a7b04fdfb3b3fd0644e3a870c6819061fe8e9767a4b53d12329c7488bf6269f548272fd8989119cc966c5c339062266720e2e64a1c5fa26ff5a85a9f2671fa8e9e4648875a88ea84f260cf460a0640c4f6728e9932368a548ba3a2152a324346ae4892b63919f22832911d3f4be4192d474fd33c5d83133356e9b))))))))))))
(br 121
(br 104
(br 137
(br 80
(k 8 11 0x41c93cbc3e92752a7c8cafca6a3a23437b0c45a965a22c2158719187270c161bf67aa701a662c14988d2b5221fa89156f91317ea5224caba565d9eb050e0bb5d2534d2532d52b14484fe628294876288b3fab41ad4a5398a54a364a2fc35aa452b165af71662534d475164a51d608b32441ad561a48959a965a2949314aab10e52acc968a5224ee1f43e9fc89599bc295165992147444cb5565f9f829d1655be47ea5a890fa4394ec109129ca54581ae5aa5559fca493fa68f99e8a7225fa22422cd653a965a6f97879224c11ee3c9827d11d4b4fea527e7b8a52265a9110e21ca53f81f67e609fc7949acc2e8933e83fcb54a4fd2d48aac609ee4489348a8d7f0b)
(br 73
(k 8 12 0xd645a9c4c58aa920262a7ab3055d0cc55f8a90d6a714ec57f9cc5596a224369063fd13311ad522aca9628859fa629f2bf15262cfcff59a1c7c8a7216ab2529f9fea93690b21296a3aa9448379464248b3fcbf539b58a91112112608fd42cc57cafd463e56a11684982424c193cbc8598a80a7b3f10b3f53f2fd12217094fdf21fc62afd83575593f3fcb39f3571fe9fced667d0939ad3e2ba8ecc47d24e6b978ab4657e23245d351d8081f676458d7437b8988d6424fb2f2433f0899893f598d72d0779fc749da3a4ee5abf8585fc25291f245a767d0e259845cbcff35a341b4e20b619d1a71aec941a5161fe6b2fd829fd344fa5e9f8a35f92f35cb58aa5)
(br 150
(k 7 12 0x14a8b4f4a19669eaec0ee41cd68b5289108b3b8d6a5559070ee2acbe5fcc5762948b2fd4e186ab14a8b146559ac5295628d7f314488d09a44a94294fe3242e8dea544cfc2254abf59c2c27cd60ad45cfc51afe16176a917ea707f45a9686f713e1bd1a08b53946694882b67e2fe62599bc56a050e2cc8b27c3f91659cfc40912bf29e9d8f7459a54ac5)
(k 8 12 0x11aab22d3d0fe2cd4b358a707fa5ab4a54587ea54a6a95570114e54bdc51844d5d562b4a5458a52a429512b308d294fe4bd3144aae7e2957f0b1314a8b3a79311f47ed5e5e262a1ab4a99faec459465988b2ce7e28d7e10e4091aad18643aa57643cff42ca3216a524aa97b852a2ca32ccbf14d5294654bdc3f48d518439dcb354aec17c2fa1d460be8b5354ac534cec2cca322e026289d9176d14ef7166c54690b8288b0b31ac8b52c045994e518b31172f4fcbf52c2c28e1648552f708d22d4e3dd46c5a6862a8c7c91260a9c10ec55194eb39e8a32cd01152c529dfa85))))
(br 131
(br 97
(k 7 11 0x25a5486b5692d2b51e4b5570b12942d4242e5aa715a1de7681856a3c5495a4f9566b96aec558a508f81ab602217632b41ce1694cb54e40c46cb577210de648a14b6668083baa57615a29d428f15a549420e72d539be17050a512d48a85160d6a1a3485216a1837a34d72d216a153835a348513b46a853ef7)
(br 127
(k 6 9 0x46a4ca107d2cd26bb16612a9aa4f09079a6c642965e8297f2549b1422d5a5994d42892a326d1665a9f52701)
(k 8 14 0x2032b1ac96c2c968a15a95a8b12650850c2e5aab126404c555835ad447ab4a95d94e3148b206ab2063b8773165abb1529398a9348853ca456c041cd5a3ea5abb0935494e2067d4b556c54a8a71033ea5abb232930fa2549196926c55f846a4c24d1a2548d3165aa70bb4ee9a9692d12343d1e35a34e6a90811227b9d88f818c596ab5ef0908d499422846b2365a24e6b48448cab39a764b64e952764ec96bf08d4aa425fa9e522cb21254bf12a594895fcb44a48996896a4e5e1272d5fcec1ae9a2ac94a2caa94935cbe5b27858bf2065fd3440d5b2780849a0696a766b1094689dca44ee5309ae90925e9da17194a456d0b3b90b93d665a95119968934b6125754d0f72d9dafd8a2172d0c596a2c46a5685a4c3165a4592b49c249aa629685fa4c4aa6e8b9488d0ee4a4d6a9116c592cedeea5)))
(br 128
(k 7 10 0x12f18aa7c8c2b4a597b0c2ce46ff10b569563f54e2b4a559c9c59862a9ca6a7ab37fa1423cbf2cd0e0a5a69b4959667d4761223c52a9c4394ab39382952b8c98abf18a8ea9c116692964629656b37fa4c5985694a8f2fcb38e8569568316a1ec30a955a8f146b30a5a6a3abf8481ad4a8f11e3facd8703)
(br 149
(k 8 12 0x8ec0c28d521673b46c2449c60a5ac38289384890a7b497fa9c24e7e2922ce5b274bd4e25a81c74818a8aa5270910927f2914697d452644a9428d1224f2d53b0d1e4b53b25a8ba7f1d11d1472d4488711d52ced27095fc2c17f2d0a6a5a7b5fcee1640dfe02fcdaa53895214a8f29d1a930bf5288f56953031132d84bdc2fc96a4e4b4bf9dc2d4a23cbf0962fd463e87349d3b46a4c979660f6ad2cc3dd2f92a951e0faa55fc0c8ba1653c8fa3893a7e8b13f3bac859cfe0a2b4a529dee1a489244368e6a506952a8d7f2d848ad2fc41884a4e92a711911b09498a581acdfec5)
(br 140
(k 8 12 0x5997ea5212618c324c3d98649cdd4a10e3fcdd0f59895284b512b0925a84a3a9d84269a96a3b3749a957f0b26212a8d0f643ab6126183fe629507f9f52eb55f849cdc5190f091324f4ad234998193b49bfd66bb12a4ed2d9b845a5aa3599032172d5f8a2a06ad0a59b959598a55fcb61229449acdfec515a5f885a04694a8bf43cad92a24d7f090bfa6a5a254bf848bf8ec2d4a25e6b0d74b0d6a5cf4bb7f84bd0b4b51a23542166529834b11b0b429ac5095a4690b42a8d86a7)
(k 7 10 0x628bf4edeea530c5492224ea73dd87051223dd4a156a761c3c2fcb3475262948b2fcb350bfc29cbf7b88786b4ee5ebb24e97852cbe5a2fc7b3fe76c51525687fa9e4648e5a18aad2a4bf9dbdcee2941ed4b371563fc294d72fada9c7f94ab30912965e7f98abf49c244797e5990930c246127fafc2a6127facd760a907ba1a96128f07f52afdee2fcb3244ff25e425ee599095fa958b03))))))
(br 98
(br 137
(br 87
(br 69
(k 8 15 0x3044a582214a18a9747ca92a5c8c3ca947c92617b5d524f991949455624fc2d9062f94f476087d2f43ca3502034d7549918792e97c4aabaa4b0450be4a73d25e93a7e1be9e6084096ca75288108d2b9e5672b0a5488c12c8aecc4a7abb3d1ee4f4f7a7cb45992d60ce44b62e175173dd2fae90524e15e57151ef2da7d24d22ccc1294f211b5d14b2d84994848f930446a954e93a1e14aa7162529569e14eb2c8c3294ea58b9152927ccf4a49f34d29e53bf47c962bda38a3d3c23e171729d03190be529f248ca5489193e5022f42aa12f9102b3294f2ad11a4f83cbe4b7d74fe2354e3e5ee2c47949865232613e4469cc7d2baa6a5a6915a969e54a2f4f9464b113d4b6b28c9e502213151f3254641c479286bb2907e43cab978a117d3f3d2e8f742c4aaccdf07)
(k 8 11 0x14abf17e9324a7b89360a0c5f88d59849be4fa41c49be449a9452902204a949ace4a1827ca0c23d4a46ace2e3e5314a49f87d8a8b32fdff251464651a11b3f968935e8a52a55b099d88f1173dd3e8318249e120f238a964a9306f46846c2446a4e409532549ace565b06f538a55f845d7e871bd6649c7524ef90de2d97f0949c2c4a89e9c47d498919e448ca53083f9e4fa8d2f860a4c7c92624cfaa514a42a841fa969e54a955f81852a5191b231425f0fe7b926f90932c9f248c5d8b88d84b0506ab))
(br 94
(k 7 10 0xa30d65da9c8aa329884792b231f2790859b51ea9849cc2ecf722d4e273050f729e8ba4c54455171910714723a2891a4f498ac256248d07107a2c2483c6424d5646546f93c9f4a4a722ec568f7519bc519e48a9eea9a083dd0b519075dcb62e2b42849f9195a5f45450882cf4f307458bcab72d11e5f907151460bead41d162b5075dcdc5fc2e1291)
(br 80
(k 7 11 0x4c48a82adb5f22b4bf98a1c0de8756a441143ca5556a5042df2608ff98a1c96a4546224c13e4438453fa9557170d62928d488969cc8d2ad4aa715a7c98221f31156988d3152f88d10ead488ae8f95262a8d252ae8f7928aebe5498aab49894f4ae7229b4f29e32fd232a495d949372ac6f22eaea3e1615b597bcb54a8b)
(br 73
(k 8 12 0x12b54a1c54a449f9121673b3c88793d9dac4ab17ea36086093f44aadf27d087ac4d61f56612f43d626b13d9fa1eb3aea2c0dab10b395aa4894382c5066d225072fd222fc558de5f8f34d1168d4b54a20f5d22d3f1fe224bf1673d9fd24fb2514a1f2652350b2aec612536a44a5968a526e58a7d0f45852a1eab0964294625ea3a5aabcace6bf60a9c3e4bfa49462949110b97a1e294955f92c5fa8c1965e878913057e7dae93710ba490b9fc9e5a166592256515795a5444be495a32294359f513490c11832f1673f958ab29cb383d751b09)
(k 8 13 0x478a94fc8c549bc810b12a53e51bfc458892a4de27cad2a5022c4a32a5fe8711e298de0deab28c921573f2f8bf2cc2266e7fa8e762cc51afc8f0895597e2e1fc224792048d9faed5b0def79288cac48ca047908156a2516a50a5598359e443b04f7518a31063f52aaeac411b15a68657e94925632cc6baa5458b12a447a1e5fa8c4797ea584852aaca31d4558a32ae463788f52c245d95648caca92ff3aa9c5195611b232054e2928ca53171598c93faaa930925683d74949ef4f52a2e5a690a3549665581ae9eb302c693153e5eea321e7c8493e4249f357a7aacfa0874aacc7ba5aa31f23e4faab8b8b3027e9a9e89f8ad24fab12ad163dc0e4459a5627d0d6ff2161bc8d359575706b7fcb54e85)))))
(br 131
(br 87
(k 8 12 0x17e7123285a541e4b6859f42a65614b529e4a92dc945f8bf9593b2fcb7092ba7c97e2fd2395a9c528811bd2a4149529d1a0f237c9c5d1f41e52b3d0de828f28d49acc929174044792725a587d0f27c95325152a7829094949294e1e48d13538a4613237b9235891714a40c9484a4a932457e7b1254247d499090f27d4681de12f724d0b4aaac1a6527c9233e5097b871494ba27aa5a824a52249895c25ef2515b013c8790b9aacfa9696450a04bd5889ea175911a5167a1a42ca345dae93d55437d3e5b294649681651a2eca6ba5752d7bc252a8b)
(br 127
(k 6 9 0x54a9c54a822c4fa2a64a294a9256b1849254d523232aed2c84cad4e932561fc16cfa939dacc598952349f1224651aa7968a727d7a4245fc9526bb)
(k 8 13 0x2a49f29c54a669294e931293592a3c95a5881ad423cd657a8b15d4a9ee5faae2baab12a8b116ad5091945d5911254bdc8bafe5a2074f14d3594d508ab81ccc536327cc9453d294654e4be4b2d939154641edf325079499190b334c569e17e673dc79929f41e4b13de6e0ba3ccbc4ad42b11f2f7928aeca5194aa2e76a51525696256c4aaec45bdd4a116a52ccd227cab03eaac92a952a48d7427d7606b979c55659a349da5e13e479cca52468aad81858c9c3992f2fc960f2953ed74598aea94ab29e5e8d498ad0e2ab14e55a5446bdc12d2abf12749ac45d8a72c4ee2c4a7348bf49a442ac8b11655a5492ab655a766b9781952659cec8b5884b0f73b5f855869459dc98a35eea59685593e53d153508b24e8ab105f96858c8cf74b43dd3f359ba457b09)))
(br 128
(k 8 14 0x284a69fa6914e40ca15688f5e8b1304286323cab41428ba7814e8ba4a862efd52c9c2ba691e4fd2b6568ca1653c53a932b2fc5f94f4ad46fd11940ab62e14f3de571542c7b8248d32b518bd5fc5e625052529622e5b95a3c328b13da564e616a70817e88156ace4eaf0a7a48a32962edeea72cc28e6abf8b85ea9c2ed4e5fd262a176a726b17494a6a8b2b8cbfc15f2b7b92553c8aa4b2b5883fd26b1126538935fa44a78ee1e65648891d3c57a072b589f6ba1e48aa444785fd1523032bd5a1f420c9f9b97e8aa457b09)
(br 132
(k 7 13 0x549625f8af97c94106af1828795a6e53857a8d665fcd5150aa94a6d58887548792244495b3cac692514bf2c6062a55ead12b0a7578892fd6e2e9b9fe0839d90ea91829515b599e6b2113150a553b065e24c5391f473fc11c5b9594e22e6ea52cc36c544dd4b5b588529b4b11a42554a296b6790ab2b4ee51a257f2d1155192a5f88323cbf3c8479e52d45562bd)
(k 8 12 0x56a9a7ea842fe2f2d2fa43e9a2cdfa43d1699a4b3b0aa968b14dd16117969168f958969a51728e4b4b652cb149c95660a17ea547eac54f2711e43d065997e3f50343cfa2570343e4a0f695a3c85931ad895d154fa5acc5194a2cd2a1035b98afe2e1628b0bfa69672b28a17f3917f458bc2d4eaf03d976955f881a55662c4794184aacc959314d6b6bf8b8a89f4a8a94515510fb0324cf22555e13b3e9e440aee7ab31122568a2043c95ead4b54a4ec3dabc9eaa3033eafe4a1354bec66b14a6088bd44f74b24ea594d3f6a229a6094a7329b5196cac5eaed4eff)))))
(br 128
(br 89
(br 87
(k 7 13 0x7b1168107b5f881668f242c64d2d0e2047945a9421c2cad61621d1508733686ff45a847f879528a096d02951194f6461c6562fc858717ecac44d231f45fa5691dad32256959288520444d927d5acf67e2d52512a9e96a7d8383ea643ea129299aa5216458fd334b6494cd37a544290224b21164c1204fab593a4c5092b0ff234a92b0a14286f4ac9dfa28c8b10737c2c4a8fd51cacfaa7)
(br 129
(k 6 9 0x14321c438fe10b56cdd7f091214950b1253fa17099b8439fc8f26ebf8bb344491e0cd52cdcfec3055528449267966857d272b2130b478c319b5115a50d3766c24ff27)
(k 8 12 0xc319a334ff3eac43e8aebfd1619a439fe891468184845a247f61ab419a890f2335128b61849d238a923a6ab4cd84a9455a7e2c499ab90b1ac7f439131172713f89d349fa4e8bbf445d7e42e7f5752835d6c53cac3594e8b7f83fa543892a5889544c5c44ad59a8502d5173f89885a56bf49c22e261c4fd95cfd0e24abf29b070872fe128e88b89cfc92c9d4a57c85afc9588785825489a0bf50b89cfc1e471224955267f27668336932316266d0d1315791d6c4d49ec6646bb13f57cb12951666cadfe930792b64e2aea4c9d9a0cd4494945c9d8622ecd0a79b8fd466725767b13156156a52d8cdafc9cfe08917c7f3ec4c959122f88ac9c56c4cfea50fe3f47f55844c5cb555e1695b367e42cfd47422efd899178ea9489a1695a4a11243bf4ab9fe2ecd5f91715a49d21668c30ff6ba4a2c294c11e64e9f927a4cadfea1)))
(br 95
(k 8 13 0x2bccd2928197b090af4265f1506b23ca166a12142cd15ebd98c5c978af132bd8b85ecbe071d22e132bd57925455177f81ae066d10248af61214e5aa84790f640d7653c872bcfe991032beb6478bd35c263b3522e818359432f1431713535a57035288f25655a862624c9994d9ba57032f6122ec97a565908524d624bd2b5295a5e9ac95a85fe45c56d1e7b17aab17a56cad5f1912f23298cad5e6684ca4d370af53852982449ad6b2f8e850a9495abc5299244942cd8b889304959768f14a182939584854b1755a84538a52bd333189bf4568a77e9038e860a9cb524cbd112608ab112934883fc5c90a7e9352a8626226a52b48ea4c534ad9bc0c28d132b69abd84852c0c5aa12bd07928e2e2256aa16683351d5087f98c5c4ac24a319a1c495608b583a4c0ada3cc62e23a9923c334ad84933319f9ed5f0b)
(br 83
(br 87
(k 8 12 0x8a3899327064c9d634317a648f74c96307083a188389943838575624ad0e460f7a1c5d0713d254f7a1a9f232be12b35486462947d2b59327b582b993274bc3262a6094b1722e4a89ec8d270b22ac6563431fe2962e304a5938c129633130a11f459a487d2563307a5a2c4c99215b21182588b150d36322b422d2abd3894549c285464ad2420d624ad5dfb2b1271ee622b51725e37cac45c4d4a52c8ca7b4324e254df2b608ad24e89d2e0f0b)
(br 94
(k 7 12 0x11913948cd24e52752d07103158ca2cf70ab9192624e4ba789ca4e9397b0450d35b1a9a4be1648c9bcd515176609634d26a2c69b0b3ec24839821c65614344d2b22a839834b3ec65090fa388610f451a26c1155426945822e0e9192e815dbfc15451c244ad4697408a3304975084f1fea33dd32c3)
(k 8 16 0x256c344c84c9c4264e899fc28aad849099387d2b4fd8987ea94ad61cbc244d62b4fd98895cdc489bcab324fb4f162528fa56a561927d116ada5bfc3063a28c609ae262a27d528a50b152860aac28e91c650b5893e52a2e267f9f452bf692852be8e92f49c1fac1127459834997c4cfa1133ea3b2f27d221c4a6927a49f497aa31d24e2932f89bf54a44c306934b4adfe9324e3f85892aa58c8c18590746489a0e8cb04454a55445192ac18c81a5826b38cac27ca6c662625e3f9274fc4cffa4a2c8c98625521576261fe4e30c8cc4d27a4aac8ea4e618b19831397c2cfa1165f224a48994ab048ea9e1624aa2cc1939392552152626a514a608c151b0dfaa1)))
(br 80
(k 8 13 0x19a619ff0744c2d8d62526b225165584395e455fe4c549484a691252d2c4cc56268b0790bf3f89aacff430d61ae5644c9794999c1c456928914944a526b26e22505456264a549839fd160a4d3cff130a5334ff0755c9c40844a0e29e7d8aa2e261e52b22a95a0e8b7f84790c55c1c22d0222dfe89618792aca6a2a4094d90915a4a2d4a20e8b4ad5f190a5618a514a44b0d1e13fa6a9447a4e9fa262629aaec4caf29494b346694aab1164151e57b0e0f0b)
(br 87
(k 6 10 0x649327520c5288b2f90609f9194a8b42cfa099459fc0be8b3fc9d0b98c4c4192712b0b3a8914c41e6868b20cff0707b064c1e970b3a89911345a0464a94204991e517070993247924696a19ecfe8f)
(k 8 15 0x10744c1452ac8b448d62acae620891e4d6550c3a59fd1f271864ad4abc9133e8c317695c251f19048b0e0e44d073e884cbc22cab89cfe62102449923cb0c89c251f0b0335fe7b4b8c316309558cd30c3fc4d76244a50c92068a5f0c6388c33348e2443ca94d66f226619fc1ae32388feff458a53343cb0c5da16470d65da3230e165518c459867f47d0c978792969e28709419251f4a6c64a6d0c2ae86cd06b4fb0c1fd560f284aacd727838f71123cb34266a241cf2c3085a2499a88c348cf32707ba192351c9bd36324964e25f4d85c251f030494581b55d1c8928b5888b7f986488c31164b91e7d03fb0d1e810a33dd13a6a4e85a461217645c4c5d917070fe831226190b5d8811546d3fa3d32bd))))))
(br 131
(br 86
(br 133
(k 8 12 0x116bd05f45a841176b5e8ab50a441fc2faed32264791ac8945829e92132f798d74ee24e0bf1789aac98a322c6920b19094996c5c3fd76268b50a944a4fe1552bf313fa642fa2c2267f55899459de5a2b32d0fe44cc5211572950b345384591a44aacbe24448a2c2251653cb455866a2516a1379371223cd244f51344a84bd47b0c9087b948999882fe631714a252ac97686204a5898de8b22e22c9537accfe2648992a8b02d9dd324591ec33a87b132619bca194b98afd4eaf)
(br 93
(k 7 12 0x40a6425c989fd32a5132cd30c464fa2bb2322a8110248cb4456b291d26120fe81668816188952515253431127c85899a7f4be935113baf8a8d265f19529dc928bf8c92325e91a4a8c9f4469513f8bf8ca9612040a3c99a89fd9a23d87031328c9158489ec4d221fc8ca2c977f88d2328b23d86bd)
(br 123
(k 8 11 0x4a5232455e7b15e830811f83f1ed5e30caf37a2c334a544c37abd164249094994abcf640c9d9cc5762a2850392a9448d6b92b342648f3d9494952345abea27f0a4af51655855d24fa293032f45ea442acee49606738486b40d3b2a2a111622e763e4ab50cc54a324204f99886fa1a2c4a4fa98864cc4a6c242ca9329a19ed5e1e4ada5e27e768106f27694a7cd76b0aecc61294a94c961a34488539ed5e11a4f9ad86a9)
(k 8 11 0xc90d6c3294426b65245991655c4cd67716b898156268b5288b7fa842f51622eb22ac7d1228b89845957132fe121ecb317a50a2dfe116811dc5594914349e931345a854a06f59d2c82a96276a5a657e7b0912ea2d5e7f0d6a8a12244a53fd161fe8acc44f2545293d4a5226b96854b0d7a1cc2a6965f9ec8b57a9c90877948778a93f48490b34ff9e8a4a070924acda883f9ac4257a2ce067b0fe4257a3348aa94ff24b2f292929fd428b22653a4a32692143212ccc93faae4e58c5ea2c4557a40ce709052caa8b9ebfc3f84bc0cf622aa145a9632b1))))
(br 95
(br 140
(k 7 9 0x159176810c15aa4a9313b4cd153ec244ce7624d821e5092763ca127da6829d424a92e5aa513b9294e52c49cee2a4244bc9ececfa931332d5dbfc5e96a284998a8ab42d620fa7b5394b0954c96b3b05acecfa610b53e93b92cf526af)
(k 8 12 0x24c4ca9c4caec6694a8928496a528a915508a6ca4bb07b5786152bdc0a7a9db4fa5ec56622ec60a5aab0994994eaf334ff9e88a9ee7d335092128a884aecf792cec928999881f6633d2624f677254987b53abc9e8992262a4b576ff9a9c44a9293dca4c54fa969259d85ecc43e8e69dc96122072515650bdd9a0559f62b3107d2867e97a964c53b9ac955e22b3107d49cf49e91598aac49aee267f096a865225a6d2767d9884f5429301fe2e53a865aa51662855616b494c4611ee5acf5267d89824cb3aecf455a848b94e5e87b093aebdcfb315783dabc89037cb5565995e951133f898a267f55a859b0b))
(br 133
(k 6 11 0x23c9887f50cfc08b96a54968fea193a7622e7f2968f1164567e0fea11128b969be26a504a6267f50b343348999a6f44b0c53896c5c4aa4ca7a58a483c8ba66a2e26a124ca72965091666a54deaf)
(k 8 13 0x96a94c32bc8c8b1929f40fea50ff52a24952864acd10f498a4aacfe1fc418fe7d7f95e6183fc959a0ff5711e3fd252d14945a5a3ebfc60942c320a4aabd4e2c447a644ed23498b1a5b2334bfc3264a1a52acd5dcf42768f0ab58942499fd0f8989da5447a1f1313b3fac4909621428b89a9c44cfe44c388fa4acee1ebb528609f48928586226828f2304ba5a9f49592d0e33d23676950954589595a9d5e1427f12552834a352abb66ca42d454932589963226aa4cf5121345d235420ba46a84379fe4648d1fea989a25864ec9d9632d0bb24e4a7114d4b4324bb46d262689046a2d2653822e268d3fa854a4642360a2ea8452e32930a1a5a9d5e174a4a242be3244ad42329389b0444976992262e83fc4cff35a8492a1e214934195650ac4fb15))))
(br 140
(br 127
(k 7 11 0xd624c6095e96a9e964244b1ec52d1c8496a4c95c849ac2655e1347d848892267d5aa4e771517a2b64a1672b9692d4adfa494ada5c49676b39e897a5b4b06d9296a848fa2b54b3b8aac42c4993e92a568ad25513968adcee0612ab32767d0fb0913dada26495133ead526bb)
(br 132
(k 7 13 0x932f41ed0249893528ab15496c5c96cae8eb112a40d4a9694922f033e90356aec25cc12caa526811cda475325a9f41e526bd17a4c8bb1dca340ab6a214a7d2b4c2292a508e950ee4ee3a1493da3c1ee7693a69f5621353dced2d26f0327689a4c96a06498c23b95a872768194d56a3a1dc24a8e5aa544c2c9697a568af13258af4fb15)
(k 8 13 0x8bbf42ee2f03162539770f11515651942c19996a8bc2c58a165d94e58c49b056a9290b0f260d1e2e2ccf921f152b624d667c9e40ab47096a724d565da17630a72c496276b12ae8e409493e526c13ec4c40e3a2d54f45dfa3f444c742ee06ad2a90f40c29c9dc2d033ed3485925256071d176524a153bf4ce217131429d94d81ab4fd16240d7685c74f242cb10a49f50a47542a709a9f27d5a91d99a4d822ed0b13785ccd2525e85a26a71425886b284b328c508e24a94e44cc4599471385931494f95dc5e5aa505997a264ad3dc5e164bc89d1c21eb52662b2549853cf70f12553cfb4714b175888ba5e1c68e4f45551cad4c6970f4ac1f4952862e2147d519312870f49c2d4eaf)))
(br 133
(k 8 14 0xf74fc3dcfaa714949ad42bc9d9467d6093f598f74fc59947170fa5ea5b09a4a541d67e539298487f8b86d47449b35ee17649cfc6093b526128ba7f7b0935ea764fe7a304eb3915e51d49559492bb3b518a6c244cd7526f73e8559463e526a70fa2cca324d9b090b32aca396c5d13311093b8a51325794b551f44c913313f884a2eaaa632d2bd0e45d093e51e4242247752cb4bd55831a3c45e5a895193f2134927e4ca2f2d2bd66ad14649a5e9f8a37b89694a60a2b2f14a5985d0f248ce5273f14a60a2a0fea555946f7ae8a3089305472f126f7538f91833d13d4867e4fe5f4907f9facd6a112872427ea3a969fc0452da94fe14d4b1841854a4b5125b37aac2ccf937a8e2ea1)
(k 7 13 0x12a44942588ad24aa18a84f4fa14b5d27ab5495429328dee5b27a94896ab4a7a4aa18a9eeab1093dd5a9d8ad9684256652a548949aec2bca507d2bca549c5429526f72d92d42449ca442499224939f8bd2be1f153dd5615a4954a7713d4ca124fe4a930b329d2a4c9255295b2d5d9c44b5311414498259caca0aac30556a79e83ea92a113244cc62a133314b576fd)))))))
(br 129
(br 98
(br 132
(br 150
(k 8 14 0x28c55a949d95695a0c2ecab52c4c122959a33b0911e4899d8ad85a8c44e7692aec44aad4abf057cde164668e4dd3b53c7b8b9feb30bf93a8e47c8f88f9cc9b60c153e1bcbf08d1d55e2457ef527319162468a33a8b3a38634a54a1467549c7e16464378835f8af2963e1666f89dae2f5b25604ba5495a8ec292d154712a51ce47b82f9370b2cd462ccab5884ad465d936752aeb2122244ea1346d1d48db5cac2456e5d56b47d8e0b498fc8c2fc35a7e76163239589dab5662947b24c48adc2fe2e97a46534d9554ac38abaa7911aaab5560ee88a244bcd67b8ab4aaa44d94a791595b93e45e26277237b9234dc9292a38a5e5e5fa457707)
(br 94
(k 7 10 0x2448b85fc9c4d97f177a851deb291fe28e17458f8b11e6335b1624de6a2564da460217651937418a94dd163f23054d1626f90914eeca2b7374acbb09b48c066a44c951239586b48a4c22e91cdd229b15a5495f25d231ef3748aee8b07)
(br 86
(k 8 14 0x1174bc0e2a52dcda1522fcda6f157470dab7b6ca447c558792456e4fd565244e73051437f8bb1ee9b918bb09131a6e5e2269f2dd2f9489b25cf91fe5bacc7b0f6122b72467f9ed366d828b31369f0b39989b20deeb70ffad89b41dee7b9d9134145249b91a76f71362249726c3ba96572f55c94979fe0894f8de3dc5c8fa530bad84deb71722616da33b2030b5291f2532b9187f8f73d9f441d1a3da44a55d82465946a44a91175287be2529919e536234589ec3d8df290b1378f644d1b175992341c1de5e972469b0bf44e522950788a241cd124bac44a6262949b97b455745)
(br 70
(k 8 12 0x12f68cacad9f22cda31f41c389668cc4d3512fa292f9abd48f91f9792f4ee262ac9b16cd113e559adef250d14d89b578a2c7d1312560cacf55183468e8ba0d665d428d133e93644d23455d883bdca9a2e3d68f135582cc9b369a33712b2ec9f2de6f255260b6d14a559663dd2f0449a3397b89b106ab97c8d058f8f71ef358392925e82d262617695c8c5bcecff1634d95615649ca656245371c5772f2529d8ab97c4c9593b4d89b07738a95761dc5b0fa7155bdc34626244c1276d14da562bcb79b8ff59c164b5d)
(k 8 13 0x3db040a2c134536b7126b309ca571f4bda2ab09b5b93e2267517e8f8f54ae5e8327d568908312a44c4c85a470139ac420b2341d361dcbf5892517f5b48d469113647d134984aa8c9b1ec94a4cab9588f24c9b2c45f9c53e2fc47e6e45dea47e16a348a9420a6d123455185f8bf518832455f29415262fc5fa253e2467fc956224641d132f9f34505f83cd4828f791c955629e579fe2463ea312a5787fcad131831f15b48afd46931765f8226a349afd129f10b4ad4645d2b4d93e28c611268b8ff24d2a795da9420b2b929139d84ae4627eb71f4049dc4c8f98283518519268340566b12029292f8992525e9dca41c57680cd60e246a3ca44fce63e48c28e471f077919821844d99d4b2f25e9da6b0795aaeba7d)))))
(br 104
(br 127
(k 7 10 0x26e572315246acc1ec56a5c46accf251495bf54d4f553211664d85695448d5a57a44a5a4848536ad24ca55484dab4bb7cc9459a4a13659d155a1264d9673b7e8f925c7b11ab31364b98e7a2ecb30691f4f28307b0f6794d87941cac95c4c52afe9b19)
(br 122
(k 7 10 0x23e9b1361833989a42930a5908a59caac22452c067247e5b0b0a55483794aa91225f4b75dd265b17096c7d21ac8599e491a483d9266d54c148997e57a7a0d65fa26672be9a0de5789c92ea38f8a55fd6c5197e1ae274d0912248d5dc1e5b29)
(k 8 12 0x1072fe5a931232cc59afd262035948d564bd191fb011f282c7d6e9b15aa6851ab65a244979467bab676a516e59891add364ad471668397e6b2570549852a4c83a555645c7cadc14b2f48e569325248451d06a33de2e2cc26d5a791ee83919ec48d5252820e57234aaae8a13659906ad2469116626ead3dc6449c1c14a6518252afc83498839ac835583dd1f232ac833dcae76af14a2bc56a953616652a8cbb3782b5f28f93720e5e9b5b85f90757cec57d1c2be8ef90b3a3c144d97e2be0e2bdf24ad8226c6b52cbd2645c4ad832f0f933907272f93c9827d12620d424aabc4a49cbe4ce57860a34ad9288ba5e67a68ad96a955713)))
(br 139
(br 122
(k 8 14 0x11e59906453fc839bc41ab68f87b9ba0f51968a508156acc9ac1e42a91fa1e54a2a47959a6a14abf0bba7acc2ee262ed7e2ac5fa26bb37d345d93605fa79ed662949f2457f5b96d245f8bf4d8226265fa8c44a0c1e64229626294b72bd465fa6eb603796e3dd6e4e54666ad3f40de5bd86b72d5993b4dc28d072d6093729e20cbba194f96a6e4de96a3166b115b9a9fe1f46d5289b40afc93a5b13a6c64898b74d85ba6c2f66abf4b8b723c4dcdc3796f132fe9a2fc6b17eab2ec448bb2b4f23ea6d4a11b1317e528975ba6cb19362457e89aee0e1eca51768d0f6a90fab110689a256729)
(br 137
(k 8 11 0x20c245eebf0c13e8895296c1f4af9d8afad87d15aaf7c8794dc5b0f26f529ac3fcd62de76b308951844a7cfa41d2213f372fc7c9662257e6f52aec7c9822fcc62fc999f260a7e223e5fe29656d4ba69e4486b613f5b4be9a835b9630f3210f34d2729696d4a2bc5f93ea5119524f992bfcfa9b08d7ca0e4d894c1cc112a449bc28cbe59983473e83ca545d82f9e55a8d12d3f8de0c6229fc7ba5a6f56a254aab)
(k 8 12 0x1773713e9b0bb2b4fe47a1eb304baecc6558a34fafc549f22fcbb27e330717e2ac55ab6ad5989f4d8bf17eb31212fcaa24aad3f4f260a6e0327094a729b918569ed6628c5fa943dacc5f9362fd6727808a51465e8a32c4f67d0909ed665fc9c2b566518ad204a99096248cf95ed16321ec9197e9b0d680aae0eaf0a8d3cfa2ec1fa4695a7b2dcf258d6d661764d93541d6d7e0ad599ec4b9661466924506bb166464f990921464f93ea6e3eff)))
(br 146
(k 8 13 0xbf7c87b8c95d948f97bc1c47d07949f2157073e65e244838a94a63e7b9ec2a63eab2532b9184f9f43ecac9589348c1e76af03e6be82a6d6e978af2cc7d9d92d284a93047c9e44a91a3e4faaf2024bd5aa555c9c9488fa0f2941447d36b70f9b694a4a48fbe4faaba98ab17e5793e1825793f29559f41fd4a0bf528faf94f96ef79d87d294c114d49cac24c5faed4a2ec9383a465f130bf9d9452bc91276a6a965644cbf14d52cad265353b2bc5513b56a9566277131123ca76b309724cf244afc28c93898935fa45764bd5348c9098c90d7c3cc141e55a2951336d3536304136ad2ed4a589e44eca4d36268909b2ecc6162ad1773d9d8609aca311260afc499e69b1913e0f29b56be4faff)
(k 8 13 0x529ea28c9b2455e7b1ea2253644cf548d762467c9071ed029b57a7c8fa6a3dc295764d9e489be64226cbb1ec56e574d136518a32593e2cc833dcec518bb2b53663136bd8cbfc908f98f92324f35808a6abcf98c83cc8519415ea3e47cc1626ab0b3404a696655c1d4a4bc978979e496a2556a5898a79062f97ea32cc2965abb7f92744c4f88344d570511355cbc2ce420bba6cb626ff1273057e24f01127b397d670b7a844d199d9194051355a9aa51f20a53cc8626ff0c12fcb3859fef53084a52155c1c55c4ca697a4ed052f52644d0747d0f17d56f50f990bfc8ca02448f20f32947d014654a415ea47dff511fe7a8ff8983e55aff12244a7d363d51355bdc2ae4e4bcab899ea7fb04fb33)))))
(br 104
(br 93
(br 89
(k 6 8 0x9728c9344c5188d24d52f505fa471f49a6c549092a30f9d82fe3f093d6164948297f09152f50de5fc4e2e8709b5a95a07b43a355224a0ab254386d5fd44496a211a7b9e9e532ff)
(k 8 15 0x2a5fe830874166e3d5ee8f24a3d48e9ee2de2e9ba188bbd430d53099b91d9592513701424ff5f817e8e7faa496bf4559367fadc2a49b4989b5b835cbd562ad7f4389889adcc34744792d7b86f8997f1711347d5227a5fc951d4dbfeb6890b74888fadd3623d860bf8ba3ec97a88c9372b2fc8297f1f7f85ba543fd3647a3e8d09797f43464fa24b2f4151ab523e3796e7fab612970ff4192f27aff1129eaa2809fe7d4d84be56a7c244dd269b03ca13374ad5ac34787717c4894f478b72fc24ff1224996e24cb78e92f09e9e5324991a671fa8eaddfe9b8fc8c5f89185bca65f091eeff4da32234388b74d90ead09756846c953d4dbfe3e234488932dd36b509126e867ea6421343439361574348ab626f912d5581de5b2f5b8fa23e8d0775bab4254bf0d65fd35567d848951265b88f8baa5ea0ef2f0b756a3d8707))
(br 123
(k 8 13 0x2d4a191e2268d3587f3fd7ea514a4944f4d729608ff3d8feaf09dabe0e89adc899071ea7fc7cf615e7fa0c415ea84a3e56276979ff2b47d1315e2be770735aa43d491abca52fe570b22644d5a12395c24419924be56f522f135496e14abf17f092565fbd616a30ff3596e2be0ec325e1832b859862fc3dabc47d137cab5020daa924a89ad42be722132f95a02c10c389be5261acbf2269bb0c85cac3f8f661ab42b65e8bc054a4ec2465f0925e8bbd48bc05131f31f5b89c95b1f0da13b5ba367220d5b2514a11b2560921a6cadfe40424d5e264929d5057fcac9c95a16f5d4b43dab6124e4ad7fc7e469b)
(br 128
(br 133
(k 7 12 0x7a86b2aca38ec7c5351d528a523a5ab055e14ac1518ad29aa514a56cdd868f23a23e4e4243067a3d69b2b9787a8f560a122b4f34d3f43064e7acf66e4763e9b23a2ac47a3e0859ec9cd6936091d52afc10a5a95a214554ccf64e2fe1227a89295ea2574724251a3f434f63ab3)
(k 8 14 0xb30faaf143838ad4f64eab0af21ec13e9131374d528939ad5ac3166304ba2127556adc30c9b44d8224b091564d8d6a512261c1d5a06b57a4cc302b52313a1aacb724250e269ba6897187070559ae26c17ecbc2ac9b89946122ab151424d6a507f598489fd56294a34d9f69a49c5593610952a6d070f2b33f91909194abc40c242acc3839e4598974db24d74511e4d8af42459c4cfe30d1325f0914a44d4f64a6cd74d568a307d4c92aab1925ba6dfb1720e3f51e5994f4d823cb34dcf64e53613230c17e83d8af52c5cd65b88f2fca5182b518291abcb749849d1f2b61895b0c294d652cf7172dd66183130d6bf0b793acc2dd6691c7d5630cb748c23d7e89941a787fa1c5ca98c912c44a8e2e44d6e91c7c56912528890b54994a6b6088f53d1f91cbd371d))
(br 133
(k 8 13 0x2966e84ab50f3fc4ac742563a931fa294ad252449f29196891304568b72b451abcab48be67a15e2bd3659ce42b5f259cf5fe2548d2b459864a94912b5f232491498a32942957e3e5569144cb61251d4305f5189326ca55fce49ca52498bf4483597e931129b6096122455937394f646958ec7c3fcb52bcf61566b1328f0e235afd4a12a47e0a4a65e2be7a9b2764164e8493d8ea3c1848ecf4b2bf609294f48ea5a9097e53549829273fd1d9e9345f9298293b49cff9e9c5663fc2b5861ff4d4747fcf537230af4757e618bf55b04ea1fefd0913264f2d17f090519565f9e85f5f87fa6c51afd2b1d44cac4788f8c99ba6c95a7a9684dd6e3aa92ad1206b2fe9b2919247d2617f5b358c944cb4226b647d2a23f395fc754a12644cad2d0758fa5b390ea4e4a94a93944c75821126f2729ec3cbf27a5f12964d2566f5)
(br 73
(br 143
(k 8 12 0x559254dbd513424848fd57c1c2552584a2607589b067a1ea48adc0d6ab48c1e5b290c9598f542484cad830509155a8e123250af48cf49cbf62625e82a342fc9b2ad232d84be44ad1e4d9665744d9464acb464a564ad370584c8c304a54d8c10d75b1f291a6cea1f29b4888d4f451646fd95bfc2264a1ea471365b136bf0559b5521345fa966d4dc942ad527e8ab5bc4d822cc3b966a91413ca7a5453d82a6c294af478ab16cc94da564615f4707960912ff09b5b96c518d6971363b9462dc64a6d2a2dca2aa29b82c8c4e5fa4dafeb71d)
(k 7 11 0xb34ac2cd5f1322695abe475199dafc2cd514b44d967093f829656c33d42d4a995c251e3257e304590ba8f0bab31234d8f67d57cdc474f5a1841cec84a6e6e182305371d958f930435aa455c9c558c135d0e272f12f4ed5e4bcaf15e6b156bf4889544c3e9572f2bc57956bf0bf9d95e6b64897a365707))
(k 7 10 0xff2dd2b1ac7b043b25fe5b8f5052ade4b1d3fcf6b3031b262e45d2f2443e65ac912f1d5b8c14253d2a6fd14b44cbfad9531ed831d7f851ce496b250913d28e4a2dd2b1d91a6c7ca4695883add233a93d42491cb5220957aa272d648b7294c913d4d89b4ac8e3aab))))))
(br 122
(br 89
(br 133
(k 7 12 0x8f202405059589ec05826f29280afc0c244ac2a1c652a2ac87536030f18296bfc2570187b0c336025f856653432b74515656d7f398fc24a1896a52ad11ac912eb121e8fa26b622447ac457b24bb192bfa49490618ea6a94d0c3266a94c7d2a17f3305092b5ba2a962be872910f2bc8fa594b5fcd60317)
(br 93
(k 7 10 0x44d0920b0f0aa5483ec3d273b11a20b1f11254c751916221d1254c96a214f549126f9688288d2a50ea30de21d05929ecf2ff15a0dead46837a354a254a8a528d6489721c519f4a510e30a55621ec6f151a7a1c3d91353cde8d5491f0cf4f07f1faa958895669ec5499a899bd1317)
(k 8 12 0x4a4b596e3d90eff2964d8672b4833dc5c3ea2eab089559fe495098294142489b2424b5f2be562fd930719a92866d1e131f94a4c828ba21e4263e7b5b8951f493ca4256123ed1d564a424caa3f9f5099d96b4148f83c92b05ad9ec4b92a3d85092e552a50e2a60b2b24a1547f3ecedfe2b621c519bed66b08735cec1664a4aa1e28c43aa50623c95569ec4b947b4837a564eab8bac44391f5b91f559861fc3ca12ab24a84adcc39489b0aba08f6950f21c936a50ab1ca84618a528556296a5254f67f0a349c873595624e9523cf6b108730cd64d91352d415584795643eb6b121e8fd2ccd3da262f01)))
(br 77
(br 97
(k 7 11 0x44c2cbb14a3049750c04ff13380a5e7f80a144c7696ff7bc4c5686b3dd4a28414279949eea53053e1434d202a527245e02c1478892160f34d809eea506b1b450cf4bd80b065f37099b35218083597649d7c126795087b99cfa1523cc84cd3debe9f948bd07950912498409126d0fd52892d455a7935c044fbde5f07)
(br 62
(k 8 14 0x8bc04931375e8ff56bdc5699232464c24ea22e2848185af497a3eab80976970c92b6a28487927cc94984f9e47f23eab80885a3e27e2e7f9e5764dd1d0f32513417e4fd34d656ca455c05eea507f2bc933dd560d62f52753179284d656ced3e0758497b530fe2b2529e509324d6ab106af935202a555bdc5e901424f752a4e5e0a09e5567f1564f95e6b0529e466b253ebb8bc1c24a4d8e8439572f809334953d064c94bd97c0526c110e4092619dfe648a55d84fcd4a53255689)
(k 8 14 0x60c7cf71767bc147ba0f2926e838c941483ca63f531122a4c906d54a4c44992b7839011529352cbc305ee23ea55dbfc648c9528ea204c9294123075b9927526a64879529ae02305ee16e912a4970f2a55d88fb24a523a4f94aa90f73353ebb17685895334a38f9ee304a14192f4badd131705fa03273dc5596f0794817a8f8091223e533717f27858894dcbf17f070a59ba0e8f15e5fd0e2e1ee80a944f94a66a247ba02c117a224559ac5ea4e0223def079784494b0b0bf52c5c2f52644b0411a5ea4e5e12cbb2262f078f92747c4dd07949058fd4c0839ad0dee12240af452ab444b3602254972245fa95771726ea19ee23d4380848adca52a4a9af60f2f2860a92b489a698252cdd1e40444cde5e294c18f84e69aa55fc2ca709)))
(br 95
(k 8 13 0x1023c9faa535c5c3591760bdc3a98208498e026b52c2c3fd821935d528a53045294160cbc306b6ff358a1212b110958c1c94929849214951d7ba94474fa7bb06763049c9eea5122589823249152c2616930fa405422847d49892a9238ca4a4c2cf714d429091b52301358a4ac435c0492b2458a030915a49cd6122c924cf73e81c54a5ea4c9528693a46132909125592214911ac7f80c5e0e1ee80a14b125e5064e848fa9360aac4895a4650942c9a993173fd6207f48aac3ea7c5696227d93178383f8e2910e2870653190e3b8fe4a43f90f1738c7c1e62e7f92224471439ac5365226a8fa4a2563b5129a19dfb2964887589f54abb)
(br 86
(k 8 14 0x176911767ba6e53cff3de8683216589ee19a7bd0c2c56f3753d768f1565d8a125e7fcac979ee7fd0d0642c3796ebb2165bb0d1e4cc7fbdc5b9eec312750e8e6496eab2867f88f5baee261ed0b2d617d929f0f6378837f845e3e835baec2de26c3ada243263e22f2d0c98fc261651d1f55845d1f84956438974711e6f08947a3eb723eff5da5c6188fa255650cb75d844aac44b0c3eaed1f3b90b186424f7559173fc43957435dc4c25c8d8b83191b1751c7cd61130b112c347a942027bd2492b2450c939ae027b94529f4114fa0d463f09559092c42dc4be127f55c04418fe21254912b747aee2e2944191f2768f30adc3f8358fea512ac92de120fea512e49d3ec93e85bc4d2737aac5b91a47b0e5307)
(k 8 13 0xb1404f713e3dcb17fccc5b9fe1825bbde77251013dcb62c4ad952892950735c5c4782266e8f8bc2c9ba2643d1f3feb615214d7a5ba0d2e0f27b8ce6b23d4a17b592a4958d7298393b42c4f21682cacff2166f23a9ca32bd17a7d6087fcac7fd6ca92dc8fa5697253072baa50fac192a4c51cb78988924a77113978959f4ce6b52844c4c831bc4bd0b20244cd65620d7a7d609592b27d494404d61acde0f79a9f49ab364b29162225291acbd80c5e0eab20230460af616294c114a14a2f5833747c2c858a59782326b60af51f01958af3dc9303aaa63a46602c108d54a26262ad0f1527ecac94bdc9a8bd3f4b794c060ec3)))))
(br 95
(br 128
(k 8 11 0x24e6b2ec60a6c26cc18fc7444e1e4263e5ae4e213272264cd9b538389b49c4cc7e3aab12b23a849ad264d452bf57649cfd14a9942493ab44895e0ff1d3f54a849ad56324529829915e3f51d60ad447e3a5e99b094dcbc3054656c49caf31a945190eb335859c744b9670924429f518e844d45faa510e4f87f0d68752b35761920d6a543d4c2aeb32123ca94c14392c508892650214699648a11ee3c8cd849ad4a634d8568d6a53041ad4a60a8c4895e4bd33899514ce130755c5c8b917598c128cb318259ad460cccadc5e4e2253315e60ad49a88726d125ac7c08f4d94735adc5e3a5444d9464cd37598a344c5cb56684deaa49d3759cd456e3e97d142266e4dd6797d36130b)
(br 140
(k 8 13 0x4d4ab26a26cab156ad52c5c518b526536ff23a4ac1135b8ec25fe0cd358b54d957530bd8381f53f079288eb056b3b94a4c4ee2e7f892852a7e6e8790f83cec8493b92bfd260aa89a12b30fac12128795b0755ac423f1d1f244b36a607d264f30f0a51f526294cd1f53f079d8871f42266a56d031d0814d4fb091354c89f28d12cd089358fa25c409c4951568394689252a89f49e1519dc1c26cf2a3b6827c87449543e93b56a3a0de89669e6aea58b83ea643e8b31f5325acec5286d335124a93b4acfb51135ad93d7cc7dfebb0cd8788eb044988f59abd6a4e466a9abb2b424c8995a6e2ecada18a59cc7e120b1226b62252b1d146ad1362259a28d4352aee2e1c4112a395889146ada1c25ff0b)
(k 8 14 0x529f23fd66bb22e7f864c5cff4496624c7fa25822a7257cc7c304f90f93eaac609257ca7e760fa50a962e1265aa25fef70325ef3b49859982b11256092527a897cc7d5621cff192ab11d3e64a9492f3fe7a9322e0c649c95fef74d81295290ce24d8ad4f676870a54a871928f92965e930a54484a4b6a556856be4a538aad7743097a4d362121f58259ac47cc7d5727089508f91832f1625dbfe7afd04ba949b5d82864a3a912f7212669fa2773d0c62d47d9dc9536bb4f89b24a938fd89895c96132f212089d76ab2950899252b52527d9e813e48993293edb45786d848aabdcfb3512264c9e4b3b4987d3f49591f3deaaa119a379293e8951eecd49d134ccf4445293351313baac24fe23f414cd0993ab48489e9ef3b9a87d4251f0991f29a9f676f74d864aa71f93c955707)))
(br 128
(br 89
(br 139
(k 7 13 0x52c2549b28cfd192ad35abc10f3cd6caf4955a26a2be8b5b7ec9c2dcc31ed513f88926c90b0d1e5786123c858f6afa18b11474b8fc742dc9b4a8fa0d6812246156885add63092122dd1e2dcfd8f89b57c4c28d62528ab21d424a88f0f6958385f4dd1f07f6486f0fe7b3ca541fcbb3ca3d5a324af11ebb1863d956919fd3621d0f09594a829392730ea2849fc61a3c5da166f0f2848de58e1e479ed12cd)
(k 8 13 0x21f132322d67aaf4243fb34b59821fe26136796687f33612ab282898952244a9e59a2b612b728e2127fb788ccdd27579590cd95c1c2b6421e4af66c9ebe0fd95a4c9e8b78999a8987b0c4acb704c9eeb623e56c3af81ecf284a867f5584bc9c7f2dc3f93651d415baae3f1d14a5093227a993c87ea7b2915b7ea7a99049cf5329b27aab938ad936992ac26d562bc51a6d331f8e89b061a6e0e87d34499424d84dd8cc33396311e49b0c9b27a4dc9cf224d5f2923e47d073caad9a2b51d28c8fac424c8f26e9ba6956cd84c8c43d6a43c28652b56687326b232d63a12b2263a9e95a57a649e99a4753d60cce4e29a2d67b5923294b342b5513f9513051e57c9c4a527a284c99e7a9b88f95c3d862b44c94a5887b5695f4d15ecd23b270fa568872ad238ec7e130b))
(br 142
(k 7 10 0x10b2ec8c90923e172b2322ad6f1316e6487912f35b252e1fc8f12e5599250d4f3c9ac3fa854a0bb97d3e469b1194f8f60f7458596e252b75d84a5413c9924ca95365589b57455932324994dd4412aab5b8c94dd06471f)
(br 166
(k 8 11 0x45d0b06b1e51e089478d70b9584d976791acf7839210f3232427bc5c9087991c669ec3216418b74651e45cb72ac1e56ec3838793253642cc341c618bb5ba3c83a2e3265e9bb189b08f91c669ecd18630d6e2bd439784a54a44a84b726e5784f9ac7f2bd424dd1f191764d957438bc4c25ebb83a260819bb351309f91bdc5d8eb2f4d88c8c92053717083a05372f42cd6176559371742c2dd76244bd55840a95372fa187b22e97a460de911e42da04409856ebb0b72062e186318b6812de5e28c40b344cbde469b0a39b8c348d4397c2d1f09)
(k 8 13 0xb74bd1708f6193666a130b25ca51565b847add8626c93a12ab136c397a2f07089264794788ca3c9b1374f66855c1c5088f284fe9b93a132316e8490911e4da948496e13655b36a22ae4f079788f26c2251e325361373783b344dc9e2e1064a51947936cd0b78f8bb478a8bdd2f4dc26472516e3351316ebb8ba1645d296189b051c7e162c62e97c252e15661c4c9b47c1dd76143899ad5630d094dcbc286ab0c651c7cd62b6c347855a64c9090d6cfa79102b8a52a12ec6483f27cf26b4dc5c2652995a3e15f1742484a6cc3adc2d4a2123dc7bd7d4aab12726d4ac317661a421bc614aadc4d89b619514247ba126f2a27b89b84a95562ecab5bcbc1e5095588f5d884aacfe2ec52aae32212ab0c347aed6e2dc4a632425021e56e4b4dc5e0f45))))
(br 86
(k 8 15 0xa6d25554951333612ab30c8999a8487b9384fcee3219a1bd4a7b5b89108c9acb3999258fc244c922cd55ac455612978de48d21057e7ab6ad6472944457e7725016ceb234ee4aaac253e212b55b892aab0922292b351311f8487752a34b7052be5292d4993fa6d560d69f0d6ab09da7cd6a92dc4a5234f9255565e48cea9b61bdc26e121329b5284ca6d9a3dd171ef0908f266321118ca3e2ecd3d897a4648c244c922cd0893f9134ec89a24ee54491a77192fa95561064d89147c4c244b1929466768f3083da24915ab348999a9785d1849b0f245d023d8eacd4789b8fc256e1325f1dc919511494f4f29193e5e9b2a25456d3c8891849295fa4ada79468992048893d919e63219a8924499a769785f1de6e795ba3d86bb)
(k 6 10 0x2bc57d1e57cac4954a4ed5e2773d44d8666c3c44e4ac90cd4256e19309336468bc7c3247d8490f24ac95288ba24ab2859ab114a6684ac24449364ab36464251313623c7f4ab362ebb)))))))
(br 123
(br 137
(br 98
(br 85
(k 7 12 0xb74c4494ba378f526d6e8908d84a6292a8e2356ec12121ac57912508d36d9ca9422e1e4f87d2bd0641d4e13f072dc8f95e534dc8c4da462a60e2a54a4f58249454edb3d27f2d292ad44c44a6a2a9e93d16f4d9884d2bc46835a955aa19285164690ced334e4a6cc43e91a2855b25c48284af8b8bb2b5119dc942b6a69dcc42b50616f634dc8edaf914e41c75578950ce8522441d5e3ea2d7f0b)
(br 93
(k 8 13 0x2a7112dd23109969eb0b22292bfc29cd1858891a5fe1a27fcb5eb4d068a6ca37f856a1e8b0a526d1a1e48356c241ac83518f51fe2f9a536d15b888bd4235a25b4fcec2b51e1a536244408fa48ce4968b79c9a434aa4da098a5aa69a536b725a889ea9f4491109b469a5f21acbf2224852d7a9bd4b170f2848d2548699886925af54494a1a25f25a98a128f8588ac7c96837cb69af50d1989a5fe2a492912ad15244a96220b725029676a9a24d1b8c7c549a5f2870a722e7f9be5a8aa0e10ea97c845936b727c5694e28d3d212ad479be46bd)
(br 77
(k 8 13 0x24b4d03fab539ac94a1f2ad8885b564a528a60a3d0710745c453e22d6f3b276152852be9a284a95e890cecbd1a23467f4d5bc8c5b8175112961287212b74790715c68add5e17a7515d7f0b2463190ea688d22abd204c11a4792244195af93e8206e263182524d27c9534d2f54e03ca1d4257ab492cad0168bfc2b502528ad20d0e3d4a12f53e5b84e4d27aa94a92b4bd0b76094a7cdfc9615a5fa94529fe87048a025f9193b0beaf41add4624248d719685696ca12be4b492622b64af925a98a470906327d0215a4f96d4a23c9f918508f942b448b5bce51a515254e47caf4103559fa472d15252939526467cab62317)
(k 8 15 0xff2629c856a72a596c5d231f22b46d1eaa53e44fa24bf8b89f43c56abc2b4d157d342467a27d5abd91a2c3786f2fd4a0965258325112a98c125d35fe2bc5793e7fcb41bd5f4d0284b6a737af6472b1225f90f21e5696c15b1f2da1e5f1f2258f988a0d0e17c7cc3c849a33721e12244a2c8f9186b609944590a4788f25484a3582688a54496c7ca4688a0c3e8956092216d12bf4f9230968f93e3455e8343d6e2fc7ca0c224b643cd615a893e5063e44fa257e610b61f30f358b13e5065f9f5ff3b11737a6e91afe1ea959d4424d19ba4437ab55e08748d5a5f0a6cacad91a9dfe29a6724475112ad2f57f0b))))
(br 133
(br 104
(k 8 11 0x4d83388d5396f39186ad3f8a5284b8a9c3b92d3d54ebb14d5c4ee0b34d53a4cdf3f276a6826c93918ad52d364207d2867a9dc84a3cc62aff0a3142989d45c62a7ca44c99e8a116e8391529546913265a1367529a41ca38aa449eb24fa1dc8b1294c6966b26c91a2a528de43a8d5aaf0a629aa5338969eaa71029b5d852d347d1924094b2d519294b44b54d36cc43a922a10f99e93b0bbaeca62a2d4a50eac1a69f526bf)
(br 95
(k 8 11 0x6f1624c8de8b12d444f556a3c1f4205422568ea8662992b8265427514244c74c69b0fa113090899889b50a64ae3d4a109156942393787c982a10ff448fb311ea305421363ea04a544c74c931a8c4894a41d2a568a34487c98244cf451d4749252f53e80fb5d4cd4a67112a325656c1d421224a8fa266a55099c5691219c3a9bca53ea8c2b4fe379930798aac5a8b54d922669293e8949f41f5833d4a85aa6c2d5364a515474fa7522a2f60e7ca454213394c1c9fabaa5305ea12a44c744d92226d2a6d15d3e686cd29a326a6a388f2baa9a9b07b99291834da48aed0ca3257079d9f66293)
(k 7 13 0x993f91e5796e9b142aaa622b290a53554c4feab1112848b2acde26e8b57b0c27e23e732b84828562a52b621253987719f88f3fca70b7479fe37956ada6a2456516112ad6193f53c1e5a152204a1254c229d62a509c9927d5391e1873d0c39c9d542c105296e9b0c39ca867e1434b7f87f1264db051e898e847a9499c1e52f5)))
(br 161
(k 8 15 0xb716e8b1822a55a5f90f2fda33b10641ca5304d620d162246b5388d1fc949f226296d35fe2534f8b8ffad8af43e766b08b9ff3148e022526f8386121f07468579ea6b5b8bd1123cbd4fe8b568a50fead252968fe3fd0f46a9c878af0fe57d2e521eb4b2be2e29b317f9ac4ec64ca4649dd4a2843f9dc14aaf1fe526b56a2da2c30bd919863d5231ea29676870de878f55484494af546b0c8ba2245c37c257a2526f0898ba52837aadd5a0f943ab461a9c9190e25aa7619268d087b250e45d2337926a912a1ac7aa1e835495ab76889da4d7ebb1115f83e63ed143868be47ac45860d194dac1a2af47e76835b857b444c97a4fe9a4fe7b01918469232955a928afa6b44408ad224c1888c105f41a256e2b54af5051a05113aafe2e1254c4b73911a9e88792b444b672f5296918837aab452e624f54d91c05fe9b)
(br 91
(k 8 13 0x43e766b11ebb25291a6c5e942ab1365589191e98a2c9b5797a2469b0a58baad43010c929496a7694a24d623c2251e6f23e47a0d760d68fa2556304879fe52a0e47582c32522262eab508ff0ffa5a7e8b42429b2d7f8a19fb0c5298247c239073f44c5d36f5041cc51654d47535291071709f2bd0687cec27d1a0ff46a0d0f5494a22ca5568f915a96c5ca5ca542c3358832b42527fa25ea6b12d5492a49cc44f92a56c7d763d44050a9f95e7fd34a68a6cc5fe47d2d8b8a09231f94d2c2bc9cbfe624ec44c5c44bfd428315a96a9a3fe62508496c69ca353d8fc8d36d1)
(br 84
(k 7 11 0x2469f04fcecd6445234db0c5353b9288909b9f94b258b89dc962230c61b04a527626e2e4ed8655a22898e861c1e521464dcecff17620d4b4dc5c3586b5693f3fd364441d5831d4a542c3bdbd44a4d622e9194d3648cff14d075d89f1bc37c5d235184c62e949ac43e764ec37c5cd6a31264f9868b850a7e46143254c5fe9b1fe948ff358771fe9398aeedad1)
(k 8 15 0x5fca4f91ea609f3592022655a7ca95110bf34652345f23e4689ea4bac85f9a3293e54a3d6229f0509747ca95a2870f91f25507ccf4fa27d1e50d7411f5d8e9f3315f9ea2bcbf3e5a2931a27ca7e344fe0b250bd450a52d113b4de23074fb0c4f8bd23f491121b47d4c899569435d11f3f808af11a3e9429f68c8c7c91228c4fb464628c8f94301252f526250b454a88c5c5358228d325e8995694213d405322d49944c7c8a8932664a7d13e49a844487d52926112429266d146aba767d4ccc57e202c1063538a161a25ea1f4a14f49ec547ca7235943252562ca679ccc5a2ff))))))
(br 133
(br 122
(br 131
(k 6 10 0x15a64ccc569761ad92a70459134956b0c3989fb24a8a7f2b49864afc5faac5fa6e660b19bd5257d344ecaf64cb4bb6882348953b242348b3786f9fab58729)
(br 95
(k 6 9 0x1ed390a614e7b9bc7537330912ed37430589ec34686a594860a9c294a199cde3a9312a2f8a53066625a3266317ad82466a254ad32663170ad9889552ca6862ba99c74988d152ca66ea3)
(k 8 12 0x10f14aa1314578ab24c98a8e1e28d8b0903052a6f518d149829592d109587a8c94868aa496a52ad9f89598aee860af68a4c4c4a5306124a5a2a39ba3c30d5a5da5a27ead27f0927ea4b0c48976d19493515a5dcc49a88f11a912b56e12aad52ca62e14a7f9265b15eab9582f45e95a52c74fb3313115b3f94c245db44948a18e8a514aad3fb0e6e9b030d5a28cc364cb53506f56a1e30ca364cc62e4fd5328c9f85acdf3f44b0e3a1922c481324f66091d4c4a530526af1263054697a6c142a93263a25f311a297a96522e2a68c9afc742d65337a5f2944b0e6e1bcab052cbd567310f3d90f21e97cc4c137a8c9f8a69b4a5979fe58c60abcff87a4e56a7)))
(k 8 13 0x1829182f94e911f62aa30910e27d8aa4c22a3165abf51864afd26a501b57f3b17f2d518bf4984a9f4ad134a72fc56a922fe5aa35792f2bc2bd265b25f2309d9b44094b2d5187d1b526bf4dcc443cbf51848d7651a3c51afe5a1cc3e891cb51556a8d5e2bc2365e57a9c9693b414fa8f09d9f65282afd2709173293234d852c8526ff15a4cd8a0bf64ca5a2314ad25ad109eca4a1958a76292356d155e14e7317ebb0619d8962449db25a2930959927d0fad149abc53815d949f6c6934cd7e264a74cc57c8d5a9b9882ad432926214257c8c2bd2a539ce520ea9b09b99aae22ad66838881a4949559dc9b0d6a7136459299b97c5b5493ba225254255855c454e6f1162932f3b85b1bc735389135abc5645f1bd5a13c529bd26143294852d08d2b65e4b48d9fcc54e1f43eb2439922184979ad16ad57b458707))
(br 97
(br 131
(k 8 15 0x9f4bc568549bc444f592c3d4e7b1295e8b76891125e9486b88a34b756a2c5486b9a91156810a71aa82abd5433553aac2f87aca47ac453e97a6c2f4a94453e1529aae3251070f5086b15d5ba0c2a65e64841d76624a693150a4cfcaf27d0f2ae522bc35913559694313d35cdc4495135d265f1114a408a1204a54453625e8125f115484448d3c96c4f95e50a0d6f2556854aec20d6ead0ee2a4ad41b2424d353b8bb02dd7cd69f46c9446846ca4d64d4a92dc5bab49aa35070f68cec559763347d2f536099579ecbb21e8b129143254c6ba4c6422b7632ee928d12f5daa42bca141adc98a4240692285314fa6d5a43c568faaf2028b0836488d11a834f89aa0e1f3b14e569524faeda323)
(k 8 12 0x25f430a5508a1af4a191a6c2f66a182bd4d8a497a9b918a12f4388c11fcf65d87faf53723a1a9c1273b5495e509231094566f3b15a84a2e24dff430ad50e2e8aa853604b6b68d0ff36a5a9b9894208d84ce50fa1c8d4e2b4a707fd0e469b80b44276a9568893053b509094448ea233312f888889fc4fd5a8097c80bfe2f434d83251aa530423a4761e88aa66e7b11144aac8ea229b15284889060a84d6a9131549129b0ea4294264c163a3fd3511d20dff310a5234d6c98bd6d4ef5))
(br 93
(br 145
(k 8 14 0x3343994a8d2a49b0e6ab11617c9b5a93152612b7047c7d6e47c7faf54e14a28d324fc7c40af4ad4dc040b7178f81f5361f4a75589b8bc7c4960f3b528bd09f1dc5ba0e760b72ad5b2514e3b88f28cfa1655a5ed16c627cb74dc7ca2a220ee34d767696935123455ec1e120b7418a31ed4f1f7fb1409946c7c49cae0a41c46846a3ce63ea4c4788f9589f83cec9589f83cb49689f3e85492a8d16ead39c7c5b93e26e9f16a8f4984acb4ad13e5ba363e9b8485691a0b73d16e4f535495051c4ce8d4dc7dfed1)
(k 7 11 0x4d92656cec3d92653a2e9a8bd7f851bfc934dc0425e938aa2e2344f90f1f4b45491511b2f4da4e1220d1f23e937fb4445cff5394a22eada189f2ad0741428d1e538c941c5c418a353bfd1a09382b445399229cde52c5c6887b53bfd5224c9f45c51bfd36f514a11a56cec4f9564394b1f4b48aa0ebd848ab0910dea99891252c5dea29c9b0f5448a93da0c0d2832fcf62fd4a44a8dfec5))
(k 7 11 0x9888d4d4fb09294cd2bc84a3a98a6c1ccaf8f8cd424af8388fc24cd2120fa52c1d1f98cd54e26250cac8489f2be630719a8e9495691d1323cab4ef1f4dc042bc3b93709958834ec8092a13506539cc2255a53a944c48d9288d8487941abc84a568087d29c36982548f309b1a6e3e21f3b26c3892a928954947787a02af089234e2538531cd2a4d83c96c57a5a719593580c260ec5)))))
(br 89
(br 128
(br 149
(k 8 15 0x418a5264e62549929c939196a7d0c23247935ab421d4a4992acd1128c8af305322244da4e9913244a1ed64d490d34af529052334d9f94d29b192675928c266b3073ca844feb28b91721e6a27f0b9e8859373911609bc3a2cc39e54260ccc4399b3fa68a13160b491368598a20c973e8a52047b0718495e3c8be50a1c2f942995699a2bcc11e426e7226d593c85d8f27d4cd766a17e99087264f613327b5a8655099518a0dad7e9b8e93151541292a2a6cc582c7c15a6fa691d4f4cd2263c99b4d29a50e2f192389322444926286cd4bac41e56243ab43c887449178ca84aa0f2c33444996c4993d6487d30d421127b1429321cf35f08943a5d362926922f19087568ada69e58af5)
(br 133
(k 8 12 0x2c42bd5b2124247e72cd15e4cdea8fc748e91d9093966a7a42490cfc8eccc2fd1250cd450d6b20f3350cf6e2630bf2158242491cfc98a66f5136af568811a4892fc8ea46485864866679528cd19a90b0c1e64289ccd434d286071286aea1c64509398fa256a17e9b2b49c912a56897350d1d49c98c7e122fc7a97f1399a1c3c982474ad5cd5e1f53d2b49ec9c56a7b2112f1d113147438e8899e4a3a6c8eae12ead1232fc7daecd44c52e91c763e99)
(k 8 12 0x10526441d1620e794da843f90548536f5242476ae8395920e7919b098f83da5458cd41e54a9b315eabb10f2674d45e861427943d6e087989c51921eb74587acfc4a926c55d83048b99afd371320e29d5e293058f89322e27a7982a541556299ad838a4c2b4f24a9fc5684a9fd9a16240ab49cb354241527650a33369a56e2e19ab782d25161024fcf7050a19ea244094d414f2c513f828839e66612a9920f052da4d361eca357d052829c8799aa6453499ab93d83a4d7723)))
(br 137
(k 8 14 0x2fc9da0c60a5a9d896b25368908343e8620b3d45851905265fb3d95a9c0a3609270f14a51b24ad9d8891325fb44ad10a60a5ac94d91d04cc64b744ab4c910e4ca765196f0f45c5421e56c64fd2a40f28343cc2b79d85194e4cbf41be6683aa6562768b94683c6441d3f20cc943e7afd1eab745ac45184cab4c9838abc74ad1578e95a64a664647445ac4325820d26f458aea665a890870d28b44927335fc2c49a5a48c2665abf1f84388d37bd44c8df2d5184167a9513b4192d91a348a88d27634cf65a991164b05296a3e9a3579d8a982923184348fb3d4ca4e0ebb08d1bc82a4e0e21d46034a556e2bd473b4ad062bcf52dd2b0fa68cee1e1f2448f2870fe578f28d0f257a8c9b5683792d5f8969bd12688fc4d94a4693b34527070873ca8d76c5)
(br 122
(k 8 14 0x6696b41cd625c932943da0e9514a5256244cd41e54a44a6c4a94625e0e6891219b1145d928d11f45d213c91144b1427a82a34aa3446f3caa577331066888ba548344864a5499a8c23592cd4148e8a982cf54e04d1463da551a7914a25a792b6a29844a9a35107e43cf51ac90c99e845bf51966a2437926438538dea3a88950d139a367a44aa57614ec952492c6412abb20d1245ca78c88329d92fd25a25a9510e8b934fd3788ecfc8b934fd53aa5624848bd249e917588a93d879225468311a8c89354a9d8b2b1a20c1958a19ecccc334468d6cbe22cc349d19a48959079d8469526f43cbf43ccd2a0f651c3c4a99abb12a668cd31b254f0b)
(br 131
(br 93
(k 8 13 0x29c99968b519aa788cfc116bf3892b3b27a5f92e234849065fa544697e9b039a54891e57ea515a3252acd8883354e3892a9725a888d12566a25552830c54d5219e89531622bf348711e469121414fa970fa8314a3ea164d98abf49ccc2341a5333d96885a7aad314334699e873336a2958893d12a135324154f1f1a2628c22667a6911a449092a2a527a693352b113d8990b546c14a4c841c54a34a0b1114a3ec95272b04cd643cc151a414632667a0fe7919b0904cd452a628999ecb4b62c44a98466a4282a344a98b2d20a4ce7629c9996cf4d226521132b11493ec1445a128293d4ca552723)
(k 8 12 0x22d6eb108d25e76c59197f05d1e516688bf44963492664ca5616ad04aa9c82ac49ea6e462c6761333d276619a34919aa709996a5616c90b5509a2265094a93115b09099968997eafc255333d26acd449333449d9a24c9c4950ad388994aa261619295267051922348332512cd039cb5322849932450aa60b3d539491062254e1cc39aa52b3d27a648a554c944ce4a85ab56213d49c94a70de26705aca129528a92ab58b2b))
(k 8 13 0xa1254ad0994195a894541eca52a9fab107d4c8715295a4aaae26546bb28615b5b28c8795b4384c2c12b590fb4920aa70fa28d1a82a5b09098cb62e1e4a9828a320a7b84a0e561ec9b1455487da487b2c4a2a1c1c50e3d91b0584cac5f87128a4d4bc2d5a17e82954449532d20a416467c9e43d9463e95a28d0546c25762b68fcecab946bb1762b6130b0f6425461fa96c5d2a163175354e4b4a8a8ca6a5b2192cae32c50c52ee464e4b715a5dd5c53d0e164850520b231234daee4a23a64c149197f0b27a3160a5fa1608d3dc1646bb8f8a70f64990ec510553a843d8499ed7612683212928fc238a55f9ed8b3b20a9ea1624d762fd3d4845691b0562d244b9262fcf64d462c14fd4f6922f92141426505a2bf53d388409263d91b0553c7e56d1)))))
(br 93
(br 98
(br 137
(k 8 13 0x8724c91a440b6a54393e49a248a919528a77c8693e5a229c43926d11bd5211af929489b199c528bd0ae439f5362f54e14e8d2b5a22f45294e694880ce2da6e4a83a4cf544512093419bc7a93d49b445ea9d533f0a529cd245c1b57aa78c91548c5391729e92694884194629c5c6f44843a0c1ae5e33883519bc5ea0e51a9d532d0835e9522dc931f44fcf943926232690da935bb453624c2fc8c92be54614c9da9aa326c535ea8724d4a79)
(k 8 14 0x514d141c8f9a2bf0f98f8e651a9c8081ed52f55383cbd57e45420c52afcd34917e8915a529e441aa48aa5e2931582c24235a2538691e4549550941be63e153051524491a29e5a26c933cd2c44a1224cf29709b448f64f90949afe0f3317a2f54e1ecb70b75eab4348b6244695ba8c2125b68a6c3d8849ed2a51a9e3e2449f17a9720a9da7a9697a951522a5094b4bd4aa9c3c8bd1532d53a6e0f2313e1a453bd4f64384454abf0d65fa7c9b1223da9ce616c731ec1a4f6951070fce69b91854a1c538919a5527b41844a6c488889d512bf17ea520e1ec8941aa5260a7919a448d7b0903497b234194ea90732034fa6a467907aa12874188bc65255fa25472b))
(br 95
(k 8 16 0x29468bf49d91f3d847d2d3da249f25496a96a71926c8c9fa21d36831324da8c44501529074d89923ed17e844ad43ea949919aa692d47d327b28e32931ea405073d6aa2d4a52644494a345014c98e3e07d98a7a6944493146425270123e49b4441d2a0fa7952bd53733202099969b6622d4338da7ca663e47d153e89b11c265267a9f496cc6324f51f08921c98a663e670b12648949a2d2d7ec4c1322653baea2e2641cf59987b267074992b44c4b6268ca242b626f913b4cd162053649c1c3d5464b496a2527672c90744c89a0e2c692933d4fa44c22c225469989cb4265095296a9319268bd66229453a0240662990673e50f130f9849a22a7015aa4c8490144c44d12f94ca8e3f0b)
(br 104
(k 8 12 0x1ecb7264a90992a50707098a0d531312f2dc5bcc6269b09dcc5521b53611a890675491d2346d112674dcc436879449f626034d451a831f60e9312544d1a1f50710b1368591b3353cc52a11344a0e6b033ccd4e838539067b14e24d2a45d066795cc552f505b13f3b839f20a77cc2ea61f456d128a9f29b4987cad446a9c46ab42353d476a34b095415073e6a241612470c92660a41cf93c8ad2361297999311531527a2d4997ebe62625c9f08d8283499c46c252aa711a19e7a27a7916e04b36a651733a542a44aa5e992d87d64c16a25751d4bd0584a6e471f)
(br 122
(k 8 12 0x448a380c64998b74c5071f035a16795288d1bc8344c4c4692e2a5070711392852b2489998499472b21649852d463e324a89e60f3327f133e82260f3310722444a96971345854933528a52a5131320e52992295121468954cad869b13e37aa62a4f61527b4184891ac92a48911a4491f549ed460da8d0839ad1aa919a896191f2568fb348fa8e1607d47d9a8908d51a0a2359a1f41b6a285cc48395f33c7d2ac908d8388292a7b0c94a99c33a8c41c1e6220e3ea999885a24a31523ec1e26a7)
(k 8 11 0x859875f053cb66689d2c9708d5393d4dc8c3091a9e8a9b6a32830c395826ade664ad131870baa92b0fe5392e4dccc84ac6838fc44235361f52e1169b1366b8984b9165f11a2667a9b918b7465062469b25691a2c9ea328361af44c923af89cc8d335b8a2a9b2b8c89b8591f1031909b4090b48c248393d4191f4da657a22466912a5113137233ea3a1b47d51a644a8993e8992944da563a669a43592320d364b89b518974a92341c1f61620d36a34caf54f01)))))
(br 97
(br 104
(k 8 11 0x10712605b49b04a5abcd61425d14a569426b4589316c8ea84c94dc4c0ee99579072429b14d959ac45936358af22c9b3ec4d4a28641ca520f2b35abd5b0108b0794069a4ca4c45899295272183835abc5689c9126b529428b0a9182a13a93293898ad3d49ec0414475a49eb2b0a93a8894283c9d4994991d7a88ea242245f9f9d543134dc2c5084891a50c2cea8b95509b8988d26e663d53d95cc41fa93cf656a1828c1122468a5305263050b4914a216ad48abc2353d429f252898a3a7521582a114223b330f73d54883aa419e62c946bd4d6a7)
(br 122
(k 8 12 0x1e4648f28b08ca2e2695a244584e54a449826b2328b8984498229a6b5297b1995a8460a2e8381d55a7908ba3a79a5a42a595852d163ca9497a669cb06269b12e8385ea4c609d4a68ce28cea89898528a5a2d131341d5a11280c7507116999472b2662d8a5202c129a89a5c4d370b1014d9190d63048951a6c5091264882946a120e6b54cf65620a2859a51a345191328d42a9152324c12a546669ec4c4c151a6c34836a35920cf3119307548879a4c923a8297a44d1d3aaa5826b99844a727d272a110a468a53065e839ac608971428930656a313544b3616a7)
(k 8 14 0x835c69a909926b44c2f536324a926e0a4f59a4f45ecccd6a70d6334752be6b4583ca2d234d86b112cd53c2c85a5625699a1642cd707263131073c99a518a535d0d1650ca19fc535073c9ad3611685c4d0714a1213c9929ca96262460e6b5789b212912657a42c3ca6c8c8813c85350279529ac58e565251622e1689508cd089608c13e9634255a052d0e56892459b49035a95221f532af0c1216a33e8528a5a4cad0b66a8425c44d26c150885936a320e6b408368fb0b0fa9b4caf54f01)))
(br 133
(br 77
(br 104
(k 8 11 0x16cf52629aa7a4f531a5880dcc5b27280a3b4b49c7c0c123dcc5b499490a99ebd6672b22a9988ea544667f3daf89e93d56c644a94e324b516a899e8ef1da5d0c8e8254ee9ed0e022033514b4ac753d8f81d67b4909923a754ac7e57232ae9984067b572d89cd5c5667a8ecfc9ca2a55e3a9ea641273f55cf34d919314f45c5431524298b249ec042267a2bc6b28531a6875262892d5fb3909ca25424e5ea113314f63f1da5c4c8f9929ca023142563a8a9d44551d3a91d324c74ba19391317ecad1d25f271228e91f80d2d26277210fd475122bceb39089206720fd3ace4499123ac76634b8984069a9ea14849829311d89a848ebd666bf)
(br 128
(k 7 12 0xa11eaad1424baf42254244d075697a2b44baf4bf7a89183ac8d5e7aab4408d2bdaea2c8f9421e4ea11d50a257e9914d2bcbd28b1f569335fc244c8bfa68609ac3a91f4ca544ca8cfa0b3433d413331a5c7e3a3251f1323dabc4c592f55686d41c83afc5f946972264ab04608c123f235197e995ea9c1331f2855a26a9cc7d1d11250cf43aaf57eb5)
(k 8 12 0xbd99855622793aa2c918ea262754aa64485313a87589ad45a8e69184c9cd2a192bbd2e26a7126226664ce5629d33649332d41f33d3ea9c4c97a5a82bd33314a8992d542750c1538a315d51cb532458c15aa262628d1312d44cac539131d8cafc2fe2615b1f25e5f89a4acae12102ad025d52849d4e72b53b145fa3a899130a34aa267516e89112898ad8392e5fccd1652c1d5269513949afc4e4a6a0f2da5c4c48952649126087b22464b0696a315f5652a25d462560e5f93f89ccd4ef5)))
(br 81
(k 8 14 0x2f667132471f06f25d5a8f93389bd44a8bd536024c44aa02a2c8c978f82f9be26c514d2f656424f912b3ab0495c8e3e52d153e4c112d9595b23898609434d091c763e9929ac515e2258215b49182afa193112ead8f98c4c889a043ea64a13141f532639192e60af60229625d5f47487a7359958692a57b3117a488975095244a274d2964b97a14d8e96b4e54d9698a7512ebd9589cd2e26c17aa9c4e5325e95a0b256d0cc6132a72b49514a668b218d5a898480d2bd3266260a9dea2547d22a529833315a182a14c8ad2847c9f4991c9d4458be8a856943397c85092a75204319f582a71321827d2442d9d5264c46687d4c94a6709940abb1d3243e59aad31a262630452835a055a305422928b425134d26434a124c92ebd24e2948997a3e4c52f26250cce2663808c120279224a711f3e8f24891f44c258abf)
(br 95
(k 8 13 0x9c912524f989cbc266327aa027b1493e6262244b5325ece6327ad0d0712a255ea89a02405622242567244c4c57c05321a4f9202990c17aa03390752465e83a028953d741c4a74886d0ea284b148a24a50eac18991d1e448d25397a8c12947b14a60cbca697b0780ccc4ac95cbc29c952f61f438c94d4be030911d609222448eb0542133071394c9ec3e9fa8eb055e1b49152b441f43e966321d5a21433197b190af3ab454e13b8c9f4a115ed107524516891424e5191593acc4fac189889d951f19a5ecbc5ec1e02b5)
(k 8 14 0x2030707d24501838a9202b11631f84b1423a91aa4b50895491d52935404fd0a58092b1d609ae3e2d48aa62959222626d224c18eaa4af29a8ea941228ea24c15494d475394f55e15e608cf4d529ae2612a90a2a752628aa4229b2138a26910999aa9b0183b445ea3e1d62612a752460e1835d4f43598cae962991834d113aea9a6d2868fc74b88eaa6b3450e4644c5899b439fa0e4b88ec4cb123a9520e7d60af602464a94e4890c141cd66698c44c9560a7254895335127512e4653960af5ea182318c13a9ac6094a5791d3f46d34889306e207534bf51d4ca55a2a7))))
(br 77
(br 98
(k 7 12 0x305193e489262968a399d542857b2b17b011193e54248cf2ad142489123c94d4b6aa0f2af958a12467956c942b67e3c84922a911e4f9579827d0da429494665a404ad3e55e15f4d29a694889f91541e5a9f0854f926409073acad5224c814044090a9f60a9ca6915485317e91a3e4794fcaf9e84c6969f8f2a124690abd5a304af52d3f484f527f3d29a7acce56574ad27e6095e3cd3602d1)
(k 8 14 0x126d1106226da3eaaaf522296888a2582bf05eafcd19894b8c8649127ccbd4f4ad3f52dfa52c9ca5a2f6ba7cafcd1a1cf4273257c9824c4f93054e0a34ccb43393e64b05122244e49f32512c17a8af3043f5f260a4c475828968c7c5399241849a844c5131d0a722d12c95f850cf4fd1f450ab42bc57afd320b71f54c745b8ee50d3142a3e5784cabd4ec968c5499a7ea593947531bd88b14a6b0f527e60af667550c199a731f04cb04da22cfa22cc12657a2655a093609b44caf57f310995697a35926529822054944a86da2bc8ead33f0bd538af17ac1b588b4fcc1438a52f4c11d48915e3057aa7318af23aa6b05274b27a9c95d8a9154753d9fc8e8629cd114ebd2b45393d6895b431325a8a75e9643f926254a3538ad2f4f5459f43054e16da26b1325a89c9fc6b8ba863301))
(k 7 13 0x1ac2c4992f52b11260d2c8d8c9fa54a9c2de028f94e4054a404a59fa54a9d82f52023052b057ab4a1305025ea2d4e22c989831f117157eafc968f9579822f9175f9233e449b054e534549133115f153e4469121274d3eb04d620c4f926bf0af41a1e6b0b62257e4189f15e8343cd6610f93c86b5790f609f67648c54880d35233c97ea51193ca5a890fa80a665f8918fa9353b0656c5))))))))))
(br 121
(br 95
(br 104
(br 93
(br 127
(k 8 13 0x25ca6a7a9b0b54b9514f532b30a89b5362458a264912d4c106d2d6a255d3360a6d198e82d52eb39e8891f4711ee439929b3149ec64266814d90e4d4e8a722e224c69713255d3b3112e2650eb313a4484d90f534cb05fb1f07d318f74d8c526c2f919609194860e4b98d3a3044dbdc464fa4653b070713ea5d3e23a7eb043e9fa2247ece4da992128dad427b1947c8ca433b3ea75669327a8e98a2729713243accc17e89d13a9713ab3166c59293713ab307d9c96a1f66e4dd3d8fa5e3303)
(br 132
(k 7 10 0x518ee4042d495246031781c7441df6113133b8b528c51a4c899de7610e8cc1e067d0a326cba6287dccc7f28d2a2547da0e5d315232d08148820536a31ee838ee9196822e7ba8d029b21c92a0e918189b1133e9364f1137b87183db4629f283a45269d)
(br 137
(k 8 13 0x2443152226c874cd6428e1610e9d628c57ba043150e45d36c9131204c98b8c57b83f62eab132b33e8c94dc4c9924752d40c5c4f502f74d87ca6cacc2c4f9574eb14609f2fd438ab1fa9913d27afd4c9ec378599f26f4c89cc752d3dc7ca9d029b18a4d9324e8fd7c87ea65668726c7c324a7448c929ca34a85753d3e9fb474c87127e96c2c43a3696bf451b152229cf71827ca7e59d6444922c94d9a442d193f48c8fe7e9f52a0f998bf47e9f53a3249d0814ec2c64bf5227725e1230b3167e09d7e9dc1f2fd3bc7eae3049d18b3f2ce8e2747e98a4da7d3f0b527676b39b89d1f4c52cc59919484fa618383ec2c9f93d8f8fa1f4609f29d98a6dee93)
(k 8 13 0x7dc5c4893a3f66e1232d2764a4f436cb443a7443bf52a53c7c45d826493b55d2d1fa96a9d3246cf745d224f4fd4b52a690fd42e6e7ba4c42e7e10f206fd2a86940c9336acd325353f5a84649398a6429e167ea253a24d031324e8fd2752a1546953c7c81889274958fc058229c9fa3e879f6710894c63e7da033509d8fa02fd080c7e7e98c2d224dc274958b9177dcb4224b34f66e93202202818bc0c4a93a12e7e122abc5ca726645d35abcc443a2f3f4489ca052e20357274448d2b559882a07410fd9ba03570d2a760c7d371d))))
(br 81
(br 77
(br 123
(k 7 10 0x44ded018f91f24a96b1429677318998c42e622853114ac58984094a8518a4e94b2d2f6132b1256191f0c59dc954b030a5a7a0218a4e9f32d2f45ea9b018494d29a52cb626534429429d09d4084096c6952cb66317)
(k 8 12 0x226c514a5ec044094a5ea5c628814286f2057aa72b611351808c589913988c123b014b8f9474204da428852049d5ecc54f1f2062ae5eacd038089acf51d3f496a3681c2c64a6a2a713969fa8ec7d123247caf440d12a5103378b33e4c9217314095d3a2631f28481b241ed4281b0c4cc7cc7e62bd0d24486996844b0e06a511b5e8a124485ac91b9a891224856495d8a12b3131440a14628c598af43063a4e47ea26631f53cdc495094c58a8588eaf602495012168f94580c746295b80c260614e4ec7c0bd9a86f294c996d6e12c517a212bda6919545358ec06ae465012328f91f80c742963280c240d289968bd84cc66717))
(br 97
(k 8 12 0x2b699c5ca722ef717b0106b7b88f11d9794d56e2e6b809f622e5ec04fb9a9fc52842af54e17a7f1038ba943f8faf94ec642649d2448553a02fd14e17a7f2743f9ee852f82f6623e9029914e911318b9ee23e6e3ea75f20779b9032147da272d8b9fc40e2e9d25af7528a6a7a7bd249b9ef3b11d80c0c44e2e7b889a85319bcb5130b1137b9358b8f74284dd173da442491729cf73491364a16624dc2f4fe3ea75f243c96c5d2b0c6338f7370da2069d2ec947b88529a69a39931344885a2e7ba36772322448992c0c1a51e1dd2244cb54ac5)
(br 82
(k 8 12 0x43d1722f3321f1f13a26e9347e3b0123e426564250f9dbdc4edee8f91d4ee0240cf72071f2362762e8f95747d178ec06a27f23a9692e9b91d8f9034ec6b24c4991735c76020c280a3e7713396a068fc5d3b1921e8f92d21e77a391d2272d25b0329e2cd0343d1b9d9492124ed74f9899de6e2074d4b496cc43f9128f94f81c7496c4e2e2632d1472f89523cec9d818ebf3b96c4def0b11743e6289889c244266e0d23ba073b7bc9485a1e84a3e3de267dae88f9ef3b1138fa0612240d12f79dc953a1378cced13a691944d1f51c84a1689cdc0d25f84a271701a67725848892b26989bde5ac5)
(k 8 11 0x9a93749a240be9d9889344c2ca39263e449939a3a249d7e9178583d93e672967ea8b1762898c84c57b8893e447262536420733196bdc12b49a25428789ca7b1f7cbf44988dcdd1724af7a693743d17192f798b15231326645e0222f5b4ed2b7b9013dd171ee7d3f81267d60a745e93b018c8771ee931ef3b1378cc0c4c4c2bd1133ec96a77314e841be57a40cbd3e889be49697b3123a4616262bd0ee53a8e9d2262f656f70de82860d253b9a92622e256f92ce8f4502fc5d67355e9f44f9261f49d4b4bd98a458b09))))
(br 75
(br 77
(k 7 12 0x1091924ad2552c0c232a514b1d819f65a4fb848fb207257fccc3fe7a3fc9ba2f2d1027faf666a70818e860a071d192fd7f8225fb310a581c74ad91246e3264bfd3a20a7ecc460a7a8dbfd4f1f14a4244f636ff42864902b3296060a57fa74fd16a52c763e4d4810a69d636ff5ec045a97a30c84af66a45c8bc25022d440e7aa112134a12bd7f881da48f94d4ee0627f2d8b92d4af7)
(k 8 14 0x13a7bbfcc323e126a57bcec24e121ef3b529094744ec95fe6b0c33fc87a4296cedee3fd6a23aff30d4e7b3ec4750930cf641d0f47c43d0352bde767d9013ec8d9019d834c063aa51262031d5287da4d3a5ec243dd4a4e8b3809f6c3a89fc4e8f721e9d406763ec9fc063a1433ed4a5a9347d2765987d9fc7d9c5269d202bd8484d1f48f9269d23a3dd7a24a8fced2b3ed3a637f85097af71425ea9c8d883cecb61c47f405f69d61cd48194d4b51d47d4a8487146dfe0478d89340e3aa5186bd8091d23695c242f636ff12b46d422157ac3538498fb8e90340533072308e2939da944de061847da4e670905580a3eff10799a56284614c6362770f7db0d3b1923e1f68fd647da06878087dc043b9f71f4988da56a74058612b8da9c3d843ace06525192b3354f5318dc7dfefd))
(br 90
(k 8 14 0x8cc1c7d860c7ea642e7e47e2f1d17a45ed27dc24137018b87fc7d4e29452acc9f08f9edfe52a9c7f942424ff5e8acbf4ff8fa6cce2cd470a147d361353d9269b295673729c5ea13173fc6c8e94a21c2263aa5858bd4e87f94a7b53c3c08340c24ff1fa85a1d3a47d09232ff4991f10e498536770721d3b190838e9194750f0b5288fbfca50849fc8913f4cc9e9d52c5c4750985a024e8a53fd12275093fa1d370310607d90c2d261ec89a4a93848930894266a7b7f892a535d53481a0c47d25425133f895a6f3b44e169352913494496062132b49513499093e57a4b1fe84a023fd0992893286276911246c94b048d9268989cf536f7)
(br 96
(k 8 13 0x45c4dd17508a153c744e94f0911d25b378ca0e404fb8f92d1428fc75318ba942947ebfcee3ed018b8fd0c5a69faff09b899fe7ec7d4e0b39ba4c558934e94f0913d5991f539318ba6c8090144e3e4051347d4e1de6e475318ba94ff1b0a1265665584667a47dfb131422ccab29e3f1d439fe3148fa748b91f5393b1d52c3c47d12499194ea0247c80a3f5745d3620e55d334eaae12274c52328ea4c62acdfe10f1d043cd6476671942d0655c33ccd369d25a8ea4c4ce5ac552c0c42d268489aa4dfe0da9347c09f94c4e7aa14d91f2527d13b94a3e24d1f4ecd494d354af7)
(br 123
(k 7 11 0x1093fc9283fe4a779da3e425132274327689c2c84b165a42c0ef2562cecff81a948587104b9da367f13b95a6289c2d4a9318a428bd3153e0f98db145ec2d4e214a73fb0c252a198894a84814488112c89cf489da5f20fe4b5a496a4b090feb4be4429f2811032aaa6ad25b25a254a9b)
(br 129
(k 7 12 0x4e48fd64c930c92c240438ee5d9fc750955a245666e49612f91174d9194943b9371f7f9170ce27a813fcdd86b323a23c831fe32476021294e63a7f929191864dcdcce1031923e48a570b11255cffa9a6d0e4ec9dc3cff4dc4ecfe3fd8b2526e92a3a4de77011ff1f3ba949284f1fe3227655b15860b32ac9362c9496a6e9d8ab99c661307)
(k 8 13 0x1091319bc2c84a3afb2027dc7c8f91f80a1242e631715649a7645e13070a514aff3b8fd13129666929f680a6e2e55cff1f31f5385e88950a3ea725a5ea0c42d226194a44e3eab0c542d1f5290b61acc968ab2963e1122ccc4b3508f95ea6cce0a54d9873f2cc47d4a770fd89d1c80a62899318fa9c1127ca6d4218a8fa94933b89b2945eb0d67370fb8ea1298c5cff1b0fb528c32947f598770eeb39d851e26ab1254786305d20662c54394ec3508892cc4c5fa59c4c8e91d55a963e03fcc50755a442ba8e99859a0e160e73153853cc4b33fb0d7b0f))))))))
(br 140
(br 87
(br 94
(k 8 15 0x1dc23c9d24e2a7c9674741c97095be437acc7b62c5c4ea2a51d3522f2d0a397c550762c242168f62859a0ec54eb0c62859c044d8f6c58b883a4c59a7612107858fe62a3c80a5c2cce222e8362a758625c4f56626a41e7ab338a740b7073ea4d6a43c399464d89b43cbf1513d4dc1c1252a0e69b3ea5c8384d404c58b95345e1e7b53a0429d09126539f62a54d0945c4993b3dad60e2d4954bac48ba0e4f6021dc83d4e2a23cb311e22ea3a3d66714e9623e48a9f25acacb30f251531389571f29ad2d039e96b070fa97498852367f1f43ea8c8d87d1c656931074c4be7ca6c87a2e9882a9c63e21e5527a493e9ed4e99)
(br 89
(k 8 13 0x40c52bf50127a5d93a3f49da7830a1c934aa029909320506274e22b51d80ad43b88fa04bb21292a4d2e2544ab14ab9258aa4c3e96726b574caed0e10e49976629f46196a1851590ab430c4b40932495094b8b6a64ee9da3c3c5292a56a4a15a815a9214ac929dc0b73b28f1bada568fa5d3a4d496d1cc326a4a887d9d4740c958a51ca3a772128f0913bb384ec868f255dbfc5683c92138ab47d5d9214e9358490b6189a9654b68f4b0a4a0745499763fcee4a14347204ad0fa56a4c0b73b40a756b072062b6962b4f652e024049b2970b202a5cad3a25461a7496a56ad3042e88f5690f4ea058a25c3e8e230a9425a6140a5440a741c495a78959ca657717)
(br 74
(k 8 12 0x87819faa5304a29faf92563e6ae879fe13d4b643573fe0e0aba1d76f94ae9e990bb7f85dbfd2e7c849ced47176ff83c948592da3a07092164d89d265762ed2e12d30aed4a0fa9b0fabb8385dc3d1b10f9ec4c87a174514a43d024dd3df255d21236a3bf4306ae9b1f260a8e56a718a1fa9d2c47eb16561636d8584ecac7c840cb58252c2d464c5560fb0b2624bc7c484a340a9c7fc0c608c59892f574d82b68a969847e87f4c8615291d4847f43d02a71324b51d408990c67e9f4969854b5712d30931a9bfd7717)
(br 124
(k 8 11 0x7d0859f4c561a744b8bb52ab424cfac10b545cf620f0b6192b1ed4ea10711365a7e8c34c53a4c43ca955a2749ea9c47d2f20eabcee7a933ea641e54a30c7f18692b14a75091753d3a0a58a9fc9d10f85a36a7a9d32770c329d42176a518653a84c5268b52e8a78835ad3447e7a41d1f227155aa4ca291f43e2a4ad6aa7314fa24ca7314398b71514e5d8bb29e2a62a9430ca79e861c1d1707aa796cc55a1861656a16d2b11f5aa9e8326cfb3b0a3a0f3ba68c51f67b1313d20e731770f5398643e9e1774d8bcc53a81)
(k 7 12 0x9b83c7c1ec9bab95b87b149592b515352b51dab856a3aa51ee97012e24e95a2766aa69398ea5a142a5146c12a216b1d509ee9615b41a9c7b87c2c1c54a6283092ea5264fa14f3da3c96a955a20f5714a1f5fe44d5b98c84ad92f0f4eaecaca6a4d582177354850f47d4a7f8ff16b1f2b6258e65189d4194f50d5b5dc5c8792d8bb0442cbb8b9172d63e971365dc1d0303)))))
(br 93
(br 129
(k 8 12 0x534fa5ad5c9296b370619992d928a6a756b0712e12b574394f2544ba6c60a1e3e12b5712d40a6a9b26a10e3b9c44e9827d3689a9dd2d4084bb052aa58bc749aa9a53535b69350ad2769a5354353d662747d4b982810fe3b93750d4f27a962e13e5acdd3b276aca6a274ad4b44f8fa43985033383c244f93227b4f1831f4385ac7d2e4b44b53560c7d5b8b93d27a56da456912315034d0fa8fb044f881304ae24a4aa6c9f33889254ad102879827d4bd6e6eff)
(br 124
(k 6 8 0x77166930a78f89d4b60e13b2d8ba6c496764c492ced5a23f317e8abbec3083d34a9c29cfba3c1c16c2ad5ce31712583cee5aa5)
(br 139
(k 7 11 0x3f4ad1623f5827d29456c245693a166609b44e98335262608a8b0536811821829524aa2a58e825cfa268d345243351fa60ce44a98230460ab69d9a89598d5dff1f0811029544d09439352aeb325441c9e2752e12b3141e662a2fbaba05363044e9624c8b1304898e29d315022635751d2a5b18a0e3514e8c52756612eabd1d314a9a5fe2cc6d0c57fa0428e5b7fc954b2d)
(k 8 14 0x2127fa74274e2305131d133424fb83cb48790f528a32033743e127712a4e93b3e88926e8fd8c87a0f3b529253edfe4da4c538fd41d328992529cfd06183cb54a4c496c1c10243dae3ea7495fe44c388faa50715aa4a2367d0fb2549bfd3f2120ea7a4a7d96a4b50729e5a9f71f4d90f21687a0f3b0b59d9314e90f8ec7d2d52811262ab677454fa4553b3b4b6121f72d1f65a9092d44792e9d9da5a6921246e4a7da4dfe2944f63e1a65aff22627412f3b4ea4d2d7fc9424e26275feb59093741c2b4a53b9265a8b583c4c534fa568ad1f60f090b12944a9a42249596becda5684a9a446df6933ebfe92b3))))
(br 81
(br 127
(k 7 11 0x2245997b1529c3589abed261f6894dc2249d7da563e2133b13b9aa2efb52e02254a5af54e630598d7578084e983172065e99c978f84baf54e9b0a7609318d847cfa61cd4c14f8a54c48f9829f8b82254a772af1759825b7144a3ea514ab3306061f6618fb4d2127d987152857ac5)
(br 97
(k 7 12 0x274a180d5c15a4ea26172d13745c4ecd51245d3562a7c14262cdc13e9dadc5e6a2d4a14b91715b8b87d2b4819bc2c3593a9bc0444b154b030c5528a14b68e44ca78782d6a28d9f4ad15b2d29c96959818a7205429d0fa568a140c9f4eb166ef913a454f962843d377ca3c8094e975083ca84538a78a9f53240453a1f152021f44d53a5d02bd)
(br 82
(k 8 14 0x4ba76abcac4b835c04c5aba7c9da5af918a07d254c5a3ced669085a89d7dcedf24cd0b316070f25a404958e87ea543f98ab3a392b2cd03095ab8959aa924edf2fb3b9012552f1f2062b49549885ced1f27cf90ef034e8950f2ad8089aa7c20285cec5ac7c85cb66a42692b32130316af94489f10996accf906b84c0c40e4a1579597142e072d849dd8b371034b52a568a695b0914d2b612609fe0215a790927ca172d15a40d2d85c25122068fa044254f81a3e7d09f9a9f240c8ec7d02894e92d26289a7417e5a899e498b058b17)
(k 8 12 0x8a98b57049d5df25ea9c9083bd1c97a9df30f0f92f54e628f92f617372af170c50c5aba76568189ac54c505f629e57a8789d1028197b018b91521eb318a4fcec26ec5abcac59d24a4c5c29b5185a2a45cadcd51562af45361662840a6b0b8bc0cfb092567c84c54e9922a4252e815e8b34c42f5f62f56a972627c8815ea9e3e2ccf9101599f28116a3e93240af4959092d499599f24048098b095e89d316075910131613359b8c1284994c407f4ecc47d2657b6b1314c9312857b351314ea124260242606305311825e93b0999a062e9b))))
(br 75
(br 129
(k 7 12 0x216a693ab54cd0f1269984ec94b580c1c99a1626c9910e4dad63e09643c2c217394b43eccd029aa6e2f1d1262c49f2f4d62c5365349989d2b4bd9dc1c4dc5e022b4bd4b5355344394a610812f5371785c242ce6a1029b99816a5d1029d2f677070ba4e97b378085a8813e9665097b3785b0c26e4a5a88326a1f5371727a4dad63eff)
(k 8 12 0x10907d5296a4c5429b07d5296a29c4da7542c30a72c4f62c6122c48b8c12854e305627b528811f684ac45392d58a9536950f67d9260fa9325efb84856942b12744ecc290a567da4d4a285869f12645ce60baa10a79693a84a05361f447559808792053a53a8586bd084a4c35a7676275f6112498c34ebed660ad5894e4ed3aff13ac3908fb23a7f986a18b8fb13a7dcec5a8fb4e84dd3b0b13aa750b0df22d51729c53926fb10b9ac2442ca8bed4e26e9d2162047d7da9d42c35ec3c2d5257c935484951f6f90952f54e7da6e621159aa7c9aa1eb329a9aaf6121dc4ea7c449374eacc454a73e83ba9d42bd618a70e27ecac53a6c509264d6ae9f0fa4e89b588a13ed55808909fa771fb2b53af43ee7a0fb4926b5b8a94927a92c852b808909c44d6aefb0e2b58facdff1b))
(br 96
(k 7 13 0x26d090a198a76a509d135368113a14eff968ff7e8255faa744d0912d3f54eff0b57fcd53e44d09598a6a2a55c3b9fd4e9bc4df31b09d3154a2d4ff42566294529fe5b23a7fa862e2d4a71294ed267d25e9487da4e76a57cc3c4387d2d66e13b334b60e1dc9b1329996a8710f0f10e859564d44e962814dc5e3a18b3553413733ab89f171368098a0c33396c1e1222e5aa6c425174db15ff03)
(br 90
(k 8 11 0x84a0ebd22661850d5c3fd2650a9c1f50a1ec7ea94f95099d3e2123ec5450be57a2128994b371425e8a5212bd85a3e6759c6c2c429ce6a1242934f850cd49d0895292629513509fd6624c9d1155084eca5271313a4550b50b0df21264e9421ecf9539cc4eb0d7b0f11f7f8439123f8599fd3ac323eff24a4066aa6c266e0a54dc050b09b2cc40a963a7fa745293526ca52ce0285c262e2669d06b4cd3ac326a4ed3599c260f03)
(k 8 15 0x20f534d91561af452a0e2f6122f663171fe29c8faaf2b988a51fac324cff4b51f1574de127fcd47f899a3e539c54b214f829d3661c557a1099acdc4d913424c39b99d6629ca79f60e31f53a76a50a7a6a6f130fec37cc6c29d869d9268f867494a3bec85c24ff0fe069b6d1d070fe2dcde7650b0d6629c92a9453bfcc3908ff18a29653578b849bec2ce76499f48f8fb9da9421c8f29d42c37c88a966ff04c5f6815389ecc4b33150642cfb479153e4c52ccfec35ec3c0c23690333838a50ee43c3c1b4264da6b25a3ba054b178e92d167350b63fd3413d57368a5998ff172022249dc04da3f9351566199c1e1221c4384fbe490acc4fa94ce0aeb33fcdc9a84091e4f1027f52c5c2b65b9d84f9acab26e67076195b22e1dc33a058aa527a8b8c547c62a3e5b3bacdff03)))))))
(br 128
(br 94
(br 132
(k 7 10 0x4c503170a74de36244194a893546818ba6c24d2227f1b16628e631740c2c408409353607fced1e24e7e9162c542047ba6e4ba3cb33ed364fe171d0fb5a8c34b87f57826e2eb30feb1cc426c554625c7dad41fceeaf1312ce2e0fe4d8aa8d0241cb39f73f13a3fa3c9f89d8ab152335)
(br 76
(k 7 11 0xa30e244e16147137ea44818671fe364f5ee3fc8a9671b3dd469b07b7b88f20d3a22a811ed46474fd1030b4b91512f45d3a4dd178dcc4fec313ba3a2e30c4763e7b4b8fd2b6a5a563de768f2a24d6771f8a90b4d60e28c42d46215363da9c29cbe8392e41cf69323e839079fa2e7f9890b3f44ed1e7112183a4d66af)
(k 8 13 0x1ee9b30c14e7ba6d02a3115519314563644cc37ba448d91b7eb344a93d4d49a98b154088aad462b0c9ac5d22af1423fc3dabc27497618c50fe599655e810c34ba84aa22e9b30c45d36a322e45e16af9887b9861662e9b1870b0f6164fe1fc30d463f92f0b40a859a0fd4ba84c51fa4fe364fc62bde2619b3f4c62e5948ce429cc34b91b5187f45ca7578c37b8c333453a2eafb584b922c33344c54e18a9161abe8e4cc4bc6cf72bc57b15fe22ea322ef72be6a156cd28c61136519075789b4ba9c46cb3519351fb1b1fb1d4bbec25cb318a3f9fb318d883cd4fd90b0eb23fccd15e28c40abe2615e4bbf59a2cc977fc5c45d5e4c62612e9b7fa9c4e89d5992e0af3db15221ecb30fd8ba369750b0e7269)))
(br 129
(br 132
(k 8 13 0x1074e8399b481529ac186818ba3c4e62eb30a52744e9b48bacc1b4b39fa2f6d2593714f8ebdc5ee9eadc5d469b29a9fa6e1ac7f26e0e1dc60a8e3a54428d363597e2e1b425c246b6a57bc749b93f0fe31937257ba2e83a751e1465acdc5d8a34d8b5274ff1759cd44a66e28c4d54d5286d4b9ac2052e36a3c2d49d4b8cd448cd52d549fa6eb38bc2c488910da48c955a13641c9e48c5c324919b8a57b8791fc9183c953ac5)
(br 142
(k 7 11 0x970da30c9940d4460cd49581dcd6a5a7bf43f45d9375737843cfc895a89707753dfaa52bc4d4a9bf5762ab3f85a1c5994a54cb53050e9b4cc7c21cfd9492916660a642ce7e99a24de1329b42d020b59fa66892647e8aaa5617295293f2cc44b066b17142448af4c8a12d4c306b2ad2b508af8fa666a13b949126d102264db511435f0be508c14ccd536f7)
(k 8 11 0x29b2120e275363dc3253b0762c945a8a5485ee2b4912d60e24b0723e2962efd1176291f45e16ada2abc858859dd4a09d479430b4b9350b33f89162c6cac93a4f6370b9b93518b1b7b925091a6cd43f54d9c8fd2734d9aa945998a2b5022bc976487f1acc522462a454b458b8b51339da745a9594ea6c4e922c583b0c224c992859cf51f193211122cd932508940929528952dab364c5d362528747c30e533714594c5e161599bc6d212531f19232435a8aa594c5dfacd)))
(br 89
(br 87
(k 7 10 0x90ced1b18b2b1394e856b243499b399287ece5320fe8126a615ac7c6289931535ab89342d35102c5a290907bbda6b253fa420fe811293f9c4949856b071421e55a4a8669fa9aa5279529322967f14b51935ab8fe9d095a94f24cbf6721c485a0438909409fd6b17)
(k 8 12 0x10b3f43f54a4dc7c1f6897eb34294cd50844b363eb510e61a8e6096a212b59b8a11424ecc5098b9fc8590b84845dfafb2764389cbecb549c2d9a2c4335f684a04c94d84eb0c61c2c618797f81762ea147d02335929b1363249366986fd8da5c9a925629fa46e1642d9a44c5a93237c6d360fea51facd2846291d3347f05d98a6aa14dd5e2e13a5463b570fe6291d4da36a51360de9b8db363e13aa504d51257aba6c349314d6aec57fa8c848cd8b8849a43153592c1c90a1292bfe762433b092a13359d929485134244ed37259fc1c5a913476ae4a45ac6e924951d9a9353f64337498972729d3147f95a7e889264b58ea1c518957d8814e9394c5fa55c4c96b3f151abc5e3a9b1128a8894ecff9a9454955a16b3f8e88ba244aa65faa510e49455d3fa9c5cb522efb4d8b5858897eb363ebb))
(br 79
(k 8 13 0x1b424cdac1334668b53367af70fb36a3a66a4249aec212f71173dd0948a8c48aecda568914253ac50de0d653d254a25d2624ca50a18e99a61cbe42252a53351d4863e142c1136898893059a6f10a54444b363e25d42a58bbf447e76425f61ec6b47c7fa3efb1fe61a3aa19990909d44a94c3186fd13a60b15461127da94264894ebfc9b1129da3a849dc9d9368e899a4a7d9e4897f89d84a4d764251d23a849cc488b54254b3b14a5a89360884ced1f24d3a24d76304a107784a94c662bfc50b0c8ea6def35)
(br 74
(k 8 13 0x25caf09d8f89d3050925cababc84bde3b350da26d22424fb2da665188e95a51a64a757c2c212c1519394c535057c260f254eb148ea264744c94f318d8a30a353a6d1d3363e0a58fa9c4c58252a655efd0de539321ee6d053b266218c3791f53a6dfe9d14e4cc766a1075d95e9923647d3a47d0757a9e163342364e95e6998a9c5297657a65fb2111d3363e1828da7ebb7d8ad176cd2628f99aaf04bcfe3e57c761642428d927f851abe129d0af84c766a0c93fcd2bb19260a8c848ff92a758a27e6092f1d29428cde2254acd135608cd1e49952abdfb17)
(k 8 12 0x474ad27451b345d85298d4628cbb3ed3b3542c2edf6294cd0b29d51a6cc50a3a683fc2cc55689b66d24669ee27426deecd3f84ebfc61844d5d371d07dce5494db352e13a85b0c113578ea6ccd51a84668258cd7da6d2e19a9b2163f8a5455369d5184d98aff294294f2ad4747fa2638a160a752ce58a4e551495369d14a4ea161929d4db35762744e9a491272a53344e91d275469b7bc7c5089a2853a47c8dab731568bb1ed9a1fcbb1465da766a4c5355141931fa2ab4cd16b1d8582f92e50a7450b343da8d364e49a83fd5e629ca758aaf))))))
(br 125
(br 94
(k 7 10 0x24ca719c9b29298bf442d353e67a0e64aa76630f0a18a8ff4254e29d36285fa18689d1c87a9ca4a631785a8c10987c2d4e4748e90b9897c61a9c7ea168ad2542568425629b262fd1f284c2d2a9709184844d223fd133cc54f922a48c2546c5)
(br 124
(k 8 14 0x41d1517666c7c09d66c7d2a47d4f0f0285862559b358791543c14249ca61e8a93b3363f354b92521255e26934b44b61212b1f66cd5767121e44c89a4d2d5d91705b53b359dc3e528a838a742561f3b1768b89587b35138f9fc49a2a12a7f244b58f91547e3641c8bcb4368712553a24a9d4f62626a9566c7d769b0a12b4e226261a86925389e942568ea7b26d2a5189e92b4904dcfe632d25a4d84acfd224fe2644c4c65a123319ca559b1f5d9314ec154a314e9d98a84276620672752b3166c7e1f0b11f89a1245494c4c20542c34261e4550909352c3d820a792a945693a8710f55c56cfd0e93127095d90f0539f63e8bc4c8bb0c94a7624a7724a9397c2546c5)
(br 89
(br 93
(k 7 12 0x7fa274723689d5c26e6241d0992a273f1259f84d9ff511372510b44b362f2d216255254d8c51dc4958a878999a4a44e52989b140b67d4d8fe55ce24acc43367f258b82949d989c48e99a7fc9419c8726e6225c877f844ce59a959ac7c47d2a1f48952a1251c77216629fa8725a3164b178991b06d4392f1f4d49288796b15fe2a3171254d852a2444a566a7ec7d9b49)
(k 8 13 0xb53147e9369d182a391d4c62e7f1353f63e8ba2a859170ff1511250c2d8645d353f44988996c2d9a1272915b1542e1211f4e8abbfd2630cff3523e9b3f6369718a1fc9b3144da6a62d5e3e23e9b3f50b2164d89baba7452d9a4d957899fc96896d5dfec58ba8c439864f5317e92910e4bcc498c5e160fec327294a950945c7fb04a36290b14a66c7c4494a23ecd4a8a5335427f07fa647fa852e931422db31388cd3fd2a47e4a9d14a30cff127094eb166b0f))
(k 8 13 0x14a83a6cc133429d36335fa212c1629cc7e93f8588fac42751b8fa9d36970a747d3627498c7dfa28f0962a16a30a74548ec7dfa212c128d8a23e9d43c8f88fa1e8962a8ca4a3ebb0bb849fe8784a4e25d93aa5142ff8fa5c8f8a15a91f5d898c7e1ea722a8f89d3fd0999862ca49d30d098784e89b849fe931ff1f5dc1e6a9f14221e4ba85498aa3e4943888994b3f4d64b1f1123ea6a7ed257612d47d22a31223fd12bb6285dc7c1469d3363e0febb42e5a890cd42e5aad19a13f8aa6e5a28a9b0cd44d762ec9d335373f8fc941ce1e334fe26d491368594e3f93b314b87f26d0b1863f9371551a843f810f3f3fe4b1f112529497fcb576c54087f3150f2525891d3361642d1f4da5c7e93626e3e43e16294ff62a8c496267e8fd669294c53955c4d8c5898c94d59b3f8f9494c4989fe7518b251329aa16cd96aed2b17))))
(br 131
(br 98
(k 8 12 0x27625229e62f9898bd0b73b619352f6130f09ac253e2851f7c92d30d095ebdc92814a9f87ca43690248c958613544935998fe48c9613030f94261e3e5ee81b0494a1247c4d94a3fc5a67f3b9ac949d93596c25664a4c9424849a464a12611ff1f8b89294e9b14592a9427527097c9251223f8891f49192c2606bb22e0a7a294581a2f291254e90396c252a2943fa742c8a521e9dae92d40c4c5285693b5d1094ecd4f240c944965284a55661864952b3d125ae9532cc81a2830a7b454a9f44783ecf5263c8c35092540ab42064a16d4acc51f45eae4a440cc61e1034129cfe9d7c8c347c30e2a793e4968f248c257aaf)
(br 133
(k 8 13 0x66a5466af4075274894dc5e6209b2ce631727ab5668891025983e4eb315ea85862846687d4da5428586bd99a5c89844cb66244c96c5ca74f48b94e66a26ad7c8908d33144d172d56627f294b4f91368999b2126244c258f930cc65b174aaec898a14b59a14f13908b50a79893189a4c61cb48989718d86a17c84bb0ccd5ebdc3e68a908418f6274c6f913a3facc48932bdbd95318dee14e3d98614e4ec847f31be45a8a4ad4feb35094925a0ff559087f9e91729c9ec84c6f91f224298a4d32bd0992ee8a2d4feb3569294c52d1f25ec4d92637a62f7958935ed142b4bda299a17a611d662334bdaec843e68a52cf790a9c0bb49a286326c3e53a2db293e4c33f98c5d2aaf)
(br 77
(br 158
(k 7 11 0x2f429d2a30d663e57a9716a255622cd3f3f859c948fa4292a552628a7d2f495a8a4d6429553abc9a9354f83ca544ee4a7d2529a87d90a644d512b5598a299a9923ea77caec5a99a2d4cd509255042d927294d5214a84ad3b579f44ea2453a8292a5457a4a61a85f244d2119a4b626a15ebdc4a59a5164226b3b16a4eb0c9ab364b03)
(k 8 12 0x90bdc968fa45d9b290a796899b04af336a71f2523dccd3fe428985ac7c5eccc57c549abde92a122a13a44c5e3e2849f0a74b99a485174ea543faf66622a7f24c7c89d4a52a5ea9d5e2cc06da892e5b172a28fbe45993e7d22e8f96d4d652955d8cd19ac113a47d1250be48fa42957bcc48a96220542112284c94ecc444b363e12d5399a4ea566609db18a9a75f28aa044eacc5984853b538fa555e2427c9672d2bc225f22431f4a890a8a5acfca296b3b5992c06d9fa76b3498812cc9557da57619b3516a2859a9f0fa5794a508a11b56a25a318319c5261f5034d0fa969268f9433f4ebe5ee2bc1f49aaba9d949697bcec1f5621b42069a7d7b85d2527d5d86d2cc99a04a892d3b0910264a6a4a53a2049dcd5ee27735102c95db360725))
(br 63
(k 8 13 0x1217b97713252cd4244b5159d9154a626a10994a53b57921669211f259a2f29899038491322a94abc8ac247b95f53a4ab49984aaee2e25abb3ddf24557a4a42ed5f1559cc43192d455214c57a59a064a44c96b21669292b2bd2cc1edee5dbe6273d13157898b350913156abd762bc92b3492c260619a84ab45290f4e99a2b576102ad57cc5f222e2ee4acd42484cec25a98a52715255a50851d4b52aee4aaf59d444e97647d15496761665ecc49d96681c961247cf70b34492abb1422ce3e0955dace4b3b6693b27abb276a11662543dace772513b27abb4a97a1ecbb59cc55f35)
(br 56
(k 8 13 0x90a528ada47bd4c3de428a87bc4e5219af7a4a844260640dee4b84a96c7b57929227213e5095d881c251515f29486d23dea614eaf2ec578c37bd4e92ad22a45c9d4a5154b82f62a9312a5ea9d5e3e5ee45c96be4242932bcc2b35dcc4579565d94e252af40ca0a53214a89740c12a9949abc90aed6640c61bdc08e99499ee53abd7a1ee9d25cbb176cd1eec37ccf424e76358b529cf61429f25666335090bd4eb0c499312553b3b87884a4c09fb0e53259da129d81861ca51f0de5eaac186624c4999e89d92a4c2f4f6a75792542439b342d59a52cec275024ec95aad2a5eabc4f97a4f531909032062853f3b92b0dee23e1f5094984ea529557cc4254b35784ea0659abe127f94b4cc6693a59da677250b3989256682da7cb37fcf57735)
(k 7 11 0x112b329ca5098bdca7618bd7fa84499ee53b0408999c9676848a17f87bced311259da06891259dab298a85869d090c0d0f143334e93b30deecd12a1ee952853a2524867a9512b25498509ed4eaf07f99b2544866c942be53314a84866295132ff125448af4cd254ab367abb))))))
(br 137
(br 98
(br 139
(k 7 11 0x1313694a2fcb49c9f3253049292d326623dcfd9ca5224a7f12b453f5f24e44a9315ec249284ea0662f930abc3dc244c33f9289d7e8b311234bfcc9294528d213652c2c1ed224d94af72da065a27452a544e8619285b96a055ebb25a4a52d0f92ccde3dce55e28b2917b09064926b67fcb6ae1f3470a585cb5250a17cca6963e5311f213ea53e6732519252cb5eea3)
(br 124
(k 8 12 0x137061d4cfe8723e5099c7e8fea70ab8f88749a1219c871fc2dd1d8653c3c9e8a19884094b1f0fea192bdc294933e87ec7c7f53852956499f4a7879eec109d494275024fa9e3e0b384a1d26bb23e508424c33494267a3860a4cbd2854e4245097ac3142a79b87d2124ae4a6928450af5eea307f0fe814e9414252a4a4559772f07da0c7d0e2749307f4ea04954acab946b303fa053a1f4a54a99c4e9fa30c2d977534ad0243d6687a38abcac630639c957a9c7d0f5391f06313b5340cc42948131c945e86f4a94540cadeeaf)
(k 7 10 0xa318229d0942942f7039a9d822134721260cdc0e69360a9d4629c4394ec1578a70a55195f25147324a59dc25ee9510f5d82ed0f0fab81f692bb2bc348fa52a8c275562ed0f0fa3884a1ec10fa28f4984a8c3e896d2612bb9bacc57861abe7e95a12212a39b8a322aaf53848a8d3f42451a560c350522a3a492b84c55eebd)))
(br 126
(k 8 11 0x990bb4cacc2371f5190b27aa7578a72bd2214f1f4ebe410f4ccc46096a66d25660bb98a4c2754e274a313aa798c7df289176304ea1771729d121463e512858f95da6414657a66429589d13aaf7ca9e621f4609463e57624cff1f34757a642be562ecaf7ca9e7a9522a8fa1e15e51a64528a32be56a745d2a23f572173721717598731fc8aa8d7a25eaf1475794751c7c4dd475195f214542754e2be173103e98747519571874757cf5f2a1)
(br 133
(k 8 13 0x8490944d25664c57a274c117b097ccdc44a5a3f9491672d5692d25a7f50a631705098df23e63e09d30e7f3127f21a394b4fcbd4b44fe428e8a55265aa11499693f908b394ab49c9364e4f617a4aaac4aa6c7b3a83e52b394e896aca6105b409927523a9d9fcc62eaf14e10e992d45a9092d6933759898c24b514e77121a396a53c7df22527d4b48f93fa4889294b396ab44fe3e112811024acfe5a13a81102ad14a9557cc62ebb1420fa9d0a396a242d8fe51a86624745194f2d27696c2494a628e8669233f0919f881326a73196c5c126a715e99326624c54b214a9290cd29d2a4ec90abcfb3d077949554f642ad0a4a8cee425261f4a29874728b1757cc4948c3244a39f64207d9ec862aa17c88ea42849ec47926519431503ea8c488fa9390be57af7)
(br 77
(k 8 12 0x11f27b372563053e7c97aa70c10ff47e62bd3e54e13af94a62eaf22a3e44ec5e3e1314867a8fa54205173e91b8fbe498af54ea304a6625b67b375982753d8fa9df209d7cc7e2ebb1121471f2be4a28d424c45a9833d13d5a982a14f8991648e8a5949f4a0a529dcc41464f63a99988a352c841471f50e4a23ea1c95021332d1a4852bcaf93aa398c5d2a0fe1fd498aa857a0da5799a24d3a1029d51cc424cda23e9dabea33e87d2bc51c7c934ec944e89d4484fc7c930c6af3e8486be81283314a97b3d146103254e97a13e7d9ea85f2f7)
(k 8 12 0x9d29c7b0a745d3aab126166559dd174e96c5e89d29df28b9662f46093af945cb32d8b345ccd22ec13d8b32f5567f01de2b4729d7a2747f1267b598ab8babc2f449be4fe45cbd0a12b53b49be414a830c6937c97a712d8a12545292a56942f9142bd0a12bc818b8a12b4cd7c8af4852d5e9c4f6f70a557a2e19a9929ca52549fa122d93f499093bab5f216c22e5b44a942da54589094a909212b156a4d661dc4954af71258f95e2bd1f40c5c14f1f278818b89529ca526292a7448a3ead3bbe413357133154a51f4390fa38b54266e47caf8bacce2bb)))))
(k 8 13 0x29dfa29df31b43c7cbdd031668b9f281b0450525598c93dcfd8ba06494a77caec3785e99c773dcfa3e503928f73e4c98b8bd53a8c43d3e59a2e494fd3dd0f7ca061faf96090f3f4b340d173e5764cd2545d461297ea1e9f125879465dacd1721e45d253f57645d46f998a947e894bf582252a52041eec940cc62e4944a8a48e2bb48c5cc181824479a4c557a10264aae6713a7712a8750443c43ab5932524a296523f67226ca5648c998c5d6604ac3e827d45ca70a12055a4e8a151c948293f8b87d29d17ab917285461934109d5da9e1e7ecc5f2af17a81a2a25b036087d5992d3f41ec9b8ba065e9170f32559abc25a1ef2d4093f538b8a5818368f28759aec9292d608a745cbd226622f62a14b153044ac773ea2566a3a4853a8c57946274955dc5c52c0c5285292a875d91751acd92ff)))))))
(br 97
(br 104
(br 123
(br 131
(k 7 12 0x9b9073f4bc6f43ca12061dd035dab44dc839784c65b0b37845a861ea90fa2754a1068b5484eaa4bd50a5c37925484f609f2f09196a426f858628ee5ecbd0f5da9c52a4e9a98a17a609533b35885284bd458c50ba3e935469dc9aaf5769f)
(k 8 15 0x25a50c94ad1099d8ff50aa48485693aa92edfe0ef099d837c14628772968709969053fd4229e6f12eff296062946094a7718aa794b0312ebd80a6c11b54bfca5369313151a1eca32ed5a4e8a7c5d09968a911aa321e3fe2e9d508c1212243434b89960af602a718a18aa33e8bb28d1a4c55a5e87f0c12454e5194a0fea35686495a2949b214a5527713b3f83fca426c85521fc6f518949ac1bebe7fcc4c553a148486f90af69a4a48910a28d43310a1378a718a9f1fe62f9262c19e8a307b225fea9041aa4fe2a4a53bcec1bd4629d3aa19285098a9f07fa186f06f519527f27d8b4d06f3244faec64aa58a50cfc1a4c918d465da7e2b4a93f8afdf45f4fcc42a4890be9d1373f50c2cb315e6be6b15934b14fe2a46b28428cb6c54fa965b13))
(br 127
(k 7 9 0x4ac4de429b1258197a8f09790c1c224a54b846b04975ec04466062f53e28552c523614333142c113346d422672b46d7a9782839c9d0f35a9c13a8ccdd1e30462c1c1b66e09d46c860e8f11e4da5c8290735a9d7abb)
(br 131
(k 7 11 0x8585ec86664864e8b17b0f12543e5e90c0c878b616c20e6abd9991949e024150f035cbd0599a2d8a9f1212430b379562f61ea70fa508be41a422b692cbc47c866626705538529670320abd80a5c4493a18b2f1dc43d1abd5384c98a4694f2d1454849ba4a90cfd5a770ab62c0c4ce6a8790f8ca0a1c48d90af51e2ae6b3ecc508d40957484ba77035ccd219aaf53ebb)
(k 8 13 0x4297a7f0a5304fe4b92d2f5772f2032113a2958217a969fc4b4fe81325771317a2f4894c51a23d424b8234d32d11abd11ea11c8852f4a1226aa90b989fc5ea3d0228450a245ea173130480a5e6a3e497262314d32d64a8c628772f576808a7146c52ecfd18a4b4bd25d76fb0c15ec066a29c9694f2907751b1451c054a9f2267da6644d8a5d942226c50c19baed7a23cb33ec5e9f6bb4b8c542c3e4b385a269d3f43da168d90b60cf4598732cc43a26f94e9136092e09745e62609f31944d46a117646cbb4b9825cd460f94e9833d89af54f0f))))
(br 98
(br 87
(br 131
(k 7 9 0x1568510b378bd55a344ac8b08b54c2cde14a8b11ebd2a557452167b88b4145da16871257cbdee62848b17a8d5596c2ed3e22c43cd489af5032388aa4b3524b037ba442ce4a1317ca2e26539353e5ee11ebd40c40a52f908f3c9ee43cd5770f)
(k 8 13 0x1153caf485ab6928fd1f2a3479072b24e8791722e85a8e92c3e960ff1743d0eb31f245c7cc3d0243d523e546a702969641bdcbd5391709f8bc541dd46a59583fa349d0815693b2721d0559c0417cc911e419eea527c3dc20e9b39147a6ab7193d8419e42dce4418b71952a062e2574714b173dc3dcf6a75482062e15b2d7b9ec538a79385f7bc557a21c21d1b4191e2b51945d1c5da9c1fb471fd06538c251c5c4087b53c9c9285090325143319e820cff250813fcc55af77c8a71062d82ea3256d147f16e97170f61fcfd4590b1ec8baf88b1167fa589d22c8d14a5691a4e93f4b2dc9c9383391a5b22e8e53c3d6713))
(br 123
(k 7 10 0x50c5c4254b0309aa86a78aaf43f8ad29c9c9fd02224852853e1432514e4f8ff294fe1bc50a7c7f9fcb552274a52a4549fc2634d54a1443d3a51a85f22a43e4d6a312d54a6c8a9f29f040d25278a9f2a75ec4c4bc24477969bd0f54837cb450be45d952bd5382d957351562dbe44d4b6084cd4b72581a242f4779a9f225b351352dc0d12bb26a8a927968a12ae6240ca192aa53f07)
(k 8 12 0xbb8197a2f50659cdc5ebec205f25086f5ec4c2edf63ee5e518bb898fb2cc3ed524dc4897afb5dcbc95896a25f6a39a85d9dd032844b5f6a31431352c5c4cd1b2027dd2d133f92f1f689cb489af57608f5e9f2a115335325462cc7da32a915251be454898a744390aa37ca8413a8dbe6261029d22a285f2a38caf61ea704dcba48a849f458b30a153be41428b4794ebd878379b4910d70f12921e48cf4d69f8186f43c9294e0bd82ccd16284bd8787112b244d72581a7d5245cf910246af4409f22452543c4093a55cbe0626e43d3a559e57a8f26a22f570ba82cfcee43c8124443cca48cbe065ea7d770717a818bd5184fe261e60ebd5d8b320e89a0a244a6a1546a92128c87f54889a048d5d91551af54e2f50320641d7abb11e404ee44c9a85ba4bed12a31364194e518a37da0e27f1589aa53eff)))
(br 125
(k 8 12 0x9f4ec3c13b87a267a2250166a5c809192161e44d017f9fc28cbb3b880a8c838991e62ebb5eab41f25ec3ca34790f4053e28c14787accbd9e99a9d07917aa30b393b35ff0125e4bc5ecf4cd9f92f3345e9673d4661f0b4ba849e8a92f45ecf4e63e47c952a18788bcb445e5ebd5d8c117b1b0c19e93d5097b0f182969f23fd0f5eaee261f254c9c7f15213aa950c3c4b62e7caed0e11256cb4a125a4495a26b0f3fd42a91026485363218e7aa187be42848f9a9014648f4087ccf4ad1358bc661e17c9e8b1c9d1b80a5cc128e2864e49d479a8a5d262f157faf546a7)
(br 128
(br 89
(k 8 12 0x9712e334a58d84ed2ccd81a7c2f52b42d2e4ec4eaf51e4f9211214ea3c4ac9ac9cd69f81c1c4585ea2c508cd5ecad2e1fc5267a8c9214d8bd95a5e36ff0fe14a4e95a7f3c94313a799090b4ac1f49d29a8d9cd2e2614b16cfead4ad9a2045a9ec8f0cd1e65697296274b64594b19a45c843354b49899fc82850d26262f4fd958509f457e56a5a349d90a9e4e45d27051e267fa489ec66431b4adfe16b4742c44eae4ad0b90a9e0eaf)
(k 8 14 0xa1142ff142f71fe7b84848ad25168f50c5c7b8f7518f70f783ad5429f0770ee29515a1bdc89889a871547c9c50c51d32752ed17079082fc4c83079a493150e428f41c8394a9f22607b96e63134acee3dd0b4187f47a062eaf14a5781f4fea57b8939aca11ee3581e4d69b6693a9f11949d421d4bb23abc2064a908bb4d93313d516d66b9393328eb5205218ca3e0f031157fa0e7b82649183a3d761438aa63131328f09096d3248c1d5ebd15a28d421428a8a152d2c296168d8a5a587b7ba0c7ba5d5e294c11faa14f8ab9cc7f0b250bdc42c4e9ee262967b7b890a571541d32af1fe3fe2a4d521839134c5153fc99a430722a83bdd02bb26252c7b9be2a4c53225f312568cc5542a31193e8ff51897a86bb7b8519ee7d4c8a33dd42971063fc6f20cb250845d4747095a6f17519377bcd4518feff4cb057aa7))
(k 8 14 0x40c4f9fe9fa06878418e33d496de21f3d484cda3a5caf066c960606b38a4b034f9053347d21ea120c989428c9c450a07254b9475784864a972be2a9d050cfc6691e1e4379930527a98b367e894b889c655f0b09aa3295a173d6087fa1f054b844d21abc2d5ea71168582328b47a844667a49d1947c0d3a53897a84244ee50be44d95593c0cbd1493792f5097a81aa44be925ea9c5a8e24688196cb54d8a1206909039296ba49ac22d433154a7dee1527740cbd3fc2647fa1e8d5ea9c7c840c66060da992448c9e57a8f5d88ad6c54a334711628aab9dcb6378a928aacc84b524422f1950d5d06106f92a4b34ec2c458bd40d1a4ee4e1067b5484e8a1985172185bdc90a1e958f90e67ba0e16a712290828ea946922772d88d2427cc64a987aed5ead)))))
(br 104
(br 127
(br 94
(k 8 13 0x235311372309ec0e47199b87bc8e3e4dd3f45df608b1e49d90cdd1759845e12c54d521069a5c660e8f0f723cfb3e84692a6723ef74d83ca0a3387d98cdc47e6a62bdcbe3ec1c51a9b6083ca2e7d598953148098a8c9f60e9f06946a6a7e9210f33d1a63213b353f51908c9f53e4e9ae3e0d32107d90cd490c660e12b3512b197d8790f31911a8c919404d32105f8f86980c156614934a1337212fb14934c7c2752b194da5c8ca2627481254998f84e9324ac7d82204952666206d46c8c4092ac111f40a5d360d68b1829b1ee970fe99019e4749829070feb325cd60db4925dee8d0494ba54d2a7)
(br 129
(k 7 11 0x2b4314d23050ea912a3490f191232251711224e46f7478c1183374388f4b88725e329b1214166e0569e66f3d4b825c992b67b37438264d33d45c4693a9ea5c4688ccde7a8792acc0ce545057bc8d1e11b511fac14391d49551464fd119569ac4951a2548124282a4a8dad8fd60a6c276422360a464fd9eacd2f1f)
(br 73
(k 8 12 0x11d0b29898b254641a446c264a90a3a8ca3c1ef23278c611af725d3e21cf71ef311b43390e4f5ee89305371f0893048c9fa6297d0e0fa62cdcf70673dd1260a6d3f1308e4f87d4b890cfd1e16a23d3b3508f4e95b193087d097224fa9f0d28f46c1c305074f92e054cc6af1d4650efb1212433f55c234b534aae470f24e89d1e4fa9f9b9212429f1a60e1328c8d3210299a51a7ec152e11d2cb19b1cdcb1c7ca3aae314a99fc4c9e9579b92127b194bced0eb3)
(br 143
(br 52
(k 7 9 0x339ee59a3c544f741c4db05522d436a64a959a1c9e827a6c6b255fa47482a344691b5acf5669710e98a4258ca8983338e84492a617e8c90992d6a27bc8cb39e8f746c6490e59d442ce4aa2a6a9ed8c2a8ce2ce362626d7bd251aa7)
(k 8 15 0x22e3390719ec614591c5dee8f22e3195a3dd6a3f5221535652a9ea0a7ba0431a2e8d4d92111b0559a5ca71213dd25414a89820aa89305ef451514c9535d469351079aa453a09982d45199e860ccd392a51912e53d463a5443392e53cc4b302ea2444a548d4db05fa9f15d232fd119a9c758254429cb37eb04255134d8fd26cc52fa745493a60cccf798835a7482a8a8d3ee0e8707ba24952648d1324489d3250214591a626746a6d4e45c631024c93d4151ab30f2448ea2b29e9ee9d4087ba24c91e43cd851a9b4b95124229c5f7ea669d28af70a7a287dd155a4ec1c18a54d16c612e4cbf425c79235325496b45a8acd0e4d))
(k 6 10 0x1192023de6e9b29c5460a9e92110e53cf6324f50508d4c95a4ec8602b309b152b34393e53c4c62a3225854d349d2b6d2464c24151744c2ce7e99aa325135a5c652146c1cfb)))))
(br 137
(br 123
(k 8 12 0x254ee2fab447cd63babe8d12d2fc2c47d3a51b1421e7748e4a47c6f96aa4ac84749a4624d5948cbe0c59fcb4bd37931304f9282811f2931827cd65238fa6c242928a6a7a9198d7cde8781235f3b9be5a1366f5e8afa042a4c59893d7c9bc9ea5ac906d968afc5e8a1dd23238fa9c1ad3147d22224fa24d520fa3051a5ac8c47d1a2265a5b11a8fa623ea4c5152d4f646bd4d826e46275032d0f93789b1f42f8d69191af58a9f)
(k 8 14 0xfd40a1c103199e855e629cbf63e770914f4eebd0b33053626e5a3b87d0aa849f260a6d7a1254b58a7ec7c7ea02774087ea6c4dcb44693a3ea5a47dfa770fd315223154d3e8914daf647170913b9265e8bd3e83ea4c4ea8b1980848a4c48af58b0709fb193a60a121928728642e6262a460e878204ab3243fa34d3079687f43c609025be469b5e8c12167ecc4f90e425d643047ecc66e87a0456d662430b147b1bf6627c9bc4e93196b25230b1a362f913313e4de4c48dbe5922244e9928113a96a36469b04b2042253a6f25ac99887ea752d9189cbf51b7c89ebf4989317ea7b1b26245e472d34a463ea7))
(br 132
(k 8 15 0xb3137014b459936bd09521e029689512a40a6d7aa709721d66539f64dcb329c4bbed7b0f0ad4b4e6275221f4912f53e2f4449032f56a971265ea7c549032f55614d495354697ab54b9353153e4b54e919785ea7ca714e4b0fe27e326297c27e764960613b355e8a19c47f2a44fb165a912922b49f9d846a3c62a7c649fe5a734a8a5c5d1949413b353164a2b49d8ccec2a51e4be329323292c0c8c897488fe9494b06ba5a34fb99cb50f070ad2a68645ca191e4fc8d3648d2d2f54e2a4c508d54887568934ed0c9192396a9c49893448499bc5b7c92e3e497818a194f2f14e6f10249a3c9f91a6e4a4b44fd1411e5393e8da2a6a43ad418a9fa293b13ebd9a853a34a913ec596a444e95a5a88729c35a7c8f4688d10eb554827d228d13e5b62c943b9355ec3e0ef7)
(k 8 16 0x25437a8d210d6204c91bd464ac6c96aae2ac6f256362ae430b4041b44493264956a2099324bea89f35710e4f99333968369bd828dc143e65a25af98f897be57a4b47c9fa772f53f1743d0725a5e823e47434de0a85a1e81a02838ad2f52d41d0340425c4393e5b409264b64618b2d4f491ad68d09e818eead2f4de64c150f8fbdc254a34d86f2ccc143843b05238085998287858a8966112549bd828712e44a4660a6e0a3ec9787da050e254b3305371f26abd17a12e2049560a6c1bd82878fa9e2e08ca54ef1f0be7daf49da5ca711981854a743bcfcb312ac10c135966970349549d988449a582a78fa1e1f1d))))
(br 98
(br 87
(br 131
(br 135
(k 6 9 0x2522528ca566b4f1154a4e23e5194a52a46529131ae931a0be6268b10e10e31a35f2a70531dd522a66a81c945e8919296d2f5f21e43894e8709d2f68e953de6b09)
(k 8 16 0x45c3e582548f945e9622e7c9664926a22ca77cb04a99187d22c9a8778bd2c1662faf517233c84593f3511af90e2bd2544aaa557451251523c91b139fa0615264cc52d4551919254c943ca12326621e6321e64b350792364af90c99288d9a83c8d240a1264a365b17a58599e495116538a71e68a84be42592a89c5c3c92b03919033e43ba34bd2a5567f0959a9f2324a91eea5cd43084694e9623453a2be64a2469544cf70ee5e93e59d2c5164615b4b92be4928a3c952d89cfe12125a2a3487084cd5254b6969524a98a5a4a52519240cb51b138b96c89a4a2d925a5a4622d23247095e816d2b7309598a4b4b1454c5097b88498ca52049f4ac8e6a116928a7cd54584c8e061924253f4b1364a88d89c8e2e91))
(br 137
(k 8 12 0x51c873dca71573790e5386f10f2529dfe15284ab53d87acca0a122347fa1f5353884c8c2450f4585fa9c55eebd10e1fcfd5388c95a8b27a8c95a47a1c23516a7878a0c8d3914e45cf49ecc426d0227a4da068b257bbe414a7c9bd4e1bd663e4a52981bd4ea912a4e91e7925a4b54e47a063228a8b23c91568205f26f48d364952d102ad12a40c64c214a1026f7ca46a706fa28651bcfeb3102599f2ad0a7aba4a96856accc113ea791e2464953a068b190ce2d83cd14912ccde1666f91a6d1b17)
(k 8 11 0x9526cb31523e52aa712a59e4a53bfc5994e25f5b4949b24ab33c89b246a721eab8795e9fa2f696b34ac5c22a91af5037b8953dc1232353dee235829b1ee4a87b9bd23a1a9c234ada28a29fb674aace2f010b32f4f2156774a887acd0e7b83baa4829eebd2028288787acc87be6822cc87a7a978549f331829dc7c90f59a1c24606549f2f792855a474509b6084d9bcab98cbc98896cc52225491a448f24660a6c60a473911ec9a2bde2e21e8292ab32469894543d1a378f754af44a94513151646917bc5c4149521e1e7ebe54f1f)))
(br 127
(br 94
(k 6 9 0x8b9f68c9192ccfb41e121f69b54a7c1e42ccf3193e91f1a489aa41e4fa28cd3198b91509baccf3191193cc1e128f166a98ca1542a8ce1b5ee69a4a1213a6b254a38c83dd368111734a3d52a7)
(k 8 14 0x84c1cfb1a48990983843a24797da4c1f4a73ee928c9931f20e47cde20e9320e11392cb67e877d84da0e32c7d4ea910e3dd364794e1368723ca74a8fb44d5242489a2489aa5194f8899eea720e4794e9520e89883a1df6a93487ea669b1369f29c8f1f62a536a3091d253196c4c24443922a925ac95385b2a2a2c8d1ef78fc5c5389fcdc4b59215b25549bc153594f4fe3687951bed0f43852a7cb62129fa1f37046c967f0745c4e87f46828d1a7f96a9c256baa69454950553422547354688d2567a4267629c51a7eabcdc234898fa266f15251bee5a87349093ec92a127d93f3727e4f8ff070798493d378892a4797da1d26b304aa6e6e45c14717424d2254fb374788b9ee59a7c45c92bde4659a3e3f03))
(br 123
(k 8 13 0x1032f47c97a81c1c7c8fa2a4f99283e6b66f0df238b837a47172f451be54f1f092be503838549f3251f23e5371722e1b50f7ca9e3ea513b9189b28c918b88f81853c8c97c557a4942753f3505b92be4488b60b69f9acb49689127e8a24448a7e4b030f24d522bd83c2424a84a3ca73482a55a13f232953613e4796d13250349b45b408896494f2b5225288129447c8d372d8b85151e53cc41b4a34793f250a78a853c8ca514aa392c7df208b91c548bcb448891a292396c2422e84c8d229f09b9192d0df1540a9d7b13)
(br 83
(k 7 12 0x97a6d0f41c2460287a0f0944c21c9584a261821fc9183c2441cad0fe9b9194a64c4e2f2d0959a8958b8c11fa957c8409524a8c951c5c549820d233a7592f94d84d95a60891881529829b9c89d7e89b96c5c208ad9888d205362629ca054a24a94a734f2729b4f4d2f989c7c414f98fa0e47d0754846c8c7d091a6e9283a1e06d96a469b8ba062620a9ac3e12bd)
(k 8 12 0x324a94d4bd3e50325e4ac5c92a5a4995224df28b896c5d7b131f22264a90f43ace76296774fcb325e8992b1796a0612a8990f3b9e425a6a91a457b0916621e3e7d8fb2f61224cbd898254ee5ed3c87060c04bd97a6c9697a40cbd80c2427e60a6d021f646a6e4629a7ea6d195283ee469b2965a0a94dc8d7b138b89696c9a9f29340cbd0958f91796a062345d21c8c9f2959da9448ca58b9265ec4c2453a12a89a35264d49322e21e6a5b9689112d329232f8182b696a6b234aa26915ec260e9f)))))
(br 125
(br 83
(k 8 14 0x12b0912f4da3a09fb1983453f6271743cff13512597be6122331d14b138b9514648ccd42334b51c5dff2d07c97c734a8694d5172369693af943863134439dc9f25f1723612a4d99be5361125aa1c9f14643aa49693a60a5426c4da05464389d30460a04b1a5a60a952b178e843d44a9464225195190e4a9a42d4449324ea8d6621c44a8d5207f59c6d2b350469528cd8d47177f87712b3d25a54a167ea2411a4493656d8cc1a2891ce5fa12a9b224ad96c5c23446c6c549369d929151361de374156a7af989c7c9792f8b8814f413a6f40a8c3049d40a563e2324ccf440a8c9512a4d65f178e89543e12465314b44691529323408a4933153ec7c8cc3e26404ad16a87c6480a321f4ada29012b53d999ac4d88d26e02568b310252cfb3525b178ca8ca48a4ccd3626e6a46d2d52d450e70f8ca55febd)
(br 86
(k 6 10 0x11719a89be4bd08f4d83993643aa4494954790ef911ebd8492d09996c5c2548f1fe5af966c1c2644c50ea94662e26d1910ea94989b11798aa44b62f1925d7aff)
(br 127
(k 8 13 0x9b03fac693512a5354644d66e4fe0e255194062e11280a93514d48bc652e14944a03512a5350a9a4a2f19439a4808336a3250a2b36a301469252a3014d925549454b53d8c880ac4a52548092aafa344f62a96a6c2249596aa441e5a9ec669225e2667a4a8952928966a5c9f1325486541e4a41d2a4f4cd44889275734cc44d8e0258c2f89b1b8ca1e6b1f2024a91222509468874d895495528c88919a8fc949ea550112a43c666a20e43a6d514d443a0ea90978da9616297abc6692932028c89b2a48491a9526a8bc0443e2f194789b2544691512346cfb5942537010fa43d454ac652ebd)
(k 7 11 0x44c899132dcb41459292b638e89fac6bda6ca93f6271f119404954daf489892b344750944a32874b8899dc870f966a5e3e0954bcc489c657b0f11f2f52a4787724cbd4f94a2f4b11369525a878490923e479494acb49688f5ea3f3107f96917525358fc959b07))))
(br 128
(br 89
(br 127
(k 8 13 0x8ba24ad2468ba424867f0713744d079f93744c53c6c53c8d1fa4883b35138ba4248490c1d1719a41d1734cfc56abc8a8a49f4929a60a5144c86f649f492a2e839a6424f490a4b0722e8966a5c908695e95ea7afa342429923eb5ab92148c5ec6c5ac7d2e24a5ecfd519b89d8b589a4b3f4860e2bc1164ccc53f4e57a57d7ca9a6f518ba6c45d094a94622e9990a7a12f1f23e90a13372b7174d8a721d3d44a0f3512e83aae2af359190720e979d843ad4a78f86924293242bd0bd5ad5e6e4e5632735713a69272af2729aaf62f19)
(br 131
(k 8 14 0x8b264b51fd1f2428189922d17495212d67e8f0fa4c96a9f23e9d85aced3ea5045d244c8b53e8d2bd4ed1e4654b0992d53652cfd3f1328a5a85b2d51e2968d2f53e27f5903b97a7d4f90f4b27f133fc245e93b2f4fe252b5193258f9174852948d3b0964090e4854546c7c47d021029b91c0c34a12bd478448f284a343ea125aa6d3ecd25292a769f93f90935495053344cc84b612a8155c9a9034527ea1c852e22f2514516c794fcd4a6a3222ccd85a2e5166b21a5812b35526967f55c2566266c8646af)
(k 7 11 0x64c9509264870ad10295a29fa2648ac96429719a60935484f2648ad334de15a874cd5c4854a32489899132552157a9c438bd1453f5131f8991d424cd1fa8cc4c66a2644c3bb363e246cd819133357a9b4f88d2b413e8d2b68a7923aa29453f6ce950c94651a56a3a98c844c9394086f16d4a64845a349b0f2ad0ab9f67319272fd91c4c52992204a59c8772723799244e468d4d92356b355f17)))
(br 83
(br 94
(k 8 13 0x47d0724683a643eb044ba0e17e3e608368aa60c7d174ccc422f31378999191746cf71178ca5e8b1158f9ee8ba6d031307ec8d054863e4860e7b883a2f4b22a6f0fe7e91790c8e26608f71ee83c8446c5d32af0a39aa461f4956081f49ba7a8c3fa2b1340881227232664acd60e4551d48d357bc2423f391174934a124cd3753c4bd4c486669c9339ed7d36137091ee3594669a891520f214cd494e48aa469ba0f099a81f6426b24283a54b3a2e8a9374ba8e3214b9aa7b234550725c9ea0e4d53d8a92453d339a897a997c3f89b19547514c84a9fc99863519f582ff)
(k 8 13 0x44cf73fc7b9ff2110e254f7a792f3dd368e89b21ca323a953de127f82b49d40d351d182fd0cc112ad849ee609248b89c5c8e9fe898d204ba7536569fb3127c928ad274c94da2677908ff21c4da8d212471315a25d36f727c28a8d474fdb18c925d3a48dee60a54b19ee12a3264363246f74d88c89544d8cf78e8c148cc918249899de2f1f2965288d838990928d9192e0ad2268da1bdd07458ad29425d928d1458f89d2b6862874b4388d26c5151a56d0dee1bd4b0fe7ec8e268108da583fa428d3f64620452903434ba562eaf))
(k 8 12 0x23c41c9b23d26ff08f22c774688b4dbdc26dee12e998f8b3a7e31a660e1434dbdc23d3212e91d0cf30745abc3f8de3351e0de47a6dee7f88725c89a3a7f99a8f08cbfd2e2349b7ba54669ee778f89b23c484eea508fa4a449913247d4a95262898a541d23a19198f87d47d3652c3fc8c612465b47a055f1712347852d144b8ef1d8f884a3491a3a28b1f50e5248ca54c8a584a6dee2328fa5c8f242a2abc26e52cd2468c92f254814668a2544aa6c9fa76979dc6b0ee4a89b25e8d40a3e4b0983c0c23c977f95e20e26dee811377f89b475ee5042ae9e919ef4d83a461208d4f60e4f48d7ba3c4793d7b9154f60eaf1fe3fd1e27aff83a5d32bd)))
(br 86
(br 87
(br 84
(k 6 9 0x1746329691a1e6516c8ca4a2648ba9e62262992dda43d90e7723e44c959885b1cc7b479661312e8cab3459321dc651fe9198d4e8d)
(k 8 13 0x1093e440e5240e1229df2911e4819238ba429914e8b887a348b96d0212e8b2cd0324717948bd23416e2a8184890ca446c24485173d2529091a2447f28b2145d24f24b52907166a27210f7456424a5158bcc487a4659a064a52390cf533430334ff232125b43d02079336467f43e06204409c43cd25664c42dd245f29c9ea62991e44b5664f63e1fe62717cd44948a7a497a2522269198a64a77c8899e4a714e66a2644eaa2b34b98a66424a48992da5d25318bc2c8b9455ad25262a2c5e420fb252070911e4e92f1729d0e2748b9852a3e41c5f28725aa2a06123a296e2e95226ac8a589da3dad1798897234279868b214c8951ff213e48797a818997cd3c51d2f90a06295f32514a52d23a2c5c5ea2e81c24f319))
(br 83
(k 6 10 0xa922c3191618cf722d4a89a12f914a7fc5c4094a89a122127f47e2e2442465aa5425f2771322a612464a97f8813fc7fcdc9707f84890cce629ec8d36bd)
(k 8 15 0x1f2598458fb3f2423ea4a84cbc7cc3cee136f92a5263363e3348cc260615248632937fa1c3e4494f23dd3224a997cced4a12a59c7c8b9dd9a5241fe5a9507f9fa1eb324a1fe5af910e4da322f8fe2a32597c0c2f9368caf612126b3232bd7fa5c1668b9363e3b8b33e5261523ca2c9b92a995ea063e517122156914584494b3cacc90c5cfa5ad24496428bcb44853f4c9493e83eacca95aa4c1333d488234f3490f28bc64fabd89892be45488996e2e2349b1fc917ccb4549662cca9498409525b22a9f9fc58902913bd2448e8a96a6245e321229894f99d262abd12fa488d2a49b918f72a32f928b18cc0e1247c45d0277252a4a7a92c0c1dd0205b40d25661ddf23e499425291032581d44485624c9231e4a8a7a5b40a6d9a464a916654a4c848f21e51a455520f27d8caf5fe8f)))
(br 74
(k 8 14 0x4b5211054b51a4e87fcb5120f996a3457cd4c33104b94e8d1fe54cb4d21fe6123526818669849d57c94425255152d4692d588928873fc1fedaafa2a34528697f95f2d3093b1911a3094a2628ca349d1f2ac92d22f458c9855e49492cb4b1c85fe0c998c5c9a9932566c7c484478ff2d8999a4c42968d2f68a9693b19061276964bc855f0b21e3fa068990943846a7d4a0b69f4d83f82d9f48b46d2434a07256689d334ae96d3368a1fd0f5164a127454b6320973e94f454843e96c2475d549fe928d57ca427c9755c4fc8424a714796c46a330f0f2649fcfa1fc9f4d92113f4daae4fcfe0fac990d7d3516348e42abc65fe525293e5192527ca32539193eb0445a4a79262a294590935464b6207450b6338c7219185b1c4634661e99579294843fcfe8b25264881326be40d3b3fcaf9ac959b3d)
(br 140
(k 8 12 0x13f3709f4ca2e5a9c52529c4967621d4ea51153e90f5888d43c240fa5ed25625267a0694bcb56347c5ea7b3748e42ff10f3884693a712927da5853852c3d4b38a3427b35a5935879f50e29d2590abc4e91a0a54689f3ed24ee2d45abe42d51a494b53ed25261b445a351714a7fc865a4f4650994fa6c8a8b54867a7d5e845cb69d29687890cf6468d1322a491a8f2114f494693d5e9942da1e4a53da4923909f55f13)
(k 8 13 0x16a8bb3491bfd091fe579344a52145d9a849ff3708fc55217f99a849c448d217fa9c43e521fe5a90c4c4390966887336da17acd4866e12e57b3466c248ba48848874ca3c9f2be2621e8712146a94af53869304609925e9fc9ea266693d0b7138ad5c609324257a22abd304cda4d14192812f51a15e84a1ccd9ac3c648af27533213ecc425ca7469524d41a5fe64a34849fea94387f2a444d4e8d5295e0ff9fc152109fafc4c7f8992d4d2a2cf536274a513e5252e57abe8d13b3fe3e8195f3523e27e0657a6d9a4853d1261e54944d2152893589fc4c8ff415213363e297359d8909e4c90d2b5a48cd81a340ef5f9f93f9d92325e3e2655e4f427e4664b36069b3e8a53fca2abca285d2d552871ff3d1455788a93aa97fc842d68a3f849a6ca514e69af93b4b44eabd531309eaa2814b93a10e46abd4a26c9764b34e325))))))))))
(br 97
(br 125
(br 123
(br 104
(br 148
(br 81
(k 7 12 0xeec90b789a36859011eac98b8c9405412f65e5f1223e94253d2f3b8a4a6f2f819bc2f62f0f21e206a58094940cf514a77648529dd03569fc9da1e27592a490f13ac9898bd27602bf0bd3b8969137aa3512568a51ea8d1fcfa9f)
(k 8 12 0x2f4ad0b756aec5eb041373f4bd0e4f8935c57e9d13a32481a5e6f5489b106a512f41aa52e2944b52f41aa4ad5b97e6d09f20d015297a294b69131c57a9f02da7d1a36add821071831346889a357a9f16ead5dd144b8c915252a5c8392eb7978a12a436adc25d422274f5bcb44b96f033785ba0f3b0fa4ed245494a5bcb425e9a9dd2ebd4f8529c49b10338a02b75fa444b9354f96e25ca915a9eadd4227426f35839829f0a19aa5d7b0f1820f58ba36834050f15d9db0496a067a92d236f540cbe4bc7b9da1e9d5289fa4c7b5693d24489a7c9fa5e274a7cb4f58da0c9793f45506c943c26e938aab5527f))
(br 139
(k 7 12 0x649354920c264a941a929d13228d934d29a1365296f4d818a32949d12ebd9ac044064e080a8e76509f49d202bd9a82447d51d349d17e4faf692294bb0419fd9250a742a506ad98c545689f5d8a8a7c4faed124bc3697c44d469f2b6898a396e83989fd520fea90fe5f96e9113a548a8a6a8951a7c4b96e2253ebba4852d3c91db45ba461fca352c4c0bea33fcc6732d)
(k 8 11 0x202bd09da4d342de932d0914b9030c18197b3d80c6d0f24e525139887708948cfc48afc418a54893f569fe5a2a441a84146c93f98c28e9e5f852592a33f9dc2b4bb0d2246e2a9438ad25a4ed5aa93fcfe2b0b0bd48a725da0217a5dc1d094065e2729ec0c84a0212e48d4ca4a0303a6cbd6e27420e84a34995dd14536920b6b741e764ec9996a448a909144b722ac5a692d0ad32c2454a6aa4c56764ca8c5260e5262a8088d14642922c51229b84af53f23)))
(br 94
(br 98
(k 7 10 0x28cbb25e203234553e5fa4421f15518a2ab2a75d8bf489a44e915518772845f0be48a1f154b9e45192e5240ee4da7e47451135f87726d3f2d09f3b97e4dcd5230910a879114b496c1c48a1f1543851a1e8520e914f826e6e9143d2ea9)
(k 8 14 0x13f4bd1d1233698254a7c20f299f8c12529aaa53e25ea98e884cbc4c93f41d5238cd61e28d0f1095d92f2f04d65f235d94643d2e9930602a70978ea5223a8ac9c2d4f64087148cd602bf113aca5241c1f8889be52972fd2213254c55110b5839374b889d14b560ca53e0bf27e2a4bcd44b983038e9111524566b1d10b4b89f29d820be5f89d57d4f3583ca61e13a9eaa49f13f2903aa8d0f4b9514f5831d7a84b97f151472d0718383b4b9294557e911074556a4d43aaa52e4f51528b2960a7e92226c104fc6d0f60ca4978b52453f2313e8bc541bcc1948a3305294dc7428d498a92f3580a848b91512938c1c4bd0f4ca9d7643d070bb1d65a21e7a9c6533f1269f13e87a5e1b50f9fa9d52ad))
(br 129
(br 95
(k 8 12 0x9d9dc954a4ba7e27a7116b4927f2583a7c80a92536262d49a8912b56f3b4fe4a6d24a449564fe5227c912b49e95b2915a4a4c5274894fc967711096a4a9ac6cb70919684eb266a0c6b73241960248cd69aa34489aa72c53d41b4774881c4f29d2253f250949fcda26d394085b85f518fe9d9ac054a0c5a484e9133592a7c18a6d92a443693a1466d2766b014bc5c28ea24964e13b929b451a056e2dc3264e1174e992639a96ea3ad8891369a93af52521f4714e8b749c28eb73544c9494840a6e765164e28e6b015294f0815ba9f3b0895b95b53e6b171421354c9c49c932a12d618d6e89928b4ac33b80c9d2f1d)
(br 98
(k 7 11 0x176489472f2022ec9188854a467e4dc929d4449024452536aec468da40c04294da54a465e9714a2245f5b889325560b7294f3012452e53480a952322484a22c951891324ad549fc2ad12192449fd3a0db3528a810ca895d82fa3485088a125f32a25460bf354f4b6c94194fe2148951cb55213b889ac549238482a65a9ecee227112d88c4c9ac049c84d60e6b26c77848a69b49d4486d54c95229f)
(k 8 13 0x5ba74c1294a927ebb14a609520da40a944f646a93f854c965f1d01b64b354c952089928898e9b5829f12e07541e925a64a80cbd6e4e49129e97c74378c197c04ee4b491043a8cb52fc75522dcc12a42249754a444b9299e8a5c953d8ead53ea1054ca4888811366d2a64b2f8386d1c45da344452936a6c94a5a92aa67e4e51d4a410e49c94da37cbd6e2244067264a125453228d122654a8113249489b488126612649255b652475112d494a74e24e48ba5f2525e546771d4a6026d044cb445edb259f93d49646a93f84a44e8d725838c924aa6c252936ad444852c051aa3129b69259191283aa53ead)))
(br 84
(br 86
(k 8 11 0x1112530f1259492d1ea48c96237156c4467a968329230743e4b2f2464b4f59495b888f542d0912548c447ac3e5ea725e3d622446f65a853cbe1e9f1299290b263298a83bc967644d090ef0b9692d247254a5ea1477ac94929eb292aa92cee227f25207f4fe2250a464a13fb0a465a2863a27c7f4b45b93ea198851d11368832247b3fa5a494b68f67f94cfc4f92d4a4ff2311216e53c3c7f3d8714949b36cc5eb17)
(br 98
(k 7 10 0x26a0a54193f3b929dcf509f3fa1e5262a0ff110d250c5e4a4249f14e692765d93ef5109889159d9097a9fc9da1245deb0f9aa749287ac3c91888879a4f521e5d9acf43f839917bd9b488a2e7f9f86d28c8ba7e7fa3883a1d1721621e228ba8f3f4893f28c8ba7e9120e9fa1d760fe369577b2c27a89da460f350a53f89b5852221d462469f9fca37ac5d3f2d)
(br 80
(k 7 11 0x3aa1d6b3f24a14f3f8a92f24685a22a3cfe7a4fe5a91089968979e9154456a9f1154c69e979154f9354c45464a4a4a8a06632f0975aa7e2f1d11241c8925c9a17c894544c6bb074683188926cc42f89b158e892c74f5129aead3070b729cc7311639da5d3a3d5251075b64a223257aa7421cab8892f41cacc46533d9f853c7498853cc63af509fa75ea51d4b8ec962f0f)
(k 8 13 0x4751702fc5e3b2f04f25cda09e6d5dcfc9fa2e297178e9fc1639dcd44be5b4904f83a2f512db3f36a7c3693a48d1341d0f4467e4b5118b84a50f98a4d110932131192a34426229d2632d21f3d097c44c626a858bc751220e8da469f13e8e86d64cbc296992be639892f54e0f0f25e27e5a23ac1a583691ac914b8e9932f27c98c3e6b1708bc952924a45e6b5d13e4d41fded772d36888d5446b24fe24a5cd7b9ecbc13a46cd4c99894b4d64b1787cfdeaa7))))
(br 79
(k 8 16 0x9d44cb44ec44276929690a4d8812448506342a256ebf16a518a396864ad4a388ab448816e889b4b291a485190b4914628e93251225268b2d24aa4c4512085a4c541dca3a2c4592c518a23b615b82debb454758224b291365bd256aa1042a9d1a15ac92256e29289146c90a3a4cb58a2653f05b9b45d44b0536f511226e929b5324b51111a4490f20e879b532f50e2445122250a0fe8790f2da642a891a5e8ba367f1570f259072b71b4bd0f2da25ea9d5390126444864a256ea3094a4ce24451211743cfa9922e5a6362661e717aa74408fa444e2b55f89d2922766d84a44848a39d9492ab099690918d3b293172128aaae2248d1b44417d47177aa248888d225ea2244484497dea8d519172153ac9628bf29418d125d0bf389f42943994ad54335)
(k 8 14 0x3144d96ead10a508a33b8c5405364495a28cc97aa9c2029750848a5d8a2dd5a405250c13b91256d145090b311431d192f553cbc2949d6285bad54210a7a9b47aa74325eac15397c3d50e5292e13ab7202929258e99a975087b0b287568a1224ad09992a62f553c3c21e8e992894042661e23ac164bd54e2944d89b5294e7aa758a444f51ea590f29b569fc4e8a52642d8d27a90a9d3f82466a73145889ea429fd4e4041fe3a80a74914d8f54747524429ab79d943010a1809229b122854b853a2731192f5122569372509d93936524a19ac0546bf))))))
(br 95
(br 81
(br 139
(k 8 13 0xad3244d532bd24a4d864d6da24941a27b489935b5b8d12b45688da144d68b24fe2f42056ea12b54f15192344ad285493d4bd3c844a049114a4e502ad96c2c15a529dca1048cd4569fe9a26a4d9ac7f52c0cf20892cadc53a6c326067f8dc0444885052ca5393b8f6910be1b64a898d8a1075948d2911134895a89968b73243266a36a9448992d10da3e95af912e48af4f2c513e0d301408c92448123ad124e9fad90f17b291425ec06622042072964a02d11122dd0a62a029f529294b494c95f20899696c6289f29298b25a285102a11a22660262af62a9d)
(br 124
(k 7 12 0x51d3a8dc548d8a697b1b95b150b0d13f8a3ca58a252b7044d1e52c58991917b2918c889425ecad4f0f08911250a762a27427d3a89628890fe7713a6495a930c6a109d4494240c773cb164a16f4d206a39265b94724cb79ea744e8fe4989fa3c5464849d36062253ec50ef0b8986295a93031a75122055b2d25a18d3aa107350af54f27)
(k 8 13 0x7ea4d15127a48fd49c0449e922159243d2712688c9512c50f55293a4482fa262a24e938089da529107fc6d27a486d92a258b3512742c7eaae4ac4ecd64f012029a89920656a79892743c3ac2c4087550a9c4d61e4d48ed8c40c2e4e848489029b8dc0446d0f425222374956cf2c54b885cc5350a795c3c4260213b01959013144ea8693278aaf40da4ea256e112b7878a52744f6b632692899381b6969dca4a4852522a52268914d44b26b72724a89848d254a245254bcbd8a09d2dcc98ea6a212934b89d1b464c754b2726a5b87713b272dd4a1fd2f2f80c0c5344b6135b4658a85862c0e265351d2744251ba6a3aa523a1b4fd2f636978094744c8197b018796740c44b242253e6489f22ac994889112c985d244f8c915b44c0e5285c4c275124ee2a2771d52c064ed1)))
(br 75
(br 128
(k 7 12 0x9d46c7713a8da8450a6c3f49312949c9e6a9f0895a8934e8aba36934c93509a8e99a7ec9d1b0f243cd240a7542b309d9d9090da7e93b2749b443f6521a4818c8488aa991a4b1c666a23295cd612464692448114e990d24ca744be6b09938991429123262c2440a6e36bd09ad6e3a2a6b1cd61e4e4b714a3fa6c09144954369fa7911ebaa76b7358b8a52754d2363f444da63a534bd84a4e5f03)
(br 83
(k 6 9 0x851424e90b0f1d49109cc9e8a3689d13aa2a84ea44418d3aa18786d48be41edea4c41546787c64fa31431493191357a98a316330f4081ce8a7ecad1d0339f47b9ac3d42bd)
(br 98
(k 7 11 0x5097a792245ea042cd1240943251425e903368a1295fa42c56da32f9c8285037c8b72965271207258799c464f51a2495f25ed150f3f542750fa46509429093889d215023e4878eabd075a48e242bf5421f440ec69f91796d149693b0944a7c294811094990945eb66d8184286d1c66b290e3094f8716897a91)
(k 8 12 0x23b2d4252b1fb2f0ea1c5223f53e2f4d197c6c285fa1a2911fa9f38cfc3a93e8e91d268914748ea129f38c9c16f25135509c53e285665ec3c4be060f58d9b47c97ab52062857afd339472dcea1fa7d224818b642926714f8a10fed126a284934653d7c9a2712224fa072587a741dcb327cbd8c845d6b49448931665ea2f5b051e4ef93a8bd488b724e8da4d3f495085bd1c931fc51d3a3f4b7498ff4911b49cb74f9278ed6da209f3e9022229d4493249cb726d42b30b7448ff170a14e82a96f27498fef992c543a9228781c61f19040c3d3aa116a5083a922a193d25f224e671430f59887bd48793fad87524451ceb27a4a857b0b))))
(br 90
(k 8 12 0x15af92f4b327c2cd12508a15ec042cd421c5015ea747ca4c4e91d126ad127015988a89392ab5f27f17a2f52624c50bf450888a8eb34499c2b5f22b62e7f8a8b30ff171264bcff33af6031b166888b3508715e87f4989d0f9508b34499c599f27f8a83faccbd8584f86759a844f81c46d9aa3d3a49af6030f10e9389b10e0e5b8aaa93278d85bab61245c9ac9c4d89f38c1c508e2448feb74e8b716e2766b270b79784996c9d13a7f938892747f8ba941fe4e4d447a747f8bace0303)
(br 102
(k 6 8 0x43c2661ebd0ad5993b0a798cb5f22249d1f29309d598889c5f27f29e1f0b14a4d9421493fc9c499430f598a121e9d2457a274a7a94408da8907f9383fa946496e8992c5c5b8932127f52cbe0701)
(br 129
(k 8 15 0x246770713b92a561b64e4d53b3f8b6cd61ef91258386b338913fcbc4fab63fc5c44c64d255b938712b52b3260e45c15c9f9da7e4d89f62c1c5248394b5538c9c4392624d3eb7489170c9a4c9c959927ac1dfa0854960e9f14a9aa3c871124790eb71194f5559384f8e67149e0e2cc929b56e93878ad81bd3d7cdaca58986d344e32708ea259243cc92454b1710f7c8ad45d0f59adcff290911264d4b73f8fd2be9d9fe3ab31418ea6aa5938c94d4b707f24e9a5ba965e2955b2b648891528a51122ca0469599fe2f01)
(br 135
(k 8 12 0x92a024394f351194f62221ca750be40c68750885a1dead12767aa7c28e9f388878094ebd10122653be4d1101a3a162654ebd43894adc5091938af444d8a9e87198829c4c718cbe52626b25404a71ea6891211267629015bdc453a032f1122247c97a71a39013d4d617a714994f194f96c4f823e324a5567113e28567250872768f5ec068e3e43e4e2bd498429ea9f2326289898d42f902fc6502bd539cc80a227a90a0ab33d1c4ee0238adc38a4a80c5d661f5194f433b14898b738a4c4666b117c85296698bd5a27f)
(k 8 13 0x52459c94714047c97aa705e96701a3ab6498bd53da43488123d7a1c5266d0d249942405155e89ac1d15344bd62a4442926598c546434c057a475a2fd0d242840676a56885acb7569926315a64c5c45e8e42d926924df225313134711a31d126ad405667f28e439265385ea4ca7ab8711f27fa5ec536849a7c94be4d11f2bd1a25eb152224ca72cc2cd423894ebd126d17e8bd17a59838a1488a04894f96c29d7a598f52f4db571f2888d25089b1c57a910559e442ca499598a11c443c04a75e92f68bf4ce2953110b15404969254c62ef924e8bb44526522b5018baccff1b)))))))
(br 83
(br 81
(br 139
(k 8 14 0x99274889f44b59a4ea24c52b43fcc6a1032992c1275314492d3049d8ca024455a23c27602ff0f995912276330f5088925c64b0460c3dea811fe1ea7f1131d2b47aa36ea262f51427aa34509eb1d2b6a2284c52b44498a4be52f58d87abf47ac7582314ad16e91bd4474bb449832f0f50fe6516d76ff96aa4278be202694b9828890b405020ea46a84809ea306328147898c6454a3294c44959ea0f69d8ccd43d5523063281879014547aa2a62d1425d274c523a8a5a2053b1910254b05febd)
(k 8 11 0x9186344cbc474c6ff18a8c9ea98a2a44c3c859312368948e7a48c895d87acc5153048aa523067a8987cac5d8c18091b2032739893c064627b2324f01102bb9a88dcc480b0427a80c9d2e4058273212b7c8e564f4f51694a67a7aa33670f63e91142d02424c539cae1ebd1922225ecac8aa8e0e6c595c6c9e8bd3b8c52922b65b0b9594919256c54508a12b65a5ecf4c7277f89393d9482f68f2919a0c7634ecd633670c5428878889e98c18e7a3fcc5a6a7542142735ecae1ef9))
(br 102
(k 8 11 0x22e41cc985cfd1b089285014b91d22501324ff271014693a216856089306785bd51211317119889ff3d42c338438c719232899ecd5430f0898c95a11195bfc2ec4b5fe7f8ccfd272330f859072ec4890b464ff2723249a230f9ebe413f7aa648ca02475013283fd0719404d2a14b83fe3245cff7aa65763d4262714ec64425ea0e29d19c738cc2c7c837a5c85182471424fcf9389ce333d097d353d8cc061ebd)
(br 67
(k 8 15 0x45d2f13e325f25ec9c2062e7c9fc889ea4f8a104798cb750a233d7c87c9cc992057b0f2523f67a8ba5e1930715a6f27c2b4c983cbe4e1124455a4fd317ac5d273f8ad2248c8f9569131126246c7b9fbd4495191199aa4af59f929988ad26b198a8f51eb3122494aa307978f522a94ab6b227e5517a889ea9d25f1b9e9cc7c9251f288cf4c5839354fc7b13a9ebe49ab16322f48a92236c455a42d3d41c9ecc5ea1bcf524c56a7b114496e1ea9222062cd60f2d09fc1d1764bd4275158b87d2349d83c453e084ab67e4fdeb0f02b68b11449137a92f98a2b171354467e8790f1297aa233fac8a290987c441b45696e8b2d97c1d5227e2b6b30743df225e44d2f9f9b4f901eb354c9526d989192b62a7cc3caca7a27d528886540c1d7abb)
(k 8 12 0x245fea917a6085ec8d07305532f22e5252d445f27f14a83a7a608f53053e44493942c17c909274959517a97c94c1cc10ce3da568aa0e608c12629d7ccf5530f17a515f220ea93e4a2af5fe20e60aa4f98792d2121fb193165a316229f11788a5aa922e919098391960af65ebb1523048c98a850a9628a956cb62e13b497c83fbe430431aa4f93fbfe3630424a5b19c4f9e824c85609133d97aa48c897cfd5224c4bd0642a7d82bd04ec667a4a4c1498c1275424249d3057af98790f3e420c9fa3e1ebd1127c8f9225520ce47d2c47d5d3a2247d3f51128aabaf4f560844d5d6f9687a9d5253e49291f4703f23eae3d52d3f92d44522419fc5d7713))))
(br 91
(br 104
(br 93
(k 7 13 0x6d0ba9f0f50698bcb4caa3051ca52d36b147f889bd489cb53e225235183d5129f0f544a8d92514fd535293fc96c5c4991796a7c9489b8ba8d828d23646c369de9226e0645c91a0f2f96a441828d2469e4fa0e1952921c136929b95789a34919787fa4c45e46839828d419154a49a9ea8d2533d0a37aa071d13527e2e475575149197cb512a91fe979174be5a4be06ad)
(k 8 12 0x23b133fc6c97c0d0f12644e1e0ff499e4831ff3d21f133fc5444889295133b89344c87598b387c2c216a18784494b018190f202a5042c4e2a80a7cfec121e9788d8092f6288198a80cbc8093d62c3d0e9713e2441963a64a24a10dac19784894a27a5d44a7c324ff1711344c3e2a07fa79dc4888964cbc23a89324ff1743e1622422f4544a3423512a580823653030ef4f0ee7f112404ee9f0c93f8892153f1714a214894f90b46d0911313488896488d80cbc27b1344c3d8aa3))
(br 89
(k 8 13 0x3fd0f11321c9ea272987a4c2b50f8588910e89ab62a7f094c0c949f30f49844c55012a4fec110149a3a3487f8d81a4fe7ec9d1d81894a4c7f40cf91a51d87827cad939fc8c84999c7f9b87f24e4b0fa590320627c81c04ad939fc09e57cff2981c3e269d1fe3f9fa2250131449a8494a7703252f987824d4262c3d0e970c9449ea5692e24c52a241fd5a4491738a761e0593fa374911e3fa1e13a7f8bc0e02cd)
(br 129
(k 8 13 0x8baec304b5244a99793e8792f43c87aa53a1463f5832f10f0f22e9fb2f4b9464bd1d4ea041752e1d45d1e5829f80a8421e875488f2269f20f2f11336a0e7cc3c919137c879479fd3a274cd08925f234e83fa2497c259a818087f26e0b2cd8ba3ca3a6f0f0a54887936939425021fc770b237a128f449532f5dab44494a1266d1fd3a2252e26c4885d44a7c3f94a4bc87ca69a43df29d898bb0ee8b9fc23c3c489263f8931dc369229b5d84d9b52f2f3c92f12f489dca111349d3e17e5e44d2587a2546c5)
(k 8 12 0x12ea106b8792e5d89110f3186543e528951b1443d0e49ca303ca0e7b0f8a813a9741e7b0f94976a909d11221c8f4e854c2d0197c3c80880a1e8185a5c87a163fe0211d2fa1f0b54a8d4211913f2f4e9155499b0f0cd87a3642c54c56967f119889134bca5cb44690ef554aed5a4bca59fc8ca5e4bcff0f21e3d636971fe4b5459792d89aec5da262448893a2165a5348dd6dea8951a7d8b1713d4b8ff51849cf61e2264a43598e7b0f4e89d24c4553d2754213ea9ca5270f10e94a2227a4399b27969fc4a61e45e2245c8bbfe5abb5687f27a24e270f27a9704fc4cda5288912987a4d5a21c934eaec50834a9a893689b21e4fa24a14ea8d8af9))))
(br 127
(br 75
(k 7 11 0x21ed118a46cfe13aa11267ab161ea904fc6cfe18a50d349987acc6297618aa1488a131431632831773787af46283aa844fc9e93b0fb8b155225687a02a11522a487a84f2c55e8bd404bb68cbc0ea1d5f21d57b0b40542224f912d3aa2ea9091548a11dc5f3caf58aa31494649d4057a224832928b9195ec0566cd)
(k 8 12 0x2f5229d334b51133350b7c9a2335667f1ea4994242ca17c8932164bccd39a74ad5e85097a9d688cd59c3c8086310f31a843b8c64b51356c2df22928ba84ad24c0eaf95095b0b0675086960c057aa3049d1d0745df212227e7cc2d193cab57a1e4f50f243d3d4bd3abd68aec0ff1b11f0f9e8bd46e2624c23582a125e8d8c187af60210a49d35172f49792f879138daa58a24d172f50114a848529dd5210b17649371d54d24a2fa271744b15464f460a0e43d1b44dea1e43cc6483a349b5eb44495358b91328e5a41d260fea911b89946897a87d234358a936a0e915eb15769f))
(br 131
(br 75
(k 8 13 0xb30eac52ec9f0a1315521bc83598a14fbf4911265d84668e9d06f94a4d662ccbd0bdb6be58b0f1471522457b0b1234f1195e89354c3c9f50893598b3232bd0919f93e4449387aa42ee8a87be58a15287a84509670b1a2bb0912ee7e51cbb4fb16b2870bd509a21faa92f4d14984ac9149d5256d275ea861621f3513b095d87527c9149c175525e85e92309a3c0c5e8a893a93548a92f6130f0794a68a1e6b2344bd84aed8b2f14259976cd)
(k 8 12 0x274cd18266a2a2f466accd14ec3c21eb32b67a284ad9796a66887acc68cbccd4ec0c2232f3348486d205254d8818cc0c9e99af90da489193caf55a4a4ad206969fa4a57a17b314253a4255b2f68aec3d549496061830346d0f9e87ea8450aa4f240c49c3c40cb6ad21e2a60668cbd3a11254cf62a2ac879ac324fd2460687cbc489fa938672761e0d70f24a24a6735c0e5e1254be1f4743aa58a27e7ecf4244719fa6e4fc7ac3c54bf48190f88a467a5452d25a9fd6481a5a5ed14879230997b1497b45769f))
(br 135
(br 75
(k 8 16 0x13541af4a9020e32555e81e4e33d54a4c2f449aa67a126a951c549aa064f851dfb2909da392949c642a93b355ec044f5f24dc9d54815e7a834dd0127a4f602431068088323d3b355ec2c464f54988da4e0204dd01ab99e16891018da4c465352a68e1524a5033e64e1c633474e9010e3193d433a0241a26163f88ea031b499e67a24c9d2ae890bd8bc059ab313b28ea123abd0fea38a8a51465994b032f6023048ea743f582a309d9abd480a528c8a31e66a11aa347906bd5db44345124a42a8ba38c455215250db5377c849accbd2a446d7b290faf910a8191a2e97a2f4fa489eb353c850a94448a5204f3031769f3448193d9d87ecfe8a7a8f524c7ad7612a9109808a29eaa91e4489523cc2506bd97880a32bd3e45e9e480b44a10a940e4a8907950912548a56897d46c5)
(k 8 12 0x222819ea7f137819ea5eab415d7a7ab44a10f917cce3e55216c6760854a24a51524dd46f95692724a4f66e8999d669307f438bd4445097a4988988a3e7a0a19387f16e32f9899112f45eb4547150a53044eace062745695c935e9034bd170d73517ac150c0417d0e8b9359b89ea26f54488bbd438a2643a2e9baf51ebb1254dd3a2a4ce4463644454976f946e7a13b031274e881a74ce2ee36f98985d97c7a9525da240e2934e976a59785f12264a744d4d1469223ea9449e263466ef911b49df2445039288ba067ca6a3d53a3e6126b135a0a2a5f9ba2546c5))
(k 8 13 0x23d1b11e8d9e416cce4786494a6723e07130d63fcbc4dd1317da2a30d13f8448fe2fb45471514913a3049da4b44bd518a30c1275a349182a1146bd938a1146bd8d860c4d2f28c60a84192892954616d3aad81c041fe3625a4e9fc7e93a12da29faa924606678982a5122a54a7f0a93fa5e5e2148d93a7d11aa52228aa4652a4435aa481a5a7a8ba56cf59a8d144e462b52d2762252d631eb1b11b2d2754a8911a40cf54490a112f58d9032153ac951b144b53f8985b68a8d2751d182fd146899234d4b72d2327e93644e4628d2f9aaf489bd5a212e5289f9dcbda2cbc5e8ee326021f488a06891132da28c92a4897aa8c5ea72113454e606a585ed2d3a9f8a59368996c4d8abb))))))))
(br 123
(br 104
(br 137
(br 98
(br 124
(k 6 9 0x56a1ea113ebd40c8197a7f17abb24e98a4a2f4fe10f3b2f61e4f864c0ca12f57ea301f4bd45c8c4fc9e2a0ff3d516622845c4b622d4b20cfe51ab45189f3fa764aaf)
(k 8 12 0x9fa6ca3202214bd8783daee7ea70f5214a232451a14f5a682996ca90d62daec3d4d6a39d93911a3a90b095ea7c214831227b278831026b4f8839060fa34a8cbf3b0d21f464ab68b4d20e2faf516af0a943820e5b715392116e43cfcbe28c25b719fa9c45896dc67e873788322c32516a35f84859263064cb515518a54e496b26428b57c2c29a5ec8e2a09baea7b5f2f42bcf2548af64d36422a4a12bd4d9883f906245473dabe4aff1214fc2be132315e5dcc68a10952dc4bb06ba0ae2c90fe1feae48d47399680d28d5dd2450a0657ce64a1772d0b748d460d29b5dd247f94a9184b41aa4164fe14abf51976246a59eca557ce49695e27caf9d87aa7c96a9651abcd629c5395e835db269b17))
(br 80
(k 7 10 0xf90c1468de5296f2911646857a753d549214a53d5b84cc849889990c5617470bf5193a3fc45d7e9ba191727af908b57c8e4e234418d6af17ea35b8893e4f51232d306173905f4d9464b5254544fca5521ac7c9079688b8ac2c4386141adc90922a957ab429e5215e7b4ec5c67aff22a9eca5524ec4f4f5484f6ff10ef90ad43ca56f0f)
(br 161
(k 8 15 0xa32b4a914622ca7aed522a4ad858a32b5f26f43c7f94a568879ac9fa1e7fa0d5243d46b72725d8217713267e5b2a41f2c9afa8c5695f48d29969233e57abb378c17f891af61ea70ee1fea94185ea9c7c9821ea9d52a0e72294a497ac1090bd54b173fe023d4bd2765ebe61e1069321ebd22e7b294538d651be55a7f136324649bcb645cf93f91620c9b24c48a1e7f528225170b45d0f1175b92d85b2546bf0992a5162428b85851ab43fa1e56aa4485538a83e9ae46992e220eb63fa74a217e8b17e2fe8e378912b456aa5925bd4c458ee5b8a71dd532322a2a499988ad2764aff09d9294552e9b173d8418831dc8b64cb443cc95389dd4d069d1454851780945649f44ed17849920aa6b1f4a29c65207f2d9dc2d9ad32ad529012ec5ea9c4990f129b3a2f014c9f452a0d82af)
(br 152
(k 8 14 0x9f32444a8c3baec1922c97d263b976ad176a725a5395a27cbf51c9c4982da7d7648d173fd279ca6c5387f569761163b92d9c992bf51c2c5194a5685350a8313e419368d60adc3fc9f498ff13e7f8fe935689d1ff150ab9fd062ae7f3bd34419213bcf68e13e7fd34428d255cef3d0be3786b4fcb5922161ea91168d94715a56d92a385820cc248ab56e2ec96b24a70459d48526887a153a8321e1bc653f86548ab552af)
(br 62
(k 6 10 0x1472117613e2c97c6f51ca4485295d91580923454276a53f93e5fca6da9b1015193e0d729578f914641d5f29a2c9c4e94657a7a1fcbf192af948a307f3bab457aee2b0b)
(br 53
(k 8 13 0x14d3d56e93ce48385493946c8dea19280a969b21083db51a4e86f3050748d7a07137c1d5a2dc6f0c1498c15ea7c51c893794a5b9fc9396eafa692341c0dea31fd1b4d7aca42dcda4e452c5c548a35289f60ca454a72ff469233e4579d45b8e3295683faa453a35274ec9485a520b694a7d120fe9d4a50b0fe0b68d4fa269a2be9f1bd0b838245522b56eaf09128c6127489ada7e472d24241c3fd344fb065214ec92ee5a45cff0c14fc8c485334a6020df294b5775f4d89dc549da2a9ec845b5ea3243fd1e9a48d0f9eca49d8c9af8c98b8af27e472d54843d0b234a44a69a2167a27e5aa925aa527264a1e304ff49891a2ea325245e5aa97aa356e183391462b72d57b261779)
(k 7 12 0x2b660a7caf91c244c9520da2fd653a5686d48c841bd6e4f837ab4a928cb7224fe274ad57ca44d8a34684da0f295e883c845d9164dca55b45046adcbe2a4ee4a494aec60ce536f50a72645193641926a936844aeca6a8224cf594aa51a3fd23122f90549dd264591a3fca55a15e49aa43fa6c8bc9d3b25)))))))
(br 131
(br 133
(k 8 12 0x41cbc6f2842ec919b8de1bd06a90591be5ead12645850cfd06b719225a1a663494893713136a42525226fa784991ac93049d25a910eebb9789116cc94dc2aa98964a127a0c56992608c94e94d4b5226f9fa9c3254e4b4f541916bf2363265a1de52184770c94c92f4eda4b62ab2d107312522765a1a62b490fa18d3a5e87129c6b20c7796cd5221dc0df4db1a9c9897360eaab1a0c5e8fa690a3a64ee122bd45d6e42af)
(br 141
(k 8 14 0x4fa1f31029a7caf98d342ecaca92913255e28464b153f2d149508a92de6262c9425d6e878591f4832629390f5494d3e1f42dd423ea0c41964a6a5a2452e2dd0687a155e1eb4753c3e94f49d43492be7a877236ae87cc4404ee5388329e9e3d52d57d0cde50cb75fca42de620a748c9c20d22b79689d13a9f2b456912b712e4eb164af916e29c56992244ad3269ea9378b71eaa7878b75f8f52f429982a124e7d0a6506b6c54f88b106910ad508a0c9d43489bc8557c145e94e13aa7648f511a16ca720d3b3111aa10f5ad93b29b145d9f4ad94e244489f4a6bd4f8c52ecc92528313a17a61274c54f89d6496c64a532125a3e95b4e97a915789d13a9f15e4eb243e93a5ea457e27c3191aa713aaf26e2bc57a748db6cec27532f52f61f35)
(br 157
(k 8 15 0x12f284274be2ee5ead064a6a839f8832ec913265ea922a20c9132462aee7e24484c04c92ee5e9712e17c2c942839f85f15a8722c9720e5eb70a9306464b8a920c6b17abb248630778a94c284bd919ad22274bd143271352134916531286464d4594c4a192a345095ab709bc24a2be4c926b0191a2a3e64ac52da7c4b480cd4d6928a5106a1314629f49389f62af448cf20c2b741ab68a077494e33512f56adc22c77918569de4ac517a5693a2f5010b2ada2c9cb618a9a9ac54901629dc2b4ef252a69ac5418a772d84ec950135c9d22af15e5b98a2764a14a5ba5c9322c6b404c909116d3a9f93afc988612366a4dd318a88d11a20d5ab7030abeda5b438d553a1f4a15e9370a53e8d76d46cd6530f)
(k 8 13 0x43c94afc2dc9787856d4d5f2325291c0c2dca990a4a2865496e122bd62abe4606096d3e5fccc3254e16cbd11a4d57ac11ea24aa45097a914f8c52a490a74911524b64e990e22029162af55f2335d6c2f8a92dc80a5e5e2f45b25e6b1ea50a42834f846c94f52f61e2dc9d5f897c045495ab716f0f1094698a5b95a0d72f56d521ad7a9f0f5406424054d4852d488ad2f61e1f4bd06b5b98aada282b56e5495962d341c4d6404a2ab435a458abdadabe4615e5fa4492848a42af919f21bc93abe52ad242928af91a530181a2c948b731425d8b2597856adca718a4695a549dc5397b0f0be498e6a189925ea2a44d64184bb14629ae0650cb72a435b15162a43e95a5ea44eeaf046a9c469de621232d274bd1493b9ea5ea34d60ee8d3e8a0a9a2268af502da34d63b94d38cb4bd62a7e46bb))))
(br 95
(k 8 11 0x10f36a8c50c9a2eabc4ed03369031229cc5e5aa510f27d465786d28caf528968a39d8a3819b522c50912e90505d48c5e5aa10932be128b827e4e51c2451c5e7624c3898aaf2528ba86362aa5098a9181a744c8f62168db254a21e1926d4ccc410ac98b83f90ac985a954643d1709f1d4c98bcec949930309b368a51fc9b314fa26d7b1b4b84d4a54c5ff1b43c26e621331b4b8a1c2441a654b1703f8ce518998d97e624c5094e52952c2d3af50915e8894e91b2764da754a2f49d2c86d2444ecaf8ba942462e8aaf422ef55284d62ea54567645e069d358af29445522bd0bd8d87f1e44e636818ba758b01)
(br 83
(br 122
(k 7 11 0x10925e9ac3c7f93e87a0264c5c4d8c55d9251524d8a913e97a34d613f172f58b09262628a964c16b7230a9294da5e93a0a9a69b48d2f69d22f0f989391829f17a46c3d424bc829318ba0c8289f3265f370bb989923260b5b62c6c60a469f889294c150923628bb3250f0bb0831b28cdb5d4b662324a68c943e2f310da52ca69e22e9d2473911a5788951b26b70b)
(k 8 12 0x15a9b92fa5ab65dc244a5354be965d95f0f45c988c5286c69c8af5d8af1fe2ecad57d6e2e12d98aee0a50c49a5a9b139146ad3b95e4fd6c4e95e0d30596aee1287c8c45c2b686ff4c8ad275521229d7c88bda450ca4f921f31ab88bd3c1526d2b49d988d218a6d2b49d48bfe9204fa6e62a7c5e5b1b17a15e26c7b5eb16461675e964578695eb16361768d246ad25e7fa4c5283d9c6460b31722f234eabc48d320ff8db0523b688da5c3fe36c114690a1f23ac9351031584af68701))
(k 8 13 0x43d1515e7b0ffa1a5e8b2ec5493e5787aaa462abd1621294a0aaf5dc8c18aaf4be1227c64cbe2a26a52abcf587cec9d84fceca192f62abe0243c5652354c15eb1b0989fd524b5295284e9425f294c157c2c8293b849fe4ecff27709aa92346c4fced2d9883f93f3b6289f1234fc1499bfd424bc919bc164c5569fc56976ff8183f96f3b15a529fe296767704b947179da36a112e4bcde52837ab45da5dff03a790548d1715a25d772f246848912ecad829bc5494a1270545d5a7f2721267f56bfe862166f1fcff0de294fe7fa0c84a1648d0b37aec8da122a6167f92f48d090ff0b242ff9c90b1bcff5d85dc8c2f6470946d3f377a86f1fcff27c5e9647f882c6c52c0cfe4f9f44e94a40d5a455235eb14aa98a15a52cecee4551746d7a4f52112f1781d3c2752e1163bc8cde7f88b14a770771464ebd54b173fd0e029b)))))
(br 122
(br 95
(k 8 13 0x142634a44da642643ca760eab2222961e13b1183cec4a4a352907165314e98b1b0ab2633b20f1b9a96e628c55192e4a49923683a74b71465093a2527b56d0c3cb1517210da528994e89951864b145b98b1b4b836b249d1114d652a12160a33699a4ecc66a1fead15ac9a1a65162b41d5324db343493284a744254914384cc53a18d466d056d0d327b1438494246d0b0ea4ed0d329702766b0113a56d0d3184a95031713a19aa126a5ba760e0fa9d3144e91b484ea1d63a276024fa852e2744066a4d93785a8c92a3a1fc719a851c753628d29859f41852ea107f2065a90b154b031324e90f4744d5324753540c5d3f3d8202a194a2c42d354cabc4a5169d8389ca928091d4053684a04a1a6494a3a4a47585879628754da852ebd)
(br 83
(br 94
(k 7 11 0x2044d5824b92989aa489a2e2171d44d8225f3342e0e2168111a85a649eaa42a4993f87f1bd022a4bb28d1b67919ac48d4626c9cc2d2e608ada7b2318266a6c8790f83a033527a4d6530b4c9f446d0b4b87b41d2325d52c515b205071ed3a4d4c542d463144e6b70b4b84ccd5821ec4b8f6752369f182859133dc3d52a1)
(br 84
(k 8 13 0xa13154b2222a67fcc482a863a15a64b1464cc62f5b20e474324ff98c5eb66b06d4f91145d5a1ac28dff318ea6c62a0e284c5ad94b0994f63a9a8c98bd6cd622ea4a7ead2631d4d96710529b17adcc4c55dc8c43e6a53e2e13e64cd48e99229f2131841c8576ff09918e6b0f08325e3a5d883a7a1f179889d2429f075909471d09d31c3d4221f3127a446aa87c848785dc5eb683cd58b1b2469486d315760db296494f8e84c54d9b98e1e1fd334750f23a2473d2231d87a8487b167e1929fcc4948419936121e8598836a0c97262a691b0f9ad3e2f0b04f97687889552ee528e93d9183fcb73f9474d48c7fcce2e0abdc65a9093d88b167f13)
(k 7 10 0x9d305124c9931b132a499284c2c4ca122663a4255a3146b15e51c2d935b2163f8c96095e51c4c20f354c883cd49aa25563144c90756d13358d8c92644da2441d3241d4246d13356689b284839422ae461126d274a18dcd58201c6473546b244851a3e82366d46cc47d9aa6409b3699e468990f0669b663239aa25769f)))
(br 77
(br 79
(k 8 12 0x50c8d314d4bd0c54491b48c9acc532bb17a0c591c151b247113691b14262c8efe48c91c14ff98aa481a224ce3a16531284bd91888cd43faf636c1036b151248d3248c89668891135522e6b2847f93d88a46c55485bc5c6b2064462e5ea8583130bd6084f2f552264bd132449425e8a12266acd04c90a44cd59a5eb04b62469aa64891124d5321319aa6646bb132a8a0224688cd512c117f94a223592d4d58a98aa4da246992a64307)
(k 8 13 0x56c4456c16865ba0f3f101a18ad83cbcff0ada196e16f012b65e48ca53f856d0dfe17c7f3fc28c9d52c042f9fe22292877809e4fead16e304a37f8a32b4ff1340c5c09d3fc054a13a529bc90bfd760a53c9027f242ff56844c742de3b3f15a1475f3154a7f06091d6eff89850a464a55a6f0da9095b2f83c0c98a868389e4dc831eca5888c4c5dc1d064f9f91b42d0327f4344c4bd0356c1cde20e4f09e90cbc9f9ff1d4b917222446273f15f3fe42216599f88922e535177f9ac49a464dd3d7f964298751beae3dcfe271d26222f7f918bfd0d3748c7b0f66f07536a0e7ead3faa40a92ee428ec4c48450c74bb2fcde7e27e89c748e8debb11b50e5f01608bb4852f1be0e0ea22e55642694a602a1142a94b81655213f2caa6271d152ad2264c91760c04febd))
(br 98
(k 8 11 0x2369f084c8d1b2370f9a83dc44ff0df0590aa4528af2ae461fc96abc2b4fe57a062e4b521242ff819090a391835a2c8352b2422291c24519772d8ba253e4fc5188b2055e4fc8d7a2464fe7b1115d528aea7a7f91c84529928584fd35fe27c7f91cb5531302ad3a48d768915657844c8d76c94853e12e5789aa1290a9444aed3f238182ee427909791c257a13f3303bb252e177232629ac6d134f9b42f67a989239ac3c1bd35458bb3d85d85ea2d5aaf27eb64f52389c855307)
(br 80
(k 8 11 0x11143d1b42c2be6b211313061e42e7e25c4b95e7b90aa42be425e894c0c2872357c84bd46a1628c9f5b87fa1e5792143cbf2313e4f52d81a7e8924a27487946758eb055313041929569855e202af9a85786366cd53e2bc3365213aaf80cd494ade062427527c9f8ea4f93f44e1e8d07b9081571b57c850622c4163655c8420e7655cd61e9d0f62527b90817eab2981ab55243d01153110754f5532105f548de4b8a94fca49b8be2b6611ad294f92980cd57b07)
(k 8 12 0x1163fc8e861ecff9890b9faa45d83b97b293e8d64742bd032d4a4bd8589f20c3262e6b5b8a4a528908b1fe4622f114a5125f0de3b90645d124867f5506f94ace29641c5d1256c8b97a7f919ad524a44cc8c2bc1acf27f918af4194b445214250317094abc773d8830fe8907fa0cff238b90b444b705f458f67f9faa41be529f83ba644a5521e5467f91af687130f62655e5b93e2bc4a4b2b78189492f133210bf2946a16af5e89322c88a435513f54d26243534fcf61bd17434c427cda22c7b2ee42770af424459bd3fa192f98a0c08bad9be424bc57c8c6f819ad5307))))))
(br 128
(br 94
(k 8 16 0x939aca10fe4269a2128d1327f8ad0ca19769b2124f94357c1c849fe918be8a85192ea113e4252e914d848d5f3526b0983b14226bb3ea3a28c97a46bb474b21234da8c9d22a839491375991aec50d76973494344c48e86bb8490720e8ac4ca8c8c2ee464548da5e9e83a267d2476727a83894a6a90c8d1541d5e11a3ec544dc8d464b8879214265f235dd0d320d291897d24234df294d60e9d28c975084756750e6a26cfe5926aa19434d4ca991368b88ba1f439a9f44f4a393883cce6aa160a9c25cd2253074884da0483a4e4da44b226b174549a834d564f073589b08ba6e371505ad53459272993a6b075088120a44e2a9aa458abf)
(br 129
(k 8 11 0x24e6b14aa10992054a919233e9429b13b92a7a27a2ae4aa10de84a4e6b0fa485429b978379aca2c9cb708b5093e9b94c1c5294d918489021e54b4d14a1e52f17a794d8983264292cbc0af3cd34ab9189184857a3418d1a2acfa970d69d64cd60ec511b5b89d2852e484a15285b89acecd69d112cd0912ae6a4d4a54d9b49e89daa86f509362d44ea866a05948a74ad5ba2e0e3242744e53a59a6adc28cb72853a1229da6cd4314da4249b4ea5c49cadcd49b519421927f2448162a962e0b2b70a3408a364a6a192595b8b74d5435b0b74e8895a93526d42970a34d96b938639a93550a963abf)
(k 8 15 0x9b01dd933b4a4992ae4707094a4ca191a9c4754220e62a751d9dafc48d5e534115579fe47430af91c9cb7898a1147898b74d52791abe0e57d2f3fd3b285364eca108d838379e4c956abd8a12e83a8462c6c4e9428e9ff1312e98a2b3b5f893936518c94990724e0f26b5bc4d5ead2762d4a5274ad49afc9d99241c3255b1357b1415b132468dc1d5e4ba853f2105bd369223a90a529ca4e6b50c50d1620c6b17d03315788ed2d4228456840ce69aaf628204999887f3fe86294812458a770be25dfe294c14fa8536315431771322a4b94a1768d274ada18a1aee26af0a31129d40a854e2645ba74a514a2ae48adca34ea04316364c452c9c1ed6a1fd4735122c59d9dc4c5324895a3258a26a6b164c518b130c52cc6d02af19a31428d36ff4d5164743dd2d3513a44d3b275469b40a857f17)))
(br 131
(br 98
(br 124
(k 8 17 0x43ab4c91564ed112f51653c3c284854d9165589290a1ea6898a84a6c0d5a1dc2ae62853688522d7a9f1561573d88a0621ca7648852f44d4da22e4303192ab13d505094c4a54496d3e4c53b13134a2c4c62653aae1e9d14217b3b12146cbe4ee4b032ac51e360db259d94d3e1571103dcdc36db66b036489dd1453aae1e9726292a42495214b825e761129781c944b9565ec867e13a8725ca7879234949da47111354f646908a2aae8992c0cbd4faec409355092510b2346eae2ec9fa28a12369185f89a7c5e9314eaec4dd3d4c53ac905ea2e6ead9084ee631326b1b06b45c8e1eaf)
(br 129
(k 7 11 0x4897b211365d85bda50948c94245522442a4be1e4a938aeeb227c17d3f6164848a5cbb2bca9326421b4bd28aa3cb535848a92bc29a9157ab44254a9f2d254a12bb92c8c548b727c9babd224b5924bd76192970914495226f3564a7c1dc9a8b2919ad22af13a568ad48992bf9d855d3e8913ea90852265ac95593515e4faa57b11)
(k 8 12 0x1234ed59112918919dc24558ab91a3617c5d8be17e475b0af35977379db2448d0b44d5e48d2717737176a744d932109724a779d92d1933b8282b27736a6625c6f48cb61615b252673d0da2b4c99989748cb622055c453f3312e438775d8854453e6d13b36a4457a229dc3e6a091d65313bcb448a624b6b2a10b0d665a9ec44649762e82acd6c927cbb4e8872628b0de9156abe42a90af489355d8bb1769726a0beb0c8d3744e42af3c9412b248c54aba66488df2d27a5667e0e33f48c44ac97687923352c29e92313e5dd8555ac84d8d7370df1348c855225e91d152d0bb91cd612bd)))
(br 86
(br 129
(k 7 12 0x4457e590de6b0f94a67a444f992a84445291657e2bc9f3592d4953d508c94245f86b57993291165e8bf9d89d55c46aa7113e2855e8d048cf5255089122217e5309aa8af15e911222472544529b69bc2be4a2beab0935aa409394db47b2c9420919da4c246522a699a7729aaa2d7eb702de9292cbebe918aacbd1110250adcbe274b744523292aacbc2756f2937899284919e5291d450ad421aa53e9b)
(br 124
(k 8 15 0x29d2d0932dd0642d4f4d24242d3b968a524c49ade535515e4589f9d848a2e160a791c3d773d2529688b10691252969294b51144cde84aa44265ab724294a6eaa4cd210af2fc96a42830eea78582ac853389a467a2849da6c50a3699adc4cd3b3589150aa64b7112349c3aa129dd565a06f96a4416d3f33093a16af48c867a2bc9b0ee1ad5e50aa457942b792d6c274911428b5f8714f88b222458ee6f85899a173f27d36ab)
(k 8 13 0x2127715584c4494a4a42cee4dd0f88964859361073b42cef310de8595b3d92f27d36a1035abc1ad5f494894950844d2311226a114211a5bc4d22af1424bcb72fc94abd23492c9110ee5fd24a124e5b8aaa4616af3c8a1216bf24e85abd3244c468e3272625a91b57adc4ca6d3e49489a2291a173d15e97927aad6443d2f4986b508bb129979ad5e9120a8588a94f0b97cc5532113b1e6aa246920b28d2521333d909c448d268626448d26161644c8b24bc9790957d0e928d2521dc48966930b0992fa6d760df294548ad6c4597626d42485332450935cbc5649194d5490ab60d69197cf552bd)))
(k 8 14 0x6b1354ecd69f1474c53af904e82766b3b35a46ab031326484da153e21e9d2d42d616930c91169185abdf207988a7c1229b9dbe44e9321372948c0e4a7d0694e99a5a91146d134ee4a1a66216b3116b2507d5aa4c4c63685cb4494ab4ec45f2135559114d88b5bd540b794a6acd16e9daaa7cc981a2414326cb742e533d335222de1e1568b09b2deab298189d2d40e33b42c3ec4e7a9113a9ea6a5bc3df212f0b13b5566b0f13642c3e8ea9b898445294d8f94a5175515610c4f4d9293e5173d38a457a26a46df32d1f493af44d84dca67a4a5350e3275ead440e524a64e113259ab353ea1)))
(br 98
(br 124
(k 8 15 0x26cbd2b48795a64aac5697a8710e3d88b1fcd6142ad4d906b714264a9c81842cf59255cad8fe9ea8a55d57111253589e94a5b2fc0d1250a7c4584f903258882365b44a7c9b1fc90a2e0621e8b5097abf14217b3d17aad458ad4d888a0c378fe5ea22ad32410b319ec3d0e214a12f54e29a4c67a8508799e7aa122a9eaf53ea909b4394e4f8890daad0b690cf62209b4f5020b72544a7e065eaec64936568ad3f88926dfe2149ea84bd18c4495a5097a8b87887214a9103214ca4455613a5f2da253e08b8197a790ea56a842dcc94593e276225092729a9dc9606895fa8c24a9d29829aa44f906a1192418b2a586340c388be9f29a767a08141a757e11b4fa0c4fa1c8184e96cfe810793f82aa626f166424f531878496127951a2d5aaf)
(br 94
(k 7 10 0x9ca8f173fc54c851142454a167f86f3fe5a84829a7aa9888bf17e37cb509153113dcfc5793e4e54e243594e45793e27c519fcbe53d255a4e49c9fc9f4d9390af3d9474913e9f953110fe54c867b2304fbfeb2848ff13687c8ef23fc9f09f919febb09f2989197d5a5fd1e9315)
(br 129
(k 7 11 0x579ec3295aa50ad3f9094fa24294fe4fa6c549765b95e29484a253e5f1224240db4d5b992a3448a32454abf0af27c4f97cbf1225d9529ba6879324a9296424fc5d93e5486f5689f449362257f4d92bfc3f89b97d3e579561226495a8b13b4ea7d7e2ecab1565d9529b2fe7e2b456c94568652b440952892f8892a5365fcb54b11)
(k 8 13 0x28cab294a1192af02f9e4c95783262a2fabe162ac2cb2622ad1223c9429b15e1ed422bd9288afc28d92429424f4ad578af2848915e42b25fe27a55c8ca5226229f04493669113113f85f109529092fab55e28c569ec4eadc44c444e88951b257e0be26dfeb727264a9c9c95a7f0fe458f6bf10e538a77faec2b64652d4a0b2ad3dabd0248c50ce509051916ad88a9a1ac5197cbf96b2416cbb28e5a17ea32752502f97f5bb8cb622894fc5c21e4fc548793e64d350a1bd0f27d420f73d2b55e27c1fd5aaf9185393e852845687b9eabdfe4f622136ff42d3b12713721a68c9968ff42e7a852b2919fea10ad0ad2250f559687f21cab9ec467e0bb4da7457ab42ecad3d923518ad3243fa837f19291a8eae09b4f9925f2b6232d12351cff32521428ad57d362ea9))))
(br 80
(k 7 11 0x4a51d49c9b2dc8a91252c2c5ba7c5585f4d8ad244f61ec1ed2256a25164fc5c2228ea2eb62449f2bf1d4d96e26d4b0313685959585498aaf40c65d21e489f67a5e95a24419c91858754d9f485936bd2b54626caaaf4ad5a9494c44d844a8d0f318ad2450f45cf4559363189145c953af9)
(br 152
(k 7 11 0x4e9927d224388932be165bab45ba7c4c8af1a53a2648113ac93e8388fe770751fd16af56885936a313a409a45a87f42d46770c9a48a2add3e8544c5c1b49ea74cd44893a164da74b53e95a1fc324da3e95aa30feb53b8b52744dcec1fc891c55b2909b5a87f569d445a4e276b2ab4fe8593699498489924e6167d1168588b264813fab55ef9)
(k 8 13 0x1154919a8125259129afa4e859f54305bb3481a7652f914a7c8b724e2d45193e4fd169d5bc0cf944813a8b44c5c5a8714ebe68614a27d1222e864dc5c23a1b481aaa244fa9537031554d89d2d422d263ba4686f93ec944451622e2e8197a7c8aa445171114494b032f4f93f9172f490946f9858459f2930912da7f86f48a24f945c0d6e1127c8c94a4f938d545e894d55f30b3e8a4a2b294442d8af3d93b12944d251145c5c5193d494fe28c7fa49178887722c5364e9089122e525949be44c90b1c47f4887f51af686ad))))))))
(br 128
(br 94
(br 76
(k 7 11 0x1769b08b46c4daee430713342d1b90acc5d88baed1e1dc8b57c4c49d4e1fc458ff33608d10da4191a8f0fe276422475199a9d763048394e5996d5e6b09d0b63d52b879b51505b3eb0495976972563f8609f53646c8d4ea3027ce3312ce1e42d1b5a88aa0546166811dd5e49c34c648cc6c2866a41884c9d1b3bc2d2e0da8f26a4ce0e599c446d273b8e29320e939078592745d07999ad16bf)
(br 132
(k 6 9 0x4d42455e2458a2048ea9a91569270fec12bc40aed4e6b11525cc15384dcd58aa308159b343088f26d0b315224c42ce6a262a34dccc41e6b2b05f9a92e22c9759c2d02bf)
(br 140
(k 7 12 0x234af25c8e89ac1c97236b3ac820d5e20d7e47d5c7f43cb29d11b5996a46c59c3d3a2cd16455464ad0b14e484574dc6d2ea11461aca31468f578af2429d28d4e29cabc4d1b8a88b2ec44cbfab86f4d642af83824f1b5fa74274d62369d5fabd66216958554ba9b8dc8453936a313595a36bf4ba0429c5391e714e8b34691314d87b341951e53a8d42c1)
(k 8 14 0x19aa72fc9134453a841f4cd5397e689429709722d422fccd40acc14f1b1fd3a5d946454c52fc66acd5e28d4227caf12724cc58d95ebf4883fa9ca160850a9cbf14253853a74af68c8c3f8731a27f4e88157acc4783989b51a3d423eb067259097176a76885d92ea70a89b54e5fa8d021073586b5f98aaf48828d02a712e3d4feb314e47b144d66249d1b59922bf4e82757e8b22a91a8cc126a85890a669d4da5d421acbb4cc29ed64797649e7b051669184ba84b32fc9aa9e570f26614e629375d98c4c539662ed3652e4e166539a25dc8e6b210c1359365d8bb2bd8a44c26d3a60ccd67151662ccaa9665d9a29b4b8c520e4ba6d7e25c3fa7440a6c669468d53c6eb214660a9cbf07f4e8c13eacc26d464589d22d6623d8213a9b4ba867269))))
(br 104
(br 87
(k 8 12 0xc129cb64b97e2fcca4885fc24c90d65fa654b1d12134921649220ef13093211265d9e44f477899664bd234853549e0e6b4c9f441e561063b9f464b14b38988b286998281269620e4937c64a6c24a5a56478b745b248590f32a64d6107230d69923c479ec4ca422ee8a1ad230711e4caccf2ad10b4d60e31527466562473712195a3c90c1c87842e6a9990accf250cad92185acc232a749e4222f2387cac455274891942d274d64307358a745c9094d9c8a5a5d9c83aae454539ee967527b0f8986293949d671b12f8790748cac47a0e59c2d7e9d)
(k 7 12 0x14f1b0b38da5c529665f853c6c752650560845ccd2b0ea828bf2ceaf1b4b84795b072644dd36628895bc1576930a5958484459370546acca5998a53163629c99295821e443c53d2d13afa2e890975990f53887c2d7e994e8a70c91e58a8d08d53a641e4c61e62e4d50b4ca7576f5))
(br 89
(k 8 12 0x314a52b422e56cd304335831b12e52636878974488dd260a242974ca4c236cd3045b8cd53a74e646c9388bc6d274ed251619a6341420f0b9097f3507999a6d2ea122e5f8a745cfe29cb71174089945afc448f282a2e7f07f82b042dd3a5389d2dd16cd8d88da9c89a86b72363c9174eb349ab061e2872b0992fe6a23d07216cd18a4dc16563362e18a7926643330cd4144ecf69226e5690c6d2ef513790893117a1a6e7f4588b9ac8bb349eaae1ad328b957a6c86b622e5ee42879ec8b8984c9275fcd49389aa7b07abc861633462afc3e9054693a49d314f6ae27313414ff4908da68ad13a46966722ae99147adaaf0b9ec863611a6692428499234e645e736314553632628a6c64c58d94993c844c926b1ad4a2879a68cd1e4539ae861023e91aa77ac3e56af)
(br 79
(k 8 11 0xc551cac2b4c551d2c5294e28d5a62c6c998c58987915b19316362b4c5958628f32182a4c0d72146e0e0abc5e326b89883c9e561768dc1c55d4b8bc4c0d74d8c949488ad1069d22e8d64cad8aaf18a408c1334b21d44b9233d53505a48af46c4699a59112335834b26e2e33466c6c8b0c51ae0eaf25e425c460ccc466425fc5c999aa842ee42485358783155e5dc862626cc50c125d422ecc1538973258b0f958a145c4c91760a6cc50a72fd328bcd66618a26633210a129e324d91962cae36f5)
(k 8 13 0x16e9b192499427a8f55b8479193ba4f2b0ee5bc4c0d71937c1d5ead15a2b6922d4cd24ead578997a88392e9310225cd29d50afc07f47d2d5a143a5c4c3ca0c9591989a3c44ca4a6b4352a0e6b15abf5788c825e669d4d883cce6abf50889a67611641ae8647d2d351218c8a39aa844ad438da66224a526ac1a5a6c4eafdea29cad15aa333410745afd3a2fd2e1359996ebf2364ea9c4ba6d462fd9aa106b1ee2620c8f20e16f4d919ae121dc56a3d2105151e8da5c4d8a0a51ee97132268d92395a8d4e0f74b20f2b14e62c6d7eaf1135391b5f89b2fd2e6693119b2b0a5a5c4c90a2666c8d5e2dcad133958a5a5a3c99afc2a34d4688ca36968da9c48e9650e369b51bd50317)))))
(br 98
(br 137
(br 87
(k 8 15 0x8ba1f2321f2b17a54cbc17a8f91d5c958d12a5768aa17370bb41890a7491358938383194248926d12f435a7e2a1fc55d1b50a0c937c88327c4ad7a9323695a356624c9111a5d14e4ae9a8bc8cf65917e11c911069f1d498a56bda38a3cac41aed0b9b92b42cb3217578390f2565da473f539bc83841944b38d8d1106bd106f92ce1632464a1eb33584c5929597464c8cf68511e27cd15b8bd344a953831b4487af42dd3735a7e2a27cd109f3f92219d06a90d127e2a8598c909478cc5d4a2331726e5f89d53b44418a153aa4f611ebd28e42e6e9084716ea3a7e634d26f150ea4c69a23d7a23c3193f31ab89f18d6e11ebd9bcf5f34b)
(k 8 12 0x2fcd127c688d23c888c5d1251df22ccbd17b478d9fc2f4fe3585ea7c5ea9cb70f0fe23c2da7cae27c29536bf3387f15a649ec489929b5bc0c2068787fa59ac4de069b3385b26c838d87ca5e9f050d2d02428ff1b0ce216370f53aa41e4c9528b7448479267916e891422fd12637c895cb44890b1b5492b1921ac5b44a742a48935a572d17f1b4f9471e51512b3cbe47cc5c21552a75ea8c2255a415174e88ba75f240c818d31740823a2e8385745d074e917519e57a0ada25370309b8189b8ba0420d262246d244819e536d15b9113e4d12a65183dc5e227aaa44651a5486d1fc8d23c37a7502bd538f929492a7a96a24234893390588840b2451aa48ba0e899696c5489d46d4122f1146499cb512f5083a6d5246d2d4483aaa433a3696a260a931222367f54af53ebb))
(br 131
(br 93
(k 7 9 0xc91e53513e4ad4ea9246f925623cf2bd0af54891abda20a727cd72305f3ca5d7b2f0977c891a7ca75483ec443e92335abd9217a8f17a972561ae4692a6eaf3cc844892b448479e57a17a912348968816d129f29d5305)
(k 8 13 0x16e4f94e5fd3505095c154ea905b4f94e29d522f45ea7ca68b3829cd7f1b17a5390b46d52344a92f52217a90c64829214d4bd5fd6d3e3f4849532d22e82c444848927c1de427554bd41d5523e5634ce6e53af6562a427af58d94c4b616446572f64a5c908d1828649214f8913262e27d7a6bad8a88a6afc576e21ad7aa6c86b77b2b629c82a42979f9cc283712aaa2af448cd74d90aa21227ea7c415fb239ed8e5614e1e53548eb72141417a97ad8bd53848b44bd49afe3628491121465a2484912b552242ad7cd34689f20ef4d1c40ef2735a9e42751192fd212492127f193a82dcf5217caf616af))
(br 122
(k 8 14 0x3cc5c5b94e4c4b35fc6c46523479665fc0c2cd1245c5ecdc40a9e330f1210bd8da06bf4090544895af45fa4241a9417a42c6d06b33c881afc59c1592971215985e85ecac3f4bd35d6e42166ad137a6c3d7e818c923246466173712e52afc5e917344bd478a53bcac95a1e2b71b4ad06b33c8d1246b31fa102a787cad92af0c95fa561e4893266e256894f8971e57aa320a90905484894788d14640d2b82a253e13791a3c90a3295906975e853913050ada74f32168aec121416473741883598359473726e3b90651cad3e484a321695a0c41992b30909e4a33a9929b4b921246a5976999ec87cbc3fa4288a1e4be464cd0f9593d8dc1445e668da460ea9795a8d4ea9)
(br 140
(br 95
(k 8 12 0xbd29a29c33a0d7b1b216a6a2e16c8329d7b0f13e1f43c902b3296427e93787c0c206204795ec3e1643c9f1a24f9d443d023caf6362170321e9d10290cb4294f229d42fd10f408a13caf656971274deb61f25983ad1da34d1064b8b349af6363e483242ad0b2af54d9bc3e1626f0b0593f6934705ea3e8a7ed6c409a2a70bd53840e9a5ec8424e791a459a6bf6b6484fd12ebda39ce56af112568318fd3aa841dcfa1e51b5690f4ad3a897c92b4f814585cddf28a9e57aa3)
(br 81
(k 6 9 0x5da6c4b87725e8e8587cd1e4b2b28e8592b2b456be49f2165d8f9958859e542bd47885cacbb4dcdc4e92b5e8691264ad2e7521e95a1552a7)
(k 8 14 0x15ed10974daa426d5221683578a9216a14baf420ca7578aca74b20b64dadca716653a565ea5c20d0b46d665388324a5d95abc92a56bb408b729c95a5cada5653abd420831de8f2b24a4d8975997553212562cd2b878bd27e0640c87cac56a562746787a9d5213e4e94a548831ed4337246a7103ada162075b42e7ab31fa17a49e9b5b2074790cad5e45c4bd4ebd08f9bc0c4f95e0f95ec854f2b5d9ac5997a5b95207d0eea52f47590cac59c3c484bd85a56878b32f636834b85690b878a5a1f0b41cdc4b88115a7e8fda6b44a5be41d52e52df2bd4795b17b4742d072b1378788d2128f5690b46c42d1b5ecf506b3578d12f52b15a21e9d206ad6884852e87cdd7a8f22e13b214b9215ba6d7679)))
(k 8 13 0x25d0f2b6af08329d5ebb2425fa0a4157617e9d50ccc578af53c3cd6e4225caf828a12741235b4eabd7f1b21220b095d8ad2dca91929712e485099baed3643cc94f454c156624464a757f030e65497621e8da12bf4152e2fc9394e7324210a50a5f1b5f8b329ca182a5c4851e4ba0abba48f946c539cc4e9f24f86d3e54ebb1095f8a108541accf2975e879212928e6bf415210bf84a0a425227e84d57f511664b9f33d87829e5ea926e53b26437322e27c82c8d222fd057e853c6d0590d255e4852526c9ba124de42212af49e4a8f0ce11ef92955ebf059892d353679908b34cc59936449533d828326b72113b251133d5fa5e072b)))))
(br 104
(br 93
(br 137
(k 7 9 0x9cbf4929591a69aa2c6490c2c8397a3d54e2a56e305072ae97c545b94f3d579ac5e91522a60bf50b22a85a3307579f49b860a6eae194832360e2a41ed1a41ab56e132468832353aa75e83e9ac548fd42d224ea0c3f4ad488814ea9d5f31)
(k 8 13 0x242972dc8b92e5bc648b92ebd2325b9214150b579574cc48433c1666f52f481a5c556067aadd361ea7545cbd15e4f6062bc91af490c0e3226685c75217a9e481c151f3717a27a9d1ecf9578bd2429d2429b4b8af2f4ad2243f50b579ea5ea7448890a74ad8189d7a98482a06275ea5449d5ea3481879485059b8fd2752f3d47cac9597a2a448d2b98a35ea05130696bd0b3cf646f51233e67a0da832048d5e83f4ea9ea649d0da8d7acacd6a72169190b29a7ec8d5e455195e8ad11e5495a752645495b4ebd44d5063f6569188385abc7ea3220c7d1e66a23c38a7ca746af642263232831b0b72ccce0b07))
(br 133
(k 8 14 0x1272275724ca13d4486569bc0c22d422333781ab49ba4e879192650790a26b30ce938799ba0ebd21e4dc3f5f259c9c99a4e8cc1d1619cf54648ccde06bf1271f27ac3cd65fa9c83a26142791acf541c1ad17133a8938b33d61e6b53aa4878f2474755b91353b041de3218319232839b92b0a5418ef37256a70918a935455fb07978144f223c9d41cdc23df32b0f995a9c9394e9b9fa4dca787ace7a29c478b353cac958839f8a74c883107470d3495e861134a7274ad94e4c50675a6c1e420ea87c652b11e33c9c488598c641a761f371023b8f995a9c4891549dfa51e43075f93720c418b6a70fe20e8b16c433a9dc4dd662641ad2216d42753bd5c285313396e5383e5325099cb73bd2e26af)
(br 138
(k 8 10 0x23cb326ca714e2428b12653abd5b1927a9097e1ad2f1524ec84bf26d422fc82a5c9297a2f6425260a8b83ccc928992f5055994e545410c942d260e24c7ea32a114ebd149325fa9284fbf6329d1228c931465faaf5fc6c4994d525422853a27cb71824e97aa7878b31668da4c99a8f4914ebd3f93741c83afca4add160fe539234feb67b21e8b06b1dc3da86a754898d1d3721ea78c96f4b0931fcba0ff193f4b74fc6d5f13)
(k 8 13 0x4dc9b13790acc1aeb6609214965f07125475524d87d2cdfb1320e92892c9c17ab393c767a24b07979250fe8192593cdcad9170790a3c2f50647881cad1b4748327d664da5e152a120c9597a8f0f2b30f240d929b90a5c41d16495091ea22e0f35388599348ea1271117070b381c964e1322cacd077e91724b27092c0d4a670ea64a5d36bf13a338f53f8899eb0f17a44dea7f3591b424671ea838f5284bd959cc5451b7a9fca4942235ea424995ea5c5090f475ea2157ac1828f52848da12bd1424c57a7aa757e0d72701accef595c3c2ce0a7ac6c5096616e1e3f87cc4d271f22a5eb0f3590f46d7e9d11d99a1e11af52f6563263610f5090f5ecac7a9195ec6d7e970b33587b052543193dd2e26262919f30f21e7c8f6bf122909fa48cf9879ae5615224593050bd2152ebf8dabe7aa7))))
(br 122
(br 133
(k 8 12 0x20ca30b3131079596e6b10744e7e1fb0713a51a5e56a113395a6c08550cad4643c05f39cbca387cacd6a70879461471956cdd1e25c17656a8e33374d843d1d4e89ba84ea975fc0c25caf509824750f5487f13aaf19a9719aa71824f55244ccd44d34a22bc8988d2259aa70cd418a72259297318c920c6b44c4b90f20d034eafd32b3131838839e49d226995982853a60cbc459763049957c4c608bb56889abc9d599e43c850cdd82a347937274751351d49d9789d66a0c8e87f4188ca0d9ab312b4dd469b4b841d32af28c4e63a2650626ea13aa5c0ce4da0459942791d44ca0d2e2931b83a757e167331834b46c4dcac5d850c659b3f04e9834f4ad462bc4ca5d7e4649966cd54ebd)
(br 93
(k 7 13 0x11e5ec64b720e5baa48b8416da6728e6e2db058388bc4c82a42458c14f97b371824597b074788b2f52e0bd9ba8c305128197a2255305a8826b371fb074ca7cbd0bd1d60ea99ea6c6489accc9acf49ab35321b5352a30516e8c86d9ab3512135237196689ab36660cd468ff5f20e8dcd67a995e9334ad671fc8313d59e4683a3443d334ae7a0f645d5133a0f3311a44a7b2b8289924695a348951cc552a7)
(k 8 13 0x18283af4a911e41952972b415b032a433af66e838892a62e1e50511d2f906bd0a13c8a18292141656a94ba6c414cd44e2e2371741d3e335052b71d27c3fa0d2eb3236458ada5cb313f079a89f20ebd2cc45d074ca2dfa03aa852f394dafc274972bca39587ea6a992863643c57c4c578fd87cac648893259b1b59851cad1b087caebe48d0f46e6a995e86b28d0f2965193f2ce1f13035bf55e2263f4d6678787ec8c8943d472b1fa256a151c6d522fc9ba5689a8c4d532132731fd9a4143fb35829f13a608d61399aa849aa24c966acc25d422374743c5192e39cad4926260895a5cc150ce4d228c8db3498a6a4db044c4e29d4caf4338fe1fd663251d43c87cac8787325e56a123a87992b382864a3b5345c4ba1f2b22e45e3a11a4297c972243a912c195a85462566722e979fc919174ae624ad82a335aa666a7)))
(br 131
(br 86
(k 8 12 0xbf19aa714e1aeb64f65627af92a61629ca11f254a4e367314228511ad854c865e284932f45091e20a8924d6e484bd2dd7f331424997a5fc6e2a24224e9ab72669384cc85428897abf85a2c2468dc664222c5fc6e2a245451acb30792fe8a48af48ca5a48e7af9083aa8bf0ea839e875a483bc8c38afc8648c45afcb21167529222e327c9534d37c8616af1525556e1368cc5d1e1f2b74989b20c35a348486d4c9224648d3ca3d7a1f25ea43190795e9f30b26235aa55ebb)
(k 8 13 0x25caf20c57936495198da7cc915e99866a5c7eabe5615264cf4508909a519224c99eb3636a723617a89a0b1b4f89764c542dd164b8a1578cd22c2f6668d8d28c87d13aa1908894659a970bd13b558c86350abd06225930b15e484bd8d813ea18b89f325662857b1b8a845a8459a244f97aa713e5989f13f49444fa27cb3222a4a2d121492462e8b07334accac88ba4af5429d998992748cad45353aa1048a2d421428b8d8991f43a8c645a855ef904452e8946d0664acc5a8915782d5071b8c848a2c488ea9750af616bf))
(k 8 13 0x1254c517170b35088e40cf93388b28e2e9b142fd050a6e061118b9552ce067ca2516b70f92f61e136bd3e5463e55ea716e09950bf6425e90f2bd1b495f3150a19097a7c8a122426662bd14295a62f9518bd2cc4dca798be55f0b0bd8da06117212cc15a7515a9949856a8c45c3d4257be48794e43d4256af40fa7527cad7c856a4c50a9d7b1b8a850a5ca52245694a44d2c3a95b1b43c4b84b95f3787acc9595a26e96ab49babe960a1969d428e5aad8d8a30ea9722c4dcea9316b5366eaf1131187be4454973e4ea25cf9538af0ad51be6961dc670ea971f24ba9e3619c7c9261c53b37142971f24ba9e1ebd087a24755b92e25e9e22414689339493aa5e562bc508fa9715e59112671420cf4d3e8b32cce496a8a2d4a3a6ab43e67a53e6a1f4892944b94679112a7a3e9b0f9bc0e1719))))))))
(br 95
(br 125
(br 81
(br 139
(br 77
(br 128
(k 8 12 0xa8c746d22c3fb048ea9af70ae5b9ee9d0f23351d608c1c553a2743db049dc56964749d7b87916e3da248eb446092e1cc6f1ee629511d7b8b34c5154ea06c71f11b3de9e4c4cd49d1fb184094a6319a7ba5835a2c2ba4e9d1154e84ea069af79d826502f7132598c94ac74cd0d114a59a04c62056e9daba1413a3f965660892e9ef1d05359a744eb3502a10b33789d3247b93a60d5d4b3184ea04a5324b79dc0c26a853487b5088dcc5150f7294893545519408a713ba6bdd32bd)
(k 8 12 0x1021029d4ac7d0b22a25662f72626097a2ae9697b314c90b3dd154c502a72168a9ee13b1f09d40c2c3d50298bde2613b1f2630b262f74a83dd15abcc54f1d16e22499458b5264a17c97a13a66be447cf73fd33314a89d3e4226991ea9598bdc226f7989f30b455027513a5389d8f8a78a91512af949e162048a9bc2fadc6897a4a9edee910b1a970b408b33448a9ee98a3268a04de1e48912a929ea98a644c54e2071d2927c96355e632d4a8cd4c4790cd4749a8ab048ea629d3de4a8131aec4a9ea2258a14af52dc49dea2ee06639487c9e47ca744a898c7502c18f89aa3b4b49c98bd61611642b1442b462ac9))
(br 102
(k 8 12 0x3f9bc60aac264de25556098cd52a81264649fe9aa24c7510b3232f90a4cd4b1c64c65ba265a1fcfd0c944add821fc988c95289ca05667c98c4a86b18d12b74ec7c3e65a7a82752a0c69d2fc3c968c97ac9e6211251cea5d95b4b1830f8cc2c5b9fa0459a4f6a10d2c107f9384e9fd1f5ba16819c87b081294c72727252bf498a725289d47d030b0ea4eca4cc42169a7ece4b2b7448459ec58cff4594a1656e890da4ab06323f52f2162256f3b0288d3515052a40c9c2064e276955bc948f89542cc59301)
(br 82
(k 8 13 0xf2ad1828ab249292d688fd2b45b93e56cb63e2b44a95b2d85a244c4c64f84c4c6c922693a2a8fa7d122449f7a89f1274ed927f0894f91547d9263031cec93d259248c2da29d2323d692135b19fe639290b898fd42c7f25a4a582634aaec3e8bb27c4c5762dd3e899289913f292529ab25ea568993249c8ad4b6f2611ea98ca49695a894a87a9132565a5ba445ba7c3f93b44d3ac968bdc8596e46e923de760657b98c60c64b7818892dc859635bc7c4498249def3b0c993a329ac0e3a42c8fa07195686d2cc378c65ba042cc9f9a90289018e6b4940e4e42c31cd5199db453a40d4923e27c63819948fa06957ec041e52e25ac10ff4b576793252a2544ea169d9dc3c8d27b4891547d2d1358189f2b65b2708196d3a488525253193e9d6495b3b0ad3d8ad3fc4d12c5)
(br 72
(k 8 11 0x5ec3cf714e2fbd455c9c408f54b64e103317bc4c569a234468d6e3a1ef317a94e8091d1032d898e432449d5644d273dd6d121ed2e404224a71569d13e3d9574732693278abf49697a25417d314abdc4a57b013a92d22cf75385f0da7ea167712a7b4489517d151fe98a4a1bd42f9094a169d9a4ee894eadc27d27948b713a96a7c7e9ec3dc4d1206d2f4eab71bc20689b5947404f79da7c147969ee69a4a7244c4d4b7a4c9e527ba68b71bc3787b5bca437b244fbfe2ac5)
(k 8 14 0x1fc31a9d1f1fabb222183398fa52095609ec9f2ae8ec5040ce529a5a4f0b04fc964e2771d8592562bdc24a89254d22c6bb15a4c53a2ec9d3483e5314aa74a73ec663e514c114e7d8a8bb14b40a4e8ca74c104ccd5278e84d51259a053a698083a9928917a4c4abcd53b4ec056e1ec8513a96a2427d127d62bfc6084faccc14e99209f59a74c9948b33057612a569ec9724ec1182c97b92916e75095276327b98b0f07f4caec4ab24d209529e331f0bb29e6243cbb9ac2ca4932f70c18cb142c85e9e55a5d89aa653f293e90b132f7135316323dd330f079265ee9f0f74c90b262f74ab24bef5)))))
(br 127
(br 124
(k 8 14 0x12708993d251324e5ea9c43c87a56164d46495b152eeae4550b23e9791fabaed2e0cd4493a95494a4849ab4c992c544483a93a44d2458e72335133d4ac2e4e1a5114bc66899204d31f2562e73d97c3c2267a2930b0fa6693b1f9c8a12f61e27a956494d204c92f55b275398c09d4ac7c4b49d14996a7a894ac2e4e0f71b0c931c9cbd53a6c19a9e97aa70c65ea752a2750f2454214a34c7c8a8910d2c98fd7c66a2a85d3512b70bd3c86093a34a84529e52624c4e926c13e89f14792a743ccf43caf52a09f92a267d21289ab4848933e925534d26d13e31a7512c5)
(br 94
(k 7 11 0x9d1314ac2c84a3226c46509409326398a9c4b96626c9898e3a42d19a6c0459b146288c90998a74c54a825e32812654e2cc4da64b1a971907324eaba6d0248c26033514e858916291929b1b4260227c40c04c55991313b1f0ea48c2c508b74890b24e632dcd3019882129b40c048089f62a462b49)
(k 8 12 0x224448894ecec991015285f4e88a89d80a95124c98c45676a682754a8aced4d44b14a4a4a47d1913b27808912334d19244a94c1628bb22501119476024ed1d4b616c121625a891cd4e42c9d93cc425a898593a2ec3ac2d2e1924ec7c4ccb431932c153a6c4ec9da23252764d94b2d60b152b2b12a858494959398d3a0c6975d84cc7c18e4f3b80852a250112e956284fa544f89f5ba7427d12c50994baec2869a23e1a6ae6326d321746d314318811a56e9d9dc066a27a1b69a5299b0127c93a163356ec909dade024fa74204c6bb07d4a9012ecf227cbb4488964b1692b3)))
(br 151
(br 124
(k 7 10 0x92a748c881c958a85cec5ba6c87853cf6228f8a716e898c89da54a785b3429c8fcecfe5b9294da16275450bb27d3a648abced5b2562c2496a9a5353d4e824652b713d8798d4e24aa50ad92c258a044b349196cf426ca59c88b489934985c9c87a065393609d49cf64e13d8795aa78c84899a27244b353b3d29a2453b295b9572f463053a4cfa8b09d3ea7d8a0c9a4c9e1713)
(br 129
(k 8 11 0x2133532462889b164e9323a4264a8088da4e2618c57103014d90166adc7e884a458a3d48089162c252623a204bda6c04808c584a4462bd56e970893d4d14e89b292fd14944ade3e293273f4b79489d4b456c2484a931f113ae9fa12f2b1fa4e9495565a91bbca489a4b4d628a6b14fd063498936493b2713a34481a6ade02a513a809361ea9725280c9dfa25a55d3b093d449d264ba958a24c448cd4aa74849ea52b145288966c056ec1)
(k 8 12 0x5f49c731314ea024258a910c54069a4cd272027931a9462bd4319fa628736084e98c404c6c166831c64fd276c5528c52327e98aa55594543e160c162c248093b8c94923f017e9494953b62a953f2b087c2c95a654e4ac48937358090f21642e6b272f884b14489022458ab7202669ea2b448c0448b1612930f50bf098794993c2d2ebd13b2ae5ec9cfa43cc91131d528f54643264f0b0c54f8c54889b5dc26921827d03badd129123e8598aa52169b4a85e9ea55c3c52c644fa5224d765752d2f58b090bd2464f0b2f84e97b270bd5b86d49a5c3056e9b08cc251ba694b55d2713b358ea96022374d122fd55c22452b153e22d932714a2953e2528948889648a530602b71fa85aae2168913ec55bd7626d1)))
(br 133
(br 123
(k 6 10 0x2953152452cb4958915248e8c584cad2e226911f62abd1367a94a4c452cb452a63294a8a4cc52d267290bd524c993a7715037cc5365293b4b4bd84cacbe244c957626d1)
(br 147
(k 8 12 0x9eb04265fb314ec112a57ed2498cb418d2d4ed2a0c73b808c5192f518a7a9425f2765089d7aa549d93b52c066a2044496e1f502204895299c5b90252c04c9a4acc4c612131669ea991ea29c9598c247a98a4aa444c90948c066a1029b1d501023d1d560be8091d2622c775ba4692bd1828e992132429ad31324be139408f52fa2659113318f54c9155597a673e89aaf480a044eb2440502649bc2158a2046944add3612a6713ac9404809934923a809036723a4754d9d89d5369296cad4a2929d09aaac4c9bd3a5f0ee4582ea4c1f526ab2fc5424c9d3ba941dcd21a5261265f1ad568948b44a4896cc42465a5ecf4488a11f53a1d4c96291349b19310913363f3d2622467b2d23e9889da491f9e93119b3d5265b394a895dac48ca4325362b59a635394528b3104e9f4cd2463f3d14d9c9922728b48d2626f9)
(k 7 11 0x4d9825297a6886f14a8499a631ddf363064add6651c52922b76889b1223e96f137cd2c2dd7a06694ab39aadd2a05bacd319aa56335f29519a2cd2b52c06760934c8f222c7748af42f68ed1262a18a59dbe484a229dcacbf0f)))
(br 91
(br 124
(k 6 9 0x424cd1094c512488cd64a6c6489f529392259a24c66a249d48c4c9884ea46530f09d648892754a13d64a548f93d87889cf59289668a715f8fa8e5265250a744953aa689d9ea252327)
(br 154
(k 7 13 0x52c7409d4fa962229424513038ecec7ac6c2763a6491d4ed2213358cf74aa034f044a7def3b52889668d1092a263a6493b80acd034dc7c528a58086293a98a44cd295019dc3c9e8a54ea2a17a9dc24c9808b340c81d7c3452a92a022446564cecab448a1324691a24499280a6c62a02202b327d1268a94174f75e88aa125f4044493a954f8975355b81a465327)
(k 8 10 0x9d294cd9dc7c649ea22501528c5274f511280a964f2920248812f1b4564e7ba4652bd0be21464a2536534214894fcb54a22436a4c809318dc7d0f29a8aacef748844c54192894a8b19668989c7c112a58fc063ad104ec962642464c4c529371f43c4d844a7d4a4f54d295222144a86744a9419d122552e91b5c9e520951229394a032709b13a60c4d12304a525ed71f2262f64e29426e4a9ea26bef78e8529229720480c241ea97948971664494a8180c74224958e897296530f113b4892a9622284c129a48a244492aa58ebde7703)))
(br 85
(k 8 13 0x669ea1314ac74424cd4abe6ae7344d3b26a3f92b62c3c6289f9a866bf4c55e88494a7f07d8494ac51fa29452cd5673fc75a34723e8a89d12ac980852c05159a852a748fa245b593151224ed4b01688c129460c7d01818f5080a466abd0a09231f52891122c9a484e922a5123159ab441f5821226495b5f52c0e521269a94a9d089a4a6f295354e8cd64c7c3e922529924d4c91126895aa59dc544d53a4951544cfa324ad52b15f3270bd11d6086d2554b039388909d9292a7d3d492864ced2aa51fe6a09552c0d8af7)
(br 79
(k 8 11 0x47c398fa5287d12ea58fc644a912254fa2547d1325f7a84ab244aa027924a8092a8952bdc3e83ca4c892754a24c9d1124e9267d12664a6af50c212a809e5264e903345355249693af944a94c72707d2254a21260a5e3e3247d3d49a9928aa449689d7ca964e192448c952cd5eec50f98994d0be3e64e89ca43c9094b512224d14eced4a2022544ec064e89a4414944a55019aa95fa214255a20bd7cb46267d2265351522aa6cd64e88a4488819e271f49e521ec7d13a5752d36a444d61e939ee899da958b47)
(k 8 15 0x49cc50fa66850a45fa24e89a458abd21213a45516913264e22e2644c6484795c9e3ad119a3161225319316263345914aad0ea949fc8494ac593be418af93b92e19a4aa067cc643d53a192774aa03350978190912aa57cb161e29a8aaf448852c55922444ea9602d1060b249d808911097aa5c4b51d3c93a2b49184ad2316eea530653030c587a3213aa58a88a9234915b2584be64e454324a581c742ca02649ea12ac952cd44054a22ac9689fdef3b))))))))
(br 93
(br 127
(br 73
(k 7 12 0xb3236958717c95768a642cc4da3262be6362cc11b23c648d9c4c5a3be61e0a52b632628c6f923e9991926a62a326d968b13c89b2a71931636b3aba1c998f9232d19794d2641c68e2d6a7190eac58d9192668dcd4978718fa36f90e26287d8cb46ae97236236b39a95b55d4b25a9ac6df22373568945099a2cb4256234b1362458b1b9584a8aca558a85cac43889a68894ccd43150b8ab466707)
(br 122
(k 6 9 0x8718c31a641832d4c6a689c5c288c62c66a41c3c8fa974c84ccb51b0fa2651f5726b0f8b8ad12ac91358794999ac443c6d9aa650eb3099a656625662d1)
(k 8 13 0x6344d332326286292a6da8c5c1b6328591942c4a9b4c6f911245d2a6289912a62a1c63998abc6421d3641cc69510ec536acc3191920ec5233354f88c98b632326292b578b84bea6466ae637c93320e113579998c8ca6412b19102c5abc5d665b04ac648cd4d138b8810ab9c4c5a9a1c479174d8c543c4df226c4cd134ea1da20cf534f9570812565a9ea8b0716a978671f287102688b8c64697ca5eaf5318a2753626b074f90768cccc618c0698c9368fabc5c58cb64c8ab8d266a04c69720e41e8a5aa66254630da9b25ac51366289520299319a6ae8759c7c09b4094a4398e6620e634d53e29c5398c3898a14a4e95b5731a1c14e8b27cea46d5743c4df215796c64c525b138b84d8df57102293338398c0f28dcd4449032dab93587c5c8c9079988dd1e1e23a9527a9ac6c30cb479aba1d6711)))
(br 139
(br 137
(k 8 13 0x334a5929c411f3fa390255d4b1912252c2cfd0c928a8147aa64958a1f3394be167ec7c1f3254c8f9488a6a6d19474314f92ccde3dd372540894a6c48916c5272fd64850e4af72327e9dc7ca4a870adc967e7f52c0c52992a18a513e6d8ca52f523222d8a4a4c54655a7a87bd5c225ef4552c2453a3e55a2944aaad9b3f9292f7ec44488b34c8c52b51246447a5f0b4095b2ccc18884490e3fb15192168cb354b2d)
(br 122
(k 8 11 0x3244889564cc4254c664c1c4793a4ab04488ab18d2aa51921169d264956085323231a554b53132252ab388631b431b064a2529d688a526c8394aab14a41ca5559cc6094a7b84bbde6a264c99886d25ca59498d2b43119b190e294256a2c94d8a59688f25c8709536b244a93f92a965227c4d8b12749543c1c589251c5329721e1c44c8f29b7ba966b0313213e9d296922647f0fb1907d589329b9284da7c4f9573c98c7e89225a8d9b5321b592870c9439fd2ab3)
(br 102
(k 8 11 0xab18c529f240c7c205368c9232d09d2544492aa58c9fa4451f4d89709b4bd5c968f98f94588cbcc75310e559633dcc618d19496234304ad3c1c53a4acd50b24a47d2a80a6d02224449fc80a6d4a2243894944a02a50fe8c87f96a22ad15744992186220da87aaf3534a550eb325a14a18d1335a4856d635ad13358c87726a8b232254529c4899ad8c2cc4ea26a2871431936325844a046d21ea62948931a6e4a4644fd929b0814dcbe0303)
(k 8 12 0xf943cc7432cc7caa655d671f0b37c9578ccb43e93a34a861f49d09d319a6a61f49d598811f2a525413351abaccab9572dd4e5a9b119408a53052a255a23f5292af19131aba5e632c67b94ea613626cc65450f575989b3f452c6442d5a4c52a255a2295578cd4c294e24a96d46495abace5a4055b25c0b49c6c735929298c91b4bd254d602a52524652a287291354b87f59d464a1fb2f4d602871194a84a4c7431824a54b539282ce6b6325f5380a6e071d))))
(br 133
(k 7 12 0x879eea1911978cd8398c5299a4fd07439073dd3693222968b529488a5b09087a329588a3ecd31883cb483a6c4b52a56c2425e87388874ab35261dca2c451f89be48e84cd0e9d2aca389d438b57ba4e124bd3f07748a3f4712949a5af7898c126707149989824a60e9d7ab44889ea4387725c1945acfcce2d4fd2552b47a1e3e21c4fca4ccd264b51f4aa6c3189543b348fa5243821e6729a4bd60eb3)
(br 151
(k 8 13 0x8e91f26e635318aab10e295078f8cd42622630630e27eddd9a192628e277528274e262c260e4c4a541c2b6628391b4254a713150e2366d213074da4c0c71114a31cd63a47429e3b119993526b1d0639a98b0926d2689a7c8f89b49810e6326e7a4f55b11157a790e4c52719669114b44b52a5693526e4a62a4e120e31111153a6c4454e24d3dabc642ac87888aba1d26c589be4136938e821cc7330c54890e4da4e1224c4f8fd559dc449f22893e8789b444d8b4a5ca543843a6aa89c42950e2552e9b928a784497d4f7ea94294b4a5dfa87092a950e112fd4ba6e02101bb892a037753d567741c46d114a8594e2a51518ea250792889544fd80a1d9a13ac52864fa5c6284f98b252f849c9537070a8a56921949116a489c4544654aa6e4a23b3580a1e12244498ca9b3f4a99266281de92a5126c17ed5e2703)
(k 8 14 0x388a562c24389fb1d21e8398a2f82561e3fa3262d54848c57ac1d0e252c589acc1c53a0e29d0714ec1dea899578eb4483862ca417ce2990fe62a1e124659a044ab50ec52ae94c6626f923e237357a9111839abd6664648fa5a3162309474f5598d13e6262327eca4048db4fa96b16530926b1d0274912966a71314fd94bd4689f3134991323e3de36f51eb1104cd93354643892a40d12fd338d14644ccd61e3249918def1da9a7c0fd98c7e3a2941c4c584c1e2223b3526a84a271121e99a0ef54f847686870675291d60c7c4494a62bdc92a56494f594c1e0621c7ad1c3e93a7ac1c43913ab87721e1f1d68812b3566c0c3360689c7c47e2610e5692b1f66d4df2ab)))))
(br 89
(br 75
(br 127
(k 7 11 0x24a4aa74928b74aa2436ac41e56e514b54784ea1281112409a46d092369e6af0111249925464b758823e334716e93808bd10c409123ca4d8a2024a8fa8f85c3c2de3e49a1e1252564e274e262c1cb7998b10dac5232449622258b5324e369f0f21c5012544ac2c4a91b80c64448f2c59591f8b85ac7d0b315f2ad)
(k 8 16 0x4449996a9292b1f3391f56a2456ac433aaf01202568f587b142b5ea6690115d3e4e2ad439011f2ad46e4e18b0f19b010e21c4fa66ab6769319a5687e99a5e84baba370123e47cfe5898aad43c5c8499a7aa7212a8756a02998ad24c314ce568bd80a1e4e3148f87c2c1a24ac9cf240c691b5120cd449b450889669e61e2553907e9e481286732743c1c61ecd10a43d02f51eac50d18e90b1a31d938369fb1f43d1d4391f66a24ce0bb1d2f4476661fb492f6161749d3f434af63e8ba6c274898bb36020e20970336a243697a849e47c8f944b355ab716b8f927464fd589074644d53a49c9c4cd0e344fac52320fa9d2c4939387d0da8762d1cb78484a54745e4e47d1b8c9fa5ba7445e4e8c96e7eac42fb15ea9f))
(br 102
(k 8 12 0x40c5692721c14e733b64821d3b64a541c5f2ad5b9fc0f941cfe879d8f90a5255f29d9fd6e2dd277f8593245bab62e890b78b8b715a8eaad173f8338feab2765eade1e1472b60eab049a2e4eff1fe23c9a9fe1e56ade669d12a2dd3a16e6495b2716e9d15516e4a9464e8ba251610ead325331ea3d52a9a9f28e8989ea956492d3d51727a96be55b2710e0894aa1cce12a8745cf62944651138a748ba556f0f3fc2c8189da4c3f9412256e0fe872dc21ca65ba4e77039388fa570f0fe21d1f4ecce22d3b3d97a95c9e162dc879cc292b78d88dd264e8b7f839c3ca0a761028f1ee1e21f193f4e61bc7b2dd16890f68793b818a5274a10de31d5d4110a4e5427b939fe2f01)
(br 90
(k 7 11 0x809018ba6c8090f1430185a944054a3e5428709ac3c4d4f98fc9cce43d1d0fd52c0443ab62e21c80a9421d421ed361fa8e99d4a7f2268b85885c3c9e92746e3b01116ad7fa2421ea54789b10f404fea58584088dc648f5e9cc2f64e8b7f8688bd389cc8b94a81102819f53e9d10725280c9e0649d0724eff1012aa1d161430f1422cc04424a143ab4fe93)
(br 96
(k 8 13 0x51c3168e93aad0b0b164c5c24d8a24c9f9381a31d5592727088a7556c5a396e29b2785c245b89f262c983901324f91a281c74819038e9f2b71924993e5bcec3e480d256e47437c047ca92c93fc2e4e1cc8b06f80855cc5927f8ba6c8fa1e24e2663e9d24e5bac63a092c3c3252a7fa3ac44fb162e49c93c74499364ab243fa3a5251764a2c3386722e7b2f92b0f85bd44e9366291f4ccc52768bac436a764e16eb14045ba4c80868a930b404db2724e5bccd162c49314747a74c513ab72165ba2e1eff)
(br 135
(k 8 15 0x29547047c9c3d52b079d81fcf993a3c2567707a3a4c3b8a533a0e2271b41c111399c63262a4e858d13f99e8eab1ea5282acd51e24c7aa560e41ea611ea520e730fa23262ced11529ea67a3a7c0fe6347847c2deb170474993e8b8ee45c938d81c66b4716324b4710149d5e6a55df3272829883492e8f1747bfc2f422c7f4aa033b4a66a7c87f8b8791c48f2768b97a8b7f8812242d902449dc8f18a808e2449fd4ab7)
(br 63
(k 7 14 0x15b2741c15a33ca64f470a520256a4c838ce6f93c2ca387cab51dab91b404a39f2ad0346527cdad35296be253494d450b468e6793a0eab080cd4f99391d404be2731341c7ca3b2727693c054ab70c63d5625291b558a55b8812dc44a96020aeb1204b73d55b17)
(k 8 13 0xfd4cd3b23e9998c11ebd258404adabc7d3331bfc7e93b99a7c3f63e4ee661b68eab1fe3f48ba0f534f89aa22a9c7d474cc4fbf556044ca54a4dadc57d4799893ca51d7eaaccf1b0b724dfe9f825bfc4750134adcab42c5b9ea3ea4e4e1ea859273d68eab1478da0e93085a6e4eb70ad8396e24e36ff3683fd2619d57271562b5ff070a6a5301a49014dade661eb0b41cb7059265eb177ea2c226fd338670ce6d0cefd938f58382da4c9f07a94a9f99c1e7612615b29368f52951d7e852c76672707abf6522acbd8ec7d6e11d3d49b8f9cc8089b44cf58f96c1ce3e4f8a580bf62f03)))))))
(br 73
(br 129
(br 151
(k 8 13 0x212872dd27122252ad43dea84c1c495221f49189892c7cc584be4938770ee9124e9f3890f244aeaaaa4a7dea2458a0e291475a249e02a5048ca64e8491d49c958898e95b099289b3f4554ad94c9c7cade263f444c9c7ea9602b512552456be63e15a5ba2493a9602cd0abc24f562880c75fa24b0924a87bd60e2031d282f51ea1d52a44a02cd5b8cd0fa66d048ea7a80939326827393b043d6522127aa7c939297aa1291a48c52a294c7494bd494aa22dcc5488c54f95156c24848b4865a8c7484ab5624249162c9e4a46c93a942f56e14a48d9c1a6d35793a6a4ad557ec7416f619d85bc745b9a23898a9d0daad2f6ae24b2717ac5b3c260297)
(br 157
(k 8 13 0x97294c13e415b5594c245b99a13d92ac4b4ca5011ea42522b74b86892b291578493b015284ac04809b46492e5bcccb560c748ca3a4050e13aa53e427b064e0a58cca47ab1414e52714052e1ea973056f0f2664644ec949689d2464a2754b11628424369929b608325364893d0f4e9ac32536628fe84d743a8465273898aa53d53e27cb124b0948a5c0e24ad552584ab653070ad928aeb06260b726d3e1b52256c960e5553d2b42955b2d14a2753e56c96220da5a916b70aa8bda6a456e9711ea51363d4811ea6d0da5a4b6955bb063af7)
(k 7 11 0x4a64e334917ba94404c90b2688c95053936c764e23a6d7bb0424b0964982494f50861dc9d2288c1c4392e25c878791326b1d7b8c943c9f3060f5312e609070da97488911ee87b0626304495226495b07848ad07193a5dea41e2249d1f3dccd0bba1e1e8f834bd49ea529193a5c7b8956683d4da40bdd36c18e90f49c89a1266c7df2b7)))
(br 124
(br 135
(k 7 11 0x9d0f33d13e42d6a60931ae95a4ed313153aa50a73e90b2f52a5689d3058b0908ca74970b7a1a2e164f4608a54e89d9ac662a4242f92a38a74c162bfc27662515358c8a70f24ea563e1124aadc218958fab4a79eb344c5151164fa5f3d939292528aa2d6e29a8d9825353b2913a94c56322db4d4f5790a73eb058b13)
(k 8 15 0xcd15a48a126696a8721242d1966a9c62a170723e8593547e7642d1f668ad84a5c8389b8f99a51d2f8484eb14b74be262ae9d244b509138a5c4882965b1956c544e8754bb15ff1b13e5699297909a389f2b5fe28e71488569b491a1947898c91924925aa69b58214248af48ad34344a147a7492ab56a51c143473b8a3a75a29104aadd3ac90713e899204718492244ca3a3f255a90b66ab4fe1f5093fc649fc2b4c927e127f9b41d4c93eb043fca69f4ea13a7d4f92556ad489864cc4ad85b344251394949344a1a4b3b3fcb78a93d524d107b2de931385a451629c8fad453b344a50b988a129e7a2af1f29b159287168a442f54d276925364a252a5244e29f2164f65e18d12488b0c553d1478fc64e23142968e7fc551f92ab52f27))
(br 104
(br 75
(k 7 12 0x4667e7bcec41e76292adc551b48c9cf503eab7334fc248d93b49e3224e2f6669f84cbc13a5ea7e1247c9f8c87523699a7e2aff1339393347cff13eb3c9eb612952a7ce31d17a13b3b5285ecbe1255cfd2dc1956a2453e8dcbc2456a5b93b52c9e3a314b723a5e92f55d3b271325ec6dff01)
(k 8 13 0x1070ea1b57aff0be36a0e1c4915288f2963a29495c1dfe11e9d51c80c74809018493aff5a93b0ef472762ad3b95c744fa028e933a6bfd832728e5b8c983889d1c48adc849eb078d8324bf3119246e8f1541ca11320ee714886d64a948da121645d4e8da4754ab528e7aa028eb064e7f16a4fd0e5b8b7608b77f89127c8dbd499bfe0e1fb2f46c123473fe86123473fe371505d978a68d9b44252948a570728e0fa9d849ea475425bb0417d228e84a4bf4d4f85d1b4c14ead64e8b1365296e0a660a843f90949ece41d439da953a14a4dc550913652c040594ea9a7fa3c4d6a256c1226b50e289a4616f7))
(br 94
(k 8 13 0x851c44bdfa48c9c7e87148a2c1dc71488e70f3dc87c1c41e7e4ccfd0ba9112f94a3224612739390921471264531eb07879134750903acce528ebd5ee5f0389ccf780845a7c47929389cc28f2983bddea1294fa458a6d21246d0f10b8793e8b23627d1644e1eb18c88ec4c4d9ec2328ec9d164661e475ee5f50913424127979ccb222d333110922d1b7fc5602b51098784ccc5013684cc2c53c3c2130b9fbdcf6cd23a3d652316121f487a8632334f547475132ad21e8e8f5948f5316122c44f8eaa18c97eb62843d56250a7c2c4b77a9154a54222a85c9cff13f0962a46920f68ea8484a043ea647a942750ff4cab54e4648da6427f2f93a4493aae8d957055a9c6e32ff3344293226a859950248c260297)
(k 8 13 0x13b399ef093fc3fd16879ef310879ef351c49b316127fc1ca50a741d274590b7b9291ef3b399332667343dfe29cf74d8c91e49da168ebdc3de763de524ed2924f1d649cd4ac11823f5013fc60c7c979fe9dc3ce63fca29fb3f2172745850e767126c98c2deecd13a48862a950749c475fa8ca4eb51074da3a849fe4ecff93b04e63fc7fc9c7fc1d160a560c74475829b7b8a4a026293b8ca944ed8b0929a1ed079dc9c3aa02388c646e322946362bfd2e2dc630c65b97c38871399eea512923c49cf7a4d34fa4644893b012c88d9ee5b1174d50ad43c9123d480c24ffa683150184c9cf70718ca030f159388718396e448b3c954956e123d633339d8b59c446d0f9385b20f339da9487a3693a6709109939478d88cd1e66f594a5e6a9f)))))
(br 85
(br 102
(k 7 12 0xa12b45095b3f46c429430102ca449c9b626f7083ccd1620e9d14a41e2264a9ce6192a70c99fc2c27e6f294c9809ce2e42c988c926ce62626d29627177ba54117074e83d9cd4e1ec918085251323b01489ed077baf48c91189913938bd87889c3c732267f8f8bd4451349d0f85be4839357c88499288c1e6603cd0484ced2f3f8da4aa9447916c1808569232541c091389b4959283692b1d80a9436b05ef03)
(br 96
(k 7 12 0x1b50a7307bbd4e6444c907ec4e8e8d94387bd517170fe3161243d4a1927d1424f993270ff1b43e26f91324e9270a531ccc9988fa64a3a74a526e37133f86285bc3e16f54588922e1fed623b09212f5a3a74a539b443f50f0fa879fb1f1923248b8387d3396f334e889a4a7d21e1663a64bd5620cf2b22684a2426cda851112de668b6289d0da9b1fa6888f36a96024cc16f25948712027aa6cb78e9b5ef03)
(br 129
(k 8 13 0x203173dc3de13350f7898d18eb2422d22b726a648f747d221ef173247bc46263dc99cbe133f11d099a0c04c93f949293017e9352535d879221fc404fe990f74c99cc9244da24447d018b9fc949279799da2a518a6885255548ca64e524999fa3f893c6d2256ca5ea2b4c913e569926d1fc57434d56529184c1c2961e4253d3f90915a7f14a9a9275ba4452c3e520fe16f3d48d7c5264b0916e2b4c91fc9192c4e3ef9)
(br 137
(k 7 11 0x2252a730f5369121b4fd20250a467e8b0532dcdaf706d13f45d3638a44e62129145af446d0fb587f22c399162f54d9f9b4aba37150ee50a268e21e7e9dd9222e7f122f521e7752b4442d222442dd5a7f93893ca4488ff151224e4ff1f8d845ade1ef9)
(k 8 14 0x43c41deaf7236688444bd87c247c9a25097a9124e8792743e0ef545d0c1f28bd5c8fa2e38a445e9478e83594e2efd9384fcd4bd2ae48c5dee1ef171a25eaaf47192a39159a94a295f267879353e47e9f252a6b1f26af711d5e9093d51d68d1c0f748cd4e24d880c74f57ec5e3605ea6c5ec74f58bc6c8b9172f4d1122f9b594a2159234517122475fb2ba3c9c689157c8bd978a58b8bd3468f0fa18d110745cc9296367bcc414e9b1fc80bf62e1a3152961e7bc748ba1e7b94a43cd183bd6a6731473266249d098381cd3b84cd43987342bd53e20e41d16f526c2851639a1c5254226e0241d2a19d273dd073888b5ba457a23aa10e6bd12983bd4939ea49e2a4244f8e6f583cd48eb243f8e619c917aa95a333)))))
(br 69
(br 129
(k 8 13 0x839fc9793b83ccc15b2f4b8f52233b83ac41fc8ea129797c0448a268e9ea24483a1c8ea267a98d62244325ea6362844a448708940992cd808ad19a891624056a637bc5c8b8b140491938f549c83a4eb120e8b89acee4ec522f013583d50997a5c1624e98b354b982212971367ab065f2709d10938a4ac59daa7079988f2230723a7ad4c4492f177ba7c948f58782263a80a6e5e314b12744a522899389d08987a0e1294e8c54062e9da264e9108993b36b610124f5b48894c9c48cee0e44df29d3f84e9631d0c54065f091094769a9390f29b274892f66a24536128e84e98c31c764e2759ac1122276912b61266c1e6611345d1da6a4480856d363acd0b3c767623b3b7aa5c6689194c1deeb7)
(br 137
(k 8 13 0x10b939ef49049e93472dd3a5254f3127654e8e2456e3de1646d497fc5413a8704ea1e3262d1c204c6a7979014443dd1e173f04fd1cff1294550e9d3dd421ef0b0814ea1c4ea7cff5a849d8a1fe634ed0b449ee9b5bb4453962628fd33485d34a2a9aa12165bcb5120912b56ea39930b40662534fd334a14b44944fbf68ef56085ac64fd1226487ba3b1453a8e64c04a39191232d409930b9f892842a06626496e6d06342d1e12d534d2910b542b356e89101245424c5111ea889136929b395691d222a4c9444cc5295a9edef170bd2850e4f96e49cb78a8873fcc92dc43dfe4fa85112f54e13b4396e4fa1e9d62821d22539475ecbc2b491508b75ec9e16f9)
(br 153
(k 8 14 0x109474ff0a78c90913b3b8098a8516a5893a62c4448a3a29c637fa846296241d3af512d8ea2210f494b511858b110731a8441cc685cb418e0f117fcac3d87ab153e2750e10e9d7f89f048c2e9280a1c20f159dbfd6a2628a982948b5202c1a69194551d9da5a9b5bb448394d46ca98acb15359d937070713f498c668f1d0977ba0f114f8a7404628814d6029715a274ba5ac1c2c484b15014ba0e9f978f51ee9133441d021c483c66222048cc456a40438ad4ad0ea48a025694cba8710197a0e12a5399c8ea13019a853c3c8ebdd078898e16274b515b0920212f4bc05a29b0a64a89d38a4480b356e2743390e5b94f15136858954056e29c5bac297c04c697162265094e9498589f31c1dfebd)
(br 57
(k 8 13 0x4d64e87ced5310749676a9a7c1eb0713a62c9d3e202588ea5ec6d0f13b4ea025884d1c4b14057b277f80b59393187bfd3b1513b4d5537fc047f9eab18bd6c4650f4e9170bd8cc3d6217b1917b015a889274e223a669eb177e9072127aa7d8a334f5162ff0874e98a4ac25c95438fd3dc5d63270c5438494958bac4f70fa18568ff589b42f5fe66ad44444eaf5fe7ac3c4e9c43d53a3d562fd20ec5a9d1c5e893be65e18c669ec8e99a334f6444c7438b80d32743d7a4b24e879ec2f64e2847caf61e6324e8d8f621ea13d4bd31d8dfe3e47aa7c648c98e99a465eb17091222b58d863444f52327caf61effa9a9c1222459a2b4c97ad0e2ef7)
(k 8 12 0x85a74b11ee6296a19b1756917589ec51c2b62e7fc553a2b58a474f522aff2f5624fc3892b0f85a1c274b1314475295898af53444e98af9938489ea7c97a9d878cd26264a52f534494af5eeb721e314a7979273dd0f5b88499a7acfc43c3c326127a99af78583a9922863a9b1eecd10f2b6165890f629eef58b86495b2713b0f42c284bd939173e44f5f2a12127caf61ea77f85390b66842d5a64c5deb3f12e8a90142c7ca6a45cf98897aa77f8b741cc17ac3c8ea2e16f1d16f1766bdea663)))))
(br 129
(br 91
(k 8 12 0x3392f2f1ea17b1d97a4f6f1825a9224b9079eac43049797848cbedec505a93aa525c225a23f52ac197a2f01080a754a4251d2c462863424404c71d4499d82031a26031d4b85aa94224b18ea5c4769a9d0ce404c69489d8eb064e27c1029d92b260f3316a4e89d8380cf5348a75f254c4291267608f92444aaa71d183014bc7c94a3a0895a93b2914d274b54493d49c19d1240ccd831d3191d0cd0c71d44da44750131d362e2d44e96aa51230713e45e021b43ca54818eb04444a6c5d228089292b678ea5e76f7)
(k 8 11 0x52b34b52562963a64a746496a23b2523a954bac45a89d102cd528544fdb4c75094bc045a8c99987f2d41b64a4aa5d6229449d2f2f80cec48992244c94e8c9628911831d18212a31c953ac98f860c749123a637b93516a891625e8b4c75029730455d3a1125b1fd9a4a89da1c4392cda334c12ae9d3dc3ca5cc6a580c5c1b47ac1d175888122e856284a452c951d36cedee3042964e2962e83ac492a36304a524b079dbdd6a9f))
(br 123
(k 7 10 0x1134ccd123a4962289ad425c8125218b339aa457a4cc3696a48c4da2b727631815e6689cfd1d0ae31cad7a3049fa4415e672b68c2c2f63a1bc813a8a53444e8a566a04bd8093e204bd27c589ed223353117a7a8b79899a750c51eb2529d024a9154a494a557a91a19252051116e275034d066a06024fa948087ad351d4fb042850212b0127d4a5bcc62717)
(k 8 13 0x16ed12f49f2a622a8fa44b57cc4c4bd074f84fc1c4fa9cbd7f82627aca50127ea6304f6a78b84f533958b50d12f6669d1f25ea9cc6ff0c116a6098c7b53c5c8fa6611742b054e9f939cc859276887a9ec5290264864cc4f54763743203138b9fc8b8c510b4a97ab1488474a9c056e23b53244750ea3693b017fb4450858a54ea1629548897c2cb71a229a12ff80af6660ea254914062e7b3983fc7fb44bd9999c58a2a8f94e85853c5ca9c2e7e1025bc5ec62f4d1999d445d2a25e4749d7fccda254c5b867425fe4651d4265f335ec04c697)))))))))
(br 133
(br 122
(br 104
(k 7 10 0x52a74c19c8b71b47b48a6c2bc9d98a52294c1236296529d418a564894a627b29454e5296c1c2365f989298394a9d48a4c3d87b25b0729d221039e9f46d4c92d41cc11073111b9898220f2936a4d3abb1324b529253174884ec5c266721ad932d08335ca54a4e58214932676275331b1052652264c9c2969b291225d8da9693a64c5e62a3)
(k 8 14 0x227090c641cc44b9834910689a862631d4d9130c62c4f64d4c929653430631ee87315da54a1864cb51d4a62650c8ea53133d92e1373350c649328398a2c52529489424c99216e91264488bec998864cd52944d4909d9aa53430d2949324a47564cc52a25a89935a1c2460d241c8ea308914e87b4a86353cc502a309d5b8bb2dc48a4d5a22c832ecc90fa50a4c45adc58851cd4811b5326514f8ebfc1f5022dc7d4a84ca8c9306131612b736a452e4d5274b45d8999bc7d265471d0b69226d15a95a1ca54a4d4368ab1566d212a393ce41064aa8e9f1d60c0c245360b74fe529115349abc16f29489354c902a33d8ad474509338e917425229b091a194e2127d2866e246929321e2663a48891a491b26f29476061233526a5bca62ea34b82ac939989fa669356ca60ebd))
(br 131
(k 8 14 0x14949ab4a12629b0933e8a49329356abc5893219c915098a143292640b54ceab294993291099498deaf56c4c24c18c6f57857d15275d22666cce5229c56a644ccc44f549999272726652450ca6ba4b4a3abd331390a542ed3a508cd24313568a12bc89ab5314c86315e8312188c4c254ad578ad48a4d4e12744d26ad1420ea829f43fab527315abe414293488c50753e89956a4d5e2bcb515e2d4fa752b45556a91898ab15594a859abd01f4711fd3b2748899304b52443fb254a0914c992a4c54a9ac65747dbbca48aa4296c4c1f6566492b326ab2715d28e95922613e84ad4c4acad3b315792d13a3ea4c1f652276624b52228e9590abd76d1)
(br 137
(br 104
(k 8 11 0xd2488c13eca44d9223e942252afa8c7b579479dcc417669244a590849ca43d94b213e98a28c42a6c32a4c4994a24d3b518489ec95922a3579f43b83fa8d5e2ec7f305269d98d349085ecac2f547473e899988525174710249932bb3244c9932119329a182bcbd48b14a389328e565d9f69b1513624d4a2944c4c5489927b5794d276319328bcc4a9a2ea518a09d4cd64528d34d98cac2651798b2546274951314983f28d023da4428c6d98a65772d)
(br 94
(k 6 8 0x4d8a1668af09190b169a7b094a12a3568914258b1516a5181367d51a84ea22a9eaaaa148848a8d5af9)
(br 124
(k 8 12 0x1292744e922668af15e4e9a4913352a24caf19288aac4cabaa33ecf41f6921f5261268f578408eea315eb0a3c49d0e2a2232123c5587f499f67a15e2129149ca457c86aaad129aa93a24361568275169b0ea56abc2ac8b2d8672b4fe2ba672b5467d15653a467aa10af45946958a114d3ea7aaf90b142bea3a8caf3e99a15e2bca350d767a28c3ead4558a49f5467709d0ea48ad4fa4255a9313245d226282b9267f56abe9b31)
(k 8 13 0x526d7290a350a771d1464794262a7e3154a54e632d14e4c83eaecf6164693244d97657a66621f4a7262995283eab4c50fa2934325aa4d547d286aaabc2455ec5a69ec0fa9312637abe862b44cd85420afa69e4c962c54489422b45352655a44a12c89d0fa8e93aa13489d648af28424e6657ab5333145c8422d8a56852ab642948a1102668a356abe6224294abca4b144c8ab2668e5bcc484a925258a28c52946772142b546af98a069a069264c94e8409ec45adca344cc498abc4d8894589ccc546a18e93f14d518891dcaf2951ead0814494aa127e14934adc81a694ac518a4a9424494a13a692556e2ec8b28d922dcbb15a3694a2b6afa6d12a340cc65b17))))
(br 81
(k 8 14 0x14e4aa4c18d0549d25030409335b18a692566210349264c98a9174144eaa29913a3918df32d1f2bd0de3d97a3e51540840a14409a4508d22749540d2440ab32d98a6c5e8fa629296089d13b2d09d9c9f5f21e4812b6911f62a12d3c902165053ebe43ec564e255495340725f3d8de499f44c8f940a743150a4a8952e93b2d98abc7caba56d3a8a9291a69a81841c5c2546b4c8c7270be4a99215d06214811029531cee5aa52064144aa9281d74fa07d4aa4c40d25034553a13b3698a91262185f29522e2bcc69d0c68ba965a28f2d4d4adc557b09)
(k 7 12 0xff2bca50d2819fe20c4e932630c5489ed5ebb05aa0cae40cde1825d9b53314b212d4c64cc37c0d1e2852d2f452c0cce08357d8d333da6c1760d34929d4d5acc5362869d13a5ead61216af9485fe29ab50e21f4714ca754a16a4ed4a2d583431f2528b560a3c908bd1f5220ea829f4524fb4d212bd5a9ed5e93)))))
(br 129
(br 127
(k 8 16 0x92b04f911252982ac863306124949ec85f29b1024f9094494a6093d7caec4d98a848992b2bd13b4d29452b1642141959c4b720a9ea6cbb8f8b5274b709d294e25ba4c9e86da68932953a9b0f92d67a4e98abb92b44929162745a9254ec451d11d5ad342767d2d4a31129d929a2a5012c67254813eac48e8813ea24206729d92b044867a53c5d9264fcec5dd7c5a93a3a9234392be53616a68c6c2d636a304ec95822256a68a6c19b55929558e866ab49ec74aaa8725a69257ca2d6e2244ebe4c10f990a5a29a8927695be64aa32429684093f3b92aed8b1319227ce2284c66296e474509a3394d8c55d8c92f427cf264ab4318e299a68a12c447542589a4c906d459064d4c64845dcf4e299b486326462a8c284d19c9329b0e22653662aed4a1464d93e0f23ea6d7725296999465d93912631933334dc7582f5)
(br 91
(br 77
(k 8 12 0x41d2544cf51ea82a22750896696a9f0f5494d14992542556910c18f92744e7b011121131f928b5509257a8a147c50a3f2780c741029d30436a44d220e62a54f2202972030704ec451d8989d80a251618b131122460e62c9492bd483c06124a51311e50913250a1224ea38c056a46d211232544d0168cec18a91938a38f84e89d4a8a311d36ad5132523a3e53aa10ead113a48451ce69ac5898973042452f29123097a8c50f29d08ea6b5b47a3e891825ce7e526b727089ada8e0317)
(br 85
(k 7 10 0x10924a2b54a244c9111aa8e6ad848489929512548ab59b0711d213074894a244a53059b0109da2e0e20d82f5112224f54e87a9b5821b444a554a1167123cad1f2528c936a559a254ad059458ad88c1c4aa944e92a29b29474da8927a92be52313)
(k 8 15 0x11f4951d334f5060c251d80850a5c8eb05ea3062619256ca4f5094ab4b250a460f3b1ea6687cc4ccd5a9a31b0894894a18aa52ba898984ba44a580868a4448b14a118aa524a8eb05ea44c3e626d111224e9dc958a44da280a9450cc95262e4a5a2f58da8c6295a4053a14d8493b8ec040adadcb529149ad95b1111b2b6ab1d1494e89356d35122f49ea4a9d27aaaab5f313125444a1aa72989844a5280a748896b94ab64e12a4491b80a741655594ab6770748856be4292914e8f94a48f2534356a24277112d6166772956c1c49d3b48893c744ce2693c5c478b33b44c059a2b49d16b4ed2256c1c2b4da34a5dea8b)))
(br 139
(br 122
(k 7 11 0x6493ead26c3253ebb0e2122c96282ed622ed33352024d9468128625546c931a5c4f9762064a2663a49d9227c4f8dabb2ac3098a287095253aa39ab048d93e27c4ed3535c044d4d6c931880cd4c96294323e12e71a198c96a42c55d8a31765192c479010f2bb5198c5da7d3625a92cecaed05211013269f3513524b413e83fa8cd64798a6d25556a5)
(k 8 13 0x4b49d40abca517628d360a596c258b1f0ad1927118d16295762aa911429f32464889b58714fab42a852a3d5aab93892be46892712c474c6a392a0412c4e9774323ca3929a2a5040d554213a811f244aec9f92c453615aa514a7cc443e94d52c846096b445121565d86f34547395282ed3a9b1567d0ad5589f2b546106449466f5da95f32512240992192a3448ab2ec9ca76a352cb58b1312233512608c526c89136c137851c9cc509651a6d0233428eab273159228c4793e5d94655a44af0ada3e4e18d469b9a91b4ec49c326b7353598c4d6124d592c514f31a3e4242b5033962aec3686b93a6a23c9562aac4ee361024b4784e88f3169a6351a6d4b01))
(br 85
(k 8 14 0xc111192aa6f914a495824f45295b257cd7c325125298212aa5306222b5454f44e89156c95f32711226c36c24cd609252b54d3354a2449b23c8924a23f5f848359b4954ca9435a6a388479b536c18ec044d86493a489b49593835c9c9b8e86b47e6a0da1b64f1d09d369258fcd582f50da4ed9a425254449293d94a235f4d8712541c495aaab29f12266ab4a4a82a2a7b0115a4ab244f68284a4af92aa2764aab466a7e4b119390912280a6c09d1b64a91404d7270f5aa8f580d4c88a121f46d2024893ea10893e99a13e45c453b5592cee6b070c124a49613078889ac7c4e982485171309d4d89d5784acfa56ced4b250a5146609f49da7429676ad92c25f2c5)
(br 79
(k 8 12 0x50823c7d92c2492a94e33b21215584cee3b011768ea36132bb8f9074748391623c7d5d9c676f5052955848fa1c5225ac1e76404f55183e95a33542244e30705e9c52266c04ada0e41ea6f545c9c46cfa22325479251f33d16b11508a523ac17a8b4a7b5746c60847ad54b1d8093d16b250b59e8a51f4a192925358991f4b58dca45092a1f4cd92c460e9b20a08b89ccc2229126ca54489b295f3252224b626030a8d3ac10a352a242953a9192c2676c5)
(k 8 13 0x84a5ca530449e12f92569a850c6c8f4d8972945db042ecad84be68725236a48972945a63ac1928a53066e15a588ad12256a847194da4849a2bba948da4ac1a1bd493a428d85191e8d8a635c9c9b08f4da4f2b8ec044496d2848f5291d142474fb6d609f21ea929a2a5252c10b2496125dd36f9a1c4c4f64a89856bd468a9434522af42492cd4e224501324ad3f86896a84aef55236274bd35c04c915584ab64e49d3d1765a901939b4bd4d868cb5350ad93c24554912ee6b257c85ea4426d2a3889ac94fabb109164fe24a84d54e2ad3262307))))))
(br 137
(br 77
(br 139
(br 152
(k 7 8 0x16a5d9a44eabc969218e99a204f94ea842948147a861b4bb2d4b688b5ba869d3492c5095e13aa10f6af4094a4b56f2708ec844295f4d3d8a6caca6c04256daafc74c609d314d2a50992bbfc4eade76a3)
(k 8 13 0x284530ae31a8c27e4a8f202688c17a91e4b51d50adc2764a2965a1224b1395b94aa3a6b14b492d1a47c92aaf0b54fa864a5a5097a87ab04bb628c511669052aed3260bd4bd2583d582950d23e98a50be47caf5461f23353ea11164a9762853f2513e29576f588d742853e47ca17c97a5a5ea4b5a22f52d6285e9ea8f1124ec7c3e4d192d0c2253a4893949582c5259394b43d8c57c9bca5048a758a2f52d50ade4e1254b53ebb18b39889548891f285463d5251771125a55666a3af921284d122290bd428caf1f451a75063e5224457725a18d111e50c944fbd44a9ea508a144d550193896c443047b2de4e88d2415f27a694a60ce4a69214ebe58a81))
(k 8 12 0x4749f23a88af4222cd4fbe48a94227c48af45ead43497a7aa2e4227d0129a4049f60dada22744fd22bd8884a53116aa1afc863a17a912525097a9f0a12f5235f7cadc1f5266285aa4c5aa84c54f8529f49922c5298a23aa15aa7e4216f1d20f115e93118d2b18298a7c8aa62b76892b295110af3e96a9c83e96b554893f5d93195a4c5ead22f43ea4e7a49490cf6223058a9f7ccec4c96a6094211d4ca77314a8956293127c8aa2c999097a2654d2f45a8fa4e8933d69a5e92c629267a9153e93a0d2c5a6da44051227e2a98cf5a22f4bb18c50c3acee4a284aacee628b07d499425ea7c9d9425ea624ecbd62cadf2ff))
(br 85
(k 8 13 0x1928b27cfa5687a9b4a54ec8456962116711f52241d42bd14a569075ec442b4f65182459a7b28c66946adaa85e99b470c17a95466ab51e224c1295422242159a5095f4729496b26631727a1f64a4448f47d5a22f254f54229451682c954c529931798be45284e95a914589d2b489122528a54c59a958b8cd08ba9a7e1b62e915e8ad15aa5049cc4a14e8a15697a911319e95acd7cadc5287d4f9165e83d892a22a3449827d182af07b5d8c951a962e2229d2f4379924f6221bc89519827d18222218e767d519254ea944a8834eabdf2c5)
(br 93
(k 7 11 0x3445694a2b4a59dbe464895528af26294ab42449556c444092aa53dc5c13a968fb5f2123ecee222949dcac53a4a7aa7c57895a054e4ac9f92be45393a3d53ed17f840a3c4e89d2450222281529bc1fe64cb4f53694a3ea7c146889f52a444a32bd2222496a5447d2d1f672813e54a4445294948a04f9569ee2ec5)
(k 8 15 0xf53ed04d1a9a227ca7cff027502a39934908952cb6561a23e94256984750fa56a24f609d3e95a50be48945c5c23a99529154597a6891b0fa8b13d4c61e56cedf222c80921534f5569ee2e7f05298298c5d2a5e8a51269122e89688950814492a7a898c748150c5c50be44c498cee522632d8bb4428522bd3d8f92f42944f4ba3697a9194b444a9f25e842ca4bd68a7e361f2890952253b313d49889dcc4f58b9f2263296884851ba1be57a9145adc0fb1114a3ececbd2ddf2276a6cac8da762248595a7c496762772595be47caf5fe14a48a7c3e9220fa9f25a951063eb454a4b0a51f53e294f937896a94c72b0a2a7d127ca2c4b434890a5b5b1a5234d30434cc69215b254b5313044587d6897b4d9c85e95b5b4c43454b2d3d612534bd1127d142ad7c9ee2ec5))))
(br 93
(k 8 14 0x20e9891f7fb4424ca34f9a28bbd47c9a204a55a589328b254f6f58bd0c7c8b4be5a20fa5a9a2934f9213e40fa9f49b45fe2bd01286f58ba6c7c93b1a2f54f9014c44f992f58b8f91467ac5c41b449f7fb144a9096890919a52cedf209d3255e5298e2e27cab3fc3fcaf294f64f9567313d9d93b3fe025150923eff68a4c80898a65094944c45aa7d4a57c0441d1557b467615798a3ea515ed10952755f4313a4a8fa4c51f52a8e2e2a67b0a58fa8dfe639a81325ac1c8ab467a9308fa044093137b4547171a24989551bfd362ac28c958482747d51c253f3b1221f5460c651c7c50d533184ac05473b52831a8d361227b12d4a90f4e98d5f1723e3e49515ed14189092db598ea61093d9094f9f31f51bfd8b2b)
(k 8 13 0x5eadc4964e4ed4a9f45c3253e5e85693f257cbfc8b9366296e16e62c954a24ab70c54fc143789f92c5e4e14a3155e4b49d13a910f72b4dc5e62d10a58b9fe938204a52f6aa2f54213a52a0663174d8488d26494b1713e5ebfd8a47426252a14a14e84acc53b2863b173441a2911a52e8aaf56f0117a6892726260ced3e1172114e4baf45294d3060ad15b8c516e62c84bd7f8c556c94d0c264c99a9293256e3258a4a4794da5c9da6a5b9014d8d1a198aa523a928c95266ac10d134a524d49b4c86f06d4aadcc564cc62ef515e52820d3a51a943eabdf24ac5799a8b27c66af49d89aced2709557cc6a6f98389b23a9523b2112257a3a4a4a141d9abd18a2f4a3939365288aaf55e66c5e0244426e67071365b8c526d3e45c84a793383af4528c560929264c998c5deaab))))))
(br 104
(br 137
(br 91
(k 8 15 0x4189f1ea81a8d121a4912bc4c5234a4f957a0d2a06924a54912d53610644aa48fa629510e47d3144ad49b3d09b24a94a54d247cff3ed26254a97a8a7126a914653a44629225aa6e9a6d1364f857a0ca70ac9a4dac54882ea444890e499b5524fc4fa7e98c5d29252349224d95f234acb448c6b8f83fcd27a9ac9fa1e4c5fe835493e45c5c67e3e52925b1748e3e690969a58a8fbd54e3e498c5d231ea4fe066f1269f1f21be2e9d8f591c7c2731f10ec5929239089398bfd368d1174d8a2c5d0e1f29b106918185f05f98bfc2fc7d260be41a4c12502484f29b1063ca5417cf20f62fb150617cde9157ab44f9460919bcbe915688722ca324490923969e52a25441c6d2c9f21bc7ca466b21e8b34a354e1094e503230deb50732526d919094a58223f297ca3536bd)
(br 133
(k 7 9 0xa3906a926c988699087dca434c869e5f25a7a898aa47ca8cd26f262ff25a98923204c92f828a4255d219fcb4f5379fea70fa4e92a4ac248c1124fb294b6ae17c96c1c3e8ee1f48aa9ac5419ed221f424e4683a5642af)
(br 98
(k 7 11 0x51902bd0955e88b7a9ec26c4c4d29137c5c3dbfc2a6ff287233787fa2e90a74359061074d7f9315362e913dabc4e936518929f2811127c9bca69f2c98b88bcec98d4c6726252e9a16c83929edfe8724a4953a9e80fd224dc8e5a14520e7d256465f2767fa2e1ed07919ac9b57890a5a1eca6a267207e8da2983237a81ee473910791c2446be57a9f)
(k 8 13 0x1f2ad29c64907305263062e27499254c105e95a7722e83489327b24e46af13a56946a194347df21122b4a37c9bc51b262e4c5257f84b51f2f68650cd26f1433e5223250f173fd4e1ac770f964a1c13b299ddf29111212729839f53e8d2627c8a34385a8933e6bf1b4f9313e4891310df25a1a062e50c47d46579bc4696a1d5262647d1828d2d6da9f9184693243c951b2466b27a8a9f44995f312365386743d7dfe9b13150e8e25b076491f19241883a3abd265353b51c3b89b4988d83dc4c14f92513e57d3496a9ac98b84b53dafa2f1f1ea3d6b6234d26f29a9e8a32465a4b5ea60a7c83893a189d08b2429928691adab4f6af9195d4f54d126469238fc942455e3493d8fc545353d29cd221d2646c539067b57cc5fea9))))
(br 127
(br 143
(k 8 14 0xa71f32b0f9469524da369309f13a5e91a97318a2d453515f25e424d5231b53d4c5e9522b4bd628bd5b852d4562a6a9125925514b74d4c24d5519e85b24c27e8a731a51a262691154f6962de729126a234a8cf4d2b50bd6296e1a51b455389927427d22bd0bd4898c4f94e8d13d48aa45691a3d4da2f48d2b68ab73584889caf68a4b22e82925369224d56a42525a2a34959225acf5372315e54856d2e4e53d91adc92aa29eaa490923a2a7ac54782f48d4b98cc12829ebe412d3d16e8d11e9992c8d3703)
(br 149
(k 8 12 0x26c9708d4193d236468f10e21d3610546c24536430b47a4c2b47ca74438f6c5a9890a3d2631431a1629a916289d549ec56885a450f4ebe5062a4c518a7b07e3da9c4ca9a82a7a9b0ad4093d4c89eaa490922c542cf649a3e46af26a628c13e4e623d2618a9f25c3e99c358692058aa729a9a862d153546862c150b9ea3e46bd2166292e3155213a549ed5e0f64e95285a0c9328a48846d9e1e27d8a8586d23553234786911a48847c8e1e8dcd4929239aa424d436d3662a942c235921b552c55391b236932da859394854547c8d36f50af54a160913dabd8a3e4c10c64952162a5c90a1d361848d2f44698b0518a16a8d84c9448e161eca962c851f03)
(k 7 11 0x37837a3d0e4bc8f46d2f0304d62e1ecc69d0c6c5919235e89ca6a24248d4e631b24a4167abc88da6c4e8daa92368d06d46ade6213a912358b237aa9c13620d8a08da6c251f258185ea7c2f58b2f2626718a4bc9889d629ed5e830f59887b62a9c0da9b4988b578c58193526c5eb160242c4858b057aa3e4737)))
(br 122
(br 133
(k 8 13 0x4d9074340c48d36b7246a716e48d4e0c95396e5190729a797c4ac2450f4353d06274b728df64d895cfc28e634f539bc60a5a25483192a39882fa742dc6f3987b324b7418b781a444a8b71bce6324b7418a5d9d3f4993f819b498a8e5211a4aa9cb386f2fa743ecbe3041fa54e66d0b74aa069117a40cbd2fa8c0df37818b760a6e468f07d4a81d4b79189998a54b623d2b4c45c4a6c0d067b2521ec831de5b0748abc95a469c84eb05239a828d23479f69512b9e93a2a49d266ba8314f4ad4691a9e630f)
(br 145
(br 77
(k 7 12 0x4168ac157a4c5e91f46d4e048c0d319bc6c60d0d5e42505405034789726456ebe4e5458faf5466f0da1bc975e857d0cfb47d2a1f66d4486d2069f9bc36a3c5162e81c7d1ab70fa468a91e6420aa18b094168a8d0b728a54b617b451f6b746d229f)
(k 8 16 0x5f5ecd48d0bec521e2fa7460887cad0721f1f3d9214993b1ce8640d1a13b3dc5c81af58a17ac55185f4ec87a749d8e6a687317d26379b423f3b368e68d54a3c37895ab66f2f88f9ec6288d849bec6a706b9d9073988488d87a6e8f2ce98a9c274a2a34e623c6b1dc478d68d9dc1c9da0e4ee1f1f1220a271254e6123091225198cbefb9a84689ec3d3b5b3055215b1093ad1523630e23b880c1cd73b08d838ee212714051e539cc4f52d488549394b61264a449c9f683a26b6212839f484af68a5f62a7c4788f489070d71f9d88920c8f112a73985d14e6d0fb47af428cba36a247d945244a3105ae9b63e95095968fb36aa4beb70de2f499274f641d261324e9ec9f09f83a4c1dd7a1f53229c834e89f0f2bd2652a639a92d2061075b2561e9d5485ea741f49d3d9415ea458a075479069111e41d1f3590741a556eaf))
(k 8 12 0x10941c83c0c3ee128d82be867da3e97818a3a3c4851ea9121a1952af83a4c849f63ee3611a54a4e0e9f11f3ec958d89520c8fbee0e23cfb11e51d5f070952f60f1f81adc6495211a23cdaa94989b0a7a9b1483952224c9629371b4f8a19070727a9dc7c3791e26e3f035bc142be864c54e3244d9bc31444b254f5307b1526f478971bd374310e1ed1e1534f43cde09d549ed5e83060c3c979a84fa2446a5d921ec41b049726cdea39583d8963796f2916e37c942248d5ba6c9f98232456e5ab74bc7e06083a6a24378952596e970871469f448a34b96f2d064a8d1a4b55220c954d88f26ca79364b5528325a955bcc5f717)))
(br 132
(br 125
(k 7 11 0x47ea69f23eb72064996a5190354e8a21e1f2f17a968519a4b70a3969264dd7a8f8ac2c478a2a922557a9f16e5ea46c626aa6a744f9f48584b53548a7d8a5baf4be2f45266a2368aa6a5a23451b157a9f398512068fa5b2911a5691f8a9d4379262068d2b56e4fd349b834c5497cd602069a4a8aa6a44812f89f4aaf53723)
(br 149
(k 8 13 0xa323d0e8d087a18a714e8727ea61bc7b27c137158094e875195d4545687346d16471f09f4689f6286f21d5a25ca721ca9a7c42d17539a52221c37d3c29c5f26e471f27d472d09b091629527b25b0b47892cbc47c2d0f0313e5491a0a997a1d0611a9f4d90b2a48d092ceed29b0b62356a519f51e93043a5f3bae849c8e8a18a1ee175d87905488629843098a919690b12e16c9162952859ec15283a9a1c4daa642cc2935690b3149dd0c9794331647252773512d3089dcd6a618a4d85f1ecc715b4a445a66b0f4eabc5384f9ac919019d86f24c27687233990e8f29d1a2d44eda48d22a87a46a324640a9e1615e4f9ac42ce68189f918f948d468f25e1cc879a84aabe46a762851a1c9f09328e2b2f1692d4a38ac2c1be8612e6f51c5c2bd2650d2f12e60a34a3378950a28d4fc8d36bd)
(br 129
(k 7 10 0x1374508f5bca53718b23143060d0d1e939788f316464bc9d89197a3d6f2510e24cc597856ca53b4bd6e16e8f16e17ac5a2abe47071455e922245454387ccb62e23c5265aa2abc5157a9b9188728a17e5a910bd4b5228f1f2919235ea6d6f1f)
(k 8 14 0x1dcb724d379d8e68f29c4fa7627c4f98e5a0df4316a8f49a6c968c522c3d9dc5bd9d5a0f69143d3aaf05ea3caf1265797a9b276147355eb166e1cc2d4a343d1f3b0de498b716e8f1166f5ea6c569254ea1e117a6ab49d2f522afa1c04276399dcbd4788f4993b1cd6e524244629f4ef3b0774ed232d11e35935628c53eaf53e2b4950639a98a9d13a2f66b0f0bd9a8630c2b73165a9112a3e8c5292b75684792ab709f2da6ec55ed155f0714627cb729e8a28ca92dcbe0a4c158b5b2d46296f45b18359ec49a3c3151e35a7cb79d853a3496aa42f4de2868f3d88aa752d2f53ec50beb74884ece52d0ad2764b0f28613ec5236b6a30ad27d1a2b4a727d8a5bd14e64e44ec9492a2a18b4950e5a9112a568bd12237ab58a5bd155e2b4bd0bd2591a5ba443b8b2aa3255151ab5096c5cbd3796ea34dc7d0b))))
(br 87
(br 162
(k 8 13 0x41d273b10f455073e9155e883a4d5b2f10264c5c43d1508331c5cfa0fb155ecd40fa5e95a938a82447949c565e8ba6c17a639783254e4b507538bb1426cc52dc92c5c5bc7d2e7c8c517a419f2106ad94ade0f0318a45d5a17a8f29d0f0fa5ecd42f412526adb49059ea6c1f2bd8aa1e8bb16562642dd2b2d12a4a5150e33d4c9f43e89a2dd2a22a6e4552938af424d361ed8a5bab63e4b5291293e97b351224fb144a86b23c35a557a525290b36956ade0f23)
(br 152
(k 7 12 0xc590c14a382a53543a0e7620e5f1528618e5f0f09714f0fa18549ec6141aa71725e16e9183a1e09137a9c9b26a1f2916496e838bc6c1543485b4852b2d82890aa425e5f2553ec512a56ade0e254629f42556ead1064a98a4bc54a566a9d87c8ca489a96d2a1bd3610fa1a5e6f09a1ed3a6353869254c118249a3c30a7b2f13a489ed0622a9d22a2565a910ad275061f4d24ac860f0b)
(k 8 14 0x4d4a92dcc520a8b8b7486068f22e48c932de0648449a46918aa6c242274c524c56ade4743478c145462893a1c8d370121e2462a0b4d0d231513a21cfb0f9a90f12315549431648a9f61612a4e98c2762a7c9828713a7b27c22f4d48cf6193698aa458a22e22b0fa1a0643c81a4448a1f352a49090348b16467b09ec54f93050681a1c858a990a4d1e22e6327c7c9825b4911f62a934dcac8aa462dd4313e5bc8e1e21e9cc8cf9282126ad0f2bda4849a47499ec55231f07db49354b4c227cee184859dc94a4a1a44c9267d8ada4b616f2945413b615b647358791b2db2918a2b56f2507d498bd12641a764735095a6b430f64396e83b48ef1511e3590662929309033bcb52307)))
(k 7 11 0x3ed272f4ed2313e23c266432f4996e1bc8f1373b9269f0934fcaca8a8a1325b96c7e47052868f88f98c9f25a6f9591f4b5f61f6774b48f04a96e5a9f28a099275466f0952da7cb796c7e47170de5ba5623cb79d8a39688f0b496b4947cad270b))))))
(br 98
(br 137
(br 139
(br 122
(k 6 10 0x5ed1417b450de5793e47d2647110c9292894f813eff2de921ad934d3681d5474d54cb4919233c93f48d5321)
(br 150
(k 7 11 0xaf244a4ab41e56e1bd469b131478ad15b314386f27c4796f4f16e438a937ab522524206926904d1a56e7908f91a22a94d9b448c814f881579fe1a454a441526f48d369e152af0d647a455a7b0a9328af27c6f20ca728e564255a2a536a514a1b4d209e379a5362a42da050e0b66b26d3e40c4f9025b09b28cab369a51e89)
(k 8 13 0x12b0fb4450248a6c892422aeaf958c1295114d88f27d127d2422aeaf958a32949f448c13e4919ac809117ca043e55f314da344d8379029b9192b26df2bd123246898888102da04bd4795f239c8bd84ab4408ab95a3e536af988bd0f65285337abc2f4af37ab47c9223c8a5548a991a6e434d06b52982244489ecc1a48c12955214e8714ea511aaf7c8524abbe441a051aaf9588f11e2dc7c5151a4fd3b1140d121bc20c7c9bd023c8529bc8754934294489469d534de0de9d5356e4eca3439a42050e2049111a894f96c7cabd362222955e8b0f22bcf640d4a21d128115ea912116d034d95e21c6f2bca752be55b25)))
(br 124
(k 7 10 0x27b11136af152bd11e88a065e8576630f27a29545a7abb2157a2c9187f9a67a24291cf62242d235797aa71492bc8195f2b4c4bda2c241bd5e2bc16d3e0f64957c8c5393e2b48d57bfcea3fc22cf6af14a4d95e234812249b2da7e76444af15f4708e418b637bfc294c23fe5616d3e45ced0e2dca511256c44458894f95b3b48d5725)
(k 8 14 0x1568f21c47c2c29e5aff10e55abc53a124d90914c9b5792d25aa4a73097a8f514f2d15f257fa7c14f235781ed5f0b2dc9f4887d28aaf10e3d443abd1613b53693414953e912c81bcab2bb0b57a2cf25244f9163ecf42963e3e852abd174f64c843795612d9fc450e12b7fa9c4ae16495fe87348478de9194d7fcb453c85ea0df0f42cff09f21d16247431ec533788b55c855ea915f969f61073b92892d7c92ced3e4b42be7725558106379ee9a16c578895ba0e77257fc0c2827da44b2848ab54848c2521838539f6456132d0f257d22558fa53c86160a953c55fe15e7915e4d9a4a909126cde2bcb71ea6f3c84d9bd534113efb2b24e68a0cb49348479bc7b54a9c578a34795211e6f136b711e4d8f541cd69f48c2646bd)))
(br 122
(br 129
(k 6 9 0x48d211ff4f136fb16e26a9c88fa4a44a4a8c5251a448a4a34ad48841d372fa457b4591c240de2a51f4308d64c7cfb9a8388a941c7c53c9ba4bee5b17)
(br 84
(k 7 10 0x4851b236a721f09055cd5f71121e0f6838dbfc53a5a4c6570b2567d92b4b53153a86262a751935484a9a861453a3fd5a143879b69b31052a1cda2bd22294ff51cb5071709f839078788f11f57a0e2e23cad2f4aea6b0f28e124f5354b5f61d45e98c9aa42ad9bc22eb660a7c459ed4f23)
(k 8 13 0x2455e87cacfb0da48a1e3189d25c9b294af41d0c9d936514c928aada455f2322e5164614b2345cab3cc848b845d093b84894ac953d4c424893262ea3958a31131b147177d8829f63ee929102368aadd2428eb68387e28cd523091160c33514e6d4691722e45d4e7dd24848358ef5b8bcd522c9084cd66e4150920a84cdcfba486d4d841e135b2fa26469f01bd37173ee46348a28d3239c89acac9c83dd6e829a89713e378f73713e4b93f54c7dd24de5fa2c8e124fc15f498ba1656d469741c17d221ac770fb3797d2e22ca1a0a6f0a3379570947c8cf2bd)))
(br 127
(k 7 13 0x8f29e569527c0f68348c9f11a9595abc14f2314f153491584af41927cc854e0a525cf931d4c325094a92d4f521549f283029d92952a662415827ca8e5620b0910982a7c8494ea9212f9122a294628a7b1223ea8e565686d5149695a9128d1e514a3194892b50611e8d28c55ca3a4a7537170a3a493628d455392d09ba4a454584af6462f51708326e461bd524f5f32526e968892544792ebda2c26071f)
(br 132
(br 125
(k 7 10 0xab21c1135328e2228d1f4452d91a7c4d50e5689f21ca396aa4a289b2464a13e55cb427d232f8884fd8c4f97c4f96e9b91c0c96843cbc95cd497a172d48881cbc246232d4d60e2450b8a826d6e26c9709b41e8a96a6a5f4fa4646bd)
(k 8 14 0x57a7c4f89128c9a8a364cecee2455f1722abd1225e8244c14dcd62f0309b8b8951dc276569f9d855cac48c5d5e26c13e9195cd6062bc8f29c4f85137a6c26e6f4d897d6657155ec8c7c864c167650c6494a9109b21cde6490126c8352a8e2e22aa312a5ed165e29c4894677202a48911cd1e53cac48a6c2bcee2dd364b50595a54488ad51aa411e7326cad1369d51be48785f519521bc8aa8a28e6e7713e5b90137a6d22bd9192d0a4c8e4a27f1709ba4c8e5a910a58b84f9644da54bd91d16071f1439d8559a42568b1f2bcbd9793b11a4ed2b451564fcb49683b93a9f9dcd49da4a4ecafa2be413e91a28579e4914066abd9189da6a2bc5e92ab71599da8e9f96a445b93e558ab16e5597b233c8ad2dc46a7c23cb727c3d97e46bd48d160707))
(k 8 14 0x1827c952772161bd238b9a44ae5e9d8812dca38b8f9405051461bd1e0d26f5bc5e471f0a91572b3e4495f214ef955c8c54d063e54691c5e3e0778793f2b24b0313627d93170c94f952247257c9110be3e53f2581c1c1ddf23249f3e92313ea326c889927ca0e2f1f9da9441482cbca98c9a2c5e5641454c54f9494318814e4c92a4f941c5e764944d9071743c3e4a9324918b8f987cc4524c94f8a75e85696c714e4c98bd16462466095230672649f31781897c8427cbd97cac28a813265614540cc4c11221a6620de408c68da2d244e91ac9a1c5c9293948464d162f0317a4dd1f3b9035688b4d84dd5c8f0952f51eab27c22d1e16469324ee7b9591715a95a2e811a41de2ec998c8e02095ced0e5b92185d0c4d4f9458f99285587b53aa453be6621e45ebe68b2324a038a364af9a2c0e0eaf)))))
(br 122
(br 77
(br 139
(br 145
(k 8 12 0x8b2a447a6429d1a23d324b14528e3e23651a9dfe5798c7d87da568f50d16109a28a3a094594db423ca3959f68fcd41a4c147947435e8fb182a31828f11f43549bc3789558982262ff1bc8f3488995f7d8bd2563e919484897a4ad0d1f8484ea4447e066d1fe8fa5512b7132549125155718217a71a2a3e561f435adc5e9624c91260a3e262455705ba44b19483e99c47a353219c8d44513458f80bd48c6ebf49055369233f03923c514c98244d15f69f)
(k 7 11 0x4ac51495304a54fbec5ba0c8fa567f8fb0df2b47a8c9f93f1124bd6cc64d53f7dc0c478a98896e21c6f27c3692ab74492509f92c4441add8212a4ed524fd5ca3112b752c4c4850e5b84458252a1cb78f9350fb9aa228717a45add1e2dc3196e97578c1135294c614a60a1c895497b5f0a94494a60c7c224bd126ae2f68a23cb717b4511254da4da2dc8925d2290cfcdf43))
(br 127
(k 8 11 0x11f0bd8ec2c29d522643e91f25498990dea92f5472b04b9f4a706353a652a2c453b043691f46e6a994f93d28c8b0da909469ea644863651a9d522f24dd1e4e63e99051a64fa5163ea75ec8c21c5b94e4cc852a245212653e4848b29c9fc9552047c84a3919835d5ec4c36a4244d1f4f5321471d1332111e8ea4313246236b6225393e95b4cc7e822645bd9c89a6e5792e4f9f49da468f095a092356e724f55248d5b4cc7e4b03)
(br 133
(k 7 12 0x3ec99294a717c9315c839f6871262babcaea127d95e2be5614e10f2d7d9b4919faa422c609f64650e6a15e5625d1d16f2310e305272b4791d48c97132514918484bca5f65f0fb1c6528ea46426268f9faf423d3223ca34ac2467e2f52e52d0c95c8e1303)
(br 145
(k 8 14 0x132a92f460a1241d034853230460923092657a0f29954abc2be861f7491646d23e7dd7c8f96355d5f7dcd6062132b0914855f5b0dac112b47a3e7dc0d5209157d9cfb1471f27e60884cae8a81a3c40d13426ce8f9f75f09128ece4063e425f73520a57521898998083eb043a91745244a384d0d7a6f13f2bd1623c37c7c1bebefb818379f61d46f84a457ab703eaf5324491a1e429d9a89081a34b223481b352a2357a2f4cd11f66a62404aa8d9aa64b60949f54a3ed2a790963ec6f60a244fdf653aa420e82a028db69059f822479bf92c4c68a8d11b019a97f12583de446c7e062074d13557e0f457da64da0bda2c1c445054257a4acfc1b55211f0928a4abed7b490fb1327dcb47dd160e5145ea3cb784cd483884cdd07478b72ca8f8f9f703488b11e453aa428a351651a28a913e96715bafde53136a66429f)
(k 7 9 0x2124260e60af4afc0c81911898be40d1e2132b132a92124caf63e871118991326a41d4b039b91340c444a709264b69f08b13e45c4e423ecc15e94347c8f8df25031ca6868fc248ebec4791684cee06b7)))))
(br 83
(br 84
(k 8 12 0x4250f22287c6c888e6fb25288c4c11f3ee6b538d93f11f57e7f1d2a72989adc9aa621bcc99584c6a73f10e39a241ce62c17d92d11192a433f89c5c06f20e43539891f4c41831f4c6a6730f634a0c17c4d1a6621bd82a39594d304bdcfe26ff10641d22879174dd2b5182b60e45cda60a0d13256a34790f0e625296a6263a9a273f7dc2c518da4d5221b47522c912f90f21eb723eb3931959bc4d51e8f92b98bfcd20ea9ea447fa342be5b7913efb26e9ac7c2f909b1848c6d0f27b217f89ac6c4693a7b57cc6b62648d0ff648ff2bd1a630c644cff348beb7095bfe6247843e6a9f97e3e7b4a8890d2a343c4d447e3b3f399b58323)
(br 133
(k 6 10 0x52b249fc4c4a54a7f992156439cca31f6639a9232943d94647b261223d352a651cc487cac39bec94c4e2e95034c251e424fa4ac3dc8c7dcd532bd)
(k 8 13 0x4a97aff1f6419462547d9066d28d9317179918fb0fba2a9257c8c3d947138b84ca2f134f8fb44c47dfe28c7b8988f9ed5f235ed7c4f87328e2e54ca3146637f90f044c7d0fa9a7d1712259d3147d3227d12ff8d887d4c10f8d98ea69f0e631947177d81ff312531f3d87355a541bc7b4caf4b19fe12a55a64c939a7c2ac80af49fb18bd2555e1131713e992f5fe8d099226ba51a3613251bfcd61fe9520eb19fe9f988ada8a9928a890ab44907949394c96364a5451a1ea2af63e27e952f48da7df66391cd491847a7e918991348e421ff3147ca33ec23e89325ff23030523a28c910e3da26831f23d3f8bc4d2a21e8fd4cfb212609351b495235921b40da637dcd513230c9224918bc4d3e48c872557ab7)))
(br 84
(k 8 12 0x3fc24b3f889134462e26646265fe7b24c469fe20d17106ff242266b681c8cf649abc889fe41cfb13f889fe83b88931f6889fe834a8fb20e9311e8fbfe06870e6369178f90f48e26838877d88b2061c5230908f899238fc5c8bbed06b72563ec85cae629f8225222fa3c95a3e20e86af91857c5c7dadc48c2ca625647c44a3e261b4917dcfee244cfb3fc20e8723117899f6b7ad92d12b4dd4347d3410f693688f8b7a19f72948cfc2f91f57c8e066f)
(k 8 14 0x2bcdf232acff0972955e47c5c2bc8f8ba543ed054753b4995621c6f23e3795ea58ba467fc0c1ac773ee46839074391e4baf4124a31e4a1a46921e49990857a44590b241cf21bcff4cc85163fc43a24994a8819469715707047d16127dc8c839f64ec4bc5d23a1a448b9fe2bc8f91a657a8d089988b247846a3d321328f7d90f12329686af2468f848a4d0ca1a0c47c4c4a53147a562e53d090faa1a0c9493706f48a2c7f8de4c9b69a1322be132b91a3e0648c4a499424bf1305f94c1cfb212247294891d4a452517233c891ce51d247294ca3d7b0b02cc4cfb45909036c4d1e1b5f6910837d8831568f89a24899092444c5f62463e8941a562e253071454fd1794a7284894a2e8936c7c1b43796509488558de6d44a3c849239c89511f489b652fb8192909794c5c89a0e44e460d7238fc241ae0e4bbed7ab7))))
(br 86
(br 125
(k 8 13 0x6d48d369325b0b11d43893216222b543e1242e26879faa4518204de89264a99899a42ca92de2644c89a469b2469893940adc94a3a244872de62a98f821d365b9b4a50de4684aa456e89122a933623171524d96e2dc9b4b89b91885c544796f234a6261233f4050704fe9b0148a5e12bd09b47956246a910991a6cde2132f23a84a2e9b11224b2f446128d2128eaa50e043cbe4a96a2447a5e253454e63f1d2468f8a6c052597c2445d1e2731f52c4d6f03)
(br 128
(k 8 12 0x2f50317a81a4c5e909498a52129381cbc578934a97b2323e5384ac8d5e206a54388b15e812f4df1714a579fe50c7915e45a66422770929b1314a40c7c4ad1f91881a18a51034d89abe2e1dc50e424bd17a2abd132464bc4a90317a2881a6c260626491a2f1323eff24629a918ac257a8d0994993b15f2315eff132939092322691a0437a46772be2e44c4f67684a4c89c5c45626ff12644d2927a991230937c8d7a4ec849329d91f8ba941229723ea1a962e23d1f919bc47852a3a992be52c265e266469381a6c0f2af458515224a86f42503131314e506afa4605b48c8d2b1f8b84aca44892a4752340a3c4762e848a2c5d1d40c7e0622e17c8f4751584a457ab7)
(br 129
(k 7 10 0x8f152af4bc2524cd155e09b10671a2abc469522d96a8f84a4cab109a382e94a8d212a99d892cedf24844d9532528a92c265e4948d26ca90f244a4a7d15554ad426ca99289126ca9aac26228728a4459a485298992f44c91a5f450b222d1f3b92888a52cd5a92d47c17c5b88a3e23d1f94d544a67e978590f68f9dc9612b7)
(k 8 12 0x9308724e1257a3489a5e919269b11e1e49957c2cb70b742d234d92f48cb71320f24cd0d3145c2d5e1571111a4dc8c0ab2ca2e22b70a3a2d5e1568b1dcafa7c2e272124625eb54985396b0b2dc4792d4967f110b547a4e268485b90949a44918f65b9270f125489231164ccbe632157aa4858999d84a5334513253c8453d26461362456f238494907d90c2c3c953110994795e3e9372914990855c862221eb716eab94d3c91c2626bd0914c94e5a8a92de4a16f255291f14e7724c97a165ba460eeb549a6c85a46539234cabe624ec43d0cb722257c2c29e7b236689316951d4992c8e124a531121ae885abd322430b21f2353cf42550e4995644448a46af5bc9626f9))))
(br 128
(k 8 14 0x1233fcb748489a7ca18a1a1cff2469b9584fa6d1d335f629a8d26cb789c5c3ed2326cb78e9351fe2fa4a9b2dd3a26d093fc8ac4d1a6683254a06364c5d9a45d2b7fa348ba4648dfe9b2463263a0c69722e4cc8dff35091a74cd34add2a3ec7fa34b726c848b78e99a4d5fe11a60898a128d3351d4a96d37231234d96f134fc7c11a6698e863da46235fe11b4344cff11a4ac8e421f489a469522625440a74cda19c44ca6c102529928d98e862564689a362eaf0875b8ca0ffac9a529388fa10e9b3fc18e133519a848d2b74a91a2dd2322e50c9b0d29cade471312e25e56456261648f9a646ff1467da263da2e7f96e4ad072c6899fe57a3447d4337a6cb791c250213543cbc28d371707da3e6f27d37231175190715e8d1029b91c248b88d26e4713031cae4648d13469232562568fd4646a34dbfd32bd)
(k 8 14 0x149424991f42de2666a7a47e628904d96f134264a0de319f52d12328d365bc7e628124a8491f4b6623991d2930905b92a3a304b526aa486d4496e629b918b789a7c91a1248e26305238e88ba231322246a5b09054d0f358fa231d44aa448d178fa5a88896c5c872dc91a7d364449684dc8e4a0c71f4b6631766854d3e55a167328d234ac54ca38fc5e3a223352461564fc8e5b2b26a888b727cab91d261205bc7c9f449371789a542932389a3a28b2330612bd)))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1.H2 :=
  fun r h108 hp hmid e1 e2 e3 h3 h15 =>
    OMA.W315FirstRed.closed_to 120 (by decide) [] [107, 105, 101] (by decide) OMA.W315FirstRed.r_bits120 OMA.W315FirstRed.b_bits120
      OMA.W315FirstRed.closed120 r h108 hp hmid
      (fun q hq => by cases hq)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · exact e1
        · exact e2
        · exact e3) h3 h15
