import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H4.R1.H3.R1.H1.R1.H1.R1.H3`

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

def rootR117 : Nat := 0x10200100000000000000000000000000
def rootB117 : Nat := 0x20000000000000000000000005ff400000000000000000000000000

lemma r_bits117 : ∀ x : Fin 218, Bit rootR117 x.val → x.val = 117 ∨ x.val ∈ ([104, 124] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits117 : ∀ x : Fin 218, Bit rootB117 x.val → (108 ≤ x.val ∧ x.val < 117) ∨ x.val = 217 ∨ x.val ∈ ([118, 106] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed117 : ClosedState 218 (rootR117, rootB117) :=
(br 126
(br 103
(br 140
(br 90
(br 100
(k 7 12 0x92ad24c20a3c1dc8f26e832c82e90e77286830878e9728f30a742be2677881a0c7732e862b4b98f8af25c4186b21e269362824904b947a042e4623fcaaa3cc244c2f9731f12e25d5acba8a34979ee1726b8f830a1c4b926f72c51e0e64bccc23dee93779274fc594934109f25cc34915e5947b9ed2751899f41f5de1ecee4dd062268fae47b92f1b3589da366b1ee89abd9621c65bdd1e91)
(br 121
(k 6 10 0x65ccc20c952e6225389389c9c49cbc053d452f3b8693310249cbc25d0f3b788bf29c9dc9ca486b9da5e371f08b2043d94629d17598f841a5c41a8c146c545a9cd254c7ba2d961968b14e47b1d2737)
(br 142
(k 7 14 0x5fc0c2fd3b531962563ef113e468834eb1c5195e596a64cd1f3dcdc7891710347c9ea644d1f9b9bc81893a7f03788af266cb9b92c22e3caca8f0794788f8bd652f9b9961378ba675918f2f77851a5e32e964abc4aeaca97973accde3e4bcab25ec74de26931133a96227f133bc77a87274e88f9e58f111578189532e963bccb9f81e56549d2c49997539b89bc7c4a9654193f2ad4f0313f53b2e86ff)
(br 93
(k 6 9 0x4bd2747d3322699a5e4ec31e774310f338fd441bd2224d1a47d032d13189840c4493938a9bbe5ef7111a1a6212651cc5de44ca35f9033fd1124d1e0ab5929b3117e912e63e9d)
(br 170
(k 7 10 0x75234930f74992a3fd0e690ff439e477a3e2365d1ee8fc468608f2d976661731f266ef49a7c97a0652d030cb3bd27338b85894343cedfe8317e7b8af29cba1039f9ee8d984789569fa668d9d6b21df2f172f74983acc44a88f32c8343cedfe91)
(k 7 10 0x519a4a18ef50e663c63e20d43143318e651c7ed65d08347d65a18308ea8f29e6711133778971aca5dce3e9311a3dc32e62793a8451265b18e4fd3b50dfe87348594d31114b41bfc4395644d0326f4b22a81b1d0651a043dd2f8aa0620c7fb2c9bc4e9644ca5a66f707d519ef372c94b4bd598fa4efead))))))
(br 98
(br 100
(k 5 9 0x10328c359064dabc4d87d4b946ad049a8c23a93289028756830afd561ee9740d5e9d)
(k 7 11 0x45c4ac0c5895eff13f4de262bc579e439956950ba9dac8ab25489a7526274952fc4a9034ea9caf20657ac5ff1d17e17e950bf8f8bf81a754e18f0358bcc25d4e44ca3558930ee28d26ab08181a9c2e84197502af4eb5c4d9824753a24d4615f371036393a57a0409ec12be6e931034e93757bfd061d43b9e440e868f8772be6eff11d2ca4d2ead))
(br 74
(br 121
(k 6 10 0x275725d97e7724c2ecd249c9c2e4ee49997370bb3b92654d9612f1b49d3388bdc2e5825d8b92ede21724ed5d1b5f92d0ef1b162275727327c5cb2d2f1f)
(br 93
(k 6 13 0x1270ff419973b1de5f87ba04ee3bc8f2ac45e8a7b9fe832fe22498f71fe35849a8d1f1765d2c5788ba0d96b11314992745c972fe227fa6c2052e5f94d2877d5585592e8124de240c468e7314edff1f)
(br 142
(k 6 9 0x4dc8d1bc9ba0c565e31f14e77849dfeab8fb0c3b873888a749cff818c328c559ff038fafc538a74791347e6e15f1f788af7fb2c6595eb1)
(k 7 13 0xa69a4cb2bc8d9e31f2c44189d28d7e5d0b94b95e47d3b1115e9309d55893a86ff41911286ff4b91f3dcff08e3fd968fc0d1522220dfe97bfab432d2e04bc7cbf519a48fa2ecb2bc5f91f4bc4478a4d3e1565c9e3173fd06156750cb47d035f974196a32bdee29e064ee3e2e62e6f14e29cbf348a7658cb57bfd2355))))
(br 86
(k 7 12 0x4ec2c4c12ed564447ba4d2e2bc9764ccc2c50664976274f71e52e60c9c23c936095e50c691e4933fc24b252f370c9a890309dbfd0655aec2a8f297156c13ad544893a3a8358a347a0cab40851a3c1eeb94b956d749850d064ba1ca1bddfe2741d52e4e925932512f418f70fa752ac939ee9ba5e8349832d6243cec41cddfe25caf146578b94ed942495e274972a9d59315)
(br 78
(br 138
(k 6 9 0x93086a0d023bd13499277f85fa44b98faeca185fae63e2e51ec9081439465c97e2ac51abc5fae592d7)
(br 146
(k 6 9 0xa71363fd06bb12e1d506af14e25d7e2367f9e6bf3dcef430c95c881aed0e24d461dc7fc0d7e8f1064995e4388324caf518772b249ecb035f849ae44babdeed7)
(k 7 10 0x14b14b8fcec2fe862d88311e41afca7818bb49c9c619565797620d63330ee498f157cdc999333a89b20ca72fc5d9035897e757983dd765f9d5ae1ae4d1de899262c49bafdfe7d18628d76658e89b20c7b97e771ee185621857e7d0af7b97e51b5c5197e58a3d9345)))
(k 6 9 0x2aca31842fd5632d62751724b44dd46cb24d820aa9f17ea36485d9e664c0ccb58d1428e2e9d8ab3a8bb244d71266bb045cb267b25))))))
(br 120
(br 143
(br 81
(br 142
(k 6 9 0x52d3b2517a650c10de49af4c224d122bca3af53a950614a93a274fa24cc944ad44eeaaa58954d44aceea315)
(k 7 12 0x12d4e57a8514eb531425abd428815a830cb430cd53d4a9042142f4c244a565a2567a45c5d9ae64ced479289ba562a690bf798954dc315e6a78594b4bc4a96a62d1e07310af4a98a5a84a91577ad53e3153526ab52fde64d4c52fdae7d022438cf592852555e5d8224a3cf4d2955f84b8de4c53a951474ac557a91))
(br 95
(k 7 11 0x8b5a8752445ec754e35d1d4e89d5588e9565da54458ee9d12ab5298ab2d464a8e8ea74c74304ab0491538954f91b26c48aaebb4e91d4e45392e3d93e134cb43cd56af303aa5c875d93125d6a1393ad64244b5274df1d538448ef2531423c677fa555703)
(br 74
(br 85
(k 6 9 0x475fe35c9a4d45a976813fcef3314e339ae2ecd7474d22ec5dc74ef4315e489763fe3b0323a6b91735d7693)
(k 7 11 0xea970751be3ac10f34e6b21bc3788e9d25e3a13a9325d3ebd028b5d260de4bbcd3630449a743d996974fae41269d236961e624cce9f11e4d6b2a594b49a748e17a40a752ebb0a1a5c938e840a9c8da5d2226a8ea9c4ea5de623c2053a975d84b9ccf309da5a4d3eb5067a3a7e35e6e19cd7378752ec6712f2f23a27a6fa3b2e06af))
(k 7 12 0xb62d4b949a745d9e649a7caf26e2bcb69b13e578b19e69f5a8499e681ae423757499033cd92b54b827caa9286392ec911aa7206af42ae67a6b1965388aa74c55586b26c4298a7129c4298b03579e42f452e4a9d5d8c513ac153853997035783d9dc3bd3a8f28699926556064f8cb48840cdde6a709724ca625cd72f52d6a87))))
(br 134
(k 6 8 0x50c182a72e64f3d1378d8a714741af4d793896d1c24d8ad70ba40885ac9af378ba8c4dc65d1e3609928c83a3af64ebf)
(br 119
(k 7 10 0x659435ea54bf16a9989ea4c29ca347686bd93c545589b2ac4f9373322a99a0c5c9565aa4e5e0d242927254a8850c5b1855a72c5a4a6e930913598a2aa593166ebd51c5c27e5a9a8cb13aa1a6ebd8e8ab4cc5e93545572525375aa4e5e3248a93e1224eaf63a649cd7e1378aaf49f14322b375ec75471b)
(k 7 10 0x95126275922bccb2fdfe11e5fb24215164eb5c4293a4eccb4a97eff8a9470c52768e51e5a65afe3615e9b1ac41926d714e2be6e174730af49c55476ba54418c12bcc59b84aaecaf11ac11229d10ac56ba8e2f25))))
(br 100
(br 137
(br 155
(br 98
(k 6 8 0x1569d1493d9265e8d742a5c4490a10a4e97d2626c83073a2a1420e8a9d5ea8c215260c6931eca36b91525c854184295d36af)
(k 7 10 0x8aa5ca31464bb2c8aabc5a95a25cb92b50a10a56a5c8aa8d7a25c8ea8aa365d0c5a8975689b428ad23ab2ad52615a4756a9765855ad41ee6a1ed6a9707ba2a155e7d0a31514b9ec919a84b877498ad4dd25518a86392f3504d93c4b9dcf61dd27159791512ead146568eeb555c7c0e6975695611542ab5464542e4c6418f651a155ed7))
(br 165
(k 7 11 0xb12ec84a8c3ea06629aea2a045a81edae9f4891528a8accc42cf484c95354bae4588975a83ca5c9b56b1c24cce518771f4c5a289717e51c96064947b09f418f649ae41ed2e49ab4a36ba743b8ad1ec9399cfa146936b851a4d8a2b4499226728c4b89d6b9ee3eab)
(br 175
(br 75
(k 7 10 0x17ac5a8a8a2bd1f2a2a2c0e2b2f28a28a838ac9c2b57a2b423e7956aadae0fa62d14a2a7a8aae5060fb4565ccc20c7b4e86b35d5a2367b2acfa544558f69d0b52ac9b1b8f856a7435c6c3589eb94287d2366b25e3db5d5e2e51b5159735)
(k 6 11 0x11b10341881a0d7626697a0d5e9d1ae48aac4e91f2443d91abb32caf9a8ad122bd8a92f2ac835a8d72364728a8342a7c32c7b91b8f9ae859a88a840abd0ad79789ec7c42b1442b5e4ea3))
(k 7 10 0x8562a8c4695a28c3e98a975a892d4d5e811ae4d4fa27f2520727a98790891f55ed712557b168a9d1ee27c9b17ea3938bd2d4ad1ac3be6a7d24ac54bc6c10a594e83ea155e2bc579063ea156a20c46cd69756b1c97a4e24f352d4fa0f29712e8aa4e9d6b8972bd8aab))))
(br 119
(br 141
(k 6 9 0x25c5586b4ba6e9318e26a42d0d2e9b855a3cc721497aaac439afc4793e0f74318a63135569cd2e2e4478973ea6eb51379aab526f7)
(k 7 12 0x4b93aad2fcb104ed5a872fe4a1729f26cbb16297137978c59ea4e3f0909713a832c6939783e91f730b142a8a2b4891567d0c639a3c7ba0d6b43938ab0f297274938fc4412eb92d4d601cceb553152ead18aab12655ad4f216a9f12ead1062d65a9d7b84d9973320d6317))
(br 143
(br 81
(k 6 9 0x2965f49447509328d28f0b547840ab5aeab0915fa2a2bf494964e494cb4bc6c13b155697e659591172f15a8122a9d4d8ad15acb0d746922bf329152451f37)
(k 7 12 0xaf27c79a6c12e13526b5206ad638494f6973cc5552e935c863ab43cc9342ae67a6b16a32c8f26c26e929b996975689340d5e52d37134711ae26c4b9dcc629d0c38a4d03559e41ae81d2d3a2b44dccc4ec0dfe2d429ab45aa4c56c0d8e25c4ccf34d99622a9d49ab4af9ba1c10342ae52e1722e666633cd1e2ec97172315159bccc62bcd363cd0365ac412546ae52e48826972630aba497252e4b033cd3abf))
(k 7 12 0x4dd06af1069f15e27572a4a6c858b92b465abe2e26c57b5e5e6b16a93857cdc56b2dfe81a1c85a3646d7a2368547862abc308736293abd0b54295e454b3a757a13abd62a0c27526212ad42a3e6e07327aa2a06ce2d51f17659271562149d57c5d036ba8c13e46d46915e885a7c8d97a65a06a3468859dc1cc83338c551af45c8aa4b98a6bc0d3abf))))
(br 95
(br 143
(br 155
(k 6 10 0x972ae3a6b89118255c74d73989ca3a6ba5cc74309d25e3a6b8ab0771cd1ab90f6b548c4c318952f49d25822a575ed5522255aea314e29d224e8a75a93f27ebd518794b49d46d2ef3)
(br 150
(k 6 10 0x24a9d2069518635e06b92b211a4ec941cc695387d65972b5a383eb2cb99ac3461861d1ce6293270cb3eb0c5268e734f8a3a5de71b)
(br 170
(k 7 12 0xb532c4f897658a334a544491a4a881a223ba56faab1220ee40ccebb0ce973052a40d1a1e67b29c399e69f5aae45e96a23434ad54e0c1a1ac68d1464bad59626a8d2d5730d13e27cc0a8c77a38b52442d522734554e223314bc6596a1dd2b354bc6c29c53ad421c714584aad4c69714e91a189161855cceab0ea4889133a9e06ff)
(k 6 10 0x58b145da548ea22b50e66194618c775d9ae2628ea55254fa746088d5f4ce3049d3b86f6baac6ba8e888bb2449d8a8d713a61d1e4a28e970c60d31151ce69f5aae42ee7a27465c0e622d672ff))))
(br 137
(k 7 10 0x1629717aa330449c32cc6228186bc944c947315ea7493aac17ad79286520665a34658f6b598ae46598a0f22aa7c9111a48a8d7a1464b9494fc6d6a35c48a6235e4e49cdebd0971cd3e28e9fcc5e65dc445d9276bc0d3b4113a5a8ab3e88a932454ba9d0973dad44563a514b59888386879a5415e7e8362a8d7a0914a8915acc44898229c975ac759737)
(br 134
(k 6 9 0x4944de5b0b1969b8a1bdc92a5b474f9254452d17b3779c6c2865d9ae50e8e9d14735d3a51af44f976418c128c83a3ad65b27)
(k 7 12 0x2f51d12b110cb8ea5e1ff150bb988952d441a5a9da1c464e26aa99354f9378e9cc4b5ee4764e5551d9ba8e36ef0b52969d858b50974a96b558d8938aaa0cf335e6f0b13e798892768f1b968b50ea4f96a28d1b1b6589d25f15041d2d274ec2c79ad624493d6eb2141489bc488c3553168f1b0918d84ed0cc59bbfd7a49d2f14b4e9749f8479af0b939bc93bfe0725))))
(br 90
(br 155
(br 137
(br 101
(k 6 11 0x25c51d4e57a444292e24e2aad3cc28c9732c7451839a454e0eb3547526c10639c831d255115f4d54e2a18c3dd8e6a56860a367323e658e9e695)
(k 7 11 0x9515aab15e5e8852f5e62155aa315a279392b51d07b2f23a56d4cc60ab8495f3923e62c762e930953d891578a4ab5562443dc741d63ead499dc498934884087334a8c7b23e8698a9356a7222e3b9ec8da4e3a1827331de6a7079ad67d0f2c5157654991d25c639573925e5598f150973d9470d57898994a8ab260c357a21a98a4c4ba2aaf5c8978d29309331cf27b8c74355e534250a83))
(br 121
(k 6 9 0x1553145e8d30b18ab3a9c46d09428c73dd0949a3ccb1467b8f78dc342b68f9f8608869a58aa7255160e6a725ca3b3a5f1f)
(br 65
(k 7 12 0xff42cb3a2a23e2e2be16954bc0e45d20469554c58ba16a312251d3b3492f2ab3b51e1228e16f7065bfe3a296ff4bcf78a8555635193c58946978bbbc85a4e51d5958840ab317519355055951d1549def0d)
(br 142
(k 7 11 0x50c950bd308d2a316549a3c44a962252a51b2c55933298ab398ab25c9523ccb3188f32d632542551e65d2c56cbd261ec47a4c1646949ab5471f02b44bada4d1e65849a3ccb197674a8cb58a5e236731e44b8f32f0e6cb093224ca692f546ef)
(k 7 11 0x11f296932ad2f0cb498399275953d1c659561568f32cc614e871de5391e46d969539877cbcf732d269107b659563dc9525eab12ecb2983b81de871f4aaaccb3187723c4351faca1c8da2a5663e95398ada1a4ce3e8723e10f1f65d2d2f2363be2a86bdd261cc398f6469646591a79167539de0738bd45968118a8a9a546ad)))))
(br 165
(br 119
(k 6 10 0x7315aa31eea3a0e4f1125e20cf793c542869732c56aacc625c479729f2ace62631112eab51c7c25c8f2acc623ce62acff4188f2ac9d51c5c1a55a4f976444c15585ea7488aad4713)
(br 137
(k 6 12 0x28c931969717640d4624e7d3147bcc5261829f23e0f7473de629312abb3b8bd305069d0f65e51f28e7bcc52612abb10398d1c92bcd2e19c8fb053eb913e4b8f349b1c8b927273172f83dc7ceeab)
(k 7 13 0x10b40c8bb2c254e6255723fc40a74734b887172955d85d8ce56a555612b730ad2e4575b4985f2445190e45eb6206879289f2b4bb1271d4ad8481926c70732ec8aa4d2ab91265c8632628ea730315a8ea4d2aff479314251d12e13526c71034b93e2929f2a28aab526b935824ccf1d2ecb908749bfd971f)))
(br 150
(k 7 12 0x7bc2c28e36a732c58885a0dee03790727ad92734a8c51e8622e21e4e833ceb6b15391765c3440c4baed2a50cbb25c50d2f030ad27c10502bb4a9dc58a9d5640c4989323c6b81cbc53ac58e3cc185962be4b9a54ea311e659092bc9f3cd4e32cfab1868b11629709f5184b9474979c9e371f23e47e2e4bcf763847c5ea60ad4bbdc4f9438ec9e36ef)
(br 137
(k 7 11 0x28c98a4a9cabc9713349caa1e7273e8bb28f0398851c9c5d9dea69d057ce53f9287998834a9c8ba4c8ba5c60a7e670d06f519475783ec9d3e57d3f51d275384f93b473cd2f1b13e4b90d097a3cc49c9e6c51f5262b46712f3492760a7c2bc793a91a22b2f34a1506c712e45503b185f2248325e775d867206889e48babe72ab)
(k 6 8 0x21503146a7236cb065c5d4620c4cd2ecb7bc34a19467ba5e4be2a3dca38b84fbdca49494fa8e36ef)))))
(br 85
(br 155
(k 7 12 0x932c449b1c4a89589abc8b8932be2a31c899624aabe728315560a4444d3244d820971f226af588a3051c7eb2899bc518ef3ca269312a58bfd8b1d0e68692a5188ecd4c54549544cee2c48121b35968952c44bd64278ac98e9697d0c305fe1624ad6686731220e6c71dd0213cc725c739ac4ca38f8489823058b130711a58aa349ab42352257889a5caf4a8930733c87949a74898f6af05f49a8d8ad7)
(k 7 10 0x88a2aef24e45d117791118a92c5daea30bb35d3a304792724bd8f031ae930551f4d79ac455a0c156849cde796ba4d8b131358f8ad275de12556c7c2b488a764e2b49d8bbbc4eb5d4647d6242c8ba16d7236ef1635d881618d715f390a19dd02bb8585d9dca78187312e93a449f8dc7d2b2d))
(br 143
(k 7 11 0x9e9ccc7a3ab49d4d45693a9a954569722b4f22f42990d35996ad438ad2f546651036383194649ab4d73ce6e28f3d5661a1732f14e35ac6368509d819339b8c30b19a8a31ceb2ad14661a7c2757a51d5558bce3695)
(k 7 10 0x5cc4435c6bcbc5ecddee32c2f547378b8a3196f78dc9499859687278884eaec0caa39b93abd10a4cd2ab98b88eaaabd2a224d357bab636ef16229cd713e5d8b1569af650b91268329d0b3d9382c5073710a51b2e2e2e42e6869b09b56832a6aad41cdca99725e892af666d707b21c4d6a28d56b2def0d))))))))
(br 100
(br 143
(br 98
(br 87
(br 81
(k 6 8 0x79224852be5fa46127159ba3c848a8c762a0f244d46069d1424e9152ba0d3518a8559cd7d12ab08da14d2f1)
(k 7 11 0x23d564999c49b5cf70c347966870f74bcd21023c88f38d643d9f6721029da6f594be4b691395887b275ee0f7375f8b3978750ffa895199a2a214752128e9e4719cddc1e90b5d4792c48d1e11f39247375f93b26f233fdee2ac5e957230f655c0c25dfeb3979dc9b9de89861a3cab3c4d255c7b0932ce6e8f2acff3c49dac89d1424eaac389deff22659cde133d))
(k 7 11 0x9709b43aec25eb54790928697a7a7926eb14bacc0ee9d14679a3d76043bce6ea31860c7377fa5d66f70ab1eea127576ef043a755a2329ca1c498f69d3c5460633cab489266a1889899e63ca742be8b0d232a1d4244a8d56d708f5081366eb10f647a852e0d28f0ca3686d47aac78849e3a9c95556895183cd36458c347937519bc799863cd768708951aad3abf))
(br 90
(br 99
(k 7 13 0xa1a468f1feb30ce2cd764989dd2491a0649c753a23a55a243e89b2ae3a81a740fe928ea4cf34b09726cf64387955843a3c5594c5c64a779729b9186b156494b93da6e0621cab598359343e96343bbcb949cbc21d234e93e167493bc1f51e42ae526f70ef3e877c8c91a4d1eb108babca691d8b99d264f91726f2f11545c8d0e1dc7d1610f3494eab55713)
(br 87
(br 81
(k 5 7 0x855c8811e51e9309ba151eb1159819029d0f61ee7624e2e438551a55689)
(k 7 13 0x8f27481a2421c3d91e559dd114492340d3a4dc2cc9a2fda5114986f1ec9d22e935ccbc45c7b21cab448812acf122eb94995b4ec4c0c655ce515338cb23d0e155ac9268f09344e72819f6d21e48f2244ea367f9567d88ac41fe7711f1111749ae50a10291cb4318f67f9dc91926318638cae497a7653667114b8932443793e318851028f49ae62af7))
(k 7 11 0x51ae45ca3c4393347bfc23d6224cab89bbc246927f91e24c2053f5f0814f92f4ed2679d2572f7040ae57621dfe27d3714d4fae425a99a5d731711e0918dd2496a33372e52ef312e9bbfdeeb313b7b9e214352e4681a6dfe126b128c4ed46f74782e52612d4cd26b98b8b979bdd2ecb)))
(br 66
(br 87
(br 145
(k 6 11 0x5340d150635ccb416281a5f397f8ef6397355063ce6265565e18e7511e89276b3252b2298b934a5f3510e498f634865bfeb223c4395cf106bac887aebfd2245c999698a98d733d)
(br 75
(k 6 9 0x2747f8b9499ac22566818789acb949cbc4993a8712621c7b1729397a2f130f631a260d63a93731bfd6627497ae52627586f70c34789318d72b1)
(k 7 10 0x2267f83ba8d3e1ef3b1e25cd1d2612c9f0cb81a1c8998c35d3e43a8ebe470fa51c9dbde360eec327ab37f92f28c519673d24a9ca7b137888996246dee931158ba8d726f1163d8f7318cb18e2e2c52f8189b1ee261173fcea631bc8759845cd25cc54890f69d11eb15191711f3b22e3a91f5928e8bc4c43a2e244ea5ecbcb19159dbdd2737)))
(br 99
(k 7 10 0x28425b492aa741ed36478fe30dee26a7d24661a27594eab48b9fe3dd0e25caa3eacc4d4aa26f2d0da23c9fafce4afcd4fab11032ccc322e97a4cd624e2624dee2be8b23c618f630d1731a5c35a4d62b9)
(br 107
(k 5 8 0xa33c44389344d3e4dd469d2f4488a332889bcd1778acc7b87f079a2f734991c7ba5d46b9)
(k 7 10 0x1eea31ee4bab43dd2e45d46b91eeb103fbdc4f50e14deeef4e89ea6aef25c8f588ef146f70cb7ba5d72c31e21124dcb958a5dfe4dc9b9175c9fe9713ea5843922f39b89123c4084d49ae421c489d6aaff4bd244890e4f8811e661ae48a9550fb439c85cd0e7aff4bd7deeb304f95492c253a126b111e4acaa919a6a93154bbdd721094b9ac4f8aac252eb11364e9668711e6189759bddfebb))))
(br 138
(br 78
(k 7 11 0x30aae6b13a8851afc7fb0b4b1465fcde931d0f75d851aadae3dd1315f4de92a6aa2a304d35cf55e1469f10f230ea43b0c4f86751aad7e9112617e630fe9f0f732a4cce2c4bf478f7112af13ebf07749b5d46162c709dabe3f51b5cf6b9)
(k 7 11 0x57c75fe47556892a257ae4789562cccb7f8ab6b8b31dcb926f1328d5e2e426e0659bfc91a5e3daac559fd7e4bc4bd5e33996518a345e92b915e5d99659bfdee9104dcab36a4dae2e5ee154cb172d74b91b1eeff3c4b957881a868713e47bdc2aac58ead))
(br 146
(br 78
(k 7 11 0x1272ecf148cf429e975792725cf12bd73692125185b898f14757e2e46389f6b97f1da5d845597e618c215621cab5fbc46b97f4b4891328c8bd2cbf5cd245f8bf938ad35cab30c4388f246753cabc3aafd2e29f2d4de0615e99cb5763bcc30ab328f6c715a55946d70ab8eafe9759)
(k 6 9 0x2fc31d263a83c8aa9744acc4f94631cff1174fbc4ce3c65a3fcc784aec2bd2625c49abceaad0ca3c8559152217eff2e51217f1b1665d97e17e9157bfc8491307b77a1cbf48aaceabd))
(br 154
(k 7 10 0x2a97224d8eb111e1e25cbcd2e236f732d22b30bf5c98e78aec6b93732d7ea31ae26e75578793dc47ac58e0388f2c72ad625511b31cab3c892754bab4639ae31cd728d5630ca35f8c735c58a2651aac2ad4661afe4e24cc33ccab055bbd133e9d42ad5a2e5133d9552e0ef1dcf65547457ede9115f3ce5eb95d83c90e51abc518b979afde29d)
(k 7 12 0x1491fe5595b3918e4b9094ecf47f92e17e7d0f75d97e914ec642467211aa3146617b87b9aea331d26196a8a357605fcdd465ece45d9465ec75122c44d8ef63aec1eeff4b98e0f74bbfd1b4891e25d96b305987157bfc5faad2288af413d37479e2136369093cce58e125490b39ccdc49bbccb4bab4eb55)))))))
(br 119
(br 98
(k 7 11 0xb130c3dd42bb093478d39eaac7b8ab17795a468f9eabc578ad2acababe7b2517a5f83da5c935d8498f75327445e4a24c1668e7b91bc55e25e93495571346c24d564dd2357849847b4eb6ab2ee5e2bcab8989d5f8d324c9c89dcaca9ccd2eaf58c743d8ff5897e24a9d6183dd1ea110a4792f3d9269d5d847cad130f72beb9cf53747c5c4de3a2fc99a1e4aff1271b5788b8bf8dcdd134948bcf55709)
(br 123
(br 90
(k 6 9 0x12e47c5c63847c5d968719610aaf232c7236cb3e857c6c6595eb931eaa2bd17445092462be2f1947a4c2e48f5d9a69f)
(br 66
(k 7 11 0xbd1175c8a10a1a28fa9f58b4c2c62ecb1494991b44c97c643ea4d6256b1c48e2254ca2c8d278c89d8bb0c1272f8892f8ca2625c9f186a123c58d562ebb22627e3608dd55269711e838b9194d48da3355053b5a361f4a13d93747d1646af)
(k 7 10 0x5f976a127cbd18e5f927619765e8af2ecf69d13e568932f4bf2ed3a6509358889aec44d76af4e88dcec2762289a1d5b3511e22e8db2cbf222899558ba32bb5085da3cc70fa50a75625791b26ac308f2789ac6d2eaf11191b1d5a75)))
(br 93
(k 7 10 0x9ecbd331622757e0b58cd44276233d4bcac88842ac6332704288f1d4854ecf4d627a8d0c32be7a852d423cb94688f2e50b5558c5c509262d4850f64696a42d7c97af53e0674f9aca289d33a862e2855713)
(br 88
(br 66
(k 7 10 0x18618657cd55595c451728a257454e5355798f1313e899139c84ed3f5544d178484ba2eb9186659a7458cccc32cc72bc8e31caf358cb30c8babd1e13ad3117479feaf226c73e8af2471108f25cc319035a5da657c5d7215f2b44c5555e27c9369c5e133d)
(k 6 10 0xc732c5095e3da7424d8e658c7568a5c44919562aa5c88c9d3b3512351d8e28e9b25da607ba2a74c718733509964f55e7518e25d3923d5e24d96b5))
(k 5 7 0x2d48b87b24d2eb91260e6ad4fb5c5c90ec323284a2622e6b44c9ea1d2eaf)))))
(br 137
(br 95
(k 7 11 0x25c88c2c519e64f8cb9abdc27dee5c89f2858ebb1721ed5624a910ab489d6160ea44d142253f157baf4928f71565147bcd62281d0c55b5c859e64388aa4b0b55a84ce0f732c450322a7baf48590b93a8e7ba8455b5d469d0af25ca34487b90e799cc5daad421e66f24e22cceab21d3ac5)
(br 107
(k 7 11 0x18aab024e6ec55184e89351b15573f1562f62a25ca3146932b428512ab12ebd4e8a311628d4225d7aab62cbc5e885858b9172bd7b8559545195a932148a92542af53a9f17a558bd17b2f4992515b1518e5c8939ba16162f44fa16857b9033c47b92585a1410a51a4c7ba38c727c4f9265997c553a10a930de3d92f2f51749a748b91749bc44e54244aad8aaf)
(br 99
(k 7 12 0xa125cdf1722e9306f50926f31424d8a1499573f0de212711426709b33ad41acce9d13a855d88b04f42a6c3a96a1f50a9315aab85859a4c2750ea11414ec0e2b2f0675d8bb4e96a3dca1568b12ec5da6c1f5627ba0d0a9f0f1858898a82846b97c553a3dc9d5689eb4c21c9397c548b87597c2c9b89391bdd0aaf)
(br 123
(k 7 10 0x51b2cbb2cc32d2634c1f56a50b2cde971233b8afc8cd6106852d41de8abd69857d0b4559a7c214fa03ed166b5f4fa1613a5ca8b1914542ccd398b9355148aa7a9a8a307d2f8d63ba168a9d0429f68a9eae646af)
(k 7 10 0xd392c2c2cccb4296ab1112151659551a146774e89d928a8acd6a2750abb0bb28d3a274b113b3316234d3b3d4285ca149d42e4a0fab124b0b5a9570974dea32f12e4d941204f14dd265912f9c94542884a14bb4e86755cf4224835583c9133978a8d8aaf)))))
(br 140
(br 123
(br 101
(k 6 8 0x42ccc478b52b40eb53b7a5e56f301be574f4b8a2a155e25c2e4c258a1495a66b547c5c122855085950aa12b656ff)
(br 107
(k 5 7 0x18e126c7598853142752675578935ccbc1269d5c897a15664ad3310a62cdc62cbd5af3)
(br 95
(k 5 7 0x284a33cc7f98691c5479a3430cf34e9d43fd233cd42c5)
(br 89
(k 7 12 0x204ad28430a1446c93bfd0a9115b42a3628b173fca7bce4e11f173cc42bfe5610aff16a42a4ca4cac69d6e5e5f11a2367fa450a711274ade6214c78b8f3126c79795b50c42cbc5150b2b7fa0c498fa2bc933cd0224d1a2c44acc6ff30cf30f327b17a7a4d0ab9042c5442b150e18a3aabca10913a897318abd9448d8d0e857f85aa4ca1149478fe62a15e737)
(k 7 10 0x142ff5d91722eb93fd5e3fcf305aa4ca179b1c57e461231525ca68493a96331a15feaf9ba0c798f324d3a2049f5a85696a5ccbc5cc8c43885126b579cdd8e1225ccbc419732315348d0a205272b5d87512eb5106c512e41a4685085918637fcdd5e8f)))))
(br 98
(k 7 10 0x4bc40acc9791e51cac978872c51e51cdc20cb3578af15e59a5cd625c26c8f9babd6226cbb10695abc2bcd342acd0eff15e08b25e6e6d10e55a5e7f8979b985423fcf30c23eaac5092357a1d3abf14221d2f0699ba8d5a27a51c5d5e1471709d51c9d56d7)
(br 93
(k 6 8 0x9d0852d5e6c713a22a9d5fc9c2767a588a8a3e5615e852d5662bd971725e23e5623457a156622eb112b4f51a876595111a4192347a757eff)
(k 7 12 0xaf0b9358ab43b5c5c848cbd5e31cd710eff568c735d2610e97b1c2bd0e25eb92bcd6ff093a8e7697b5c0de6190e55a454225e9bbfd2357855cde06bf4ec54468ea3fcc72e50a2d44299634c34d668532e7aff26e22cd35989d26e5ca162ac7222659038aafcc21d45fa5e2e48323dff152d6a2b1))))
(br 146
(br 95
(k 7 11 0x508a128e070b1724bd233fd22172a31561563d915123fc93aacea9185af44bc2e57b430aa48a84d712f559275ea8c508919d55e8f8a9031493b9474dd7a31d3781d0c57a845095e8f10679a06d785a7440d4626eab1e23cbfd5e3ccff146ab23684985423cc4254248d5e870ee818c244aac3c8c224e5666e61519092eaf53ac5)
(br 107
(k 7 11 0x5788ba8d7224c8ba5e755692f5e8ab1ac8709f93a8d4717b2f093b19a68185593e47d2e922929f51c5d3b151174bd5a40c9bc5d46147175785793a2b5471755b14122d35784fab4ab10aaf3c87915e558ad2bd8e75314578ab2f53e1a6af2e8bd2bc69a96b935a765f0b)
(br 99
(k 6 10 0x84cf40adae6af42ace2e3fcb315f374384ed14b997c549b9172ae5e15f3715f2f4787f95e7908d2a97257cbd670b)
(br 127
(k 7 10 0x18aab18ab309b9fd5a0f68f4e842a3c9ba2e9b2569762abc569764f93b196755789d8b33ac552e2cccb8b9ac4792e2d28589b0bd2ea0d8b375792b5d847842c252ec526e2bcef0b122558913a9695ec55672f0bd2bc21522b315acb8a8478eeab2b656d0695abc5e89ba5d5e12f0942acd8a20c7b15e8f08557acc9eb2d7687)
(k 7 11 0x4ecf417ad395885172bd598b965c5412279296a359c2c2e49d9e89eacc818a39ccde160b7a451e5ca143591e9d1e22149d29e97b488527491a0cbc5a8b95150a5e8a2d9d3aa38a8a09459b9e32f08f91a6f3d08f3c539958793c5399ba8d8aaf)))))
(br 123
(br 138
(k 7 12 0x2748f050b14bd1765fa768a2fc65a3ea74b10a5e82456b534792f085a292317106af2fc23caf8bb2e375509d578bb28aaf4797f23059abcbd9785eabcbf918d711ecb1ae4e89321d1eaf9dcdc5a90a0856ba4c9f9d8428b2af32cb316a42a3e2e52427c519bd2242d557ab9)
(k 7 12 0x10e4ed1ebb2ccd714228cc55eafc4298a316729a85566e852f68aaf32c4f81726fa9869919268f5d89d3fc4b54542ae420d8a5aa3d5e2f53d28a62ce44296b2d59837a5c4192eaf0b14296a8f65c5c2153e11e4facc20d0aaf8b88f2fde607557cbc9f12e5fbce6b1b))
(br 107
(k 6 10 0x45c5782bcd349a8d7217eb95e88ba8c15f372e54693568bd27a51abcbf09f5197eb94ec544ed2f8a8bd25eaf28e2ec5)
(br 95
(k 6 8 0x25c4451e9d111425fe3fd3abb061c9d37478438f72f5ec5412eff579460714b8c347abd6210eaf2f53a4744d07b4b8f343cdd42c5)
(br 127
(k 6 9 0x42abc478972bd0a25e5e2cc4e9eccb15e15e834ea3d0ebb08f13a875d9664753d57b14444ea62884cf50a18a4f50a97618889d4b51099ea157613d42a0c5d945428b59ca3d5e15c57c5c5aa1d96b1)
(br 87
(k 7 13 0xa2a167abb047cf45c91f554288f5aac45c93a5889306b2586b49a0c40972b39799627249ab41ac573cad4555e24de8a0df554f5728514235a75460c9aaeb7a44b95150b3d1234e8795a87f246935150aa316a146632e50ab147c544dd1e24c8f979370c31d89344a3e7a08959907371262b8c61c64641a3d46c5)
(k 6 9 0xcb1664cc5765d150a5aac4658cb3294932d0a5aaec47842a3d8617a5aa0da62b485146f117b452e5662159715)))))))))))
(br 85
(br 143
(br 107
(br 98
(k 7 12 0x2f43ca1c8b0e29d0bd339469513a51a2425c9d12e6698c77a1673a1845cdc44a2ef1898aba6478a75e66f1325090e2752a25c4e9279892e67264f22b4aba659a2854617c3c94666cdc2659aa78c83888a55ceb2f4ede2930e250cce7989d2bd2a1944ea862615b59474799cd0d3c845ab4990654999d9a19b392929e9129ccbc8a8f73b7883cd4356a1e3281)
(br 74
(k 6 9 0x22ebb1461ec735d912b9019d9a730919aa257219c899e66f0ce935ecdc274ce51838a74de14628d22892ec9d9a8bb88afc24d724d49d5f92f4ec97a4c50cf6339473525f1313940c5d76f1)
(br 58
(k 6 9 0x2f53517a4f12f63bc44dd3a56839ab4f163856d657a790c74e8bb5682b52f595ea1c5e898c94928e3590e678cd53abf067488f111a78cd449d553246449bc55acd)
(k 7 12 0xdecd0debb0f2518912b48cae59a9317e5ea242457263976518a32ed7e10e9128ca72ed5a234f12eca7668a30ca2352d489e2bf4ecd424e7a44c794f451a4c9692d9eaed5a1e4915e8f121cbf4ec944088ca4d22204bb0b95199a9356889444935e8c72f45e9e49aafc5fa8d3b15))))
(br 95
(br 121
(k 7 11 0x2244692abb2744e92a1d4954881953a669233f9195b4d44ec4523b3a1c235764e98a2ec114e69d4a8c513a9512b234d46093b11438c111a4aaec9d3bd5c669221cd3a22481a744c8734e9822659ac5378a32c49f99a60b1481a76463044aa44cd2766b370996292d4a84fcd4954898226b1d27a9aa444fcc53aa7)
(br 93
(k 7 10 0x653145390e33a54818ee63cbc4c881a453a2643ba258a6f0ea44d434ac448988729c7711a4eb1e8735087272b9a3e06ff092a342aa62950694c52a8711a4a93a77ab89d0ce4cc4d8e0679cd5c3d8e63148daed0d4f23)
(br 79
(k 6 9 0x3052731c63946892c40763a99d2a246953043aa659aa70a30aa678a8911f4557887d454aca4678c94398752f4ce51a56e20e357071146af4b2872713591c54289132abc63a9d)
(br 72
(k 7 10 0x4966e93ce43892a2cd030cf239bd542f4de9a9fc3d9461ed7a8926a9189bc3523338c1438a1c9c878ea7478a068e88d82d94c619c6aa752aa656691340c2983aa075533c8d1a1a440cde7f89b9199d2aa7)
(br 142
(br 58
(k 7 9 0x14c6723d2f173af89d9789b9dd27b59bd3525f1108b1252ab1e863049d5992f4e4a5cc60629c7761bfc3b8cd4383bd5c674e8c10e69d5387727266d64669835d5566e137aaa64a10a7aaa4a8d2758f23)
(k 7 10 0x12a46a9cb1137519fec509b289110a2ff3990352d1591a741169519a8d539624496f49cf127ea5c945e8ce51a549b9439aa5e25ea1d4647154e93726e53df41cc794a8794e9135911e13a953989d44bfc4394e639399bc8d8a4b))
(k 6 7 0x234bd08d66a9cb112a26451d54dec518a3e8a7494c598850c8cbd2555e1e48d22661a46aaa659a75))))))
(br 99
(br 86
(br 88
(k 5 8 0x8ac8c1c44dada2607f354566eb308b0aa9713b1591bbc3a9020e6c53c91aa7)
(k 7 11 0xb30a5bfd36751258192e9d05f134533aa9c27239d651d408476874b7f84d8ef2f09b3acf646c504ed0cee3141feefa188abbe469d2986293aff14352dff031e24553a4958b234d832a2a7f102c559a1c4ea22314b2a2e97a05359b8c52ca8b9153165e81789570eebb2749eb144d91a22c823c47325cf2a791c4c5a9233feaa3f9761e43ba6448d1540a6d8a0ce9912e7922d4ecd))
(br 93
(k 4 8 0x2b28ba5ef10e24cc8c872c4468e229d32cd)
(br 79
(k 4 5 0x1230ea5a99a9b13a48e2658826a659aa7)
(k 7 12 0xcd123628fa24d233c4498ef5566a6414e795a891a9d627b0ee4d94e5884c962932058a053cc52679234811627d5a824d4eb123414e3bd54ea8a98a996699c1dc5f14253438b3979238994e44c934d466bc4aa91a3bc8d3226c539e453ac4f63149d1626698a334a62cc4e98a7797a64963142d53a2058b4b12691966871179b9e229c9d91c4c4091a2aaa731532cd03ed55662349353ac4cf1d))))
(br 87
(br 93
(k 5 9 0x43b144b90e2472f2229aa47573b9321e2919dcce30d3348d1e95)
(k 7 12 0x1deb116b132548712aff0abc8d1e3d97a5acdc4388f1f52a04394eceabc8e26f112a24c3e92ab15a96b08f26cf3592b2f16299c43a224dcf11233c62687254ee2c5393c503444773381233ca3e5e26e8f58b141e2bd25f15298ce48d1e952588aa6ec52f45893a4dd8a6751c742249b5e86721cb95a84da74894aa44518872544ea8cee54517273570773a93af1898952c5369f))
(br 83
(br 102
(k 6 11 0x9f11e8caaa5a9d44fa345a91a1e48d2d4237353fcb646c6749d547f95549c64ea910916084894c8f50cf212a9f08dd54ea23d2a910953c915488fead8cb0ca190350c1c6729abc5233389924582bb)
(br 88
(k 4 8 0x670ea4a8614647962c744b52af32b4b5)
(br 137
(k 5 8 0x4e44e98233c743049d9a98a5abcc98a724e62e50d3f4e63af10f39e8b904f40a7e8723)
(br 74
(k 7 10 0x4655a799cc4550356c8c9f23a27b2d79a5caa93e1844fc6c93bfe3221c7123e46912629c8f39a8ff4cd3b8c94d4d65a0699ad46463c44690219cd33107191a6a914267a1ed430c234bc49da87190718c8811847178a74a1c243088f1ed3f2d07312cc2408969849f3499eb2bb)
(k 6 10 0x489869d0eaad314286bb4e9230d2bb568bb6281ecc15daf4608f32ab435dab496a3225b251d4a1995769d0bb4eb143c9220f32f8a6816084b4c22da3c79a86ad5dad6b287)))))
(br 119
(k 6 9 0x8756ac48eb140e691ab50e2548ba4ea34fa749688f58d138b8f12ae30d138ba5456c2d49d40d2e2ea33b8244e2588f12c4a6425474312f50c9d78c4d2ebb)
(k 7 11 0x919e695334a30334952ace5e291c4c79a468f1462ed1ec30bd2c447b34de494b54550288acc588c11fe2e4b8cd3b819b1778ccd2319a4ab0c2e4438ce95a88cd60c0d7613e2e49f669dc4c95a1553a85f1c55b37588751227126ead66a5c27d6a488c512e7527c5ea44e226e75315822ca8a98b490fe1e47162bc40e28b498fe0e25509a7933562304269e58b3756a1d66ff)))))))
(br 119
(br 138
(k 7 11 0xd31fc47a4c2aebb92a6b130a0a8d3d0fe275774b928af34c578fea324e6f170bfa09439a9352fe6f1b1768e9af2717631cd74987f146bb1a6ff1ae935e9415553d88cbc2fcc7508a1a1d7a123375789d13b3d13d123373e8b14798aaf2b94327b112f54e44c62cf497d552723)
(k 7 11 0x1190b59684acb52f8cc5c98a6a4d4932f4d797c4c4955a2226ba7463ab4ea44d23222c34a889a2e91abc568af4a82b5556394f233ac456213a4ac9c25a954783b93aa36bc5c98895275af135dcf49b8d30f241abe7a1ae79928932b63609d2be62bb079a0a4ad715ea5a2e17af134e5e29c9391ce62646c9ca7a9bc5e1225f5528689c8c4bcd769847a5e81564931a6ff9bd6e3ac5))
(br 107
(br 133
(k 7 13 0x12d44c2bd032524a6689f89898a565a4d43a977115fc9c556224444e98b69063a4c6f628af9ad06261d445b14abab29d06f2053a9f92cbc8a89d6292a668274c550a046293a6f125455224553a185154599a314cd63a4e5e478a14d57e08162ce489c555f37)
(br 137
(k 6 10 0x2f44f93f9ea9c8b89a9e28997aec49cde9a8af15e63a4c37af65f1525e2ecde0bba989d389bd7a1bd5e42478bcc8babc66a729ea2a8c879a0840ce48978cbd26c5)
(k 7 9 0x232c523213ecd12a9d9989693b195d85ed4c334a378cec9d9420bea333527196284e9469f0a31be335f2332f8ac9c9797a4392a18e66cf54e1022b527258a9332bc9ea671915f255d88f11ead0bb21b5b2a9bc5199a931762553a3c99a57a058b17)))
(br 95
(br 127
(k 6 10 0x1190bd2bc9d9284ec96b71515b8eb14454bd40e46232c59388aa84bd40e6ea71152f4af91a4e27ca1a6f392066287557889206a748d564b0b20640e4e274af5ce46bb)
(br 155
(k 7 11 0x12340cf30a191a9c5e9198182df2f89ce51d22681bccde474f3206a791b144bd0614f0348a3a15f1d9a8751032ba4450a9e471524617a81c8d2215e41b1475142578579d4c55ec8e7244c40d3b254d5e70b)
(k 7 11 0x1a4cd53c8c8ea46c51e64c6270b091a557648d8a15f238a8c524715123b384f9763aa7481a358f0b9290306f8a98a2228d0eea131577572162744ea85768a8509bd2362b1e272f1235391348c1be331d629234762a2272344431488cfe2692ce616565354449a9235091948e064650d4c6229d24a9a8a140e7a2858ac14b57727)))
(br 127
(br 155
(k 7 11 0x870ea8c8af2d666b115e038c250f254655a2cc69a3caf4ce3ac517a8e88f12f2f16a4895a872c423cad49b35664e51d25e58a0c3c92a58a728ea3d5f1522a1228715d40d06af9288aa4ab316aaf9c83164a8756c2c3050e5888f3059aa7)
(k 7 10 0x66c341626692ac393863aee771913e2742850392c2c928a4a1d5a4663ac56387f42cb11198eb151e21c9510e5885ec8d9b0d056ced0366a2a06956b1e7b1953d0caba2e938c542d150c53c55b3d093ab4d3858ad8a8ad62a1e4a1d4668a124e5f1525e265064f47724d5ac524e9789f0bead9dac632b3))
(br 99
(br 137
(k 7 10 0x1271e7370abcf54215aa193a7c9ea7218b399babc9a92353891ab4339e656ad4131a0c45e735858799fc6f48caf10633a3a79a4d8b3f26a13a77285764e4ad24725139176772ccce56ad61623a7d15aa12bd038a86f48d032bc79a3a304ea46541bf87119c41bcd1d9ba4d8b2f)
(k 7 12 0x22a206172f062ab64e31488a46ad9f92725a91cfc62c6562287270c58ccfd9aa724a1fe4e4548a8872b6172597acc568b53cc40cfead8587f42c205235684ec0ca124de73d1072f628ad07f56c2c59a4e285e691a162cc4565e8349b150e2bc8a9fc930ad3fa5eb318a18aa12fa9d6210656a9c62a167740c33915106c54ca4d9b37))
(k 7 11 0x11e1766696a8f3163211e79a1cb13361a1624f44399a58ccd4f1910b4f88156d0f255984ad6431672254c57995b3d1a65aac4cd01562a83aa9158e849a1658ad45cc9619d3623ca341b1672af9b9271433d1374ccea92881629fc9c9233f14e142811094e9192d5631199881858a15da7c4e5624e61612aa15d851ce4bb62abe2717)))))))
(br 97
(br 95
(br 78
(br 143
(k 6 12 0x173154d410e794d64e5385bd464d450bfd1f2725ca725c749aa46a387fc9e3a7514e1273dd46955e8ea29d3224657a3d0e9123207351af52a9f09598a7a40c29e6aa3a5e5af3)
(k 7 11 0x27d1d0bd92d1c0eb3d53857c6c3169646de267a3cac8ea32888a755c518a133d1e2a29ca2d1ca3c5646ef1478a879cc4122bda0c944f9e72d8d8579d49909192af646f71158890d42c86c557a4343bceaa11498a90b4b54b92878a5b435cc33a0e1abda384cb1450a1a88d1c338f15ea23159583fe32c51e277c563b27))
(br 98
(k 7 11 0x3fe568f91f51d2323e1c656ff3aa5c2f5462f451e3e750a3c7d46f38d8af478bd29c4ad1eaf7fa548fa1a4951f4368e25c81a3ea3918a387940e564ae3e977fa648f92747ed622c9726485a3c3aa1e4648d2b07b25c8b95a4b1b0af439170d3c68e2bc47e3a23e7b95a5dfea1)
(br 74
(k 7 11 0x12714257bfceb0b08757895bfd4711b3a9e71f4bac491a4e51c9f0aad654712e66cd4ea2449779c7e3646c7907b3aa5c3aabc917fa9c1232748d72465fe27c753cc51d353ac96362464d457bfcea911728d8bd51a7c98a6a5cbce3ef7)
(k 7 11 0x23e7528c8a90e40c7fb2c556371f3aa9c1fe86c548f9d54e9923e51d222444f887509d6160ea9723e47c8f9fe2a995388b22a13f1592a648fa1a0ff150a12ce828689cd55fe7592a45ee22a9912b8a91f434ff3aa5d62bd))))
(br 105
(br 119
(k 7 11 0x2c63a19e2aff0c54550e444299462c4b9284cf15a39151478a88588cf4cd53cac2c4a73de3213b3d13ef7888439eea12bc4e9331109d439257baf62b2315e508b91fd4607f4f49f51c553a274a32e5ee1eea12e478b3451a544ad33359429d53841cf420ca14e87f5ccad622c45092a4eabc4293a78a9c9e8439272b78a8d8b17)
(k 7 12 0x45622b14f55f2b16248c91a5ab13351913a46c9ebcd2b2518a2543c90a3fb1546514953156210345123a2a74b99e89318a86a159b2b8b90b1e7171e68ba471927ea78f38b8911427511142a7c27d0af399c35eea7))
(br 120
(k 7 11 0xc54399a147152be560bd45434b1656a32662f61a21656cd53c5c859662e43aab4cd53b1c958274eb1524e32c4f8d6a791c667a3148da3aa70ea4ad7662c659aff08707521666a72ee323348ca74274ca16d9abb14613aa392b162e51c52657170bd37c9c0fe875697603faf6571718b275185caf53b4b07556843a4c41a46af4ecf62aef)
(br 140
(br 75
(k 7 10 0x10aa7177150959592b628a7a9ccb9e89f13e2c55f2b12acb99c5c588cd2c5660f24ec8d1b2368ed0d4e2c656ff14629c79ae56214f1b14e9907553ac59a21c5cac53a066cacf28d93aa7628564ea0ee737993f1b24ea59225d93e11b539ec589424e95e8f3abfd2b1f2363fe8611b236ff42d54216bef359846ceaa72e459a7c2e686bb11b4abce3e1225ca14953cd96f7)
(br 65
(br 123
(k 6 11 0x12d4cc8dc9c10a88a9e9e27e6613b5914f4ec464ef313a2bc9d62899c3449d150a15f5704ecb69693bcd666589d77c5cae9675c50a1454fd0b17928444a116685ada86a793bfc4f9fe31ddf23)
(k 7 11 0x274ad2144ebcc4ec564ec704fc4ed150b3d2c54e1630d21abb57829d0b3d63c5c5389ea9cbb4e848d0a8f22e2ca91a3e4e9d5882654f2363bbc4a9171672729caf628a1c9e2a15ea70a742875568ef5dc9c56e4ea59235dc5e7aff))
(k 7 11 0x2ed5e28b3d28ac553c5c22e439970d578910a6bcd4628d231b53c7c5994e4548529e3ec7049d1ebb23ea74a8c524c48c7cbb12a2ec913aa9e7a274af31ca758bfc5d94628c51aee965148f11d2ee8a9d3fc42b1d62ef18e32e36938af32cefa9842a7cbb13e8fbce22274950efa2a144ea4c47c9f79829d3aef5da062e4f44facccb17693a9dfe0c5a1a9c63bbe46f7)))
(br 80
(br 145
(k 7 11 0x3fc7f8ff45e7a7b82ed8b3d86a9c2c61a29dfecb15e8a84795e872767a29c52d3b177fcac638919e94631c9d7b90d2147ba7a9d09d519ee9eb154e14f0d3fd9645c872c29d0658c14792f4baa8af22e7245c759ebfd2b1f1315898a3148f9458aa76962043a95ac728a98a75eeef)
(k 7 13 0xbb05d2050ab1578b15154e29cbb2764a274a72c61b170a79e962c704ed1d5e2154e14e4ba74b18d92514e58a158f1f09531d7622f3347d3aef029d0b0b63a364e84e99427cba2bd9657d4e8586a3e1774531c8ba75def7))
(k 7 12 0x255fe7b83aac433b361aa732c11f3d578cd15f3d538cd0a757a073d7fcac314b14799621a47d5458c24f70e27953828634d550af75c85e8a73d8af47892a7b171d4e2ff1eeb94a8791624aa3d3b1f08f254bb10a23d2aa708f4292ab10b39ec94256a7a9d630d8b94f32c8baccaf885a78bd286245392ee9e85539970d7b82edeeb92c45994e10aa786972bd0f74f9e62c51e1e6f753a7414ef38da563f2d))))))
(br 94
(br 95
(br 127
(br 101
(k 6 9 0x49450cdc4382b90eb54d93f1f2629b833cdc9ba2c8312ba389199e3e875aac44ae8681a4648c45a1b374ad9aa724a1ce56f7)
(br 51
(br 143
(k 7 10 0x895a93a6315e4e923032628e85aa367323053963552582e6aa89274c6475314549b94e474994ace646494aacc45894f3981a2c58949495424e93e22c1a6aa8953892a7355035aaa7d2a14e55d4b4ac764629c8ea760673)
(k 7 11 0x93c4469c752b24f0d041cbd27a184e9cc9b143479b84e6466b2845c94f559292386c5453831d0c9bd4e8e13739c74834e95e0739bc75a6c5058cc73734c9cc8e4a1cd2395bdc9894722a81d545096a5787548ce64b0b))
(k 7 12 0x4449b869a7ca7a1c542763ac518b2b0aaa92918a89114e8b26eaf24e9ba96a6aa2a4a763a12aaf0f78aa46731f13e18a955794947c9cc2c456aaf7489232b3374ec944b8f7a291f4a8af25c5263e9d928d30d6830c6919234f95548c7c93a470d24641923258a89d0891e63a1e453d454741a5d8a99)))
(br 133
(br 136
(k 4 5 0x13b1313a555731f17219aa720d6b0d)
(br 145
(k 5 8 0x751724ea0c256728d93751e1a5c9ec5a8832461a24492a62674ea1c495314e9255c92549e1a9f)
(k 7 11 0x1270912aab996c7c93a5b0d0b9539550a32758af39ba4e315af311425a9462629186a36122895c84fd2c6bc0d274ec9422b3722af149c5c93a7896a24e9d3c58b318989d2aab909531546f114678ce4255e228d732d8f92724f3116b2d868a30f334a123cc8a95d231b1065787911a615187f2247548c34586965062a10651a464e9d0af44a2a30830cb48d4894b0c32d4eae64b47)))
(br 121
(br 123
(k 7 11 0x4bd049b8a34e94d50451a4b47898a9a8cb52445192d1134526432e5a394bd1e1b2b21a88c7c1fca3d166e5bc9716a4e89b985462752f479289d142952be9b925a3a5e5b1b0c5a2a3e1374b93a62d162625ca32964ba74991464eb164b23)
(k 7 12 0x4b96b1316b0d09b9b94251c1fc9ca06794c91b2128dd1d2b3751837a46476b73735c48d2b8692344e6226e7392d1d3ac511b4a89ba648d9e295628b10a3a6e6953a342367353936895a89b6685c96737488f121a88a7279131474cb2e6aa4356b5115986cb44968e4c6231b4b9251cc4de6296c0c92a5a970c5989598ebc53b1f))
(br 145
(br 123
(k 6 10 0x9b93a75115339472b08ad053a495155c9552ab258da4484828d8b2b0a36294222a9cd7cc54acdce6123258d9ec2e6228aa262e63e22a92ae4a2a75329f)
(br 143
(k 6 8 0x4c6aa4253f8ea54539466509192c344b86f4892512b154fae44c6564dd220cf614de3a24a4a99d0e23a51a553e9d)
(k 7 11 0x84a3a959b9cc25d2ab912a0cf31a2a745ac349390d2e45ca1ab1145256c286827d23415864a9da38b91225cc950d17250d454953aef358872aa50a1a6f21b272364e972ef53c542750e21c8ea74d61069d21c454959b9ed4e0e6870f212b373da5c25cf6af1324a8dea30738e90643a768ec5)))
(k 7 11 0x1e24ec542e5458a84ea8e1af710da188aa75472708aa8dee13aa386851bde4b1b21a2747b6b962147274ac4ec95ef1313a254b1274e62e49d3c62652c258cef151c7c514b988a368991b2e45cac427cc65196a25d0392a763e19c78a1c4191f48cdcd710ea9892a74b9318a334d133c4aaae4f74713a5cc462a2744e974579467b1e218d534e9bd8b2f)))))
(br 105
(br 123
(k 7 13 0x27e47111724dc9f91c544893f170ef27c77a7459a5a3fae62e126ef2469f05935c4b27ca3a2a7435d26b98acac51e56146871de9713a9f91c4c599154f94748d2f2471542e6e22659a7cd724612f2b3cc9f8b89f8ad142cc4aa7ce6914e92f3cc42d227f35d721d49127c4893eb31474d966cb7fc94958de32dfe284551e67f9acfe6b81bc7f9ca57170fef306792bfd2e2cc99a5692b5c9591199c4d3f0d)
(br 107
(k 6 9 0x86c5c12d3f1311357b142823da762613a9f24c953362e1bc93126b997c548884be27311268999b0d4f85cd1c3dcdc126855ccbd5f0b)
(br 119
(br 98
(k 5 6 0x2647b11d7fac47f8b1498f14a93aaf12324e6e20c8ac753a4ad234c48bce5e2a3)
(k 7 11 0x293170bb1312f1d0ff27d1348e629c89f25c9d0979bbfe3a2731704fcc5fe5cc444ddff1da3ac45184ea8d0e4b9474745194288a1c136519feaa6f8b82e49d3dabc9713a879187f14287162af04ca867226eb1aaa5dfe2aab114210a9baa9558e9732f09716aff1ccb9aab3526494388f14a838c6cf13fcb355091a1c554e9477fd0c48d334bdfe25e7f78a853f15))
(k 7 13 0x2cc6942c28b47589251e34508324e3624de35528488ace2b2b1623c617130856591189841caccb8a91385c341ae2a10737629662cd378682ce7f24d464449397c548a9065c8d64561ab125e59d46c595886ac4a3c2c4e93978b1626af0b36288aa6ccb4a84d91d59b150b1694193f159789706758a6c5899ab332e1aff))))
(br 120
(br 87
(k 7 14 0x26ea305161a831bc9348ca28d2c5519fe20c49c5441b165f2b139434ea4aa1655ca2a8c214a29e52e4a9473962c4c4c62628d1b2624e64713629474dc50627238abbc26eb3b1a069187fd643ca4cacc8d2a26cb9172931374d89d454c53b973239785665e0de7ba391d1763ace531919dc4be2ab98989d09d4a89da6e91d45498a931629e44988ecdc4ad1d3a629bd471f)
(br 119
(k 6 9 0x33449c548f899c7d9a23e97978338ee1a4552752f2f8a81ee8e9f25e1c49da3a4e2612b512a28993912f518fc749986f24e5f151461271f4acb62ebb)
(br 127
(k 6 9 0x23acd3140cf4509565d463abb23a6686725c3393966a9c9ca62978ce875d94b2cd231229894b48ca5a4e3a4ee2a872629c9312a31d4a93966a9d971f)
(k 7 12 0x4acac1ae9225d2326c919ad2b1f0b51d5361834b4cd2f28b233b91d4ac4c66a564ce2630442a2a7f8facc1fd466681bcfea33361a24c6f0de4e646bb8988993966c5c8b889bce3a9316a4a91d10a4acb4255764bce62f5910e13af34b913334de234474de34a54a321c30427cde9549b3597471314a851c75314393189887256b266896a5466a3a98ad51565c8e3ea7))))
(br 90
(br 87
(k 7 11 0x24e3e85896a45ee892c48f91f58848a15ee9723a48c541ee2645546589132b2b110aa38f848a5c37a8e99a5696a6e857bc34778a71dc9b8f8930ea42a6c58a0c42d15978757bace6eff0a4cdd414884a99d2e11f3ca8e069d)
(br 101
(k 7 11 0xdf3743456466c8e1a1593368e7506f48c9332c742d273acbce6f1f2268f8499be36256a3a1c1229749c7c968ae4b6be6f86bdc334f7498970cd4ba4e36ef04c432c7696930cd49c5440cea4ac8fa473147526b124af713b8f9479594b98aed0e4e52b16219d9b1d08aa54b123ecd8ec8d4eff)
(k 7 10 0x9314660a744f824e3a79cde3ea70938f92b97897a5de650460d2c6692d495231b296a09830d4fbdc9799a4adeeff1132cd3e1229511356646a78f8b32132b2831325a246931f7b84fd2dde0cd53c7ca088f97ca796bde1a10d4bd2cf723a999064cc837788fa548319a4c52aa79199dfebb)))
(br 145
(br 87
(k 6 7 0x4ddeeef2270d1ee8f9de4bc4dbde6eff23e8992a25485588ad093aaa15eeb926210679628899e61a44c89bde829d)
(k 7 12 0x12b47c51533132560c52868a9d898cd868236c31d4c5592b266c363ea72568992b09fa2c4d1f4ebdc469252550e4b823e674a84aa4a4beb31f43a34a7a5d364185091a7b99a6753bfc8685da2b0d4f869304b923a4759a564cd86a9e3e1944bae5de10f1f11a2631f43aec23ecd46a9dfecb))
(br 80
(k 7 12 0xbb35c28d76ef0659472b1debb8bbdc77a3e7b9671b14e08765995ef0d1ee1eca714645d113d926ef5d8f710e7bc9449a55ae9d0fe8f8937b825e3e25e2b2f1221d5254555af77f8a39e71f126ef0569cc914983f9de93a39130ff0d79bdca5a2a5396247d25455eeff65913216f71475391f212f74b9943d88ba5e89c7c97c54f737829cbaf30ba538614b9ee8e22b2f44c84a2af749a75af37)
(k 7 11 0x117434579af471962bcd659a1a6b9df3321a8d865cdde640c6bbce8e07f5989181c5c5ca372f12af33790d46c9d13a1af2f5ca1451a5e5c995271f0b34f92679824d3ad72ce5e8f88f92b495669d1960ff2b59ae62e8886323e9311f49b2c47d2549ace3651c59c5cf3079b5cb34e95427c3fbcd6627c8fbcdae0c28d6599428cb38b8d72cd3e17ca732de61665f1aeb929ccb49a161af7)))))))
(br 88
(br 95
(br 121
(k 7 11 0x32c43c4488a069d031d97459191b24745246898f798b1e22232a2c448ea8423f239bc0d3a7525e89a4688a16284cba38a389d91a84cb2464c627117b8b911e5c9478da5c4b4e69d8fa5412343a858ec524696a2607b1e47d86cb5ee40e5e42c4b68ea132d039b89b89512a619690d23e73590cb4de464e68e7d4749cc463eb5)
(br 127
(br 76
(k 5 8 0xd312a465a6af0a2a7506599a71111625445c76462753759c7c2bc8b4a98b03)
(br 67
(k 7 12 0x23a8b09a4a9cc3d8e629c8cb32562544aa2c55612b523a41a7686598aaa332f69c440c239ad485b4cf60958fc8c8c91d3166e1552a7328e85b4ccea1232958539ecaba0cbb919234dda6af0b512a41a744a9069babd1e2ec7545446a329533c0c5d881abc959038faed2a48ca3cac398610c2539193181c7d6acb)
(br 58
(k 7 11 0x8b25c4d29c950a727a978cc0c25c77b4cf647a8495a066992b4e463cf646af147958a791b2c958618ca3e81955578af222509cc95a330312e5095ed333903284af47839c7c4194e7bcac5398f2365e0c4592e1171f40d3a22c8357826f03399a69707334e222749581a2cce2569bc0ca10a641abd1e29c57a559614231cbb6589757c8c2da6e73095a5d5e8326e86b4cf75f)
(k 6 8 0x22c8f08326e389ed8a46a5c47d0345935474bb4790341a742ed1e2064b458972ecd33d87bb2d0695))))
(br 133
(k 6 9 0x45b1c6397222e725dabc2d58f1124e9b869c6d23578aa9d429ad62226e1065343ad65b0d11e638a726e5395e29d8e7b3a8b54f8639ed771f)
(br 145
(br 67
(k 7 11 0x8fcdca728a86a7a81814d6b0d12a9d08b1cc53ab8f6c78f9342d45a92a673991e51c89c7d8e14747ccf1d4ea841d4a6339160f236b14f629c4ed1d062268fa7576af1152ed6a0678fad4bb478a3ad58ecb)
(k 7 12 0x459069508f5091f8195e9d15e6586296b37509ec509969f0c723c47543375a847a858a26ea113e5d99657ae42bc978fa3d2a2068f91d5095e6723a8f4e84ac7c31ec623d3aa116a4a93aaf172a398ecbb898c23d422755e21b4729cc765820d5e39a9c8f14257a76be32d3e284cb11eaf196579c44b8a2a5d42659152848f0969757cdcf6750b98fa0623cc75095e20657d1457cd457c553a99))
(k 6 9 0x226456a6b526a8aa649a8d33aa2a2858a2856ac723e81a3c578ef44e22176b912e5cb1c5cc4e3e7b23e9687d23f715a91f284cb4a92d12a31cea8aa8f110955c96689c7e5e9f)))))
(br 105
(br 119
(br 79
(k 5 6 0x45c8ba14cd2744d42bd54c245e2b1b22e438873387d232856688745d96ff)
(br 142
(k 6 10 0x54cff57ad4cb1553a92a2745095e4999c63b2d6a66d1c32e8650d394dd4245d373fcc7aac547f98e4ac4b947374989524c9728d5ec5)
(k 7 11 0x24c31e5f1b45c88a328b9378abfc898ff4be2a8b9171971525e274c791c44eb4722621c5a9427591862cf4628671fd43378b91310e4c89729ca11f4eb236388895e65c5465a7b177fce48894e1114186751abc88a5c889966f8b9112bc33a848b9318cb2c9d4391722a88a324667644519438a13162e8127433498aaa8533ae5272b)))
(br 127
(k 5 7 0x11708c9ee2eaf2468b91d8ca6c8c94220c8ba329f42acc9c8854f91d27e32cb)
(br 123
(k 7 10 0x53a2f0d2327527644e1608596c35198ba5e83053a14cb3789dcfd2f32d0e19c97a0c91a2ea710e51cfecb49cac1fe2e22e534939597c959967f868215967f1372f8cbcc868cd11759a7479a770d9594546451d23a2a8424745464ea0a18ba47454650a5ac46269f)
(br 99
(k 6 9 0xf39bc2c65c8c4b54e20ca724e6e24c9f65c5c4fa4629ccb8b8a7246cb79c6432cde57a164e49bc762e10a4c92f1128427506af978b503ecbd068532d3f13)
(k 7 10 0x6f085408de799fca2973130f3428e620462a4cf39b8f35cc643792627a6f24e5625a6f1fccd9c8931fde70d049a1465ce61a0c59ba1b398989d106810b9aa9158698a6f12e173474199663097a0d0a5a8a762a4e56af0cba2859a048894d1c68f1b2765615e508cd215964f53388d162632c2cca766996751594456627a88d14cd5391b13da2a05968522653ad61a9f)))))
(br 90
(br 99
(br 101
(k 6 8 0x4191f17116ff11647bcc48e3e7b92d1ff314768e8722e45caa9d64648d3779a9c919de8991d10f238f93f23b3b08343cc63222e8307d8fc766e93)
(k 7 11 0x93048e3e49c74f39ba3c246873ce3245cf351cf712319d0e8b91979a4e6e8326e1d64648c46cb5e61ec49a46670579ee467527e3e07b9dbfc9191f9d842b36869f2a23c91b1d05f9bbce32a71174197625e834f8a12bca71175388741a4c9f3393f27d2f79c4c2850653891a2c3aa0dfe4393b11e41a1c4194d4ee3b3725e9da3a5dc6526ef))
(br 101
(br 127
(k 7 9 0x4dc47e724e51d9bc5c46506f70678f947818f741abc2732323b378b89b9cd0315d46c8ceaa7033ce63e40c931ee83959470aa24ccf1f8e89320ca99271d40e6e2062985311a95338955dc7c50ddf15918cd5453120cbb075206a230c763287)
(k 7 12 0x1374ec3ac8c8691940d1d9bbcc48d093361a3cc0cef3ac905092329cb351d9bc5c10e31cdc3ac36462328f46c8aa730d22a18c83a382849531d1ea618d47378babc2568f23e86a1e7623c86cb44ce1b198b896c349bc7c9ba9c267598ca3de6f712323218c939bc5d1e22e8ecdd1909b99e2e2328a99e4641a3d0eef))
(br 87
(br 155
(k 7 11 0x6309b3e9ec23ea625c745391e4d89b29d1312c4dd4ca3a629cc0cf67504bc5d365344e6128ec5d26670c64242c9f4f610e51c8cd652f3abfc4ba2a42bdc968322e4e5158e897ce43ec54ce0ba204df1721d06a3)
(k 7 12 0x1532151715b8bc3451c7c1395192b1722af71eea79586723c338eaa78f90d2762613a8d91f7f99ca3126318acce62e43a3ddf2311b4a94e0c643c8d3b778a7cbd5308f20e5f4d7b9534362e0a741cedff19))
(k 6 9 0x10d1371309daf8870eb0d4d90648c154f69520d1ef70ea4392b2631947d3610e8b841d2deea8cac21d2b1f47bfc27d194e91724d1e19dfeef))))
(br 140
(br 99
(br 98
(k 6 9 0x40954790f2a10a7919fe2268750ab44789353bcc8b8a7919e67f88ba3c4cbfe061bcff21d425791d29e97bcd2683)
(k 7 12 0xbb25c2cccb2468f5d8b332c81a2265a3de68d08d25dfe24c7b166ff5d9134f89f0f64f89d2bbfc978bb9198cab8f67f89f53c5d0628459a26971e491a2249a0c22c79939459ba9de61119da2e234977f87991d543d89d7faec53a7e3e13e799844795a515e68d145799e4a2a269ba2e56cef979451df559184ccc5fe837ba14275765688513abb1fead4b8236857fcecb8885aac8c554b942cbd0715))
(br 87
(k 6 9 0x7bd15034551d0ff42a7c8b9eebb28a8a8ff454bb4a881bfd8a17251646f708aced4e7bbfc5a479a29731742a0c544ea1562a2a26723d2a23f2b1fe77a3ebb428a89173fe8b2b0ff3cc758a97)
(br 93
(br 123
(k 6 10 0x28a8f0b37f84aea6ff1274ae8b1729637cbcaaa8b2347a3423e469792f48c65a1dfe830da1424451b452a89d15530c447fc7cea47c98a3eaa91f112852a1022e52691cac59bfd0a97)
(k 7 12 0x215669711725c9f2a9535451e1549524c8522e49a357222e930b2a8a558b9269727d3aef131514b1cf4ce0b340e4e1562e4f90e47cef4bcf459a5620ddf454e89d2541972324c2acee2e40c4ab2d0e8d0aa2cc93173034e8674aa5ea2ff))
(k 7 11 0x9327c628854bbcc1e7452e50a6689d33450954a2a153f1722240897102878b841a1526215451732f4f8a2a7450906851113a9592e54542a5de6f708aa0d1e4f8a70ad9d92628af742a0d9a15a550f730a0647555264b627a9b9372aab54275126c515551656854bbfc468ef3dc4fc5d0a45cef3dc53bfc4793721dfe7ba0d9acb))))
(br 145
(br 99
(k 7 11 0x10b553a95a79a9c29d0a49c4c5562231526ef03fca614cf6ad778755386347c7c4f555514ea08fa296144e3a9d8a88984fc7d96779f45399677cc42ed96538f713ebb29e261974777d150a29c53c7c10f573ccbe57c4c988618ebbd8aa1196126a7126cb8f9de1268fbbe5e4748fcbe6a1768f05f79a9ca3976cb0be53c4c88842a0dee1eccba3bbe8a8d)
(k 7 11 0x4aa8425e5621c47a84212855c88d4aa5e3eff14241893106850994aa851e1429f8989b12a8f8fbdc21d1722ecd5381d6aa9ea9c8b84ad450ebb7f88d2151545c8722e43b35decb11e5c88344c23e7bcae5a20c63aaae50a14f311ac5cc7c8f4a87527a830ff41a143bcd64d8755393d419ec18cea8f6294527ac50cb3be8a32d2a23a7b62a044386321d2a20c98a3a9c9d58a8f27542af))
(br 150
(k 7 10 0xaf31c9f04facccb7b94e257171771f578659664f29c53c7d8e850f75d9172071f57a5415e4cd668515e958b91b05cd550a4ac5dee1473cd8e31c41abcb317257a9e2e2ec8bacc79a9dee85868550b33ce6e177175c9173cd4e851175da563e97)
(k 7 10 0x2744ec7c979e6f70aa5153a11f25a5c56a1d0aff13b7b9de29e2ecb040a162e51c8f10622f39474f6816284f62e8aa0c8ac0dfeaf11e599478b862ce48e90717378216728e9398aa04419974743841a3a36b152621453b15e6c7)))))))
(br 79
(br 90
(br 123
(br 58
(k 7 10 0x11ebb05f49acc23e928ab4caf1de89885455064ac23f2f79c656651cf348d7f1b17e1369348e3e4c441b0626c72628f8a724e5f8af958a1a1a0e322ecaf11ed32fcab91fa1ace4aff0bf29c833d8b3479330af95a4ca0acc5fa0c99a56d3b88832bc3dafc4ee4a95b4cd24ac4adfe832563ce8699a9e330d)
(br 78
(k 7 12 0x24ca1a92b32fc2ba923bc3ed7d49abb4c418ef1de8f6990d25af3598b320d7f4b0a2524c611179d0c8bd243ccb65fd34a0a935f1829790db89e74b59c9c4a9722ccaf48c54204ad59a5c2c9022868f17e46686773bcae44c88c64408a73dc7ebe1225d0ee59a0692bb)
(br 138
(k 6 10 0x5c52f1a69a99a23d72950b38d9fe63877cbc479e59a11fafaccaf3fd225d14e499064ad662bd2a10677d0d2b978878c8ef4ac77a56cd69a049194644c2e5371f172ef499762471f44d8e435a669)
(br 48
(k 7 9 0x1f477a5e851fe5f9a6951e65c91f7f895b4e1a21489a0d8e691fe47d8e29c4291e439e68386a3489849c4e624ee1a29a59a4e324651746c34c365a2e4ff43449a46c70c64d5e6bf0fa46896c5cf340ace3f511139aa5a31cb93047f9a64a1667d204c708741bfe3365)
(br 168
(k 6 9 0x11347c40c64205666388fb1c234815cacd274b15a5f966970ef9d8b38f90d23223e3ec7102b349b343492214e898ee5918e7f9a51a44d1f0b349c648cc3502bb)
(k 7 11 0x1e429dfe47d8e6923e49e4ac111740893a66b33e88fd2d436392b50dff190fa4289690f7d0674a8ff48d3447d133d94b34d5f21cce44d1f79cd4d223ef30ce59c6cff29a96ae4a1a268fb1d1a0913048fa8669929438cbfc50e32898791f4858fb1eca4d))))))
(br 93
(br 78
(k 7 10 0x53c7ca30a393a563ce3ebf0ff47d0e23491a3d7e51c64234d61ad7e1d481599133bcbf3b82fcee49969525598fc94174eeb9146ef47cbc5f8ff11f1795a26778919dc3985b4398445cf3aba4e918f8a23bc79c7d0295)
(br 168
(k 6 10 0x226c716653e1a07b539a459a4e562cd0d89c5c2cc9549bfc3b9223a89328c8f40bbc47833a9c478ceb94682ce2e7990e3506728c722a9948cc35021e277172468d216d0317069789337fa1d2b1f)
(k 7 12 0x47c3b91f5f9ec3ba8c46881b2899bfcf13a93347c468a4c5d02b904aa862e44d15143177788d10e79a063ef1097c4e8e21453a3435a063ec70cd5397effb199c7785fc2e3e28c958b8bf868bf10e2357f1f63cb4639fe215de12d33a34a5d363e21469b291352ceb09)))
(br 83
(k 7 8 0x466668fc4c8f899c5c8dbfe32cd0c13aa2e799132322347591c7d9ac7095a542161acd44e2e0cd91a3c4ed9a8ac6dded311f11f7f9ed0e0738fb047fa3e7b3a8b93c4309e25c9ec2e49a23749349cde6bf)
(br 78
(k 7 9 0x4bc60c4cff2267f83ba3dded3119899deaf12f5992d24f255f89524e78cbe270b0a323292cbd668987724c8f2bdde1df115fc544b9e21642cc554648c931266b44d8e17319226f121b4b25d6625cf10874a83bc8d8273226a4acca305c92b57399e24bbcd7f1f)
(k 7 11 0x87334bf18e5997f1f1a65788fa3c9b63893c7ca15fc9449d7e578772fde248c50878c8d3635cbc508d6c163c4c45d6625e304d6c7899172bcc70cd7fa2eb3086906d325eb38bcad13047b35a6ef8a87f90278a551322ea30f14568e44d2e25e2eb917289823573196688f2e69644ccd4bacc52d369286b3357222a9b89b1e3e93)))))
(br 95
(br 78
(br 143
(k 6 11 0x48a9c4b84cae52d5d9e24b45cbc5826bcd4a385188ca64c6b9978265732f46647152ae9f93221cacbcc5d92e99968a3a4699a5859bfd4725ef378c943a88d975e621c5112275051176aef35d94695)
(k 7 11 0x6bc4d1b4bc97a36ff25e5064a6bc2c4bca3c9d235d88dbcc79933237b90d17693c96172d0e62af2f5d8a1a261d49591aee8e287272868d85192b3189d1c55d3f98a36f30f35c4b89e68d264989d68b237b8899e65dcd49585869a8691bbe2b11))
(br 74
(k 7 10 0x35c3ccb90baf151c7c47d463ac2c51891ae4ff3188f2e4a2a6b1b798993cd1234ceaf71233cd8232d226987fd0c508c18f9d446cc18fbcce6a70d25083a9332323e7bbcd1e4bc96d1d1f1e6731498f889cbd0ba6891bdc88a6b1f799dd722272f0ba9a828932a344e8f1f7884c9422ae8765c8dfebb)
(k 7 11 0x28c173233ccc78fa9c4465e7f843bfea20c72b48c5099713a3860b2cb90aa5c833b2cb960cd48e933258faec918993ce362e535247258f8609d6222be672647facd42f721a2e63e14e89973111731f9a8ff24e97899a3cb42b8754cc7e4b0b078ae63e7b8779723fd968d0891363e995d88d244893288908765a448f8fa1731f2aa662a47ccb1fe3cd13182a78f8ff65a442ec86c2e2244ca78fa64eacd)))
(br 105
(k 7 12 0x4e92af70ef438737b877a2e425ef6f0d78ebc52a1d48da559aa70d78592a35d3aaf22a4be162269ea144891a42b341ae858688d9d64b0b0ba4c99b151114c91b10bac8fb2f42899c4c48cf52f2e895c55469d8b84e99b1524b0b7f89d13a44c42d7e1b331130cd8894542c366695c5c8888ca15114ecbc49519a1bfdeeb3)
(br 120
(br 93
(br 74
(k 7 13 0x1190a1408af22aa1919272b10b50c4c1271911f1795855e329ea2b2365bfc99a324be2a89899927574ec52e8e99cb62eef196469635091322ea322e933cc8e455254d4608cb1dcaa1dccb0aa6933a3430a2a9ea86461233cd0f670cd1a4ea2e5323b90e79d5c0ce7526646a70aa974ff206664e62649915123259193979c5cb606b0d7593899723246658ce3dc4ca33cd2f1f)
(k 7 11 0x21a2e4a795a2717196ff22644e7aef1de2e4c18fcd4979fe21e8e12389d3cb090f4718e9d90e5862f4b8f8ff1478fc4e7b25256899fe44d494f4438b997cd44f632173514f65f150b9155820b64b9ae5f258f86b22ea325f1377a742e4cb8f9de32877b04eacd))
(br 89
(k 6 8 0xa39d879a74cd53c7c28e3e226850cd2766b1f79b5c42913858cd21427697258f89d14542a8e2b1708f32e7a0ca42c7d9aff)
(k 7 11 0x8e8ac96ca38fa74126953362e47e2623e9ea55e6a70ee4994e33416e4a9d0c1498514ea563e0a3255269d8aae419a752558212ab9455de182934546099a3348791a9dfecb10b6692f0919d6270b568ad21485a46750cb5693142c4c89a1648e3ecd53b1c32d2a8994618295499250a328a553a4acff45d2f065c7d2a4ec8c93196a324a9591f31e4635c42b1e5f138a8519724ac7c8b8919d48563c4e16af)))
(br 140
(br 93
(br 70
(k 7 11 0x4da272f3bc799574462691c5c428ce48d1e48d96ff0b34ad130ea21cb32ab2c958b89312b6690e48d2acb7fd4495a26555961e68f4a89d984c12e49d77ccc29c8e932ff31cb9aa8ff4ac7c2563e4be863fe562267728691a3cef2b8a31de2563e6b0655cacc3390aa7af859bfca2a747fa46538854d93532f7)
(k 6 9 0x514ff22e7b9632aaa2a7b237fa54166a17b88566817cea5154b42acc871ad3a1e69d1e6b93fd2a97))
(br 123
(k 7 10 0xa2bcc4189d06549a228d79ae413a8d5c9133cd2310a8d0854565e918f389a0d5ac711521506274954babc99945898a72e63e21447a4e5608395c6c4e91ab997897146488934ba3457e4e4469612688d2d061f4651552e9d0c251497055aca0d3a8579855e4a429328d13a6691b11bb1cad4342a0c1331f0751869285a1a5dfeb3)
(k 7 11 0x2eae4af04b90b2f6b9450ba858bacc1d4cd19a85599de10acd6b82762e49dfeb304899b1719aff599d4959ea9c5c966538c12bc8d9fe25d9653accea32caf19a5393ab3428b92bd2b1f1de7f841bfc53c8d8e35c2758e6ba0d7214697b5c25e7610a979799aff5991f48c4e97263cbc32e7697bfd5f15)))
(br 145
(br 93
(k 7 11 0x1326b3357226ab90e2ff4ac7c4283b8d7454e88ec7caf4ac4c47d2acb18e9789929ca2c4dee1ee8f25623b6111d30d553d8f996ff4aa84425ee0f745e5b254d90d538a723ca8bfc11f254cbde560a14cd1453b1c638afa9c772868af7899333fd9618ea7182cb2e4348b9978f760cd42763a1fe63d8cf73049d4cc9426572474136a2997fa563e8d)
(k 6 10 0x2128da5e2e7fab419a4ac5c5199a4ac7d2eb929c2862647d137b93a3dc46b3572085899ee66a354ec711f44ccb638f70d69d2544ab2d2eaf))
(k 7 10 0xaf11b8f888902857bacc2562e11142acdee3de1abb15a1ae41bdcbb29d0ac7095c5d6631c4e9265192ab90498a33fc5e1a8dace3e21a88b5c9a9022b479a74ca45d0d12640c6d0ab37b8c70b37bae48698e8528a3bc79c7e5e438ef1dc933cc4ae8a97acdee9d1de1eca35ca557697)))))))
(br 95
(k 7 12 0x4e6aaa892aa309551b344b8a34aa9c519032554e2061e31f4aa8ccd448a71a663a84eb0b0f131d4281851d2af11354692ab98faec1d622227110a8a5e6f1f9a91f9299a334bb4abdc29c964d489d16228f81dca39ac7de226a98c44928879ac7d7642d1f81a7498a369ba3e2848cc0c28e6f1f3791b12b4c61a8da845d9471fa390328481a74818a8c349d8fa8e46c5)
(br 99
(k 6 10 0x2a31325e899e269c2c15197a4d665389b9af2f07f53c4d4269b148988d27428a9d539668510ac58c88514ec55088ca9da6f7)
(k 7 10 0x5d98aa31235d98b1311a62a2613b23284970eabaa261a5234abc5771f14e479422a31f4b88f2a31f26e40a8424e5e25cc58f83ac451f195991945c53b049286f23e32b969bdc4e8955384493a53bc412f4ec65ee85b4d72089275139b91378c7c4665e25c9acde3ef7598a3032a8e6ea111753b4d8ad7))))))))))
(br 102
(br 121
(br 95
(br 98
(k 7 11 0x10f47c26e694492aa311f43435e3b0323e5044e4ae8d9b9aef509d46caba83371be3e1412ecde1a7751a6487a0624642e3737272899378da472f26a91c3dea1fc8707d3393d388ee811399ba4644e6a8d0de918ce4fdae26a86d04ee9910f3b93727ed72789cc7443cd6ae958faac80a1a1e30d3b91d818490eec101825b43d5e1e89cd4305514e51a4e4cb1d2d2a8a7278c363ea5)
(br 133
(br 150
(k 6 8 0x4065ec70a541bdc2968e97b5c528f106b52c0495a3859a74ab6bc7c1dd46254b55e88d275562f45b1dc2d8ee7f10d3fb054a4a4ab0831de1aa51468914a7aa753337)
(k 7 11 0xf74fcbd4bc8194b2926e4e4a3aaa9b9e33f4a94b1f0f70a55ecde361ae7ba6ea59484e512274b5a0c049fae45594a29533378fc349b9378da221e49d3c48735c558b935d3e1c4c327d3a1143bcc5334117287a6e1c49978a463f351399789f89987a74102a33bae4439aeab136264469323ba75464e557378f9371ae9bce461cfe525544ed1cc7135559314ecde36f5))
(br 123
(k 7 11 0x9d16628b110ea4456b0d4daf488a5a86a6a9911f80a261234c62680d162216a4ac7c8fa1a4b63691af4247453a92d4a8a1cb56b114d9112570d6989543426c46a45418fc4c57e26504958fc466a9f15f8f9358789b48c9ec7e224444451b3d1973589857e3e6999494a6a88ad46b95f20cfe8884ad067f4ccb61aa5)
(br 128
(k 7 12 0x4eaf42063eab12f8e897cb63ea51ea12e2ce6f2d8d8528ab7acb63e24623cabaacbc5a8abaac7e3a25c5295625d673722213a9f2aca58eb5c2ae728e8ab96c7ebe8d052c7d2e47c8da5abda38f5206a511d4b51b59a1a4b63e47c226730da8af66e4bc35a8f2325a3d4a5a8c7dae9b10d5e9aed3)
(br 93
(k 6 9 0x55a8e4f65b0f0b932e1f0d11a4b8f5a389963c4c4492a4d93544c5c93b114690d11a2353f57035a7e6a7aa5c7a92a874c888a344aa1c4e92a469579a9dd571f)
(k 7 12 0x9b94b2d21f03226f509fa064de1e78d0c29607518e8a50a578a6f03969132e61a28c51b0c5261e8683892b0f78a941dd46999a89b09bbc63a4dc7196a943c44fc752da1a544c886d052da892dafbd4609325ca225042acae6b8ef3f898c1264a3c4cb90715593e9587cd53b1f))))))
(br 107
(br 85
(br 98
(k 7 10 0x1239fa5e8588d8b891d3c8bcfe1a0cec726ea0a2c1cc8b2fcfe2693135939238695111a4c899869e4389412fa762ef521a9f9391273f0e256a2cca54439cfc234e256a2c9e2a23c93c43cfe4626a9cc35e219c9a9c438a742047922e1aad1139a88122c7786a66831f)
(br 133
(k 6 9 0xbd0def52731f26a888750ce45cd41c57a4cbd5264d53b412227ab4c49d3e9785e9c4992b415ce2569329d2c63f2d)
(k 7 9 0x26cd3435130678b9360e33f2ce6a44e4f1f17a265337aa1a8995144c1c5370d8fa7449a1a899338889b21b558f9314b50d2668fc45eab123a4b459963398f91f48d2d8891d27e5365a9cc7c91a5b114d8bd444f523a88cb44fd39aa9397a8953d4a596c7ce20ea7ac443a92a7ac8da701)))
(br 105
(k 7 9 0x7f27d1125a4fc348690d6292780a8cb907bc353621680a747b92380c353ebd2162f4a30713f8be932929f8b880d14b9888315264ad234297c889464b838cad17499fc20ca54997a1f48388888a467d2168342a7e1ab1)
(k 7 14 0x126b11034053a2028f58a6c47c4e90a5f22280a3d62a32268089d5e8405825b275729f04ea7d722757a4bc9f1371f58849ac4bd0655897b1f16214ac780c44404b13debe2949b4d63f0d96a5c27e262956645d134353a2949f28c4d53eb910a9a9372341dc714e89dc75354e52d25aa8cdcfe5b09dab9bd4ab38f9351268fc358af1)))
(br 99
(br 137
(k 7 11 0x4bc2c5062ecb165a341029a9fdea202711330b06f19c4f41b152624cc5918a8d142b622978569dd77350714ebd44e89949b1682ab01266f9bacd4a31459a4d5622249c7bcd6826b10a809ee834fad4598cb24d7685852a4d8af1)
(k 6 10 0x1233c42964e81ad42d603111ef0d0c580855b147f86880a947a91ab110d62ad51f3721a4be0212d93c056a07f24e9f172164750d3fcdc8591b0a596c2e032f55862c5de2b3202246711fe1acb))
(br 123
(br 105
(k 6 9 0x9717a7f16a5ea7c5a91e65c040be3fa4c3fa6c975881fe5a9b23c5a9824b91ecb5290123c8317a47842ad4c141cad3f0d)
(br 101
(k 6 8 0x10d0ad2961b1f08fcb62e8991f8884dca0c7d0e47a6e1ab5162528a54b84baccfe2951a5152d0b55e96252c353630c47a966b0f)
(br 97
(k 5 9 0xb314a26a7159c7c388274b109f3fab4a5a1cb5061fc9f25e3f0f)
(k 7 10 0x23e9f09f8fa6c8f12d8f935516269713621c4aa5c2551a2566a9f8f88d4d446a6a9f89c3c4b51e26e1a2e496a3c4d53662c363e08d359369f89ad4206368b89f2f61a8890d4b48694540a2223f139aa7c4f92ebd2260a7cd65b0d41a961e4450d21e8fa1c3a9068f10a88840c4e6a2371f15157e37019692908385cb4214c33586a7d6ab3))))
(br 135
(br 75
(k 6 9 0x2cc4792921a11a857ad1d66b102653a96bd68609986cb5960e24683bd1d7a7aa7626bb13e6189b2347117a7f598468e21e4feb3588f14343baac4a8718687755cb5762ac4fa54c323a78acd3b1f)
(k 7 10 0x1fd2710d204f2cb196d319689ca44d935658b32869b11e2e51acb7a89aa532789aec262969398dd6c832e5670b11a2359642cabcd42e61630446a443052b579aaecee42c9ad2455e6a61a550e2cd430ab9ac4c2ac9d55d110ee815da549aae64f1f))
(k 7 10 0x32c1eb13469133d5361762bebb7aa35972310b216f5598bb44523898889d4f548c7a92b2d8faac26d279489cc352d858b34344dc7c2356648d37135dad425a98ace16958a5a4d0b10d4c52691aee2613986c4cb910b96a5496ace3ef10b52c65608586ac596d3))))))
(br 101
(br 79
(br 105
(k 7 11 0x45c4c50d8baf422e77c6d0d07f77bfd7b1504b6361d653475990d5e88daf5de129a3c6d3b046c76aa43d2346d0a8aaf5ff0114760832ca43b8fe47ced6646d0d11b4352246d0d42ace2ea71292ce8e13b59a147f53851e2a87ca51b779154a4328fa194f24650b45115223333c853c650b0d8b91d28621cfb150ce43c048bc3459c65feb1)
(br 140
(k 7 13 0x1768f90187849ae4bb77a5c47d4a5d8c32ccb10c159aee1e28c2e52e25e769330dde48cc320cb314a2cd1a6b2c411b2947d4d33a4c3191a49966bb7fd5c30d7e7888d0f23c4fec38794d4ed3f50c3c5867f1668d7fa9c444879183c92e9310a3cc8e3e194852945697e41c565e0855d94353c8c9315a58a0dfec710a1d456a14a510a4aaed2e12eb329c4a87facd234ceaa53491a1cb3a2aed1b17)
(br 119
(k 6 10 0x1271b23715176534f549c5c3060208580c6cad0998aae52f23091c6e0251d1b236ff48e2abf1238fbc445cb61768f246b946deb0f)
(br 70
(k 7 11 0x17648d4eff13d2cd4f0f14e43ca2c8d7717044577238b85caee1ef5097bc523638f58b86094f3d14f2987c4c9c9828897e788b19835f879131ff231fef125278c3e3a48c9197263c5e5a44c91bfc2e4c12d9670f9ac7c123aac7cf55f83063b237f896a8b5f145afacc5ca8a969398dbd61f01)
(k 7 11 0xff0798a87fa5576bf07759879588775dc3c4351378880bfc8688fa5b0d3cd1ca71324b5723ca5c8a8792cc58bd68e166792532d4b8f153cd61e7f0a7b18bb7a82e5eb474191f43c809772f0670f533d0479a3c4c808c75d8c753c8d7e12f63c4c53c3c13d53a553591c7de29b)))))
(br 97
(br 119
(k 6 8 0x1013c480afc4051e24cde41937107013dd7ea51153fd061fc4051532a4df678ab44dd1e8784566e8727e26f153ca3df6b1)
(br 140
(k 7 12 0x1fc20d4a45d62ff09752afc29485478991e457e571b8f88515b3d7f842cf45289996a36972028a88b9fe951d67a79879151d49908d9c522a508e3fd1b8fa557ea71264d4ea22e950931bc86a36752652e264755fa454e1328358887a3e9712e1c522bf5288b932a70fe29b377fa0d5af7)
(k 7 11 0x7fc04b10bf8f88ea5a3fe573d11e37c7d0187a9c868978fbdc8688fa7aa7878b129dfe47c4bc3dee4548f9eea511b3fe3ea75fcd43c5fe47dee22a80c7c4a44cc363ea75f84cafc973dc1e6761e656a70b34b867304789fe79538a712eb37bd0e1e7f)))
(br 88
(br 99
(k 7 10 0x932aa3fe6b1f3bc32911528214e24ed2f534ca935d8456467fa647793f3be464565e2644ca15fe9341c644544591e4550f2345c8ea2a9abfd3211a8722e8f52bec23e8c9df1d4051e2467fa354e47c89a3e8d079478428f32f3fd0719101456468cbbd26b5)
(br 83
(k 7 11 0x1231ec8c8b39abfc2aa6523a8f8b9354f47baa281d0d1b7f86f23c4d65240d1f1f2728e91b4e602ff9186f0a32ce33170a1cf60612d66ff87a3429a88a3c8724e2e4ed437f923139448eb174d8672371f2470f246164678ba3c8ca6a5563aff46ad48690d8789328a8c8872161a6f43e2ed3)
(br 119
(k 7 11 0x26e7d8a85cc55f63de32930d32328ea2afb49bfc1292662b233fc4643cc550633a4e6e1271943dee23632a8cbb1265d91b51a347911f4554654d233189b99d26b58ba3c34c5a9a6ff8e88ead428e7226ca3a2b4e2e28cff12345cce7ba3c7fbec0fb9ba4cca4bdfed38a9293fc429468f0ca24ca347d363287)
(br 123
(k 7 9 0x328653fd0612b3ec547fc35a6931262230d4d832cbc2cd06ff8c8979ff1545c979ff1907fa0d264dc35a68711b45d1146880cbd360997fd0e1e18cb320c809769317349832a4d7687c5c4188522e8d20d260ea834cbfe328f)
(k 7 9 0x3c8933f91afb0c2a88834c8a2c443890656d5d271923a809374be2a45e7213f86a32832470149b4c4d5f63f8919f68721e8ecdc24e7b174682b90e8513d9fa366116a41d441e50e19e2e9308d156a2515153ca66328f)))))
(br 94
(br 119
(k 7 9 0x1a69348d1712691849c6e2e1bc8fa032310a474f5808731123e9262a934bad46996a3fc4190f013dd7e0e6f74b91d45433bec8ab4c9749a945d91f0ef1b0e625cd35cc5425c652e65a456360cb2969c5d26a3)
(k 7 12 0x4da244365abb1fc4982147578a6c969e28d9192d2624a63e86a36b5081cb52394a368d8b88d0f146c8c48d36a19ee1ea711b80a1a24e3e8788fa3686a6d6a45d0144c1fd2657d2f0d69bdc5ca0222b2f2071f4391f12e43c044d91f46a9e46bf0bf21a5fb4d4a256bf12af109ec7de27f1432aa91d463a09199e72a8c763e23b5580a354eff))
(br 83
(k 7 10 0x24610f1f7fafc3de2e47d0f45ca1a22ff5a87b122ff0ff60a1d7f190878758fc8c8fa1b175a8639ec875fa6c2fcc7918f72fc49c7d0f9d91f439014d53d28a8e8675f91943d67290b2877f91f23e8ca735523287ace2e8d095c35ee8790f2528993d869be2ed3)
(br 123
(k 7 11 0x8f6096610eb37fc6447a1e23c48906ff43d668d1178c90e25f19232ef49a5c0918ccbcff4387fc647fc34868ff8ca3d82d3088c051e11f2f2329b9d44651f97ca4469a677ced260eeb326a1d63269a3dfe25c49a3c4651eb38b84b657172c3151a6b0c347f9019787fa0d231908ca5b0130c450eb50da4ad5331919699194ad06bf)
(br 73
(k 6 8 0x2d494a028d16a405822d4c143c644788f60b4c195f64547da3f1b4b91d23a3fd6143c0411287b0c556aef11f23e8d2028fa6c30a0248c648a92d11f2380bbd6ac7)
(k 7 10 0x15e3e43ad48b90e2c297a1e2aef09b3bc4e5fe5853943c7d6ac70ef11f3731c77a1e4615cc723e5e25e41bbdfe06333bfc1cc638a8ff4be06878fafc3a9de51c9789b3be8e7b5f85f8eb23638570c14664681c7c4663e2d48192d8fafe5ec7161918b52b4c116a5fb1e5eef4385a9668f035bbd06bf31c2fc8aad5de4751a2cc2fcb3306ae6b8ca1dff01))))))))
(br 96
(br 85
(br 95
(br 98
(k 6 10 0x4048094f0d202294998c9010e7190fe539770d9d9dc43e3255ca78ec0c4de46979234d64ef523a43c48eae7fc769249e262ae7fc7440c3e6e236021169d2654f1f)
(br 83
(k 6 8 0x23e48d358dbd48f91f8d9d49911f3a90d11b3ac7e6a47dea9d13d8c88dc66aa23719a1893a175d46e1a1cc91a86871fe3ea5)
(k 7 10 0x10344d0d26eaba364f8a348e1e1dc11d4a718ec7c2a88fc3d3a43c9c922419fd4a4d4ea4e4244999a9d4939354b61e9d7ac2c7a91111b1b3a91f5cc20c8d3bc6d4b0125e4d63e4050d3d481a871f4388d4644a61f350aa4d4e24d51b1fab8204ee88d141561a89cd44193248d3548bd64ebb)))
(br 83
(k 7 11 0x3ad54a5315130ad62847b0cad52c342765af50969ea916998a0de754d447a1a4f437c0686a53d58629488a17353155b0f062cde3a514a522335316322f48cc461aff1220e450d867f11d4887fd0cfe30cad46e33553a8772b48d93d555861fc47569d66a24d234d51b264968719aa75ea2728da867323ca19fd4a1fc872949906947ab58b1f)
(k 7 9 0x226bb04eacdeb0b1453a89d7ac0420487598ef1f07aa75663d6262aa753d63f171190ef1f4041d5262b60262a1d6647c0eb5524f358faec5d9453a87f52c049b88ea4eb62b4bb24e1a5253b808bb4051d8fb151eff)))
(br 97
(br 83
(br 105
(k 6 11 0x223192230d10d34895a96224f52903c9d4519ecac4f6770d429231071b4adeb0f0b21665629488a368586c5c4d4a1cb4232753d67a8f10b2987a2eef)
(k 7 11 0x85444ef06f8d885c65017f8751eb011233acf51e1d434a224357aa525242d3d4a6322748f1c61a853d49a93d4788f94bbd070f10f3fa6a27317868819d44d6165548f50e52a527a43cfe858c850e172d09a94391cf61e25b430d61be873d85a15def1))
(k 7 11 0x2ccd3106232bb1eb014790b1473ac05670f0f15982b48c8caa580bec3ed76f134d1eff23e24c9f11f20d3f0f59bdc0a33f88147aec5dbc4d38b8a1cb61612d5ea72a313a51a1c5695750d069f23e294f58083ccd5175da3e1e27c5da8c9aab43795a5191f176772153e2147752d5e32ef))
(br 79
(br 105
(br 83
(k 7 11 0x1170912162eb31e2d70d753d0b0d0b39491778a1a670b3948949de8578a1a0592dc5c8bacc274852db5c5291735d0b0d1fd5c23287ced234e9139493b86d0c2b8de2830d7b9de0b6ef87816daf5d09987bbe468f09d4193b1d5291eb0b8782149580cedde4362f1b)
(br 123
(k 6 10 0x1172528bbbd1346489c44899297784aa8b13445aebd1112050a274465274be2275202206268ca168a0ea42c6488c4e6ab315f55d0a10144cee4da157a12b9da0d4b0d)
(k 7 11 0x4ad0d12a86b5c7f9de43d1e1fe8bc64a2a6b13598ff45e1a12b1717b136b81034959c5cef052af626d799a744357e2150d44c87bd56646496bd449d5741c35af0b0f54e88f07f3bacd231670b09d59d1e1e129a3c3d2346dde145237553a933119a2c9d0ab37f8498dea3a7494a8b1312d86a530b11e4ac8daf01)))
(br 95
(br 122
(k 6 8 0x1238fa9ca3a3e4450d44e4e26c86c9e46bb13b4b64e4f52d26cef91c049394e29e1a29c418eb275c8811d487cd49792f93d048dcb53b0b)
(k 7 11 0x639ac4c8da26ef1660eb012ee5f1921e2373577945476023dca78688da3b0124f0d20253977193bcec8694e3bd0d5d8ef2468d2540c69d51a46a5808a1a96172d08ca2675286955d82764e9aa4713465ee2327508f21e324da94950a344cb3a2a36024f4276273513a52c36171110b554ea0995caec3ba748994e1cd72759a826e927313aa352889aec4d91a7328d2b1f))
(br 107
(k 6 10 0x44cf706b89a749ac2caac0432849a22b93a9234350a1d44ea1a595293525a4d4a53b8a549ca4499ee2ce034528a24d1f42e6ab946c6477853927298c891a9e1a27aa72529389849a47574be3ef1)
(br 89
(k 7 11 0xa28a5907357b89d24d132e62e8d13d9791e4f442d1444ceb357b8ff46c8553a161d47f91e8580935464358fea3c04a708531bdc9ea6a7ac2d063dd2b47c7ba0c444ea45cf795a3eb90bda2a6b131111fe85a2c051b0f13a7fa3e2349d3284351944e2e932325061a9ea6a9d2324353d85a9d0af1)
(k 7 10 0x4794e435372344c4a9131355ca1f1f3b9431731f4d851c3c5ea22898958fc8cd622f3328cb9a4d0f11f2d97280c8d1e8d21a43c4dc5e5645e261d44d8ee5c94f3510b9688d22e48ebe8c96e3a10bab96e6a958f90f09596c5c51c7ca2c4ddef1)))))
(br 94
(k 6 8 0x3dca3037a8ddebb04e90ed37bacc275062744e9ef0d69841c3c49bed7613ad359b5c5d96613a4d9df2327a7ac2d061fe85a1448cff4aaede2a7)
(br 95
(k 7 12 0x1fc3bb142348323e024fe3e2029d8891f29e06202f729c7bc44f72307740d1f629238087318cd37b87b53bfc466228f87523297cec81ca67a099889fc838684ea0c9b87b538836bca4418f63bcfe9928e6b98e5b0b2168fa0229c30c048f94e55d2f80c0c7e0d35398a80cecff25e96c2c85c0c81c7cb63fc97a0c245017f9ccee87)
(br 105
(k 6 11 0xe29362b5c45cc52228ba4dae22686c45ee9b1de3be2e43c6b8d7869be1643c9ea528ba1621f578c9431af5786a149e90f35c8f8c8d786c450e2373f1294ed116ba3d26a7)
(k 7 9 0x40442e1e42d2f8ca0c31493479024bd174ea3445d238f92f4992f45d8af11de21cef9192d3be1609e77c8c40e5286c2e320ea4a4f616d0e40cef37c8c49c5de2a71068f840d1f46a1e0210ef12344ed0e836287da468f47d26a3)))))))
(br 136
(br 105
(br 107
(k 7 11 0x1d9029f8694642cf75fa9427c7ba961a55af41d556b922643d3f27e464c5138b852a6c80a8c32927808a327e27454084b9475f1260ca8751cfc07f5f4eeae276833d9469f8684ca9c1ed0aa307b97a5c0e29725a8597a4d7226d014550b2169928d56b1)
(br 123
(k 7 11 0x5f8875992f47a9430d4e5fa642fcb34e9fe2ccb547a7c2cca7588adacc4ecc3ada86a71ec4cee29da3d3f0d09f53893d14ff598f615b9dad51f0108bac499538fe5f87b4d41f5625e95f598b14c8832d4bd2fcf7452e25162e16b173dc353f13)
(br 95
(k 6 10 0x4e9322b653a7e4e27e5e30cff7d829d3e1ac8329d872710f2f95c545a94a041a27274f93187a754644c29deb314cc2c478ada3d3a61893a757b01)
(k 7 10 0x9e957134ac598b3042ace8ab1899454f4ab8c32c67b0d2654e9f08f95a1626c3290ab3588a1a6c5aa3c4e91b4291eb3808a9a153509f4294b3d15661bd44f95627cab30e870116246d3e10a9d265872b53c3c2d60227c4fc644b92746d3f01099a74ab80a3d660b98aa0220d1d404418e33958a5df6ff))))
(br 95
(br 76
(br 138
(k 6 10 0x9692da189f30e6b0f13e1f45529c7f61c9c28f439794112350d3e7993bd4619357fbec5589d524712e4953183baad462ac9b918631fd871f)
(k 7 10 0x6bc343c87f1e63ea721aa2a6af726a44c4ac8c4b616abb2aec91855c4d0314e4f9e43d53f3f5d89c9ea4fe1a7f22c559135386baadea106ab29e1a7985842e8642e2691a7dee7528a44e6a48dea09f51987351434d61ef58f89abfca2a6a9f08ca0d4a43e6ac37b8a521a5da1f35097d1c3ca5f0fa0bd6169d))
(br 81
(k 7 11 0x2344692abb14ec3085cb51b9d90b3fa9452833a3e47d159392d6ba5576ab0ab4045ca1b0b3f88d53af48fa02a39018591f1158594546d1c8c881859dc5290147e2a2048d7a84089230cecef274f8a749d8626c7f23421a7f6188b20c8d4fc9c2ba1e4f89f41c2d7a4bd1f1761de3f5711385976436024746714a778fc9d569d)
(br 71
(k 7 11 0xf703a93b3b7b8955dd0c809ee4ed3ab30bb7a8bb4648d4ec8c4ac38c7d3a4ec276770312f49d0e28b1949dff5306935896a7a5918e714ec8e021273abfc3ac8c41cedeea507f528308e2a54eb0c24e7f8088d08a9e46193a5576ab)
(k 7 10 0x10128689bdc91a262047541c2d6a2ec8da62a74aa7c46898a9c9888a9e53f4d5aebb4aaac80943539237b835d5653a3486ad43ca5616bd27e96854e5afb8a92d16a9691b5f25a348b24b4c3198090d286899fe164343ac65132326bc8deea5))))
(br 107
(br 85
(br 133
(k 6 9 0x8aa4e671328b22a7908d255763d515338f5454f3234644544a8b14cbd4f30f2622867312abb87a5f2d)
(k 7 12 0x1234663e9314a2653623c458f31f12b0123f153891f11f3d4051aa7091c551f339352a891c9cca43d353d51a26d4523f1509ba289f93bd4a2a2a50d277ac3c26e2afb3c9334fc49e0299d163212f0115438c565ab11ea1e62a9693f4bd0f0992a8eb410992a92b2d9a82a88f99ceb4122a265ea50d234a9e52d9389723c9915a4c9d63223c8fa7b3521e9a90f8fa548f93d87bd51abb))
(br 125
(k 6 8 0x6383dc64650939a9ea8d9f90126b0d10a28e8551ae445d1ec796849a3c4cd1ec71154051e86a6cf2b1)
(br 135
(k 6 10 0x91cc54ebd1198b83da6c46a8d02101388797ac8c29d013dd1a26cf28708d9ec5d1eb108d5390b25c1ee8a9aa3562b9)
(k 7 12 0x10d4bc31d0d4fc9c4b56218e9327e4e2c5364b4639733d0b1898338f257d3f89ac67a11eafac45893f137bd1427f4558bd51b230755c87ba5c8312e63885a0e1a790856388330cd408d43cfe468b8972649f09f4192e27c8babe873ca3e664ee0227e2151e4fc8def4558897184a2bdc2c5070d0a723d624bb1d4b19))))
(br 99
(br 125
(k 6 9 0x2747fc0423d5a528b326aad09947aed3ac315a47c8aab53a27e9d23e47d3f3fab602454968f24c9354eab576ab27a2ac8da3affa1847d1b38bfc7f9fc8faae6a214a54cc4795a8ec7c96c0632b1)
(br 140
(k 7 12 0x58a2653ccc53c7c2650607b30ad536274b1478a513323cf246ad445d0b21af747d3db1a154e9f03c8992ace29d2268fa366a14e9f1663fd06b1428b15aaec47c30dee830d2ab169589e66a5aab44e91e10ea6ac50a2c4ab5a86110e970e230aad4b01)
(k 7 11 0x43d0e4f0117653a3e29c4ec4e4e4d83de86286f74cd151f46c8c8088d11b7fd0d4e216a713585c4c434ea4553621a7522b2353c7d3213599a16a70a50e24dc56864bd67012169394a4be6b1313d528939370129e2a44d399a90b26e471f56aac2ecf72c4f50ab4dc069e3dcb13d42cc9b2468f5292f4f8a726d5701a19172c44bd369f2163dd0b4fab62623c47ac426d5a47a7c4d97653aae3eb5)))
(br 97
(br 125
(k 6 7 0x55cd48fc6447e32b11194784a9c65a2148f26a714eaec558b13c87b23d3a7f26a8b91913a4c8bb55cd52eff)
(br 135
(k 7 10 0x3fcfe3fd768307f27420d3a854f88fa748cac52eb32868c9434657649c7f3d62a11b58838a653a978f89721ca2c64a0a8a5165b2780a3c80a3e0f255c7e6a0ab9ac7ca2c068647d2b0794c957350bd23e994e88fa955627499254bd3cd0cfe11f4c9e44d63e47d32ab8584ea1c7ba64589948b9014f51f55932a50f79aa3e952164d5457b83790e799ea1632a7)
(k 6 10 0xf749c2cdef2d093c05fe1764ebfc4c93556a46a78faac4aa1a404ab8d91f0a555a9e2e0854d53a4ca9c2ed1e13aa524e9553aac4ae02214998fa5dfe09526576a72cc91a36869357fa0def19)))
(br 93
(br 123
(k 6 9 0x9793f4304688d4fd16264563f2308aa1cbd27e8627d238fc3c5991f2cd2e1537fcd4a19d44d5fe85478b30b34292a9714e26ca74c92347a353f19096c357a434436267b4f92350cb320241ac51eb5)
(br 127
(k 6 10 0x11f1f02c51f274d65629c8f8fad45993595c3c2068f4354e2143a886a6aa29e50ab159a3f1915a4c8ab28b194b8992328727b1712699aad1efb)
(k 7 10 0xab117479721c4a1aa6fb55cb4319065987b5e814ea6fb55a745991e16ab30ef13938b54d844ceb4521ab51363591e8fa56321467726c2033b49e8622e9b2032791a3c4e94611b3b47ace1e9f13a869238f84d91a85a761e23c9a9eaa29722cc9ec8d1e8d21a3d891a351eb54f88cc0d5b4c4969358cd0cad846cc627170754e8794a84ea35324cd2347c7d56a7)))
(br 123
(k 7 11 0x2f442a7c8088f20d4a16c832b47fae2809064351b3fd2e854fc6422e8d5291f5e83fd2e46a14bd0c241a950e42c8d9fe50d19a2a148f4fc3c2050e4051e25b015e851480cb4c31b20218632ff041abf454d4c257d370d2b4879011d65e8ba3d3eb5)
(br 127
(k 7 10 0x27c93a169329c8591b01052c9e0224f0112e498fe25d3b1f56aac4ac46a5e2764f451411e64f1580c3c478932741d4ab4b8429e50eb19abec8093d21c80a5d6211f4ba7480c6d3e43c8ec7c13e5ac9e8b0147885cd55b19)
(k 7 11 0x46aac46d0155c644ae5a2ac8dafa3211593ad495cb410a47cce1aa2c653f1711928a875890111f1511b276bf1f5588d4650b09dac51e871392d51aab5391951c27446a3e7aa724e95c54559724ecab4e853cd6371f24e96a3650c8d93b5b1fe5e23cadcbd5628a9d11f2d46e77010a7146834e89d5c8854d429d0af58dc2d3f0f)))))))))
(br 141
(br 99
(br 86
(k 7 10 0xff11645d1efb0ef3d9fe970ef45c8cbfd2ea523e29d0144c4d8c71f5a8792143490a838ca7caaa6a3fe2a47df6c307fa9e762c4a79691325b7f13b3fd2e17d1644d3f271fefb116274c5979357f9de3eab)
(br 76
(k 6 9 0x29d1f3bc126b177c8c21562488b129d3f1908b23c51d0a8358bec44d1f4fafc5891325b0d5385fced8a29c9b44d264355514a8a9410ee49d54ea5558b3927e3eab)
(k 7 12 0x48c7dc5c1853912330c056a9322e7a88e9379c86380ad526b10838c90147c16e3e9314e49bd56a5fa7c8f8a58c8a52c5f6c3053a3e47e17390a74989359a443fe8a96c056a2d4919f6751261de7b4b9f7010a79184b65e9dc644ee32ef498ef3ec0c3294ee8b197fa0d6247c48c64fb619231631911e53863235061d4a725a8ca4d234dad53e85)))
(br 95
(br 76
(k 7 14 0x1871f12355bd426c975e89b28c38b0e3e27c8fa8e16891ea51c5ebfc8c9de69a7c69b0e2a434294ef2d2f49693798bd6168fa7426cd3879de13555506ef7f9ea1df352f43bd4b2d06f055d551b230f33598a1af5858592469b34c5593f273fc4d61620dfe3d646ef8a91328cc38fa9c26c835291309596a0d3e23e7161bdc3d83bcec5547953bd453c7d8621a771239ca1ef50a09dca79cc7d56c5)
(br 81
(k 7 10 0x4ec26e4b602779dc2c4894a4690b216774485d28e8594742e9a2325d9d9dd3a9f14e6290b12aa7314ee25494a944a871449a42249534b163e275eac311a1c4ee1171f07126f3946bd44a939529dd8aab1ea3d51a42d4a101389ec8aa026f2354e0ba831561753e7711a489152e8926f23e8e86f24eab8a9c53abd)
(k 6 9 0x1ef232762ce3eff0773d62a8f89daccd38093b7ba7c4e98a2323887562c7d4ac31ea1dcf521e80c7d8aab)))
(br 97
(br 83
(k 7 12 0x3cc7ca30d249a3ead10649a3e5183bab4730b21e1ef0f0f787cb61a17b0f809013fc43e5af78c9ea04ca465a4aca3202778ca5c2965a11e37a44779aaae3e71095cd61e0992b491a1632ff43e921064d51e42c3e7613242c3dea099216329711eab8fb1413e859590d11e4ccb485a528508f4e88f4a90a4cbd61ed3)
(k 7 10 0x2cc94a0210659a158a7bc3c2ccbd9588524df6ff12731519598529c4774c8c551c7c5590643cf10617b9274ec64879e227556ad59a7c4044d5193152f1f8787d9a70126694a1434c939a7017da4c31519558adaaf357dc7dfe8f))
(br 105
(k 7 15 0x2152b024d0aa795a7c51d665880ee8559d1e023d480a1616085a2e85589bc2ce76948b1098a729abd51985acd0a4ca7c349ea1357ab1532ab53c3c1624fa15662ae9f1574ed6624d568f8085ea5df6ff17211e1ea8f8a8f528c918f59da16029f5a8a30aaa4e5228e2a80a5c3b92350c939489d2662a1552476749a16029f5e8a72aa4fc5c62a2a992f49c88399a021f53e24c9f53a1562ef)
(br 79
(k 7 12 0x80bfc869eb17049ca48f94f3b2e74d7fc6447d197fa2ef11ee8f8a747e770f1222354e58aac8f88da3a162d4f12350b8ba8c8092742c3abdca728b011ee53897861afbde032d5a91f3dc186027ba6c44dee8094e8d13926aa77a82354f2d80c2e1e24c9d26aa721b0b7888593511b3b53c3c18eb620e16f712e7b94e3de8aff8ca145190f2ac3de1f352030b1017f9ef193b8ab1264b9572d1ff193c64ead)
(k 7 11 0xad43c8792637c5c8c88ca4d5aff0ff42af424c9ac7dfeab043d0a4654b0b37858c65fe47c8cbfd2655a9c879f637829d0b197f84a6327daa6466763ed0147c41bdcc6ff5291716af71e220d012b63245df6ff49829475236720e2a58095f87a2ea70a724e324ee02405398fbfd568f))))))
(br 86
(br 151
(br 85
(k 7 11 0x80cb42061e96a3e9f045527195991d7d881a3c4590b1547f3150e4e5154bace3eff0a198b034d94914b2d11581a5b01599038989d12e45b149c9fc456d222a7522a9d3167a9b226809154d44d4eb0b316725a9de3ec717662852c651d456762c44666a91aee5a13a951d4a5217351365289b918959ac54898c722e2ac58f88f86762c5c9a84d5173962c4c96c2c9b9193163e89c5526d7)
(k 7 10 0x1eeff41acc629010eec54bb1c419f647c9aa14931f62149377bfd2e0938ca1ef7079879f643c49c652eff59849a5afb0f64549d2e526976b8852668f96944d1f919170b331c7e5a9763ac48791926b0f4e84bc64a4a770f7f915464b9126f16b90135c8fa6c4dc4c8a83490b438c93589a0d8e9f))
(br 161
(br 85
(br 127
(k 6 10 0x49d1513b8aa3a24e9ac5463cee327722a9ec0c1c4809a44552e504f143935661164e4cec75388b0b94de2a809fc29986a70ce23cf2c52324068278a74ef1f)
(br 107
(k 6 9 0x13727e2a13a7787cec48e2a87a172d0a72566a13c639183c93f23246a0cd6264ed4129431c8b27ebf35091274876393f238a93526a52cb6171f)
(k 7 10 0x7740c9f8ef3527f2307f4f8eec322a80a162cd278f90b3b84d65abb26e4a94a91c7d2e2172d13e3bc7c4fe3e26c7196c8c96a954f0f22685a2a96915818a514e9f93893a461de172d9f871135011139ec2c80a2a6291d4ec8c9ea2a9a8c50e27f52acc388d24f6460ce7f22d4aa71358583f9d9de3ec7)))
(br 97
(k 7 11 0x45646c71378a93d42cf742bfc4349d2c65a434ff49d0a099275de8723e4b5de7fa7c4d50ea391f2153a7fa9c26f159a9378f81a58a2acf50a8f3cc3c4b51d1763fc55de4b5012ec4e8553f841a6e7f1763fbbe5b1563bec42d8e7f885475def1)
(k 7 10 0x973c47facc11f3be5b0b315e225aa721c45bfd2ec711f8c877b1df614a40b5e1e1de851ee23cef6383cc3dae879186b94e1667943c3e160798ca1c3de32972327db1dfeb121618c3f8c70d42c4061a25d3b3b878958851a6030f0978091549cf741c65fe2e5ae1236b87bc8cff41c644ec96a3f0b358752146953ad58e9f)))
(br 85
(br 143
(k 7 11 0x1d51511e53a94498fb23e462551514ea514f23afa6c254b5409262ccc34ed4a283757fc9c7f92d3fd0fa48ff24d2a898790fe7525a4592a7153cd452a46498a559852b1c52b5c91a9ca631c9f08b49b5c9194a49a9c4984c99c8b3a9deae51c2c09925cf248d165319c205668989b4fe463f6388bccc4bc8c45cce9312e49917130e2a36b8398ff3f126670e28b07226475919e54ec5)
(k 6 8 0x48d4f171670f35c9f90b315ae29cc58b90b3153526a35e172d8790142dfe7708bb148f6b859c2dfe93))
(br 97
(k 6 10 0xfe53cdc8310d1ff3d41a148f88aa2e930c54292687049cde2a24e2e77176429268f7790123e7116223d76ef1014565a23c798f9fd8efb07f539de29cef8598af1)
(k 7 11 0xf741bfc24d2e126c578b5c6281fe3f0b315e223f2d4bb1c3bd1f6388f455ae31c86b5c91c7c63c5e5a10eb311e48d2ed7878ff03bd1e8524dfebb116478479e50a23c7f96b1c9692d23cef49b5df6b116a1632742c205467f879e26b90135c85a6b1302da9de25ac7d8e9f)))))
(br 81
(br 151
(br 107
(k 7 10 0x2fc6993a47c3ba757e09596a6b1f127155ca7c388ee4d5154989ace449a3f235d88ba4cf547c47d4a7a89949ce48fc8d8aab1f611b3d8789daaf3d47e322333d6988cc051f9693748c5ca5a9727e4ea5afb28a9aa2a1f58aab17217e2e8ab4d2645c1c557152deadc3deab1)
(br 95
(k 7 11 0x18a7b1018192d2033b18a4ea64ef0b2162032d47d7612923ef196c2c4492247c8fc2d2abb11f5292d4d48fc54ba4ca74ee041c2e4e504ee5d22a8fa65ea9f1275d98a0717d93a62c8e062464fa7423672c57a89d0815d8a562ce4eeab0a5809152e94729501456722948a9bc7aa2a5d1473190622b4723b1f37c8c41889d1cef115a394b0b3ba7d3abd)
(k 7 10 0x3393996ac4a19f6bb10f47cee2351e157589ea1f44ea0d7b13699192d49594589b4c89a02479194ad13948ba9552d5c91345c41af48bbd4774ec3d669f08ba3d6a24df625a9717247ad48b92e44ceef14f89d0831de162562ef15e88b894c5d1549ac48b894c5d1d5889d8aaf5a6ef)))
(br 107
(k 7 10 0x2fc699015fa7c2367e26f174365a45c8bc35a645c97117479de22e659fbec3be2a868409c53f27cef8bb4d26b11274d48fbd57607193a2e8fa9487932f562862c5c58838c351345d8b3f11762c7d26ab)
(br 95
(k 7 9 0x31c7d5321e8fcec47d275d89962aac93893c0480b163ec314749c529564ccde5a2ac528a74a98ac38fc2c244995d89498a996182364ebb12746b1556f521a1478ab0c49d4a43515a3c2cfe1bc8d2528aa654ebd)
(br 119
(k 6 9 0x9f16a4b5e30b05ed156a7da5a2d49512abd78c5c499171234de2a2062e93588f15eb4c3290f10a5ec2cc5788a3a6f151ea5ec3c2154e12665588f162c5da6c3)
(k 7 10 0x919e2bd20286b0c216958f9662167734c789a6b389848c4abc576bd1e2c334d4f170c37a97a42c86986a79f8b10fec31564a50d1f6ab2aaec7aa161fcadca5669f11737846acd7a61a9e5a1667f081195170fabd59ac410f4532a1a0de8561a9da70f)))))
(br 85
(k 7 11 0x47c7da3e9723e9f1237a840c54fe294f51eb151237ac2c1de3b1f4e881c7c96a07275d8f515c4e5ea456066710b9c9dd8abf1153157e52503898710a5498ea8a98a9b13542cc59c9de3ec718a2167da32c53b8bb42e5a31498c5c48d8b1342d263153524649cb63e07962c5c2766a4e52691c2dead7)
(br 93
(k 6 11 0x25cfb3bcd7089a5cc723e8f35e461ae9726c8f18e7fa0e322aa8323cd78784e97224dff357dac44b51f5f84b91f78bbe66135137155c88d2fd2b1f91878af47891591c7e269f)
(k 7 11 0x9d13a49ae4465064dac46b8d73c4ff1ae3fcd741a753e25d72112ef1267b9197fa0cd71293fdde275ae9f1729b58b4c9aa2a23cd7226454858ca0d62c7020d3b238a8f50ef44d1f8a92d85a242f51f8a9ea4544c4d785bd506455a69d4f8ef34c4eaaa47c551f1de8caaa9a88f9fc41a765b0b03fa0cd39da3e81b154abf))))))))))
(br 90
(br 103
(br 98
(br 86
(br 81
(k 6 10 0x8d15e428af2e90d14e41cdcd35913a0d2a79b87324a8aa750d4391b4708757cd4428d62ac454d3374191ec91de46d2e2267d5591f15713a583990456cbeef0da8f29e6e93)
(br 73
(k 7 9 0x10946434c741f739408a234c347f8c1ab9252568fb051e79d2c8489d8ea2a10e8f274ab22b3792cbca59f61e697a1d3a5aca999d2f5589399c8c956a70d6978d8411a4fb8688722e4397c9ca3679a9e6f13)
(k 7 11 0x1fe4bc89a2a876391540a0c7da268188a9e48141a7446537aba867988121c8d89a9c3b9424290b4551f1e69620683979ee8f10664873234509927b898899edee083a39fea143a5c4687740d1e0be53a068d19281a5e26ab)))
(br 96
(br 142
(k 7 9 0x22d7ea111631d064aabc22d7e1e4752750e4aa9c4a93a20e6e2bca1106694390346a8c8988323d46ab2568fa5e4be2611f1f1061e6c735c4e965748f12aaca9c93a0c0fa4faea73139b8ab2744a9cdf693)
(k 7 11 0xa324c4115618f134988713721e2693519f451a3443cee44d269d0ea0a38ba27470d32ba6834a8d1a1134250f2b4ec94f514e1ac831e6693ec3cd4e1a50737498af7b87aa047aa743cd0ea15f837a8443947419a44dcf24dcd293235470d))
(br 121
(br 83
(k 7 10 0x8510a8d2067b1629ba2c898de44e6e9312a274817a88fa3689d34589030d42889cdd267321a4349cc75424750949884a8b3743d270f240ce5ea26e87c344dd0f86c250a8710b4de4a44c458bf8dc969a4dc9bd663a44cbf11aa3926a313346e82236a344e6e87a161a69)
(k 7 12 0x20d3750a3c206834e8a3a1d42bf10d43843c244250e4aa3e6e8f87aa1a81272c7276269308fc3525a393923684a166e5451b2764e0caa0a15ee11a498df273dcd651c9d3c434c347ac4c3de4a4251d2730d5088d49434c350a22c2acadeb37419273dc1be4f1f27e9590928b0d428aea730d5090d425eb37478f5284a3a067aa357ea3))
(br 81
(br 146
(k 7 11 0x10d0f69d11e4a84393a84d2d3744c7412b4dd5e834e94d4287b21d425d0b220c59819268d0f1a68accde1a28e2ed3442e7642e068d28f0d4188723684cde3a6912a10330d15392563a20661236789a51a15e8323d3ac9)
(br 156
(k 6 11 0x26ef528a2168fa274d11ec97a9b44990e26e77dad474d5627d12b44d0a8f8a6dacc97aa3444e963d61e226933d4af15f1b9bc7426e933c89344842a1c4494242cdd62164f524d1b0d)
(k 7 10 0x2756d0bb5d1474e89d1de1a4f541d74bb1509d5790b3509544c49bbe2a11357cd50611e3d507151571364d34949159b864a6e8f0f6bf15e7a92b81a0cefb08a59159bd1c4dd0689b269b1d23a6488e9ec5d508a75791749c89aac9714e536e689cdd260d34d40446c3c5362647b250b1b)))
(k 7 11 0x2bc31a2697226a70973ec2f8c74ad4f3789a4c5585fd0ca65244dcc958c7cc62fce64bd261092ea8440ca15fce410e8350a06425272b0818691b010c2424954be6e27509a59032857f1d12a43b264a8f)))))
(br 119
(br 81
(br 142
(k 7 10 0x4bc6c53511a289725e80c9c4b95637c5ea649cadc5d01456372d27e21c9fa4e934d6a64468b190831f487978a3cad1f84897a4a9cd8c3ed349d8bbc424a9cc5ece096874d44b90e9397896a8a8da731728a8dc06b337)
(br 122
(k 7 12 0x8aa624064a24e8f23e8ba4e6fb591f23e85a032545eb22128aa2f2b405020fb4529a3eaacbd041a8b275da76234b22247e025742ae5e7d2f62b410adc5e8a1012ee4f1542c2c8659bd7717a9cb4156b584b97c548ac2d0625f1f27292c2e0337)
(br 138
(br 62
(k 7 13 0x2f420e6ecb26e23cf19784ba6f0112e9f8da1478a6e4beaa49d430bd419e32f4f93551c78a4c51cd25e8f165878965263908f27696af97e9b95732de26395d3432e6a21ca14084bc6c97cdd26ad22e9790245e8a5592f45e360f284d2c8bd9caf9013688141cbe6f3915649e8a25f551017bd0e3711)
(k 7 9 0x23d372b43694d4e4ba56a8443b2c1eebba68930bea14e8831b48da14399e57b451063c8f70bd4195b374291b44c55c7c56cdce643c24418aaa0c5da693746e5a20d7a25e472ad1b0871c8f749cdd5a69))
(k 7 12 0x11f8b84c5430fb0193c444669a2aec62ec834ec5e8a42c339395d89d56c5ea614d157398ba168322ead27297c066e10b33ce44b90b3093a9f2b440ac685a6f018dcb45b4ba47d0b4692d4dcf110e408d26d2f6ca0d32d2168d4482aa0451ce643a4c2a88343a844390b41af53a32cbd1025eada41196550da46d160325))))
(br 101
(br 73
(k 7 8 0x4449bc64958adc766f091399b92e475e31f23288a2e4448fa6f1545ece950ee26e7893d0e06584bc43ea04249157888d5c9ad2f2f08f2024bc6c56cde4a0b964c5d110649f4914bc6e5a2e4378b92447d4bc6c1f4ca47972194b956cde2af7)
(k 6 10 0x5f90e455169510e3c4ff41a848a8630ce838e94d21c244bb1510f2d16220d0f1d50a3c324814391f0813262e8886f8aa54444818dafce61377b9d4425e24266e8729a24a88a6f3b96a050697))
(br 96
(k 7 12 0x21c952fd4e0cea1d2cbf4f93716d4b2551e2852f254bf458a108163ab49da34bd047d2e224dd7a21d429d419572521214b40a7441af64a4049f2ac49e8a63a0e22f517e998a5d0d5623c4f91f4b1023788bd151b4fa54bf39849e222562f4517e55cdd072d)
(br 86
(br 138
(k 7 9 0x6913e1d51f4b0978fc4c4bcf72051ebb142408d29b92f3dd136384090e34d2dfe8314323e9625ea19a52a07740c7e26ab1723484bccc849b43492284c965e46c5ca37413ee264d4535358dcb497cddee93)
(br 150
(k 6 10 0x40a3c27d2a23d43439cc23288a4e873dc80cbd8e8310623c88d0e9612e399066923650e968f9dd2aab11f23b3944439c6d2a22f511764ba74408fa46d225cc065e54c42c6dee93)
(k 7 11 0x43a842c94210301276d246e7359083509543fd0e46dee3ded2692267b85d4dd4b4e88f0e649c7e0291027d02979574b4ec24888c72754211e771a4e623d264a89d4dcc72ac44556bb1f69ba4e5e4644b98e8d8c79cbee271d)))
(br 71
(br 136
(k 6 10 0xf74acab25a8abec9692d8b9259da164565623b2723a96a2a4ea5496bdd277328a8a85d192f721c25e93a0cfab1ae89d3dcf525715a6897bee3a3dc41a04a59ee97a7c872ae5b43)
(k 7 11 0x3dcb1156531627ba3a254f79698c731928089b9ce3a24e7891231cfb1d4565e2149bae7157ba4c1ea9d285064dd2622a8325cd62748589d7a88a9749d50a0c508da4acc94ea4d0e4b49d12da1c051525a8509d8592d8092d8abd441a844b6ca4b51d8094d8a8871cd3a934a90b4cc42842eb25d205428329a9b93a4393384a4def25))
(k 6 7 0x1250baf51267d07d9ad3425c937faf43997225ca724d8f2d14d4b48d4591522a9722a7dc4c5c89bc552d3ebdd271b))))))
(br 70
(br 146
(br 133
(k 7 11 0x28c569dc28e6e8312a8986951a9c3d906608f51ee9b8bb409a546bf2663cca38f8bb1865a424309772d7a8a324ebf8192705d16c6d96aec8512a5fc0d7256442cd43b90a2b606ff4384fd6430a549ba8ce68f)
(br 161
(k 7 12 0x8f8dea319660a521473714c693063ebf1379d8bf5e89d96996f723a93a6621ca74be5211e9d2524ea046f09d4b946c98fc0c5393a4a8cb7b8c132d7eff11f49ed21551b4a6728c91f3de97130772f52a7b94614647c7dea2d2b9254184e6a36488f9cc37c342e8de64a3c4bbfd0f01)
(br 147
(k 7 10 0x3dd131374194ea31467b8b9809ac89cc42fd825684ecb44188380cdd470d095609134055a44de6274f115980905471f10a1124dd3aa3498872fc5fa76062068799895a4dee28ca0c0c81bfe3e46c28cf79ba4c4bcb664cb4519e71f3d48c98296c0e028f)
(k 7 12 0x11e42c250d11e5fbfc9b97f1b10d7b82fe128f7fa373b0a33de1a3dd4b89b2c8da664fc51c6e8246e6e78c7c7f834a8d4e40d7e4a51b12eb917e7bbfd9620299cec7ba032d0bf6093f51c0ece0c24be032d13745cf7309e23997293252808f73fd1730b2c4a69a2fd3a43c0d1f19))))
(br 122
(k 7 12 0x8f97c9b90a8344c96c04a88619491256493a6e29e1e89a3f6b80ce494a3a147132fc8f29e9a44cc72968f14e812265f91e29d476b10d53d1cc99c851a0c5190995a028f14589a9d0a55485a2684d3494929a6ce44de16878a72fd378fcb449c74baf3206033d1eea3eea329476262eca58a33988f5d9762e4dc812e61e089a9ca3afa161acb)
(br 134
(br 96
(k 6 7 0x17a9f1067d8ad9ba4c20d37498834fbdc106691dd3ebf093cb50620d7a26e8f49834ca5010ce4198596a3)
(k 7 10 0x24c1a57a44ca72733749a8c538695190217ea317a34a9e8e3dd134dd1949bcc2beb121cf1538bb252809633951b2c29e265884adee8f29de60b97ba5c438d2a7658591629493780a3c9aa4e398d28351a14424cb898cb7b844c723bcd45594e2edee51a0426af74b946cb0b91a4fb4de264ddee93a88519ee81236a88ab9c83b997519aa5a8e9e602ad))
(br 142
(br 86
(k 5 8 0x23cc706932dfe871e51308f959f631e3e6591f89d449b9224dd1b9682ecab3b9e6a301)
(br 96
(k 6 12 0x28c9d32cbf1174dd274999681a3c24d063fd034797e565971909fa39fe22e3c65f1949bec49956518a39b99619c49a7d2b1f146558fb4dd1949c4c23cb61968f4dd464dd5701)
(k 7 10 0xe680cb455df64be6e9312623d923c6363c49d23c9b8d31b2e8af84a94e9ba4d1f1f9ca8c8191f44e6a13a49d1f2b4dd1f44d26f30a7a89624d4932c478ac27fc7c9fa369bc4e721cca8a3c80a523088f46ea278a8c81a9cbacb)))
(br 150
(br 96
(k 6 10 0x23cbf32c4f9465f8bf5c8614793b2b2125c8b94f8cb2fd2249e3615649946ad9bc7c45ea25ac39a0630d642b62e938cbec8d93749c55c3d1ba28a32acfa2fcab4892f2fd7301)
(br 86
(k 6 10 0xab0e73723ec725e7bc6c1731f8592b1f75310737878cb26e63a0e2e1f72f12ef78dd448f9352049142d0fa987d25e919b865a0641cbd723de3701)
(k 7 10 0xa393c6ca1a568fbcc8da52cb0931cd3e6491f19295c6d46207192369bc7de612981c64326331765d3439926237010a78da6f1f7993746c85c049492725ca78da6f1f519034dd0f45c488ce64c6d97391728d82fa3ccb162a72e63e7d91b24497ae60285)))
(k 0 0 0x0))))))
(br 133
(br 95
(br 81
(k 6 10 0x13740c948d9399bcb4205ea27c8392a74228f5285030d106bd10689a6e2f5ee7d26e0f340d365214347d032946c79cde5a2242ecda4de5a819289f20e1a69)
(k 7 11 0x2847ba7c89a9c2e5763dd3954cc63d47b90d93c45064944b64b2781a3c1070d26e86cb40d2489eca5a0d3f257b84b53a5d20486c4486a6a4264b67078a84f7374387b53bcc3c50e3dd3e2554e14353c0c9b98d1640440cdd253d41ee93a053e4ec3506c1))
(br 83
(br 28
(k 6 10 0x4348f24ac11e213c50a2e6e4de1af324ead1ea10139b04ad23e9bbce5a9510d23e224348891f4dce72d79ac48090946e3e9ba6a274830d3379291f27259de7377aa8c4feba3ce4e43486cde7313)
(k 7 10 0x6956a224d5e6730f61a4e623e7b11f86d0c0ba4f9bbcd0f5925a868204e72d79ac459e1e436be1311a65b3f034d4e5a9ac3e8624a495e6814d492883968f3495397a95e3ccad34d666ea310a8a9118084290e48902c1183379c93949de713))
(br 71
(k 7 10 0xff3392d9fd9c4a61a2ac55969ff571621ce961e74b97b1c4352d495764b525a585090b2514242c3506f70abab94b63840ab4f50c7a5c960649de63d47aa4b4b1013eaad471f13a1cd5a588831ea952c5561313dd09438fa630ad43a8479840cb60264bd54737)
(k 7 10 0x2bc4cd5ead3cc439ee2f4f52167e3dd163d50d13c2aa2de6a309f23695428559e45d8e6870bb0e6ab96a555a2bc21c4ac9de69f20226b293c52aa335c7c638f3304ad4f8af2bea5ca50d51827cbb4ea1a559ec97a3227515a5a6e25556ad3b84f8c14e95ab924e8b9ef290ad8a89fce4f3305eb371398b8f3445ee1e620672a39bc350713))))
(br 140
(br 49
(br 86
(k 7 13 0x4d4ff1fe57937608488928728d134ed7465927499935115e49c5b21d828d91309328e4e4ba0640e868f4e8cb1728f2866f251470d0978d98e594ac92751a68a30e65d12a51a053a46ca3648cb25efb31d0d4384193c6591e73106979bcb450e9a9a9464dc64c9cffa589bdac544d2c94d6261749311b2bd2251cd65f15)
(br 96
(k 6 9 0x9d126439221ad1b4dcba2750f3cd032d10e28d0f126f340c3493a5e999134ce6e226af10ecb2870313a49e8b112a8a1146499f43c65e142bf939132fe6e75ae92721cd71d)
(br 101
(k 6 9 0x11d174930c91ae2a40c4dcba46e22b1968b18ea54a691d4352d8b92d435ee2de1b95f4d23a79c966e2bd1525240a6f2d1e70d206788af30c750ea112a3c89bcb4a6c35022850ea3)
(br 121
(k 6 11 0x2fc8f1271d1270d11e5f89d0b650a1cc74d435a4e3a5d25a86d342754296a072514d7b8a124e8f4e9458e9338684ae4e8f2fe5b11)
(k 7 13 0x1ef4d17250a745088344d3aa2c750d1017d97f2d0f70938aa54b1a687d24493cb4ba13a409932d0b94ea4c95a3a7fa8421cbf4ec0e4a474a5bed2b01963a9d93a362750d7b897bdc50a568ea032796d0c968ea95992254b18eccc2c4ff8e91796c0e228f04ec7542444fa1f48110da6c7cd61928ea0343040c966e930b18ea03031118ea851e1a434c944ec457ea3)))))
(br 35
(br 146
(k 7 11 0x4dc871ee284a3578f315ecb4888aa544b94679a04db4d22a10140cdeca1228f0a380a0448b1d1b0a73d8f34192622a80a0547372ecb42bcd219657974c9489651ff295085096c4793f7fa1c50cdceb1d1ee1263abdc7fc569a2559249cff439651265785d96c04579ef159bab456946204439462b4a35397f03182569de86106ad23a489ec40a8d4228c49959818735f9d48185b2850341946499751e9d)
(br 142
(k 7 11 0x8f975352269313ac911fac9927f8649269749e5ead1373c443d0cba3fd2f5688bd44a2a6ec917e4abfe9acb23e1969b8ad4aa4dfe23e9d1e2a9a1d3713a1d597350a140cf65589521d96ffa185d0ea4ecd45747a78a4e9397b042da9a47cc12b4789750e3066e13748b2e6a4bc0e76731d833749bcca6aaa9688f21a7f9f420d8ea10fb41a264cd4353a76ba09da1c3d3f4ec57e273317e13b4353c9e8b11)
(br 134
(k 6 10 0x3dc27e9aa3053c7ca33de86ad10e498af24d02c118224c9aa1d5a1ee830d240a8c519ee93a6b2c2b2878f84094d34a8cb19b825e56cb7bbcc4b8bb9fa4e99899b2def11)
(br 150
(k 7 13 0x399274d095c9d265d23e8da9aa30ba1926d1379897240d225da6b2c8b9ee9b89528cf726e5d1eec94d6861f665d4d379789aa5c518a324def1514649c9e36ad0914989f21c93a4cba4ad0f40b0493a6632dee10f0349e0229c58bed8e1ee97257278dc4423e4e7b82ea7d039492b8d85397e65a1ea63dcb129d8e14e51b0463ab66ef3)
(k 6 8 0x2bcfaa332c499451a44f82eabe567d518c91373dd225d65d347fa6e1ff4b0d2a3196f7a18938d834a8e5ead)))))
(br 146
(k 6 9 0x51a3c3aa846591e1926b23d2a137479d5431d26e1ac8f284bb2d13734992246020d69723ceaad10651877a183a8ba8328d422850314281d0c439035f9d51e9d)
(br 150
(k 6 10 0x28c2051e5fbcc64b2c518bf2068f799965d17e09780becbf3d8bf518bb3cc8da544ea0cb9087a19e681c051e25c8765c4443911349372749f26e20d8e872e89d15134a5592ad)
(k 7 12 0x2ea5d0a12ebcc284952eb2c649fe32cc9a8ab4509224a91e142f131c8f438bf44d0312b1f4e85d9b889abd1f12acb9a832d1e55d0dfec12aa13f89a748f058a3c97a1bfc41a26c7ae93b4cc5fc9e8b111e65199628cf70754b90ecb568ab28c871468160865afc798cb99bdc229964ea8e230d)))))
(br 147
(br 42
(br 71
(k 6 10 0xeaad22e3c60625679d2e229d0a2ac325889032072547de22866f1d1e68b88fa03392b52581811487a1c052b88cb44953996a2220ca350c34405468ba1a4b50145d0db581f45d80d751d50622f5)
(k 7 10 0x9513f132229b8f52f6268310d418bf17a8ea1a834f88355b044f95621b13438691fea14dd1d21f2d09f349430d41ab44aa368689d4344ea1af50fa86af62649492892cb503450f54097a34c342764a17b454a5ea86c4c3d61e898811a4bd86cdd062744ea1a21b112753796939405ea811ea4e66e4eaf57ea3))
(br 71
(k 7 11 0x11f3d41745197e9d9291f8e88fa8e1af12023cc43ab45197e9d92895a02a32fdeb4122e3dcc12569d88860c45ea27488bde2a44495a86f515b1f222929ea8fa745092b889eac18ed2c8e881808a340cf38f8f31471b1470d0a36494b49d4e564550d32486a4a1f6021757311a1cb43d48dcb48d851a4d831d808969ef2546e2a2c4bf2d62166a4aeb2a33de1b37)
(k 7 12 0x11b2b478a36f321a7895f8da8c8d83d5e7374991b274c15583ca54a10722ad267d0fa86a242852a438c9448fa9d51856a5c60d2c534bd8d9023069687a8cd71321a21f3709d9289d7ac4de655d433cc96ae4ff4345c98e4953a86c4c4ea5b37568b93c50d27c9295d5349d2f5ea86c4c86a273760a0c3c8fa12a791f57a3d47d28492a5a869a5021ea81a0ca12869f28d82bf)))
(br 101
(k 6 11 0x1ee8f21a8721ea98b989898cac8ad4d134aabc5790e2bd2a19c54df68711543cdd26ad0ad4092a448fa878891f68e434afc7d0e22a7d0fb0d7b88a9e27d0fb0f32444c748aab66ea3)
(br 143
(k 7 11 0x439f4972265ca748e8ee9521a25c9f44cb125a958da146390e4a9394b51ba18872c41dd564752e9599a3c4797e17e874f88f1022e53abf10a954bbcc8693a5f881274854789d15f1d4a88d9e73720289a1cfaa3093299333cc87d652a0974de5b014565e405151ad465448557435a5c1dd5663ce44f92e4995651c5626ad)
(br 137
(k 6 10 0xa33cc5593e4b89f25d5a28c4dcfac126ead498ad42d2425e9c9f5461f440c358212f410fa35a634b4bc8da1b0f0fa86cdd5aaf0977d8358fb4b13986d0425c93568973dbee8e435ef11)
(k 7 10 0x236851017bc44a19824250f435e63cc79c6d1f3725a88afc6090d4dc57bfd2f5684bc247bc35117991112eab92d25b0d7ba143fd0e21ca39b842c35157ba4d1e0f62dc457f2b093aba5a12eb14288a91d46d275710f46d2a4049d43d1b97cb55a2962fc5690a59cee95a1c3c215622e4ff4accc1732da191d99cbe22fb))))))))))
(br 85
(br 81
(br 119
(k 7 10 0x11f40a74c512342c4fc7cc28718222a85c064a23a475628148c939ccdc92a3e4758a4962a23e85a243ea3ab123ac59cc5c24e3a21d5b24e2a48c91cdc0a25e9dc87a9c9e02d30f547a2e224814b86f17a928b915a6997a4c4a8795e91534c4447d2d0f4558e95a4ea04eebb)
(k 7 11 0xf547c3bc4cfb13950e3e445437dcb48fc243ec898238889553b138b8952049d8f9dc3c8774091a8f5da7c3162e26a4bc94a2b1b127398bb15f61158e94d495929c93987b1443d1e41c2e6e23c770fa29a7d5884aa3a64d35114ec648893a56d1f0b10e4491d4a8ee43d014751e2249d64b163eaf))
(br 96
(br 137
(k 7 11 0x274ef09b2164dc5d260fa9b62abc69a1621b113d50324a9aa3b1f4e9231f49d0338bead8fa358a11d3e91d5984d93d8b2f1254d50d9ca0226e3b1f232628869e47d4dabd26c727e49cf54f869c34c58b8c58790d4948695b3526c40b163e47c7ab15dea7)
(br 67
(k 7 11 0x31c4cd3a23e161dcbd2bcc78089b1dc20e5ec712618506af62cdc24e1643cff808499eb2f3fd8ab31fe8590f8098aa724a2b60211f0b0368fb0163a6d2615a9b4e9010e6ad09347abc1dc678ea022cc7756b1d8a53c7c8588f24a96d0d2f8088fcd441a0256c958aef)
(k 6 8 0x26c478eb0b09b63c044755e20c8095a8ea6d8ec51664751e10b9b89b8fabc80880a6e3ec7498ef10d4751e11e41c5d26af033c7d1a2cc8349b1d8b4b)))
(br 86
(br 137
(k 6 9 0x4d4bb13a9f0348b633a3446b163ea710612a469271f3b85f11f4565e774bbbc77a5e4be0623b0142e2213f0b11abb1de4d91aa713622a5343a740be8d9188740b163ec7)
(br 74
(k 5 7 0xfb11eff1fe42c8d8fa9c7da3e22240915979de861dc8324d1eef)
(br 67
(k 7 11 0xfb1f73f0fb5d90d4961662c5c85a030f0bb314d24952642c92a3b0188bfc62bbc1033909a298ef436288f1dc919e61de86a75d90b24c1e5097fb15671f21e7fa6e18b0f5983149d4db1c8892662ace3e115a1a74c577d2c404bb06923937151669da3ec57f88098a9b2cc27434b153623440b15671f6391542c4ec7c8fb15df2f)
(k 6 8 0x8d3bbbc9f1034e84f40d8a20d76c713e11a777789b42d1f27450d1f77aec4d84949f1f46b158f4b))))
(br 71
(br 88
(k 6 9 0x4dd171378e8ef12664c5e9b150811d4c69723e7788ebbe6e3ec49c362f393cc8592d2a91a24f1d7784d5198ea1b1f22a54d238ebbd5f11)
(br 74
(k 6 8 0x11d202464d38eabc8a91d23602ef1dea71de4994d24b1d57b143be5a31441926ef8e83c8c3254451abb)
(k 7 11 0x20325468c5a6880c450347e3aff206496168089b34e2a62abc8a8775dbbc1ea86c2d1547d0188862a3eaf9288d1771177d2c3d61e0f296a9e3e4051f20262abc7f9598f8186167518b1f57c3447cd37f8d318b1f578af20dde6d23e779037fa364a22441912434eb0b15e69c541d61a3688346aec34dfe10d7fb4c7fa36cf0109fc36164251f469a6a7126859231278ea96d3808d38abbe2287)))
(k 7 12 0xff45c8a8ff24b2f85a02c70b163a2a80bed1310b2356289a9c13e953b91326d5e1123253a404f29b638952c44fd0d85c4d4f1f09b2cc59c7d3e314b121a62c4c7b1ea89c3c86a3a4d98a468814a9620c5aca1c9ca5a953dc7d4e24c7a93ea729e42e5eb321625e9362c4d8ef3)))))
(br 79
(br 121
(br 95
(k 7 11 0xbb247011297aa5b0b1ea5897618f5b11af52f60225a185eac785cbc7a91927650c365225af585c3c46d0d3c6321ac9d12abb468b1232469cc9693a86984236524ea1abb3c50e2231917651a352e0f70b11b4a922434f29b0d62ecce8d53c7c4aca12f4a0a32184c19ac7c1854b9ac461a4342748da58d39fc44a113a8daf446a6b1f928811765d5352511b80943869438cc465af7)
(br 99
(k 7 10 0xbb4050b12d25b1980c9c8581557642cb4f580cbc2970b0ea3093b119293386bdc4664e24a57c8386a34d37ba9c809ee5d888cd51d1254d6934123b19216f135878a348c9e32748d4e14e8521a7ac049abdd0713)
(br 105
(k 6 8 0x998b14dc5c8ba12868aec353610b2b1114690b4453b252221028595c351ef708ecac94c94215630d8b842cac4793b25133ae8812875d42c35eea7)
(br 93
(k 7 10 0x859375944c92a1a539252529794f96c656625291bd48cc744da170d8991d21a8ed450b46497a1b2d8fc5c14e4ac763e0bb1d898bd2161a4753921a8512d4e9725d23f117ac3c145a1c651f9682e63e6b11aa724e50d2ea5acc5ca6c9693a22259a3e5b46a3e4a23287d0d132a29a9358cc7e1af7)
(k 7 13 0x24ef529c3d496c64ba1e25d89a4c49d4b4e64a52e5b0b14e3d6170f09d9694e24e4ba74a787c7c102274812352e41c9c93d1450e4ea2c64173114e97a1731146d2e4a28729232a5cac42a225463f3586897a3ea19841a54e46c8dd2543514c285286970c22049d23d1b4b143a2c9e5af7)))))
(br 96
(br 123
(br 134
(k 7 10 0x46441c2c3090a8da6c0c34b4d89b11f4b498308d28d41b1c0c28d8c9358793549c49d3a20545544c31742e96b3088c2c9da593523f293082056641d2d5f938a329693a0e76bf080a5230a16ae26c7f9dd7a45d3510a30ccd2788892a4ebf127ada86a74ae76d3)
(k 6 10 0x41888c2d7e0c284a168f69927214479734b2baa5a8a61598552e52317263d2d5a3bc9b2cc286b37fb4d7a23ec717a8b8ceb334ca58835f847a9455245a72723e5f89317b4b598a5699853b25))
(br 83
(k 6 9 0x2f50b10f49d434eb4c7791d8ba548591742c4dc8d8e22f1d22f0d69c4c23e44deb4710e4b653234d84ec8dde3c5271ec59d271df4396a1a838590d0a14364f2912786c2da6bf)
(br 78
(br 95
(k 6 10 0x2332f3feae34e8e4364e772367f9251a72d3d4c2167470c26b14659848c74d67705d96a3af593c0493927869279692d10d3798f277ac2c1dd461dc8ec9c9159892a1a2563b2705d3ba34e71f)
(k 7 10 0x49c4b4f59397449e8e8bc4c938813b8bd47d0b8ba8c4392a1de1e25488a4687a1c44cef337790d0934abecb38b8b344c3b8ef47a1c4091e2270b41887154eea314b7d91e9593b4c1ae3e47d0e2227aa0e26c7))
(k 7 12 0x10623d8e698ff5997f251292e443616791025c9e3138b8173472ce162f5371f1294d896acc41c3617175784abec9588ea55f71769814d269e53621a85d2cd71f10ba590d23aa6c7d294d90d41c4d8e9312a3c85ea54c24291d3a85ca367511a3ac3c8e90f43bfd6610e4abfcef69859a445990e3ba34599278e9d57e44c0bb2921d226b0d38e9d58f01))))
(br 86
(br 99
(k 6 10 0x47c2d012b6115a1a6e16404d64ed2c4e896d0e022749b17250e026b8fcbc24a1d62a9b9188ca2b4341bdc80a1656d2f24635c2cea444834e8f14648bc8d4f13)
(br 89
(k 7 9 0x8392bfc45e9689c34869024346b878af10a4b95f2f7fc048d9fe15186c5e269322e9390f49c93c5d198991f49c85c5d4649c971023cc565e9d1fe2769640517969131fe9b8a875143444ea9b0ea49a3424e5541c2e1af7)
(k 7 11 0x13b1310d274b9358ef1f0ff8aa022744565f230874ea8c4ba2e938f94b1471f44def191464990d3c4d60d30d89c2c24c7f97275a385ca2a938b848e2b1b7ba6c43a2646dee25a237159aa8d3a1026722f1328c5c9158dbdd26ef)))
(br 81
(br 93
(br 119
(k 6 9 0x3c4b90ee9d2227a90b5f05f4e8777897223f0923f131e3159784a902b985d345ca5a29a7aa563a23d1a297251eab0a93114ec5c4e817cf29d3c52abd)
(k 7 12 0x95a1af713a2cd0a4ac3c4293a4743ba752b1f10e2750d3c886acd0a2e447cf29d4a9110ee8721a2031d4351e7911e4749dc34ee8125a2fd2b3ed1f8e91f5ea54ab2712940a1a1ee8bc942ac453b1928624a4789896925435ef434788525a86a05660ee34a0425ab93b8d2955fc2c45c80afcd61ea5e9ac94afd2a1ea8ec047b88fa75298bc951e8d))
(br 105
(k 7 12 0x24b2927688c340958ac5df646c8f77a4c7b9f65351b77842ca48bc6c8b9ef0d41ac44962e03b97480c46bb0f3bc92a5b1724a496ba96bdcc223abd216f505d7a8835e85ec050b3bc6c2f4777b87744cbf85c94479060bd41984793293542cf72c4fb119383b9df271de95c5c21c809df45328fb4052b24f5b02889327a2bbcfb110a57b8872964e8bc948c82ca0e4a23c5f20e56899113d4bd77cbe2a9d)
(br 95
(k 7 11 0x8113b7aa3497af44692d434bd9383e9dcbd8a846d344b6172525a1f62a86c443e87d4a91abd30bdc4347d19477c568e1df157b94119492a3f1593929085cbcba2168fcee4a88c9dea1728f25430a949d9118594742dde49caa813b851e1693a0c2a9063ca54494c22ca357a9d)
(br 89
(k 6 9 0x42cfa46c3c3e9024692521e1f6be6321f0b10d4957a8d30bdc7b91f3dc3de4a88c5e321546322ef52f64e43c92a028124e8b9ee8385849cbd92a23173dd1a9d)
(k 7 11 0x10d48def130d63b92d5349d4ac7c589114ea2e22e6b1114e9de3e435154ad137bc642545c8f14ad1d173583eae4f122292a74adc36270b29a918b18b8534bd30a2af71ee8a87d58c5e36788a69f5724752d4553522b455349692da592d48d2b8ac4448cf1a391fa5c953aef)))))
(br 71
(br 136
(br 105
(k 6 9 0xff3bc7fa2a1df3b09d9dbfe0256e1687216494ef8acbc9290d24a9d8591d4349d80afc8ca02234294c29d9289d40497bbe2a1433aa03272e2adc2ca1ab680cee1af7)
(br 89
(k 6 8 0x45c4067643616870b94962a4752d8088b9e53b2f2022357649e16bf24e9988798e864b48d97886c662e494adc3616f7)
(k 7 11 0x24eff2163be76f70a785d0c24e86d2cfb7f895a1b2721b198bccc4b51d87892a1b4b8b88d7bc8c7ba1625e8cc7c58bee6640446a168cc7cfb9190117625a4ec66174b216b1216275154b646f722a4e9720c69d8084e91af741cbe86c7086c9e1613b3b13a6309d31c5420e76f718e255ee41c2e862344aac48ca75151194e92746c0418d194ebdc93a4a275258aa5a86c2e46bf)))
(br 146
(br 105
(k 6 11 0x12704389d4752b3b80a2aef07aa762b2f085439334e926ff0777f8418eb275fc2c85a128a9159690b24e30cee1a184930aa774e89da5b0b4251af7)
(k 7 10 0x1fe8b91f4ceb245e967322e217737ba4c29c8fa1dfe4662e27484a35ef2311742d1fa591f20c8fc8c8aa024b617439791f0c62364641d0deec72163fd0e49c4ea2b17978184ee409173c96c4690a45d0b96a0deeb31fe49e2a4753513b59c9e3e3d493a3eb38084e9eb231fe3fd3b93acd7620d232cdee1d4c73dc7ba466314b7b8f593acc93a0e16bf))
(k 7 10 0x8098c8323e930aa22efb47cc6b110d4292320e2af720220e162750b405152e89386142cb5157bacc8a9de42d153c88abbc8091d0a34d8aa532724e9d29d2ad31ea18ed38a8b38f9623d49dacc7ab4e0234c5990169c9cc7858832cdeebf)))
(br 66
(br 141
(br 88
(k 5 7 0x7ba0c41b1c49906ef11731df60fb15778ef21b1725a86b1d064b48bc354ed3)
(k 7 12 0x20d7a59c5428ab386c4c778948ef8ab4cc74188ab4c8fa02c74d9010ce5d598c7899171f74d2f445d367788ad34bd45df6d34aa4c8a91743c284bb279690f34e26a723e8991320c9348d3626c3098c831069377883061aea2a96a469b6393549d191945e849869d42f68a8a849969842f52d57cb64b61e9b05b20c7f97cc21062f9868a17ca710649cbe6196a3566f7))
(k 7 11 0x11abb34c8991329d6669c5cef059c051a81077b4d0e2cd1a1a650d66f74569a202d324e6994b34ddea18b33be5f155ebfc5d8599d60234c59c2c4daec69a9d0e13669c5e262bc8329c7d90653b4d6226c4daec11a7918e02124ea5152d30acc5396689b4def0d1a67d8319a6b13dd06113859767ba343ee032d2267ba030d4d8d311a69bdc8cc4d4ec7))
(k 7 12 0x47d130eebb31c25576435ee89afca3a2e435ee08758d1c1cd2aa729af75f87b90d476027963a6c8f9ee3dd7e404185365fbdcb129c4cd0653a758e2672d4750d5dc642466b8fa2629d7610d3ca6ca76385ea1b2344c7b9727f8f786a0d7f0b1627b92f454a3ac463c05f621af789863a1b0b21644e8eb125a5e9133e93b86bdd7ed3)))))))
(br 94
(br 95
(br 121
(k 7 12 0xc30d25a4b93a2cd0d9bc048d8338ab0d9c90d9690d3c49da191d14630c36a31f0978d91b929452229786bdc8689d27292cde024942bce44ec8c4d9464e94e6f2728d91d4ec463e0972b8a34ec95ee8d10d80925435eed31398da6e07b28ca79cc7e1a47c9ccdc4de730d9684ed1c8dbdc4d8f641cde4b0b)
(br 101
(k 7 10 0x1365725cf10a326c978089b5883da6d4f23086d1d623be2a21a8d8f8a8c3602870b1419473bd1f404475a61a71d4aac50e404b14546995c8aa3e454b12bcdc33a3e22a6758a028722a69bdd362a691a06890ea8727281a354eff)
(k 6 9 0x1013dc8fa5e46d0da39ee9b22a809eed30b129dea22653ce4f786c2c4688886192bdc4d91aa704ac565e47501889011df4747cf792a76461ac8a9e2a71254451a5707788a0241a7616a3)))
(br 87
(br 96
(k 5 8 0x29c2449ba2e7da8a4c2161af711b8f8b37a86b0f69b1feb39288310e6b29cf786c2c789feef)
(k 7 12 0x2250d0838b9ee9d21a8fa270b34c85901699de928f723e7bc2cd3868ff21af711f9790d7bc2c3dcc642d064b44b5377b95d26ef06f1ac934a962d38da147b9624e8a73dc9d9184aa9cb12762e274a744c216362731b275ea46c9d92a1b1f11597a9a9c8a73dc9d92cde1626c9d08358892984928fb4ac553b176983ea4cf112643a75dea3))
(br 83
(k 7 15 0x28cff10f0f1fe11f799298b9bd468d0f7869fe42cf613a87089925ad9be2e48e3e87a3487a3f0b13aef5190f26c78a1e44cf737a35e6bb12d46d378fa1e0df5f3dca8a3a34c7c516be9cc3e1a43de217687091a6f398eac4f77f828a67304de9fa375506f39cc42c67f0d1e6f715f435378b858c35e657d5121af191c7c1be46435e70f1760de4999d2a26f1d435627bbfd36cb)
(br 119
(k 7 11 0x809eec11ee58880995261bc93106874ea8c13a6f0733ba4d46bb0bb3dd363dcbb518a31371223cd562b2f115aaa6ef74991f2ecf710a244927891f10a4bcfb15405460c996a2b1b7ba4d2e1394b526588475271f3de1212a938acdcf12022466734e2a23e80c749ba5f1549bfd0ecb)
(br 75
(k 6 10 0x21cff126495fef7086a15eef307d235eea321a7f847d0d4267288c3d462cc4361f130f75461a78c7de6bb2228097625abb4685745c4b4c288bcc25aa8c7d0f86a35eecb)
(k 7 11 0x1171927720286a6c8f89b8691f13a86a6d46bb10f2032f2ed464dd0d60acc1a725456520af9be8e9b22ed386b2c1850159886c04495ee80acd821ee454425432522a3065298c350149b4c4c5768fa024062a1267bcdd2302bd9e2a809eed3928b124c834048a90a309d4bb86a6d96ff))))))
(br 100
(br 99
(br 121
(k 5 8 0x2c4f705da35eb1310b25b0197acc5885891c7b98cd380896c044b65f0b928b140458c2dea8f)
(br 86
(k 6 9 0x22697c9497a3c8590e25f253ac04f720626e2a2bd0210325e3e6b1e4f73d93347c4b63e9724a47e5b032264dc550e9d)
(br 71
(k 7 10 0x11722a96c2c8aa1646a3e475de9310b8abdc8a9de8089d8f90b47d013bcf242cfb47c85c04ef5888c92377cb5ef1110b8b84ec7c405de5663f2345d0f251666989b09b8fccc8fa16294b988d0c8322a859eed33d9334dc832cc47c4ec564a48e029b106ef1258ab4d0e47d0111f468d3262791ad3b250ea13b1143bbd272f)
(k 7 9 0x24a85a2a4752d80a9f2f1262948ca748d3b89d1e44553a496ba8ecbd371f13658bec7aa9a26cbb42cf72c51a4bc7b90197acc85835a4deeef96896c2d011664dc54a6c4c49891166a58abdc4586b4b8698d33ea0cef49ac63685))))
(br 87
(br 86
(k 7 12 0x1ec873dc23e1642c42e2624a9ba270b97a6e2a7503ca0e4a18ca34090b204793dcf6464ef43a7428d134be6a4be324961623e8aa6c8ac2e2e1138ac2dee24b133ddde9310223e7b21e8fa26879791f3ed1303dcdd0aa33de361fe8192f2f09340ce63a204899ef1b0873c8d224d032f8a83d89b11e4d9ec837fa2f2f22f130f13a8b3274f23fd194bd0234a1c1a50e0d2878ba8e4ac5)
(br 101
(k 6 8 0x4751705343bbd1509b9788f439ff01043c75fe51831c64ef4782727d8ebfc44818cc31d3ec5d36b107fd363210e18e2f1911143bbe5af7)
(br 81
(k 7 10 0x3dc97a2ec525e34cc5a68a6b15ea6d21642e2e0c24dd2f45d0b197b91b10ab98fcb4629373c63e13647ac444b162f1d07dc5e2a23f2d29b1597a2208b91f81d863a0b31d4569b2f628d342c78a2ac508f6290385c7e4a9d)
(k 7 11 0x3ea6c973dc3ecee41936ff2e423e8744c47cc2b13dcfa92a7424d72314b13dc22693629627bd344d9624650b15554c24d7526ef7bcb636850d33d9268b849cdc9712d475154991d4b51531c5d6210b42cb42e87fc64c5a6c55ee24c809a677a1c24d3669a172f1368ca16475deb10618c891aa69377bde22062c5d1f3bd3a870934d91785884c758a2bb1569cbe4a8f))))
(br 101
(k 7 13 0x404848b996aec5d88bc75624044daec4d83e8c29b5884a86119d1a9b5dc74474ad4dc550eff07892f1d4b50e12d3ed099b9e2870b997a5d2624c9712d47a8a7fa1e0211f1725d7645c8bc7484a2223cff26e479ff398ea1d62ef11715b19439171731122e79c644ec2b4855cc5d26ef4b91129a4650f2f22243d3725f538cbcc2c63218c9377c5d1e21cff11e630ff10ea6a572f47b4e2af7)
(br 105
(k 5 7 0x222831dcb322a808f759bfcef13b9289d8884450f017788aa1496bcc4396677c45ee8f)
(k 7 10 0x47c56c0443b143151e20262a3c8a9091153ca132f62ab50eff10e10942a3de61264bc34b150ead8a856c5c40bcc56a1c46a2e8586323489798889f4ad49a3e5af707ba5d727f89d23e5c9fe973d91d23b094b48fa22f751862c7cb30f759a268fa5de6444f30b38f846c94a689b2cd0f1d88bfc6288d88880a332d79bdc4b525859257f8b13dd2549bbd1ebb)))))
(br 88
(br 101
(br 134
(br 77
(k 6 9 0x3dc3ca232327212da2d1e1e5351151dee47d373dc96a724ae8b475fbcca3933478499e475087d16728d5394d28f390eb1157c5c1e6c234c34e2e9bd4e7245e22ff)
(br 105
(k 6 8 0x10679cfc4fd1741bfc7f841bfd26c72724194645cff22e7fa1d42af10e50afc7b90e43e4679837a34930d679a1e2ea7)
(k 7 12 0x1ee8715ea324c438a6a2252a3c5da1ca68a542a4e2e24d117f888a1ea721e63959444a57ba3cbf799172fc8fb1ca2a62295e6f731c646392315149c5c8bbcc428854462e295e6f71ee49bfd1e445395f92d46479d7c8fa468b9e67f8ff45cf387a14968a33cebe12e6e44cf387ce54e8d)))
(br 142
(br 99
(k 6 12 0x49234d611369ce4fa87069ce4fa8b11554d3340e5e111234c71f919198b91979a3c3fc4ce728aa1dde22c1868e186668769a846993940d1aa711a535118c88acdc9d91143c8dde4dc3ebbda693)
(br 83
(k 5 8 0x40c3cce68d8751b4950c28ad55fe9b1fe8191f9ca348788d21e2ed3)
(k 7 13 0x45d370bb469614e4aac45360fa9369a1c4e43aa9b159b89bc549bce62e26e4f3fcb089199d1e7fc5469828c93848ce6534e6e24cd37fce50eef057a39239b88a9239cbbd0e11e9cbbc8d91e9b102d38b843906ef1399ba6c21d424d92ad37fabc4a5397f8f51365708322ec6ffa388f8935d45479d3419e8e8fce66e3bc8f8d37f9cc3fd363fda626eff77c548f9ff031298f9197f8ff4daed0ebf)))
(br 150
(k 7 11 0x10b194451f0bb10f019788d177198b888a34309762950b1979a3c48e3e4a61e2729b464d329a40e72598b82351f1743c9bc7de6a723e10f2f207178c82bc8c224889f4ae47c5d361399bc5da6af2524e66e0af4729e4653497a468fce51143846c7d19445e6bf20247d2624d01126bb0a52e88f42a22f38c8fb405a6232f32ed1ac7)
(k 7 11 0x45c8b8ef5dc2431e5e9ba764ec52cbd0e23ea72bc34e8ebf10eef31e9a6d2465797e28ef72fd0e4058e3dd17117b0a73371fe8722e7b97f4d4d8ff1febf1fe871f680b1da618e933fc1268f9cc5c45d2f9ca228718e97849a3e2f4d779f497a2e45c79a8ebf3e91722229641c5e9a7d779171136391b5fca4a6c451af5))))
(br 121
(br 95
(k 7 11 0x53b16731346480a33034444e6231f09bc2d479c8494fc9b94f5114e46ce63e3dc8ecfd39516230d0961031947e9a13729c343091b1f9c846a0c4058e9ba3c8f94e7b830ce66e9b2e90b4048691b8cbde232d2525463a25448d3679216812490b25a2549b3e91b4725a6291a81a684d89bb1d1f290c723ca7469374dcb4ba47e22f5)
(k 7 11 0x26c4363e97088c051f25b0d7ba3c4db4c214f786852a151d096bdd2942c361ea70f725cbe12e5f89911111a2a14216332d3d54e40d110d62a9434de172d09bc0cba1f48d42880d3e22535118ec6414542cde7642c8d9694388c34222831278e92788c068610399a345390d42526c510a29e9b0b9bbd51ec7))
(br 81
(br 87
(br 156
(k 6 9 0x439f47d91721dde4246d1f68f89321dde7da6c54959f646e3e34d0b9bcb445e263166e4d4c58f91711e8777c744ee3e29e1620ca74dc62d162f0d)
(k 7 10 0x8bc7441d743bd4e315ee8ba1420d017b841cdc498c72b8bc5485a9a3de7614e42d1f0f2331f23a1f51e4553aef4384ae2a6722a96a1a838bc4426e2a4569a9684793b1513b0f23e9b8932748f8bc74be12643a068ac76262752d476023dc4ea6e4dcdf1704ed6cc211cc536a1d072f))
(k 6 10 0x2232d21b091362028fa1a8bc451ef710b1271747bbc13a103398ea849ca4c20e3a0933e943274553b1177893050c3e1a4750d88a1d4ed3))
(br 136
(br 71
(k 7 10 0x2029b202206ff8e92386c64ada3f0b11724ea65151510f1d91bbc91a1643c8fc752a3dc4e61b0b4188598c8ca1649deb2308d43a170380afc3bdee3bd0d9c8a1ccc97a4649c7c49bbe3a24685d7c0ef8aa06654ea1e02c70ff1fe973dcc79d91d434ea1370d2064aa34869ea4aa750e4b48cc362e24ddebb)
(k 7 14 0x5348dcb48b9ff0d10d3fd2ebb1f6779ea46e9a1a71b9691910653c2c8bb4e1aaf1f628b0d34e267786f18c971de934188d25a86b4d4ec71017f8ff25441a5d76539193ec34e1b1321645d1369a0c13a869ff5f5368e1d50d7b89d4362e9b136a75790d21a968973fcb67a896a730d85d7c7aa173b10d7bd3428669c75fe2731f86a1d7e3ec80afc8321623f1d8ca9d8e7b))
(br 66
(k 7 10 0x37a1f0d25e87cb44794e11e539a70d3a92d8089706f23cef499f506c723e0617ba0e6e24d238c84566e8f859153fc930833ed274d7781f65d12d063ed274d1459191749c358a3ec63a0c31d069312d22f0d49a9da6af)
(k 7 9 0x2172d2164e646a112924f0191a16f5101202f53d939139969eb013190645477c7494c0491a6f3949b1c405399191514f1d7f81f48a9758a7b4190126f0b0619bc5c4b90b87d4c475019b8f54751577a73233183be3a4ad1d2e8834dcfba6c548ba467d94d23a86a5b179bce526af))))))
(br 121
(br 95
(br 123
(k 6 9 0xd34d54546426cc2c10619ac4432e8a42465d152e0d69710d88a0e9613669a32859b48899683aec9431cd646d0d494c223c2262283a588cc94a1c452f2d)
(k 7 12 0x971a6f526ea1896cde33030874dcf18e8f18693940e5a3c4495e28722292a5d3b1f08f6390e0c28712f46d1ec723b37ad8f54b50da3840e3a40c9731e5b2f358236726727221a61a892d8ca1c9ca5a978fc0446d0d3c47aa4b373384966e25b2597a3d8e1ea4de5a23e9bcb64a6123ef12028fa6e7a84ec7c4ecde4b0343c2c2c94232d393061a4347ac2e1e4752d21d0b11d4b5129b1963da363ea7))
(br 99
(k 7 10 0xa5a4c970d34665e23a8ccbe0226a4250d6992f8ca4deecb04f21c8e92d476022032d859be5eb308d4352d7ba9c9489284ec96b3378593f0ab278088c86b34deb2912d2baa5a764b0b0f540ccb8e8930c62a9ae5b0197901048c660285088a744049d8ccb69618497c2ebb2526611965cccc2119309a74542c35ee8f)
(k 7 12 0x10b0d4d885a232510b0d4790f47c12d4669e436969341a3d6625e8fcb421457632618fc348c91a968a8c7d0f86a5c1ac892ba614695d25c8ca144cc9baa66d8c8d32a719889865a10a93266610c288c661a8f65bdc11c9b8f87aa1ad38790d08d59c7c469970f89826e8f46b2c4e95d47b4c9b88f2356643c0c2858ca3da72d0c22350a10ec121447a1e8d26d964cd3b2ba6126a96a8a43eba8569c35eea7)))
(br 101
(br 123
(k 7 12 0x21d373ad1c10f0197a762ba617f8872ce2e8d1479b825c93b189334d259b9d48797a7625e8ba6cd3041cbd0eef3ec5441953319a626f2f233291253be6f3b4984ee4a2465f154442a72f8aa3e18623014389111f2b1a60c2858cace2f2d12b698469a73b498752563065292984464ea94a14949194d50a34e4b157f82d88343a6c88c642452b43b4e2f0d)
(br 83
(k 5 6 0x11d435010612461b1f246439251a70d1a71d8bc4c1ed3631d29468d347d0e26c81a35febf)
(br 73
(k 7 10 0x1150c1a588ea1a674d91d23a48d763225f1569a1c7fa3e4763245cff28f1f4d8ff698d345469bd48ec64456ba969198ec7c10a36cb6321b537019791f23e9b2528d23b1989b1c6392e8087723ac708ecdd8e7525a8ec5e2a1dc26f158ec5d4612f1d25b0111e2ceff23c5091d30922c797c550eef)
(k 7 12 0x89b1c8eafc44d8e18f2f0fb475fa6c7f98e8b92f3fd0e43cbf24b2f96b4c475fe28e2e2571149430cbd0eef18e25a8ea6c33a357e4b431cff4d9de1851b1d43c7c18d5e778779dc4dd1c975f831936bf6386315cef096c64ef234eebf0ea970c60d72d10331c74f6c79788f31c86912bf7f840cae40cd625b294363ebf096912631129b97b1c8e92d456a64748acbe8a25b2363bbc52e3a8691d44bfd0f01))))
(br 81
(br 95
(k 6 10 0x475151677a913010c649cef7a8809254e63f374480d7279dc045ca031f4a53a4548fa6e4ec95ef230f508992a0c8691246d114953b019d9250ef39273273de530b)
(k 7 12 0x9792f44a1c24d0e3bc83083429268f7bb4c1474bcfa6125e5980892a2a8fa749da5f0122e44e1e1672d48e0241bde32404183292750d80c7c22b0f10e31c051e40539203255989d41cdc9ca03138591526f0b09d41967176984493a2748992a1c23d26449110932c907254ec5ddeaf))
(br 96
(br 95
(k 7 11 0x113439067709b92c0c48d3b438874dc7c23a911ec9b7f8d347d0ea711e4348ea1a59419362449b234f626c737f92740c469de7324a48d2f9689b869850f0111a4e89b34dfe34e1af70a72750626c539ec839483ea6c80a3c3c52740d3a833189d3a91f3bd010a1cb53af52024685b4ec94808a79cc350f0b)
(k 7 10 0x4350ef721e77a260839dc35eea708710647a4ca78c9de1ac928ef4de5a86a1c45e1b138590b3bc31a262028f499192ba42c2d070d7babc405de475014d8931df0b093a591f8e87798e5b013590b2173713a499371f216ef10b479de4dc050e2bc4bc8ec7e5229e2e9309b4988fc753a26e02878988d11f23d269d11e5390a1fe9b80c35eec7))
(br 71
(br 95
(k 7 10 0xff246979037fc949292591911495fe20cb94965f1522224f1d9291126a93c953b1f23e186222cc4dc0e5e3d486a5b1112f4dd1f4dc96462bc59c7c27567117fc04406222349d92880c44319066989598d67257fbdc202c73de523a88310324f5b96c062210d3ace42767ac6caf9ca5a2772d81c064b0b)
(br 123
(k 7 10 0x852168bc344350a20d2b404bb1531c7fa168bacc8692d87830a7650d5b43cb50d80c448084ad3b238c831a0e1610e830da4ea4dde18c4ccc64989d91c058e4052b11a870754990e15f3715e88a0cc6ff42c93a8a10f2ba5c5d6642c912469dcada725)
(br 151
(k 7 10 0x24c8ea748dc04871250598ea4c4950f018c92511f43c0459a4b3785abc8e91d929254dd5e0eb1577b4c9c826e69a4e532513592c7c8aa3e45526ef8e86309d31cb4319271d0753d82ca74c646d514b452d378e9d529499742072513677c553a4463a96a1e02c7)
(k 6 9 0x47e16699deaf11547e7647e2e4e61680b1c1deaf0ea48b1e3e1deaf8088ca06af1039ca02c785d645991f23f0b22aef579253bd8e21e86c2d4e0ff8ca1677abc4d9de85b1e0311))))
(br 66
(k 7 10 0x3dd4ed31a6779feaf0ea80b1ca28f72cd724058f2d216538af808d331c85abe261a657a0ca2c05ef0d059c2cd30938ca1669cb55e3d53722a96c7cef4058e15e4a58e938988092d48b1c44cee418ff5989326e5998e3249441c361677abdef1b)
(k 6 10 0x115404f725ca71ee8994e40489906f729e320d653c7c86c4e1644da6af10e494b921701359017d87da1a4950d4763e75113014d94ec71138e94e26cd38a86110e898090d4b5ee2032d0c29cc3616bf)))))))))))))
(br 98
(br 96
(br 103
(br 85
(k 7 11 0xe69cc74234ad9a8fb8ecbc4dcef469274e50356cf4234f52be6a1eb391034693d0212f9bdb54113950883469175693ca749c4c9a94145c56cdd264d48ba7aaca6b3741880c9c4695b1f15b37478a13d5dea3092a3b034dc5191d29e071f23b273784693a770fa4ebd66a50c92c0dfe27247cf586c3d02bf)
(br 80
(br 73
(k 5 6 0x47451cdc4de4e81a74c72128c87508e699289ba8e1af1)
(br 127
(k 3 5 0xf72fd0d4744955a9b)
(br 163
(k 6 9 0x5391329d3751c344351d518d74d8a728cf64250d1eaa2a3b0f43a748481a51aa34264a20ca70a2cad06a310ebf86bc42b53645d0d04f9bc4d06c7)
(k 7 11 0x45913418f70927a22c831ee730d10d3d8c79cbd47890e14ef13a86386bc65e33d10e4dcf62268763c74bb5906bc2e4a275534647bc365620c3c506a38b9034dd178e8518d75f9ef2510b92a4e8b8f18fa333d0f78792947de70db589ec7c79c6428cc23698e4ec942a98e4ec76b26f))))
(br 86
(k 5 8 0x2bd0320493a1a930a38fa061139b9cc8149a342353651c3c2051f4d91d13919cd789cf526fb)
(br 87
(k 5 5 0x26c40926fb0834d90d49bc420e1e1271d7d8409192ecf5e295)
(k 7 11 0xd2819e89d4f5070f13a43d0943428a767a21687cf52af10f586a3a1069cc34f220639c752a1ea8110f3b9ea79a1d3abf21a4357e21a6735c86c3c92bc443506878868f57e435af3b4684e8de8d11a4753b0f07d4e86f0df2735d1abf11f35d1a92bc6062730d1329d15d27493c3532bf7a86b0ce8f11ed714e125a588b97e6e8d6bbc526a3)))))
(br 85
(br 95
(br 70
(k 7 13 0x42c878e6572ec4e4733f9235d9dc878fe23aa53feb685877c9d76a10c74de721e6690d233c749384b3ccbb19cc79c8fee64363631c672ed02226670ea0e75f44cff33c741a4ce438eebb07719e6ef30718e830cd4ff34c06bb1f10212c4f15d4a4de4615cbb3fd1f8e92306720d4a47cc71073791d748e976812865dbfe4b03)
(br 78
(k 7 10 0x92a3a9a9fc309233ccee50a1c24e6f1eb353f92326b2714e29e47034187d24e1ce46f52850e511062471d3ea647995d8e9013ccfe202799850e21f3b24ef513d53c0d06a523e9388fc35e24f60640c86893d1632775d89aa1b1f3d5e614e5d8a78f8a781c663a81)
(k 7 10 0x3cc831066d21e79a3a8118e819ea7d0f59c8f53e9392330f9e8834061a4dc40c663a8f1067a879c667a3c5193ea3a23f393cc8090b419e66d86a1c4e5279a90f49c53c0c81a3f390ee458818ef512731f3cc8e3a4e4538ff272ec93bd4574d21954a49cc72ac7e1a990bb9288fa326f48ca59e8a51fe91c3c3f92343bccbb86845045936ba3fcaa6911ba2923ae9d63aa1)))
(br 67
(k 7 12 0x812b448c814e95b1f43c4184351d5754a8f8f852c5e26af0f5979394bc99926839b9664fc7acbcaf8988d126899668c89b91c7448d3b01050ce6b21dd4a9a89b91ab63ec715a50d2f80a3e1675b0b31ceb73729c97c0450e4e50e9697c7e3a274bb0a11dd3a5751a48e5f1d126918e649cf11cd66ad9289b1a68f26f5750e1aff0509068d9c91f809398788fcd450c955aef)
(br 81
(k 5 6 0x1be2ea122ef509d5d9dc8e93943cda1c447937419b48b957779f54aaf)
(br 137
(k 7 11 0xfe177413c5238f8ad2067aa061e176a13d5dea712641942af047caf9cc75022be6a2be461fcaf4983fa644c8ef23ea752a2c2b63e3fa345994e9320852848d2f8fab5029b11f8ea6426880a6c8336a4c49a06136ad2471d8fa349ec7)
(k 7 9 0x4951d3bc23f398eabc4693556a724e63ac7080b4e1a47491c355e2348f9ddde40c8ec7c86a3aa113747e3a1561a9912f5991d8f9de8d63d2c918ad53875136ad2768183b9592fab63e8d6388ba1e8fa35df3d)))))
(br 82
(br 95
(br 121
(k 7 10 0x468774ec7c48d1bae91314b32a766af50a189887a07298f8a11364194f038ccf42350263853c0d3a1ea50cdc94a6f1f39c74469e228c9b23429e3246984438774dd1a731361dd0ef18f9397a88d27a9c9fc0cb37aea1d430d)
(br 67
(k 7 9 0xdb2326e9f98f0b15e1b5eb2f0657a86999d4327142465131ea4655f2324689c34f643d094e50d21aa16998447d3a2764a4e441cee1af10a1c364e4752b31e3e465012ae9cbd41d4598ea86462032543450c75fe73)
(br 127
(k 5 6 0x8d27419d1a4053b2521e80c346993a5784699e0652c631d4e71d)
(k 7 11 0x2e9846bbc48f8af26ef589ce4476024747ba0e1226f2526f1f106a78190135c838686ba9615672a31ae40509436964f4f59c9b41af0d4791a610758f937509ea733dc8c4d8753dc7ac3d0135d1e272f524b0341894c0cd3202a31277a95e26f2581a0cde4a49ecbca58d781c9426f237a947207379288120e1b3931857cd50d4950113b92b5c6390d508919068f578d74dcc77ace4f70b))))
(br 105
(k 6 9 0xf710d6ba8c479ae43879a2c8f1ae899de876388ea1a8753a849e9fe26ca76381ae4b0b1e31714b78c35ae93226439de21c4ec2c1950f0d6b90d46d1d12f43c4d8ef5)
(br 99
(k 7 11 0x11f44cad3cc81a26d71e622d5a26c936bc8c44e3a24dae44ca7798f704f49c4c47cd792a2677a1e46113459366311345bcc13c7f89a4c6b8ad3ccee2b49347936879ba84fb23221e3e11a16d5a8708d4988d43c4e4a3ccd722e35d0e79c4e1af1)
(k 7 11 0x40ca09038ca0c9189d4653779a068d1eea111792a1af120627b038c942435e2a710d7892f3bc789ea873cd0612347a4c7991f0346a8c499464a93940c49a2efb1ee3dd171ee814369681c6506146830b6ad0835188720e270d7891721cff3c43dcc626e41a46f73d86143a3d42af))))
(k 7 11 0xbb21e86acc4d4938ca4669b5c97b1c10a5dc3e1a43c87c4e3aa70fa4e89d7a90f40c204c729e0646c97c0eba5d23f3914e4054640c774ec8e3a3d47a9434b23e1bc3fd1d420553dc7deb390878faee1abf))))
(br 120
(br 121
(br 99
(k 5 7 0x1271e42360635d134991322f0d22e97c941fe26ad50aac4bc49c4c81afe4a35d3724b132fe1aa5)
(br 103
(k 7 9 0x26cbb3d10e35d361029b92afc8495915986a8486a1287a150e2633d4d52a4248723e81a057ea70929a542868a10df034e887c0c8fa066f10d9ba4d1a21a4a9a4348ba86a4aa15f853c7c9b8a70ff37958698fc357aa3)
(br 107
(k 5 8 0x47c29681a132551ab428c9d928a386a949289d8b89389a1a4944fd4b0d22e86a8e3eab)
(k 7 10 0xd320652a740febd51c34274c328e91af67a0f21bd2351af61b0f0ab2953a2b48d21c952629d1664ea1abd5dc7c5097a4354a2549ea1aa13257647c4dd12c30774ab242063bcde4a47e1aa51374be268f8a586af546186a140cbd0e25e9931f0ab0e2a58fcd49b9565282e8793fcc52b5e8a58fc344de063243b94ea58fc953abf))))
(br 86
(br 146
(br 82
(k 5 9 0x8fc4c4592e5583388d38942ab89877204a143b1c25c41a1ce240abc6b95ea3)
(k 7 13 0x10997a2e11f89a2f3110f0951b5c21e267f89321ca38b8215471722f139893b1267f9d4919fe97a1e12af1de4bca11264b9164ec7dae22c4588b50c8d8e22e89a3ed711345d2f98b1c2131f6384692f1f6bc8c6bb249ebfcf231c91a2e97b5cef25e44d0991c7c9e9098fbfd0e109499098fb5d46ab08f26ea3579fe28c3fa1cab1471728e9dc25dec3))
(br 134
(k 6 9 0x22e91a9c428e212e21d474748cf2af043c7d4e47d23638499031f6baac46d5ec30c72be7223ed72bd46142c710b9cabe26a5)
(k 7 10 0x6b8c341891b0c7fa46ab53c3c5395e2bc57b5d9229c9fa3ed725ec755c4c639ae538a77f8c797987190c33fe5615e53d1cff1fe579aec90ef9daae3e08789abc3c889a5c899467957af4389de126d789aae5f090ef619560ab8fc4ca3528ab29cff08748d464bbbd7a23eaf3bd138d8ab0919271f10e4bc4d5ebd033a4d462858e1067157a965f15)))
(br 81
(br 146
(k 7 11 0x17e77a0c77aec4a877a4c3c92384c7d1a48d3ad709d5797e2ec51d3b0945ddec311a40c57c5c4797e6bc253ac9081b0c4eaad7e20c47d17648e222ec930a755e275032bc4e89d49a062755e712ba2ae1a696ba942354e424951748d14750926578bf34cacce14786c9c57c5d03418498baa123e8ba0647e128d2064ae129d6b88d06184a7592cf)
(br 156
(k 7 11 0x2ac8d87bec3e91aef0fb1f091841abe5ebd17e6b8af2f5deab898af0a798c7cef858bd51c5ec8c5797ac98784190b57256a39930f12f5e86bcbd571305797f2f17e53c2d7a5585d1f48d1b42c9926ba159f1f84cf41b5422fc4dc8350b3cba11f53b3d1a19e5d19e8d11730e1e0df0f578a724e95a0d9e855e843cc2af15e15e718fb5d4b0d)
(br 141
(k 7 10 0x2ac618af2159f2b15e679862349d55c3c0639babd3ac90ef5e95615f1717ec30bacf061afccf2e8e6bd958bd2745eafc5257a8fb3d931502f57ec30bd14e9ba4ca557c5c24c5f9a54e9bb3e5633cc32aca08ab9aa961f0d)
(k 7 11 0x10b10b0f095a761eaf47c2fc9da3ed7226af5288f8bacf3245788f926d72bce2a54e8cf3269b1517e2129d57848e1e64abc4c592bf176ef115426c2a6b5d564acd732487a7635cc91ae64c563e8191c878ef84a24419ae5f9759f3d2162bcbf898c948e1e2144723e226af33d0ac92565da1e2fccf649761217e5d48c678c95fc7c2ec4c918ce19e5d48d065dbbe2abd))))
(k 7 13 0x29c1272f67889a75924bd134357aaf064a754d578ab2bc95993154a87d1929d2562bd93151865599f0d5f8bf1ae45d031fe254bf81cfd766d1ae35c875da344e89d7785da12ef09d5dbfe7a24e7fa849d5fb0c8198635d3a424872554e55b3c5792a9790d2069d5f89d40d0d13b176ba944691710e2968757c245f8c2a54eb264a8f))))
(br 132
(br 121
(br 95
(br 78
(k 7 10 0x10317a7348e3b2b4344de5291bd491a527a92b9e9378e9744f6062aca523691a35ea7109bb0cab0a5a1e56c95092306f1758629d4a42c7f64cde063dc4188599c7f8196f2bab7d1ce7371464dc2347395d1d2f33d2d7b25)
(k 7 13 0x17aa11364ad0d50ac411ea12f656a524a4ace630cc9294ee4bc36cdc398c21ae4a5239bce4da8d7a90d11aab21a23cc92ae4a610ba55925649cd422848e939a283ccde4a9513d9c8f713739d1e4a8d5e8d74bc2946d2162b94e8d2f64b3781a8c23c8717542235564943d63691881a364a6124a12530b4c7a9ee6e4389ebd450a0725469b54ac707ad151a2249523556bb))
(br 105
(k 6 8 0x43455e1a8510a7ac3c435464d91e11f250a55090b0d53bdc1257ba94b153b1c31d1d435621b52548c37c5c4957a7acbd56d7)
(br 100
(k 5 8 0x5685ec9492cac7a95a27a2168b375ec4d46cf24a5685ec955608589cf44f62ef549546d7)
(k 7 11 0x3dc8e85d9291d51b5c4e5253092b21a654289323a146a792984928a79ea153acf0d720c8f9c95a2c418516a524d4ec7092a84f507992af449a8dae14245cf33d126b110624daf2f08d4994227211aa7b7bd4e256c4d8eab2267b8a7296ab1ea5089355a8dae29d13142b125e89aad8f230bd234c31ea5e8e630d0a9d11d48d7a55aed4e17a418a3af626a30f25091a46d0a4f5134ea9d9f0f))))
(br 86
(br 100
(br 87
(k 6 10 0x8b9b43bc9dd6d0e7911f4d51d4566f2f087348873cc942cc839e891a1c1d52e7992bfc6792614641cdd1343a4a9d1254291f4de2a45467cd65e17a9333e271b)
(k 7 12 0x21c4391f559ee0f243c95fe9711d495dec3092a1d3a0a9a6f230854793b2fab91d2763e8708f9cc5d4625e91c7c8f9423ca744963ea355b5c2ac9397a4a26e8fa3c1e63e89aac4f5de899139bcbc9b9de89c6c3589d43c952e4ad1f44c42a3a9a8851c62b3711f558a12f4859bce489c6c428388d2859bc9546cf))
(br 125
(k 7 9 0x13b1d61bbcd70a1438a15887fc752355b1c5e99e4cc6395e67cde3a2be6b1b0972a93a2be6a1744b95e5dbfcab9ecbc12650a1dae21d8e146ef618d72068f942c7558a10f23a90d1ce8e2166a49a5c4d51d3cb1d9f39)
(br 135
(k 6 9 0x47a5e55a942bcbb97bfc6189758a7a18667cdc25ca791aac9d8fc742858648d56247318d8cf18621ca12359f47296730d2764e87fa1cd730c95a26cf428679e55f35)
(br 145
(k 7 11 0x226c7086b5cf2bd0429265ecdcc7435aeb108fbdd8608f8fa56c35798e2f5aea11fe43486a15ae63a342c63e7f91f2c48fcbc45543136391327f2522b2f12e25cf24e9558aa1a25c4ea1ca30ea4692e7992c7daeab)
(k 7 11 0x42c8745cff12f45d465eb5c4391545c8752b1c8f9de494ff4784793a5d294ff57b0c2b7394bd066184e6b30d5189d15b4bd06af22aa32e8aca7661bddfe27526cf166498cf899624bc50ac44351552a6b136393a47c44d26cf126d75191345d1f2f5350a1a5ebd4bbfcf2ab)))))
(br 81
(br 146
(k 7 11 0x15ed311abf0f73bd426989b89d9499d7ec31ee7785dbde466989b9e44dd868599c91a16835faf44e83fa74b23dd0b419ae2743489baf503419036ba34274ce6ba857ecf0675f9de05e92e3f1d10b5f99e839b85091b1f08d8fc8daeab14a4288f296919dd3a234bd2ac3ba469d08d276765588d0734a9e485a757b375f88f91f4eaadae041cdd7a850e642a344791f438736b8739ba759ec9)
(br 141
(k 7 13 0x4e52334d1f0ba919867d89cc35a64e556af0bd17a52c5c475395ea4c9baada6ef2768593923a04915e5f379c9ed7a2751d04ace66ebd6191d23a296733755afc858f545d4a42d7a3ec5297a970d25eafc34a9d861359b8a53bd753925d570f09ca849a89ca863a599b811b392ec353587b3c4dd1d2f442a2a9d578a12753b13aab1399b92e8e9398aaf57e4dc9ac4d9ec9)
(br 156
(br 134
(k 6 9 0xd75890f5ea147b97ea50cf35c2eabc9358833e1e855e9e48fa1e2f62e3792643ccf45c61843c3d9f5b2ea8429e1e4990f47d5606f5ec3e2e20cd711f4d5ea5e88326ad742c3d9e8d)
(br 85
(k 6 12 0xaaa1023e6f1f528589e458a84a511397a2e0ee4dd1ea5284958fb267a6d1ae35cb13c9f447cc91424acdd7e1e443926a177af46797e12cbb778f56b8c235cda8d)
(br 71
(k 6 9 0x4dd175097417542cf08ec3cf205d9bc7542b111d32a9485a3e6791f26e858b8792563a10e8b9264ddea27b378fa94dac92068f8f5a28933c8bf11f5fb3cda35c8ba3ec933d0a8d)
(k 7 11 0x52992bf11f8ea1c1af1f8ec5c47dde539235f8bf56c61c7e3abd0d719e85468779aeb130c7aaf4cb2917e0874294247d26d7588f735cbf648bf142649b45f8a18f9df1d618f714e1e5870f0c387bbc61afd7a17a7917a4dd7e8d3259e73))))
(br 85
(k 6 8 0x23cfb12a9bafc4e91a4ab5c5d9aeef13712efb3be3a23b230fa936b841a945ea548ea75924917612f3d64889a3f1511af56b8919925525c35eba4bbec574fb8fbbe3a71)
(k 7 12 0x42a347a8ef3ee3a5b4294cf879ae64d74bd0bd5f99f1d9b99487849c8dae1eb0f4754a2fd9e4545766e8508b90ea59e9b41773b9e93d7aa3e8d2468fc75928f17e1063cabc91afd7a2142f50b0f17abf6785e95f374744de2a5dcf45d8af19f032ee3b61089abe6a35cada26af9ea15929d)))))
(br 71
(br 146
(k 7 11 0x2167f90eaf1424758f2311d0f55e21d42d325e3fd0b338579a506bf04a90f37508ef698af12ea523aa11429d5fb0c5fb3c35e7a15f371563a1b4bb4390d14e4ddde255ff1d0ff699768d08d91b5cf220d1d35cbb5faac10b37578a52563a2ed1a1fe43aec4ecd624cf2144919850eaf24623f234386f18c8730e76bf33d3ac9)
(k 6 9 0xaf23ac323aab2468792b699176496643d1d55cbc9c867a863a9191d43491986af8791d23a9764ac491a167f8834a54a2bc9d4ed924ad1d23f3b4a5865599ebf))
(k 6 8 0xb110d58b0c619feb30435630f61887b0da6a70499430d588fb256d343d7a226bd64abc226af2c5f614eb115e4b94f138782f626af2c592cf)))))
(br 138
(br 86
(br 60
(br 142
(k 6 10 0x7f95ec31fecf26a25dfeab1865599e7fa5e15e8730ccf2ae730f1de2adae5791b27535679fefb1fe3bca76188fa96ab6b88db0d5f230268aa9717aa36793729222e72ab6b95346c47ce55ec9)
(k 7 11 0x3ecc91862269721c8167cd46199e5d88f5795423ea64bdfe48d353fd561fe4bd9e9b1868f5784392347b0ca3b3c7b99e35caf33c2b98667a3e6e11eaf33e36c911eab519a415eff5e887a8c7dd1c4b94657cd43dc5ea1d2eff67847a870f0ef51bed8633cef48c4bbfd567d))
(br 78
(k 5 9 0xfb11d43a8481a5e8c84ca1d2e21df650b3c3bd2640849b5d46ab033e2749089cbcd740d463ac9)
(k 7 11 0x2bd862bcc767a84204b6a3d5ec906925d9e14669508c715ec315e4bb3df624cff558af08fa3d5e6964d347b8973263625dfe1f556bd21a558ab32421d2e6491f27697a4d56d75183190e9708b31a8443aad8e20421cb2970c318e72a13255ea514212efb2859e0c77d9f5623fc975e88d91b4bd36478af1819bbdc5795f4dd9f1b519a59285)))
(br 81
(br 141
(br 100
(k 6 10 0xc317a4e89c9b49d5592b272fb1398e97a4ecde2e534bd14a9d7babc0daa13d88f9b49d5584a9ec9ba4eab5eafc22634d34da8e8bf4e81a50a9b2fd7acf)
(k 7 11 0xd347c47d86f7024a4d6245c3bc8c4ea4d7a1fc9340556ef22e5e926618a54185d48c95a3ac35089ca3a24e571769880a3a29673370fb9cc5d56af097c8cf60f51de764c97a7b5288917a9511f3ca642ca524c8955ea95864044dcaf1d03bd37579e63b3511daba4e0b2979de6ea555afc23b375088fa6e89a4d564345d4749d2644caf57ecf))
(br 156
(br 85
(k 7 11 0x1931d15ea515e529f412b1f5782966e955f83ec8ddebd0952846b9de9bac45f89377a6435d624ab263a254778d749ac46797e77a2e993e88fabc4dd2abf26e8b9261dc8725e46ef5e9e4508ef35d263bcd70d720e7aaf28457ac477af64615e97c4c97bd51f6488ba6e8f992af25e8f8af9bafc64b5d4a6d)
(k 7 14 0x17e6d0ee498851b4589f69a0bf6183d90e2fd86a124da7378e9945e8ce35cef2fc9bb3c48e6ebd3c8a532464a14a128a1e5234b8951e57e24745508bf4ad92bd7b9cc22414d45e6f6d3d51d2ea85860af8ec3c474baa158861a5c8591f4dd86bf34d4a29430e6ef523e4ddea26eaf47d17529b42be3f1d64a3c5e96211717acf3cc3c2f59ebf4c8cf2fc1b59e2a9ea5d186679bc67a4d422fc5f9954b0d))
(br 146
(k 7 10 0x1de5da845789d77b4ca3a02bf10d275422857ecf1ae1a4891aea13690135d3aab0e6699562ac779eed30cf1be8ebf15e4197723a2af41ae24e97aacbd5f99f454eb2422eaf64a1a0ab4aafcc95e848daeab1de6bb4cbf5045f8872adaf19368d71aed30c235e82bf055985af19044afc52512af30b253aa5)
(br 78
(k 7 12 0x11943cbf0cf3de1e3dc43bbda61bd7e2bc20cdebf91af44655e226418e26babda626441c2d7ea52268f99e15f35112a508fc74832ed013bc8d7e112a548dae404d72252377aac17a4dd5ea52e9132569bbdcafa6f1da6841a0289d150ac9)
(k 7 11 0x579aed314abf0a53687bb3c509265350ad71eeb314abf9b9941423c9744395e6d215921e4552bc428d73bc2866e64b3cf25d0af879f562324bf17eaf1ead30bf20cc9579b54a8f0ef5e8fa2026ba949ba265363ec936849992791f4649b51226e80afc1e5ea8fb5c6b91f8e97aef17e47cf56b9a644cd7578ef5e9c48ea6646ab)))))
(br 141
(br 66
(k 6 8 0x15e8333c7d889abda6bd08331d422f52e31df6126c721a5ea5c7789380906af21aa769ac45999e1627bd349d0cf898b37baf55ec9)
(k 7 12 0x27223eaf80a3aab047542af34d4a4051d255572f19ef715e5099e40448e6f1d5589d0b380ceca98c2ab52afc5f8bf9587d08ca567d579ea6141a020bf7a8af2addf231426798e1855f378eac45782eabe3a14d8fabcda1eeaf4eb242c63a2c57a1de5f9f47797f1d1de48c41bfd7ebd698b32ac6399f130bd4bbdc61afd3a99))
(br 76
(k 7 11 0x25cd30ff2fe1a1fed32ed7a791763bccf899ee3fcf240ca3af4552828ca957e9d069b1d6634d7a0d3559f42857e5590f5991347cbf3bd7669c7469976bd3c8b31234baec5999e3d5deab0a5819ea282a55e85d9671f2a23cc0c3cbd44190ebda5afd3b2f)
(k 7 11 0x9708357976a10ff57b4c509014eafc1b46ba757ecf0d73c97e1e4bf0695d9ae5fa841a69a9536aac0f2af4eb245f89bced176486bceda68687bafc55b5c5fb1c5f95680891a849dafcab6b906af12f23250cedaed3368d31aebf0af30b253aa5)))))
(br 78
(br 168
(br 121
(br 95
(k 7 10 0x11d1328dc345dc3c86a7a2ac184ba38a94e629d771f14b868389ce3abd2264bd378d838a3430a941c4e68113114f3530853cd453c7531399765d87bd44f63e20c52a9e320ee47d4f0f09da3ea74ad33190996b98e53c8e3b03)
(k 7 11 0x50523464d312326c7321d571f1ea6197a40c1758652bd4bd9e8f52f6270f1038c9a62469bc0c871eb1355b1c2f503539468c9a66493f4bcbd1278bbd44febab7a4f1f55b5c147035389b20c4dd06bd1315e85d49dea81a9e1e1139aab592cf))
(br 141
(k 6 9 0x34d4a31ccf938a52648eab52f2f1262b55615e49ab59f131866788fb0c86a63274cafc5e8c929cbf6185eafc9aa3eaf5599e3bc294c955afc5eb3ce6156ef09194b0132556bf17a64b3e4ea3)
(br 151
(k 7 14 0x10f47c559668f8fb1771948d26246ab246bf8190f34c7fafc25cd75d97f235ec7447d1712657b5e3a45dea0a56baac5fb2467bd46794a227352c23ed1f44e9b1d64abc325238eaf4c22fcc92ac6ba4c558d343d4af5246bd938c91236ba4cbd5d848e3abd23e95b240c94491f91c7556bf21e44d92cf81a8c6488f95f1315f0f9a8fb0819e646ab1266792e81b263aad)
(k 5 9 0x8714e64b0c47e1a23e8790e811de1e63f231ae21ddec98eaac4761e11364c7606cf))))
(br 121
(k 7 12 0x1230c3296071934c1866f5390d9d90d5ebdc44cf729632698f51234dcbf0321c7ac4d56c71038c9a65e85f2273f4bc86a26bd22ef555b5c64b3c23c775d97a44d9e08db3a8cb486146a333d1ea5ec4c30d0a5ebdc2046f4291324e91cf5ea10319818399bd7a7953c3c8690f8c88da46ab20446d1338a34997a8494c21c4e71304accf473de9639c357a21e2df2b132a79bc6606bf)
(br 141
(k 6 9 0x17ecf17ea517e2fcf757b24898bd7b8c333c7fa56a3a03275fa6480a8e30cbd7b90f3259e0c940556bf33ce63bc3250155afc2f592cf93a8c5190f7b90f67869cac91c3d7a2267babd9285)
(br 146
(br 81
(k 7 12 0x1031865ec5c679de6baac3dd475e90d44d031378eaf4de40d4abf21a8985e94aaf1372cbbcd78bb4c49cc35f8ab6ba2e678a57bc64579473dd0651cef8e85ebdcbf5d881a95af231035f8ab44d036b92751d03678790631bd2389a6e8540c91984cf35e2ec9)
(k 7 9 0x6b9fe792472f1a6638ab6b99f13232698d72ecd35ebdc939fe9190d19e91c4d7a186679ff1948e06bf12a2850e29691c74f2133035f8bf678d321c1855e81afd4a2bc5f9760c26357bfc21c7957c5d928f))
(k 6 10 0x1566494a890a52f67b231765799e5297af72531706f4d4e2a68bd192cf42c4c81864c069a406c2206cf294c94490391c743de1e40cbd3d62648c919e63a99)))))
(br 100
(k 6 7 0x1663dd474524b371e63ce7a7a93d3d435d5f25859573bc5695f258ba3c126b330d2e0bd92a8d9e3dc899ee7d227253d55f1b)
(br 105
(k 6 9 0x8d21e8b851c5e1a4f42e8f740c354ec311342d1a3e8c72bcef8d842daef39e842d42af0878795e6ba8c6b90f53bce1ab1077a8caf928af15e1fc6f7ba8e1abd)
(br 125
(k 5 7 0xd722e8db1c8da1aaf1de4355ec30972855e23735080cad1bacc355acf)
(br 135
(k 7 11 0x4d50ea311b26af70869950e9758843c346f5eacc3dd4e4a451d0e79c357abb087518a37b85ec6d2e4348d90d7bd149ebd54ec31352063617a9f9ee7346c14f350debda2a624d5eb0d51b3c43546174751bc3795c8995a816793d2b4418a3a854f0d61841898a8cf237c357aaf)
(k 6 9 0xf32be1ab10ba8ba264088345d13638a305d51a3c2bd06c786b3c42d1746e9a9e95a29c47902ada8aaf86b0c4b93f28af75d84f546b12f5ae15a2268b9eac58e42d1746cad27ab12f55f23))))))))))
(br 122
(br 96
(br 103
(br 95
(k 7 12 0x8fa4e96a042464eab28447d254469a2e44f94e5123e792867a1428f8e81ed730b51cef1378583ea8e1e8196a548882ed03858409cd373d21f358f8a39428fc4d0b40e4a2863a21e8f97487a065a43c1765a86b5c18c6ba272f87cd44b6868689f89d1ca3a3a87947a0c464e9d)
(br 125
(k 6 9 0x55c7425aaf4a93a51d0d47497c46867f09ea14f22f49d97851e86a9cb497c5c5c8f3114a84e8f2275431d10a9ccbe269b)
(k 7 12 0xc70859ec34438539af0b26cef2ea7435e168e8ca1d58e44c8589393cf61a10e519bc9325a5d4ecdc3e83e89e9f502a39b835a5450d2b2d5c893a6a8e8a396d0c5d85d51b5d3a13a42cf493c4e1a1355394347c8596a041274d54f3d42c34f24344386f44546222939373d1372d2ea75430f20297a7a24f0177841cdd1f10193bbd4643d410c79a90291898833bd3aab)))
(br 95
(br 82
(br 133
(k 7 10 0x26a9ca824e5413f925504db5d0c73d90647a8231cab50cf479a3693857e6ec726ea79cc344192724f3524e1fc831ae87a5c94ca51cd740e829d1ae6390659d1e438992ac7b21c8323ef353943185271564dcc634d8f390d731c9e4dd1b434c2f33f8f32026b9e74b09f8d8d797c9c35c0d3b2d)
(k 6 8 0x44d031a677c8c50a1b270ab938818e6ab4e8559e69d4d8898e6ab27e9c90d96bccff1f0ef1ea3a24a9a9953a40c3f8d72710e55c3c559e71f0ab93c6e5b01))
(k 7 13 0x10b2ec96c045da7425b1f5388f93d93a5ab95d891c2c9290b91a3f6923e21e172d080c8dde8f9cc2224f68e91da42ecb6022cc51cee3e4d49e9479ada492a23412372d85c9c0d6f310e639aa3e21e167783aa44444aa85839946468f15791a868793aed3a9f222938ea47c3cd1d4d63e7320226e3e0ea40c9497c8e17032224453587a3a1447580c9c21e3e77886a0caba868793aed3aab))
(br 85
(k 7 11 0x3bc2958e4e5de7d2f4272af31e261427d2f50e750c7222ef3e8c729693bbc77cb54a0799babc52b1cef3ac0426c9e8190e42e2e21c85cbc80c7d130a0c7d36a563a4c0ef50af50e27aa123e87c34bd89a9c77892a4eef50aec2edde21e17ca0aa29a9963ea72268fa06c720293bbd0e9d)
(br 105
(k 7 14 0x27c30cf33590e89b1cd713a2cd8e0d72f2cc869274ea7daf0b087a46a36198e6b8bd091a8dde5990b6ba753f01086c4c479136386b81fd7e4e8797487a061b3d085b5d0e9d11e7790b6ba553e08f2767a11f3d9c82ea464e55795cf50b0f24610a9ccf61eef618ef42d0f06bc2e5a9544c5547a50a763bcab91f0f43886b5d2712d869430f79cf54aa7)
(br 125
(k 5 8 0x93889a7d8e25e9f6ba7461825b43a3c3d272a293c5d3ebb)
(br 80
(k 7 12 0x4e89f5da6c2958e13d52bcc9f53817b3d86a7d772712d6197a24a96b0d3a22e87b0d76ef07328d3d5395e14e49af4656b896a9e3614e6ba944dd866d47843a2eaf2262967aa786821e724e4d714ef39ea9429d4b2d63887a4692b5c879de63b0d3b0b)
(k 7 12 0x2f4c309d6b97a2f49d4f87f29d4b61c0425a8f5297a29c43cdd861f4bd275664f496cdc9d2f5af0b09d61aec2364789580976af11e8f97647e3a0f42046f1e8ea8f9e877cf50aa761901047cf586a72ec80a7a4f449c79cd67abb86a153e13249d3ebb29d7a79)))))))
(br 78
(br 121
(br 95
(br 150
(k 6 9 0x12fa1c2ca7947a1c3c4b8d729e071f10d4086353d4a21e7311f85aec85a1e8fc0cbb7525ea3a3640e86698818c2679865d27e172528e80a3e43d0b5d88fd0c2ec2e0699)
(k 7 12 0x4dca3c8c8d8bd1119ea36475f10f888d791a534322644ce2888792ed333523687b4c1fc8f328813c90f2ed0323b4b469314a51d17a4750252dd4921770b44d1f26f1b1354753139a96475770f23e11a53c3e3b032e88fcd440d4b85a272921ea5c74e3512364de5291931297292e91b0d79bca4286d794c8ce24c5238882ae16d70d7859b52308f35e6aa1847a0c369065d85cde4b09))
(br 105
(k 4 5 0x13d61a9c85b5c6b94ec7)
(br 135
(k 7 11 0x10b2168517289c9ca3a3e970a53f8a344d1aa708f2ce86858a8a5e3e47c9b881d463e7f26a5466296c2d4ec304a9de3e5993549e261365c92b431724ac7c93945918999ac4d2e2a3314b447a1a27c4ccb63e7126c15ece51d3528b234445d9e93589a354ebb17a5d84d626bb3b8b908725d625ccdd0610e9392eb112eb90ae4b90e254eebb4d931263272e438b0d4ecf)
(k 7 10 0xd7051c957a58b3cc708311e5d6385391ec76184daec20c9b2eac59e29c4f88fcbd32b319e8faec6399e47d09435aeb14bcb428b13468516268d26d1f5388d26daf2325a8996627c7f1314faec9eacca08bb30c871869596c7d4e49cb344c4c69e9290d38cdd8e4252345d1f05f1be970b23e27e2e85c9daeab))))
(br 136
(br 132
(k 7 11 0x137175d91f42d5e42d472ed7f230bb5f98e0f7474bc95cd59efb186598f630c428b34bcbd170c395a9e7a186ef1563bd873d8f8618f6af0a7618a359853a8d7e6114e599cc27d664d53d21ca761a161620cc317e53a8d9e29c61a3ca19de95a3e7b14e508a746a8d770f)
(br 138
(br 95
(k 7 11 0x21650da677c8c5968aa38bb27ca2524f2246a999c5350e832728a584f250cd3a0cbc34d0b919438f91d294cf21669a7e5e5251d292a0a944ee92a2a828ea7ccf93a3c5e93255842e832f47d3e3beae48d1f53837af443d1d329423ca82ab21e8eb3ca4a8a17455a0a7e4ea3)
(k 7 13 0x21ca311f42d5e4f4a390e9eb0ddf23127a286798655cf44ada4a230cb3328599866b21c49e868fa8e8224f4519e6198542286832f423ca393a164d94577aec11f3d77b0c4f84fa8cfe4d92f85accf30f09ecad9e45c55c3cc714995b3d36fb12f6383c9469f17a8711e51a9e1e49d2b09193ebd93a8c2f4f33d0439e4a15ecbdded3))
(k 7 10 0x1f6c718669bbc61afc3a8b97db3c3be4645e662fc3bcf25fb4e8e3ed9e9f05059f275f9f63ec9b17f2791aec49da60d34f957275fc044c8f61313dbbd624bc5f94e2347977c8e7a13e28d572709f59cbe024bc28d7e2f4bfa1c9d9f0f)))
(br 141
(br 95
(k 7 10 0x42c80a16bd0bd9bb0c5e9292bf1f1df15ab880a168fcecb5abe1e54591af64e9f23e55c8ecde2a22b1d23f0193aac80a162030b52842cd380cdd862028aa3f5731c34e16171a4c2e47274fa3c91859c055651c80a1620cb334e8f2d4f8a3d14d323ec34b8a742cc3246979de9f21677abe2a99)
(k 7 12 0x20227e2aa377af44b896bec97588247451453ccde2aa35eabc16251a7e2e2a228a176a29f5194711f5158c5df66985893b45d464c897c0496d1d0a9f2ac9a89914934ca74fa165b0b87acc27e5a7d858bed0b8b885a144794ea310a23e7111e7f4bac61ec31a68984052e4050b2d23a4fbed62c7))
(br 146
(br 81
(k 7 10 0x2ec176ef618bb17b3767a845799e28b231019ba2ec32edde6baac24661bbcd78ab4c42d2377885901919154f9de5e42c9ad5c4d586a78f91d1868fc066e216a2aaccf28a9f9391548d1f2ac2828181b3daebf)
(k 7 11 0x1672f15e779af231ae59aac6bb4ca3a4649c9bc2e5a13e5d83a9be8f431a651e4eb324f1f8aafc3bd86216c318652a5e5a2ec77b0e461864f9af151af0b6988088d9dc0d1f115809af2323e456469f2028fb0c35d2781b3c9392d49d7654e0233c9f6bc2d7e8f))
(br 76
(k 7 10 0x2fd1726280c3c4790634ccf5c90f45d0b59880c3ca4c2c2470187a5c475018f94985c0d7f2d041c3cab6782aa170f598af3bda65149bcb412f0f51ce250caec4e4e43c91a7d478590f0f29f69d057f15)
(k 7 11 0x455debd05d93a2a428544bb2714a505612ec543ba2e8587acc7d9a634d4a20d62559031a7151a685a2a795eabcd705d508d7968a12269ba0c9b26a2eb5e1e43d7acf06385852a468098c6f5e8d723a809ae472163bca2a82718ac8d562348123a23481879156b9759e1dcd707158616ab9af1522a8e8338c2a521667cd4e243d1d15b526172d283152ec9d3ebf))))))
(br 132
(br 81
(br 70
(k 7 10 0x2f453acc32606294afb26723cd4ebf21e184551e68ba3e856bac443cd7102f35888192e4bcc226e4b9af6b36ca57e28a1cc619bafc478859b9e6b164b3c2be9729e3e27288a5ca7878ab7788faac8fa1ecf6b88fc462ebb)
(br 94
(k 6 10 0xd33bca52548789bafc5faae162fc5889caad770f779a67917643d4e29d7e6793943cbb176731265daaddea104de3e8b9fe2a2bc4f515495399bafe1613f175d99ec9)
(k 7 14 0xcf26ab122e8fa943bd865c850906cf45c87a9c87bbcd75889bc2c6783fcdd5f1519e478cf9b9175ccf5920bf94cb429cbb509531e73796b0c5db252a2c5173bc418ef22a85cdda623d92af2fd4a5d0a725ca114e42de695618ef6789322e5fc2ccf648c315679afc2fe162fe3ec924d4a6d1662ad7e3bd9e444cb45cef2bc419e6558854461ecf14255b5d627d)))
(br 101
(k 6 11 0x3bcc718e8b8d32fddf150bd8b825d2ac32f61e294bd5f8a569a9c43d2d4a9173bc3bd174fa55923bd7abb117878309f477a15921df175d92f294fb63ac405d64a6d7221e77a15623bc64a6d7acf)
(br 121
(br 103
(k 5 6 0x1622c66ea10b989c3c44d7610b135c846a5c9b58b243251a51d76143374a522bf)
(k 7 11 0x97042acd6242c42d0a8d30cd353c3c59824ac9559a70b5e9234bd62d713752937558a5698972445291a69923375389ea54bd0d738a3562bf1a617ea117e8991aab1668993f4dd7ea585913094c354abf538a6847b244fafce27d08faf97e1074d9ba5a8d58b1c5f84dc8ca7cb62e12a53cc45f94e2f5372314756cb10ba3894f3d468a742cb61ebb))
(br 71
(br 136
(k 7 11 0x58a14618c77d97e2543bd0b30d5e8564897a95a73d050cf54a2ac9318e1566bcf55f0b33d926d17e21677b25627d11f4cd626985fc2c1cc99a5d92b16394d1630b1ae4ae2f332164cd3e47d563bd0f8bcf5768d)
(k 7 9 0xcf13e55a54778ab85a94619a62ecaf648bb30c5db252a31cbf5297435d56678bf529b46790b698c92fd8e2accf2fc85b25235da3422ac9578c96396630d2a30cab5f90d14d649f48794d64a14970fb4f88d64b1d631b))
(k 7 11 0x2fc6197ea709b3bd7a48cd746ac4cf0da324ab3e8559af0b192ef5eabc216bd6bb4c1ae22e6b8aa9577aad7a2e45f9236b89ea3ed72aaad1abb11f3bd92324da2ac649f6b146b1c29cb32c50234c5d9de972bc4f48d879a6a71367d8970ba9b64b3d7210b87acc2c52e53b0c34d4a6190b29b156490b192ef58abe3685)))))
(br 138
(br 66
(br 105
(k 6 11 0x3bcc725e25e6b94e5d50acc9784f94e43c3cd759848d2f9ea5aef5c90b21d131552867a35e5b2f63a9425ec75c888c3cd705c98f3d3a90ea6cbd5ec90a329e1e21f1110f9ba8ddec3)
(br 100
(k 7 10 0xbb1115e63c6c659864f9ae4452f46d8e31c32e5ab12e59f4311b4f9766b81672d58c6d8e23c96ac4b967c9c26eaf162c70a39bb3cd796858972cf35c0fe6ba5f37479175cabc33858cbccf458d74dd1357b1e7b0b)
(k 7 12 0x49cef0b135c58b3e860c78dac4a59385cb3ca577cb467986528b92bc4f94ab3978af1722e52e1deb13ccf6220b186a7c51d625cb3c8b8b991bbd970f16621a4798e5d5d8d731c4461e5d98f2715e6b98f0b3bd62205112ecc76790f18e10f47cf55f370bb0a74dcbb0f51bbd86a10c72ed3e2bd9e2ec96b0cc7162d72225c91158b3e8631e4efb)))
(br 101
(k 7 13 0xb167bec9784aac68ebf0bda3c3c8787da559ec90bd2443caeceea381e57a7f4b87f5f8a5638b92f443d374a90f21e64cdd7aa30c951ac59f430af12acf649370ae438cf4b8a563cbd7e17a47cbc4c97b2314681a471721a244955cb3e1e9b04386d97a958e2f49f87b4c528a52e42026b24d72bd9182c54717173230bd3cb0e1e0995c87958c8d7e0c2a514a4f8b95189f3caf5a6ef)
(br 81
(br 94
(k 7 11 0x1a69915e34dde5fa9425cbf34d323bc55abc3fafd4b41024ce2ab5797ec917e538bf55a8423e7dafd2a12e6997ea5aa8af2fd921de5f9cd42611275f9263bd7667a4477a1a246a71a6af3bc3798648d4ebf8d88fa7c8fabcbf17649bbd5679)
(br 82
(k 6 9 0xc335caf25c619ae23d5ec9087879de6bb4c11f24b374bd5e633fafc5fa445c83faac69a168f578649a6af3bd861394c939559fd7e6d)
(k 7 10 0x15640b3c33cbf9b9dec31123bd862ac88b3d7e99106445420ab77abccf222d73cac45d97e17e6b9278f9debb5583bd272d2224b50220542bf6791f3ec8fafd0f21f0b34c8f93d5390f4766e8bbbd862ec475563ed1f8ba7c2ad76bf14334ca8a5a9ec7c9355b5c204a15f8550ab1d2726d55b3d9295)))
(br 76
(k 7 11 0xbd30c25449af4c377b4c55a162adde69abc14e47a852abb14a18e8e67a466189ca5e87c2c8d91b91bbd5e40429e471b4bda65dafc4b4779a71d5788ec45762fc5fb4c678b133cce1572f4fabcfa1547f3bc879deaf2ecd35e9e42ad1b898af978cf0f2bd1561adde3fa957e91)
(br 71
(k 7 11 0x1e622af15619eab5f85c962cf0cf64aacc34b92332485a4e77cb42ac939df1d3cc45764446b9deab10f858792461e6971177b0d5e1de87b0cc969a54618fb0bac92fd8e13735d7e35c8da5f3764c2c50bbd5e52c91a763be233d10f3fafc1fd7e2552557cbda634c69b0c5092a42d1b1a72f64abc61a2e34e5e43b1c8586324ac32acfebf36885abcc710eb321642cab3fafd22a5)
(k 6 8 0xfb2fcd363a9425ebf8daf4156af19269b1d4a4bd4230cbb4a9b42fd5623e6baad7634c3ed5e69c6c35e166991f284919a6d777aad7a79))))))
(br 150
(br 66
(br 88
(k 7 11 0xd72ccc721ecb10d67917435ae294c963bcc8094e3cd8f1b10f97a373502352e8f80a1a46d8e6b865b3c23d866785cd1d669735e1f4319e6b98e27c64a02c78d90f11aa72ec29e1ecf35c29cd78bb1de72719e579ae63820e6e43d4eaf08f2cd92c78d8cf26e1748187a9cd726e4dd4e35c8f64b1de70b)
(br 93
(k 6 9 0x8d25e3f2921e6b99f0d18e32447bbe2e19eb931e1725086a7c5ca1acf878c90b964bbe2ecb21a2849708d5092ea78b90d678a727a8f4361e16653a858ef3)
(k 7 10 0x1e6c71dea321e8590f7783ce7b0f69a9c6192634c779a6c3538c7294c980887cd59e34c928a38db0c4dd464be36c985abc31e4a49d262949ea34d353863cbc64c7c46d3f0f80851c3c8d91b8b8c98fabc8f9a687a9cd71a6089379272f64b1e16b30c797946147171234bd5e63c044bd8e22ea357c2d9231cef10b51a9d8650d0b4bc87b2d9eb9)))
(br 72
(br 82
(k 7 12 0x10b478a38d8a765abc649a679996c70c77988f32c87bcd0e0c7799330b4065e40546b31564c8b320c4366e6b98ed328e47dae1c525639ade621c47d0b9799729196c72729d8ef4cc6c31e16f313235cada9e8f9ade67f808d324669b2c8fbcd4ebf)
(br 74
(k 6 9 0x2fc2fcbabb2e43bc8bae576c902eca57613627e16f332c8fa0654e1e4de16a35f8cb5cb3c6494e42d034047789cc2d92a3678a314e5fbcd76ab)
(k 7 10 0x196c9196cf1924c946ab02acd785bcccb6486ba4d32b30ab4c90f14679c2d9ebf19e599764a42ae5e1573925e37015f829d32b32ec5399e6491b4344bca48d957014cafde633c8798eb309f33cbf5c98ebb21aa76588d94e2033720685ca59ebf1de85a3e8ba1a55aed468d)))
(br 74
(k 6 9 0x28ccf071538ef33c87a9d46c30f31930b51885a3ef353826539879378fa8d9ebf1176199e558932ad1e4c8cf65abc798f3878f324a4f5e71719e45de7534783bc4fc2e3f2521e5f93d8fbcd56bb)
(k 7 11 0x8599ea311b57a6449c8590b93bcc8bb2c679aea3a68d72bd32b1053a5d7e43453aad7629a79c049bb3c32c2a2cb8ba8d1e63aec49501478bb0bf0b1af0151996b36486b9374359ea331c8d847b1c4b98ebf08f639ae25d7f69798c7659c46b92e22ecb5da65628d))))
(br 72
(br 94
(k 6 9 0x19e5fbcccb07967a8c2fccf51ca44b8cb7795e3cc571e615d1b015fc6c28ebb879ae51d7f0d1015f9ae2ed46ab)
(k 7 12 0x33c7d84dcd744e16a569842e6f1355b1c89889c7df618e6bc2da61e68da1aa514aab87acc33d4227d2a3ed0d31d1a48c8d55aec14f294051a10d4ca3469a36954f8406364c91b799d429cbb91a35561e4a11427d1568d678cb11f469a6f30cb3cc79c6d1b010a33ce7a2528da7af34691b86c2d4abf236638a314693558ab31d7626e55c3c6395713678599560ab3ebcd7e51d742be6e156f363cf616c9))
(k 7 12 0x10f7788dc3d0d69a9c2bec713d63c2d9243453c6e1e14e9f18e6bc2da6b3077a84c98f863a84c98590b31d9e80894c2c85b3c67becd33269a21ec333c1af0b69a9430da626e8f1254bda6c785a847799e23d370b8d2d5f88b1e16c99e869b0c35da70b33e1aaf1f619e87c353233ca686793e8f31e7a5d27a8d12787c354227a4f61e4f6168f222858f389b1d92bb)))))))
(br 94
(br 138
(br 101
(br 105
(k 7 12 0xfa5749a4a53df71b1630d21b0f28e9b84d94a4f95c8725e5ebf0a325e468b8a51ccf143842d1c2c62f1b28ef14f8970e3174dc528795895c7328e1f4a197bc4a389797ae526ef08b5f8b1162850938b925a39e53e1633714a789928512f4f9267943826ddf47018d3eef97a1c54ca116250a4ddf373fbfc3bce65c8bf43e760df2b43c4b84ad0ea13992b5cbbe2e1dea50c94bae65e4045994a50c95fef7)
(br 119
(br 75
(k 6 9 0x16b5194a88cbc0e753888a352c5c54d37256b5bc5462871b2e622cf09ebc4732e59e4dc571ccb95162e14a572e41f656505518fbc65e931722e5124bc9e8569265ef108551ae52723)
(k 7 10 0x13efb0935684a96c7921d3ef112a3c65e1cd0e7ba8450839a1d4a4fafc7d8e64a5fe4f47f87f27e8e954bde2bb0cf5f89b8d63fb0c51df69333ce60febf5c92f48c0decf23e95a4eae6054523f63a399c19c979dd261fd9f3712f498793fa1de2a3))
(br 161
(br 63
(k 6 10 0x4dc973c4123472e53e12a3ca5d870f0b997848c7d0f61afc40448afc86c3d86f726e869725083de762e68f0d8784768ea32457e28f2b7887bc6cf117e4a9eeb964b3c7ba1e4dd25649e2ff)
(k 7 10 0x1e2ff1234bd1f6487fa1b472ee1e9f1e2a714625f45244f27d84dcdea3a8de21729f1e221c579ba8d92cf19e4f83c4fa3dd22cf51afc7b97e21ea70975cafe4643d3e3ddfe51c37a229712e48afca111fb59fef10899dd220c22aa448d847164ae854bb259e9b))
(k 7 10 0x2c6cf0cf1fef748afc8b99e2b6469709730922244978fb244bd1f5d856c8ccf4bbc44352b7ba3e21acf3fc1673937a5c7f9e61e54d2f10d30d47475f92f21acf2270f17e2cd2f1f3fde20f1678ad2c849bdd672b1e24bd727fc7d927f))))
(br 81
(br 119
(br 85
(k 6 12 0x4041de868fa7c92a448310650a1c2732323e0fa50956469787d93c450eb11060c27d0838ba4e5588871092309f54a7f14225c2ac5c4ec9e22bb26e8b87d4b89c9f4ad43839aecee93)
(br 120
(k 6 9 0x7f2ec8593e4dcd349a46123494ad434dd9f1b13e27c378ba0767d4f9fc2847d95a4da612a9f5d89f13d4acfa9ba4c4f6122d33d489759f2f)
(br 78
(k 7 12 0x41bec4f8c6247433ecde20ca230c6309161943496466f00ab438e9dd2a41a7e5abf172a282568a9f20ed205992a94808b2b912b1d96b4c28a8ec467a1064fb4e4a23a475861bd234347cfb4a9e442545476c2a6a224245fa469ba464aa1)
(k 7 11 0x7d07b94e6f91891858528fa6b4f99ebf04fc5cfe49b4c7d9421f6792ea4ddeea1618a9a4d116786b12aa70d69f0c248b0c3c922cf5f9cc1fc9925430c6f3f9f4915f8809ac3e8971bd0ab122e979fc42a5697a4da6b9))))
(br 105
(k 7 13 0x27421b3b3f89d9fd672b0954e88d9c49549bec45e1a167114ec3c4ea564ae22436721664e61b3706b4e8f12753927d0d3f9272b3ee2eaf0296730b43c3dcbcfe0794be1f4721e61cdc37837a2d8648c4ac74552953f274eafc1672b97852c349d87888c3c95cbcfe1dc868794eacd3e12a3eae44fa757ef7)
(br 147
(br 95
(k 7 12 0x7f33c275866f071488cf3e8489c4554e92a9f13e80cbc0df1b434b996891a0c941f47130d0b35892d0492cb4f13f84885d41c953aa50ab2560297c8c2760207137a5636079a49069d92b2425636558732acf21432b47c52c953b11)
(k 7 11 0x4bd1107da55763ec44e5e88c3cf11e28db25669f1662ed4247c4dcfeb364bdc61a461fd4278a1ea711f8da6e8692f4461e4dc245365385541a754247de21e29ba0c78891214a147e361bd1347d254ea6d92cf))
(br 133
(k 6 9 0x324f7041cdd92cf09d2e41fd73479783ca7c5ca528da45ee0e291284244aeb39bafc579ee678f714b375fc344e9399b99e12392afdef13)
(br 77
(k 7 11 0x192af3dc28f2b3fafc879ee29cf70a7419e264d455e0c2f729c4be8e4966e245ee9d5fc8c3f9767b94e097a75e26f3255f170913191bafaa68b9172848f8832466e8b9bed625a9703fd0d254ea84419224eafe8e17f1b1429d88884cdc8f8912168e8b815cf639a4450cae859bc6c9b91b4a88d91d43236a1c7d0af128646e264de4a8fa7592cf)
(br 161
(k 7 10 0x77a2aec28b2387a9ca29661454facd92f71238f89f87a6e19c2965e4752a9fa394e13a6f2764a84ec8e8a9f7bafc4350629de23dc836484e954789f4a39ee915fb3c618a39dc598ab434f297186a7878b90a53266eab11d8fa1ec35f83c68e9ba0c8e8aa4dcfabf678b328427d670f324878552567d67afdee7f)
(k 6 9 0x11747c529063cc3ca383e94b3761afcc90bf9b83eb0e3eab064cae2e2fdee33c30e8e43676bf9b8c92fcab17ec38fc6c598b92957e166c92fe560f30f28ebf17ef189857bc47893a5cb24ab2fe3f2f)))))))
(br 86
(br 87
(k 6 9 0x2e4ff2464ddfe97011d726b42b24f10c98d92f25cc95c9132268fcbde3510d71e513649e30b1f67f8935c89344de2ef)
(br 93
(k 6 11 0xf3091ee25dae9114e0979e52a86c8c936b83ca549377aac7dbfc539fe51c7f9262e8ee4bcbddef1)
(k 7 11 0xa13c450bdc24ddec31deab156d70a14d926cf23678a4e1e24bd92889fe1e0c98da7c937b91b10f0ff37979621927f7bd0c9ea5e325ef277f8a3a470d13e49ae43bcf253897bbd26ab6b841cdc41c9c5ca6c39973110399732d9387d0f78d9ccb977a4c7d8f79bbfc10ab9a19ae2e45ca0e4e1138d8591a572854db259e97)))
(br 76
(br 105
(k 7 12 0x3dcbf25a8b84fccdfefb17f2b1277f9272ab2d4ad72ef0933fd5e1de7f4f8af0977dbfc1e4fa22eaf0fe9f25eaaef58a2609d4fc9c85a47371277da02ff5fc6c579fe13aa5779011e430cff27e869d5f8972fc619ff43284b313a9f7bc942753e166af3dc91afe5612393972bf898509062e4b27f13a3fafc508f73e8b92847d49449d54b224d06971558d9fe1f5e24ea7ddf2f)
(br 95
(k 7 12 0x1254bc30e36888619b54a7f0b99187d7f94aef23697867cbdde295113f954919fe3fc8fb0c338ff2fa8a163fd2330ddeaf1de8d955246b93fe5e1c459a471b7b861a7d9e4bc6197347186a53fa4426838a2c619fc13eb320ce23f86f1fc832a934418c33fc363650d1f0d6a1a0c93a16b3978a52444894a710ff5c8ff4894b2714a1c5230b3be4a9d)
(k 7 10 0x67cbc59a1a7916619e832ccaa2c4f72ec41b3cfe48c932ec88926cf77a5c33caa1e43bdfe3995576a10af4d89d77858a7cc309377abc4b89789b3e36fb09f8991342c9b11f3bd26cf043a6e3e2be2625c9f77aee5ef1)))
(br 136
(br 61
(k 7 11 0x35c5cc7c5ccac558855cabc7d92b67a74978615f91b2e59e17f1b2ac35d0ab93f8ab5d90f3dc648951c5f6cf4ed0c5f8ab6bc2c3de4625e91afcaf8d83e92a48d0a975c9230890799eac646af035e86794aaed5627a3cc3c25caba1cb49688ea8a799ebec30c61cacbb84a3aa14ebbc5f8ab24697ae5ae45df651c51cd792c5d1b0f7224933995625d7213e4bd0ca14ec8c4ea4a274aba1cbdded3)
(k 7 11 0x3fc779e42e61e0c6cf21d36255259391b2a70f48dde9713e083679ae954d84acad2d1fe28a794ecf5defb0af8d8bb0fb4dabc4f9364bacdfe26c85abc4d9064ab3d3a3dcd712a126954db3c85abd72c910e4f8f7087979eeff0b121cf77fc0566172af9585153f0f13d4fbfdf6095cbd26b96b84f4874eabc33906274b957a4c5c94327297d55fe9712f4990e9b13a2872728620eab2f7f92f8da7dded3))
(k 7 9 0x9f3fc27c9764bdc2cdeec314e4d9de24de225c9f2c5f62269b64b3c3fd2e12e6b44d928585c93b233c43d8ff4191325526fb77abc404fb7f84993e978fb58c5d5e13a555629703eac6467fabc51449d349d4a87d58a7dded3))))))
(br 146
(br 105
(br 123
(br 132
(k 6 10 0xcb17ef31de4d897a5d962457ea51865f92e3ce1a304cb17ef3398cb7fa8452a1632dfeb31e643486b5cb3428ef123899dc42a6c4a4ea4a90ad728eb360a7c2167a21652434b917e77cdcc2a3)
(k 7 11 0x167174368a45d0b1130d3fd4a01ea8caf290a32bc3465bfd233922e9b859c5d0b5c8cb13e5292ef327e3f8d72cd3e8586cb42fc4fb5e162770127cd73ce1a21a28e2f2b0a559a7cd717e8b85712f3386bce8a9d0cb4992f0871bd3b2313b17202ff4d89d2ba611fc4ebbd461fc97a1c2450eff5984a49da3a46770b24a542ef2527fa1a9b22248d0b9493a86b5c4a49da39437facd3ec1))
(k 7 10 0x13930421d96ff272146a184bbc45d82d70a1779176b8ef35cff256778736bc5e8a13742982ff3bcd799a742fcd73fc518714dcb35fc6d2224ebf0bf8dbbcd79689510e5591b51bbcd760c049c92d305661279790eb37f91326e4e62eb357879cdc4ec9c48ce45c9fe3ce6f095f85fbcc850bf798af4285fbcd3b2d09f7990b090fe4e89d4fb05af0b))
(br 150
(br 133
(k 7 10 0x47c4eb5c146ef39a363dccf868d71ae5dbbc88b3d3aa1041a8d9e2be360a342abd7209f4a946cf2bcd74eb241931f4f84dc7d5e2b5ae2ecad10ec110e8ba6ea377aac27a79236869565c985461752310354caea519e185eea310da39ee184891567f15e6ef3488830c3a3a2252c9d03067a3a6e4dca3c44f730937819473264ea30839b8c214b3781bcd3abf)
(br 119
(k 6 12 0x95215af3d0f733e12146cf8bcdc12f5fa8e12284cf4f501176f788813637a8e8ebb146cf142f747e2e9d109a185dab5ae296022ed09404c10bb2762e80a8e3eab067a46a3246f72fe031b)
(br 147
(k 7 11 0xab06b93e9d2ae2e86aec2fe1b1f0a38693a30c5ca36b31e63cd666bc44519ae27d175988561c352e28c86b0d7ef726e09b64a15728d87ba161a1e6325469b22e86a0c43546bf4eb3c4bd6651e3e264f36b88da459e2e4d76495643461a743599e4351f4ea8d7f01)
(k 7 10 0x156d709d8baec6bc0497a361469d8bb3c4a8da43480c6d2217e5da8c5097e4bbcd3af7027e1224509448f34ec7d7e4f455aec3ce129d23f016b8b946c4e97f0d17226d3b116789ba362461a4453aa124630ccf8d8a54ec67d1e1a29486a6f4748e122e50d12f598cf4da76229721a48d0d4de1251c4fc2511212f34eafdef43))))
(br 96
(k 7 11 0x618ff59bdc27586ef1fe51e16a709384a2e2947b8e69385b5c28cca1ee51985274e8953ddfecf1ee275ae30c1dc9b5dbdca706f27576539292753ed7a187ba7c8f9fea72bc438a14d94e57846d750d2753ed7858d71861cc9b07539b0dee1cd4e26cc34ea85df2301d566877f95e2868589ed064e87247135392947c9cc2c48d0f010de88aeddeab)
(br 132
(br 145
(k 6 9 0xd747ca71296baec5fbdc6b8bb2763e2fc35ce65c93a8d16d398bf4ea85ee9b0f75388fb255e14e3093751d3aa35f9af0b)
(k 7 11 0x7785b3c27616d70bb558cf2bd3aef1ee12e4ec7c2449d79bde861464eb3c65bddde0a39ae834ebcca3a8e16bf1fe0975fbcca3678ff3cc678f33fcdaa17b8ff35c94afc97a8e7f8ff3cd7ef7a186195e7b99ead0f733d420f750a4ccf4bb2c8f9ee13aa167a8dde05f1ee7f4eb5c64b3c1b4448ba834eafcad19e4f55e850ef33d4251c36ce57e2744eafccf64a8e1737))
(br 156
(k 7 11 0xff1ae8d42c226a71aef7a2bbc7f97646d9e29616c91ae7f99e42c6d7b885bdcef1eed71ef1b15e65bfe4611367c6c2eccf65bfd920cf81a27290ef80c6c808c33cdef0d19e808ef65bfc3dd463cc28cb39b95e3651ca5869ff0b5f8873bcd71ae42d7ef30bb77a8d5691)
(k 7 11 0x19e7b8f75fbcc918cf0c2f35f992a31ae192889fecf1e6f75f8f79b826d135d9ae27cd73cd7ef791d0c9b820c9b51b3cd76486bbdc21b2b475473259ea35fc9c918d73250a28f1345d372527bc8d46ef))))))
(br 134
(br 82
(br 120
(k 5 8 0x79a763e28c9cc4e169f11f44e16af226a709694e7f7991b0a796bce16bf)
(k 7 11 0x96a5deef31469b04bb2deed30f71ee5fbcccb9c8bf2ac7ba86ad15e5f9ef1b1ae34dee42d7ef332e5a9111328d064247bd146b87726cd732def2d4b841a262be5a6bc2c32cd7aaa1222541a28b30e21c5e6d732e5af769a14a8869bde8a12f1ba08f72fc7b97ef322e26cd37b9275fc465a9d049d3ad34f90b578d36b8a115650c4d4e1363fd966bb4deec1))
(br 66
(br 105
(k 7 10 0x13342c58a168309d60c4c58b2c32d6280c3c58a2242e364051b87abc60843c044fac596ff05653f2d267455889f27582117445234fac5e6d71262cebe2b8b30d793ce42b6b34f89f6bcb6221af2d09f24d372b798899363fd669f608a325d96f7)
(br 120
(k 6 9 0x9d9391385a7c44c8385abc4aca1c8e1e3cd232b291d0e3e27c9330e4e1729348e16a70a712b47d0b53bcc4db2e7a21e79a9c85a4e8323e8db2d46cf)
(br 125
(k 5 7 0x27caf35c46d36cf1472ed3e7f8c167d0c609af27)
(br 135
(k 7 13 0x29c9cb3c7fa5c4e8a73de728d88f86f9ea9cf7799ae0fef72722473da2a9d9606951a9cff67a340b1a3acccb1964d8793baed3e2cd012767998665c7c32e5a84aed2e26cc328e7facc4bb2dee1464b5eec31fe61a0c9b28a712620d2439734748e5a3fe12197233de8a8d5383fe8ac106594e57aca8aba907390b9079bacc68e1468329cdf2d67d0c04faeca70e2cfbaa8e722cd1319e539e58327)
(k 6 11 0x13665a7ca2a9c29cbba2b5c1fe9b49e8a045a9de6d723e8b8f37bacc8f86f3cdee67b2c88a6c6191f678659bd117bd0c2868da22b37b8bb24cc35387bc45ae26c51a9c88a868367c9e5a97)))))
(br 162
(br 96
(k 6 10 0x3fcd729c8791329e4e6b9febb24e49e26cf21e275a6f7123247171f691c9caf3fc91b5d762744de4ea11f646943130419969e9be1ea36788d1473fe6ea110e4d9464f9274eb4dee55)
(k 7 11 0x2643de8628e4f110925d8f769855518791fea126cd365c241330f5d8878792fe56cb28d9ef10bf3dd2e3dccf1ee67a664e3fccf3dc9182ad1d7e3dccf51c9ca18a393aee22234a70fe4da5c91b5cf733c3dccf2ece22ec2ad1d234cc3c12f474451a4dafc6b838cb52b7bb4de69d))
(k 7 10 0x2227f42c499765399e5fbc45d846aeca733d462344fb4deec10ff3dda65f8f72fcfe5591d1a6794e92334c5d92e3fc4bbdda6cb8488987953aecaf11747d3e44d4e678912757ef317e47cbf5389767b2de275))))
(br 142
(br 82
(k 7 12 0x56929659471f1362b5dea70cb699de28ccb15e5f9df372acff8f855bbcbf80a4493942558ff35da62bcd72ae022854ec112f7da2613797a8dde3be3e23ead3ccc153bc46986b95efb3bd1f969921e660c4de21a7111e2c143861a472d3c48fbcd7e17f0147c5797ec905fc7ce2f11de4047f5f995469d)
(br 74
(br 120
(br 103
(k 6 11 0x779c4cb22e1c63e7db0493bcc3ed828d8ef65d1c518819471f3ed8228c538a7a3c0d960e31f799bc4f9968f9f626ea377a4c13b1f51b242871f286fb608c129d96ff)
(k 7 11 0x1fe28dded31de4c9828fabc50d1f388bf799829d11f79849a6cef57891c3c37982a389b91c7cff65a9c4bcf3899f64bd433ccfb878f314e4dc8cc90e25188d60a5e65d4448d4f438f89ea5ead23e7db0411cfb11b1f4395147d4ecb7f84e526a3286499397fab4498677fb2ddebb))
(br 96
(k 6 10 0x23ebb35c538bb275ae679377fa842763f0f24e6592927465a5e93bfd7657839a4cbb13e9d6b84fa3430976234e69b67bec3ed3a275017f84fa75aed3)
(k 7 13 0x499131f0ad9b8ef3ee36cf0ef47d56bb1373fe3e33d421fecb6490133c5d99e65ca45daac5f8fb51cc967c6e5a910c934c928895a15ab11ae7faedf60a724e529ba8c559fead26e7fb2e3e156bb12e3ed2d5dab44892e3fd76cb23e7d8619b861c3d4e43cfb22eab5da8ddf091de2fccf21e49d923bc5d545a3bec30c7e5a9f48c3990193c6c778efa2c45460cf6ba028fcb5e69d)))
(br 162
(br 50
(k 7 10 0x67bcc78a6433ddecb0cb1e562d31e62c4fb44cef65aec44d6232d133ec89c3d760f387c4d4e11abb2c5de3c50944c849e2ef67a8c2fcd305da1e5e33d7efb087a4751468d72fc87a2e6ba7da7134c887bed1329cbf0a189b3ca4923b0a22ef51867c4de69d)
(k 7 11 0x25cbb1ce7aef27478a26f310f3fcd33bce629c7797669a85e2cb246788d76989d11abb33df61768b8bb6b99e8d89b04146ef848cb08d6093265bec26451d3ec1879af130a151996ef5d86594709196f11f6468ff50b059e1132ecb32fd3235d828d1de246d7608c150cf53a55))
(k 7 11 0xbb236889fcef14e09f21ca38fab4fe6986595a972ec8da1ea377bc493936899132c5dea19371a687a469ba741fcbf89bc5e61a6ff05d9a6a17fc248997e25c899fcef34d4256bc59611f939a6870cb43bc46794e26eff3c4fe699e582053aae1e7f19e46c65bfd3e10eff55a346bb4c284a7658a734d821438fa9c21e3e7faec57976ef56bc6aa75))))
(br 82
(br 128
(k 7 11 0x1394bcf33043058697c3d0b12e5f8972fd4608325d0aef658fb60ca4778cb4bae47995a60aac388af42824e6385afd3225ed76085fc7de60891c57f5388a7425caf3bd463bcaf978af196977b93949c20c99938994ba757f1b)
(br 143
(k 7 11 0x40c78c5c598bf81cbd1b1ae5397ef318232cf328cc123679a76be9b17e538893dc5fa761e3dca715a7f84d0c60a3679c9c6195665909a184bc265e8dbbc2b46bb054235c97a36af648a35589d0959c93aa31514ebcd7f0b)
(k 7 11 0xd343caf35cbf0f14a90f9e97ea70f332e2e32e1e45e36f71a6579ae24e69a7caf12f27d82d72fd3afb25e8d835e2e87b051b4453a3044bc451b5392f42465c3c6597e4293b1b27a32487993434ec45ee0c16bcbd1117f1b14e418f1618a35589d1e2a35fd0e16ef)))
(br 74
(br 119
(br 136
(k 6 8 0x10a8914e325765c8a70d73c8c2bb55cf4609565cc045c81edef43067a8c5d9ee8f3128645d23988bb7dcf68a9d)
(br 141
(k 5 7 0x3dc949ee24c99d644eb259f171e2919930b08549885648608a742d564701)
(k 7 13 0x8ba164999e426525584ad37678618fa53172470b7889333cbb23f092470b23f0197a8c42d17678cf5c8bb55885a2ebb78ab45399e146cf8b85d8c350d3b0f13d9c87d516af171e30b1293c57613ebb30d3b09a389d13daba6e2ec30b3de24f53b1743eb229c9d91b04324bb0a31929767cdc33c93518934f9772910a5352eb98b89f25cf72ee1ecb)))
(br 143
(br 133
(k 6 9 0x8d1829b8c14ea36a114e0d6930d7235799ef10ad23678a8d9e6bb246b992518d756aac09f93c6c6794e245873951855a449d13e51d464ebc5e6bf)
(k 7 13 0xcf0de4e646274f179a5c4bccf519968d9e6bf1727893ac91e6ab11b2acf229ccf788acb3d828d156788ab07d8bbc54640c4ec049915678ab65e45c914a4b93c59617e55a4456a5cf18d91b3c58351192918cf43c8d957014888548c6bc0467c0d722fcd72acc33245f93e61d1c78c8e1343094b0c949e2cf518c3609478d9e727))
(br 125
(k 6 12 0x222bb13a1472f4457614d1e35569a4cb1222bb8ba7c24cbb8b91b69abc5891b80afc2ed5a4049d2ed820ab5dd0e22d709f1cd1746d824bc97c5c4895b1b1824ec4536cf)
(k 7 15 0x11743d0b21e85d0c3d8c22acf242c44888d313669a762e24e9d85bcc7b8c94dc272a1a9d8667d4c5d9ef23878d72bcbb3dccf28cf10f15d99ec121e4f99ecb0de14ed73f8f14fbce2e19eb98884f81268599b4d5f1743cbf3dca184ec9c4dc5e620914b9e29baab3e372b1ee42c2168664c6d9e1a6853044185d6365cb3d3653d0c429827d878a3c6d7e3ccc1445af01))))
(br 66
(br 119
(k 7 13 0x10945d0b2b4cb44414e399e24ed1c4ec8d822b49f658a70a9c5d2321f71a2a746992eb988cf44b88889d64b3cd34d90135c8884ea0d9249b3cd34f9772f1a6568ad6589ea02b927aa2a762224c203554bb3c48c934b9232aa9364abe36f719e878cf2ee2e4e814ecf78c251742ca19379cc3e8e4bd0942c2e6ae1f67297c5c94a031b4992f2031b9191b049b4e02b905d907459ea7622a3)
(br 105
(k 6 9 0x196b13ec3ed3a5883b9631b80c3c46c87809622c4093aacbe52fb8babc65a12878599970f80bdc2c66e304f34e8809ee0e29325e9758c4572d7)
(br 133
(k 6 8 0x10664acca72bc88992cf14e8d8cf4685393aaf33de2236af09ba6d46cf64c7c9b824c8357cbd72d7)
(br 147
(k 6 11 0x5cac49d30c4bd3abb17625ebb1770f7da3e80a7c8f98622301202c959bdc7ba7a8088d9e2f330e3ea722e88a3650d1146e024dc53bc51b8fb3c9b8c13cd3a4bc80c4572d7)
(br 161
(k 7 10 0x237011ee1eeb988b5c58851b25ee46c4bae622cf19e246973260251cf13252384c7c21d3a5c85cc065e46cb9274bb24661a9c4dd964194ecf518cf25c2e51a38a9c5d99ed758867b252347c33e365cc05ef0f)
(k 6 10 0xa735cf10f729c9d3d90e3c49d7990188a5c25e51abe3e6b8a9c3c4dd471b67b24659014f88dacc3cd971f7b9011629ec5cf722e918b11a5e71f5392b2031b1931f67858ae445de69d405ae8d))))))
(br 50
(k 7 13 0xf34451b23488d0d0b3bc45c51e8677c3d0b9b89714e4f99e4bac636a321694aecd30a31465dbbcd38b867a8cbf3be16f103ea8dde6b8d722eef5d87f10eef53888bbc4f91b4dd468d67b044c869ac62243c34e2ef30b14fa1e5f9ee67c6c8b85453f1743d7645d0f49d9ec1958879ae46d7e9d0c132e2e3061ebb33df64244ec6ccb14e5d8a321287a1d3ac11474e89d7bc45df45)
(k 6 8 0x4ea1e7146c4e8e2f332c7ba1e3ee361ef0f25e7bc5cde2ecf791a642e5624e8bb275f633cf71773d0bb9ea75df11)))))))))
(br 86
(br 138
(br 100
(br 99
(br 78
(k 6 10 0x3ed3744d25246589ee89d0c419ae89cbc9b9514f4b10aa4dcbe3e4f5517d89b89c7426e6e26f3d7d90b26d3d9290b067975029b89c2412f4d9d4d622c83106651d431a1562b9)
(k 7 12 0xa1c7c2bf5d5463f2f116f744c49c27b1f43d0c8fcbcfef123235d0e1acfb35c57c4c11c63588632acfea145840c3d90e67d0cd71f055c7d6297b5c67c4d2e2166b12f3d9867f0d6439437bb3d1e6d0679434bcfe8711ef714346d2f4d91b4b9acd22c418cd6125628f08fa273d35a6d720fb35ca1a5eb33fa1c9695e22caf9ea2611e5e6b0fe8592f8ca6a9cbdc3ed1324ac54a85))
(br 87
(br 133
(k 5 8 0x45d672529645ccf51849ace5e2cdef370f75c92f9bb5c4dd9e2e5af13)
(k 7 10 0x8b9ef1b1661646b2cc8f9589b9731721e3f2f0cf3c91733d2f2a88dc8c3acbc4e9271713acfa88ff4bc7f93e8b9fc4bcf69d097c4d2e44c2bcbe6e6bb3ebe9b1090879ba3c7bc6c4986b893979ad9eb942867c6c8f3c8849133a96481212794ecd4478cf8d9fe3fccf5c814a9397a3c7bc6c3592f7bbfc7f8d74bcf749ae50a2a32f2e53b19))
(br 78
(k 7 12 0x4451f458c68bcf445d1e445f62125ccf63e9f3dc1de86509f626e41a267dcd50b11f2ba6e122ac7da3e9549c4ddf67f12a9b8e84ad1f3ec5149a5423e754dac572cf07b0a13fa1cab33c9fa1a5e23e26f1f9790392a6e1219e7f0776791f97a6e3a24c49b3c1ec7f32a7d72d7)
(br 75
(k 7 12 0x40d0e349541e29f1eeff2acaa791567b91f1ee97955fe7513e479e210f091a5fe8521e1fc8cc6cb97bb2c27c935c8368ea3cc7c935594325e9378b5c23e4911b8fd44d249c55d451b8ea12065d469a955c95509b1de3a26cd34323c44ca34dc7c1a66ed73c8cb26cff23c9ac24a1a4e0d735a4cb19aae50a1dc89b2c899112851f4d88ea8c7565c6c4da3eff2264dd136baac9a92a4d4b142ae4aacf)
(k 7 11 0x172fb2ccff1713e54d0e1fd86065439fd96f71261b449a15722844391e97a148b9fc424fe36a5e939b82952f93a4de2d70796b87ba3c4250a49cf747cac4d9571332ea6127273dc8fd7cab8d8cb2844191b1fd1e1fc8f5088f35d261fd966d286479ae8f9967911b3dcd242d3584a166ecf)))))
(br 85
(br 88
(k 7 13 0x40c1c5f71123f2d2846b84b622cf4b8ff1f6cf3bc48d2e43926d75d92314f0325b110fe08eef45906a1639b4888cf35d421c467c0d2e33c7da5c2aa3c4bbbc88b5d767923219e639ae7d4766a18e6bcbe462cc91b5e5a33cff81884b3c97bbcd71df232861df43a4bfd424991f26afb11d8793d91bbe229d)
(br 81
(k 6 10 0x1c4911b455021e6e93a2e691429d7793706993a2eef67b0c44e4688913678879114b65e774643893b2713b356b91d0f31124c97879889266922e6b89d3ba05debb)
(br 74
(k 6 11 0x14e29c1e622ef28653c7cfb4eb0c50d234463e7d91f5391f26afb6788cc7cfb7f92d11347e47610eef16b94312fa1cd4478ee9a9ff1f13a52cf3110da4ea4ddebb)
(br 67
(k 7 10 0x23f2f7fa227524c49a4421e8fa454e1234d68688a75dec31e225eef369371367d9ec599df43226819de4e5672f3f891a844be467fa22511ae814eb1c4d43b9021de6b434461e26b5723c5398f438f891a2649b5e5e3edfebb)
(k 7 10 0x24649aec4092f3fb1c5d9de539ae6388da5e9ba4d9e910fe3aa224449d4f897a743aa5e977f89d6b84f91f7791f53a74678ef4ed2d8645c889fe9723e45df64d626cf21e7f87f8f91f89a9c9a8a17f8972ae8ba3d2f0ee4bd2e22ef1223bd1e24431a5c8f9192f88b5d7679)))))
(br 120
(k 7 10 0x48c4bcea9312a4c8833aabc46d021753a49acc44e5ec7113978ff4d8ff8c8a3a8c9377b2c12f8ba4d4628c3fe868715e89a4d66166a19fc85c4c1df3309b3bd0f4344cff2f63a948ba1e0ff43778639ff190ff659fc21d3a0eea35d8af10252cb43ed0ecb3fbbe9624ec743ca199650c3fb2cf2ff0cb438cb3cbbe7ac3)
(br 80
(br 103
(br 99
(k 6 8 0x2267f2868c9f677a3c8f858a3e6e7d8852868777b0c9784bd3a879992f26ef7a185d13a9bd1e269b25e9392d3dc2ea742e9fe55a18f744d2f77a3283)
(k 7 12 0x2134719628c24d96978d810e3fbbe8ea324e6e6517626ec3488f728d2688a3c3e9378488ca6eef6195e1e41e6a6690ef7dc2576811de9b93732d5e4648f9f665cf4b13dd761973d27a5d21c8cbdd22ff1ee5184d9df531230f3ecba10685a328728cf710e519377bbbd860ef20d37a6a8c9b1549b9de43d37a49fe88c7477c25629d))
(br 97
(k 7 10 0x13b3d2c49f088c7d0e23c8358b1cf70ff3dd063de4a2bc2755f3d2c41d4eef79bc2c13e4dd5f3d2c5fe2747f94ab1638cb13f4315f377bc646388f5d856e22874e845d1ebb15b4650e9d5189d1372329bd34f24ea3c22c87a1a72c7588a1cb53925a9d25a8f94391b1c4c8ea246a3c953943cddeeef)
(br 79
(k 5 8 0x11b28615632ff12f3de3642d197fabc7fb2c3ecfe8590b13665906899fc93a168cac50ac7)
(k 7 12 0x1fc3fd0ef735c7f8630ce97a1e16af0937f9de3dc21d26ef4b95ecb08f166899fcc62bc42d1935bdc97a8619d114e47bd0c7bcbd0a25ea19544ee8697995227f43b1c43888a1c931368c9192abfd2e3dc4e91eef2327d9deff5d877a1d9612e4ecddae2cc22c77a3e1663025f3744cef32d4a55428553bc834ea1d8eb1))))
(br 75
(br 103
(br 73
(k 5 7 0x8531cd45cc9c8d93a5cbbc19687237139a9defb0fa4e88d9ee349952319)
(k 7 13 0x1f71b27496b1c34a5b4d10d6598e751964dd0d10a21563439690d9392c3c93e43847e267ba5eef23e5795532434c73a87523246e5a550fb8492d5ca156221a5ca7c871191e4aa990831ccf27565cd4778a1bbd2b8d91f2e61e0f22c4951e53a8dd0c8dcd495a36ef7dc443c92a464951e4ea3ecef4389abec4d5f677ce4b193a3cd0e964ddee3ec9a9068540d62ff))
(br 79
(k 7 10 0x3592a9d0399261ce46514eb5c4665e3eec21439dcd48ca4e1a0f74c9632d1ee49c66362363de8647c852bc8f95e5597c65feb30937783fc3d1786972cb276919432c65a1fc41ac50a10e58becd744d3ac7)
(k 7 15 0x93117539ee232f73bd0e1ef190f78b92f43bbd26cb25a7f91997a261ac8492f969fd0ec71663ed8e23cb915f5c8b997b5c3ed2338829511969fd19246ef3690344477c8d3a3bd0ac73d90f4bd0d1354350ab323e97897a9477c8cb647cef8890ac743877a148cc0c8f9de40e32215f6c71198188742acdfe3bcb321a5c8ef4eb5d26b1)))
(br 125
(br 60
(k 7 10 0x1768f17665a1cd728e236889fe2e7f91722f0d3fd969f13a22e7f5787f27caf7f8b115e15e65cdd467f1614788f7faec9692d10f3522e43cf6229d77b0c6b9364647f13d88bbd860d33721ccb489114d4ff30d5e15777a3c1fc9b25aef40d4d0d23e99bfd76cf)
(br 65
(k 7 9 0x9d0b34ec5c619965dbfc10f114e996162ff5dbbc8b8ff13b174f8ff1fc9bbbd86af06927443a467a10e89a753e13e3f9de9d0634793e8558b1c5798e144b94289b9fecb4887fa442c53d88a74760874e98f472724dd973527221c9ca5596ff10e5793a2668763c44aacf)
(k 7 11 0xb330c32d0ebb1465d84e91eb11114ea1ca693a9b83fcdd0ea361bbc204932c50a52cb34ea7c4f976d70d627cfe47d764e89f8987f14a3bd3a8713a429969f05580842b0dde8f58b1c2c51e2548f24d761de89a1c24d72951114393e254ef47ac53a1869b9fe65a1c89a4d22cf)))
(br 65
(br 135
(k 7 12 0x10eb332c5d996b10a227657c344665eff25e8688ccbdfe9d5983fc34ff65a7c42cef5790a14a7fa16863be221fd960d6af2229d10e57aec658af27479889fe96275622870d135a1c649bbbdeec307d95881444a1a5689cd5721025193b431462055e7d9b84e997197f842d0c51b2e1acf)
(k 7 10 0x49a16918b34f89ac6c57cfe2cd5f3761bdcef1863dc9f10ab191b1c05142ac58e21457a7cb15993d46d270f742d0c215ee2cd5f376193717648a1cc726e2ce5ef765bfc7b935638a19f449a3e6e32e1a4eccb0cb3dd224ed0dfecf))
(k 7 12 0x21c35e3abb32c4e9478680ab0197abdfe48c59bfd969f0339fe4eabd661533fe33431fd4e42c42d4e9b9fe42d0c85c451e23d371378f9351d50b4311e4d51d4ec45de3fd96c31361ae85518a76190d21b2b21b1f2864ea1b1335d761225d1470d3fd96cf))))))))
(br 146
(br 120
(k 7 11 0x14789b5c57996ef1963be262ac55c9cef0ab48e26758f8c724e214af1e5fe77b0c6ba3e3be467faae7aa70ff3bd8630d2719255889a3b274fb5c4259261bbe661233cd36c90c96baac27cab6b9ff27027cab84b5d92ef8fa74639173fc8bbbd86226c712f899238cb5c6b884b5c89a9e471f3fc45cff8fbbd56bb)
(br 150
(br 78
(k 7 12 0x31c4f8b967d0c3bd176189112ab967a3c6193eb308fa1d8e578f710a3de4e87778408f641aec194f640a8c2ecba3bcbb49902f7106176061df112050a8767a842a8c72cd3e24c77a649521a26cef88a128767a5c425de3bd5e1e48763881a2f1f13f0b6b884a1c2aa12a31729567b247784db1c61c7c5d992d721630e3eef43861976ef35d4609ba1b3c48a12ef0ef61c7c64b5d2aab)
(br 128
(k 6 9 0x3bc2cde6f708f9bb3c97b1c2ccbb7b89167a34639ee434b931d3e32c25ef335b1d4a2e47b9278f91f49a459e9715e2e59e638f2c918e11e8fa459e244528bb3c9228f12252c7ddeab)
(br 158
(k 7 12 0xa7192d7192ef10b21281509924bb3c3dd66648c961850b0c61bbcaf35d26538ef0c977c242054264c2d9f370c96b8d79d88d25cc98b88d11a973259eb922e2ed4226cd711af729d3e6488f9ac1225550a1c798f342c2cd0e799fd42f722e7992ea752840a84c90f74898242a359ec70c77792635cc75382287946b5c4090b4688aef5d937286ef47cd72559eab)
(k 6 10 0xef11f55a9c232c73bd8647cef55aec35caf2eca5976c75099227c2ecf24a9471f12a2ed46ef55c2c10691639564dcab4ab3c9b9176386199f2742c67cdc43986286799067f4f99ec75092ef7))))
(br 132
(k 7 11 0x31caf3abdc579fe77b0c4e8ea79861bdc8713aa38589d77b3c6791f42c9528c790ef3fd0e51a853a216a140c4998685c7e7aab23e07363a35ee1eea123463976798583fcd7858a4a970b8faad3b230850f22155e7585877a5c1470b4de7a85678d70a367cd440d8e6b8d73fe3e67a6c639ae35ccf2be6e23e9bb3c57b5e970b0f230ccf428cf39861ccc4f90eafa5bbd3ac9)
(br 96
(br 85
(k 6 10 0x47a1624e9ea1d138fa9c1d50123ebb43bfc80a1624e8713aa38f9134e451c9d76ef24ea5a7a10ea13aa021238fc4d4e40d3ac721a5094b49d398f89f2863245c8cc9c49cdd46cf)
(k 7 10 0xd731c658f742dae9f1ae1ae59bdd014f87311e6ba4c35b2c7fc0d9e236af0f78d9013dd8e9f1de4058e26e7521d177bb0c23dee3dd2735881a748d2058e9bb3d07190af31e162bc9e8c73aa1c937b81d6470b1fe8b8c791bdd3e0ff5dc64ef0f25193747cef43c2c8588745e3209bc9d0e9d77bdd861ee9d46c43b1cff0f77fcdd9ea1))
(k 6 10 0x1133dcea9ea02cf10b7ba948087ba9d8e5d8c7529872313d07944d8e758583acc59ec91864990b3fd9e42cc730e4623e7f9debb141939470b33c858bb91cf4254a319f4b8fc055691)))))
(br 134
(br 82
(br 120
(k 5 6 0x44d82d7232af03aaa31f89a9c0ff371398fc4d8e28c9cc4d5f0b)
(br 96
(k 6 8 0x11363a84ab15e6ba4c43e7a55a9c4392d7d91a55c044293b45e72468d732c79a0e3226e65cf542f7)
(k 7 12 0x9723463962fb18e1d47f7b962a121621c20e7265c5cf37b89753887b2caf31cf780897142c7125632d038b1cd78582ae8620cab25de73d538a72bcc780885b1c53b0c8bc6c43d1a8cb2c32ce64050a43d2ef37b90f2ac31c879fecb4690b24c7f5091f55cf420c8dad88d1f6c331cfe55c067291050e5b3d53830cfe1fca12367a32e6b0f4b5ee31ca18979aa156309)))
(br 154
(br 96
(k 6 10 0x404a713651b3c29e1e465ee3dc4294e215ef0f4f821d3949caa42c3d9e831ee32e0213651c3d9e8d1762ee961ff4b4394647e26ab)
(br 132
(k 6 11 0x35ca70f387bdc7b9f6c31261fcff21ef71f6d7428879fe7965ac41767723695a266ba14af14627ca33c83c9d52ecb8791346c1d52ecb7db3c7fa1e6792633e5aab)
(k 7 12 0xab1629715612f1f87bcc7d893559012c44cd5b5889f33e02fb42ce45d9ee3dca732c5daac57b3cf20fe30cd6c70ab8795e67a8c6199e3cccf4bbde0233cc718e6b93932eb25c95967a15620a7bcdee27cf31eec32ee1e2870f67a0c618a1b1d2735d3e67bec27ccf7b962970d75195158aad3b2d)))
(br 66
(br 88
(k 6 11 0x679fd1942c27c41b3e866b89890f33d0288d0cfe8cd946399667a625ca344b8872b31742ccf468469fcd719e59996ff878cf3fcd77d9173fccf2221fdff4326f0baace4678f73fe8709)
(k 7 11 0x9329c0fe639a48d9698301020d8e3dd1359946ca9d0f7599f632de2849d432d422bcc70d2a741853a16f12850e28546464a17bb0c3aaca2729eaca9b0849fd96a123495a4eff87913183437d84464e4de161ef1121e7da0687652365acf))
(k 7 9 0x4997629c9333d462354724def5115114265d0e12b11f61dc93559132c52e12f1f24de63ec9351d231f69195e32d2f5f246162c732d2e5dd0e1232caf1566190ebb18e30d5f0b1ae930a78f98e142c761853aec85b1de61770f13f1f65d95e275))))
(br 120
(k 7 11 0xa3244559515292ac10a560abcb332c6182ae86c94aa7423ec132caf0cb4f84ec64ef61cf4a19e665c4cea32d2a47c63c4d4aa70ff3bd863ec55c7c47cf243c641267f55c4cef0ff558a73fcef618cb3bd27553a88781dce246a9e3e22687a3f436b88cc7dfe1dc9327212e3b92e871f77aad2abb)
(br 78
(br 154
(k 7 11 0x8f946ab23e47cf247caf46df647c57a3e7987867a5d1b64d442eccf7d887bbcfb3c84fbbc679cd930923e25e79b1e023bc79b5c8f888a36abac5f6cf3990f10e50d2f67bec7d92f77a3eab5d89f1e423ec732a1c2cc9b9f68fb1ca1b5c419aecf32ac435ca1c7d5667a552f2d)
(k 7 11 0x1e4679865d963192851121e2ecd733e32f311f55833e4e8750b0423e3cc3c588f2fb077aad766189367c647791f40dae67b26a21de8fb2612055c7d92d708177a0647e4ec31ae618d723eef55aec326862aca1b24fba9864a5c739b8978db3e5a95))
(br 96
(k 7 10 0x3fca12ac47d86295061192963f3d44d56a7075478fb7f8a755aec4683cbfc4f94ac77d8ff14ac755c04228aecdd0623e65cf4479fe96c051a1155611e791571926e4de4e4dcab3fe32a11fe9aa34ea20c96a344e5fe4189cbfc7346bed2acf)
(br 132
(k 7 12 0xfb25d9664bbc25cab8f865c3e7aa707db1c973a865a5c64bbc46d2f0cacb488444e6c725caf3cbee6acf1de31df611e65a5efb6792f12b1f0791f6559ebbd56bb07f3bcca4b66a29467a5c7db1c639554bbbcda206cf2ec7f9ae67a5c4b8bb284cb7f89aa5d9e4ddae4dccb63bec678cf4b89bd0c95558977f88d1974363c7c9c88723d8e2aacf4b8ab11e32cfefb5dbbcaab1)
(k 7 14 0xbb2a2cf0cf4b867a3cab5d98eb11de578ab46d9e12327d2f2f1668f9f74b63c048083eeca80b1d9e31cab5d867a5c35ea6bb11747c7325cbb40e329391f23efb9ab1d626513711f80847a3f0151b259e30ccf2a23be02ab5da541572343d4e3ec8f9f6ab5d99e23e6390f23eab61a9c3ee1e7798e3ed1f25eef55aec4dd1b2ad2a1659bc3e6acf0c312f5daadde097529ad8e11fa193779a5f3567c065a91))))))))
(br 82
(br 138
(br 101
(br 105
(br 54
(k 5 9 0x1371932f1933b47bfcbf24c5fa9c6392f26eff3a8a731e76106af29e2e3bc8cbfc63cbd0eb1)
(br 66
(k 7 11 0xfb10eef0af8b8b129e1e779177b87bc652597cb47b889a7d8e48c63cbc97a6e639eeff3a8f73bc27d8f2f0ea4f992ff4389f43cf70af2b98e439eeff9d9253ec5cbbe2f3d21e142af27e2e232b121e41bddff0d)
(k 7 12 0xef2fcc718eb110e1d4c92b9173fd06f704dd62877f9de5384795dee45cef10ef72fd463dcbf4b844d2f3e8ff86ce49f13e4be2677c758e0639ee764b53d8ba248ba5e4bdfe272a14658e8725e7fa3d5e61)))
(br 119
(k 6 10 0xc322e63ac410eb126ec351994588359ee8f57a0c10e0db619bac4f757a8426449c5d72970b991889518c3167918839bbfd5e4bc36c8d8e3ec31e5243a2491a5e8d9329490e6b3dd22bf)
(br 140
(k 7 11 0x18e53afc538b931d3d0995fc3646436771f14e29d870f0a325d7e2a643a3d5e27d0163cbc4386721d7e236bf5382166e43ac45fa9d5e2fc214a7919269f0bf43c058eff09125d2654d0e21e7a31c9321cda2fca9abc94c3c4cc7d8621e64906af12fb8aa61334386a45fef7)
(k 6 9 0x7bb24438ff539eebf1627b97ea303da457ec725c2bc32b1df64b827d1d32a457e23e7bced921eeaf1fe10eff63becbf15e2bdeec931cd44b9920ea439b49790e9728d7e9b))))
(br 81
(br 95
(br 87
(k 7 11 0x6d434495224e5252544aa049da3cc2f7088a4a97a3c9ca04c60219b673375587b9554350b9c9b5327f25e26e8995d0d859473dc1a65d1564b373bd861259b9ae6155a244de16619562650b0fa1c63e6baae5e4ad1f13d96bbe2248cf74bcd33bca3c2e4a9d)
(k 7 12 0x46e5a891f4c213f47059184658092d1947d7788f92a3f272029292377bdd3b110919d93224499252494859b676617b85d21625255cb69225b2f24e77c95e26124426f2d4750d9d95655448991391e99263132264ce64b0c8fa4e4e66e2242ace65eab3f93b26494932324c70b24a97a52236712028fc441c87a2ac96769f099978c935e4a49d1f88aad3a77))
(br 87
(k 7 12 0x4966e1fd198f9deab08f9b917495ded3117495e221c3c62e7f25f1922f0b41937274d707a20d124dc6bc953b1769acc47c8fcbd257889d8f7439065d09ccdd112167a35d17928f421e5e42e728d9b51e2449c9b424cda711ae8ea25560d330a151b1f68fc446bc953ac9)
(br 97
(k 5 8 0x1fc8f1f62751e47c69bee2e9f26e64bdc9693a23da61dd5645c4c8276567f8bb4c8baae22ef)
(k 7 12 0xf711e106854eb5c25e8fa4c1de4a9d6baac24a9da22499fc4ae768f7b91722e9322e55c3dde1931124b2921e978d344469cbd263c420e4a9d4fcec41925648931fda717126ab6bae423c876991721d9234c3b90a876b8859dc13a851de7696cbc969a64ec444951169bdc7899249c4ecbda6d71f625a4ec95e24753d217256492b4354944441a928510b2569c5d3eb3))))
(br 136
(br 78
(k 7 13 0x3dc3bdf6b11626195620277a3c8fbdcb3879f60f72c686ef3ed2b699947dd0495a1e2c477bdd861a66b2c4f759855c058f2d0fb47e1e48cc395a8243c87bec20c7f61cad254065a49541061c9e5680895d4e4b2d23a24f494965648d0324ec3809951ebf18e61887928af1f6c334c9b9e92b0ee4dc7c31d0efb3d89b202b134c859a6af0c745d62c30ff42d5348cc33190b54d234dafd1ec9)
(br 66
(k 7 11 0x63b5d0f162fb25e7d8ef3dc5cb5e4ad30d37db24779f67d1864955e202b13de361eed35c87d9df5510e7bc958f2d1356186bc2cef5792d28477bec1c5ee9a93685b258e12f7ba2e7facc5cb5c53853ae62e6bcac87a2e7fbec48d7231cc62aa6bae62e43bbda73d)
(br 54
(k 6 9 0x156b91eec30a72c46b9def75c8a7162ef3dd86d31a620c8f264ab77869a3d92af0ef96956698877d8d73ed923dd3228443bec3ddaed31f680b251ec7)
(k 7 13 0xfe77afc3edfe7b8f75f92d23dded32aa3ecef96843bbe3ac7156618ef0fb7f956c9578d33ec7da3e1fc7135cfb26e7ac96387bb24d3192968fa9711b2ae5a3eabd7e2fcd31deaf1df1b1624ac745f8fb494ef50830c9b42d167bcf5922fcc957877d55251ee6b8e2539df3d699745f92e4acef699f51e61))))
(br 141
(br 66
(k 7 10 0x192c7192419a6af1426491969acc5798f131f67787dc5c8f9f6c7968c713ed33e81d49f4b94269b1c4b942555a71786ac4618915785391941b0d2e15e4facc2cca720e32c3508c311eaf2be8bacd92f7)
(br 76
(k 6 9 0x5998f2f18f1308fb0d2e30d42f714226cab1ed8e0fe699ec3fb0d2e1872b26b1d07f559861fca7699b55e47c388fe7714e09a8fb0cfeaf4882ccee6f30c42d661fd864752b69abd3abf)
(k 7 10 0x9b9755e1a65d638c913757b4d672f0c34e8973249ca858e186a13255eb11064988ca02c9638c959bdc4893a0e291274ee2ccd330d5e13b1f3dc7e233572332709d4fa572f13a2449f8ca56f794923216c313ab30c39b90d85a844196631da661abcea2849babd56bf)))
(br 146
(br 71
(br 78
(k 6 11 0x852bcd73dcc33c4959aed310669b2469869b255e324d3619ac8723e7faa69d8d78589f2ccee30d2334c6bc2d5e4bc8cc0485b5e06bf)
(br 134
(k 5 8 0x31caf04acd79dae5a6f712e938fe0fe939ee91859a626e6bc2d5ebf)
(k 7 10 0x4ed171a65598657a5463bdc55a461125a5713fcde7642d27a9afc789923fcf769831d9269cf5861dea121677a7a83324978ff1af3b9eb4d5e10b3fb1c9daa6859422172d81a443f9a616737276d785abd7e5d0f7276d7698d3035a4daf2f1a6f721d8e45c85cf58618f2d2bc34caf859d431a7626c57c64d39189db5e16f715649d860c6d7859fd7e6d)))
(k 6 9 0xd64dbdca7147899eec70a714e9734c3f9de837bb0c539ee2acd36391934d5eb312e4ad5e31cd3272af36835cb50d4890b3fd2f0ee81d0c418c33fc3441947464a3c9d0b3bacca394793c7d3abf))
(k 7 13 0xef3dc2e4ab8f8ab26e2677b1c639a648857b4d3ab314211d44e3e8194340d01969a67f6384b4f67f4b91334c8590344cfe4ada66d578809ac7f4888ca032d203030809dd571f23e42d6610f2b69abd3abf))))))
(br 134
(br 96
(br 123
(br 105
(k 7 12 0x27c85a2e79a9c2e49b0dea72328379937266d7041a7de68bcaeae9321e95895a7292a3dae5f92b45ca1d04655385054e851276ba569ba4d073b10623c4ea0c43a2ea74f899a9cbf7993349daf111334ad27276438da4ed1741c96ca21d5f4ec9ba56f314f179e88f2fc47cdd1309f21cc31ad0aa70695393e47a0e52a1041a3e560c32b4384e4939b923297f8215268729e2e21ca72fde6cb)
(k 7 11 0x155244f313747de6d712279b2c35e164462e266d732de683272505194291b0f2168990b418f310b51d26126a779cdd8e46483216a761849a6c0e649d4e569ea5279c6596a109d3181853a8d9d86127493d4c4ad3aa99cdfe2ba83185270835794339858858fe6507f4da843f8cb3689cc7ebe41a348893d29d378f92b65c65e6bf))
(br 95
(br 83
(k 7 11 0xf31e68111f284cba1927919e68710e3d92741c2c419434388344d5651c3b93d50cdc958ef1f799fc15d26d0e3242c9f7895d3c5e60c293c66221cc49e168310639a4f2309f8fa6ef39683cce68121d969b0a132d0e43de648cf349e523ce16d3)
(k 7 10 0x2be6e63ce469a4e15e6331e72d712d6b92d47c9ea7263a866ef30a3a3e93c2e5a49c9c8da21e5b0b32834c2c3b99687468328a396c2cab12b96a3ef33fc0493a0249c93c0435cf39bc2e5a3fc96a17278891328c26de6559842475750d0e5588d4652d799cc4f95679bc63e9d))
(br 137
(k 6 10 0xd3065c5da6a70fb3f848a4c42d26a110e49bc491a82475e2ab8f8fb14ed30878fbc53ec70f134d3e3ec53b4e2214e49bc63ed71422849cbc616af)
(k 7 11 0x9b35c879570108357869a3c559431f1a6cb638d36ba4c34d8e20c42b4dae9d09320d5e13769a3c80a6d8e658d320dae464ab28465a1e1bc6d6bb4d4e11acb0f3878873cda6a721eaf2167991f42d42405f63cd0b69b1c13f012025ca4d1a48d0b4190b69841c64d379b5cd73d1a61a6936591f40441c2d5e11ed32744189346c05aea3))))
(br 120
(k 7 10 0x6b98f131e63cc4f89d4c93979c4c495171aef34ea8d6650d136384ec9455a649293a27556a325a4887f26c91538318fe99184a1c953af35fc7c5797e2bc1d49120ca74cafe361395998717226c72322329ccde5a2449d8fafde70b)
(br 132
(br 101
(k 6 10 0x3dcc71ee9714e588972fdef3517e50a6c2265167b1710243afd4e5752d0a63feb73922e879fe6d11b4e55e4f8a727e1e4a5fe855888797ef321f170699493b92bfdeed3)
(k 7 10 0x9d8fafc698bf172d37fbdc0a16195e69a15625fc6c69834d5eb18797e2bc92afe3e12561afcd37ba8c29da618659a9c59842a9da6b187842c3c25e5a50b0c28496a154e14e47a1572d37b88d2aca11ef2d0f753b4d8e4b450ac44893a4b43f9a6a19ba9c495422be7f1a72596bdd7ef3))
(br 78
(br 150
(k 7 10 0x8b95ea324e4bbdc43cc745d627ba1430c977b94742c975fa6435caf5189da2ed37b927186f747c2664f0b5fc941a73d2bc519629f8b8fb4058e09980c9d7e216bf16618d7e9f06330d7f017bc448ba1e6b824a1e837b8a70a742842a9da629d2ef7618d315f58a5d8e29d250a19a6f7929cc4ca5d7ef3)
(k 7 10 0x1a6f70af518c72bd625f8bf7bc6c24c69a151a106850b16bccc418b349bde32f30fb3cc8c9a69f8b8872c5fe3ec79b4c872c58e3cc599e6d37b94724f011fe23d3e79bdd7f111622bd4611a8cceca32657e232bf1ae34c9763a4c4b8615fc7de751))
(br 72
(br 156
(k 7 11 0x34c285a655b1c2361e6990f7988fa1ef311a69b2d0e1571f32e261a6d7518ff0633fbcc27d46659e68d0429fde665a841ad463fd96d37bacc658af518a114ed31e64292e10a83699fdeec301adee53bcc29b2d1a3cc6bbdda602dbde5a4dd5f8fbccfe2851f12d47de67f142578a38f8a39daac4b51f79b5e16bf)
(k 7 11 0xb32bc29c836188526566f70febf12647c61c3d1721cbf5388d34c21587197bb2c22e87a9cc728c14ea128683428830e2cb26ea9a86a74bbdd8647d0f2643dd1a35c234493f91ef741a156612e7f5fbcc11f0b4058e405461e6b330c49c7f61a5c29d86d37b9274049d9e6f71324dd47798a33ccc228c9993c2d7f25))
(br 150
(br 123
(k 7 10 0x32c3ce1eb330c4451b8cabc1fc9f5998e8d2366589ca0e1614e9f03fd7d4ef363a846588332c3cc9a3cce2a761a5c8b9861873b45e4a2cc59a0c22ec3539669f2169db5e2245d0f65887b2c4dd4f53b0de6d3)
(k 7 11 0xb330c859a6af10b34daec7061a9e1e34d398bb2c63bcc6588d28453b4d6687166618b36b885a0cd357a8c13e80b1c53869abd064fc5c93a166989734ebe2328323435a66d38bb5e2221eaf2024fb1c85c5e364d48d21f1909cabc9f8b88b94e9f87b4d9625cd714e4b88f46b1c5389ca52a78793753ccb638a76bb4de6b1))
(k 7 10 0xaf07f859e6c70f75986594e20cfef76195f0f20218e6ba3562fb11322265cf54e44cc3137639fe8bacc59b5e1613f0b22221d96ff0ff4393e3fc5c3cca153b0dee1aeb32168b9e6a71ae830419fe2e45c4dd8f0b8d887a9de665a8562d3)))))))
(br 96
(br 128
(k 7 10 0x11e40d3ad709f06b91a3c40c8f27cc29d6ba346595e27c35a3c4fa75ae63bec579fe63aac8f93a3f89d3fcc735821c6b9fc64a2a349ba3f2d398f32ac559e71f15126cc735cbe0647c7713a538fc7f9234f877439ac4ea342aea71ad0e29c26a753e55cb64ebf)
(br 83
(k 7 10 0xf11af191e31f10316dae4654245da695117444cb698ab818d350869c5d0f12650c9c55c0e333d11743d5634dae07f63c6445d56d3508af35c3f9371f78c4c44de28c937aa87f34d421a73940d279e855d0d233cc939c4558f1799fc438f63393e79a6e3ebf)
(br 78
(k 7 10 0x13e3fd1ed308f8c88f9b89b1acab8f9f6234d389b1c13f1940d0622e89a4c4dc7c4398e51c0d1a21c89a7c41a3ea37888ba4da6d707f9cca1bc5271564f9e67fc64ee127b2d0c7fa3cfb1e6d72ca399ae062ac51c9cb2c0c9b8ab3fe96524714de323ce5a7326e89a4a2ac9f38bc63ebf)
(k 7 11 0x478957db4c8c9f6af12f9b8d3659f6ff26e4de26c71277d913788f34bc28ce29f8c84ac5da6d723235c91a6ec746832e32c75089544c7f0b6712349b0d689b1c3cce212b518ba26d77883b9c49b2264db1d571f))))
(br 78
(br 121
(k 6 9 0xa711f879e21e313538a8c652d2268fbc5aeb315644d1a2cc972ae3269b1c8ca021ae3992f0196a220f1a1c951912fa8c06064b4318fe51bc63ebf)
(br 136
(k 6 9 0x146b3202bf22621cb1778bf519013bd1ec9030e060249e6719266186ef31ca2afe032d2564cd3d7d85fa34c98f85f9933d09764c7ddf09)
(k 7 11 0x57a025d1266198e57ac44b602bf0c335869b250e3fcaf0d778c0c4692778c7d7f250699e2b389869ace5e47ca8c0c97c6440c818ba91c051f97cb489a5e92aca4be3ef15fa641fcd3578af1f657a7d664044b6032723ef12021c5e2af2028fc0d7e1e2b33bc78afcaf8d84facc77b0c47de2af0f157a068fafe4aa3)))
(br 120
(k 6 11 0x44c7d91e51abc7d9dec30c72be26b30ef579275f8499572f14354557132ccbf4c8af13e5462eb313e55afd4628c54546bf79c7c31e263fd1f5f87fafe3644cc331c2866e8fafde6a7)
(br 132
(k 7 11 0x63996d318665bbc2fd8e3bcb330c3590ec7122bf4788d2ac9bafc77a4d461dea1136bf24d971f04b9a6c34a8799970f1e665b4e7a13669b2c4f66ef35fa9c578cb699fe5f9173feea8885195e0c6a1b0d2f0f08788996ff31df625c29ebec728ccb8f8a323ecb21e8f863bec63b2463a7ad3308c73fd1f4bc45deb1)
(k 7 10 0x30c63accbf0c72fd3231c63a4d962fde71f08fafde617e71234d365a9c4b9563bd865998e0d63fa644c8ef9498ecb0712ac9993c6c35a3ef35fc047da262fcd30bf7988d22ed365c4d4e1fec3192af103a18fe93afc65b1c5998e65a4c5097e17ef33f8bf17ecb46a9e3f39)))))))
(br 78
(br 138
(br 136
(br 119
(br 95
(k 6 9 0x1866b11b9a8c348e5afb2564ae927d03d95a1e8e8651f6d22e51d968a49f4f3430ca3e8993b851e564764f4d0fa99618591f44ad02a16782c9493e8bb50c9d56a3)
(k 7 11 0x20c20c48e3a6528562c719e33df624c9769ae450ca16789524ea35589f0952c6861dd46ab8791f13e67cac51cb455a5a28e9f2ac39b3d173ccf5f6bb0bb7ba9627b175587d5151d13251aae4611ea5d145583ea643eaacf3354b447457946479f4f33d8794b4f495a7a7d256a127aa5a3c1e67a10687588266024fc9d0f7bd0da651c45c87a68879aac42e69a21e6a21d1796d2c9686721d173ccf5f6c3))
(br 125
(k 7 13 0x4a90638ac44b562b92fc33e562fcb996c3c07f58b1cab99bfc588bf5c82c59e12b2b5f9f41958f1d0feb98f85d97e5ca8a9f10e1624aa5cbf31b0c4392eab095a1841ac4bfb0a8a5cb3e1e254bf2c422d625f92acf2ac27d86598b9474a1c058e7f1665d97e637fcd421dfe4b62e13d8babcbf0f643b1d9255864a545c9627b1728f67a6c17f474f8c32c447afd0e28f1b13d58ccdfe15e5c89f51cae2ed3)
(br 143
(k 7 13 0xbb26c26e46ab1660997bcd52761861cf4619666524ea106348ca35d96618d86798e8c3255730f24618cb348d3e679352928ec9d8618c1f566919c4919274d586554c9352772726a27c994764ec3142cf0ee4764eab51afc17e4ad7e3a5c8a30c347946b91564e0c3478bf51c745fc2414b57cf66b24d8e5f88f618bf51ae4fe4244ac74639625f92a51ae536c9)
(br 149
(k 7 9 0x146af648b30faaf29c97ae5a7170c927d7622e9f24e6988f28cfec33e859a5cc90fe53b0c388fe9f5cc3c5c8589f4b98785c8f611d469b1728f64b3c49cc90ca994393513b9ac3c59a772728e8784cd1e5ed34f87d1fcd323a1f4a1519690c62acb42a8ff4b4cc9d860fe47a0d0330c205363e840c9ca750a8d9ebf)
(k 7 11 0x1665dd0c849435d99ea12acd30cf5d88f2cc479670b34ca3d0d3ebf17231c2e686cf24685abd361432721693a3d7ec9021d92b1639763fd0f618578979ac8763b24ab4d8879a6c312aab538ab1274b418cfa794f899619570f0a2c3c58bfcf74f956d35983deb649e9e991722a9566989dc9cd32ad476724e699468eacc48d6248cd34392302aceeb6d34f92761a3d7f01)))))
(br 141
(br 81
(k 7 10 0xfb34c34e2e854facc539eec308ea8562284ab64b3c42d2f51e5251d234c89ac9c2abdc8cc7e7640491c755623a95819d9f2b40b0c49433e4f4d37b248e992ab50afc6991f3bc77cdd5647cf71f7176192b678959f7173dc7d9571f3bd3e282a48cf3dd174294745c8cbde9a3523e8bc9592af)
(br 66
(k 7 14 0x1860d3959ac67c4cf764abc44c8cbdd3eb30956788babcc72541bc8f232936399e4655ef764ae45798e679de15e67cad01969013be4627cc30975cabc80b1e3203e9bcff418753fb1ccf15e67cac63c0477a129f7d84ae2eaf0aa40572971f64f92d80b1da62bc2a8655cb1ccf0d67db4d92b1)
(k 7 11 0x34ccf0baaf2cc61a54678cf2bd92f70af6190b30c42d86a1186579d5921dd3ebf12633ca12bc93958bf19e91bbc33cc75092657bee3a246c72fc932be0223a808b98cd3592b116689830d2eb912eb37b8fb1ee4758e3ed9f2d1666991d20d8e9358834d3e775f8b315667c4c13e558c8f2f70ef34c27d8efb3e91eb10814d523558d32567f61afd5e99)))
(br 146
(br 81
(k 7 10 0x24e77bc4d328e4a64647d479d94748d3212a9115502bf0489ec6f0de81508d72857ecf0cf47dae1027724dde20247d276ba048f9de9b9af235faac8b833e32a134d4e8f89323eaf0ce5154b51d7617522a17791f23eaf01c9bd22a15fb0c23c8326cab6783f91769a4c93a329f0aa1564e69aadae35c37885ced3e47cc6559dc48945a4a857e45c9bc648ba6f0b05db39176bb4d5ec9)
(br 71
(k 7 12 0xb917659bc4d3015566699ddfe91afc4b89709343c64438934abc576206ff5fb3c42d42127273bc244f2ff8c835bfde242cef918ef3fda63bc8b9df2b15f01a59233fd7ec3117639ae33d2a42c6792643a6d761ecd32328592f699ac49a16699e4875790b47c678e691853858c67707f98691a4a8448e3230c6385abd7ec9)
(k 6 10 0x779a6af086a86cf418f7539190af35a3ef177aec6988f9fef134cd6b90799395649de225ef73fe320f72aa7caf69acc1dc959767fc0e862be1a49d0b1bc57d1cff5993b4bcff51ca3c9e3ebf)))
(br 76
(k 7 12 0x11e1de7d4188f0fa8367ac4af0558f8cf44d4341881cad1f12325e3e55478245e31f0832acb5debb23e18f434191f2bcd651863c6450cef0f71f32a5d623bda6b91430d30fa5cd0d3f192470196913406064b41dd562e4c61dd474b8f831c8c3e844e6a8948e3eab34d5ebf20225a3ca5689a7e1e42c96a3e9f5f880a3e9f558bf0bac70b95b53ef72be3227d2d2bda6b3)
(br 100
(k 6 10 0xd36ba4d0317627ccf5f96d46434e566ba268fcf55e5d17e578af5c8bf3f8cf2fcaf19e5f95e5d4d8af69d3420d9e34dae26d7625634e6e34e27452169ac255e22eaf1a63db5d7285)
(k 7 11 0x22677a3e3bd1f78aec4b485879a6b31064646bb4d66af10b18e9a288552ea764663ebf1e2418811e287975420baa127d7ecf077778773bdae15f35142579de38c8c475425790123b1f23a7d21e8e954ee1ddae815faac23cd75783dd728ca150620cef35d5627cd724caf698a3887a3b3720cbacf0a2d866e41bdc4da3269b5c8ea8a23a5da6bbd42b1))))))
(br 146
(br 95
(br 76
(k 6 9 0x85d2ca5ad32707ba8f1193d147ba3e09f7ba03110aa1de6347938a5931a3c9c91a8e47cc6bb85cb449c31cd63ef1)
(k 7 11 0xf144485cb42ac8a4689fcd5e31f14242cd3176cf23e6ba7e5a13f1f789744b6024b5ee23b4349e3e35e162bc85a85862249691f78ae47983c63b2761a859e8f142228a1288a1409270c6698aa6b855409dd3e49d0b47d561032d1768e9e2a167a8c42d0247c4d055409dd1a24f0111193c2c48a3b1f559413c4451428d0f1848f12aa059ec1))
(k 7 11 0xd36ba7c3c53ebb1a6af1ae42d1f63aac4786992d93a9d865792323f2d5d847d8ec118e8f9aebb21669abe96870bb2bcc13c48b95e60b4d3e31cd72bc23b23609e31f5599f130d3618d34f89bc2c55c7d5e3c4d32adae13641aed37137419aeab21293bc59ea304da161368346aec85b0c286b34f88d09ba1aed9e1152761a5e5a0552ecb4c116913f2d53b0da6f7))
(br 66
(br 121
(br 105
(k 5 9 0x14f96a8b1712d9ec3ca293757d4f5165af753b0c6383f93f1913f234b5aeb1)
(k 7 13 0x14e638c7618a71628367813e46d7deeb32ec6ba86b14bcb42358e1629aa35af230a2acc968bb30e8aa78b8a714558cdd8e23eb32e4aca8ab16b8b907d2643ea7d6629d8653d1f5dcb45c94e2ec95a6eb3176a72e51a13eb309f49a22b1222c341d15ef1912e29d321ee8f8ab5914e47d437bcd53e14e9f17253a657623c25deeb31ee830fea76191f0a796d0c5d9733567c3c23e9f5990f618c12e59ef1))
(br 96
(k 5 7 0x35c67c4c4254e8728a5c8c3418a2a361e10653b0d420599448da2a7da6f7)
(br 141
(k 6 11 0xf724e8b90f89887d15eeb3172cf14e20deec31065ca6a848f704fd1e1e24cc327deeb30f78cabc9ba3291b1c47b3c4f90163b4e8ab1)
(k 7 14 0x2b63fa0d9eb118e7f8194a78c9a7173dd3eb30b34f88b92742d9eb113e3fbdd0613ed353b0c4da163dc4194f178c8af33c8b9ee67d6ca7baa6abb0c333d765509f5988b9ee67d95627d0d3249173dd8620c9767ae45d96669853c9c539f6bb619132265994e69c9c93843a9e3269c5c43962ff059986a78c8b12cda6f74f8a744c89bed9f45))))
(br 154
(br 121
(k 7 12 0x31cb312e78afc5f9e27b8a73de1e9f1e23c4bb5fb3c2ecb335e965184bacc87aedee154678cf2db044b9765b50121737a5a657f2d0bb5f844e8a96afd9e09759cb4d32361774552e26bf7bc445585cb052d5f859a34ab07d21c8d60a5abf30896accbf2e52e2fc8ec3c5597ec10992acb57609153aecb3146b913253972bf78c7c20c975997622620c977bacc89946b96b86125cbb638bb2e59e93)
(br 96
(k 7 9 0x7ba0c4fb4c8990eab07ba0caa5591320d9ebf11189853aac8faed0e7b8552025d8f18faac8e91f7897630b3d7e5b099488d72fe1221c699195f8872fde33b2a90f3fca323e8082aa0576bf559133dc30853c7d1b7891f44d76bf679dc6995693)
(k 7 9 0x3dc5599e4cafc7b97e2e49967cb467a4c8797e33cab2665a0a3679564cafde31f05f9ee994b8cf2fde2af22607980afe4e21cb1202bf7f85dc64fb28ebf678bb186d31468994344d7680afdee02ac057f2707d4197224e835192b51d7ecf04ca0d7e30e0233c555dbde5b11)))
(br 162
(br 136
(k 7 11 0x872c4bf44c7da468caec13723588a779899c6499b4d3e14e2ac6577170bb9884b962d399bfc9685dbed2d4d88baecf38cb3c13646bce263ccbb26c5997e5da365a2668bacc2aab6bb2622fc978d8a799bce3209799a7cf369bdc166b1a38a73fd76808c3465ee26ca1a0ca7051a9e3b19678a727c47c05a619e0ff5d9553ef713e678cf608832e45c9615a5065553c468ab134cd1c3a82aa7cab46c057f27)
(k 7 11 0x13e2e59ebf15e49a46b11ee678f72fccf398bf33e4ea3067afcf74b92d1ee67a4e4e9902fd56bb33e322fcbb468bf968439eec305fbfd47938830aa8d5db3d4249b0443d23469a61770f33e321ae7b97f4b0f72fd32972ec4c9de5a2349b18e6b99e2569baccbb2e5ef1934d26f3))
(k 5 9 0x1a65597e30cbf39849a65114b8ab1ef195da121ae67ae467a3ebb0cf508998fafde2f3))))))
(k 0 0 0x0))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.H3 :=
  fun r h108 hp hmid e1 e2 e3 e4 h3 h15 =>
    OMA.W315FirstRed.closed_to 117 (by decide) [104, 124] [118, 106] (by decide) OMA.W315FirstRed.r_bits117 OMA.W315FirstRed.b_bits117
      OMA.W315FirstRed.closed117 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e4)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e2
        · exact e3) h3 h15
