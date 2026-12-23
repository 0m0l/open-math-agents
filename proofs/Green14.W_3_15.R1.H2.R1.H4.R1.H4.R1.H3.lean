import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H4_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H4.R1.H4.R1.H3`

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

def rootR122 : Nat := 0x4000000000000000000000000000000
def rootB122 : Nat := 0x2000000000000000000000003fff000000000000000000000000000

lemma r_bits122 : ∀ x : Fin 218, Bit rootR122 x.val → x.val = 122 ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits122 : ∀ x : Fin 218, Bit rootB122 x.val → (108 ≤ x.val ∧ x.val < 122) ∨ x.val = 217 ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed122 : ClosedState 218 (rootR122, rootB122) :=
(br 100
(br 129
(br 102
(br 148
(br 106
(k 8 12 0x892fcaf2dc509122be029b05917e6d2848925602a320248823cfca1122b7202af3d830a8cb7448a1244951b4a991a4c508c73e89f4488bc1c1fcfa4493345c4cd09abc34f22372548a7c4f86f48e0ea94d88da2546b108b2245052556952933087b2244a95293508af28c8b9173cd24849b4a12be9388b5b94585a56022dc51c7c42d334d9266f0932864a45d3f4254980893419fc4d89b399460f75b24b3b3fa7d62b3)
(br 126
(k 8 13 0x9305ea253629d320daa111259a04915195c0bea326d1222526244a11ad4e1368941cb380a34a594628cb72bcbf45936404a5a9c935985731c4da045baf5134111253a022dd074da369f0834f9461ec9f508b31a62f5169f22e4c9165aa8d12112b711236a8c51a82b321a509ed4eff16a5687fa656e34cff538a2c05515055e50c2b4a14594eff0912f481a08bda8cde2a15e24eea9d8834045092325a2933a8d7c5ba3f4b122869275e8b749cff40d05670b14e1ad465685983ea3517491330d0a720c894caf6821e429d7a8908b42d3b0cf4b5385951a36021465b20c6f2163d85b1ac7b49856c948351d7c4991747d474b40820d16b727cb308b5b88b1accea706b0da40d2cce1ac830cabf057359034b45a8d22cf)
(br 91
(k 9 14 0x9b2a4b1126679628d254b511a6788ba051213642546815897433e1633d6a42e13611124a8a2504c20ff1522e9333c22cda4dd5f0b4089ba927358ab41168126f318584ac2d9e990a3808ad2629944909106b55886988d1ecbe10639ad46d2453f3f16627d0b36c7c468912c546ff53c6c8b932102cf1234dac56b0719e8b836aa54e29e1224c2375349d3ea7288a0aa2892125062e930b60ae83459093db3d020ca22c7d2d4ae8924c3d86d1945d45b3c1946d4682e8da734f836b3c2d937232b86d1fe570e69f8da9d220febd25429e36a9808244a32bd37170a340953090812a506b50ae3993e246922cd52a758d344a8734c839a3453995520b633d6a48cfe952888d08b1fca2950ae32aa6022d4a92368d264c216a57a6c932a45981fcb2b354a35621631b0bd2e83ecfe0a1f47f8de3ea9e36570a72e91b2688b14f1b3e9cc679232c531549952224685acc28cf62a47f0ca26a443289aa359ac49190b8a8f60ca674894b57d23a29469312645832acc9da0c9551b3d0325)
(k 9 14 0xb12ccaf03fa6d624ed9f2515e4f8a4ac536b50bd4d97e578be2fcaf4994e2d4af29cf615e5fa2d9e27cbf112af1a6a78d85aa6e0e991fe8ba022d4448d717588404a99fc8d17162a8bfd4e4cd09080a7cb135a3717135359235450995a76cf8383fcfe21d4e27d234997c235622848d29c7fa46b14387f2c53eb30b34249f20249cfc4d502af918b1162a8a9dfe7b1324893526b312929a8a5abeb32c9ad1a1552a296919515f9fc91943546962126bafa3502cf92a8c48d434999e20430a9c40a4c40b3c448894984a902b328d9f43a081fc4d8fe36abce61fc49abd0323146539a6ff1433984a946425267f40b3cf628669893236a7289430a78b99f513087f24d42730c229d36c70cfa8a0e22c849ee8624d52286934d91546da6814f8b333c4983fa2c932fd6c4486d4cc3dabd164cd27370b340a621bd9e951364589f4484fcc52a53c6c4d8992f8612849f59840984f62649f0c27b538a2a6681498af2559f25858204fe9f0b33fa4c4082da7ce61ec0f35f48e4ab312591c1cfe9b11224a6719f0940a8d62ad))))
(br 133
(k 9 18 0x499c4952627c9418acdc84a824ae624de2a81232a084ad0566ff0754db1c8a912678894996645880c3c5493eaacdce61f3351458bcc5154084ccb5feb721e1ec9f24c8b26a98a2a811225b95e1b4914f9cc2a4813797e24d5e24439ccd3e799b9194b48ca2dfe4dd334544250286cd42dc9f17a9b22e6e1365393e8313f33264cf86d06aec107b4d9267f98e33c424672be4643d82931262469357941459231172f5265f17a7b2cc45b3ce7450cfa1826516cfa0bfcc7b58813fc7fa12a088131e623fcc78a99ead136499fec1319311361ecb329d2b4116598a645883da6ca71029327e6e7fb04f3250a72b62a4956620c99047ebaa79a9b491608589828acdc31d6660cd61248c4ed0ab308392a5ac180893abc4f94f4f091458af539d40f3374f86f1229fa7cec4494e24582bd09babd360eabf112b5245171706d2454e136913a86d2d5129998c6c5780f6af2dcb184a032303d9f55ec112b4155ef9498808af404b184c8c205628ca02c126631c6f2fc7fa1be53609560cb492c64409263a89358c242af338c93b92c0566d510d17a40c956626a5e903254358249c7f84facd0325678ff31c63af45093631d374999e810bd9bcce2a2051b14249b1c2f66ec133e02fd)
(br 127
(k 8 14 0x538d52dc69b052b1f15112ba8a044fcb5d454615f544c33f5b9fab323e8b67c941171f5b9fb0d01bd4b309fd16699821129f116a77e8539ec2063e8b5b8a716ea19fb4b1fa6393f58cec3f6968b51c546788b94ea316e2a4b760a2e3e22c45adc4cd465393345b062af91828d84dd8220d6e8b2cc608c1389069ba8c60966b10c146d4629ab72b4c126efd45a9e3e27c11a7f92acc588b15aa8c4f937518b72b4fe8b2362de761419dbf51622c8dadd1a1d4a5a1ca5d34495633b51a9e2a22c5f94e59c6cc17b8b72b44967e244b196982496a2a30c13f54e28495d2d1f518bf4ca2d9f19)
(br 124
(k 8 13 0x1152c4cf1418f99e5062a8122a27d62c712b5393150e2e1316788b80c5d1512767a021128b8fd4d022248bc548bc048b9f6b1202204918a88aa028b29e7f4d9badc47d6223f356788727c9da2e33a4c8a9ec256a79fadc5b8b124e2ea3099c54734989b28c9f58d0c4f94627d621a66b1ec8b1cd4f579bb044251751891a2eb14053647c3ed371733e6225b1763c1c5993329b4118221c75a0c252626ca316e22d661854d12699dad1757a3602d5)
(br 130
(k 7 11 0x8dab44491b3d90946d66b7212d509f2d91948b045b88914e58ade3613e8b43429d3f1b6089945daa2a71b31c63836b05aa9304da0582354c759ac6124dc4988131d3e26d632512527cb140ade631f11f40a3623e3ee4686cc45794e4993f19609aaf716e051a0d822c56f311261075151c95020a341cc61acf)
(br 139
(k 9 15 0xfd41c4d9015449b3ed6e3ee862029b83cc428c8b67883a6c49a8e032523233cb198a0222b3126301a18b109b2e8af51858a056f1522a588fba894154502cf13657d0227e4595caf51c064a33c0b740c962a49492a059f412824f91a928b713ea0acd03017ed14458894550127c33ac5363ec9b51845c04b10b14dcfd6e2028fadd15162c110227cc12de2a0feb780a2c8aa3ea323e8094d103418a9155684493f151418a9cd8293a18932c4304b728e831516e51c064a11649b040bd4d9171f8ca2426d7a24ca326d031506b51819547531134127d1627c8d0575e9028930537017ecdc4d859c954611a40c545196627d37017e818d46b109f4dc060ec70a31fa5ba9d1a1825b9faa74f88aa6c5793ea35888d27c4f96e2dd6a29c8aa7dfa8b1fa2bd12588bfa9842cc53748d3e9b2624de2a1527ea7cd60d25886d46cfcaf53a8e031b23259860c653604d2da7c27d661f71944a8c2673f8c9354dc7184a6d622829505b9da829f142578894fa2c1fe768d859a3495224d62ccc122516a30508b2b33043794d2ca26321ac408f2b192a6e02d5)
(k 8 13 0x3ed8226c67bee0f31202262b133d8228c9b1633583c2430849bed9e21d1f33d622dc549465ba6e032511f989158c828e668fac4206831592d14426024067e2669b1ecfb23e808952a62aa309b4391f5b87b9ec6b4fd5d821466b13e9b0614dc7c8fac45c632a0c545b9470192cdc5063e10f1f27d4e23eb721c9f588b727ca36789a899099b2a8c9f98b3c27c98a6e12b183c3429a9f2be324fc27d622b2469633f2bc46a7d4f198a893a329f7b89b2dca72fc53a7c5793e539b417a9b578b72153eb50572326b848875a81b4a98ccfcaf53a8e031b2324d4b71331928228d830949893212212a326e3eb711f277338c94d84a7d620958f6af2c527097b88125436c645091a1463f95eafa6cb7408b74ac9602d5)))))))
(br 81
(br 103
(br 127
(k 8 11 0x2c24550b3932c4e652464969ef4311671a08659650d1154688b5ba545ba8650d2a71989154e52924a22cf765c6494a2a20d16b7115a691a56d0d0258ad445e622b62a9289522e3a0655386d4b512b510e4488740ab6322244590f47cf6955bb0408746cfca0d0d96106b090b419d92232ca707b56aa27113b94a44c13688fc65411225527652d7e609ad1618245c5422e731f21e4fd430b33b8c8a1a77155468325196282b52c28d9d8a72d4ada5ca502fd)
(k 9 16 0x1230854d5fb1711949e0a7b06d25446b464606d3465afd8bd2c5894112a9aa34b18b92543d177cb2c4288ca2eb15a8cb20a8bad4da42492c5421315a6a4a65c8c2028b296af9284c52580ad59717468b54244662a5a92532e13231514259717568224cb46c3d4b7e909304b5044c65015a9b49c81864a80c5d6a48d1784a348ca468b8b53064a43c60a13253e4f64647cc951748d96ad106658ad20e4afda9a04a08a78091729d622967b9b429d1f45cd1a694b92a728d0d6a58e72d48899a868348c688ad92d7c688ad929438bd2ca19a2f78a86d12b9ca0e92a3423502ad8491d2b48fa0e2b6872d2968498a234ad20e9c8ada19b47ba56c2712c292a3a07b2c8da4ad0ca0a869dc1e5b012c44e51211696add2a2867b22c91909afa872b14b96a127346b445b927464a98f658adcba11665abcb0884d7e4b7d1190f6959975fac8cb52e2ea1d351a16d4b45c7ba974356a056a1eccb08d1b62f4b0f62248d659164d4539b4aa24445cfc5a9231f24a05d458da918ba3f4b3595c4693252d2229691368a5a466a650835b892b2c8b1ec45ced665393b22eb7a585b52d5a4ec5067e9d96c1e6775f2be2dd2d6a817eca4688cb588b148e2a107ad95f95a3438996ad25665c8e12584b12bc94a2d0912d9192d4ae522532d9dc1c1a32d2bf5994a0b3928282a3a212712065258b2d6a54d334ec5aa0417e8b9fa77417e8a7294b525465a6a0e258a2b3b32e322556f2309396eb522e629cc15830d))
(br 127
(br 123
(k 8 12 0x2b4b516b1b15a4c5295ac54a8943589511873942865b0e2a26e8acc456ca56a7f16a4a63e282b58a9394eccbaf8b5ce40daa70dac396c6c4b6731d0cb61c56a28d08ba184c96a539872d8d937658c326453ced3757d239c895a773946c9bb2e52a90992d42454e5a9b461932a98d85a9b49baa596c5053c7c859ca8645814f5d5469ac10a953ce6562532d20a4cd744c8852a4c161d245aa0c0c63d9874da7aa6a78d82d4c12c8913056227ec34296c5aa0c428853694a1628760cdd9719)
(k 9 15 0x1513cab282cb491116262b7969318dad44a542a8bf45b9fa1d51741482ad4e226cfd9b89b296a0a72b74ab045b91b32cb76189ba831715a8b7e896d049685b95e37315a91f45cc31373316e4b4ae99ad44598630d3622d1f5ba5582116baa36ad14b51116710afc95661e51b2968b56a049da3645a84285513090f52d161973120586a9136a594b9892532ca18accee4a65cc65a52c710549c696814581c552a593b41cc636b53fc545a91d4953960898a4ac114b8ece55216e4b42069b1b8cad4142752634b96891d2e72a9272549372734b5b843ab632c18f8389028cad4508cb4eec206da6cb632a99489cb04569424dc9dd2e6214f534c643ab582a917b9ba7616b392631b1021ed2ac1a5adc638549031b22d6a2368156843ab583198a82baa43d8c6c10715486360c745496e609b448a2a9292d2969dc567246c63c949ba1e8f93b6394d4a461c56973932d528da88b33044b881609674112d306963066e544544b5a6d2e731f07b2367612254d35594ee721365254fa5a2cc7136a5a0683151664fee65a9734cc3dced0611bb09373f4ed2e1ed3b9b8891ec56b1ca892e3da044baa43d9866da5ca5faa7236476a24954346c7cd2d05968ad14e92c7429e972d6089d9f32513b0a756a1d36c19987116a8ba774332c26c0af1754b2c5055996ced1a2324db055b2523a45d3b968ad1d45a88d2b54f3b8cc6e2a1c446e2a8d14e65832ebe91ace4a1971730c46c954aa923625ec292ad652b1096b5494c6c2bb2e2e09731c6d4e25c534cb98a15862632d4c88d88d9696158ca44b6861b59614d389b44baa637315a861a9453a8453a44a88c35089f48ca5fac5))
(br 139
(br 138
(k 9 15 0x8510a8d2b499a3f4d0735682c67e730fb2cd02af46c94346829994110f52d1b0140bf446840d055a2827cab480aa2528af7ca364a0c69b3ec31986cb2122dd8214258a0284aa51a3e4da6511a56912368ad60a069a404228652c9a230503417ecdcb58b1ad937a58a9545962bc7f16265a7c3f9264fab68617e9b27ecb0adad856a4e86fb83858902ad17e4f8fe1648157a364a0da549c43882bbed42590ae2fcc661a6c5b9262b9874b15e4dd162bd367d85a9fe96817eca4469fa26c8d20294bf5122a48d58830d165f2bcbf112458a92c5069f628629633f2bc22d512446562854cddfa9f3584698a2971d23446b0dfb3f11a91abd4e544c518aa8a7c44850a34dab71a258ab21b4d1628849b45f5bad42866280a4a2850a2f701061c04d19ba526da694b525290e23ed0b318e91d142a8d355a52c3994f24cc436b465aa9027e9b3780861d2e52fd3fc6c3692647d5a276494d68dcb442c74ad5491d29c57a2536262948ce24cc39695e2535b84c1ca88b129e5a57c943594f1b46853927410c1a0cec80a833708157ca5fac7)
(k 9 15 0x43ccb2329bbf48389b6090f2bc2b5029f658a48a58ccb5091064db05aab10b54254ba68a92d64a1128b609fa06d52ea2a9112b51662974d3689b52e0f0923a11253a2c9b56b0460a6efd40854a0b2d42454c94fd07ca0f2d469528c951224c17ed2c3f5129b6388cb04fd096b0536b16ac7c41e8253949588369668d0b18d9ab2d4885397c4695ab314e6d84827cd75b12591d2c8e93efb12d52ac446cda23a569cd2332cbea75488d9024650e2349fc756ea7125528a6add12b15a94b0892feb62269641ca5225f69311a6187d9b4659f68144966a77eca41b68628b315469a1b5fa16a4fd0c578a92453ecb2a2969f65449165c1c8e8914f86d285860daa1244aefd9483446d5a9522465b310be36c244b44faa66241c569b6135108d1b54e16a7e994fe2a4969b4fd2b8549fa652453f298d86d16309085a8a3e294fe246a1344be4faa4509a2fd032e7e6d8486d09f36bf652916ab14205968d88db0cca53853d352524b3746c29e3636966495f345468c18d63f94f1b14fa5b1e3a23614d8daa4be46d668d0d5ae89f30c931536d29e9a6d84857a3646cb3a2a1224b454a6da8d2522966527ea5a9e371d5a9191ab3505d53d34c189563827a25aa53c7582194af0d64991b4fafca708d2d682a5c1c8d90a6a88d5791d2356a8918e5aa822052946d1a46d3e0bb6d2969dd05aab30c327e6bad99630e9620cbf52c1b4a935cdcca224c32966b6389f29236a6a6b0fe52d3545b0daa4de36a52366388ea6a896ab05fb01))
(br 145
(br 123
(k 8 12 0x1528cd342128c9b69a0a9a6a6b094655b370f61b49da34ada283458a7b2132b09327e4e2b5522a49f62bee6e25a54a543ed2b8492b8fa34509352a502ad94ce4424a92d45a859e9afb84a344ae125aab52d94c1c9b95b29cb596a02098d9e9ac5689152157e153312445ac0424f014dccb3b4fc6c284d124672264c311f5258ad19691d0bf36cd5824e529548a09225f1d423468b14adad9ec588da5f93e344befb15a62cae12d5)
(br 96
(k 7 11 0x43486c3c4395e434d54fac4464b726eba5686b15a9b9b89b2dc5bc245bc661a16e952c49ca32896ac7c8c95213ea956856c66361522556f4d17b55d2b41276a08a724e9b1986c541b69a5345ba4f1d4b6362334d13b6186d4cc75ab01)
(k 9 15 0x2c492c7d2905736a1ac518ad5089137373563e234d5948a729a8eb458b3914d6890d18ad5998588c568b563e29e020daa711b2b8d16aa46532d2520db29568136578f8b324e6d94a354e4b50d21a68b548d5886a9b48da5a36a36021aaf91224697c949018d92d9c8b1404d16a9ec6591b3aa0a272912368d2b652245aa6d62c24103254695a24a5b9f653a04d1a683ed028d2b47510256c9428501368c50dab768853c6468add034d9b8849a2b78685354f198d8b749429d22494ad30c6492a333707d9b4813467207b40a34ad92d7e53151294041866d2966f153f97e47d2931545454f215b194351f15b290c56a856a9cc594ce41f3254695a4e465d34ad9b88d2b6523461b159f9394a5010d6538c33ec536333f2334f3fc563615c8aa028fb0c9f35422b375164a9c850ce4a2a7e959f725949aa47c2fd864f9ac0febf4fe0229e2b1ba6a343563e3558a2062a0fe5f8bf40b0cd527e52ad22a9497e262589fcea29c516571f4556e4fca74551f1264fb14bf0d84883c348ac6c93a0e14f4b8fca49484fa44d16292958b565aa9094c94b7848b7466364b4b7a088d894ade3f2d4494d4ed0528268c5493ab296ca422a94cfd1f8c90f47d5287236878a94b6522a5094b63eb75386307986a1296a1c46a6e5361a2a454c66371508ad356e2064b1f13fac9523448c8d127ebe27d6f592a69a0925bd35618692747cb3abea0a9a9dc1e5b295890508fce4c682c242bd1a4b4a94fca4869594b4da1c53e27d533121a9493e54ac48f939ac95b47e5a11fa6a1494a356ed1628928ada770796ca48c83fcee3a49d4f96c6e02b5)))
(br 97
(k 9 16 0xdb090c50da7f0fe4b89536c7da2a9142809018fbf44a91a428b744887aa4fd638f78d94f4ad331633f272638c5225ab1f3194f22a7bcfc99c3c30539868896ac7d0e0896ac7c4e4c19a8c18cbdc7ea37010f78d9016ab153227216f4b969fb1f1522d56e294972d58a294b58c8a129c50b15fb3f948a92d4fd1aac11253f6523f443b063f4b09a8098a202fd4c8294fe62aa48390747cdafd94afc4388ca6460a1e3e62c3ea62eab3a4c355f63ed3f4f0fd9498a4a696103291830d3552f3f2024346562afc5398a3f62b0f14f4b86aa7df62a262a151523640aa57ef79d89c844962c70953c912d5a88b1112d59689518e255aa892c5831f27233850ce65a60c54284a4b45aac50d56584b6b74110d356b7398f8c132e6641cd50852a4c16a98f399dbdc9d9395452d8f87f14996a4cb11525096268b167e0a983ceccb7bca6bf1d11d21e3063ead40847d15a69b48aab49691f36840c551f56b066e25a24c7560c7daa224525378aa030f2b64d89ccb44db06971f63be446dee5893647d8a0a8ce6368cbdd0a3dc3e4c5568c536c7e120f64b90d98b1486ac56a4642c4894d90d3556e46c8dcdcd58cc7d8305)
(k 9 16 0x419092d6b67b24b1b12558b2c9b9065fa2c18a58ad652404f73153232ebe1824a56b01132c524a5aac445bdd0620262a644a526629828b5fc748496a2d460c242b5632522c2c5065fc6e3e46c56a2cb508b56c25ee123092d58b050c14161a4955b1ef2b46468c34fb6aa9e35486a4a6aac48a9ee2a4fd869aaad3f86ab1430502639aaf94161e0d510b398ebdd151158691d405aac15f86896a58926264b57b87ead54e829f2404f76acfc568ad20253c6d0d5491527eafca5015a8fb0ad2d5035f7b8539f6ad08194ad60a7c90115af76a9fc6a8fd304f9538408d163be62a80c3d0e16ab117e58a367cc55011152d438b047daa63af70c55f9621397daa44c55280ad5ee183377c8c1829942b5627b82b6a260ac4304a98ebddf6c71221532958882a44b16288cc74fd808549830d25a3ed52264fb60c75eed54fcec112d17e8d14c56a14f3b8a93f3551b4ee021334b1414e56a504b560c3468b563e20221f2b8ad348a96262cdc8098a43d4c3443698b098fb55f242446d12b516a182d5849194d52d4344b612d5b5c7e0a059468da4049329d02fd1265893f47d4e24c9fa3ea74aaa42bc3458a58cfcae52d3b1f75f3f8968fda5cfd4e57c2bcf64c4bf4b8fad429cb10b196a72895ac14434d1488da548fb7eb5652b7))))))
(br 96
(br 123
(k 9 15 0x15f0d256d5256c73ec31cd5958d53da3618e631aa9334df63eea69f09cc34d517e54b1d262044194e49b1da73b16a1b4b5869aa6384d6d66b232699ee3e06755ebe6b32e664d63646c81354af98c14eaf93ec73589f7daa453a1a29c9363b4e76c306d4cd2665b3c112435232718f1d0fb4f9871b9c865d4c34d871f09563c746994733e4f0d988af31c8d93f4e54346df69f196cf08563b0e3305126698932a5f62bcf609fab9ac4fbec8f8814f8fb579ee6e49d192a449cf6af2fe361b49f2bc5f94261cd48eaa5ab23098a36c332d521334929c4b8973d9398db0c598b52454ecb8c85b0995992e6b0b54f8b523a99599eccb69bfc33c6396a30d4b372921975f2f6a267ccc4c97a4dd1b3a99f358c86399f190af9b8af63af427eaf1d09fabc3682254ad50c5a89727d8617e5ad75331b9889f143690a74a906355262bc9f29d1227eae6d0ff5e99e355429dccc4ee1a2bc9f26e935ea4410a4a912c34f869a7cff5389d9429f17a3eabcbf49b1e730b)
(br 88
(k 9 15 0x196b52322469143e6a24c8b99e91929092131713587a66f9a69f4499368789332c37a6e66ad12a32e6614e57a4c9b878a727d6b1d1f68b9f227c9122e85a548ba16b5968a916a45d22246af19e9a8106316f4d919253ec99b2e2e57d2d2be16733e84999c141afc2d172fc85a7e667356cdc56a3a1f4ad2769ac2d05246829f71d11d4b55242d3f2fc85c7d2a0af2d0fb428fb4ac74ad4fda4b64b48ba167d4884a9bc1f5224babc45c82cb44ac75369f5ac6c16a99c95574a94e12aa94b8549347d12ead1525ba55660cf85952a70854b4b69f6583bad45a873a98ee950c343c33ccd2a5ac749da3255d0f2d47ccce3a24a8dc5c5aa668728e99cee5a7d28227643a5c679983d90e9787ab536ff0b324c48a669b133212914dc5c24c47d3f2da6c2dcd60226c85a46135d3e89b22e16f69a09f65b1270f10112b41498932329da7c952a5660c743464378fa4ac0537338e838c244aa450f1524a90b2a566174954dcce5ad509b3e8ab9968733c4b8cf3b99a1e1f5220fa8fa2b4d5a90f2173309149d0baea944cc99a0b2733d4e20ab72a5f661a54659239393651ccf5b89f85ad66223e99a467f8cb678b555cff8ac648f95799a1e9d84f95e5fa1e6316a87a1e4623f2d277577fa6c4a8914b4fa454cf5aadc18ccfabc2e8218ccf10e24d47a699f670913e8674a96ab784c3443454c753e45cff054a5cde0de953dc2d6612585a2e4d0a9419131d276858e253a945492737a0a8b84499c4f9cc37c750d85a549da2e22e39c943991723d0e167d4989aa164aa9c870952250a5291942cfa9320a14b192a63a0eaa97f83abfd1f55d1b85a5d86c7)
(br 130
(k 9 17 0x10f1b42f52287d4d0d04a986b736b542569a8b9864744d294bd92b1c92a6a31e5a4b6121feb734c25a7ba9c9e621024d1d52716a31eae618c827ea6813fc3589330d36136a52b4953db1d1ba8a9c8685b8b54dd5d437fa366a90d3fd1b35422cdb518ca24368131a99355ebd13987ab5021b4918691d43487a544e56620d5e6d6a9390852549a214958e8a5254a15ec958e4c4126c787ce4968a5b1e6221b474dd57126c70f9a3abd4f1022047b63c3e724d11f3693987822cca619b66e2326d8d88e849c9cda9510236ab4bd63d44868818785691b52a2c8136840ce56a4e47b24c498ad4da058e615388d98f3523621eb36a8a12bcb329d8f2d21e46cda2549763ab4ea06d9aa6f5d54531137122abc353e4353714e915790d35431a846a86d868d5ab9228ba7881434af5a9373561f3944c2c5a93957c49abd7a1ed0f13e57b2d5a2d453c64b2a3ab71124592acb7f81124a94a8bab845a256b310b59396e22cb749e8e29e8b85ce61acf)
(br 95
(k 7 12 0x378c6579525b95a7ea2c534fd8ba16237172dc6aa5a7ec2d1627c4dc8c429170b35c045b9f226e46136c78b88bb1c4ec998eb560235442b1c3f61a139434c27d1d58f4121a0fd17638996a8d53aa46162b4fd4343f62e85b1e2a9310d49886add16cf)
(br 74
(k 9 15 0x2468b9970f27c4dbfc30d5222d6e4d9a61fe5ba2c8db4caba364c49a9ba98d50bd57ea28bb1d2614e59cd46191687a6cd3116b74488ec3433b541ed868bb1c5ba468b8b71414c49aa8a6cd3a9a9c22c63a470f4d9a645c3d916ff21e45c756e89a5c7c91a2e8698e1178ecc53915d1f4cdfe4986996eff3b84fb1cf948c8d98f177dc54269325e86d31d0f499172f41bd52a7a8887aaea713b5396e6f18e9f448931fe1ccdea712641916b73a86ac7cc71ab0f0a7c34d5b489f3fe66506ae3fcd58790f282566725054b5665aff5aa241665bbfd1f18e6ac3e5a116ff0d596c3ece2ccc72de9675258448ea22493af9bc31e8298c3e4f0b22a9289f1ec9b918b726e2e4b6160d34fc8c4f94e5e8bd92a5b0b16a2d4ae27cd61a74f4fd2753c763627c6990e4cebec323627d371725a2cd2d3aa2e5ec2d8e16f5d21e358db351364d58649827a3e9b5996f1d6ac0443d26216a76590b8690b296b732dfecf)
(k 9 14 0xd37f986970de9b17a86886d349918ebd21a2a5ab2345c45cbd54be63e930a9ce4fd5ea761b4810999caa586186a934e468b91554465986a93f5fea71329d84db1cd5618937c82be3ad5918a929c354de9b18e938bc044c822d2ead037c6d2e48932b33a83a97a970b537a6d1231c6a87d2f48963c3c355666f1aa868da3e89b1f5328b863ce57aaf4991f18f0f3fc434c7204de18f1d8788b1edff3b45c969fa868da990f643d2622c7b23e87a4e721ec9331d53a0af54f0b08b7fb3ca989c96f1d8698e2dcf96a8713f45e96a9b0fd4dadd1226cc3136b52b463a4e2a47c8d985532a68dc5c4488fce4c28d840c7ea71d0b665919115a0bf4b745bfd4e1fa918d325a9dbf434c4eed2fd53cfe3b1b0b5619f210f44a6e2ec709b59b560216e3f596ff67830a7d0f21f533fca98f9638f96a88b46c3f516ff117531028d88b3f5fe61538a71c45e96a9b2dc8b9377fbf5131f05aa7e468e8f909b3f4c317638cb2d4a77fc548b85e94b19495f22d427e4afd1194fc8c2d54f98a7f1d8d85ab0c61be48d85a97a87a2537176392516f1d6ac04658a72dc5a9facb7fb3eb287))))))
(br 90
(br 88
(k 8 13 0x954bb0c94850ce254ca53e23a1ee5254838ca58a976184fa1b2323e5793e48cc305d3f8e75f4aca454a1a436468b9230ff5f30c9510e4b4dea92769f949c537070fe6782065291578174a6944893f88f9fe5b236849fcf6956190f02bc954d94a1b3f3fc3fcfa4349fbfc20d2a468e31b8a96c24749434ee68abc0a32341c914f87b23489689cd36b7043c8d171bc85a4694894a7f23929fc8b94585c3c4fd2da08a54fc549e66207bb0926524fc94a54a992bfd3611a39b3c7fa4e1ee161cd9e95246a95391b4253f1fe10e7e9b25a94a9a46aa43fd3f98a124fc1447b2dbfc8d886c8e7e1765a1c6127f9487b0ff9f891cfd2d949fd9e955b82dd234d9232914d4d94d48c344492345c98a325361253652cf48a055ecb)
(br 123
(k 8 13 0x2ccc798c2c0714545f4fa2cb340ca422e522cc8b98bfc4f880a0a9f1293444ccc55e4a44c95b314fc2c4194eff4590524e8c95b29232ff09f939018cc8c68a630b5992910b4a88aaa55a4489727d8b310c58ec05871b1a634cc59891b31e0230d1b918cf0e29f07f918959ed9eb31f64067610e4f9ad52c334e53072be435299f931829274742be7b93899246321ed6b46850cee49d1699244815789fa66939c4814bca59e25c2052e3f99f67062cc4a1ca55e2bc94a5d9e498588125a911228b10248ca42872d4ad665354f410a1a168334d662a71942cc553cc5fecb)
(br 130
(k 8 11 0x61c6c98adc94838ca53608194a7da63fd96224614253113f3d8898e8710e691116814fca56ea71664b92243529988b76889ccc46892998adc4b9294a902cb5385a662b7262cb1a31b0a2c3cb74366232cb740ce5130b10b4a8496522252953a2d6e49d2910d4a8ff4489524e849c6533111249c952169794a0596cf13e25c61a2c13e619c61a3fe873108b4fa055a2649f0989fd32c30e24e5024888129cda448a767a2c489a29b5b899252970ee458f24483c9170d4ccc433d4e4ba0596c5)
(br 74
(k 9 14 0x4d1965bcc4d11965b92e599432971b989a329061c6cb711aff20e5696f172530b9895718e7fa974322f071fe234bd85b2c1ece234d02b7a08b768c5445e0e45cff658ff30cd31a741568a0c8d174a4a086d1dc8d98bfd6e26c50cd37fa2d59129458a09a28bacade3e2cd391a31b14187b2c409fe47cff9496b4a66268ade168907b50616098a52c7289ec4a50b98c6d366982896c4490b3fe2a4753f47cff94a2c2da3a8585b94b4d6e1418ac8c46e2b1714b98bfca0c2c21d1723ab79f9ff2965a9c30c9b918c33d96622e4393f1d1666193e26cc33fa663646c4dc5c8d98f1d07b59987298387f0fe85b4c9fa2c8ea52116a72467f8dd656f0110b59885cc4815680ff5f94ace0e216345414c5fe20d733ed4b94a2d6e5849194b116b77fa17312ca5148ea5aff44885c34a1bfe2b410e21cc919fc93a9c3fadc8b24e85a5ece4751757cb7a5ca596cf)
(k 9 14 0x117196ff15a65b0c3f4cb5287b1bd368913232c9b8b89b32c3fa65870104c89965cc5fe45d5e262992029b61b14579360de3facc61957378f69b7e89b568434fe9b2bc37acd330b0de568a0a031728298a52ff658ff42cf6a704a4f6fd5383dbf56648c98bfc4097aafa86292a77eca596cf08522efd32d664c47d9c4d14d87fcc481568fd2b4cb2dc5bc7d12129206328b2a48b87b7fbf447423516ff8a87fa2c40bf4d394adc4fe4611d94cfe2e1b47eca5fecb53863bf5070ff1b32c455fa65b0c50dfa0fefd8da0e1fa4d93d971720e4a5968dc8e02232a195a2cc25d7a7b7e813e7ebd205961969906545a9d6f2908aa9d6e46496adc8aa2d96ff6783f4e29b32c345fa5b996891fe1a2ff3d88e9ff150d1468689028b4fcd38eca56e11934e7f231193f67f1708d9888194bfd96a71174648eb4e3626c4091d8da9d6e29e29d292331b9fc8c1bede27a7f17659294cd1b16f3f19626ccb3c9374583fd2d378dc5dfb010ff12e8089f40ca5fa08194a2c995b84b50986c8c45a5a4c4819fca41851a5b8b0cfd4eff65b3eb287)))))
(br 84
(br 123
(k 9 14 0xb323a3698e2348ebecfec30ff4590b598429fc8e9b586186a7262ff1fe619b442d669196a641b63a9192b3ec206cb0b9b90b8688ea4c698e69f1268a9670b21a42e6e8fb0e5227c9da1613f0b4a62ac3216b363825cce8b10eb32523589497c6745b0dfe4548aa4cb310b5991545bfe863fc7f1feb31298a839a7c87368ff0fb989b4a8a6294c5443a52b33f89f21d8ec38dab44c8a9a769f0a3ca5533fa4df61ac17f3b358937d9b40d6ad4fb1d8617b0923afb0d630df7291871b91c1c25e7e3795f12f3f3f857d2e6f16653cc34b9fc999334b92913753a12634891d42448cb532af8582ba6422b3726e7f45b0c2362a4893726e631bcdaa77fb2c2be460915466642c35cb5a27da4c8b32c9d9964fc4fc1d1fa8b0e524744fa2c68a3e8ea1691a4c252914b9fecb10d47e52544a18e849b44a191b0e7227c83b0d0b09727c7f61c8e12d5)
(br 88
(k 9 13 0x52b0c3f8125068d3783ebfc3fc8d1d43acc4f929434c7498930c743e56976192d129959f484c353611748d6661c6c27e766181a28d969ac8ebee2ec742c1c41e522362a2524261a951f28d498868a6c34a27c82dc8c919154269b0d3fa548d6194d23696c94852467f8919f65286a5485a360af1b2527fa1f0b398d142461a2e68a134d22e47d3f9493b7fc9424b239fa3e4edff1b2da3566b711d4f9091f72925c688d196a952649452c5cfb3450d24a295078b92341e1248da32d4d8d14344da7649495959ff2d59b5445d5e1f4a7378535f2949f56e1517d896be586848c318696946527f093ca4c33facc8b93f3fe5230d1748e9aa74a884a4a878f9294df0b08e8fa63578f9294df170a9cb62e4b47d92bfc4b5fe4085b43cfa5344a52a513fb0d360a5858294926f14e6312251492831ce2eaf0619dca77f8ff45cde30cb71bce616f2342ca680fc499fc9652c33facd1a544f907f83b5448a947f8ee0b717389253ec6aa369fa67178ea143f94a7c9f53ecb)
(br 95
(k 8 13 0x2b4f915b2311b2368d4288b56c5c989a27e88156b0c2471b23b3b599162628d25586b70b330d5a1325e9378ace461ca5fa2149922a45cd152966572528b932c38d84952794a2eb3102234ca2362ac35b88b099bfd16ad0ff18e7faccc35688b25ab35bc944297a22cc356a1a2465b1b22a2450d94bf4eb0b11a5e891d348bc7496a8a998d91b10f3b48c5ea6c46b0e0e236c30d641d36459294de3717032d4d4930d4a59c2dfa12d8d9fa7f0fe8d0950fe8d8dacc599f28b5bc0442c7fa1641cfd4fa143f54a83a6536102456868d9fb0b081569fa9f4584a62a7ca2c4594d4f845a7d5a22c7f4cc6c429364bc1c80a5a9c8a11170194bf586c5)
(br 74
(k 9 14 0x11d98ab4cb2966895a65b0c8491d4a5f6618c368adc1666f236c3568b32a2c3345aa26268b0d3216729658cb2cc12c8d98b0c8ab456e0ff16e9194cb4659aa25d2952d5b510ff50d1b11b7fd2d5a1fc3fb0c86a2d6e1fd0f1864cbfd5965cc4d13ac2c0e73156894d44a10c394a1691b45aa2a2d522ec74547d86f0e25b23e9fb4d8634da2998d526cfb3f98f298390f21a1a2d5436971f1a286c5430cd12d891d146d1a23468a0ce654acd336d2e3e2166ac246abec2474d98b0c9cb44ff295ba4c2161f67f61c6e6268891ca4638c38dd446390b3fc859ff4b33863b0eae21c6f1fe438ff37b0e37315682525ba5c7d0f0688da8d3ecb6c323e47436c7e52d313f47e367f83fc8c16d1b4b94acc28a3e879fe8b5b88eb0d230de87c2c87c5c144b79fca41b51aff65a9c1cd6647447c7f61a663646c4cb0cc78386196630cb3919fd6f01)
(k 9 13 0x54ca9d453165b142cdfa2355365c05231aa2626892d3f602b34c89722c6a875568a74cacc7e8f921b3156868d5daa9b37c2c34d2e1fc4cb14858ad354cb629bc264d562b45363f51b15398b2d4eff18a538a731496c043fc6d322369c8818a9fc45b1448d1540aa21fe9998a9d5a2168a8ff9cb448b8998ea53017e8134ada88e24e52d689fc688e24589b1c52ec56a931252a7081948ff45d29a894d98b148ba530165b0c2050d31ca64a50d31ed617b0ba1847cce25cbd294e32909cc5616d1405fa48d0d31e0e1c48ea52308e3510af91a16d16aa4c2947ea14ad4d8f91840bea15688b5ba356611b4da14ad6192327298aa31d1aaf92468e8b77cc54474c37e95a2b46d27ec35b8916aca5262ae11b298da644c523ab82db0e36ad10f91a3a4763e2ccc323a61c7c3f8c31b4b616cbf3f949feb7538811ccc722e919864cc6c8dc1c39a766191b31c61966738bbf6023f42356646d86852dc4550a3f43ee3a7cc1c409427cadd7a0db296aa4c234fd0699b4fd94c6d3222c24c8b8e9f2bd0b6699168d5ba9eb287)))))
(br 99
(k 9 15 0x13f0b404f710142d36bf0d134e16af0f77f91511af76190545cd11126f30e16b3046c5cff42e2a2548ea5d8630c5f8d13fc5c8cbfc4bc2d66b1085455622157e0fb58a14f94f87910ab310a59bdc4b8f942ac5862f4af10911b1549afc2365ab117e2356211a4f93623526bf1f624d1ab18aa162f070a09bc7b85897234875887513e3da9d3629cf71f22548d4a4899c89dcc6370b2c58620a2fcea448bf416730b22e46dfe0e7258587f21d86b110b5990711230ce586f74290b45c53b4c69827e730b7bb0c3fd0b34cde21cbf2c49b8b9f62627fa16f71495292ab161a1445c9fa8a3661846c5d0b5f89d8a727e52c37b9862a41447e0ac31371713e0c3054b9860f957c153625c3a90258a55670b84ab430ea24a4f7a09a22169724d620a1619a30b14af70c3388b330d423e4f715e59c2c896894145cd158cb50a2169307cc14a3ca50b49abc49ac5221f2930f91b5265f9ee9121642d2ab30f94d92e7bab4129a69ed074984ac2d66b184b544b8bd498619272914917a712528b97b5b85d0461c054a1414b861a2f51505670b568c309344c5c56951504d14697a45c752f61f0b12961bfd4e45c59d64295272911a2857a2848bacd4a30d5b1522e5e859c5d4b014389b0a50fe4287952a6e2f01015ce233d0442c054a29492a8268a35670b083a84a52028aa162e2f44ba8438901504a6a585a4d7efd)
(br 105
(k 9 14 0xf91fa3f54a314a756b0c56915405661a3154055e538ad61927230bd15e598af5ec6d321030946c57881ab8813fce55a2b44a63ea7053ca63eb37ec2c22b4126c40916c356bfc142fd5e96e32cb73f54e2dc838ff7e89f6596e116b753a348da1a7fa9427cf23f4b732cfe2dd26bd8a8fd27691acc235fa42adc16e659327f8489952dfabd80a1c3fc1324d3456e4e55b0b16f014285ba9c52d6f0b488a716e8dc04568c31ed6e4f9072b495ade3f29129599292055a5b9374a5962b4264febd8dc2e1241c7f90b1fd7acb24643d390de4fc6e160ff417fab448d0b4a491a16813f88da9c949ff311f6a1344da4dc30cd13ecff1b1a23fbfd0ab78aa540819ca370b428b718a4b8fa316622dca736a644c92662af40da9331438a630b3991f0daa712632e62598cb36c2d02ad848149a3a9eaf8598a0fa96c2c9f53c6c0f6d1253098f91b4a54e43c93a3f1b2532585add2305166043a2c45a5491122997facd96424859864fcc42cc939187f0decb8588b618a1213434f9cc499234758642c30cff298a89330ca1a7e12810c38a8491867f9cbfd5af7)
(br 126
(k 6 13 0x569cc814a5265acb7459074d83993e0ad3993e712448149ca5f64063665c5c20250da52e5286ace5411ab0112745ebf2959939505298a99f0b)
(br 72
(k 8 12 0x10b145948b325a5ea4e16bf0bd85a530503edee7b918b18b859c141ed362fc3ac142b65796bdd669985c6c4a59e1ec58a6c7bc6c435264d9947b98a1ec9b84a0646204629631b8bc1c0ca89315362244187d20e52cf2c2a693720c719cb15160da330459f739369943e906810fb9cc352629a2064a7d084a0463a68811028d92a6c434ca318c528a7d40a0d62b718a8599e12442e1a6507d7c8539068d123929f59e29a7d84a05622041b4ca409610fb3986c2deecb139424369a3293e616253176290b25285a4d7e1f50d1b45465af90da86ca43444b5a24e50936a4e461b49c9f5f30b10d117493465a2bb393e9094e496939a6a2cdac58283d9f43bcb4494fa4d90d41896c5d0b16e4f90b31c8d9709588cb29a106689ed0794a4c84c8c8d92925ad1424f64a50965c2deed5)
(br 132
(k 9 14 0x26424e7e67ab48d0ad49afc839aa65bdc0fa46a6c935b99616b4954d41cfa936aac42468ba169b1f28d6a85ec2d3233c2cccf40c2d5a7918a6788d2b616127171270b5f85b996cf828cf48c65c2dee0f93eb2d628520245d8a23459ab4bd858cb678ad0d556a4c65b3cc5828c542c569aa83a4d7e33c6ac8c265970b7b8d50d149a148d589242f6161670b33c85afc50e16f7568cf2cc7d8fb948fb1632386a4c27cb1918b12062e9b8384695b0b3143e51a56a4c8ba1641d0b49afc85bdc859074dac5aa19ead085a659ef710b48d022153eb165ccc1027b196cf5690717a469eccf4c943354cb14754d9e35647077b8839ab170b3569ab0b5f8b732cd5588cb07b4f91ad50fa5ea64868859edaa2cc28b05859eccf40ab4f210ba1a0e659aaf711b8b8d546e16bf03eb2d3e3447d49ac50a7f0fe628d546845ab44cb56160d545c5c839aa9323624dab0b5f87b1f63d8fb46c1c07b38ab526d5049d4e0e11a7b6ac8c3d8810f729a18569327b6a83aa65970b7b89f42c389ec3da174314e1ec59c2e868111608156cdc8349adc6290b53c6c1c5162043da567149932d512e2053e4c4f74cb2e0a6d)
(k 9 12 0x1172469499e7b262a0a5248c5fc2e022170168a644a50b5061a33c379330b2168b2169b39ab4316463162e48ca4ca50d67857132734346d14a469611b532f78589b27d62cb11a4c93e498f61c6a24a44fa46f7a09a224c9f126d158b549296e838f72c5962dc58c947b962cba292345c248fe369a30b20b2b0f79189985a0a7b8d90509368c2cc524668bdc659a2b16a8c51330b102cf1aa6286aa4cc51ab5f065355269985afc4087fa88409aa933091b4483ed5a8167c144987da7e0a67933126fb3447d8f6a1918d513268c6c528814cb2e16f79ca1467a2e43d6e11ab16590b2527f1418ba16bf568cf1371710b4350f5292342d173e491a170d46b2c22e1633c929170b27c8599f0f39885a2c91a6d02ad3c8f9197231970b1965f9631712342d5a810b732e460f740ab4cb858b732e2f37246858b18b87dc8d0b1a258c5cff1b4288bc1cad2dc86b2c8395a65a3a46e4625253ab4cb85bdc41d1b8b8ad85afcdb15)))))))))))
(br 123
(br 105
(br 127
(k 9 14 0x6b03ac555a28c28cc2c388a2c2f91ecb1822162221cc24c88ea550156cf613257622592148e90188ccd1616a5f1fcaea228aa1d962172f48c255965690a85a2c42c60c8cea2832321e1e990ad252fd3061642c8b2ae2333a4acc3589985a7e2b41bd5a50bf51616c8c8c1266930b112225324551e11f30bf51556a2d3e2644cd5a8b08b26499b06930b599332b499bf5560c15755259a6454a2a8b1168ea3294ad596bd1155295d5a845accb52a4ab42815d3359a2c9c952a1b0d46116a4cbca4ca4186c22a5433911545885454a96196b312764cc8b38855b0c4ed438aa2e931156830a9445ab45aa8289284286735b25a94850d2e322769cd763e7116a83085a76ad4f8c34ed47497e85aa6685acc859159da7ca360b1c0a63da2e3e30cc711a30a2e5e116a510248a82ab7e83da5cc3608b52ad9622c5ac442d652fd08f5ab2c4b93ec1156638bd182cd4f9665044693930ab44e6b71145cbe160c244a5215a8998a228b0489fa893155741041c55fa4559660862c5662454ad106fd0c2cb9495d252cd2a622b59d8a91533927298ab42cc4189738d8652a0bf49c889116a52cc45966977e8895a8972cc4bab59a22c45a8c9ba3d5311152166519ac9a277393091f44b06670d272548b30a191e6d1668552c54083a19ed66454859159da153eb52ba8a887cf48792f3e8b336d753242c6b47aa62223e8aa7c20e2ab50994565e8facdfad1)
(br 133
(br 99
(k 8 13 0x294b304d2250a23d533108f54861d2447cacc31522a2cd1521331468b32bb1530cbcae9522a4859c855a14ad10ab512947aa6624cd0f4bd664bd3701176b4fab45697a8f9b87b16a5689354a3e77498ac440df2f5392b256476b7414447da5e1c6569bca54a14f2f59850cdc29e6e9dd2411f499bca44f8b53451f2b15d2d4d19b9412d4d138844d7c6d53cbe2afd04a552569bd1e0fa950deab142548a937a4c24d522d4a9388a92d45acf52a8f97c1c23b5f09137cbd4e25437aa43fa841be5ea7499334ac42912531425392a214898ca575726e9d9ec8297a1ee7650cbd3e2228a9d49c9261ee22504fb8a92b0f631bee3b3b2724255a4c56a4e52f53c1451d4a548ad3d9264faf51ec1)
(br 134
(k 8 12 0x166cd2d425ca51b55d54829489aecc56a8f1661bd565a830d52970cd37aace215248aac88ad51f071295a99a9cac24554511e4fad46188f5ac1ca2a67399883ad74b5126185294fb3622ad030d062a11e4e4deab25eb3488a71222635f999bc98a2a8f5486f22a98a228f5ab2cb89a2294b341e8222d2b3441c54a22c9f2cd1b418a855a2c55d16a52eeadace2229cab14e2053eb50d64b986a510740a22ad14997a9eb394bf43f94a1bd520fe1f57aa50dea94b8631bc3191d49cdf5f2572f53825c953f98c7b598b52b4952a47b24c1b4935396b051394a9525a8a0a733b5298c3e96abd478a714e8f12f49ebe51539829455e97ca095f4154ecd1f65aaae1ec5296a832265e2c2fb17a5296b4147ced3ec1)
(k 9 14 0x32c3061f3715a65ca44be221be0e0ee43d2a6f2227d65aac4c55a88a0e0db316583e8cb3698d82212aec450714a98b2d568f19a19b392735b19b31568910ad98c244c95a4c51ea9336227e8b59fa81123464da7e95a8f0cd4ccdd829f12920429e628f24d5a0dea724c538a7379268f6088f06f43e72cb0da4e4cd4ccbc2d51e2d4df0755822a60a4e5f372728386d60a764e5074c49ea3ac14ca3c4bd5b2905aa3e0e22a4e6628f25a8ea7a6f65aad5216a668949b48ad1498ad55b2f0ab0b5a8a93298abf497853a64e64bd0211da0cec994151ec14fcac3f453b2cea3d8a74f90f27d3207d5267ac112731b2c8abf432c571ecfe4fd4d022be7f057a4cbc4c94956a7e5249d3d444fd4ac93a7a1f4b5889117ed2432d113f69232c889fb493a8ee264cb53c3c53a7d56b307f6094a43c5f54895cbc7e952814b89532c22d092f8cb54cfe8105ad7cfe97ca5662cc4593c525fa166ad8e28b888cb3f4ef0f55845cdd2b18254d247e94a5498c4551645495849412528abf5115aaac0fac1528a54540db5349b0552305155ab2d1e424849294ccbc848651cd32264931227d19a5a994ab3d854a125ac8d1547c444dd290e32bb4a2afd0184937e95a4acdce61c4791b48947b053ebd2529ca5a29c5aa7c8a9525aca45e8a75aa3e222ce0e08f9bad4a72cdfad1)))
(br 145
(k 8 14 0x9f9a2a31029f061a8da220488a3d3e5b15a47d2f5144397a8f60a0e25eb31a2c3ad9ac18a94ab6122029911e56c2420a80b04cd4c96a3155b1826523e129f5e82fa02b50c280c244c9155aa13452124fd4b3356b295984faf4a2a52b3030a3d3e4a48151ad5a27b1662d50922a84a1ed12a546838a9a553707d4a952a76082a54e204bd4a612ad0a328a87a9d020c6398b643d52a747b05261a25a99b454a46096a68c5416739519454a55a26ebd33583094fcac3365e16a852b4808ea268ee53a661e4250f21e4de132f12d48a126684aa030f12a80a3d53079a91f1470f09ca54a987a2a334ad15aa384cbc16a84a3d2954847a6494ad4949413ac252b07958a909f88b34a9a22245614dd014795b0911e23c8988ad57aab)
(br 136
(k 9 16 0x61b4452652b323e978346524dcca304b547cbed69f0d1166478e241912b597856ca48761b1c1095e86531e3f534f8d12ccbd17a599cca4ca44148aaf53e8f15a4557ac797929252a911552b4456b1d868b0478b54392622a6f23d16bd10eb397b2c6184fd1e638a323ea69f038a1c9f9fab72f2522a61a2958ec34581f61ab32f421a6f23d52294434de47aa57a936584757a4fd1c17a54a95072ce1e19c4fa8d078fd4c0ee4baa4bd2cc4891242b1e3e2b654d96a9196bd31cde25cb32253f5f292292b331e0e282a4acc27cfa37916bd1162b59b0dadcbd573317a548a48a99fa3c49953530bda48a99a8854e4a9a9cdd3e434c718f0f27e688876388ac7456ca53f37618b511e3048b4fd264352961aa4548a961b442949faa526bd10d10ab52a5810e642d167e2142168aad2d6622bafd10b3952844af4489130d60a7e5efb13f5489fa6e9f5e88a8f64993e61cdda210a66ab4c11f613e49bee7ea90fd244c10f6b52a596534c13ec60a2a7dd2460953014dd3ebd1155e95229c7b14e454c29f5ab451e3f4cd13e8e986a913e22491a089712ea9334fa1129f43d2f47d161bd1f5aaf55614e9717a2f44b9f55739089538aea255606d4993e47cfd5a13cae9854a27eadcbc29c7655c7d2efd0539e48908f2953e61ae830a7e4eb515a15a9325d7a11e48ad44191ea52b4894fb045395629c9f5a8ab24c30a7d5acd07d60852cf475ae8711847db1672a98692f1871f1a315044b0e3e5f0b52a51e2ad1213e55ad430a2a8b1163f92f44b0d5b490b53050a545521122a4ad2d51f498acdc1828a9856a304a30eafb54a0c126a57e88324d820c2a530455ad6ba3f48d182ad9c85691b313055223c4491ac324cab8aa9d8f3b)
(br 130
(k 8 13 0x30430656ad15a658bd08ea9e730d11d9cb1d833b0b50316635395c24848859cbed5a47d3b2329c84d53930a7b5384cac465432773995bed829f0989228f27e56475311472b87823b4f98cac42c3d96264a9ad60eab0c756a0e2730d23ec760b0c13ead2ac40acc568ad61b1d0a1076397a2ac4347e7b59d3cfb48829d164c53ead2f4b3668cd0a9a056663d447d93f938c229d9b291662b58e8699b315a8ab2b42b6632b2f4c706d4c95a17acb2b426ac29940826a6522b38483dacd2d10d51ad459c25a227284a4c426569f09f958a732c7b27ea6b304fbee322048f84af452ef25a98627df6134612967da263228c9f12ac311d4a9663ed3ea79cc346194e23aa79c847ad4a74ae3284b1d832f)
(k 9 14 0x619570f43430d8f1510d18efb61880aa4308569862ac728298c3676a30a3549515a93f2f4b331e1e4e47d8c5aecc498ad61a31c558b514e5aa8e532b8acbc4356a21a80a1ea949886a1ea921ab54565e2a2a92d454c044be57151662a6770f55b2c32d662cd6a2d4f61f6a9498549f454a652b29286901a998a23d41087978712551f5195ad55621f534fc5ac34c761c1c25255d45419584fd4ca4aa64be56ab5983dacc2865e9715a50a4c2866e4793b80a7c3c90124d1623d6aab5e85997a5a846b0c9f5693b4ac61d6d3729d4a2d4a52f68261146558ab27d5a2564ee931553a044984f926bd106c3308c32ad4ea14058efd0c3549665e93e3ed3b13f2b10f5497a5987b3ed3f5340865a567d849c3d019daa4203530daa949af44565617b537da7d1e10e9887dc3e732f14d21e9643df6c30a75489314e52936baa0a733b868c31ec3d84aa94a129d2625e95152529429304aa9497aa5274d12a50a1d874b0a74997b2b12b4cd3efb15287a8221c9329d0d9c84ad043094e2b48525693398aced8ec1))))))
(br 101
(br 84
(br 127
(k 7 12 0x26e87a64a9ad4ab26ea9a2c4dc6f3689b9fd82a70c14c9564589598c1bcda5a58353539cc25298ced6a4593b9fa0c4c8c1539314556a0c6b52642e73187cee7e1325444ccc4da15d4a60c3c3baae56a321e2d4a721e998585398cab8d80fe8531c3cab95acc2872d858fd2ae362868b8789ccdd47869371171926f1112d3fc3e7ec3)
(br 133
(k 8 16 0x304c68f12e47aac839824a62a1de72930fe5dcc147d4c6184889e9929cc3b4812299578fb4798c998914c8af7da0c4c89137a4c94aa219c4f88962c3528a89b423ce70f0c30c7638789330d5336a9c3691a91989530de4b86f558ab57ccc94a5ec383830e370f0af23ea661cdd83351474bcde1bd477d89da4efb13144676b5418a7272fb498262ab47d9c8892e83a627799933106454ef2f1fd8629c9314a60ccc999cc609267f162278a73ecb5988fb60a3c3a8993981d5335d31abea70d0c1378d54b8304dea72a69ba1e8f31887a644c4c137a3c25f31304dea721a434ea94a5ce623c7f1512465e3fa5cb49fa999bc609ab0f4984cabc84a4c3b83152e5310cdf3322a838879fb094b9cd572b0998d8998692f53e5243497a9f294b9290fe2f9274cceb0daf89926a638784f0ce5252b4bc3d56b3)
(k 9 13 0x47c9c8b21a21b5f3791f332529b88f99bec2c6522c61a23446af51f3b0da4688a9cd5a22d3f54d7a4ccfb2763ad761b2f13223c7f7d9292730d0a53061a6f1825ea3e6622c4ca8d0f14645bec4e4c186cce5e1325e91e17ac137ccc5ebeea643d3f2667eca4576027ea1e8122a3692b5295321e95215823ec6f5ea3c446ba13199d7d0f9cc36771d15a36895cc61a4e509878989630d9495114e95cc452a0eb18e8afccc97bec3ed0f9a96222c36a9cfb9fcee22d512b8787dcc61a4ae124244c6762bc973ac365212e839032913347a0e4bb14a9a5616b0740d44878a9bec47b16ae8a8992d657312762a27ea94b32f6670122a59ac63a11f470ef2f25f1b11e4988f51cec0df5fb389509ea525cafc34bd3bccc13d1b97acc479222bc20e3624e666f529332be0e59d4e22ab21a03fcfe6698c365243c4ed1b83897aae02204b13049dcc61f352722cc3b9be6657451ce65e2bb3127a62ce61f0d132988b1948c14a48690f6acc6773f8e89ad3c0da3eaae6a2775d4e61b2f08b2771b276d52ae6b0f13b3ee1a1463fbee5211da898b3b26f296acfe22c3)))
(br 94
(k 8 12 0x88a5e11261455fe85a9c44aac970615292f4322285842e520c2772547d86a5d9e09e891fa85a5d57332a280a0a46e223d92f558a5ca59e46d2b7f84890f4c9dc671fc3fa5e16b3019ea66352847666cf12b39c2d2e4cc39cbca98afd4cc70b09bce485a3273a9bfd4e585531fb0d2228ea5e1fe1623a671cc7f408613ed0986ab43f63a21a97266739790f23e16a749825c7b24e332f2be8790d4bc2c8da5e95bfd66c1)
(k 9 15 0x2451542493a16ab2c42aeab8590b22a87d0cc611549e62476a2cf51ad443d26678cf8e90f475fe16250d6a5398c1f54e73036a3c7f9b8de87a4e16c108aa12873fccf568a51aa914549919f09558889fefd45586425155885893248aac244977e87e923530752665b333bc2ca989923666408a9ccd16cf5787ecac67c2d1b19e6119f270c549c97559072944bc444ef5f37a5e162548f22d2723a98a221f481102388fd3e94e829767ccc22b0b4a95e19e7ea4e8aced560819db3c3b9030b4b83f5279db3d1683116184b19d88a92ec52c556455fe22c409173b282849632b67a8c468614c92a455161c4859dc858fd949fc46902c54bb0d6a2830b14185abcb11193088f28d62b512b49ab42d4a5478cf4b94625d8649d1d14636a2a7ea944bd273da568aab5267727a58888a76932665ab3e4e4f454cce23c7f45527311628ad0423cc64198619c7f49cee169560c34434fe10a8495e2b5822a71b2048a8c30d1ed6b1922a8695e0a9d46361861a875aa365e11988c34978ff1b10d21b1d9987ec750521f354be36c16191943d564bd0f21287caca9a1a424fd94ccc408426a73322b2b9488d2661aaf24e22327455332972b9495649c84cae1ab56791516b191160c2b53b8fe306930f2327e8fd60c6c4890a7e8a726582184546628ca156b2b7f886a943f4fa53a343183ea059e9110a84922246be4b87346e1e9907d4887f4352657c57c753fa0c10339454ff0f4a905236754b95f20c9711b9ea3b0f4cb040feff8792e25d562644192e87a04a8848d459e1dc9787aae92184971224c92e4386ad616b3)))
(br 97
(br 99
(br 133
(k 8 13 0x25b2f24c5aa7c5294223449a954e24c53926a538bf4295164f5564c5154f8b327252849a544fd262b3b089ae9662769bd262aab888a113538a94a4acdfa24c55cbc16cab44a7e0e851fe254fe16a9ca24444de41cee9555898cbc186924651152a630f2524e662ff4591b03c90b6d253579cc1c7fcc53e0da2355331538a1cc445cdc97a629baac3089f1fc8b88cec2548d98c344a95622454a354e2551651cafd0c4a4be45cdd3b4fd262aad1520549be0e9510a895588da344a91a6d2254e1263fcec549164289ca1512ab1fa255532952b5455c37c6c358e72f0639da254e276ad07f56a141fc8a9ae7682a5431a253e0afc1e3a8acec7541526c1)
(k 9 15 0x2d49cb0485021d83018eaa421e52aa5aa3fc3f94d21d531d60d2c529464a5aa474ff10f114a55a8b11142829622858c93941c0db512c50b110889ad2a41d06d554aac252613043453194aa61a878839833582821b5f43e724e4a4c555a106a4c54569473983a344e60e4e583351154c55a43daa09329ca39cc3d1560856a7ca32ae0ea9107b0841984a75090794a82116ad20e81504c1a4bf63a23a5b20d0f21ead2ac4288512b5da1ad4428fec108343c2b4a329e1f4946c5456956539061071514e41d065e292ad11aa787bf40714fc1d2f41a6e29c9322a8787852a0e8aa54b155aa6233b11a8c84fd53114544567622a9f9fc1e522a4a353c456be9f2728acdc1fa87a588929c7ea1c469497e88754a8e770f8ebec3053e454d50fb8e91526b04854a95b2cd4a4155a1fe88a1488c551a0ad9c8ad4f55d5350a8ac444292d3aa9a94bfe860a53091144ce421e638e85290a6388a0ac19a8a688329b497fa0a85085292ffa688582b06321829f28c30494c5692ad0e280a9421494a2c8720cc2a11064a51546a9dfa29c6f21c60a0d290b3438d53050612a85588609bc60a7d4e202a8c547ed4d3b15a20d829f3fc7429d1a429373ecfe2cc954386d0b142acc5750b150da4292ac141c442354e5193e558d50ea8541bfd531b))
(br 84
(br 134
(k 8 13 0x4c4b3077979fec123a21e235b0d19791d4a5aa4de228b14628cfd7f9294c5aa59c8b88aac43cad28d079898228d313067218b3918a96cc43465a7eca5aa253394de233b0519313061f398e83f946d52723f4a39fc1e5228c689b49cc1cae83ba8e72a51463f4555497ecee233f0a39d90f28cfd4cb065efb10f988c53041c46d5281c58b5d26cc63a07f316d27e93c468b5276fd4193b3f8a52cd1665043b16d24f52f4edfaa788c6c4cd264b86d2d53e4a507252b34555a20e1fd4b3920e2d47f8dcc41fe36d12924ceba117699cc45321ff6914e20d2e45ccc4a67296a367f6a838ca4d1445fa4e43e90646cfe992667e8fe4fced830b)
(br 104
(k 7 12 0x42c85a2a534cb1125a1f71142d323ed472912e0cb314545f93f232ba8ac450a31453cf487a164f6235d07f29e172d4c84de9a6d2344fc8d462cd1518a59a2b117ec6ca6a2a8890f2171113121f3daec6d324448ace5faff11b43d2922285a1f3912e83c251a48d2912384d343fd0b0973ac8e6288d74da41c91a770f2ae53c2e5a42d1f10653c6c4bc45fad5)
(k 9 15 0x88aacff252305fe43d5723132569827e8fd222990fead12ec17f8fd1163f97ead94c2c3696a3f90b4be1e7e87521c42a349915a42a2c45a0458aaeae15a429fe2a30499538b13042f8ae3fab42f8fe857fc6c5998255d0f3ee0e424c141cfb9192d4250f28c91ab511036a7c6385b066e0fb8495785ab42b6167dc445192d858a37dc1c2945facd0785bf6524c496c0452a724253991a8c598a3528db110fb42c31529abc8cda4ec39c8e1e033afe5280c8d119982049f21e771d17e4fc8d470722241c52cce02fd5584f84fa8e3a27e530705394b5d9883698253d2427966528c7318ec3c1066d4f8989b50f1667f4295d2532d1b4810db314c89f22cb35684fa9425e1e6360c2c0dac5a683f8e242a9443d0ab3a888527a6d162554853f94e7d2b58220c3ec9a25ca5388852650643d2a7f0fab10faa7aec444fa0e1674920c712b62ce924198423566a788bf63618291c2c4a93b48cc153c3c8d87f8584f6ba3eea29506daeb142691b31a9e1f310992ae470915d3f53d8d860c6c83bed0e1fc9b9f69f26f1f10a18cfe29516304fd43c3e7610a36b1557110da46d0b4b91142d4a918a89b4fd13f3383ca5ab351117f840ab4879fec191887b5487bfc534ff9ba5311458569fa88a0f2913187b567626f0946491c4488a0e445074555a4448d2b5467eca44a64618b3b21c9e9fb2988b55f73f)))
(k 9 15 0x1aa8d9fe284569842ae2250a248385f88b148d956719ca143547b3ecab91c25151f62b4a129e36fd2121c456a044b95a468506766152c45fb0d1058d9aa14d2358b110d58783fc6e0b2d429054a46295b46c8c94894a3646fb8488d843cdd1b91b162a21a276a713b53a85aa8dc45fad114356a0e888817e94b09f8ac6c7e87f918fd2652985a04878ad10b11859faaba491909f22d5a25c614cb14455164cc2c859058cc6c5058a1dc6f14138a5c4c8e29f85c1c2ccc24b81c6668da5d8a1335d1413fd329785c4406141ca50212e4c8e30ba08599844cca0cecc29788bf61ab511d6a86a9b4ad286462048895741ca38eb567615b37858449063554e20d4a6d10e82ab4fd8d91d0813fc8c14f1991bfc7e897a4673a487f0fa7ea5dff0b0977faa221e99859391f4ad8c8991332f7e8ad09f3992f0b2aa7f0a9a561e633f66b1b5994b4ec5bc97888a5254598c6899cc6c1f5058d83b93f2f7dc647f84b9f48d9f69988bf42d52e264635385894e4f13d3552e634a89325c1332f3e97c8d9fd660da5f14b3b4fc2e1ac1)))
(br 125
(br 81
(k 9 14 0x4345fa1e4f883aa53986854ccd8f1d044bf4a9638a514b354366711131295520c19cc9e0a13ec70d18a8ab0a54fdaa870b22f94a9f54ca6221079aa9213152b552b43907262a54ad56a91821263190f074c4c19cc3454852aa50ec71112a30754927609497e8448c2c79c8a8ca56f16f7e952c78aa7e3b3b1563f4a710e3dcfc9aa4e950b5126c12a8ab18293388d57e88921c7b629dc7e8fd48a12112ab156c59c87b30a2e1a214b1162930b588a72429eda223a8697c36cfc8e8bf0711ea512b1330d6ab048ea1a6a86acfcda257294360e23cd552a1c9592b8391109a2cc3498a732b52aad52474848fd88b44216722b46d849fb3524e1272738909469fa2450962c341b6127e888a12fd60b54444988d629d44da1ad4a06588ced82244651825456262c745898ad52faa53f2f28628a9cc15154251926e6ab1411a919c9290dad506aafd1a5f84cd53e4645863a4fce44a55b0927297cac5689ec466e2b6522b4ae95b096acfd522d4a916a9391b3558a5d17e3564e548bf21d8a6d00d5b3c450abf9c8d55144e4bf291634d84a35a323)
(br 73
(k 9 15 0x84ab424652fd0ad848a6c44389232933dfb3509f83a1242e2a0e6a9a048ac2c39c45fb0d22211c88a361241ca1c462a20f0b33d5319e73257157eaf484a2a2167f2128a9c60e2171588915445fad11096a83fc2d5a116af2164c41b4e2cf97ab4fd0ab2c662d515a58a7e2b59f1186909464fd01b65ea79f99e8a853cfc4795f5391c457acd01fe0aad399aa1fc3fa3c49e0a20a9f859ccd54a887a5ea725648d1d466a6af2228586d8c853b3454d4e6731915153338cd36c64e28f2328ea9242c5793f23a291d425119b91d1fb1125ea287199c66a6735e9394ed1d0734fcbc4e63a18473336221dc9f2f4910c30f21e6d3365f190cd0bd3999b2f88bf44552a23d2f5384e60b5312ba9af55e22a9996c4a9cd3f0b86b0425ea72f51556894c55fa17aab3f49cc34a4a1b1515a2b4e654d497e8b0bf66729839534ac456629cc358221e52cbcfd0546a72f5e93986b047e85ed4d5e4c551142fd43d57078e84ce128cb3484919426a646509b089fcdc29cda8aa3e724fc50a2a85ce652ad2122f5024fcbd47b042bd5609f56ce65307918fd1a29fcdc98a2a6082b53f3f918bd3f49a8a79fab652730bd4f8a72a233507304a5246839c666bda98bd036d84b0d4e66a79fa3c60847a944fc1c4f94e5eb06662f499a9e7f0d246528a54544892f99c1cde41d4920f53878855784360e9194a5ed4d1eab8891d24699ae3114ec458a599ca44790f1bc8f988914e5310de8791f115284be666f1fa8f43e0eab2221b66291886a228e9b47560a9daaa9)
(br 85
(k 9 15 0x4650b3148ea46214e6710e6fd1394893942841a24cf7ecd4368990daa57e8939f48348c344462a1c5222049104890ce2891cdfabd20e7ea4631883c2c634a90708ad4512fd24644a2b115e91106741c9d1586ad4918cf85818d2353222123118584898daa6d0834c92242d2b07454445322230b4ab3e1a54d152670707b8891918d1f235eb342ba66cd6220c62530d99a3daa21aaeb54ea3f5118a9394a48c8d594a448d9330db0d43dab31095a990e4591e2166a9bcbf23c19d1b3797e47d4cc61b43ad743abf43ac3507115288d8912d529272a89631d46d0646ca896262c752912a27ce32b39d4c8581d692fd356522f45b4de4786521b6d2f4ee4fcbe2333838af27c9aa3a8da228527a8e99a9913536a3a5ea766689ab35628f06d3b93e47b5646a912b8587b022250cde3a8544bf48eb5507135878a9112854fc6c354fd4491135662839cea6354fd13f0709f19a8c9fa54abea71b41885ab454912214a952c44528a58589529552d506aca5522732985c1e66c7)
(k 9 14 0x354734ccbf0d53f54a56b1caf152398f64cc98a9a7357cbc7e9aa14e5a95263889119da5e42519455050b53d8e622abd18aa92d4c7112233b23288cbe864e41ec6d88c24888634494a9fbf49c81b55b118489bc449bc75fac711142ad418cbd8894aa9a9a7c5793e444d59894a8a8bf14ac713e5f94efd152d5318af29c9f15e53a246392a53a96660cd578895a9520f6c74ad5b310fd63a94958ad6397a292fd2b65315a1c2c23a9490a4a62afd085a1c456a1cc26e38b46871126626f114a686fd57b3c10e8f5a897c2d824bc8ac2c479ab233055241d23107304a99ee170d1fa18a859fb533db446090d444fd68b3d5e28a369eca2a3646da285086ca6164a6a6344812159efd07f529aac111b4552983850cbb15236858888ac45fa217113f4c10cf88a0e7e982610fb272531586ad48394a43582214a514ad521ac13f88523c86b04576228ea1ad53688e89994c1c214993285f22d1f115a81fc6ab1622a541c4793b42c5452b05faa94f8b12a4a18b52a454b54c1998c12bb158d9290ba2d4da469fa4a55311266838c13f4a98dc76a622283aa42a58283c75159da7d8e83))))
(br 89
(br 133
(br 96
(k 8 12 0x126750631fd2ebd20c88a321fea0d24498c70daf8579493fa4486a4c21a93a4a5c4b90d24d41247113fa557a7d0c67e97a10f4ad4d022558f09292134f6418639ec43cc67f4a84488dd2502634b895107514fad45797e43ca4bf4be4f831cf4184bebd24efd0da3e97a20dfa73a284189f4acd4184f63985f1d4af498d82fcac184891ee1e3ad25fe17e950939e8a090d4b268c25f86a648d95729f1b11b919ed5e87873087af55740d4c2bc5f93c34c7af90d23686abc7331c19a2fd7d4b8690563a4e5e0fa3aa5c7316131e664c5398d98c48d2a4c9edfe08986b342f5422b27366c8d3ea7)
(k 9 16 0x20d22d11a2c73348d895a589563ad48a9292ae1214e8d2129563843d2ac75a8849165f16a8303e8db355091aa72368688dc3e6a57ca1c3d8e9566c443359e22ccd2d441952d17f87d0fa45b34b521e45826c3ccf5ad25562fc7512f68a675f16aab638a9334b52544459aa49495aaac558ea0feb54ab1e0e10fa4ad452450abc2455e833193ed112d27da3050b1246924588793f495aaae368514a2a49729cea5e88911b87a4497318c710653b35266785aa0c9aa1a87a9c2455220433e96915ad255621aaea0d4921e8b26aa7236d110294c24286b6418a153b3452d4e29d4ac710650468d2d4e1574b31e92b53d8d1057b44ea25a95c3cbf25c68d7cc62959e55d6c56d5668a0c2fd0f688b5346be08abfd52d13a99e2d5574942bf4236859c868c6e5a8491b435fa08da147387ce52d0813aa1efda483c9cd291230d28a84c4410ad19694925ad148c6c506564a51ba1893a57454351bad842a1a94d04d1a4bf4be1269112997c245265286a36fd5392b4742966897cdb0d11a8b424888d10bf869567fc4666444a494ed136d747f8611d44d07da4ca52213453ca5a32d1fe11d4bebaff88855d7468cb6370f165425290558af293e90b49488938ab87d26224e54968bf55244486d053111187d249794319d9e8310d5750746e6219e8249c852a622955aa644c82c4a195ca6126387e9114c55299087d4d0263c24639325a936b6081a88fd889f440a2c445fa9931c9992e4985fca51621e931117e95d32a9081a88a5a36a1c5463a2a3d936622acc788ad692334a919a54945112642a6520f70f63c2419e4f8fe790f640ca6623355148c639570f88ad52aad))
(br 141
(k 9 15 0x11187d4c88cd429d01b5896a44cd2d429cb5aab06a719202878808992d50653c650f88aa45260217aa9d54adc3e22fd29687901222a78c9014b51916b4b43d1a444831a30f7e9ec26546609015456a2d74954dfa10a7eb4493aa697ad45a8b5a4a024bd4f19888d11273fad52f1a25a97f5382a7c938cd202b50a7669015ac46324045a89ea92b526aa4a9e5f117e85262280cbc588b18ea1443e5e4c5114063a9954aac808b5a1a3209f66c6443d0a4898221eab54a642a4cd97a1ea711949d3e24e9f4bcbe2bc42a7d9a2a61eb5a4866c1cc10879867217b3904da4cb52243d5217e4fa55829912f60a1ea79a84e5228aabcb512d5f96a8d08d5184ccd52218c8d42842c9d6a9f68c8c454b55187d2a6b520ad14293921ea9ccd82292a32151a214a33044aa02b510542b4422d2a999324c5114056a68a368622c21e91a34c6a72d49487d2d50ead07d43b04544a9c04b148d0e558ab458635a88d68a1415eba4063a4c43690b0196a65524042b4854589495d80aa42fb05334925e1b4c12665653e923345496aa32646692f4e57ac1a9a9e324cd3d4ac68a0c4a65668a9c2acfa54c489ecab458609644be22854c846b1d4e68d25faff)
(k 9 15 0x109569827e97c9529c265522b62a2828cc35822d419e55d456a9583852e532f2adfb1d048ce5093066a41d090ab67ce64e16aad28cc114614ba9cbd82a78cc148c853c648cc3d525451921ea9053c652e2da4a89a8587ce54621ea91525ac655a2a44ca921eca32a32f17b3953c65825051d0993da830f46454cd15061f490a31ecb65043095d50693192a2a0c752e204b53444cd061e5f282878c11eca38c8c12a63a2ad8e051a44c1a6c663ea77ebfc264ad304a325842856a8e126090766cd519149838a784a02a93590f10aa317a5688d2b5470920284ad4318fe17a7f84a1ec108d2027f84b34f60da29a67c3d1aa322a84ab48a8a782a128cb042228d464d629c88a3284846b46b6a314ec1334f643c84d0c53c665673a2846a4f09454969059ca2a2868d84a8c93ad44648d8895acd2134b20a848a1c255a2560f2b94825a7526280c3cd6a911a4e49caa656a3035a65524c56aad09923b2b5484e656a78cb05fe5253546485042cd613072b467a32b510f8496a20226c3c4b65e754caa55723)))
(br 85
(br 145
(k 8 13 0x4244c5416aa0e84b34b525e7f99e41d6b0b1326a9465a90716aad3559a15acd8c8b56293925a9115b0906a98d22a082a9ac4898d3235491538354db292c612cd9aa7c43e364a501839aa15d979d498922cd11e35462a7e763a92966c1c38a630f0da96c05320ea6d1014de5ea30a11d4da56cfb073542c60e6ab361243c911ff3126283ad44e5461d60e6a8993559b0995aa420288a3d5241c3d93ea9c459a2a711538a91ec9a95262c1cad84838c6454c04405524a4e30711e3361625e8f5488f1c54e44c456abd)
(br 133
(k 9 16 0x4cc96a4456c2483bf446e624bd113f59e83b3499a5e7e83890b33334b5838979aa83b352b2b0fa3f4914c915132408e2fd08352a2a91458d512e498714594ead1073893144499ca55a4c5aa9520e0e7336782684d1c4f3311333c9271119e446d241d3120667293684cc8367c45417ea644a85fa64254de5fb56628a838cce0e916689914b1119efd2364a54183867d05fa22c4b916669bc47ac62333033c45271227ec567619e990cf8abf51145894bf48399e9966a0d6b0d20e8a9fa0e2fd45a123f507668712830714e44bf484c456abd084a3e222553225499106912668f6a91b23688b14fd256257334ab544a97a4458a444d558a3d2e435192672916a6ad4486a563551b948838ca4420eba16b0d8d90d57437a57336acc49a8b4ad61a0e2632a23aa0c93aec454a2d5113f62a54c446ba992d44f911222948993ac35064a9111fa96a452b2f6933383aa4212d5988d53f487c6c19c5f9ee2229d096aa37310fda096a53a9507a988b22afd14e8494ad507d3890b074985308929c6c33867888ff8dab44a8cd48912d515a0858dcc5392a5aaa513e1bd7e97c1e66c7)
(k 8 13 0x669352632b54a644d53e5e98ea72d41228b116a93348e8cd2a622b5868aea1466cd42156aa90895abf58e830e29a9fa26488bf4918697a10b193f58e2226349d193f488cc43f53307668a541c41a2c4aa0283895404489fa8352a65524044064f0524e448a7528a998c442a622214a93f58e835ad4c93886c9d224d50a8a9fa548c51fe4e66a4658e8545488a02fd2227faa6ba13f354343153efd17e1fe6715d2a1fe714051162aa5322a271254589fea90a988c356aa31225a99a19ad51394896a66c44ff31886cc63226a851fe86ad58a25d074343996a669014452ebd7e9114ec95bfc6292a12b114888f5e9fe3fe5697252488ffa891d256ff9895b07d4aa6e6b20e222f602a541d5333)))
(br 133
(k 9 13 0x84ab50720efd10a4255a4a5fa4acac41c9cb55228a8a0c1c29683157ec3448e228393941d11222a78a8454c2ad2468ac461214ea541ca494f157eaf448d094562221486cb41c57a86c560e21a914249192b8384ca154a20e632949936cb5aa1026ac9c5ec55fad112948d5a26e4a52aad958af2c453a2aad8684f95e54d4e4a5234cc443894e29e2afd5eb34839fa4c9aa4555a246ad23c56cdc715e868a14991076890748a56d51314ca52425075e88b8aab45e88acacbd84888af487cad3218d154ada28f579234548a88f3688f879234c65ead09786923454919b51f110d14a50d8abf44bc8797c4ed0f47a5e6d98836b452b91b554ea9091b54c64eea623c814dd3b23250e13054f8a926e9d866c260a9f958a0a132b27ca715325f2b578a74253f37084cde561f44ac26a6212fd25f451fb6154d4e810c60c67d26f09a99371f49bc265616d3e5ed4554c2da3a8ca476153a3d7a17b331534e57a7d1124192a27337256569914a5683fc9d154aafc23e6649c47cccc625e478df4f9586f2bea6a70fd9d99a334a0cecbd9993757caf96d4e9f86b0414ea9368a9428b129cf62a48552836b44a71ec68a3c45a121526d68d0e2a284af2a429295dcd7aa70e22575d53a95fa122af19ab111e8493768aa466912244cd0de23e1e97aa4daa707f1528f2fe762a652a56a81d55e5897a549c4950b1a492a7d17f3322a50915588d5214a88ea71578478e34925a9554b460e11250cdc7123a9517a8c85ea563a7d03ec64508fa4ac74504fa4ac36be4dd0f142615eccc142bd9b93d2f52b0905ea7e6e23b33af85ece4a9c75154ae1e4442ba751f6e64b97a9d82c7)
(k 8 16 0xb521ea7318a54551695aa421ea72d48b54a728ca0a16a53aa48b88c345491653b1cd10c14554e4ad6a4551620c60c3c4dd0f53cac314be8b5498e0b54a9170d31c7e8c582b44f72f053c3cc60c52a5323160b530b52a4c58793510ac55798da3232a6918829fb35436764ed0508aab4a99da0b5d4587e8853f66abf1aa134fd62aa49197e41891c9d2ac14c88ca4e62c152309749c32aa6230d5a9290b514aa93f4a193d628a4ad5fb159dc444ec5297f539695149cc55ac1496896a166a24425a8558c5496ad64e4b4b54688acf480a2b2d5483197c54a650516a5494d8aced8b2368a7c4c94e5a9434a8539325aa5cbf0975393229e9b190992d52e529830f48d521fa8a83ac557e8b22a54a9d8eff))))))))
(br 105
(br 133
(br 102
(k 9 16 0x41c33bf43fb049920eab07ea36894cabc3f4f60ca7b46d829f24a88844a64b5948af27e36304892ce1e4944cb0460a0cb31823fa56122cc40652897eadc4c89f568f627d2724b1f5ba0e1829706d98a4660a9cbd12a44848adcc153acc6095b3053144a7e3610f49ab44c5074ca52b70ea31b043f69e9790f112995b89957af48895760a52968c17e8c18da7c7e8a78da52b3398fd182a910f4488354adc2dcfd112995eabc4e531133235b894c8d31569fa1338d9fa8960a7c84a364e44aab65223f5b7eacd024bcb72225495a599294a9d41b532122b759a9d573513e2af09282fd5b887c944f97afd272608fd3053f570954989329ce72f0a79a9314548ace4fd40ade8a29c305525e860aa4bd97a4c4c9151cd5a224651322557a7360a7c204958a9154e4fd448a927c4faf439a64fd60ade6e4bd0713e5794efd0af4092f4992f157849cc97a053ead14e5a89924dfa29c40acc9584ade5213e59a9c1b4754c87529e232f1294a8a7988958a8a759add0755cac1669525e0e2d445926a9224a0a525ad299ca542267288a6248cb308fa9d6644ce5079684c4da4f94f47d66a78da456e50422d2e4cd114e526710a949836a6693458932253f3709320e7f988754568295097c56821131b22a22e4f2f9889788a9d5a13eb503ac452e14138c5526ad0a7ada5629c979be2a8920e4a51150447ccea759a45fa2a4b706f4e437d052ab30a941937568934a9314e43197b4144a7c82882cbd1f4989710544acc4d672a0a54de0f2a92443ca54894fa9d830d10a2bcab8390d21e84af422217e5e7d4994eab5b83fcea9724c4052e1fc409fe754aacc205064aa7c2dc9327e6e57c37a444f8de9586a9d82f9)
(br 130
(br 132
(k 7 13 0x689f234636af0f93eaacb30d114e68accf93eadc1d4cb1b5560dacb59859a0c25a98a7ad1559b56e950da5998e4f5a2b51319587559a642d64a10620d26912556e25481659610cb95aa7314caf44acbd919661b5354ac9c86d53b1e62ad04d598a731d6a4ad3511e1d58f2d256a9854d4ef92a72b47a361d55f1b58f3d4a89923c9513e935e95318e6128a59945639d55ac1)
(k 9 15 0x15a5b22456b1c7d932538598a74f5f2639f43e96f0d1164ca4abd9ca44838204df2b1130d31e7213995ab45b996bd18a41c5bce5130d9890780ad45a92b2f44f4daf947829df26d2b456912bda288b2d49328a5a9451b526a714a4d54553be44896b3986823d4a9312680a9d8ec1166638a7021535ae9f5661f58e0b35ba9e1a265255ece5221232916644ce4429222257a214a763d442a68f27d7a63c0423c859e842cf442d26ba4752510b3da8b456a0bdaecd42d57a2d61a04092263a3a5ea763ce42657b0160c6c2aca52cc30d2aad1f22dd662ccc79e84acd4c75ea4672494216362ce4b01089a2cc42ac42a445391281598a50f652a3c8d95632d1e895e98f395a939272b307f22c8f24e72bd1454e54ef9116479394988e88b56ce54ec760c3c14ac73e4e20ab61be483a4ac798855c9459a660209f5b89913e89579671b09352b1da2256495076390786cc48393246d0763c04a48895b88f2560e2564a31c4fc6d0ad15a89f08955acc8396f0d31cf916a57899598771f28b2cc47a556f6b149599074c58e2acc77cc9423e4a47c606464c90b498d8a49f455a54949756e0634795163abcb3112ab83b45222728f11e9aa7cb30a9a9ca547be4255861c46d2b4448da955383892a29c8f44ce56b0d1399288b30d2a2556630d5a12a479fd6a0ea38a94368ea9108f80a729553b1d832d))
(br 74
(br 96
(k 9 15 0x46c3ac242f4c784d7431d128510d44ce45396e4993343cc737aa4224494de7596a3625a8942819d2631a3c498ea5f075969bd53670ab98e6b19d1e22ca746d092f8b331cdf4b25e21f534084faf63625a891d498a96bd07596be5fe14b1ce5a4d25a890a75a8ff158694907d49ce425ea55392f49cec49af454d4b9684bd0752cb515a094550612756392c2b4bd92a3a2f42b4ea2ba755ec961207547cad1d2730d16e4f926bd8abec2b44faf68a27d020de3e98c9ccec95a6433af51e5144fcce1a1b4731bd8e18e930793791631c5f19d273b10139a6480a129aabe3798d4e1bc7926a27e1a632645998e5b93ebd44847a2cb30dec711e23ebe23d1b3796f67053967457c9095258f2f3ac9c2129a98d4e5b9014f849df34f053966f93acbc48d2724e757cd7c4993ebd09329e5e4fcdce60faf91665baf45396e24d3f3713987d4d0227d0f4244e61e9d93921f53afcac1bd4e4f89393945440c9ebea731809e9f93a2aa79d92d4545854593a2aa73abe42dcfe3a90f0cf2745526bd4784c9cc18cda6193284cd42ccb73e89727e02bd8d89f2374f0c3272a72f8b092737a9df35f25a5062a8dcec3e926bd8688da2a7f04b16cdea706797a4c41e5a1762a57d0f8095f849d4295264faf58f3d)
(br 138
(k 8 13 0x850538ff0d9cad45aa0e5b90a20f2b10ac7568b520e4a692c716e65a0e97cacf938d447f9564097a2f442c6c8da7246d2faeab44ce93076382de7b2f0c7619f65ac1e5618629671539b4b50fe25ea7ced4f1b0b77d8a96196b070b5acce61b3121a6390d4bc5998e5ac1d0217af920e4bd075ac344bd5a83b1ce3410b731d262dcfe2dd4ea105d9e97a25a5ed9d3d216360a949b1c3791e16a36d2ceeab8394f43c7f1fe8da525597ab512f9488b1dd3d559b56ed1)
(k 9 16 0x5593ebd12755966cb0ab224754a64eb71565ea531b10d4f5330dec78399631e5e4c4f932ca2a1a63a532f538b732caec1c94cbcea14f3109913d4cd7432cda56d46632f0519194a59c961e27aab264808ad949d4405299188d264b711fb4a1e639be6226566a78daa4369660df072522b61b2f448545132f0639ee62405672587891167510b33990a1b4b3538bd0deb310ac744cc4226625a57594b44428b327d7a4951d2473d6888f2158f018dad42ccb79e859cf6362b459cf50a41c6898e7b0cb9eacd6a1963e4b35b9f44c86b23d6e31c972cc47a1af937aa443566b553868cf49eaac95ab4a2a6663a5e14228cf61ea9498bd15a8512b31d5a2ccab2dd7a2de1ab544ce43453231d5a22427b077fa3663c056610780a4c8955853b2c65941344929d465a9e4e1a31b41c37b2e7aab11e688ea166a7346520ded128275272938dea755add224f4890bb2918e2ae0e59d4459886aacc744d040da4d4f54e236659327306f8da0eab20ec744cc48390763c042ae364a453912ab5ba0ed15a8ab1571b157072dc838b71bd669918e20e65cc67a4e4cba8a5241e022532306d1360e7313983b1da2930d15b8731bd960df3b18d1e2cd324bd1f94a9c1c4ad266522de027554cb45393d558ab5b8c7568d131cf615663a524a4ab31d272f15a6898f1b3684f96e7f0f2935e8851325b8ab2651ea92b44dc9a2a4ea94cac4796ed10ab2dcea498febd918ab06b55af46397b1b17acb0e2ad4b855a525b8794ca9c949fc65932569d5660ea9eaac6894248af42f46d152428db3d55adc27242a4b3d558558e6915eb2df309)))
(br 60
(br 151
(k 9 15 0x43c55c6d252367f8b52a557110da5a95b292521d51b4a4ff2ae22fd0a74695a444ad3696a13211a56c54daa784829e23157e85bdfb2910aac8fa88aad66445452d494957091324c51155c3d532b0c19ea12505114e5fa24a2a6229ca3492a229c87560cf429d6a24a75609119cab4a0982304b329e22fda49254c453c4483a6229e7a22622ab21212e47ab44d29e2275aeb1c2d51e6387ea9ca93a85a9fa8aa9c3dace764e4fd4c82d6235d1314551e4ccf44567a2cd1588bf556d118a27cfa2cc3798ea79d8529533d16654a34ea2227d11e455096587d42cf556f912e4554e15a60a9d8e5985f3e53e2b4b314156a7c4bb1432d52931162b4b64192624c65acc2a58227d5a46d8e5b37a9e76112b5454529662b4b3a0bf65222256d1456c545795a2b5662ce2268bf4ea22a9c915345fb3d2c298a722fb315a93968c9c548a57e8895ac45570d11608acacd6af4784cabc970c52b52e5999cf6344c52244951e09e8f0fa84a5d973d109479a223d1612f1f31d1311558fb3447e9447d4f854a3c7eabc608e616d1e9f212445fa6510f95a6526bd)
(k 9 16 0x282599f25061a68c546898e5e8f902bd27313e455b46122a4ab2d4d18aaf51e0febd31d5b2508ecec75639f2868935e90d166bd8ab048e97d988ab31e822f48688f68aae2b070b555823c99a9aada22ac3d957535e8991325721aa4a52345326f10d8faad661133117b394a58f1b2361fc8f92a3a8f81cc8f37d3d1f3fe522ccab0fe2ad1e7fd257a2032511d5e91da4ce42d4a78fa6e3fe93296382ccea5e957411565994ea0ca61a2cc59a9c4e60e4485aa3c778aaada2fd21a21ac17c8fd0c63ab058e3f4991967e9f23f5a2c521a21aa57c88798c8da958ec153831be4d131c18e8f888c722ad17e90d65d7c224a5638fd86ca49957818d5e1bd4e3053f0d13e2248f3054ec7037a3d4e4fb456a2150722a3463e95bf493b2cc109f5a94a510858d85299c529edfa29c9f6084f88137a9c8965cec2d596295fb2907ec051a488fd529d42347f9348d9fe7da488dbf5a29959844a3ccb10f6591513e224a72226f87ad44ad1b879fefda4acc295fa4450142b1c8da72888b5659294448ad05fb0d2224251565be448898a2a8f5a932d1559070ea49c446287cc95119d883a62c7314b5948c555a3c2bc37bfe364461e44656037c3e36b31b5a29918a4acf9a8854c825aa9cc5988993e60209f9babf332d44691e49c3e22cb12623c95a64fa528eac15484244fb46361273925d152a62224e4a8f21e2d4a98d87d314d19ca1299097598932253ec118243e220939cc3c23df65ac56ee27c4fc9ec22ac55a3c9710f55a4c195269f84b2d7b3d))
(br 53
(br 158
(k 9 16 0x910c248a3416a0bb39214fa3f486b2ebe634a44b8c73450a7548abc2468a9828f40915272b53f44b9f22ccf9658fd949851a3f47c966cb0639f4c631ceac148a9c0a3117e92231d823048890a488970cb96a3d826310a2461ab304896b2547b4441e5a445078a892985fa23c9360891304eac7af8489a32d1864798e59bf652a524a2054e2370925244636fd9a8fd20529123978489d55e87c6c4e488bf50a48bfe920af2dcb342ce410b1b3fd66fd68a642949936901294f931d0a434c71394550244b456a3f40c6cb3e87d42be432ce64b89742acc46d2542b1cd148aac4b8af9c81fd6e992958216e2655e611cd6a244ab047add8259a644c96623ccb55a5e1229457a4e2abd12640463c448db44ea559112d4a50da43d1a10a5291b110a542830b1d1b25af98c31e372926e80848a164aab2369ca2280a4abd4783465a8d2ac8090f48d15689d44588aa129ca051ebd5b8932942be361f4852361e2c30faf98c1ff258089325c8da462275237291113a90a2164a1b6125a8248de973eaac47a2a4bc40a3e12bd658428fa630fa751264591ebd60832cdb3123e97acc5e8dac12527f9319592f68cb44b95e5b90912229cdb5d9a8a514e6d6892f0fa468dad112d9787d1b55e25dff4959c6c405112b7313698232c3e98c2926f8d9fe4d0e67f956d15984d32c8f52c3d32a9)
(k 8 17 0x9155be4568279b52d11ead4c9562ad2d7ca1a0973a93294ab50d95aa416a8f06d54a5a7ea649e16a48952ab95b445690d548adb88ad949328b07ea5c45aa4a5244ea224919488912e53a45560912d6363461e5150914f1b36d74ad4b4688614a48918275a4bf532b315a52844a95265387ea9444ab6520d12d4e2895589106d7e982a521aa922a42837b05094b952ad3ab1c579162b44896aaf2a51e4b8b318eaf0762651e63a5cf62a413c737ea656e16a54a3c3ea5c84a4556116516570912e3455e45bf4c749af45394a4c8a7295f22bda24ac7d256ad4355226494932b7458af14a57bf57afb115459f2688b52b456a9d8e5985b99656a9d52244ad122b312268aa4ea4b52b096d26523f5feb30b37e952d14c83f5269716e23d1549aa57a8d))
(k 9 15 0x15a52ced2926488aac1862a7e98284a22bd1fa599292ad8e1849ca2a8b25c735ecac4a4992ae5a264ab7e83e871458ab37ce515958a52d420d0a9907b5793ebd1225aaaebad11162b58e294da295fa1fa65acc3465a2b6a0ce5113eaaca29fabd488ad27ca560c342155e52a76424c15ebe45595e27a56295160fa84a5c8b07322c977ea2a22a8f25e132b5e8a511e95abdf22acaf15657c542656e5591557bf5a212e42c54c1129a2a5a911a286a5225c5f20e22fd59841d561ed669114a8b1424255a59a5c5295e56a3d8e75036c34f9116bd15e42b462a0daad06d4b93250af45ebe457956d184852c34222ab27d16bd1560f6a127d5ed17e9114c41ed3ed15ab14264abae84bc24fd454c140909445293687eaad29599152047e915569b440b045a94a4491e4555a1d5835d638c725298a226d08d2965229489a08b312ea522622fd059ade7231cb39688facdfa9114a116a59db061a16e4c9b50904ca965a913f4156a547ad5a216e6d31d0918e9118e434c752b05f2a7))))))
(br 127
(br 98
(k 8 12 0xa34bd5b1515a26c9f28cab99986fd08332d360e241a2546454fd4fad44cd56f90793ee2a035c452e997eaf48d83f89736a94359073caae2a3ec7b20b1b22a1e5058da6c4551eab5a89f1154387922a874dad4448891ad2e4cd1d524f2ab7eb4411f498d99609a9b1a28f25e5e1964c95a9b13f8da5c4c551978d18aa368f3c8ab0809f480ad63646c8ab453388a3c7d91b26d6a7c9a28513b8d92f87a650e3ecc304c8d2b54d8998d95c445866b2368e84cc6e624753d88a03330691c4c398a230d09ba158699be546a9)
(br 128
(k 9 15 0x32cc7344bd0b3928cb496475d0f94297ac10494d7239eaa49993d91a4acd12a4163a1f495ae89528d8e5754b133050929cea6955e88ea144d8854ab1c4c9364aa96bd1364ab44829054d92a215461364fc15a210e8510e9b2558e27c992557b5d18e4f5a25457a54cd10f62bacc4ab1eba895a94b13268a664cd1a28cae61cf426546346962346f10e559962156e7d2648e91ad19e9ad521f4b512a4684fcfc1f50e37d4e665aacc928979996abd66c6c474b7358a928cb719a12b2582b0507146cb14187a4630451aa636246a32368530460b3667495991b133838898daac4481fcf655a560eb520e51aa48d94621cb507561a8e9626c9f23e8da560ac163895266a30d6ab0fa45adc4a9965194b35aa451891d2d2ac110f60a0ecd7ccb4469165a88b08d42983330594682350e8599851ccc4699b3b45865a366313642a1d6b3f598c122227d833313613e4db06661969b4589f0e29b5acfd7a2662d6362d4bd60a1c5596a2a4c32d60e1dd829503ab0d2aa36389b92d1fe768b182c30ab429466689512acd60ccc9e9462a57a2cc599fc549ac35a8d1a2b33328c999ac5b9467f4ac95f205d9ead443af441cb73b842c6c1ad0ab79ea55a315)
(br 138
(k 9 17 0x8d2b4cd0fd418ae36a668b3ecc31464aad43c90e4cd4621499a5ac14a9412667db059b491366594b26288ccd160f236a7df626d6a1e4c13343053efb0ad3ca2227d8333a4af4618a5358b543861db5460f6b51f6c14a8519fa56a041566d2d6a2711849ea5f1114617b314ab06ba1828710a60a5446d86184c199a8e92c720e97851ad6720e25b84f95656d167156cbc56d1f9d8c7a592f336662d56e2774b47ca599b3351ce45198e999335ac1c2d497d6e762d46799bf6821e4a5a6707296adab3399885ed2ca0b3499cbc4ccc322d2e4d843ccd46670b543a772d60c343890a30cbd9c8459b47da8c855b8fb5059617a8b30cfb27a51cce22f91fa10a5ac44b73f67a10f31d0aa50da2acf2bd15620d36b597855c1c0cf4d36add2ad104295a5051a599289d9ec9b4585192b1b13d4a8952c9ec4f64a4aa6c2c90e4ab2d6a11a5914a146594693b3355a2b443a1456a6e66612664f6364f4cd9d9bc28c204b27b9da2e924945b89b65a2c2dc714f8954dad4598c13353e2343063665a7c9b92856d2c60a6d17495e8294f65e89b5a8bd44582871f63ed5a3ecb58384c55a8ebed82956385a9867dce42d6763ee0f311962544f8e2cd19a4aadc9d8b8a5696a313b52d5acb9c8378c2ad2d60e16b3b14633ccdfb4115a5289f30c99bed2a0fda0ab49f669231419ccec526662548b33d3546c1869111253d892ced4665acc65af43ed463ed2a50adc5e8fb5294613750e6692a8c869338ebed2a1f69566b05f22f43d90eb52942154a5e83da6c4cd0a9f5a96f3d16a296fb16b3d5ba55a27f)
(k 7 11 0x88a0ac120ab53352d0a3182cd8c9334f622fd0bd6096a28c95969fa4c5110c32d4e22ad2260cb49c92f88bf6bac71394289b222428e3052556a445fad115a5ba0e9ca226085aca4c144452d3b9cb45fb0d))))
(br 125
(k 9 16 0x83aa41cd272a66211aa92f60f0914a56856cfe1a1cc3cd2d7afd25e43e7a5296a7e84fa5f0d09c9f457e729586cf58210d4f8c154cbc25ec154b3421e5e3048496e60ad53e14ac363861c6c46897c6d0f36cc43e8eac154cf62213eb51474f89f97b045a90d31c63a7d8225ec12d6632704bd2ac1958c130d8f098282dc63c6d3eb5097c6e62a90da97c244489ca7cc752bf6522dc2456e0deb72c237cbd830d0f228561478c12beb795847ade4e30479087a9a3e5f0914665840cbd8211e4ee3ac16189586ba9a3c9592ba998d6f0f12f519962728f09597c34cd10d4aa7d83337ca9c7ea36948c329d8e46c28cfd49b445192a3f44ab054ec7a493b13e12aad6194b5bca428ca5add073f652931fa8da9e562356721e30e7ea916e4dd86d1186c704298c3fcec939b88d26e2951e935487546c5b8a561cdda22369f11e935e84dd1253b0d8f3d16e4997acd8888f09f9bb2c3f81e51ebd14ecd49b04c703ca7ca911154a4d1e26e869fc43d454a94629ca9668cd40a1a936098f3b0a5888a50a7878a53fa55820a6c36570f06d888c1a6a4a214958ecdd46c310f51e5651ca6a2466a9e4e49e1a2a48714246a8c11f4d36a1e1b5121b54e1a231d355f3fa541032bb5b366eb77cc544fe2a28e1e4087c9e454a1c7c9152a61aa3415264548ac44fd28e2a45a97a54d1e231b2221fa6124488aa61aa311b5aa13054f8fd45416b3f4f95243c8aa36869a221d533f51c4484c1447454c3546f96189caa283aa43460eb51a2fd09cc348db456a84c14528a516a7ecfd3e214518f64fad5a25e8872940bea34990f0754c4410da28811c6a25e90f0f548a3222731530d84be65ec5)
(br 131
(br 98
(k 8 13 0x3e4549a329414205362a686d6c86a6c4c8a3688fd424e32b498489fabd2a6d12125ac34f64a421e668496b0d65cbc46d7a2bda20f6d1968252913db4430ab45791e1e52643af6122bc9b28c87099a1e8751b456a4b494a1b09146d111e2029b87a1d53230a35a9f26884bce32b22280a6c5190143c6d52c323a61a5e4050e30d4623a43e5e7132e561b47922444ad45aa044752f38a22a98683cbf499aa4548f3095e89728c3c897ce552990508f24b4fd44a8eb65f2822a7398e9234cd2b43d0e54cafa56a9c745a88f54c8d4611ea9047a8e2a7ea1f2b978b5829c42cea9a3d6a23aa354c05a21864be66a90a332c869c55242c25f2ab)
(k 9 15 0x12312b9492b52e1a8dadc688b58698ec325a7ea228285aaf45ac3482b44e225a7eb4451a0ab52f92d25a82a52b54aaac889235494b689093f57a8284ae3aa92727e83cd4e12bd2127eb455615282cb4c13f53944456a7a3c9462a52b09868c3445052132f638d119682af4999a2a90ab688689872354cb45492b51832d52a356855906659e4875e87349c51aa52b0917afd94a4c619a225663b0c558c752855a8c4ad5255b1d2ad1498b730c688b595cbc5992f1333c96a895e92f68aac266a3619331272b97b1e23152524cd521532957953213291662a4b51fd7a6885aaf4d182c6d6e2a42d536c718e2a5f33346d8649d150a9a9ccccd0fda9842d2d8e4b55316663aa71b35c7418f3d8da4e2f59a344c796c140fb53939336687d214cd96be5562f4a90f74b1524257a9b13d878d149d6a1f33366a1224cb30549ad2a5ab465aab0ab4785e9667b26cab30426c2f8aeab9eaa4928ab9eb361e146a915695156d10fe2a50e09b3fcc59abd84d4c25446b44bd11e3fb36122cc4aa0ad196ca45a933878c1166b511e3fd4d7a2d4a6c24234d72d68c6e4701))
(br 128
(k 8 14 0xa08f646cf4cd11b3346c66d4ca999a8dadc2ccbd22ad19e84d91e55af4b366cec6884dad49563b0c1ed1b5b859ad4cda98b53344451bae98266af496b467661c14334c132e66336a6152c161885304a9156cd5b9152a455b342a556cb0c347b0676f90c19d8f617a54c445eb04b34d8a96587ca140f35d68ad42b9867c8c33e67aa93355616e519667b11e9b2122bad12f56a06b24e2296cf55224d4d14e5ac452566aaea63342bcf421d3d5485a9eeba4cc99a7e6b29d9ab30615a982548a4a1d3366af40d67b156570ea46aa67a21442cf42dd0b0596b463723)
(br 98
(k 8 15 0xab25668b0d1d1562573961be45e93968888a1cc311e4350f3347d528a88abe6eb231568d99614e87131455a24755354aac5594e0da870daa354b0e22187152a455a144ec9ccad860f242ce556a31315492b4ed56cb7c895956a9156d1085688a30d653a3d531105597ca76883597c23d0ea754c6c3e68a8d854a9cb58687c9e488aa556cb91cf430cab21e4645846d0f3f45422e6238a945590d4ad0e8484792643c349ecae63230da6195613299a129330cab3589fc753d43c45521528724c48e122b71145aad7a1524ac86d6ca9518919849193d152a54e871522a54ec3038ce54a2d4a99887911ea99191128e2aab68853899a1d528f10aab1522a50e112508e28b14a44b4556a30538bd84aa5262144ae12a955b2df32f09ca9cbd34522236d13e612112ab30c23d312228955b456b05)
(br 138
(k 8 13 0x7e93b5ba5ed11a2ab04ad0d869d8aecc65e4bc205464c65f3b53b1c4ed2f5e86d2f5a24bcb70a795b0c5ba5ebd25e5b986d19b8b305ead48b29e5e61cac4bd6a4f4ada561e6872f44b45562bac326649cec2ad4310f2b618c31869329e76a32669b8618d751575264ad3b53cbd8f1122212a66dac57d4e68cad6e254b7095a6b049ec442dcc12ad2b431426896e21aa34f58288cad861a2ab30c7f18693186a710a2aca929d1e31cab5199b110a56188725486a8ccd49886a54cd53b04868a755b2e760daab24c15c6d55838d75268b04aab6c132d2656ccb55ccc5797a558855bb4431cea5b92b438819d87933556a797be4509828895210e55ad4a7598408feb55e84ab0c30536a77c8b7156a329da218249d046884d997670b3539a35ba0cbe1b23)
(k 9 18 0x6898f511346144446d525e9a286c8cf92a64e50955a3686ab2183518e8cb7ca54549a26385a952872dc68a1a3058ec32ae3a0878d956acaa48db44182a6c25530d918c321df2a30ab59846cabb2aa45baccbd436462aca311ec17cb342cd2b5592ba2868aaea68d866d04a99669589a3094d504eb098686093460a922cca1344c19c985518e819b61478878dcfc2d4cd55acc47844ad4a955b44bd0a99fa622933b1d582c78886694463a32869d4609bc43582872adf32f4140db3116739548ab2dd6a1870d31d1b4ed820f697a44245670910997a77310b521509978b730e36d12764e5099792b31d86c182819b535b9871b16a4292f66aac23d1b0e647a1e5e4ac5867e59a7657509a9c6d6e46d8655aa4bd13b47854a34c38d8b52a556d10a5215862a676c788865aacb70cb558549bc88c256f2b14611f2b608a9304cd5bd4c518876096e658cb335562a4bcb04cd08f43a0a335570995cbc66a226590520495952c360cedf225e32d1a8e8877c986a91021465bce48f35854b0537531525997a4e5116896132c9b7cd1412a3e97b394890a16ed15a931444b32f45bbe59a54aac5499a2d4cd2a54d5b8a965865d84cd10ea960c34668b74d56616eb5688ada9e9fa6ab726a4da1d531b91cf449939276c19e8c31871b186c70a95294e44aac5992655b36222ad0d21a2a53955cf449a1a132a92f50d16ea755b3646214b5304cd25618293a9c24688bd3455663c460b1f))))))))
(br 135
(br 102
(br 89
(br 133
(k 9 15 0x11b30522468d544a9c0f74398a5a99c044c511568735b982305fe4458e1093394f4e55e93089538811d6129718296a12956a9394c456d5d98c5c55e2298cd63615684a14a0941adab424c1f4a733a45567fadc25dfec11314d52e25af94d526d52128ba022254f1bc093454e12286c7578730e663c24af3d8a125a98a2224c899cd6c9892d9ca2284a54848c71268157c955a45c1127353a672d15750d2e262754051a50d110ea814052b09126184a74051a50abdaa425174953324a28495a0a664ad2eff2b624ea6a7a864951754d43218a19fc9799b558256d3b0be3395e378c71bd4f532129294f3526254e03178d98c4891a1ccc746d2a57480be467a544b92b1b42931494558f937a5c5a9310eb1137a555a45c92d4d1b0f64ad2eff6085f12725127011821563a9be224f52580a55aa790932248124672a08204a19c88d2867b09135a1a57412f8a1225172132b11b46942489133553850abc50c242f481ba8816088aa055f4192840d043548d8bcf42051b11a738b89363c9602fd)
(k 9 14 0x2924d1113e96a95494891569da5e7c82928160be62f151190e7113ea12184889f50926856863518ff6096f17182999f69225e7fcfca49e5151ff3392ac428ea6869fe55897ab486a8cb7ad82bd26ad1fea32f83fc5cb54a95316aab27eff92b3c639173fdfa45ccf12546562ff5192f3fd822347f98cab24c51a1c7f9edaa33cc127b3527b090ff1f25e1fc5b7f8e6225aab15ba9c434ab56982305094956e0b74321292addaa54ca0c34d54487b2dca09f2812ac505830d3fe2a1aa51c5d090d51aa7d9ea664d20e19d6e0ce81609118b8a32de2a28d0799d2450cadd7e8a7f8936a856a6ca955c956254cff2ac499564bc408c3412c536ad0812c61a08d57a129b3192b4ec4950940a1a9b9fa8ca4867535118b861244b11373f92a12b76782c5fea31fec111212a3e912c186892ac5fe0ce9155adc276a331926558ab0ce3fade3e4fc5bb0426a414a8b74499c46abe7ad5538b728c067a9a1536548a95baac4b53f5b93349582ff0f645d310c63d95741939174fd1a157174fd6ed580c8c45d250a4ade2e84d6d1f0269850e37ccd62355171aa6f048934a12c546871faab2765bc7c21cab1ec3562e639a82362e2ae5e9dc45fa182952344c4e64e531524ce91262895bcf54e14e82cec998fd53cbc548a4a9d6f23021d82a9998a4adc9da7f1953bfc16244d6c6b29d6e11aa77ec5e031b))
(br 85
(k 9 14 0x44517988b72a5f33d1463d9118384295a7328df231c42873568634788f51be666b118e2c6567f8a1d0451ac62e2dca0ab44988f99c45f31508cd4c9aa63632bca985d682952c6862c4af979ce2e1cc8513339ab49307139a5418cce917cb3c54e7a1aa9799818e6a8cb1c41d3347aa56254c50dfec72871780c6c5b9aa54cd554a1a5e8950ea7116e7d7c8102b7a0a23178a83aa5c7916e389b46a96e9111e9a91b4d8b78f9118a9351329b2de7a950714796ebd5381e65e9914349683170671e6ca49c9b27b350ceb7a0a559e26c67c5c1c6120af8393d8898cfa1ec8f53be445425ce33347aa5621c49b2dc8d9535b86b29daa95143319114d8969f45b9aaa74abe4389534d8935baf4445255362e7caa60323097888b735662504a1cc65a2627325e1235497cc424e5e25e8633ca73dc44f2123311322c613231314c9236a96e3552f2b5486a932369cd3312a489621cd27431025055a7ec54a1899398734ab3e2e09b488734a92f113f4246399ed2a4ba9c8a8af48c539b56e935e94324c4b525426876925e2b31b998b50d52b4e675a1836b5527310937ec558e0fa9110929e46424e6950794252a850a74890107d29ce6244853395e4d49adc9c83aa1481398849cd2a19c849cd2614f63162a0cb431963094b9651d4399bc39a9c538a799a6c539413a962973cab42b4ea538a9498634b50913d88a02794a898a5a7509e98ccea748b55f30b)
(br 81
(k 8 11 0x8b88bcf56e234ff27a60adc1c4da1b47560a1d523fc7b63a9c8b9434658e45c2d6668f16e43a9d52b125e9196e7f8448874311a40bf62e45d8f0125e7f8893062e4ddf24ec54cbcff0af4fd1b98983172763062e9f93b1831731be54e1f2871f23049fc349fbe5272f1822c5f2ff998a931c23d829f93f4389598d6ef91f23e582464a99fbfca18638c736a34b188831b1c5b98295086578891fc571faa1a4d8281a08af305277cc5e2afb)
(k 9 15 0x2f48b87b2a6635ec6c257314c87e98256b3c8bcbd1b03fb3d5a22e7f2a582539982b5253fd4c4c89ca4a43a9cae462b458b048b9f23dabc7cd4c5ea2f1b31a04225325b99e2655210c50d535b9fa4aa24212ad14197abca1aa6b740b3e2e2dc57d148bc6c1d56e4499f535e850d9ea9ab49baa6b77c9cc2627556880a25fa25c50ca756be489318b529ca9889a1abcf6c705b9832b45d527c8af264fd15eb73057a45c45d5a4c895a6436c5d6ea915a0db175bbe429d4554dfa56d234c498cdd534c83eabd0915f450ab535baf4e62f41fc97608bd5796e4266f2b20af91fa454892b2a0be56e225821f2af15eb729e44b068b170af4256e2f4ad2de464242dc3eabd7b39609f353408b72bc538b72bc970b753b0656a9040c14635790506f3398d4ef96a82f55e7b152509128abf41ec895895e1ec8920af953b558e9322e4ddf21f260d4d4e3e6662dc50d5a6096ef945e2a3e4a98c12dc99ab4af7ca050d0fd50d538b89bab5f2736784c95e3e666a9a0445e2a262af2a6bd67853a6ead7c9cc7c91229cad2bcf6c785860aa45b93f30515548679cd7b110d56086acad152726ab05524c4734dd535ec2c3f4ce4c51e5b88f2dd624c4b16085696f313061618257a628115e569cc5b95a7e9830d6788f1cc578e7374362b1715223d626a843481679fc6799c67c255a54cd519f095b8ad1aaa9a9c588cf569fc868d59596c5391e33cff3360838ab51130447aa488af4a6a2e273353044e656a9add9e8157be526fb))))
(br 99
(br 133
(br 73
(k 8 14 0x404bf2c50aa5273150a9254b11e50a1e455a54294d64acf4da2a49515f54cd65f9622c4b32ad2a858e8952fc3c92a58d7c9cced1a23c952fd7b110b9ab72f598b3548714054a224b32222734b3894945e02a53c8a1294bd1561c57b395fbf435889588655f8a72bc548b33c8a94ad7cea06752952c316297a9e7625ca1be425f3329e5a7ea24256225086d27a7d48ce5561f32d073a2c24509233982b5417f174154a2cd0a2148a90b2d22f1d4a84a9635f12a5f963173e8954157a22e5994e7908a18cfab11274554e952f5120fabf1493c92b5f12f2fe5a254bf8ecec1b6a2a984a93495aa66d9ea3b050e21f4a73c8674aaf672c1)
(br 97
(k 8 11 0x60a6c60a5452a3c4bce6262d54a8854d860a9430a2aad458fd09559952d50955293d3f5420c73d3f566c14b87ca2a60d048a965609faa5479d48a982354c10855295a60cbcd62b442936a515aab3c84562245ab40f31155a144d8754bb052a8908d3f44aaa5aa0e6792a4f912b1556884a2a6112d8a8f925eafcc6126d1391c4ad236627c9e51e27a979f43ea5c416ca4155f9ca3c3ca243786f8d91e9560a9c8d9422555a425153054e1128e8952267ac14b9313e54112e7c9e5090ad544524d192cb50b150631c52e2374952ad45250a10a63448635ab051eb1)
(k 9 15 0xbd18c17a7b3c92a8914e12ac13f54a2fc95569d417e573a8569825799829d057cab48abf40f24aab4ea5ea0a7b3988929cc10b5478a58d9826b11526654c4452bf4eabf23654d5a4e5830531a6c1f2799787ccbe221533d52d2f6a92f7e8fd2731b17e829392725490b3d8da94214ad88891225aaf9a992f162630899e97e5304067a4aa253629c6c4e488c6e622932f0f3397c92f8aab47c94a4b829a147ca629144b566615242afc9512e117113462a5d22a3c898b54ad4a9cc488ad1cc38a028525cf210a6a95a734aa245a88e9cd0a2448925daa2141e6129756ac686ab06a982b125a4b48b4298275978c12144491b3a9e422f01448a92848d116a53a88d53cbc4b9aa42982b1139444752c55a2a4796a8339e582950956a8b14288b60c14de17f33136305224499c5f884a5d634314e202ada14d625d6225c8582c6cc60f26f2d48b2725a837a5512589254045ad6cd71b0809ac4bd3580a250afd06f3ca2a7ea122551218c7942562ad0b14b916424a94a8853f512d5558aea969515e22d4a469110fa68c952222d094a9d48492a4247d48ac4156792c5a25760215a60826d7622b54aa244154a13b7e9e4b144875468793544e4f2c14aa9cf6b3)))
(br 97
(k 9 14 0xad354518b397c246a88d1d53f0c6973e546a9139184d628e320eaa32546b548812247d4db042361246c3c94a45cfa9b60845da27922e9da7e61284308f2a52228bb05fa2349506d9893b4b9f2a30ce8d91a46d02d50f93a8fac154cf425c9329d821a285223092d51a29c24d66850934a94ec1548d11c4a09fe850e64bc241c52e495172ba4ac451eb51f245c4b98e6a25c4992e858cb0412ab3429462547d60aa666b11aa4b436aa54621c26a3f2a6d66b6085a89b60a247e982a7182b19d8a2d0d355744690ea910a2a556304a9438fd10ea99dcf622112589c4a70a7548872c4a760cedf23049b82c7c2349b358ad3050e2b456c648d305462b5113040ab8895d0a1ed829b4a892a227e982a50ce1d582a921c44942a303ab0552954987cab42565e839179284ee935188a344aaa56225e888a8ce51136a344695aa929695888a7a46cbc46a8e76fd0812255a2a52a3f4eac153c544d582548a52d51616a712a5561e4a92d45aa3c52a8c4494d45cf2438ff3eb053645cff2126096a9b1825ac6497bf47f8878baa63701)
(k 8 14 0xa343c5cff47c6aa0a268c14aa4c49632147174690710ea322ec10429bd2ad554ac441526558a91bc82a4cab6a87e9d435a35464148acbcff3da9c060cf553170c615c631ecfd9ebfc7f8609fb3d378ff3dacc4bcd59983567afd59aad4e0e29710a4b98c8b8a7214c14266a45cffa1a3208d7fa9d52a322e10b2d4251a29e321bc18e66872ad52b35882168654889295fb1710a60952ff22e18c7b4646090aa97facc848975a84dad50a10b170a759cbdfa2d44296235c5c588d6ff54aae031b1fe0434ad0d560c7172a225582ff0569c46895686445177eaad461394d4a98d8a99fe7b39cf44d8d555ccc60a2a27aa91524655a46c55fea353888c543198208d2b6a26098e2b1707124a8d8a952ff16a28d5215b4315aa38aaad62fb)))
(br 96
(br 89
(br 106
(k 8 13 0x11b2dd8695105256764941419f96d6e1fc6754a5646256569312e45d095487d9286f2471f0fe1bd53334aac42a4338feb79f9fa2dca93f454843a8c8b5b84ba25117ecac1d5520fa5b224935bc8c9a9525b9fb1b9e83190ea308122c87549fb2f1173793914645aa50f1b99a9c48c429b69a12ac324661a2e632468d90ab79e9174d5fb0114e2543da644f43acb5f29325a4f5f2972688920a5fa6449d393d8a92632727b393fa5433a4c2550a3a9128e83a90af99ea5cc606f268be4a9133945c24c970fa959ea5af93c9350bf4cc249ac05fb0b)
(k 9 14 0x4ecc327a18cfaf9186998ad4f562534ad2f4fd8ac5c49ca9538f915ab1998549e5352133f8f8ad2f62b2307918c498c7275686322a791857a262a4a2e7c9e4959f222b438b9439998e7a4f5fb0b2562bca391912153230fe5b9533d14697ccd4e47442cf41acce51ccd622c45f29c41672414fe4d09ca54ce631578e84a96b1d2b4a5af64a47453926bd9c9e43cbf6175316e6188ea0b3b16f230c32dcfd9ecbc3093d54c5d4e2a484c151d031a1e67230852a442cf4ff175893b4bd231525ed4c7e97b17808b71052c44f52e95318bf7ecd49e9fa1e4955ed24378a9184fe1bd171785c6c8b98645c5490f2330e961fa549be5e45cc32364ba7263065c8d1731c9c4391d0de43be4c34aaa41365691854c763648d1b5e92346cfab728261bf67a1e4fd20a9320a8dadc7ca0ac30954d96e42553238f83fa4cada6ca9196ad0ce3f93d5b9354b95224c6f1ec84a2e9998e4e95588c312b3b2672f256504afcc65e7ec5ca0c8e2b0d25e25dfa254a34bd5212e9b12a96a1aa9588b117a7f0fe2a6933b1253594e1964da8cff231591fcb14dcce2a22a1f3334292f3ed349d92f8d87f918a6d2454d4cf999cb48a92ebd8083a97b672c423a56ac4bf1fb2fa48752c45065b574bdf29707b15a75264bd3c9497ea2e16ff))
(br 97
(k 9 14 0x889fe7f07f9c8d54ba9c588b17fccc4163625ab76ac7c2b52d07f9b9ab3d9c86acb46acf52f0b09bcf61615b0b2dc5be7a6588c548593d809021e45a89b5354a294b57ec044d9969e91d16e4dcf562136b129e168107f09e2dade7a13e1650c9b116478fe4dcf60295a580cafb16cfe99a544d95a1e51623c7f4ac2d0a11ea52b423a56a3c475f6ff3fa542dcfb12a9ba6a3a7e87d9467f0a33fa6cfd56a062b1707f25d2a3f4d51464b89c9fd6e9aa554e1ac8709a4488b9855aa30a31fe7218d2e951364a935464c24bac66611739109a5c8d058f856a24518fd56a0445ebe48d6e958ac3445a5628ea62561a16e51a55aa29419640a8cfead04adf6ad276a890daf87518d17a1a8cfe958a84165a20a8b917b0a3cd59ea940fe9547ab61625aa3126a1091a2a8f3567a1464a95382a3e5aa580823e0aa522aad09ea3c879c9b451a048585b28ea228c9b26691a567f0ff0b9e820536a32b24367a7f8a92b0c7351027fa6c23e5a23e7b0b4ba554e4348a95a2b4ea3e94922a8587199d3ccb42a3c3e8852a2a4c555a8113d1fe1451e8526e7fa1b153f88f3fd0d4ba5562f91239f923a99f24fdaa2561a3565612a8e92f56cdc568fb23aa6a2f4b4abfc5355a29a7f4ac362a26c8b116498f945d367912622f1d196356b32d22e329176acf4fe958589b22c3f4ff1b12a1fc6b4b4faff8089912e4c881569e44c865409334f4ea22e31a049356a8c2029ea6c9ec34b627e95a668aa8d5a1fa756aa1c1d46319448e7e8b946578d8a325c7f7f88711f42e5a750eb3d6a91f4540c6653f8fb3d86a554e26c850ff968ff8e832ec27f86a543f90d4391b3fd0d133869fe671fe46e1a7f4d9f562a9)
(br 101
(k 9 13 0xff1fd010954795f0b0a94d8f94788da6c46d619e9158ea3e2eb115e4b897409fecf1121e495539622f52b11f178583c8a68109b3e52f3c92a58c359f3310131a7e0fa53cf5f229d018b83da9c4f4c6b1031cf43197a8f95c2e8a1622f616638d826c5498e7a1ee2aa722a13653c5d41454c6b18690117b0b1623f8bd808bd85a6c272f92f61618d52a77f84dc5cbd136ff0af1fd36425410ec4d682814bc359f2324e54840c9ca95888f8083aa3d0d8a895294548ad7c9d47cc05fe204ff0ff458ad282fd40c5c7f902f907f4a8a545830ab49540c359ea325e4f45899e2e25c7f858971fd9e45cf922e7ccf48b97a7cb3c54c2cb1a29234153f20af9085a9d2a20485255631720abd10b4a9627f15213d9a93b45d52a74aa8d1e48d171172f0c293952b10fa4a87d58cf425eca28cc2254a32967acf2764ce5e3f62e91c561a93)
(k 9 17 0x8115af92a467af42b53b102cf7c8950a6818b8cf2557b331fe8da0a4b51d4c99e5488114f057c85d1fe951fe4f20a4a9ff2b0ce33e0b535ec8c2c5024788b4cdfe8d88f46c9516244a062e29cb15485290b3d1624e67a7d162ad7c87d204cf0ce4ba248dcf450e8a8d8458cf39a9c157a6312a45c7ea5a9ecad522552d20a45c9cc167a6d1f4a9a2e4e60aad7c92f52c8aa72952a6a29539cc157a12b2b0f229d2abd09cab60af91fa9e8fd50e9e255131707cabcd65897e4a84ac5e3a2bcfa1f30545d5a7e8fd4e479272955ed4d0216282a9c4b96e5792f3f49ccf5532b0bf4f4c63a8af09a36a9e0af96aa4c5b8319f2bf8584e56e54cf47fccd4e14c4a97e636785fc2ccf12a589392a54e2c5538584750a9ca868b6798c18df25e85ea2431a9cb17f90b3fcbd1fe10b3d2b502f908b97c359f334d91723a4562ea90f2bd2168a915a793d12b152b672f92a612abd8588eafccf17e29d2b3d27a8eac5158b88522a4ac746d05b589f458a128e90b33e728aab5f28109c96d6e27aa75494d4f5f2d50c2939522a4b716e54d4d4e14e1164c97aa73086a9325ea9d532f998616785692b4d45e2b0d49bec3fcb753962808439632f48c1ab3d53962b78694b2c44a9fb018b8d5294750eaff1511d55a872dd1f16e3562f3d11e53ac40a7a69b4fd8bc05521f22661b2f0a931bfc7e952978f95b875204931616a8d5b998e2f3d1178693d2b5f254ac47c8ad86831be50d5b88e9334dd3956be44e676a6c35fe26d430ea3f502b70ae8e840a6d4e474f93f90d5898c409273f61a938bc55f6a3))))
(br 90
(br 89
(k 9 14 0xab1414e6462ae2295117868fd445567f8a311aad1567fc452a2ac7e91a37bfd960ad61c5d0d1462229528d96ff3fc54a491b3fe4a49549444526367fbf67a25d962b4cb82840ab47fa92cb2367fc452a3fcab237051224c941568790f75112f1b19e22950793986f8d8797f84452a3c9bc9755b2d130b22e32d862661619717147231fb0b409231330b12a3790ebd2769787f9194b1324ad76167b8d888a0e8da6c8ba222128dcf52d97aa42228d952993392f0b0cb19e2e102672929910a9785bf44c8ae9e45ed462242dfa895591b23630a6428e6685c4420b1b42846c6d46659fdff011fe1170b5588d464aec2e361131709155c2c46e5e9d9fe2ae167b7e91b08fd7e469d9ec40a1a2a6464ec8d2a5190a99dbf636870fd4091bb0bfd4611586c8c46889234df170de10182a2e6f8dc2c4ed01b09052547337bfc1bd118590b3f512216734892eab65a9c5150d3586755822e6346a8c3d9163448298d475315a51c3421546ff2ae562347b0c60c71746a0433a32245faab046a2e86143544fe9513b3fa8e7e1467f1468d95bfc4c92a1033d454519851b0d658ad27afd0c632cf232c4a98c56837d25967939d144c99632c7322d2aff1224c852596794a81cd247e8fa5249a910a4b2d1131a54ce12a990ba175a217692fd45aae16cf)
(br 97
(k 8 14 0x1052a31107f2ae23152221973d989118a86596f311571144c2c88923416964f50b5450a8a884d0c2ae235142ce64f48d109a1aa3114bac44c5114482fa14cb1c438cfc36abb31628cb8093118a44c44469fb018a8c528245c545884f4558aab13162a029923a9ea023f4ad2262aa340933263511cc44c2c39a4701045add12588ad29ab70f2a8c44ff154ac5ca0a7229aad4e49c9fa7f8a90532c8f9c419d1e265162649743a058a11ea311e424e29732c6596e9558c344b91b528929961b55b311ff118a89ec8d150a4bf43fcf536a58089b25e8b25ca69514c63a585314064626f3d88a1c22f314586d3f92e0e62b857559c50ea36288708ba947f65a6c2158a45c874da8c23f0d38a5d62a9)
(br 81
(k 9 14 0xff4440e25bc4557151517f96ea707f9fd96cf11b9796e2031b918b291b011f665b14429f665a76b104b17c639da9dfe46cb72ad23055cf52d58865cc58aff95aa4a0844a1d1f0b73f5033d538cb48e2a3fd230a99788b0be658e2a98ecc47fa4741628810e2459414f502cb678a732c7d996771fe5848d91f84d3646a958c3432d12205234c488a267a32c1f665d36a28108d6588d9191b0aecb1973352aa56232c2a311448cb98a2c14ecb0d221d631b988a6a1cdaa96282c49b2dca99e8848a5226a33d46854a95fb1b102548da7e8a714eff46b2e0218b412c458a4a234b188bec0b1a8d0d232b823cd653a3486ac4c610ac5224b155b2e2a2829524e46871236a2057a1bfd0d4588c954a89519f9c4a198c8ca024aea28d101469434ce82fd40b2d9f1715249ca9589272dd9e50c9ea3b1115e96ce51221cb0a721b45d479e488a72896293b2461fe76214a8a260ab70f6202b73f51258838a3c8b23a8962aac224a54b51da88892948d3f602224a92158a112b711aa953c5e3622ab729286cec5888b2258aab15627655cf56221c4e512ab62c442a289629118ac5df6d1)
(br 101
(k 8 12 0x2dc18b2b55cbccf25e67c14868c595bfc97889454a2cc6570b07f588449cc55c5616678ff42cc521639ac5523fc7f20b0112e254ff0b12ecf5e95b15626cab4ac541369539c2c45a0ac522a578ab23c85a24219531539ac4578489755452aab3989925516cf8bd0c5492f5ea3a0e653af50d678ab2c41cd5667a544d8895599ebd8589b22c254ceab0b113646a24de1231509a7e8f289558b110b2c5024aa9c4090b5452aab679ce2f3322a0c67f8599e2153121667ce5fe40457cf453956b119e4cd628aa562e16e8b8c6a70c67f11b31ac5521fd0b0f65593d31a9ccf0fe98a02ff2171b5e8b0cf51507f4a91a4bb3c1ac469e66229679a0b1462a2a21263939612134d54ac61b23)
(k 9 14 0x4c88f46e7a6b132792c5052463987fc451b31a5446cc6254a939854c6e6223c7e9ce2a0fd31a3d1b52c5c1f4529c54e4485453944a3c54e72a895180c6e0a18c7313944a64b74aaf45b83c8d644563150773148c91d4d1e2c5511e444a2dfe10a6327a5897a82a2e7307b3197a8bcc422d1ea513920b5d31c8e36d10b7858b762888cf4262bd859cc97a167fccd4e44439cbc45d0d7ea9c2735331add9e0bd3d96ea73141ce2e1fdff1522217b1129488c55ff331172f4d18a87fa54d12f439c5e630b4dbec9e901314b188858c45f62622632f8a825682a2cbd9f1711198854c462b2b22219e44cf5fad18589ea9cc52c48da1610b1bada24538d682a9485b3c888fd2de1640434617398d8a73169a31501838fd344fb679cea62f48ea22d145ca9a2f0115388c7c5e9a22f4455fad13c8569314ad0a734ac2c8b885a3c9768b14216734a8894562e25c8f41da2b112e12a15a95859ce2e2547ea2c4a9cc4abeda2cfa18868b133da31d097a9d7a314cf2c5a311101448fd5392f6289758c6c2551e15b2f27a52c6c2062a67bf62e23c895e88912245b3c4f458c45259888b2be2a8f68c2e661628aa167307358aa42dd4e2dd9e6293d506022a51b11515e8dcf4c654a3d63170ad27ab75384c92ab76781ccf254cc44b8f341628a90e30758c34446160f2af3896e23c448ceb753af44b915405362561619e589c4a93160e0a935c0454ac4a70f24bb14162772be4a8dc2d1e29ccf122af122735bb4646ab)))))
(br 87
(br 126
(k 8 12 0x1a2ab33c689461a254b16a628d6e67c4410934556c5167018d84cca355926c517a215a2cf7dcbc3567a8a851b144496621547018d8544bf4f5261568551b1449846cf4e6cf0e6504bf4990d204d151c55f62cd33224c529c4091acf052b56666b0d6628912354e558459034367a8d97171965599e39926404a919e818b9112a68122f1b3556633c2659e732366aacda24548aa0424d4aa90c6454cf39b4445d2b54d022ee214de99123178d899222a96aaccd619e6aa2c689158baac5e91145e2a1454d956812f59e732565e8898ba4c2a4d62e85d1ac1e692cf3993d526360a99e9ac88a02936aace5e22aab068c55566309ccdd535ea4c3a8a1345016aacd7f0b)
(k 9 14 0x29c51a5e49539a98a34be1acf20a628a35b93328cb39785ec04314daa32ce2f1b0b72ae7a2a4d15898a0a9314ea5ea4cb7038a4ca32158aab7c8d11562b479498e6f967bec1f2b112f54b15565b8598da2cd530106f18d22549337cb147cac62e15686cacb30559032f8b87928c55a45f2205633367b2c599965581c61a68952ab32d6206aaa562ab8f85490a2c48511e4bcb149aa4e2ab1f254b2d8a10d97839cbe4a9b10d51a34264b186b2c2c61a68aad9e156a92ccd129b1b1a226a8d59b5603231964589332cda32d9e32c7311a56a4c65879499b41e4b195a5c65926558c62c65723549231cc55853a648f499e49199e4de630515649afd7a10a6a98c459367333c5e96254875488969f4bd4dc8da224c5f91ec54bc3989ccdd26b716224d2354d1e1629e9f45faf5571106d2fc7d4898a1e4bf15b0549b544887d215621533d2c666cb7c882ab465a5e8297e2b4cb0993e91a5e95a733cd145fa0a09129da3050c7179e87b264fa4695a1e4635ec6c45c993c88d2657e2629982b55670b))
(br 81
(k 9 14 0xfb046d349ecfd4e62a028ab0c7d9dc14a916299e8a9fe8b097538912858a8aa0229d153163a4f4c5455fe23e9ea9d0110e7f9564f586c50c58da5c8088b0cb9ec6c659f661cfd8aa511630e7f1588aa46a83dc046a8f6a797853b541ab3b53a031b5b88da56a77f899bfd9eb30c353a02428b730c4b9424c852edf4946d12ab62887236b722ac32ac112b780a145b899618972368955b16220c39f817d12abadb1446d6e2ce7607b9dcfd86a712f8dc05aa67b44618ab4494a21c2b31b469aa63598c322255a2411131c6d1a15242c45aab32967a1aa86bec42952c3152cb0932b6b72ad1668a2488aa21865f186cb458a693f46c45b2e7b1154a958a0d5529133b0d5598b324aa9528b3068a156e215573d44c6c2ac54b0d4a35566cb8088889b95686a2cd115a81a0bec0af415688f3fc4595d4a46880aa52655b2c528a588a02508ab40552409a2c38a8852349122cd104266741568ad46a059f17)
(k 9 15 0xc3222b347c528a4a3711132558eb0959c2c9f8d144517151363ed260ce4592f3324c735599629c9b0ce84a4c9712e8b61b14204ab46d86658558e6b385c0424d6e14a9b24e161a246e22c522b0b4055609388a03170935292f0b658b72ac97853c6c80b2d1b1714eff14ed51567f9aa4047f95749458ab293112a6b8acb018d917264adaae130b5990b314a75850928429d669fa2ad118a316926588d53c4485852a2d1b8bc05873d21642e1209762aac2acd585acc292b38588b25e976288d53b0da2055d25670b45429265ace16134cb498c353cf62230c2cd3d2359606732e9b3d4bd8717055b2c429cd670b809e43991734488ccc7362926156c523b157d91509ecee362231b6aa9c97c056644499a7a46d66a720e8ba3a88b1488c548da2f0161a1c54d176288bc0566039cbd56c57d844539389150ab88cce92c51178dc058612e52a6c319164450152aac8a92ec30ea7f87555ace16bf)))))))
(br 126
(br 133
(br 102
(k 9 16 0x21aaf15e22e86abd824dd0d31e2a21aa767a2c08b2066a4e51186a0e4e43460a0f1710625e3e5f93ebd8d87554d4111233d0219e819a8c11c48112fa0a261a831254a66a4a61a4452995886cbd2b044b04cfa09f717b1886a2f378d9cd5e283172830d0bd3f95e86a5280c1c18e8226552405418b9374f844abc1fc83132489ce6e9f5eb044a4818b8c12b61a1cc40912c1137579c57acf9991522aaf2030763a6c6393e4b84588b26c7148c541f4e699a5cea1c49128497538812442829957838ccd1717132272814464e2b422eae2bc8ba0a66670d67aac4f97e2b4fe0bd9ba7cbf0a12b53e4062e7f6088ba1a4ad0d45c548693e21ad520516c193894a4e99af49f09f99cac45982a58c199c352e2f49f4ac38a670d17a45d0280a24444e21c61a8bc542a48135656224815e9372062e4f499d061ac1578a129c5050157a2429cce1fcab2a4bf282af38c558e9312745cbe49d1b4189398e57a36a1538a14e414f1750cd61225e29e2f3d808a749422260c352e40494cf45394240ce55f271512a2a1928a15388ba4b4524f3d80b1c88a02a890d20d016092914f114055f33af92f16f95a2e29d0197b1c19e8b5598e18e2996e3390c2ad9e8b40c9c21aa760cce8223e8b54449e6a204ab8b9256391786d048683fadc46d22678b9351164bc350645d359289aa1a912854f29094d3e6a56c50a9e2f0924a0a955c95296382e9aa33cce8b1fc42912284bac70de9799e738bc0696b3)
(br 95
(k 8 13 0x45553107a9aacc30eab3037c1c88a02a54d88bc6d15618869bc86adc86ccc2456e948918bc6d667f10620cc38d89ba92c51d501146660b7469fc346922ae027559a2c99966435869703ea6d52284a92b5160fb0d46cd559b042f41d55242c1c429171555860d8c8b98283ccc8394145d15b188f214429171515242c1e66ab318549d43462a3154aab41860c340e3158b92725d3245516bd1539c90a8ab45262933318268a670d1424c880a65261a3493a94940666d50fe445014b4eb1b59abc07152af53655883a6c8b3a8428ea9b22c26c92a53633ad0cc621447c34541afc9cc6294a0a365214268a362e7f11b2934b4d9253451a293254b8a4ab516755984555e345668d202388949c5018b83c9c42f4f2613064aa50da6a8972126d388751f46d60a8526c7)
(br 60
(br 165
(k 8 12 0x45455986a533c67a0445c342828955af45399e2050d3f86f2a6a4b3c40a1a7fa0929116ab46e02b30b345d361fe679cc628514499e8b55b4412645ca4e24352e8386529d6629d070fe4a51b978a78bace0241c265561bc7f6aacda2a90a52b467926a7458ad22e8b869525e8810febd17a8bc34265ab0159b0420268a255626c83aace6182a7182a9141404de3fa9526071a8a824a51780a948b89ec5e0214e47c5e92c161951304a48be53d0446b4444c04272688eebe1bc938b9fca8982689254b52945e031f10d5268245c75608549bca768827ca51780cbd66c7)
(k 9 15 0xb3434d11fe598ff8a88167a2c86a0268c9c4f90286966454ab22e55acda31b16a40867a9445a9e1a46c8da4f174348d89786a953e22a7f46d2721a6aa5d66c118268a02304afc5622304d140480ca64e445010ab59b4636a9093a4c83a494144501306ba4088ac44c1548a90c14990681101304e6202ab2a49f22a8141c6c80820d9e81a0cce2e24f292668b9f68112e8ad0445b0499a3646eb622c636099f11868359024bc7d2b2823552e57d4140c9c8b90245daa4461b3325220e2f1b598932ac46e2e55c5449ce649d06cf07b86837a66360ea996aacda2af15e2a52e2045ad042ad6b0183853c442bd5649d2661c054a0e6af11f4da4e4ba9423d86b5186a96091747c4b9568dbfc4991a304854bd7d66c717a2ad0d598c327ca88ceb38d853acc13e1acf08329e831546c5999f27458a4acc458ab8da2f011664e455acd16d15488ba6c37acd1b08ad061a8d94193a2d8208ba0c344c95a3a9aab3282bd07109b20cb33ad262280aa52e3041d4cf868c133e2e9b0812f682888812a602ab0ab33da22ac45b3c758688aaacaea4e8a9013450acf8ba0c455a214e38a2e1a504ab9590728315294a0b062e9328221602355a245c94a1b4103a9ce02869418bcb4de45cbd21acf4186aa64a4ca4bd2830d4b9010e7492561ce9329041cce224e5a30d0ea264d149b56beb35788398241d56730a9839414054a40582930d14060e444a4d045492f01529412835f60b0c8088d5389329cde1bebe113414a4499442782e93485379d52e44424d52d11530155acd8f2f))
(br 53
(k 9 15 0x13ebd3441be92b32ac68a822ce230d22280aa41f74988b04459155498214980aa4c10ce1bcab54c45671b0ab27c44556bd22260c36662ac0df1b88a02a91265eb0566971561f667a6c4090a33d3245cbd44aace627d1711722c9fb1b3c4fa2efb41886a2caf8d1505572b45d333ed264a50d354949aa86ccd1b21a3545e9331baa90d35533afc4486b3d66af0a73451a5589695e84aa43391657a94c11114054a60d8d261525694f150e218682888612a602a530586345415252529ca4a824d517a5c04aaa02152752248da1693110d1a4a4a3545d53a3566c716641c37acc33a12971668aa2e662949732c45d3354cce4baac80aaa3469e49468a9e3e7face364348388b4566e4461b3313e459018b9a20ce202ab4bcbd1f59c6d6a2cc29d1619661916af9fd521166f1fd6621aa54fccc548a54f9671b6090d4ac22339869a241d52418cf39d4c39aa6526526a88b222689d61a4363e4a55f95accad9828aaa64bc3465ea9cb5671b0c149a6a1154098288cad52264892a45a9528104f2a54a3ee0e8aa444ad15a0b061a46d1533da36309186911405520cb868a96ad7d6621a972be4aceaa96090122f41838889a275283178accd5e15e60a6c42aac3049f4d885225567315e4450134552294549d582931522a60e0ce4598501528318eaa50faa960b0c8f9fe11aa74048d9bc304ea9712d54aae5e2a260a3e57deebea5acd8f3d)
(k 8 14 0x9b2acc32cc59c6c1cc834ccc38a880c5c4cd56d1678ab1bd2746c94a1a8dd2d668b21a52c8b4b51b59a5c27c41949504e6bd4d98614e7311b8b94186a0cc3458264ea73282a5a2c3e97a2f4d544888d24ea9759b04869a212260c347da6ebd34536283171230d112bd22ad155915304cf1418a98267c5c60c3440af4e641d15156cf19e41d1550922608cf8484f97a4095715a0c5c99a721268233e224888933d830d10a83855d05398a89cc34ab67b45064e4afc45414a450916890919484bd7e224a50da09d44a52257e2268b3d66af089558b530450aaca73983069280a944b94a25c8160a9d8614140516a52848d25c0df1780a242851622d023051246a9d66c7)))))
(br 125
(br 103
(k 7 12 0xcd2d48893d8b9534365e297194551d434d110d97c46660296bb2f2fe670d086d748197c5d8214e5a97b3314f1766a2c27f0d94a2e21a68ce4852120e240ca62e888949c55386aae730889cd7a445a20838893c1e6227386cce5e25ebd08d54ce60cabd4348149c5d9aaf)
(k 9 13 0x7f22c8b87349ca99787312f9faa4d62f57eaf22283a6a1cd4b49c569873f86836ab445a947306d5694b4b15a2b54b278b888911285873f54a8c868c74fc186a99fcbc152a3978c72a5871b888a5186c10a330e365ccc39fc462e09f86b051d28e2ae5e304cd5e897b05523053f119988b1cc4fccc61aa424e5eaf0891ed064fc9f94a7961b1c638579512d69a818b8409532f0614088d354db170c7434da0e31128552c39fa8e52a72562fca330d8e0ab51ad5a246c8db04af1122ca8c5799a51853a7c93236c39faa42bc55ccd1b66af426e9f2ad6a5793746c9b956b551b442fccda189fced4661b1e2218c9f2ac31d0e6686326cff432969ea0c60927669411ac5064ebf3355e93094aa4fe23c8763b0c2256a4dc4f98e1fd03251560be5729d8f27a0827c7f29e3663cae2231c8121a40ab45094b2d5031d16e2d4a71fcc62fcaf49a34568c7358fe49a7c10cc2508a740b0e52a38bc549791d445173f85fc5d2f22e97832e7e979ae22a54592913e1873f4397f110872fe222ac872fc3fb0c21cfe9f94c5c10e45c454b2f8d8d109f9988aa7e37110c33f84fc5517171a23988945cbd6a2dcab2fc68c744997f170e64fc8bd6ca727e2a54a6b4189fa0c22ce26b2ae661a286ccc94a1a88cfd272f5788d9aa97a7e4fd2fa487122456912529666f1123a2946a832a4e5e4bc388db2961cfe22a924e9f89fa12919793346c57a372f0525aaa99d89dce4a997cfe230d21a8d93f4cd1b0d59fcbe221374496193aacd525f1b8eb44a0a220adaa54a9fc467a46cd523615e4fa15566aa2507a888b2946d0ab24d163693f2706193e712454a4fe0ea9948ab01fd3f378dc454109145952152712453f298ac5d46c5))
(k 9 14 0x1154a424e53250ab8a98a0bf52cfea33162e948639534ed664ed471d06aabe662349f19abd5984693e10a9f8accc92d2d471780c6c4a58a8096a60899a4c4cd2b2531b54b152e2a50d345011528691b68b142fe668d94128442b4423cab99a3671628bf2ad1b80c5d46272a0a772f25f150a52a4f251ca50163b0c20267acca9a5a7a15e54cf652035cf602a92a64052d156315034199abe2e2cc5a9870d13e5591b6199f1d13e4985f2bc504ab99a7d8a15e205292ac42d053f3352e022044f83ac252940ccd9f1751b2c1bc888df3d47c47d9a16c88c7d47330ab1ed9a28e521ec50902a39eb1d4e296970754a65e10a6b1e67ac7151306964467a1534b94a8c524a751b14549823069652d4625288aa486911a4a8d8a1e4c10c18b895a5cc154a8d4f33618549fca7182cf2761869f2765a986a9628a94ed4e45c869673b67894c346294e67c5e96a3658c352d3d12e4194914283598a4d2e2ea318e20d666884ce92b31462cd6ac70a4a8e53173462a891115e9a2639960eac7094d2d524a58e79618548a49bd2e445154a58f2f04b952d563cf5662f4c711f089284f7298cacd9a07394a3252e2a609192532b4baa43a8f64fd492a51a4ed492c33f4192eb329a88a7a29a9dc662a19aa592e8d2b446902a994b1d46a713e68949444d10f2cb17ec3548a4c4429d2250a3210653cfe22a951b1636ff)))
(br 132
(br 133
(br 99
(k 9 14 0x3342fd22bd0bf2f52659a342f54e588b1558bd2c5262fd669516a4457a4cd362728d2f44a97a6d11a2fd7b1505fcdd7a235052f64af94989722a4ba3413539a5d1ab122a4bad5868f0ea49cf68a9151d5f249c730eacd0fe3aa66970ea3592a1d59b150733aa0a23e97a867566be53625e66be49719a4bca497c5466a5e7501c4ef431e52eb155850ebe732a43a92f539b408b369d65e58c5458be58625c3aa0a979435f89758d6c25e0b250819492d504ea4a5629559ab42c522548bf4695a15d4aaac4692aa712aa911e1cc3ab0d2aad36856a2c9b14e2c4f69366858a4c23d2a25552c316266aba26258d763e1d4b197aad2e24ca70bf368faab15e8d156498135024b4ea9b66aa40f69b30c7120a66a9ea24bc4d916cd3aab5f20754bb340eacd4bac44d8752c52ead25a15130a9d9a4a5175fa34368b196a5566d5049986950fa61ac65a15a24cfab10fabf3189e9269509549afc15a8f61926b18b92f054a4c97acc9a24c36b0cad47a5425c8f61ac4ea28e58a54579861cd667508f126619664d4acf4938956189559939499b40c29ba98b11d56661ab60a23c3ea5e8292a9b26e8f93d978812860a23c9f4aa4d7ac1)
(br 87
(br 89
(k 8 11 0x1050bd4c899658659d55a7927a8283eb04ad5f8ad3c90503cd2e4aad20a52d3355d9ac122e82b2ea6810a5c9495cbd3220a7d65840d5c4be8a336ae5f135a5c944c92ecb56ca414e57a5a0a668856892f10a284da21523052fc269063054ecd9a8264d74b296cd2fc29ccb9ec162f1b1294b62e15a469243a932469266d9781fd02ad828992b48d5f826a4c4b926ad117408933686d1fceaa90f93aa528ba359ad5)
(k 9 17 0xb13344695a2fcda1b59b310cd4c9262c4bf334c6c10ab3695a968ab4b5622ad7e18cabaad9b2307d2b59e558cf3067a1b4c52467d236abab60a0cb679f5622532326ecf24c2c50aab66a7c1032319e60ccc8aa46609cd3630482ab5262c4cd265560fa56ccc214919f562636587324c24cab479325b99660cf46a9265592d1f596b10732aeae12ead354c199b35532b28699ad21b662678ad266466086d3067a2468118498a46913060a20c631169324b235f891adc94a64c16688f08f306666b4bc48a6224d83051294c96e60b365633c88a36678a92669360cf41fcb59292548836ab6626789b13648a0c40a4d830509199e9b4c84dc8ccf5b8991f4499334da0582cda9af4658838d91b35450906751aac524c82b2cda2b45592656cbc398b71c436a15071b1434cd0a56b2e2a2a620666cb6795350c3e97a5153d398c71b17e5892f46d9b3310215a9ea060a20562cb13e2c44ce6ecd39a4d831717a3e87d2f6364f44567b1b4285d1b448af422f3313d5aaacba368792457b1506daea5a4957b23478851065d2f4415066d163152a6cf17a558bd4b492d760a4b563235b836cb414b499b6ba126852465b236ab442f4cd0ea6d4e556609966a88f2aca29cc2464f390cd1230593b5526083479fc41926912c46ab340918fa0daa0f65e9fc589269192d2c39866c44d50913a963255599757a99534dcab156d51050fa56a04d56592b1dd053343e97ac5088d14fa66ac557572a624daa4943699a1d522d555d2e4606b9bcf4cd25e1273766ab42c4cd9b818d173ecf4cd40b04588d666aac31a2e0a935cf52f5e89bcf43e97b2555a3c4965e66b5420c8f1527d11735a167a4b49e8e27d58b2e66f9))
(k 9 15 0x598cf4592f33166454b33992e62825e0acb196b33f865c159e58c9c22c4f9ccb325d4e6285bc8d1525cb33f9631b030d1e659fe2a5986591e9512547ac52e678ab1566598c1fd2a828cb589cc55ace4f2b0ab33d1e19e8f24667ade4e0f6bd17aab10ab38db449381631533ce65448b59c9e5e068a167a5e95b1513d2b4feb38dc5c59937204d523df23544a97e9933c4f5322c49e9aa3fa56be67cac18c7508f4a9fc96a7ab1af84fac59ef908f4a97e27b433fc5c27c47cbcd61fc65a3d2abd9984e4fe4d1d41fcea9524ab11264151613eb1398ad1b66a2669b06d82a4df224c955ecdc8283fa4d2a9a89aa5a9eac5057c8934157a4e5252673d26296a7b17b08ad2f4cb1314e498d957b0516a4a8fa56ac6a68f049a554e549620808ea952feba6d4b566d5938b307f4c9664fcf4308ea17eb327e7a6d0b1318eaad08f29c7f368a711e53a2c7f5689b25ea723c9f08f53a2c2cc9a3e8b33185ab0d1e7f9ec5c29e5e1064a9cc8b4f91e25447c14febd8db04559aa0b1abaacd57c82b566ab06d59b54418814a4569295ba22ab0bf59b54da2cc59b3d6a8b05ba4c5bacd022cd11948932724a66ab36a9fe4e1f2ab024d7a7f9192e26a8baac39af59e991f2678f92cc22eab9fd36cf40845d02cf1354ba4c8aa2c2052ab39488a9667ca2c4441c59f2b7c92f27c4fb3e6a9755ab43f87ca2e33c9f5ea6c93256971173799e24d3e7317e204654f8a7678bf33ed68b9bb0495a2e2b497a9c45cdeab7c89aa2e6f2fc8b9fd66d5999332ac999569f266116b755af460955455571726a1d48ba6aa73693545e665aace36cd)))
(br 125
(br 103
(k 7 12 0x444cb25e99a2c7c9192325fccd16c10ad7c8a72d4479f33345b343e52f25e94cac06d334e30d97cfd2601fe7b3f7cc952b0bd52c6692639cfe4a8ccbc56a5e658b5a5ca6a61a265ac468c4441cc132d6266be45e8ab495f26882b5362b58b2986cbe6613648ac48d13646a0446936bd16e2dcab48936d121a215a2345622f59b332ca588bd66a5e305064bc5eb352665cfe46af)
(br 98
(k 7 11 0x6d02b4e651a7c56b0e7e2b646a91630d07b4f95648d6e4bc4f8be86c8d46d117a5896e41d561ed0797851836ab6a69f8292f0499d65f0d25628e4e28c42b2e66ab7c882ab55d12655aa482956f915baeb444995255a530d16e56af646af)
(k 9 14 0x10d18468a1a732a54b06aa44a39c86d3450d2f4c22f479244999223d5145515a23d1a2b4e26d398489470713d889aa6d54cfc355a286c9c28e562d5a26396e2a4c76183368f2b15e66cfd2649c93a66cd28caf10d5198621a9517ead334c7a39fdf229e5364e43486b367ea30ad2f446a8c86b367eaf15a4699a13f94a8ccd958af15e5bb35f21231b0ee4f96b4d1414a8bf2569ac1869fe47151865189accc9ac6c54cab30e6ec719a51d8226663d1e2b2b063cf53e27ac761cfe224fcc11829f2a66695e2dd2760af45589493d9fa5586c782861b1caf1471514657cac3368f330635195631ccda3c9df221a7f24e9f19646ccbaca0b3f0a6a1a7f8aa0ac1060c348abe486aa6be1f286c54a99fa8c4d460c34f9478a39f886a3c4a97a54a1a8dcfe2acd1157c9521ed7aaf9182a4e6b50bd3dabc4fd52a312a8695324d7a28cbd4356e24cc328d52c118293847a4d5e49ca9152cd51be42f55e1533f2470d368a9af42548b3352622d3f0d6083a97a930bd54a4ec10c19eb35f33317a28d275a93154ca65ea715248c91938931f2a6a7e66156a93e59a093c167a952a438a9a60c344f90755b456a246952a4d105bd34e30d1059586324e0fb275bd361a48c5350d4fccdf2c115224cb77cb34fe27e46aa491a529e91ad108da6c34549157c9234be1ac125e91840c8e1a48c9f8ab93a672f7cb35462d4244854ce6a7d156156cd91aa4a68ab998b741e530d07d8885bd34999f48591b4451a66918b74cea625e7586838b341c6667d55be55e444c12ba54b54a312b574cd49cf68a895a671183856ccd277caac4a8b51c44a947569fd1e1fc83dbca946b0d8eb1)))
(k 9 15 0x930fe1fd9a5198eb133c638c7498949fcc758a541d4cd2561a6aa521334ac34d54a494a66cd5882572951b344a64aaf678335372908d5783fa6d9ad5808b121acf162266b166a5c5882fc358a143292670113319f5749d024f952b166a8c28cea9485ac3497b449f2524fb359e4d46ac5e024b50d3348b9f286a6c4cd0a55d3366cd4689f216a7186c9c3e99a29a7d11ecd99aa5621b47d1e4850f95890a1b5335490d5a9c44b5a25ec058aaf55c8c21a334a9a9ac4c5558bf334951223f99a6392ab14046693113354cf4d62bd8a13d33ad454922c719a2167aaf58aac204a14695b62857c544f952b52144295266aad4b588a94542e8da27cb1668a946cc52980a8e2e4a44cd46d1434668cd99cd46695d146cd989a22bc5a9827f152ab5ec04434bd579352a4d126b0d51b16471b0b19988f12b0d518b148e3608f4fe2e86a8d1b146868974a91b54ac428c973891b8b89746d522c47186b156a2546b0971cca34cd1a26c6acad52930959cc97388955488bcad1b46ac58ec307f28d621f2a367845d46b116248d46cf8683fac480c8e3645d2f08b9cd2a2ad522a546b114625eab54b14436467f08151b3d6a02dd3227d526b8bc0425255a7e662672f918ab27d46c51222672316e4dc5d0213662c3442aadf21573316e2a67d559294ce46915495310a8da4f2318a15691aa4fa355171f2ab42ccd3eb1136518979629b998a326a93c8c55ccd3e4a566266ab7c82b4814dccc2c64f2386b3d5ecb)))
(br 102
(br 141
(br 133
(k 9 16 0x4cc9941cc1157244c72315e39a7c4ca4a4c4c148d4e3066619c39a7cbf2665aabea6bd162ab88348889223572453247caf10691a3e18d5f452454e4c491c456a1bcaf2fc4ca7e670d22a83899c1cc18093314eaf2fc1cd3e5797f554de63170c622a83a7d2f2fe66c70958b9336388889198a669904a9068b2645fa46621164c923311332388c3445af44dd0199b1c4a89b264951335fa466241e03173a84b897245aaa926a4293356a7c2153e4892e27c971ae66c7588ad26523131458994fc3422e631713e5baf499b1d4eab0918b84ba44c745cb526848a2c609ab332d50606fb8ad51703f1bd6a8bcc445c4b4de4fd4d5a6aca43784cea6ad35652889d52a19c9731e4a4ccb50ff5586f1575d6a8f6c745e0222caf31c57c8c45931444da1fe7348adc4d52e57845d1aafa288922c972be6625457a2e8d3683da541bd428886f98a343d8de8963b541bd2a4493545d224586f4b88ba848957b054eb3)
(k 9 13 0x1315993151c5451ca407199aae2e12e4896a9f03ea44c6c7246244836aaa45b98e4955213e54c8e2ea322e27c6f9986accd0692ace52b105196ab3828b3918548b70c7a9aa4d62a562ab1522253e27cb75449e11b511024aadc4791aa93288d52e2aa38bc044593e95a2e2a519638a9358c717ab75388cb1ca958852d6ea710129cb1468809aca75bc5c5894e2c68629e32c706b8b8c14596a45cb527e465295aa0d6230495a5c94d2c80894cfd2e60a2b191199fc8d4ea951880a2480a92b108ba8cd55388528e02202952534996d44949aa609622d4c1808b129e46a9041a472924aa35888d0b68b06b22516a380889252910374fe8a47d228b2e653d3f4190191a8d4eb70a928f4928e234a394c9562152234d7252d602284609aa89182910b7419568b080a35aa970a12a489235aac72ba195524fd0631cda1632916289a4a8d4f1959bfc5e98e26c2bcb746a8e2e2dca37f854e464fd231cc6a89f9b51aa38bcc45e8ff639234d8a34c4c148d52304919472f3fd6e4bd3f9ac44444ab978bd09e9f91ea9919ff3324608f2bd468d8b8bd45c99b1dff15538b700b6714795f1551c5c45d36122d555847aad5e0ab47a7f2310e20d572f14e0ca46c551f173fd46a90af0634488727e638aa8e2e7fb1d62fb))
(br 125
(k 9 14 0x2ad2f99be44c646122d525f331611be7ac17cc3505246182f929a1d5ab3151c5c040b0546d58b891a2e22ec15195f31868930c147adc86a2e99abc2bd561833d86a8df21471763ac44ac4488b60c34c79c92b45d0d2665590649abc1ed2f3c92514e5fb54c68b20ec798822d5733116631562bd825ba0c2be725b90d6087f6aa4df30b0304b7435271713620d4e24d5a23d6ef90b13fc5a8f958b3d1e1533f2830d1370719bb3d36f9568a90638599f0d09315acf4d94ef960cccfe157412b4c123d0b081a695a24c6323d82f915a24e224459e23c56d0e2e7fcfc858ab3fdf217f0b33cff608cf1f254bfd1f33459334fd2b0e618288af5264e50786c2c9f95612695a3cab5e94186c8c95a4e23e663044991f112ae46f912550ce691867a17434588f5594d2b4a2b05252871149c5d5e16e55cac4fd525061b2311a5894141d3986bfc4de4a4dd0d588469633f888a4a1a8b1565b87560a542be8627eb12bc18cfe49b064a81a0c5c23e4e9f90e2bc3f94e2c52626ead43cfe4615f375b9371829bd0d118b8b15583f9621fd823067f230b1a1911548a960ccdfef9518b14cc0ff433dc447f89b85c1c2c62e4ddf215e9b0c68b85885a2cab99ab42adf208715e7e57ac4a78b93f08d2a67f337fa8d8f15)
(br 133
(br 147
(br 89
(k 8 14 0x125116b71f20c6899ca4ac120e0f6839e64a41c13662a0c955e4e4678f32545d4c888a74d5171359ca2d6e45d5b2904a6728b5b82d49ca2e62955687b25c5a99caf22e22244952af690b1a288b2667d254a79ed85112664cd3d3f94e41513390829e516244652be4f8de952254f3160c3497a0e24ab1568368eaad1391b49194add16ab24a2ae6f9992f1bd4e0df33101378755f9b51622f01266931421bc7b1b51aa757845a67291334a8952628953c34998a74ccc6f945cfed5080d2e4a22e2222cafabc318df074285f0f637a543d8c658c955a40449486226961fd2f2fe6751037a5c7f53cb49787b5fa2c3d89b3a926234a153abdaac7)
(k 9 14 0x63afc60a0e0af5ba0e60a066a0b745a05f211258b0458c8b60a9c306c645a649893188ad61a8315e2a4bd15e631829f5390d1fd322230d5ac8c0af67a66223e4cf569aa5ac4355e63609171aaf931c3e6c2889114e5830d978990818a8a74ddf267ab491837ab5f2d50cf458fec1298869aa608cf27cf25553515b53949fc7ca526a8aa9c61aaf31e0f330f614e45c44a794ed57c99e838752c4b50ea2dd9e8b418d54c445c5425c8b568299bca76abe44c95a22e5ecf0ea17f516386320d5f07998b133ca70c64f8754c96aaf91aac2f6622530d48c29e1a4595f319788bcc44c62e869f32f246959318687f4cdf339568bd26b2917a19df2ab036abd322ad372b52e7c88b2bcf613e791fc672be470d8890d1234ca2f292a68695622331456528b0daa28368fa45ce6aa0db5345e52af5b899c9454e2f313e454c44cad323e9374592b2f667392668b91619c911166d9882ca992f4f229cdb31163458886d1f4a717b3d13745a25339cc358215f2b14e58a22306721fcaf2d68b29d3398c345595e2dcab2bd1618c8b2bd4e99be5aa3e453962579ec29c891eeb64cd250f63695ea79893315ea77cb558e93))
(k 8 13 0x8b2cd07304838b360c344c61a558952a49b9fef90e253c3421a8bb3d36255667f22e988f90e297c368288a2d5a4dc813fd2b27a67c348697a4353e2f49bb3e5641e2e4ad17435263fd0d599fc45ccf9b9fe4bc2059f5786a2d83330cf569824ce6e2dc20536ad9495613649adca0899acc9320652ad2829bb062e2dc3a902c112699cdcab7c8b71024cce259926ad045d413ccbe8a0e34141e664e43196741abb061aaf0b3ab88b8af99a6cb38389b22c409561d4ab45cccada4a4aacd5ac7))
(k 6 12 0xb72a62e4b56aa32bc13eb55881f55f0d67c9c4959e4cc2ae67010af998ab5ab3e4616a4cd9f2914627c8d5798f178a93327e0a92a98333046984b52c92529d633f9d916a331dfeb3))))
(br 99
(br 141
(br 133
(k 9 13 0x9f1255e8eabf1fe454c125e5e22ea52f454885444d18a9d49f5fccc5392e9b91f25d37358c18298c1a2ff4f512244a9215155f85492542a7c97588d1224a710a6b4142b454e4a854fac4c625ab115296afc25d394892f54b545aa2aad1013596214958bfd2f20e52afca68599aac8282d50b3d7f88b0c15754e689ee5e3541fc8b3ab04688af5a9ee9614f05292ff4b93d41442842a25622733b4a52aff2aaae9a2182a710a60d26760ad5a9534994a2e12ec12160b2f378b5152d512a16a4da4a02851314452aad057929a25a8d553c7c8aaba1f52522258d750a56bfd560fa952449b0d122b1710a2b62b25468c1215154a842a55166f15a22cb12026b42aac1e44a94a8512ac10fa919288d245a27b5facc5a8750daa78a88b1bd8213ea923c8509b294a929e6ec11124b9175766e1d460a9e5b2f055a2501aea2e25a4488d53cbc55bfe934b3c89f0ea949bc978ea94a5c42aac538ea1d4de4549ea6c4b3fcdc2a5aa429821bc54b548f4692915260a9c2b552369827525d2d2a2b49ca14b50a59ba3e3a87f1399ba5e8f53b060a10aab22a609667f096cbc22692ff4292f3fd829712e2250a2baa525d6a10b3752c97608972e25262f378aa3d62c3)
(k 9 17 0x414b31012c63a82aac52ca9518a893396aa55608d3f962b3286319562ad62a38a8a32ac27e2a9b02157f3355aa603171468fa0a4b5052a6024b4974544b906a958b0c20b3fa99065588328e2e1174a67ea96192710b172ac3f9195451ec308527b078b85398c9f5188ea5307558a361aa44660a2a43193f510c6a38b88f61b056218c58a0cab0aba1c44a8962539293f8b127aa71fe22c30c65583fa544284f9fcba46ac5060c71d0d693a7c8d071234ae35ac42a28d9fa9d46254a31475111eb1152a70ad2a46095b514a88f12a852b5627f61c5e2afb0a72c50159915404b161823e634ba9c4090b01518b10c62c58651c55f60c14dccc3554e2a48d58a0c548b142825f2d809628599aac9c84aad46d2362a2551512f8292f1535396c042774f45cd146ac50a4b42c54ea96a836c14405362c4a754cb582b3156548a9808c15387f29c2b94e2628a9018eb048aa14ff4b08d449014a4fe53cb52a1fca7828951f46090aa910a8d58b0c30c9a18261a260212e955384b506b10818e88136a9d5208354ac44ba2a4e54b3ed52a746a8ea24445a9567d94b186fb4a8182577da54619f699d254624aa4acc20cc37da54ff152964a85acf49ecb5662d4a911285558c32ac61cb4a5b044b586a951c042362a30456c552d10a8d0dea9598a4a347daa54628c4b652976192d10aa955ac68628c5aa0c3ecc3518ff151294564a2ccc315b15a492d57506b1152ae97a1874d1668528e5b0106097566618832cc910dac182854b0c60acd6207b4bab4548a69b62a8d51a9e32ff))
(br 133
(k 9 15 0x17e9b15e45ccc338a9968b10c2bf57a4c544284d12ecb5622c56ac326e55c42accc3979575754999858aac29d2a235624957e9306d33acc58a5e4f4952c51ec3a884697a29cbb2f0ab3edfe47a545e91a42afd161672f126b128657666bf57c444d82251a86ac52621493558850de955988f2145a97e2cd2a670b12fd0a12659986854ac745f89316ab330d2a6d12545d26598b119d868da889516a1c57f331622c56a688aca828599aac21a9caa52a1c525215624cd7e21454a55a2931a25a868afd0a28442b464a1bcb54aacc2542b333a4ac50ac39684890a44962ab16223c852669c9c57e9317e92acd5f070ab3ec8b4a83fa2d7e3ed624e4bf14e358529fc9f4aa6c359114a8535888b5faae664945a9164092f22e229512e2543fa84de45841c7b57a349722cc2bf24a0aa249ccde25cc2b15988b26e9294e6b08d1527552e6250516146a288a544786f2ac7caa21a4491465a8f42ac586ad12a18d7e097af4d627d2a5fccd362c48eafc1d67a29d620c63ad750d45d7ea50a59d8ea8ba544e52abd4984a9625f858a149537c5c0e633a54de539d412556d7d62266855f98d661d42a50a3a88f52d7c2b4a5358eb2f12624c97a9d1210b1d4344490229251429413aab51eb11f61fc889f66b11e6f9d8738b941524fb0fe9791f3d3aa5586c1)
(k 9 13 0xab4752f12a518a346a5e214ad4b4c158c5c14398a8288a54b1568404c29b2bea5956a9518a91460ef5f45d2a9b6085aa54a324c2149728e764b656b1182404809ae5e126852bec14a9469b101978c14a893518854349da568d58aa60ec30558ab8895a60a5413e834a97e7f15e4742ec5d8211142abcad55ac686116ad1531107cd34bd18d824448b042ac506c141e769f15a83aac549565f96227e9b8393f095a1a2d5a26d82ff99893d4493abc4fd0e2b4c1182b14fcec5695e608ad15a21cfcaf15ac15893f53c5c9f95a2558225292cfcc1588b13066652c4655a46cec31ccd4eff51854a14ad21c44a8c2c6222c60e16253a35462232b3e43fc5d5b5116a215622c60e2a42c5533d8887f0fe7fa229508f428feb15691911a54ac41b51a54a9d473f14a4d9522227f89ed0e2e7f4a89522546254a311d21a56c5cfe8f58b0586fb)))
(br 141
(br 133
(k 9 15 0x2464f0bf4ca0b5322c58a0a6305320c639d9322b60a9f0b15a94e29cb50834b53f3318e764bc3e9ab3d24641afc5949a4e4a99ea543c92aa70733552a894c8538e244a2c53c660b0d0c629cb1418589bc9f162635793312a295524fa0cfe09f539e453a544fac5053983f8955aa671d0ba2153e1cd2a27d533d80c5c0a798d5e2a5014fc8c799e814e9f91cf47f91e45cff4b4a84faba8ba0c4fccc4fc8e5e50ca9c64478b49ce2f0182af4538ea9e8759796214e99266a99bc29c4aa0a57562b5479055798e1a29c58a3c318a941abe2e025646633fa9c9724629e639ea5e2d60a8f5e8539b4ad14f0d03ccf492c14febd107174fb2c278c61d5054583fa55054f87f09722e7a25d124444593e31cf4fe950a79fc45a267305088a549e15d9b9fc4aa5cc6b1868a723c9f09e23d128b26ea5a0a14f1d13e4aa9654cf6027f8bb0c0fe4bcb50d268f248c9756448cfe4ba9e1ad5f3d13e48cfe53d2eb13181be1a9718c8e86f4592e9694b869e6762fd1952c1e6965f9b42e87336a973d0b5a5c741aaaf47e7a4aa5e1d57f2d27a4bc8b4a97f350c21e44da597e354b59e9130d4c805d8acf4fe950833fac5010febf52e2e1113f95f2307b15cf28f8794f8631e55f3d03ea027391cbc2784f0d6244f2575782b9e4ff4b5e93d1353527b0d15e93a5ea7a9c9a92d3561a89089869512257b1907f0e66d9e87f5ec060ab3)
(k 9 13 0x4f96e618a323a27d1d519fe2f151664f96e6190d91a0a26b332bc9ea2a7f30ccb1521532d52e2aa38bac42dcc317f2341566415235e83fc951513e4a8da28d6e2ccfe4cca31fd533d057518ff1d2f62f0120a519664b52a445195e9314b51f166b71865cc974156652c9751d4451c654e12ac311956a8c51a6288a322548cab692b314b538fe1fd4717296919594bd66bd8a882a8c951864d88151c5c9689b25d8647546a907d255365b95252505889498cacd620db4d4752d30ca68998ea8c47533458fe0953fc8d4b618a5a54a91b499c75471714391a0a8c9193e885254979f4a895d8c9526da686d12f5ba7f231519fc163a28c7d09951a544d96e54cbe5ab312352d053f92e4152f399192548ccbc4bd253992f0559af602ff05ec665e146a97f83793e61c5c5e87304ad4ce7318ba6c9189f8bc9c618a38697a30ca38b82661a8ba8e5eb72462f5518892330c61a545b986a38baa67a2a4b70a71fd2a1fd52c316ebd1865ec743aa1a5ec8c22d7aff0bf4f986136575189530ca35389b12a8328c18d471d14616f11544568bb594ab0cff178a88cc8cff30c51adc3f93615b1551c5c9381bea3174d8ff1155bc349eaa28a9514d8aecf450e62acc548ed4587173fa544469a4660a49d198685ba4f3d07f4d8e621a2e9fd06294aca4ead51c54399065183fa563a56d462e9f0ea4f49ea1a20cc38e9fc2967aa38baa562fb))
(br 127
(k 8 13 0x19e33e974330ca1bec2c5662c40fe957c89586d2d86970bd858bf548286777c93e7f12a5fa2c869f2434bd45c2d36112588fe9b0c61fcea5ea1a1d4bda4c2d660b154cfc4a962f90af9dd2b0d05892b434d89545c5d87331339da960c23e64a80ccc952d53627e8ba6c3e4afc35174dccc15af93a82b69222ca98092b438bd2d860cf1fe6f430a77c87f54a862b6321865a9fccfabc8c4661a50c56a2cc37c87554d2d9618c266958e8a7041aba9650e469b943999fd5af90a728298ab2a59fd5b170a58339527fabcee620ff579186399c35f6a3)
(k 9 15 0x9987533d5e2b64e2e2af99eaf49e5615f33ca739873266634a9752d2b5f21fc15b2f39c9c3e4a5a04ba96a3a56abe2e1234dc9c9184dd7e6657cf441883af92b91cbc598599e4e622e9347d2d7b0b2468e8ad15b0b4451d958458e7271025f962af030cfe95204ba8e89f12a50d2726d025756a8e2e049d4e7312357d173fa8d2a5d474ad7c8cf2668f0f242d02af0af19e85d2cf214e4fc9d2a735ebec5785fd7ccf9994a4f56a5691d266a52b55222267ccc0e6ad88c9d2a0952b53da0cce2e49caf14a4accc5799645986254a59997430cfe19f4999cb4579273f94b2c666ad7c84dc9c164cb0fe35a6e7b332869988b45d274b5e9230ad475528b899a544aa9457d232be67ccd2b1d04fccd2a5d13358a96ad7c9fc2b5f20cf7cd8c33e17339e90b45c42e66cf4aa2c85a2e23aa945c164d652be448d365b847cce16bd9e81cd6b173e562af16e4f8ad54856aa6462a4958e8950a1a54fe5d09fa4e461fd861fd3ead7c83f9751d13654911296f93fab62ea37dcdc4cd866594117e588af22cbf28e9b194e4a6a83170939fd3315f49e768ba8d5a2773952891a2ea34cc3f94e5b85b94ea314693a6c9d2af97d852a4cc312a5aaccbd0bda2867abf57a48539162cd6b2f98c9c48aae22c9155d4a55d4b2825062e58d5753cbd7a58d5752cb105e9e5672f5aabc2f5172ce9697aaeb2a3219f494bdf21674b12abf4f4294bd255261fd97670952c4c64f4b14f99f570a545cbd9e89b678a52cf172f4cf45cbe820baaf99e1c57a5292af99ccce170d)))))))))))
(br 96
(br 133
(br 124
(br 135
(br 106
(k 9 15 0x5fa74336560cd2fe9e9330e6e97d342cd9a3c8bd5092b48d2f8484bcad23828cd4cc184bda597e6694b61cde33450c525e5f9b69a0bb30d9e95176419428710e67932bf4e89918c4a93a53acc275065388325d2abb66cd418aaf29d012027da68bf19e5f90eb6a85054e8618f32307d1e5272f03ca4e5616653d6e47055e83e8f220ca782a4c4192a1950553aec4153ab366ce417659927270eb234b9235f91741859a541bd769d10a37a9d4509523d443466a1064a9324baccc391da4a20a752a2c528972154ec308b30d2a4c89753acc246a780aecca1a2af294a920641a46498c352861a549959c04f212b3334491b0c91c0448e2345033df699a5d165987d0c65d498abcad2361ce54214ebb49d2f48c478b71bd2a53859adc939384ab0c4ab44a791da441926598c34e8bb53a9f5112648d873982cf454cd65b92e2544a94a970995296e6b2fc9e8b7828b75fc0d161435f9c43da0a4cd434ba54828634ba9c9e89925d05a1a0d764e42bd4d54d2a471064accc4b85dd4d062757f091323185b94a95238bafb19a438d60c6368b66f2860a1d431975053352ea74984992e25d4e8514ea11063d8bf7f95356d26992aea1879a891f50cc245e7a95143175267f943919d4379063d89320c829bc7b5d87b68a75660eaa1274918ba0c643986728f867ce66e50ece9528aa6a728f96b25d392de6e2cca1a1c1420cafa568612e470835d97441abf39abcf5872d)
(br 99
(k 8 14 0x5318d030ae4bc96a7b5f3189e9e4bf8b9174cc712670143853ce60a9b0d63c97e0e3414385d8b93982a4c9e84994e631d49e8ea6b9792f22a2767296b449eccd0e82b4c1a74131825cb4ea8b8fb0d61aceb33081a6c933cc5e7a29d1782b2c4252e25d4e14e852748b879a69f429e764f62e0f27da697526063286a5968633ea3c1f4f29365ac4296794990e2920f2a79eccc29cb1a6a73373384165b3726a96a731fb58b15944de5b394793d25a751525693a872c686c3136196791ed2e16311478539e49cc151630cd34383eb4c4bc38ce50ea113d5091e539969c9e526bd)
(br 127
(k 8 12 0xbd1864cdb4344b12950e33532184cf1394aa5ea195cd45697a1875917b515d52a588599267916697668cd2a22868abd97c442f49630852a1e82294a717ad1978539395352a8f061a2cb34ad0c336caa0a9b37067ab4bd3cd26671516253d7e32ca76685f98c45c0c81a82930cd5b8bf45932d30bd58b0e6e2c424cf22cd2ecd95822e827da4cb31517db4e5f192824c9f60d64b98455cc6fb978b5aa6992a6fb5f81ad2afb21c2559a24c8b5f8a496b9bb4cd6995b933266bb1031752a5fa2ccb679032eccb099a1a4c50e66b35883fb2d43266958cf9bd64a1ac5872d)
(br 78
(k 9 16 0x82c0c33d4e831053786f9189a9630323e96a33530b1a4c8d06bb10e8297a11e99254a0a1ccd08b93a57055bb4c425625bacc22e6e13241cd63e5249aa5425e92b10ca50cf49ec165621cb8cdc1d52a2cd628290e4708720d2a5989bc15165d969154153510595d1646c316da09418aa7a2932b4ce8a22c99345099a89320cc32127d98695186d11864b96982a2e5a2f4b712a66ccca485d92ebd4a99b2b27a95c14668b733d2a8fcd421ccd99c5447976117375fc66ca2b28cccc5052b2b21335a78589455ec24d10bd849329328a2db0cb31094b6a62f49930e8abb91d0c292b716f15698830bf8b94a5e9169307b4ac8aa2d6ed328a68acc8e0a545a0c16c97b594a45a4c99a825b9a2b327a2de82a2b4cba2569305393e9295b4c9992e699a2b391cbc34cd14385f99ad34c8379029521d8614e8330d9e2644cafc4992d69a1d4a20cd326f411865e9942f52a43a86662648726e91a570510330ed625576cf24649af42fd325e8405373e984591950e30c4d98a8b82a952f39)
(br 71
(k 8 14 0x2dc548c6b119626523247055b9869510a8a9398286527305a9a948298630d230c331b2d622a6699ad0548c2eea626e8341596b11399bb0d2a1a622d87570c345d97511975913d9c93982d4d4b2d0d61952d28435a65179e82a8d64ca54c5a689ba872d2068bcf60a25422f3d82891cf52d4aa9c4f4754aa85860fb3589945d86652845a62f0518682939416a72d529b44557e9692e20c49afc2fc95a690955d4f54e7ad35b896a949e9394aa9d8622a8126c930f240c8141b2cc3589f44d8bf14f052552618d6210ea10819ca46889e586ad27a1fe2a5892f0798acf461ac6225b8cb0da2852a828593cce5264647927295093273232acf41e6229eac49cc16a620a2a4f2cb4e41952a24c8334e0ab71274aa5e58c449ea0a1770595c8e8abd)
(k 9 15 0x32e6641a9c26681a6d4e29c9b88af41bc63041a5cc65d4d86320c40d069b65ac425d055e88b26ccb34e7a5b43ed334d8404c73953cf4da10345d0617e8769cf62a22ca1a729b14ed30d35392ecb96a948182dc5c68c0c978d626c992960a8b41843a9c35a65a6b712e43879255520da5ecf5052554e27a852556e26c8310697588bd2a29c9514e4da8acf4a8ab32d52b0c2dcb14d9666596322cd35398a2c4b716eb34a8cf10a62adc8cac4318b7828a73ccf4ba29cda16265505194f4fa10565ac44ae8282add9a041abd9e3145d254698fe45afd055b9091f5634d13340cd35398658841abc619a6a76892f4450522ecb28297c5482ce54b3d116999052fe0626d622669b6792622a7961ab419f33163034d85bc0d066990520b6b1e526cd9b8414bf459055784a89a62afd6e42519175634d03eadda220b3952cf46796226c9ca2cf222d7ead1390f241abd360f29b58891a0c264cf419a76b132d15bb36a681))))))
(br 105
(br 94
(k 8 13 0x2451e7f98f3914d13ecd9bc64b095d4e53a4f45bd2e6e0d649a3d8e7fc94264a90931d542870b747a5431e8f0592866cdc4aa0a8f9188f31c23d42639d65f090419d439a549d4f83ccf51e7f89d285119784aa7c12a9f97a742ccf252d42ff05099d0e2844fbed2a2a49f3ca3e663fcb311ea527a9d29623c47cde7aa13f823d428711e3e87150cbd8f1505b8b759a765e5141cd2b0d099b3436c15063ed333452a9d4f8248dab715224d3e7913e5b8b72494b425229513e528b0a028b10680a653b05478a125e9f0d649a3d8f27)
(br 82
(k 9 14 0x4e44deba4153b190da2bb3d1b66e2ba6d7f83e8db37638466ba9ca1c3698ebf1223698f054ec941255f9b6ba06b4793e5fcde7a57c194329d4d72f2d2bf4e83c98e1a14e4f91f3d09ea1aa73182ed753d3acbc318aec94eabf63853d1e92a7a6d047dbc9fab93d1265fc96d29d2aeb49699e95d9cc344594e4e51e29c9ca3d264353d0db255fb1e0b2709f9282735f47cf4c64f4ea1f49d4350e43486853cbd3712a8f9e98c4e9379e9d49e92f4e93915da0cbe1a879985393d1acc63acbc4bc4e8fb259d850c952f3aafc11f3732e6615d9b9967d9285061a7132e5e8763c543588f2ec2728f4367a309fd2a26e7f5f86b0c39b9fe9514b1bc9f31e4abf3a8a714ec71fe9b98e97032a7e6e869257fa5431e5e4dc6f0f6c792afe764f4bf27a3f86b13e5e5fcdc978279fd7e9d0d63ec614a8498f66d5fbfd322fc97a9c52e727f09e32cd606d35c941b4d757a9a3c5f83e8d725b78b4a7234459acc966e9d2ae2575f838459a29d061aba9e5f0d05f3e8e2659572af49a0a6659d5757d5392bfc1c4cb9795b0654e8ea531accb92b1d0e0ff390dacb0b254c9f38a7423c9fab8bf23c7f83a5f0d1264591e23c86cbd4e1b46516411c9f4e53a7192b1e0b2d)
(br 91
(k 8 12 0x14e35cbcbf25e5f9f44bd4e19448902d14fb345a420c6d9bc0e4a3fe5a20c9588f11f3d9b9fe2a0d70d2041b4d68f11ebb93a544bd4e5087fa5576434ab8a786a542ae5b539f4818a7969b51e0b63693d1506dabc0c53e56bb4ea1c9e8cd4f4a25085f892a326d47cdc8ca4aff818a2a544a93723e7a6d08f9e9f4cd07d23ca287d47afe822fcca9d9385f86d4aa3cb59a247cdc1374a9fcc24de02ff10e6694523e5e21c7f0ca8f5fa765a99093c354e4c8a704f9232753c3429e6d9386d206ae4fa3d0a25a52d034b44f9332736a3c11ea793c352a1332514b47c1c92cbc4f51f031169283988f37964714889e92b27c8b969b6ae1c48b2026f29c99a2c9d3b05)
(k 9 16 0x868feb31274b68a22a8cd352d63840c552d86a9c4561a23cb322a202c793a9e7a790ff435663f94505d9e85d96cdc2475796c354e87127a298e869034b52724f45049cf64ec709ecbcbcd5c9393c354f052fc369154658e116c7509325493d1531543a0a11654b1c2864e6d5fb141fe2a14f45938126a747c9cda14f274548a8930829b51ea793d1412736a3c81126809cd4f379e927013cdb2753a3c398318b68f0ba4c9cd4f373fe5a272828818a8814164ea786a542a50140c3f98f150992689968cb54e25ad1598a73450e0a23a9bcfb3444e503454b6a74a92525a28a6394e4f6b12792a3c25cc796a4f2f5f855c38cbd4f270f692927ab92d9793455cc781a3e0a9d26e6592724f452663464f0d135b5a664c87584cdd064a8911fe7f083aba664cda29d5982025d4292f39cdc99a4e4b4418df2709b19ab896b451997a749392dae848c9e0b0d53b3423cff4a825a6d47a1c2468f24aff3a90e954e94f1e43ea1c4349d378977fa555227d4531c4a84ad14c79ea3c2753e4783ca7c3ca3e7a27c30855e066d1fe7a8f4acdc4e89d2d8b4a6f25368998ff3d8ad3d4ec3))))
(br 129
(br 95
(k 8 11 0x1f54a8322c9325a294933ea3c968459f64aff0935092545d4ad511e23d7645893a3c49a745296f370bb4e86321d4ad5b688727c4c94a9b85da95ab693284c9171917645cb44f9392a72d4988f26c8b14a93b4c95fe6d24e29327928bb16e8b0b74d916810de5893645a3ea62dc4fac45ba2ca196e939b923455191164ccb44e858a6c8ba9c94cf7f837c9d1f2473526e8f8bb22c82a4e4f390808eb5d414da4153b2512524f494f5435d8af3452645d172d6aa443451708768ce40ca874ec954a5992745c07e9196a824b5055063e8bdac9692d92852ce49f9b8750e2878f84fcdd258bd0c20aa59b9374fa3d26c7)
(k 9 16 0x19e9d15752cdcaba66d50b72bea62be6e6a86aabccf3cd2c4885b2451e1f4bd102a523e6e2ec9f23ccf19e5b19e914eac42dc9f33eae0ca4e9329f13e799b8996ab341ff33297354e4ca4e4f212a9da0821d3a52d7b2513a5ed04c29389c94b92af6d205291f695764a122799ccdc4e5220f6af17a8fb4b567a534ad126bd33c24cbb1aa7f9d6d2274c267a1c9b9fe11ec363ac6322c4aca7c32d3e4ea946189918d4a8f1525995e8f857a559ed5125998afd2499d0d62184cfa5bfc27d1f9e90e3fd1f1ed4323d62c796a5ca697a96a2a17b154b4ea6299e54c29c935e85ea3d3f3724633e5ad51864989f24c23d867596b1e7a1fe971175719e7f99c4e957308bd4046a9fe75b499e29e8f93e47cdc96b567a5b19e3567a9108f618c34e8ff26e8f49b1d0e1867518492a7268a742954e23d8649cf44ce7b1507521d3a4957a0de9d0da8f2d2d59ec8c3395911e6ada4b627cd52dccf4882756f4730cdb2d4aa841255ea3d6212f3717a8f528971868f56862a2c834e847e7a334c22c4c3af89e8c29f4198b3718a41a7450b54429ab692d95745d2548c24e7aabc9cab892d5d764b437c96de9d08332d1e2468f5e8a12759f531066591f0e69f2bd260814794a568f29f13ecb1423293a1423ccf52347b0eaf3709d5b89526c6f2728357b54da1766f0a7c954345b3c5399e578bb176cf4e85d9bc96a2e8348d1f5315e2753e5b88cac53629b1f1429f2bd273717633c37a756e4b53909b2846f20da33d57b552213eaf92e3789f24e6f270a730c2c4a56592661d766f19276a58971be4e2be2f493294da8f2e2b2ab2136a5af8659bc812949336a7c49abe6f251364b53d4dd2626c9f21c93508c314e38d5c7b14ec54bc7d8f05))
(br 132
(k 9 16 0x1851111fa0a4a9ada44fa9327055d4b3d8c6952c57a8f065a7e6693cdc4e97506523e9f4b2232f5ed142553a0bb3d8c6955e99ad509f268fa6792b22c9f18c58986659b831a46b147843a6cbb22cb32be55e3ec32be97a4e9f33d3a0e24a9844a95e54966751165987521d2a38a75aa3553d21c38ac58f2d0af9b93a24d8e26e4dda247ccc13ac39bb1d0e4dc4e986d123c5e8bd4eaed2aa1067a2e4a0c6b133c9f0cf3192f32d3e9708f5e8b0cbd3e3359e8b99826cbc91a661626f24d232689568cdc66891a552f33682811062557a54d628f5786a9fc30c933a93254d628f0959585ea8b3391d3d764f425e9f3a85dd853248c979cc9313e835ea7427c9399a47371165352d4a99ad5938bd24a30d4796a4eb163bec1aa4d598929bc47ea7231aa8313747ea620e2e932cc418cb91d5d5e16f4e89d6a84c97ad53fc95171222de9192848cb5ab1f5d89186f20ea68f1364188324527371364986f20c9323d162dc499672523cfe1266f2848306f92aed22aba742cc974e85992e9d968489bc979cb564e0ad39cdca9897499662c4930dac39ba5f250bd2c4e65986f25d2727186498c32c6934bc7d8f0524641916498d559849b555e48c9307f49a3c24c49a45162cc933fa742bd2659b564e19e9d0cd0c32d4a9220de38a453ad55d84593a9f2c458acc368fa11f054ea4d8ebf)
(br 138
(k 9 14 0xa52f4cf3ec9308f3fb0c6199e8b17a61acc2ce9624c5f9f70d4887dcac434cd4f97b2309f2f6472f0cf24d1659d2e8a48c5eaceaeaf12d48e1a4b5237f89293991bfd224644e97a53e56fb1863ed7b23a292312b7d87daf647450fb91c3430e5a04ad24ea5e8c6fb91bfeaebb1162cc91966bd17659ac4cf4b82752aa13ec599172dd26bf1f62ee4659d5cfe3ecbf24649cdc53863294bd2dc4f96249d35f616e49d357f0d488498b759afcfb0c65b8a73ed3e09f28a5c7d9e447a5ea15ec8e8b2715e59866a5ebd458668dcaf0752759a7f4f840a2c589029f678c32f45889326d7a63186274aba5f0d3fd7ab3166619969f21a9b858d244f966617f8ff67cb48692d25f0d08f58a74c2274ac9746f2059f194b845bfc5e827e46bd478bd33c2f53f3d9b9377f9e42cdfe4e86894a9b2ccfe19e9ecdd168709f11e7faf64630e6e95508951167511e3fc8f4a98c2551e22dfebd0939584ba3cc6b11762ee561fe9b2ecc620516cf05ea3ca7b2cf20fecb4a94d0833fd0c8f0fecb58a7df7331434cc87529626192f10e97986322cc8ca6e9314a4f5861c46197a52c96324cc9327ac39ba1d422f4c311e9981965a8f61ac5f60c68ba96a522cb307d588494fa871d438a871752a4d7ec7)
(k 8 15 0x137346228109933e6a9d2229ab54515514e413eb3b589f33cc668977692885e8c668acc5e96267aecca2c345545393cc3424cbb2dccf2c61a2cc59dacbb3453a24cb36acb44b9454e4a73464648d7615e9b2b4a713a6a9bc53a5d261bc9706aa1481274de354f27f0be8094e4ba45661168113e409222ed3258c344f966459769d41c142ee4614e5d95f0d03fcf4c6b12dd061395165f0d0a737b5526fb0bb67824d024e8dcd11267f5b8bb16e1ed5e931174aacdaabf))))))
(br 94
(br 105
(br 132
(k 9 15 0x2ec45976a1116a925e3f952970fe254a93a91140466aa5129f07ea5c489fa9309eb7978bb14d7ea4cb78f85d926a12dcfe264910f71fa873a8cd3f8f733526a12b4808a149a553e2ae6596e7f12a144937ba7c4467a82c7c88cbe8a7315a5492f41417d96a94992e22441a643fa556e25c4bcf44c87f4ad4d668112a43d0613c5b966264a95dc3d0e4f5195248947d2e1433d2462ce8e9a96e9515b053f89ec14284654399a195694a9d466a0a334ca894fc6c4bd422851647c509132f4b89e8671fdee97a8526093978937ba8426ea0d6ccb9792b4bdee8926a1eed61427349a553ec716a548ad232a99781d54254c4428606a9d2c1d5424056b3d43835c04a0a96750a127cb73a9272724a97bec0ea935096b3d4a8a90ea9f0891d6920eac79283dd9c6331c3aa7d539bc4432d5240d6a8113e46552224751b542937b84aadc9196e409264d16e4f9273d09f65a260a8f)
(br 140
(k 8 12 0xc324c49bfc46e9e31d1b8f88b25c937f92cfb0c754c63dfd1e2cd0346c8fa78b5265fe8722a4548332d0e2ae89574499528dd46227dcbc32c5adfd1e24c49a3e9e20e3e11e4fad444906c31534e91280a6637051424f93a0831ec935da84973e8488da27eaf03459f610f32dfe8da2435a7532cd09d3f863a8463aa4294fabb2cc4cb2d0e2672f18692932ff4b863c3cff18f2f32d2624c619d44cd26ad24ab30fb978f6894f89d2a4549f4a8a82b51969904ba94fa40d6a0939ba4a4d20695b2d33690cb5ad4c264b5278cb31aa62d53e2d58f110c727e669789395bed1ef7)
(br 156
(k 9 16 0xd18f9ac0ce8f1cd3263a548f93e3fa1e63863a7e0218e8f54994444c780ad415465478c7af91546e9e24cc7878c30fe994aa8447d0f59923256a998f115090f1538d98e7f5293e48c87c444391ebb548a52847f27c50a3c8f93e47b1c4798f0f499e44783cc7d1b488d11654d64a68acc1fe8b2ccf3153f848cfeb30fe7fadc1ad6e8f5a849c7c438f2ff1864387d49a3d8f4b0f243682508b723d6a16ac32dc86accc73384b996b32d4a13e88b4cc4393ec354886d045088f27c875aa836f2a53a49c9121b3326b0f31d272f26a08dd4d2b5da843fc7f22542b33e82de3e4fda495c5516504791fea14c8498ce3fa84b713ab3079448fe9f68b3443d762740b2cb4ed047f95279285261fe911fd2e1527d21e2764a50a648787b50b451e10d48cbc1f50eff08143c3c4a93a449423c90d3fcfa7f5987f21a791429904a913493c8fec326eb788691e7949b44276d24cc7f0ca9d11e93b08ff0ca9d9ac953e11250a4c499f412a614f8a11f527250871fc894f8954949ba4aa149b0d8ef709d4f844da51e4948389930e9f1b3f92743453d1e4fc6d6a0e24aa7c1a53a8f6395331c9d8788f11ebb2367f056c6cfe1fd3e63984399163f86193e59418b530d2a14a9f388b530c991a51e9d26a8d8812dc4a9973595a26de0f29f1328f24a7f28aa9c3c4a91ec74988f16a87d4cc708fa9c6e0305)
(k 9 16 0x24e9f0a0985fa8d88d9fea11fe8da957627b412947ea7d273114249d3e18f2518f377bc4427e1a27cb73fc8113e43b1c8f1fa52e37691424b906658439fe7316a8131d2a12efdb499c97a0a20d421b48f4f8a16389fb4a4e621fe63cbc535414d6b665bdc9bda62229666a0b3118e1334fb1e373d80a2410692d8489478899b86b4e839adcff1fc82a7426b27a2935505fa46cff1069d10f256a9c9e0a8fb48b723c7f96e7f25e5ba74776f1352de8a9b9232951e23c5da54897f99c399034e91e3c88f40d0f828fd0e63c8da8f3fd42939890f23c9abfc7f9377bda622585314d42d66223cff9ad2c5864e8dcf447a1e8dc16029908f328a1438652859a2ec4191e40932933c91b0f30f10d59e8a31eba2243ca86a32f13e3e942cd1515a66e4ce1a24c9ba7a8f27ea624c92a1c8f63bde221328f12518f1b43d4287116998652864acd80aa428880a3d6a46c5aa3e9e13a639117ed04478995bad65e09d226962ee1e52e2b412362761e8a98e29696b543861932512ba23ed26389d31e1e27499225fa31e2b4118e2cc8f27e461667f23d0209f8d985274554b5bad52a24f2f2464988b7fd2c09393a2b614fb444f89f8d86391ea98789f0fd4ba36599d4569524fa244784f44b1e5f113c8b307947a2a9aa7c3fca29fe995988f25c79568931fe970f28f548ad23c4798e894fc45ef49))))
(br 90
(br 132
(k 9 16 0xc7404116839bb3c31c6513e953d8fa12f0f41ac44391622c7b21d362844bc3c8b27d069d0fe3993e224c64cd0343843d2d6661882d4d174189ecdcfb18643d2c4388931c151646cc712ac32362558e20c8b4ea7c4a912af0fe495064494b1eea9bec8332858a6cfa8f2588d839c7caf249429b1063fb0c2547d53861c6cc73f87f27d3a8b2ed1c5993e4ccaf3986327d1e45418c7d9ed1e971ce564cc61bdc3d93e524c727282a6c0e6e11e4386b21d6624eb14bcc64fd249ca624153e57c0e3646c9d081ac5054d9968f296829cea7231ee2558e3dc7b8fe951ee7d8a84c8671cd223ed24399861fd8f2b0e7539e8319ee43dbc338fa6b4483ea3cc7112731863998f2b0c611ecb39d4d631115e296afa98af25e46c8f81a9d1618d031cc7ea5c9392e224b126f3d81a3d965154b54c3f953579ac538fe4bbdc53a1c5054b7e91541523127a9c3cc695598891069d06344a5c4b8fd3fa540d67f4aa3d868108d93b234d89f45d534186b414e623c9d09cc6e0a33c8fa588f9ba2e06b7)
(br 140
(k 7 12 0x8f112792a7650e688cbcae8a993e7325e9ab10b5d461a29f39a9c146196616f4933c59d4d0e13c9722295ce65e26cc325d630f11e2cc96678f2574cf9790d57495a8e91d35631514a224c3478ff6787fb3cf254c4784dd2347d4eba9d272892869cb3e0a29b690ff92d75630324a9591531a6609f4793b49919411ff258184384f3fa6c3ea5c9f6184ec94a5a9d664dc619671508f92c0c3d88940a5d96f7)
(k 9 16 0x23633cb181cc46396210e6149def1109b29e1a3fc7f98f0f40ca59535b9fefd9886392f7dbf4a99f691bdca9c3e223dc86c0c09740d1e57c6e7b010ff48e3610f4b7ecc42c6364cd2748c4d98f377bc46d2891fe50cc499e8a5162e52c2ce97698d90f4bc26cb3a9d2dfa43ccf4f5050cf11267a3ede23ccf3fe874b2467fac60646ca9c3c32d2e93aa6f78893d23681d76029918e48d0d4dcc79e94718f6b0799b98f115888f5aca52dc9bb46964dd2726e61b1c998b31f69b9398f2f22a0feb30fe63b0d025296f4b7e831a3c5296e0c68988a6c9e8971ce5e23d62c318625d3e2235d454fe13e971fcaf04ac055e9b9e831a3caf0e69f58a5f230b112e39b0d1e295232dcfe48cb357d2e361668118f1148c639014b8794dcc78acf45987d222874d90626cc79385998631a0444a1d2340419c6344c452f2f04a8f281418a52dc13d3a8dc8d3623c67a2cc7405860fe8159d2c4784ea3723236634d88141818e2a8f10620c8f40a5d86b1878b3186598614d91e2ccf218cc32cc43e3647a6c18d3661b1d13117bd2457943638c740480b0e3619e7d404b78189bc0c4f89b57c6e4648d2b40c9998681cdcadc6c5991b4dd4cc7878af186c71162758691c6c46cc630d1629c9d59888b0d8e19e33b0cb395c3e5e22cb331c23d86205670d18e2bcffa98c76187f0a39e4aeaf59c6c5b94a9198e14a8b31d8620566475252cea70f10e2bc8f33cf22dcff33e8633c893e8c746e0303a5830ce244889546df0d1069192323d97531864da6e4788b4e98e2cea70f093c359e33c2c8e28f4e9124dd1ba1c0e0b39)))
(br 80
(br 132
(k 9 14 0x18d030c23f9129b06743916c31163f8679743fc8cf6bb12f9989f1f69198c95bf5ee47d76093689fa415771f1ef2f0951263db35767f19a4164e818c31531d96951482937ba7e6e731274f53e2ed6e19a9f1872f9a94d25e0dac34fcd6223352f8c827cbc9799a9f918b72465bd944f6a7110891d52e3f8a7225164f4cd5dcd61e21ebb1fc3f90f1fd76612260b1b1265b9a2539f62de0a33c49a5e67cdc438f64dd261d5070f9a84d50ec30c39abf43daecd22dc92a7293256fb4641ec831fea72303dd15770507b20c8b24e5e093b49ec49a0e1e3f8bb67cd4a230c81a0c2450f3d83d9070fa1aec45cb6c9d2a7b92797bf6829d022f4b6199e1e0d24ca9e67cd54116e49cf6060931ec735d986591763f99424c49a465baecc3a0a22754a83f92c40cdab724c3d86d4984b48cd29d07f228ca3694e898284cc7f3a92f51ca3cdc9f29cda937ba3c18d050c61fd3ef72be43d3799a1d3618c4fbdc8b08fd06d643e6a88a1c3487525a228f6193d2228c93587a832f09f1fc8f9b95387bdc47c1526c7)
(br 140
(k 8 14 0x1530751c52661a3ca54541fd331b21e7f99e46cc73fccf5285329cc32651f030b30aa93a984cd4e368a847b0c891fe47a4c3fe9aa0a9ccf819e43c8a6aae274bb359c95d2bb118da2b2f0c7ae88b106a720299a9863a4ca72a24deba890c714e63d4d1e9d0bb4eb3e070504493a7facc225aa4ea4e1e29e3613245a7c9d1fe4c61e4fa4c7f91f27cff43ea6a733e0613a7fc0c1ed3a24dff0f1ff1b5db34499f618f334bd86126fb126c33881fd2f63a4c9b1769905f8198e0ea448f25b4fb0e6e23c8710e31a069b10eb30977f98e3ec9947a4c27536598ff274c718e8f499443c8fe8a89330cea9f9293518c4466ac32a629f3588acc4f91154dfe1cc5b1b51e4455363a4d4ef7)
(k 9 15 0xcd87a3640d0f2471b8e87e9cca5a7a8f126c7a0cc487a3624d8e49d0f66891853a4df69bd4def1109330c618f23f59b3716f3993a46c66c3daa832a67f9aa63840cc74999afd46ed2a79885461f2f1530971ccbb61cd66e26f35126c753bde222067ec7491a1e81cf491a62cd80a247e8368fe91c6c818cd4bd1254df6fd0897e94b334ff27a11335a5c6c4992a24d9ad5b48891841fcbb4a94f2b1265b85d5dc5e8b0f988ff0bb21eff6684d66e897bda62246c3566a9bbf602991766192f52d2622cbb30cff187233491b40c81c8c117714981d5fb3548d870f438936693d27b5d48c91c0cfd26a9ec3c48d363f50f49b36024f47ea4624cc387a1c49b340c3b4cde6a18efbae863bed37a8bde22a912f8d88db4493a4c67a8e889fe49aed9a044a7d8647526c74ac18f1d49d4dee5344fcf44f9fe5c62af78183fb549d454335fe978891367f4fc6c1cc8f4f91f13649bfe970311e3f849bfccf1761b5268f1667f2888f83861264d12cc39b0c61aa4494c329cd13991e934fbde4629c31a2c2764647453c8ea60fe999589330d8ef72862448f24aa79fea630d8f1b11e9b9aa22d2227ccf0b748eae8f36847a4d8f0382863966b9d2c59d5cabc7c5998e2ccc7b4882a2eaf431163549d59d3c30c3ca4daa27ac3638c73dc24dfe4798e79334da1268f0c2ff09199d66498cf24d16d54c96557c5993649b34f799cac928931e67a10e3dacc2753d4de3a937b85393ab30a733a4c7f8934ea36bb668a52cd23136494a75d9166307f22c796a91e63a4e0b5314a6891e2652a23a61225153c95331cd59e88f27449b1c5b926d582c0e1f39)))
(br 75
(br 140
(k 9 13 0x31b1b3dc3c9626688aa36b1a790d7bccc52a061d66a335aa525357fc3c24cb13cb1c20a7bb0c49a9d125754a43d031094893b0514d13b3587b34618791d54e3ebdca240c53e37053343e91ef702ec6e0a7b90d66a244163687849cac9f2cdee9d4c879186750c74494e2247f9d463a1e79618f56369292093225876d11287a88c354461966b3d15623559a10fb3b0c112c3a887515231a24b131ebb2f33636187374cd410f4408ca18d1229ceb351265998699c35ef1129648ca51624da066655d4b162336564be6b338484ed244c917430cb408674e9ab330633565e204ff58b0e1e18c2064a2672b3ea6c409123eb0ccb7b848d3d4b50c1e481539066595495aae404d5a78d599a866381b3c27e8e1164f8d531cce5e434ff1234cd2b436ae639feb121a7fb362a0c63d926cd1fe58a5f4987891a669793e9d0e649a8b2b12f99c35eefb)
(br 130
(k 8 12 0x53a2491a644d512514d528b354cc3c639124cc0d0114e0939aa2532265234950d07f4ccadee0cb4c94f598a561c344e8c33082ca746198489ada87358d835486639e4598ca99040acd325924649a2455e86a7cd61e53ccf047935329131c4998e225ab0f81ce4498c351c2be8649d668110f98a7215e490f633d030fa2c8c489021cc9cb548798d12939589299e24d5c9b9258d9aa9128e40926c78184a8d2408a2a1e9932ac4398832bd022049550e36639844c96b0931ba0c8f20847a644fa0cb29d176478c60c72f4990fa190f8da266b09)
(br 125
(k 8 13 0x2c522638a1ac4d2448911ff333cc546692797bf42252f18e7f976b11fe79a4c3c0cfaba67499b9fe224a9638cd14999cbdfa27aa8aa418d624aa2431986499e42252a1ed623fcc73cd261e13f3316254840b0c9e26ca723cc64fd25ef111274f8f7246b109f918811d41acb199c9441927272665887d23def23be9447ea660c6f725455d0f4ccc6b14088b4792f25e8b1fa9f4e81cd3e952c58f41a484acc41131158d2425e6b3dc91a568a1ac3a9023ebdc3a8f6b118695a49444bc9fa3a629e88922e8a651ee4bd2a0af40a4cc39b92f3f53a63d065709)
(br 135
(k 9 14 0xd509d256127b2920c6959a8835491b23cc7449d4988b1818b13de9229c8314361a266a6908dcf43e9861d55311a48f7334b14f43a89d2c8cd3ecd423c479669d7b87558d26122563d8faf713acd0611ec7d1d5ee66c4448cb1a4c04669624452a9e88f31c49a469da489512ab10b29d9ac26d2510c6599867e8b312ac39894527a81061176cfa2c8e1250c4e489a6ccccb2cc43962c388830d8e7fcc539818af2a4b4a647e933b49524cc4454c04979ef390a6318999d481618875992f2c50618c832ce4e274318f6951668745c266a650c645909445664788499661b3c8f9586324c84962c32865a50961cd46188ab0c2c6cf3340d2458c0e6e26eb7a6422cb3b7a5681ce499916599455a56312f619276f95c242ccc312a44a1c3492a44906cfb7d253a24c53b0c631869521c22586b163d04639fe3fcc747e22187111668123c88bfc4995249566d5126c79c849b1cff0d5116ffa5ce60612a419162544d59c444189561cdc8f16530a721865918641ac6231b1235d8f752cb161850dee97c4566ff0a7498539131161b1e9279)
(k 8 14 0x1114044cd0430c798d86199679819038094d5754588aa43c93288a023fd4f445018d9ee2a47fc951b23646c8f54c06076924a5396925e4ac44a2a094b2c41235d5165e25eb330d63113c8a5a4ab39e62a4cd1b0f2d51323cd15ef4914b8193540c1f6d2349125b1761f52644a44958631e5667f7b83fccf7bcad9b3906abdc8d9aab1a489f33e6a5347bd1453e4e5159f3528a4893a274d6244755894b4cc3e91f457bd244ae4a3de8a28a733549d0c68f13a6a91e950cf6a93a47bde921273727cabb3e6b69289332663fcc539535452629c8f7a2cac578f74f86aac4f76792716631925454ce5f353295712fa4ccc1d52a7b9628f23e3de5745049ac4cd938cf27cc324cbb7b89f9988f81cde8309)))))
(br 65
(br 130
(k 9 14 0x28228aa9c1e62892642ed3245ce445e7a4c86111e18c9f2dcfe9915ea7a5ea713531a2cc39c9452654f0fec307f4c94e4587f61cd423e4a8fa9f538cc6c0bb8bcc44ed051254ca28a2c9cbb8bcc5014c94f132928f21769929d27539cc3c1770f4c9120b12651f699885293e5313e8b29c22ca7478934f99e5b1169113a478939b9ab0f9c814eb13c9136929eabb3c5293a27ccf4584e912409275333d4e6d16e2f95e4789d67a46330311b9e89152d2743c22517570cf5da1f451163f91e8790f5da7427ab3a588bab93d27ec627eb643e871b9a824cda812249155c3f88f48a6e2de34a464a9192324e3ebb2ae6591e1fd272711ea2c6cbe91b9aa4623c4798d270fa98892444596ebb2c32707f23c9f4596ea28ada87699ac6c46e7a2de822d6612ee8a53d639ac3e2e2244fa544f99e9d12629c9b27d1222d3a6d1665d96e2dcbe478d523d5e67a460709)
(br 140
(k 8 14 0x24688aed1511e8f93f1b0c35481f465a289db4cd5770f29259a2e5bd1fa999e1363552647abc3aaed621170d8a9352cc8fd4e3614a3c8b324ca52dd231f23c24cda48abc5bb3e0629ca92748f13aa504cda4cf2ce6a8b8b724ea6bb067a9d0254ca9b5526529e46a84f19d0229aa2d4ca6c5d03b584e8cabb1868f9aac61f4b09155c33dab3357855d9e8b8a89f30c8b112a889f2bc8baec463633c30c8b67d5d4d18645a3619e7d93ca94ed245366e5445bd35aa5454d54c5e1f2f15e275762cc9d8788b47d0f2bc44a7e360ea44d5cbb26b3310e5b88b4f88957c6c2be3616244a4c996a8932ed3b0fa98911e47da2454d4e4ca231b868499231f032a249d2d8da9f1aa99abc265ab0f1aa4eb3e06cd)
(k 9 16 0xafb4cc511057a670da09524cc9508f57976b113e45858a3d76514914cd5e79a4c5422e6226711978a72a454abd9afd15e4f92f45858aecaf12a5895e9f16e2dd2a2671197a2e9219ebb2bc204409955f25a9c245494a479aa4e92a2a49d6691d1094ecd56212a588bb888d254d242bca74093a5241fa37535884ecd59b092725258623cd54c93516e3549d9ad2e12246a9a2e9ac25620aba87099aa759b692893316c8b40c45a2f4505999c18612af4a833c2562166672bd9b5309914a57986594a8a2a650958a3c5d56297a721ec87448cd0b230ac53248c459673554c7ea5f1784a768229ca918c8b2cc11280a2c614c8b384a544c95284cf42cc8b4c829c9d2ea2cb384a7254cbc2a5862ec1ea8aa9318bb27566b113d4d60213b27162bb0b15da64a9988a0a7a8113750e96a7cd6131713d80a6235673030ce49480a133d5d939177094a93d4d44c8af54c441844f4d95248c8dcd5770958911089a0c253966d4cca15229b6b58cc498a722a5ab0308f2053d103259c88daeca915e53b3424d5e5991b5dac6235309ea957653852d26a9222b147857984a922a54cf45995e539534b12626952b140d24f30f)))
(k 9 18 0x264a91522a52f15e54b35fa22e9b12a8b11ec387cc4548735798e334a9878a97bc445899a25ea727c868cf2bc9f95a6c99a4686aa62ee568f7bc6422c50e4a93b1eba0ce3e91e40a8f3328a57c8c732eca0a5e50622a3a2c1628f63976c3958810af4d8e6335171125699c64458c72ec9fa388b40c945dc8ea709095a4e91da5ee2bca781a365a44882da468fb498f039886594f451666195349d44a9c6c4deba29c4f94f53ceca1c94408a75292737a8c0e3214e4f849d7d4b48d664652324e91926a7a989929e5624cc363bdc48d862ce1a52d23a9c6c6a88f498a727eae1aa47a644991ec326e8b2c2a5926a73689913e5799e8b488c324d8f039c8d5204ff13927353409fea7056a4418e369907d264d131a54fe11b3ea950e4441f4958da94ff4594e54d110872347aec31d4e48c58c0d1ecb13d2c532236a54a8ff5388da9d0e46cc711b3fcc79c9f4a90c73fe7288ab5162b452496b147b0c9c8689ec87888af1394a9fc8708753a2d0207f9ca55aa1224a9867f0b14c94e877facc446929baa6515535385266e4e6a6af4a895a06af2a4b151453d4d1e28625c64a6a9311116598614465681ce4928a79c8b129e23537f89ea4b5319a4dd5181899a4b4b336a71911e2a67d2555e0b3250c633a5567396a895196a52c447aa43e84a912615787d5894d4c46149ca6a6303206a9ce54e22e61a248f11e65a9d536963a4e1e1cc31cbb31863a2499398c761a9c3998e2c42c646f71ff0f5d86d31d0f61a3c1eec363a7c15f4313f338a8af445fa52e1e2970f63a2c2bc57b462a19aaf7e84aea6af2468c951548a2c66568f0b63988a96d1e9f7b91923229c8fa4db45488f5d99a29c54a3e235387a4df679))))))
(br 106
(br 140
(k 9 15 0x5faec4cabc57a042ec97438972ec5da756225c57a0d9aa91175f9053341850a3eafd5e4d5494b8a792eb14149ab343eafd76b313a549f6414b14b97ec70c32ed3a668bf12e5fc945fa3e97a0c7fa3e97a9c979114b82ecda992757f49598994cc4197e538bf99a6cc313330e5e668a78297e8b292102972650625c27289418634bd3d4eb38685fa944cd4a8725e631253c8c6b30f243a0ac363c6c5f8a5618bf29c8314ec3408368bb4ea1cb1112cd0b15d94d4998614e8966cac5d90661c5d5213550a5684939928b153a4c4991e5388754b0d8e2fc7919a0da24d9a799294f2b1025bc5c4bc4bac4cd2fcc62c4cd13a3eafd773559c3c14a59204529b47faa63a09a812a49c9b69a2661a31e5a2cca9152a11fe1d46d3fd52791528f13a4999ea508336a5a4cc6d43cc7a9844cd4529b436aa6d2294a167d650e25a9324a2ccc21258eaa6d267a5c5d9664788145d5e6788f33cb62aea92061e835885b1424eb1c225364c92520d3a6d828599367916649a84499163685996f5754a0d9a31c8118e5da3c5089d5ba2c4e90236836a1463a761211e9313a529b4b5acc5993667a06662754f1030f45db42656645c40b1d361030f4593c24cb313a50a2e9e22cc7204529515653a6d92bfd7f03)
(br 130
(k 9 13 0x2cc86a64515322661a54453da5a263bdc4a8b353986255322ec2dd0a66976b32662e0c3539668923a96a65a30f04ada4c712a4881be7aa7448bf1bd32d18d84192a6196717132d187c042d8af2dcda18c2bcde93176c3878274c34a89d9294f0f598b314e29d66890c324d4ef714e61837a9c891127f59c6e1a2bca724a43d4e9324a53acc46c9d53942c363848c9d5712257cdc2544ac3d6657d3c24c49accb74a9421bc974ec9425437acc9d8783786f87accbc89537abc4dd7649afcda9916e43d665081be1eb74ab0e073908f49c61c3d4e5b849e5a93578972757613a5d9434bc3d660b393d3445966cd0af29d5d368b32ed3b45106106bb30d2a14e4a9bd672d8b899081255229d04c92293276866d12a2bc5896e954889b2cc4ac754a9224cabcdb2d09d48862abcaba6eb736ce60624ca71864995e06fa69356695126b10954989717f474e5669d638598935794f4d1574d94e15e6d488fb12b4994e614a8832cc5da1ea744cb5a309)
(br 80
(k 9 16 0x12d87b44879eec7099b34fd07e99b3541c3d666382ce1e871faf768a248781fd0f31a559a43c30c9e39b444aacdfa9912d438b330c93061927674f468d663a4ea1e1e24c63b0c8f10e21c499d5a29d7b99a24c8709330dee69106499862ccc343895a4dee757eaa44dd0f4591b3f43f66b0f5984392661cdc9a92661c3d8e15d274cdacc942bb591666190f45da4b24acf44c90fac97f3581c040f27e99b0f59887c74619f6fd6381d4cf3edef5d3f5a21514392b0f0c363bdc24cea4aa6e3ddf6fd1273dc95c3d26cd54c4424c33d16c387818d870f3dc49b347b84eb0e1f2b5491b19a12a7995c3d661165b2447f093a989395bdc1fca7275661ee8321c43cac4ea2d870f68831a6c68a4a4de6659a1c4766e0ba6f1e47d87a4c97a6e5348710f35879357bb0d8e21e63264cf13a33c9131e5a4745492540587591a33d87a1c63a1e30d9e4ec43d528733d3a95246f70876396633d161bc4a9e47d49afe0739)
(br 95
(k 9 15 0x10633527392720b14d977494e66652449ce5f646cfd4b45793318d77394ca541269957a2c5d8654c84caec5793a4ca2e02266af0631ed2abb84c5c43c4d9264c923127539cbdd4a18c9ca96429ec96a64445253f4f22665a93578458ea31a4c3c893b4a5a99099b489996a7576d109c8c621c6399a953649c87ce5092228090f29672790b184cb526c70da4e8798e9271e44ca465a274a51166509d24516122529a445c76d34927a992d22c6ba6685a69f338e88b254d19e9e6020da990914981b4c637aec934cabc0998798d06438910a6790914ccb5260359b6d296c9536a50d149916b79c89d1494e98e49ccf48cd43e8da22f4b50c31d63379ada44c9626515e4a93a588ca1265bc9ccf48cb613030c7819fa2149d8489724c4b926691364bac48b8ea9d2720e47b84a541fd094292e4e5094e93924a52d231ee6b094a93926b094c946d226c2ecb184a541b6728489cd353d8783d9063acc5fa99329253f51104cb44959e8d10f6959293d878ba344952664701136498634a85d9b436c0c2eda30f4cce4f20b268d2424da24a93b390439852a0ca30a55624ec244e90f0eafd21aff988589945d9ee12206612742693b0f9ca665ab3)
(br 125
(k 8 14 0x21f2d1fa8790f3f5326507987c4429cb72ec930635db0e1e7bce424cc38789b5896e4b4655dc244b4cd84909445fa1fa6f11e37a6c937b831a2c968f29312ec387aa424d529c8bb0cb27445fa2561765f31ce498a92b1063afa5ea7063328634ae724ec9798e22a97bc3412abb30c2dcbb4a896ac5528387c5c6196e4b4655d8b72ee1208baa506b70992dd2abb87931257390de61aa433e4624e56bb7bb441e54a29c7b29536131424ea950fe9b1eea51094a8657ba9d86c7)
(k 9 16 0xf28490995a544e4c68d9ee3361229d2b4992b424f761aa44a92530c9933e0225613030ea4c86330c37a5e7fa6a86a66362af01818b11329d33612b30c31328b8683354e93236c35491b11243532fd598932ccc363a0607f8daa426636b312a48c0c9294e0fe53cf49d27a8961b1e722bc8fa4e67aec95aa447caf4ac0c93a3e3f65eb30ea439279788925eb358b1e132d10242496a6496a2421cb1334ca815984cd664b58689058cb4c625a635992d61c252a0d29ca236919429e72226132d2d2334fd3290996acc425394452ac35492324c5394ac3063538a561b1c10e9561aa4254b153480a1e122555229d0144897962a7495014cace6a112872549a92b018184c92d43b0c968f74f5763dd3d088cf5fa654b58663099445095dd4c30c994aa2c53e1213a4252a3db489918c84aec4c912fd32a5ab31522a4c621c991324a98d764ec9933d1627499598871323d96e4b50e7baeea6d1099428952c57625b3d25ab154899809374bd31297354b6131724a1a3699e89527b250a92250e0c228cf4894ac744967a650ac9ae4a1ada32d9cc0d0618e57959265666d166cd15e30d1712381d65662cda33d12a54a4a5991612a225533d959a3111324f4875498e2545da6566126950a69329549abc1333d2b32d3352661aa4928999866325a994aace5620c49a54c5047a64cf4586312a9949abc2263a2ecc3224afcf65aa910e0de3ecf51d4b532b381ce4f30f))))))
(br 88
(br 99
(k 9 18 0x11713d3793f4d81a9c5288f46c4f86f47c0e322549d84c14318849cd33378455094a9cd5e18d3e10a549bc3eaa625b433298c88909379cd1efb0891f5224e92a1253fd0f37c0ca993743e0643d126353919424871ec57cb61252dd7c4652daca0aa6a4b372b30f3d9412331d24a87d3484c14df0328e8890e379cc448a54750d8c87d206126347ad444854a934d4753d5394a5051729d8a14d80d24fa1254794e13a6f81c644ec260a4cc714244258a890f28c8ba869124354a2132f62a9d2e1f48ba82968c51f4f35925a8b89d1f6821f51734871294c51f4f3492669287b84d86a149d478a51259da0a8ba74e254d2f1ef43494fb190814e86f282829852a49c7bc94fb095fa4c14f3d14f4d4747d498849be0a4c43fe626f29d0506fa4a02a0a4a53c3c3c93a0df490f32556c641126356c252e404268fa0c7412cd244b9267910d43aa41ef253ec644a93a3ec257eb30892947d4991e2147ba7457d2b091e60a113570ca8c889878732b49d84a3df608ea0a6f4e84b51d1cc654a8f5a9051671947cff14e4492d548952252d11eb5a488f2263315119479014663e7fc0c4e92f5392a18c524c6b54787dc74498fb504b631cf5130f0ba5352d4149a4782691e955a88f4ec252ec3)
(br 89
(k 9 14 0x3dd032042e8fa66c6c819ee265761946129d9a176932447f3ec3423653e666f5da7486a2a13e88d14ff7b8ff55e062a4991e47fda486c45018d91b8484ca750d24e8fc6c5266681a36ff2367fc044ec265a3347ba06ff19a56c6c8d86f5da74308afa9f3346e230d8ca5c1066f29d12275451454cc35ee818418df1b808869fc41d150346e321ee5dd143f8de2ec911fd069d1354b8cd26a9d41c6e13052364243dc6d764648c90d27662994245693b257b86310e6713a8d832a65198683ca1dfe9709ac94de7fa1a8daee6622e3ed247b90d276069920613b257b977190f72ed3a25cbb8dc25222750d13b0910d31bdc3c86f5dc6cfebf06741882cf4cd4b8cd2b4f21fc3199c669e6a64d42a4c63c9fc5f8f20fb35328debb0515351d4b52a568cd19a811966a978d8bb2924a885309492563a232615699a9723a28acd475524744750e7d12e43ab692797f88baa50122f091063795746d2f49084cd4f610735524a937aed3b0f)
(br 129
(k 9 18 0x7323a3ea3c9d4342951e3299a4e8cd9a84ed17428fa8f274a78ea9aa923aa694a22a8babcfa4e99e8121a4e90224cb72051e21a6693aab9842a49bd35353288547da53e13e9d6796ca699e9107f99c54a3e66b48ad2764a5a63627a6523d1b276022d34d55d1b8491b3fc5666e7fccc84a465a2050d53c86abc8f27ccf0ff2a6d26796c918ca5cb48cb33d6919e8109b20d0267a463227491041c6cb62dc6f48a543349d4188348a06130507d4d92624b4f0fb374789f8d892aa5fe3fc8121b6b0b68a9fe455412bc79a6a3c45d3e2553a505027fd0c338f7434c51f51e1f49d9286f18d190b69fa1a6c19d328490d274194de8f3fd52bb999414149319f1920a6792709212951269f48afc30c6f4e9fe448ff4c89e89996a3c9d80833b0c6f2dccb0fa1e453c663a22498aa72332e5a8f2b2668794663aff05fa1c8f1bcb632cce30d2e9d54949224669950518a668cd4d88f6193d335967915a5f498a669ddd63a2eb53a6c65030f28692a3680a328491b404a6c64b2224991254dcb35913301137a6a4b19ae8ab84d1f69a4b43ed351da9a3c9d25a4669a4b63b1ba491b14d55d6f1986899405090aca12af8d98d2a23c23e7fc6d2e438994251e956188719e4ca3c1bca6c8d1f09073539592255e4795d8c831abc8f84a0596b5)
(br 84
(k 8 14 0x55e9aaf13abb4541ccfa30cbb27d3a66c6c274fef704c8c67f444214a53fd36364449bd353526a0c75188ccdef0d1771713a6692323333868466670d318f742457e3333958c52949d4992d2127ba748cc352b61a5c8490d0ff238d9ee3dc9f09b996228cc343fc5e663fc652669d22a8dc5c456670d5dafc45d3346432c462a1338c89da675188c35ee1765b13a7f1767584bec5d86693a1f45f13c65109524de3dcbe9d5dd4d063349d3fd263fc654b47d043a0c9e9d6188f1944791932cb426cbb2fc41aa6af329f4cd3185b32cbb0fa6688f969766598c1e4ff968792059a4ea4c4dcca3e8ff968974eb0e562051b2eccb25a4b42ecde5bd34ca53c0fabb37b2d1e29b19408bb32d3a8309a94a833288340852a0d3ac3131968418f3318e9024ea4e2f0f)
(k 9 14 0x1f630d6af746c7bc444cc8ad057e3ddf60c6f746c7bb2c8d9eec35ad2457a9a2fccb30e362675d45461927670fb0c733498636197c3ecb565a3624cc39ba5655c42a1ccf99d45ef1915e938b54163624c32cc35ad24418ca186ad334f230d6b59879351069d5340c29330e965bea31d8c8a693b0f0fe5787f0baaf49afc5790f41c144e986b584c5c7b91b45e5a5042ee37175f90d4b45061af77d827586970932ed7e4b50717878f71876754c8d98c659872b0c3878c38dc5d6a3dc4b5f64f2ec828f77d85265e9b236c35a98c8284bb0e1e19486bdc88a2a96c3c32aedf61cc4d21e635acac7d857ad6362de8110a5dc6e1f174480f7175dafc398c62b2738bad4a09f6828c318d6a2d656f7127479762ec5dc6c5da3e2f0f4c89698c31aec2761ec30ea24cc323cbb9b8652eea6fb0c626ea998d9661ad4618af39849abc2bce72d2b4c61bc9330d1e28a87d0d77051694d48dd667a969270cabba6887a4c87b2c5da4e4b4a9d361e8d90f2ed3a838289d21e93a4c41c6c8daed7e27aa6c6c7324e87b2c87b0d6b1784a541e4fe4b9170accce5a3ecf221a9b5ad2457897cce1b198a89713a20441a74fe127053ecb539c9c31a2e9a8b53988b934b533502af848a52b4cd1330d45c5299a3363245e13052fc578b616f2d414e62644cc4439c661ab521a21b1926b0982b2e362d5331f64756a19b052fe6a16a66a645fd2420d9b1986a6c435095f89d42499c35f618c5295a668a786d36324644e99b0982a4dee9f)))))
(br 103
(br 129
(k 8 13 0x43cbf17f19068aed7e4e8972fca17f86d3fc3686d5da76322850d14e4b942ff1761fa23e72bf45a74d31d0fa2fcda2dca116e5dafc2dd16b517e0bb4d3f56a81a98bb25c7bad45b9414d448c7e9be82d12326d5dafd3a4647e976bf29a32e82b5868a708f5ab2c5f9a24aaec508955a8b512ab75fa2dfe9916a3de325f8a5ad51913940c3c7b97ebb1ee15e815ab2ea623c4baeccb05acc45ace45396f19a5a2dfe4b461906659eeb519641c6443906bf86a94aca322d61214e529b4ad9c86d2d5962b42695a9121224b279c9b429516b510a4a89ca9c9ca84da30d5b61478409a4b7c3c494aecd4b5458b5409254d4da2bb35abc6429ea5a2cb592822c6d47cd6af0916a879764582dcdb571a436aeec3394e931045cd6af1905fa2c1bd16b593ce61b05)
(k 9 14 0x1424dd2e48c4b907278297f09246828838c9335f9192329728586f71230f266ccc9bb0e2a48d3330e1223c81275ee26c3dd3610c995dc8c4787529452bddfe2bcf713957c3c87b2d02631119b9765645692e8119620672ff20a9d87b0d2b2b17e2d47911e2ed3abf33532464ae9e54a0bb4ec3c618b53991e30d3b098283c99a5fccd274f90f13b052947e85da0cc387a652a454fd16a196af20e0a5fc246583c94c99905a998d3609e84a4e8ad342fd4a9d3f50629c951e5870f40c5c888792ec53ce60a16a2fe83390792fe67198a893a944d57e9904f917335f8418a52048926517337dc45fa0c39cc144cc7da0cc39ca9430d6a9914a2d45aaa6296671965859e33334d8b516b1961a045f852a0df641452c648cad5869f7bc344449ca95ee54d6e13e75414a522ea9a0452c355e44509222204a599c544e8a540c3d16132409173fafc2dc7f5f8733160b271323f5025088582abc4c9094360a2754223c27a645f9433952bdc4d50650535416a61423cc75fe272a54ec3d3613a3fc41a754b0f2724e53ef76184a89582abc7ba1e5fa6484932479153ddfea10458ac969565499abf506bf4ca7576d1))
(br 97
(br 130
(k 9 15 0x1394acac9cc3486b4407323c7f8ba54d15d84acacd169c2414b3715750e3252a753e1b5a20ff394661af71090c22e6b8acb379ece51e12e5dc242ece53a15a52a3c5da7427412cf28facad2274659595aa3e12958b9355985d92d4289952a3da30f0d3568c61b51e1b47f0fe694654a2b49d425195982ee7a5d0734cadc5a4da5a52aa50839a9351425a8a75b9b49791e52e1e3fa567b098b84f53a22cc216b5b44cbc295164fcdc52d3c1fca319868a72244f6ba990993fa942dc6f1424d91753974176b228a567b0968c6c4f94a47d4f4a89f254a58688fcf4ad13d84c6c8f08fa7a3e4f9094aa76ae5a48d823d6f3d9bc2446e9e0f29f55e6f393683786d47a2443852a2cde4f90926f3947a756a0db3925a15a4cd86622e2b29b44a8da56d86728f0da4c836cde729d87c0c4b8971bd2634424c5d689e443cd3390bb1953847a0e930b33a93f590f3392d66891f094a9092d63f9094e51e690694b92f37acd3a1a4509394252a424694e9bc13471405365092a5d5a90f4644352b37ab211e699ace44e8c2284819bceb095690310a4591f0f46c81a027908597892a155723e064dd2f4d6371908f8188524c7f7b8b593f378d829cdb1b979374d52b87ce54ac7)
(br 136
(k 9 15 0xc714a4cb4c0a59b99552294b563c3c87854c3e5634d0f09f698992161f1b688fd1525a94b0f639e43585d6396a7d8a7698b514e5d8790d0f2c70c72930f35a0463a9446d6643cd3688d386856a2443d15428ad44a9d8e5d9d91948c8ca471b152689fad311b0caa93467a2a5fb0f4ccbc6898e21b1b918ad8c91b4342266ec75a8c75bc1a3374354e5aa7c538a72a4fa5acbda615a810fda4853d2636b33445a95ac787a1c95a1a2258e1765358f091a26390d5ac6e6e2ed0916a68a1b1b918a69fa84b1df646c264f2ff12e2a4ca50cd414a7f2ecc62947ea6516214a9b3b440b52867a3ece4bb4c8176b254d34ca25d02264226725dd35ff2b0b5296a2ac837a24a52069a1fa689750ec787a547f88cc6d0646c3e87d8cbfd2e48d0f46d6a27c25cca5091b59c3c10a9720d66294ad4fc647f8ad2953ed39a8529426314a26685294a12ea7c9b83c9433d87c6c27da6ff688890c64fcdc4fa5efb13e294892a4549129f97b4c2a3374084098c9f44831a049f438832d533198689ba248510a5687f215363ed0f4a8d3498fb34cb544d3427d6a20e9f7d897a7c93698a4a6c9387cec509a626e9b284955aa1d8ef7)
(br 82
(k 9 14 0x11b43c2666a86b4c2666a1069d2031b8b89cb4e1a8b09908399ce5a61069d87b4424c80a2e721267d8cb1c8790d25ad1698d36391540c4dd5223da30f096b453221a8354b4c4f91e879a65ab1e7a6b1fe15240c3c29e1f1b8b94d55c40a033d05f4591f4b93f1b1323abfe065250114e5363280901a4944809d4459271714e808ea43cfd30cbc1b54e9c91743e033d639e42b23aaa65a11e7fc0caca2e4c836c0e731b25aa0a72c75089945c688b49fa96d662f1b29a8b8a93ab1ca088bc6cc7ac8639e69218c999c984265392048f9b8d10a9ac86523ed3178d8a94e58f3d8792d50463aa42a4c623c7f4ccc41fd8e18d3b264c2434c75343fa667b39698bb13986b4c115a69ff39959598bc3c4b51543e6222a7f9cb1df69513231c2863646e0646da246c1d6ba7963d6440cf210f32cd50d41aa468a1a16aff81a666213a9f13f351a70d08ebfd4269c0c4950d7d8434a2936989b29c9350b1e721329d13aa6a7c204de8d8817f93f0307fa68851fc83318b51fd330d03390242a6cc626c93a6b1e32f7)
(br 76
(k 9 17 0x40c5c7fc0c9ea3ad110222dfe46cff8eaa422e367facc4d50d8d89f13ab3435ee2829d0fa7ea5a3293a4589d59cd47ea5a214bb4ea3a274651fa2cc8b4eda497cb66ad11761950a2dca92ed2a21d3b1787a0c3dd035388c9f5520f2436323fe5b1b1fe3fe32f73f48d9fe1357bbf53b0f59a5c0ca86aedfa254548bb4ac5c5b976d18788cc35eefb13e3dc879eeff0f79ac6d6643c7f9f4fd1377b9b60627b1b3f44f50b0f3dda214e45c6d0f04fcdd238d91f030e6f70738f91b8789322dfe21e6d0ea368e6fd47aed2aa110618cfa4a87d2565a18c8b3284ea1c41bdc36a5a9512afd4f843d4553aa47da7a9ba56561f51d2748d91e285fe13e4391f1bb4850a5a8f8088f849b44a9379ec3c23e360c2957fbf60623b0f13d3e8db2d11e7b91d878951765b37092bde9a8e8a09d5faff039cf52b1b032cd65a0e64b4d6a7a0a75a2d321ea2a3607f4ab4c4e52b0f9588f1fc4e96e215030f46e2e21e4f91f3713e47c6c7bbfe060fe8ec6d033de1ab5)
(k 8 15 0x7509d418a932c3c14e87a0b4ca6a2e43c5493ad343856a7d4d21c637bc6418efb16663a5c7ba85120919a70347a361fb412cd8e9511b43e2e11e958183ed2aa712aa12b58f5908d98e955396631d5b490acb4d0f53b44f234c879e422e838790f3ddf652c4192321d2f59968c723643cfb7f90f12efb63d64f21ff1b31d0f1663fe061e49563d2c8dcf47ea1e7f90f3ed8ef70da46d373fe663fc9d878f72549ba1e8763d65433114252e5a31c81cf5a701548599530f11e2a5ff030ff59a06f78c88a87bbec4192f0f448d318e7bbee73410a4c3d6646d4e20663ce443e7a8bc6c87acd2a4e48b98440e72d3272fb569e418dee27c953c88da0687a1cf744852e92c740e72b522e45cc7438ff23c87818878569e58e5adfc31d364e93f5712e4e94ea699c268c6cb7bc65031d)))))
(br 91
(br 130
(k 9 15 0x49a2c9caccbb0834cb4423e9980939959a25053986840cacd114e4f96a40c34a289d808a72565668a64a284ad16560954594e91112b586ce64ed310619a838c85388941c65a634c419a7198688b1324f8bb4aa0e2e1fc7324e29c39a661b3921b195981767a1fe5a9968c6c29c4ca54499a627567399582ed2a40a0c40a4c2149d4cace2e08f9699a9968c3c13a7346d1e6985ae7a66c6c8da1e9d598579a6810951b5a68f16624cb3879769d9585d9cc2ed2a4dd275fa4c3a8a1aecba4f8da1768f4a9028309d8781bd4f3d8dace2e1168b9b424c8b3689311683408bb49d572d4e7370ea112cd9a8ae93e8ba0c36acc4092a4fb4e7b1b68c248690d9890d091c3c9db08cd4b66e16b2786cc53228657c6d0d2364e86f86846d0db4aae6f3690d5a89913a912d57f2705fc9d22133253688f5acdc24e6f0f9c95122e27c8122e6f5d06d8d84cd1e1b690a723cda2653e08f4353736a9c2ecdb25bfd5c8d8b7a6f5d4e95d5355786ad6320ea9155ca394793aae6d0a12bc66a7a816897655cb5099aea9a5aaae6d47cdc938a1cd53913793d34da55d9a2149512a750813450a5a8752ed2a5d05a9068b34e3e5797e6d9ec6c5f8bf0de5fc9d2216f3689947a2d6a23c8baba761303)
(br 76
(k 9 14 0x435a2bf09d1173fa3d7e5096a2d55e25577090937d85062e86916931414eacd7e24d5e1ff531273715345d0d41bed76fd17639866a7c8c97e8b22ebb418a11194eafd671b176458a71945d91d236a9bf52d45b445f8bb6895208f988ce5d9952a2fc6740c5d064ac4a93a2fd03174985fd4c9d12a344951d47ea757e8b59c3c668a50ca953361e43cfd12620d76955081946d45a556a11e33a6c93075275350eaff968ff43c3aa46321a49d5a89bb149d13b3929b0132847a74879377e9d6828b5fc0c36896dacfa46cff26941116bf4e87f93b414b5fa43c6697e1b6363361f690fa43d3a1b487a757e66c64848cd254c24ea032d12a20c41dad9a282cd7ea7c5f89797f1b1015fa5e9db589d1fe4e984737eace6a43c8f832aa61f3d09d54a124ddfb2f3340fda096a6b409091bc5aa5a6b47a56564042d4fdaca7b3706d479024e9379ec3c92bfc408831be364788b126677fa5420e3209bcc5fa8b4e8811b526bf08b106812568221ea720e32cd819373344a99b575a45059a5f86d4791d7fc0c23e7a1034166c3c5093db4c6c1ce228091da08a11947fd052a1ff4166bf48086b2fc32a56a6194739b8335228317e7f1cc398da4f4fe6b8dcb5a2d3)
(k 9 14 0x849097ea54cd2368790f190689fd662a509938b38790946606bf0ca12a669fb0921e8229c539f49d8cb4c8796a054b4d03479a33b142549414ec5d7e1521fb034eafc0fa68cb5522a48b4eb4c34d3a599a2a110334da2b5438fd045d5e9541c3c10f394eafc4e8a72750ed3045d3abf87c642550621e064ec4ea1da6b5408439521530f4aa32831038cb4c7e8fd549a23fc499665dcc4819a687d652aa10fd4f88b34cb340d3a40d421670f40e3211b3facc96a328b34d52bf3ac742a61e698d15a8fd15268c3c59c6c54b4d7e3449109169a7ca96682ee1e69942a92cc425156986999aff87b450e2127e92a3459afb09524c8b5fc9d1b15226da2254cd2fd670f17e66887a9d0ed34087d9a69f1764f4872fccd69aa46982a57e50c3c50b4dfab312a4545d907091070f7d88daa57e19a9f19ab48caa969849a12952fd42d13ac448782852abb918a48751035387a36d122a7e91b2ee7643c3493a1e8d8955dc5d061d5392a4a10b58f8b57f89d1fe4ecc48187a1c43a2e45c872053abf819392fc951a24a9fcbb12a689526b21a689394a8953449d5fcec206bf8c94912aa9689d4506069c91514e8b17e7fa1f038c88d8ff96da4818d196d5c9584acd69d929a30f54a1da6a5)))
(br 123
(k 8 13 0xcb24cd317665a1e2065a4d14ccc69b5f96969aa428481da66a2a45ac0e3a9909334d8e6890317e69b4533412d254e1e54c9d18e612ec8198e68932935f863a071d5089f123031338ec34359264353ed108792b1da73909334e6a09332d33355489316a32d0ed3868284de6594e2bb4392a4c4952632d0ed363853cd541272a0d7c538b5a98929b4c7282b530a1c3e94e5a8499f4a72d6a74d1750db69a686daea6607191a2639965d9192a492b1caeb450d32cbb3186898ebf18f0f0a763c65260c72515d47b2c5aa4a9f08f5a93799c345a99692b1c92b45a711)
(k 9 15 0x31cfd46c659764acc749c3c9ca828cc0c2a49998a728c899a0a22d3049a2cfd14d45b4e1a68875264d306d3454e9314115c93288c54ca6e0634c29e82505354ed4d288ea936389328449b4c4d976498936998429b395262afb4a90d3445aa6643ca0c6526c710f5388cd0d26274465398e94355d39a098537031162a4950be4aa2e1a6886897c71256062b739283494658ed343d2c1a28693e2d50f63ccc3452b87c8d3631d9625cc70fb548a6cd58f0f4987d9fa970c2889f69f09fa0a22a68614450f0d34421e8210f413086b88b1da72f0633461e21c7504ece4a925aa0a234943ccc87901525159998d8e06f9ca325118c9ca32872648e863266628cb14758188ca7213f194e4d12668643d1e4bc0c929a23454144692141a1c0c92c3e7215d1b687258cb1d2624c8798c3192354d0ea912e438429333125c928619c9fa8733a37035d9392d296a6623e1ea904fa9b333ee924aa32283332d6730d16a535322d24dd325ad349da6e9ac963210f8ec94992d6720fd30a3e83030ea1ec634b8a927492ce5194384e4fa30d0526c709d4ca825a481a2b41a489f0d68724e72d113354a1a23c8724da21d49724a8724a9363c45a6bf)))))))))
(br 127
(br 105
(br 94
(br 128
(br 144
(k 9 14 0xa9264548bb509a51d1762ed1e1f4a14993b45be411f2555e7665816da2898da7c5a89da3c25e36894f91d14b47be53a24a5a89761c6c30e968b2669294b61aed4227cf91f29da2cc3548cb27e9b11d24d16689874b0874d92e1a3474f89726d871b08ea2d2e668f947577330a12a4ae49469224a9112d14f9257ccec3f690a12d60e296aba7e9b09930eae264c383aec4c96acb918f947430d1d5dd5c22d862aaa17cc1e661425716e65aae9f09792be676264bb21c548c350a5c6391d9fa6c272713f8d144a7e364b0c39c9574fc264c3346735b4d8992d59622c992d4d130e9656c83907ada6c2d63a7c9874b998a92845495c5b91e4664aab9969f19699aba92be6761a299854c96ca690da5a8896895b4c8cd99a7c988a999c744f8894b936c38d9dc1a48927699278c304da1d121129b30d32b5a58912542d53645a84459964d89b39a641365550a4c195327c8c32baaaa6a82a2cd29d23661a0a9a8c31862bad6ca32c9b22eba8909d25499599ae720de4aacc349224a8cb46d129f2859a24a1f5331906b4793647c57266cd1ad1665116a15489920b392ba2660a99c949b9191bc654ca4a27482a65a22858699d5c4d86f4e8c3508875483f90f5b04ea1c7f1b4739faba574cc6d7753)
(k 8 12 0x44ad43e5425accc638c35ad2c3e5425aa5468a4a3e666cd262176c322af94a892aec4c8b52a69930e4739829334959b0f1325a830a7454e66a126457539a988931c44c567eb5ac94909f329424cd1d5ad642d6ba994a827632244b51fd332516a3498616a91186892b8aad4c5a861dbd7b5dcff5d4cce60a1339c9a44cd0e2851f530916895599a7d9b1b11513e63ce430d3b9c89b68977358f8c32d482cd44ccd24153e0eea161ce6462a4509a42d95d133054da7c4cd354d976c3928575335309991a7c286a5cd536c38c86196b3704dc967f231322a2a154cce3af7))
(br 123
(k 8 13 0x91c5421e3fa6cbb6184fcccd130e3e43c5720a9f07d1fd365d93ac39284fc94a2a1ed10fe63a1ec38a89d29e48e4b050d65d9e413b254d976a18ece42652f5992e08f14d3e5b9d861cdc476d230e932327254ccc479521128f4fa5f3b4d93b0d19ba4626c8f9d9a491c7424c979b95791b0c264d147d4d7612d1d11f5324a4556b3b65c842bb499784c8f2611d4264c29f30e4a1265a945575332f65849b2c47aec132cb4984954930a1c6f4dcbc4d96a1e4a48c2896886192a7e7627c5992e6b0a92693744937153252d34930a6e671112e4c96a6184d09f9bad4a5881918671fe6e24d51274891fc7738b0c24e5e1fc7d618c34fe065948e9869d45647254d84c92581a471d1335311249833a247d4bb0d7650c4e837cbd36b523a97a659719)
(br 93
(k 9 16 0x4c48799a1e60b252731b1a2998937d89da37252373354c849b88294790cee4a7dc642368aa1c87c16622668733492c167226ad14cc9aa2c2a50f650fa1e47d4b94b4592c8f90346e8e5b5359984b91e41d174f27725142d11424e87d22d368dccecb690285164dcceb2fb909a449499a0b1b9c8cd416224dd1f24b518c93f4dc549124c835ade6f1f0a168835cddf61e49faa64b510792862223c871fe3733908993ec4fe0687c94494509e4a9a8c849c939928ac95325a8c6c6688f9083fc8637332b8495338dce421e364960b311258d8d12629bbec328f246d4282c96a20ce8b1327f2364164a6f2de3e23c871fe672134d4c688e245533464fa1f6a99e52a54515232fd2a69ccce9614254cf2459334f0a9a5542d126efb2aa5083ad5c4ac6c50ce4f33390868a4b3f2b73982c7424c3ca2c8ca5ca907554926ad1261d52ea10e21c4993f951454fa9b067ab8972665f83a36890d2448fb444f20e2514e85317c9293d428f90847a74ad2260a063ac9333111b23ea623df7210f223d4282ce52ac31159292591825c8f7dcfc32e9e4664b3b908cd08f3c92b151365095713b073886741d2a1375f92c8666f9)
(k 9 15 0x8ea37592b246d1d9c9f2951f29ccbccd11bac92622c9f2cc9b31c3590e3b98e2b142939c8f9142b48ef5924d2e56493668479167111f691074586f4d994a154c84254961329ca36b3359052b254c84954d95746539232fd13209581bf4d1ac84f285532145841499abcc5390e24ac6c9785f1664d8965b93e95ac8cd099a9cbe322ba8b26c6b88bf4258b32dcd62b6c327c712542de6e7d18e5b99c4bd073caa51619c54934549c433a553721448509e43c99b1115d264c3a599b1905bd2e629cc0c25f4b62c1bc5717e222a56952e0e5b955414a133d6d1656c97d2cd641c4c9a2674dc85271f08b21c771a44a99b439c82ba04518c91908b43a855211661a8422c8734ad49299623c8b3889f3bc66b221c954644592a494d118e8b43a85f221ccd1961373b4cefe4ce724ce0f211599088b4dd4226c4da1d6a692428c8f24841e4e24ad66669f11141e425652ac305b8ae8ba5921446672f449494e44fd6450be43ca327c89f1e69227d964b1421e483d6d251364fb2e42274a11969f6689f142f94a9dc495424ce4266c44fe554790fd308c34ccee63d2c6883cb453e31e5e494d17ccec4be864450f2661e63e63d56b627c63be463cbe7630c30cbc3cc7450be6968b25e4bcd61f2a1344979f3254392a9b09f47454be69e1f27992b2c266f94a8f966883cfd372aa3c9433324b3b90bed2715))))
(br 82
(br 123
(k 8 13 0x13b4ce235d40c99c3421d2581c840f71f4748ea4b218192513b3112e81c84aec45a29929a1764d9e63a2751d908438f250d3b3eda622a921a136c32b6a79f63a4344a9054d9331d1c89f31c592a4639527d0d64db4499268d121a63986a38a91110563ab44fa0656c92a6ccb63c744ee3e1f5338ea2b0d309252764ec872c93341196439034cc7456d254f84dc958f054ece41874d1870514b63d04e240c4dad427e9ac313653606999b8a931c54c8c5d9374fd434dc0e4a2a443b1c1b51e4dc0d9719)
(k 9 15 0x17f3118e68933411259a8164be872663b3912e2769f276c70873ea2e7241c265f71d54c84292929ae5e43d0d47525519374947190be44153e869a220a712558e4348cb1dfa13b1d49945a5ca99089089b8299c1860a7b81845854d4cd72118ea312624cd6bf2429da0a9b4ec7ca4863a4c7f9ca3252cbf0ff394645fc0c4a97e436720ff3b8cb1e82272a4a546889f63afc499073f818e73374ce3b217d83c87949a3213e45a4c256967fa0c3422e7643939273410fb1949b1c919f699834a72164718c8953ca4c1f4953c9fe8321519334ec56942931269f292c7126a4b44a9888cb3ec4cc478f250c77067513331d113590331d361f516116a331d968718e96899cbe1b3b0c74393b31d7e0c79dafdf621c751f47113e45995469d045a1c633ea220c69dc844b6769293ba1a55f60c6afbec4a9174b0fba588b4dced467f7cc5482892c163224c872664232c7921e8f91f494cb81c144ca0a4ec504b2ad1329b268874ec8aab450676a12f94b54d47282576233b65c85161f72107ba09323c94123afb90d2419e66b290da8890c55f630ce52a12d36a674b0de2675343afc3e926274659f5111331d4595329e99c750f215491512696836c953625a8765c848e899984fb96a5422b259dafdf2bb10e5f8f28c8bf4845fa32474cb90a6606242591f7194f825e832109dc8515a088ac46662fc4b8f3217dd24a093b7d8fb65c658e23a991f647533192671122208718e9f1d3e8cb4753225b1d7dc855240c8191d4bc8443a42a921e4388ec3c4f8f71b4557e90d25a24bc4cea2a92ec8ca3b0307d978379a2574fb2f9d8c70cb91a5e7d25ed1137a0a933343c549993247424c9bada6f5d049d4ca3aeb2cfa2669ba775d7dc85f2c5))
(k 9 14 0x1210a34a92128ccd254fe474cd3a851bec4792a3456651ced3b150953351113a668fe51c5492933219d921344999192109d2562acd99c043ec51cce2a1338e93afb2b6809969990b144399a4a8d110e22e42a93a890aa6228289d255f23f4d147422642346371123681866c46422a5a2751032d4d144c148d87f3f5a212a892741ac95a9aee42105335124aa2c9ba4a4aa4e06998f8598a12d642689a47d9a250aa4284d24851226e509f4cd54c44142874294b3eca5852e9b377d9fcbb4a84588ba5a1d3af98a8a93442a5a2cd1526896a968d18d8bb46e431d23a4588b5989dc845ac6d3e68c148d94d1669acb4599a31b2765dc86a647d0503f8ef3b4ec849693b1b4f85dc845aa5a4c53f90c6e3a9910e4c9163444b52a1453a4c9ac25a954caee46f980adc11956952932429d16a54bdc2d4b74a9467b98d0222501142bb3dc808a92244dccdef4d88824d467d14614ba6a8cfe9515222a87d352b012741264b5233d944634aaedf2485190a212151a54a10955dab4f21ef038c87bc647bc044b92f499162ec28a5b494ac85531d099c1d2a121a5c0499a467d89bc049ba4695a5c554624b2128441e429194d47666535494950796a5576f93a8a31ac11e99a764246d334aaec254fd6887ea560612a890a1177414a9d43ea76431f026aa45ac0d362a488a4ad125576f712a23a95222f768899a46a343df24b49728452cfa4ebe4918bb998bb8387d254a11de371d90c05320954493b211214f98e68c6c4e8b746d5744c0c2b68b4e88b56854e431f4aaec4e86393f81a6d6a40cc727d5a2429924214646274bb28e3a4cce52af718e4e44e4bb52e42994a89c93e45c84c74ec060ac3)))
(br 125
(br 138
(k 9 16 0x3452122e4de429b03ccc49bc84eaa91529c9a248e42b724268b3c6692a13733909a2254cd24c8ba8d6e45c63a2ea30a99b99e8bc8587110628d341908969a5463149b4b57e26cc53c868a1a48d3b0778e93363d7e429b242b79c83cc755231c518a0a8e470d0a39da47218ca942b6621fd0f28d0226cb74a8b731492a6c9527e421867f146c5639234cc5bd0433e8243ca38ba04a196e96a548da6651a7c30cfe62b1e924349d27e49676474f3210fa66c45520a39daa491a770d276c78cac44592616a4a93322643592be25d63494d8895b8458ea38c8430d7666a84619622c62230c9312324d1ebb909e55227c90b0c98a7e9d93f91ac632bd019ebf254b18798e9b19a3f99e8ba1825e873f2eca5a6e466764ed2db983ca731d29b2da1c3d2643c569fc2ed4b3f93729f2d87a549688bc3e6eb10a926d199f85b4f27f25e6f216185298c75287392872d25a50e4b170b15388b9942ae633f9626193e792870629b4b49cdc26cae6292626c526734b19431a5cfe1d496a325d14e23c91204ae650ba79589193144e95a62b1d3f3b518a724c5887925ca10ca4ba7c4ba9465ac4fe5849b2c54e464c518a592c5262c4b704b92a635296e589feaea3031ade8216e639c8951363f8971fd4690a94b1079548798caf67ebb918518c6a52c4093479e57a2eca3afaa45e99e25429ac536254cd2c52624c9f13e6351d0c5893e19d434989f51b1666f9)
(k 9 14 0x8bbe44996ebd0935e952b131c5d854a8d6209da5d62a363b14464b74591912ab75db3c0eeb12f59a294bd4d84598e5daf4b154851ac428d4a58b1d8b3309b2a54e0994d952a76a83354ea912a2a244aa49d90a6d7a136549cc475254b552c30a9af4e6132a912ebd61c645482a6424baf53733589213441172199af44854a58899c752d4c837c857aa92dc2c5861872b5ec64195461471d3546aa0ad107f3aa558606f8baa562256242589bc2a6426398d4c254b195a621368f0c69790b0c5895231ccd7b515d8538d55490563c6429e562654999c445194a13e3da8d33589334cc858b1b0f94a88b26c955e962354f92c546474f9152d522e4aac43c879494cb58af52609328d52689d42a52ad510a4e8754abe43a83f9d52ab111e2a4f24a8970f28f58af58607f5d8f94d98c7c85758a8c4661a2c4d5242a8c455225f2112f6a91d58d45f29362868a2c4589522c5297a9b5d89b1f23e516bf33686630a1c657a2154b0f23e5433916ebb4a8cb2dc9c8b75dd4e421eca5adc7cd0d7e22292a436566a4c0f6952c52e296a729693242978c89ca5425e86b106dabc853647449af5210bb4d8fe9514b2ed363e50d2f52eb1a8b0d9e29ca1b3ca911b31aeca9a7617ec53199e2922d6b27c976955e8f958a6ca48b1868b17c8a49f2c51f25498ad531a8c529626a896ac444656d5548b117654c457a162a90cf8e8a96ace61a4b4548bd589475112f968b18ed0c86a3ac57ca4e670f))
(br 129
(br 140
(br 103
(k 8 14 0xa52dca714e509ec539ac2f46d24a3696d425f892b54f91ed434bcec12f49a093216d0f25d39538a120a909777ba5e4b2b0a724a539d45aa9492b544ed255fbe499368bf22e15c7b2c56a710972fe7695c944ba9d02a30979fa3e14e5b14e6ba58a723cb50afc96429709740a8e56c30972455a3549a8bfa4c5c991230ad7cced7e3e5432536830c8f509c423d424bc957abb14a508c62fc6313a4cade921024cad497284a1a76bf9285f96aa31055a92e23a6a9f3435fa74275f26a97aa13889da570f25c7e92b5bd2d4e8b036a3c8b52822d4a4c962a329622cbd1b60aa73c821d7a40a9c2960a7b9628f13240a8c2757a4086f52d4a4ca2d6acb)
(br 123
(k 8 15 0x14e5b1ec2d4c7309253bcad1b26ea0829f2b8ea5cbf92862a5cbf4c87b18d6aa3132928a09855353952bb1325a91b538b293b350a89b53f4d50491a571d92a6c4c831a1c36a3c9b378a314e631414764a9b5ab2c5a89b32c29cbb26d2f4d5291d23a973a851a5cb54c84ea5c5a89d9098e850ce8918e51a4e0ac31364952e14e61a5cea15b2523ab5438a71d4cd1414d53a66a3b254c84db0d3729c50e569bb2c4fd43568a1d753a2459b2582ac44c8936189cd4d4e0899ca8769036a9d7665d4cde24c9b24b1d0a75dd4c498894db0d42236c3061aed1b90a651d4b83ea5c53acc47b2c5094392a6d6abd)
(k 9 15 0xb126c9332c4dd3617e41542414f92c537374984de0aa52c59717121103055284bc6d62a720a415867c8bf47436c15413e54a1528526c829bc59a5c1b53a1b54abf6a95325c30cd59b86f25e7721334368f24ec48cdcdf055e825e569fc94cb21a8e83ea6c8f5faa44993b123373792ebd58aec0716a8d517a634ca5e42668539966d0f20db371bea60de6d8eaf49bb560a0f99088da9c26cf2cb82a944d976d56293732caea6446e42484b32f4b663a9c26ce25395719b2131d966f0499353246d8653a5c4b53665ad563471252d4c3518bf196499dc5d8bf49a8e8232c28d162764a53cec9097e12f2551a9452d7eb7092cfd234dd46c37c925282504a1d664a5389b32d6a8725a38a6e15a9b27e54aee4b5f0e24de825a94e15a66d05490bb4e99b5992ced6215ccd2c44589b5a8b56594306b25eb22c497b2cee4a4b5ec5450a824843aa8c9ac15862f45ea256a16e1bd7a8b1462c4a34b858cd60ac30bd44962b507caee2e0eaa32c49ac15864145ea24b15adfce20f65a858a4c7b8ba8c5192ec316e61a2c4ca0a16c24d7e5760a6d13a506af212d44ba8d4a19c891aac52c4f22f4d57ea6c529325e9621ecb13562ea08ab92f2128d86bb9b89192ea7a6ea5af452d7a5bc74f924282b0c9aac4828b531e96264bd41431e634b1be37531322d50e669628298441481a596a2a4816193258a8d4f1f)))
(br 124
(k 9 14 0x26c1aa61cb452c74bda8aecb133c2c54653499d846197b391473750d5229cc32c5371513653526147338ea42c50c64d9522eca32a4afa969b8f83ea8c1f54a5e9635f2729292551aa62a4548ea8d216284ece52314399c746299f212666288b3169e18aa39b8bd2c49333e8715878bb14e51976589c424b594ea2a52e3e588a5c7d46a90bb29d4a25425546a7146bb61847ebf2558a6e5a9717a28e5a2dd35538b728d76678a32971d0cf51cd42971f2ed532d0bb54c84ea2dc9b16e2a4b7ac88eccc689771f9ca5421d362ee3ea30a926e6626cbd33c8fadd77214e8a5a4ca309528d86116875eaa41e4a1a1d2610eacaf53a9b126275365d94b48426cfaa361ade2a22aa34858aa122e26f216291d485174959e4e5231164998aa4cec96d0c184a349cdc5d891967968a5afced374d9375b863a4c8b1269ba1c962a16e931ac548951324ab3c9d5ba2c1c5259aaec2667213b4134517389414b52a13a911b52128e6e16f5b24296d4d4392a6e3ebf)
(br 156
(k 9 17 0xcf484f714643d9e28d76909eea12a22946594e61af5ee14e610a34a9964ad4e8967c144991667843a9576bf0a35a97e2b4b5828cf1ee67b2c5097e8aa1e8ea0a935281e61e82a4d7a19e5d8c24ea945297a2f53aa113a5e91b61823d869d2259f0501ad3a932ed4abf9a9c414e4493a97284b58e8b54c8539b49523627646f78284b96a82a9c545214b94223a1bcc336d460a1841f4c2955faec5089315c6f3449921a615f88ed4491a1a8e9860af71264347bc74c22ed47151ee5a89bd0450676695f88b24a53986f782a754a4ccc34744e9122750e18422587377ba8448e3e2be950d2878aad4496a230c31ea24e86d31cc3257bc157a2fc92a84275431f02764aa38284ca8c82a757e07792a7542f70a3448f224b518284d12643a749291d46cf3515faedaa9b17a6a98651915274f723aa392851b565a1325e8bd0875191ed55d8bd8a9e61e1ee1254da1d3ad514e4552643d7624ca743861aec5d987237baf5420ae8e93a9b13654cb4c750ebb5faa451a0a41490a0abb28d9e23a5b176954844ca8e3e23abd8a826d7a8929c619162949951c7c828954161e4551d416964751547d46cf5a84cc7c931321033b518d51a49945b3d7eb7)
(br 144
(k 9 17 0xeaf729c9d33cb11ee678bf32d628f2945097ebb11b4ba2430ccb7b8bd5d99e142bb1425fbdd3226ea146d126316a1ee5dc153a1429d6a88aa84478b511ea1a9a757a0ee9d2f43eafcb5588539267b895a8c1424cbb236a7a8a944985fd4576d52a6ada8e496762a29dd5d25999415463a55c43cb33e8b356c96beb13c8b10bb529aa30d2524a874ed6297045d3ba8aecf76a8276766f45c9dabe7d58afe924145aac45096a284b599af4829052d56223e8bc157b1b448bb16af716a28636890f212a7d5f8a31cd6ab14ca6c67a2a4dc2eca353c6d1214b96c7d320934cc7c5189d26516cf5f8b122444c544ed4b45b3d6ab714a6aa5a4b867c748dc14b144846e3aa50b54da3643d0565ac42c52622e9dd25374d946d53c85d97c13782c34a4c75365dd5c98a6a2fe9225d4f1b20a2c51d5ab2d32c5099344c3ab8d52f64a3558a474abaf62a22aa322a4ec6b2769b99d5d1b0c34962b0f14a28e8fc6d621473347dab2d4b92b46cb71164d95746d862af375daf4968bd7b93a62b554218a274c54d84ca8c875da949d93b45c96c95362367d2368726692a3d76b15faa4314cf4c8a898b691463d9865dd7d4a0998fa74bb132c512acf6a85da3e62a64d51525a532a09ab375084dd7a9d0cb4eb3c282a5a2ccb679e4679171964da6f595ea242259e62a656a0d2cf02dd2d2624cc54d976a508ea82bb999358f8bb2668b67a6467a3e176ada640eabb22d9f499988b24c4db1447d32bb9bb557efd)
(k 9 18 0x11d0679e63b0f23abf09d24d9e5288f92b052944757e82b55363545f96acf7e85ac7d1517ecf5bd048a9766293228c99679152ec7eb3c519264da3ac55289311d7ea9cbb1facf5e89b17a8eaa4c55887e91d549d414e51a2479147591a63acf0a362a646798a30c29a7953a6c4cb1426ca324e3a61aa6962a5eea51522a4599364a8f30facaf4a4a864cd254ecb4af5364349d2f50f09daccb55233ca721a96a658ab14b8f704a946a96189528d6f590ea8b90e679a4a50a926c1e63a9330e962672309b50e6630d9e30e2b0facaf43dd361471f5b8a34758a2ed1f315fa99508bd314b10a1d2d7a58a2414e47ca7519a56e28ccb6789d33c7e96e2869b23afd43a2429dfa795e85ea6c8eadcc558d647b8b133d6e08b5bd649d146cf7e8b128ccb62a656a275150b58eb141e41fa9d45976698eb3c7e93662933314cf14b7e8a6a866962a4c8a88b9e58a9b23aa08d2bba484e91762a6cbb54a942a4fd5d9ee1164a91d47ceafd6788fadc476668fbf53a24c4d9465dd4c9f0bb2fc758a9908b96e862dd6613a9689d47aa5762828116a7924a47495276662556a870f287c5c994dac57e2641518eb3e867113a2ed7a544b13c847eaec32aea1c751216ab147cf74ca6cb48da5a85dd5d32b7102102cf2c4f24b4b5344cb4490d21b694b4cb4cb160b31)))))
(br 101
(k 9 15 0x62a6cbb29c5d94f2318a265ee5d88b264aea30698b89b2a4fd888f7454c5a0a4c919192cca348d438a92d50c96c8e0228c9362be422e4caa51e2a54e4d87545c99518266828bc3454b352629c931fc49aa49959ac41bd662c52614eb328650e72938a897a4a937baf4081a09629b91941116a74989092386d04409631722ea19410fb5195be546cf162888498ff437c891a4c889fd7a2a41672396be6025349946cb348449af5ee3e5232721f46d116bda8cad9ec31013158e4e44598f191195457abb0c7528458ff390a79ca24908fe995ec06361864e64622e86cf14a66853936890fe995ec04c5878b130c58cac5292624d3261c34135a9a56a7449014853207f53d4c92a569330c61d0e721335313258cae32bd0a549b1dee127192eccf4045294e4cb148c8a8af57614b218098b1b17a486020db2b50d9e4345dc858b0f12f4de32126bd63a1a4e4264c55297b3b9085ea9c2f63299242c595bdcf305045c554631d4e1194db1c4ecc2a37b9112944ca2e59c048689959bdd8609b4393229691a1e721120fe891c50f3927e979ce331b0c3a592f30e730f1fa4e44492a4ed66861123c95e331523a9289926e8988a42137432ccc38cbdd7a3dc9da1e7bc64812367ba54919861fc9b464e607f61a6e1e27ec37baf48cb1d6250ca5bf42a225686c345c3cf7232a1a2a4554b7e886d44f722e90bf502544f73f4994aa8d9eb5)
(br 97
(br 141
(k 9 15 0x9c9534d264bd166639525eac48c84ad34bda8aec2cc9514a22c9b4caa69b010991bd4e518b33f8994dbdc5da0252851a9daa4c87928c952f44e976978bb4e4a951ccc4d9338ba424857b010c65e8fd264f62f536f78789ace44d953214544c97af71328b89b2a57b01918a95345d921112f72baf47ba02998ca849a91d548f70ea2a5a301a681f5217ba02a94c8f74d4408de242b34fcfe3dcb13ba6c7ba0240642a95e895344bd0ea1857a888c751a5e58ccca692f5ea43010bd2a692484d1292bd3194353d66f78790114997a94d511254c84b1112548bb26aa79ca92296034d26a13b217e9012c552999694d354b11aa9a8f7a6d247b9628092f203211023aac40c69b2cd02448fa224b13bbde92bd162484a78f8b3485357b8b348602998ca5c2f52a444992f51226438887a47394aaf53a29491a9690a6452d2abd8092126490a32bd7b8254fe5b937171194b88a9fc44a5d36bd58ad43c9128c90f9c844cd4a584b6db4b4d8995b856d124ca5e6b21053a665625e6b198f94306f25d434484ea5d322145e9bc9726633352321669d12a25512254febda1ce5ee0f237d744ca5c90a332f18f2d13a276421331908ba9a6c0de89369327f5ece60305)
(br 145
(k 8 13 0x909f29b05e9f34b8c94d1d43caf5522c4f95343baf458a42cf4da5c254f92a69612acf45d36a322e6897a5489528c2751d549195ec8542bb0953452e3f9210f2689055ece536176a919e589668ba6e661f2b7242254d12f4b30a54a9a2599e69250df29b0bd9c9437c8a390aa62a035a54d12f66a1ad534b152534cf27854d362e16d335989320a58a428926a4a962909f4ab905a19fd7a9b16e534bd5490513a36c845492b2d9aaee030f17a3893952cbb0d13d97697176a19a8b3142538a7358975daf6320bd50aed52242b135490c7468d342796a50a6468b3c4fd395989f0bb4ca72959086d68c140fe3bd25358087f292aac3c44c149a89a93e5b19d123ba867216a50d5d2f90844902970fa3ba84b58caf536f7)
(k 9 13 0xb12f422d76f94d83a97b5754c54f713633d165dbf4484f90a37c97aa98a819ca390a6dee7e828eb24dbe52196a842b25ec551613a67a2dfa4fd0d45cbd2c44ebf486bdc5296213a58d2c895e933214dad414717b9917a196629c8f28cd64046723ca5a542f4e27e9532f1fa50c50df25a9fcfda5952a3458f72c45296245d0d4c8a9d65395ead4265526893727325a98a52c4cf15299a4854ac54b8b9392a33752467963437c9e48089333cf2264f95191d2f492cd5eea14d8b10752652a2f5628f152525f28ba8d770f0839d4bd4b96a2f63282897464534994b96a25c146812f52ea78cd2c908a303aa8d33214b96b3312a54a324baedfa17aa12549684abe69a5e9e45ea22b10d5318ea5094d3c8a1549f2a303e6969c9115da3d2a445623f54b2227caec44aa5390fd2a5aa25576970a96aa22275f2a12d5473304dd0d621fc1e4fe9b12a3e543355189c9f2a32736d273352d620547191f246696414a31463fa56722f42f6727ca552f43b29210bb3da540f6972ed2a0ce972ed7ab10794b4f99ca1a2c56aa3a8b3e1f2b)))
(br 93
(br 145
(k 8 13 0x20eab96e62d6c53a2e68c0418e0e62ccc355a2354b10a19aaf666294465664b552b11195984cb14b768b542252e508d52c632bd80c6c9292545d2a26cb76884a8fe25526b71aa12ed5689f2c5ad8294bd354b18bcc45ea929ace43551e51be6662641a4bf54a944d56654ac468b549a8cd9c82feaa53eae9996be490868a4b5712558a3ebe548a99f2635b9399aaf6030f099909392666a1f492c656626a51afc2fe3a2fe4ab1355525246aa3a82943392364cc844e52550aa44b91b538329433992cd425ca1272a74963a58c657a0995266abd18a4d952d568bdc45c5faa4f9528b317ea9588349f297139afa3a57df2a11257cc657a5051d2c45ba32bd3459f15)
(k 9 14 0x1254994659c645e88ca4ca367a85050a390a22146d58c8a928c9512aa52f542fd067947218e892ad65899ea9af63224a5989951a6cc51255ec660af70f20d27caf542284f6174955b84957a22e92af4b1a8a3c82939264f94aadd26598f91e47ca844e4a9529aa2a5627cd442a54a589aaf751c3c968d52c4b78297e1eea934431552d514e29ea2bd12a6897a139a8a6a49632bd37c144a887a554a202572026f24b1923227292c061e635ea8425aa958afea612e5fa944b97ed517e9912da9a3a6a844cb5625097ea951901545353f48093b21f39a8a6b0524a8885714e92a026fa9c640df5187899828484fa9b5f89912e5fc9632b10a9256a21366f828a489990cb44e468a26a30506f18e924cc652e274368fa993f44ed534393b54d329b5fb55671b11d33cb1132d5908a5354b14a89b4d4fd09990b556619f157c87c9353f44ca54f990a944451d90af54212a2a4f2d507f5091b438a93caf42f51d354f94a85ea3aa93c8d52f4a74b1aa0d250cd57acd0fd4c9490f23a932957c8f90aea91f297528952cc869f262952796aa8c2369b598bd2cc86a8d52b1878909a2691a245c443448b7ea648b91722e90a6c4ccd4c647433a1e9b0faa354a94133213186321c998b833c9924dfb2145824dfa996889b06d22ca318532fd59b548b9322547d598b354ac57f33))
(br 89
(k 9 15 0x23241562c7119638b599bf41525ba55256a851b54b75381bd25a1a5e970f697925a19e5630f1524c8f20cd4764a4ca5e3214e25e4b198289094326e730f10f1328e96297928974bd4f195ebdc5184ed62a99984ec9b5882c4f999a6d195ea5c8c96e26d62a38a858aa428d629b0909f29b5e853be563151aa3f9525b88b96ca92deb613ab112f414972daf53701878a4c64a909fc96332b082a764a2fcfa4ca6c2732b9a89725ea78c9154e44e51992863115a49a5a297232b54daf5ef2320a8a891c7487a6453a2e6893305808829331f22e688851d4475169d4cc057e09d4bcd40ff439cc543f87f5a89b4bc049289cc0427da3434d8494c668a5e6af70c643a5e6689996b3925ccd8093926cfd19a1e6725249ca429a9a4a7c752e637bc3c3fa224b93513a4c831aa73553ce5ee24289264a1844ad525265365bce603051ee12325c994fbde4a44408a8727def535383693254e4aa125c27cda4c82dcfd532bad603195e854c8d2d2844cafc7e9524bccd484a991a5a2a5531bc6698d2d48d42a70972fe5a29e321332109753c660b1f1324e8855b85092e9b2de461e4b78793b24b434e4688f25749744a724ca6cb78284e8db250bf368bf25d3a5ea6633016a89b25a66aa44da3215a4e9fc39a6cdf0525a82a464b437c8c96a0a52647254d8cd48d2d5482c8c253d24998ca5c4c8732656e1329511940a748c9f5362468ca748c9f49d90e8b9332d54afd631b)
(k 8 14 0x80aa5391a5425f96b1d08b98f0187c445a92e4057e991218f9ee22c5f92e9911d4cc5cc780c14918264a6c9552f704dce58e4b5530187890c04f73145493e9192196ccc828a7c75ef2507b62a652e18e4fccc4e58e549358c91982c9499202454a999c5d7e3dc90c056aa50952660262901314a987901272a599b2131c3f532951ee6294ea95089915263a9c4f93548d52f718f010a76388ca6552c54b925265171373318e4dbdc5bc04525014c87d63b157ed513e6395231c2a27d314aaa29339699aa9878526332529c9908cab4e262b1c4c89991a322665a4649966aa52e23262a7d6ab1))))))))
(br 125
(br 103
(br 129
(k 9 17 0x9fa671924a29c49ab4a1ade42f92a27e951464fd928c524ab727a1e6a34316e5297afd90c5c2c5062bd96485396296f2324a2a3053e642284a52c4b58e8569331d15b0505fc955af92ae45e4250d3f82844a9d9a48deebd20a7ba9448ce6b18c91d48c9096b171628baed6e4945e94b210b72d4994a8f2545335fc75fa1f3211425a9631d0758e8ad8285f94ead7c84fa0c9099a82a9ccb20a9198c4894e45542715e8a717acb12e4898c6697a7158c648ebf448c4768ea78299a58adec28f18a05ea3cb7abac47b8935f99a55d63418c85bcc45ec842650f4856e0b72fd33217ed049d8812fccda0823e436558c662e16f2124248449afdfa62845afc1a4bf132b545c856f4914a2958a28e5aa2d6f391264592b127334e5ee27c1c51ebd58c663a1236296f3912162c245888b32c830cb20d635d2c88922c7b20cb5106915e8c515c2c33f9293991a0d0224b3f051a9ce4da282a1c5c20e732390c660a2671517e50a0b1d494282935dc84aeaa22ee9220c9f86f4786f5d9c6ae414bf08340ac64b1914e4192149b14a3a1e3385d4e44e68e8f4588522caba3d76b77ca7423c9328258a0d6e534a52f432c83abac6320f24cc8449ce4a485ac85329cadc29441997337b93317a23cc65bd5d63198e8b74e455caba9e56224a5102528a73dd5cb52c67f1982c3492a3a294272a58ea464fa0c91899a1f398ea4d8a7e86f12637b340b34149afc99a7c3357aa1091a4d7ea512e12e4ed334f96d0f41ac6322c49519a829395f94a8b21e50a4c8c94258a0d6ed5)
(br 123
(k 9 15 0xa0a3a829aa9320a6aa6c0e6ad2760a8e91d2730515a9bc44fe15b114151d51482a7536106398c649c45fb2111e4093a4251982a3a6a88cc14d5498a513ab12569788f1ce8618b599b88f136629cd5a1c491c64c54ec144e8fd47c742e8851ccda26d5a14a56a6c418f6c52124dbf66f1190a7c11ebb4564682937040912979b9ab492464deb24c84de2282d0d132104bb5646243114bc4fadb239b92f48c24e5e1ce476d92c25364742265e6a89b18c4f9cc9fa4e6f117e854e3b2b039d4e3b330934e8668e693a9cbc24d024e91e4d93f283459284d9269d19a335262c5768f38c8e32bd05ec84c509b5ec549b9ab099190925e5666e26d7b218287d0da3e97a9b3142be5efd027d5f3d2547d22aa50e6bd4d89f26d8a2d44da7dfb371424f53952b5622d11374bd2b08324e5f198284792e4fd1c930939093b9c96913f3999a6c9993ec52562729314a24d3e830ee2f526cb99c663a3152106313e51136c324e43370fd499394644cbf5872f0c5529195895e14458b553e25d9628227ccd3cbf4528bd4fc652607958d2452a0c5256d97a0e954dcce230d)
(br 135
(k 9 14 0x294c6971538c96e688a7232a52de1a8308ca9cb78690919b195ea4c4654e4654a4acd14356e8b05e99b43988a5618b12422ec9b126b7988499865dd9632bd4e93108358c661a10a8a99b312fa569439e89b2dd7a66c841212e8f258a0cc3a5c65020bba196f311166192f2c507196ac5c24d7e4a829438a5e86a9a2e422dd7a2649ca95a22545baf42deb22de72d16a84e54a8b16ebb14a0a5264d7395ba0c52b0c2ee424ec544b74a8f22dd165dd4e72932724be333386c744cc8b97889425199f8419372f6889330c4591343908830f293136c38b83191741a546687ea0c4498d2ebd12ed11a225d7ac3116998d145c5e99b2141862c846b254cd14e794985295a7f61a066e334419871714e5896ebd0c325c5bce542d16ac440de9d4d8bb22237a6c222c54ba2e6625c4b96b4dc3453b54c61746b25ca712a4c89526c9758c345d92e9d12f4654ed5418a70b18ca5c4a95a4e9fc2d6952d6b18684f20e951636b4ea6d860ee9b0f28b0f25f99a9994c334ad12ea74d98c50d2e4bcc54654e464c525454d36cd57a0c8a88ca0d2e22a3c9fd5a09790c654ec34082fea262ab46692a5455a490c53c92a54d2f3159a10ac55395a810ba5f84b8febf102cd0ce955686688e9c57f4341d769d097a9d8a0baa129e32d54988b1029b08110a5dd4d366311617666a6495869aa22a5d2c433a5497b35028326e978bb2543fafd3a285aa17495334bf40a4d6ef9)
(br 126
(k 8 13 0x14e5baf4d114e52cfc2044494e935ea5c999374ce4226ebb4cda31d23a286af25c31aee420e61cccd14e97498458e69b355062945ea9c9561cfe5e2932f344255a20cca088145a4c1a52e5d98c4ba7e43371121e4954f9a2d50d24f866a049912a89a094126457866d052e3348314a31a2c53a6cf220d6b49978971365751625d0679132bf336330d99c446a94a205478c8a7164b98d54de869b88840a0c409373cc5449b3440921334955e866a6d32486c673578a08ca5fcb430d3a9bc857717)
(k 9 16 0x49c151109382a848c9374be0a8896591a5c589195e9f211e9b22c265370d88ccc45c82d4d2339917415028688caf497a87170459947312641a05130507324c8340be6aa41441506810e641c44889f293093162835e89320d03239fabc163074657a20ea1af62e2c458a6d19162b78289b16e8f1330d88845ea68f1174996e9d7caec909392bda20bb5fc661a564106659035786c6562071a184ec84b55bd244fec2ab9332c33f669334fd0d58c657a17b210b5242a5a192118ab5286795789094a58d0d77498b92345c90ccc1a4d19ca740fe5ad0e9648eae0b7459a4d19ccde3a056a0536792425899a1623e94a4a97a66a6cc52c866a6cf219a8108b3489f254e633503210f2d19ccde222429330c4597657d1412a7f61c34a190d578c358cb70a1a2d0d7717061a6ca5a43433152e4451713645e423f9cc9357cdc88ab2408cd2c51e2844eaec49ac224c639bab465936063b0a0d2e5dac6860a72b502793344f8834bac58a56429d9a2af0d11e419769d58d1e33337cc549998a5b89716208131a5d7b338c83152e669770d09b27c2672f62a5c136813eabc8396ebb86ac404fccd62972ee1a68b546a906334ac9aab199839cfd1516266ccd5e24a8f41d762c4cd4546684db5563331624ce5eaf2ee325baf64609797af4909a22ec19563335ecdc266bd58b5435576b703351737909a26ab162230c8b2bc578a9cdca9cbd172124695a6e4fd474f454d025dd7e4a5b8abcac57cbc929073f8caf497a422ee46d182823d76578c39fa0f2b12e57cdc4b95f2f19a47a5f331065dadc54c939b9219783567e939592f126cd21ab199b15f309)))))
(br 106
(br 123
(k 9 14 0x4264e2f5039285eaa6222a4a887f26e724ed530d2f423d3654c0e3a4241e5464d8a77ec3427e9591282a9e12bd1091431151b444e61e8893921a5ec44f244542a997a4c28d398d832a8d2584883272a0ccc4cd5384bf4848aa425fa19552272a562a8e1a21b312a686ce44994651e4b09829513f43790d41942a90932bea0ccca386854d1c9994649cf75f81ce63a54c28e3b3b044a15399da6c97889868898eb142250997a76fd0da0eb2f7e93329c4bd064fd0d51996be1066d31cfd09b32ccc32a8e76a913354873112a94daf6229f0bd9287ecc486ce5052f42a57b2588817b1168a1a9b2620f2bd88bf41d4bd7ea4a8686d106fd21a7ecec5250252512bd88aa65e31ca327c46d3e97a6c9798efd0792849ba257a1023193e63d467621a3d0eaa198895224819e437a06a19caa63ac31364253e2ec5f93ea30835084f93b5f92a6c2853ec517613e65518493341bc9fafc953662c26062c48913e23c0f503af9bc4a92244a7d37095e857e7a4497a62c442893e19436c15470968823c9f8ece53106f36827ebe6d3367e24b3f11e1b47944d257b110514e99a5ec255323)
(br 98
(k 9 13 0x972ec163474cd3620b575dc0c518bf17ed18da067b05194e54cbe321a228d533312e54cfe221465fc8c152a74b89751cbc68c1612147110a795cbc9c83cce5191474197c344354629c284be1f54ea397be61e4648797f1d1765f88c97d47050bb828a314984a72915fc8e06930999472f8c84ed47338884ce1a5f84c8eb3351c8c1ce4e22c97998329073351cbc48d3a96c16124e5110a6c35625f84b61a991d54723116399331b4fd4181ad1297132651328351cbc116631cea6919061a32351c163614d8cac4bf07584a32a3041ac4a3a8a6628e731d232f916224c3e6b72351c16069f146139415071b10649c3cbb0d2425221768344a8e1a06520d172f126bf4144163687a12a368882a745f94620c9328e5f0f7c841c8c7cc3c28e32b11398ea46bf13a4e52228c48d1c7ca13374f848a4d7f0581adc638bf446361625fd26060bf87a366340d1641452afd7643d1b17679414b1418112b796d24f914f192362eca97ec454717)
(br 93
(k 8 13 0x1a2267195ec6c49d7a2f667090bd4e94a17a9d2945ecce3257d3611eb154c0c5f9115890f0febf5285ec8c98a222a6a31b14a548f948c0c6688358c3c66bf4df170bf84893b36320b147c0e3a2f4fd8888c87f93c248cc0e0a2f49f91957d3f2fe670926641854d1d5f2d8548b199a3cde0ee37c9d195fc0e469307f54a12819fa0bea911145e367f2228bbf52a14b45cf93aa2249a548ea22a326e8dc16a2152a3117549a27f153031f225af90df1154c3cfd9eb0c48c46e628cc5c435054abe4fe16303478475fa24682c363628c96ac56f3f62e7f2068f419113e454bf45488f55c9181ac481949103a3c662e2469d7cb34af9374494e2f491be41651e44c0d3b0537896be5170838ba8c869174a841c5d52b1139a9a221bc4a9468308398aa62e2a6a711796a54837ccf61eb7)
(k 9 15 0x5ea6ca3119819a2549f22a4ea1a2bf4c9234bd7a931198e8952fc26632a39191b0fd5ec64465415ec265e9f028df323868a38ba2245c5ba4e4c9529f22e9189f1fca988cfc1bcc327d3628d6e18c7320cc316e61a8d532f8d9173e48b8f949c9c44437cbd2645c8bcc496a2ef944586a917a4e51d8684a97b1110688aa62e4ad5314641cbc5190661c5df2b7878c746d0d45c2549f31c51c5d120833aa846554c45fa17b2f2129521a5eb3497a1a045a7ebd102389070d97c644fe33117e886a5a1330d0631552ebd8ccbe12434f917a4245e8974cc661a21aa9465f32f87a4c0e71b4a893c2452612fd24e17b193f4ba8b97a7e66a712386a2e2dc5ec8d2f14e518b713f538fea941c5e361462a5272f16e2a547178789eaa31709f5e8a4d44cd8ba6c28e2e20c41af53ea9041c5d46b709354c3e2213e434fe63c6c27ed24989f0a99da0a5ea4ce216f234b50663c0c5ea062a440a47032f52648c5ecbc5d5069288f28d2591c0d3f338c8bd1368c9194092d5484bc657a29aa0c34bd1528c9269721aa34fcbc1be0626d2a1bd521034d9bd7a29b0329a4cc3449ce64baf53f232662a654e669f3984cc34a909f39af64611e3793f23818bd40cc71032322f55297998fe63a7c81add061fc869522a57a9720b0349d1e12b1))))
(br 124
(br 138
(br 91
(k 8 13 0x174c525457a06699f440b350d09b8197640d2b17e9f69a7422c7f5292a6690f3e8336d6d340d2347851c8e1a49c69a3c2c60613d4752a7f699473721e519a70daf98c93a561a7270fa6692b0f47832a8c51b4c57d46255a72b868d318aa31468794e2855f3fa542bd0347848c0ca331ac44888f4a8a324d02cd9bd3469a4629ccd126950af919a66b4784ac0c5dc8c24d2aa10714792ad34eaf458946314a7878c328cfe174499f449b342bd0f4190f0fea332cdd022bc81a9c53e1e57a4c43e8661a467f19abb478c3868bb2fc6510f9bd049b92aa112a5897e51c953b17)
(br 97
(k 8 12 0x12108f204c6a331ca68c79dc3c4fd761773f26e8f9084e9762054f3f5188f29d8e102589273720c950651be768b92bafa9e1e9b2564867e48490a76060de1bd1741a750d5d90d27d461066b28c53906b163843506bb065a1b3b37902a722e8ea4e1ea9090cae9e14ea34867e4f447b1c4793ea314e2769f49c866e15f47a9c539434ec843794e29ca547a54409264e85d3aa8e1ed30955c4ea18eb1a68aba54ab9d4a2a1b4d95a4613f27d3b451a63193f3729b0d24229562c79d84792a630d331e7a29643370ca9ba1b2b137254f25dc8ebe2a4a52743ea5ab10b12951e951434a87d21a9527546650ad408ad479e62e7f)
(k 9 14 0x274c512a7f26e752062ed373a9bc23c7f28e6e2fe1a630bb3c97e3160625521418878fe9b2fcbb0fe5fb1e863144e9fc5f976584fe6351c5c4fcfe40d1e5f95e0fe95288ea1034d95e5dd7c0e35749d1e9b9d4de1fc4d9766f2fd0d12e819468f318af23cbb20649e469b2068795e2757663a0c5390f4d90d10681578578ff374354618a8328d8e7b103206cb4792111f032870f4d9235d8652c28f518a1a3c47a0ca36398e2eb108cc0d274795e233032bc4e8a18b11e5535747aec23d7727378a713a50a6c5d853a0c41a46bb9388b20d5227481a1ea709191aed366f8baf423cea20623e663f1338691e6358893a673f24e276666f1768192b69873152cd1a6950a18ca4e549a67999a3d7a4fd2713fb093a7524e2868ccfd03243274792757af64629e2ec3d4521e518d3a2a3c2fd4a43c2eb4d7a9d1625b41fb4e730d9d8bb13b0f2bc43d2a9b0a1a3cf2a9282508a72bcf32709da1a94a1a4e3c8a6d44c521f439b93a86ac62e93039a447f938254ba4e84ea557b4569937818bd13a1fc9da18499cd1e1fd96b1999034cc999032be187065eccd06b11a6bf63881a669334ca30d35e93b450a524e422c54628c24e87218183fa54274b2a3126528a52f6232169cdc998b151c34418b1152cb9989096283818bf698ad0a538b145290241a746293a6551b1e762445e93a908c5242a99bc0c6585e9cc811625f89fd0e429d49a5c3a97aaf13a588f649e86435967f13a869432a66e2c27593a8e462fca194356c8448a422fc53927214587b50cff2718a3f926af0bd4d93a16149d0e430313a9398a4fd271e5264349d12a569e44aa1a4e994fea30571fcbf2c6862fcb18188351b1e2e9f)))
(br 98
(k 8 12 0x10d48c8290586a4d172464753d8bc0c4ea2f0f11724eb645e7a48c9345e6e1ec9323299415174e8a3146539973d63c848189b99890a0687a6c3fa8e2e48486c250331cf6206630af82a060799ecec668cb9ec5e1e812121e61f0d49ac451899cbe1a15b52a8cc7829371054ecbc8888328e2ec790882a1a63c9c90a4e1272724e49ccb5b5193d435a62fa9d436672f26e568852661a265054ec8e1212351c149da4650d4b2111951a4248452a8e0a9d0b14163a8c87b14682a0d19287219d8a8a4f1d24f3d4862ec781a7c579761265187f1bc834cc3449a049d9383f9469913282a761222c8310a631062a67f22c2aa0d321328324d0b0d1175191749a7417e6345861335062fc8529a8bb352681878266aa52a732113d8b93d4e60a9d091ce60a2044ea7aa590cde06b7)
(br 93
(k 8 13 0x1533d8195f9990d93ac4153338488f8188f93af424e928a99ea3e068788f276421fc21f434e8a9c0d2743d1e6f5889d52c5ca7881cf67e17a8f5150d93843d215eaa42fd3a8691f2710f8693a07147c857b518b884c343797e9d2662a495959234243a8b1388e63c905334db275ea3e8e9321a23e0e41e424fc2568a2551e12a8f3fd1e122144fd474d9a68f8192b4b53922e37a74958df0d04aa14834e89b0ded347cf61ec32065e90940d2a29c9125441a659a4b4cd5884ad3d39a8905152b10655887f1b53295132cd127a7a46bd9e841a4669c9c58829e5618e5b5345e7b0f8686f13212a4659b27247215e8afc9c69a074748e0a40d218ba3c5ea3a26490af6a68bc3d3ab7)
(br 88
(k 9 14 0x41d17053aa62ec713718e548ff3f6196e28e5f090830a9334c6a38b87f197431438b95197aa526197214ad2d50ca1943a592e9b12a658475035753aa5864ac498969fd075308141842a0ccb1710a1265b28d524359a635bc3c4850f618b4c9414a593cc852d8b937584afc1e462429f10f37b0c5190790c8c1066f5e8ca2f5261bd4f1754891a3c87a2e9d0833291f375bc0c4ecb0c5e062447f9182a58e9f2062058f17161908ff2308f3fadd060fb0d48c494a7329071727c5aca532add4614e7d09f9da47372765862e82a743f8adcbe1e51c35272710d3f89b50c4987f86c9ca198650e4ec784832d1f1d047c76c29b96c93883a6cb796a32910cb30d1e4b454c7496c653ec781d1c8ca4e264bd578af4659626481d7c8192f8ca4ebd4d88f079938cd8cc349d20684a1a97aa74d0a74793a43e1b3b10343ce24bea251e861cc39a3c799384be46af2a6734349d8caf52632d0744463847d84c78e9254667613b6191c0c17b2549d064365e91c253f33)
(k 9 15 0x334954daf44c88f43d2f25ed35ea4c246a94660669883c8e422f4a934e5e206bd34d2a24c991a73b48d469f02765e9b5e8939a68f43c8c8d386cbc232cd478849cc30c365ebd498cb2461fd3b65c84274ada2e4e23a810812e92b0d21a9d69cbd3e04e9bc95a3a8ba061ec30434c7a3a4621b2f0e68f49af486917b098ea531c9c40d0f31d86b58c718f2718f03081d4d5f61a2f0f3d81952a3ecfcafc3d4613f0913354d4b0f97a6c20cde21e794992f31c1ac5b4798e11e5b31d97034f90940c9c8811beae88c3d86a9105369058684164e42511a3a3ccb02e8f24a96132c9e1a24e9584cbd3e21281a3c4f90314d4ac251f372433f2ae57d4657c18ea73947c3d86d308b28e4e08f84cdc23c8184cbcb088f84831cbd6b86c9da62468ba43372de8f8192b14a2e97a319398e89ca665a18ca6b4e575302748f69a643298cd61394cb4c6540cbc618b0995031787ade7aa7)))))
(br 130
(br 123
(k 9 13 0x1470d0a1c852b230ad0e65da76421031906f23d5a4ec860625e4cc84484cd97c661a93112435322370d88851ced5324c4ec8ca1926892664240ca1a0c4ea1a9354c90cbc276ba27643238c92154cc725e25451d7521a1a76129f09ba19a615921290d0d1947895d153d11343579094649ba8a12ab1a1c84de9b9190324673073479135905b1b46132937449032251e2c4e7431194e9214448ca232f44b4d3e25e69c44389626981ccde9b34d3225e6f1c497a6c4fb4d132114591a5e25f3d28f252472193847a7d2f69c244968e09d4fcfd45918b0aaaa8a448693a698e64bc865f1949af44e89e378ad2753e689215e84292e9cc851b12b233f824337819bc90a473f17a68a1b2f236434ca26e9da375963a7d364e463c9431c9d9d8c754e7f2113a25490a261b2f6988d891a5e9d90a7c2d49f97c349f844a765ebd31e32c3)
(k 9 13 0x4a98e5e936c30818b8a34461a5e84e61aa34cadc4993e6189f4d8994e56f0312a63a06139939392ea261a2731b40d86d30956988118669a543691b4fc0d6e4bd1b2dd275ec24434bd8884c98c4ca6cb7818811266196e951375bc0cc713f46e5e93af6120933fc351b16e27cb75a98e254a1af4c7b4c0c31c9193ebd8d849a9c378b7478b54fa0ccb14d478834fb1e071924e8d92a26c93126975e89b24c8da7c4eade0640d1963c268eb11264842760690c662e1fc934a858c65271518d951819038c90320d2393c5c69a828ca0611e8990847d1e12935e90327f0912a688d1849fc12b394467ed327e0df374fe0623c7f12a5ec446f8dd4586274345178da1a7f1124353781a1243441c6ea2af0d34265634e1a8b9174dd5781844a72afa6f030a744c5ea212669cad0d45c5853743682224998e96303a3a3d6ebb1218d9214661a48481c650221b191235449990a331b237094f841a129f6390d344132d12ee1a22cbb3466f212430913e2ee4625e4e53f211121fd330d1124cb454648497a470d2431741c6c5f93e464ada8f3986827284a2e8e9f2fe3613f5927b0915e48d3f399bc0d6ec5))
(br 97
(br 136
(k 9 14 0x17aa945c63c2445cbda8917264bd54897a8d6f1b17a6388ba544baf48bb1d362556e0795eb1d530f13e265522958ed3081265521325d4a8970f2c752bf431e1245cbd5445e9518ba6c4c8b58badc26546638fea913215d5b952536a27f8b89b152971374bd2f515ed1e361173f92e952f4c707a638caa987ac45292a3f47ec34256367eb469a27a7d11b3f447c3e7ad10792863623e1e43d2b7ea55322dc909635109547bf40da3ca551f0f8b834d5190cfd0f1212c6a29ea3d7abb10f48d7a1769528e2e4ec56c5c69974549a6bd908d328c2ed6e9509f51a1e9faa443d2a294498fe7d51b442a4d39dc842b5531715223d2169af66e16e7e8fe952a45d8fed112a58af42ed2a525462d56216aa30ba52ab295152b13fc5e362b49512abd1122f5527e8a68bb3f51d3b69a9c2d42ec5e42153174a9fc9da2e54ac58f1511226d02434a916a814a90d31c50ce44087f32aa54a13f1b14652b444d9398d84f912d30429136b50d3e9b9bb1e9a0ada8936699fa68952811367e93905a98e5e89698fd1fa51195530d083a7c524af0f4d9157e8a12b4a513e1e54e85262896984fa14951364aa9552c79d8fd08d93c9f4d9a61f440cf55246dfb2103fc6d36549a646dfad10ca5a4655492f8c84192e5acbdfb0d4c93708191cfc3787b2049b9bd364993746d2f0f0e67e88954886aa4514fda9a7e734986f1dc3d8fa4093c3e91221a4f40aa5362924c913450b12df0f546931b242a2c352f2f069cdd1b31cf21526503ccdd52c744a7d7af7)
(k 9 16 0xbd16e54c0c2556e54c3cfd0fd5288daa57b2107f51887cc47ed052a2564243d4a40cfd43c878fd26d1f215eaec7e91b0fec7ac9524841e642fd0f2a95ec54409525d8a9638a8a6c63aa440a46ac9fc1fcca1fd6ab78d85ba3e064555110216d26a91528a841a06a35921a176952a4ca1fd6ab7878b70794791b204c73f91b2f55221e478feb55bcf4274fe5bab254c564221f53434b711f478cac451d171529ccbe3622e9f81886a062de42991365ba248198f3918e40a7218e7509a8198aa61e07f5482d62eb729ea990c6cafa322dcab98f1947c0ca884ba54bd1123cc0d364344ac845ac0d6e5a43cc85530f588151a3946370d0b1a89fb172075f21a2a4d1162958d8fd1a25497b1b13a4bc0cdf4f1a2484955885b9a67ea553240c69c84fd5ea3c275526885bc6d0d4a84eaa56221b315e86994447a845ea2469893479e424c6f4eaa67b0f5d850c3c9fe2f1b1064db1c58869a04b11027f5a850d8eb1151b78bb28cb531ebe87a6c8d87f3796ab744852e2e4f8814d9a7371a31b3cd24528790f2bd2364e8a563a7a53d1731eb2750f2810f2b19888ba5691a765128428942c7031cff5faba873790aa44793a2a58e31c6396a87c0c9d8b7cecc72140ce62a0de43d264fd4c34ca915269cdd023f4bd276919552865ea91fa9f4e89186397aa45244ba643aaa65efd8dc844f86f2769f4e851d529f8dc0c2056a1025ed45124c89d85ed565f215483193252d044d9a654946724e44e61f2f8cc349c94b54e1e04f8fea59cb4c318ea46d7aa99b9212243f5034903eb4d4b3909f379310a3395290728d02a99db1def1d))
(br 94
(br 139
(k 9 14 0x54b1c39839a7d525bc6c548a949c3c49a472710f31cf24d90f5b89f335522dc4faa6430311b43d033782dc0c40d1b379cd1e1192dc0d3e13f1918e31d214faa50649c88a42222735ac6d0f13e328de5aa43030b58d8b546607474d82a4b68c87990c0c16d530f49ac44f96e16e4fc8552116c71063d8837e952af0955a9420aea0b349537a6c20d168188363a7c818b545857a5506b744893a7ca921e4850f4188dd656a9b5887b28458a42831fa5b95303243235387eabc669621627121e20d5e9b2de8250a2458aa45854557873242af93881a7cacabdfa15e87a3d527949c5440d16053509d49199a694788ea5506274572427e87986abc4c8716696249c43d21589c48aa4287aa4f28f49893c6d0320649c3c2666240d0f3f6a63490328b2720649c3c93bf682cd127465222628313a86a4e1eb11364590648d533988ed0d314e891aa6a9262cd2c6586864f6a691ac51e2dca1aa44deca50eb21533d4c6a7518dc84debb)
(k 9 13 0x1092464fc6d0f12631d1b4faa427d163361eb71528c8fd2a70f050aa519a98fd86cbd262a42a63673152c74fccc54844c3d1b34d6e34c730f24ac6c4ccd344b1d3e43d4112339a7c54a668784793e792bf21335a73749c548d99a53d5f14254d1247aa64223c9fa3b231fa90a1f534992b243234344aa431d2120a2a8913379094f8d88dcf61f535baec2a6af2ec4faa733848af2d62a24e1e06fa1c8c264e69f8d94748c99aa32f43e32115aba431b0afa9ccc90a36106650ca970f2329ce6601ed4e66a3a0d8e9f0bb908799987954e1e9354ac411f535491d2c458d7c52636a2cbd3613f5148cc6e469b1364fd2ed33d86113725686890a126e6544aa4254ca509cc1cd1e25e7b308c723d2f0c63dcdd12d34f923247410a1668e72f12f48ce69f1a62c4c69f82c8d33c952734fcdc5d92f3989b95e733c942284b12ec1be66738c9331cc479e49e8e6a1549490a947854a3e5ecb4dda75313b90827749544f2a9196a9c666625c3ca32cd242a997c3526f7))
(k 8 12 0x3f48aa8c4a8b1548c568c3c8ab4c8a8b128649c561e13790c55a60994a89966b4443d37a9a472119a58c5d768f22a424c52561a295d5e468bc555e4851724228e2ea712f2fda22164266b140fa66cee42524c524e5620c58a8c44a4e2f158781a2a3484cd9bc55a68118a2657622ebb7e8bb69c3427952668a3254cd8a84a942a55d85da54a334c2fd8a5d95d2ed630d0d228d125d8a3334bf62b469a2ec50a8cd31235398a4f54f48d77211066998a28576d13a84fa0ca334c435062d546b11a220d1633546c50cd14f289433da989533491c352ba3aed321467f0b54590609f2f51a9c5199ac50af1fd06454418fe53994b551ac43486f58aee2f1b)))))))
(br 129
(br 124
(br 106
(br 103
(k 8 13 0x51a841ec8351adc2463e908a0a5ab745884c9c22d6f170d71f5189d5dafc2bc508af38a2cbb17e5092aa39393948451a758a2544a93d48a0c41830a0d2aa322e8f8bb37a741172e9ed46a15bc140e28b09c8de955788b50a4c4992a80a8e4e186712bc31a8c388c62747d61a866a24c9aa8d8a27a4ea5425a9d45afc4888b4a9354852d51a0c3e926a15bc3c19aa34c8519161c576bf14b4ec3da776b51843d3c96a669091d76834e820cbb2d242bd2745ec054319)
(k 9 14 0x1e5870f464bf09ea8519a3a1c388a15494d8c9d4255524da3299121509218caf4388c38c85090637d1d234d8848c28313d2ea856f0509f21ccd13ea38c85e937235044d8e32d10f194b851b0c90a325ea4c4d8acc96328750882a8e9330c51926b712d41519499866b12e28e829a29316e51b0d432b12e418b728cd1509ec48d2e21c1be83175f8a33454282a6e3e9d2728b8bd0ba5ea4c5ba76421472717a4ea6c2429328e4e484a35b89d4da864609f24e772147c24e99358379b4d1265372316e4dc5d7e2721ed3b0f645c5e7b2704c9ee461c4a14998735116b787849d3450af44f926cd061a775992a7633012329e850d7422f0f41891a5c8b91745a866f3d908b745c5bc3c8bc6423e499f52e5088f9ec9f41c8d460814d9171713645a7c0db174d916b7276935f848d17aecf49904ca4d4622d6e9d82b149d88fa6d864f4bd27a6311e37c9c4e97a37a6cc59189d14a5e8714ec84a311751891a2e9d24a4c93abd90837a749966a0e320de52c5c132559e93d5498b2330c389261c4c591986970999a8994996e1bc9eb4462a66464f5218ba0e1e48c4ba4c4e9bc4c892a46834ec644398620d261873d9182ca749137a6c4eb1426d224e89b2a29ea448f8c248d179ea5506b7829252832146492a428ca1c318ea828751b53212223eae9937c8c244de4388718a8352c5d7ebb))
(br 99
(k 8 12 0x24a9b1433e9a292b4cbd26692ac42d8f60ca62afd3665843a6d7a28c879193160a7b13d4b48387a0acb58c5c46505589192bc8c9a68f1431f5e84664aa1a944186f5091ebd0e220e323160a7b1423ca0a50d7e9b8b91934c62c1469af482ac4829a6416728f22a1f58a4557a0e241c5c205067d5887d2f53953c3c68a2e53d391a68cc962a274c51f562bf9da4c24e1ed8b05ad9a64241ee0aa74d8a765905093508c5828c55fa6c27ac582b2e2e46462c1462afcd31195891d23b19628d34662a6123226e0a4850569a9e769f0a71c52e4ed424ec9d8939ba84498d624e721ae770f5484bac49d21e8fa4c35a3c28c7b146a18acee3226e4ba7450c049f13a5089382c7c498529e60253c3d364ed3709d9bc041373d9da9da6c3)
(br 155
(br 91
(k 7 12 0xc304e902bf8ba4c28c9d314935089327aa769cac5398a414a3418bd0a39ea9d15404414da51b145e89e47a7542275a67b0c29e93a274cd58881628cd484a31622046d62c150f418a69053451736b1447a7542254489f42650640865454fac512545ea642436c96469d13a39a4d7e9b21e6289d28ea76988f9154962e9d0818bb157e29c2fe3e9d14d8bb160a8b)
(k 9 15 0x115203430974660234cbf28e2b2511f4d89fcf5a624a9b8092111e6d28c415966f55d8a494d328d3b2305fa6c8ca8d3a6286597e51b14829465fa7687170d34d823e4650d3b11f234390f47cf69b4e8465964dc5c20d372353af42fe4a5184399c8f1227b11f4389d2b64aa308f5ea0acb9187b0f64794612182d7d199288ac3ca3c14bfa1a6c27a7b1be1e2bc8f43ca382b2e2eb108ac8e4a20b239c8d30dabf41425cbf2ea0b4313282ce53a51c5fa0a28e33170fa4e89d4b91f8288f5fc943791e16d7f43588af50c43c6f4da748c95220d5e4d9a68f5ea4c103430a1c845fda48ca2a90dbe768f2d9270c31924284a2ec53d884cf449490d5d4f3b0938098a7b69919287210bf416871718a414cd17e4b59b018ca2a1528c9a71513a34c6b47c045754a57686c590ced1619a8524cb116281048a430534d02329ec1862e408cd2fd05589174cd2162d0c668bf58882a9b196293b2653317b2545e028f4d8d312182ac41b63226505908cd13321416464162ec5658bf18a8b32c958ad315972312545c494a54ec66022a5198a8991071762ced469f0a72c69ab6881549575363214687a6c28d371f82890a9cb10a99c93347eae61099ac5360b67d2549b32d533d0952e8a724cfaa34b8a34544867a28d528ca9cab9163d93643d4626d1f012ae518a3689191469b47a754211f212431509d8793e126bd47c05a6c3))
(br 78
(br 169
(k 8 14 0xc308f87a6c8c9254d8a762aec27e87ac490921828874161ea54d88f21e8fa95462c448a1f0520a415215e9632320a29491a42bd8c9ec5493f47d0f828bd8ca1d7647d0f14f9091f8290587aed2620a8c9a2a30c5828a38ca2c4d4aa4960a19a5511e32bb67a0c49887a1d3648c91c148c9ec8788f43e0a935d85d9d5052a490947191251470147a1e9b6191721cbd08747a6c4aa2e11f215eaed6e254c313c4a9a2a306962a2c1be0a4d4e243d6e8caed9ea122e55c915d917122bb588809629b2ae52aed0e0dabb122b149880a3f251268fc5c499194b443933418fa2d6e102a3314bc9192450f2691eb712624c6f4189ad04e226436a4cab9be32bb67afc30e3292a4608f91c1c30c61c163a928b78cd5cda17e80c652217ea516e6194e8f24e24cc3a7aee421870117a2652629d6e4853961aee1ed3)
(k 9 15 0x1172dccf30c2dd1633d762dd875741c618519165d9c59e2ecc35bc945d9364390f4988b90ea3082cfc8fa5a1e9326c5ea2e82aed6e08b2ea8c29f25a5a1e930e21bd6e8caed9e20f3355d2116ea311f5bc14176b2a7935abc3d86a10874d9165d92628299045c7e4b05b5892a4ca1a6a4d58a50d3f5b85bc9492c66d68b093a182fa4c6f93aed9e23290a2a931169f1465d916cf1194f845c851d1771967d5c14715498712cb196788ca4c8b28d3f259dafc5b9868a84fcee3220a9f30cb792a0e2771948830d4282c744ed3e5bc66ae22aa524c4ae82416d6b713d95b0e1ed320a5f92548da634d19414da2771948cb609b5899b199993b2769f276cf09f67c148c96e67a849d88fc5d055b8415194fa2d3b67afd461055b93567c7d170a926cd36196f23878679273b45c92a2e8ad048ea2a90b4c8b8a3938c319e61a2c9b9986189720d9f210935f8a3c85a69f9dc6427cc39d8cf5193b90c14999268b91926cd3619395bc3c27d4616e69a4cb630cd33585bb0cd33d91524d3322a999c45897b014dc8d1e136a1146bf14228d9f0f11d48d0f61b4da2126a30c38e8b730e42d312726d6220e870deb19983793261a3d4f90957186a7c85a64857e23d2128c8badc4788f90af5432313567a2e4f6464549dc853916e6793961cd4ca19e5bc56820ea9522eb723a939334866a5bb3d430f24a5e8b18b90f53d4745d26618712849289338afc1c96b4ecde49a0d9e5b899ac45eb3430c9947c84a32fe471924e30e4643d1d2132145e8629e3224c4192acf30c37add238f89b34c91adc56e4ecf1234d96f1f92c157761))
(br 71
(k 9 15 0x2da9cbb3144a946cf176588ad2c4a367a5c2ec3e97ab18b92632c9994e49c5c3351651ced3e2ed6e242bd1467d3346d67a0c5b865c8451a2f3d5889b272b75d829e769f06d93add176291d485171395dc9d9f051263148cc053e2eca0a2a938b8c50fa36a4d6e24cb5a2c6695abb0cd3891d4858a334ad8cced9ebf13b8ea4e51c1f4bd8ececb651c20aa79dc7525053ced3e5bc9cda51c27d4f4998a5d8464da9f53cee42d323a4ce6a314d34e52613ba7c7449ab4cb8b8a72c45da0269a549a9b4589f49aab58616b8ece56f0f18a53883498b127e878b7a5a4cb62c4a70da87a4cf619b0115ac514e569a6c315a66ac440632549a6bd3583e93392ac4c50da668b13e97b014d82a4d6bd2325493d69a9c518da3e89966b140bd8cccd0682ac5961a6951a66d136ad12a2555a66ac44292a1333d3699ab7119aba424853f2424ace6024862a2a44394f5fcde41c65279989b2dcd32a67abd5dc8c4599643ca92dc65b4e7a32c65ccca494e4cd070f13622ecba3c1424a7d4dafd6226ca332d17196266cb91ac4b68f643d4e1b5a69317eb762848ac4a728cb709b5e89b4652361a8417a932a8933586d1e5870f09b2b8d649afc498a76196ed38083786f8bc3c8bafcab8852b64b230d34382b61e82c5cde2730f272d349837d5d3911937ccc9fa730106f69cf646bd09b918de28e80c6480a6d421b491a5490a85a6c319a4f61e2469550890af487a4695132cd69add7629c48ac440a8c5ba32a10a728d164e57628d97050b7458715dafd9f53)
(k 7 10 0x10508b5bafcd323e5b986136c308b9eade1e1373d8290f69a9c4d91626c8297e8b8b9262fd6ec509e3794d45d5e4848ea9b191174d98626d4e798789b106938289092292a6d7eb11166594628c579468307d335067b1068b878ad1ec8b32c32d5a4a906a38288c8ad92a8c6689aa42cd51a2d7ecf))))))
(br 130
(br 103
(k 9 14 0x33d6c49672848b52b632a30af4196a21eb516a66a0d467b17e27d0629c9f19aa33891921f3962a2c2b6420f29f3692748c83519190a384a73275ab2c6194652cf6106a5c649a8bd8ca8671102b694b53b151620c95495195d8a52f45388b528418df475ec841bd4e4e519529b44198aa3109939478c88162ad5960b593a2e334bd8ca2c42539629095b8ad27e6d040a9ea258af6334b14658a322c56ebb12a29c40ad4da2d4b15eb2ec28f1025e88b32cbb9098a22cbb32c30e1f6f0b7ac82d5965dd4e8721448a1c3c4f9872317665c9c32e4e629a4878c54597624eb565d4e7245d2b4943d97623c9713e836587b0da41a2ccb38c9c5387b2c64ab709f1b4f655d21272694589f65b16122d49330c9faa67b1262d4f64257645a0c9586d204f65ad16a71864990617a20d0236dacf64fcb72df6b45837a4e5628258dbca9c85772524a484a38b840a8cc25ad534592e595475845290258dbd6acb8ca741966998a822958a0b593aa3311352dd165d853cc54133d5d12116a312b539b445ad45d8b52944fa0c95a9d17570539468ecb8c8b7106538a745977192d6316b70f2b6a3aa628ed628c5186d28ed67b10625c83b5a2ccb5395b0b7ada2ccb5ac9c4d55f3d88b4f8b7a09872b9cc3443d5e5196e286629e64222c37c94c509520d162864ab79c8bf12e891c44e97e1471f41adc1161b63e8396a72c58486191671272830484b26f2fc834e8bd50c9632d5)
(br 91
(k 9 17 0x43d310c39f93e87ce48d89b9891b9ca6408b34c8331a7c2d9067b8d82df374fc6e2f091174dc8bc6e121bcb50b54d89b46e429914e5989116d062756b1909d4d91b5a89ba3290b551b41c268eb125ab490d46cd54484cc366216491a6491abe7b1331d21ec30ded59c91727420e7e8bc6e1246c869ab0f09d2c89d908915e84ed94d536841cfd3786c6417a6f2748ca2e659ba1a26f178d90f10f9b9bdaa89a890d46c6f2324dc24a0e3625a8928268a0e1aaf036a9d094e92a2c9121bc6d4853258537436820de890de998e89558a3c2253a4d84a922af41b568ebb0b5869179b93726f431a25aa2f1b9089d22f37169abc3427676276868d88ea3c45a7e8f214c893a8e834dca7102b5236117471239ba3686d6ca74f95b29e3a999c91722e5ad1c1aa6d184a38b96b372a222d1e4ad1b4fa9e32335371071b0f64fa741b5224e89141b544f9628b93729c4fa0c4f9b6373d84b1453a6e6a8bd20537988bb50d372830d1a261c6e4243492ac21868b0c332aee6f31186589165d8bb4ea1a51e37214c88d9aa8908b26cd32d512136b55887b26d3a7116aa096b8d9416aa0cb086d24493ad4a355e1a1873f0a3b5cd636a72361471730e7e22ca330d4a1b577378c8409467b22c3153e58893224b140a6cbb1614a87b9b87b1629b22c57d2a36b0eae50c5dd7d2392a745366e0f6619633db595d2f5210a7254f620cd34f82da55633da3c6c0da894d85b4852a3456b0eebb48824cda3889d4aa6d7e26c90a4c224da30976952444a81bcb512a341b56131f)
(br 97
(k 8 12 0x13b2111b4ba25394249091248d1b9c93784bdc848894254e46d0d5d9374851b7b98cafa7e54d0d2733787891c5c9baae9f27284d7c57e7246e133f063a9e6229c5e94e4aa4e730f9e92309d356466f2769ba468da7dee354c713a5653563cc45291b354afa76b213b572a71b9ac84ac8de112d59184ea849ba7b25afc263e9b0af9be6e4367e46c1975f3793f370b528d3a2d61b3f7b9350b58698e6a83792f358d9c48683792f358d93563a9c3d8bb1329bab94628e37378fc649f8da638aba24994e61e21a5b1b44ea1a27444a724e5328f9ec3d762ec8caa68698e7b05285f5dd653b5713dac844aa7219ac6e3e46490ce48ca7254e429d1398e879908938fb1deed3)
(br 106
(k 8 13 0x169908b184a4c12a932ecb123e256937b9769990849a46a309710abf1bd26bb9c84ad5b37a4ca386f2fd271f12e5f946f712637aee132712624cbb2c45d8d17bd6409a6f47d76135ee083bcd1d62999092324a930a14c89d0da5e93b2392bde7209d909bc9687190ac444a4627d23242936685893b2392c7c908269624ec9646f784a6c639660f3214d8c72129b388c7283214180de9b1b66e434bd10a4ec846d41d1d7605b44a6c4868e932132310626c37aee6f178fc649086d848a3212af688d1132bb3784e86f2b67b96c245366f198b9390838bc6448d468c89d90a6448d3a12351d6e5b094f90f4dd19276a3c8451a322764299132d109d908ae9b67248c4e8db4796c2526c5)
(k 9 14 0x26cd34649da4c43eb2378f61ed1d49c8c425368cc5c91a2e908939c86326cd384a329f1094953626e2e31c8ca12a9c6d3e49ca9a2e91a6ca9a371953827ea131d253da6c26e3323153232714589912baba435908dd4d071969a7d3a18f310f3211a7094642327b26e6e26f1913e4dc253b4349c7c14f4747a7e243434e61e43c68a7a8f06f4e91f474984e99c3c8da8f0d34f51e87a3e87119ac869d64d2485394663a6f1099388dc251f8c89d23da67b9188f46c2751b41884a748f46cde9b0de3d865d451e23e6d24a489bd3b198baec2426f4fd3647525112a791f21699271539bc644dcf72147431e722863d9bc8f90ced2647c8f2326988dc75366f2128c91f33859c6436a4246d6a9b34eb27b23a2bea64e453c851e9391849676930de465099b86f2d444c867619492a3c8cc6e469b12a3093a435124c96a848c72764ad34fbdc9398aa998e18f275e943136a72d49bc5d12106cd0bb32e2e1ecbb32e472719a23d7a2d61a9b09f86b153249448dee32e8f6122e9da4626cc5a3c6ca398ac70ce0cd4dd4cb545e8611f4dcb4b526a62c5e36890655e89d23ccb21a32d7aa398e4e254195062ec7ba3cdebd3353624c8332c9f62a66420f79a926831368d9966f020ea64866f4349d1c27aad996c7938cd9a8831bca3cde8606f93cf5358dc5c536629291f0aec7d372524f4d9ba372384853cec4d926658932426f5dc5c2af35040c96c33f212aecde46f7136177378b8cd91c7c5a94e91866a6c63b2c38a6e65d0d3e26e4eec29b26ebb2425a94d63b2e2e24426cbb9bc840aaa762893a9d0ac749d1e32b1)))))
(br 106
(br 145
(br 140
(k 8 12 0x48492a8c1ad461b576bf146909218b8bbaba0c1070958833e1283668bb26c24cbb30ecb3721a5d99e7109dd95622642f4faaf2726f5d99e8390d1c26c5dcdc8486f27c9966a0eae2ec84a2e4ca0d471f11e20d9e14675264bd35893186495669728c1ac5b13a62a8d3e0da40a8d9e839d85f8bf37a7455d7e51b145f93e28d9a92ac53648458af417a6f33d62518cf1bd9a830a52ae9936afd77331175899a30eae5b4cd9991730c7d23a4ea65462ae972fc17e994ea8e6a3364248467a8c4fb344e9255284dd5d32bf368992aaa10b69093a264894bac453612928af9989350b357b01)
(k 9 15 0x1214e490a730109597b1f485261bc37a3c47c8576a9121243014990151b141264f576a9068cf57667adc68b16722dc5baec5d8a3adb1468b3e420995d98c28e72c524a9a8d19e8d19cade0283202448bb849096782550144a8c4a912bb318711ec5e9626b09f7b88498c9f8086b67a8c4256224e02b32124247d5e9661d49e9bda225449b44e22c495344c6bb93868a130127424ebd57e12b10f79fabe28e3ec31094057a13b2140418cbd84ac6be2f5350bd809764e90958d7e4a6f4d8950ca1366f99896d1e12b112692a131f08f9ca124754611ebd90bdd5212d51a644cc0454867a8cbb4cc8496a024ed0f0134d69967a8e72126a914699146cf90b4425a75264cf909624343acb5470962a5c19ea324e4e0d13c8fa3449f41a8d8a14628d6f01314f78d8cf19f091015198c404cf51939504d10cf84d6c9c8d148c05272715e21307488d14241f4ca3ca6546c5359090848fb07499464c98c1a26b6789724c4e5094a932a33189323cdf270de344990da3ba4526c55d86f5043c93b9cc9424236a3d2612d9cb156ed10bb31427c669bd222c4f301a4c5c4f96e2c4c63dcbb4044b52a488fab1a689d314aea5aa6ac62f0904d14157a4dee21a9299b650931be4268cf5760913ec85622151d11d3c9b602244a362a6536bf16e0d1629464d4a97ba0c7b8b7678a94ea545e8617b851add9e16e5133d3b259c88f1bc9d97a4c8ea2a53af70b741b3c8b84e63a33eb28368932c59091d485392b29084ab0e72b73141ec5b28eb22664216c619ee733511d4e52531a2e4ca6a30d172664208f379265653944bdccd5ea6e02a1))
(k 9 15 0x99628c567c8416e4db0e3e7b98a28d9f394042427ea65411ecbd498315014ca7e7606f44a6cfd1eea96184a94ad1139226b6631a290b159e971861fa5bd659e30c5496e61aecc50c54cb3e420c654aecc511f12abb54b0c5d9261871f50adc294a128cc662844d0468a4aa15bb3e730f202618af116a56792520c3798652d071f12e41aec4953352d0630c8b49542cf266142c333e9701438c333c47d869293580a84809016199e9713e47d6e24a6d22d9e835182652649449a66762ed9e97276a090f4c9519285a57a9327ccf99a0d63192362653631516404b104da654a9aaec8c89d31516404f7315329f0f7316725fc8f28d5140632255334f44dbde82939d88c8a168b15012728cc7d6e132a30b7688d1505274b0d12d9351a2c50fab751cec9a82eb15425ba2c4d4a52c4c638868a02997e89d22c6d8caed9ebf1365d89ad04679ec9999e815189d404c50af629e4b123ea308151b3e9609b5eac47eb144d89f9d8a347cf69d08113a7e97a999d88145b3ca784e9ee8ebb9085baec928899ac0454c84296a39980bb3b40a8d9e28d215dc64518f628d8a2cca69197ea8cc38088b14a25502a36784c9526f2957679878cf19e2658b212d24f444cd61f0107ea6ca34cd3a628a36783357b550cd5ed353580c65424646f2dc24f7d4d5225066622d3216f1f137338484089da8e833347e329d2325b8488af90d6d1f4cd36b12768d82dd234916f090de36903194d9352dc2053f3345b1468902154b72045ba32839d89aa7cb72328145b3c848631624ea1c3690e1b47d20cc6999a827a744d519506ca2bb35a7a64de122a0d251952aed7f17))
(br 103
(br 142
(k 9 13 0x22c52946cb162bb1194592346576a114616f4b458a4a32b124e62a6445a9596b50a3a584ccd4b74588cab469264b15dafc349322c499288bb1c4fd314f214658b14b7968994e42d8b75dc8d4228c5ba2c518b13888b6296f3b1322c4e27eaed7e1fa5b9647e98a790f2b116e995a8a59ee2ed7ead0fa5a8da992c45a94b3c8cb7b8b558af633610b5988972fc1fa5d1550665ad64217e5ad0c16a9990b145f850e628b5aadc87898a2c4caed7e06998a428b06990b2d6afdac8992c471314970a39d8504d24cadd1650445932fd5dafc29642a18996284597448547459a445a95fa0bf484d24ca2d6eb5a48a12d42dd16659a4993443896ebb0bb5f85d9a54216e8b0c59194acb5ad4e722b291a7c8b17e518bf116b528d3227d635d0bf2deb15d9964f8bf45cd430ca39da560eabf4580eb5951962832d59659196418a5265462eccb7b93b22c52932bb5f9b4539066582c912fdac883588bb32deebd8ca7413357316424ccd15042de828318a79879393149d94145834ce4fab75a93916a22cf2c5282b72ed7e12e41a6495841a949965bdc4cafc5a83e93a5eaeeae65ac6330d)
(k 9 14 0x1facb52cbf2430f1065f890946832fd1628cb113e519628365c642f427d4b5e9462f562838c8cb1fa952941bd2aa5a32bd1273151965ac56a162bb13258d857e8f1314845e9ec29547412c4a1878a30fd6587ed6546a5056696fd2de42bd0cb9396eb15a94907ed05165da65095f8bf0bb1029aa8d0622cbb5fa6409e9f4184fa0d465fa946595d5956f5850666af4418f614a5ea0d76125a9935b0a0d96b18ca7461976658bb32c66c64c52dd3216ebb32c30cbb5699b195888ca7cc30e230cb18c8a15baec27cb18cb2d7a13ebd28258a8cc318630d7a107195896c2547120d7a2dc5e9071958aec908bd2c64e6283ba64bd07541ac632cb4e85ec6452962c556c2fe6a6288fa8e328116e58837a857a232bf17a162719a858af632834eaec5e85dc8452a8c3aa4ab14e88f24b193156acba9884d35414d4c5027d46c52de62266423145aade9213540962a30a34f962838ccec504b1519872b26a5ba32464a0add320838c96f4130d7a213272dc41c6562bb1095e8b558a6a212b1628a0c84b18cb2e1b23))
(br 139
(k 9 16 0x8091da8c9480d3429d0224c9b63aa480c6480bf4448a754853b1cbb87a3227a51cd48c9195196f4d23c5da031b236fd4c82ed6e7ea647e9e429d8f1952a844c8fd16e2dd32206331d026cb7217ea32a54e86593651d1f1921e8f94747add62b509b8f8136fda9a74c78083f6a693a75765a4c72666391f7ed4c539e6960f632d3e9d1361edfb1f2a631c9d3d92550ccb4fc042a51e2a64f4eaee424845d8f21026716d2737243530939b86597721246a75d122496429d196c75889d4c49aa625a4a99e87b1a44ecc6b301202406b319089a0ad240531aca54465265da4b2109d4d84798f695485da4d5331c9d8cac453921465762327ea9c8ca4cbb9b893639e61e16c7b30c9b242bb01b527014d9775328254cc3aca749ac6c2dd3e0ceb73d84385349aa586242a91214fbf51621c4f86d47b347e89e22aa69fa674387b27d9a8913331eb29d4d86713c3f59a1ec50ea759506426f0fd668b726c5b937411873590a3d77371016197645426d870116e5a66aac856c86a6bb47890aa2a90bb9b987594e812d014855293080a250e9b63c3c54d4e29c9d18e536a61cc8f21e9d136c7acc050e18e4e9fb1f08f3d8c74f8c3929fb01141378f61ed3a2252347aee422a6a711ebb09305547aeea7010f69d66c65420f68099719232197471661ed5f5990bf4b711b5b86f4a84796cc743a6c12a1a50e9b1014383da24659366990bf44a91d4dadeb206fa0943aca6c47936b7849411364cd97592aaae91fb2c86329d121505fa5b9314848913790bf6b25048dade120cba9a1c7ea4b218ca9c49d19658732751b133918de8f4dac56abd)
(k 9 14 0x2c47e936a72ec7e8b14da3c54936448fd2667edac7ea7b3b26d4e29c53aa562c721a4fd1f13a86d7d3627c90c34aaa75520b1549329d09fa38a3976fda7c6c4d84e92ab129e8f9d552c7968b12724c8952c5529d0894d91f29d530d1fa4ed522675f4db1e1e2c49d0a55196228d337bc345e90e5192b4ed62c78ca5c8a93a44a025645ba244aa96aca0229f1b90aa4ea1faa747d014c89eaed154049c9529d1525da2a7b84faa6031b9185e89ea5532bb087485529ca74454bd548a79d936c7878bb4045497a9d0793dd7ac78ca844e96244a720bda3a3d1f80847ac4479129d0a54ece463c06be2644ca75fa2744cc044a91e4488f9dd32b15b8bd196518a38fa749699617a63c94cb99a3eb11625e8992f53a63c044e98e86bde32b518e09554b1e2a48443d8f3912a87a42a912b1f4e89cd3cacc6c2dc752652b1f18e8d9020d68f1699db1c9f8a5a7c6cf25a52143d333d5385e9328f12a256a69d0518690f4e88f3c853a743c87936a3d333d10d274584f24ca3e9e27b5753d0d54e1f215d8a72849d2ae9088727e364b51f63aa418e8754af40f26d0b78dbf4838792869f212d51e998086b1ec17c4c5529ca326f27eae21d6a41c9f4ee429d0512d67e9dc34a989f0f74f9db1deed3))))))
(br 123
(br 97
(br 130
(k 9 16 0x2cc25c739084ba765ebd2423452122213b21a1c7cfe13f8fb44a588fc46ba475259cb1c4c5114ca730d05da0d329c93a24d116a8854e58f214d9391765e98f2121a4853a63c7e6b3b0da68909464a2a5c8caed395e8d1272bd2967f1455ec64e64fcbb090a7251cd6769f13f3d8a1d2c7b3f89e9fd36b3038ce4254894d93938c8686485092c2224e23fce66a0fe652245384f4d8931fe96718caf53a13e3faf427d672133f6891d142bd12a9d90a6dab23112226225292117a42b4441a96b24344aaf463a967221e43cff390992249ca562227c44af6b29189552923564e3210a32644ca94fed1a191f08fa5f5d68a1b1121b39063c3cae94aacc7e769ca5f214d841da40da5697b69a1a245e95a2ed3a274b79cc972ed122f49d4cc843093a5fd0fac8bd27c8697a63b784fab443d12bd13e9da1ce66a106529329d4845693ab315a4d46f26a834eb1c4bca30d13a4b91213e892b83ba5c7913e7312e7f4caf6331b1236893e5e89527d5a0a3392ec4e6429f2ce9f92a54c9f44af53a12f88844cbe733b86959465390938ccbc1471fac83923a6124a9d9cced8ed3)
(br 145
(k 8 15 0x264752ee7ea93442ee1226c4fb4c972a622bd17a4fab61bccf5d869c4446450b4e22bda29cc689199a8ad2d4b33442547d4ba6d1934e2226c26d2f1915ad35e84bb3c25d9f3f11d8a8d30ad69a6e229f9b91922283a1ed3212879eea68117a25cb53f8b3272bd4d9392649ca02bd27da62ccb4aa6bd8c8bb177190bd4da5c87a028cb4c4fd765ea855245452cbb87a13351a2455092857a9b050aec9b5ec659e9d26a484a15489b17b1917aa9889014d451a422424daf542a94665e292bd34443acc599a25e8bd2ccff4316650cd42b8de0af498891d2f6722a6abc744b8debd90aa61f1b0714a9426889f2857a13ad11a24f880a12655ea5ca19a8cf09d2890967b4427481848d244af40f321679a24057aa14d91d27427e8988a42bd2422f622a11394266a9f8a7908a75ec3d52d5)
(br 136
(k 9 16 0x112bd4fc6c8da6a355a227d8e1ec7d12e3388dce4bb36a257a9b09aa1e364d52131cd59d83b0fa43a6cbb5eaa48698e4eccb998c78d90d0694f93b6397b374d84db1c25c47d129b5ecde8631c86ccdfab517a4852f4096b4dcbb97715aa6dad0e5eb1c25d7a2f552cb99829c9b25d7a3f5a21fcfda995354a04344bd3f8d17e87e91d3f4c6832420f66a7e8f26b54b54524a4c55fa292852b2a4c54294ad3cce5362f6790f29b54b1e761943d0812257a9707d448975ea849c8a198d2e29252a5d7a294bd68953599fc2793d50cc61025ad257a2f5a2598790ae43a158e9b10e418836881e692bd17a4cb452e34576fd0ca10b493c85e90e4c8872bc842bd24a11497ea5c5454d9ba92598d563aa68314815d8e83089368fa509492c4c73ca1c3c9fc528ca3e97a525fa97bdaa6370f1375e8bd4dc4b9070d15a5eb1c2b56619e81868975eb2e662b49f1324d69ab3137568b521e8510a83a6b1c1523ea652e13285132a510e4c9f5070d16a40489509352d68793e2265f494baf637190bb5489b9f4a56884d977452d65d9364fcdd7a044ad50e0c2549b48123e97a257a9b638a329499344bd2a49b897af61a2a48715d3088754af58e9b99854af45390f4be92a989722ad12a49f9ba040c32f40851c7c619c9555491f0bda096a4e4cb2f44c345689350834a154e142b5418b52b4bd448a53d869144a90d243512b51023fab4338f63fa9454833cdd12bd4db1e76d3)
(k 8 16 0x2a4539317e8fd4e52154a0e370f13511b5eaa60246c5e8bd48636638892661a9b02ce96994e98e061a4cbc63cc636fd5a87ea74d5151409329cc342750d35672bd0a14e8b4a0ca16aa7e868d51e4a19c8971e4a15a4bb0f250a8e42a91fa5243cce5365a47928450a6ca354b1c434a0943359cccc1fa9d26a07b35b4a0c790eaa1548546769b4d41e4a114b699d93d284a7a0ea6a9909350bda89e44966aa19cc6e1e17ac70539ae5f0d13a16abd63814b6d4194f2f86a6c20e7e275664dd535e8b313243a0440af61acb8c843d07a9a049c93f20f535493f143535e93e9d17a2f4428c24ed3aa59c8515485ecce330d101548436725494454af53653d0d47c9ca332fa59492a429c9d1066187a2b399db1da71d))))
(br 103
(k 8 12 0x9350af4d14442729350d195e92a1ab3913b19929374944db56121aa631aa9b68c146a8575369942642265091cc46525379322849b84a741c501378a11c5199293212e50a6e128f20a08984a6d2ed55e86954d052a64da64a9942bd2745189528cc62129d389054db55a3230a525e664ce2223b335e837cdd1d2f44e6670d8788cc3423d7a28c93a333386c456a2d45aaf450c86a4cde28c51c656a84cae0acb)
(br 106
(k 7 12 0x4bcbf27254831d8b39344539a2a997c3c0c59ca42990fe62b453f0510f1052658abf68899202d14153f23068a6e0a1527920c932fc49c16764d49b24c57935878aea65095f98c848993c92137aa424c634b86326c485370526a54c3cdebd21e5f90917b0f9a8bf44509133056290514328cc64dafd264e449495214444e89b5ec245398a224994dc14539324e9530f37b4646bb)
(br 130
(k 9 14 0x31c274cd4c9250994ed74cd8ca129f099247094aaec275324be1211997a9c8693a998d84ec644659aa71194ea64a299a254834953b0991acc639091212d4a3336330d31cb3978c721a63a0c8698e6f49b2ca1a4aa99394249ca129b14f19978a72d4d154c26aa79c836a9e332f8d93549d1926c4252a92919538950e6a72d6a68127249e122d52529e3242499498b54fa749ca32579199790e264b5494d14fc6e460df432724968e932a626432c256214e849ec8f0c66f938484e628b09589218e9bd361458f95e4051e9909d23cf6a723a4dd2558836a9ea66f8cc8d761bd432863d8a726cde2d45aa6c37a9cc62d4971ed672f0fe97a1e2432f43c7f4b92f087ce5218698f3b26a8ccacde93658992d51d494266732b19650d362256625c9fa6c42536c71124eaccf72f1a24c84aacd0226cbb47823d2f49632b515380a6492887d4e02872424aa4a54e026f4ec8c1be4a4c84ea1aa986592b39639bc993454a2a70956a4c4e84ca764628b234d89521a892029924eb53444e53a63c96762649311992a74266429ca12950c79ca126195a7da6bd)
(k 8 14 0x1fb2f4bc641e4931ee5f0f13eb508c9ccf64d8399eea609f68d0c5096b272a45ac66372301bd368ca5c37a843da8a8d8af9bcafa99cc4646f26d2e54c7b1bd428f91aec99a364ce5e0f2242799da4e1e04493731d37433184bc65672f5ab2c23c4798ecb9990132d33495411366591f1d21a1bd25638a0a0292cfca0c3d1e11f4165a4c878c78f9ee7626c18e614d84d98e6152966cb0c74d93f13284d4c23c6f54b1d96931369f9664fcb3a2aa6574a52b58e23c47a5c9fa6c56b1e767b978930b5a4cbc27e8f9287323d2fa49ec26d1e1029b1368f8e86b0f69b97cdc4044cd6cf610e3d8de8f5dd4e460ad9b8ca49c4ccbd1e63d0c16646448992b66e4dcca86d6c2265e22461998489cc650e6329134591a6c0ca8986866a2afd1127b479332d43c9532563ced3ed3)))))
(br 135
(br 97
(br 103
(k 9 16 0x4449929452cd426e228ba6a9514a9ab4426d163f83fc4445cd4c24ad1915195c45354b89b1fd055daf44592e12a975385ea5d6222a5d0ba7d51be41a29b27ecb9988b9d8659a3334ec3f9192d5461747d266bd4bcae6e12ccb0bd4bcd46897a1e656a9a6e462c44a8ad4da3252ccb7e9e47e93222b43464fd51ad62e13d1f52ea727a3eac4254fe4dab5f281162519193f56a1c44d4fd2e915285471724295c15162c5412d4909028902ecae0b394a93b4cc90ace45a676f08ba5a721bd775308ccbd433f6968a859686835dc5c5d8fe12e5dc25534dc8c3f890d2c970debb4489b848378fe38c8c3f8e32b9cc157a14a5da0c4ca720df4914b399dc744b8bd2945d9bd37236883fcdcb28bb1912d5dc1c26e3f3914626e0f3305dcd4e23f89b83838a5c9b8719aa86732b0a325838a5ca33d8714588308751a84974d81746d1bd069b05d2c66a8ea42715dd0df29d09552ad64bca314697a5d362c4a35d8952c49cc74f9659353f5192a24ca728cc742ed624f52ef99d93902554658d35f297232b595865a5cbb0bb419094ba6e470d13b2d89599d261c51612f49657194b86892a971393fa327ea2d4a1a34b0bd50cac4e676464fd1fad1a596c256762551995a5d4e2247ea548ca84256761f31995a5d4612a97232831061e52aa50896887f18c794aa8d76d5)
(br 128
(br 124
(k 8 12 0x1b4d3147330458a54dc5e673d2d6a985d116a59dcb48ca72bd0b74a8a998ca9a2ca19399da469596848da6bb1364ed5396a94da29c4ba941fc798aac4fa24291aec69a473912e459a7375ea3c4857a548a92c44da94bd99b1c2f6962f5761268894a7f4d45ec667612a5996f3d91b54a9a6a20b2db5821d05a9cb443cd5764b4195320cabb43cd48ca2b179986b2c44b56282a9454854a2cde2a54a1c47f2a4d349d3c1a6bb90a2a25c69936bb969748f85d1766f24ca590a5b399d8d327212e9b34e7a511179e9949e8932ce73050b79ea6a9cb54a585eb4c69a4e7206b699ec871059aa86835dd4e469d)
(k 9 16 0xcb549769d2845382dcfd32a5576195534d151a6952495fa0955d9534d0da2d2959e9527ec6cca28c954789b09b539531b63899464a918eb54ea944a98e455522a4f216a9531c638f22465ba6a8332aa67a2d53ab10b14796f119a5a2a50d77594e98e26ca89fcfd2a6361fa5d89b2eeb29d09e0e2955da3c26aaca1d36c724626eb31b5088d9fc7e88f46c2c4cf334d89d46cff595aaf41164daa62e688971ec8ba6c8b5e85da54d107f4a9620fe950dabba9af51e2d41fa955d8a69b4650cafd54c5c3f52a52b441364ba245aa643092ea12a50e16a7f3f52a25d62bd8d82b3174d826cf2a5a6843a6d7b3314a1364b952895ec6d8f1106523cb58b89ca3c4d44dcf6960ca5d1322667a6d5dc5d2a5992d0974ca95a24e4d36380d24f34e724b9535da2c5dc5c0991a6732127335aaaccc74e8972367f11ebb2842ed363f9a69d09747935177534e84deb3218da249891b07f2746d5dd4e429926e8d98e22cbb2367f13ad3a9ce57b0513da991b8b8565433b9a8909535ec643fc141fe43230fe4654b1714a8c8fd50cd69622c13aa19aacc88a6ac71324e8f2d112a4647f5393a0c645cd542bd9c92327691c8448e969dcd52e14a4ec5c264529e62e9512a4c93ad11124a8714eaf576d5))
(br 138
(k 9 14 0x2547e8fe34a8c790592053a63d643caa4a19362d56e31eb24b47954ac4504a116b490ce308c734d65367e8aca847954af44d96e525a645d394855228c8b2f4a4b45174780feb52cd24459666897b3925a9f9312862e22f3d554a190aa53a12739224fd13b142939cb4c998a15253948676a963c741a6795e85ea2f2313f22d7b6b0839084d952838b85aaf47e976933b4084097b2b0794a9a28b97a50c45cf29b256b72425eb4d034908bced2baa8ad3c82967a589f4caa99b89311214ea4a2f594dccc525fa10aa76985d2f42e85d5697ad3449551945ea85533b05d2f5127e8a717a89698bd295532b63c4447a2e2cc584f28b2eccb0479e4a18b8b113a28e1a95146a7afa6ca6a7219d43aca2231d0d5190d65aa451c666621aa329a50cf31716e408cb1195858984294c6a31464644ed0d264f47d2f49dac93950d4a0cba8cde227f063a96862c440a8ed60fa4e97b450a741b1eb24853731e229b03e9966e4b5192853a1f41f49d33a0c43a84a36393986aa6761969b2dd1714e2a52a16e95508344bb43a2e9b27aa5976a941a742e8573e81fcbba1a0d412853a5ed150d9184ed334ea0c4ea9c5488f528bb5086b4e8afc8ca6ced4f3d18e5e89da9cfa4ad434ec84a19433092308f95d344795f4ed0e7a950a73e88112691a3c9dc352a12b526733b4ea8da6f9)
(br 143
(k 9 15 0xbb5e9667f0bb4a946b712b9690d1e6969e90d4ad46a9054c66a62cd3f058aa458af633534e8a585496c54a8e763443caa5773f0bd8cd4daa1399adad5305869654d4d358c8d34d6733b638588892c4a8912d5a5c649984a984449a65aa8e773986c7422d7a12e54a6a1e6433b2d69dcdc4c9a25e8d34287934d5353408a72a40bb6d4acacd11515389544af42644aa04599744d9a654af5120f254d4d4f3d0ad152bd538810fa9915a5d09b34cbabd44c843296a5994d548bb0ba975eac6360f24e56e7ea54a90b73f5a2599528714e284a72252e548892a576bd6a8892c44991258af42b85495d4e0a3699365495c3f449633b1424a85ea6ca9448a958a1d8f1111b3549d3f89d296c74d89d2eda604ac46366a9fc63a6c24d8ed33c88da1aaccfc869594e9ab2b2566992b26d2e2569b34d76bd1374457a1bcb715c2ee6a5ba764286a2c21a8d9aa7f4292eb30bd4b6368687f2ddaad14490d2569acc41b411335b4af6371117a6a8b78688b2dcd34ec853248c4ad2a689c448d3a8d98e9b09d35656b70bda998ed384c14519622f55312e4598e5189758dad362d6c714753a590d3548b1aa51d4d7627a9aa0a59841aeea69d4344e53da583ca0a8316ea9a5576d591841a749328c972ec5094e5893a22c6aa86bba9849a9482a74a72c4c213aa125d46711665d90d274d50f2b33d9462cc4ea2e867f08b9b8a341c8cdd539868bb25c4352f0714251ce53a12e9ca74a763a6c4e88728d8e11930a2231e7b4f1079e9470da88a59846394ea327672272a390aa67629c5b95712b3941d2e5ac8290f352dd421a25da86a69d29a12aa30e20b137d452b074bc3425c4baed2a152a31529753b5656f9)
(br 153
(br 88
(k 8 13 0x8517abb0654b6b2a90bd13a5ed668625b5954854a6ccb2ec32aab1b9ac2426d5217a8696e9617a6765977191025e8bd5492d2f632790fe146cb8c8bd4dad45657a214bb8ba1a5a52d54865c5c4ea1ab32a435b1cb4af6331d10a1fcbb25d2a0958da5d6615b196388c8fe0ca47a24814da5c4b8de3caed7a14a650a742c742a33d329f4328cb3c863a0c7abd54c44429764b55210aad4091e1526b638cb0bd338b33f98f4b1963f84c93a6513abd3398ea910d3283fa3ca1a329d5eaed06194bd063cb4ca434c75ea0caf92383a752ef9)
(k 9 16 0x10ebd26a5289521d7a26b19a598452a143f49ba857a4aaa4425394643592b415997a26a5ec653950935344950febd4b8a122e831ac91a6a8ba569554b544084da1d7a4c8950c25e840cfda687548c72f49aa1a21d17409662058e5ed2c2b33f2a6fd43aa632294b31321328b52c344094ac73445091e688714aaf6731d15269841aa48f3450e41c2162f432862567583aa40ea6f21d52d34a94b4e44ae72d351be4519523f486a72a918e28c6b5497b1997817a79265a2868accfd0d54cc45998e5e863aa686cbc6aa8d53191528c9363549918c2d92abd11b31ace6a17a7926aa16885150443947198688ca045493651142632f58f398e8fd425191093f519508fd464f2611423ca1428d423caa62e2f51731c5a5433534c68a565262efd0d55993534da24d4671fc8c9e57a15a611e46d2f58f3918e3f5a24d4fd4a84d67295236658c74dcbd7a970d131d3621c4f4bac769a148b90e12b1b1423ca8ccb2baa62226c6b069ce656272d335a3c25d3625c6a94d86aa4508ca3093a43450b549dafce656a304f6be6f4a9193cb2df2a708d9ab352728c8834cc340df538c8994e52a3caf41e57a2a4ea0799cd4c3ca8d32d18e85ea74a9294a191e9509947946a11aa8e91b23e628c9e62e2a4d12f42ea5422ea9aa4f22f5433d17a4aa3c6897a4f49e97a7954b56221a68f0a75e95a2a5aa791aa34d4e568d329c83a86834ea1c868d5a189da2caca0c9712dac830cb66a88a46878382852625d0c7f126264d6d347a544a875508d53ca8df2bb))
(br 158
(br 93
(k 9 14 0x4eb444eaf50d44486c141422ca764254e5af908b356220d328943212226a9e42dd3a6aa244853a5a4796aaa63a1429d1268f0d34ea1a6acb469911478a914e636ac85f213654a867914a889529a9faa191e152d55ba0e2f3b11e3c8952f62212a5ea3c3796e1bc994e5a69d2730d828bd2544b942174439b4751bda69d1a653c35f21fa971e5ab2b0831bca1448a52a6b713643b4c344a2589bca1548bd484d13c8b7434bd05d6897b098292122caaaa2ab88b9085d34e7e95ddc2a5a63545e92a295aa5d4194225469b4469af4a93cd4e220bb35444589324aadc4d4fd4ca92a507a444a29690932aa4a1111296a244552798bc6c4194e29c868870de834e91e9b34d7a2f45ea744c9426aadc4e91b23d4ed368858a3c7cb54909f33513a4b8994e4a1be4ca3ca6c448654c8d57c841a64f950adc4e5123c9321d47b43435a3df2d34a89b090db6a6831069c994438b1418f937a747cc342da32a562d0f52a2f54d41b555323)
(k 9 16 0x19695c142de371712a26d7a63c4495a37090799da56f9084a544eaccf93f841acc44a12953e56e851962f4c78287f2d4790fe5a8f317908952f41fe6a5bc5e1232ca6cd54307f418f29b106b77cd2c95a363e53611284a5488a46565438d91195af48dacc478c659895918aba869595be4fe972aa3c92332cc70f31bb488dda48d9e6422d296a433b0674e8ca9b0bd49b2c2dca53fc6c294fe499e62e294bd1f42b8bd639e426cae3f9962248452cb41952b234ac2046541b2df2a91050bd2ccc7b4c744d94d9a85b2856e7ec5c225a22258e8b9172ccc718ed3428b31fa4db1d2f1103d2850d345694863a1265b96ccb8b88932e22a91214b9353f88525d36215a653557444cb54be676264a94e43f612549313cc5c9a9fa1fc9b3f48631da71118e25d099a8a15b8854253911ed131da7050858889b2de7220451a85521fc9b2a4869ab5f4b9112a41bc4790b09a9ce5a6f99585bce44b9a650912162408ea3d1449a96e37a855226c40aa4688a563b4cf31d069a6b5384c144a9422f4d5448ae1fa991a67e9e54a54ca995d531109e13cfe31d0a3f4b7508a53f4f213c27ac412e6a5ba22a10fd889e553178d8f90d113d0622e813c8f90f22735f7ca544093ad11f2bd4ba6c4c9f24846ab469620a6aaccf934672b71a27c87ca54d19cb4c1e672a283599cb74bccb4e821c6f8e8f41d43cac4b6578d9213e61a254a32966b6aaa646a7))
(k 8 14 0x2a72106ac84f244a72952b21d46aa1c79a594646d0d5886acec4b28d5390aa48daa6224a91e5aad10f24aa4258896272951aa792c4c2126698de87254b127279a9af42f51bac8a1d4e422a454b54bd2952a22519126bd236a95889528d422f4d524c242478d9aaa53cc5c4c57a688f210d356633b2428bd0ca1aa68bc6d12224928438daf67305045d12bd9d8bd95844c8490962a914a58a543c9059c86d44af6362a49517a896ac444e52da1830a234f4e4a1a32232969869e4b6729d0bd90a322965ad5162828b10a752c14c251c3676254ad2f410e612735369a741e52ad50d34a96251c3656f9)))))))
(br 103
(k 9 13 0x5e8a368c14f90b12f4a58b9f33348c5e9622241a64b394260a25ca3142937c85fbf468c74518712552e28c49d0d0741be6661629b2dc20ea6bd17a2663ad191a74345414e60a28c93255f214699232a5146b147420c6fb58a89069527526162832566af99982dd625ed045eb44a495b55d214183ccc52a2428368a645e9630991c344b84bc943452e95a1895498955190d22e88a72951324e9124a8954b9172748ba224666ab141af42562220d3a4d51126546d11460c6974abe6661c4b71324992e2c49d26425c9958cd448add06bd1173c86b4ca544b8794a9324e94620a8325444a8d6ed191b5452a0a9087eab3114a85da0c41a5d7a0c54c8faa37c8498c682ce456c843c89e4b96282af40aefd5190914d41c669624d0b170c59e8fa56be48291116aad9083ca9c26e5e972c57a266a72bc4dac48c9fa308fd162b515a7993a8e2e4aca5c642153662cf44f52e7d7cd150241424c5ad0e0a91c844c87b4147ed05024157626440c654a588465273f502a35ac5c999050264af435dc5d062ec974992f2c646bd4e8a52c48b8ad7ca4c264818b8b14d493205f2a31f23e60a204206730513225d2625d02f951cac5052a26493a828151a5e17651dad35589194e63a28c2ed06b14d46f14628d2e8112a51a4df33328204d95ceea5204348f2bd22e5a840a6cf2b1a483cc9cbb24e1dd8b214c89aa0497af420506b184c8e1acb)
(br 106
(br 93
(k 9 14 0xf91f25d095405662cd7e05d7cccd0735119869524cdf2a52660fad15196612ab35f8f917aa91f454a9cd14185e9f459a2cd11a2a93cc44a093217d371c52e1195e91154cfd352730d1414b5194192ef999a4c21a68c144a9162f4a95382567aa928da33b084aa4bd112d188d4d06b716e628599bca5444f250cb3132bf286a98950d15ba8d0518a90a029910e37a2259642a92629ac26fa832028898a444a5a89e636222529e4849434f66a2a54a1533d88a0c438a9588a53c8992957e631621f48f224b33c9be671709946cfe518991fca33c89529450c9a3ea65062cc849329513125c79809c43e49ec5e03272d229c2c8ca95908a77ca3e0fa38a0cbf27284944368b15e99603353d858aa47d16618d2a2c5522a57b090fe9921262c145987d5e8717ca5c4261a13335598318da997cafc7c97a4e5252f55218cbd3e8bd0a94abe462c8490c053279498b31f27114e389311055e8bd66ce45e9a223df33d80c9c3184e9575ec06422f44e912b3668b313141a02bd58cd429482a75f268b1409f3d90917484bd58838a4c92a3cf2a9378a708f29df29d044b454652868cfc9ec5d2a22e68cf5520952f41a546d144853c855224468a55f33d13d7c97a3e52b01be87d1525ea030949a0d6f23)
(k 9 14 0x18b0d099c458a53aa4d1152688a914f19998d13f60243484b1c848a14d54ea93458b2f26a62953231513f8a7425017e98a0a57ec0484b1696668a70a743b155317109466969c9016688ba9d521a301091459a2c55f8a914e62b4542b70932de3e25c791525b9342a52e9512e3cc956221c1ee221ecdf170fd464549faa1498a93f4df2f0419e85b28c22f31414cf3d50add4e222b140450a9c2f66617b333f602464a93f54f2f0318dea958831cd4fd0dea9538fd80c5c928a113b54d0688a249d942a925f39538a34ee3e34505119849a32f26220d131780ade362a43f96e54a0c54a5454c944c6d2909f21bc7b93816e5e8d9bd52112830b6a5a3aa15ba9c5382c5534b26b1b37835c9cb694ea949ccc52d263d89719aa1132790f9a5895959bd5252c1453a4a9ac3d8bf358bf4147c9a2a1a599c5f942a303e4fa95a0a1253866c260a4d4d13e5425b5bc7c16cde49879284f618e6a24c0ff4b379ac538f93fa127b9382da4ca30d61aca282a545fa749383ec9672a15bc0646b3))
(br 91
(k 9 15 0xa122e8691768ad54b18a80a428689968ce46897ecd0654c8ea5297e50a3e588a50ca509a4b180aa447e42809a24ca12404d1424c2315019c91f4044c90144b459b051f229c5894f0d24a5389529e3e9d8287f20b450fe51a9c82866be6a71f1f31505499aa5be63e1413f92653be62b0d1f23e4a719b1f4060a9d919010cd588a9214cd27aa1538bd3360311084a3a97cf54e4256213a9980c1636b310d9183292a90a0e3613da99432304cd4d1648d53425524257a1ed1d0be944bd9ed4da21ec3eac62e14e6304ca7284cf4c6951a24aa8d431b88851a750d19a4f68a28268a2f3da99578682667a950934a9469d50c8df213a86a8c86a4c8b83db454621b6b4248eb4484a3a58c5d071b12a255f212af9b0a02424bd2123794553be53a24a84af49fb45178d841a42993e61b2382aec5497a4550168854c55010875e99abb4782f6829316a28da3150b59da56a740854899285a2bb1522b68e8a5336a73d68a9c28c4e6a69968c063627284a832b11e2132f8db4497a829cc344d52b4853a8d83db4443656436774144a131f11b4c8a72553abb17a12a68c6c44a74f701829390850a09453b5f13a99534d621442d350220457e1a852760b2b13a4589d10d276b66b9194d3449789daf885a6902a795c54b589d91c049593d09966d864619b0106b4a86d335321bc6d1957b3da98a72a69548e1a2a682a2c9913243a0aa74eaedf2d3)
(br 94
(br 139
(k 8 13 0x7b2c45892726cf98ac8c8c96280d4c58a2a978a77ec344bcb13787cc54f626c2d880b35153fd0e469d07ea9cb11fb01308fd66c6c166b50c74da0e2a809235384d95263c0499952107334d966b126a99966a7378829151844eaa5622a58e83162458a9639e526cb037ccd061526f20c54cf21c49550850caa549e59693083378b1284154a9659e5273307f1c4f62a4830e2549bd627c89ec16a7234792512afd48c918b123d26cb0f6254cd49a84404a7379060df434dc153a2a35324e54ccd2315b0de1bdf2554c6664c646833f61a12358909b29339a89b0f2a9a8830d65fa83169284e29a8b320ea220dfa7b26640509b2841602416ca691ec2a49d41886b1b48b30b1b4c8c2c613339a9fa112794cc1a50e828912744eaa5628320a588f2b3a89be36bb)
(k 9 13 0x2c43354e808cd2a4b558c6c46e3e80c14f91663c89ed54a9963190a9419e4ae479f220cb350e0abb0c73e62a237533e5058093323c2abe44c9a280c1576d30b1659a61527932c3c99ad34781e54e58b2d8e1532b4958ada99bd1e1549711e7986aec2a2794661a1e43cac58ecb18e1528f0de9d242c72ab4df217c9ca54a704da748fa0aec3e67a80b2c275762eccb45932d382a4c2752653a2a22301222a74ce3650cb329c3c93d2670d2752e25c790f2f94158e936584da1c478b54cd8e31d261a27b10d274c799a4df31569cbc979153d884c15627c89ba987b1273d9fc8fa6649899be555344de9b4e84e94e499494bd36f98693320a44537018d88aa027f26a8aa02a74342a60226d335891b434fe2036d1f2a94d54e6f0f94b8f282a1a9365858cfd051094990e4acdef90369092aa847949880954a937d4c498f6509272a42ad0cde26d2e12637a6e0a9d20254884a1c809be869ac6c0831c479498df2727a3caa5f30d5d88aa020d17c9bd3ab322a46e021fd1547c345337c9bc99a1d3a9b152a9915478f94ea1a930f67c9051bea64153a20af9868416028723a4f6a64060a6f8daeda723))
(k 9 17 0x22e89265090994252abb0939589348e1a2362ed3224e1295212818b98ecb0952749b136a0a24de23689538485269d4c91b1029ac5d2384acc14643666871334e98e07983cce1a939da2e14635a2e4392e5f9178290120a832fea69d13d96a2b0d9181d5056388ea7b6112e0fc573ca0b0d12e27ac53cb1e769322a8098a4f454aed15126c586c8c4cd4e1e48ac344f5053cb1d264157624c9ba1a8309363891d8551869e58b176592b07156cd129e5649b14a0895a1da31518e2753215b53a2c639158693a9b43ccc6893910282886cbc40a167aa71024758e465054ea1a0b2408c29d436724cd52c51374e92f868b7ab6d10e333638539f49d435031507e82a1abb43845a7497c348a81c4a725cbccb99b1c4f6c24e897cce1a13665ccd8e3f0a8c358a434cb53e7b0549cec1969b629334553d538c50d715479154ccd12667108143a9d3a14f3d4cc55443d065f1586c8da645c29cf35311737a7412e93268974a92f53c34378c63f952404954d8a926ca31173c9fea65149ad544a937711329a87d54936266634a94f6122a99a6a3f93749868549366f4ec8c8692610aabc34de444478a94ea4d321946f0852561a2a53a9921b09918cd247052b42026f82a7499c362ebb1323e89929c639f4f22670d0fac7379090794158e9397831a0acd0a9315059e93366d143c86315262a650537c36461774310d919663d840a8c5dcac9e9774321b233184d3346399a868d462c15267911e1373d27a99926a940891105428fa936395b22a932ec31cbbb5852aa4c5465273348e1a838bb2d62f9))))))
(br 105
(k 9 14 0x8b26ccb4042fcc7ada0265b14bb18a80856ccb90a66c537c8c264874852d117054e905868659d465a4b0563a4c829f221a63a2b2f0bb90c142ed1e97be52609b7ca74136f94e83e4d68299a9b47c04bb08f5d88f46e028711f8683fbe53a4047caed1e9391af480945436b643515959213350d5d82568a4853a8da64344d64593a4b49386a368911268846d06bd2548db4532bb0a1c863a17a8ea6637018289389d24e428b52d2b14266a1a4e882c9d21132af899b5cac0ca3692649ed6999e9254868f4b1a24cc8d1ebb7cadc2a4994e854a74c72921535f63cad1b8a92d484485328f31d2309eaa4ea4cc6e0227e2a50f1b4f42651e8693f8dc85762f4434c75ec8456d7a89047a257a2f58f1540486aee2228cafc8491a670112a4853a8684352a9ecac4aa7b2312b3309ea852a4ad3348d3b2147aedf22742752f2146c2764631cd12f6370110d8f92b48d1e4fc86c7e4227f218daee0ac3)
(k 9 16 0x1f247cb146daab31aa355268b96e67aeccb11531c23df2889aa7eaee5613654a6b09454485176abf666147589771d8db0c6a8d59287c93acf5da36256a31f26791e12a51be53a6accc7e92b4ec89256938fa2a80b1c7c99e146f94e851c2499c84fd47aec2ee3b1b61a843f5095050646c57e2a7f22a80a82fd598cb888fd222a367821267bf66663d045b9fa3f58e2c6371d18e5bc4586b504d613554b47ed04424ca8aa5a26b093f6826324e2e0d22950da0962264a56ac5d9e27c4ed66b716262a022cd77178dafc4cdf24cdaa61861a5d962742fdf345434d55d86a86a9bd7b330976ac04cb0bd3459ebb9384e89758be49984352e9b8fa02bd2661325e9373347d014bb540bd99a6d2ec310d67b2c5e825e3e5fbe4cf4e8cf30cb110a3a93af9047a5542bda284397ef9868b1334cf0634c8a098d26bf6aaee1204b89f54c74bd80897588bd5db0c2dd7e4849f0febf588af16ebf8090161976d58dc8c619962ecc320245cd15dc8c91b2e4216e8922e0decb2d51232c5e99a9b2dd32b122e2b6995b996c516245c2c66aa198a994382c532835baec2c44d96e898f84fd06b75db0c48d1d27d6e5458662ce42cd7a2f4d19189918ab12f62e24ebd246a31aa489275eacd3e1a22f51d8ba0c23a998b89968a8c45cd14491d28c734cacd6e5bcbb47c4b63e9b139909a2b761c063705))))))))
(br 104
(br 105
(br 124
(br 131
(k 8 15 0xa523493d350d17a809052ac82a96bd5d88597680adc3e91aab14b5d8bf8588f3fcab80af6729120231e165d8bb4345290b2ed2b295b8255130b40448cb74aaed562dc4154ac74044156e86aed0b2d1469689921e7b28d661f72918e2665b0b5f843cea05d87d650ebb28c8189996afd8613338c35294944bc6f9183790e56d7f23818c348e1f395e92f1770f092a1b274e52d6386f3fc99cbcf225e37af50f4b52a7112e6289ccbcf29915e0aec52022467799ce61ea355a745f82bcab36add2a06d50afd7a23c25b294aadc28491923a3a529547af421e8d2f52aab5d8bd29606d46a8eb615b918da8d38aad8b090438f7234a53a12a51c044a532bb5b89925493a6608d9cc9c919232d35c04578de2be5a1dc96c061e9d13a1c5014782027196c8d0f4aaec4453940451622445232470f9c9c51a1bd0f4cb1556cd)
(br 91
(k 9 14 0x24c7f2ec49cbc5d8a1264fe97d2c4985293285359772302f522284db278484a61286c9d7614d36a54cd28c8910a5299a2148ece46690b4d4a9fc498fea787faf8509b44a9fe8f2b0a3948429125da5442a869b278abec12aaf29c12a66c9d1ebb8485fa844dcff3f97ea5129247459f8a6a14af0a792a9a6d0fbaf939a3881a69fe6e1fdfe958ac0c4a9394885164621c1ae7299a9cad0a2ad9a0915e90a4e4ab3fd2b3d1222ad2a4ad234b439d0d32cd5d843a1444491a1cab9e97ea517ebd23a95a461fcbba1a544e52acd256378ad9ac86d7d0a2154f2f8a896855ce6469105dcf6464165a852a69386b2ec4a922ab91b36030f0872d8fe142246ff4ccf61e43c2652a1fc97c3d0f374365a2142146d43a9452942284dabd15e4a4a3c94fe040cdcff3fd350a2ac9ecbc969422ac3fcded34d36a562a1f443a146d0fe085ab96c82c3c5794d22d4e6d1378aa0a1754f949fd1e11a92a9a6d55a544692a0da7f50af6124dcab08f2ad2a8297f4d0955594b94cbc439565352941481176ab4a894d3452e5255c957b091321857a0ba96ca496aaca5af52a1425d434bd234b7a1e2ce5f2d43893af4949fd7f3948884a4e8790f55a344e6520959ac7fa6abd027f88b12621f394552d38abc6d55a544f956539292ae5a29e1e26e206521bd5727a685ea7c43a52a724e87aae72910b49b429e52919389eaad29968ff4dc4acfe3594f3d2728987a659b0b)
(k 9 14 0x27677155fa94ab06d5394227b1552831e7b154eb0c405335153a84850a7450923296931bd3a798aaf45d8bf0ab5093abb13a508bb2ac773caf62aff1150f24891536aed5631c488daab1094b4dac35089e8bf8aa5ac34e92d4549692d3693ac3043cb53a2849d0d6618aafd4a0b240e969d0b4944a14e8b48fe1dd3d0ee9399d844cd3a3f87749d2cf315075488755585b2453e122bb1fd4209f2be66b49e527095ec2c276061572710a09f93a6ebf4e93716666ca45f9669d97cb42fc8d2f522428b330d4b07f47afd3a1672d4cc2fcbd336529197ce6162f4274ab9e99aa713a66c2c157394e8989e59ac587a6413abf212c59791561897c54c501c62a0e23b8d7339ca758e5444491b09454cd0993e8791ad1a9a86b52ce58aab13d42855a54a58aa0248ca562829e473d247011024ed4a91c544c86b55ccd3ac387a8c5294618a5d9873d878ab15e5997e28cbf61956a117e4ed8617f3b6395611e5592f19d8f3d2fe16146c327ac72fdf60c22cd0b3d2fdfea521e5584f95e43cff266859f761509e51ebd8a8fb17e619570b27a469f66190f55b140e69f08997aae162ec8abec1e5561e53e21e3f9e46d50c2d1ebd848272a387aac3155613d47aec4c4e6c587a648590f808bb4caf59b11)))
(br 127
(br 91
(k 9 15 0xa933452cda41ca59b57a4459b211526682fd424ace4997e8a12a4991b44c97b07908a5c85030559b64205f5ec85fa5d2427e9ac133371c51635a36cd2528288b1ee061b50790835916997ea55131f09527a993f92227a5f95d4a9d55225288a256a4a44896a8966899126294bd4a97e9108d94a3a23672a914a25512b509994b3606112852d48ea2227b1144aa4cd8789512b4904ac7d1d4091a5ece4144fe9e8282855fa5eb33aa644c8d6669394a8bd12aa4cd6362648788a25fb0b0b3a356a11b394a52211a694a882a4444642b5236fd44820cd220d12bd2722d436c8652955089104fe3b2923b3d36c848391f2a6a0c8512fd129252519188da7f29838a0c85292528d42d12cd4c83693f48e1e8d23a12346cf61e8723e8da6a06d47e068d9485a97c297519f9b63a95222284b58ec8552bb0a95984ca14b52a455952cd91846a6482a4444ad44a88d5faa416a95234915589110548a253e54b363641446d531d12a1766948835ce44fc6d12bd1529990c0447542204952857a15f8e9854a10a953482fcdaa10fe95021ed34b296613fa9421d424a976b5948cd4441b4b55591f0bb312633720d424faf4444fe083a5a1d6a42a95123345096b1d0bf484cd888b48cacd949d421ed2484b544a955315)
(br 94
(k 9 16 0x1152168dce4c32ec8aa72a519a525298a817d163bcce420cf672d2a5a2c4491d4e9de72ab2b213f15a48bb16a9b126ab13728a7c2971d5653b079c85aa6c47e7288ab22931197a42ab23e149a19e62a8da7d122422ed0b98a24439264b91111b9ac85121fc4ba4c4a91abb1364ba2672a1035c2c4cd433b9e5261a5760774992e7962aaccefd1764ea2a2525d1762d2591e53b3941844c844e913394a41e4cda4c54e212ebb2741ae961e67a7dc552a0cd5593a6d08d6693a974542d6428289f66a26024e49c89ca359b290b5336730109c89dac9e438a246999877176fb9485aaae0321085a96953b84aca452d25f7158384dad45aa84912169aa3a12e8a9dd69949244e96a46d9a8a84ea1c42d3af713e25d1acd9c9645da2a142bb669a425dee1535096b595d85dd646f4e8166ca778a9e64a284891e4508bf24cab27cf31511a4f8bb50b341e57650d3740512b58885d8794e98b310695d98a7ba5ca59766281453b3985c1c50a92272712be30d1d52696953b8a11424f893559e6231506b3dc559773325f0b888815251b06b28855c1eb3211154cd371138a25fa8f24a9889f9487906b59a367221e818f75dc941e52f106bf98a531b059c961642e061ac496b2791664186b4bafe360deb32ee1f394e81352e59bdc23b3d59aec8eb14404bb5993e910a14992f7ba0215d1d25292a85766d1864760e474478e641b0c2786f4b8e69f8d95312efb97a76422ec89272909ee25c92ace3e0f7106bf59ce6163dc8ec85769d0911e662888a190b15fa12f1b41c1b49712e40d2136ca57644a8442d1b44a7d9a99)
(k 9 15 0x1214541d4c54cbf49d11a4462a4751123a36a66423dc951ee4aa65fa4a449652751ee0e24f908929fb3d0f21171d28c851e994eaec4a4ea29b114288d5351d2430709d8d9ee1169d90a5c919eeb49261d52e6d4caa42859a234bb2256a16a46a545ac141de52cd0b58093a6297688c844a4ee88c549ca528291d4462a18e6696a62c1511909c60e12b1520a40622b520a6684a9531b9e96746d1a3341756a66a2e22bb24280866953492527116a54c063622a44ad4508d2cd2a622c5478bb0955d98aa90c527ab3358b31dcf29d1762ecc55492f272774ec3c42c8d59e361c50f62b3424a9f4bd412b71d4e8791b489275860f656d868ec6c33c1d115d93d0ef1d0fa8eaa43ba5e83a7446d2f4b95b3da0ecd62c85322744753a8109d3163a889e46399a25526143112928d5d98a6918e2ed1f46899ad49ea5e56c5d90b16228910b0772826b92a75664849e93d33a5483b35760f31d12e66c4425e220ef5b8ec858a997eaac4e5294ea2a5493945440e529d0d61ac9b4eaa57e1fc40e529d5a894a744e4928e3294eafca4a524a56954b148283f974bf94ad413da6accd61529d5fa0a858d8c50fa4787d5997e1872936c544493d3dc42d437bacc639eebf9ca1422a874148a871aebdd12b517e2d5ee11a61099a769b7bad4c547aa622252bf4147d8a92263e47c2fcc37dca53a0e3292a58b212929ca520a985afe2230c3198ebf7dc560e4c51117e548c32233d428879acf710f97acc10e651be167d8a0c944790f0f35afd3b390f723ac554888b0c82a22f7368ab20654acc97903a99538d9f6bf04f358fb2ac8322c929aca2c34ec8532a5)))
(br 97
(br 133
(k 9 14 0x14b299686f2fc55b1e729d25a8ea2224d4aa914e4f8a6a7c1d53ebf5286f27ca5828a12a441516a583829d3731e7253612a118e2fc8da1b3b9ca9422ac77b97e31d0ea988a14235421853d0d68952834912a59683ca52952522146d88a844e511222ab27cf2bd2522fe2212b97ca4da10d9ccbc2cafd0aa58a8878da8d08d1b54e1b5569506d9494d2346d88a84369113c88a9e53e2227922222e5e5f9b542bd84883a53150f2919594a63648e7283a340f3258a887c8d079caf417f3b0e2bd9c8b3a06bf94a953a8f06d8d8a58787d41ca505d448bf27d0f1fe368504797ea548c45c1e66236a53f9230d6a587a767206d2254e1fd4b1b12f91a0e11e8dc0c83a5e4f52a748792f2fe0e2532324cda21ebf52aa65a9911209544c6d322242269aa523644a66722842fd0a534753fa52a58a929414428daa1848872543aafc4365e5f9b44b6521de37572370f54adc20430a34c55088ea3cb74a97a2f53a27450c445593abd09d8da64da273110951f6889e51ebd8a88d0ea23d76950c79ca845d9564e57a9d13a8da660efd)
(k 9 15 0x11b18afd16e7e894d1e3613952a8c146909254a50952b79bc544e49cca53a242bb11aa72f4f24a49fa473992814e9d3fce448d47a7c85320af9fe72a51b48d90e9097ea95b88fa745b94e811645f8812354e7918a80a3e997ec0c3f4f2146a59c86d2725da753214a995484a9325d98afd159296727e82ad4b39518732429eaed034ca745b932a9988539e4125a9ccd1f9ca741539cccd1f4caa64613a2754b39152b73f62b0f0a59484a53930a944192a9ca862a18a5da85fa4047daec46e0228d8a5dbf53231423e42bb28c5d92162aacf2176484fdac9e43ed4a5d90e54d561ac952468daa67923cad9768f9c57b3917e638a114a8f17a25d4a719083d8e2a520547291469797e2ec3aca50190a653a2426f24c49a945290f46adca309d2532f96896ca50190a6553071769fa3e31546146c597901129adb157e4fc5297b2f2b6bf8a8a917699294509562ad76bd0a52a4a1266b6c59096f4fc5ec84909219faec548a12a6422f612285fac517e838a12a49da52a52f67e17a79484224931fd4aa39bc55f614737272548991333327e91cf50a52a9c0bd3ca84429fa9906d4caa67abb13d428519568d2f6121424ccc5fa4f552c507d2468d54c041e4a7314558da3ea2542548aa98f3b152ab528892943caad7b1587886a8ca70bb9b94e909fa990da3e8c518494c251a31dfaa113225325036c25153dcdd42bd08963828a261a9082146d9db1d298aa943e915428c72770d529321cd0d31d1aa97bc44314a89eea534852c1d1b4488dcf51f3dd29405322acbd11e558499a5465ba547b84fe229740e52a50898d9567b90780853a5cbb40e52990a34a880a3eab4c862976ab5e9e64222251a342ee3618ef75196e9510f47af61305))
(br 94
(br 133
(br 126
(k 8 14 0x4ea8e455274125624e63111222ed2a4553e2fc8124c4fc444f9ee23c49a757f1552cf3491424e840a84558f74bd265fa762a2ac55a44a112625e7b9aa743355657a060e10291275662449f11e9ba8449a0e4d47ba4d1e9d2c89d15e19d668108f2884f944bf3dd1c4792f218af838a13da4c3d90d2ad668ac44f33912b19a19ab7a6c7e7252c9b92b1f9892f1574ba08f733466c7c256931b9a83caac9f06b1e672af3de22892362ac8dd35120b2368f240a4c4f9348893e613145788f4f94b25556899888fa844bd355093f1b19a2265eab59c244d49f5990f1269ac966247cb32bc839128f17e9da988fa624082c8f732ce526889ec8fa22899b89a96f312962266b494463699)
(k 9 16 0x11b25e5f9ef3907f24c9f28672cd2522c8933c91315044cbd561539ec3caecbc9cababf5087f2d53f092362ac94a44b5049ad33524a746697f1b9c89cd1d2f8a94123655d2499ca4cd282274aba48af25e9316abf94c54274b55284ea4ccd5792f1115d93acd55ce4e3070f2528a58d88097e3d1e444aac9f107b797ea112f3dede1657ea5051194715290f46e461ee7b21cbf24e0e9d9c91b09d91c951124a88d2491a2252923294b224ea5a8ca440a8e888bb0f69d919012760e0e29d52ce4a593941d1180a256a2aca50bf94a8446d250595fcce521c44fa244cd3e5a526599ca7410ce212abb2749227b392c94b44ad424ca5aac99a4f61a488193f391564fd263651ca4a7323272506d293928af25eab0b65aa7e22798a8809eca10eea9a02ab1129f0b52e9262ec939883a9769115e6d2d64624caf2d2ab2843cad62b2514916b314548acf5561e4b54f8aed1c98a2b3d24a4566ef72babf50c46128f1012ed6650481afd4a2bcb321d3d4bc27cb392bdc8386b1954a59afd3a1fc4eaec9b93a446362247794abc4ea369f66a64509260f6bb2252a4391b206935f812a50c6e9608350d2e527f129528ab449426d8a830a965da4e2fe068aca42ec922fcb339047c550308f8ad2d0e5054912740e52718292a895a88da7c578752253e2549f8d8af8185aa562b291264f8579252a41cb348849abc9f44ce49ba528da659a1054888923c2a66b5aa052aaf09bb35053f9054896a9f093408bb334b51b51a1f4b3488b51225acc45a8bb48c8d154a882a442f9b512ab10e534834a84554d9b94d4a4da7f5fa8612b7))
(k 9 14 0x4042470f5d92327ca57bc940977bcbc2ee464fc6e424a4bb3dd9a9921249606335090e24a92946e06898f8335131b80840e5284a441b5562bc8d8da24252929b6424a51b66a6576b71767b849c9cbb948f712952b143152e405664055e5dc8c9488f1772957a4c24e528084a4da995dadc252918098a47d012025b90138c9c97448915daae42404f72ec949291c512b705064e898092351d76ab5a8252bb5ba64908912028d5daad9b070cd4c88088f8aa6cbb4384dd131540450aecf608744c550120a1ec91d4d9a50aed6e212c51153c8454f28f508479e51abb12f3688fa030517639a1d6a22a8f9ec8aa3cf28955847c84454f66286d4251549cbc5791e4b8af4252648462c24f60f68f5dc8c668932d4cd21266cae528088b4ae2a284995dadc9084498b2f848bb12782a5e895a838a2451e42bb25f153c823d0f46aed9aab8382bd6e23d3e294af2dc2768f3ca7d271509784a2a2bc449329f7eb143f51e28466a656ebb7d89b1324785da3e460a54596a9b132b397a1c495324945f4794a931f64dc8aa9422536b59d847cfc9093750a5cb3978516125d9b41cc8fb69e49497630b34a5102264e6b3136b5919ec11f4599512335320799c9093f52e669943083acdcf24c9ccf622cb51167d889454f67947a7def11))
(br 91
(br 133
(br 102
(k 8 12 0x425292241b51a44a9ca6a0a94a7c16644a361754d96a7c3a81b4eb4d818b3406362ce5aa794a44559021fc750d2ab204247575786b5a883da4ea4994a5443e365590711f81a37254e4288913291b24e8dd4d2b0938fc0cdb4d09214f4b0d681a2a49a69d6521073aa2c36a4cab94d4dc97aae4e8d86d2ce1e8d88aa48796912743d569ba373123681ca4da46c96ca60e262256739ccdc39a731b25a9c873b4ca51299)
(k 9 16 0x1292528a887a1453a4672a52524293d4a49322422636859c820e3685505397ea6494ad40da8d9482c91297a35562149c9564e5272564552d45cbe52b5528a521a750ea949568d1292ad4a23647d34ab96b2923eab43d1b3d5493d27b2d25a3689691b3d87aa42494b368888892ce7b1b42bf5326b1fa454fd9baae1fa84d64969298aa9499052cb4da7e8895a9312950716b15a5a3ede0db2916a2d44e61a40a527f52c544754223d32fda792d1522a6135708d84a445284f949392bb110daa5ca62a2572984ad45a932fd9791529481142549324e4a952a3c424895a8abc4552ab0a536899428a1112ab2956a14a8f0e21b64aab54d6452932455024ad1e13d1511a57622a955cbe1e8711d11a3ad35529c8a91b4fd4c8912d453673152722bd1221532fd247094088aa7b1d2947e9a44e54d4694aa929b0912d369fa99478455531d294214912d5020daa9468a952d3454a127514d9684f6626d0929aa25fa1b552998d91d1324488f9a489265762255efd1129ca448ead50921e1b5320de35a254a4b5572d50f8eaa5561b44595e2048d3f88d36c244692d3686d2472dabaa4424da9e91b96a4447e962a484a3eab4691523b390bb4d40ad6529509c90e7f1d446915368754896b29508214879c92d206b5167a7c56527f5289486d8da1a2231bae9114a62a755491b0a53fce424e5a910eaa906d07542ace36fd4cafc21e55e1aa544824cf420c928915724c0532295492468394949cb3a934b40d4b291568da0294a65222ce93a062965b29129939494a65a294ab2532783927a69038da256a125368af4a6461b69a8f0892446da6c6c0ea44d752b36aac4a6462ae9a46d4d44ad61305))
(k 9 17 0x4ac3351e40cec3187ea72853353291a762d4a91524c9accda9c6c5a95266aac2568da653b09cd6d6a23552ab5197e6684ca8c4c91b2ad1acd53c7c21248c919ad528d1524288d3f52136a667a11a146469966aec2ad4a284d213b40a8cab156a1295124dc8f112ab54c54469fa1668d54851a2444a356a11aa966c0454886c842d4a955a8d1211aa9146b53365222c97836a254666aac66844a8d2f335572b8a846aa446ad454b36021325ac8423532cd5dc1c11b44cf521132cd5d9092ec890fe6927c28d219ba84a926e34a5244a962afb046d0b0f10f46d4e43d56bb1568d8b5888558b54854b5b12155a560e4351b81c7c93a429193b2ae1e11ab5336370144853c7c36aed010915d91b2ae3e246032d0bb20f013e91f36c844860e8d88d956a70e253a36898fb35323ed0329424e4e5d9f61ec968f6a51328d81a4446d124748d2264e235767d88ea4aa781ad42ad1a448ab4893211246a9c2b8a746a6606cd949031124ac7c97a369188da3606a70f6224ab46aee1305))
(k 8 12 0xb32256b090cd96a644245994a53513271ccbb5a99a17691335331b19a3358a0f248c04950912d647255d844c04246cd468714494ac5518c513d5398a2357623f5d2133d44ad448e022358acd8890129cc5123444dabb1311ed7662b35330f1010da265471e52abb0369c51228f1d4cb164242d01202c7043e92809f532bb4892929a8896938849ce32d85888a36028924e94851d6c7144b14878889e45d47aed6a046903295ac041e51e4888f4caec1e51a484714cb159b07))))))
(br 129
(br 106
(br 84
(k 8 15 0x1210c34eca424d8e5b85f1bd8630e0e42d2959841cd7290c52c428d079fca5273b0a362a3e07f9fdb652c34bcb46196e16e61a944f55943ace1613d59c2c4951a474f2bb7f8c32dd17176ff90c3c1075dc35263dca346d072367f146194ff3f618a5163075b893276c32dc9ca9431e53078e851b145baeca8a5b1d0bb3794a28c83aed6f298bbec1765ba3c7b9226f2be5a1bc61a5ca10bb4a9468d046aed2a589ee51861bdc57ccc47a3ea332849a3ea32ec51add232d9489721e8308f5da3404b946be6f6195949887a74c32ecc54c9e44984ea5d86264fb23e8d5da5443d8a18a93284790b75da363ea3023cda51a3576157af9bcff61bde7217c6f0dec32dca28b128d2612a7b9475f61a5c24b1f6189330cbb4a9ee47cf72ed468d84851b14968839eaec49851a4d8a4ac629eeff61a5c7b98a1bc959fe934ea864323)
(br 93
(br 78
(k 9 12 0x949f29da4c4493257e527cb0c7eb3c8387c9be2e1bcf98587ca532d1fa4b6175923a9489196927a09bd9e276f919f1d1f30b0e259a0e7c88e943909c4fd67d052648446ce49924246e72a0acc8ea4222efda0b3c8fbe5febf1f23e4cf9c8909131742c85be4de11238b3c33d1af919e7cc2eb24943c9fa0d72546ce5217fc3c33e5233e3a20e21d132d4a421e5af9106cf19e4b5f26f8bbec4b82fafd2617e8490f96957909c4de30c930f72fe8aaba4e55ebe6f4d83cce40833ca66722665abf85909212484bf949390852f8e237c8533550bd848bd21e2f8de999c9170f6512f4214d6214be43c478f65f37a664279252498f61ac831ec879bd332d628f91257b8595f8c3290244de99a4933244a39496d28ca4a0ebf565f32d1f23592220241a3e1e1063d99e917b8910cf3b91e4d8cf419b57e1eccf51ce43791e6787b33d223e4cf5f83dca4cf51c251b23)
(k 9 15 0x6d82a444a6465f90982abc84a524152621e835b8c3276919f64260a9310f41506b7448c310982adc4256f170851e6724a65a4e441cb43c91730d16132346a8c7e87ea341be0a914d894a7284bdd210f30f1f24b89199f293e4de424f927e9bca5070557af44684d9fa3f48bc251ac31fa46b3c4d89b47c30c251b231237d84b4db233e40c71d3cb3d7e23e679e5214260a931054250646add460f3230f282a46484fd3ab3c9187982a4c7c9091f24dcc69182add5e95252524f948d298285f88d51c8c43e167f86d5353d27a8d91a167248c6f28e7ca2e918bf8598b6921e8590f15962a4ea391ce448d3685812a4dc8d468d9e98a7911a17e6d236520bf2362a465a1235facc49a2e67d0c498af15e4b8de6d1264b8de850de04d404da6f4d9e647271262147991b164228c379ff0f3ec9689ca5ab385a2e46dfebf7ea644c90b48cb7a487f49c9b524f22fd0525c93a6441d264b90512f3b45c4ba0acfa184b89738c8e4e1517fa5d234d9e642216bf19efb0bd4b52e858a69e5365bc8c4aa4a5b9234854d3e85768721495455ec1612b1))
(k 9 14 0xfb0369ed2e47890d7cdf234daf49c90b94a424e4fb1369752b0c136a561927678c324c3392648490a946d37a6e46504295373918b217f867ca46789352ce50985afc18b234159e4847d884bed1b2327649e0a0a2a7309629ae46cf5f84ea9484c149ca120a535afd364844e5094687921532bf084a34d6cf62c8d86132c308328512b7049a657ecf17e23e67a256f177ea8c7fa0e040ce6169d7c90b41c4ebe52618a7ca4d4609cc2d0a25a9cc2cff4ea6c7b848c2e5a42c476733b3e490a5a85ca53a930f742894a353ac35282962ea3085cb49d5089741cff13b0b5f8629e5090c53ca129782a4d6210b42afc26cfd49842cb4fd85a84415091272d3fa16b107b9da168b88d45cff1393dc2e1e41d17127379270b2924ee727cbfd7e9d59b1c244b1628798e9f22cc7c9c420cda599f29b12d484f24a50948b160a0bf4eacc80a0a315427b18a3e5421bd7e9b8b80c54a67e83849f3051293e58aa15b88b18a5b9ec971324b4fd2427ea644e9324a9423cce63a4b5f30f0b13c825686799085bbe5294885258a41a4613056784b59e1bc7b564aca65667904ac3e727e8b333d293e65aa1166678a1264917c8cf2f4950837c99e9184c144e52d4989152840a74991394e94a25afd4c9bc1949ca52bda1a4d66bf858cf2cc1b4a52f4b11c57e9346c49adc52817eb641a84f606d0ae2fa460a7b15bb0893c26d649e722fe0e6b49b144b53221e792fd3a1630908384a4423cda48afd270b0f7315222c462a450613790b14f20754893abd2720926f488f2c52123cac52e17a5898c8491b4ea42274da0a66d489bc414da47a4d7e2c40f72124506c51f29ca529d50a6e46af)))
(br 91
(br 90
(k 9 16 0x3987380a3e53a6c4fd1e8d83f91f3f46e520f68f84aec2942dac5462f4b15d8a32ed098b88b071226730d8e8589fc1034358abc5394a296a74397e4aa2c27ebd4a89558aec1565a4b48b52892a9b694e48b061b0a9a166732d17695a9709468af10f2307b57a134b2c2a6cb5622bc8b42502a394b3c5e94a12a66c7cbf2be524a58a2541faa6abd7acd448868714796c50d2594a9aaf2124491546d259491f0fa44abe9a7358886a36424954799e8d23684af494a1a19e928592a69b2d24a0e337a6c251e8dac57610e67c7423e5fcc4cf4690329069988bf1032915706db3d366f098a89567857b3512bd14e67a95170b0559498a255124a52558895252bf11d1cc3e8e72394ac63619a58ca44e63a948a958cfc19b294697a58c6d761522a67aa745490a72cf1215e8958ea24679065f921454abc2e6e12a8923a33636254cd0fe5d85a9c53b3e972945bfc0e6851c48fa17373fc4891fb492d9890ba4d348f94742c8e9174ed4758a176f4fe931b4493f33c14b753d9622963a296164907b6288f4fd760f71d0f72142d9e5d0b13d94a47d1d42cfb448a3679c43890b0e2b129d4a3fe462c27b474b08e2b19fc6c4d858a6c4588b67a96d325949255346286d2528fc8d4e23f4d44a3415c8f5d89fc6d8a15fa6a24c58f9ec4966223ea723e23e6e89a6c2c535254d8851c51b0859cc639b85718e374d449374a494c951b10b47e6e47e374d3dac40e2a329d624091e27f2992b3e1305)
(br 102
(k 8 12 0xbb10949afc225364994e0da84a3d768d05594a5a84a362b331133418780ea9194a6ca908b24e62995fc2c2cd2327e2ee372946845a4d7eff25a8493117685a0f2d26257c44a650796a361e21e8bcc44ccb49888f96ac4c5455f618aa318a3169a9b11f117294988b62a657ef9126538bb252a72369494e4a546c54688d83d96649b08bb24ca792ca453a52f948842d366f23462a1621649949fe831fe46a171b23e85851cc58b4d44892ca4a694727f1b4a4f646d67090a34091e45d1f4a4e626f171371fa6be43290a28ce24a4ff418a723ea38d91f11f51cdd1ba6a256208344d04398895d88da2506b117691a3662a3e0919fc6c51c8e528d26255d6994c2c47cc511696c2e6e1070b94be53305)
(k 9 15 0x67a642fe371d1f267a16314930af881a6a562a62962f92527c92a252954983f502952c506cf7d92918a2949144884c2ccf4a8b131448c2d366f1120a544c2c86a367cac50a0cf3da17293e52233c1b52a5e88148c2c9287b42ac612838290533c42c484bac5829629b18a07f40c5442ac43690ac57c88167a8d42af12a7c887244955e855244485fe7ca15321327ca156246d3914648cb44a861214a696d6233d47091623e5222649528dfb0f468b126428cb1242993289124299132952c51f1712a475292548ea53214c962cf0654a89510ab147be5f60bb290c236c7433a128d99e46dfebd0a09fc7b9c90b48e1223a6d21532096a66426d0831ed7a9108acde1691c26524e4176532d05d534da3fd0b150fb48d1f097ca548ea5248d9e4fc657ca8c26e5d25291c954d84889216536470925a7fbe50ab1508a10c38da2446cca98a46990a10cab1449f2434654c830e3646d2a58a2458a664285216a0a924b49697525949450cb2d10b3791a6d4c9297ca44284912e88d92841cfca6a244a67f238d88d24492a9b232244aa42142539bc858f67ca0d225d47c260abb07f5f88d398952fc46d4d96ac428d1a7d87f5fca4ca16265284919f687a34454fe23562bf8e8a143c1271f2be4630d1d87a542b32d87ac41374ac54653f894a1a7f5988d21a7545516bf8591d2c416d454a85b46d622ec5da54496a2b187a3446891a563aa111658afdfea9)))
(br 103
(k 9 15 0x94a16bf08d918f90d28d5fa0a23491a756213a3dd054884eac4ab0b17a7f09cc8d3a4152384a3542bb28693a160e2bd212b11392c92384a3576b50bf8595e11a7b8a2a357e914852d10b91890a0e1e21e38d0cb5c9c4695996c2d7e9d5da64ac893ad502126bb21a8fafc8f93b40ad50f468bf24e22d1ab5528bf16a2742c8f2b546d6411a5952c715aa963a11abb0a99748d4e9030f13a2751abf7c85f89d5da64a512d1e5090b69d24f295a88ea748fca5768d12946b1646274a523a4b942828bb5f91d4142c47ba5ca56b430b5588bf49884c15022754b2720a2470912384a3c3e65a87a469d5d88ece44fcf7afca44a481828b14a52b91c256a8d92a8c7d8fb5f85291abf518619662da34c5094a957e5889ca7485424b1468b162a8e462c41e53b1d1021ed3af91021ed3a62a840b194d0ce23e48e8f93ca4d8afb578b10f9474fea112a58858a557e2f44192b2750ca44cc345f883918f948c25926fb11d4c9623e526bf38a742665a48cae28e121632d14709478a386894a12474f94a65a5d17e931594a68a28e1217eacd847b97e51ca673234ea35762f4202a48e28f5d946b109d5d92d283694e50951a34c52923ee629098b17046a769213a8d296731d1427b9624a91a62846aed1e22c2c53abb389412135f25aa51021c5624b50927695bdd1a62c8d47295ac1c5a8bf4e8bf2bc2fd3abb4c847ad57a2742b29d4cafc0f26f4e8815ead6161414cafc2965fce5215ead5fe17ea311ab50a5976b53ee8e498518f30f1461ed7ab50a3ada163cafeb20a3acc3c5dbec54cbe9bcb7a4d76bf4ca741334e5329d5f817d3a458f3591161ed3b395abfe3afd)
(br 97
(k 9 17 0x24d2362a644ed294995f25cfb18a80c3cbfb584ed44c50be53aa4448f624d2e3149d3dcbf5fac8275775f314a991a34548c54b91a252a95fa945644cc8ca54d8a13ed0f62be40febf8590b2744c97a58891ac60a09d58a6d2e22b3748d0f1b49c882cdc8ac3cba2c50591a6d424249d1fe9713a6d46a3d761f29d11526ef9859053e49b23576a10ba42d3a4251ab10f94293aa56382fd2a5287ca853a9b20a162a8c150a5445665aa8c5d3a1635f1b6128d5186729c5f1fc33bfc9723a7fc3c3290b4e89b22dfebf17e589234694a14b0f48e3aa354c94266160de4bcb425d8a0db3f09536a42ff4dc8c478fe254998ebec90923849214c858d450b42c15762c4859fe26f0b47a845888f8bbec29e7fd250b056389fc747b96252c1423425cbf7ba960b5114a48e3a24652c850982b154622e2167f3169abf17eb123a9187f25c8d22ebf52a8c539461eeff4b9f645c7bc8d0b1363152e45bfd7e9954c6c638c71773921e28d8f514e828e128f11e9d1f6c78b84b9f6469423e4469332351aed8a252fb146bf25a878b17d88722d7e3ecbf43d2d17f214c91f24c4b91a5fa95471d54c1c639761e53a2ed0113a5dd05323ed7a26463c3cbf858bd2fdfe4e421e8d5388b9415fa744a93a81519e4275f62031b08f9b57e9d51a641e4ce4ed317d86f262ff5f90121c80afca3468fb2fc5fc6c4fe1eff4caa63afd)
(br 94
(k 9 15 0x2ec5d9bc162b51c44a5595ac05360b5accdcfb18b230b553962469014d894ad4e26f5dc5c2d53641576ff15e41484a73235d80bf2ba94ffb4ca40f62bcde9b091369ba965fce56b0b10b5a85f96b0b5785fa0acd06d1e6164252182abd26216276464babc0daa18b836abea142646cd1ee1fcb12762e2529d3dcb17f8a50bf388db1509d1ad4a91ce50985ad5361628a8b59484dd0fa8cc6b27cc5c87a0a49c2c42e624b9598789b5460aff16a4ea121b42d4e35f4d93929f0985c8d772522e246c51fe48e366d5d90546c49e46237218b8bf85abd222fc7f22f270a2c8d768d0933dd7f0b17e909fe85c6d3a17e1ed235d93d2c5294dc5cff2622465fda6530b1214a62e7fa171b66a6462847c8d76079628629ec875dc8d3a11e2353b2366859ad47d894a42fb62abc316460e28f7daee2f070af4985a92721449411f7214c82657e7dabcbb1764784eaecf6b5ac822682cd19b0f040a268210247a26621668723e72b51662724cabd26bf85890aec4a99b0f2fc11e899089b2fc5da1642c5fc762a8f9cad5fefd)
(k 9 15 0xc591a7445485a757f25048d26bf4ec1c13b0b2cc11a614ea4d7e2745fc5d4604b6769d49afe0ec7008f7bda536bf5498e1294e9ee9b5a90515227429b0bb4aa536bf049537297b97e82ad636ff18e4288d8492945c9494610946a3d37235a893252147294dc8d9a1155fa74828bf8a84eaec4ea8c46b1e5b17096a128aa3d762744ea8d37237c859a74949293db34455092e93a295522130507ba762abf6382ecc42ec5453d7e82be44690f4ec8d7611a4c53a7b059aca9a8a85d25243a7496a128d9188d2754a9b5aa3e161235a47954885a351d10b98d64a913b295aa6c0f29b4e99a4695242c5aa34f62352e13685a75f2bb0bb4e843d669d1668d548bb66a65fe11e9f95e7b19a1ee1281047aed1231ccd599bc287495aa945788f1474a59aaf3d87ba52b53348537909938cd2bca362c8c6693748c579498a91224a248ff49529bd6a1327f20a5a9bc25a8f37c544788f5ac8d7631c99598cd1053faecaf31c48c9ba46bb4792357ad4f70b1524a56a16a9b27a92a3a485454f50aa90c590a644956a6694942d764cca64614394ad4cd82bfe3610abb08d2a2858bb1c6291714546c8d7663c24919238488bbeea21464990ebb31e5a9d1177d8bb1065151aa391b360eb1))))))
(br 125
(br 126
(br 106
(k 8 14 0x7328443d2a8927450888cf512c555b1c7b88921a8ea4c45c8ea2f5b44adc10fadaad131162a8c14343d12ab85822d130f24d6e41c83b1c8d92f4c622f76184bcdeab24c9c89384a3a971268bcfca2c1c19546156a3266873dd2e24c95a1e7f1162aa42b29967a5641c5f8932dd2b3193816e5599f2da89a49d13a2acb713acf4a8b751a24524da262bf4e8bf2486d17e8b2b62fd9e9d9ca6443c3a9465f15643a266251c8783aa63a2549eaa497046a54a35b84f662adc3d568933e22254bf0a49074b4392a444b751a241872d4ab3e2ebb)
(k 9 13 0x5795b51a2466a7a4dd174ac4f5062ad2a51c6d12bb2426692646c44a05471511522a44aa455b361e4bc2a4ea44a5440932cd578a94448d2642bd0f55a54cd5d83f89547aec2665e4a89966abd270b15e21eab2bd1225e8962822536b52bc5a92e9f24dee3dc8aadc2a72144aad7624c39893668790ab39906891273ca4d5f1509d8a84a9cc4386f90a0c9344aee2e454849ee1ef1121eab2dd12b51365b843ceb0955b3445956224f739893a2509112cd41893afc41e4e1e62af71324c50944b3526af15e3dd1e24ef711f4983852d2a7bd262a07344932cd98aee16bd17a54a2a4557618e8daa48d91b54b144c48d5491b4caee3a0999f8bf8d82b6859f91b4ba6546c5099234c711a4cc6d52f705095225d334f8da2e3de1ebb888bd22a7baa4559074e898a75ee4aaec274955591d44552c785b0c12a4ec744de429785d998934ac44991334752e126798a8f72a68bc84e6bd5789d264bd4542ad2a4dd33110348b744aad2a21e99aac4aa43374c8892a64cc935fa42994ec74156894a93a039a56c7351862fc95a0cb42ad87214cc5d764c51717625caf23cabac8ab5bc7422497a0422c7b9b9a52e079b1a0c45ccc41858d339ba2cd28508f99c253e0f36125f0955c456acf))
(br 123
(br 106
(k 8 12 0x1872d17e235354b5872943c0d661ca57e116bf9cc2c91a522fc91a6c25eabc8d36cf58c245293e2129f5884ece586c725a25c4fc8e124444a51a2927b6292d8289d1053db1613235f91118b2321e91cb49d09d316470961a8c889054264610f449330b216791318599e28e47095884b59e15f2fa4caf9bc9ab3e132329248ccf9c8959452333e1233c67ce48389167cb6530b4eaec85a46445235190d48d114f8a344420e1a88a7d0b63836c35074440db433786d47a1e83c2c4790937c8d764ec9921ca342c98c6c36887878772726321d468dc44379079f91142d1b3f90d518a54fd0763ca45193f36c8d86a9)
(k 9 14 0x31ca318e850c72ecfa868bb31c639f50d42c8418e8d88c2427c8523d064349792991c6c6295da1c44f64448da1a4250288cbc3e92996c8d46b509b97847aec8da6e4649b34123ae8f6b526223d122d4c73dc24988f6cd14d3366e98a53158886696aaf31c9316a63aee0f0b19a27c484cd4cc8e364bc9f19b532ec9383809d49c56922ec50ca149c565307858931372342423e47150426168f91aec5d88dd0ca188b1174344a3d36b50af8581627147c8d762c4454e2af49847c2436a46994db3622bd09f4e98e2a44fa74c783883b1c918c54be4221448ca597c8636a3828379245f43c2650aa116209b9ca154ac717e0ba9529490a2a7d07f529b686212859a84be6e63a53094685d25e91a349ea1b2109f9bc550962a8c4861a18f3b42821cdac74a432c3463a529ca354611a7319446a430d4caa622c31215e90f4856242d5e126bd0e63fac4282854e6461c652c30a1ca5233888aa0e1662abc82a522c491c1450e2b2941ad40e3439484d53a2d458a7652710a1a2a36461225aca494cac4ea532385aee0e0f315424991264a41c57b21a19ec27c8b9ba1a8506d4c90d4289b06d50c2d1ebb26e9490617b3723c2ed7b2938842ccc4faba86a0c47aee1621a8362ad622cf))
(br 102
(br 91
(k 8 13 0x22ef9499fc418837cabc226367ca8c8d857a249949d090ff2bd061124bcbf4cd6d471b8290943c9c8469335b2be471b88824c32a8e1a22c51a3557271062ad470f7cb14498b17f84a8815ac242d5466912651ac458aa6221fc8b246af1373292748d174089155a8df31509345891a2a93a0c4349ca9aab93a4d5e2aca9a0e1f0b21e90a2a8d90743c83a470908f2be471b0953491b58c56222470928290a369921a47a36898290d15e87aae162a321163152461335341c6dfe48c2249191c5441a4620e1a1c436a648d11e50cde9155c9c2ae1250c4e67b5396c3df2bb)
(k 9 15 0x83aec8db16429918e49883a2a692350b5d8671331b62c44234a3216995d8adc250714225f0946a8c28e3641c8d9ec97a5e429962c148890715e998590f4cc87a2aa30ff2bce22bcc785c1d3a4544687fccc911fe91a74e3070694a93a45d1143d1aa32164d46fa1a4e995d821e999c51b07093a5f092730f46a8c48d355193913b350e633c461e9962be420e1e9093342d5e127212b709133869354b61e4f55b4ce12f95189942428e2e91d25510b531e93471355d891c851555bfe36038be53a0919c666f91330b578f922a4ce42ff4b90f15e87890bfe66711fe99a1e90a64e6ab0ab7ca160719ac85febb242206a20f72f102ab45c23caf99c8df2a3838970ff0f2ab99a7af91f22bcf70b27e57c843d91e25c79a49521941c499a6d1e797cc5426c935792b5d89323c8790b579ec43a8e6e6388590b8798e7b266579768f08dafa5ea355c244b9173d87b0f697a385d9563da5dff1b88ac485a1e908bb1624c956262995dc5cff8d89995eb145491a2e4d5febb42e0e21e57c2c21e9b39846a3c51cf69b4b88aa669b1330b57ac40f2b126c8d93348e128d4789aa2e85c3d214caee22bd))
(br 99
(k 9 15 0xa313f22d0708aa15371b7f946a510912b15859094558a3150b013b4999afe2a18a4ecce427ca0a7183808dafce53a42426f3952c558af951aac4f9561179aa0a837f90b3fc42ce61ff431f221a4ec85ff3338aac157097c81c652b52a4274e22748554c8438953157fa0e0e2162a636b527a1068599c8420cbb150ab2e8ab46c2622275114ed1751ac48a9767c84fd76a942c52c845da164fc87aec58c2d1b09084ac49b42d2a52953158893f1529d424519631503aa742764296ac4e208390bfd115489fc251abb09d47c2e0e254a30fe54947151094a4e24251a111a39158ba3c44a14fe214a354ac44a51a26a8f1fd621621e51a8f8ea0a22ab12522a67a8aa54849528d8892916282a15febb8db0c58929548a9107470b15493a9f1224eafd5607b51956c510a4eac4559461bd3abb15627c4fac50627d46a98b8a313a2533f54aed862753918a2357609f98a0d62a97f8ab0ff28cab54ac445cff1fe9abe53a30d1122317106ff54aec419461114494a7ca8e2e7f89c9f29d2a556c5050d573154889564f996821d3abb095549224eaae730b878c507ba3946b111a5493a13b29588b12fd11414f962aac08d94aa49d5db0c2550f2fd562ad315487b58c2e12d5)
(br 93
(br 132
(k 9 15 0x175230ba87b0c28d5614642cfd871b0b1468469c6520853fac493aac9fa1ec325295b3c5797f237cc1c9191514d21e6687a3e162167d0f9478f987a355627e87a14628a12ad2a5d07f28e7e87a35860faa111eb5678589424a9549b266878f243d6a8d5ec449ba4633c5352b2911e8785f33cb5a6af42d652a6ac6161422a49528433e7ab53485aa3d1b589f4bd0a323d121fd2983a3622127a6a2449d5f2333e0a28458a1a85122bd0a3868b1479568d0fe54c34a848d4790f55a55f2b715258a0a889277c81fd53294460e26648d1d272227cd3c234bd99a4f5f23693afc54e230f5590509528c8394a0a8903fa56530710f4abe56e1472b46c4a5473f43d862a44792ab12744e92a58a0a16327a6a2417e9155887d2c49afd3af98592917e9d12d3fa1e44666b16793f59c4889155c149f85599e5ea3e66b109323d6213d334e8ab48afc2ae662fd3f94a8e46d5)
(k 9 14 0x61be44d44caf62e30c2166ab10e2bd0c34ce6a997fc6c13af9618a1c7423a909c53b3567c1c16a692a490a663a0c356e37170a8a0c8ed6e36ff2870b44a0e25a46a3b530b198a42485574367850e7a91058c350b2d7cadc4f58667844ac42267ab707fcfe7ac354858aac56e36b70f2bd16ecf5a8bd1fe474bd8da0eb70da54b0c2ae86cf90c444c91726af91ff394884d55348aac3e62ea30f2b19692d0ff469333108eb3e6a235ff3921620d1a1066f96861a64cf12a38aac879abe53a3fd3f1398e91a56e7b110a32c512444ff14717ad91142cff27b174189d23485a2f2d4acc552d52465582a652b11627faf451b0e364cc8eb3cc3149858ab3fc4e90b475413ca4ce2bd1296788f292949742536799a4e162670b13f38a3aa97fac60e254c52a4f90855096acf1464a862a8d42142a354b0c5a885a1426cf2b52e8b50ff2ac8f859e45aaa4fab11562c49b03ba56b13cc2d1ebd888a6a545084ad0ca35a8952d4329427554c745491b0b554cf42d5172134c444896a0694aad4a18cfa094b85a46521069b2aca10afa0a169129a88ad512bd17a5092242848a72174a59b69b290daab22e91bfd2af92367f8a6c5d113fd12435f252451ca56a2530d0ca7d54ac56f15))
(k 8 12 0x28c4e81c60e51be58aab091c6e0a1f6221f616b10b1456220db11628499e47b85af48a98a45529589155e891c54948fa1474d42ac455b15f210ab13160a2ac9312d45529a1a4655d0fa9a0e16b704e9c42c50a3e4b138b160e2ac2f4b1a9a0c935bb3c5b8b118a8aaddfe4c48e91d9ca2a474bd2c66283858ab0bd095a1c75160c242d648ece506b7678bd08b20c57a8d12b7043a0d6e2bc9b5e9570b04d90651a256ec50892a67a3fcb71fe55ccc52a630bae91d16e28caf55d262ab12c23898a216165b857916b725d0610d0b314b712eb155b3e2210651cf4c50a32fd3d2c6371501ccf69b58af48889ec9d6e48ca6a8e91c6c215464bc4457a364a546b758c145591657a1e4557a48c5590fa9a0d6f0b1563990691899a7cab31622106af5bb3e12b5))))))
(br 133
(br 90
(br 91
(k 8 13 0x10d48c29ab14161273044a53098281cd9a895e8224e70958abc5f9fe29489458b15792f3fcaf919050594f8bd57912cd03da2a7d2361244ac4e71b111116ff418414ef1b91884912b12f50539c3c678cf8499a19f053987fa0c7fa2c4163e7f9ce362243599e8897a33e0b093355e4548933c525092a6c612acfa98c533ca9a255e33c951130545a0c222cda99095390924495678912255f2309199f53468c5159968bd84a250e18a8d66867c2489829ce1eab11f848ab4161e17b4b3f454c3c4697b0911a5386d43d36cd21e534cf84c1483912508a4a2536b1398ff0fe7fa24588fe47843d4dfe0f74387cc42f4cd7ec1c44434af67a66963150693f45651134c3d2a22e93a6f098292925b0f42562cf4191515387cb47fa1f1b24e12a8d33413e9ab12f69e8f91b17b53878ab67c2646bb)
(br 85
(k 8 12 0x31c66ac65d98f091155892f27caf9189f162af3fd3766c6c1242c4935da482c4935d4491512a09eb14dd74f21168912a2e97a469e6722c4399773d162cd84c3c7f8b3163152361cd62829c58e1628289f2bcff94c6c888bd9c9c59b0703fce34b5e9115889ba474d29a5369691af42ee9b0517633cbb82891aec5d975624c51515e5dc8d7b2519ea18afcf55999aa64964711848ff564a5273230794254e247052f57621254c8d6325112588b14e45ec264622caf8ac461e8f1273c92b7f9590aea24cfac8892a539a5bfe3a2ccc52ec43cf245a36891024489f22c8f3c92747d2acf889113fc9113a8125e6909ccbc879ff4b4e9e42056709057a04ff15f1197843c9e47a04ffa5a257afd)
(k 9 14 0x17f1b0bf08b88a1cb39cc3c46e525749490ab388bdc7b99a869fe4e82469f8d91754d5f0943ce61754d0baa6d250114a1cc84cce2a5250f29b09919c4406ba23a718a93d0e34d848a4d761f1113a46a9a8a8a9528a911b4991891d24a987894a9a5d0f68d84c951e11a6f0837ba1e2345d849ec449060519192945e2a6f47839a4641a3cf71b15d478234e28f44847aba8321e8aa12953dc44107153dcf63fc9d3dd0f075dac43363646c1262b297b846eba8926e2cc599e4898dce61e22a66c6c7323687acc46e1ebb84827692f71febb8393927288a244dd2588845646714965222289a4bdca68ba137a39b64a16337226224044e8db2591c248891b4e646254a5a1c4a64a8887b8dac62a29220f6994c8dee0ba7b0f72507b92c8c43cf71184aed1e164694242751b2ea227b2823d8ce4792f3de2210f52cce953ddfe890f619a7f1ee8fa3a223343186743a25febb23619b0f3dcaf4091b8889d0f744c4429c9d879531fe968133acdfabd1257b8f7888aea127ba1b114290d3fc8e82725da59ee813fd7a9d7e8b112394bdc4ac49cbb5358c243fd624a5237bc1c7b884a3d431101545937d04bd4ebf576cf)))
(br 102
(k 9 14 0x2cc4cabcbf24644853c3e125648289aab2a129e1f09598455ee8d9ec849ee8d8438bba6c250a46d1b23042a856646c734dc3e2241441a8420d42bb838222737b857c8c91cce369b1338daec444e64441ee6e26c838dcc4f95dc3d32b10f746d423dd7e284b30e68da6e1e2ed051424eafe0e24c498f6bb040c2440a253626b1b3fd670f12659afdfa2ec5da4e7ba363dc7faee46a120e4a5ee8dc149ba3613a8dcc4f95dc3c1ecfe1faaf3dd26bf4caf4ab8a15798e1622c66f572ecc7848848f35731c426ae63cde360833cac41e50958a849ca12286a9aec35aba989d4f2950b18485f963232ccf28d878c70bd9c84a9244e92a46b1c82aa63fd1a9194c6cac9521234e95148cd52d7c8f91764eaf6727183846d043c9531110f888af0af499e6722cc4c5353a9ee12bd7e8579b5231024cd26919234cd5e1374595f332466d88be41769141a6691c1cfd22225b2983a6209196ca51191c6cac9439a943286738881ad632525e8dcc44ece492875aec464615f2308d3383aaecb13c83c9d55f117cc3d32ab0bb8d84c8837cc3459ca413e8357976162831768d94c241368d3989f4189159c6e0a0f91f29945a4c0ea8b23552b30a9245671b5f8bf17d07454f907c9b57e93152b348c3151a3f5321668d2549945820c737e9d5524a44a566a748c6c369fe0da91c7c7ebfd2a2366d3f5320a9a0e372925a993e522bb1264a496c241b526f94a89354849a366d282fd4cabd562471b106264893e51a224f91324492d7ca36a673046d3273468889625e9327cd4d06bb075316868a95756c3388d264e72b073468af1b52a48952504a0c453353918212c539a34950c539a649c976917caac23689539363e5222368d54ace1eb7)
(br 99
(k 9 16 0x24a5d8f91f2b342ac4112a52c4f9428b1294929fa8d9bc8a94a7cd2d1ec3048a9ca949858a9d6622437a74548e61bd0aa761b541f30913b1511547aed620de4fc6c9c8950f94293ab18a8952ec4e88946ac6128f618529fa9304ecc4a57bb0dab37085598444e68f03dcb51142acd621528d3e42961c9ed3a07fd6d0e53aa43794b3da751a13a7913ab124a8750acdaa2ccb109b29eb2a513914a454bb5d5091b110955083aa154e8a84e4a7408eaa114e8d59bf4469113e48d5389526a8ea22a7454f950909274f94556211a852754a8f1520a935a354e7c88d14ea11169d5989d2a54ad561c3c20e9312659a1562236838f27ca15862bca12c4b36a8b130c4695e24d6259b56130509d2a48da14222f98aa4c3dd1b42acd4a23c1ee121f47c94983a74858aa4c1e4869eea942acd62294bb094a96724e441ca5488db2996883a74a17e87b3e6129314a4b4fd5083793c4092d4e4de425276d3fd3ab36aafc2356212a6d8a9392a4274a958cb50517e09394a7563158391d4443149d0e289a19670f0aa45895234ce10739a54c53c8932cd3b4109ea053a4a87fa5e8399d1ac37e8449294888916244974f32d0c5ac89ac7c59cbc59afd3a4d45fa9523391123788925e4a9dc449be5aa909ace5221135914396be4ac8f99ace53a14a8726e890de39a544b5129a89552ce4226bb1154c3c29a952a4da254fa2c41f26d97a265a43c49c1421ea94486d7c9672f18abf46847e5a2ce1f5909346935878f92ce5b2f1437c93959afd3b0910725a4b586499b4794a93a5089d0e6790792a72dac959a5c7c938b327cbc12b31a19670f4489301f8e359444f2891269892d59a1c9c8e68390f24d129554bf5aaab)
(br 93
(br 126
(k 9 16 0x5b9aaa92644c97a4c5aa9d17a4444c8f7356a8775ba2a1129d2659e951321664d65a99678549329acc5aaf70836a98630c26586b70896aaa52a14ed530dee355661167ba64524a1c95ee9d67a3484932498264be8ac3d86424536134b5e9074449926ebd7ba844e509488565aa9d4487544447a344dd1f43e6283b55523fc0d33d418ee19cea19c9939846c751123e43e96d5368ff43cf7310a988c542a5aa52d594c8af3fe83070b796841add5e505fe0779aa234387a2444559348b747c2a8d52f855318d539cd512117a5a0c8ba5a731694e4da5a54124a2d32cf4aaac2a6222a51a26731267074c84251a9d0ce9693326a88d0d1613550d534594c4d50d3fd160de2fa2ea68ba0d3a266ff0be3782fcd4ff1bd069d59a659e41cab04924556952722cc59a66cf84a749ca5a1692366a0da9d96d260e4752d4044b517396784e9273717c950754ea0e622933107b87ce40de551b6932d59a65aabf)
(br 135
(k 9 14 0x426470522a455424eb0c2a7099189d8aac49c93584a46284919fe798aaf41e53a988da59842b3cbd1fe54d2b91966234bf67a7672414215622cccf4ed6446a8282aa72396a644260a1233cc75052b27fa6a91a658613226662449675d2625983dcc6a29d0ba918b3246ac9e459a753256491d5c27499599ed0b2d06f9190a23459a74f7095887b8f33926a91c257b1b1424f5324f51a3fd9e13d48d32265eec311e4488559ac5521623dbfc4aaac6182acf27d588589e57a8f8a8254f647ac4ab33c5599e7d11e6182c4aa7b55a348d956284af93da99e51ebd84c444c95222d2d42491aa51a23441883a5a44a9559533fc3bc6c84aac4c5153e51e2a4889f26d5583bc8e362a48b7fa0c369128a9f2c34a8993e450c5433d4230c7346c2496912a9588f92644c9f28508948cf9a1c260ab711a3c9357c8b327a8b89d1b5562cd1a0be9d1b44e8daabaecc55213a4ad0c91a644a9627baa44c8994e93348c36a0cb34ad535927a5449ed5c1e557434a95717f434ebe65a1569125a59aa45650646a7432a5a05191aa5562b32d46a54549534e848ea72d4c89d246a946bdc4c891aad221dc919324397d3abf156106634c8bd10699106a1aaea623c47a56562649512aab07226f1da9a569d6783da7420c7b1be4646d2b0db5daca656612380a643148d80a7457986957c9e6722540ab44a54b1a98b1058c14ab919f295a1cb42dd2a4152220a91558f2bd04b646795592d1547b12a82be5232cd4e48cb354a343d92d7c883678f712d41ac4de25a2364acfac9432baaacc52d17e468aec6c8f1ecf33991867ac496a1c50d62ab15643afc7b97e8d9aa7612d5)
(k 9 16 0x13948d051aa4e50a246cf41c67a7233d7ed54e96c4ca0a4b49d6797a0ea8f3fccf4e5050cf48d2d4eafdaa6d12d4c82665b2926a9d8397a3fccf09957c140934eca424d1699968931ec1ed1699106cf9cafdaa911ee2223fdf26d2527cd2d1e4459e1119ba9648c8da0f4b4a9237ba3d7a129b3c8c45e527cd2d6e24b410fa5ec452913af9588149496468f3fe96bd3e51120e5ba22870795e891af6365047f8935ed2e0e123abc74bd246a18daf95b8479e4a988a5454a4a0ffa0cce0e2469ba868f24c7d2a622b155899c4488be428622cf11e23d5226725253074e844527332a50ab15fc54285866796233c33d7eb14e83fac4a98fe9985555be4958fe256b199b3d1a16f67a84236967bc8c48c157a11a82b0c2cd7e8291748cab2fe66b126a4d5428283ca0a9191af63623c7b30c47af447b3c1f56223d7a2c4589ee8f46c8c2a6ac91533e7b3799aac4799e0f67d23556bf888952c4912521ec88c566e2be464b488a9b3719e969fd62a1091a5a9548aac479560f922506950f9534e641a84fe33ca1ca441a3ca696fa1aad1b48c156e2669519ef709d33e66112275f267ccc53512919f267a469648d4302aa3e464499f3358aaca4a964c64e9588f2be860de49ac47c912953f84697b3114e20c5f57c8c50d7af9106cf48c14166851f56250c3d9fc4b4bf334a8ab48943093598ab2348767ccc919232d3437c99e914eafdab09)))
(br 87
(k 9 16 0x22a4ea4c3d93221450a6566cf21e04ec1d261ed67390793d91f155faf43d8a4cb55d4ae464b50567810a45a6445ca65a1225e8f75322e72bf49b54275622fc82905368f2ab5e83e93a17556b103697d8aa0d2355af6362accf1562acfab117e1565fa6e1e10f48d567947af6222c4398b11232488f428daaba54910cf40af5070508382962a1152414a162844c157a1d4414912ea245487536c8c5a50536a4d2aab5b81bc7b3ca7418b23488b107d1b45da5a4485418f2122c52f5261e5670513a5897a3d86d0dabd07b5ea2d26296930935ea7566bf09348cf21d43ca0abd33d222468f24d6212d629b5522c4bf25e5fbe426687a0d62cf0cf41aa62ae1261e833b92f95c8d3aab6ac244a9ee3c9321e59e22a5d3dd7a1023ca747baf425eaca74406b2993cb55661114bd66d5509072228933c12b11126995b93133dab3d0952a454c44935b90f41ccf6a8889e4a0a224450650526895ecbd561ec489113caac3d93ab30714e92249c47c54f29309d5990d274368f32749a6458cf60c727263395584ccc45264f07498a109d9a92d0eb2737896c9d269959b557efd)
(k 9 15 0x1294254287926b10cf398738786aa864628526bd0d5538a7b3916214993f53e3f494b55423f49914ed51fa4dd9c04d506cf9cb549952a2e1ec320e0e6cf19e10a737fce5327e867a4b073f54204947b9aa359e5254126a7fce57afd0ffa088d0cf0fce7699a839b0c429594d4e6cf9689ab0ca0a5acf19e5e9e467895d04b6ad3357fa36729987acc5e99e24a94b3c8310927c8daa2c422e2abd14a991498abf4117392a68aca57b072468394ad54987eaf641ca54193c67a0e8b25242932455fa9f6182967284b3cbd4a51b093cd59e5ebf445845b0e3692813d222973599c950f10f6190f19c6d67a2e725255914b92a4f41266a5a5a8da4f357ea6566bf1862dcc32cdaa2dc3565a356968b1862556e354ff4458b1b5589ec444f622d522a44adc236992120d6ff458738da356e2ac0e64d2365f29e7a8d2b2889e425a7319eb645a1daab30e62763a4444399c8d88b7fa64be29c2fa55aa8a88b1fe8896e8d1169927a53b5566c38791b22a59c3c0fe8d29622e367559adc55911869fe3f8a59d4338653fa342cc9e314be3fcce3fa66362ac9aa74ff454274fe4d4ea1fe9d4cace1ec35f82661e12d4cc3d62b316614a8f132b358afc7f9326a8ff368fd037a74927eb554220c8b21a14b338d87f88a148892546d113286288b4eccc7f9c9594a4949965a9916646cff4ca22fd5f898966b1057aca94296ba46c448d9fe46d664548d88bf49a86d8888d7f91b3fe4609daccb54a4d41966a8894f1b0b4a366aff59a640d76746a464389d97c4ca9516d587b0deea9))))))
(br 97
(br 123
(br 145
(k 9 13 0x11a7b878c525296887cd6728d8da6462c1c1cd7e4b8bf25e6a29d0743c25e1f2d20229e1f39016e7e27d2d4f094685297a970bd8da769f08d9cc6b4c87b11abd84a9d8a09f094db54415fe234c58882168a8d28446a760e08d9e61e36cb446d366290a1429b36c848da0e234c587a753231484a341bc9e4a4cf2666a4d8996293940507038cfcb709469430834cb1453a361e9d6aaec42846d4a972524c94abfa193a4fc3ba850f142454d54bb3c42515409aa4eafd3641c27e364e941293056acb42233d42817ca76ac3c5dc1d3b3917e17cbf1aeb627467b553643c32b3d77094688d24210a39a36122c4a58acdc4fa9a27d214c92182c6c9d14e4e4cf88899486024860a23612d562a8ca6a522344dc3c4e8da21e831e6ba9091b1b4c8368fa46ca41f4d25293e2fc9f26651d350a4f42b8cb5d4c91b1b8888d4a4998da2ec9f96a430706d28cbb46c249ca42ff06f5d897176834c8979dc3daaa9)
(k 9 13 0x22aa313a5dc1c848a98690d9d8a9404fd8d907508a51394591b4c54e08b62ce54a9d2768da8c2428b9d8379162953556507318daa61e276a914a46d53074240df1b54a8452a1220f1b4eafe52d50a95f85e9aa4ca74a987931133354a42f4f294d54369357eaa47e890d4daa13a4c552d51662a4fd98a647eaf6b23f4a91527e9d4bd09ca353a4c459a3552999ac3e36ff24284a2a6798e5d851a34d5548629fa4db3c7e99f412428acec5286962a6f1b21a1f4852948d8d89b4ec4b94a8ac6e6ea95f89b17b093f44caa4468a17e89ebf47ea35522149e865aeaa429cc598966fd4c97b1b2da4498a0aebd294d531e4231e2a354249aabb142c77e8264a5ae8977ec6c4294a46b1c21c977e91ad554cee1f11176434d531d0a11186a8cc71465d92ed5908378899a94a8510a41c42a9488a6a52a5d4625c4ba6cc55dc863705))
(br 99
(k 8 14 0x13a71234a93f41529d1fa4e952bb6a81468955aa54a24c8fa529d2ce45eb2bb4683e50b352348eaa5632d243050792edfa3548582bfc1f2bb0f996ac50a2eca7294414f996ac41e5096a851d0df29d388bb0a78891112f0551a548e9f29d0a1c462a4ea953610556562794e49a9fe6a847576799691b494bb474ff0bb44b56a220e4cd471d1aaff9ca744d6360ab4ecbdaa82899a9c99a86b125699aa64f686bb88c251a0d2115889a556bb22e889096a935475112ad178d8b4cf5159da9c4c66a889aa8da7644576a11fe4563a4e5aa9d7e84488559cd4a5083589faff053a34a551c7451859ac50a52858a14525625d94ea346c448885590f334e828d1b2b0ea8bc6c88ced4e21c2ad2a4cd3d41cc47f88d2373d88a25075db55530f)
(br 93
(br 135
(br 145
(k 8 13 0x1fe469ab3d111132c52de7b2118a254b12856f1509b132889b44cc06431b0da113052c48da1a9910d5bbe44cb550b2d1621012c51e559ab2d46892a3d1b4d855c1c4b60b1b146d5629e44a98a588956a8b18691b33c92ac5111258fc1451a0a1e52ad5468888f28f0a746b557b09142558c54c91a2c458a6c84a349c87938a664a18a2c4bd4dcf42657b018d92b33c67d0c8d3160e202794845188f3ca34235463e42f8f3399e8a740642c56aa7411ab728e3a28c4951ab75885127a6d0a38e87d559065f4c81cc6f9ec6c5192b4caae22044aacbea329c6f06f50cb79ea0daaa9)
(k 9 15 0x1bc3e53b351f2829151f29d2ec1c4e84c975594f5161564eb3e2efd08aa7289264a98e88582adc7e93a54ab24b4fd0f6358e246a7483aa66a11aa95bb547ea02136798a88a9524f5fa8b5587927aa96ac4492a0e6a9fa355f228cfd355534fc6a9facf45c839aaf9ac86ab3c839aaf99a8793f4ac846a75aa455fa8f7f8a123446aa47e8fd509528b2863fcab20ed5549e447953429fa2a6ab45d1a0f28f5ec26233324a7e9155b88916e991e45bc8433e4a2dcc56ac260a13a50974254850e29d9ac1cb709d9a84ea9d8a5bb55f213a9f99f250c52353a54b5498bf5fe2848d27a2aca190a2a7e883aac8d54a2c478ab356863fc3e91aab35552791534783caf4a9a35562a6aca35ab0988cac107316a8b74c490a12a89fabdac9514c42c6124f4a19093d98a266a35413a548f2d52c6a27ed642e9314a8a958cd5fe27b3906d4c82c4f271356a321146588fdac89528c519e454ac6a2264792a67b310a92dd63078e8a32c45ec242657b211014abf42648d2f63e143211e5092a67b3f2b211aa9588791fa9529e7b318890706f9da6a314b72b25bd467e83c84254509746aaf48d9fc260b1b))
(k 6 10 0x444a92dd0919efd0d53e47c8cf9acce12504d50ab90a6446d331d7ecb41468d678a294699c7c46b3eb233e4323414316225b9568d91b13f9eade46027c853a9913d4ccadfaff))
(k 8 12 0x11d444d525c4e98a1334152d9eab23a889aa11d4458a998dafc26acf4689ab3d32234ac88aa548aa7502791316289aaad9e998e895314849314ca9d0112a265399db3daa40446cf222f1b4ed424ec4292f1b4ca9c6a8d22148da5d32c504caae76cf88c3c5f88098a96c6e3a2669d12ec56a84688b4c9ab330993558b1b7f880acd1509d9998a8abfc4c53a2763e62a2b1d046aad1b80846c6d4e2fc55a8c9708b27b1b4ba658b111fe8f810f119f8ff98ccc979fe8da765992f3d5384392f1162b561ea9))))
(br 93
(br 127
(br 141
(k 9 15 0x1538eadc16e6919a8d418fda9af42dd06b1222133558e87b2526d31c98bf51a11a4dd55621329d1fab36aafc9da6a3540c7594d454cedaac79891d23abd2c44ea4254b567e4743caf4d51aa589327b05ba0e7a266022f4994ac4aa3a5456219a995e9ab3d13212a66add7b39ada26a62351d12a66af49aac44c92a17e3ca644497e226b28d4e88d54962d59982666a7b2f42751a265fa1e4b123552d559c3c5596e314b708966cd42c4d5638995245bca67f73418d504699a8344ac6a624299355670504867a998e855a751d23562235aa274b5264808e292932b11679cb55362c44697a6aa442357a5888d6aa7415c4790abf2ac8d589aaa90478cf394687b2528d55894a3562cd9a91d2345492166a64479214caf43dd4e5482f97e3c92e9990b558a121419491625e9326ac86e6484b52a4b4a4317adcf42d67a9cc042367a4f539808b12728d94b3458c556f23)
(k 9 13 0x2ac8396eb51ab0520e2d4ab5bb34f71265997a6a91d4449caf56a4444693d4cd04254cda0a4d56fd1fa274a96a82c4ab5122d6e444fd354b7319670f0cd888bd152b11574183862a75aa2c50715616aa9588c5a0c462a2c4acaf42353a8ea6a9919a428f2298b5334a90a9af9e45a9163caf4ab47c44488c524a1e6728d4e83c91a8f54b561e27b4147443d1621e8b8e86726a8ba0c44275324b9125060e8d23aa093a156695a8952fd1a08b4aaac3382aca68d4588d504459271d4eafd32cf11a243395088891da5ce44751245d3a1a48933d656a56447a54cd87af4458972353a11d485174ca757ed57eccc5b854ac4bd15226ca93c87b2028d2a53a99272b70979095211ea93c88d20c62899548f94e51a8f09ece51a7b4eb561e13ab12a4358aa2867eb78a854ac446af4669363351a54a640539070f4ea349b9c8c59088d54b55ef23))
(br 123
(k 9 15 0x519273b16a46c31c9d0a24285424b50cb2711e8da6cfa26447a8c851114951eb51464792992c251a4448da12851315261e43cae20d2726c929908324d1a4da3d9b23093829214a492a3c8d91b4a59a90a6411acd11a629ece62d5270b558a6c5aa128d212c547c4646bd20a41482a4e760851b64296a6425e12b121e9d13213b071330f4252e264915fcd443e721495fc14135330f9694e262968799cc3d3a11e5b244afc3ca715f8797ea384a342347947c4e9332180a224860a11aa711a2360aa327612c520a5483ba3438a5e3e4250547871137055791125a90c150710518d624ec257e9317e8fa42484a9888b1252afa74244c64d8911e58abd0b62be7b48a344eafe122c431a64426be8d2129092148a6c25a918489990b160a12d3ca649d17a4ccd41b532106994ea342f54e2429ca82bd4e932c50511b532a9879be46d51075096a8792943424d368f2524a51b07212469094db560a13a9492984a345e9322d487a744293a47c25624145149bcd494d7d470946c94264b1398710b15ea6d1f1128a2d6522653a264b516abd1274ca768210a2d5093e97b4516b2909ad1441ca4e29d58871214429e4214e6990851c66b091324d54626b394e8a35a871256a384ca51b0712e5183ca54a30428f32d4bac4c643d1110f4ec8410649cd53b093882769251c245e87958c1536141968859cc3c20e5a20e1e9d03b4790624c8383867165470946b5646cf)
(br 135
(br 145
(br 106
(k 9 14 0x9917b413e42353d4c82ad7f5d234bd0f946cf5221568d314f33910a488bd0954055e62a146d4c901254809c42ad32c53cc8433ca74681c512910e2469e55647c34cf56e17e3ca3451a0a890aa2cc8329c9109c9ac6f269e51b3d4c88924e991e5622dcab0de42820c9aab3ca658b2d1f24f65a28cbf9c8accb410743ad89980c84e213d2fd333127af904c8f3413e67a2accfaccb45f87b5186f1dc1bcd725077558df013cce51a4f411e794cc841e65a2fc2fa8c41a02799c8991434192e7990aad8a9d13a5884bac482a4496a6a95318ab12eb10f62673550d560ab83cd59e9d388912c4955b84e9bcb720a2fc44a8d3aab6284890aa3254678cf5fa742ccaf9eccf4e8bf1dc5f98d56314cf519e51b0911a4b45127a8d5b84889e5891a23cf33d3784cc848928c2a69528cbe49458a0d1f3316217d4617cae9dd2b1f12a28c8f2f9392371144cf556a9)
(k 9 16 0xf284a549122289519212032d33532632362a70107980a665a84a3480a0e88879425464b496b3532c50da66835b153a3153d27454d3b014682659a63212668774e9c420299968a34e87184a3411a71848712653ac5838af3148d4243893246b3622f911a16a26d9b01478b4a928d08da4ad4cd518a495e8d98c8d4288d08d8da1a853353284886a1509156cd21296871a2a7423426cf246a3cab66c45f2b10ee4385593a8d084a3557113d880d64f94e52511a4d98a57880d0cc58d82ae2a71234f284c451e33450d27314f257d150d135404f61229b404df1b0f63791b8ba7532bd020d3a8d01e63a952128d5585fa34b14e9c60e0f22365aab4341667320e0e9d4c888a3aab25a849a49f91d968a0a3a714ea648492d4350a49d6a0e3254eac44e835a6505564acc965a15396aac9a9538ea7672297354e4589539ac96128d51b3c889f21624cc14f9968a157882c7e1216a5499a334ab111f210e234513254a0a7cd852d0a93e506af1f21f33f82866c449699af9a9c04153612be22585f3154789099a9909966be424533050bd90891828912a52a66abc4450512af98fa03095584ca8296d6e1a4450520a14f3f17a53d4c538cd5ea2f5b88cf4234a9272b5272cd889434f4abd253f82c0636b7))
(br 91
(k 8 12 0x55af4d5095335566ac4433556f913218d12335f23e4cf84c142ac738899e24458cb4469425892b09156cd7cd4c11246aae2221a990732ad121b5332d1570982838a3453c343348d388894aaadf22541b65a84a24449f2548f933e128d6aa8c46a3a42489a98890ab4f512a911a11aa3548952c44c5094b50646a8d13176a93d28623546286a67b10620d5b908b51539ea0d2a234b5588991aaab2845591d58ad48b9568d51a26224246d41c45a7e4055b4ee864745a8cab12128d212d551a260b1b)
(k 9 14 0x26af91433c98f11222bd09d2e8f99a9213f4790f2a988b544d63618f431f22358ea31f28f1ed1b08f235f2cd8883d93347c448a8669ed66fd112598fd2b2b4aa280839d66b7431fab33dc6d7a4c498c24f91315a509a19064ac80d0cf6274969fa90a6443aa567350bd08916644ccd468d848897e89f95b2ce368d54c447c84e953313e68629ca1d44235524cc6d666f6ac5c7e95307ed4eb23f4a998ccc3789eaa3434ce63176a8839ab3b18a425ab531464c9aa83d0e0a2342a2554699a2352b4ecd428c33523339ac1c14e2f9cc4a98ea6255461224ed4cde2349d08d488a3254469ac714ecd666d57c87ccf5150f64f41e53247b35f35324e5491a3345d2546a9f4ada353d84a8c4053145e860bec527afda9c6c1e4a9c24b14783c8449e51b0908d98a0ea96a8a309e9551b090e2212714a8a19e5324251acd7ccce22ab059cd60e0874ebe42ad2296a123e53b355184a98c712343e49d599bca19664b49d42547356a8b31093ea8c28d2ad58884c6129cb54519aaf90276731d11af951a0e09d51c75fa13a4cbf4f96ad642c44ea560e13a997e8f94fd2d12558c245251a588731c5f29d518994e42752af908d51963096acd44c909588b15f899162a33c858a8d6a2c49542451ad45052a28d6afd5582bdfa956ac4666cf)))
(k 9 14 0x5bc55090af99bf47e96eb505799a84ccd565bc4447d33559172dcbf2ae12f913b498fd28611e57c5e672d5587ea76931fa88aac2ae12265fb171324e8c7073a1c5d571b5fb54223095a8a309ad2d4709558b117e55c4458ca43565a11b2944445d1a6a89d58cd57f091aa1129ca56825a84ea644cb557efd99b3c909352f4d513b11766cd54645c5f95f47a1aac399464fd06b78dc147c9622bd7a2bd6e679aa17e57aacd52dccf938af2fc235565896f058d82d4a1669a48d0a3256b549d3394a3686ac45b82d69a8d11a49d631147af49489d2368a13346a3d7a252a15b818a46a8e3f4b24e1c58b3355be43497a13a50afc4953a13b590e36794a8d1a23c1dd3a71156a29674ad6a4cd4b51a3431c9c8690d5a942b758b3c548cf4e9222442f99e9d908af33c2a5273ba7454a3d6224e79095abce25bda44a51e4a55e8fcb52a03d9c53b210af31a54afac52e2448f33c30952954684b89398d26b115649cc646a54559269d22e67956915fb561323))))
(br 141
(br 85
(k 9 13 0x3354b4b466c8c8b89d3144eac6462bcbf7e894a7501314b124ebf63b548098a16a489324a4792651a6b15e8fa0215f47a4848c815198c8d94ac40bf5b4ca021744905f90a6652c566c145a9016683f51258ad41e48d5393558b34518cd5389cabc9cad4cd62859aa44bd239c952b527259b3602b78885889762b1c38a222dd4e56d2312e83d456211a7912d38a22898089ec8ca9a46731029762ad458848e935b62883ab691d2602cd82854a7426614497adc8d3ac512e04bc4512c55189d1469eb1552fd09ea672f449592269642488a252e13a8d316722669d12e4a85544ac4295122228941b1552c76ac3c4461e21f1d629112745ba9cc52c4448c58ea22fd5a8b1414a1915599ec8a91162bf58e25235a349d08d26652c510608d94b14b1a1d2c2c6b22c4c588901202b759c3c2cd4e26431e0e59a356241c1c499a1a5d8b051523593a1224cadd4e4a44f6424849794a658a0e625290a652ec513247aa56227a99ac539273011629a8678b89d29e732946c8d9aff)
(k 9 15 0xaecd0cd2bc3c1f8b52fcaef719a7e89b4d5273f4a931cc57bcbc33646368cd44a2a52a0e424cd3dc5c1073b54cadc8d9a18a5b18a5494a8aa0c972fc62cbc5ad4d237ba7c0b14494a3dc5c9f6388289b2024ca0ac55fc8c2651162a46829050974698b3b24e62c8d7e9f7bb540892360222494a128d2658a525091072958b360a276b52342768ba34cd22eb59ea9c0c68faa33b14b175aac44494a224a52362e33532c517e1ecb1174a55a93f26444c5d1b011013148ba25fad518a0e242858d76228927b095a844b150166c161eb71494850a848a4a158e1bc9f13e469367b0f64fa8d9a1ef5318c45dfa9907bafd05578f7222fd5a83dca787c4480894c45ef05669ed7a202991324051aa9053a362208d3992925284a3546b182b356e11787a469d17e20317152b787bf413a8094f0f21ea98bb1daa16ecd09d6a962c73dc2028d5b82b8f6a18b154a65ef2303558e5acf4cd538a916ecd58814e8d5bb36022727b2c4bd265ef0f16a08558a34b766c15feb3))
(br 89
(k 9 15 0xc76a99f2d19eb54145aa5a8299f2518e4cdfaff05f29c9941c7fc960af7058aae223dc66ac60a7c8cd5b87ebddfe274b16a8af2d59e1fabd2dc889f31516e2ae224458eb13dc5796acfa485899e2a5332f07f956234aba4b356267c4425e7fa74f75ebf45899ed52f915085548a32ac7b3fd33468b716eff66ac4152997fbdc274d55784ea8c51a356acf9282365e20ab567a8c66855b351a54c443fd7afd084a358e54823547173fc2ae72849532f7eb546a87fa349eb55522ad9ab753c3c136cf354445565e82726b46a8d9eb5878b1084ac4e68d08d58a143e4bd4ea0243c4ea1a7fa5d630708d4e9272342751b0f21f0558a8c47d0151855c044d946b112246956a787add9a11b0924e46a143994542b340e63c91acd2d62227532bd16a4e89b2753228a8d11b2b132589054251a2128d94846c953a9b51b3c4e51a4d89b54bfdef23)
(k 9 15 0xf24a97e82962712dcd567c1c9706296f5752c56cbe9d96e50c9d9ea309d24e54ac5aa5a9275e91f4056e2f5050a3ada022971f24f5b13a5eccce2f90973c94a5087112e794e8b11e552d56281d4e22ce715ac9c2c5466ab146aa4eb767abc4457a28c9967888a3c992229ca0a20d9ea36290129cc5122cf5b93347c5bc04cf11e256794b827d2d392a506c56a90533c4e482a3a58abc8ea0a589cd9f071624258a12f054744bac4a4a129cc9c3ca5a8491d25b419ca345891a9cb159ea310580882c254e213056294915e894e446c259eb7115484d2162a344952224a722a93952b112751b3cf21627923a162712dd7a8957858af613115ac3c27411ac57cc254620294c1458a0262be42347d6290917c9f5883e9029f4ea8e4e1631110193c1423c9d6288096262d6c5e8f33393be55e27483ccd157f8f9222bd2b68fadc25a8d82888932af7c87ca54a92656e6b0bd889321397ca449ea656ea708fa66710e246a8c3891a997ca7426a717c84d94e4b6668fbe5320c64693215e84cd5454b4e2f983846952ff9284b9f24cabd092128d0e63c92e849154051f4cd5e9b2baa28f90f251d262a2bca49e603272a622b113242496a660a08d4e9c4b702cce438953166730946a8c1063ea8c734ea65f2264a908d4ce9309139408f94cd1eaf88b161ecd)))))))))
(br 106
(br 84
(br 125
(br 132
(k 9 16 0x5eb344c57a9d1351273f41c9a93e24e7e9799ac4162939fa0ec512641d5610f83ac4ab6586f10e55cd58a204930ca24d1b3513f9986d41d27255e841d319a85113a71204a31026d9fc9586f70979627baf49796251b141ee4c56283a3b1d3e4bc63ac44cdee26b330dec758c1c5ecc5564353f0a34892d58b143dd1a3caf40cb314fd120be2c4ff4783aed264bc86cfd0712f8383c92c939f9c49789fa4d467bcc58624e5d9468d0b15d8b181c1d6f2917a314a4af65e3dd862ecc30a72a6f797af5124bccd2c46692f43d862acc363bde6231428d8a20d62116bd7ba7c5d98a6694719a3dcb1328f32f5ea4c14efd948876288d21d2924abd7bb0e7e2c40e2ab99b3494a6695962bb26613e61ab499af652314c321e4d54999af65ef783c4424e4e878cb30c4447ecd65e87af52e0deab30d8e162bb19b2705f30dfaf719a368834394355963595554cc3c618f75d99b2b25e588fd4ccaec3d9abd0c32345d996479bc9a8deab7b89b2ad9ac798c2c51c934457a638c3146b731e5262887a235921e9390749ca394adc4a5119f89587b0c1fcc32dd2a1223fc1d2b4cd0f475d94f43c87a1c96a5496b1c4ce4e63839906498c6aacc52d87b3616f90bb4a84888d88aed4609f659475b8b72666f5dc349d0de4f837a3d76bd5884c54ebd04ce9ebd4b8ff0b0de4789fd1cfe5185ea4c4daa6819bc47aae66b16693f28c0da830caa34f956c51119f85f0ca9f5192957c4a4e288cfcfec306f4d9263f956cd13f9283cac511a489288da4c44da1565d91b4948af5ef23)
(br 124
(k 8 12 0x2dc8ca2ea71270b15630c7f986a35385590ea3628ab30c7925a61a1e1622ec7106b70932ad3b330b741863cb5970b668235163c93b4510b458f24ece445c85a2e8b13928a76620d62891a8b1e6233d26a4cc428df2bac899c6443abf314d696254a749c88c5e7b5109aa56a20ff24cb7a8d4e7a1d4ab21eb32d5dc3c619515e820d0ec712ab7095388c750b0ccd4e89ea444b5868c92d4f62f515d87928d8b03)
(br 136
(br 123
(k 9 14 0x4a4b149956cb20e878a7a1e8714a6f236161fa36a248f43d56bb0a528d332163a568dac523654418d47399789c9698d9b4314caa34f91b142439572f7e84b912652848d4ec3684f4b95183a1c52a0e4b95d21c6f44aae1ec308f26e9d95f99a5e932ad9623cab29f0b46d7621cab2369f4bd8a2a3374ec51cbc225571b61c344597643c999bd566193e1cc31a77331fac309f30e3650e1e43c29a7e67694b84988961cd44f549496bb338394909b2a637a4cbfa3c1e6929f99d7646bd1561370b27cab3189f2ad460fe9523a89618a311e469764dc2ca9a769f26e8d8aed7e6646d3e2775d87aac53e362775d87b0e621873b4ce0ec713641976518cd92828536bd97846962cb2ec999477e86d92899d7436d44a4bf65e0be47cccae9b64626e9e97d0726a6da9af52628c8327229d39525fa91b14328369cd2626b5d245161164bca5fabd4f88d14efd1122794e5464a872a2315fb3b0da1b446c36a27eca492a6a31d0f24a6da89297eaf5873f)
(k 8 14 0x9eaee62ab176c314e295629f0c60bd41ac4a34f9292933d29d873f044ccd515d8a362887106bd588a59ebfc4396e319fe9f8830837f9569758b34146ff2ae664f4ab27e52a8d8a19651bfc9fb0d4e5447912a588f2cb30e1620f510f2a991b546569fd648394a22c16283a9a2f1b4491720f514e4a257cbd22f5b295073c856caa8941d1b3d5d93f23621c939fccc838834bac4368cb20d2f0b66c3c8b98eab8bd999170bb4a946a51334f57685cc6c612e618a563c2cf2037a969ebb0c5a78893165f332165e97625d8b0f458bd146b725e25e7ac310f439461568914a8d9eaec4f53e5589f30cab518972950ec58d89528c4a8a151b0c22ccd5e83f90e4b8db2961a9ca989da6e6649838a5d862669f12e8714211232ced2e93142c351b167efd))
(k 8 13 0x434bd1069d20f2d0c78e97a4c4a526663c1e1a1230720e9fb2c83b1e5af712b8ea1a4e97a1e8931bc5e9969f2dcca14663c344993f1d27463af4f221c9323c8ba466f0bb489073fadc0a6389fca33292220d8e658449fca35ba7e5b030ff9f90b1fe42e5b5922ea39890b1174fd1351588c326685976176ff8da1c52845d1a43aedfea31568ba1628dfe3fe360de7fa2497146a596ac58e30c17b3f94976871865d98aa304f8bd49ced2e25c4ecb7949478ba965ab18188ba1d2f25f3314a30c879f8379864fd269750846d3f4193f53a1c4996ea398ca5fa247030bd498932256212655a7437ac6473316217a5ba0c4ea2ecb98c2d9b19))))
(br 135
(br 132
(br 133
(k 9 16 0x7b9962eccb95a4c979eec30bb3b8f745a2e8309d9a926888735889d24d9aab16e16e8d668aab3656286f7638cd65863bdc3dd4e0fcb74aa358618a12a65cad272f18a63a56f7335566d19631cbd498f761861976631767722d17418575fb2f2569aa22f72c5564dc6187111a951eecb2c5564648d0cd58d4ca19dc5ea2d073514b2c57661c5c56556618b124526c7a6863a22ab17a2c4cd63a4eb6891621865da2466ac44e99a99162bd095336628d0a5bdccd9894f50c4ed5562ab9a8932c45e9865da343362244562ab95c8c889961626514ecd49895618c529ac716266af4448775898aab132225563dccd49b2c235117b92ac39a858c8c62c4418a3a99b1155b2c1e65e7b89d2f5624444b686aacc59a930714452ac395a5c4d44ad7759438791371c4a749b1c968f2cb978cb11a96aed2a254831c4c72dc6525e5ba9c30a22bd0e2ab01d69b2d09a44d566224e22cb66be48b8b74d44092b4ce23594392d23425c8d6398c8895b98bf44992b4092b889e65e1fa968fd52d2f2dd1b311fb114a8185f28313aab0a65ba344d6ae11b71958928fc6732a049a895236ca50ceb11668639349d1555666641b3562b3)
(k 8 12 0x998714ad21a9aec12a46cad76b72568fa66c3236659760f999846aee575f1f22ce562ce37535591f242c5046a1eb333266f761c4456d5650d5b0f2a1a4d96618ab12e0f275638795e87cb1cb355b2ca8a22c39982f60e4b9128b11183912ab12e435434acbd3c90d50d864ad56cb7bcbca192b7c86f598792b6ab088a2546bb15ba1946cb30d8a112bb262589313e4c2cb19ab30cd5992f0d6a761996810b12367e156b159cd43c8b330cbb46c466717020ea19e527215d92f28c1c4cb499464bc845eac5560792c58aab162cb0589bc9359859a7e93659310e2b155b348697a2228d4a91724511519590de55a7498aaaa6c3447912bd58aee6610d2f562ab2962350d5189d434bd58aeca689d2c556cd8f84989908fa9a4c9d4191a1134317a8f37aec2aab1077a5cc66a908b195aadef23))
(br 124
(k 9 13 0x12b146c30c79d88d1be46cb19a618cd658c72ac1573166acc1e6a2508ab1ad8ec34eccc5b837c8cb759899558ab10e908a751cec12a9728e570361c7c28e2e4f49c86fa8cbe664f4a309eb2e2e28ccb61c8606c516e09996a559614287196969e4a894295618ab4dc4b67a27b113cb2c2254a5988f11f3d65c5c4699649a9c4dcf243b0d8e26463a5a0e32f57a9c8b906ab12a8b8af14c672dd1153acc264aa444f211b17264a7578c716e6383aa44a737cc65acb66c2c135162dd5e1453a30cff2ae6f2de5a56c5793a96a0d562668ba0c4462ecb1fe5ba46a74688b1124788b38cccc326245d338894e8d05bc5ea222f51a591923228cc53a1bcb73fc308e35996a0d0e45c86a2c98a74435164eaac2468bcc4c24d51114ba2cc5168d0e221d1f30861aaece2444598648e3e2ac5142cc67b2d4a9314448d0ff468b7538ab0cb2aa362e61d44539865448bcf52229c8330cb54608f9d8931970b3fe662c2ff1966f8b883255862971918610ec3accb4e3510bd61a6622e4e55d11a5ed4666899ec44f22f4af0c348eaea1cb47f8716193d91a744f52d2764625a9561aac9da4619688cecff48e9e48d112a3438b93d41d2323e3fe7a95619e642bb)
(br 136
(k 9 15 0xb712b57b3415ea7669eebd0899b92a25ca59289753b1c162ff107170c68ba9d8e29d6e13f419424594e871fb1762a8c336167b854d8e66c2c20e44d4d2b5e889044c2ebb3141d8f33378c58b854d3344bdc7bb1516ab08b8588da3ab1236a710e2acde2bc39d464a46d4f0b638b123657849abe4b0b27695a16234878da9d9ab312648d1a31c66a3491a2e6f9991717a2cd57330ca22e59aae66cd58820c37a2557330ab51bf58a14e951e4598af29e56cd0794989e99a3caacde25ca2aa21e686b3928972cd4ec7858bd17b431315867e538bd45cec9d93122e86ff05ea5e6b0b266044d758f3337aadeecb22e4588baca4221691c95ee2dd0b17b2322c236899ec5eaa45c8bc847f90ef7288b18c84f4b199a466f27b171ee1135d528f798a0e8b5585e855cacdf5927e9597b3d0751b526439565ec945588dbfd218e8b3568895ea2c908b317a899ec5cf24948d95e41ea32b08748d4e0c243d16673f24616644a475320e598fd545132b4fe669288954422636fd8bcf492bdd1abb2568d841ea28daad1227b3b0975192b1b5389529c256a2254abaea26164fd1f0a79792b0b0874991b4fd4f3d27a142a39fb15fa0f2c715146895224f32b09511287469512f444a1cf33f2a2544f321089254a2295072251a20e950879f95d4ae0e893ccf5763f48d06d4b88941c6cae9434bc2c9f8aecc63631e16870652f969529698388941d42295074684498a1d98c8b4b84f4f2a514e97908a52248714244a4ca715d83a0d8e11d47d61a8a5446a9c3c91acb9fcec1bd4a0ca46a252e0db5d2bb3383a422949dc1c41ea2aea258eab0930e28b838538c262a852e4fc2ac9fb2cdb390e2659575d44af5eec3)
(k 9 17 0x28ccd8bb2cc30a3618a3162cb8bc0c2962e24cc34c4b37f859c5c81966ff0c2224b37fd650e45c294b310e4ca0c797fa2e6151859c5d62bb09f8f34b28d871f0a55d9965988728ccd14eb1499312c5562cd310a730953aca1c29d2e4494aa3618a8a945454b4b16652ac458a62cd8b8b12ac7eaa252b0c24e7ecb14e14f2d33562b397ccc638c712ec32ce0630cb3262bb24ac718614a714c57630c4ec958f59438a730d315352d18659889196a52ce2f519792522ecb29c4199659a74bd0419564ca2ecb5988925d7b4518e2257629d66224b322ea565cb562053ac52665a5c11253a348365857a9c4c84bcb54f2b49cc41bd176589d2c64a26a4b6b25ba344493aa12c54eb366c2c55966659032cccb92835a36b32ac5286b918ff12a4c99566cb8b8c72dccb12ec30a9c6dfe8b88d98ccd9dacc20d6665c8d4e8f8ab0a58bb2c7fa4609d65c8e2e28c9732d87036283ca94932dcab09d98553418f29eb0c4e88b9d9252774f0c58eaa75b06f22cc3529673d8d846e9e9292b46d86a50de45932b33cbfc9f8b7ad83ca5454636830a198d3b41b2d4a2942643ca1e36ff0a78d9bd671702fa0c9d4b42f9e532163890aeab6ff4c94e25a993789561c6c53abc588589bca29d04ac6e2e61aac23c4f2f4ff1be9e08f7f94a830decb14a958b90725586799ec8d7612e52b1462bfc116c552aac529265582a6a541c6dfebb0939d94324aab9786d276a57fb2c5587920ca75dc8c5e898cbc20d4a4bbfe361b4512aca114236cfc9aa5c45969418831e52a25c7965a967641d3d0835d9569513d8d976a791b0def21))))
(br 140
(k 9 16 0x45ca79da569191acb31495a46bb47c59986162830c341d4576106a730d8a28cb312e41b0e3f1b012e6359c7e36cd025e431b618835d8a70b353aec28ca6a76b353c6c4b9218db0e3efd0b332cde162b35382c566ff92853cbc17a8997a1d862673115f2309720d2353a67350af9988991c344cc6d4354eb314e11aa759b1d9a4cc2cd1ac72a2534bd31d0279262598a4a4a38a5cb35658e8710631d23388b32ac931fc4695649abc65ccc4695637926c798b345592f658cd448ab33424ea655af6462ed662f4cd4b89312659a5d8eb184c2c1972362a16315fe12e38af52642d1f31462b2c94a3e4e9c58642c638971c57a933fc9991f3fd8e46c7132cfec3a88932f47fb0d422ec970838fa168112e598835b87f6188f47cff638c32cc1c58e0619ba247161a5c638c72ece231c7faecc283acd44495364596e45c4993b256392942c9bc7d86a1438c322e23e8d61a944dd869322e598bb41adc20d7662bfc5b98641a046191711b2fb0e3e15ac362a85462742bdf30b02de6ea332d1206f85b2d66266f93fc4cdf216f573fd670b41d4420d1213a49c9566a16685e986f918613ecb5ec8c2651730df31f1517f849a76ff59810f4f7fa7499af5f21fe9d2f646bb117528849870d1061bcf2bd08332d7b33918ad10630c8332cf2bd7cb164251451d3e51d36cd15799c8416e7fcb4bd8b90d246cd2f6128924a0cb2dcca495ff2d8ba945b8933f95725a66994de13b17265feb32167f94649851c366e55c96bfd064ecff24b0b6383c8ca8322442e1248cff42e4a9b5ea5d6303)
(br 145
(k 9 15 0x1629f99b2c94832e53214e91119721242796288693b333143caf562ab1330a27f4452a51848a541455e244beb10bd4789d57c8556bb17a1b49d2f5564682aeaef94accb2f4bb17b113c88d32c3e4b31451146aed2a176ab0bb55a744988f0caaf55af5630b109484b74e8929bd62243332c5962431b49d1f26290ccc4cd214252e2422675327e128323d5eb15588d84b93a8dace67217f853a5c5787f2bd4f1115e4d82bd1aa75989955be411aa788c6c1b636999112c49accd2e14e8d22258d5c9a91b13acb14e59a36a733578b316665a5cff0985b345e99a45e5a13d3c92a5199b6113d4b58606749b0d7a13ac34a88fb0cc551a85f2274599866b19b0b2ec6197a6292a51a5c31546910a39693a12737a6d7ab1849334242cc9b99a7426e6684ac4998decb0adcb5466583ca8c3fcf29b0decb998cb1bc9384b142be7fa553a17a46c9b7f9e58ac31862f44dc5c0979ed7cde7fb0d3a45c51b0d8aa190c0c24a47906ab6687fa8cab0a14d956bd2ec5e89f1564baf60e2f51b285fec3908a32accd0a74995315f4949556bd14ebb27e949560892342f9e53f4902fa7d135d1373f12e50c857ac38890b19a1bd7a9b28c1033f4c511369469097ac317a1fca342d11619768d18a27462cb64218a44d2432c857a11ac30912c51ebd9293512998a226d66aae12f7)
(k 9 15 0x61c44f948422d1b4c622909311c5217cb34fd0a34896288a420dec72beb62c5211fa66c4458d352e27444af4cd0da66d547e8b15e8b1669941d52a31ca344a36620da38a523a93a1e58aaf09d3898a44b1df30909718a61a944b862a648b5292f2f5870d909294ac93ab64b8669b4fd11ac798c2e1246ca9c2c85c94458891e531063c36162a6cbafda4df332624c6170912131d4a44836a252e31e3e4846d31c44a3f3321b0b379314fb0e22f7055c444d45ec844dcfe22c37b8cd266fd0975e98e61bdcf9858c3186ff45c9293961863c94c385a2e252bd17ac522e458c74996e2ae7961a7642f981a845ad3b1fa84a4d9609f9da12c520e84b2dee213293e47c90962a4c08b4fc858b3b818276997bb14c719ab304ed4699629f3037f8c719a8198e30ccc2cd9a24d8ea71960af49a9d9af9162598936284bd62b31628f8b12465e936382465e9365c26161c5312564be6681881ca5ee1bc7bcc617092668da568191b4edee23e6294f1b236c718b0320651d4f8dbddff21618ff41c0cd3f636a77facc5389d29dfe47d334ac93314a71334e98a53bfdfa037ca63707236ff7bb0c6296e0eaff618b745cc3838ff59c0c13b1742c85a2eb71214e92131c44a8e3e3fe16c381be5424cc99b1cf912b315864cc45e3699ac59a4ccc3639335dc8495891484b12628d99c2445d9a7c866cc45d8c797a445d99a25c892cd8eb184c2c4ce0e18aa530c99a5e61c3499c1e424d4c34ac5892e1be630b84bdd572d)))))
(br 102
(br 88
(br 89
(k 8 13 0x22e7f93309753c2d0394818f5d4d52f0b84cb43ca3646caca4aa0c0e021fc3f8f33309799c1ca493e9fc6c859253f9259ac0e524cd4912e81ca6422da9b4d52742c4da4e42d2eab84c8c8d91b808a745d4316e4d9664246d2524f0b0b749cde92c0e522934733cb72932324ea199692923a49bc4fd6e8310663c2e13051964b98e48d764945192ea78d93526b3331c998ff63c6e161272532c2764a6f15f94a164d52399885a47254cc1ee8f1780a8428d9e32d3e37830d0d2627ccf4944e9bca7a7f092390928e6124c92a12a35ba0e071924a2dd4e4fca1889254860249c9989392c2c85c04f22633345c5bd05120f25387d1e64a8bc042745e9e64a2f53553c2c5a57a868539866b338c88ba5e263332830191c9c8bc6433c9710aab99cd428c65a4d06b713a204bd4992e214971121f47a839ac2e130f)
(br 129
(k 8 15 0x1969928413b1937a0caf0b4c6447d4741c24de9b1573f9223c92913351e328365a7c02bd270b2de4b0584823cbb127379e62f470bd499330b8c8792865208382c244996e45d43290a120e5245e021fe8f199f9011215260b0903ca3c8ca0d7623caf9bc509fd364a4792324da0d5ebd0cb496323de1294816e8f194191910729405429f919ec5060a32c419f62c87f19d7b690833ed7b511362f5261bd3e798c84d947232468bc3c28e2e418de524f3198083f85b1fca34fc8c4d89b24c9f2d923204fe51c1428cbd91bee12892524952127b0191a1e7dc1c244252b78286f20e329d1324491e3ed051233c8714ec6506bd5d91928546cf)
(k 9 16 0x10f12e25c9b559471b26283b2c24e0a8cc2c25e365463243c7f28e12fb109858790f7a4a13056584dbdc2dd264d899a6d2e18d4618c16d99a6d2ecf91c25f68104266b3315f270af25e4248a4e242af4dc6c9a848a133591bdd5624626e6649cff0765a7c7b9194261e25d5e1335092382ca4a8ad31923220499a252f094d90f25c0df2982c1c9484bc3e320f29aa5e130b0af93826cfaaf8d90b5661e079a4c4426e4a49cfa25d4f297b88f2747911e3989323c9b579f6132355890a6485c24849ff191fe3fe3649d194848dc95174264646cf71433fc261705047c8e0e85aac4c9264cc38a03234784992342d2f094480de71ac93284c8c8893384cd47fc644ca130b41c3d763fc7f9364fc6c41e4e41e367bc147baac42c9d4193348d1e5388489d8ca0c848898c9e52624c9d245570f65848bdc47926859e449aa28da661e49d25c88cce1f1912626d3a26687a4cab1237b8cf99a6ce62ac44c2c3793347c8c4cd36cf5d891b3c48d9e858c641d5c42d3544863112cf4da5625e91a6e7f3313567841cd6170f4bc25f6bd12f8c9fe4c49724e9ac1d5620e4451987cec4650987a0eab21e55c5c4b8978cbfd7626a49cf2127338cc3c83c142460eab6591b3dd091fea389799c65f6112a713a2128905344ccd2ebb09198888a460e2333329c9ac252eab0a74252e43c87ccd0944a4e16c7)))
(br 80
(k 9 14 0x10b59a9cf710f59b3c099c2e1eb3498fb156bd7b9172f487acd9e79087ace1621eb33dc639670b3ed2617a59c2cfb678c72f41fb2b46e1e43e16b353ce449e468d9ee0934ba0e67af499b1cb312b5ec8e1729166044a47295e92559c0d2640c819f649956c708b0999bd372381837c8df6bd1334a51711641af6062073392acd3a1235ebec4d6662431b7facd4e0a787acc4ebec4ad167d8bd1335f95e8b3887b22caf13a7d916bd418b31665e95f0507f59ab64b03678678cf5fc0c87830cd66611b9a9848b4187f1033f93a59237359289991b2743dabe1f3553acc4484d5272511b9aa9d66c712529d3a2243d95359a9e36224b333e06bd85c642be4243c4ebdd7a22f210b624ca713f92a2e7f3d9570f59817b29838bd918c753aac91a2e4e5197f891ccd174484e6222f5217fc654eb38d89294e7f22d1b0b324e4a53c3c538ff458a8accff33166838ab17e87ace662f4892ac93272828794cca787acebac717e3f444ccd7a4c50733d564a51b3f50f59c5e164650b2b2a3ca52331c8ca52932320f67f466464cd0b28323252536321be471744a6c232949ee2e8583c9029b918a3a2d9eaf037a6c939188b67afca399e4a415e909ee8f198b9170f3254a50f143928bd99c66161e44da175924e859331fd7a2675590ca42751b5ea431991ace0701)
(br 124
(br 129
(k 9 14 0x11a9d2ccb720a8caf4ad1f68489d5b8499bd5a7107b23422ca2389bd3a11930a0c955987108b2eeae879bc87a556e26c67a46378aba1e6f5ba748c95782a7d7a3ec710c65b8932ece26f56d040de5d96e9d28e1e28a8d2668ba86236d66f10e4ccdebb2dc4e86f22d3311683a8af633010fb4256e212bf43d66404cf242256cfa0c3cbf5790f282a4907050cf45e1e33d0b82abc2d66f829f6b716133d015064e4064616b35937418f94390afd3a2fc09b37c14bf8f88fafcfb67d04276cf5fc855a81105465215e90b216464cb879e48599e8d578578c24ec644661e254714684cdf6879c48ba46cb3791941d04a199641c857622c506469347c4991612b2120546cf1030b2467f9573fe4220c7107190a2c1c55a95a0aed7e9920a414fb5686f15a282712353b0f2462f94141c140df2d8ba46fb5d90f11fa08cf0debb8bc144b62e8791767bed6e1371724c24d371f1467d8b716e38c8516cf038c7d9e47dfe1bcff8ba46bb28622c96a4d5a5bc2c16e9b28e2e22e9d96f2145c057e91)
(br 125
(k 8 11 0x9191999a9c18d4e5b9562dc26516bf49c2c48cde4987f2346f5b830c64ab262a0c8c5064637c5c1bc7f98c2d322dd230631be8691c5c3796e919270b48aec4989348d7a5585596f2714122667235d85da66639334ccc45ba0511859332ed1167c245e8632456e0cb5ea9cab9989abfc88c5c27522b712213b357fccd762b4ab09aa54999c55a2629a9c53abb083448ab24c8348add9e12e26496a45764b526ad0ce24c6384884aed3218cc719d22a70714983cc45311d522ab0812dcbd49906083a196f315da76170f)
(k 9 14 0x46ccd019189726680c8d12b3212cb2122ae6645d090c626731848bf0e2ab90a6646bb0995dbfc4c8714cd3a5388d06b8bade020f29512acf22f0106f3f96e11b013ca744190933d334a93112e98cad4e13b314e44e8f34180a25664245ba46a70e2ad8469852a1bc8ca6a8753ccc2de12538bd17a8391837ab41c4de9d0c29510e37a9e67410de2dd4e0de43a76670117a13b018b81c5572d0de790de31d1a9d9984fc9d99a468d13f27646b753a445599e7f89515671498506335345c244715599f35041986824884ad04e29326aff99848441cc49a7f09529e4e4cd3d9a98c18ca0a254e21257cc52a8d26aa0a62262930c66f8f9c646995d82249191a34b71264695733132256ff13323223174696e45c9399aec48d33538ab2dd230165c3c2bd36598a740491262995d853a4cb315e5d88159c8d2e15f2309148d4ebb16e26299578c722caf53a4c53a022028b40ace0a12691cc437a225ba6653d2f49a46915588b036a2d26911762ee46244968f27b4bcb0a6222d236b49a657e2ecc718e918e2972af050bf25a5592346cce629908d578b72cc98abe0a0b3939fc4eb1d7e8184820e12bb17625d26ad17a6388d65841a75095da9c4252e4e830c252a11b090de9d53acc45d762753359818f454e5769d53c04212935684260a935784cd17579173ca129520a3ca756681041ccd762eccb5689d0c718ecb37ccc6596f1755824cda968c6cb13d3193abb1354455649b1d4e910972457e18d2b5783c838a4d2ead10291abd96263230e248a4d564d4910633792b18e464acb598d27315da661f0b)))
(k 9 16 0x818f740e822ac9798879415022ac9733e421eecb1ee48d2667865c8cde33d1b0322e0f72333c6f236070b02632b4ac8dee2523acc51785aad5e0e2f746cfb0a33dca0a4e461414a4d6a367c0d0b5f87ba7ccf29c9320a5fa6c9191948d9efb09753905949eecb087a0c65926972be630b5e833e0633d238bd044ce2f3119e0f6bf2ae2e91c8455883aae2e0a246cc6162342890f45d1b3111a388c228d041ed7e145572191a546788d1be2e4cd0f9190b11923647333f485883236470f9888325e42bd5dc24859966386f4248b1469d0b291c650f81887a470331c42453c5d1a4251729e1e955d90940d172548da82999418190346e2e41ca0c0e128d1fe2dc91a7c6f819031662f190a745e3705141425174088ba356e1bca745c91a2e85c252b0f599092064248ba066f5da748d899ca606143a0c0e12b318e3f9169f11b424c785a9c8595150499a2e45d541b62e84d34aaa744e8fe45a7e0629d0b21245c0d07191094684692337aec4251a37acd3a0ff48d06bb246858fd2dd1923636b332d4f0f21655c5b8d92332dee50448d1b42e72a787c1443d9627cff8d831a7ebb2365061e84ace4685a5d7a21f0321ecb23682a1e17b2943e06b709d5e91b18e5ea2e9d18ea78792131c1bc8d4eaf60abb22e147175d8c745e1628cb742c06d4dc5e932313e519261369f9190b20e9b22d1b5bca606bf2464f85bc6d168785552341637491238dca62e46cf715391823647538790f85ce49383ed55058d899c8c939fb537bca57a41ccb10594a231b26649a364e61f0b63aad2301))))
(br 99
(br 88
(k 9 16 0x43d052167923687a2443d968584b97b698dc4442c41d27035fa0b2919649e3681879859053dca0a0b0322e99a0b0b20a27c4f9c47f7d852a0e59afd053ee075194892bfc8b892ace170f07d3c88130c0c495fe51cff7d8b332cfb21d170debd8787fa2eb381d46329d17622f078d87924459c5c22556a78583c9230b24f41143178183d22e85a0ead23683a2e8597485a9483a2e85a748d9562066f2962e85907869e5f62ccff43d031fe2cca9aae16a7216296071728e8588b9ff0da8bec81a4a40e2e4fc5927f357da74379fe1ff2545e0651d1742cff7d9173ed3f869e6332d059c0cbb5f907558bf43d051425f9569d1422369d9feb31febb5f9573319655a9c13abb5f957173486592724e9155c1c28497a38a1276bf99a2f03948972ec83b2c8387fa5d7614317599970321e83899ca43ecee0621ebb32cab8bd0c5d8ab22f0f6594726692cec52c5e07271fe55852a0e9345e0613349c1d96c53c812f1b598a7c6d761667913a8365bfc45d4a24aff25a4ec5d67038cc8445e1e13387a0eab06f2ae57175d8ab24f070599e443666574b3a1aae5e031a0c6f5dd0c55cce2f0f6589a83155697978bb8bc3e360de25cb3a3c142ce0a13ab35fc5e0625c819ec41e06399031ccf217a792750753127a3895315270895d92e13b5f93cd6520ab352f622ab7d84aaec1cd22ab0fb0ad48aace64981e4a49555a2bcbf2acfa9117e93a69ec1ccbb7d8bd49c790379274d48aec4455a43d7a7355a241ec632e85e8bda198d12063568795ea244d61e97ccc26b4387911979cd560e2539cc89286b49749d1431ac655f94e44af526971264a8792249506f95ab52e2fd0f4bccb4eace1709)
(br 80
(k 9 15 0x4a444c2c94bec4dd5a5e94e558a7858c546c56bddf6236c329cc512a9b8ab53c2c859f644853b0d4af742ce4618c58dc84538f729e3629c43d4af7618499130f166a70f729e72c3858892fc51b1461946a70c35288329d12f77dbf426d3a22e7facc49d222250a41d3a29d177eaac1fe9b4e9fac38d84da7cc31862fe360fd52afd371781844aacae88b5e829e1e82acc2cebaab42ce42acc32cc59c3d03aca5230d0f448ab24c87a06c315682ace729d1564988914e61ce61e167175fbf6170110b23ac540459a0a51a9c538a762cb50a206c54064220ca32ac3fe72c31465584d6730f61a068920626e1642d26484484d23caf586970796195646dfe1e492c6e163fc859bc82a4cc381acd3a29c2cca353c6c3fd268090128d2153b0c4068210252e02b38b90161c0c6294efb7ec644653a29c9cb15f62ac931262bd0b391193c893478b324cc39ca7453893488619d4893c8b324cc34ecb61624ca72324da7642126bf2bc24e1642d1f42ce4628c59d83ca4cc54dc8461929244c349892acc99a4c24c8923cf2c385cb44d89b28dfe10585accde28c495fe23cbf106ff8ba6d0e4a50527685afc42cc237af5261f7191fe4053347a6c4da0a4391f0b61a7606f9)
(br 124
(k 9 14 0x242a518a06d8297f0b84ab42771987849d670508d2fd0521279599870f8593b45c8728c43d4521276858a38b84b90f0b61c3c24b1f7fa7685829a6c35a8e2ebf06b22e9b22eb59ee3e0f692ace170581828ea29cc3c82c25f69d10142cf22ad8a2ed0b0bb3ca965a146ab20287146fb07955898a02ab9990159c2c4b451d46321e616c34e85055b2d1014b61e21ca38c851c6494a5b177da760640d0b088c7c4466f2f85aac2ecc311151a5eab9989d1664447955cbe170f0c351bee12891560ab8089d4194f3d24e29d1aa387890aacff266808ff0a346c5d770f658a713124ea1cf62ebb037ca41be4ebb55c25f629c29c9d9a8ad29e22224a752aac45e86998bf3889d8094ebb0378e6ab97b2c2ed3a5295e32e6653a4c87893445291e5561cc53a4e0a2ec9d097a86714ea4d7f098585da16ad13a80a162746f14a90c5d770f06f5dbec1c4579064daf5260e2932b6160de9d28e37ab577051368093b24a84a6d2623eff0de5687f52c5d7615a45d4abb14a57a129385afe0691)
(k 8 12 0x21ecb0a3414bf8baec82c0c3dd7afb1467ba0e485079981c65f0f26af765893a7482aee362fd051471be5288883aee6af77daac5f95617e7f20a5faed5a1eefb15b97aad120732ec8d56bec2ecde0caaf29d27050bb7b89382aac2acbb9989c9b526bf9889320aab0892e92f414de88ab52f0b08bacc81b0d3a3f44ba757a22efd2f4465fe3f451a5f19282798b8871e6169d8790b1ee85c2412f36af63622e4bd1684af616fd10f9990f466364ccc3464618c39ac3e169d559030a58b97acb06f4e94a7faec2bcf30b1fe3154624e17050afc85fe0ff62a8e3645e0640c2f49d296722f6129385afc87838c3d964452726e3614abf4144d5539cc3c24d7f0985aad2301))))
(br 93
(br 88
(br 132
(k 9 15 0x3ed26d267c2ca69126792f1913f27f3567afc5b99efb2164ad3f67890d2483a3889498cf20d6f0528a2de8210b4b9d467974499462fd227d06f4bab451a769233c244c667c94b79a8af99e5bc1e43232062accf2ddf68b89724e4d9e44b9468524e4d96e9191c341363fc1df622243e6a63558fb5b89a96f0f14383aac318f6bf8b88797e968b724d03829ec5592d16f058bcc4030d0cbb2d318a3a9b2d81a5e161fc1fdf6184995fa0a9305f10d9ac3d0620e3da157e4b98c18d2e0f6972fe070b21e2a638c3e6a43e4e43e16ab21a244619689ba8e9fc0d2d82ade469520a4160643c82c0d9e0df05286256230f26a4d86f4e9114aafe2e1bccf0de6797f2712651875868a3d255a4953b190de9b12712a7f0fa9b5fc1c50c7b32c954064e18c6f404cf9ac3e462744a99e254ff0529e9728ea78ad1f4953f8a4d1d1726aa4d3e66bf12bae92a1069525c991069d9ac3e16b30a1c0e0a17d077d82f954959f612289a998d5612f0f21e81c148c8914cd36fb6790516641c3cab8b8832ac970838795e3dc41c3cde67a441f4774899e33cbe202911f73347901878af97c4892aaf33c449226f31c9c9295f8387b2be93089489bccf879fc49841bed9e13a495230526648becde9b125a28aa4e9337dc66460ca37292a6a6a510751e47720d1ecf153a688fb489a9443791aac4b8694e89bd34f31903cdd45b26291a451e08f91a44baccd9efb166988b30ca54cc331498248bf4528e18ebe67d2647052a20cb31ae88324d1148e8a0f293a683f8f63ba5cab0c21847a839ac3e16bd)
(k 9 13 0x4155a4152a0fb0f80c0c18e0e859568287bd047941606879231531bd1744c3e22bd0ab414fb4057a26a19e710df515ec661e07991a0a505050b78399efba8ca4126379656648ccf5e8a333cb30debda8c66069d1224a96612b3328c99a1a7912333cb77d91719e23ccf5bbed2a918189287965acc8b8f225ccf4e88332c791fe67a7567038ccb459a8292a2e09338af41f4659bcfeb33c84eaf492acc59c5e324d4933fccf13d9aa4f230977f99e404631c646bd232b34c82ad233e9352bb234ca548292e5584b9362867938d0646bd7b85262e2756613a6f67c144b525349329713233c9b4894126d3abf17a12e6f568b33e8773885994b3b20acf45c678a58b9c686414cf10f52c5c3e996404cb318e323938829175fa46b34d9e451c92bfc5ea5a4ec5d6629265ab4bd24a6590638a759e2670d28abd2142bccf2ae6fa3a022f6669d91c660721))
(br 76
(br 132
(k 9 13 0x40c40d9ebf20e484f745aac869566790724c30cab7ecc52a1227eb3d7afb1210615ea4d8617afb0973f92290c0e8f051866789ac85565f838c8493afc4868f05818c54cc9ab0c505339392b9ab3e1e30c8797e9ab3c998fe17e9348d1df6f9067c85064dc8382895558b3157335f84a9014cd070f12a41ccf90aac4a9662ce6619e8b81afe6a50d33202b3080acca1be57e4849182c0cdf170bf8184eafdf22fc1fc49c3e0a2757ef90ad308fb7ea544a91f43e0a4a4611069d5facc4a87f21e30a4e0abd988ad4c49ab3c568bf4ebe482af5221662ce1e870b387a548188d11b4b59afe030b21a2bca714ea30c2bf4684a4c53cc855a4a449e0e594a3410ada18ad93c8446c0480a14106638683fafd5a1122898c144fec3469852a2548c9074668abf11a8ca8c9388329c9546c3c82830d157e5192720a5fc2c6797e8292a8d87cc48791b010c64dc856643c1fcc29511a628c587bdc1fca2c3e0b314043585f11b017b9251263797c379073182a4431543309222750618a612752e09db0c9d1911e379072fa1ec53cc857b23)
(k 9 15 0xe34121a9e98a829233151b3120a9e8e2254a3414bf308f24153d27b3914e4392a51a0a6198cb482a5a9c9190419bcff48c9a8d314c21052fe1646ce451a0a5f8bf2f8bf28d0541826a34c5539866214149a46bf38a742f67a5192322d7e1bd23828bd2b52911a5ecf42ca76722350b26c7117e82a2c1fe8d9e98e5a910af22d0a3c84d8c348cc638d0c792465a246629e55a232629e57a18c7f26c7157438af48c9794a6872d3683cb1495a46714ec844f46117e7110528c28e7a8d96a148c88320b0f28d1a38a768213a5ecf41c53a5692d17c968cb251c4dabf21642d262174991c15221e48ca863c9232d25a1d496ca4c53cab449c71464c53caf48790537867996ad25a714b95d2872d5f9b45f90620d8a20c45a5c498933fd16bf38a7643030cb4e92a3fd0b59865a2c6d03ca36668586f24e4e184798ca75f27b8bf146232f98791742d7e9d8184fd1a6290a3694654d3f48c8c2fc8d2766a2167b86f82a757a42c235562fc49c14599e6172715e3c882954c52353b237cc3c2ccf91b53785a3219f2706d5f95d3c8bf3e53b0b8786d026d7e6536d753d0f7079aeafcda5ea441bd7e518bf234da5ea7647039c91b0de499867fc141b436c144d98a79ae95d18a975ec8c31838abcf72766a6282751baac5c18a798e93a2671d0713c8cb5d36c8d7e3e5231234eaf6330326a3f8f22ccfa2ac939950524e79368f908cbfd16712768bb153a0ff48d2e6d18a38a757b0f9084859e8788b47d7f03015f3546a561e1bc20d54468cf2ceab035fc2c0cf46cd61e558cf2942cd16475fc5dfb01))
(br 72
(br 124
(k 9 14 0x809b50d27a8d0a745e7b2126685820cc65d2367a42c29e575350c4a91238acf33a8cb43c88b4a88b45e0a45c8b9090524699a0c9991791a555ebd116378794145386f26b3342ece82cb5121474b2fd0507dcd546a5a0a89a8ab42c9124a90653a024145920b510de5392d4150731117829052ac061624696a7283468a72556e0ab96afc91c84e29d17e9192b4cd238794b28691afd05858b718d0521cab33df62ac2ae43232fca59235fa0b0b10e28c6f2fd262fd565b99efb94825696ab0de792825ba467d94929c9585c15122fd23156678955ba66256470f0bf41526559055b90f67bec1e455a569624d2309321cee45d0d7e106891649582c2d3a05baad2a90c8c4c5234188390855c8cb74ac3c42cb7a5bec4aa4652d4351d4928ea4a865f2469521e8fa0e1648c47c9df7055ec241ff1f42e7a18c9b1c6420c24b49d2f4df3d213219180952e91b2d528809066f4ecf45e8a19c53a569162b62f218786796e950b787a460de9d2962f3d7d88d03ee52711f90e1ae2f2d1364b61620d014692a1bc9d8ea9333ce29d12933d26544a1a0e8b4391f2831715794c8d4337ab57e22492abc33c8724c47936419bc5249b37adcb21bd129d01be4ecf48d0b2de1251d232dd2a25b17a489d92ab60b03)
(k 9 14 0x246f743c3fd0b5fa0a4e61e8b09d4490f2fdfb17090c8dee282468a0c8cde4cd0b0c7232555e0fb232361be475355ce61ebd1397ba42294bd4b9231239ccf5218789313524e0e1be469d19e12536a426f91a161fa90c6e2ea55fc0c5b82fc14fa4151a19efb19ebf1219199f054e890c8c08d9ab3deefb0cf2dd239286296e919bc972fc1424e4667afd5a45c235352de5217e51ca58b238687d92183afc1130382adc7ba0eab42c225074855610689828ab039ab6867b5fc5c99a0a416064cd0390b3d1643cbf15b0b08bafe524ec8c5f8ad85a1c4352b4151722f0ba39073ec83c5d0b9a90b8895310fa1cac87c5c6342e46ab13141d2355add2a50423e174b3dc7b92b0f290d0c67cce2e11a4192a3cd2c95bde170f0b733c67c2e962ac4bc2c2364acf7bbec2ac41e8279a589d18a791361270746e6a5047962a5cab9085695e790f262837a6c631354454137b155e9720e2bcad3da34878de0f6358c67d5791eab7bc8c5b8b71575b4485bbec1cd5654d1741c2e6240cab094da5270b4b85b9ee9316efb10622e835bc2c8f90692c0d9e5148598aa2a525f07b85c9415657d4d3f9494962c441ec6e7d95b87cc4a186321e6f62c84a592ba3947a4a4220c418de9b274a2b791c157b09))
(k 9 14 0x47d463fd04f256cb44ce168ba467d8a38c8fb30c4a9071782883a3282d1443ccc41a8e829d0a529e7e4f49541516196a321a46a94ad2f6a218430d049ea0b512b42ad171c54a2b27111a21ce2a5a09e65a0de43a3228d1a2dd0b8289714e8d10e3d8de7fa0e5a6120a4688328ce441cc2ad893cc5199984696e61968c52dc519cd04828859bd66415164a88720a6f15441b14418a353a3437adcc21bcc31563da54e3514ec3c256160a29851a959184accd0b558bd222870fe957d855af4ad0e2a8a745e8795694341d3a87088b0ce2428c342ca72dcc2156712dd3a9587891a2293bec274c288c3d4628d0f1f618b2b87d0445c7f858c550ca589520e870b28aaac8e1f3182c247c9ee27b0f81a121571740dfa12b0f3dc22ea787846d2b0f1b4f755bf57a42c8c957173f430d0991bdc378c31bd09468f928e33030f6378ff48d055e8618df238185920abd254a09e62e4148d1e43c956414de5bc9c43c6445d0681919618ab21c6f99d44828aa4696f397cc3d3b01))))
(br 87
(br 129
(br 88
(k 8 13 0x9d21e5fc5c254835e8935fa0a13e2c89332d2a4957b2317e82d453a254869e44a9969196ca432e2e3c85e9ec32ea2a516e6597b2310620d96cf4ec6441d7a2f4cb4f96e2dccb2fc46596a58b8b718a18a3d9e5195e96e930bf2f4b7949322f4b74e8c53ca6c4650618b0f3cb2e4608bc3cf213b1941b2d9f211965e8bd484a33d8792d69d678cb0deb72f44198a28b0b659255ec8c4189f27596cf82808118eb6206cf074dc8d7e42cbf035906795eb14378bd85a6d2f09)
(k 9 16 0x10545c2cd3a26def2320b0b2527b83787f40c1616cb038b2d2ecf1274647126d268b893166498b33093a8185afc6796e8ba16136bd1ee90b14cb1366594b1968dc858a97918928be41a4d0b126972164953723093918835344dc8e3e1072385adc1b5261b46f20d6e216934b8831ad0b26c4da372191b141c525958d63154614937b1516082bd25a9cb1506cf8282f51f3dd294e98b230de45c2c6293685a4d7e910cf28d213dd8a1ac953dd291ef095e862a12a313617a9b84bdd1a32d1712b0b21648d9679878212bd4dc8c379170b17a4da16935f824e8c9ae4685a5c8c92307959c2e1ecf0999e4a324e8cc86460f32145c9c86d90b3d0b87b2c2732746526485094d84dc8e2e0ea6d22c932124e9fa5eace16bf4cc0431433cf2ad90811e7f5fc2ccf848b72167516e1370728d7f171176296f0514628c8c8de7987841a4a7b4ae0acf4e9010de2364685a748c91942d2e4650b3ca4c0f3239081b6130585b2c90865c8632202466427987b3c0da9b4986d274bd85afd3224c8590123537231265ace30511a05f17526ad26c4d916711366f20e0ab721e43e1613d96a430f67b2c23e80c8d360bd83a6d261bc8b24e16bf48be44e82053a9b8084dc062e2027ca6c7c8fd80ace162465192107b94a8df29d1233e547015b90b27c1fa909467b8c82b49d4dc85f3170f98584dcf71915af98ba2d8a254811027b101465213d8808f9969e41edf29d85acc15b4ae1f394b5f28c85d90a2d9ea1))
(k 9 15 0x5082661f1780c6c87b2c166166998bc3c4ca2e1494d539aaa6566bf80c2c12e67a64b19184c963235f827d8a679632365852c35c9e470133c4a85bc8d7a4f84fc8e4e9d13a49d9e2757e991334b49398b234f899b2d2a18a3152e1e64f235eac55631458adc247015e9014c862c8c9509762af562ab19e47c236470112346b3d32b31013148b9f2cf488102798bc0499a46cf4c82449d67a0455a5562cb87865c3c65c1449afc2cd7e9d0c532cbf33e2e414cb10649afdf243c5591a3cc8c468951ad5624cf34b0f6275563e526bf1064c52918cab91931253233e527055ea44404f21237c89759cbc8b84ac6387c8df24c567056587916612231a5d27055e9173e4458617ca4c408c22f439083314e89d22e7913b1923602b35fa641ec4e9054db3e2e33c25d2731c8c3d92e930919d47d488a4c8c973caad7ab185c242c4c509758af449e422133513284c9d7e485093153e4844d8979a86393c24496521e6421229b31612b15ec8d56434415265593abd17b110829535592612e6324c1ac7531aae469117e25d2625618c79a4c8d56b15ec2616157090cf21aab42e1299216678cf8284859e9555ac596f7))
(k 9 15 0x618fb40d7e9d33c4361e04bcbd268896e52c35f681b1414f0f3ec90aad8646c24e1a8bbed035fa645b99614b1761852b2c995984cb3cc322e41adc265665bc3c23635a94cf8b88fb0c5994b1711f52cf29f8934d516cf4cafe07010fb20240513035b9173ed035f84ea54252fb4aa9d0161840e0243d1b53add66a112318afb30d3e1075fa4c838a791aacfb32cc35e81be467da6c49afccb33c999237d99632d9f2d818c526a17b079398b2320a55b2cc317e67923246bf4d9970390921314224e61369122453c8646bd0ab5eb2c558ab9190522c4a516a190841d2390ca49aaa60f75391ce44b9235fa648fa1e27e46895eb0c0509bd36bd09b4854a47c8fa6d42c391883a2c932422426f4dc8c5290748d42c35fc0e024d50b092a0e6afb156c50cf48df685afc5888799f2b55b2c12ea70e280aad322ac8b90b0c919237d8c38288b12667a457e13685afc65b3d6303156244b17d844aac30e824889b58bee5e12624e4efb30c6199f0382824e9226d9eb18590b0cf2fca0a9241e066f58a6c11aa74cb0c8784d93d2712a734889558aae46bd8486589b314fd61c846784cc0c3ec9b81818e6a46a7c2f99e495f64dc0d33235f84fc8c256cf27e46916287d9572312f7dc342ae47210c526e470361c2421323619231fe0c54faba9942646bf2468289d3f542c39084f98627690984c34248d832cd4c5359369991830e420da9984c8d9ebf81c04295966787fb144260acf81905099495014264eab055c85327d9052ac25e5e4d54991bee12c54fac546f7))))))
(br 102
(br 124
(br 125
(br 88
(br 101
(k 8 13 0x409473ba4c9f843cfe460cb0997a2e4cc8f5589fcf42a957968832367f157fa8c24e7e48d17479217faec8691e40847c841c642486ae8accd56af25e5b92f2dc39c2c51c5e6e07397a4cb7868315354654349cfc792869e859d267785cb5fe09924cee42c85a649f432bf33143319094b4ee4cd1ea311599abd570f0b79b9372629b93fb0c8c9bc5d1f03087a9c23666af85820e7f211472d7f8a728681a3c9fa5a4b51aa38b9210a39da6f15122518910f296a36870f0968f26f4890f46ccd56c7)
(k 9 14 0x31aacc71565181ccdeab63cdc1bccf4e9fe12f3319ebb28c39c3d561fe4cd3aab1fea3639c44188799e9d1068f8186520cfe4dcff51896a135310fa4a7576212811439391545e064251587a3e9ab710d1070b4252114984886a9d5b334b867c8413d562f5273357899956630b72d8aa8f2bd57a4c4ea12968af5ba0c33d065588329cde4ce6a7f896a12559193cd4c9d49828671315575b2a6a7569ce1e21b091ff5112d868a1cb61e49d0d84cf424c9d2ae3224c40aac96a1263869ff3351cbc2b499558519772311a91c0c5bc3c4251a31d0f559f449d561123c8b71752375156994d9369226457a3c4c91ebb22e18e465b9fe267233fd56a32f9034850f121a993a86ccc90a4626acf2dd3a247338698e7faec2ee421ce1e0e743638ff2ecaa91e29abc4bb1c32a567f9ce66ab055bfea20cb0d08157aac55bfe66a338886b3c998af25a8f81c8c8591e558ab2dc2a67a96aa30b8698f270e24292f15f2313acfb098e2acb709b398fe57b3ea61529d4b53f7fc85070708f28cc72eea219f654f4b2a7a839f95e07f4788f5188f63d444b94633ecb3f328a32ecc72bc3fd46638cf9f9945d8f62ecc727ea32a89fc8d3357a342be4629238a3e66798a88d26e9b28c8c863c650626e9b0e69326ea33287fccd1514656d265546cfc479338c93d42c55ccd1546abc31d5617599aa6ab3184dd364f27b533987127b2f17a7b2328f49823e6719419e61e26cb71267f1332051a3cabc4697abb03fa4c26e16679ce1e4cc9320d2e11e8d11ea92055e10e6551cdc4bede9b94f33d2f3884787938ccd5e234715d9374bd4659495d3c13e5e526562b4979c47ba99ce1eab31e1311))
(br 103
(k 8 14 0xbd21eab141484819991949abc87a2e90839c3c48aed562550d0de3da7485855c866a9905547199aac8390a055f0707387a6662862c3c479210459d4e3334caed5609342ccc909262168c9e6669957c44579220e6af408274e30f13b212546d0738794390a2491212814984b871102c539c3d5612624dfe4e88aa45567124226aab48931445214ca5576ad121409064545587115649a56568bc85760774eaec15396ac6ab4898c1dd564492d1393ba752216c9bc24236a6af40a4c2ee8650cc61553395e5dc852da9a0e1e12222d331704ca451626437a457622e0e9d24208945cc62e95a0606b7)
(br 91
(k 9 15 0x9186c9c25e5186a22d3048d351f0324234e221a72f45e62273212569789d8b8c73144939585115491740d5334c6348c3c20e4e274ab13a274ca273535589d102993f881275172d855d4d5e931fe2252da9a0e1e10f48a9c96a1e2257aa9049cae1e24e4e7fa644c92b1de4e09a9987a75a70b023d263fd0d390af40e4761389434e6422566323e221b441a06699fca31165788f13969a761e10669a548b18cfe2546351d0423cada19233fe7321448218ce9329c7f9fc23c9d81d1c7f88b2eab52228c8b34c2972ba694d8babc3fd46568a32be7228e9a8904991665235520ca6329aaf4a95a7f282a48ab236729d40c5422caf20d36434ff5193a18d030c67f0ab31a8c93a428b4c89324715107271564d8934e855a2e9357c3c1361fc8b4cd56430340b149c8af143909bc43a2e5ec3d3a242bd1215e994569435e9bc38a351e247151a70f20e9cc85fe10d3fc240df1747c0c4e86d478a31b5572706b4c495c467a34c8385c3c4e841a3c4190a36aac6986741bfe7b214c92d22c22f3d96917a8d4ca3932a9b4c22d5193a1e69c342146f22e7a45c2f8df27a88ad8aaac23ce2234ee0e243d23a4d0cde9d11145d51908d3879238abfd22bb)
(k 9 15 0x6998f0b04ea1a9385abc98a1e81848c9331e17412473184a2a90a9cbb2623fe428590b48cff5dc1c2bd261219ea657622a1c48b24e668f2424f47387a654f1111e85811f338ab4c69a170f4997620699d448aa671921f0b12e3ca129918e4bd233190f40d3337884c3d26a953b2c3fd2f56840cbc57cd5233fe0e196c70c765ccd4e24649c44888af65cccc71265693348e0f2709309da1b1d5a15e93071254931ccce20d4f256979ccf2758893324cb183cc46662465a7565c3e16204931371b53340ab415f0f4994f112223892629f3322f0f1fec748b2e2a266971594d51199a2c9322210f4998c43d275538a8c9090f49b2c25f1199a4e1e44ea120e6933c93358d0931d04338b199c95c24c711878849166321e9993345d56429919632d076384595f4155422eab0799863ab62a267071334e87945ab64e41c506c63ca643c826d053aad242cb87a058a3fc8aa1625471a1ab423cbf919ff070ff45ea2878712362b1112a1226f3892743d0b0c7233fe722ae388c590923233fe0e29f332663888b62c84213430e217d2a9395a2f0f88a6576ab))))
(br 129
(br 131
(k 7 12 0x4e95e3797a15361404cb4fccc18b31a2865ac45b9491974558976531716225abb47841996b19493a9918a5d9354a563091332f432d625da66465b93b28cbb2659f0f24680923132c522f014f822e814d92d45a744d89945b156e45c52e121c516810d6204a5a5ab7459355da659ebf1014793a08f4caed6ed3)
(br 101
(k 9 17 0x2828badcbd29e99a2eb12645494f4cd622bd3229e99ac62b61152244a95b845a7c91266a95e8b727cff0ca3998e479fe6f5885d9634716f290e70b1762c68e162794b616ff4c8a913e5487153af49f853a46822a45da462eb7063c2cde06347c8cb726e9fbfd4e3fc6f14e5782de8f1ce8a5b2442be8ec737d362eb10fe57857c2ce62bcbb3148b8feb1478bb31496c2ca2a5ab17fa651b1908fb08489366f063d34dea72661611f5948c812b2919028d046cc52d6383cc2e6e26e989e6866f8b8a745c1e67a997f84c4f26f42d23242ff5e8bd18a5da169910b4ca824b5318ba356f0f1022058a09491f376291a895b89f29d7a037add1ebb0732127f22e8b5bb140c29ba52b7398b722e948f2af40c2d321e5191099ba1eb726e9684cd16560794fd5e530b1024795d11f4fb0c8c0de3cd14234dec798847837b1c813cd366f1758c14808ff20616264815780c3214caa58a216a9202859fe9f5e89513e912a47fa5243c40d5d123fc37a3d769912921f4d489474a49ba7e87d3552252734ca9d6ed3)
(k 9 16 0x22e7fd247626cbb2689b28ce2b11290f6ff598989bd76cf22e8592617d374f99e2ec45eb6242812767685a7c275661229d5db3cdf0512613b1f454c545a165d8a342cbb67afc4b4fa504ff2ed0b4c87f97a1752254a2c314cf4597685a663228cbb1224cd042e89b28ce22450a22cbb4cc5d090812668228b318bc3d1a42499162314b14d91247cdc51902489325f112629095890922d3a24d1e711625253a51d1f13a48c2d362249d1024cb14cf4588f2929d5d9bc9b89b3990222d2258862a2cbb25287c2d32838282132905d94c5d02932a66287349a6c2e91f0718fa653a15a811027fa652645c996289d0e2912ca9967a2c4c86507145a752224c4ea6c45e8a8b40c2d7e27ca90f645a248495293129a49169d07fa2d269908b425120de8f4caeda624e8fa7e2ed1e7fa6ea72624c9514552341262224e20be53ca5220e27323d625cd455449fcde03171225489b42ca92c4fa504912a5161165da4e0ff44aee3f6b28e9bc2d4e1231f19e8b1febb09194a6e504917fc2d328317653823e628922a81a0858cb49bcc62e204a2a6e8924e9ba7e2a65a26f0b98a9c3988c99d2d859769941c3c6797653932448a714f17589510912c5766f20d1e29c85a248bb144251747ac66f051092452612293858c54d90b2025d0569cc654889940a4c488814cb3c40b1516bf13e42d224c854a2d0909594a652640484c5443e8a9b9fe4dcaf3fe530b4484a4894192a38a657617643e169925685898c2e1ea921e43e169153b4e9ab7)))
(br 133
(br 101
(k 9 15 0x4fac4bb2bcc70ff5d95e4cd8e8d14e09186cccc74fa5c88897d0517123336393322e1f48d99ac55eab2ae5d88109f99cdd2e4c471204a7a6f112462a488a6438b1438ac666af55824d63051260f2935891124cb140aad8f091765b9564cca72ec53adc53aad22252b706f55ccd521cc5056eff2ad320e227d4e44666a98a84c646ab1524c9574cd03291029993d445572f0252514cadcfe12aab25699578611064cc444a9125b89944552814fcde12d326e244a929dfe40846a060a11a732062e234830ee28a7395b4d321e4d30a9226122dda7371114c94eff09cc25261e54ec75e85ea4c45c672bd1a09e82a2e599bc933c8af24cb7126bd9b9cc126792be2e84a042f4b3538794b532ff1222448d53853ced430f284b1429a5e9dcf22baacc5c328a22ad34df3349b1d621f4426227522e8d0d362a6412691d6e5a1bda6911318495e0993bd0e5ab11391a711548889ccaf0e633a4d625d45894e3acb42f94ed3488af0d63d8de214eed34c9348b8888e293848579f517127094091729c2152709588a722e5399c53b4d224252d10ad3246af4c98c2349380837a1293388931273d235020de710e6579f48110a3988533a4c5794e8d588a722e2354f7522e48d351be672d26a3794ed3488848b1969cc91abc1dd02314e2d34cd541c4912c6fa0775168609f3118b4142667174082ba9c9916212f3bcc657092866394333c5c389321c5224c463ccd626f49859a9c254933794e62933417f9310a72666213ec33d10227d045867a26682632c2245a6b32832b918ad254498913a963331262bd627d27a254ea4f54d24d6309162991a62785767b23318b19596625f634cd8ea7889e5570f)
(br 91
(k 9 14 0x2462530949a3484a0c389021266d2475784aac91891d3d5684aec24cb38297e1028313a515020ca86a4c9d48afd162bc419394987f1069159c14548814c9664049913a9112659a0516bf2a68b87d54932264810a7a6a4516ab94841c14458da20c6f48aad7727054d06af4095350d3a4aca1c5c4090146d4ce64b49d2bca713a41503091fe2757e9913a2049d46c5d26122a74044e9522871729d2224ca9a0c4e526af4c93424d5233ca74888329c3b8935793439b1533555581ce2e84839a454f7509153856d53539ce5a1ce1283598ff2ac3794e48932a1a75770f116498fe8aa1e1fe1207d57d05150fb0f4e9094549c92a50537404fa27283a749f4589cd3d2f53d144a68229c57a764e206135712a5385ed04538fb394ec3d1249c3894d4a64e4e61f4f25ea689cd3d2f94a1ea70da224812ae1f0954897d0413e851be5ea714d4f86f4e8a09be525d894a7c6f53c9c3b89d2acfa2cd0553c3d22141a2a24ab28a1dc6f48a7437aec978a720e0a4092213137d14418ee91a0ca43f8491fe821c4949fe8329d232d1561b47f9b86d10220e6e7f94c241ce5e4b66e49d2d466a63b937126505128125e9d0889ac772693aab95c3d32d3)
(k 9 19 0x1331235593349abc91857c14bf498a0a0a810918293953e8293131504f257c8d57271629b9024e9fe3fc38a744eac5264e41dd267f9cc4c4f2aa8c527a561d4c52c4c72355c3c999221cd4e5f895578933fc389069d5e93d1d438a745067a3aa54a71315390f38b1556d31226785da124261e9521e176a769a45560f333157234644dd57090fa26eab848848ceb353c3d6233caf18aab1a634d6621e699f41774193a2d569124648e4e11a578632ccc73ca9e1e48c9b8651e43ea355663c3e12b13d8bb1165797640afc15f41318b13c8950c645a0d235daac9b85db1556d317e13f376984ce826998c999a63a96279286bb55c24162793987f873589e5266987934cff5d895abcb11a6c5053e32a0d8cce6993412b4c69ea096363338512361229da65798c268bf3a84d1dc63589e45390650d2abb55c3d331113213b052ac1bd56d325a20cb382837aada68b0715588086f38aada7330af828815f9052fd235d92d205111772355837aada69993c1cab9226395731e122049125a84ac61e2ecc72462049127cb159c9c26e8139976037d053140a74ff59854d3729ce69b22e84acd630f3c84e98f2744431e1231d4eb11625db3d2e04a9fc9159b3d7e33cbb031977232ceae1268b12691aed2327053ac52e4bc9f3fd1614e6f3fccf5dccc2444bc6f48cd48ba66a0a05119391107313f339ba0612c726a8c849a467f98c24cce399de820ee9348e62505390733792a4c9e422a79a095d079aed0e62416729d262a093b09409314d52d262282679cd943fd9f150a0abb2f50e629d488679cd231314dce691d0d622644ce048ca44256663e8c7538752c532790f30988c3d56ad)))
(br 135
(br 101
(k 9 16 0x13269a4c7faed011fe3f8ff808671e4d34250149aa491a664d9338c9234cd322769348c49ccd52a725a3387d29d1a2cc96b1cde10d999fcbb31cf2424a714e29a5eb1c79998c784a4e5e08d9f98c31a2a9993340d144d449b153d37c36462324da86598814364626cf621b23318398ce19e6e0df3363d0c2ecc7aca031928663b1526790af31946105a199d26414e619caf40822b4333a4e6e314b328c4f51549d0c5651149ccd8e8d8b86397a932560f293a1c5c59a569192b48cf2a712d2344198aa19e67a997fac48087d42462976990c65ea124c94142567234188ba4cb311716267498fe45d774302be2b17478bd265177fc8d1a1fe9915f988911449991a9d150ff91c05a6b70e28b86f45d2205ba6b31958b726e464c5a6910a4a6e471508d4d51934d23335396319ca326a8b94f2b13226d4e8b95d9ac8c8b823e5f6f24e13432865380ab4949d0e2f1513649932126a9214de1324d91a7328c912a65a26511262968b308d9e9ccc788d7c4465e4462f430c72ccde0df7588c64f24d41dce69b2224c931564e2a984857d032b4555f335881be6291a5a698d3998d318e6f45d2634cd691123359111ac57893699be6624caf8baa496a460f22ea6749d0e2e2bc9695e7d0918c9be66b109b91a6648c63a3269ccd22a78087d127170d346ccc9192328c3ca4e2e22a95abc379e66625699a46795383ca6c8f1433198e9384ac48b95b22e4e6469384849a467912b4d91eaf161388b299623091021dc6f49869204b39bd1ed399aa431897d0d3327a5613d49cad434cd233c92f45c519272b48c446568bcce120c7231032b063378ef5b0a9378ef3369a658aab)
(br 105
(k 8 12 0x404bb153112644e62a80838c258a2141e4de712ecad8e24cd02c52460859ea5a214a99c4df2399c060e12215f333ec04bb0a30fa8f0e30954b14a788826a7a1b54e4aaec408a29b94e29ca99bc779987f88d8899c48d2f31871135026f20e1362277adb1532ab1524893210491558505326b1414265e434abafcc656424a714e911539589529e46995d8a92041bcab40d04a78a8ad83ba25769d2ac2746bad89348d567d29e02b7)
(k 9 15 0xb72f4ad16e9116ea916e1412bc9ab79e8ea99122548912a622505175b95b150b7409524c840c24b09f41356e54a663e41e669d04ecf51527a8aa456ea71175793a5e8bd4888f28d520a93593a7d08549a23172a6a75bc044d91a5e952264a745d09318add74a742421c5f3e8634c94956cce5e0638fa645497a17aaf31ccc54d4931a3f09838790f21c57a1f46507d29e92a29e4c7270753197a424ca9b0718488f28cfa4caa49e9330bf17a29454ca1218d4e8d88ac428c79107444faaf08528eb709318ad09d56d040e6b72b53a18c8f2dd5e7d223174091742484a3c55612a354817ed6a309340a5caaaa44e446cc541ad8e64b953092d69d102525624bc81a084698c73989e532c509988584c1c8487b3cc442749b37ab562266b140442a121629b2a4cf1103ca6d3a18ca4a6d62ad558a0a2f1522eb11ff01058c34cea74249d12219d264e87319d4eab5b8244b12a5571109d3fd9e26d56ad1118ba12b71fe5594607b4eb3c45d0958aad5a5f0ad5588bc556e4cc5ba231767a542ae222ad6ea795acc14337ab42761307678a70a74251a37c8d6e2222b4de4454eab10728c4b49d37ab666cf14e223172a688a9e46b74892d2bc31d1e57c4447883428cf38857a344991e79889842b68615e8d0f650c4d2667108b01479e623170b7a1886c8e0e2349e9e4468e2ab31e2309588cf222932dcff22e678735b9fe8d126790638896e255460da7116e9549895a1aac215563c93a20d3925a3c895a7c1c2347947957119e82dd2a50caf272a0c249e9632d31aae3f2304ecd4c54991712bafa2eaba18cf48e0e2327904a9e62e49a3c3cbfc388c650d2a29ca9a0c958495eab88ccd32bb)))
(k 9 14 0x45e2a99a8c638a3156ad99acc133235b93346622bb0bb4063231d562ec59b1ca30b163d0c2a516830b72f4b146853a3577230a1c5e965452d28296d0d8eab8ab2c559326596e202b70cb94a66328885d98a4cb2c2ee671190827d7a2ac0e32145af552cb040c8cfab70cb599765582ac8ba5a056f411562ad47338ab4c2ad2a8288ba12ab1fe4d4ff55ccd76162ab4159622ea30c52c59622e4cd6d56af0b13144ba744e8aa9c5621c58aaf55ccc8b8bf15eab4caec2029f998af16262a648086f15a4c9469f4e9572f55f33558434ab31a6577270bd4e851a5297589964c493ca41e4e33313228d4b4cd9656c5489731ccce2c512e56d1f578a1ca51f5184fa8c9709fab97aaf99ac55617a99252b12563186358aad770991847909265760e26f10e3d976994ec8c659662653a5dbfc22e024850912d9189d4a4ff90a6576b7085264909c66629f210d645c9c2be467fcce020e265ccc22291c04cb2227f92f11753484de71998cb091d56667184aa4849119992f90a658a1fe88a468f12a4444ac8d1e995daada707)))))
(br 88
(br 136
(br 89
(k 8 13 0x93933196c784c2c1e50985bdc1e53393899a4f292ae12129868cf27267090a986c6e162353f0cf55d25ef2318e9f9294964e848a745c8ba7f492de362132314f1b7bc144cc244978698ea710625c4bcfd4eff8d84885264b294d97655c8c419359292f4cd4f0b106998ab1ed4f1b053aad2218432a9d1acb7bc641367d828ff2671b3dd1a1430b27eb70fe46d6f493490b2673f0ab31cbb85bdc999754fd4f1b8c91b1264fd1acb08d9f88d8dadd5223225c8da8463a36a785d75491361374937842e36bd539ec4cd0b92833d333dd568da6e92ad1562ad1a2ac97a56ff0cac749b2cf21469b4ac1cd1a3c9430b24655d5b858ad2144d9522161667a9aac32e16c7135468a9a47494d9525b93585c6e130f)
(br 125
(k 9 16 0x1761ed4624c99b3d2f3f1e44c99eaf03eb3e66f746c8d90f46e2e27e454cf8789b28e3717a4a128113625e9fa9cf61267911e24cab2f853d4d1542cf61329b679ce1e0e6a706f1ec8f488a1949246467b33ce69b0f61ec31a3d22122879ece6ab07b4891510fa99ece6937b84da3c7f91f070ff4c848cf2714797c27e834c87b9c49b47b3d761567b0493da6c54e1e931ee267192863de4654e66795587949a3c678f61e526995790f4fc21f2b848f29fcdd0d106a1c6c2ae121354ad57094682049b094d897d450f25e91bdd338ca3c8c90d8591a994baf49f96e5187111b3dcc6b522e6547823d361bc8f55bdc5b88f55abc9fa8e0e08f7b845d1e6557a4c12f57e668f57aac115a1a66ab24e1e23d5e24dee9fb2c455fe9fa8cbe12655a6428e979ff330df2355a3c0ab5190a2a8d8939fa8d2ea9099c3ca3558cb8585491acb22e8f0c52369254a8e2a2ec8f20c7fa8c2a5223dc4194654c550915e7fccd1aab8387320ca721e8d9ee41a448f1fe53a8cf62ac0e7431ee1f0b029aae66454e6525192a54621cb1a867b41bfd2ec7)
(k 9 16 0x1ec9f16ab721e14ea914e4cc15194ba2aff2122f4a918a54c855e13e1c57aaf998af2429f2a484a66bd938939e509143293273ca12bd08f28c992f92ea98789398a54847ad499bd93c2bcf64ed7b4798c18e32245366289954a7c5aa125048c98ab5424f7537b90543c1195ec3cf74d2123dcc515097053d25ee7b5ec8e36ab043c915591b4192346d427b1158787b25e3612f0f9983795f2d46f3ca130f2a69fbdc524f284a0f1791a3c3fe1e22e7f99f0f99841c3c978d92743447a370f0e621d3f47bde46995e89320eab20f170e220d1a8cbfd8ebb16a0ab1064bd1793a4cf2bd8788b84f509a190999af51555854c95ff0f093152ab5ec8cbe4547fa0a5a8ff2d58e20abd20ac79dbdc176930932ee2e2ee7691d14a1a46ab5e81e5273b079425274363c3cf62dcab18e51a1e31dee5252743e570526687855af49f93c8e0ecb2124dc9332c57aae6693929099c2682ab0732adef199a88d43c4bc6484a6693855a5e1f2b5483dd0f498a7559273dc7b8fa54d4f232d6521ccab1570f46e320bb9ba8415e491e6aeab0afa9ad4a9c3e127b0cf3987fa5d260e70f0f7534ad76992323dd560f7535a85597c559ee1ecb5e867a62792a2b5057d155294c8c5666253e3206355a5c2a5574f0a94b932af016cf25ad64a955a7e471b19e33e8219f375a9454cc99b3e32f78683cab445686a98631e6822148c8f2ad999bc234f64bc2438ad44ba9c1bd564cd094b83c8e242a5d42bb053aac53ad5222aca746b2c4b90f3da4d8f0b)))
(br 133
(br 132
(k 8 12 0x4ce6a9f40c10653cd61eb313e274ab5485d1f4a1143292757a2ac87a524e92355aa449af65e16a9f156a90b543d76bd8da644d83d99f0f558cf206061fc3f93339a84972469a93599aad3e25c7f24b0f0972ae6a92ccd66135a1a5c9a82fa7d024d52eab156509354bacd8ead11a4196a1270f2d503408b54f8935483f87387a3487a0d66b71364e84d9270f40d021024e96c4d64614f91cd666af26a409fd3e45481c8d2909f247574192355cd4878b722e9b5a91755d355213e43d267909d4f84fc8cfe2761e831234dad42f93e26c9387aad7a0fe83266ab06755899aac834ec3d6614d54a6a6f1669d0de55a7c3788297aa69e61e25eb355a4d8ecb)
(br 148
(k 9 13 0x45c7b8bd3de472510643493af646b521a15286aae0e12555cd455a56a9097246a149af50d7b84cc4da455735156a926a7fa46bd8d8aba6cbb13e7f9eccf0a73790691c6e069921a1fc999cc495ee99a4c45e367b93599aad3e2469f33c0ff254fa860611b55c5d330918d8a181882cad357ba6725598971424952eb30de7fa1a4ce6a4953340aad8ead0b38da1a27c3f922b32a6062a4b31665488124aa991c0d1a4348dacc5384f9648192c0e0a434bb0399224ca7d37035aadc9a8f74ce1a1224ec944f8df331fe99818894547faf42a55e7fc0c4988953b1c7ba069997628699c0cfe57d8eb30634ad5e46d7a598af14592a82ff81c8d1a0994ecd50d46c59bdc4f95e494ff0311a4952624cdec7828166ff9aa2f1b26624cff5e95228aa0bfd66f709927e6a869274ce2eaf1662cd274568246d159291b8b90d5653599b1d5631cbd2a44083eb1d0337a465b9037fa44869235e86f54a6c5497a9795e2a69a89262868ab2dd525ea656acb)
(k 9 14 0xcb43cacc6c54976499662d60e41482c9c20aa69e52644c3d96c720a224a90f2b31263d8c7448ab2b27927566cb878a916a20453ace1f598dc5c48d0f2d6b2548a911254c3cb55b9254b48d91b5ac8c54879408a6a258e4ec3d970321a07d91c353e2666326b312ed8e18f5d4d50d5984e9febd26a48d525149d3fd7af70f21ec9d3fe4667c0c5497a868971febd87cbc246ab5497a2d4910a926d3f23868792ee071b4c833e4abb43439892bdd334990d24af74cd569f266244a6d753592acc4b879246628a91b4554d5d85d8f32559b1d5a0912d6369f126a92d64349d5dc0c0e629d06918d88da9e1eb35b91b40c46d7a18c79819cc5395e4f881a9c9f2bcde49b1c2ae1e1ce06112af24d0343d8e7b266979355489d0e2ab13abd878a925f0d2f6361523d9cc1e5329d8182bc9f81d1c46cd45353548854d3535448a7469bc87a4d8f3117a4f8214911e53e535526513e9d26aa0bfe072317a24d8e29cb5276fb0f257cce1a266751437fa9e8721b4126e51d8e2dc9b9bd534d0ff41af6071508d87897b1cf722f0f558ab10a31d1a6f208468df0308d3087953893234df0faf9254189d156f715a790ab4e88b90e792aeba54d6455a2f3599acd9719)))
(br 127
(br 140
(k 8 13 0x1153dc24aa38a9ee2b52f29c2adef2595acc4564628d8e25c8ac8ca359aec92a1e18f258abec20cb55b91533d4620cad598b73dc0834fcfe522edee7b0a33d9771508f5db3c1fcbb509493c8835b82b9fca8854c8e528d2765da0d46b392c0c43c833ee5e2d499a189f14e29d1a5a9f63ed06c73d8ab97a1ad5303918bb06fa1c3c9fa2e45e8e45c95a872594c0c2ae56a1842a4b2b53bdd6629c51ad45994663c946390f92a7f4316a4f9665dc8c4fd525e851ced8efb14e2f56a5642a66f292f64b038ab2c638b50e6fb20d962f57641431e0b0113e639532951894a4aa31494192951b1c4fd0665af45393b4a56a1bc94a768392c0e2a202a3097558714957629d964caf45599627f1524a4c94f2951aa64611f15d6e8308d5b9462937542a9c5196e4693b0b728d1a2a4a32dd072930c95671b)
(k 9 16 0x12f1b32c5d99631df7071064b8bd20ec77da24519765592e2ed7a990c72cd7631df6246bb149408bb63bee0e3ec838a35a90731df751659fc4c98e7da0e1124ca8c56d32ab8d93f20a27643b1df65aa244fa6596c50b36597649606133058d851a05f627c205468913e995aadc132971234fe36b5518972dd6613351851cce0f2313248d1f1b5584fd2e9913355a3cb71159282ae672d10e55d460e4cd3548e362d492a4e7ea37d89916691aac83a2a20cb0a4a939fbec5b9564fca34491547932b565aa42a5462a5ee125519ef2359863891a357b15247072dd762b43d96a03da05468d2a44096ab7918a30a3598f67f0b2b782c960620cc711e4c97a63aac63a8c919052872351acc22f2307d20e4699558525438acb4308fa5a932234b592846d254f53a872351aa48a8a95aa0a2a64612131d172fc1c8bc544853e1172fa65532355b1454917494a7598b382881246a92ed6ab78d8a917a4956628e2f1b14956e2ea083facca992c0c46d660b741c6e0e46d0391c1483a2a638b314ec718ec506791aa6362cdeeab1023dc7f5e98e46c63a7e83236a3237235485498b151ec8981ad5972918a4f97a28d52152a308387add662dd762f4c722e8d22e63b1448d1ea92ec3153e115a4a52c56388d09723646a72469f9172973f94ad552a324a214a38b95214e43e2e8d5bace364545aa0b210a35492f585664b454c96870f22a5b98a4a52d43d5216f0559c6c518c546d3e2eca32dc879fd6621e3fd0d7a1471b2c245e4b0f54c8d9701))
(br 130
(k 9 17 0x33cc77bc94b716e94c1c49612253257b92583acc27d462655e14f4fca64e42484af61e424c546484cd48c92983af5ee12740509465ee8f2528b929929214cc1d762ed272022ae130f25227f2924aa4c255af759c8c0bda7a4b239485bad4055a653ea32be9e8bc8e4231c4497a11aab2756663c061e0b5a99dd0720ebd14d49b1c5388d5592f43d26b37bb2c46509a685eaeca3448a1aaca34b9014a5091322528cbdd5665af48ca7e4645d4916e91825d3f79a3a642d517a4c045a99631441add4648ccb08d26d6a4d64aab5e89aaad8f298385bd250116e5389ab1ca32de4b2926a27e4719425671b1077ba362dc97a4e424250232c2468f92996f714791c6c1ee67d5c67a46b59281cd1b91ad53265c2467c857a31432d1ba3c650963bec2ae9f8c8999481e4911cd329f8d84965284a6d6e233474a5961775b51c15ecb46e8e9912623d3f27d6e27c4fcafa6adc27e46244b59fc6c3f95118e794793a0fe639e53e48c63d355ecba3849a7c4953f237bc644fa4692923658cb1962de8e8114da39eead9969f9b98e544a4a9a9fd1e37092122129f65a4a09f41c6d2521292ade7e08f1febe52d5e54d494f87d24c16536bd07f4d96e8115e7f2591ca4f627c418819b86f2d44ca0e524269ab70a34f93f5b8f7918b529e5227c5793f239084093e9b242bb24647d6e4fa8e131b0de409474a64623c8115a4cca56e51c3f947291e53ecb4486f27c4f9232472992a8c26c7f27c6fa491727c93253231be4aad2460ff474fb2c47e328486f424a723f2594add662cc23cdebb3eca4a322d652a6adc17753848b728c7ba3e322ec8f07d9a8a5c7d02a3122245664085acfcb2b794c959f03)
(k 9 14 0x91aecb30a12d48d3d84ea842be46b54d8b54648cc3c8ca53235d967030bb2be42fb21e4245aca6467d90f3ec4d8f64252937c8d76559671b1293da5e8d9230e6a1246b54bc5ac6d36237217d87b21e09b84a526f91c6d76992065987f12980a3484a9a29a929ec9994ad4b310d84a428d8a1234f6bb15eab9181c55e9b2edf70720648c6f8c95614d2051548caf9327b47810d528f29c9b37c0d6a40c81a3663977217d8730e6a72469b2cc4253648d4e5d9ec98a2a0e731998792a5099188d59aac0f3338c8811527984a4e1ecb0ad7b8ad494b78792541c83c5d7615a92c24f7252146634ae1307090abe0f17062c26ae26b571332157880c2442932af9390705b84cd5ee9f1014251e21a992422350d84a3e0ebb12584909569014256e465097b855c044ce4e7bca49590d27576142a32b53619d570983ace4616eaf4242bd031721213709243174bd32136af2ee0ebd7d82de33451258c9422056aa31259686f8ca1ebb15347bec1f65dc242ccbb4e8bd47c664a2ecfb0817da1b094060f2315a2356e13535c9429ca5c5d255b8929ac4260e16c849ae4a8191a349192540a844c841adcaf96f2540ad54605d4188496a4d5274ca0e47072dc2d4f78c81ad1aa32f647255dca606cf)))))
(br 103
(br 128
(k 7 11 0x24e2061e20e8d5dc5c1ee83a851e424af2456ebd084a6d293fc7baae0e10993ca4ff5184a5360cf0f55a456eb3084c3d6e112b716a817e8938892061eb72524a57a43cab40bf62f0b0b73f5021425a97e91a3d7a3f42d56e29cb57eaf45b859518fd2dd7a9117e296fd28d6a811765188b12346aec7b83a865303)
(k 9 15 0x25244aecb39ac0c5993581a8cad1233ee422b44ae4ab37b84fd517f93a4a546544bf0f746aed1f2581c144f82b5fe0dabb176ad94c96069907fc550f24641526f77d84ea4cb32ec949128b81881ca532bd22e0539ee1eff0f794957235987fa1e7b10f95883a2e421c487a4e958b9a4bd5d8bb1270f3dc5797687c5c458af4087f22c45aecd321115389368caf5f626c7b95eab2ec3daf4879297bacc9b93793a1f2b8588bc3cf727c9f839c3d418b90d4fd171ee8bd06461570f9591905abf6667bd05165eaec5f845aed42284bf0fd458a0ccd5e7baad3e43e5622d3328a94c8c116bb4192950666fd01c4a6ab998bb2d506f786c2c4788f4595e50c5796a7f1429b0a12d5022d516c59f839c5caf26aa1cfcbd2824ba2d762168b121b1c5c49921a1abc4dd162d4e62bd2641cfc2d4ab4597a0f2972ec2ac9397abc978512feae5792f5aa2e1b337e8930f25a9cc418af2ed262ec792d4e695106499fe4bd0b39af61e4fc1e4b50a31999c35eefb4cc442d502459332bc90a23274f97a0b7a0a2e812f61e434bd7b92b48c445079985bd0483a3646bd5d90d1365b9fabd1565a82de7b375ec45f648d1108d2fd36419764c4a0c45573512f2dd564087eaace71713a26d02918a7399112465b9035341af61614f291c442d6a810fb20cbb918bf16a5b9768394c1c4e85f9769d858bf102b594c96062f441d7a102ad44483a1f2529d672b13e23d7a27426a9b40ab44a51a40a8d672322211f2541c4dc457afb0ab2ee6a8b9232057a1569f07f14b94c9502b3568ab157350f6bd2ce230b0812766a2a28f1024788151a760a42c85cd44d67f050bb9aa1723949234d451976929072983c0d4309))
(br 94
(br 136
(br 76
(k 9 14 0x48ea6949fed33ec48c97cce1e2bc9704d9ec8d8d8cb1ce1f3d7da9c26c7b978630f73f91811ea797cfc23e7ea9c8d2624c3d92ea71feb56589488f919ec3594226a5c8392f3d8438f73f91a6ca99fe5ab2c26cc29f69bdc4cc24d2ef786869a5dfe2133349d1b2370f11ba9b4d0721aa2c8cc22673726ed307334c799b88109340c8ea67fc3c91bdc136a791c6e7a127273dc4ad2f33237191ee65850c9cf749c8ca987fa3227ebecb3b9534189f2fc9350b4e530b21e9189fc8d1b698698d383adc318730e68dcf5299fa57230e627a949ce471726669a0e4bbfd1a11e86cf6822dc23d1b8788d9845bcf5f643c46bec2867ad37f9b44f61e7b23e8785b945210d34789b0a34334e370f0e6479a6f79e92734e5323a98fb34d0f3fc46d0f39a1a83a46610ff87a1243d238dcf4285339892b4b91b8c85a943534ae46256a169ca616bb)
(k 9 14 0x919fe85aec948f28cb2cd312634cf64661646cbb5ba6c49a2e85822f1b5f90f4bda69b3d99646d0f34d6eb3166658ff69a7c46cf734cd6499532357622cb511693123a9aec599c8d322e458f73ea35051337ba36699535dad6523c834e1e7ba374d1eea9a2eb31537bc8e32ab059a9cbb8d8f73fda613f97bdd157d88abec59a9c53ce4539a7290972cc9bb4e5230c2616454859a7394642ad77073888aa46a7123455ee4554efb0fb49b4c455568b89fa2e931be460fb499b41152637c8ea620c710f79b9a61bd17918f78c8a79c9b51abb4782fe52d312394a36b31ee2524a5ee87ace162d509080d4e470f41c3ca1294c2da67f07926e94c24a9bdc3ca130f858848f2f77d8a99e50926ea9c3c84c2c8a93f7bbeda693039956f79190f21eb38d89abdd1b126791567ba3687c261621e7b9e47ea17097da9c25309919a608f9fc8dee0e67f858f734c80c6c594649e9178a9e430c261ebb3da847b86b11a930849268fa9bde4624d1525c53c3c838b51d55643d26710ea4592714e84c3d26b785812698a473d4551e22d6ea7047a6d0e2355645491a2a8f49bdc1d6628a907454e21270f5bc2df61570b1fe7b90922afb49a3c7da122d602424fb49adda62468783c91b0f3ed27151a62668ba7e8d87c0425c3ca4c8d8788789399cbc8d7da9c9d9567f87da4d07a98ab21e6986d7da2a9397bdc1d55629d1a1fc2acdb0f4d8f7232c721219c739a8aea9a6d63c3c17e667d90f84b4d26464c7109419333eb4d3e1d47da124194e4650f638c732a4c849a69f4bc2d96a9))
(br 128
(br 133
(k 8 12 0x18e811422eab545d032916a63a2454855d4e727112398a5241454d4e731b0b35a97e699094a459a9d422128d916a134d124e434d127ba39291170f75384a843392ea92068b90f638d394a252622c4d90959c3c49a2e45a12ab212d31564e4a087fa5ca566b540bf44f92e8795345d5654d6a69881c8cb5206d394891c0c87c5e3221f0921e29c9f8d9394ea3497236639feb51094fb4d1212624d124bc3c3f84ea7e072303ec95094fb4d52cb1196985aca64e4a5198d88c9ec92ace1e49d1b43e2e2745720c41ca60640c84b4c69c1d5240c7f3f48baa70f1098790f81a0c87891c6d0fa991f43caf81ad44591f5a8b58185493f5384b4d12b7)
(k 9 15 0x22507054aad6e0a184aee0f230898796a23d424a43f61294a8406b33c8e0ea9558fd2dd671b09b5a91a24c98aec4a49d3d8da9b5089b24d522b291a841b536bf091a6d1226d52b58d89b08fb4a3411e9b94ad41c53654c7122d52bf8395911259c64aca820ae46a251e224f6b52fc0f7378c8b326689a089f9ec3dd3652a17e884a374d2a49112215e897ec6429a7ea25370f07b449760af46cf6894dad446e522a70754afd6f031521233f9493a1524ec0d1b91854c6e1e2522471b3890f1bdfa892364cdfaa720640e522356ea95a90f21ea955b2c5b8af3dc92a744e9eeab252bb8392343cb709caaea624e90c8e5254cb744c1da634c448a12457669c8c24a9b948bb247279c847ca4891539ca52ab69c1c2724fe53075d88d21eb334d12b78d84fc9cf743c47a1e9793e43d2f14f232dc9f9cc6d97050892a6365d8a913950aec9caada61531b11b8c9072368946aec4f9422ac6b549332a72183837ccc8c94254c94b58db4d1e2ac44aec9188d488ab20c8788346a2576105465169159c6c2ee4648e4241cb38d8a9c1d5227c8b236b544b4d6e2372343c92a4246d2194b4d190714e60a236a745c53c3d1a4bc2cd538da47395a89f69a2490a520da535131b8c88925e7320c93878a714e49c3e4648d212428b112b50fa3688d2c8df2569aa596ff))
(br 132
(k 9 13 0x3ed03094c8d771b091c863646c92a37038f88d9969f0d3929972306d98a46b794869cbc50c8dee990ab5b9fa3f59629c2ed2b073f54226c53d350746c43cf25ab2c7e88d43c5bad66246cb59090750aed33170ab20431e1e9398841a4634c8344a042fcfe878895a89311aa9a0dfb315b82750613a9f1d52e18e209e52631d3921efd44cc4919123f4b54ba05961a6890b344a0434e5230841cdc4bd069bb4d133514e08ba0cdd124c498d04c22568baa73734e52931568d84f9a73746d1246cc21671724c49a7cbf26ad3949ed4225d231265ba2491ca432eb62ec830fe87b2e469d1065f96a16e979968969841ade364f48d9846996b290a2308da89398cb123b2ccc25c539e59629c835dc3d3b31036a5e939e91213e5f9a73548c36a66978bf256a9b4dfa93948a705787aee36a10bf0c69712a4bd12d310f98a46b7a083fa1f318289510665a256a0bf25ed394a4c8950a05330b)
(k 8 14 0x216834dc819f68b846aecab3ecb37fa16a7024e7e91ca60648dee4a62e0a78dca44ba4659bdc8dc55fe85c943ddfe3fc29e6291c6e1612385bdd031760db8153c6e529917607ba3c0cfb5388945481ca526207151a68909969a069308d81a9ca9aedfefd045adc4a512fd8189d4a59648c92a0e29ca12fdfa1157ea0e5727d363f5270322afb063a36a73786f0dea75a89d55b2e4248c3f45bc5517033ec454558d6f79288dc7d155b8f74cb4c11653a25ee4bc97d841fd6a20d167da462acb1162848c97e23cb78aa2dfa8d9562a691c6c29c998da0f33455f60fb4e9268f20e1a52e49a643ed258a8898fadda654c44ad46996b291f64be3222d6a24da71565c85fe4c5234548ac9491c6c46e4640c718a8834e44594e7dae2712369998adc91a2a40d1525ea23ec991137f45d222e3392e27125243d3a9998b2e16a9))))
(br 91
(k 9 15 0x879239fa168b8918b569c8453a428bc6c8d869a06070b94846e7f0f14953b4c87a461670f8dc5e221478dc1c69a7c8da331721e858a722d4914e92c85a64951724294a92a78dace0a21e8da34d30818788112a34cb540ca6070b0d37f8d34f92714f0f14f1b21642d0fa091b53b4d6649d0f13f1b8bc151301089121506528fc8c62a3e32c65a04539b6533181a0e2828296a810699fcb543e821a6819594120aa096a8181c8c69869d4cab4a65624c8da1e738b94317e4197c4197e69a565111a5f9a66d0de398952051236ad60731858af17651c9c4fc251b11b5dbec69851c6cfb34d4e2a687ad487a36fb34c87a2e8d5d8b5464fb43cd3859b48590f47d29087d05562568bd956a45d1abb23643e570b4a92746c39b4d3f2312743d8a12bb2a16b521e84a347d9a68b5dc1e22992428085a91acb28c5393229c53a8c53acc53c8d1a11ab35f853a8d6a1d44ca75571b17e2056a11b53a451b030ad4951648532133215ab4e5240c8bcf4754641a6b3157aa91b2340846d325124a4c8b32adfa8d98881a1e8dcc419669c0d0f21f1b98a6633351661015facd16464bf2ac59c5e362464ad1749a344c90280aad5e26459a62264abc24598ff47d272591a342127f65ad43a9024c88b9fd66bf818a74940db0398a645ac2492889204754de9b0169ca61643c4fd0987880c3d572311759891ad48d08ba361eb353c6c8ca461668d0932896a4fd1b1509fa35670187b2c45447e4a84c3d261652367e2367a8a9b4b353b4c2363669a463fc8f43d1b34c8ba362afb22a126fb7e91524d2393883465232ce3620c930e6235262129355cac0e68d84ace1e2a70f1263a9324d2132969c2e22a9)
(k 9 13 0x9d3dcc518a3f4ad3aca48d0c54b827e372991894a744b6661ce36519a6c52ee0e99065a4541468a945c29e373550818aa94a6362a5ef234cc640d70f65a2e1531b11b65acc5a4914688d54c5c46d0769c865301119639a61198db1d2e11b1731e2a838f723642cfd3cc3c8dc64d3598b304d6331b59a9c3dcd34f92941d8ec520e1ec839a6699093520e5462e8d4a8692350763aed4216a599a48d166f7083c2ce2519967524c34e6627d07102973e8977d8999a68f13e695ab155225645a42bb05d9532b85c3d1b3dcd305aaa48d8a0c85a69f62a5d074cc4432dee276d342e1e2d434a9e36166629a6ff0c58d84d98ab59188b69c1e4246441ea69b0b3aea0f0b63859c3c23459a6cc5a4c6e2e84885cc52b087c2e631748441d761f68dc35ee46cf70e64ba048d91b8b869c1e428b1234b8d35a9469f62c453210162c1c539074e91b808809ed2341d764252143c8ca12a362c5c2bc29d178da126d2372162a7c3ed462f8518c5a9a170183b1c94a023dd0940492ab5074e846c647b919236371153acd4305))))))
(br 94
(br 84
(br 124
(br 105
(br 101
(k 8 11 0x41c9da470f3fc9184d91e997fb149189da0c4ca3c8b7faec81a160c746c55fe1570740c5591f2318ea58a79f74b9b81bd1e9991bfe4212645b1462a2aff212038d2e429362bec24cc730889196130b979ac0da938a90b43c979c6a242c42d2691c2422c99629764e5270f98828a8997c2487aec23e5e7da1e7fc56222ac9cbfc558997fb140de8f22dfebb129978949be0e48e1e18a94a652508f4fc67b08de4bd0726696fb7fa4e4279)
(k 9 14 0xff30cab06f93a1e9308b559272f1334061e8718a80a16bf1236198e53cc35593f7fa8e155a9b14c706f24ea697a469d04d93d3a21d8a92bfe6629e5b54f30b0c499fefb94843ea6a3a4c1ad572316999bfe032113a3fd7662a1611294c84949c6da21cbf054e674b7f87d91c86021febb42c2ec9ec2d0611245bfc35c2e6e80ccc4f4bb8793d28aa897e2267b3785c249b863a128785838c552611238a1d76fb889033fd0b07dc64da3ec8d1f6713593d213291f69cc54f29311648cde24d238389f0e26f22a90a4df6038a033b909bdfe17e711274b31e169d06f3c837bfe4242448e066f43aee4a8f12383a168191910ebb48891c1d0b28b0325e5d98b0910b97c3e624f447aec4390b424ad94585c3d7ec588887a1c87afe0224c24e5e26ec588bec80c3c2ab290de5787947d1d262758624c126714e865809ac9b11ebb91c1c26cfb83830a0c83907999c53a08f24e964593707808a59367dcbc7d9370762883a6c438ce83a0c91a224cd3b92a3d76ff90a647d8fb4487da2491a3d763ec50a747fa0687a127da4c184da81a124261f0b27e40c1c68efb479fe3eca9a56919bd0987aed0e0a2c96970b14597bec49616445f715028a228f7d88d85c249494f808991334b7f92f22b377dc84d642c21c9985838a3c877d90120e710e30b45a757eb7))
(br 129
(k 9 15 0x14512141a7458bfc4067a515632314e5d9624853afb0a2ac4ca22dfe22c438fe45b0d3abf131498932ed0e588d6126859ff154847fa5e320d73b0d717162ff42d7e2528ac5df62fcb11450b1a2d3e173117e9ea6248a020e3150792691a32d15626b91a3c6189b30c9343822e868cd1c931872308924cbb50a4aff908c35fab422e2e618930e280b0e1e2525dc844ea1c4798e4ea7c27e52c313e20c54e42714e92147a4df627c4dafc405360f2af498b1212875da3c5d93e2c47949901494de2db210f25f8c358d14e21263ed065dd844990621d77454ca7647071768c88ca1ebb4689d425421768f43df602172598a026524a4a5f6714ea2d7eb72a2848659e91a20d614963222e6f30c4798e9f7d887a335124612ec3a5cc44793e12e736185d93e8f9189cc3dff213c8a7125a2a3c929454c86f24a4cbfd1b19186918997fc3c31ca7378550c723478a3a3c5468ec74fbed62cb)
(k 9 15 0xb13fc619621ac9291aad14eb711acb7fc8c106939f8a722c4fec271998ab3fd4327ea3a4c9e963239288f43492bfd5a2868724653c9d23e87215b93f246a3a2e9fa3c48e7a4867eff65bec568fb5b8ff658ab16e5688f888f450d6e11f5188c64418835b911247014795a8d4392330c22aa8a429e9be228f083a59233fe424f6229921a26661ce5fead123379238689348dfecb3c84c9f61c46541a028f1234c87161c1c7f8aa0e29323c993cb2d630f08d1e48693a4788fa294223d56bb91847c44b7284bf1113c9625f9362dd560f3252c577238585b8bf88c2c9188d27a79889114c90d5696ebb10b48cf2cb8781e527251271107949a64ad2dc568b711f47242a2c8e0e1122472143cf28f888652b4b714748cf224d2332a3e4a1267919596bb7dc240791bc37a1e228f2b61e2b58617e5d90f49a3c5d986ad8589f45d0b2ec29cb1998998ca4cce2b141899a1d771110609fbfe5299c84e3070a1438a19ff2113392a1d760de88a1d86ad7d83cc2485a431926620d334fd6242e1206f2de99c4512ab2764ee669f106ff90bec45e869d846aac8f055cce22831438b911998aa84a4d6229cbb28697c2c5291737844aae23330a2aa331484e29c93d42c97cce22933cc3d96c7)))
(br 136
(br 123
(br 101
(k 8 13 0x7f889a998c225164bb0c49aa654c8f9989761aac187339f852c2cc35a899986a5559332672f2ad0b27ec34bc6411f433188b11a737f92f12e25ce7335592f052b1e5f3327e4598f3b115b39fe558a54558f0b4993f25c44a2a9da668b25e26a8ba1bfc0fa4f1128b4bc6c1f4894baad870f11547847d4c4b8de47ccd5621f0b2ba90a9490a670721e47c5447947588a1aaa654365f3f26683822cca5f2664bcda8f9fd4d26112a713f39a4c1f49e4ed2f3b93743427a04739fa5d86fb02fcfd1521f1d9d82fcfea631c8698e122639bc9997ea70711e22ca9becbf3f28663c565e23aa9a5f335589315d2d4ae8b2ba4565e4552546cedfe0ce3b93b21b3354cbe9325c8a85aa124ceba8926f15bfa3e16d3)
(br 105
(k 8 14 0x40b0c5f8de1bc8161a2c4093f4ce1a871169faa63ed338698e93087b0e72525399790f99aac2669b0ae8b7f89b10f8aa2cde115308da812663794343e2a2060e8b6191f4bd3f12f458c33ee7e424fba99cc4cc6d2fa0499c3422d2e9f8c34962aff4990d15c919367d89fab68aa2c9b0e6fb30c844d8fb399b4c74fab43ed864592624c9f13e6d17ea515a49865628d6979b89727c4fd864fa6c4594a4bafe5226c4991624d2f286c34da941351656e164bd0b35a5dfe991f6576768593b2ad0b4b838a6e929947dabb192d54a1f72f42e0e314bb25c6b15380d76465a53f43c46b1c35ad62a3fc9313e8b2ec4f8369129f24d3651ca9d355733036b1489127614f9252d509559535dc8c18d3e0bf3f45526fb0b53ec38a4b471135d5288954e464bc2d66f498ac2efe8f)
(k 9 15 0x1338c86387a5c9b8638790f57487d2666b513e318a541e66bf058d1b5aa3cc62d53f2304ca5e324a4849428f143539188ad9c8b116ff31c528a791d4e1e930224e35d458a55a94d0534ba9a536028f2b61f4b5529c6665253716a8491999a6e12e83cce4a8f0fa4550745883ccd6a71858b51624f84318cfa07158d2418d637f5aa1224cb192a3e46ab04ca961e43dfe5585a94a8acdc46c92b1e8614ca5a9c3e1643c469ccab0b53b9092d50fa988d0be368d6b524e7e8f91aec1534788f54d7e638588393265216a9a2a7314aa18a5a994e2baa1aa6fd44a3d3e12e5aac44791b16b0d0715a9428f99cbc18e50a3e6618f0f2fc929073884bac489a4a3cc70b26e09e89388894783898d8e04f449c4c714a4be0e44a3e6628428c54e69f17e478448e250a3d0e23c9b96250d4997c84de23c47922734fc8d3618c57a7e54c17d6246cfc6f47c8d764cd530b122426a4b0799921277491632591a3c998a9a5e89ada2a0b6d4e42226bb338388ad2499a775d4864671558a7266b4a2a4bc9f9f88143437a1e57aae0e710de4fd4e992469faa64089741e1aad10748cee48d3e2661434f4ca5f286432341ea62c48d0da9f28e5565efd1761b54f539fa3d26fb23699a322668dc048da9e1e4d53b18a52cbc09740b152997cfdf607f4d926a509ca42ab919217d84db1c45aae1f07388970a54dad45f92f190ff8597645853a5e360fea50feb54dc3cb48771f64225c9325e7752840c860e48490a6a94bf67efb1f64fc314e69f9b93f27cbf949211370f0ca3b936bf27e37234c84fd1550cdc46d43231324690e5d9264d9071ff1545c3c1bc4fd4e4f4091511b3f3984dd4246c550763bec46d0745afd5ac3)))
(br 105
(k 9 16 0x43c929868d93799bfcfb13e61c7c919fe09923d3eff9988b264459c5862a73312f54e669f30df6c508f5b95620c5ba0e8b23c577f8fb1f699bfe3a20c8b26586bb0c384a669188da2ab730df62668d0ca2251b1b7f85bbfc8f0caaa9324256eaf8595b21299a4c32e12c50b531e57153fc62bec4b8be52a2a132970be63a4c49adcc24551b08d84a443288946909b388955517450cb4796eb51094991e92b1e622644c98c84cacc757c2e5e4bc2131f4cd2662d4c97c8c8f893204c730b0c4566e3165e61bec097226b68acdd2f4fdf62251d1f72f1f6c330bfe426b11e1870f5584f916ad32c5593e8f7f855b0c9793e22d86ad8f832d564fa3c13ead13ecb095c25564fa3d132f859152667d9872113b7fa1e990ab83a1e8588913f157da3c849fe7d89f4be2a1130f0c24ccbe16cb498ff43c8788b7fb2c838ab24e167f8932ac6f87a3c23d26559fe11f0f11252bfea60ceff61c8576790b597915314bb908bb2024be66ab8790b4049f83ecf61e11a5acf452a3b217faec8cb1532424849f6424fb468a149c5487c041127323aab8791d23690d4dfebb109978891122d54b3d87c2d6e18a80c6c236663796b1522a62a0242490c757707266499336282d4bf1d246448bf535dc3c4552622b1d54d76fb22a18eb53eca8aae4c69309449096282258eb50b563c545fe2a98c243c8da4494b0f9ec2d1e8709f25c8b5688abec8aa2d6e2bab72467f85ac9c83cce166b8091b43c4d907439fe0fa8f11e63a1e1623c4c87d1c51f0b4fccc4fa170911621683a2d5a51509484419170f4cb0c0c34bd249f4c843c1d1538bed8abf)
(br 135
(k 9 16 0xa72ac3f94e62b2c1bd099193f05b9575b4494b1b48ea6bb09922d76c30635392623c9355815d1e5592631d4f2f6591f1fc9322a63a9d861268f0a525caea258ecb0b21262acc344d26122acc32aa9363cbe163fcc72ac574c785b2c5590b20c9354cae8f1fe91891a3ea62b49961c8576790adcbe0262a46266c524ca77d82d5371b13611f5f5752356d570912e52a2c55926c713624d8f3d8583e9127911ba9a16b523455884a256a2251ab711a3ca3c45e862b48f99a464dd3346d238e92316e479514fc99c6ce2890838da96a7590a8a3cf248c5aa24a58d8919e4529131b8ec8576404c50ab1e4da839c49e91b8098a991762f68963ab5868712362843957337d86296a91a6c9188f62aae1646c3987f328e2c561afc5580ca834bb0c20cbebb4c89310649bec3284ae66975aaac1265b2126f448791562ae46b52faed1e0418e7335597623c99a0d8e5f1864251b3182ba0c632367fb0cce3fd0b30cab398ff46d761cc832ac9363a2596b1)
(k 9 13 0x65819562af55858a3c58aad7723058a3e6632d8e242bb25f192fdfaff12b48cc78a82ad1e659e42dd5e225315a9ae1209596eab57c8cfd050a4e1261a32c797865ad4ab25c918229c56b1519625d6a1134d1575d1962ceb547d2647095889718655c8c418838d8a9a6e6661bf492a121c66655b1d7f0b13f469863fc7fadc8584febf3346a3e7a15f373fcc3908cb106379262251a2d4e28f588bb041bfc448f29f65cf4bf0ff27d964bac44ccc34691e10b5da3d0e11acb16a715897f150879fa0e2acff8e88f0ab4491ecb58832d8b6318b5329c5691e0aa831e597334f8ad61c858e1166596ea71121568f4bac42b53e0cab15586508f32ac454d1e794996eaf29e57a7e4c99655854e7a8d42c838792f837b2c5a97d12b147aec8598629d0b478418f29f65b1e1231c30c9f94c6c316a614f2961cfc9f87323d3f3304bb0e7e0a724e7e9f0a79fb0e521539fa7e6616f374ec458ab5798e9f27ec38ac844b95e25caf15e839f861cfca4ab73353899abe164248b14999abc2acc3adc6c073a4aaa83194d6292adaaa9743cfd8b2f04f9871b4bc61cfc459573362afdfafb))))
(br 133
(br 128
(k 8 13 0x4799703234ab0cb2de1223ccb81ad4579962d56e4244cd3284994919025bad51ed312329b192d61213330e92b57ecbc5a8b548c5aa64b784844a4652c6c8c91a5aa6452ade1e234b51425aa3cb781836a463fd2316a53612898da3c87adc7fc1da612e19c8f5584ba0446ce2a55ad2c9a935849312963646e5f0f7ea1c32d6a819252642375d44b2e1e48d0f0ab4bc940cb2324d2e9908987a46cb84ac42d54a55906919092d48b818972d5a609f99b1d0912e14cb55294f919170305a9b4d6d39291b18691c249186d276725a89718723296370311e4b8439ac99a5e36d34c821d6a93a72d38382d45ac9e0ed35b8970979a854e4a8b932650e2b552a6c41e6a5b829c5d4aab15612e83cd4a54e8194fea58db0dfabf)
(br 132
(k 9 17 0x204b11a6879facb1f65092f69ab434c206370f17c43d62508be7ecdca74784be6ea11eed3568930d343c5ac65ee8123224d3545e1eb16588ca1e69cbc81a1e4652969a1d6f4d0c340cd3409262853734c93bee6a24c814c8509ccd324d5a24c816588c94226563350d32ad1e4c8f765a044c95a4dd0f4659693a6a5c49a6a54c934d50e30c5589d29d86811f687a4e5e5f93720ca74e4559a6811f68790f4986d6987916a87a589d5f8790e68d194b558c949a90243d2615344a05352a693a59355fbf51e3ec14e7949c3cd32fc9285fbf66a4086546526970f23f5f68c84e90332902c35f97d32234a102fb0d027913631d864988d1e5a72f1a661afd5a1e4fb43c24d8e204638f29369cbc1e61e7da325aac59615efb4644de4ea5ad43696ad32068788969a1cbf5bcc45366e6991914320cb5a695681cdcd340858bec50a664b34c28536559064de0681079698b13ddf61ee818c8873dd4293928f7103193ec979eed307bb0d02bf568d33ed19658b525ed31768188f69a1cbf5bc545f8a19c8bf2c458cdca7a6887a4c69a1c2bd264ecbc11a930caab409475855d50bdc558fe4eafc1ac7316d1a1e48d2d49a1565f3e8aea8a40d0f988a9d155757dc4cab192887d153725e4f97e34cbb2694e1461f1b2a6186bf8da5225cbf4e8971e46505a996e34d58c953210e7ba347910e4a5eea10f24887bca5428f0f76197e25e9369a055a34c498af55840927479ada72f2fd6e0c235b4c4c887a5eb5a6ac59723)
(k 9 15 0x40c5abdc2d5ee48c91ad63640cf7103919f62ec91a4cab4682d8c6711656b1592a3c7ba645a8c73ddf640e46cb1029c8e212652d44a1206819291b4c87fa46bb1fed314e3fd16c3568b731c5696f0f08aa2d515689d22d6f030ff24b155bb4c2d4a9a0d76819a626cbb30d5a4940d6d338976b529d1e1a6a525d331b43935186c70cba8844ce432dfe5b94b51a68698f22dea2711873910ead266630f1a62b4cb63c565e16a9295ac724a4a49d13a628c5b4897a2c6d324542062ac35696f030a548e4a22c45a044b9d55a137359071b12591841c6e629d4c88322c9293245a756ed35f84bc0c8198e338c740ea24e903a587d57c54a68e25754d5a94e40c5dc8c9792c6c25e06990a6a261e8190f27c38a4aff4be2acb588b511540a2c5a91737116454a548d6a7129c4089d206699275152939142409635d919291a7611a691927710a4aae4625e069114749a8440d3643cc749a0424d5eb18ac9448c5f9a62752e8112e25d8a919c869a9434e464ba04b1aea6425ea21269128434d024dd435d9187f926511166988d4987f31d868108b29cc3288d32fc8d40d3431d025089348ca46992612e9334d16538c7619f7718aab4576a2618a9a57515a830cb5a8a052e18618681aed8425c40a3d6b515287f1f68f24c911257f926b18ab2def19)))
(br 127
(br 128
(k 8 12 0x3dc7b98f1b08d89b0e64dc6e46f74cb0c48e1e43c8a9ef23479215ba0e16e4cc3c3dcb10b54cc86db2313f58aa65b8a548d33198daec8ca460838dc658e276834bd2330c9195d2bab544ac61e0ab8dc643992650d870f7bb2c4e57e54cc327f1d9082a68b2d697212a6233213e8bb5ac6c54d6a3597e2376526283d4e42454ae8d7237bc951e099d752ef74845d8d65fa42233214bc6c137532d643074c88ec548d9ac2d636bf0991f57635889496760d75322637215b9690da8d454629124ecae1166947491d4d761331b48cd7211128abdd96d3)
(br 144
(br 101
(k 8 15 0x7eb1431c5746d03b4a4649551a9962bb11661c542371d5d8994956240d2324d2f13249ac47bb0cf30f08ba4d8e30deeab1068eaa620c935887313e5da0d8efb0c39c9fa40d2330cfe0c70348d535385747431cf3535d843d034d88ac0d1e7111f25265624dc22e6f0330deeb520e499125a89fa0e937d8fb22c4f827cc34f97a247d9253ca4e2a1262951e4fa644bd26fb6288f09e8b08f22d6a9295c8da8e46eb62d525236699884f17e7e2d64753099418fa29e514594b48d6b1d5d88b2d24952f8acedeed3)
(k 9 14 0x14a839c4274c57ea0d330b57bc8c5b8b57e90f92a0e1fa831620c6b52629fa0ea71913220c89106a5a9c3e362b4fd20e23d4b131a9a966746dfab5998a12dd070d253d33284b58e9631b91aec4d90f2fd16285762fd3125c4ba2aad0b14b8bb43e62162bb26c2c6333b8aa3e4a2ec8c8bb5a97e8b13a22ed213e8b14b4592e2a8f1158c88b5f99dfa1fab508f2650654c975384bbde4b1909ed3d77238d919284b52fd6f03022e66bf46447cf78c9c5fa21e831161ef198da5c316361171b8184dc6deebf09b5888b20d76b54c84592622c9b7b88b24d76a12fd5ac313f4549fc1c224a5a99871b5d84f98c9497613f3599a0c5db0c21d7661ab58efb25ea38a9d2e3e4752f3ee2a1f72f1375308b30b0e6609322d86610c39fbee520fb38cccc50de15d6a4fdf6bb16a7d933454e231499ce418a4edb6668a9c697071f63ec4f915389bd3a2d33b7b93f4541a663535dc951e0c352aec4c51e9d06b3ed3a26dee26c9f90fadbed8b2f0d647861a76974185a93a94a0c8f5d95b13641a9427e769762c6c4d8929ac61a2d3a6291d10645b0d77074c8459f69f116c315b4952f4592f22b254dbdc9791b478318e71b4f8999f72f41d36c51254d88c9f72f15b52cfb28c1cd6930fa3792622a6718707459533ed1ebb568b53ec5aa4a7dc5452cd71f1164188b2d4fb2369dc96ca0e2439071b26220d4b25a98fb2844a4e2b58eaed6ed3))
(k 9 14 0x9193f7daecf716b03265071322656a1562c2b55da3c99918c77dc6c2d47db1e2a7ba06cb0a730e061867114e112a761ab494a663629b5108d30e07290e31565903262cb14229ccb98b0dfa3ed0f18e48d535dc6c54e36fd11d54d3625299498b754c8d53c0c5a9f64c9155bb4c7d8bb8785bc55a6454a2aa28aade0640cd315338aec5b95a27ce3158d85390254ce3037ed650e196c7186fd0226bb1f0ad32c99aeb16368ab4e5e494b711f69a6411f98a2e0661bf4568ad12241a663630dfac55f90f071495771b0715a94e1365dc564b0308dd16069921e2a28981831df640d6a7118e20e07258ab2d622068b2d45da9c1635d45446962bb918bb17e5a92e9b819031374369c942c4c334eba2449d9c88b2ec58b0e36991a634cc344822da681ae92308d92c0c26e4a45b4c50b0e2aad0ab8d9292932f61bf45396a34cad14e61ce4fd069a056a2d4c3a8d351226469a2c1a75144ad44988b40b0d4a4dd2f11a9114340e4ab18ab2def19)))
(br 139
(br 129
(k 9 15 0x10780883a4b014790165ad45464a13f51659fa264ad32e12790fb22cbb5b9455464a2b33f7e85dadc5aa471b247078488d16ea124a4c96eb5027f1b22e52b5232468c35099dfa2d53226d1f4b80a1c7ea3627d968388ea3cc30cb4e91e2958e26a63b2cca9f091aee362529d3149383844d448b659bdf627d0720e991762eea68e9014fa3c2475347b2d6a29c226868daec3398ea791e4fa1e494fd8ca0c26cfb8389326d1e455077ea84404bb8d8bb4c8bb478bb5bad50e2ec0fb4fc551f2516a295f62ee471b0c35aa324a4a191f157dbf42ee4627cc32ec4f91e937dc1c48d534794e61829eb2fb48d3ecb3cc841297dc551e4dc993ec0ce37aed1f238d85d9234dad426a7123e42fb8384894e4d8b5c54218ce87c8d1e6f24615137b1df69f65ac42b45691f151022d4de4fc1c4ed538087f8aadd1640494a03070b13889d11991ac64a09f919b48d9fa1a4711964aa580a3c628a9c1c52c6e02994d87f0e645894a02992b4ff1b10145c1d86bf)
(k 8 15 0x7ec0521176618c324d970908f5793363880bf586bf0b7578ab10143a34c318649956b15dc8c406365b9fa21214a91c6e02870ad906b715a89132a507320d33238dc8426636b15d9310a52d63721237011215dab480bf586106559774348cc3093314bba8a1224cc3909e431cbb4184269b3348d5626d8614d44b1d26b165c3c0c792a3c63b2e2a2ec10e619273f94bf6321591bd5e0f2af49986224931265284fa4e7e8b14a3c9422958a4494f1b1262ac6f29c933cabe5224c9f89f49a2c9fa86af8abf4156cb3988a87158c1c94a2afd1354fb2d063f4ad61b1c3796e49a7e4f52952a461bcab1574314b5348cd214a98d4c65abe47879578992b5314561f438e891c6d07126cb5890f61aee42fb))
(k 9 16 0x81827c8b57551a9ad5ef010f77da1e5f88b21c35a4c4eafda617f031565fbdcc734c7a12f7bbed0f2fc1bcd6439471f72f2797e28f291eb4eaa40c87a467dbdc4eb4cc73c8bf2ec7d85dc6e46f718a24d3a94a02d331d421a701102558de63936f72c422d4abb5ac845a97e2ed1b7da1e11b3f926a57b82932f7bbee0e40c2fe07333dc40cf75f8f741c83d7d3b4bdf72117e8393b4cdef0133bf42ecd343c17f297ec0c4e4fd40962f78c88dbdd031ee40d1b5fbf60220e87b4cbf21e11640bdd7e46da65105f94f1b818fb1ef2334e0e236f7879e47b9624a483c04b138ad642990fb43d4e45898aa30f438d39797e7b88daecc73dc7b944378a24093e41d1621b0749b4c20e8b7bafc83883a2da6878c7205f62064679246838be1a691c1c49beeb63dd0f9ba8642ad0b1879212c6063ed0f20e9fad246e1e25df6116715ac8497c044b9334bd0f52881234979fc65eecb))))))
(br 132
(br 105
(br 124
(k 9 12 0x18eaf2ac2ac9f2fa3c4b831cc30b4f90f42d56cb2424a4c2b70cb55855aee1e18e9f7d89baac3ca3c196c74f84796d13d967955cbe171126e929068199618eaf2ae0e13d414954788f83aac8292a2249555add7648c9f2ac2acb39797e4f4bf27aab27d1f11097b1d3e25f1124d56cb0e627d1e2244aaed56b785a44455f60da24cf32f2fe1624c9795cab8389307949a541b6463f8c348d761f642cfb229474dd6f619e5272509eaee1e7d8790da3ccbc3f98abf85c451e17f030aefb1130b2564ad079484aa3e167f08f2e8ab4aaed6ea107f2fd4212f2f2dc1e65eaf7d8bf26e9292aaf8190f11240cc32de7a8f093addf64f52183ca57643d0721f2f25e831217da7d8a0894fcbc2ec6192d1c9484fb165e65c8c4792b9785f9b52f50a4c5d8284db3d2251e1848297e9128652b713e21eab8893168b2f3984b9764bebb3d47c461699)
(br 133
(br 76
(k 8 16 0x4f8ff1b0fe2dd268118a809cc2dcd649976628489033fafe028f15e4f96e17ea3a228f32c47942659035fadcfe23cad08f28adc5fa84cb49925093cc51e40934cb2845097e6124a5b9420a192c0d7f2908f46d7f01919b4a38bf40862afe222fca1206af498408bf889fc88aec40d5e50a4e9a0c262a7c80abc808fe628c2bf129488c25095e932ee467b2024cc5b9fca9c3caba228d93720b1b87d745756e4fbf4c215e6532d01369312850126250a032318657a0432cbb438bb7bc449886b1cca2254ce80add6a890829fd2f3983cc451e2b72b09a44d250112725578929fc7eb144486d3f4c2654f87f1262fcff3d26a610f2c50da12b49bf44bd266d9486d3f4c3252068317f0150a5c2233d5d8a14451227cbf0f7929972317f11122b7949350a144a03232dc2d65e5fc463621e5fbdc57a2502b3)
(k 9 17 0x10e6d2d44a96ab732c2ae96fd05aabcd63c8af27cae912b3978ab2cc9f7b89746c794a44bb1d7e22225502b312aab1564b8599574b809265f9edfa1053190540463afcf6af11b448754945fc464620b6f4045fb16629f12e48c95a5cea0eb6f1f5764451252e02ab47848c81a788187a5eb3089879ee11e3e9d456e228924e5eab141126799e84c6236f1f49397a7d9623c5d95e4797c6395e47a2440acc88a5c23cbe449053dd2f5995c5d912ab12e12e89978b325e0a204c73d8af2ccae5599c3165e535117b9231664b9575b829f41fc61598444fe62a3c4a4fe30a0449d5d4e662a6b1cf6bf24a535ee0c2949ed7e524184739b95735978f765a4d5a21c3f976952523fafc2ad2a8915a4a88320a5fab52624b05156955d87323c398daab44cc443894c9446cab44d260a2ec5daad2a5fc8c27c831fe0a204ab4a9295facd6e9106298d291e65e253252a7377b87f3157e23f4b12559bdc1fe6abf08124c9bc46561d461106899acbc1671fa59ee3dc30cbc46cc2bf9a9edfa1fc17d164f92e27c976384a4c288cacf32f2221fc9f91a2a0934f8ff2992895ca4598fdadcd4bef707f40862a2c7f25d8ebf5685dc947e92a5fcd491a2a4b8a09e58652c8dcf4f75d897cdc41a031b3f58a405125d1fa22a91b0cea40512810949e64a1cc6d1e5869313d3dcbf9b9230ea974564a41c451e4ac8321c5d88f41a544dc47a526d3fafd6ea1))
(k 9 17 0x5bcf5214bcbf15e9797e4844d957534ae3e934541ec935f95e4f956c50ab9e8919ed5330e42bb13e6196e1e5294998a1873d187215da6427d2f2fc95a423c97f1f49897cae2a21cbf6283d987215da845fa5e4c93d1d4615080de7957cf65ba4661c84874bd1207348d0e15b97a2d5661a858a0a1618a1236ada24b3a9cf42867b2cea691c85770f12f44a0e5bce64bd2e8a81ce5e9709f4ba648392f4ba2aa1628a9adc87b0d76fb091a7c27e46a9aad1e25e7da469f0ea44aacf623454e467b15346a4c91aa6ab569530ab8392e25d672f658c348d5309e4b976948c30ca9f9b8194f645a7cb32eea64d166cb4c8978976195d2ee472118697cd4558fb2ccf65dd4c25d5a48d1e4bc8abed5348cf63b07b27e8e1575b3ee5e454bb61a47252b62ccf67d95b2ecfb25e7b61a461875b286598c3ad9ecfb11ebba997d42f723e62844aad7627cab7b8bb12591bdd1e2ec59bdc1ed8a43c7b5d88f24b291024a51e7b7bc8c3dd0240d234be52931125d8adcbd5348deeab5691f11e7da1e91aed6e2432f49d0311b448b746d2581c7c46cfba385bc6e3e48e1ebb08332e0687b14494cb4b8949032f59881444952532591bdd3305)))
(br 93
(br 88
(k 9 17 0x87b0c87aac0df2123dee87c8c255f687be41ee6e1673387c5c5598e4cc7ba44c71f28cdbd1e4dc953f87b26e9329a4c6bb3548e1e0c2a12467921eab2fc2c2b48f7d867c3c6195a4788f67bec9f99f0382833d5a1948d49d1efb7c8674dc7ba1e7327443d56ad21e16a9b236ea8f9187da1e9351d23246b52464b8f667cdc286ba24c8cd1d23a296a7319e9386559a74309423c87f25d8e17c7955ab48790548e8e33e6e0bab528e919e6ea40c67d4c9393a3e172515a4d58611f4743e462d426a899b8df051311be4f2315a2e9752b49991aa2534992b66b0f8b8a6cdc2cf37a6c6459c145788987cd44785096b4d4d66e0f74d4d61e5d14949c176934715643d3d1e2655e24b355261f2385c6c4d5f628efb7c8b58b90d4a426c8d47847a364a235334511e2bc2496a8f468992d4469ec933fc5c4d899868834e89b0d68d47b3e470710f828b505d5aa3c4d9bc2327949891a6cdf0f8b891891d7cff0509347bec0f68f91ad49aa4620ca0a4a31c65a69e5270f858419f6246791563242d6a9905a9070b92a742449d41a6d9ecb18e4cd5658d2711b4524eab9183388d3d9275588d26d1f237b8c719e638555593233d9630c44c5d1f330a9b0d1e30d8e0b68d1533d98d572b0f74782ad7d2755c8c4f6a6575539a83db0c3dc5ea31b878c312eab33c638c38793245461a4655186b547a3467a3633ce616a4d47a6df643c439321330f3c887ab47b4685f2647b509cc469421dd2b1f617e1f533ca3c478797d8cb0ea398f28f1ee1ec715d57e1e2f89bd0c7d3d8254ee95aa65547aac33ce65587b1f691abe87ade774788f6388f11e879eccf9583e8ce7ba9ad61711)
(br 80
(k 9 17 0xa392651c9348e970b049d2e168f18a08fa594d879752385c6c8b93716f478ff4748e16ad0f67d9372beaeaa70f85c4433d239392362c1c11f2383891adc3da1e2642648361a6c3db164643d235bc6c266462dd07073f62e106b70fe51d236285b9750707495f22ad23186a98f21ecc38da470f1f2918796199e48d6efb88c842ac55893ca51f238385d24687a641fe4707099d060efd8b8ab48c4f51e54445e373d3dc3c47bee2226b4b21ea593743e227b0b51fa5ad2e3e8782f8e67b3e5233fa6443e363ed3743e220ba9a927370c39a9270f0998dc8ece4d4f92351b0979abf6968f8581067b9bc0c20e3620e9a1fe0e4cc8c87a3622b4f54df691c4459e6ea5a1e5a8930be8398903206838a89959e470b0914795621e7b4ebe56e9510392a0e41e4609348d1e2d5332518649966fd858ab33c9fb0c33e6aa9c2c54d214c90b234c53d95650d3f0c5a1d4d1f2388bdc8790b40d239b81ddd54510343eea2475330d0ba297e864a461264235f681a465be168f92887c5cc30ba26462975873f2cc51c28c2d1e87c8e3633cc3167530b31ee2e545871b2a7230c53d95347bdc132c39f91e67bee22256fb1171fd0fa1c2c0ba7b47c0c1ee362244893a5a9ee073f216878a3c2d039287f25291206399843da4a9da1be44184793b2581b3c1549d2074543d1a4a49d7c90f28f2785c8d6f05)
(br 72
(k 9 15 0x10320e485fa3f5965bbec242cb4e921136f747c8c9995611aab33c1064ac6cf646d6f53878cf2a6b77d855c8c67aa691c3c9188f6786296f23a9bee422a6fb1562acf61ed5347c8def1116e11a55c1e46444cf09595adc838f22acb74aa43238789b23c4aab4cb0ab418ee43c92a872137addf6f915a5b8cb8c8598de67a6437b2c91a227b06991834a5434c8606b75a89995f4b15f235593d46c498decb11b111120f71b419515687311b1b2b56687196569fa8896e951413e59648e22223531ecb348e372187c5c24d3221e93658ab11efb106478fa49a56a9cdc31ebe1eea70f8892324c3e68e919272516647a369919e5591b1ecaba3a46ada58cb23c43d06b70b34c855a0d6e1ccab568832acb51071747d2c2acb5478835bdbd0e23c9a91e6388f2dd063cc3ca19964796efb15a2228348d1e0be835baac88831cf70f659112cf234782ca9e8fa1e7b1a56eb54a85f05f29879a1ab4888af43d2613a63c3e867b22a6785ad0d032e85ad0d53888a9c46468f1115a92ecb7bc2c8d95616b291669d1f691c4443d66858af43e471b4c87c8cf9a93133cbb0b13685c8c3d956859290a30b91c6ca1aa61ee47114792340cb79270b20685aa3250cf48df7112163148d1bce6545231f29192f0b47885aa30f55d0c22487ace2e24b4756d0f91a171b5694346d2324667892c9df2fb10f3d8be7c9261f4959ec779194352525087d24a3233e4cf398f933c772871741c2c3e8f633c8f418832a32537c0d6f05)
(k 9 16 0x15d90d0c1ce1e09d87ce4c2b72168290b2ddf631e1ecb1f652e4651433e6663bec5ba470f1269196eaba089d23c91c3cfb2ae4307079879f63eca98fe85c3d1e42cfb6390b06353a35571110732cb75348dbf62e16ab713521e96fd85c043287f3c9ee1e4651fc13b077cb16420ff070c23c830d149d83a034b0f92a85b954fe16e61a2a5412622f746890bdc90c5c3c9ef0b8c90144411b8ba173d9888d3de2216e236a6236370b45e02550cb3984aa0ca248d1709341c2cca1cc7ca22aca2e80a1c91bdd1a6120e1070b45e6242e0242dee90a7432d9e498cb46e2e274c524e62cc462c864624d2312691cc616564a195f54e173d889e61e48c91a1667ccc93a170f0cf85bf44659e858b70c24e8f30b8790b7ecc47ea4624c5160ea1c8cb77cc841cca20c339c3cfd4687ba1f0b3cc45f605bbe6167f049986562165ba76870f1960aa8f07330c2cfe065c2cf250cc34521691a4a1970b5bc2dedf65a1a761f311f63f92b54ca9c8cadc6e1f110bad0e5224775246cb2471b62923494cb106b70fb48d45398ad2de53431865b90f91c6cc228f1b49430d238db14b74ec860a16f0b1965bc5c4a9ef230b79192343c87cf4878696592ab78b9470a249697230e6b785891b2c399121cca2b782cc48291b41d430d2b7919232de2f210839ee8f9191b17465a366f20e50d278dc8c8da0691ade2e2dc2a7654ac8e170116145e865b92b54e1617e521bc54cc32fa3c7344c456a99))))
(br 99
(k 9 15 0x25d1558c450511b2b60a41cad8bc0c8d8b141c58ab5f24cd430b139a2a8f2867b07b3087b39d4e22115509121e47318a971154698a7b58c442b3335693388be556fb087c6cad3f5421570710f46956ad588539ef0f08aa3d4e7bbec95a6e0ab1ece64ba361e25c5691547a35f6b1888a73dcad11a4795ab18290f0a14dc0cfb7cb0c5a93e24cf7558315570f18afb588fb40e0a055962c597c3cfb7c8274c53f5565aa2426d6a55a4487a3224c9162ac62ecb1f60ceb13997e0953dcbf4da445a87955a244a912b1a18b114e79162bf4984d61ea0aacb512f558e6619261ee9b24d12a17e8a1a66509129f0893154263112097454ba22622b52fd2240d330873dcea4ec949797f0150a6c25d3d1114b9190ba88cde2b2f4154225d0f16b250979b9f61e47387c4562c30792fd6224abf2249bc544de4af950a4d1e0733c97e9111262a8412a82a5d2218a5d414f750a6c1052fb147ba254225e89488a1a5c398a197cc6911113992e7958aac112479e5621d44391eb113e2fa2542c35687d92e079498398727988cbd565aa2421c9f4b83cc3cf726a0897c9e431d062249cbd5611e4ba0418d13115aa443988f27c933c88aa3d6a088a7d22631028883ea4489879cc3ca1e9355ac5970b)
(br 90
(br 133
(br 91
(k 6 10 0x27a251521e2241dd229d579276588955c8c1568933d224084499f270bb158b82bd1267d2ea6831325094e2659e4f4993590e26489044d252250c8ccf829cc8f99e1a52a1ec6d0da8933e0a1b57f03)
(k 9 17 0x13122441ac4a10831ce6e55915226361cc248f2ab58d2443c739e9ee58d4c5089733ca1292a9a2622186cf127979ee4bcf78783f99f4919f53a5acd0212a54d364188d8e64d2868988a442ea22a115612b273dc7bc3d4b59a04f6fd13a6794226c52636c3588157258a927535030fe9724b152ea44328f24489b29cbaa10ba8a903a68974564ab1a3818c9f54d03b8a0255a4498a9218c979dc9f54d03a6ac481a844c50118c9f4d956136515087311ba4c5495a5c989870358c964654c4b9035390367a2c8a91212e6345d5322a4bc9562ab21e8da060c6338ca52636b14bb0d024dc9528457ac48a8fe679121129b16f2252eab12ec358d245096244d4e228f050962c316281a0d2e28a9bb0c2fe1e4b91681a0d9e40cbf25c81906cf1122252e4a48f3f52f67b0c3b83dabe06254e64b852ce64bcbca5abc5253abf12fa090149696cfb5acd02102819ec14280c6d3661a2441a061032f49458c6d8697082c953a204a5c0636b3a384f49c59a5c809cd2b4dc13b0f2be722a70f2bce64b8479449491ebf406072509f3989d4056621e97cc5012c5861cc4f90557acea61868f2bc9f0febf406071b9187f33c39ac439861a2e6e43e368918694cac224b14d8f759d4e229919e4b8cf8089712ecf4883d99e8f588504a280a6447a5e9123653553938a0967a6a3c47b3e06b19183d90e679cc4499e4ba3c4bcf743d12ab10f3f99e44a648d9ee0c6ab0c68f938cf21e893990f9583dc9ea6b188827a570f14e19c5b478a73f87f59c9c5594e0f24ac3d6629d9e73166264a76789bcc458c8ccf47c0c1dcb33f9fa1864a90e7f0f721986cf9584f5013f9128f252cf81a5d02cb))
(k 9 13 0xc3093ccdeecb24e6594b296cb5bc0c8399618681245fa5bbec4658649d2b0d68cb0c49632fb4c96e13258c0c970974887f4c963271034cadd97230b17b986142cf0e64ba4eb17d92324ecf81923284a7103a3892d1e46b18d8c3093c8d62fb12330d3a48d2558c0c59a462758648c27646b330e5ef74c83d9325091f4494e67c0d6e16661bdc7ba0649d0367a46b165c142256e16e7ea74a71fa892c63622a80d2c10133e968133bf47ea4e99598cf46d0720267bf58619efd2dc2660249cb5ab2a69cd62535272dcfd67c3d9630c2856280a6c58a029908f11699468b128458a029923c9493247c8d370719e1654ca9acf8c8b123c6f4db2c0d2954e99e5391222441b3d322028f20e286c29d29d36224a7132cf65ade0717236539277b89721e9b21e8bc9d1b5881ef27918a78d9ec7b99e99598b133cf710f3dd121ed151565250f95a369758d0cfd61867c9c49d630f1fa9389b25cc3a1bdd960f64dac4cf0a49ed624484191e3dd2946cf6b1a18a712240b3c897ea5c12461a3d6222447ac5365bc55f711))
(br 87
(br 125
(k 8 12 0xad0a987999c2d1f1111549a064e89d30adc9796e858fd67894c8c18646f70da399231ccc30b0c239b3d3633c2a67987895cbc3cc44730b05139925818929950330a6c4b83ccbc976787325e16fd2dd269909fa996e67a16414f74cd032662fe1623dee67c8d3621645623332168a88f7bc8d5618a7b2acb716f0b16e3f53acf4189b3144d98b1121642cfa40d36991051ee8d9b88d92ab442d2efd1292532708394c0e0ab749a44629036791b2528da44790e62462a8d23648b16221f288a4cab1564988accd5388c2d1e2a70b0ee3d87b2346f48a6d32b1)
(k 9 14 0x2c44896317414234634894d49562244892be4da4eb1316222028924425d2783ac488bdd1e22452e3e41526915bc8c8b99e4143dd223f5113cc3c87a0b1b1114484a4febf1ee8d0f7455031148c8cf622e18e4641440c8d2667a455a09797c1429e2e67c3c14f0f8bc6c5f9014d8cf2751a20267a3480a6e1e0f27311b29275ef234cacc1ae4646c8da544da36b14645689b24d32bf8b8489629b0f64a90758a3426e46bf7c867a0491127430b113a47a464667c941ecb38b858d1e471b13226d221129b3789141ade0b0304d90655adc47957110832ad6e24f4143dfb014487912ef70f30f252bf0f220cba7b87b5fbf44d88297e5721e1851a0c27b5fa056641494afd26ad12641adc4197e40c632fd368f0ea448897e9194448318c958c72347923255055baad222fd0f21e930f2ab05d558ab0653ca4e4a1567988a3d624dcf914b4bdf291a4c97a8e498a295d4724a93a589191acca9a4633c61888731847ccdc88d4d270f12a0db030c236c8d363dc48c1488c3c8d8e650d014ec8d668d1052528d902635983ca5645a0745079a2c3c7bbf4408f26349a5c48d034d894a36611029d598889e49d0da3c93b270c6970811e65e45d6fa18f66114f2634310136a3e4b0349afd330b))
(k 7 11 0x162fb1257dc1c7da647dbf4cb20e20e92bed332307324cc348df6818fb2460f72397acc3ed4e92b0d322ccc324a67ac59705028a4d424cc4998659d256230c4b97e8792343cbf2facc4088159a9c22d7e41467c8cbf43d67254c849a5ccf2cc43d6651166810bf43d66910ab3992661861cd52e1265a66b0f59a85fa0972ad0f5999e811569108f7d8b355ac5970b))))))
(br 124
(br 105
(br 138
(k 7 10 0x31c7942c27d8efb15e8c91a4e87d9869f2acf28f13921e6f4e887a7435bfcc2275f6b7090bfd3e3fd561cc0d75545bfc42cfb4fb1cc243ca511e9f088c854a4853eff21eab3cb2c30e167d85d8fe9b7f8498ff0b3fc5d94749becf227ac30bf299870b0c3498a5ac279a3bec30d36ff4e84866efb2ac90861c2c92bfc4dec2fb3ca3e2217e5dc94fb21e859fe6110ba589bd85257da756ea1)
(br 144
(k 9 14 0x15663b2c65c04459864c9019c9962ba8f2ac55b0e22bb04ecec91266024044593292a7421eafd0d3a50c37a768254e4abb5b85dadc4e522405332365c0c5d83092e399334e89d62cbd3224d2f27d962ee2220743206931229493abb5bbec285768084cd42bb888bb40410692ccd771113a12efb2758b2f4c901246bb5b92f4449918a5d9e452c6f26d769165bfc44471558af404479febb4c838b14949561334b7fc0448c92a02c32dd1e559231373352c99a969193dfebb5087132caf0e2ab1322acfb49d0331ce241a841c4cb196ff31d4a1fe639c54232cada667155b146192330d1e21ec3558fb13d61c8c508a138859c8d33337faecf21f68326481a66a79f6712664bb2c91a525584da4dfebb18e48c4996e414df5355899a4aa17fc05221f6ff1bc9310149542c312380830e52a38fb30eb74318701448fb2b6c318701495427b112176fb50adc4bd163ecc3498c31867faee8e16e17e49c0cdf411265fa065db0c5b97e40d26fb948ff494a3a86c38089312797aacc32baff999c4919867f92620c3ee52718e8246bfadca60651cb70e32308f3890693126ff5d8bb24632df50580a653b07)
(k 9 14 0x92c0c49418eaf49c1c2c98e5fc44264b22bcbfa589541512b7938cb29663c96070b08f444b78582660ab783892cf5058186593288cf50587aec9797e828952fd058097617680c8e064f497ccc5ad535b8ab3fe4701879010d67d1323eddc44cbc23d325bc147f87f47afc2bb2f2fc55c14fa2352f252bf0e62dd1f054c9647fa5223e4b4b1fe52897a2e22658bf32c8f92b1e17390828a661ce4a18585da175731c61a7a30e174505385a460620aa597e1274b0e2bfa2c2c23cfe4050b3fcbfab81c57f0ba2c0c0b2914cc4c4914fad69192745859312173987cbd320bf48a2c8297e414bf4886f1ac9117e71a2a644884c8e292c2e8afb23a22c378fe9b8bf38a02999c843a847f20a9105fa66174592c0ca8a0208b38d465e2026f0bf41602999cc3d6e24a4966299093a065d9e662253031052fd3327a09c42dc8b1bc9993a069107da54bf25e5fca4e242cb716e91c0e4aa110f61871998b714471a0899987238092351c5b8f66128e5b9fe8b1258188f9992923e026f4885b8f629c94a3a5e859fe8b12b0f72387b0d4216561176998a2c16173110b92d04438358ff2343d7e43e0b014cce60e9d)))
(br 99
(k 8 13 0x41c838911e55b0f079243072228aab61ec30919c89797e8b88830d3aa11565088b5fc442fd4214c5fa2d2261ab62b0b22222ec50f2bb49449ce299927588ff5d8559fe791167162c1c266715d98b11908999869d186b128e8590b99a4417658a4686ad0614482ee43434cd23118abec2c4f24889f42c9329c415195d9bc26e9b50b0d3a1251f7435d9e43eca89bd769156893093d0526879f661a7426c62bee2e61c860f0307126c4ed26c5878710bb40d4ac57d9033fc8f26651e069f14387a4d623ec8d4641169f7d984b18a897c650b10b43962fb117464b11438baedf7211f70303cc2c939789720cab404932ee4210699aac418771be6642cfa9358c3d22cb)
(br 93
(br 138
(k 8 15 0x4642466f29caf2ace24d91afb0594e838a75f605b244b29d8c846a17233ec713cac44fd2206eb11f67fc853a1267f9fd0b3ca84186539e4b1878919870f5592308914f233c8a109ecce2e9115f99927918a1186b1a1a1679a2842cf3337fc3c859364694223443d3358c2cf250d22fb47c441e499bed5612258c2c48899ac43892a910cf38c8686fb9490f868a1116912467d98a85a32797fab42351e7f8a1c855621e7dd0d3a494a73ec3ecba3ed2a9d5091721e496970b12187c0c8890337c8c45e4a2ad29a186f52d0e20d2afb48adc14e8d3edfe4a48793f7dc342c51a4fdf6ff4889f99e2c51efb14e1bd6286c3c9fa762333b878a791893163237dbfcf2cb)
(k 9 14 0x4142646f919f64e52582a3c92a728cbfc508cb82867d0d077d8b75445babc7d9321bcb73ed2350848adcada895e6d246286b17d923246b13f84cc8c6f629e51e2dccb465ff212665886f4881bd6323a2882a32af9bcff0ff50a6e42234fb46448c148cc853218ac3043d151a99067a4c62c8e42fb83814f2390a8428454e4a6f90bec53a4a24aa13d939494df055ba742b6868889ca22ff9f88f16eff2ad1623cab57849a225ba3cff20e3fe228b508af2028f0b721d16ff4c854557431567f91e3f895861aae875138c4430d570719e544c57fb2cf22dca985ba230b4cc416575345aac4eccb4996f0d0f291bfc20c50c056e2b45468683837d4622712a657943a8add560f2cb2a3117fc8420d623d88bac43f9373d478cf2ac4cc8e0e0aba884595e5d41c8455942951322662f055b895484468993cac597454882ec14950a12e92a505172b6fb38c8490a642664681923a489949ce433cb757e620e2c3162999193b14149b3cb7136c348e72206b7093388fb5bb3c38b0c1c5332390c1d3b0f))
(k 7 10 0x51515484ad41c2348348adc5684cc856e7313242c42d2158a0e933c86326c41d254dc8c92c2cb748a3c24c28b0b5f966992de4a26c930d61628d3d94123537230b11e4de1ed330f0c58b99e49a465b89b314b790bee0e9d))))
(br 128
(br 126
(br 133
(k 9 12 0x9731c63aac2857655cdc5a9424d51211b59ad5330f24a23c47cdd5f27c4bd3e52d30f6449324dd29265422a69122e8955845aac61a858e22422d9e99133470cf1fd66815a8b52ac9aa3e24d3594a848fa2459a65a64e529236892649a912ab04994c8b30d42c7052a4467a06524748d8b333ca51233d474cad418ea1102b33f8c3112b52651ed343d2c45d124c8892661e11649e2eab1564a5394588b225174993961a858e05296667d9697291360cfa5ca5115989ba2caf1669d1671b4c94b223330c788a6c8d833d2d0288acd13495acbc5a892b4c4ea2c6993ab59c893a9681d0499a96a0b4c0bb4b598b78190769ad65226e8fb4c45b1c52c47d4cab22c936389accc49a6b4b69ca5422a6672529ba2c1dd669d1318192e4452930c6c819662073749abc8388fa1f35167534e87b11e88a5e6e20f330f659d2e524c52921e9ba97498db4d32bf)
(k 9 14 0x95485a65fc0c69bdd1911b698a98bf4ea36b5236d38185a92f3320ed346dee990f75a85abdd0f6585aa6423a9548426516bf030d323dc7d161ec3d91e8b32e7f4b5aca606cf05dd4cc31535da66362dcc32ac8da65a62a6265871b4a88912eb330e5e2ac979864bd224cc6d7e18e43d32c30b52ad12cb087ad49f26648aac59cbe92166b52eea6265871b11f6184c96a61c7e7615689167391424091e55a5e66d37bc4443d122d56621e8da64c76180ab1cd2c8744ad5962374b14199aac226664cc994963608d1ed1292c6d2b0f5d9211594ac3c9b8ba4a844a1d2163a844c8a0cfe32284a52cc8994847a6d1b0cb1ec9232c9badcc29d11b30a66b21334113746d33590a7224b333e97294a91925226d1bac99621c4d9166f4796e4a48d91657cdcf6892baaa95b2cccfaca6642b50936388f2962de8257ca52226d1b0de3f8d65999e8b126af4cafe0717))
(br 90
(br 76
(k 9 14 0x83a22a9c2c29305446167f892a7eff20a4ec21ade174930c6c9b91941c34e4685c946193f5d9a711a9919262cb263111a65898685c95fe2dd192470b0da5ba168caec828bb88a445b9a66182ee46c320a88c2e92618dc3c9288cb0e362a6cb46e3a1a75346e22274c313a16681274c2d311ebb18623d771b918cb26c8ea4ad3465fef72a619f6119e919968396f5346e3a2834349c26d7eb728633d6e2de37591374fe4a4fd97198b8cb123a9a6f2527a92a331b85c0c17f5391882a971b12341d1e4f83dc9d7f53858871665fc448395d449670505d9149f4388d27d2b3f7f89b9238dc2c8dc444bd0b2cb238dc1444444577234be364bdff3f11b9191213b23236ff33c8d93b0b5991b41d2333d8615988c6cacabe2761723143918b2c2e369510b8dc15762fcff0c326cf6599125fc44136892cc3d8debb8d87f42c4391e37aee470569d4e1e54c8fca48d9239496546e965ac8f116b724eb2c6d7f0b81ce465852b0c97ade364bccb07f6189b2dce65649b2dd771b8b8b130c0a55ba33535d96661c6dfe33ccb23667b0c4e8b130c589869b2de36bb918465febb2865999e7fb2c5d8bb949194e90246dfec31366188cc6d77237b865d4c48e4e5bca49196f1d136a1a3219f192a743ac8cf26cbb5b8a5b3c4796e9d65a0e246b78dc5e06247070bb91923a99ee2ec6f17d949764e8bb479ec91a36b730e0f0527665a0e4ec65a3759308e626c5727c22636c39c84f53645c1c2bb2c45c74c3a59234e436c6c5995c8da0f1d1238d88322e0ec35dbfda721)
(br 68
(k 9 16 0x2528e8de4a53d91a6cd31031ec4a6066f29294c8d364a5a70710f858819bd234d9a6cb10b8d90b4161e2471d12b2981adc3dcb1a18ab34cd62467f8ce873dc81890c3ea6b11a639a4f054d85da170f091a548bc85771b1fe85b4c42d1d4a51b4a8a9a531746e43035b8d3063a1cb18d863a1cb134e2aff22e7fa5e18697c860a19c1ce431b58c3c8d9a62371790891c6d630310354d1b8e91b153a8cbd27829437fbdd9627f2120608f2ae4f0569cc47b90334d1e3dd5663d0485986a990f3dd56416366391b42da7491ee4fd21698f74860729839c481887063a1d1e6596ed32a65b92b0f10e6596f03858cb34c2cb0f34d6e9510b2ee1e31e360cb2bd950b11f5369a1dfe46c54e4612354d47b3a3c9fade37070cb2deca23cc38dbfc918d35b869bfd9634d0b10ba18bb2869ba98771373f54da68f2a6c38dc3e0b3918e7f88cb1e36246bb1364588f4cea2c31510674396375a48a4a5430cceb1aec2c4b831cf43da55055d94326cb706f1865d90c9b31ea6872ea959c94326cb70615ba320c2bb3d8464869b6189b31e168728627749858bb5ba5485a32b1aec6c25f494e63627e8dd7562cb87854dfe1ecc72a663aac2a627a3eb29b87a1c55a361fe9b093a3e7ba9aae1f0569893927a9c8c5595d8dacc2ac3ba7ea9a3e46bb15145491d74f6c30aed4cf623c639ed361ec91aa68f55b4c4a6862cc4bb0e361575d9986f2acd3a9b2def11)
(k 9 16 0x10f24669c1ccb05d85a0b1b19646c25d07aeb1c23cbf8d9230a25299eb787d4ca998e658bf5b94b2fe37038585b9970f1771b23690b4dfe1535d8b785c3c918ff5b90b09b2ac4d9568fa9c8e0ed307b69891aec838f6d35b863907296a70b216a9a46bb05191947156164f75383b4d1f1b82848c91d4c54e37055dc3c48cff46e0a35b4e23390ff598b710b48cd6cb196cf408d346c69bde0a42c67c0c698cf81adc43e5e7bb2e8225cd343c559964b976f788c642730b8d893d4cb33fc11ea7d4e725d90b2aca9ade4e90c1da6243232228dacc91aec888ab83b4c67b2dee1372507b9e89b5fc1ccb176b720e6596f21092c8ca5b49964f4bf5bc2c9f9ee1ee0e5b93d484f765b3e07291532331b879197b8f7698c340cbb42c859fed31ee176cf30c4d9ee0621c859eda72983867a164951b42d37031034d91b8ca1667b0c50d213dce243d0346cf72c88dc1450e46f737aec4a491c942533d52e473941e1646d077f8bb88b4d1e40c48e1e41420c863da56362161ee529581aec5d97e2edfe17e7b41e16d35ba8430dee42d198d891aec87b0d0b12e8aa463dd9e4fc9733e530344485849d0b91c0c90a5e522176910b3fed297456331b478f717661c547b97626c711367b06f4d92457d372381ca60e3dd0f247150cf7b90727f2333e07292466782c8e2ff8ac6596b1)))
(br 78
(k 9 15 0x21f337f91591aec31e730b1294662e48e17032464c523859fe1239cc2c54d364592161bfd42d305320d8e2fd0b48e061592261f1742c8cbfc4389b43c9120a7ba8493a32b137c8d7645434a328aac445e1e82a244490b50b1d863fc449bc485fe41512c369c6c878ff117415571b42c82a1ec3638b348c237394a5424490511622d133938b0dee45e0615355a47390d2ff24a45c2c4548e88f34c85fe15538ca41c5ff3961a8454d161c5fe22e162727108b90a0a8f61a25a70709191b8ba1648e0b0f095558919be0a9120687a0a20e8d8d28ec5e42a15d84ed130f1fe12ab38590b8390f2a6ff42d128b08cafe164e519829154851b0a70b50c95a6b707fac6328285bc14b18789743c8594eab4158e139878c355bfc12e9cb0d13057b88b2323de4aff04fbfd168969b2cac9fe2a7232a71b828464e262a0c8dbfc62c16422fc464bf8bc86061665da3519186bf0b346c3c54e4643d6643d9609f919fc54cb391c3d870523230d7e46c9198abb32c5fb0e0b217b88716e4b8b722d0343e0e266879dd66bf3dc2fe1e1670f465eeff05793f57859237b859bfd070e22c91e619fe3654d272a723107224b32c95337c6e1f0502eea70f07b47646a998707828106972ce762cd77250575d9394fa9627d1d91b2c52d9647577070bb2cea624a974fa3a20d871b7fc85a699)
(k 9 14 0x206991560c338aae0e54c4dbfd962b317266ff06f30e463149b7fc6c45e0a46e467fc1d4246c46e466199e465fe9720e7b887c5ca1a332318645cc391a32ff8da8532bb1fe30cff838ff6585dbfc2ecd32514b0c32eaedff0750854e0e8dc14a58e646d2e54c17636474c383a8576ff4cb4c8da0646c14ef746bfc2351eab1fe444ff7ba857630c559871b22f0315658b2d8e087a1c63bdd131120e658b73088f2dc83c8542ff69c544c91e5584cc8c91aae3611a5fc5c4a91b23d7f0b81888c6c5b966ff2ac42cff2231b50a549183da175d13247d4e370508f85c0c5599e1ec8f12e46a664646ccb7fbdc9188da842dc998dc3e2e3dc87a331b7f8233234ca4a26cb72662f1b82c8443c2ae92f788883a3646d6eab8b899c3c629626596f2319658c65ff155d83fd05445571b23683c0c5f90583845a8445afd1f0b12e2c61e42c58c3d1b266f755b2d8e0aba9c3c5b93e3da0ebf276918b3a993e4cc4587b37d4d56f712307ba3ade3648dee049c1ea6ab0b39d81eeba9991aa71b87c1421d1e2dc5ba8443ea681911aea1c23c99579ae7a54cc72a663c3c54e4a23d331b8285b9844796e83a2c5b903948a9abb118d89f47a657f0b17e48e0a11f3325254e0b2517e2cc9f82a66360bb59a64cb7bbfc5b8b748e362dc46d332314f49557538389916e4c95c92845976a12ae0e6596e2dd534c9a45b8b726636185969f7fc85a691))))
(br 88
(br 90
(br 101
(k 9 14 0x13a7110f8ba4648dfe9b24e2ac8b9fe918f740d9e8f389e47f91748e4e2ae8621f172367bbfd36891ee22ecf81a4e48d1721e82a2e91d0d763fd2322e919ff031fef74da64286fb679237f9233fe1624f1742c8abfd8e2163ecbb6798c3fe964fe2ac37b823c7fafb0c4d84e9259f9ed1e37c5c4552347c2c44bfc858871fc42d0e3fa649d5d87913a1bd4b48d33672c22ec73a19243fa17254792753b3e072910b3fd123c8ff4d8791518aa4e3ee3689638454be3da3c418c61868f3fd1b3f8a70ff27a2a9b33846933a8a3613e16ab26685a369b399768911e113434cd0b33ce62b2714fd1b5da661e1768919f33013d129b19ebb31d0c4c956454894db0def112164fdfe3fd1b13b50dff15638bb50cc311122285d36a28928e7fc545d91ecf7b830dee2d688d76167b1338ba167f9171775d54622890c314338a4a837fc544193a53b3e1e42c4e94ecf1fe45d0b13b233d8f711e9d67c960719)
(br 136
(k 8 13 0x4f1ccf631a242367baea6425d079988d9ec9f9188a92e8f3189786bdc8a8c72bc8ca5e1e10b3d9cc1c51e4dd1b11e2bb438dc8cf6f74dbec15e718aa360718aa3c3993631a1618d1e38a24576624bc661e1ec4bccc4b819e2a4bd26168c847d264f237baac11e978da2a2848f0ce11f5142cab3990b5452e8910b4792f192662375d3f93347ccf3992e8c88dd7616998787b254992ac1ecc28aa6c8c88c9dd32977bb0c878ab7b91546c284f22a2aec66370f18649e4631e86f73d91b07319ce22468d8ce714482e9c48588aa13cc541748a9123d9c493a32a897cf30f0438f6154711ec6f3bd242fd4c8c99e3dcfe46f74788bd148f3fc5148fa1cfcaca3285c6c4a92e4d8a18cf2347bdd32bb)
(k 9 14 0x81c5c4dbfc9582e9febb2349b7d83898e4918e57966162468abec41646bb22a1652e25e6691c2dee25ccf0931511733d774322e22f5f919fe117afc8d1524a6c2bcf7919ff0b81ca418f0b3fe2a3fc8ac2e1e12f0b48c91aacbb7b87faec9b30c4fe2e8585a62e79919ec859fe971224853a7bb3e07191171ef23a193626c8ba474344891aec48e0a455238bbec8b92591917a192393c0c4fd2e0e3515d94381bfc409fe27d5324b0391c2e522074724a971257bc8c8a8b5a8f1548ce24552392820e8681d1c92c8e9b0b02ee07153884d95d3f25e4a40c9741bfe331b1865d87faee4248c859fe91aec5a6323fd2f90b0dee22e7b2467fa6c67d0c7fc2c4b99e48ccfae8f74fc45d1e5fc8cff1fe9715ecfb4c647fc860630d231fe48e4e48e17032167f90b3feba51c7bc8c2fe070b3fed319091c3d196187fc657628f0545cff207234dc8636990ff5d90b2172326693aac11ecf91aec5d9674fd2ec37b84d906fb10b106cf2e9febb1174fec2af93685b0e2a2eccf097a3936c31478b8bb2359efb0e2516be1ae4f23819231865591748d76710ab91c9c041a862f03a385d252712065da66467fa6e4307)))
(br 99
(k 8 13 0x3dd5a45d2926692c6636ab20a414f708f1ee9244c3e2223c85a2e7fab632bb1258cc0c888ab1e489878ff207178cb2c3ec7db0e363ed96206bf4160e30c4bc947db2e329d1767d88c9193cc6d863ec5d87b7dcfe222249713318df6912224455640c8da22898b88925dfebb0a74491ec35690f0a78bbec8c8628e3173fcf3311f63ec49b14315f6ff444f289658ab22ebb156cb048b162e7fbec445769ab0e0f210fb32e2e7f8ab30d0f122fb0977d90b3ed23411967d9868d0ab32c83315f6898890b11a4cd41858cb4eaac0c24ea4e1641e06bf15a6199642c41c4485a3c7f956ad0de3148d889fecb489251fe30e17071fecb4ebee5232c7da4a65a4465bfe3315)
(br 93
(k 9 15 0x83c8d0508f6587f8ae8d92a0b0320a49447a664645c6591e8b865c5cde792461e64a23447aa679998cb27a7b8bd2457d439f8b31eea620e2e21775246f7a4a661f110cb8b9257f91b2647b2668f22ecb8884cc6c7fc947fb2e0611f11292ad32c879963fd231bc972fa64888b333e16919ff257bc6421683c8c4cc168a1f6cb0cb4950791d160619e91a3c48aa30309747c3c38923929232cd331b0cf7d88599f0f4cb2e329d1fe1fe91a3c998d9968386591f0f88833e0b030c347c3c8191748d117d8cf45d2322e45e8aae99f11879c68633d1748d2524649b2c33e470724645ccf48e1f11938cb46d250b39289365c5c8dc8c4c89965a4aff8c815aab87c449295a1f53305125828cf3fc8dc5c48cfa99879fc24aff45e1e45cff33df62366f0de8f2660a9b1ee3fe4a48cff8d9171f6ff65c652233c992071711947bfc43e2e7f89946543918974dc6c22e679fefb43c43ccf619332338c1c2660a0e299879233fc38b3df6cb4ec847f8ff1fe45d23a19e55a1f7173fe0e22e7909d8b9fefb658ff45d0b2b441e167faac85a86235431870b9292750c3c9870b5690b65c8c3fe660be934e9210e2791fe911231b2663c923254788d21c8f25c4aa4a915687f90b50d9e49a7467a4e24cff85a4596fb948ab3ec2bcf755d047b8f665a3446cff7d92b45c6355a247ba2e9188d7dca48ba1642d179b847c94c31870b91844a3c2ce929588f32e2e6f0ab5699613c83479f411b4342d1ec3878559268f0ad4ba340fa4f47a570b7d9e62220c713fc246499e6161c49fa0679245ff251f681847bde461fc47c8c919269185848c95fead2067d8fb9184e926fb858499e424e7efb7fb2e3315)
(k 8 12 0x11b0731ee4b0b59a6426616495034d9560f699599032169761c1c2cd86879567db2c2930b9290b3ec4da16c3838ab126fb65c542072333cb330c292538598715928c324ab34c855846c95861e532b30b34c9f62cc9b61b3c7f849c2df64949b61c5597191f6618932acb330cff928ab0cf293234d926fb097a4a4a40ce2c3838b34c8990e24db0c3fd664989b61c3c49bec61aad97211328c8bf8893a23c8917f294662a2a71127488c5526047c46471503cc46462659f21088c8e424462a937d91522a49e43070974881c4f3238ac45560f61e62b172330b09b8ba1690a648b9f642e3245e431b04da76467d8498a1ca4629e5f71790c1e06af))))
(br 136
(br 76
(br 126
(k 8 12 0x59ccc94c6d7e26c59cbd130b0c312786a2e161124fd8641a5df6cf061224fb4d887d251b5986107726a5d86f72360977bc3cbf858cf24c194794996321733678f733d0b449cdf6af057ccc44c6e1e117374cc61c6d0d2669490f43d4d177d91b2848d9864a62e45d9efb9082866e87c2c2933b4d61f1b236116cf9bbedeebb18a25e971cc398bf27e4dca1adcbd2ec5242bb7d85292e574a993f2144c7c46c4fced2ec50b3a988dd6d1f11badccd1d30e42bb7f87fa6e614a44e5494bb1416b49309491fe612bab59ca242783fa94b33088dd2427e93374bafe1612e59a045d92e8f12e4cd4359bfc25ca1acdff5b062d4d293d929528b5449c44e4f654d0b314615292f27d123fc8f5d86b3148913e4d4bcddeed3)
(br 90
(k 8 13 0x46cc30cb0e69b9e95326d7e46c3091b2bd759caba9544c2c2ce161170b618c342ce632c85b0e6e30dfecf27a4f6424cd0b2248b8c3a1a173da290b2161cd3637cf51e256a9cf53342dfe22426eb66592b3d464a9abb0b8daec5760a30cff9095d4e4ae92b9ccbc30afe163fd0f1fe1b46f47861cfc284f353216a991250ce55d8dcf42a6ff8d883256a9a3c8987c142470f3990f0f7074788927a5727b1d10647912c37fc8576d3087d0d968584d1fe65a25a6123aea16c32cc65a168d943618ffaea6c1968727e7e1254d996ffaeb4cc24644ced30b04d85acc85a32c32321dcb385b2d2e0c72332c8589f8dacc26cbf23cf68593ed39390b087878df1b12a17c954590b598c343c6f4d95c859a6ff2164647b42ca199e3dcfe4648c7b22c91d4c7f8a1c8cf73f69a3d76f7)
(k 9 14 0x79073468f34527262c144f447a5e7e57a3646c4d63661a5c30d164f636a1369273cc848d89b7d861c143ee6a4a4e230d36a11f623e4648e4e795d86146c4b8b324d7e2fc97a2c2ca292efb20a071a9c6e1e46d3f11f53919232a6fb909433ec4bc2c4fd1f2321e7d88f91d4c42d2eb3a2aed22f72161cc32e5223c9a977b90f2a687cf49faa659bdd7612ebf17632d2ef70977ba7d8a4bd29087d4e7abb05fa961ec521e4d44fb165e1844696430d4c97cd57f0b1361664ba044fa3c4bbfc9a1eca53892f42c37d4c7323cff65bde7218707186ff0e683907186977f8ff09f9432f4bbee52930f65052e24e30afca0a5d4a4fb14308e62b69f9389bcec7fd6c56e5efb4b82ccbf409fe6113e599cc56cf627df6974886125c26e613d8b335d6c52850a4c610964d4b8711948f3dcec4bc4fcdd2efb3c823d4b3b54c1e54a59cbc52bfd96f7051a98146468fa0847c1c47cec1bd1f2321e8f90f47b0c4f4ae5989ecce3a252a561bfcf21ee7d93f09a38942577fd4c8d91e4cdff1d21e24aad224717f89b8ceff23d42c336aee42d3)))
(br 105
(k 9 14 0x4587199ce4b50612d65220d1315094a2cc33ed264e58a08385a2cb5106fb44bf44ba7218e895a8fb1867f9f6c512b316723ec63ad5130b7e89f984185261c4fe1c485cde57390c73089b31d6a898aa1c0f6932570b2ed3d9c88910f3daed6a47c95c2dfa41cfb0c39c846eb28347cf47fa3641cff49cbc30cb28fcae2a792168ca526293322cc710745a6693316725756a266ff12efb1f6c526e25e524de730b7e84dcf24cc94d6e0e0611e527297dcfe2abf0711265dbfe66619072d449976c312e25d2630d76fb948ff0c38a9fe2528a9c60e13e27d07157da4c23d2643d5641c49a3d1f11547c3d863ed3354c47b0dfebb3c81e6825a8bb61c3c99986ff22a5dbec558f62ec5dcdd8615663d04a9cccb50f2c38385da6e26aadadccdfe454bb16f5b7d97c7f93e6196e3da0d13211165a88ad0d864a5f627cab18e4e5fe55ccc22cf2c33ed5a454fd3ecb5478c33d8ff2ac4f873618c37f956ad1123c8fb30ce630c5aa06a67bad83c9128b4ccb53ecc32424b89f42d539c83689f3cc558627c97455f6ad12e0be79a09157d8bb5aa3c4891f3c8c20f29fc558611d3cc85157d894c54bb5a9ee6e1772918e4793b25e9dc7cf7211293dad4368c20f642d1f6147cf3159285dc8430da51918a1ecff31cc3391fa91a0e20f333ee4216b259fca4248fb496522ec7f24a7da4c3d9165d9f73f3cc54e2f7)
(k 9 13 0x17f0b22a999158d885ccd1b4bbec5998685a362c95119e62cbc6798abf8c905186871865f16e831162dd3347d0b8da9d120f6a733c29e36b32acc30bfa9c2cf30f07b14f1b59a16454224c6971cc13d12928e29b2ac937d83d9361c47b949848961bdc5a8f77ea2a3dd153f444ad44594eab08f8a8712c67ba9dfa93858f71eeb51132118a2fe164fc737bbf46289f42c8b7b8c599906484f729c8344c55f641cb507dca54e1841170f3ecc2a57bbf4498fd539131561b1c8a8a9987511ee1e45454d1f0f8582dc7b9c8b75656b0f16e8593795a5223c859ecf3153f52a0f691a362dc44927544f27b5ac3e0a186ff07b30d170f05bcf4c587c6c7e8f616a711fa6109e6d61ca431d51879174fdf630c7f987371868f21e7b4588f3fc8b9fe61b1cce0f68316e7ea9e36891f62d267d45158790f3f8a9a470f939e64223c859ec48df73f047c8df75327e46d23a988f48e83390fb14e618a747c8e7f150c38d847a9cc39194f3ec36b0e521f65f29d1207b126c3a19c4f32106f15c8f3dad44de162a73729d1226efb949538cbf5eebb)))
(k 9 18 0x4dca72669193f4852633c931fe8ba6e0633c8311a31a4c67aa23fe2a33d173fe429b7d9565998725264ad2dc92a369ca2a236b7246496728f0a72de7292a760a0e317186ff105369173ec53ce53ab70cf40e2e40c61c55ff2508fd4d653ed257fc6e42061c0dfe85a47370c39bd0c48d0f858a77fc6c3fe8a186ff9092342cff8a849bfd2312691a06cf4ec95eebb10b4884bb0d3a8a89d17e7b8f73689330d3a7fc564a2ac829eebb1125d98b2113330e6e2ee4a177257fc555ac705ba1c7dcbc31e4a15cc59cafc9ca4af71239296e9d236979062b4b79b8594bcf70db4b06d4eb1e4b158584de2a90ab4b722a8b15ac323690a2afb18a36a647b8bb9092f3dd212dd3a2745912f25e8f36a6cc78ac95fed317617e7b859051770bbf8bb0e20bf8a9052febb7181c2e6e2169d2ed0642c4f9fefb2ed4e34c4d9a70b091c0d0b4d9a642d1561a7418c837da9c48dee42d21414f73daec48cbb7b8bf454186bf8acfc3d9869d2965dbde06cf929031035fb4c8d9a689206cf21e82a423fcb0c1636bb0ff90a362ec27ebb40ed32992bdd32106fb042d1e71217254ec0c7f91b2760abb0a59fe2a8f9761ff034bcbf85b4d6eb518e698f231e5e5fa42314932eca71e4315a72f18abf485f631cbb1264fd154e94e87484bf8193f14a8a9c53712b3ee7f251f6a77b8399265398afb2522750e5fa43030a77d86192152d26a581b1cbb8b84491d30d534e94f0304ec94a724a4854e93818a761b1c5fa5e456423153217e59a744bd06895a8a5a4d8625f1592b4cbb16a9294e5998630ca728f258d861d2d5369bddfefd)))))))
(br 124
(br 105
(br 131
(k 9 13 0x132284be17f292650538a029d25e919fe574ff3687b081284f75b40424e0a712653b210e28092128d962fe160c6fb0cb3ca65fe28c8b12165946fb265261f65f1c5010e28093391c3d0ea9424458809e50528d32404851c497a6421471378774c9e4a34e8389972f202294e2405327921c7fa66a354897a2c97a0a991462a32f414e2405329d01ac7991b2e7a28a28672a8a233397aa61e1f432c71449426d093658e256cada9f53458389f465cf666a91331f48b38a745763a4ccfa2b62bb23809f4f23fd2f06f3fcee794ea664244488aa49911aa1222549336d15b3e88728cadcbc4bcde918eaa98692321c88a46a321a22cc71b6db2f469c43c8c663a1a48d1136838c34889f5520f26f4cb2e12ab212264a11329d2a642242a514a23d56485468903c9746d27642a10fb2ad5b51aa4be2744ce1ea90a986c24548da284a52527faa63a41482d7440c753a2a46d1414feb62832394a76db2138836aac2ad4d36a841568190a745f854c8a3a9c43fcf29990aa602c3)
(k 9 16 0x2663698e204a14068a9d2baa94542acc7a0a6250c2442d3a4355284a2a15b82a7642fb1565d91d435528abfc1bcff21c934e84dbfc9310638a025f9765398e8754986131404d68527435aa4a2a7284a422750b4f6627955c3d0315243a46284a921e5e0714495d54a2c388939266d5090a1c5530926446a6a1e54a404fa1f48d848714044e9dd333955845ced2b2ac429564ea64479564ea841c5015587186aa586484a121e8727c143159b90d2761ec313a8682a61b091524ec853f2f7d8508e280aa45489d4cc84999f661c55fea3026546ab0812867ac3878c33fc50932fb908ab23a1f6bf4693d21cdaa51f65d94a6192f43cff55a24558851b58621cbf11e2358e611b61626690b0dfe1fe9b9eca37da862a08d9785190b3d87aac29cbb21cbf8592f4dcc77d9860859ec3d56a10a31f5564dd2f7d855cf61699848bf28c9321c4bc9bcf66608f2fcf612ab10e9093b5f8994ec8710eab51b0c455099e89ec3d334250e21e995fc2c07d479328727b2120227c4faae6ea399bfc31d0e28a27e6e7fc853221a63a7c8ea1ac327a4beda24e6eff51bed53110859f67fc55092ed12036c46122227d485fe4244e642429f61e895590b3fcfb224828ab87a067f9e43cc554a07755c3c4fa06879ff2110f55c253243c9792148c518f32f87a4c878f2455091e65f0b0aec853221e1b64293126a37dbfc919fe21b2f3fd469f25e2233d849217f87d15144666436132f0a2264794083e9ad0988cf41f5332187aad52cb))
(br 99
(k 9 15 0xa9889621433cab484a8d570f15684a1f0701029d55ce55a50ca524c4cd0e5faacb10ab2fd1614d58c3c9b95aab99c462a2c40dea117f115587958ab6130b2664193e49c21f21a9cdd335596217e84a429f084a2a715f95b4cc38cd4a52668a90a4ea0642ab11790a2a49d2984906b1a1858aa42fcb1a1856a1cb199c5458c2444942548ab4284f93750d3355a163a4cca913355a155b2188821557211565f05b6872124333559c60e1430f222b112188838a8688c851552c5c84a428896254888c862e9f0a19393941e424ce1e45438c854a425172428aced330ad908af99cde22ab088cce2a13e55aab332670790bfd46fb05198c7b42cff4e484ac426efb51a7d5a136498f6a5962484b17dc5c9d9177da7e0f03028caf8aa12214ad90bed1240c972064454627ea1c5d3b90bed521f63e85da07173fd5a791f71508b9e61e25df6a95283ca044f6664f52f3c8fb1f546a91f6579331f6a354c54408879fe7d10f529fead3c9330fb1723a15e6b14a7f9e4fafb54c84444da1e55a4347d242fb2430f54c255604695b518bc6423c46a8e2e7f956538a8c5ca749c3c82818d1e3fd462152717276a787887224439e49da2e27e3ccf5fe857dc844695624c49aac998af5462e30a361e10a28d034cd3e55099a0d3f3f22eaf7dc548589313e8bc0e0a2168f24e1e21c9f7dc2562cb)
(br 93
(k 9 14 0xb7116c32ac479fe55a84434ab45a6456888bfe7e578c32ad16106b7116c318650df64595eab16e5598630cab458ab57a84da12347b0c48e0e50d2356aac31bfcf32124228450b0c55849a8586a326672202a34143ece3211211c5014c943395b845aac485f6b70e280b0e0e9d091c1c28e2e91b2e1a41d3a0f2cb7f899247071f6222fba8a8d5626443c1c90ab42867e2acff3ca8d86a90ff20ec320a7d86d50adc3c91699908ff09fbecff51b0d5241c82823cd2a15183cc3c90bee0ec30879f65d5087da2ea15189ca860ab74ec0c5690f1fefb65a22445860e290ab51155843436bfd070f051d0e2e45aac10f3fea2a3388ff8889d90bed6e1fead28c23cda4e8f23fd5a23c9d3fd46c30529e445afd5a21ec33ed46ab05d368919f65d4e8619b461a729d51add424444a494bfdf6cb0792855a1fea151b0c50a021f66d88aad53151f687891bec8693b0f20a11f0f50ab67223e226584b9f65f89d5097c4689d4361e4349d7d97e7132e0e274832342760a4350646a6443ce647871414a34ea856e0714ec3c49df6484a12965fa427187ab47d85ba749196e8d079508bf38ab61f390a32fd1b112462851124250c8eb61464861ea5ab72b22f3307928cee234c72338c1d5709)
(k 9 14 0x58a8c5096e56cbc54c442c45088558d6cbe1414c6971f21b330fa4e91b5b38c1c15258c8d5621ab12469988558895ccd52ab87b2c2ae5e43cab41441a84b15b8b12fc8f162ab888b727cab156a921e55d1155ac5970b0cb2527b918cb859261298395a65c8c8395a65ccc58a8d3e247051422853b295b9294bc4ec851113aa12c59e162852523c9c4a0a0a54923469433924251942b7142588a325f5348c86ccce3071215488558b2c589523689746c4556fb0818aa124e89f33c13aa167a8c5090513751a86122744ea84143379499e82a05f6b79c8b1038ac6128d202a119f0f22ebf19e0b79493d8b8a167c85022dc5165290c5ccf4ebee0e425211cc8f09f20a7dadccf90a04429064f447d34f222e632051ab16588e93a9345d0b3fcb111d274a191a324257e26e652049d7da7c204659b9fe143379e8bf194fa8e93ac315b4dcff115409ff4328d7e1027928c20516bf61ab42fe2e2469b5884cc3c58bed2628ca1116bf2da48ce61c4ca162519c6524ebed3e28c58946970e2276030f24251894a8cbe2c494a8ce2fb0fa26d022d6a9c7d1743d16bf61c1c3c94628e2e859fe2422522be2f2140bec7da8d3e25c4a52ea3246205f61cc8129a9ebfe1e796189921691a2e3fe3aa6c3c6189e9953efb58b2d5303))))
(br 88
(br 99
(k 9 14 0x10745c4baac13f1b8b9270310755888cec90a231751bec83893126a541e420e6ab23d6a84b2c5a9523d82a63a96c0441c650a243331cd5a1522ae2a7d1224650a4b5528ac5c2862a464792a52ea751882a528cc6e062431b1338a84b4e33390c1c15b3390a2b111128ca524fd1588a0c4a6364a65a2943dcfc3dc6c55adb079089fc845488da4c449f9528dca62aa37d88aced1729c22a831be2e2354e1528acec42a2a54c5d270f13e41d2620e9340e5b0509390844c850a485198a87d54aac4a6364a65a20c9da0e9fa8e4223294d0c46d435592d9d88d94a8e2afb14eb565bfc29c4bc050a4b51522a4d63612f4756535a1c255a2a4b50a938c550183854ad2b50568af46cce931515b098892d0e2a08fa8b94f1542507498f740d052acfb14e55926529130f23222f193ed222ac8f29ca524c2954f033ccb4559f6a92322669f0e6af7d8a955c544565e7fa1e0f631a455e1ed4e40c98a22891531547ad4488b54792623c9124e2a4d4931f45d444ad44c25970b)
(br 84
(k 8 15 0x48ca58d94d65c3c2fe3665c0c485961c5294045ab2c133297d97f1b818ab24699097295233890a25d234c8972fc91a66031b236558ab80c1c43d194184ca6d6a22556cb7bc747b9092d44756a99086a5d32c31ee84aae368388786f22aa6a3d6b031154293243cb5a6bdc91a7a40d5948c91cd65b0965c2c51a36475962d48e8999ea5323061a5d3228c4ba66532d133190998c846e2e4cc848a913295ab2e06246ab242c327695956a30a4c8e428c880a8c4d6464ba6495a6aab96843a8c4ad6a61aac29ea3c852e12e5593662998ec6c10ac32663223b315a88f0c390a2556cb7bbfc22497618c3a6826d1b32d873f8e88a9f6120cb9fa42c31562acb5659f626e25e9bbec97a46abaa9330c73726f3b5ac8465cfd871d0c35aa3227f517dc35ef11)
(k 9 14 0xff244858ca532d23294c540ad8cbfd0a20b2d1f4ad488ff3cc85092224a65a8a83edfe3ee0a91232851fe7990a130d2040ff4ca5c4caacfb428972fc4164288bed2241d1115a88c150b84a7c445f68588524596454853ec42aaccb408ab24245622fb4f82149165b3d1142c434e21f6221967db3c39a364d5570b42a7e12485092130b33d0708d2364669a8348867c6467ca5f646ccf41612b7212455092463287884c3481049488918c879245f7296784fc260acb81abc8895e2bd6e2224d16e834d923424f70ff99a47072471b0d3115591b444b73fd4628d1b082c66368387da144853244a5e22f7618919fe67a651910537867a65fe414cf3fe3288bdc67c259620e4651eab08f5592ec3099c655e4661acb10712f115591122297618a70f667a3d96f74089491b2de0a12f2188bec2de930b23688884a3c7fa3686a65364445463284a14202774ba655641511095aae3246d32ff51bdd3e10c42438ca60a7b1068933c2be0a8599e4b4af29286902c333e534d047881579ee4620413533234f929425215b89f2644a4e63bade160ba4c89f51c85fe23ca325c3d8ff4b9349488f25e427112e4a45fa9e9991c044a52e8161c6c40646949210a325ce32912d4a647012058707024a1e9b2528f91891a1e8f12324a1eaf8589fa6c3784928c3fa66468f61837a468f6788924687a65192424fe1a264869253651ca5fe4a4a68734694d48a6c3fce6414ff3f88690c39cb50967a656e4a4cf2428ca52485194a59ea740b2e06b5)))
(br 84
(br 97
(br 136
(k 9 14 0x28546ff48d1910e29546fb2fc2ac997d8b52fd5b0908d944a190852aad465f88126422d973d07305f45a055a9ea1c27f3732e7a4ca8c4592e2b5024c91b264458fa22d5a819fafc9e9154fc998ec856b0f11b8c8bb17e2065e4ae2a2fd4b1b043c365e9490d0a532ca5462641fd32bf132a30e625ca140a1e373f7d88b45c4c94a4bcfc4c85f25ca5339973d08a92e819f817d1633a04ab0994bc6e7a8727e2acda4fd2e236652ad4aa3025d3252c6e7ebf87bf45290a0a12d6528156907144b54c8990ab2661e7fc8445840916ad9495629d332f3584f61e81115409f641e5e10d40bee7e4754d0be53cf61e851f68389e9461e994387d4348690d4090d28a147d88d9450242d0745ab4a28459070f9f8512d642995f886cfc86957070898d9570f29a94956ff07d4ba642ac4ce6eff3ea9546d306d3e9514563a569fa2066e2944b96a5fd348726636265fe22a5a93252c744b9555a60e5a54a7d1230652d50228c3e9a32e7a6d3f5561973d16a429971d20e91a76ad3f47e9235aa64144819d932554fd55a96424644da7665c3c8e93b56b4d2313b569fafb29a999f61a68b2eccb3eea621c8c96a3ecca9991cdc5a90f9989969bfe7e194528db690a332afc9da9a534d24cad45aad2d3097296361124ba1e671913b1fa994b921839215292f14e69a1d3b9fbee1af7)
(br 142
(k 9 16 0x4fd6121f395450250a62f70812261e8185126491aa29ca05eead21e819ee17d321853952a8c4088181825ca33112e7fa6422662a510398a7e817bb2c7b9033ddfe4c8f740899256ff0ce659ee814b840a0ccb52bf44487ba06519192e1ef232243dce29712e9a8977f8ad9c6471b5191b3fc879f6891fea1a3723568ad1a646dee7115a389237b87169d6e0e236971270710714b53d469796bfdfa28450bdcd32464bad43c9422fc91a6ea122afb7b828c8c97c55a64bc91c6c69a369f08a8b5aab47b9a6428f70bed3216b61dcfb38c1c1ef077dbf4818fb09e7faadee3dc7ea5d6acb40854c7722d56f725ad327238a8c25c38aadeecb1fe1e5f60fa5f20c2ac8a710ff3eb2e5afd5290326b0f15646d7e32d6aff1ee878cb46e0634c95bf41d6d252cfb2d6b71b7fa5c46e067b9a67e89d3f4f243c87a0620dfb4f04d8dbdccb96a941678dbddfe46ccb236f78784f97e7fc6e07231ee34cf7388ff0ff7da5c7baac919feb51ee81afc38b4eb625c42916b565c1d33210bf81921699ee484284b590b4cf7408f75285f2069724669c1c819eea55182ad4a40bdd9617d070bf81a5c4ba32811463de325589719ca35fa95fa12341e5af70975191b7b97f0317e5a91b40cff4b8f75290316a97bde4648cd383c845f9034b87bafd4a83bf53301)
(k 9 13 0x25d7f0317e7fb4cf71ee509311b47fa4645bdd7e2fd09485a6ad28c3fdeecb196699fe848f734e030712324e6216af743d023f62e206879ee7ea04819a64b4ad435ee7ecc5fe25d2f2fd233fd178087b9943fdef192ac7bafc818652fdef231561ff214057e0ca17eff96c05a7071a67ba12808f740496a0e8dc85fe979aa645f9ee12d9aa1af7979463fdfa28c7fbf4868ab102837fbdd9640c5f956fd0715189d25e8dcb5323dd96ff9092d40c4b53265bdc32ca320e45e36bf818a332def4d17e4662efd80a942462d4bf83a66121023c97ead12d4853223681237215688dc850151bfda61073c90790a641fe4fc6d074091b41e42ad07f3fcf2cb12125b0141d322048aa0e8b56afc5f85fc1d322fd4a32dfea38184cd1c7da4c8c9f6811217d83f9c4a35fa942957f0b0754b8815a88391b4b9d438996a5968792fc528eaa32848189728636818cbfdfb29)))
(k 9 17 0x32c83c0465a0f21424839461a72128d965692d19651c64fb7e90334d090809f4a78da0669a8c84b2cad22efd3aca43dd967e8712b42249723ce24295b1b32c69c1c4ce5afd1fa41cfd50907214ad3f56a819085f14697117838a332cf73f4be690f7659fa8180c7448d023dcfd988f7808d31a7351ee69a7c0a3a5c6dfa48dee2369741da71d90a64639fa698fd132d30fb7e9a72f22a878c73f5f69191d6996b21358bb1f65ab1c54e36fd10a2d50947932d3438c7424fd34c2f8b5369a4699fa995184bc6c99c2c8abed2334d7e46d0b34c992425192169ad4858adc85a7337bc44087aad06f710696c6d323ec8d9ee99518bb40cfb28c819473710240cbb48a0dfa264fd07d9ada72f1157d932a308f69891419354ad56f76581c5a73345cfb0fa8b9f60e31d0fa7dca5471b051bed8e3ec7169c1c21ed38e84ea5b350bf20d7629ea3bdd561e52d69c7636146ab2324e9333ed233dd299688da96a79f6a9cb63ad397a648c97e25cbf8188eaa6bf5d899c7556fd1a61fb1d55863d84fd8b82ecf787c744b55d978a7c3e3ad34c851b1c51837cbd1d4993ed37db2e422ed0323c2edee99176117a69f4998da8c81851a5f4d878ab15396a65eecb3f60223a3d1b5150cb878a37db1c6593228cab99bdc4544357e7b91d90da66623b21455f6d317e1ef69878bb32e327dbf622a5))
(br 128
(k 8 15 0x33cc316e67851bdcd33f586a1014b054eb0dee33c23b077ea1e4cd23184977bb0d6a41d0b2dc83a3a91b0cff5d8a9a17073fc3fe0ec369a642fca1618cf2aca119681578cf2acc319e618c348ccf878c333dfa990993f59e2bd0f5588b46d0f61a056a1093f586a10c37ea6577172160995a8b58bb0d0b7e820a9d2d532ab08392e4750590a744ed1b4bad532c37b84cb0d0b25a90bfda69f1351fa908fd5f947290f24e96a46440ca5fb1d0bb28cf212e5fa2ea30bf8eb4dfa121698fd5fc753a41d232669688fbf40ba8b206971b9887ba5a29e7727e431b91823e43470bfaea5b3b83c756a99618810bf4c94329065c65023f4b7242cb28ca194abc1964f8a5c85168f4c9021967ea042fca32365a4863a08145d2dfa9994ad59f0317e5a9110bfa9c6d7685a06659a6508839a645e36ff42d56c7)
(br 132
(k 9 16 0x1111f698869cbd2e91c84579a645c95a5d235aa7cc71465797663a845f903509032ed322eca3083ad4bb4cc848d95e3ed469f8890b1769fa47171f62449d2470b57a7c2349d1b53148ec2569299c89a8da8d11a5fc8e362750b23426c46d0647d479b9ed0b579b45aa7d422464c69290ad5330382adc1fa5d23529176ab88a0a1152ea0ab520abb8b89720b1b3dc2b66a0ab42cd52188b4d3e4a45a96e2fc8f47d4648c9ead63705818b534cbb05fa1a90ad6522d45aa85314860b031ee2431b81897a1e8925e161074291b41e06b511283aee2e2ecd32d48d10f50956699075aab4fd16a5dc5e228b1314866a4860a24688bdd4622497699032072308b8187388c1c46c90c8e0a3f622975aa7d32c322e7da1615e7ea22fb32d3e28d0732d2916e4a46951c160605ab0cfb9095b111863ec88aad5e9f045a8c8f828a341e53035088b24688a7c7b9963dd3e81a8c3dd565198648c4b94729445961465bb2e06266cb40d0b0c3859217d87dc1c90b2e072910b3edfb114584cdf641cfb81ca4286b30b01cd2f2f619561c547232468587ec85f7114fad532cf)
(k 9 16 0x7ec5c69a7c6785ac148299e414daa35bc0c7fb1c3f62e15661bdc858fd7fb4d3e3f51b63829a1b50baec156a20ab520abb28e2eb71059c93541636c381cdc67a5e3fcc38d882947035b86392128e06ff7ea9c33c5ab0dee7e80c682957394661e3fcab7b9fac35d85a855a2529369fac369861bf47eaee2e484af1f64855661bdc2d4fd4d47e8db2161b4d3e20a7ba42bb1215d90651becd31214288dc5ca77eaad8e18721046cfb2fafccf2ee1a48867986850ab61aee42f712290b4c18667d24818b841c9761861a2cf767974458c37b841d16c369ab410af7618c32acff11ef76787db3c42b0cd34fc764223705146658837db3c318fb9f90a1dc90a2c9988fa368a9098c9d9964bd217dcfd2e515215db0e1ab509f9eecf7d91b43c17c67a0d0af70fb9fa365255b7ba5d8621e0caa57d8854bb0d465d9a6041bdd9efb21e46d2e43c25e5e9cbedeec334d023eca3242bb34c3d8d352869bdc5ac852ec305ac35ee85899a532104b99c932fe670d7db3d161ef0b0f767bec3dd9e17f1b23690bdd2ec31ee8d8b77da8c48586d34fbf53311))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H4_R1.H3 :=
  fun r h108 hp hmid  h3 h15 =>
    OMA.W315FirstRed.closed_to 122 (by decide) [] [] (by decide) OMA.W315FirstRed.r_bits122 OMA.W315FirstRed.b_bits122
      OMA.W315FirstRed.closed122 r h108 hp hmid
      (fun q hq => by cases hq)
      (fun q hq => by cases hq) h3 h15
