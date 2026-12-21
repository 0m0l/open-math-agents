import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H2_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H2.R1.H1.R1.H2`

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

def rootR113 : Nat := 0x21000400000000000000000000000
def rootB113 : Nat := 0x200000000000000000000000001e400000000000000000000000000

lemma r_bits113 : ∀ x : Fin 218, Bit rootR113 x.val → x.val = 108 ∨ x.val = 113 ∨ x.val ∈ ([94] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits113 : ∀ x : Fin 218, Bit rootB113 x.val → (108 < x.val ∧ x.val < 113) ∨ x.val = 217 ∨ x.val ∈ ([106] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed113 : ClosedState 218 (rootR113, rootB113) :=
(br 127
(br 96
(br 83
(br 100
(k 8 13 0xfb0110e0bb43a27011165dc64fa1fc8b56a940ce9b939331f3273981c4fb010fb195da541ef1915645936ad266939ef015287bc056b1d23a49c9b4444dc7512e525a2b9f254cf9a186728c79a0ebb1e6a19ce4e0e72707fa18a31ce4f4956889a5e569c66210e712642e90e890ac9c68628cbb0acd0e927393a5602224978671fea6478e7117537da5633150a32a626cab2ee5e872a89915a871367d17644c4da8e664844ca8e4e2adee11639cccf72ec52d235d9561ddf727979968a11438cc44c9544d902449a62a22cf713652c8b34902a35a8102a319d365d95c26cde26cbb4387d9cc43a6cbbb6cbc4cca34d851a6e4e1233ee4ef910e3bcdf2f39897a1d774506722e063e43ecaf2f39847a0e5709b3bcaf2f5d9f52b0d)
(br 90
(k 8 12 0x35c40cae58c648784d9570f979333dc4bd170f73c0425258c65d21cc3e94b531713e85d52cbc308e6e73e6032d112588890ae7d7483ec9322e5e485f27d12149cae49cef4d65e8980b943c82dcf34b28cfa68a324cc4d8ab0631deaa9b97bdc26c933ea8e031d08521e7d4d919458809f44be328b2e90f35c6bc64879aed13c83ec6426cde49c05460b6459fcef0d72d9f6465166312f28657ac82cc05f29b4ac5422dae1377135d310554a87d74946570fa4289aba51652d4669a98af0b655a56672e3010694594d2543bbdd370f0f74d916d7978790b29510a6924e5b8ce4b539809f5f2039dc51e710ab93a329199c096714587d4dc3c4db5d622065b3acab22c47912499334d8aaa9eada6e5ef7021f4325a2ce216c6718536b10e23e85b08123c8b259c41fd3a4792659a5a8e3b0d)
(br 115
(k 7 12 0x3e44a90f44d4b010e625577190528a34aaee322bc45ccc16cab74bdc4588729485558a9cbd770f0aa1770f3dd4b1980cd4688999335da1ca3296216561575597bde02294850777b89fa14feab22c28e6abb74c74177493a452cc61e0f2ad112559165dba63a3dc51c0c5192abb8cbf415625576ef15a1bd2afdaa8779f4ad1de9596856d242ecfa56cc4f211651cfcd71170f25e51aee3315)
(k 9 15 0x25e931ca7e8d73954f1314665e454e5a1b0e965b286eb1ca4366a0d3557e89a8718ec650a434e54d4aa9ca58a6afd819494c4fd464688d3358aa2c464a58e893cbe1a1e618e5f278a8f32622a68786cbe6abb25a28cb10c656a1e7986a2a4841cd2b2d12b0d13f51c54889ca4845dd14b128e1a654d82c643550c34a95551c54b48952c6ab0d20286946589d245497c35014acb4809ca28a51963430a39f8ee12a7331cbe1a65018eab21728ad1c425576638a8a325ebb21e2aa4c3997663869e64e14d57c9c49d2a30cb14bd0b0f25e518634aaec205461cd620ce3cc9c5264e579cc31aed2a1ccbb52cb4618bba9c5632fb2028c8871e4c311669868f71e45da1dfa1e43ccad2edfa162672b4bb869968a1a2748bb8ca0468a743cab42ed0e404438f245c34d20fe435ee5da2586589966a1193f8d2890bb4495a871a22ecc34495a798a8e923a810fe2ec9b1fd861e4e98ea25ca4441372172843d562a0674dd563aad2d20d2f723a32a1eab012422ab219a9695554327e9b8eba41774575a4e2ed019985bccd278e92f08f22cd250d0e619c4618771463a7f05b978ce5acee9b8789b7dc34588f713186a2b0f2ed86176711ee819641dd3f7ba069b0e97bb0e3b194281b6aad12b4791160f3434b4fe4751568822c7f969760243cbb8ccbc2161e478fe4d4fd465162028ca2d77131553f8aacd4aac76028cbdc8c88cce4bb1a43b82c9de328510a39576798eba54aab))))
(br 74
(k 9 17 0x10721ab120e7f10f86a1c4352d4548b8790d4548ac3df60969bc8d8fbf47c86f46c54468871be661bdf70d69911404459f7151170d64896c041ce6696aae2529692199a477d3ecce4e5214a60e43c7716d8795c879a66f97c34ac8ee4bcde5651b155ab5c48a0221a80985153f886a2afb086bee4e41e2a6f478fd149464de4ecfb1573a8c4066a8a9fa10d5a84f87a6c435155aa2dae39c3ccd74dad4fe216b511995b9c8aa1afb1fc73a2c2d4792151545c3d1ec30676991a3ec46b4d361ae8d0f92528d6bb4cc914a4c91546586e73f8a308c9cd1ab1478fd4649a91f465fa6525a8ba324648bc3562d33244344368a71459a23f5190fb0d58a350ebb176434d18a84069695a0e25e777b976c32b2176fd2b3158f8c315a5dd161a06741d770d0612662b013ec8c21a8acccc32a886c54fb0f4690b444e924e838a532c6449cde0e6491851b010f24690143c404ca46d5cee2b4bb838a8a972d0731dd1a544f2535073795446929534a6c84ab550ca2ed1a4bd4d37d164f0d033d55072aaf3938f341e322caac8f938c9d19232a4c2cf228679d9c80cdd0714590ab20772750ece466a66714979a027746c55f608d9991923586464a191e6568c0417719748fb1bca51f6032d21687895976c38cbf46882ecf26b23e921bc3ea3602404bb30c80a1ed18c8a5bbc8d1fa22e326faa92742d197dc55ce3cc7bc644790facc04465d280cb449c464df393387d808f71dc3bce41dd372787c3491a6e5661e515e60fa7da875980c556aaf)
(br 86
(k 9 15 0x16274cccd1339170f12145bec2164240c8b43b2425ed17b846c851309ac05a2f747838c84689fa1c61af721ab16bb4c4588b45cfe1013a8de8aa2cfb47a8c4d87e99c4350199a93571a2a494926b0199cbc404fd459273f5a30743868a6a8724e8f1131bd1e4bc8f43a361e26e9b0a6a428d80a3df625e6315c6f162484a99172f37a6c3c9136b9fc406428988aa1a80c84de8f6981d2fd52a2c3e8fd45a1c455de468fe1f50ea373aec3f4798390e21e6626c43a2cd18788a9acbb11ed123a11b019a9fa08fa4a62792362a8b739151224787149c9c3287322cf30b07112172a2b3737a6c80945868e90e65da4f21729210a6c061aa38aa35f6af01d31d23a42a8b0d7bc5c11b1d455ced13f92720680bdc73a2c5187f2361e44cef96c5c8a92d4552780bec075809a6420fe8d749213bcf2d14783a8869e4be42c8d328f9475353f446c5432a2a4cd0b0d38a2c5893343d03a18b11ef0d4064e3aca3778a319c2f8ca8b10a8a94d1b170aa348da32893c548b9de8f3c88ea1b5524e5dd144361e19e4e1fa65155773546b450eab)
(br 77
(k 9 17 0xbb176d70398e5454cf3320286aecfa1770d1d65dc048090d40576873dd323a4f728a9aaeda2b70f780abc2ed15579ae2dda23dcbb61c645d874a1ab16b87b9d33357c3c5d846c0480c345dd148c9014689391b0151c5419438a3642235d224ee91573281dc9f5746c8602e5579212c5aefb0ce21a812255e19c7720274adc4360687308853a480a6e234ce16274a34eeaf7d88799c748678ca02f76188d2324e843c3d1b35040e32871fe3aa523a404b721d125291348c55a2ab226779127e8779f62a242d721cb13ee3211a32a1cd71ae439f428cf71468b1f51e2155547445c3cbb438b16bccc6bbee1a0fb34a347d11a3ec34850de4593335147158089aa2a4648d43aac8a88ca1e3a475156ba95a2d3089adcfa16e7d72a2a3ee3249c5b92343ccc9388735e66a50fb2d2b2226aa2349926c56021f451a6445a743e8993ed270ef97a2644d473332d1428cde459f64cc561ac91133e841c9eaf35c1a55e5b9f6421f46b9c48396f131378ea8e2a21e1f63a26e7d6ba27156891328e322c4a33dc8e992b716216ea311eb13dc678e8a999ca194b97bde1e23ab76485741d1d25ef723a3e91eb16b9c41c63a578c94756e1a4716b843ce2af11a2af033eb5d6207197c75ef5b0b169992ef21e649ee3256f138688d2144790a6515e5b9ae7d08d6988ea7e9b99d5e2bd6e47436c3c6f6ba2487956698aca355e27eaf5b88798dae712ae2be0e145570c6af3b8775bc4c4c86f23a714689badc6f3ea8c2343fb0ca592352e7e4650d3bcbe6a48d334dc6bcfca58484fb553ba7f2f8ebde0221f0d1cab72461f5ca43e5a4d63216d57c3c87a462e34b25297c3edad7869c49692d879cb1317198a428687d968939af0b1ef1308d5b9af239ac05d2b5)
(br 71
(k 9 16 0x8b899d2e7256739f64590b22e1eb10711d301939154650d4061e39c6ba034b21a13e030f45ad4265922167308acc50d46472ba6067b96d6a0f735a948aa029973880c2c3e9a2a511580a65a6b71ca405a658aec24e5d8bb22e2a7987874d7c44ce980939454f78c96c868ea1c63a3a5ca44c93ba4f780d2c45c3d6a3a45296a3dd3316a46d2c5296b278e9279ac043bcfa8c9a22966b26a8b80c55ce4549391b0d22a729c486a4274c05f6af0de3e88cc5d920e277a024e5153de325b0e2778751c6034b5a89ca2a80a2c748ef0ea8b80ad5ce1d286d24749ca8a8bb869c48c8abad6162d61a7287109e8d8ac05f6475150fa5a9f7190fa4588ab25f65ac343491a3e8279f51d3a88b9a827a4f2d24f1d5a8459f62b0169a8c8ba3a0d489d548b9433c9362a7e88b90f5b3bc61c4e22474b139d173ecb5165389178989399d175db0e3230c7da447d9867125e618d2448c345cfb1f68b9352243d1b15116163392ee2e48457cbcbb7d93949c8baed866508b998f71ef0f8b8912edf621e6744d868506758a2644cef0c6968a324eb1339c55eb58690d4755923b1727e39e962d4a3396722d60621cb75d97c5da8a2a85db0cea46461c744590f8b9870d429194b50d5a9c445d1622caf2ed861d50d4b4e55ac4dd249c48a3a34b4c2361e8cc5c2168e4662e2967529452cd515215ce8b0859088d5190b4b5d2fb24e4cd0f89827a364252d332edd2c30ea4c51d4684f266e9619354b5154743dcda429654ab58090b0ea48bf438c7515434338e2455de23b27456023f51d4550d3ccbc6994b87877abc1561ad3939175d852c750d3be065562a87086994b51d5120cf0d4685ac34e21a48ea36032121e819761548e9d4b538ba5a2ab)
(k 9 13 0x434d3064ade1a990c345926475d22dcbb80a944368a2aad321e5d9e62a11d43add4a22afb1325288b0ce990f2918ab9c44c8aa3b0149ad55e1ce5283f5af4b69adc465164c88abed22af05b91d57a1c8ca2d4a23aa526a698d393a1d3a3ac0eb1d699d6878b51d7351ed2c434f243c9d1aab3bb447b91526a8a9cc4550ebb39c7e8bb8ab4c86a2ac92d56e099399ce649176996ab74e86193745c543cbec2323ca2e2ae71ce03b5da1d1a3dd6a9922a46937404711153c9d28d7d8e90da4d51d7b95574c048391942c8e4ad6f135aa4d5e09d22cd2619dc1b4688b57bc74d2203354542ee5ea1c7486935809caf76190d454e5489fc8691d748d310d3a56a2eda27f348d11fd22b71ee3443a4d23a4c2b53f8472dcfb1552d48e5bb45264bce939d162aa86c746923a88a1a93a2ac33eceeaf08d8182ed6e298bb86a3486c762e47486a3b552228685dd563b451762bcbb3acd51568a1d5689))))))
(br 131
(br 105
(br 91
(k 8 13 0x14a5ca1c54a0ca3126518a33f9610e55ccc48aa5b0115251c849e28c89cb45d8d6529471d11a54947219f8bb11ead0d623cb641aa418d5388a94a3999f45295a2e449ab5d7170d72ec23577154488527a90b945d8989fc8544c544cd3f90a468ec16020f27f24c23a795da0c7e85dc8501728bb2bc7911a7f8a9ad5a99082a0c934489088398a030b13f234fa4caed1eb50ad10a9910ea5359214349cbf421d4a555324fd2f13256d2d27158590513f47ab4515fa1173cc752f8a92f2433f82a6576d1)
(br 87
(k 9 14 0x1d65da1c5691e630c510f054892a25463569460ea4499d36611531c4ad35880a544360a91758b10ee4144ad5451a9a8c3b9159f9154149e88d5a662e5a99c4486a69fab5366f22a2ed124144860a8aaed2a1ac5dbf42355590b945564244e63155685348d556424853d91b9421d1b152b24fe42236468ec1602991210e30d4c41c4e54767f01858256730d4c501758434d273ce4e513904b54e727186a32b10692c63215b33ce456ce31d86c84588589c5061f4991c63a0d2589c5cb3109990a4609e712663b014dad427271414499225693247c744a91e4c95b15358aac844c6969fa730d0959cbf49baa624c8f264ada58939fc5616484314e24c96b4b4e44e4e30d056cbd260f2ad4a969554794cc55d621c43a541398ad2cc643a648f5db4443428d0268c569a8891109688a33050c25487193c35225d92d13d9088d42e7e11b2111b31a9c540611e4df214a9532173f41c355a2631511211a716289308d419bd5a0d29b27e935cc85cafb)
(k 9 16 0x10ea908754a3c8087f90ab480a624050e851534fc776b872a0a712a652a150e10580a3c19272be480a0b5347882c04a542a1cfa2b49d37ccc2727297254a1ce221a2e662808b922b01ae8b94350199a1d0a242809446f20a908e280d4d1e242d711398889c5602e72c55a8b0c9395523950a242ad21a2c6322a6428a9c5ae1c441512868e34947bec45889314953f88aa2c7f5684051e6b9ac455928712148e0305548e5415629901a52b3986895416323e4e59888944c475ce434948de4f255ae712664244c95071265ae48496c751f058080cf0d7389f867a29531de730d6b9c562b5093d4d33378b50435194056a774d9be96131a9c5c9924c8e9dc314a5cc62a88a0245e1a6f759012b421b211015ac56a69b2428081f64280a6d6a3b880838bf50d4055a6b1314056a9b37d2c5a8ef0b738a98999bcfa0c94761a8c9c41c63a15c6fa9c056a9b0ce1a602122ad12234c04ae8b101458932956b0b27e19249c8548c34ad2b8ad39526fb478294fa8b1654e6a652c8aa4353a7898ae4c5404aa9930d0c5434c23950120305203553e91152d4e669b115484fa458c5aec2c2431762bac8c84db248386888a43370c92465232622909c58a4151522a90b9572fb43a8c294c61f4ad0955692c0bf2fad9212944bcbe90ab66663459234cd361c44aa643e8890c6c525532a5063202e723516203154853248e2e2548d68ab4fe1c422f0d3890a951f21167586a2a7298a1f50aa92943148e9f2a5318a512ab18ba650e23a9921a459054c9214056aa90f23be5e8989b264d13ec8b90ab43ea1d1ebb)))
(br 93
(br 115
(k 9 15 0x25429e6258ab5f206a9529c5a94eb7162ad28ea7a961f69b29e8a464ef4a98a277295a9c61a26ca7146952333110d4da32b1748ad1c51948e032d1de4f89f264c333923262a730d3357831a1c4a98a9f10229662a730e5a266a5cc41c51da5a67492962634b91c3516fd14b8fa5e14efb25f6b9f8c59983ec343ec64c525e43495314cd9493312a4488d3898b3facd8502314779863ee530d25a4a8792968b56d244fdf7194889988b3f697490f2539468ccfc28cf2ac95928e66ef98853ced3316a26cfa28ef611a8b2d4a7af8554faa78ccfca58b529e5e1f52f0d63ed6666ef80c5419e7e2d44350a5aa0b3f0fb29cb538cb441532afa583e891d154f0d3a43a68a1fc671868b5a94b4060b6d5484c93e2d53628c9f26cfa1f43ec34e953d2c4fccd6e22c9784492a29d0b4d9fbee322a4af0993ee7e9b05151a71215f64c88d0992166e513ea7d8b21)
(br 100
(k 8 12 0x4aad48e9ca9907d1f2c55481c5f6c55184758b1718ae54ca1c1ca9fb1472a1c834c91727e9951890b14279059f9ca7d23a979ca991ca0fa80a0e7eb54dadc20a72aa4fa26c8d255191caa97d87295c8d1193890146b3409f31388ea9b5a8792423ee5e8ecfce54ca3c3c9311f50d21a95969317284aa328712d8c99c8a931969fe2e12a668f327202529010f3114acb447662e57789088f1c6334b1064ddac38902263153488296cfab705b19d1e4ec8ed2cfe4b105448e2475324a98e7ea72422169644442c85f622a29c8f96c044b6027d5483f90b0121a27f018281e6db4b729f452e2a4060a895b8e54cc9b8a7a5cb5de4841f4715a94e485f73f0710e2b5a5cb6321114c5324fdf71522f2d071949159892d394394fa6788ccc309323ec429853619c2166ee53ec858a9f)
(br 90
(k 9 15 0x43440c64d122a4ee5a8ec04a5cc4548a945899254fe1d27112d589ca48e42464fb9f99d36d71f6748262485d29b9f93177874c6516690fe28c80a42869f695334ce8d2589b03499a8d26e7e77a0c7491a8c9528b2ba9c4d92d13f908e280a6c41438d2e1a74897cb602a90834059a40537271461c51a14e4a9f50225a90a0c9525a4a51d9fa2e7158c644c62a4c48ec065a334b18cbbcae121a59f73f046c5480c767e4b5318bd7c1f34d476967dc9c296818e88e9c490c5d1a0be338e33f58c648a893a351d2c63226280a351d3e65aef2589b61a3c1e43a54e52cb51214b2d394346c699c5c99a96ef07d28ca5b29f229499b5a773f4185b0b67c91aa92651e13cef20274b943888520a74a24be1d3312d7212770141cfd36b71de4dd4b3f88a9c51613f8ca143887154a2c74a46174710e253a59fd4e067909f5010fa4651a589c4728458fe719681c5174b90ba53608d0fb9fa6e327799c7f4a9210e32d0d1a68751526d1e642136571318a9150972d8c90d4c5014663a5f38d2c388715481c6972d05712ce33f8cbed1e9f)
(br 125
(k 9 15 0x4649b116af2329888b18e42a710d909524364e48474cb6328f12d7ca1a4b48b3964218e4e14721628af1d32d8ca1c43871478ad29cc62bc8714658a3ca39214b696254719fa7c888e212a7131a9e3214a18e5e4f529147217ca1d8a7922a15a748ca4a8ad535ca82c8499c36da2c486be4c354896be4af4fc4550d3e4e55398e4e4852728ea5cb45949596ac4939639688510a204ce899fb0e328313615a7922a8b262e512111631c455b2d0ad225526718a3883165b1143488a4315242e55693c908c7274392d22a8c89b909e661cfc8a87d466421c49596c5d1e2548308ca1ac39fa3c2b48ca4671b3a1c56a2d5e0e30d11538c6422a6948c892473d5688b2aa7d8690519a34d36332121a5ad5f52e2a4bc8972cc44661b11538868674452a68db4454a2be4e2689332bd2d888710c326cce57d147d90b144bd2da594d214719fc653e8d)
(k 9 14 0x633bcd145c689271174b214429d2a55395c29434a154e68c746b84acb50e68ac49f8715793f5393f29c4aac51ec315e1c53e0711f489254c588cb62e44480a4238a227d22a4493e8f22b3110623a71446970d5388f27ea726e9f618a710a7ea7da210e62c344355f2711945919434c557c841f4a74056e21b4520295314e2484b10954594ef94055b2d262254b14c61a29da2fd07d1363e932c5908851c4ad15e8b1f66248602e591a346894e9084ca3c45d3e8913217d374fb4444a2e9f93ea75b8952944fe5290a6421e42a36287d31453a04479494aac43162e2972d4ce1b111123e86348d4e4a87d216320fa951464fd333762c849ba660fb1196899d2d37909172145663a1f642999fc0421d6e2963166e52c859fa7c4391ea7909497eb451a29c85264a309972a7e4fc26697210af86cceda9b20227f21869d2a918668a4230e7f1916222d3330e924cda2fd0c64b51d8b8d10911f602909a28d296266d71d9fadd0705)))))
(br 87
(br 125
(k 9 14 0x42d1909542cd18a90b0d251c9e1a10234c8515336334d4448592d8c92193ba4889114660a29654cb5278684652a465a25d0871bce28912d85a32a6ab228c9594c362a12786885a54a38ad35111a299aaa443a51196890b1450e669f91fb19c60a4b50507196c44254b538c644c9058c82d4e32d858309bc30a358b21a58869d282a0d5242cb93144492a991724a9a22c3218598a1a34d4a63224298d2c9d93d4b531a58959fc64244dec5b89c62a9f14562898a432d7c846c845492f62a162a5f32d8891148442e5a42e434b2a4519365386f28b214a9213453f41c9e1a34446a17110575062aa83b8d2e173113f8598a27f0b314f227f0b28ac546c862aad066d36428892344448e932d097d253f5ca33218292d4c416a2aa9546d364327314a68e249e43198abcc49e6248e0a4c62a102388ad1f4d230d2ca589f2b4b997830ba432ae67f0b2aa329371c430d151ac51064991e328564ca9b24c58a9c7495a83aa89b1d2935a9451d256a0c9346c9e42e5)
(br 90
(k 9 17 0x2329523c8c90d93a2a9322a7790d3a64e434869d22c59b2d21a98c5632832324667e9984067f198a886d84d111a7cc064e07780a548f23274a024c5014648aa1a809f2ef2596e8324298a02203277c9013463a23b2723b19a98b79fa4e965b0953b91e40480921455ce8f5187496c77a968f1d2892552628ccd3453113f8c9a298c84204b14790151ce46897480915988cd2c44fd2e1a7105c69721869cae941c2c4a8771bd463bd26434e91378ebbd06eb012ce31da5a4634436c04718a85d3a439d1e404a5c34e27493c1c61a4b602cd24238a6268c561627c79c1501101a5cb40caa34085d13e4f38868a046912d259c563391d244a02689624048ecb4e2cd08147881344ba12d0b404a1a5ef327ce3158ca2c20a73ce61a4144fc56322520fb79164a59ce719cc3449e52e90e993c65620339a47993e718ac644cd4b2dcd23091213e954c8a9a0aa59cf392971d38c3438a5a738611a49f13213c5b388c24b47d34b9696e9908e523c8e869729c48aa3a72c4c4e4fa3086f08352cd2379cf0d0de73d1d1d394e24ca8c7292339c4c8e738a3b4b86ac4909cae9988184fb2d47444ce49386190ba47489f1bc44e5a9ea428a944fa5c6622b6a593e3a7112182a2a8ea66029b)
(k 9 14 0x30c486ab3312a62be4aa81f4e256cb52b012624b6023149990b9415b55116e598bf4202718a9014a8889fa6525480c554e33466c851519a8b61827e9652e172d09e66952fd0a6d2d3e85c54549312c51114b889fb55328e952886d2d3b272388bb532362aa709fb351509558d6d1658d3f85b0ca599a49e1a22c9399b3b7e90b19b3b08fa694d2e8e34b8ab4507191018a85b5384049f3790715688314de5b0c5379ac5b8b1345fa83998912347ec8c17522245fa6f02ec56323a5fa8313e7993f4dc404e323468449ca48bf4df7b45838a349922a203152d719476bb3f10191a2a485234e462c54de13e54db474bf507334d89f2a438891c051146d0c3882e4e29f90c644062a406429910d96a425489fc0488b96860ba8691f218ca9c418a1d2522136a1d25624f4c539441c362208fa4a3602395011329f2a4b73164333106474418834fadcc54662a404628f29f20e42d1a584fccc978718e84f9c42353e9990d2c869d2a92dc8891547602454f343315d7052328588ccfc77d2c466763a438c04ada5a6c2b6968b5398624485cc48e8a998a644651d9fa9cc37e93920acd2a43090554a6c4c841d1c4aaab3f68c2c1a30b8089920a62b453e344eb4b9093726efd42c68cec859162653626cd19dd5c4d88bad931404988a380a9c8cb467626466b46173f098ab498a661609faccc5de2b49f3142564298c2cef68d2e2a0d645c145698a80931263557ec8c5b98b211063589f628c52b3317e89ca026b77c5666e7)))
(br 81
(k 9 17 0x791ca3cbac3c8b641cfce727e131486964fd219bb15922025773a6439d7239e7627e8d0e54cb25373310623ac51159bb25d71727e2787794b3cd3b9f9c49fa0c852f896a0ce5133aa92fa1aa7013bad4799ce0c242c7519484324e7415199090524280a62c9262e74662b531536484ed4d6b2725a4c4a9c359219d3f54e0b334d83cc9d1726280896a2b018291522b014348acc592455ce26240962833248aaab018ccfe7649d194fc77873bbe5a2d5ca0e7324b53492c7396a649dc4852d465065721a8aa3a16b1d4566290882a2a4b289bc5a91a5f9fa6c649ca274649e4e5a988ecc4649cb211d23e92145552a1a4e4747d8cc067e13134c64e516a73c05de5b0e94351a15d063cc25a0e3224d6a22aad73a2e964fc90d4c9fa533b23b4311d1632986929749152861c6971d9881c67f1d80ad5d622ae522e24e7e8d22290a2a9b25a829ca8a8c986aa44fe2a0953bb261b2724e9fc65f6a7)
(k 9 16 0x2164db24d10e9859264dad43c863669d211580901aa8d186b34e99d87292ac909f9a5d2b54da9c2a5f615afd73871484809a22032d388718ca34b51fa8ca0c1c62a4855221632fb0b5908ad1c5fa21632e79f874a0a5ac741c5d31920246a0a4ac547d827953535ac844052a4a5d24451503590e71b6c3488a55f7334d83a66e9f11e19a854fa0c389d29b8968b141a3c89906d78cad47e9061c48ccdc834f8836bc1490841a1466a72b12a63246515adb9c7e86baa56a0fd918de41a7e0a1d2d73f5cf336190d041c350b051ca888aaa161afb11a5a879c44799cb157dd0c22345454e57d9ce1f6b9434b6a8647c0441ba60a1d2675aaa43a60a73bf43353e13e8529627d9a58a3d0d10a52ba50613e214e980a344651e1c55f4661a5add2838284650b1d4053720c8a857234b18c9150e3194f9050e3158088513e718ed2d6a20a4ac05192a6a5cc44fc3412a54c05193e89f86a142163a418852a4fd4653ee90798ea2aad738630c7192428c9198aa7c4861a8aab5f73f53a2c808a982882a4285454a97d868a631516223a71a5c35013a4b08e588a02090cfe027d08ea733f388ce42c3494a3ae94d9011070d3a5524a480c76870513f4d90d5490d3a64e2228a911455214d99d3e45496c4454c855a2631510a93c85cafb5385cb951d2969f1227289f3962227ce5909214fe028d13a4f932414e52449d4db2498a02404e94dad56eeb)))))
(br 116
(br 117
(br 130
(k 9 13 0x4193e55cb729c538c34f53f390a927d7e5bb9646187391374f54ee52729aa7e2e2bcbf2a6a725296a7aa1a7c5797f2f879c495853ca52f87935139539a64616f3313f5ba86a78e92b0b729d772308d5396f17b0a048b92b26e33c3c389071d5782bc8ba1aac8d13348d769b4384396b4a51743045aad0394a3428a8791aa57e1f50f0a1a153933c8c4f5ca39672878ce272a39fc5c22c42aac8da1c754eb11475797e5b85793e558674d943539772d878c308dab99c55d3e4e952bf096bec9927d76872a24e52d524fe1fca629455cfe861773550ccea716a4c93e27f3346ade4629c29e669b1564d82ba711867eab53d0c29e7e2ec7326e66b78ec049a8a79f619d4e5ba7c72ccd0f9482e4c7430ee4f94e27d6f4b2ee5a0e29f1675788b0e29f5f99c7289d27aa95f8a1b0cfb4f9dc5d95650d015f854e8a9f2edf6870bf4cade5e2662a4eeaf0834b68ebf04fa35725fade5711)
(br 95
(k 8 12 0x18a9acdc628a726e8b9ad5449dca2658b0f123117559ac2c49e5a4b5312a5277295548d2785c0420c9fa292f2dd272a7459684fa567911a2b49f3cbeca1a0295cb414e8d264aa42d566a13e7d25e99877266f7a1a2c5492f4fb0c2048d969279892da1a9dcb110ea879214b53e10aa2a6454a168ba4843aa29aa3451aa4a3c2c2d5324e94727418938c6854d41166946912429274cd54b8ad60216a51d2d03214a909f39adc4188d519872753c3449cc54e821c9ab35568d0639a937859434dd1b5d458429dcb3a6e6708d3387142a7d862bca3147273345188d0f72898d3e854c8a30e546d0c55479a1cd4a19472707751872a5a3c9dc9f39add4f1d)
(k 9 16 0x22e405ee2e4ce9f15586885808cd2163aa71ca868a78e872a6472a749aaa602b70689e50e394a921a72a64314798ea1ad15787299c9391da19e449d214a61a50e3a334a1c352a4c54372a354f0f0e50a7344d2618c520caf46cd64222c8b986c504694d5e4396e890ee1dc3b913551e50e46b449a846a2c4699c7fa187f2ec795ba9e3a4d4a8b950b4048b84da1495339454cd0e1fcbb334a1a154e29d6f0d16e27d8613a87689350f25dadc9c88d9fd0d4f1d918a731488a5229e42e527a23642236530d0c58b88d0ce3bd54a5046d750ec56883951a214f34353c761e28c7f11a476868b04491ae52562220335112e53163a610ee1013ba249526e831fd860b78e9fd4f4b1161c4c32c61a8ece42341e4e29553b342dd4ebb96aac5794e27ca794833a6c43b1527a685db14e5978235caa70a39aa7e2e14e57b945395e5dcb60229c2e4a715e66a551a2869551457cbcbb4dcb4469624bd764bc5c92aa31454284492b475d99d3e1013bd9caa9762350e3bd5d5e22e6753cd622fb041d2c4dadc96a465d92a9f08d4197687887ca52d48d3ea73889b0fa41abc428e224693a14d24a4faa7588a19c4670e2af08d9484199e4e0ce8391a9da2044ade473514e9ea5b0f26a5b8a793846a9c5bcd64696c3602b5)))
(br 82
(k 9 14 0x15f3524673a1e30e32fd266266ab39d464fc73ccd761568511942a2c3eaee1f1d20620ca745cfb9a8c3216998d761aaca6c3c48c5b45a9a9ab9dfa1cb4b137558a373cfc73ccc2acfe5d8bb3c88f10ad710aa72ed162648f29c85916559dd5e72c3e3a5121e4dc4d97655c3c50e7e43c47c9e92e78e93343c29e8616f5d3eca44d8af3e855b5c87a26e7458ab26ebb22d4f398288310655b5ca9b9c7b91620c795d8bb40d56a713f50c5b535fac33ee3242ce715d558a1b0dfb191fa4652345e7f05b0a04578af3495b1573711655a9c6195e2ae1e81a0e7a26c4f8b795b9e6a2bce70af5b8c3106af73c9c5389d4d8a74590b22d5e23234cf457916479dd570f8e89b2bc4587f55845cf5294dc3c4654e5b89b2528b6bc0e0ad10d12263a22e9f8193d475031ca2328b29e3a45d3761bdd561e4aa956554f2e52969ea6e3149b9988b2ecf22bad155c761e4d45794e4fc3df62ec5b94e2ddcb2f14e4dd5ec317639453aee5e2dc8ba0c53a2e6f4fc0c9593e0a739cbc418f29f9ec3e0b1122e87a4e4c53d27afb21e8ba229e91107f42d0a5bc8eaaab27ab5728f727e998c37bc8c2be4efb39c7ba6630e2e4fc5b88957c9e16b59a94b4cc998c393b9e3a4bd2345c91a2f3f10e21c8f2bd5210aa72468ea1d3639c5dc756f330ab2eca92469b9e9172a49b9cc3e0b01)
(br 68
(br 152
(k 9 14 0x10aab2d4e706953bec73861a656a55d3f7daec22cd1329577d84be97554056aaf17e202b55b94e5d91157c9c5f8a7738d75aa2222e8b8cc0c998ab8795743d19579211867dc657622cbb2d4c5a68c515353ad457933256af398b53ed776534ab21866515e5dd1454e668b8af2ed86c588cb44d48555826e7396f55a5994688d19fb155e3142658ae718b2d5d89b176b71372fce757b1666116ab116af176751164e8a72ecab1ae53a6e7e850d145c8522e7f5595e25e47a1ce75db161f1d09b458b7116ab10f68abcca2669fc750aa295339c57c745da642ecaf55b458a17e42dce8b1174f29cd19abf45b5565aae29a9278b92f18a4d89b39d948b8af7d8af2ac9b5a94f4d8784bd3555c4c27d1653828a2ca7a6c3dfa18699aacacad493c5caa95db8acaa6c3e0214b57afc45846cdd5e29d76ab08d5384f9e4fd458a74d8af22c8f1844da15570f8e821d37579772d18623c8b998af939372aa46a9e06bf15e4d88d22d175592f22cab26c559368d53c3e22e5)
(br 159
(k 8 12 0x1139a91728b2382882ce61a3342ed6b4541633510e71caab07d4d9392ed4f058e85598653c763243486cb5191765787dabcb705b0a0491a1e828bb2a2693342ee4745073d656b39868ab39c8d0fd459433f55e2dd77054e63ad11199a9ca3cd0f2ece55a85bad419eaae526e2d5178ccd422e9616eb55dcb4d209b226bb62cb4e53e829d165785b9a4995dad42ee5a54aac5d95efba28a91169f031ad516a7145328831e68b5aabc4f9195383f8de31a9d6abb66862c3c2de6e53b9c73aaa8b85396ebb96aae3b2107d9a6aa9c891a67552d61a48c7d829050bbb28a72dcaf2dabb829f4b296acd9685aabc5a8fe4597644d234d95f590852ee668b9f6699a83f95e458c25d90aab065aaa6a5550ae706ba6d164cca1d755e0c2b75dc163b01)
(br 145
(k 8 11 0x3950154afc4d6024151d798cea709d5f89d16b0b12d5aa6d6e26c979868e9cd4f270539a49f1f60a5364229ccd21a9596b59968459a2ab10aa78ec3c55a42a29197e90196890c6434c066a2aca728aa68a7aac8499a6b018ebdc20b371fa4ce6ae72327e8b7c8434cce6aa74593526a8cbf449e8a16eb54ca670d14568c16a229c86d443ed0e255ce6b8b55b93553c84668d2257698ec065a16a4db5c80a7dcabb)
(k 9 16 0xab2fe222acbf8eb9480a1a888729a4cd90a3b550f710b3f53e3f5563ed3654a2cea4758a4dd2b23a4766eab23a7e9524451d57afc90bedca510d18fa1a80a2210f3ed5ee51f4cd908578d14eb14878ab9bb963a8d12b47e4230d4518a7d1ca2acbb62c762243d1d80cb42ec20d3e1eec31a5568b3a85db0c8ea0d8a071579a40deaf38b352b191274ace743ea25b48329ce76889399a5d9a63243d4b47c20c643499a2be1a52d0f1762edcf1f0af34c66da710b74c8a5c344c9368a0675fa64af66833afcb72ac96a6cd283047d2b30abd9a136d71e626e5a33abcd295036976cd16e298fb338fb5d9a6321f45b93b339a61aa790ad487a6a44c1eee789a2f358093340c2de673943c8086981c5e0a0ab7b96f2b2025dc9c3dc57ce6562ec5db0e4ee72aa5356b0f16e8795199c161a39440e0a3dcaf5fcd54588834ad495a4f454143ea0440e6a3e853c0d27a2c463215eb52fcfb24e49c5bcce9a24ec32aa1a69ab58c897d94a6ad61f0d12b879277d93318b3724e2d4fb859a6aa4dcfba2b945f88b15eab2d66e22cf72be324dca9c6449d7657bee8a1f66723254cfb5aa2c7d8b53ee32af66cd64208f6baac82a9c9b14e7397f270f2116ab39ec6415cabb0a65ba668c95306199e4f2b22d7e4cd35315ceaf0319fa8ca2d7e22d01739334dc4d472cbd174b1ca90ce4611ce9b911486aa8ca1556f72ba9ba66939ca1fb55415a24dcc507953a6ee588862cde42345059cc3e3b5b))))
(br 145
(br 40
(k 9 13 0x2dc49afc4296aa70774053616a9b539fc5492d0cf015a8935f84fc5c22e6896a6746885202b54db5d5641411b3f5450aab1520cf3f4287f13f4299d6a9b53c3c11a5b538959cc404d1469ad3e18610a5b53a34bf07d80ad5261c4a716a9311d3b919a88a8a160290a35562648ca42a914ea89a280829eab1d90a1480ad536f7041a022a4ce9b7387296af74f8395729f5586726472aa43b8a98bc3c1377eac63a27cb18c9352a6424f51d4d602f75f8a915a19b3f11af73391d3dde73521e79a024ce1ab51392a66629296d0c1c68673103392a61f05145b59559784b19aab9989e87d9cc151d87880cd48cc75ee8553a2c1cea946466838a14d33553848552d71ce7f1ce41adca2a6a5460aa74c856cb53f05a9c65e8b1fc485166725a266852668333b5c3e8e79a89fb9d0a19e0a214979f56aa71324fc27cb4fa39d02b74d83e90ac516e22cb716a4299dce9b0fa4c89aaa32142a9d3ebb)
(k 9 15 0xd145c4dad56e1628e9cd4f2714e41442a34b54d8d729c6896a344b5669172d552670b5539fd570f17e2742027f2a51a234e69916a935b84b068a74a9468f26b4f85b538d115242b0c4f91d5393a8d1358093326642b54dbdc8b88bce4a91fa469533343917152e70b18e8b5809ca344b54fbdd86434e50ab80d443393239d5b351ca86bf426e678295a4d60272aa450cfd10d58aa6ae50ca98bc3c4d6425c48d4d6024d63a47632f75f89f0f2ad20a5a91b0108d8299a42c74908b5236028c87912142a363af70f20cf053095208da4c151d3f50b0f0858e93539d2f26a42a36021e55a2acce11d4d50a8d79ccd4e8b085318b79f83fb5c58a1ca74a83ccbd1d0ca5a8f2e716f2b054a0dae0c58eb9d6e1e54f3f4c897963570b54d8fd56b9c408711a56a3ccf2a7458852ac3396e4cad48c96e794faec0b54eafc5aadc5aa9c2d54e7f93839afca723a33885152678287319d6a0cf55068cf60a8ea15ae9b8784cadc5fa4c5a9862fc80a34d69f046a14b52da9c475861498ea151a5aa6dee1ce9b0b92d5ee9f15a3f53a1845260ab120a7ea161e3f44fc642b4b19aa331d7bafc4644066a5a54927e5ad5f99d563a8d42935202cd5a88d21e731559987d87a160aa74583955a9910558a5e20c3790133ad5ae23a96a032f2aa2c66a5a99dce39c1a4fab55ba6c8e9191168ca166a22d6a23b49345530f28b25e5bcfe0aa71015a98a25ab553a7d766d))
(br 152
(k 9 16 0x4dc3c99a06116a787a343ee221772d1cf3f4cc4597623c67116854d8af2fe170f8e8d129c2c5762655e53c3c4d93e1953253b9c5791d10b0f45afdfb552068b9035388b94e27d4f45d17032baaf5f84d95b4f27e4652181a9cc373854a96af080d5d1e53aec5f94e5d95f277dcd42bda2344bb8789b27dce10f4faa49d2bd7ec515e1369f2c4792354e43c16e1e81a7461abc4766681829ed627d0a58bf61e8b5f84bc8d539272355f0f7db944654e535ca1ae25f4b57832a6c7da3d77212032711e5f8bb22d4e4dc0e6ab5155819ce2ee3215245d3aab1ce4faee1e2147daa54b0fb9fa96a316a8c9ce4fdf6bb49c53828d335522e7929e1af4b90a2e8b5f9ce45e321766ba2c34a7f195ac0e6a1163cafc29d0a52d76e718a5d9162aca1a2d7e73ccc275565f9761569d2ecea10b50d16bf1192be8d458e74da9c8caed0a1a24eaac13ee79faed8b0f8e899c7d1327e999771d24e29c8b4ce3abf042a668b266bb8eb9c2aa85538bb618851629d68c64116ad17e5da649d0bb689d40828b5f9761272f1176b53a16aa1a2ab2ed8b0f7e88b30c458e630a34474d258a745189b5d9197d9861cc45d4626e1ea91867daeeca7529a88d146190f5593311d27d5717518e730c9f5db14b2895c3cbb58a025345d9a642b59687914e9d0f28b26681a34153175188d4588f1e5772d08d2a5164cc99c74abc5d4605b9e53e16e53d2c53d551b1181afc8b83e91a511366990ad44fd278bbec27c7d93a5aa4c3f5434f93a2bafd589528b5f82a4e6fb0792350a50cb52356279a2c79a6d4e11e4f9e4a5a069d13e5aa343a91aa955c3dca5f)
(k 8 12 0x94c3c45e7a9691345e6b0103e9774b1370f047c9d5e5dbedca52c5b536bb2a65a22680d2c53cdce715557bee6b2108b2ed2d5a89f6288f16a7da6c25e714d885458af7d976a714ecd9ac6468842a2c7290a9b2ee1e14e2dc9b29e4226ca7809a3550c34d90153cd5cf1d2268ba321529b2ed2904dd865b1306ba2d4e4f9871709b6b9764fc66da13e8b13ebb2029b44d171364fc64fa26c2c4611628553a2c9cabc4daee3b05))))))
(br 126
(br 104
(br 105
(k 8 13 0x16e26d0b19087978b14292f6282c4ce8708d55b5c6b90e8f10e26e85588479e48597a7c21679568859e53eb72fcc45c9350f35510ec59895b15e4285dcd56f318984fbdc950c55565e2de27318fa241cc4a99c2567277579052547792a7723b37232f74f85d9314fa148ea4c4651d36d0c1ae32224b998a1a6743846922ab264ad27d6f2306bd0d37a289b1364f97c4dbbeaa18a4288d5bcc6262aa89cc427cbb4396f0d918d723c7513a23556652664de9602ca1d1a9b9789b9d563550ab3cb163af9067558954f89b25e1f2674aabc4bcf21e5194aa7e6e21e1e53f430713bc952e65e670ab1129fa1859314cf374389b10520a954589523cf2ab10e82856cbc8f3c8794aa7dae15a930ee4187956883aaa642630b3c94982a7d6f15)
(k 9 17 0x10d23a86cfd4e8b3dc4394e2ae8729c44cd643adc53a1a67a8aec215162eca73683354e8b16ef714ebb919132c458a7e6d0c519a51578b719d772314e254c35793f1541c644e5114d466a271d4493991889ce428d25198a82153ac31764fa16870ea42ac66208910b314552318cb626a42cc54313f1545a9c1cccd44a2aaf22a27c8f29e62c33c84d54e5da2486c8c27ca725e3388b26cbbaca1c53ac6aa1626bb0c4d916a72ee6b3146c3c4e63a44d3510e3cc744591d4bd5f11448794bcb1314174fe5d93a195163c92f2c4ce5f079176af5ba2662103aaa731f273130871e4fe4592757c443c8d71af45297554595557c75f215e3392a66d54669449891d628a49c5ae798a86721c454cd9fa9c539573388729c1ad1ab719ea2bb24e438a1ce4ee24c915b886a0cb9254ceaf9189ca223163a9aa252310d50c66d56724769315022a7945b5c455033ca1d5a1451e1224691540cf32f05f9aac4cf3187858d14c509f9e52f334b1aa98a6d14e1624ace41d4912565f273355e21ca72dc4a99d77231862e65e25f272e52213e9799d2b158caac14e8b2be9219aaf13653bde322a2055b5d1657d267f1d445122ed1f1ee57977374740daa727dee51555578675dc664635cbb28b371ae2ed2a1762555f2faac645d8bb9a8ab11d539564fa2caf2ee6e2bca720cab1569f99d262b05))
(br 97
(k 8 13 0x44c792fcc42051ea51ce7b9270939cbdd7e2f9c43dcb187a4619b0f465060b133a6ca715e8f738912348f14e855f913116bf14f2317ef9328ab0ab6b94f0f21ee71ce2ed4f231ee21453bddcef938c348791f1860a44df211f82a462a39c4891b1505da3e5a5f895d544595e5d91f2d73be61a123150739569147a9632951290af2eea3231ee5f91d73be4e25249188f96aac2963a8ab9c52c650244c3dc77a8a332317e4f95f1508339d0b47a952223282a0c7caacbf88847aac13e8523d562ecaf73cbc156bb6bc4c0ce9f11eab87838a455ebf98b1424dae1439fa154e13f311629b24614eb198cacce1af132263ccc42ca622adce1e495295af2b12b273f896a7227e3e19c9f8cc8c4650aa57b8f7087b9662d705fcc482a95ae8504d4851b61ebf9884d519abafc8ebde46262bf8a99d16b9)
(br 83
(k 9 17 0x294529f3131031514335e2a2aa45c8cf9588bf4b497a3a4b5f2207378ad5622ad06d294b622b494d8448671168591a2a8108299c45a1646b122b11aa84b6a24e5630f051a06a248d631d20a5fc545fa0a4154a2fcaac162b11a195120b1311621471a8c3c94a0b151ee40e0a40d2b87c45aeb912a3686d22515a19154780852591a6d82cfd156b9435549fb5c1559fa46658e88519d4308545b5d7250d4b5d4088f10a4aa0b2b1724f85fa163b03106a19036b91ea58895513f82a8a4aaab2358c644ad0f2ece243cbb4086722d6248ce721e8c9234bdce818a9272ec95afc38963230a312a51a5ebb3dce258b9df248c42c643dcd220cbb66b9c8109534923ac99a40d448c97f1144c343961e8c8f323d193e44582ea2d262ee5aab2362615e4d8714588f2dd2f5da3443c569438e9cb033f8ad10a7145827d1238cb576ab21e819762b51622cbb57b9d0e52c4990f979039d8e7085a189347c3e965b2662946116b97a1479ad649a87158785ac9342c3ce7818234ad27cbe448872e438a7e86225270f13e56b9e968b10a17cce25f270ca8a94b4b3f889cfd0f21e99a14a1a7e99c54528712b62a2948942d2d1624c728319372fd2d5b4319e06ab3c88d17c869334ee2ae75192b15b350b65591622d5a19ca32468793f0bf0faaa2d728508505f45ab61ee558810679276071d12f4ec3c44b944be1e2e4ce2149aaaa429ca893988324c4bd2639a255e25e8ea148d2aaf951cac428ceab0e545444c366618c38a7c47572e526e196961e461aaab48c99e061624749f2c55a3950b4326a1c46d5899c1c4855ac4f9b5724486310e652355b2f87a2d7f31)
(br 76
(k 8 13 0xa520a7c90552d44588459152255ebf34e2229515a4ab434c9110548c569220a919492343c414d34d8bf958e726691c15771da89050ce7b946bf0893e66e54cf999b4e22c52a2112af2a2bb8783c8a3153e4515f2b104a922bb8f8af2ee56448bb91d45ce117512931525652d4657916f90af88a257f0d0ad57843ab57615a44abc46aee1e22c40d0e9b0f2b713645856a2c2b5172f0c59799d0e58aec17689176ad26e5e58abca3738650655d9ac2ee228aa1c5556e879596b843be52f23577130e29b881adf0b22a5bd2cf2588d7216b789ab48990e21d3e2a66b44c875d88ea1c85a7d46c5698a321e6ba2caf08569955458459951557a24418916986b57830a065514f9a88990f030be61aa994554aa1065546c5516ad02ab2b2eb0b33a0e060511e5234b5194b0834f9470b69b157f31)
(br 69
(br 153
(k 8 13 0x22a7122623ee78aa443e63e1f313455ae454455ce7cce439e2b4908d11ae78ad85221cef9588bf1378ab4d2d88ab4579155f8d31038aafcd648c88c563e19a44d1d44512529498aaac8ea228aafdaeb91ae478d74f82d6536b91d47aae261ceab0ce9f5f8b12bc14aa3699568707921d56d71ca2ad0a51832b948ed551533afd721622ab570a3375f99c17d7e8709f0f92fcdd5643821ca647aae26234308e228a7d7ed702ecab2fd650e58846c557e47438c5546e756cc42bcd78788f1dc122989625f56a1c4a8e244bdc46931296f996b5d5627c4f89f44bdc254be87131569152243391ef95592d112454e34b4fb5da6095abc8c48c54a8a6288a257f0d)
(k 9 14 0xe72630f15a5ca0a9f12a5688735e1e0589c53644c34950de4a8234e3312450e48c43cc562ad73aec47d224a437a44b15691d14a8735d72254ad10315162f913e8986843d248f20cd72240f29f12f28ce26f739aead0e2519aeb998b4c3e5151037cac4207557c86bcde2b111f20de43d54a4a362a9156961545112af2304699cd7b0a23155c843c3ca4c5456be4a4aa288a261a14933952892ae7388aa06879c5ae43869a1e8199c8717b42cce1446d29b5e6ead11569aae35c5493e5899e1e13e670ced70be2b4da8781ae662bf14a8a92308d94915a487cc56aa9111d7cac4456aa879a71156889b4c8aa56bf22219c5597e898e91d1633991a2b5524688a3a8ad0c918a545523559a648d155fc7c88a2a0daa4cbca8a231d558bf1498ac153ed75c8d30caab08f2aad7559a7131ae39c47686acb5d56579e4558aab5d3e1cf5757afc48d0f5f8588f2d32bcbd922bf9b8ab06d17e06bf0ab2fcf30f4383cc3c899433cb4c2fa264d5539b897a165f6991d2361ebf6b90f09a1e4be8701855648d2e3a1462b3717e51c2dcead08aa268e8e558cdd560e287162af10e4bc8d3cb5e1e28cb11b4a508d438f2d7699153947908a42d541ae879c4339462a8d0a972aa628e3a2a51a655fae6622a44da4652a0417e8a2bc9f35c578f75fc8e0a4c4910bf48a629f13ed78a9c45194319e0a4c4bf35d0a35c9f09f6b8d72fcce0d546914c62a52ae42fc8f09f8294b514c4a20ab8e97305295024c457a0a5f93f2b20a52cbe22890af2fd2f1565fb9d222962258a56335d))
(k 9 14 0x294579af1514a8120a2bc51956791cf058aa443e63e177156b8ab39c8aa273925a878bf146e78ad242fce78ad852248c476aaf958852a2a792fc8fb4d2d88ab444da65794615f230a39bc56aa2468aabc799a67b8ceab22aa38f84291548aadaeb913e215565794627c895d851c56c223aab09533abd0205fa26ab1d4a427c5d95ee78ad252226f030bf9bd4d2b1a6f988b142bc57aee1e2446b9449199c519772d5584f89f10a917cbdc558792453ed769855c55235fc341ad5e2b5763e55609f1a68f3caacbba58af0f955a3e2610ab91564fab455a3d622bc9d27c8f0ce57aad7e2448521c9f1772d28ed309ba7d56bf0bb8e93b2ee2ae751cc4568675490e294ad5b856adc3155252a1d761cc8688798b4c738673dd7e6b0e734d1234d2abb4f9312dc439af0f16f050954f8d75d95a1ee9f21d0a21c589ee828c5978f94552a9f33b4d361ac5d8f933c7c87a2ad708aa2337359498f888a14bb245aead11d45513358d35263e4fca5455aeb908aa7cf988b14224bf7b8ee3e5ae1a715224f9439231ae7bbe4cf0d0d34f869ade2639d622246994cb705f316b2674385bc0c4699d7f31558b92b488b1413f375597e2b5ce2dce769c5439d2a62be43ca7e21e5a2e5ce2ad7e10f3b10e9b13e3b90eab69cc54661))))))
(br 121
(br 138
(br 87
(k 9 14 0x29c990bb3ec84539330111a0fa8b49c38a354e29c5dc9d8719011a959e8389e6628ca2cee30c9926c266924aaee4e17488a34524c6a988c97471459e54f0f1764d82352a5ca0252d578ca2c9faae99a6cee314b9107012656e4f499a9701071a5c644d9163cd0d4f051721434a9729898a7749c224eeb799919254c519c44a024ac9d86ab0951f450cd23e9c45151211e673888b26cfb218c88127e8914e1f56f3911e990cd27b1d4784dcf53b52c4595b4dcfcfa254cda19c602b526a8c8a9a7719095404d2255012e51b35b391f48c2560290cfc2e98622490a5556314f23354d4444aa643c99a4a9c51b573b921266919dca5a6691a2c96a429da6753538711e4909a4b09358096528b4d9094d2b47127a34235315c8c329a8da48969a42b471b2a36033f12133512628a30f3215388d4648cc852a23ca312a469c499809de4efb)
(k 9 12 0x8c9925aadc16a950d2619e5f6a722e5a98626d4e4f433602b530c478ad3ca9d567f0fb4f8245724a99c4c4316b73d8ba3d5612a7f19c4a890ab51913e2b4f3313faac3c8794a89e9e48ca54cefb53c3c3b8ad404b9334958b8b945d861c40e34b80ad4c91364fbec5a992404b92028d08d809c5562349b27df73f6b81c557434053115246bec4867a0fa97c8632156649742350a5683ed2d434bce27998c3d4e8b18a4ccee3ecb5938a495a62cb43153efb8b87d2e44ca228c8a4a629964956c55b89b22c324b52343ea5f1945d2c236662348ca7a694b64efb53a8c203232ad3e07d80ad415580ad4a4a02fb9f852e02b577a3e4e2023bd2a1464aa358a9f095558c54059225438cc61e242a92033512b277da3e2e48cc90ad90a023160a22223662c564a6440480c8d19469f41c440a427d8c89f85d969f602b55b8fb12b4910f88a424d4ef49d2b3d25e2564e23cfb1f5021f6692c67d90c644bd9223249df7633387f1df4f0b52addf2f039a54a3a58ef9ec9e5a52c99a5ec92ac8d45c041e48d5690f3e92743d199088d09f8790f3e9e4e211a7111a8964cc54ebb))
(br 130
(k 9 13 0x23af711ebb23a3ee42af23a90b5c2de3a2ac9b2de42d114989b1423b3304f9f66e0ce9f29df7215d92187895a9cc306bc06428ca6c18699c86024be321af2195aadee25b131869caa22eda226c7b90aab2bc4c90ab72ee031d16e6b868ade563dc9baec3e91eaf15e3e8469f576b71a2d780833aec3babdf7219fa24344a498b2d878629a3518f85bccd0f1e4628c5a98f735d379a9bc958d156e6ac3888854d44fcdca988568cbc5750aa2a732b8c88cce49118b5121ed11519f841956b7998b713fa8bdd33018ea9422d0f1014498af718a6890146444a6a8ccdccebb4f825e46c86cefb1327d847ce28b2029918a4a88d80beeae771724053222cb512a5cc7c4d9f4c538bdd5e1a26b1a21c4992156a9b136ab6b92b0e28b08d2a28c9f4fb90aec2ab013e901153497dccca4a7a50da30f29620268a8612e332b398734d87f052d46028ca1556234232b93450a324b1236864720251632466427d45bdd4e274a72669b2ec2d5ee930b557855a9cb57b89b29d76811ee5da6480a426886894ebb4cc539a2f7408852886b2ed328d080ccd5e0809ad328d136b57b85ac04c5242d15da7d6f23)
(k 9 13 0x1513bcb755ae42ae1e1ee4cd4646c52662145bd2c2158b3355829679539c45587953a161f311927d8fb3253643cc95388bcc41564da9e630f13693bec5796f235693148c4dc3c49d4e57bed723ed271567dae449c3fc5d5643c2362ebb4f8fb5792724e236970f53cc5132126a728c518b3343e7a8992d395621772d1cb4b18a7dccd270a5cd4e5539354f8e558c3cbe46490bec5ca630f1168c89a9e61f1d0af2ec4fa452a4dca73bca5c4e632d113989924c61ee526a8b919879921339ba7c4b58a4d632c31553166e8cc7556f74487ba1f3d39457831a2cbb5396f2d09b976798789ac3c51cb5f69f24e1ef190f74492a62cb5563dc989e61e2bc11f179aa5b0f7db0c93829d16262a75d9e61e26f2d4cc66c9d0f061c666af755c754b1108ba15565a927528af11a9f9193f49cf71ee45e7e52ad48b9274fe42fb04aad53e2551316e1a57657c844c8ad288d2f746c8c29afb5787dabe4630cb50ab34c8c30e72a57bc666a14ebb0d666ccc57977271325b9ae53bdc7bc649a9359194d216aa2dc66c8e66232a510a56c8e4e35c9986baaa8553c8c26685aaa24b48854feaa21632a57baac35e7e2dcd79188f35c6bb34a3998cd28e4e2ac9b0fa4d932a508b5388513f42b5c7d4dc8c4cd3fa888f15648d36d79a8ab26eaa897bad63a0cd578ab7b9d4951ae2dcd75a8ad066b5ce2b58ecfc51a3a908ab89cc435cad468f729a38aacb50bb5b94e7bab63b230fb519ee28cf7a68b71ee54d76a72d4c389851aac519eead8e845a9cbb2dc4acef55c7428df69f12b559f6c388a965b01)))
(br 136
(br 117
(br 91
(k 7 12 0x56973170f25d9f28ea9c1f49593f3345c1f4675d8499e53ea78692f177332ae020f29f14b4f91a7d13f175cc147293380882c0512263155555ac913b398ef2e5460711346b10a633ea7cab99931434aac048695580a8d322141f51a408eea323a4ed3e7353afc49e0220289112869dc86a629f9993115b0d2e62ed3)
(br 81
(k 8 12 0x1de859eebf11f5585cc7da634d0b216773dd7e8b12a41837cbe02649016991510b49d067788d4ac348aa0a4bd27aac057e992623bc95869924360a27cb969c5c20d2b5ca0252c6f106b112d95a361a3e48192b2b25a476ab272624acfa7b92d515034ad2786a357ea722a97a3e3b8f934c8d1dc80a56698954051a575f89515a4d52a4d48d34cbb96d1c5c92b174f90d12d9a93541ab497c050e45c4acad4efb)
(br 86
(k 8 11 0x468794c88368abc07139d0cf226a670b13dd174346a9c468f226c9a9522a6bb46a1d5e0f24a99d4efb3247b845bdc1c5164299d3e23e8b34427e6a4d87922c6746bed0e079234b19aa4e671163f887a5a8b1fc673cd0d4eab1ee0b99799d5e1df2f242215623c8b12624ce3f2fab99c1e4cf17068c34e226b3d434be80bdd3ed30730e6f7099a8afb4299d3e1a69695c3e932674189915e96bed0e15e3c8ce8310e3bc3cd0d3e7353933286a712d858958fa663ed0f5552da19432ab352ab0b97a1c46a16698d3b589ac3c9abed2d3185c8c73523e97b4d0baa99d16bf)
(k 9 14 0x7f21a68a1cc309b2550ebb0fe3ec8faaa869f69543aac34cfb869054bc55bde0250c671f669cbc829ef010f76986999d4382c35123249a8aba1c14a18cefb4a89aa7a7920c19d2f9abeca28a295d33a188fd144f68b3333a5ed368a7c45833b0c4147bd55728b21d3a0fa870714050e8b549314342561a80885d55728b27a2e6622561ac310e3bbed562aa7dcd4ef34c3de674328e34d35ab9de067399167120cef3ecc43bc95a1831a54cf0d1a64bd164bdf7014fafc3dc9f3968623527aa895c053d2575512733cc4475562acb93451a4f5313cd0e1e2aa3ecf5012d62673533c34948e595d0e0a21f4326a4ce86677da9c578b122a87698af26ad3448fb5388551427dde53c54459354e9354555e895f84aa3443b247bb4c11a9f2be5e12b358abec1ac27cc6fb25f559a86313497a4f558aafc14f399587d89f21d7f3597c160250c4f95e53cc409533cd53e2ed1557bec4051d2031557841cd4554f3154fb4da22668ba1c41b0c99abc5d8bb2d89f2ecde4d47f19d06a704d576674f8775794319a6753bec4394e1ad3e404954581bdad2726693d5d0641481a4f5533afe1a99))))
(br 124
(br 105
(k 8 13 0x23c226aa6516e51a965a23c458a34d9f5cb3108f13ed79992daa91708d988d7a6ccd272672d72811a9f999331d08f439467d8ac044282eca9aba3df60e24050e8f0ca9b0fb22c459f51e16e5dcf50635cb7089558854dbdeb61464796f5f89d16670d2424f65e98825a7c9b9b93114655cde2e47437d14a5947310f73249f2ece21768727cd741cf428d0e47c4c4d9562ad47379984f515439473317655547217db149989f2624c58a2ec5a53e85a2ccc2ee8b2786849e1a9ea6e2ac9f62a3449e1a795563a4f49e9373beab2f2aa10a9f9e9e62ad1)
(k 9 14 0x266e52dc951ca2bca38ac041fca31e4a19ae8b8a94d14f5572ab4428ce518852bc4fa8cc240e2e3dd86c51033f91657b447b9463bd7621cb7988a72969394b7ba3ca3808831767114b28eaa6513322d1e7515e4597645d46958686f0aaa9e795da9ca58b1a1a168b56cb450d16a59154b48095a4c896a2b0b315874b57880c54a595ee521a4acab539872d93896a4f0d045d0d2796a54539165bd542deaa80b949da4e28e6ec57b816f4b72cc48a92b3d22ec51322652245d5606bf056afc7baac47aec40cf74b51556a035d45856afcb721a5692a62a8c49cf79692740c9ebdebeab27a2565abb8b8a327c4f9365486762a3c24e4dab50d13751b150e45cf722d1eab056cdd160ad3391e8b4d8c522d56d717655842c0451b14c227c969ca9b3eade6612a4ed2b39c9c56c0c1fd5657d3750d16f71ca528794aaecaaa2a7282ca6d2aa353b24579762bcd71ae4a98a254a7a2c366629cab04695301ab89bc2ca956abc087a5d551a2034b8593629c8329552a30ea5289b4aaee5a26ca7286ab0958fa5a202a90cec599aec29d375689999d3762a02a3046a553b8f93d3166627a90ab48598aa39babe2afb))
(br 138
(br 105
(k 9 14 0x8b84c91e8717eb7ad92f28ca9a2ebf9b88327cbb45dde2dc4da7c4796f4b08f5496e3ec8b4fafc4dcef4ccbd133114b46a5e77a860bf4511a3c9f4519434d5453ca966e1de9ba644866efbaa9170999787142d7f5b16e50d3e9787d8fa9f5197f37989330a34fbec99adc7d89f99a6ed7035df6559e43ed3b3ca953f179eab4439de0a29f9b86b98c7726f531ae1566728e6e9f998bb28c559468d26e21d561c5769f8b89b21cbf2bc1c6864dcce9f1374fa8df6c512f50dae2ac9b28c8b1465bd4e6608955a362e2fc87152d77dae454936518994ce3a0bf568fa7307d47ab2828fb5fa251a26e9da6428e6efb1539b96e564bf6bcccac953566623ec82cecbb3ec5d3f01082a1d3606722a655e3bd014785d9ac795b86b21c478a1a96734c9e63a4c41f56f378581fd4a4c926b717224e6eaf0ad4991247aac6b90543a6e5e0fa6ba425127a4f5064ce025153d38c140ee5bd2e620ee731f4d79e8832187d4493116f4b2b6a590b3d12f3e8cf552f9e53ed1)
(br 125
(k 7 13 0x29c5f94e6ba349aa869f09f39839a3e5a13e539ccf2121aaa7ac542c5ca6266cd49aa5b433384faac47a9c4d53e4d54346a16bf45c3c3391e538a723d8655ca99126722ed72a64c4afcf62e8f29d1a089254ce21ea745d1f35011b21a2cdccec54faec21e1626b3745d3ea30c5254899a9861dc56cde162160cebb46ab48fa98c50468f3674166f4304ad4cb1cd5219b99c18a519ba8d3eaf)
(br 100
(k 7 10 0x14f0328c81a2c5191650d2b3d079538e597885a2ca75f8ab29c28d4f2d053d4ebea1a168b56cc4a6872aa6a3989539e85b8a9cdd76672aae54c8bb4c53d8bb14136a73f8432954626493a9d7611f5f50d163353d4c62f01)
(k 9 14 0x18ae51125d9e45da062899c1e5724aa2c33868c0cfe4bc53a35760f29aa7d0b0be8d45ab4469032ee2e538af1e5a2b7062a7e66163314be9f8ba8c4a8af6294b4cd278085da9d6e26a8b1228e8ef97aed5a22c4fc5d472d18a1328721695aa9274d60227d0b9884dcb67a4f44392b5518a25a878e86ba2e1625a7f10e8b4fab4344a7438514b67a4d49f12ac380a3d56099aa872d2ca1d66625660222c9b08f4faac3e8b2388dabb9ea1c25f81566022ec5da7c5d9ce7a95202cd468559a24c8a1aac55c2d5b55045d7455d668615a6891eab0aba188f85a7c23da2af26a23e4e34686a7a5cc42ad1e09f2caacbb23e6a0d15789f539ae8b1724a9a2aba1cf4f30f16e579ae136a32deaa4d54535c4d89f5bd55a209f5195e5dd84519032eca33395f55628af554c515e6b89b25576d18f8c32dca31a2ab26abb16e5594616e6b286ab4f8d15d9e4518c55dcb49a8aba185730c9f688d728d728b0952e66a2ac830fabb16e9f68abe7a50c5ba8623d439eccc50cfa14ea1a3ea72d106468855c845a7cc310a5191e6f26661aad4b3580c1462a0245d5a4ed4e29d0b11e29cc333aae1e4155515610b4f94e7d988a75c8b73bd0b569e4aa848cdd8a1068d27c46aa444a9cab98b960655498aaa792964322e42c872d0b74dcfa5383e94f31315019d956e551877a241de46a8e96a71124aa024051ec318aa98a989931d2cd655ccd5e2b4a311a11f31406f6a91039b8d723aad2e67a15a7929643d4b5ca36624cc96a0a8f80cd49b8795391235d2a2bd3314e26e879e52d38a7c4b4e31d10e6ba2e5393345e6e8d569291595763a40dae879e5555cd0caa8d71551e6073798c2d16bf))))
(br 82
(k 9 16 0x26ca708764887698f72667bc05ae1ee779e54e7d13e5388eaacc934e261f699cd414f55558ab64c765e32445ca730e6b197b84f986d729c9b94ef713587a667bc060a8903ca9cc387897c3df63ec45cbc6bb0c459ef1d5583ed0e6bcd5a614f2f30e0ab920687861c3df627c4fa2cf78288735c7b89b20e0a9f69b445d9863c8bb2bc62845b5ca72be6b0f7d8c51765395f77176808836898ac38290324e43aec2b87bc063a1debb26e5ea76488906b6bb441fc875db15a69912a9e89f4d497a7abb42cf20af9ac3c4592f3155e3152f5dcb5f64d4e51df2d03fa9cf245897aec8b969ef1d42d562168b26c3faac7b89b9689b45a9d9225e3f88ea5e8b559264db5c9ea261273797abc4dc45cbc7dcf4f223e9ba2dee9f69ab429e065788b12d4ac2e1e29caf1069f21ec38284e9169699b0f25e3361e4bc954b61654abdf643cf70e63f916a7648d10fea73bcaaa5b014c414f2b3961e458d1579ef5b0669fd4e20225f5d8cbdd162bda31d2264a9f668c2c9386bc3d1649d5ec355856e5e89b5c97828a7cbe89bdc3de3a85a64629539e91398ccc87a5afb0c645a063dd3e4150677b45a68f06f15c9f82845d0ec5649314cc8095a3bd721858b1d2722b50f0b5585ca1cf72642e537a993f3313f176981dc56a028785841b14a934d3f2d7da8c2ecf24b49f8b9a21aeb90fa539723442bcec5798d069f82896c047b8fe5da9c57b441fcbb3dd4e232af68c750b55885ab418c41d4c9f569733345c2ae5e8593e2a681a1e3a82b45a6b7)
(br 68
(br 152
(k 8 11 0x15d43c999162fc89ccd034e95e324d72668569d146497e99a06879335793369b142aac35f8d1216bf4bda61ae4ca2ed3818af15e790afa5aae14eafaecbc459f608fa5aaea1d755ebf87cd41d51e5b8539de8f2dc99a16bf26713a293317717117479335bc4c45da657afd8b2d21e34d1e30cab17669a7c186712361ea705d9f4a747a1e9630cc934e2640cc915e1165590f5d5385594e7961c3cd39786ba7c93845cbe1e3be06a7186ab15e6991622c45b4d3e19c73256af46857a2e5ead0af6189f459032bcd389857b0c8b80a3d7ee5)
(k 9 15 0x2ee5a4b53569896bed5e7510b45e4e21b4b3266696b148f92d80b9487a4e46a32648af2ee5a950952e58a64a1e34e3e26b557d89d34c99bee1b210a96991657845a172d4a8aaa6703266d31554e90b3390b21f1945c750a0752361a8cd1442ae66a1cc7d99d2d2069d09323d5a3ed3ed30fba291eaf62857b0c5791648ab46b91f0172afc8c88f09f999866b13f3b26a26b2d5488f8ca2d7e27c9dadca713e8b64835adc8d18a4d51621b33345369f698aaa32c3042b16671d55bdc545216289d1f685aa8d33ec3262e61c9d33a2881c643155ebf11699b4c939ee3157e1764fb45a67d861bde33452325f9337d86bb4490beda6b99a83c91abf26ed308b2ad2b8797e69d5464a6a30eaa0bb4c98737a2b1497a1e698d725e61a3d7f017289b0bb37a9c5da641f51e485332672b5b890a6e99d15768d0bb869452e66a0bb6299c4d976b71a6fb17669a670d90853a2f038c84d51e8b2ee569f26e4ddee3dc29d766723e66c30ab7b9a627d1621c8f29cb75d8aec855123269ce4fa488c54cd732f829550d157a1c7910af70f261889a9e0608b4790aab7bc64429ca6284bd0aa78cc3c45a32aa9561ef555b90a728999eeb72ac4bccebb62b24538e5878728ce4eb155546606186ab7b9014644cd54c53bd5e0f7ae90b5510b1945afe3b5b))
(k 9 14 0x10f14752e06d308f2dc68b4e960832e50e53c0e1e34c832e51329c8f14eb796d5417317698d39395d464858a7296abbee5e8715a5c9e4569722869599d4eb187cd443d339e93334c77aec8ba1c5d9a639c4e5ac514e5b98a56858ab65a4bcaaac61e2aca7648b113f3369b944357e235f63ee8a2fd8a17f4519255853c357e9d9388d14e9d13e539e468a3262aac538858e89d62b24aa89aa8c5193e853c945133355544ca2ec54e91928a42c2c29e96abcd516bf818478d729d0b0313ac509f1cd1a27ca73c88f14b56da446d5c6511a3ca151608597a9c4cafc3ed4b53a3d3b358790325e93a663248bab4d732d1409f299af3309f99d161a850d74dd5a8b95711f43878a5b464f3513e27e2e234b48ab8ba7e66c56986991e5b90b2c546653bc99a4e2c50baf88b2ec4693e85a8e8e779130a955cce2f4513e619de11aab8bb165a28d0f34c4f96e51afc5f8871a6bb2fd3e1e45d8b7a5b2445afd4e40c4756f4b276d3519f4519762ac8d17e9f9985f9469f8b986c525e49d6208b3ca9c97962ab8784693f030d67314e8ba8c4f8799a9524cd1a8b5f82c4794fccc2c5571769ab5ca5f))))))
(br 91
(br 156
(br 104
(k 7 11 0x40cbb14aaf09e33a32464fe224915d9151198aa448aa243baaa9e9f280a955eab0ab2649ea94fe22a5d8188a9747c90d448810a2992262a22715529ad5e065136857cc35eee71127c8f90ab27e8a21d21aaa261a0993589943d54264a52e89317699359444993e1ae41a054b198ab4c8e926224851f5360fa9b09b57a264229434c4f926af3ec54bab5)
(br 90
(k 8 11 0x474bf0c27d7c826e6e2bcd38997e8909f28c51a6cfa718acc44f5659889b28cfa1367d82847926519f482946a540c6434d1214ea311369afe6217eeb0af89a0a3ad7e89408eb0ab4490b16c4faecab479153acaf8ab8ea25364f041a5a57a6e2a75a8ce30d17e308eb4092141469afd123e4eb2a81468526eb27117e992423ad7e8998823d5f1328c10647a04b239d13055288f27c9305190a6c699264f97427da62949f5d8af1773f4d92f75c144da8cfb01)
(k 9 15 0x20c96a7e518aa42518a37bb9c1cb4b8a9ee25a82a7dd6bf21a829cac92a67ca3e2949f90b4fc54f941851cfc9f2963ad30d32aa0cea35f9a6b909b4292241ab62a12127cd6b98285f9ce69c541cea527cd7058081deaf28c540a2eb4f828c5546bf11e519310a315436a628cee22a869453ed321ac90a53ad215ca1a39c699069f80c14fb33131112850d67b946658685d82b67a51579ac388faa38a856c54226aa2264672a2b01699011467b95575c347587d518ad1f5a7155f84c55b151121c53f8ac359224275c34759211071548d3e0d63ec55cf0182a642569f8288f1f48e9054e9054fa24214e6359d6ad6488cc0c39835a7e467cbdc4b4e54fa3a8a9f2a35f8892942251529506690711f62a4550544a7c4195a224f94c88921c82a0d4a4faec869314855a5cbada645519107011d638a421c461988892e4ad20b0d48c74488e529485196024352d448852455af955c5c90a064b5765191922a8690d96a332f08c9d71740cfe4641862f2d5da1c555f280a3286bdd560838cc0cbb21a3e81c67f0d098954a27d8aa8c29535808733e61af77381129d3de8b0d0fe262895d82acc54715395924ac449f28a88ecc5cb03086a24e648d0af711d3950a1f62a7ca8c1ca853988551bad7e0519f67e1031d09b369f4a57bc6442833bdc7f28ceb408d71f4eb90ae41f51d7b976156214e31d75c34295237b88927e7d13e73a957675c060aa7)))
(br 166
(k 9 16 0x1310bf132c975b144c94e8b89945d8a5cc84629a245c4de2ee598823cbb8bcc65a2b4aa9ce64b16420519f56b311ce64ab4428739c4739851a13e4d9f46164b14d18ebe462a32133554f4518a33ad7f494652215e8715a62851cb62e53aac9e946e715a0fa871caa35cb4c73a5a728ad6985cb950228d033ad22bf2d42ed4f19b085ad2d55046c8d55568d33e88d5ccf420cfa1f54f19908af1193f97655448c655eab0fe26c91338418fb3d4655ee71219f95eb525e908b59e86ba9420cba9f8cb4da3151d69f8c97b94545521698a92bc41aeca89eebf051a2a2a42b4cc9998af3acbb1552ee426b028aecd6518c57bb9c518a3759eebf26249d032ed8a0ab218ab25321d65d90e8d2fc7bc648ab24559d65db4e2e4648ab245d8eb2ed1a8c992871ce45592a3042caea20ceeb40afc214815f9ce64bdd4e2ec7b8af41c644552257aac5693239922818aac555e1fc22656732444d94e857bb9c244893a8ab2b49f8a87ba7d0ad36888e8d32adae27d760bb91c75367111d3887d22a475d67111d75a054ea3069a0e621af5134ca2274d314eeb40afc26c81136d12f875a054e2ac9b3ace2f75ac348e9ca26b1710a29448d1a1f592859fc749ac65ee4d448e6a2fcd342c3416cbb2ad4a1764fd561f5a65fd545ca3475912c942c7666345550c991a324bd3f1ce5f95686cceaa85098a3646aa917346333504c55a8d91b96420a3295367d29e5a09da666b738d155abc06b4c94e2bd3f3ec8d1a234a7122d155835a644d9f5ce29c338aa9964aec3589929d0e5584da6592eb1925584d9f5cea30a705535a65d6bf22e6888d4c93b3441ae46990d654947332191734446a666a264d10875dc5c2650e5f9473342b4e2b01)
(br 151
(br 104
(k 8 12 0x1190af2d8af3588540d3705042a2a991eea53f95e10d48bdc938ad8aabd36e715e20244abc21a8580bdd36b523a80a1a8c886ab482c7426c8f1c63ab522a5460a9181838c75014842d6032707148961556031557aac27c4d99ca8a1e462649ba7ca711291a360a23c3ea7c10a5f16e7e0fb230fa42c14ce9b5a843a344555a912028f55aec2b49f2f9121ac24606ab12144aee0a35cbb27d1d7c88707d5da64568e28f15a930892c27d5da7e2ad3)
(br 90
(k 8 12 0x4c91d728c935c69aec1c63a0b6779cf3f34d767d8acc410a891f6420fb15409211ae3e9373f136649ae0da7d5dc54e31903e97c89b08a30bb8a913613887d0bb4ca2444a9c5d8bb35e2a176a726e46719088910328cbb209a6851ae5d912990b635caf558af40d3623c9f2649b5d864a3a9b519c6630d127399464cc3ea4c5fa8cb61123dd1ea5112af5588aa3b050e6bf75842a9c3fa240e33f55a3d76234751f4890a39f841339217ba143dc8d26651918bb3dd122623ec75d61f53f2b2af8a9c45794648c857ba653701)
(k 9 15 0x675fc547390d39592bb028c734fafe2a18a80c860aeb1d62a59273bdc8aa422631513f2136a3ad3042c15722e4c52b52215b15b08ad2e642234449360ab8e9650b5511d55d0cd78088ac4d0d1a6f90e734e2a28af986d840c92fd8a712163a82d441765f86c8426cbb918856486b2edcf013eccc3e6061f2e77b8a5992e520a8aae414b2b7bc6435cc938c34215ee45677012d9032328090173bdc39e0220592a34d90d17298a1a67256808858ca1af72328ea1a475194050d7b92145498c748ec36067f55844a149aa2a2260a16e468d0e5989f221a80a62718a91520a8acdd12435150bb0591b24398793fb9c25a694790343aad76a71f24c47b9d65db14e58e9218a85d9c5311278e977218684d9768705dcce6a728bb8a9ae0222a80bac809d6315f221a910fa38a7d018aa8d7e0bb328652286b1ee9b0f262aee46176c5318f72944d9775580c749092727f21aa89b2ed8a485310917bbe68b0d09b4889b5686b13f51a6e021f4aa9443bd0135a34629e57715738f73ac5d82da15d75527e177234c68a176a5cc4399772362c3448e3ae521a4364226f0b07740d8a792973f98891d65554fe0315648eb2ece51762ecc9448235559bc842366e89cc55b15698226430d115b08f73ac9faec89c0ea21fca303993651cdd92eb05f8e9373eaee42c5176528f74ce4616c9b1ce91aee7e0fb212fdd6585558ac060a99)))
(k 9 15 0x5263b0511275c343dd4f191722e4d78a844b261a26eb50ce6b992a78c84fc8d17039b251216a9f4add70d14e5a92b1730382c6434c75afd3e40cd36b8d32fdcb150ab2fcd38a9454acc986be4e36122a8e886ccd193e499a33613e84b2c25b27a8ca1a4545cc16c2ab8b85fc5426ec9146bf8aa0ac50eb829927387c9d6a35fc3532911232e40bf1e5334b62be63a8c848d1d40d328bb148b89f474a781c660a105449d71d1ce6996a2ac6294ee71d6b5958a5855cce0a891a6f920a5abae3a7108a0e305214fa2d6e72fd329186d44998518f27d29c51ad6962d6062fc8d20634cab999d6790fac9428215cb170a399899a585ad2e0628c64956698ab51ccc2d6970342c75f23ac5197e4c94f03095bad4f4f45c23b4b2568ea8d6a14ea364842c75a6324a5c757f338688b96ad311a2e47d6992d0ae1f53e7907129d5a1ac94bacfa8d5fb941d65d696794b57e11a710f2ad2967d265a61c56b1d16a27f4b1031fd8a9fcdc44b4d322ac9b28d4ec98acc4103559e4b506ba5b4e3a296d3069be4e253c9d0301ce56e734df2f78687f122792bc27e96b504c4f31d358f99eb4e2a34c8923aa50b64d9234f85b13f2329656f70a726e3a475124754b030af34d3e2acd34a63b1582b443f91514ae7579d63e446933153ada6454eb11793a6675aac75b24449f27587d34475a662ad34391d34d2d15673a9449d36f923aeb16a69957155189fa472d0ab2963b3309f4b64613671264156a7ae8ab99a163aeb09b578474e2af558b5234ab75827d0a7d0e24c90b1d69c560a1328d43448e7a9ac5c26d2b828a59ac65ef01))))
(br 86
(br 161
(k 9 16 0x11622e8b5f917698c939c0f28b42c3d2d538fb29c2154e29d17a4c3c7d9a327918ab2bca28d2a71f6558953bd7e9122e34eb653cc51253c1ee9f698ab12258a1d7f333ecd10a31cc38a2c795887d9573f07da14e279989a2a775c3428c8b969a62532d5f92939445b5d1a45c6ba2ca72655909f27ca4f22bc48cfb57a347d88ea1646a1c8591ad745aac4c9f62528d4588b45c99a2f4d56411aab9987922e2e7dca6c2bf48818d4e8b07118d4efb09b22d0e35df68d0d73088728df64dc3cb5c1d68d4b4e287458870d2759e54eab0be27cd73884ccbc7d83e97c534fa8e6ed325221d0b3c879265330f3179b92d2bc9691a8b11b29057518d71f53e4c88735d16793892913e439e44dca29493723ad721cf28b5c84dca28b4a445956475d67953afc519a64c85f8f22fcd72897c2397e2ad0e2fdae714584d9fc438f246a8c54ce28b53b266222cfb10e06743d54fe254514584fa3b493caac4a86ba629f3cb4da3150fb398fb458e73253649d1532451b9c4cc54cb527868798abed4e1fc9ba8c4550e25a8aa1d46fb0b1338fea70870a742a06969ca79988d7488aaa5a6725a7158a2c438ce21c8a9e4fe26f1d0d73cc5516d15593108ba1ce6559269122a29e623ed22a31ee819ca2c65a26e792462a8b5fbe49a88b28e5a4d485cb55e22a8b25491bdca30eb8788721a96a564608b43c8c0e3594abee2aaf468f7052994d6af23aa37392d116a509b3f94b3ed4626d4b45c559222ea30e74aabc8aa3a8f22e45e2a48d1545d2a48d177ba7da614e43bac47b4c69852a1d4e4d515689fc8a92a2352d21446c550e8b0874592710f157d92711f3f8ba8d5701)
(br 151
(k 9 16 0x758629a68910eebaa8d398beca787115eb97dc2c45927648c51a3358793549dce18a89b45a614e7f14e732168b1312c4d19a93f93aec9989f68b4c34cbf3bcce1769b738bb09f99b4dae1ccbb22d4e51918559a67dd14116bf34cab999f6911765582568aaf7d8bf2acaf8594515e956985da64fb62c84a79f653cc5130d08b2ec45b4cbf2ae5a2ed0b2fc4c916d33c886ccc8b46873bbd291765590b156ef5fdc424e77aedce5590b3bc8b5fd852235c3e9aeaab4c2ed32c5192116d769c7c4ca1693899b5da621ebb2ad4f0d9090b39cd31ce39d373c90f52d37468bf11d1b6b6a5b5c38b9da61e48d326168b2165d885a1d1a648bb738af22d7e44cb8863a984f97e8d9acdda6991ce5f95622cbb4dd0f1574b468ab93a9e622ec4588b2bc514db9c5d833a7f553f91649c93a1662cc4f2ab06b07a95aa88f27c4dd3f313cb4da315242939de2fcfa096a1a8735d5626f155fc2d1624ebb15e4351d45576e715e45afd322071d2aa72c8458bbc2ee464355727539214b493c35f60af2ed8b0d12755862c0d2773c744f4f222c9b2adcf1568be45789b1ee8b26abb53845a9c3ac8943aee1e4d42bca34d83291546cd516a709acb63a0d72d1de510d68d8a81be2aef08753cd61abb7388d42c49e1a47ccc3392758c7bd2cfe235161a431c9cef5da9c454fe5d916d15587328c35a16af3ac53c4394e73cce6a4352d85a2d7e1df751de93c74116a752cb51564857c9c15e8d85b944364e85cb4938af22e1e123429232acfce51d6af469233aca596cd5f701)
(k 9 15 0x12d11f150879aa4f0d162a726268a023461aaf1ca2c4d140421dd70d246e53288092268a1c80bdca3038c75f2b1b48f914e689de34617151630daa88e9f2a32445d9473108f93ac443834a3cfea723a588b185a2e5aab1313463a07f2ad1644d4f2d808892aaf98681c5165144c0ced1aa8a796a1c246aa0c238a9e5a15277ccc4c50647916a728a8e2ae7085868ef8a8b1405ca43535131549df1524280b94a2434e548c2c4638690d80bac72be4ca21b270eb86bbc2bd324351545c2eaa3bc398f951c5c3895251a9c809623e4d754a168b96afc8b9233acca3ac99226aa22627e2ee504ac3c859cf1345cb6020a338a168523e90a5a27e6627e2e891ee2bc9f9987ba7da20d2a3262589a29f8bbae1a19c8f11ebf08b1f6664dd3b11e45ccdce4062ea313235ce7309a3551ae22dce54c9f4c62f2d8ab4c4c4a2388459a7318694942c479aed3038a7d16538ab29cbf28ebe17e51a2e1626c9f112349328f0e2a369cc62ac9)))
(br 81
(br 156
(k 9 16 0x3241f69ad3a28474e21c5628f23abf0ae184718e8548e34b58a9d6b0d07d6986945e021a67d8eb945c88ea2eb94660a055c2d6a829cf1310b15d031923227e0b1780a942d4a7409222fc8f10a408bb22d1e98a9c5a8c92ac55ad6ae8b89915e2bd1eb5738378d2b50afcfd2f98b249da7ee753c34e245c97a9c85afc28a2ed30a79696a484d328b9c42ca5bbe5a4fd0b15eef28812dceef42d7e17e419843b89f73945a627e579a66106f538a5bbd0b0a734d7dce715acc42769fa0c4fd06511ce8153c64fa05727d76b5216bf2ac8bb4c3ba2e3254e52a042bca78c91769c84338ef998c93be2e914a89aa32830a9998514152d8baac50cef33855cde662054e2c696aae2ebf07d43855cde662ae2ed35c810a591f632830ce0e2575389f1372f57ad4a59528c9debf16a998a1c162eab10e1a47d54e6e4ecab8bb4c34d322bc4ca6ca55a86916b592968f4c4156c69f95e595389fc6497bbc89851a5a76d33e9353bcbbb4e66e780c542d63a5c877abcbf34c5f9433bd6a6493745da69522e29d7e69ae62a2873745d2126e5387d90a2eb98283fa9c9b14e8ba0cab07126d5e52c214e2409bd1d041d7d4b38ac54eb503ba4eb545d2ad309f549de24eb56992785afe1a29cb52fd271a64d4d382c845386996b539ba5f1517e5ac2e02eb25a3957e4b5a623ab12168e9856a0a49c62f2d4a865254e7192455cea70956489569c5c1168f2be9529ce20e28f11eaa9f4555229569ccc39d36538fa29c7d308591f562b5869171554ca2ebf22ae704a8fb15999698bb4c2a499868869852a294b215e613ead602f9)
(k 9 13 0xbf3eca5ad452d7e5a9f73549c202fbab919538a78185dad4fb93c348ea42e51722e4c582a321f73526696c4c4084dd3473cfd277dc645597239d371d80a944c58a9087d87d3ed72264fb62c860a0379f60a7dc845a893ad57f1d80bac5a8b53ecd37289f2d52a16b2d0ab9994e136852656b1d8091d23ad31a733242fb62849cde5f9cea71de23aef4d94e3bca79892d80ad40e2c92ec3892a9114eb53150193bec64927315567d8b110a4aa45a73386be453ce22947d8c849d7e3bdcf0d465222fcd32ec4dda642c43aacbe75821b9d195d8b9729c4a189bafd8a24ebf39e1a8ca46c247c2e6aa17e69a666ec5085afc85a4ec934ce74a94f0d040a54715a94f19908671dee539c4fb4c699ce394c93891d2fcd35ca2c474fa1cf1d38ad434c578ce4dd3ebf3e833afc4fb4d8a990e74da967287164864a3273cfd76a798839ddf4f1562ab275f8ef73ccc1dc4dd4c5d9373f22d9222d7e54d192962ec9b9fbbdcea701bcfaef5d95675829ce73eaecab1ce9b9f87d10252d842ad9a8e9c65a1f4539c5161164fd36559d67157ad60315))
(br 128
(k 9 14 0x13f246f723a8291d16b059f85499c8b878b57ba6c10575a1e1d7057ba2a9f4692722c459ee9b7386ba2c7f0fe3ad3e950fb93845cc51587a3c4590d7ba6d6ac304db24fb93935414e513f2a93a72a565b0b64c4e6fb20a1fe7e33a6e1e32491c142c33f82a6deea724e217214f535434ca2ab157383ec225f73572a2a8704fa6c8b3ae2a95468224c29c9533f07d9a4a59a88b26c54beea32311a0f52a3ed36eb26b158288590b9a9047ba3c4147591335454829b0eb28715aca556aaf12786843cd49393f9ac34ca19555127aac7426eaa77c55ce26a6bc8ce70891f6eb113239a9ca1347d2262a8726a48ce78aa551a5d452c751564887a2a5d22a9aa556a13f90a6ca9a7e10e539af3d91a3a1a43791a7d11b1d90d447588729cd791a2a23cd70a791becd235d4b3582aec858b60ee19cd69f7588590d93d5485a3ab5414918931ad1275cd435a6b1557848d313ae1f3505ac3e6b0b16a43ceb9a8eb82aa45a84d46c5516bf)
(k 9 15 0x1763ecd32ee42c5069b15ca17e6996b311762bdce0cb55295a6d109f6997e5db163af90bbb0875afc4dd3ed32c20d34fcde42bb6286727cc91debb17e8b16a46abc5561e649374f8e719c875db4c858f23bdce1d6672bd7e4dcef10e77aec9ba7da67d0eb5f8c939d763243f91e43aec9ba7da6c598842d3f3114e57b9c5543aea667579375d83ccdd3ed368c54177510bba8a951527e0fb4f99234dae5dd16461ac2ecd390bedd61775134d4b494a8eb30c34d529b0548e7510e721919218aa7ca4915b088f24675a1c9fa8847d373ec513ea7e42bb6284fa2c879ee117234553ec30b619c7f4da9c9fa4648d9a8aabc6b95e48d154fb4c2a31d1f6698fb9fc851234e2a26a629a68735ca791aeda30524e818c52d4a296a62b9c2d5369a86393bed761865d8b14d97eb517e3ed4e29d862eda3353161e2ec9a98a58c3c26caf29d77270a79a98a324bb93cc4399768590f32429e7ebb93c86461ce5fa445a97e9f14e45887255370f14ec90439a2539e61e49d6a14f27648ef73aee2a3246697eb520a6496a4142ee8ac90bb66ad4e36134427ebb828af2ecd75a84d9f626d6a673249f88d57aee4e1fcbb6285f9aeb513eaf85c843f9763251629c45afd3a43d454555e22677afd6b31448af2ec5dad449d5e137275db9c0a731aee4efb2fdf30d)))))))))))
(br 115
(br 82
(br 128
(br 142
(br 123
(k 8 12 0x1e697acc23e4a25b4d215e624e99a3d831914624aad358a33e9272a22aec61e35149eb629c1956a53aae972f478a0d2d27749fc1fe4e8194649d1e40c5a90392a8c9fa646396653ab65e49c93cd53f7983f853d550a51cfdd29b07f558e95392727ca75994f11f419a8af2aca70a79793e57acc194e693a3e56fd07b2ae664bd232472d10a4491f3311e59c9e6a0be9d85f1ae664ec9b91a143d9664d8d6f107b26cbea7c9e7e11f3308f93a7629c4d97e7f250b59293b11eabaacbe062333f5444bc8f2dc0c3f8a796d1f270ca1965e11f27a79ce56b7)
(k 9 17 0xa5a7ef3297071de2bcbb5bccc4793f3041ccb53f98e9d7983fcfcaf3044c90a60a76872708b18e9d479435689d83983031762bc7987eabc9b91a2c2dc4ca6d6abb9f84c95abb2bc4cb0c568bb83a6c4ac775d98efda582be6afd3bcb79983faecab1569b818bb15e2ecaf44899214554d9142b4994d9565b8f94b51e5796c5d95eb30c72bcb3a58b4c9536214b7305569d93cbc29f2d4bd8e2de661514d9515bcbe07130f341e7e99879cfc9f8af4fd6f154cd3292c1409d2be4e27607254790304dd2e0707429330ef9ec0c5784db1cbb2be5f274c877c54639772d4cc4bcda2a9170304d8d6c72ed2d2be5e4b6872756899a1693cd493a66ef08f9da665a65e5664f037e94b2ec42d1ec71fb3310ba7a5e31cab47c0c1f65ea18ab47c9d828726a7e88b17626c91a9d16f19f8bb2de6612b5ba74c109fa656e619fc9faec59a7e2243ea3e56af93ba489a1642d4b7e889dbc4be6a53dfa4dd2f77d8d4b8a94b44c22cc22d420ddf4f5d8d1a5c1c52da25acbe5a30485ab48387f1f6174b0fabb24a3290a42e96fd13b2777b3bcfd83a2f159f8fd226b73be66132fd4bc8b13e7791e638b323c9b97a743f50b47b047786f27c7f9da9e1bc7f4dcfe061fc8f1a23e96647cf43e91e998a7a3e97590b330932fd13d9f9825793b2503e96a8f9e86919432a64612d4609f6b3430c92647d9f87d8b87d195a22d26b0de9b23c969f69e13661264609f4e61329b24a60a3d6b2f032a669229e991f67e8bba64ea3))
(br 138
(k 9 16 0x26a97a9cb722697a3c599864d89b839fb0f09a4a9cc2554e1756e255867f06bcbe0a41c992b50e3bc7f4aaec1672f0b397c9cde3f859c9dde49d1ea318e1324d9b4851557649cfe0febb2ac7b1ae2ee4e6b0fe638995da6e5e1fcd7828bb0649edae7f4a8ef107350834f8fd378ff3b1a23255a5987720cb2505193e92f2ac9d473f0fe3bd764f5251f4639763fa54448fa24ebb0fa6b9fd2a5d798730a5c964e7f22693897aa72792b1d1e22649e4a890fe5d913639f56e24e4db1c93aec31e263447d939fd5a08c96f3f839f73b1a24a8fa56c4c4a8fa56a4b2751cb43d87f4c8fd26a7ed651e0f354d372f1e656cd43c55afd988549054be33070a999bccfd6b86b84d478c328cfaa94d4539394790a7992f51c66268b1194d6723be4a7e835bbc92837a55e64fe5f274c87320a8323c5d9f42051e3e9271339ba9a61449ad6e49c49cde49cda871171328244d6e3edfa3f52f939ad5a4d45253f8ca6a4cc4acfdfb3b26b130fd9a8ab978734fe772751abc89a4e15e5ba2616e3fced46d14182ca1d4e1473b49ca69615365e3beaa18e859e96425f4d324d63bd464d478c95686b28cbb29b191465dbbc89946b73e877cb5193252ac1)
(br 146
(k 9 14 0x6091f0f21e9b10fa9bf42068528cc74d8f75b8e91769b61d3c4ccc12a72d1075b9077ecfd46304918bdbbc5b8ff3f83cb5761deb713f3f847d2dde4156f2d0e995a7efd578a33a413dde1d2a73f88f4d946136a33a56e9d0d12d51e5d9593bd4e5bb06067bcec21e81995fa4d45323c2adde9ac3ca9a0707a58a893f83c0c4393f40dfa40d370f9784b696ef3f51720640cefa5c2d462822ad0b8bc3c558a0bf49b8788b306170374cc44cd1616e48cff3f57823d165995f0b2a62bc8b9abf43d89ad2d167f0994fcfe4593f10e8b42a6e1e0b79fc1d1713626c7f25efda987f8b8c19ac3d762ec9b1824589d22d36264fe870c122dfa951363f87b27e2e3049d22e16e981b5c9da820fe5d9472d274c11f73f97895d05ee2968713a57ba411f4b43cd45d9564b49d4d8c19a84eaae072f8788f18e39cbca314647bdc5d946ef01ae7a9d6186b21cf755976519fe2e15f353a61727)
(k 9 16 0x23caf798b574c9c988999a32f9393135c619769c8bb97c9d830f0852ae4e2cc8f9c87f18e5d927519548b24ef75693325e4fd2a51c9c93bdde608f519ee690f75391eb511e539465db25824cc5489da9c53b5cff03186f716651c9dd3171824cd3f51860cce7a3052f6bc64429522a6a230606938478f645d6e660b264aaa852a54b13727798852a447d2c5396b0316a2bd8727055a3caf5496f33748c12aa21c8b748df4f15a91845cceb72f08322c8760c3c8790f3f9466393a31ca77b8c7146b518ec32328bad8650ca5114e618aac9d0f5a965828f0ad30861a3e4e23d46af9cc4c1365ba573910797c3c5198e579d24789d31caf5bcce262a489cd50721ee926a3a48f54a17398b879a0e89a14f7055274af9d845a3caf89ce633051357d8089bad05d3310a5a5e6f12ac39ac9e1e49c3c465bacc41434ad3c5050f3187cd646282a68bb15f3b1867dc9ecb2f282f78cbf45d852d5eef9d8ef0ef83a1e621772f12f4f55e4f49fcbd7612f41e72d13ed473b8c85d9eefd3044d8176db2f7e89aa2d0b29ebb60b5d31878c1182304ad97c3c7b89fbee5f1993851a46f312f91add070a331d6e4c46b8fb617988b28e0e5d0c72bde64bd2741d1e3dcb3a56af31d6e22c1651eb51f41f6ced151ce43e852cc7a09fcb7b394198ab41a3272dee21064791cb708f6194e568696892a7f9ab06272d))))
(br 120
(br 116
(k 8 14 0x1162bda222c4fc5ca781cd449e1e8f8459771f46d0f0539a49987d342b48b8592b8d89922c37a0ca787d066242c5385b61c6e6a22c41b0ca78cbf413b41ce50f8b85b4dc418875d9374fcee3613f4ad355dcec5dd163e47caf15f0f16e1867f22caf62a173989c144d91f5b85d9464c8bb4fd171f0a3cad0653c6dfa11e7f0a1acca189922eb69b9f83faae2e5f24e4fe328327e7e89b13677a194710a4dd0c4dcfe32a78788b1a217c8345aacb711e41a8c4c84792b4fd06811066968879d74faaf8588b30caf2dc4d96e7715e8ba8e263dc5396e9d28c3dd4e619fd731d)
(br 140
(k 7 13 0xa709799a7babda2539868f236173171139cb4616475eea30f75389f475034bd133dda2b71314ed461773b978b0a732d8983490b4d66c1c8b9a28392a4551d41e5e1f45d4e51521f1d899331454e63b137bbcc5c92a2559a14e479949511617cb961b165efd)
(br 152
(k 8 16 0x89c1c20cef838ef85a26a3077a9d0a2269b42de60f33ca36774c8ef1df031398990677c2d471d2363be0e7991d428bb216f34cc545b89f519154d50a10b1311b41d060ef20e370b41d3e42d1379a8cd21670715659bcc859a677a3c478af419de69a8c51a26b74884192f87c543f91640c3fc2cef51c7532d12264bd134792f44de64bd135bb1427d461fc4fa8e0e1a68d8f28522e81a8e3ab924e1a63fa8e0e21c8b972a3858af1fc346caa0c2e2644c4dc3c3ca864bc51d0d365b91369c0c4e62629f030ff1751c2e3a49c22cbb28ebe45d2f69c1c4f90e0af458794fa0d4620e7f20eaf89c2e2aad08728cde17c20f594bea615e8351a2cf222c9797cc20be419e449d539b906874c94e05318479aca1c1e4912a51661cbd8a23aa32b253a1d72fd)
(k 9 15 0x1770520a8a8d347c6c1fcba8a87f26cd396c1c938939fc9b9690b9abcc2873b8d85991f3b8a933938d322e3efd1498fa4e1170722f3b22f271223e8859a67d18f1f5264616e5791f4983c4e5a20e85ced2713b4cd4faca83132169593793a2761047dfa6f06f4a8fe619d8791864e1a66f2168b1228f47e27498a897a868721681a8cf725e79c4e3aad09cbcc91a2ead27693a270b077a2ebb2be76618af89c1e5a50499c6c5d91f1720e5247b23e36c31e607f6198e57bcc8f2de7313828c311e44c8fbcac30714924e9544c93a3c92057d152b610f24ad24baf3266b70873c93b49e5e5654111b45d2626ad8a90f2c2a4a4f3322c95905a4b0dfac521e8f861c6c87a37499a820d871b0aaa16671f21e4f89f5196f4113e4390628cfa2375542ce60a41c41adc8387d47d0647c8fc1d3ea318e29c8fc5cfe42d0751ab65a0f2ad0fe3cadc46d0e8291b3cdee850de42cef3ea8c5b9331f5460faa314e7f5692f46c43e5e79a37591f44fe0b4342d563ab910709da9f4348cbc23d064f85d4889b244834cc6c27c8326e858d91b146458fe2e50b1f79cd60a42c85a26a3226b711e44d6e34cef518699bd0628caf11b9d9fd3f0711f82927858a38391f16ec589bcc8581bd5f3b8386996f070b748b151f15e7d89ab65a12249d5a87cbc27e6ea4a4e89c6ca2941898af16ea39dc1e2a4ac4d8a73f90f49d1ef309189adc29d9a1cc8d9fc8b3b8cd93a641fc8b216af4389c9fcaf89ab44148da730b9b8f942cb93be3e4e52f47c4e5a67d89a8e3ad1))))
(br 130
(br 104
(k 9 15 0x8f0fa4fa8c26eaf4487d4f903236af13e7f6badca88449032da4bcc0fed744d6e27c5784f185a6d783889a8de63cd177b8d32dca38a851cdc489e62dc8f6b96c0feb7799374f8455124f9fc8b6b92637611ae858b1a7c9151919236878d78ad0458616585a72d8380fe899da7c22a42e5a893fb5c3d96647906915b88fa27514f4a4ac32d465e65d1a64ad134de3650c7badcd39e8798f335e5e0d72da9c3f8b2838dcf6a220f3f20e7996f3340c97a0ed314e2e8b90fe47a0ca73987f4dca74fc6c2eef3a2bde328511735c89c3e5e0ee910fb39a0c2bd9ad78d87f0fe879cc85236d716e3dcfe46ce6f39e80df498da0ca4c3e2a19a7f1cc3989bc6cfe4bd16771031ce3679cf479906a38ea647ba062dcaf95943314858790f2dc50cfec3798a72bcb728c8da3e3a2dc81a3c8da15ae26c81adc3ccff431365bc7c4c8af5bb141368b81b5e6e40c34e071d13623c8569c3c2ac9b34c8b8789b81b5d0e0b723daed313e8e8af27daf1b042a3daf0f11ea0aa303858a32bc959aed316e69ccca7bdc5788b278e642c3c95a1e22ca38e9af0359c941e641b15164755e29ca32bc26c44b0cfed71163fa7c1fd864d4a713e539fdae851864f89ba168327d5e738d89b13741092a1536137254acfed715e13cfe2cc85abce71d8783fa268343c4d90a42c9b459192dc9b3fb5e06e9)
(br 72
(k 8 12 0x999e63ce727e9ec30cfe699173ecbe1873989a3caaa14b71fa2ed1b3de321ec851868f3f9136993340c6f1856f250ba3cd1b8591b6985d8c91f50c3edae0fe379747361cb5197e88f11e7f014ce72d47946d31669d88f175aefd92a548d93330d079c8bb176999e6b3928d326692aec7dacc378fec37e9391bc7e9139ca2c6395e2bcd35985b458c737c9427a2a2572539a72c3478f744c9cccc9993331eba2be569fa061dcc21ec5b2ecdf255b845d1f2a8bb26d0492d449291b9ca2b6108f8debb2dd061bc734783f9aebb358b70e6c735cc33bd2532c5)
(br 64
(k 9 15 0x11e2ed46798d726c5d9aed312f87a368ad253246d1535dfa952367b95e5d8fd4a8fa46d0f21e5d9ae7f1325191e9b15e5d92a6bbf44fd033eade8226c879e67f2ecb7256a32503fbcd561fa22e4b1d3cd666393b5d8ab272bb6b83eaa47f2bc4951325906584fd49442c9f396ba2d1e1ae5dd044748344e73331e6418af40dae5dc956e31c638feb720c308fe4f6a227e5f1391ce5e6f12a4e49a7f9daec699168188910f37ce576d74cb14399525b9253f5462dc92a1437a8e721fcb724a9ca8e82b9045ea2f727f0392899d4481d05fa11f3320e85cfc9fc0c2e54658d1f179c92524a5b682fd0a3478fa5bc7d45cde1cc7f2ecaf53ce67640d150f3978a331d1b34c85a2d1e23ca357ce626454851417ea2429cfe698855d95e21485a3d17396bc6446c53c65ae20699cd43e8af538a345ce626051cfeba8b27ea727227ebb628bb5bcce3a0fb579764e5176bc6ec21468992b46d1357a0c9fa1628caf9987f2be371d16626d4e57c3c8da1e47d1b9daec29cfe29c6f57853a2caf2788b1367f819395db5e82e9)
(k 8 15 0x2361f4899c8c57e81598e3ece4732d23ec0c9c89e4ace647606899288f20c9c92d929f44f906b95187d0fa4953941ae4959036b976277199c9fa2567340e4a895b82dd066b88ba1e8fa367f5db153221e819767f21e2ed1223ebb28d061af0343cff512668787f8191f13f0343d767909b20e0626e2da24835d9462dca730ca32ec9b42cff3f0fe1fd364dd4e1ae419fd86518830619dc7f44cdd771b1062cc54cad1e43d1b42cfb44abc28e3a28aaf30d064f88da3f45475761133923687aec8d91f036ba2dd209f62a2c62aec44936d31a65d91d23b491772562bf45d869a8634e3ebb17669936d74a821e8da6cfe30d16d71636b91b9d90746e3abb62a644ec3faed2a34c9b27d72a30929f53644d490738d95e46d77371a63f95f0b44adcc341))))
(br 126
(br 140
(k 8 13 0x29e5e749a43c87944a8620c8922d534111d518e94588f535f623c4fdd2832e58609b74a0c7b8a974a3c1766f5b99a7b857bec8b15e5d9bdd289a0944459f649e4a668a0c9d1d7b8b323cb71864796ef76293b49c3cdf623d87434aa445965e4bc1f771979bc97b0e4e3a44acb551496761d251a2c749eec329c7b891dbc299874327e95bdea3258e8519f63edae30c4a9be4f2f09593bdc299534ed1d2ecd73794e29e8622cc354ba6828125e7b88b081c94a28f206a77489dbecc30595d927a1d052ac1)
(br 152
(k 9 15 0x1564f94e850d39994eb70ca495f22ed322447918412e1e6b97665aca1c26487d04a7b6835cbbba984ca50434e1f4321e5192cbc0ca61ac89b31c45aecaf2892511e65a0b341ad3e29e3b17d165383b0911fe82328f3432a72d08796c5f3c8c132d650e2822897c2891291828a2caf59c943f85145cdc3ec81c9e8232a1c599562bca985f428c28ad65162ac8b3ed4e799795915e10f1b4f8613f8ec6092d488a227cf28351ab4558fe18ead458911228f10f5998e17461195769923a5d9ae54cef1e52249c5dc1c77c6cc3594386105db4e0e8d85f87d04548a9458ef4dc87309943f91e494c30bb3fa64d651166559222cd322ad0e2b491459e65ec50698f2899784f90b594387da0c4290e6151ae42bc8b2a4ca47457d0cf21166922423d4646d5f6f1765195f4323687aa6822b43ba06a72b28b0d232a3d82146459771f48c92a470f42c3f9165d97251c748d889ac8fb4966a24b0f1871b8eda458d3f22c93abe161bc8b0de834961e8dd04a2e9)
(k 9 15 0x8ea724b6c24e58a21ca323646cac9e62a49e5a9525a2b2798a820d32798eb16921e52d2166b91b1125cc3eb214421d72791963b519286505b8d83cc6ec3352931d495d2810454f3495685463a79628c5146ad2168e9464a05db5c87b0d27a4a542a6d747527a4ac2ad24a42d1da4847b0d0fa8b165a9106bd85f220c308cabb43ca7b5eb243d1f0e7252769aab3151ae42ce6a78619fe4f2da48a5cb46b8518e9617c8611944a86bcdd1647cd7439e6b32508f518a725e5190f2523845abca707b4a832c7d0ebb11d83a164b63ea3a7d255a42c539871b2766b8bb35e6a2ecd743eb3250c305147c94a7b4c75d2c1066ab223cd793cd63646d27037ccc6b977277dd662a3ed0b26e0fe77986871b2368a88711b378c2a38e835e368a9bc1acfe6193d255a43d1b10e4adef1d1de85a3a1df074de2b792163be360953be67074de2b6121e1f687ccc35cefacc9e2a21e3b496283dcc2b328efb23a5d84f8ff3b49cc2c5182d70a4cbcf76289dcbcf733512512463064e48d2756a726b869977570ad6baa74b40e0e314ad08fa4d1c27e92d78d8a4c6d038e8d715ba492744ace1f591f66b8a5b5d392ee0e52e16314d749e1f2d24e2b43993e9512b7b9645da762b2afab6878e8bb2bd9a898d86bd2c57912cd8581dc6143c744392ad70a72ecaf0c29b44b34b4c9e1f439290b43c2b66e30d2a538bb23ca735e671b046cdf37b782bcb32eca337cdca21fcaf30ca7a1c742b7498da066094940ca9c3eb22571b40d0f0fe40d4ec1a188926c8f09b87a062f28c95d341)))
(br 124
(k 9 17 0x1df0713243a8264893a065da64f31712740d5a3cd329cc4c3cda20f328cfe20da6d19c93b35cef26228da327569270d749d2b4924ed13bc35da2d36083bd5a911de698ef56b041f67256cc428dde4e4d769b460f2d24e1fc9f10e8f9d8ef0c935976d340c1850f1b0ef34d1b1a703079629866246c6bb4da23bd823b1a6428d381879cc4c23bcd3609f42bca32ed6e296af18298aedde1a2d71473169cb60e3451b3dc23cad2552223c7d35d821e6ab68c9c4ed768d8ad2cc79a8c59aee4eef1229898227c4facda21f460a55aed30f30bb4cd04c23dc7f68b162e184214d230b44308d2c116e46d0349c61988ad608b70c547e73412d5a23b20630ca31ee69982ab93c5c8da4e326063cd4130841927959276b9934508f69ce5827d89c9425aad48889ccc2ec831b07981cf43e89962984818c256a8e62146d31066b8b2b71493fab5821a657c1c559369ec0c8386581a1c818c1112b75ac4c34cef1a677c1e5a1de7d5a8b710683a26d323693bbccaa368c74112d75b8ef2dc3be4a9524a44d6e525552274177ab5220f28335c15e5d9e67a1e4c93f8af2edde3246baeda695292b087d3f92777ab5822771b2468e91d35e5f5528a314d39d91f4bdae24b2f93d0497a26b50af899463bd2f44d6a7d11b3f8ef5189f13ea369c5c5b9de4e4c1495a62b52593cb5a315)
(br 138
(k 9 16 0x6392d518b723c52eaaa357c9489a62c11498e8aaa3a474faa398c6c3055a23a6b68889b452f8c94b0d151c745786b0fe9b6991d2b54713a088e86b20e16af10f47536d313e2663a09f246831b1070b475a2a318a1e52f182a33eaee63070c5a49398c90bb0889b14216a325b135692a2551362d2499a76978c389c652249d0b0de42d2a42d16ad0d744d1629cc31f52b196085194929d775f2271915e0fa795dbbc66913628668f2997793f978629e4cd8b889ab66b0f25a5252544d162a53228e2e1274fd0677a8d133ec2e62f30ad315222b5821135a9f5176892f21677a8c51c4c898c126e77d5546d117683a3634d8226c89bbc8d93b97b4cb75688db4c8e9aeb768cf40a34d9de69d54d628d3943d1e598b734c9ca1f133e822d1e9b13d47b4cb76bc968224446d1e44d6e2267d51d0466a262dc8f28e76d111e6b8879f626c18c820cfa8721f1305bab4c2a9cbc898b723c64a6e5ec50c19dc64628a9a262dc9b53cbd5a60cd49299a0fa41cfc9b90647c6c3ec95470b08ea5e7d4291d2ec9fa8285c6c0f27d315772f4c8518c27d43e4a1465d9f582ef98c0c244ac8f264a16c14a91b122f362828e6b1b305a2183493449bab457a0e92c2c2ed328389923e4a22d5a34430ab52551a6ca90c72ed3231c4393d41abd5ac5a088b4fd1b0a33eaa4928f346d258bc9c56cd42bd9a344419f5470b988d71e6254d1518af60cec51a62408d76886b9f49560cf45189120ed147b3632fb)
(k 9 15 0x20c9ba094434b4479931204c18384f91f5b29c4fe3693a0df611e4fcec4dd06073d0409a2af176144d1a2c6df6022d1e57ce502608af68c4dee3eca714f1335c8988b4fdaf411374588b46d3e0be9b94e2a5069f09f2ecd7aea267f3112a2dd1e1cd3f2ecd753b06073526222da22be3607f8b862936599695761765534a3312b22168b2755659b461e4e4f312757cac4649fa6d9a4ae270f7b91b085cad5e5dc9d31216c17d849d766b88f21ea710653b5ca229e9fce44ec3cd70a39ca1e22c7f6b945363dc9d4fd391ee1f4f24ecac4fcfe4e8f2d75bd044f97626dae22c9b42e1e46d3f27d3913685c3c5b8fe4db5ca331276858ab2dcafa7e839c8ab2de561367f18a22e1693acc4bd36a78783d9fc3fadc22c349fe8223c7f85a6daed109daad1e0b64ace68f5bb0607250a2609a29383f9769b14e45d25170854589b5d82ee7e9b176c546457c2ca33130459949116b3136a7aa853d0e32d1878c345c8598ad12166287f2bd3f9c9774109929e7e4589b315199898213f3f9169b0eebba08b32bc7f18a8b68c3e0e4e48cc3c22d179c84bae88f28ca23149b87d044789f9571953b05ef1d)))))))
(br 91
(br 92
(k 9 16 0x42ca0941518a2a8e430709d92c0c11953cd42349d2167aa18689d41ed4e8598853a15671d818489d52d1473585826c8d26668a468a62cb60ef10639f448e26839bcea2068913ae912251a4e6888912f99a427b9e34d3a6aa7509d2aca39993327f0324626c5f9f966f753a163a11251a6c9d1664f8359663da74a337ccc21442acd3f81a9c6988957859a1546d19a81cc61579f420eaf40a6c3f8f757a244ce0e93a7e81903979035f9ee9124e818ce26c9da8e7e699232cc4d967197ba147b8f791a0e0fef70fe4fcf70353a764b0115e4f83dd0b014e88120e4056685518bf27c46d1f41cb342a8cc2203072cc3dd129f1023dd0a9b073216469d10740e5e0a6b351859cac8ccfdee4fc9fc7cd723681cc57e9192810b1d4960ea30bf8c878885989e63b032562ce32f70f1aa9ae0e6bf10aa398c6d4efd1455193a27521428d31fde21d27d54892a3f3b26c4eb5e362a4a7a8cd18583463b3d13f2b14e215a319496061366b8d73fc6cf7156d304ed04fe5053e4dc0c4e9524ecd73f84d93935c6d0b57854c7cd76984ed3e6b2ac42a6dee5051d0fb192772581cfd122749b0f29f0359e53e4dbdc8f93ad309f8193f8587d12242b463ea35989da7cd7046e7ed74891b4f8749bd36af26623a5ba5859a441bd229fa48af53c9b908859f53329642b443eabc8590b3dd3c21566214fb3b09137a6e7ea30c620d521ed3a1dc3dcfcb351b4e0f05)
(br 107
(k 9 15 0x10623c9b20e8a137215aabc4caec2d460c75259388eabe0e4f42be4a4ccb529d123ec8457c4e2af325a06ba5abc52d3ad32ee4a3145dc964249468c9e1a21a0e6c10e69d92c9c07d92a649d3592555abc2441c47d35a649d92b4e262b42bd8b3324e4ac9b579a67d29c3e8e2484c1428bf44d23251233ca5e89b462af91329294e434c5494a739898ab50d15b256984495b1b233330795698a86a6423caf2ee0f2529e5e13327061a0a4a20d331b5f84c93157c2c265770774bf416a9d08d494b535a647492118259ba6167393855c4c27a9f27e93a6e4685899899ac3062649e162d60ee95789d89d2645aa7e17210ab4795f136992f27e4d88e994b54cc844d93f4cba42427f4c8af4dc1d77011137c8b52167d3462a030a4506242610e3154dcfc2253e495374b8389fa6c99092abd3627f214cc1d764944c891215a22464ab345409192a7d668ac2c8ac4c24244ad53a2430b106bb4cc1da64fc10d9fd4512990ada2438c1e1ab50996287d46513410fa48891274f61230d09fa5c842649f3ecfe0f252de9784c9366d1ee7e10a9915e9f8381c55e9b29c429229f8ab463705099125389129d13a4c9153e54e79133051324eba4549322253b5f3f89487b42c9b90860ced0b92d5c2e8f93c8b5305d32705b24a7b9e91b0b69d14e7913e424f52582933484448f660c9c60c95d36f1524d9322b49b68874a027b26d6b5f4788313a7b0834c87b0aa3e9fd4e4dc1426506274f64dba67e2624c61a730ad1f49624aad3dcf41ed3a8d88916a7d6987d2249e22443525259f4f3210b58687d0e2a78c8913e4389413ecfe4b05119829215a83da764ae94f87ca748da7cb310b4ca0d7f03)
(br 87
(br 104
(k 8 11 0x11d4c480c9e161d4838ef8a9e55a8f0f274905216e9202868618ea0a2971d4c62a6b44a7c51a1a1e232c368a2b439a4f019290127e0a13e7d23c809cca31de3bc891e53e44cf15682acee026b8aa643ca268294649485c543151585c4c4fe0e85a3695c15060f1a5c2c4951541c4d0555a4498a261d523454899132fc35e248d2728d138091b28c48915144b53ec4df220323226f97b897c6c26e9f8dc548e9011f5191d31d85cfe0a9b)
(k 9 14 0x13f40c0440ba491a2a1d60e0fd91a0e814e90544c8348b1444d22ad11b2450652d2b48d1b23a9d35901123055d88ca02f72330524e89ba536890e91ac80a0abb448449069f2458a45441c0420d1a48b148086b8a89f4749182a24c33306b28e5a3dd2120f2d868a69821aca396c042250790c36aa41cf91f30da282ee4307226f96294b05ba0a6c26e2651c2c98c34908ef4654628c77a6e26f318a569411225055b134dbe426cd626e2651c062a24448a3c184bb83a2a7ca6c404d62033b5d93f4da260a7d0814e9220de91107a986d9f9050b232c04e930a05362ad1e26c3ca3c9788326e267ba455a242ab08355976910d65da7c488e61e480a74d624282a7d7622a5da7d534d9bc41576558e910134a624063a6b20abb4f9133a4f74153661448a3107414a9851309ad129f10541946414a32d92f415769109399c731851242d05368bb1860e28c42ca3130ef4fd46f3147018a94112230cb48a89189945057ca6cfb25131455e622a4560b2b42c6b808e941482c2c20b154f9ac203213a64a282289ae2a202909f4908c280c760abb448fd1d2bb10d3f483a1af1a2a4a5050111ef18a9ad5a24f0143474bf474838bc46586d143a5013f6821e9133a4fd404a242d0d3f430a4f0132c945687d1cde68083eaec9f2b489a5f01359011f5471513f8ea4a1f68a1123ea02f941c4060f3f97c153699105928839c48aa0e751661a7490b0f9454c195a16731ac4c4e240aae021df1b1d212e0b2b1053a65644ddf0b040c363a47527809326b20259e3a56480cc44565677c751eab448454ef809c47520225a90c1c80cc5d28d12179a0a7c9218690774913435073e662146027d22a3de1a8284fe4a41e42f3749053a4ef80a2536b5))
(br 77
(br 81
(k 8 12 0x26220a7d3462a2628eb448e9f5f2495660faf92cc7f1f0fa4890121b1513af9938829fa80c54929a23d8fd988b54543ec964ef90c28a8f646663079f925474f945424a7d98944456022466213b5b9e9ec495012760e7c83f6cf3b3dcbe062063cd01203039f90d0ea2ac064e8124e23a80cfe067d599bc2033f58e0e22b3f85856cf73f81897c341f62ad18d88688cd04fa68c54435258dbe6260aa30a9cd113f0fb1b539a2850fa16c5125a1f4a26f9291568a4446d0a1948d9464a282510de5512f2899e2a9923a8088ec6d0142837c1cf93ead662ef)
(k 9 15 0x2748a8910efa29f5f31b23a86a0212264c6e2a7cc0c454f9405321417cc6cfac71e68096627c4356a3e5a2ef27a9793e16b0d4f5de678d93d24b2704ca4b2f7c82d6632f77c344c5defd0ef8d9210854c8852256a0eeef3ecc67f0713f91a4e4fc9fc1d2790837cfcef97c05763f50121a44df244e027d639ac928f94fa5e4bcce57c6712533cbc3e8cf3f8188da072f25e6710280840a658a2326d3e8911b4809846744cfd7613f929f43e58a80a658e34497be5030991f5f2c789c1486a025a93f0b593a4a9d81880925819f4406629190536a658e1078f9079fa6481a0e7d2028390720a6d9fa0425f01968809867e4049fc1c92c0e6224afd0b5494bf0316b0193a2576e9232465258182735b2fb44aac949d0fa2724beb65f68896d1c378bf5592a44b58680aacbe1ad1233254292505192c35224356a5f1f22748559a3e022073d14f190912153229a5f067449c56a1e32f53c344350a14e854086140e8227f051511ec342f8df0348c94a6862cbf259f85a84296b3f9297c7c89959a3e4e24b4d18e2d32581a2442a06f92ce5e0b50a72d6aa852fcfc5aa7e47018e8c729678c8c79863d3c1f58f1f9c8c792be626f7))
(br 72
(k 9 16 0x10d206d11d41f66268c54819fac508f819fb250bb1ed5a2ed3255cbc4498a59862a034123280ccc3991b40cf65d90359c94494738d91b495a6d14f8399dcc51a2808e68f2027ca0e830d1405a6b32ed321669fa072509fc9606d155c140f659c158a1f63286823d3a732cc4796c2f98a479663e82289e8927281b153a569ec47aae4a0e659cac479665b11e59925569ec47aae02f7092ab43e532831ce3605f4ed328313a7313f9292cab8189f12525acc7ea728da662569d9ce4a3c55a7b2adeebf099494e21649982fe073b42c7b929c56613f2fcef2d9313caccfa4e50d40c0e6f940c8b2504fc6e0e1f5f24947159c143b8ef4194b1bd1f3bcfb1568a8c7c859b15fa1f47cb4525868d124a56d258abe4fd0b32ae1a92c0c2ce2b01978711f4435257c96623ef94062ad1519154342b4de3153242d4192bf44362a0f71b92be44c519315fa869312cd0d0def992c0c8a89928c9dacc9d2ad0b92c057e4642cc858ec043e8a30b6b368c3416d1e14b8696d662cd4621a809f2ad3d957257bc9c5691e0faa90c547a64e63e4629a3151a70b206283153e63641da622a455257cc6d8ead031e661f6831b8a91b82aa50646cf91063bb454612740e4a891ee49606c50f734cfaa924e1fe061f333345257b847a1a92c0da6ad0ef3e4fa3bc7722a309f5a2a33d8ad1a681c94519a61a72d3fb455713)
(k 7 10 0xd31fc69cc5010d30d3b093cf618d0b038c6df24b0e67b827c05a67b47aa48d83e6367b8ef6092ce63dc306067b964495f2819eec93da9c428da3c83c90a836988d8d38095a6b1033c927609a6414f98da0cfe48c69a3715236f910142e2ac1202c939a641a73941a0246de612c379de3cd2f3fb460e131344962636b1ded1419e71b7c8a2a3483608ef2024f262309a280a14f6a3))))))
(br 100
(br 107
(k 8 13 0x1c6629f1193153e2829dc95370730429d131352370b45afe62ad047a6ca727e3627e0e24a8b13629d2545cc55a60bec13f7dc6c9fa2d3622d4ef311249e62484b324f319284c88990b4d57e8b9294f315683fad44dacc494fe9f8392f49c3da0f0325e26a98a3d4e5f9354fc6df70d1e63166693860846cc4c18eab453845b153e4dc9606041e4a1be2ac14aacc9f69be42cce645822e1ea727c339169192740cf619cd322d66999283dc0c4a89f4289569acc27f2581890ad5a69b8392729cb3798d349449d253e8929c49fa1ed3aca541ee0613a4acd5162970f3fa9d8301)
(br 102
(k 8 11 0x2fcd6990e2a3147190a338cc4988a38ca0e29ca392bec5d83ecf69551bcc41d4e10f9e9ec2ee5229e5b074abc463898becf73c54e4949520677952bf12a938f13ed3603fcc56a8977aec8da463ee4246c92c0c8dbbe622469578a9d320e2253434ecf7031033d89924678a06714d9fc2553e3bc5a92a711de995383887f9fa363bcce994daee0e14f313c4908bf98bec97a4a495f71513626478a749553c1d470d)
(br 77
(k 9 14 0x3cd0725f0301fd6b073890a40497c35154caec25e8b56b1c779f221486a2ab58381bea72f81891c1e02d311b78a1646df24be020fa1c56a2367f4caec26642d38386998e9d8ef3dcbe071d0553161a4062a34cc71f68188580a664a21af140c988c74c62afb24af98d88da067f0e28b10345acc3ee6213245c35e248e023ee2a22cfb7cb1d5a2147f24a4291546d32bb1254289954b4c8d8852760669885202995dc760e8710d34c86a021a70192acd327995a950799ce1e13256aa49d8190f21ead4589ec1c991321df073b81d482f94051eb50478f197c552345ab5a611b8aa6417e4622e2a25e8b7cab58f1320e20725226950fe40c9aa069fbee6229de2ad8a8929fc4fd4e9287148531a79bc194954c88acbd4e2371541cb35abc459892cfc8f10346ce29294f2f98bee1a13181cbc93a3b3f1277991349e5f150992d63a47469cc4de47c1c79a0e23a2564e6f9792f0ea4296b2747ace020fb93c543c62aad12f8a8b58ec044fd318d9274c5012556a25f277dc34a291342a829093f0d28ec9e0249d030e2859889548c95f2a3)
(k 8 13 0x3162a2661abf2ec434fb47862c54454550e65d8f6c597c3532b31454561a1670d17e60be64a49446cc17dc541c5f70d4aa8c434c5599253dc4950d21ac58dafd3e1f3255190d404c52741f4894347cb163640c1c50a62aee0e9f11621af140445c0d7e28677bc44793245c058ead0c12027898245ab4aa1353e516ad1770732a9c8c87ca9c2aace1a1c440e2ac110af15686510aad2768f0992a8939ef2f42ace02a343c744c8fa101989f260a3c45a1d5a1038a9f31b18e4788db1d0e1533143478b143e5e27d45ab57e4547cc94bf22a86a5460892be4c156a1d461cc8d9193bd825b21e304777b8a2a6a97a36067b1823da8c9882633538ab61a8b0b52a4f6132a9304e615a79aa519459f54f13))))
(br 145
(br 126
(br 97
(k 9 14 0x7110eb30de3c9e2c508dc3445ba506464e22448b808a2a627120c2fce291628875caa486883748af80887c34e917e57c056617e912ec830bf48acd8a991458ca1a2bc8b808af2fd0d0c1328bf2bce3250aca2d7f015992517e3f8959fd5e7120d8a46cb32a663a1d729d05151d74cfd165d91d47dee3dc8b05f97aeca991659c3d0e19b0d4947bc042fa02e90857b9d2b963824a86ac53a670613c4cd38a2c38aecde1ee20d017490d66aa4439ee74ae4fe9b02fe7f191eeb907f9fba63a1fcaf41892a62b919a10a929c6b22368598c361e10f0f2bc4689d8ebde0240419471acc3486cbc38b344c90ae95da9c215625658216657b042fd667b4882fa6ca720e8ca1aafa38c72ae66a2aaf958a597351505270b39287b0f75186d661e25e7723e87a1c9697c8d87b96982a7032d651960abd76135b3abc459766387357d3c2be6b272a68a89d2be1a22c9d304af9ad660295)
(br 87
(k 9 15 0xb11ee66a24454965ca444ad1ba28ac962734567666a5432a6a454658c82fd235517f3156848ab58a46cc5555194a89511248ab60246459c05070b9aaa631b172809acbb99858a0c959ac97aec3599a58a7c358e69d05f2ccc1a28c52b30d2ce7666a54255622455a3dcb1334e29b929bc868244c156d544652a17f1541d5ab306f4888acdc96c950738b1438c368a1667117f190f726cd65f96701166123672ce020bf8aa46aaad0e2c58e89a8bf10e5faa58a5a553929c4328a9978a95fab6628b1722548ca0212c9b2ee4b432025cacc9aa4b31162404bbaca622ee8a2d23512d9b0d3888e832c06b298a242cc965d8f32ee8a956088312a6312a6f1e2808bf98a3418d76435168756a9c8a82fe2b41aa97217f2909120471acc558a153a0d149aaa7599285d89566d461a334ab99a7bd149fc9e3211acd25686cbc5c9822fd5b5549446a4e2aeada2c9f8dcd66208ad652a7bcec9797f3125e7b84ac36b32780bec4557e2aa65988713c51528a989961a2fc21a7dd650e5fc560226271224388bb9899b5321a515762fe2a66bee4a0cd7dc95010fb49eb25459a2c4f1a2c352a99)
(k 9 18 0x22c78b1c7caecb3274235164c88b26602788c530a7c9792524a9a90b313a63649442cc4e98792546497c05ee21e472cce95da9c7b8ad097a1d5a25563275d8990258f7257ba7c77a1c404c54c90f275987b88ca4a71315169f2367b8aaa031545ab43d8ef39898c6d061f67359c9d7e91176314e9435014c897aecc77d892b4c8093592aec1df4192a322ecd331e02870598ca2cca35127f419286f29e3208553d54b380bdc4fd1629f015d89fc949fc058e46cf71e24050b3f53ba63a1166f116d31a6b30fe4588b29c53865929c4a8a369913245ab411b30a658a2b4993286542d64389322b43298a9937cbd7623efb15a8b08662a658e0715da2445a1427d8a80a65a6870fb4058e13e4bd4f1b9aba4929324d5253881bda64d61e8b10f46cdebb56ac6629b0489c4ad19cde1ec8d8f66107b4a9ccac8a240a6c2a47b9cd3efb63839c6c4e8f731c8d9cd3f2518e31c8d9cd3efb5f83d8950b69b2764b0f11d929f6f708792880a5480a74ded35984387ba78874da14f723a3be3649495d3d31879cc4c51b438f25f9ee20c9f49492cfdd27f53ae4236830f72522c1ede29512ab94f8832647dae4a09164ca7d36232929c41168da33374492a9f5d832931388e94353153d068b0b9254e6095a09858e495ee236aba7e83225169f5f85f9de2e4954fc6c92a1a74839c6e630f10f9290f7491d8cbdc4fd063a53e8b11b308997894338aed4ecd)))
(br 116
(k 9 15 0x44ccd20e1e293c34b54c8d726b0120e80a2d52c30465528b2b5f61729d172a980afc83a022c52a0b53fd0c6baa480c9cc54caec839ee8097220ebb2170f6b880b0c939015db5d3224e6f12742e1ed74eacc968cd35e1a4368a43c92c046b8cd78c36a21fcf70cd35cb610ab9334d73dc3c19b21838cd25a78a7ec3868cd35e1ebba193f1af1b21abb3de3219a6192abb3ec25a9fc75770115908546c758666bde6aa723642cc5879017b90f15262bdc9298a1fc549ee027db1d72255351454ac650f3dc465770742d9a233076ba7c6393e0992f8a2b8d144cb35762375b2362167ea78ea1618e5d9458da4f197d83351d45c84515598687f2de6790cb48e81fc6119cb29468a8ec850d4fc6e0e10a78a9c8e8959a88ea2d519091d9681de871d9faec4b5358989ac8461a6b2d24a9acfe3ac70871dd766381ee9ec72f8bb3793525ac327eb53fc9e0227d1302aaa734cd63b017b921262c52269887524e95262b580cb4565e26ba262d64f0d132344ea27f4f02dd5642799e2a742879a2c90a643f933413458b1d116669769f8cd4fdee4fd310bba9a7ed780c961e9b)
(br 121
(k 8 14 0x3e98aaf1319a84dae49acc4d18ec3c28662abe5b071de6285dabc9b9383ea9c628fa4d916af898af12abb12557a6d9a26cd724e27a08360d6693274652a095a2a4f1990abc57b35f71505692abb1ee93acd2204ac9e2abb4d9ae314a5bbc92c4c89a920c1acac2959e841c4c2ce7329eb3a0cb6950469c52a9b77c555ef90bb1ee93acd2229c4ab1d7249c27c8b8e84fc7566f711d9f8b7c765e9092abb4d9ae2345d8737da2449df6832628b16a4c936545192973545c4c4d62622c9b116b38ebdc4b51577a3253d5944e6a4d42d4fb3895a1cc6f20d822cd331593a555f01)
(br 131
(k 8 14 0x14b2b4d313138aec4bc9f286a293251499ababd772111950d5e136a72bddf1b0a766866a9ca5abca5a6e630f1de3be1e554b516abb15e4db4e3a06b2429b57895136b55dd0c988631828b89c2c4d89b254ad57b4c599a6131a5a1c9557bbe5b01077a6cc38d84763626cd730e5b4323690b157612138b144d8d1304d620c4196ca59ae6652c304d1aacb50d297311834547636ef578a79524cb5c4bdaeb30be184de2d4fe2632d77a6c515254895252d2a5d896c95362ed1d4cabda6f91762655e2ecef4645d88b0fa45ab55e61b167a3151b07d4db4c62aec5c8af2ee8a1a2af4a8af27cbb629c42ec4c4ded34d8d35c8a196677d14a19669510e21ddec557ab65a43c26e1e29c4ca6d76cd053cbd7650cc587b0c4191629cc35d9315661e2d450d77454c8b894e34da34556abe1af1)
(br 96
(k 7 10 0x1ae5389542c4ac9d5efb12712a7f6184ac95ae8982c2d757a541f69557ab425566d312b1ac4ac6d5eef8abe461845e4e875d849c9537b0c1ee1e4c86f4ab5c6b9de254de8759897aecf713587c4c2332f5d85dcd61e0f70f12abb3fb0c454aca5f352644d4ca955db5d4e4d4778de4d4ef34a2489a3a21cf792897c9cef8aa4442e4a3be2a9924e8ca6a3e4fa3e52211b3512f939df15aca555f01)
(k 9 16 0x3353e4d898c754f0d3dc6b8bb29cbf27c5397e4fb5e1afb11d10e4dcc48e87796c9b66c354e09b26aa798c3c43d4f0d61bc427ca78e84a90f0d4d8869fd86f91f20af6898af98a87daec14ebb2bde34309b489ae2bd7626de22bc2cd5ebb7dc9c26e4eef868c32bcef0594aa9557859abd6b27176136af9387ba9cb34294b49cd724eaf15e5da6d6b1d18e0d62cd362cd76af93c56024c4f91de344c57c857c9df71517e578af619ae2fcc30e65db5cafa28bf2be4e0af93b5e621367120c9519a8ea62a77885d98657d1429d773117f1d7c89f29c9b2bddf0d8d9130af85bec4c6360cd1374b98c3ddf0d061afe3646c8dabdde44da61ae9f2ed8af922a0ee87087254fe4db0c34d76858954db5e1e1fd174ec69c75ef0192a6414ba2c951b3455e35c49e82af7d88723646cf659a448da6c0f24dd2c439368aa4446ec26192abc4be3631cbf9389b25ebb6b92f46d1512a41c9d5efb8686292744e172d09b2161e44e171d2171505997653c750e2ecb3489450d331e5f4f0fe5d916a71a6d14d84392734e5f4f28626e5ed157c35e21255db5c9ca3a92c4c9f95e35caf9685da1c9b1372f93893aecbf23a8714e9b24a315a2af8dc3435caf628c744c8dabdde2ec4ca8268a6ca4c6e4f157c84597e1328b63859bdc7ba2c4cb1c2365ebb8ea1c8989508d43a4f2f5d96625f1d49d7e9107f13549cdf2f5d87f6984552d8ecbc8eb1c86a5a9ac3c9a8bb96c9d0e2ed434a8c734e261662ce5f1d7ba6c3f9ee5f8831f62a4f69f1f69b638d11bda6b925e86a3a1e293a5b0d4a8b312a3450f43136145162628b3ed1b2f9a93544c2ec358fa59a6e4f2f8a88acec85a6b311ef1d92abe02ad))))))
(br 154
(br 96
(k 9 13 0x56c0c558ad539eee91163448b55874ab48f5188f3a443d0355cbd4f0118e4e9013dc45bf4815582cdeee9404d1103404de6885069efd3dd013aab54621efd1690ab5597a1e20256cf4a347c0c749035691942bdd4f1d2020de43d2f1bd170120622c879bdfa07b5ad6602955989ea321a4554c45a8c725465d3030b640cf619443a7485255162068791710f0f4bcca89255770112f28aaca544aba6360ca872b29587bf54ed712a2aca77b89d3a41d2b129e3687a55fa07f44827c3d1e8d0309fe1e7b90f5da9c5d9662cc87ad6b2950aa31cf7167278e83f91eb5236b223423e1e6534a7602c308b053cc512568d74ac55e63ccad7b88f28c4c54e8914e85ba437915458bb4554ead12b87a36a285069292c6d0faca55fa12d3a8ca8b1a245a3c194b52587ba566f0ca6953a244552744ce64190e464de44c308deb5aca5430d1e30cb54495a185594aa3602af)
(br 89
(br 92
(k 6 10 0x27441512af0ce19d365390307b6183dcacdf0f4e830c94879bda64148121c78a555efd2062555ee91033ec308f30b0c26890137a6d02127809bc9f4a8f340469a1c3f50177a9c4bcfb809bd0aa3)
(k 9 16 0x26280a144488580bf45d899aac8b7bba48097645ab480a067b916194715da16164859eee9206859ee7125f01428650e2689e55aa31a6404d2202799d25f0857489d80a3df60ea8f1ee749e64be02202f378a14434408d30147a8da2146225d28f5a8e90b17ea742b65e79aec8a895105493c61a12f504d12aa04206b234a5602a3378a31fa8b17619442e068aa1e7545ab422dfa2030374a2428ce99f8fd405a6144259a487458a324a8cba490c05f65a8f343da28598851cfcd33dc7495a4e8404aa8110140e4a9d519bc87847bded628ce98593f43de68b1e64e90b51b4480880bdde60de7151ad63a9b1fa80901202fd4e8671a35940423d564dbcc4d94e4053a0e7594abf61e2541e67719d0a9b10d405fa9d7b8564d30f4047bba41d63e26271404aca561efd1ee22a78959a9a968f2b29587bcd16c311642c4d94e29d765a8a726d170374887d441ee073f1864a99cd30de4a90f53aec388829bd02476029d07b9f8de5ad7e858999c4814c63e0e240a1d05101aca561e8b7e9e6d70790f2d108abece21be0222a7968a1c4b4e23ca2d5a10d43eb24650da28bf8e9c4809a27523243cf186a023ed86694e837c0442dd2f121a87a16439844386b9e63aa2cb643d0d484f13288f5a92743c87bccde7122a3ec631e66f38a420def3789e52a3dcd10d3051317da4f011f68a88ecb54180ab44063a7d847c9e16e924e50493c063a1d46598bf4414e95a93e20a80d2d1549d1e115809d516475192031522b2b49c98c3cdef34493b565274741867dc352a49d151770fac9018ebf480853a3e3a7d8d747616e90fb4d8a74590f47485a1ef116b1516b2747bcc2d4d1858f34344956a68c2e4e3dc97bcc46516929a222dd30b8ea8d02af))
(br 138
(k 9 15 0x35cc307dcc4d16ba7c3ed86414fb6ba9c3c5315a9862629f7d8d727da29b0cd206d7538cd5a8cd35df61f661abcb515e61919414fb6ba9d0231495a085496a22e7153c0c4485fb5ce2fb988af30de20956ba7c7792aaf0d782a9da28f086a6c955d83888b42886344f69b0e21c556af8081f65aa6d770d19a9534636334a7113335030d05514e479a6270119a80b4672a305f99a511e51626c5fb5caf7d8cd1e45f8d54e1f6af30c40959a0b5c06740bee82cd4a8af12ad733419aacabdf635d4e235868106ba35f66188911a7153cc4578af538bf61bc61a186ab29c9b2bc4d91e29c8f7882bd135946a1c27ca96b9861597da355ebf1273ed3611afb57a8c578aa788af18657a34f1aca5602fd08f4c4fb538fb4d8a76b822ce22a41c5169c96a8147abc11eab2669f29d16113459c445a3d5ed70e230cb526a260af5aa8e4e9b80853b5c57c4c5d9865586397645b353e1f661c6c6699c89a2d363f47109fa09755e53cc45494e14e8b6b88b4d838c4c38c155f01448af282c3282d75645a961a0b348f9f62058613e539fc38a2dae0e28f10238b5c408e2fb5783edfa811c59b4914557987190c21ae8b112a7abcd230c389f6af1161c55ed7acc052a1169f069215e244d0254b0c2a5865d9169b06f3ed2a1e481102c34788f26289254ba22cfb38abd8af3103899f646c40d1b53bf4fb98825f1d45a348ecb60229c3ca8da221aa73ec46d4e145f618451146a73ed1b31131539277dc0444cea4ad04809f6d14d8fd3ccfb14e29de649d3714e9ba35f731037cc5fa2625b42de614e9bcc5f74123a273130b6f33ee8225ea72628b1e6fb46c04809f6d15792d2344397e2fca214efd3cc5fbed1b3125e899133ec8994f314492b41345aead)
(br 152
(br 68
(k 8 11 0xafa589b2ae070f053b5c9f7d866a9c4d95eb57787d9de9b19a9f0d726df6a742c6c2bdf6ad18622cd34d92757829cab879a6b92bd5a06ba7c9b9f92557c85e70115627e8b57921465f626cc72ec5aabc57c9e021254f8832ed4ecd08b2ed524f9214654ed71f65396a144679290b44e0222c7d94f3f8ca6e06e915e0fecd2bd3e4d83355e9b2363891ba0a7cde1565fc0c4db1c8faec2ecbf5493e27d1f4dc6c56e36af7d89f0e9236bf549562fcaba36514fb5c3a8caaf03a90a5166875195d29b4589f9163cc0d0d0af3c99a43c3c1746f1e50a2fc8732c6d4efd)
(k 9 14 0x5a957273ec35ce23cc0d0112f538859294108b2be5e8d80ab45595e3347114e858784595e8d1368580bcc4da4e26e9fa2d5e2ecaf49df645c4285aabd1b2115e4dc9e020d72ed16a908b53cb5468cd47aac35d16a710a10b1942cf222dae234795ca7c4667ea78ab97a6e06e908f3a84d9d5520f26f29c8b56861aa485a1eaf0af56a2c459864d9cc22e168f8cd87a7c2bdf6539870d468618c345aa49b216809f640c69b5e4a9f20626cbb0968b87a9d0afd0c329d0a13e4dae455c2de609b93847aaca726c9f2be42f310e23c8b21e82ad80819a8b4fafc45abc27f0b57976938a726c9f8dbec8b8bb05ac2d1346abe4223c9b93c0423d522ec6688f6ba2d4e24a8323c45976a711a4fc7914f1b41ae49f842c9447ad6362b48f1c516d74f84291eb511b4967e9f11e33a174f4dc0dd230cab22c45a0622e1e1ce36a715235caf56a3c4bd0e66857c2d1f748ad2168799d6239a6c3884595f0b1552c64a2a28553c6dd25c8e915e5c9e55a9f7e9b4748e93f43459a1d3030d34194f1b6ba7c2d49f8d98e69a6c1a259668594d90122e68bc572a3428c72d440dd2ab087869e617f0d7e91b1af0374a9c1a2591c59a14eef1bd36a34690d4047d8c378c6c28d7249d130d32180bcc49c29e331b7d88f26cb91065da9e0627e93d0602e91364350f14f1b6191f43d1b5cbf55209b14f3d1372f44e070d075a0837a6e4e21e1f011464f837a8c53ba5363a445afdae29c8b43bf55a7b))
(br 68
(k 9 17 0x93d4466c8466c641f72157c2c16b216b8338b545c859b030ad1aeb5a885ad442bdeed134c34ac90da8bf4344fb85a32119799d2696185792a429a5ae1f70b45ca19af0f5cc04818d17b8fb0d744cd24b6b22bca72d48166d843edae618ef0855393e57bde3a21447ad59b510af7bb46361ae57a3b515684fb346b8d7a889f35da21a2d70d73889f26da2cd47c6c35cc38d8cd7b976f382889d0418e9b8983fa1af73ec5dc1586237056b87b9f7194355e692060d781c4c61c6e0a46c2d5af031366195ef786d64858af899a2a0a3227cb529c57bde1acd0a714f417bc75d24148dd64ac97266a0a810cd868a73ec4d94ecd8d9258ed44ac853c6d9a26caf15e8f2b453a16e98ed05fa0e954b0c5ac9c4d87f2ed8649dae46430a731349d5e69256274b516aaf9392735e2e13649d5ee93ce27590af4389b7b95a15e4dbdde635c9b17693abdfa2ac9f26c2366693abdd31d1f63edfa79ae6035b04d94ecda89a214e4db34acb0c7d98668b5e0a3ecd72867d845c2d5f015683491f346b2c335c92b344955eb90bb8e97249d1d5788b23aaf6bc05e64951f10d6ba3a47cfb4957224aaf27ca766d443364b411ae43d7214e579aebf3de3b017e88590193abc3ccbb82b0c2ee0a808b581b5c46c8fc1468c3422e2f016b85dc7c7b9770d6195f59216216af26dfa29caf24e85a6e031d1f68588317e8b5485f21ab51fa7da16af4d881a1741484d14f892a3303176fb53b35d33f)
(k 9 16 0xc312582a6cb91514d8619af05628c75c8af1ae2ecf78ea6cb980bcc336a235c215ee9b8088514fa8c95015cbf46b9365c89b80ab40bb66903405ae8b53847516d7045c0d4e41b3440d0b3ed06b94f88fa3638c146bc0d0b40481a16cd20285a06b92821bd2f80a171d4dba47d96a25e90b4cc70811c49d9296a2b54ef70a73f98ee92167ea0642d0380a8e3a1f66892aab0d1698fb63a6c4e8fd415013a4fea70fe1845f9d2a91d2f163a7c7da0627d3b27279d3e0a20a42d0361545fa40c8522e85d3caa9d27dceca09f72780a8d720713463226c9d1c64b051512a271345470d038a9e1a92bf41032fa35562e5462fc81a0cb94f8c74d8fd0858ebdcfb0854f97638c0d4e28cab29c789a29f206bb4aba59a1a30521af103fa6c629729d82bcc6889b29de27d8a926c951c60ae910d495364354e4a91b43d72fd618fd1fa74973010e919a7f45a9c698b53fa6c2ecb5829fa1c61a116ab206a72ee029512a345011f680c850a9f20a13f1b11701798952e5017ea75ae2d4fb068bdc235d2f1868234e246de30d7e81a5769509534a74799d2a980b0c21afd206e9389a221e819767112a429a602d71a27e8f712b170839087129d1a0d3214ac0c2fd1a4ac2dd2cd21634429e870f7885561e50e36f17e831df692c2c3c54669c5ca79af0f80ae69a7b))))))
(br 64
(br 138
(br 172
(k 9 14 0x46c8b2bde681a6c40d464d95e60bbc9690a3ccef5a9c45385faa4a7276af4793220c2bebe939de912ed46256af156539461f63f54f3b57a0c4bd365799b0f25e4ed5e66aec46df6839fad738c344c8af798cd2bdde2bdfa2ec4595ef34d8339ae3bcfd5dcbe1a8920e609494b479cfc3fc6c4c9e6af4d91b0afa48af3064a15ec1293418dbec578af5992525a2ccf22bd6b497dbce4e1766bc6c2bdaf07699073cc3c99a2be0e2cde7250bb97c35de3ec49d0354e832521e0ba48cee3615659cee3e166d71f6af99833aac7dabc788f2b393d25fa95127488e65d87f2ed4e14197c9d4604abf4f393acc7eaac93a8cce24eb312f176f31f6a0a8e4e9b1fad79f89b0c335e5efd45892a3cf308f28e4a2572517659a64788ab5a9c5e7271e68ebbc5064e1464ad06664cd279da5efd5786b9464cd5f0769c047d8bb7e9e62fcf3898bf6b9073f4f361893a443cd16c31e65da6d661863edaefd1866bbcd56116618e30711623d8619df6fd12a1e4c31f51e4bc82ce4ba38bcd5ec5)
(br 181
(k 8 13 0x149464d11e69cb14304a324a80ce67e12af3959a47da0e465e67d2927e9e64fcb3839f69110709957c048c98efb2026292afd9db0c23280c16720c582ce54914e4d8d33f52b41c09194e49cc144dd04fa27624a8f306834b2828c89b80cbc19c8f57c1522d70f335e929c8c5a0835e5e79cf48cce4b0901316730513651d04d208d63aa4304e609719232a0a0c8d45a9c9e89b1068b479326092b20c77a6c9ea72a0a2de6af082a0e728088ccf5394ec77d046f79a8cfa31c344fe45aac7787d47a8c30d1e26d323bd8242cef51abd231310d346721fb3b4169222485925778d71f6677ea5428e1677b4682cd0ef133071de29e0f49207396889b0e6791faaf1faab628ef1de69c1c4f4e277bcc4bd0e51bf6031d)
(br 190
(k 9 15 0x1469c8e30d12f9e9760e649e9f3d798a79872f4ed41aa93b4f5416ba541aef35588f57936c521e9c955505396bb44379017d8519bcb52725d90780ced5e2bca31564dc3c5054701898fb11f012024abf58623280cf4404c582ce44d8c547d0460a5eaaa722568220e7ea54ce29e2f816b9a47d93931460a731983a0231414739a9c65e62a479b1480919485e73b6182ed0197a645d92f80a8c7db044c92a4d9464f492c855ef3938234833cd16a71394051e4c98248426c83a0bbc1b536465175379abc9298254cd314b306a63dbbca9aae3be9f0b9c9414bd3b808ef2829cc647b305e6a389838a6c5486322d5e8f0a74589da4e85c855ef314ec16b9f4609fa928d143636405e63f479a03257d8fb3ccfd2027dced8623c92a02f318a4aa02fd305ae50525132868519f64a1fa8f28cf380d2c798fd8c8ef3c61a11e5193353506032f938c10c3478ef4c982af1193e9a2808f634582a389a443ce823f5210b577ce61a13951c2c83bbda2cd)
(k 8 15 0x12b2f10197a5228e826924a50636979e67d0fd203279788dbed0720f0112afda0b0c5394646d07579e62ab2f08cabe7b054a480d04d225e79aa430483404f345a9c282834051e6093220b3d79abc85a0279a8cfb131f668941599563cc9ba5efd5392f4142567f290fd4a8ab29caf47d04d21e6af28279aa479a9cfad725e3f68225e5faa47eaac9791b4be823ccfd24b0ba7abdae5948dca44051e40547411de282ab9283ed2d4180cbe4e4145f8993055e55947291a23c507948a32660b4913246cc7478c31a23ea64c1579563450151d0626912163bd05a48a31f453dfa950ef51b46520ef4a9a31b0a377c94fda0b344798218a6892780acc3ce0241d1b68abd323cc839e6ef3f54e4bc77bcca0bf4858d33be5e8db45471d))))
(br 131
(br 142
(k 8 11 0xc314b8788781880b5da621e875dacc1bc6b9dd669d08540c81a2d661f48b26485698775da6c103439d29b3f8871d29b458829f461c341e50ae95da9c9f8415d242cef44a64c22366f23c8b09b6289b46e0b599c89923c4ca4a9b66832a0a9918af3074994a0a0290c15329b5d8909a2484d14c871524d147c142d49990c04478d11769923e0a62ba696af25ea19016997650cd342e4250e0616b41526362069b136798689d35d33616af9f8779ec1eddea70968f1a67790328292cfd366f2327e874a335d3453d3bc96afa38e9202fd0af2e4657ec947489b808795ca1446cafcfd3617321a18b9345a63a4b97ec16b2a3)
(k 9 15 0x3147499a25461b1652f12271940430cea30c5ca8caf3346199abb4a8bb2bd8a0cd51936e91d43cc915199a3a45d57a542ed861c479ba4aca273957b15e243d3b14e699414bd46504689165ac2d5f1380cb451877ced5e61857a6daf2513914ebb969e225e459a27d9d4859f6951deb51df250b54a87ddb5294ed364bd1715f2977aed9a46c106b1cb462ce6765c474a7b198dabd0f13f4d90f438855394328662cbd3b57aed8646c162599373f94c0cbe885494c5acce47d857bee5e85c85af0d18a506363eca78c9012b3392ee4a2bc1be76a315efb29c4054657c95724952f15e2557729062bc5395784f2bd773b25a254c5948af46d0f25258e5ebb8691b2a70f272af21abb92d65864e430d2b2915f256692f4e4a08af1f645a6e5f1918a1750d4aca417645d65663355f256bbf43ecd12a4bb8690b3149c976fd929672aa5da733f8d853bf4bb14f398c869acca70fe9f87e89b699be9ea30fdae95221e7218b2514721a7abd722364da8c20cfa8b0de3f91e2648b4db4c4c8a3ae92522456602489ac45a3cb6a16e9a484a5254d8c545c3ea6af8984e6e28343c42e4af304cc3536bb6682146f69842a6d4b87acc4d932bb24a1327dca49f977257e89dd253f4a4aca83398d824a9b669c45a99a8f19a9990abdaf05))
(br 96
(k 6 9 0x15efb08cb0df628cab29c5994ed781a17250a310aa77bc7430cd71471d748913a52d1274889161c652a1762449993abc939ee4ed598d92787b0c329d24ab5c7b946275d22aca33ac764afd)
(br 89
(br 126
(k 8 14 0x99129405f646682550a73ee3225525101979be4eaf04788f57c9e3213b273dc9da5eaf8696d87b0c415291d280a33412ab5c21ec325e7bc9d8a184fb15ec34a81ee518d64a49d2b4180a440df278c86995e49547199da1624440d2ad70c34a98a19e4b0f948a33ec39936519bca782ae41eec335e5e25f251764a522fb15ec3938c312a92b5d058f84352b29414405ae18629a55220ee2fa44af5cc961f5908f0733d91657cbd8a4bd0e26453c6426e1e8195f252e60a2bc4d95ea4c3dd223caf7b9032e4e9266a092f92c054647cef2067790337dbc2ee3e9792f40cef5199c1bda61bd1626d473f216af07e2e519404be57bded621ee940481b147785f1e52f81c96b31d)
(k 9 16 0x11d4045a8b5938b58ec3442d198e86f5cc149383bd274cad48b8e65a9ee858e857ad4819ee9b2d23eeaa404d72bd6b2717614522c53bc2ed011a3552d64e40c5ac04ef8ea8e1a0d326e1ed710f3dd364f5a617c670debb62c742be762731910e57b4c7ba6e3aa382cbc122f7618910ef879763bc854b523599390b6b828da228ea3030479469ba8bde3a272b90a1a6c2ed375b87a061370f137031034dbdcaf4784dbdc859370351c7426d0b8790b26e06d78290b1765188f216a357cec0b67d5793226485abd461ee5a95e8f13677a8e83271ae578bb28c852d4f727447946af9390320b0f4d887abddf59057a1cbf16a97a8e4e21cbf17e3bc9b97a8e0628c8f10b1910347a6def1d80c9424eaf96a3a2bc4a96b270f715e77a8e4e3dd27acc9411c93ad54646457c9def1d8090f3dc7b97c2ec8b87842a648f7ba6c7b8f751ae4485199d89fc2c78cad2f8eabcd782bcc8ca1e43e5a3461a1bd599290b12a6290b21b5992c9d5e4044bd277bc35862b30109d26cd303216939194a50b81c349c9254d96d8589b42c9fc6607056b87bc9505136af216a35c92722f0513630c4ec964f010c32032593a3262bdc4e95e0f69d93842a9e32628579168f08b2ee0a78d6c2ecafadbcd434dc3c2761e459460bef111643d3f68c1493c94c557c2e3ae9))
(k 9 15 0x314b514f0507f3dc8b5594e2570157c946195e49cf70b593cbe3a1fcbb24a32abc6195eb5868bb82a64296f78e91d15f139683fa9c7baacbb82bcc44e024b61a15e2be03591865799b419288b2ac8da72d78290f24a3a98af725a9997624aaf93c04878fe45977058eba44351949c19d2f86d655e435056b9254157221a23687d064aaf66845aac4cabc3287f22cbb82a9e3afd14e415364143887d15f434dc94928a726c539372f8ec05320af2ac9b8ec046b95e35c19b2538abd37057988b18a1528382abc9291d116d782a9c94a5a50d015563a474f33ed0140e4a46c1c55e46d4f1d15e3fb5e0a9b748af15622d5ec5156b91de404be3f8fb30c4598725388e94ca6c8d9866b9720e3053dc4da367bba63aa77e8af4745d865578c32bd6b0d0bb6b99a4744db3446d3669aed5f0506baac9b2ee3a2ec908839591d8089b2ee4aaf82bcc3ed2526536116d7558b935d4e06b9dab293a3b2f10f42e7254c144d916cd57bf420aa731cbb8e90347453bf42ad165dc15ae6185fa2cbb26d9a2643365a950fd9d9013ecfda08fd4063b251fac5119b691bac84dd05712ee3b0557ba5121a2a318a0fb4961a7ea8d2b271a6639013f50d51a4a344a710a27b3940e0a20281cf64a2152577a8e3a9b0fb34d360fee93f5565390b40c232858e91992c047d94e92bf458d0a4d8aa9f7579d8d323ea93f50ba7c1546b91ee518d12e4fe24a9b20aa3638e941451c357610b459470d1254c90d49547055fb347d85a9f678a64215e2e98690d3a5253144dae49511d3fa9dfac312581874a9cfb86893ba449dd31d0bb22ce23f93725808bb2ac9b0e93fa9e0a1a645aac47501564fea77eb5cf73f)))))
(br 163
(br 55
(br 126
(k 8 15 0x1073bd5a4aa8c458f68d95a5187b1de7ca8e4ebf07c982a356aec236c74f8735393b2e2779ed46b911b236bf2ed3e3bc42ae41c63286a550751887a367313f83a8c46d12bb53b344591b26e3a5062747b22ce24aa0303236d34f8c109f0353841512a75db5c1f2734788fb05074585fa0c41e1a928734aa3d3a12b0f2ed4ec31331393c4b73f838f73c52795898bcc399e30f0b19c8c5255e22559b07458629823cd130f5d8a2c64568f93052a44d54a0a0e24a9560b5c3c60e608bb44ba407158be64b0d8dabcb0a02404f625486ac49ca8c4595ecd14703838912374111f92a1ab17c891334a311b49e1af90b933461518b13351633452e5a9548c1c2bca33a98b31b88d3098a1b3f52e0ea3778a092280bdc19d0746d5ee911248b347495ab1368b10ce6d10d51892c3562f90676687174a25769b)
(br 130
(k 8 13 0x33474abc6ba3679be4112e9578b35183455f1b2cce64fc8da1f07668e981848c94e95d85d9471d24acd2065d9032ee36344bb79a72f917687a06b3a8a6c7ba065d853cec3ec7166936a33a67e40d6622c27e855c93666a8c1c47d2764da24919c83e9ae7166abe0f190d73a5074f9762ecb95986b9228b20ee9232274712464af357b141a31d35d13226a397847e773f21eb313689be64a2bc4dae4891a21467d23e4af98d8a5b5c1ed72a30d78dabc96a429289952cc21f4b19ca6e0ed3)
(k 9 15 0x19b0315f0705d98a112af2cc44aed36f387c943160f1d0bb4d89b7b91b28c51468a559aaf8382ee8acd818a3112bb13653976c3146cd7dc640a78c9de7b25ec50ef24f2f569d31d8782b5231d2624663614f1974b360630caf1458cb344ed46669862369dc655f2d83bc44f5318e9252c5033bc16698c955e12a4d95f256b8d18eb4c30d166992157b160e13657ab4699122645aa8da22149b18eef5684595ead62c741e656abd8a7785aa6caf13631cef3ea8da61a646d8e8f12b79a36af2363da8c6995e9b93c9626f9051cec79c9e324c474c9e1e0f7270af74a6c778d769c1c26c59a8e4f1992857946f7093a8c4da3def250af1dea72ccc32d8b329cf62b5194588ca2c779ed463dc598f6a34dcbc9da969084da8e070724ee98ec0424e8f9284d94e49d5e49cef315769924ead978bf28d2726c93936495decd30c3bd462b493a3277a8e5e24efb226ef92cc48c98a28e4e11d81a8d36176a761874c0daf4d3d84797657c9c7d9d319057a5440dae5dad532206b52bcbb74a6c3dcfb56b14132bb978c72ee4aef44857c9cf1061cbe4efb0a7a8c4acbc5aba5370312751bbd66147131472718a778d13ecc50994d8995dad64f2f1467b976629de1e4618a34d95eb5073478ef26d472d93c945785f9465da4416263a3d3ac32be4e15e519cc6149c4889151562bb4dc6df216251ce4cd25298c0c3354e43d861f69b518c33455f19186116f157b1426e0651bbe0f0d)))
(br 46
(br 130
(k 8 13 0x80a3cbf0d37ca8c8ca9c1f2a34797e91112146a2c2c8cbcd663cc3164aa2c6c4590610645b15e7137c84490b2ecfa9f03e98cb625a3c48919a2a2c8c90b79a0e0eaf13e53879a0c28c9f3e874a369f7d94e2aca31469f29e767b9f851a9c3a506af8387995e8920e57a448559ae444e3646d0f53976344147193e85194f197d8a715238a8e1a7b1064594e57976899f88cc84d12ec3451945906af83b348c9197e89fa9c1f471838d13ed1239a7e363f4b3232908898da7e0629cc55d91b1671f23c8da7da63cc79accf911e4e4c5464fd458f341c1d5ed7)
(k 9 15 0x83cc442d0790ba41edd283c648190f11f1308b57987077884eb0ce98c82be43070bf4591e1e6831e656a2d5f137ccf44a99a19af387857c660e22cd1042d1945abcc3a2845906af4ac1de230cd77c8b9116d730c619ae18251d964e952d6032d1d235c48b0e32172619af194285fb5c5fbec5f91ec329c479942749f41881cc50747ba44884f8fb51a0e0e214913dae68a35cb91d230cd749e9249e032d0bf5c95e245275050715ec161c652a0465528b2666222cbba0b5c78a3298abc988a925478a7632c362bf418727a4a423ec20d3a47922c3968ad15e51c1e622167799461bc449e329087b14e939de9941e63654291312d20e7cbc69eaf24296b5c41cfd969278cb0d2a12153986988fb1e2c3ac8c33c69a7b1ae53d5e14ebb2bd87071f6579ae61acc4c65a10745abcc378be68a112d10bb4c9f62bda2d720e22c7b20d3a4a88b20d322bd1ec362c342ecab6688f2255e44dee335f611259abe160f62ad67273146b90b6695193bed0712229cbb25aa3668794b55eef868915048caa258851c9e833f09f2bd220cd47abcc32e56235e83070b9116c314e4fb5c2c61e83a16afbe90ba0cc5fa2aca0a324657eb30734f94e63893c650b519a6b920e639ee878ab04e9cd1eb393b0c4590769b5e0212d31e1a8da3c1ee1a8dafc628ef49c3163634531939e61a0b74b106bb11ed316298976fd11e1e516c583abc2fc86a368f2be4e20e9d2bd8a29c23ce2b1282957eb0c49e1a18aaf15ed383b5c2d4c3236c74794612a4191e635784787945abd8a31ca3039d2cb6af77828d06af69c4df325))
(br 37
(br 130
(k 9 17 0x10313e22c489ed2b5fc6c8e94f0f21ebb1363354e27dae1ae35e4a717e8d77988ea0cd723a9b7486ba7c8c8539f719496a2a0bf42831b6b8af2ee3ae915ef3448a31fa749469b1362fd4647ce93f53e53ae41391c4fb193ec419192a54e38c363679853bedfa1467126e4acd0d34f94e1a69f1faa74eb5cf73f2062e51d8590f136f70d2af216a3928494f24852b494e2af35de62e4d712b43ce23c912af74acc26c57b1489a8e4a34447a6c11a7d5f8a731d1f1312b4951eaf8d8d72bde623ac51af257ebe41a6d723d6619c5f0fa3356b0f23d365188ca2c51ae47ea328788b47b349f890a147187a6d4e28c48aec51ae47ea321f490a2576cd2426884f388719fb5d3e074a1a69518589a51e830b3338b35188d479e4344b152d3e296b34790d4ed0b4184e5d250e1aa719ab54d868a3242d1986d1446b5c6ba32cd459c55f07)
(br 126
(k 8 14 0x1ae9f17e518a327d726b8bb12a449cd5e28c2149563a6c2827b228e2839f224469a248598a7cc32503dccd9f8cd98b1d365588699a7baac66b1d1e3a420c7b63ae44ab5d3e13e7b262735fbec5191b27f1f3157e11ef70711772558cc53649492c345197f3147492a3a8785dc9637591f2f757844a7c4791f15f1b436b2952962a636bf6b8a924a712545f8854f95e8966a2c2edd25190d11b34a8cbf12ab127ee9578b110ae928d723a5ae10a478f70f13f3d951505131b12a4fd0b0766a9c4e87755866c3c8fa1e5f4d866c3c8d19a74a154e19a74a0d5e2623da343da441ec718da2d7e0e286b34e90f992875215d241c3abe61ab14785da9c2ee1b0724a7ba0e2441c65ab186be487874abd1947ce67bb052ac3)
(br 134
(k 8 13 0x2970b31d0f12a2cdf6166b5778689629d162af7cc9c4d8d1628af2acb393bdc538d74f8fb4789f3ec4fbdc61bc4f631ca727c539224d8b13455e2545153a4d94538ac5868f7cc6c5a9a2538ef9286894f4521693ad47b9df25598b50af5a9a31b11f4d9de23caf3bc5792d77a6e4f257ca8c898f71ef453e94e3dca2a8da23dcbf26cafa18d122468be63635caf09b7cc6c26d8e5d8f93bd465655f2718a1668f2bd36f792ab4344a7669036b986206d730e9a34457bdc538d75a9862d52557c051210ad108947ad42d4e23c912af206d730d66e91461165d947314d83bd6a9f1362548ea16320e2bb28ddea76689b46d0f13653aed864fc4fc0cbb6b83289538a9c3a8779668f29666a6c8b38ad48d9d246ce2c31163a88f22cf242d06d14955f07)
(k 9 14 0x10b41c4c60683cf4579861033da0f4566c646199a3ce1e4fc4d8bb8c8af62c860f2d166539561668f57844abc578eebb4d857956335370f7b893b0ccd7d8a3112af85c949098214e61cfc62c8457946d183c747995a7491b3cc29d9a61ba4668a33a4bf13ecd858cd3a61f4d3d84793ee915a5793e51c2c23c9f74947039890f0af79cb48195a215d31d598c30ef9484f95f458cb345199a23d8616677a3caaa6274a0c988651d4958c98a8b57cb60ef1182748f72fc85a4ea33a4ea18274cc4749467d5a93b0b37998274c9d2a077abcd34a91934cef51c1c74c3c5197e878a7ae469b5c4293651cc6430b05fa556655883578f73a5364c4c10e67b8691d55eb34785f95f0b51c9e4a14623deea1b04938489373f0bf5991947cadef2504293e4210b2140d470709b31ca33aa4a11e4fc8485cfd0ae98ec048984f95f2183828c958f857b4e4307968176b128e7e2be968d91b2ec3cabd8a08f1e696af77851abda7070c747845ab57e538ef5191f3bc8f4dc4e4a047c9e4af709b4793e405470314e23ca718e9b568bf3bd4713062c849e2068f296af1de9f3c8a72d52515ed151c1e3af9))))
(br 96
(k 6 9 0x4aa2cbb11ea3232858f728e3ab32ac5696623d1912afd53b5c7c8b52560208b809a2752d63a29c8ca55faaf11e20f2d4a9f226455a3493a5a9580874a3ca725a4a439d664a8ca55fac3)
(br 124
(k 9 15 0x11ed711e262fd45abca99e65192d4aa6c539462edae2547d29cb507156a2d5e1c48e9a2a305d9c467839e656ac5368d1253454629cbb6b88323c839fa18b1379a2d5e23cad3cc6395f1314e57a544064a234b568a8d36691162cc688bf92a8d222cc45a9dae23c8b5792d14e3e9943e94e7d88528e4a68c14b54d8d71371315e518a34dc7413645c355a35e0e7ed4c4795e538954d8af51cec8da4241626f34688b21a92a445691e9b22686abc2bde65691ed75895c5788dc94d1236af26e3a40d076b862c6d3124a8fb5c5197e46c3cc1d5e2fdae4dc76d6039b4636af35c40d5a8d892ac60e9b9da7c22d4e2b4bb2cc9f4890334c29d2abb1074f95244cbf56a2dae1e66295b5d1e6839fa44c9556ccc8db455e23c850b156d7446de656b444364e8dbec569274a86bc9c56aed627bc9536630c57e81d50645a749b25a435fa15ebb83a54e247d0a21b2713a7ea2c9b2421a40913464f2d4a98d3a09d868652d64a6358c6d1ec3)
(k 9 15 0x1013f5250994dc14465fa808fd15ef321445a660ad703e97285318798fa42c15254d8e90c374bf442c14405732541cec495014d8e93f52541c9c5d88d98d3e274a72b49f41899202fd1aead458992b50110b80ba5371d085c7501569017991d1034d93e3997657d54c57484587720c6719a8f4f88f39d5445986c57e885bf4639a6459d25fc064a0af4691ee9116264e6fd186559221f6e94f8e94d8d118ec33ed1e751d22b61a42ca6c35fb45057a26f1569e642d03748c322c5fa65fac50e61f69f1d29b6387dc3576162fd21afb45c94bf311034784c8ce47c15a651892a6c495620c68b2fb5d762328b13a51ae422c635db34818715d856a2cbe0cd5dc35de22c4c64a6387a6d4e066c153219a8d5a8ea3ea6c859360e3051a54e68a0c2d4c5388714c88318a5a9c4d242d533ccea8b11642c8326c94a3290a3a8bae88d9768320a7ea2e66635784dc3c5893613c2548574cfd4ebb09e1c43f5ae992f88c9fab147a2c17719162fd4184a98a7118a7ea3d16af6188b23a26c9566aec1fa7933516d71761f4b54d8ad18a714590f57533216d141abd3f0710790a3242c5cc3c2157222d8634dae5547b8ab42947190fab593c064a0a385a06ad0a3136f79290728c45a656a26c7b98c6b9369f42c0483986858d14d90b1ef0142ba63a0fb4e8f32713693bdc1e4bf939ee2d2f72074313661b148085abdd365d8619cdf7273be5e9903ec9caf4784295ef74d90b45ab426e0626cd75d8c34595f070b530c388f2af4787bc9481b5cc342ba61a10b3ba64a31a23a4a3348f743c8792f7ba3d329b0e9242f3242a33492110ba58a34dc7532af12242ae4429531dd3281b5e0ab3))))))
(br 55
(br 172
(br 126
(br 141
(k 8 15 0x2bc8f47c225221e6af60bec838e227d222bd82d724e091224c1aac750e504fb4d8789419bd54fb579156bab48f93f7d912186d7252fb83ae44483fa6caf282d730e0e1ae9560ba44c9122e453a250a1de9f1de97a7ea71229fab62b310d7262a71362ed4e2452ac39d82257648b34d73ec5d922c397c343be664344c51235e0e21cc335d834924e4393661be6964344fb5c579df271af6f1df1f9d8d73bc4893657be66f25)
(k 9 14 0xad404d709d619460b1a9ce4cd57ccc2b536578a5cbdaed319a6bc0c618c37d81af0383c967625448b145697652dae2ce03259787b4a452e5e9dc94c30af449012ed66fb93c3408b2cd0b3f978854964e0af30dd22bd8b3f0b36988726c4b51d2e0e2142449b9785dcbd2744c949989197c0498b16071d0ad1aeb925a52e3ae983a021872f868992166254d5b093d26b6a9cbc619662bcb345889112c12cd773317611e539e456a2e62838791ae4da748ea2d6624422d665db5c4e92ac360d2e4b0f1ae3e46b9727b5f84eae44eda609583d2d16d75984aa44cd20e2e33b3d9f6b95188b1725692aa314b87b5c15a6ba3b07a59259db4d3621eb127243527173399d8b323cd7244c1a5a7452d169b618b596660c94132d7598d730df30d415771f136578a346846a4e236671d15e43ced2f09b2be5e2ccaf4c85195f3b14657c9df64ed2f53c3442c94e21369917e20e939f67157a458a11f49d2f3390545a6c5d93666845ccdae9f0d73c8d760a9c9d89dc1cfb9990d17653cc5019792f3ce4eaf448f335c939af4115ef10f343d866bb0427e1ae670743d2726693bed5e910c335e6615f4193886b0cd72be5f014a8779f727146bb0bb23e8b8ea1c49d3f518675d91f43d2f459a69b26254d3f2b733141b1a673b8388787a4e4cc4ee1a9fc9df6af08d14e79988af22d22255821e495a0b5d5b15))
(br 119
(k 8 13 0x5a9a31d43c136d31134aa8e5b0724a4960e245078e846d4e5195b1d13a47e3628da72589be426e4e2d48188799c963b0114e3c531518a728d0e2fcbb27c928fa226939ec89a4f1b24ebb5692aa34881c66283a9c4c4fa4aa8d9a202989fcb31322247166aec2d4fa4bd124a95ad31221222460f313e8f34a8389233941d5a0ce9fcbc2a9a72780a8d371515a20cad518bf236a72cca343846c8d9ed5abf27c4bd5abb02b65f4f45e2a4a94f54d4b92a8d2210725a8acbd474f0fe5d91b4bd3f51a9c08d2c5772f4c85da032f47546b5236879661228f2b5a65d881cbd2751c953631c14e44aee5e12a7b22636990e24892f2b69f8e31b3da8c3c4fe51c1d9b0d)
(br 98
(k 7 11 0x2cd15819ee8286ba2f033dc82a06b347c948b8912bc9b979157d85789b3dc35ee1c4459372f0af288e268c95f2ad1f68186195f3f2ce0ae901372757be6263dc57ccd131665dc7e0a1ae9f176b322612b2b9f89b978a78ba38a564eaf8abcc35c99b0d1622cb38184895a9b6989fba50d0f992ccc4fc842455a3ece31513e489157991356bc55f07)
(br 105
(k 8 12 0x11309126e1af71138ac04829171c61a1a2f98988ac4d2780a8c7c89fa2e7bc7602c1095436060489367b56c3426d5b1578886a26a37ccbc3461a435157889b2e51513657a260a23c5791d89b442163b310955a89f26caf68c35f31b09f2cd1e26c4f92ad78a8897b835e2e23e1eb38284f9373b3dc5191f2727627ca3a7c5c95931b59333d91f0f80825566c109dd3d3e8f25e4750193a8df32504cd2a8b01c64a80a744b4969545d2dae21c1f4f71311f2ce0ab9518809ae4895b4b2662e4959fc6d5e225012b4991e286d1478a1a9512da5891405e2404b99cc144c8fa2bd1235d2a11397bc54156c54ad91540e9e404388c2d7206912b6964bd0fa9c953707)
(br 147
(k 9 14 0x2ccbb3dcfb176599462cd370347440cf659bc42cd2a8e8619ae59a742457e59976ad15aaf12a2728eb04e2a32069b92be4214609f2b57985196628d76852d65e2ec57cc44e95ef91464296a26497c753a57acc5d92f1f639a3d66578652d546c192c04a2945176b551844abc4d912bb0b580acc21459a54b5809225da8c358f64d976166af7dab65e3ec30de22ece2b512a2ed6a890bb30d0a30d2a12ac32bcbb5abe6362ec4d976b512a5aa248089b81acdd223c57857a649b5da244c9467b0bb2bdf62be02b3059986638e69d0e69b4792d568bb51be64b0d0918690d568c38d84ab048692aa308d3890d495224351b7888faecaf2ccd760ab5f214695146ad14628d8257c94255222647112ac1578bf2ecd726c95a7eaf56c6df611eb328c51abc2ed5a155469f8a32ed8215b52e1a5998cad304a357cbe0231cbb2cc4495a4c8d7106fb2cd2aaf0fa2455a404a4a0238bed2aa30e24945195e9fc04fa19abb448a35687dabc57946b34aa6de715)
(k 9 13 0x1011014c8f156c74978b18388928e7246d3f1e3074cc340e92b47178c1e5a103838c38dcec52dae28d0348cbe1a950f187a06475f22072f8091f252e9276475392edf31b1ee52e0240606265772f86ad454e1e25f0f808fb3dd078691b3dc7ba36732edf253d0f122339161aef94053b0723a809225dcbe07250a38f9ee818b3879e643dd226ef98d89db350f0fe5191624299242928d7969c49157d2e0e264388717899b070924c8e266976f30895983f96af140ce2e99fc1480887cc42b63af927e1c56b01978b930cf90d768c142bce26887130c568e2913d9052d5130d8d90d415d23c46ba770d24b0110f78a0640d0f80cc46697261cfc7ba0649492c0e1a45c2d65f1d10f98c96023a474cfe0a8911d80b04206714a84bd5f1347cd7688d780a6228c618c368c6e1af93f9033a489be41c65f011297493b2249fbe6370d21a0e244c344cb46364042cd32d17990f27f1b47dd3052063d91b3dca9c3c3fc0c87a3643e5e81aed124bc82c7c79c3d0359c953751))))))
(br 181
(br 142
(br 77
(k 8 13 0x15f0711541cf9578f97bd3c9c9391fb31a5c3c1fb31879f222caf34e0f1b1ee4c4f715a74aeca3a5c7c5791f0e93355f073dd3e1471f5991b77cec3f5763e49099b07578449f2fd3be36264fd18a7ebe5ef372362ecee1847ea03311fa80c542b4c266c1c244bb388af2ed322ecf756946f9458bb0ce3c5153eb4dde2ecd32bd672f1767e856be4fd8d9e622c30a7aaf09691a5a9c696d3838d3176670af0f145acde67115e22d663147d4057699828d37b8779c44b4a8944e2f3264578cefd668a722c8d979878cd83abc224f187a0a80aedd222b1f20a8690d7cc6d473f)
(k 9 18 0x414207314cc045195af91ee7890d2260a2b4af7cc6c98a0a4fe0215ed77cbcc146b580b044c95a2e44065e2e4c39fa9c6bab4f62b4f725f0113305448688a797a6453bcca310aad7c87bc05827f18227e81acc799d2af4e860cac428e61d2f740cfe7b1d260aed4e41cf31ee87ba53e27f0140cf72cc999ee81b0547190468e29f14b389829d0c24bd31468ee99176578bf4fa46922249797e7bab5f215f053a4f7958a89c44f838a255e598c1538b351c6435d1630507439ee4dd1f51ab42cea22cde2b913f2cde228d82e91d222c6b7bc06f627c3895e51afc46885989016b88d2648574a9c5794e2453e51ae4518bf488f70f260ba55e27c5fa2daead1589f2fc334d74f8731ac8b256bb57a242753e51986b912228d0e454f12ed5e6bab48d93e4c5f235e0612c669ecc39f81cc892cafe56a73fbf42447b93124606bf2cc438fd48aed5a206b34e903484819037eafc7e9f2f73a53e3dce91ee4e922fd1d24e838a2cbb48bcc1234b35890cb4ad45c1d5ec5080a2d5a5d8979729d20683a024bdae9959848bf4ad17635966995791b3f5210f662bdd3e1663ba9f171f286c6c8a9f31351b4c46c7b2649d5f93e0cd3d9fd4e34d6610d4f94ecd5d813725a45f31b0f948aec40e7e40e9e0faf9899ed46ef))
(br 130
(k 8 16 0x6199b3f15e6bbe430caf9f897c4cd77c9fc20ec34e88b1ae81a75661ccf70c32e4d78d9ee9f9fc42aed4e35cf30bb9fba55e2c6cd15f152cd47190911e2388714e922f326687a5a4eba55ec50b3798414ad065d8c5489193a68a0e262a7443d62950af4aa458641cb35c889146b9668579c446d324ed044555e916bbf4518a35c8838952665eb36b86bc6c35c1d5ed320e8791b9b87ca2b131170fa7887d3e3e41c57c4c5dc7c96a730fa98af20e8face7646cbb2ce90913a9c5480949879a7071762ecaf6bbe435d5e5dace5e10733a2cb92328f915799073de029c91b47d773b1e65dd144e6323ce5a50521495193eb367e9b)
(br 124
(k 7 10 0x1a7070bb588ef0e6fd51c6c7e8d33164224a22662fd8d895bccd325efd8aabc41d1b4d9076284e9230d3148a848cb61a957eb0c99a061672f69a1a2ee3e12581976c512f264955993ed38b89f50469cf4799fa69a5469cbe2ad71e626caf568c722c8fa8d2f1a6638a77794597c6e1a2bc63bbc28e5ed38a83ccad57b145198eef13651b4e4b13)
(br 160
(k 8 14 0x43d0304fdef0f92a6c89a0ec505789f242af629a70796bc43dcfb40e4a40cfb66c646989b34e264c42ee7e9b20ed33be4b0107d57913518a72ccaf28cf315ec14a89f29ca33f879a2451a453615f0720efb0af2cd2a89bcd8a15ead1af03405a6264a314e51c4c5d94679b35df150d7a5a06314cd0c192b5c26c879289f26d8b31878305af2515a44cc6364ad3f5144e53a4a89531522c3091a298b311823151248b5c4a835cfb33a6d12cd8c8cd25f312624c696514d71133197854d3f4da259b6f1f6619ae1232f122a398c062afd)
(k 9 16 0x11913189a4b0124a3be32fd08db367e5991b98c34404a3335fb150b38189fa9cfe3f525454456931957c1c909074b63241e022cd312070786898c6c9fc6455632316631f7e8f30fe4295f070af839e6c534c4050e518692452a66bf62b710579014dab480a8e2a1ac2749161a2c389229b838d11f683c8501598fd2027eb0c7ea02d7608d71160d6fd57a442263277a9c2e5fa9d0fd669155790340477c5626a3086c4d31458fd4e9211df3114639977013e9013f4e91facd3bc74aed122b4fd1ee28e032548a6ca221f251df013f42ee7e83966314ef98c348093115b1369819cbb3ecc5df154c8f11f683c6422cd3838ef98c349ca32fd588f118b1922701272598d33bcc5988d383c3425b3baa89162a8a55545132c598bf48398a699194e53109b98c05fa28c5387d51c4c5db35df15b8cbc29c56b1c77a8c51b4e62838f11a7015c901434c5125819771934dae4950d0bb86bbd9b171f678a023bd9a40cfb1a7016b89b04dcc61f2520ef128a46d0f98c644c64b011866b99b15172619ae6690f28e62fd798f12367d82764acd81c648c8ef2071992c045788bc05a620eaf28ccd8cc543a478c6d07619036bc344363e40c3350a4aa9c8fa7ec38c8f1465018abf6774d)))))
(br 157
(k 9 15 0x13f49e32fb098a327b66819d665da6c609363064ed792c0c8d8cd81c1c44c3db360631457c64464c557cb60ef11078991341d2a5a8d326c9389f2cca369c5c99a4e81c6481c1e4b0124a34caf9785691e26cef8d9a42d4af939017b8ef8da65121df2718628d9b3f077a64a397a4a8dcc427ca728cb534881b5d334d3d8af1323d91f2509b81ba42bdf677a072f0a7a7f0325f014da8d6619a6bc0c8c99aa32369c9e2af83c34535558d8af83827dae4db4c8da0e4fd4660c6606464629af2509fc655f077d921071578af608c12be431905d1c55ec5798bb304a32bc2bd46979e72715e4798251b4e03152662ed252ab1b3a445d1b44a4a28e333913662bce7e40412268c65472f0aab46331b18af38a881a326291769c941370151cbc46606e911557bcd663348dbc42c4d18d8b134501518d14055f190f157b160f050cd2be6226cb330c93abce241d622bd820cd3d966f111959ac49298b310d78cb0423731448a71ee9f3d88aabd8234c79abd663bb78c34544d9e224a9b588ad489b427c9b3089b2e5e228c9f489ec15f0d7da4a5460a4c91b46466c5682890af35e3212aa38ab048c8992c42650e711ae952a91f163250e230d6319a2857a64e92c426536a39891f163195caccce24a7dc651b12298c365a25e4ac6440e0f2512a09960ace5e2454657c5602fd)
(br 151
(k 9 16 0x10d4550f2e451b348aa1f310fd8790f455a6d721f1315a405662445cc0547270ad2462622b016199a2033315d7e95f0f6ba2c30cfe35c53966c37e9de0a32be4a2bca380c5457986519670d938af30cd73583895ac53347e922c318a698ad7eb5d174b17e2550d519054c43cd4653c5421a68a8d2256be62629c244f33da8d9a1faa76b860c644c5f215a44cc5fb412323e5a6d15790d07b22633051314354efd61c6c3f546668f76188dbf51957853c6c3f51945abdae2b49d30cb3166af15a464f9798c12ce02a393bec2cc7b2661e19a997987ea65ae233254892526248c355a1fa7ca2a68a4a711e63e4fd435ae991fa92845cc61aad1d8911d259c3c458b6d6d5357b5c578af7cbcc798cd878716b9228f2b6799ae489ec488b379a8c41dfa2461a7c90d44de2ad968710af28ce2751124c8a31fcaf38bcc2c4e61662a9c55ed71f2868c578ab42655e4355a51a44fa3bc83915224b387d4d032a6fb262449f29f8f940cefb1c6c7ea9e989317890d20b1b43d9a53c7e9df318a84f5f31543c779670d93d6cce4855340cfb0b335e1e3e5531474993d6c2db0f6b857c9515988b33e51593d2e029b0e2609013f47ea6293c355a0fd455054492759abccd10d7ca023160a23686ab482a1a80acdfad74c90d454cd518fd5148c8fd46b0c43532414fd44b348c889235fad7538ad116991053a48ac05324055a6d0e211593c05320ca2ac355af91d243d014355a19c82a2a86a02551154350198a2d322b45a9c480a1a82a64fab30cd7e9d238898c549086598c35051052d483014ca2536bb)
(br 139
(k 6 8 0xbf28c79a0e29c3da8eb713202828c73dd277dae4539071df1b4f9070e28dce5467991b1e6895db344cd3e40d2718a8bad883a7d277d89f8d8c12b4495f24960282a6576d7)
(br 148
(k 8 16 0x14b2c6ada66670cd87a263064e8f0c193a8c15a6d304f9a5c6c9b90f34e9f0711e27eaf839251f681a7ee90ce47d2747bf443cfd3be62ada4e26d279fc6c3ed0653d3f4dc1cda4fcaf2e4d71393f54727598a322a46dfaaf1f63a4957eb5d83832262ed3f4cc9ba1e1f6e993d6cce0e989d2c568fdadc9d1e26cfb1af5b838579ae93d6c0ef3ecc4da2bdf260d2c4d8af49cfb3f8d98c1faf915f072cc8da0e87b052a21e9fc6cbb539070fd3a67e6710f45a3d36c307ca1b39282fd2367e90f74d6e4e334bf24eef1864157266c3e660f748c9c56dfa829f6b911bbb936938fdb1b344db0e7e49c66a0a74c3c93bec2e4cd87ccc7ca0e2b50fadc4e9e7b)
(k 9 14 0xfd132f3099798e93cccd9f9b419dfa7491e0bb3e99a9979a2435e3e136b935e1eb304955ec534e962bc33b0ccd272d740516232af7d89f99c4fe42789f487c05370711e49d135186bc0c6bc7d1309b4783ea430151c9e4a21b271866b9315dc7dfa23f0524f151164dc4de6133a2abc7ea7e57b0cd74846bc7c57c4e0ef919b8d8a2a430728b1b5791f15f071fb1b619031a23896290c1d1f6b835e4a9e9471514b478b551c34928bb25586495ef1b9384961e41de24dd278c93146d197e919496021214a93648c9cd73362a390d72be0e8d91f27b278abe5e74d1d28c88cb167a20e9b0ef15ad3226c583bc469be44c50789c065a464a98bb9fa6cada7ea9b14f724efb0b329e7b4dc0c6ba4e1a662abcc335e0e0917798abf082489f626f90ef87a4f01928a727c3fa6c459a634d273be36226891ae792464a8f059c9c671e52a44d31335120baaf48bcc26cfa20279c9c79c4ccd4a8809e7190fa8d9e644e4aef48a8c518c335c6b9e67dc9d2ac115e406262023ea8c79b341fd4e51c4dde1557dc951b1124abcc79c064e62a662a52c3ee629b866d6cbb19a6bbee67190fb9b866a24c51ae9599c5454e4a24b4b6b99a19b5b0c192a034b98c3c4fe328a8a33a57658d3f455f64569727137668a4bed553a64e4dd2717f036b84cba49b90e4fab41aebfa4a7e8998c6dfb41)))))))
(br 172
(br 46
(br 130
(k 9 15 0x69c4c81a67170fd544d1538b9272d755c3c8797e43cbf669ae23c7f61c6c8d93e35e1ebb08b2edae6195e153214291f7e854976c3236af74845a7c6baac8da42af18657aede6122ab2063f8fd63a7c3fa9ca19f68fa8c28df668a1acd1d247d0f7e89d79b0c749e647dfad73dcfc9ea0227caf3f46189f6b92b57bcd8b1514e404f324546147250fb958d351c6c49636fd24a46d2510645c4d8af3578494d13f91f1b3f42367f53895236928713c656c557bcd861a653c0cf33f5aef91866b8e6819ee5190f578e93cd8a1af25698112389729192c3c489251c5ae4fcf15cc7dfab31461ae9cc6d21578b935c90a36af3f8c323ed7043d229561852cb69115e716bc94619416bba4494fb30d2278ae5fa27cbb13a3cd2aaf628f3116c32bc4488961aed5207f51ae42ec8b52d66d71434fe7227f41264d16b8d7a58995dabda707)
(br 138
(k 9 17 0x3c4a70bf788fb41cf3989f4819f6838ab79a241132dbccfba0845c4de2ad2368791743d5a2a446cc157a545da8c3c51e49546ad7c88f28caf06ba3d525187157c6c2d52ac118e4797e6b841a4b4157ab5f6264910a32be4a7d1255da2423d6635cb33ecf120d5e558d70e6388feaf5aa5423c7f489ae1fc8357ab5e60bb4c96a9fcbc2d4fe9fbcc28d6ac180c9c20c45a3c78acd22122790995995ef13882bca7989e4292af92d051235d274946bc0457bc52afd1015195a12afd0fa41d2a41d5af15785a9568f1fa80a7c4f501a096a956bb4c2b57e5d83dafc8f21d462ed660f325558a72ac51a0c53bcc4794631cab182a343ab45f88751956918992746c6091f2b07d182ad3c9e32914b83a4a4492a41cbb46d5b411822cc7da088d9f662f357853cc4206a3297073ce627d25e988a70d6af2ee828966bbc2b4993c8ad152d73cc3f5ae568b32ac9f12aaf799845693e4c946822b483895798ad25ef345abc54b0de2c5)
(k 9 16 0x3a48388b8af89ab49f7ccf41722bd5a2bcbb176d34ac1de22546089579b0c166f334d2ad706bb4d2b077ccb42ecaf9896611259c3dee3142cde7277d889273311aeb38181fd8689042c0d0f49cef3391645da73110fa0869b5d6ab31a7078091b17e5d88f598ef51c5c488a7798c51472756c4c7ba36039a3e5679a029d9398ac3272488c55688dbbc2549da0b15e605ba5bccbb4e4d3272c583abc818ad1669d15a798c6af9389f20eaf6285995f0769b5df32509dc1c61be4699de83c3c4299a16653cedaf030c51e99a20e35df259ac453b450b7d328852564c61e6bc943e5076bb14f22ccf941c46df283a5469a4e599f63be62276ef83893b442551e69ac5f3259688395b170b34c87148b0c8b9453e9a224e8361a14979f244e2e9508395ad15789d61b15e30d0fb5c98612a62a2dae3157625a95878d71aefb03d9f230cd783983494acb41ae9f62cc6364a52f1313c65e2ce52991766691b6ba9c9789135e52fb0912564e35c3f91f2747e76404116d72ed8b3118af197b0e1a334b921e86abc4bd278688f29cb98787128c9f2e4853d8ab29caf44cc4404af0af9da5e910799da3ed7868790916b97256c3c9174b98cbc6195e2249548d061eb3079c6d5e1e71b619aef928230c244b19dabe724bd4187a021164e88722d2ab32bc3f8714595e9f6bc1e4afd)))
(br 96
(k 8 14 0x6bc0c7ba0f1d13d47d2a0d3a7a560e11a5ab463a46c6bc0c7b9fc1f4b58995e47c689868f2bce223cd71565ac4cff2712235cfed315e25455a4626ef92be493a760b547a863fb0c2d52a34d3ad78b847c0c69ccd2714e46a1423e4e798af28e86b58ec044a87d3ed5a2acaf8083e8b329e61abcb54a8a356be4599562249557bec288a3468af28d6b0193843accab07f80a8da6166519f41f546225561f2799f54f13202569122d52aaf77c544755a15a98c6d1f328890af5190ead8a86b87943ab432a7421e3cacce256a443bd5357a264a22a87a3693abc8da2a1ce4a46de62ce3ed70f64cca4c6d1f39b0d2afd)
(br 131
(k 9 15 0x8735d5abb1a6458b935cee1a6954394b30d1eb3296818479a4874590f1f73f46c9d1fc3f91e8b6b85f46c478cf0f61843a147f087428fe7d0ad58a2da609299d627723e065929c61e871fd769b1661f4b3778348c29b33447636a5a72b93f89b47a8ca593621a8d0ee9b1014c67efd428474cd38a3c4fd36a584d99a830fa46c7636ef518474e2b691d4c49ca3a98a161e9b09fba4878e99afd4589510a44bf48782da5f429a67e9b0712161e8d08966bbd76034a0c513e93a45d3f42ce4146694d86923a9d9c59b0d07b4d97243882c3cbb66a2486915335128d3fa9c62a8645525a99de1ac77a3cf2344fe0957ecfc4892aef418c527286bf5160fd34cef96a54c52a69099b250cd38c144fdfa77c55122449511e56a0c48936254c3276a5b451e3f4c5459c44892a3151679318910ef419c4254e228a7128aad3cacc6987ec9469c56a60f94069725455de89438832243f90d3489fbf54311e98bbc5da3b0d38a9c0e2fd41bec47b0c334e23a4952b48e9318aa1a717e8869c58a8b46abc5c91d388ef13afd928918a8e915e71116495222ecfa9b112fd828911fcbb112af628a323a82a6c4d9facd0fe3f516d742838a2c154e2af0614487dabce233438b5d0afd07157bbd0610a4ac3452ce30521a1e32d22f0d4a8f94764a12a569847d8abbc6b8d72246bab516116d722aaf7dbf4f223a66a2c3f8ad1059fa667145b5c1c4ad0e2c545838c55f6af1124a94642862abc80a624298b1d38aed1a9f)
(br 138
(k 9 14 0x8188b9c48ba45df0d4048ba82244717c91380ab47ca061f68f1f32d0712b5f6af938a0a2c792bc57bec6bc0d8a6987d2d4911e495abc4052a2bd22a3226ad77c9435cc34793e5789f47d3f698954c4f115257a44988914aa8c4498a4a9e298a143c4917c9f6ad0fba484fc0cf9928f186a6271af86288b98691868bf56be4214715495e23cbf2bd5afb938a093e7d2d4af21aa71223e8f94a91786a8c494fa86ab5df1b21e8da7e19a899f48b9c4ad5481148592880a3d6a7107f2ed36519f42ed361fc79558714955e8908f3c946ad1465995e2bd062bc47accf20e34f2255611e631fc6b95e715aa564e2a45da6c5dacc35d163faac38847916ad3c92529e714aabd8a1f42d4fa9b22666a242acb3a08af80a542ae2e2ccab1463cabe4a2ccfa9177bcc518bf28d222142fd3e49d5e9162885184691162bcbf7da44458af7d9e55a0ab27cbe1cc795998492a3627d4f99a3e0f6c32823cbee4e914a89dc95333ec49df649e4b410af35e662be4f0119a11a6723d0e14ecd0ce308af2acf28799cc5122aca327c2893b3cc944c52587a368f901334af11ad71af1f99a2c9f877a7f318da9c15f3349d3f9486b93f0331c80abe7682bece2fd)
(br 124
(k 9 14 0x21a7124e898b54c63a7d12742b44314ef9994323ac57b8d71aec526e0626c7baac1a5869d12d1a2792d61aaf93826e071d1a677c4c245a256d3b389768e89d2be032751c940a9afa0c91aa85ac4ca7162c32be5613b25314349220f51229caf30ce37d09d3298ac79c84e96aa7296af26cc78e8b50918b96b0d09138891474fb2524a1a4611c49186a540e31d4d9224355ed15184a9368987f1628f29d870d1762eede162c3478bb8f93f250412244f94e71868a32be9f2860e2a321ebea79898b1d42c6c89a5a2563463e3162f394b41f62e7d8c568c9c93a263455f1b8682367968b147885d94717a1838a9e36858e92d1134d98af70ef8995e215371b1a21e6ba46cf74291796c9e4aad0b5939277b85d9572507f558ef51c744e94e5484acb453c94d212a712a4c523c3c9ee7f55b0c93b5e2e16a46d367798b1d2367b8a326c4e9eeab93c96263454327e7b91f4fe369b2a44a8c34e9364cd1b47838c6d5ec582bcc61892c0e3a1af251ae8b09d6285dc352ac38f84c55f3321a21662a71122fd2214f6f47d362447924e8924e5d9c55f2509d6290d4ab0e36fd)
(br 89
(k 8 13 0xb5938918bc342e6068bc148088ebdcef344fb087939af1786ab42be4e49c95c75ee2763152726e3a8f8189dc0c9dc9dde2bc7ba0657b142161e81a6c4d91f69a8e0a2bcef26c2555e4e89b136715ac9c93a8c2be4ead09b22e8ec9d1e87a1603251314292a0a5c948593c760215f2b1ee5dc7c92a42495370f82bcc7ba0615f2510b1d878968d18e842a3c2bd1242d0e4b0f4d881c5d8a0af92c3c80c744e84ec94b54485f16a61a3d0a404f14ac364ee91ae94824652fb30e4e1014592792c0e3a41494a628510d94a5a950428c33caac42922bba181c5228f50c42962bb9987b43457d4c49d2349ad8770ca851ee30d3a459c45888727ce230d1e79a5c961e2552513b929870d0d7a5839b0d2278c163efd)
(k 9 15 0x57bbc55c0c42c0480ab4429f613f8ea160213e4dc9606e90858784da1602f30c21e41c48a919298a13f034350afd0713449186a021438e9af0d5691d1a28b8f13be3b0d17212295344b94291d38c16361464dc04549370579826d6a539a2948f130cd78bc3429c9b78842a6e1e1368580c74549364e84e916d730c3fa6ce3057492949c80c74a19f686c6c7d8a961c7c23acd53987337e8fb40c214f3136e98ea06f1133749e65448b34e4b0109b3e90a22ef13ed5a2a48bab423c9b38ad44fa2622ef153a163649d4f13e27d0a4dd0c819df3b92c3423b3f429494342fc8a9121a28c9f81a164a186a926c8f85fa44855063699a7d8afd9890f40c8e8f32e4e987bc44cc6b9370343e4b0110a05f93e91a49df1b62848ca52afd0e249c53e06778fb2d64f3b061929a2539035ac75362544f94e852d44a93a5a9c5ae12a215eea72a5861ee5f92b1b3f45d846bdd8e1ee7dc9d7ead13e5fa8d230da69ec45dee3dd277d89b818f78e8e90bb26d0a44cf75abcc136e9878f740e3a0bb6190f3de86939fc93bbcd38bc960243c93bec57bbc8ea76f715703071344ca3bd8a20677c756a27c53bdc4fbed0b1b08bcb5de49df6215eead0b5389a28191d16a57c9e02e98684d99af740c4dc3c24a7292861c3496a43490cd5395ed13892515f86ce49c8a923e7da6e433f42c6c1fe367b97654e1e26cab2ec3ece2af9fbcc4ac61c5e3699a0614f1325ad7879394b45d8fec321e8dabc4dc767ee98291b13129cfb8684fc9486a629fa9e373b10354e4a08731cc5034fe374113f8da3f0515e2ac999769f3090f46c828ab42cfc98c0d1646cef10a7ba373f53c75fa89)))))))
(br 130
(k 9 15 0x22a41cac4caec254e61664b478bb3f89541bcc928d13ee329122a071245fb15a49d2244f38cd142ac2455653939405467b9f8f329e0e27491122d310ea31e6af59ae47ba1e2e424692a8a82957e8878f355a2c97a56af6287b21c5fa2d521071b1068a98f2b404539064786b3fbcc3153220e614aaec638feb908aabe327e8b9548ab184b93fa467621a5cc85150e97e8e92e5531b11b959e6454b315f0748c668ac314e5d92514ed10a94893a4e4bb519ec2ed4e176993cd5e899f8913462a2bcbb83b342a516292a0c6cfe698809472f11e419231b23262bce2a2a445a9c879e6af83848c6c80aa4c50915188357b4df31315640d1b5393f2cd073e53a167394c8b912a5c8af85d245595f19115578fd34d562ecaf34d67614892d27b190ab29e1e8d88da655f4968885c3cd380881a4459c2c4a922fd08b5790f27f2b46d4e7f030a555e4eb147e91e2ec1f696b34cb4e82d7)
(br 124
(k 7 11 0x9c88b56afca728a8aa4a4e5de405a6a31254794646ca3147255fa444ccc57985db164207d62c949298b451fb318d84ada63cd8b25898c54f4f33ec3e8d34a89562d141adde1ada662c4e2aaf18e5d8fe4045397e83c355215f2b2ec92a268abcd8a17f0d13246d3ac528247d0d96a55fac31762ecfe4b5155491349492c0c3ccada0c558a27caf4bd0d4544c5165dc7dfa15f0713f1744da6d7)
(br 160
(k 8 14 0x42c41e8aa93142a68b191ee334d72e60644c98c3d8b251079e889a630b08b20d5e2bcfe548af2e5a70796bc43cdae4c5078993b53c51b4cc3175819a6d792c0474a320a932c668a4652a1520ef1b4ccc58a41d454c44e9229896683b0c27ca744b34274f68389924566d792bf43f4c5838fd2a4c57d8839f6c51fa7792179c9519a28fb1192a5f67e90b46ddf6343c62a7a51bce6234c8b2a4779a6a31013cd5277a9c81a0211ea93bd22ab10b56885a0cab1adde42cef156a9315e6af898911fc44aa42549979b144abf58618a69ab4a91e62a4fb98a2419d017e98a69a54549fa3f4a97da45ae29c799fa7f2a4466067985dc9498bcdde7d0a377b459b15)
(br 166
(k 8 13 0x80a1b311e34f24a8aa3278b3486a3280b5c92a32908fd988a2cb44b603255c8448fd5151549506af23292afd9a2032d10374892c0d1b5fc64b56bc2c80a2a859fa35c45656af8c84853d8aabde219b0f405153f48abc46195e6bc6556335253c5155a92524b21257190fda298a92cc492ae47ea2acd1fa8091b8cb5c78a027e91b3dd0f8c8c52a62ac328bcc454fd968819fd155a87ec6c3bd9b172370d18a57c55e230c79a9c49556538669d258a7c1fd3e83106bf6bc0c1ac8aa0e0e0f34a923157dabc809f64559a57a8c40da28bb4e333b)
(k 9 18 0x4ccc480845a9c9f28e327d21a8aa449694f4064ab907f3be4a4b5e20bb77cc61a8ab3440cfe5498a69a2a4c61a50cd38090f40e32d71f681898b164a788fb41e321a713232779a72580849492944f73f2cc3c4ef8dcc4619ae3bd7707868a72651b12258a032509f2bdd22448358c65fa28cfb14657c648ca02fd1194c4fd405ae578af51b4e2b3b1155794e245662d479458b3305461f8bb2cc8aa8c66618599126099422aad459153c576794386b99a147015ca62651ae5c8b95393a519e454ad4f63f4f14047ea024b61e43d0190a1b3f305311de7e8ee2bccd51c555611e455473b0c14a92247916c30c132848a2c8aaecf2870d759a62608ad254699de8f1dca38aaac721ae579f68f15e8b1723f55ea3059bf53ac30b930d522246ba154e334852454643cb93349135d3a7b0cd35c669af4b458d7479312e51215b15232a5c95221e27eb0c80b5d0aab2885d9ae80c9422c90aee0e194c527e87d0cef98c3492bf433531779a7154c8f126283c643bcd3838ef98c3486a3292972fd58cbc8a9455c82d4d11f55f15898bf13aaf1e268a7ca3668a4c948ace480cb5ae988669156ba629f1159b9159c857c1cc19688aabc5f9063ca7c60a8e62871c89f8ad98afc6bacc489154787e9d24b45abc8a9724c59a4555ea3242988a5cb5255c874ce5214c59a3450112574cc5ae9f2893919b211ae89c94329034fe1a1af254556a2bca378cc5330b))))))))))))))
(br 121
(br 87
(br 125
(br 147
(br 154
(k 7 10 0x4c50b2624fe42e90a50953a5023cace16f124a8f8f14c61e2632f85bf4909314855a11aa3628cd071499e4a35c8c342d41167564e29ebc5214ac54484e929f2f989214bce99f84c88d5686938a543a8991d45ca0682468954b5410de8d34a8e2b01)
(br 145
(k 7 11 0x1075572c84242959ebe4fd07166c047e8b3485cb191f2404526ce8d18e59a7e1660ceb9a69becf41060d9e929ebe52a04ca54b9a08e3490e3016682aa544ab044aa64ad0ad4d86f4c955594aaa334d4a9a4f9071304ad27873638953ba364315)
(k 9 16 0xc31fa9fd944f4e98ca2a1c4899089161d345363253642174893b84a9327d225664851b9fcbc469120898ac849a454772cd761672f335fa1cb213f44ac567f411254fc4f62b4d4a84492b4d9087d2251b97be44be7a464465cb2f9680bac34193d524e637cee2a046ba4b972c844aa4a6296b191065596a24295334a34688ca429561c569a2428ca2b3b1fa465cb2f25a18319728c57e93f9293f28ccd24a5cc862b4124a1d244972e5909fa1677ea55253163223295334388cd4492a23573218ad36fa8113d484cd8a9194848c9fab32033f9783c50197cb521456160b32b963191464fe96669195252590c548c82dc85663c51b9fcbc456963949da971522a72cfe430bb28f10895a8b3788469c4ad224b972c8447c644ad3f5199a2c2aac2c9591e254b99fa36431522a97bf69a12b150f34b1cab12028ab34465cae907d728b98ac8448515b391b1325696c2da3c66bf5663c48dbf4929724ac567f7da089ea9ea5cac9792ab314b4f64a8da16101b3a55214f62b3f22a1c4c5929e5f29327ab28de1d2730b8c64ba6f619494b5254f5f240498a4af9334e98593119af118251c64e9a691911b404df3f0be404deb30f1968f9928224bb498c93f3e6027797a94294b392824ca0a6e0ee59092d296378f3257c9251cb3128297a7f1b7e93d496021f4929c478982791e25a901202929be766918a4488f1bc60d352ac324a294915192d3c4b54a949494f2f90f24851218a7920d2a1fa9507320d2ac12ad021e53f2cd26106ad24a107492aa544ab14ba2649115a629e4268b33ccf448912bb37d062b59)))
(br 107
(k 8 14 0x15262c9454c8490c2c9aa7e4a8a54bc5048d419373f42d9b0119a8d8952c4cd96854c94cd2ba66cb499955a1c860f112023884d98b074fe4a8882e687070c220c58a4d9a4dcfe420e34f2943889a9c5064dcfe370512b888c18da0a26252c644c4a4b04e71b9789894a28297cc5131b66bf446899bf50ba4811a38a56675f42df248c46cce6a07938b14444f266ae4a4a565628685d2426c9f24e8721838710e24051b4d0932dc8ca6a4a56895608ba15948e9280a5446b3448e930538d7c389f22b45da0b14a088d1124ad059a82bf480931a0cd67f15)
(k 9 15 0x9b20c62905455724aaac91a6b2f18a4492a45491234895c895398b92553508d5c92b114d95ca492a22a956684ac548ad6444cd43162a828c18ca944aa6711a289520a8aa242947ea252acd246749193f5114558a484c53a549449114d45d2228cc8c90a2289222a522a88b052b4513548d114d8cd22b4944cc6ae772b23f51112d4d5214a97315668b3988e90a53c9d28907ea252a929d21fa8998b34ee494057abcd4f2494e574925395624943791ae50bb3597cc54f0f0e21c5062a64241428b0541aa449531405facd8d89aa2e160de2da54828a29bca2a352a66a2c2b4957e98a2633546a8c525454c51a1bd8a504a32930528280b35594c5fa4f5312628d9aa0e2a24a4552ac309529492a5a90a24e63f53541b34889e25887ea241c5868f20d9a1bd1174cc61ec720a5052f43e5a0bb9fbe64a4fd534bc5ae7e97d145151a82a5ecd909454ed3388896c4498882a4d11a29451265db95053889793f4512a97b35372116a27a989a43ca7ce22629326290c451b15a18e522228b2156921445d32d24274c14414cd46c541c56266a0a03fa9a431132c955226225ef9928f988cb49f85565e9fa4e8a1948324e63212429294b16b419733f98c56164b420493174568ba6fa0c549ea8a9194599a5b112227c93f3e4f32562888a5b4b3c44094a498934f8b3d8d4b37c544862a48d2f1d34172cc42472154898982a524e2a78893295232a7114f852e769189b99dfc4454199a476f37d163307)))
(br 85
(br 107
(k 8 12 0x48c4885d4ac544abe422ac52e889a43275ba242447498a891f295888894d4a5256022443ca42892562e8e2958a89518a4b4e94f52b1109aa34a58e89512a718ac04c33307149836aa51e4152344d4b2473341838a549b0e24167e9314785a7e3e64e2471199a0cc22441c5ef232a66292aa512a9593f1518a4a882a44951227938be4df251122ba8a99afd22b0b102888818ab14348caa9478a0bf5112824a98b150889031562c1442d4a44a2b192e90144489a23314fc92be4ac99a97a2715026a4b2f8ac6490a4a4bca4a034f8a901495f30538a2c859198a91527f253a41c62a951154e63274a260a09b8e91a4fc8c24e7166c5447a942dd122dd0225e91b3452d23908818299b1d38cfe02b5)
(k 9 15 0x20a88d04b1b0c465fa3151948e2229454a260b331124a91517262a32225d31d112224c331998b9464e91724498a295d31d1234694a3a4b154cc5170f111414cd18a445235cd749aa46414ba5153144e2341246529d2162b9506630f45871071242bb829138aa24233152e8e2956184aad461c3ccf570a578a22089a096a2a64b3f828c5246b927f251638cb0dfa4450b1fb132d5de2e489a2422d724d88b478889ca5d1e4e944cc444b046687ea4b3f9899c528fd41682224a59299a174891ca7eccc4591e25e90974791cae944c96627787d1c1125cc167e2326294174973111125d8b930c166620b3320b3f929193a49ca2a895a94b28c8aa969fc4c8aa02b577adc2543ba24b98aa22455558089331436a2a7ca6c1762a315f29525a283112e9135ba264a4c44567a98c3c4ac0434a5e8ec644a9317ea227cb143f5150b789cc501448912257247d2a1f29522289a758b411724a912445158f8b92428998840d050f4458a11262d05f3253783782ec4d063ba243e45d3ba547ca3244c7c9e58a3e52a24b2144d12224f924315216a580a3d864647ca2690a32891f29519a44d124a8a54548923a4762a7147c056b272223044d54589a24958c852cd449d131d808c12e4950fe164de24d0160a26aa2d47cc944154530cb538911525211054b4e2f992a247ea22529277ca542b26f91ae63e30499a5647e2287854cdf5b89a25d24cc4f9364ac948b091c4e3a283138c9417ea0a47c9ac9437a4645c4e228924a1bd2a255253ba94474e2506264947188be58a1dc4f2a45b98a54be424a80cbd4a4051323e89c45f28b1018ea4e464f123b0152893c95017cad51ef7))
(br 90
(br 128
(k 9 16 0x216566362dd4651d9aef030a66a58ef9fc942dd4b159d9152165052f42d162dd0b9fcb62625e6f24743246ef24b0b668cd48477c546082d9063ea6cc226e2a42c8b26d9b3f0b638a3285d2e3b070f91363ec8c91c8441d23aea97259d860a47358989b04f22eaa89126458c14d9f422e968f071918c126471a5ace3a2968f1234d9c59af70e94c8668fb074a89959883d044567e59cbcf90e24cc742ce3a1b4718a95d1e2249550ce922a52e3a7ca3c23e9620546b319a748f908133a0c1f67e5f4a82663aa53e45bc1c4cc551e27440a54712642065e7ca3a1c4812ba3c47502a35996e763e452a4b1914666a6b1508f2cd4666c76561124ad54538cd499463052a7d27ee927e7c91d126ac96f15294f92da3c14647a04931be821d2519fc498de9592ace36554e90fa951d2830da839f24bce952a3caf925a5ace161f50723ac111ef91f22347d6098c4788fac92366bbc448cd2ca8613238d7d1e25e9ea3a49494919c4c13e9594d5d33f075448712648ae1cb61b47d1c475af87130499918608e27f2b28e99a892aa7d37acd3727059a471b82844a46cd2965a12b2729438b362a1828908b26dee669c63a16ea3cb48a94783c144090ba3927acd2c274991329b8e93f239092714b7ba1621646d2e275b09b9794b93c542748d11a952d84fd647bc7537239a88ea368312a4748d4196c388c11c62a66a2c9aa5e8e8cda091b8288aa55050e2cd91a6e7ed7)
(k 9 14 0x20ef91237b8673de3e47c48e8b4323f0b838b32430710290963236bc143e53548e4e49d0b83871305ae47cd70f1305f327ac99b151278392713b939df078a8f735c538816bc5435d023dde2b31e2a1c1e0b3d059c9e1649e1e2dd0b2164dc9d1d8394b19a41cacc9cb7a99272de7e19a89a6c1f56f0b77d049390749e1649e1f218a9211844860f0b2469b0616badc8396695107242cd4d96e89058a0dae1f4545371f136d7918b714b90c2e0e1f5590fad71236bc74cd599c60a2cc859de24d599387bd15275ba244489f26c932dcc27d20e41e161268952e4e24e6d24e7d5bc84398ef49cfab17cc941f5661051223c24c8b839f47ba250248cb309e89a4eb0ae228e3b0738893c844ed1d83a8c4dbdc26dee8ec4d820718f89b6bc8c1c5ae296717bacc28b214cce22c52111699a4271a586f1a4b123a45a169da0673078289196e47c2ce8b0749d2a6910f49d265ba244a94a20f3b49d133ea0483a4e485ae8985bc4c46b5d273e90520e93c868a71037c1d2a2a616f1377d04fa52b062a0faa52cc87a4f1512a4094d38c1de31909b448a5cd5820835b9e31f112609672726ad71458f8c16bc646b8a5282b393c96160504c266cb53649cb7a582248f1f483a5b96172129a227213057111a34d05cb198381374d9399b2109b66cb442cf766885ace4f25878309e252c7d0f038c6d662c430c6e7ed709fc2d2d899413c63e8cc1e0ae9))
(br 120
(br 97
(k 6 9 0xbb15226a522a4e94a29507479213dd671911a4c92741d1e49c8da4ef759c048388394593a656611f2752ba41e4e911f139389f23c23c7189a2e0e13a44d165d236839277c9c5eec5)
(br 83
(k 7 12 0x14a2b6468b2320df1d9589ac74a53e6363e6261673d1c47cc45191354ae028cc742b5171391bdc255667c94a14625d3e2a3e4a50793a495a0ace362424aa6b234544abe5372711a51d060ada2d0e46153939bd234d846c84516868cc8d770710525f15899159388acf49a94b193a63a474a50f3154d6630f)
(k 9 16 0x4c483ba449d062dc9b488338d482ba51ab92aa2631341e8a23eb712224537278aab48a8f77ca0e46c3e4ce56a6e3e49dd295089bf511919057c8c71729d937278a849a765b127a9a7e9b83b143c9014084b58b07222809fa19e1f274aacc2ce3a222b31f2599013a60f2d4a88fc4410649c9e630b1d307a2895c44858c73de2644d3f83cb58a43c31656f73e49d89f5d9134d87497617078286f48c2e63e83a4f111074fa46ad08dc9e7a47c16d2b2744d8a989762a12a5192741caca59463e4e622b272630741c2c4094a1ba0e7b9234687cc9c85c1c7cbdd2a2ccae1c491a567cb1491234de5b2ec24e6f838504df079f91309596a0b0709e9c4def77ca6e9e7d091d74de09537d761e2c75d2ba6f0c5255f25743e8e45462a03231fa48d41262f962c4c5c48f0b15a2e4ad2562a2171353d4a315f32f18a529138a8295fa793a6630f638a2a0ab92548eab4c51d24760262888a329544ebaa511143e9e48e8a3a4b9405198eacc89be5ee42c96b142b45698a5d8acc48f87920c8d8598b452868589fcb485cbe2610637c7c456863a6172f12fa1c8e8a50c596173f232a1c8c8acbe635d1113167a1bd2f48e0a8a9112a437abac550e5b4f83a2c2963a43d138a9310ca44d4a7bc741e67a41eb616e93d845b8bb3189c555a1662dd1352c742ce173520e59c15d241c59a8c5291d82852967279aba42ce0a2cc59c8e6af78080b6918df27b0c5487a2228af731e0a55ca1b1d278a91f2474349e0e1ef5f49df243cf72870749d673d1278888fd160a9aba448d357b9214560e4d44ae9f1593c052a99)))
(br 130
(br 55
(k 8 14 0x4c88b12338a6eba66844975762569dcfc4fd72cd092a24cebba392b1731b2467c9198aa6c8c9d2628a49152144aed6f1f176668715067a5062609b92b34a0a4713a387d3a4b353c3c5c89c99a8ac6c5b3e9d243c2271538a2d3b27e8acad8ac712a6286288fa6d3f3b12b3e838a6e3f4509b3e84d9c63e1c58b1d9182dc9b809f44ac7c38b15f2f70b38c9130e9226831d6284491a832728ac64b0a2223489a08c2576721c5118ab167647c99ba4b31224552d1233938b15161c5334fc2544aae63e4cd0f7494162984a79199d93f43ef7391394458a0e3638cc549293f4ce42cd4dc1c26a7158e3e97890a2b630cd456c71f133234d838880a4a714dbdc59883ce4cd45537639d8f79592341c8385b91bdc2e901464e31525e83c869612fa0a9f15071a7c8c51e820e349a7ace36d7)
(br 65
(k 8 13 0x80a3c9e9391c602929f423b252d916c53a426c8b30c458448614a9747161d5cee18e8e28a9b4943e4c2549198a9f56f1f0e2338629c62608162ce5110c59194b8a9c67a48ca5246a712ac7928a574c3c9d9d224a7125ae94586324a749c49084fc7ce938db5362e4e928b3b03a68a6199a6d6e26c44d1d9ca434b4ec1c5164d8e90b67d9dcce3247c9fa3ce922a90a5a5754f9c9f496a769fb0c479213ec96170722a7ca7e4b52347d0b0e31ba790b46c1763e4b4a5242f9a39419f98c4fce29f4592346d4e48c0b717471a3c2df291a0f4b29e52c6c2c6c2a885b984b63153a1b6423e4409626d2a32338cfe4ad7)
(k 9 15 0x11f07196a42613353b25a9085cc1e2b0b2265c94ea7a4b1b12583aec18c495f2732ce3631cd78597642c7bacc2831b92be444e822ee4b3f0c51c4b98f8a70e28b6bc548f5f18e4fc8dd3c7ca7f250713099a53e2a8b6b82572566acc958c592be5ee18a61334669118acec929498a8952e6430b1121fd2a47aee0e5b1727498a18aa53e65e232b30e31518a74cb48cc84529f246496a430b1267159c95ae26a95c9424b358d91d46656b324af97b92f22a09f38d163333292445d262cb42ecfa6ba328594162c948c88b5ca4b2183d2c2ccd792841c59bdcd749c9499258545267d095398f741cd749c94992d88396f251074aa64a75d892a24b90b9389f441cf725acc24ce2c545c8c23c93254e2494e941cfe54492d058a227352a2a0b14529cca4b3636112713a4c51724498a529cca497262c55161672585949494e9315770f09b7487144d8a2049335c5dadd122e4c52329acbc55e6a8887d2e4715bc7c489027e8a74649fa6b013891f88b5c1c69290a230f8a8c54041f9c48f92c405ee45480c75ae9313362a02b77c849c2cbb28e8b0a7cbd3b49a8e53d212828ca2b3b0ef335b93b8896c1171928b21a3838a272d1d238c7521498a0cb5334856e514aecb52188d2c5888124e8290a230f838c505bb08b7888a8a4c9b389f4335724a91362a2c475455d8d726c455453ea2ce2a71115252a3dcd780a66468d)))
(br 135
(k 9 15 0x22b3118624a989f617271218a9fa8c88ac8519a9860cd5863f682485535048d916c32ec4c31682506264d4efac8a0d2e4e85891504c17e83158f4f242a9a9685c9e229511e609274a8954664a17325255fa242929fab972ac492986a086f1c536859251725050b44cc5fa4f5312164dc9622cd088cc45053685c9dca3144faa5133352796899a245753685a962264ee513344b1453a963a13a27d5251e7e6d2964c55b51e42474cda98c79fa2453a4ea592ba446496a6afd898c514991ab6731ca62d2e3a475312e4fd3956252519081a09829084cc8491a32c13e973150fa4648a9f64e5cc452a0e34913331262fd12a5cc459a25493b94628a0cc5cb1918a15b4d86129c7145cc5cb1112656e220e76b0e6a5a4e930c652d1f1172830a0483c458b1d74a340bb77a967a2867352c53aed270ad2553145a4e24e955dcb6aa232b324ec114e22d73319a8714853554cef2ba9a91939a2c2cd9a294b393c2c52dde14e1be4eb3a9a42bb92866a8288cb442e621b449a2442e4e66ace8216652d4e2325132498932a7119289362931287113054b1d74842cbf312952724a266892e66285b35fa264254e21f46f568ad25533270de1f50649c1c89a3a1f48f316d623b492e519282c58389898c50e425753a2c2558222ce29292f18b1d11d27ddf594460e15a38a449523c1bc575688f1cd2a99938c12a6ad25488914b323a988ae379c44d6b215e872153aec2432593c2e2a79)
(k 9 16 0x93a63212431328a2b5ca4a98a3945698b1d89be42dcc735c89bbc9e89b89c9d5a62835e8a711aec14ac547ba265c8cd24f1398bf4236ef22689396624b527514e514583c84a28a73be2a7908b538a72bb459ebdd5a3dcfd0b64587d909df4523e6b92735d9b155c88f9af451fa19e2ab925a4868a0cf155cd548f9ee35cf7af91b77cf52a2544cd3645bdd8b1124e6b90749e42183550d21644cb5e3b357b87d0fb55067939af156685da9c8b1273394e591273065a0e24c983278a9f41c4c1968713062a1c4993066ad74ac041c4c14a94635c60bdd070e972a22809fb270e251a43154d976172919273dd13111124abf490a5e8fc542d889c9d154dc1c939ee83a2a455af011d2455124ab068228a1df114064f1d2463a60e3bd82e50a3a6891a55133bd83151365da02514e5888713062b333e860a2a5c91d2331c1468a89bdca2862d765a304e91c5ca25f138ac1c454e245582d745911236a58e54d889bbd768912aa29ca26ce537c1c889fb231464a9134bdfa2469538c554e111939ee8923e93c542232731cf74ab042ec8b2d8df076187ea371312145c2c4050b454fa4f488d2cb1038cc515305371353bbc4754528ae94f6662822a587358d88b182c37e88b1d2c385c7c9091147656485364764a3a4fd2469d486822468d1d31d28a92ac460877d062b013e8a0c54a5226fd11359c55a2a4a7294b1153844e228903cc44baa514d4852ac161c9c9e9d2a59471113294aa70a3a2d3baba4ec3262a2a7688cce5a52c0fb5335e23330efa5c9d2192888d2c1f8df130fa85927a0c844ed4e446661533349e82e972816e974142c44cd747e9244ea65049f1becf3b8ac1d0719)))))))
(br 107
(br 99
(k 9 17 0x25a8ebe51514e4fc44589521e4f73a53e26b113f515538539fc98a2a83a3c4ed4b83a369f41c64379164948ca168f5884bcf67c9bc3f8b90b7ce4c28ab14de8b2327e98a8f529254b52146423290d8e7618a5c8e28ba5cbc92a9f232223de468acac97a6e3f69f1b1253890b247193e92a1c52146d0b3f572791155052624e4648e228d13f91891a6b3f8da0d3e4643da366f3e41ef5f25a36119494e2f74bd4f3dc8c46e5e419111167146c554f0514a12a909f27ea2aad034cddfa7ca94de4547922b055391b2428ac5c7ca2b2712a4650b8287ec059aa524a7ea2a8886390ab456896c2e4a4cd1b15a4acb6224660ab1039c95f2419255890166aa51e244629fa9548491a0e48e6f0522246d3f82a2a2232526b215484d523446370562896c1e3220b3f4ddfa83083c460a8d2160e72d8891982919445fa794fbec25f1937860a54fe1bc809124552a7f459012629291b22cf78c8fb21466a2e02632224949945e027f4784543ebe64a8c852d2c991f47c99afb80a3d522622a6432512544e6290c54379f711262529f24852f44c958aa2d5a44c1cd2a12ac1295319a8790f2a52564b1103e4fb212564a1ee6b0111289a5e0e27322c7f4ac5422b010f6959a8a58cc154ec9)
(br 123
(br 85
(k 8 13 0x7106f29cc5a0a2447d02b317253a4a48a949188f9f8a5089a0cfdfa475257cc4c4b4de478850853f65eb348c3ba6a1ec85379274bd3347a963219c4f9359793c7e9254d4e246a2c928b348c48d373f38ad44fce213c225fa6f27e6e09b27cbc6f13646a7e4609fa5c8d3749d2f14b338ca163b012a621499a2df229462be4a99f327a788cccd1e4dd1927a92be462a4b234f8431ec7707ca549f428f9489bc254c21f295244de67135b496b10a5499b53a6925272c57ca2e3f1124a4da3a0ef4b12280a96323151995853cbc6f10110b195a8c592a7e4613f62a2c388955a8792044a9847c9c5175d0860e35945871292952e4ce8515122e7e5cb363f05)
(k 9 14 0x4450112d4d442c7602346229f042c760288a9c116a5c1d234f88510b2353c6422d4e26ca3c660e26c41cde26c8fa389b27e461754b2d15990a7f250a789cd422c529fd6622d4e246714f92309f91cd43886f4498291d241fc9f9b89f1fe473f4dc7602b509922c459fe2222c16b274a9fe0212a1fd4a2be7b9ac445a8309ed4a48e6b0153b241bd3a25e9b9bd4a1dc488f64593c0b7233d8a5cbd1f4597c448b5809a24e85a9874915c91d7d2a7f59892cec1fc7192a334b031ace363585cbf5173707f2a2719291968c8c9190748e228d0e22ce6a0fed1528264fe469ac688e23e92a7b91ad446d1f4ad37529210859dc7df213962cec8cd2c8b838b50916295d38c942356a4890a4d4c557ce6d1919bd3e22c296332b1355287f59c6c57c42a7ce610ab50e72f0e75f3dc8d4e25e4f23c9f1620f646c8ce241c7b2944f852a7cff233084b202a507b3f84f4fc8d0a0e31f247012929aa4648e7f2566ad427e460e227c8b2d4c3070c22d8e723ae8f91259dc1c2453f239c88da470114a27e46d1669bd3705))
(br 141
(k 9 14 0x18212afb569bc8fadc8b87e8f2fb3247d86090afb27a2e6f97a9c5a8a77d8c92d45b94f05202fb44880b2497bee620b795d3d2f1f7178aa3c20c7ea229abee6216e4690637c1438a02b51fa8bbee2a53c6291a8cc4423ab5a8a33010629466e0e349a7c16469f16e2934f0c9889fa82a2b1f08aad66a16b0108568c164664cbc48d6a1ed15335927e8fd19b157d846adcaca728a92566ad60b3f4d91712316ae9809fa5252b82d3c2266e22b053784dc164626afd415f72f538a707b4c92a4e9366f132264914d94ec912a2032f5391f20a6f4dad56667089304a520ac32cc4560a648c17da9c9e2022956a5b20c90a0a2b9019794efb478a512f7eacca0a327e92f486027d91582a6cde505351d31123445602b526a1bd114d62a151444d19bddd4b051fa828fd416b29aa221e5055287ed3c52a6b3f8abed3e8b0953a60227ca714a4d96e5393e838c82cca59aba448e2e9fa5a45ca5041a564f598a89fa6c9fadc9f8ec056a22e4f6431116e16725908b34fc9ec5d0b4ac059229c9f24b230d14fa94a490a4e4859ea22b314a4591548ca54f852923691a33d598a5222b3456574f04a907498ac7c5297722ab54d84d93a4a8fc57598b54947ea6a5d1a280a953e06b4cb141ad330114ad10b5234d61ad324054a7d5bcfe0a7f)
(k 9 14 0x1151154b55212b1546c041529ccb4174be47d0626fd1252562a2272d038d2c9e66c7427e971580ad418aab8a91744e02c90b94e862a44d15291f066a2ab58fdad361fb1d2572127a5ca031547d6620c529071f11a0e3154860f4b2429b972388b97e96a4551b2b4f88a8da2063b431d2388b9404718aa34204718ab1417c8f8984fd75253463efd55c148b89b2a454c049a8934d53e0aecd27d37059084d4acd0c9eab0f224e42829219aa7e2afb1524f4e952883ba5365389ea42834f9154644be328b9355662a8ec056a4049099b1129d921074be4266a3c66a2a6f29c9f7d85692a5058af925efd0e93363a8cc04748cd11ec352854ba45493e46b366218a7ea55217cc442e53154a322a5190891c6032f2e9193f4a5a5e7128297b14f23e52f4d48d0e25048d88b14fd4a8a9254b92028ea5e469c59b1555ccc2a5f65a8f904b49d47be5925acac4796b0b5b822af964cac13ab1c95f21fb2f8c84ab048ba3e2afb5391140441c6444453c552ac92d48ca2afb4d8a716e538e94d874aa474a9d1b191254d94e2cc8aa9cba16653c951114f153c8445013e9413e511404deb322a45e0288a9d2a4042bf258892545e02b366b240a559c961613f9099a9b16660a562a1d285adca716316d4b42d2a52d0b4753ab313f2567a1bd234fe42749632a72d4fd9a9b80ad4ff27))))
(br 99
(br 97
(k 9 13 0x8d4a84650542ae53a172471015cc140de6b42bc54a8b0828859fb5b7dc95193a48390646a5562101939fa416322029d1cccafb045c4e3208b156c63ed4b8599602f152a3c2542561e899a87da55fa43c45c1c48ae452a54898c90b3a4359c452cbb8c8a59355d98df689085c460e52a54224ba39535414e2b93c8fd1724ac54909fa8ca2b7d12a17c715c91335112415155c9074ac451a23c44a1474a0a711fa8c97422afb9f8fb8b8226b2fb19b3187cd4233313e66e267198391946cfb87c45069f15f259075d95f20e7b9bcf60f68f20e9f4187ccdc4054b2f0469bcf65dc1e0a454a506f97a2e1e6567b131468f274aede208da698298c6c7889546847c1d313caee1e4dc749014552b271192362e465150e6851b49d1f27993a3c1124acb6228da2e83a7c928fd4a86920e8a91252c64c122a95938465ca1b4a5304717ea22791cab198c3df6a7)
(br 102
(k 8 13 0x58bec88b2505023552fb8a907829f441d5223a8ba95e2274495de45cd2a507b928faa964869274a50d222e8899493b24f6a97dc04549e220ea311a4d5253daa5f6e907b3a48d10246bed52324fd25a22c3f9de7b42e4a22e8f7dc054a4544191b0f4fa242350b092c9d0b83880a4aa7c9d0b8ab247e8fd1fa85c067e4fc939417e91b4f8a8909e32742d1183bed463f490a228d2169190b83bc53e06f80bec888ef1fe02c90aa7da027ebc54a9509093537bec26a6f7dc153a1d30f414a90f1414f6b14986f127454fd4fcbe49c3dbf4defb1fa53d2f98a0ef15188b0fd1e4f70f10642cf24690b3ec149a9fa85bc53eb9)
(br 92
(br 125
(k 7 12 0x1053da968a6f1630f0a52f882a94405fa9537d3c829d22c4464f72787a9c4d4fd88a2a4152526b214567e53c99a6a9da622428acee7e1fb15a797193d9441d1562d04dea30de45c909e27ecdc1e51641c3c9acfcbe1d23cc3c48cdce622c7b2be8b888bf52126af19b9213c5159f97c41646529218b9ce8a4149ac447e8956290646c569e1fb1120b2112520b1999a2b0710590905254a38acfe769f)
(k 9 14 0x11d02154e45d54c5a2c451522298877c44429633153bf42c51612b333dcfd4553e4d43dbf5155387ea8c98a2e83a7d0719073184f646d0644c1fa853a51a131b1a9e851cd273c9ed4e0df410a53cc9453d134494b1b0f30b2b63f51a11d4f49c7ea4b313a4f27b4984c5fab13a44a9d22c4954c5fa8aa34389d27e9113f4a50e274a227ecc4e60f6a72624650b88a950a7945c3c3083da9c1f4e69f918b73160e4454a0735ba7c2f93a4fa2c839074551643cf6a74689d1464ecfc4594f24b3b9f854cee0e9f18a7e854d547d3169e0ae8b89c3d0624c8b1170718a7b09a9fa5058b2f8a84567e22741aeb160ea3090a8b2339ac627b1511192c8d079d83f4e7231223e91a5851138c569e9f22a8388d3f4f6a72222de02a537c142a4588629bd4b174987bc5c1ecfb2f1073c9ee1fa7b97842a953141d15a79bd4658d4f20a8acec106c53d852c1511454d73322a8ea768591d4569e7d26aa791535935314f685c5d3e2349320e234829e61e1e6567b5387344c3e92a568e92c491935989e489a354e2547952c3c89883a2ac5a78fd56919262fd0f6c5529bc5295a2b48ea967e29ca51d331878690b13dd05a292a8d262918b195bf4c5a797c48d174bc98c3c52cdce64548ca6ea514a52e33310792a8fa4c4c546d14be0f274a0a8d262fd11ac5a7a7d16f1))
(br 82
(k 9 14 0xfb19143a48a78c98a314ad29e62fd0a1c951226f5550d5a29e4e13e53ab663110b7809190bb89c054e277193f50b4a9710ff610e65dd44293394944597d024dd22233615444fc467654511899bd8b05088b15193794e4651147919044cde5a2b4953cc453e0ad4f89f43d4e7911942ca947a8e623e480a548ca021a50b2452a8f18a479192cb013e4dea393bec7b853cbc539171323af74791d1f65b11d8b9167d935475326511e3dd32a78082da171329c969278a8851ee998ec0423aa323b133dd1f193e88b26a42c7dbf69223cfb8c9547ea1649e021e6327f4a889cc44aa2644d17151f64586f48cb43fa1642e6e2de2622c912660214e4791713113a99e4a398c755a4541ec8aa8cde1be33330de4fbec1e54645cfb0fb969bc794ac9c3c91508b2f88b9bc5d473111e2eca324c85a3e2e1fc8f1023496c969e44b6a6349317c9bd171362bc425f1942c4c91392bbd2623313459011171909e2fc2cef1fd2a216850fe89a2d5a224953ec4a932bb2367ca4c98a2c3be22988790fe95939ed4e44d2525444c28d1385ab62a44df33120a7b92a225f244c9585c445691398bc4778fe4965e5183eaa50b8984ad7c2a69e9985b92d2cfb93c051ec9)
(k 9 13 0x10510610a5d917071e2f947ac43f92108a96e4e6294b85bc478b251ead0b74690616c8d32420af925a0d1ea91418a8ef41816d1e932dc629bc418c537c5462be60a1174792625ac537c1c1be9e45c547ba4e2b4c597be5e2a30c187906106469fc3e6a293d3d0f21e2363264bbc962344551b3265e215073051587c65160d2c92468d1158795c2364643e623be2a6f5da9c4e9524bc42d8a72a4a7956837ab52a1f68c9e28f58892a2a629bc4ab2418a6f23e5af10c92f91e404f929e23e369f93f60c54defb5191920a28de30113e8922a8790f45531405e2ad1ee27ca38ca1e4dc831460b26f4ec9441923456929982b163a2a4232779bd469517645a1e4753111685c55e2ad21e20c6f8288ba5e7c9c43e95a4ac2de228ca964a3c88a1e28e324549d2a43786f8aa8e0a022e9e6f83a2aa30630e24c66e6f96a2aad78b162691)))))
(br 91
(br 92
(k 8 11 0x1368fc64a78d18fbc47784f9ccf2121a09a31f27a89bbe3229c52a6ad145c379a31f7888d1668aa7c1bd3e529ce0b1b22e4f8671f5178f92539488a021be32a5091a0c555627d214cc4188ececa0a3a9b37cfc688fa4f9070fb1528b3f4188aa7f4127cde55c7e0a23a48c5c598b337a0e244858bd3c22b1b8ba7c528d145d0a41cb323655c55231f78a8c10139a7ca78e91f18a9f8c8a324c9f14e1ac9b1cd3e8d06b4f8914d9be0a09f91823537458fc144692229d1742c75e244c33c7c4292229c91449bd56f7)
(br 82
(k 9 16 0x779e477c4c85c143a63a22e68c4ce97887cc4ce95ac9c9ea2653cb5494d1828892b4c51f45a8b5809f33d22ea98689ad0b78892be50b10b809a26b5a9012b4495114c4f28ca24d11a2c555c4c8e88ebc616e9939fc378e90f313448f93a425a1fe7e8926e2674c056a1362455a62c4c8eba5e227e2249b8fc74838791bd3b9ba7e0abb080cfe0a3a5e2119609f56a23a6f0e98bbc5660de912ac48c1441848a0e2ef16292d46d272ac25af93a5063e51d3ead41bcab8fc1493a3e07f9bc76361069196bc5a2a324a6887f80892a328118a9127f018e844c7cc95014482dc051e6b1826892727e4fa16029b5a880cd4809136295a245a32d2268c89fc4dd2247350854dcfe031d789194941a4f9378ad2ccfe47c041149ea4af93793554c92be4ff130a38f8a726c48a2213a42cfe028937891202b547878c5c186232514f93a7f01069479d2a73fc7556f7)
(k 9 15 0x1f2ef2329190b8a8b57c9832712d4551a5a8b5416367f2464c8c9398b549bdc222828ad8aa355245d4f22e8f22e8d22aef538c907f9fc1532bb1073051546915779015051d23ac1454f95a868cfe0aa30f18d877c45075d8125b1a6e9f2ae3ebb82882b4441e0ac5518c511e28d8a59c148095af10fe568a79fd6623e9fc951747aadee4647d1498a9caad3448a9197eb14648b355c949d976395250ab56c55f33d192495a21e28c97d8aa31a22f9114659228ab323c59b15e20feb323d56f79388f0f147c2c495f28a91e8f87cb25df1b2161a23e60b1f8d92524ad1559fc4691e49956f724a8285f1bc77a7e3be2a8362a8c4158a5495a41437b15464fc7f23e3fab55622eab125415154cb251ebb89a44908c92d45acb4919257ca74c1898809bcb5305d23bc60c052122a6092523df28f8c977c4d058d927192608c977c4493c04789925ac1c4056a8f91d16a9f48e0f210ef8c93f7883e58a80d3c8aa5a60d048a9f3256492d27f0124af95ac4c83896c1d6ae905ac767e2833f091345379fc763f055d859896c5496c1c3ebe46488a9f56ac1102b337c9c3ea4a49437c04379f63a4c48ab1493a63016492d0de7d07d80c748a860d547d809d3275acfc324b57c88324e3244890af1989dc5aa0b3f2893922a5160a2356b3f2f8c90d1468fab5608f1088d164ac959c7c2166223699cc496c4d1a4547cc756aef519014fd1920e8c93580bc48ca4a304f94fe02b52321bc8f80aac318a0bc4a0ad42d65a9aa345a9e2f9278d12ac809f2b53c67f1309e9f880a14734f8a74cc9f8c89f4fc489126f82913226e946459c05e212253d12609bd1f08920291304df3f5587898319099a7c3890b3f2f899a7e4f448891f583015ac75ee9b)))
(br 83
(br 92
(k 9 16 0x25efb135455e225e737d858c8ddf1b25e748fb8d92f11a3c9f69f83a2c789f61f6939366f83883bc4aba4e49e0efb979dea30a9214a2a2e462cca57892b20e5994a22c9b91cbc46a7c8c9fa4d9be0a19c749bc8b55bdc49956215360f36353cfd3bc8d29e61c6c30e5efb11db192346aac4484493e0a7b95574a6c618937d9363a4f6a918620df60968d106449bd36082852a482bc4f69d338a50fa8910a44927311e24853145cef274f27b1e22c474a7d069b1254d4e5295159393526a465ca8ac5c9f98bece61065589f1ec933c9c40f34323966fd123454be8d12f239d29b156468fd1c44bd597e8e252e225f07b889fa1ece2733c92513654b95d21fb250f2e558cc4828f2748fd247050713cc76e248ca54d4fd4543e967053a4d245498a2a8d55d3c7e9215062a464fa2ac8d0fd1c526791cab19891d4152574c4d170f)
(br 97
(k 9 13 0x954651efb2027492f0e2549cdf71b05d1e5563a6367f1e22229f0f290889989fc78846cc65a226328f5589f24e8f7daec27c8f4151a234469e5e225f2d25f2149df7070f68387f1ec41e228d1011fcb23e9be0a0feb32944689d379ec1bd3a428a53e4fe9b7887719c23274a14ce9f0678c8c1aa8c1749bc8084e8cb1913a52c044064e895991345dd27f55bdc5298241e0a4b4909e4c18a883c14444f260c567a0e21c50a1c5763f9bc3fa0c598f67d83fc45211c576791364848bc44fe2227eacce2ab928790fac12ec4568245495a6a043956660d1ca5c441fcbb3ca94294b2478bb3ec4c214c14d8a53041fd12b3558609e5771d8c9050799a9fac109f23d77070f113daca3a798d81a4559a94a829fd56b3688fd0e53faac4d50a3062a2147d2248d72c8423c8527438a349f131cab102166af18d9355648cd1c5ce6b2f7d827d0a71235563f47b1fa394e2fb39852bc47b0ca7288952aacfe10b2110a715d9e6630f)
(br 82
(k 9 13 0x80ad412b0139b25df1b2328d8953a4a1cbdf62d425602c977852e6247aac3496a1ed9211980cbd565d0ab1ed12568833e9e44450164a54e93fc9c26c3c98e5e4f8b5262c93c44b52791be464b94fe2552f44c154df270f21f6264a9fe2e44c95202b508924e9588893a5602c977aec5d8f61fc889e43db052a232ab3ecbb9781e623257481bd7646517531199e9539c8c13466a7b2a260919788e968cbe261e3133a4888853e95a26c79232e574a7c144594a2e9305ca1e64a4d49b8a8ad194569e5fb2f9889893b5f23c68a32789372acf1989375d9042ce4a68c148883f4ef42cc492c451222c4caecfa22337569e42f9113c89e9ecab273131113c9ce32938e522c55b0437a7536e98ec3c80992445250a99f4b5324ff0116ad18287ea6a6916a879394d6326487f789ec929faf98988f2b5350f94643e64a9ac04feb5222306320ba569fc3dcd602c9085164de47892c44444cb1916647c04feab9383f9370124a569d21ecc18c9e48c982136184fe850fac180ad43042ca148f8c88f7e8854d84463289222ad0b323e962cc8f93c048b8d2e93faac3c88f1164451e1e50a7d8c885264ad808408f31926f3574bc63af7)
(k 9 15 0x4bc3966260c3c3e56a64bbc46cfe3dd0f1f2ef3992b1f3171f28cbbd464b0ef8795f43dee4bc7ba4e6f0e28a88541bbd467b25a232469274b83846c8dee4c5232628d1054960e98a2aa926211b47204c125ea39933172a2b1987a2c3244463298a35ca32488cb4f14dd23064c9e62919be2e22b41474609254662b53879112d4306830f0e549622c977aec8282cd547d4a8b5748466469f4585f0694196a649fc4752d2aac11de4e6f518649fc3ed0211a63919932f2225aa7d7641c64b0444633671073796aa31fa8ca22b11fa8a8fd4563246cbb28eab1307cad5471d060ad62a888a38093314658c9e322d48888360c645db26267d083326365d96246c3da3547317787f4bc7c9fa48e32234f988863839bc2acfe0fa276a7cb5d30748caa8faf937c4c9e89f8c8429f3011e2ad18242a243f8809f3234d65e0a346c04ad18289378854f966aa1168d3c449cf1379250c180c8646b53e923246f1266ab74c75ee27515112e52f67d8fa68b043f88941c97c54ce1fb41345119691148d074e818d6a1f47f37c54fd60a549296a60ac441c8cb05ca54c5a9ee4ae9121305122823066afd415151199a935aa9a4b20c18cb95052b23067222cc1a0c54fa247251ca8394991c15d3132326887b96260ab4d1226829ee8915a60a0a182ad10a897b96259aa8d111248da305182b1a18f1454c11e28acf48296b2520e60c64fa3949ca74852ec1edcb4d1165dc1c22cbb2169290c8c4cd561bdcac174c7424d0a1c468a166a8a89f47547728e53c4c92ec6084b3486964a2c8a9ca468fd454e5568c9608ab2350a4f898e55885dd7c57c4293b5b10a4ed1d062755725222274de2255622d1ae574cc61e9b))))
(br 79
(br 97
(k 9 15 0x224b946426c5c8e2ab172799aa233111d9aab2888e54448b448889e4cd988790e5989750b26c3c862a9472cc4ba8b10544aec8e2e4c50f266cc466a0a89131446163eec62d48c95958e6a798dacccf3716a788731f244aedf61531587878c6d010e622576fb1e28ac3c748c53a5e23ed1918a2fbc422cbf0f988952e5018a91b1fd66399a8b93ec3e9724ac3c46dd2832d54a4644798aab054a6a737dc6c789212548c9e5f6314890ee9555aec2ac7f464f2669154ac3e23171598299a8892f17559445f624285c1442e422e62af110524297a0b190488e35982b14de414a920b1941ccc4445d908f2224378e2b934437b160b0f458c529445e3245d2146c45770723646c345113f8e32514b19a58f92943facc7c94a446966b22e6e13759cd5197884dcce3facc474fa8b878a595283c451a07d1c50a3fc6c5994a9b26a955a88ca0a29a247ebe41fe0a315e214b19a59ac1e307388715c852d8b0544a2c9b9f21f60e44848c14b520ef138a6cde3148092a26f1162be407192a027fac89d254909e2859a93707fb1c7e22b308537847eb3052e9334dc9ca671f88a2556f7)
(k 9 14 0x20acd1fc2e5f6a311b6693741d370f03fbc62e22ea51f678ae546071495264f5258894b1d29e8d9f6b90ef8d833d3e16cd878f10f6464bf1d0d17eb35ee790713461e1c49ba47017b8e93448ba0ea309b80bdd4a3bc77a8c4a925485d21fc9b68c3c202614dbdd9ab521e8b9ee0ce10a588a9215d26798c3c8090f4ce222328091f92a44de0e3015abdd3618b110b1789d33f141464f14c480cfc58e6a88c562ea307e91a5f26d220e95498b4f135445319b8e54562e5f45c3c4dbdd724cc2562aa31a226c4d91ab91e27e86124a9b88a542c6fd2228d2f89524536d133c3c3a525414476470144536f766aac43e6e8b9110e24458a8d838b51119ba630f23a25505486225ac1d360793a4222891f4f33187cdc8c9de5ac1c4498a4ac5d4a4dc74a4a4c4b36889a9fb4f1cc4446f4ca6e6f0f29292a6278846a54d1888f12228d80c5c778ef12191a6d6a4041f5a31146c1d9abb))
(br 119
(k 9 14 0xcd04dc9c2831b47602cd51ad466c3c22e7b5299a20e8ba948894a20e6f4dc9c26e4a8bb35921019ba8c8a9f20df3d23b5980c9c49e02a51023884551d4da972780b356a7f068c9c8ec5d22344b93b88ba95132029ea26224ad0d64bcba3cc9423cad9ea271718244c797cb45224653d44c5d12f449e4808f94067a4b51989c5c80ad4358bad152c9cfe1f268c9c4b62e58d1345cd13b9114046108f8cc5c4465a8cb4447ad64ea51278b9a2b951aac37a2244456c7456a34c924e8b95aab489350a3939bc4ab2536405111471d1566482cd462ec056b2722225b256496b0708925592225562561f17528449414ac3cfd23a8a91d41e5a4b51764c059a23421f175287cc9536c911245d2aab3b91143c8aad488b242c6228e896a823e5a32723287a2a44e5b17559133e592910fa68a1e1a21be0287c9d075a91364a6c20e8111545cde2972712759a0ea340c056a49c9b46d1764b351ebb)
(br 123
(k 9 14 0x3c453de23c5015aa943e9193c491a5e24d239fc056a9b202a7880a962e26ca56891722ea5648930f62547d49c0422ef99294380a956b2711123af1748c9112b5809014448ba4ef16890520268bc53a3f493c044f5e264c452a21e3460a47602b54db34a792593a264963e4752547d5a53c202889864b27598e924f0122e92ab454d7724af98988bc64e92a288c942b64e1446142c063a891279288b2228989b154a4fc4755d49e7e2825762280c749fc4cc325060a24711274bd661c67f018ea26b54d93f24609a2cd567f01113247019fba4889117489fa6d2780acd9aab023a255212a6898b05202b513744d8af15287c8d1226e94650152bc44b535a78a593a1e3e5163e4f13a48fc1492c3e7eb54d88892a52d2ccd111a599a5292b0f11929652e4f014e882a03352052a4054ab510f4050222337345190ba49e6b014e846da274a333726b0152bc5663e460c64306ab0127ee9135828911e6222053726a889c6327489a9352d50252cbe02b311f49d17888da45d270ee8ba1452aa63222e9fc4dd24d51723b2f2ab2780a2441459a6a7c8a5a9c466e22e9d2049a9277ca2f1192845e328e9f245e228989878a229d38b1556c311b2d88894a5ba5844696809f59249425e5ba5c0480a6d6a27a74a3280bc4496024dad63a1fb252023ea2e405a2f122249e02c904dc960a4b54b80ad49a9fa4dc3d9a09f967018ea26b501c61f594464a464fd26e024064e1fa80a4b3f1e2a0be62691111928b58084652288c948ba4e3f937018e8a30f12d9928b11d809e2b589a942ce0a3f52a44c52967117484d8b5389337e8b593c743694b132a22a6831780b35568f)
(k 8 13 0x294495f69b0fb4db34668c9202b522a92bed362163151925a94cda5a8c7d825d2e3a668714945ac747d96a92b35370f1326882569e7d26480b45e226c51b344aa023944d9fe4a7d2659219240a8c928a380a94749e24ed4b80b356a1ca692c448d052f0669c6922424895d2a3e64aa37dc9c4e90533492ac5362170521641bc462880a963241ccc4150a464c58a8c5465e30f45b0c589528788291196aa4c5789212044b62f1146854a056a25a445caa9649174fc40cb438a3214713628fb939e48a93f928a989b252222682b242648b78899648c95ad7c898b58e8b5968b545c3c648e512d74d244bd932598bed36264b11f66488ec044be02c95ac9c45d468d0fa4c858995f65a82bcbd921c50146a6d9a1e488a342348e9c5324dad586bb)))))))))
(br 133
(br 91
(br 90
(k 9 16 0x1ccd323a34e024197ea31060789a54674a0d3e404ef1d2414e9809fd1240480c14689e28090174c9c808d182897c9480a4b3112541c9dd3030d17cb4d1ea50c99789d345e2809017489f13ef140422a6798bbc8ec16362032741447e6293ba60610a3ed2c3ecdc2147b236032f0f126293be4ee0f9306628381c7c4b50640515106a58e92d4748ea03370fb4b1824fcee33a0e62ef51a6c49d0614b389072172a0a226069909829b9284fc96627d11322727a0a4225e6729a9ca0e628929697a4e89b45f220e710e247c34e9345e241482ce489cb4989372113144e5a2e2618ecfc52a56554ab9f92d8989fcd6632f0d61326b3b90d25f358984dc8c1849b8386113d13559094111252cd5d327808f93048eb4410672b04f1a283e9253ca0e634b04d87da5c54f13a834531308bb153c5071377abc0e5a5c84274af86c9c478f64d8529e4e530507037488989f97cb413f23abc849683bce4abcd642d311e4f90d4b65e2bc8f27ca582842cc57f1b2628384dabe4621a9aabe264949b14b3574855936af24673978891ed7f272aa49d25107377497f0380b5c3a5014f852ddf1515327c81cbc51a26ef3ec942471d3895e4f83c63b1377c3409f3f89829f236ba7d3f828468ef234152d2072513f82a5a7d97c0448d138292349e1a49c1f67f2380881cbe4ae94d90141480ba47481053652cd5254b6032f15323a186033f3592f35c97c0497aaceeaf1019787d4c50d89bbd124bd3f1f47b078902ef869d2206022631d3ea8d7eeb)
(br 104
(br 105
(k 8 12 0x96c752704cb5c8ec9eaa928d79ac844fe6b13042c6dae4b45c9225790b3f83c142be5a047c95234b1232f93a2608fa5a5e81c94296972d0794f91310b2f52c544965b056bbe428c87a58912931f82896a462607748c4d050d62451e1ad5b2f57897a4c82a4497a3e4890142a8d7224a14493989e457c4c17cb910a8f959664fcbc48844cbd1f559352062cce7414c91f4953f056bbf42663a21a85555054888f13ead06b8a9313b91e9911f82a455e15e93202a32aa23f414b60a915c8415224facc89ab44f95e14f3fc5d274fcd68325e93a3d4af1)
(k 9 13 0x1464855f0127f032628993122b135791314a42cc546ef0d7484779e6368183be5b13475468d020d3e7f5c87f8e89b13e730834c94a7f6b89b91e8fb5e062e4a5c4c9ba960fa1f6970746c747489f4fe0e835188fc7444a7c911234f8993994b49b5c9fa9614a9f6ba0d5f0503cc952252846ae4a5a45fa2e44b65e912960220ab910e74a0aa51364754ac1115988fd456820f3314769682a460640446c74b9106a51152f892a2aef41a454625e14b2d9f8c125e90a24a593c049886bc5505489154146bcb54af9089c8e722472f939272e51d20ad78a91f25f2720ad74489ba831522b0548bf48ea262233124696244246634b2af138abbd5eab23e478b32e4297152e9153ca448ea7e0ca56a025d969d2a53f83fae48f880a3b053fa94297153c83fced1d82a4636414a521b2725e86cc482c76062628a86559c7446859c050a9b09f262ef8aa0a25b1312d2fc9d8a9125a8a88342ae4809061de838d841a465aa55189321c90a26979d44f9e441883b69158ea0423cca2b50115b31296749df1d2da6486aaa44d0762877877518f34b13f2d9572f15a49c4e2a454f90772d9070782a44296779ad0e1cd1e1dc8f2d880a3d560ad8aa3a96d2d13414e941a955ef1))
(br 76
(br 95
(k 8 13 0x3a63a56a021fe3645cef1671f8190169a1c18b15518f16988545d1f818d389856bf442c3410c6756a1b152025a5417cc943ca82c593a44919fa7c88910ab310a35967018d8f926e215124948f99df2832ce060fb25112fd1f220a854483ba448559c05a6d71253e9010ef2f0cf370ceef27e9f1d298a029295daaa521a47d3ba7e7f358851ac629ae80897a4e434889790cf287092c9d3a494c548901429dd66204629c449515aa9f419cfa7f23a4959210242cfe024f89f47442c05de6b0c5428d23e83ea4f253150d489dd46eb)
(k 9 14 0xad3143fa365792f7584495afd6391d2bceb2628ec6dde871ae394fd0fe9fa5f01938e527c97c0433bbdd66b0fe27ee575ba43e86bbae1a3ac6bc0dd22431d1d6911d681b5d8a1aeeb09175b149f9d681ba47589b9f91d13639b5e37014687f112338fed727e41e3a4054aa323a1d2a53e5af0341c144bd664758a44dde2268292f51a6c4163681b5e0214b98cd441cfe41d3e0fb03979df2514b599212972f3e92162b94599121fd5a12298cbd8b15089cdc35c8e6a4864b010b3489213e93f1294dd23b0a432f629214fe030575b243ad664c536418af2cc4896b51a6ce22265193197994a520e9f8eb2965f0523cb3808a52bc529d6b310127d5e9b14a8374857c742ce06638511239f97d5e0f289c35d631ceb2bccb451374390689a02748871e4e98ea940da871e6aa49c0d6eb97cdd13b092f4dc97c4e631556bc41af2f44dfa454fa20a5996941482a6290d2daef93ac27d5e3249f75a245987f415d61ca7913e0f2736bd2c4fa143951ec77c9f64a35c3fbac4c5ae16c731ae5e1ac23d8e7389bf49ba3e294eb15f214be6222e7f23e26f1568929ca4fd270ca9ab5eab2127e31c857e8af23e6b1308ecfe0e46c488fb396bc1602d3))
(br 139
(k 9 15 0x40c35e0620646a7dd70518e8189f75b245c8b9818b96389f3bdd6f105194a48b148f8289d2b4a364852ab5e25b20631d1b09f6bc0c35c91b08c5494e9a0aa2eb18a6b9722a2e975a360a35c2b4a8c14fe415262c2c551bad923a45289d08564a72a375b144884894ac7438e921c8aa3a749fdd6ad11b3f89c9fdd624d8e0c31b15a48bac968f2c73992d21496a3a9d25a8e9e546b978cdc3a5e214b058d9193c498982728a9295ae78ba422572548a0ba52552c160620a7d1e277a44245e2a51013a60a1fc9f47de2b951a0c44e022b4b9788f9294809de4b47978ae54647c4965e4960a910e53c478c065e829d2a508727872a8cbe4fc74b94feb98183bae46ba7e89242898892460a1ca8ea348974874bc4225927292305a784495a62be46b9d22457262c146295af19797c2b66249505599058690523a56bc5d27f18a4546295af197862bc626ef75aac80856a1a917888e8d782c042b5225cbc6361fc9d1018ea442747f498e941ae43c8f94e87ca2aa94189d59b5e061e259a2a2fa2693a44809e23bcf63c62ab951afc4f81fdae9d29486a4a4060a9159824af94eb5c82a4a915f841602d72947ca0a86bad120a548bc55a1ca13ad72460aeb2423967f0114a1fd3a203615343fab51a41522f15c88aa1a0b348c94b982bac52891295666b85fc96620c14eb5c5fa461af90eb2461a1fc8517e89a44a5568536631d5cbc4215255f8b9272d78291d4162701228a327ca920a91096cc5f289089a95e2ad1ae728295aeeb8293924ca523e9178ae417f253950548935415722fc82a7daf01309194948aa1a434a089fb090b2582bac52842b5d3e13ed744e1a13f25214a598be428cfe1471d395059f8d74fc04fad3)
(br 62
(k 9 13 0x9b2966262bbc7790652be49789fb4e2652c0446ceb40dde44e0274c7457a0277860a7f4b1aee9818c5404e92227490360c651a64875cbd212e519405a6e5098b4cbf759f226220e2719262bf77c546ba266289ba96246c2eb5c91b34ceb1a73f26cc780857cfc5c9af0313f396524fe3aeb74c14549361cb013be3609b8abe472c055e26cc5758868aaa154b8aa8c8dbe43d9464f84f946ef86bad7e237011013be370d24ee53ad9224ca0a63152430d1452151586be42163a72c05a61aec52727289f9089fce52162894a72d786bac08d2fd3f2975ba48d8308e6af28ca926c519d69fa16422426bb4e730182d3c83a060c12468aaf11557c4dde48490bac759376bc0c3e63635d5e81a0e0a1ca3ca26f91f277c6c4bc89be4ef4db1c35d3e4dc0c30489bbd3648c25e779cc6b3cd2d3eeb6491b1524f96649c0c3d83da44854fbac779f20cea5a443ca15d6a35f91f4bc28cfe087359274b57a5e4860aeb20e31e4282c043054a35d3e24ca327c1e62230982a52c8d7414a7c4c8193f2f42897abc97c9d13072cbd2193a268f63be5a725)
(k 9 13 0x41a94b90bf315220f296b154a41d734b13e778a54741e54a4eb5e0a23ed76482766297ae44ea3ed75fc0c5c992c7083c14bf0777ec4d222b488be54a53c81afc48a072f5c854a3c5f871202b93f898994e5077a3c051e9d1ca1dce52e5fa2fd1f81a45aed319269a0e0b3649a67fa785493a44aacc90916489d55889245a6b309d24593039788acbc56c4c3150f4b0c548b25de14640d0e2028ecdcfe9d2721fd3781862ce4b1c5503b087fa5a457eeb1464f84fd054a40c28d035ca7c6babd06112f9404a30899784899cc18f8871e4a377c0ca792d394b31ca44c0e5e304569e4e577bac0eed7758c5256897c921243278083149b75c4c72d2ddeaf5589315a44a7c4fb5c6092144d054288151a6c3e63e6b96644d12414a3629ca9164856bac9895aaf15ad715e40e5eb91015ca8c2b512a50fe578af47d461aef989859be42974159bf5039785ccbd1f35e0a910ad578ad528ad2cdd61c4ad6ba7da60854fbac69869a153ed7236819a64f90127d46b91d61f3273ae5a40cf93be36525013f4989666b8e2f969a457e61))))))
(br 99
(br 125
(k 9 15 0x87a644abf410e9d10521d0aa510ead5c8839fb1f66821e96a56ba2c3260a3259a202cd7e9822b47e9ca5699490a0a66b263e48493a5425a929ecaecc622495317eb361e9b098b25364154a175723259a26a4c5929b12aa512acd1017eae4ae1929b2941d488a44e52fae415a64cc536314ad2554a14a956682e94a40cb572571117c8b92b4569954a878fa8c5699a2b5ae334d721f1119a938a96bbf47e9e28a90f3f487c55ae93ab50e088ced273dae49f93f49cf6cd51afc20e92b264211292a1c64c8417e3ca1e4a9193813a96994d343d2c48c154a22283c84809fa2623e98e4abf2621b449df28aafc649523c93321929153052aad0ca2da0aa50ba26b278689892d7cc951125a88b04e6b16b9014142749186865929253f487c45359892ab161a3c5287319d2a19a9b22c3e912454a54a9cd3212a8b07cd5e4273568458e6950953993721608a53048894b312623089ad15318a99b3f15a20603275187e9823ba5493880c4696194d649d0f39a3d863f4a5ab472a227ec7c29521478a55186b28dfb2704795a23e2331369253f4a5c451252c3d0eaf07e87388d1d0796907909070ad445f283cb521b683262a90c941a4952e67e12af152bf45c8f65292d7c84aa8e2b1101e65b4b8891564c1e764843e515a597e90c94929253093f45523388c5254518f6b978bf42963e9bc442562248c6b9731110a78a94f307a284d5fa50c8f88a34889fa3f46bab68647911839e409a80a955a3c572a306bc965a7eac49a9923264a83c848a8449edfa1ec78a2d5a519476bafe629f)
(br 97
(k 6 9 0x7d22418252c3d2a2c44fc3d72fd1455252a1632321e4f9c5728d1524350a43c9f3890d4053209f8394b1915e58c343f54b01479071074d87952a1572f1)
(br 139
(k 8 11 0x27c8f315ae27c4fc344bd4a4fa24528d74fb15a644c5895224d324b48b56b5d7e14713112a511e4fb5c22a9f6b89f52ab592f914a518d73344a91247a95263348db5d3e1075ca4ca311b6ba7da627c6b9528f07b6ba6443972ad24e5c99aa35fc042449f3261a44ca5809133348aae42553e47a94628bf23cc59890d315f223cc517227d8ad352ce54623c4e49f628809925b34d2aa513ecd1394593e4e43ca7d26b983844e1a8ed1cc91378ea5a3c9a64dc98c565e25e8b1fc8789a955af1)
(br 146
(k 9 14 0x19aef0a5304b18e8a0a95ae2bcb90eea50ad52d2c5cac6624c54166bf46697235cb93154a1033eb5df30511d12f43e4251cc451a3a2072f93a944152f52907475314fb5c4d8855288e88998a153e51b36022b447a441ee5e89851a769f5692744d1ea50c260883c84a3988a39391f4be269b15a49852cbd3652d1e1c43cab4909f53ed77c866a4c4aa2666a6ddec90e54748f8934788998abc22c8f27d5ad72a228e6222c8724d62b91122b489a24899464d65f312889f13ea324c27d5a628ad255af413093144c97b5c8f1ae9560a95fa242af4742555e90c9c5488f2655e4dc8f2553ed780897a7c55532af14a4f95ec5072cbd5e4bd47898e5244a50af0f6912e926528a5649f64e8f1054f852cbc8b065888ba52a651e2269790e52a3c2951e49c734c839a648f49abc90a6e4865e9f3eb5df2d323a93887146cd08b27d5a51ae45191e1c46526a939b532af9889f13e8f26523236979edae21ca0c54a088b1ae9913a4ca1a44a1c1c5ae9f9a86519a6b9c4b915e8949cc4568b18e99a44c24c9f9acc57224c8a99a8b57c8dfa1521ed3256a1c45532af28dde2b4569f41ec51a4e4e9107d4c863478d6244ad4594614638a450149abc1534722c58893579f51e23c939f451e728b1239ca4e7b24e934c87923c990f69122a8b56b5df2bf)
(br 76
(k 9 14 0x192254ef5fb344144ab4c88afdfa26abf80b5c69a428a90d41462b4c3e5aebf7e89cc35e3130bf7e852cdde22469fbc61a43cd3414bf62851b244151ed326e9fafe031d0ad7e8fd0c57e9e61e10f27d8afd047996ab016990d3e423a65aac041ae2fd555a44845926d73281951649b5d8afd5f85f9470164871194bf23c5197e7d28a2bd4a1948d439455fab5e33102fe3aef17ef90b122711aabf45553b44e2a2963af1569153e46997e1623cc3c44d4ad30ca11665579356bafd5afd22a25e5790ea556bc6623e408f52b4c919aebf98bf46bc158a1a678a0a8f20a7d17e64c9c9ca429a97e64a0ad71e214b889957e3c4579aebf9acc4329927886bbf57e82c76035d22a44ccd2fd1235d2a1158ebbc5fbe435c3ccc61e262af44c4ab5da62bc19662d75fbf48aa3a49d13b092f25ea526e872fc83a5f1398bc55a35d1321e2944ab5d13698498f6d75fbf48797eef6296d091afdfb130ca4a97e3f52f48c47992a59a9cb270d75f8655288728c2bcd732afe6b310ad194d343946828579ae655fc760341)
(k 9 14 0x232ef4044f90526280bc48e9cac9101499015494ad347c1c0af49afdde315f24e452a2a27e0eb94c5e241c5296c8ea4ed380a8c2fcc97c821e46c5172a514b1d14a91c55e22951d39602ad1f2c11112b5ae9882fd5b15898d32fc952620f331879132263c92ad7698454c2d75fab413ed76986b9857ec57e84797f1326289a3a7e984730fd5fb360214a3ec0489a54518a30f2fd988a389b141d4792734351ae483a6e455722fc790fd3ca1e624bc9fa470724652bf483a5f1589915226a58eab5e215ad717e62c4c52cc45291d43c898a56bb4c8e95e445aebf568a54758a0d7294f30f0793148952b4c35d3e35d5abf98bf42954645441d466511ea58c8cd123134a8911461e54b3109151c4d8a0bf30c5464891146611fa979e54b3117e48c4bcf2a5968a548e2b1305190f435284dd464e626a598c755af109b8a32b65a91c1c5691ed32fe260bf7ecfd078e866b242bdfabf9883f57e9f6bc06ba8b))))))
(br 107
(br 87
(br 125
(k 7 14 0x52c1ce1e1ac569fa4858273ab9154850fa18cd33887a4e5b242829cd1e2aefd13598c3e5f2b0471fa5f43c569834b97890a2b4b83a2c87a2a939212630f456222871549d0513133b3445cbdfaab22a4869611560d2e6e135a1c5453e2abf18211e6d92d2c4ac33cc5facd8780db2147c94fd938989cccd1320f990a64ad10252b05174b133279795c4855a7e87303cc855b4b9781c62a90d2e0e9f)
(k 9 15 0x2970d0fa255a24c92f54d26d328e52c834f9210b68b297254992f46d212fcb51e48da730d05f9c6721c4c3254cc14272e5459a252c2ea0d6a204d1071132813463687acc94a730711d4a525a589f24c38a2c38962b59c87d26494a37610ba408328fb29475254991b9ad04c2eb82ba49099a4689f2360a1272512a49b45a607220c6b91d2d6a1ca829f48792f4d60a8b24a829319a94ab574849b4c1d33598a0e52ad42ae5e90a0ad116a5f93914b4b14a54c3d568b478909a26322c8d0c629252e6a8f52ad5822470511629693cd4815986b528989d73512b234f90f26c3a52f93a1f3531ad49a89a98e264a891ce53582b4c59887a4eb3499471d687a4f3531afd33011a60e29cc14d383982126bf56851c9338c151620c8f1261272747afc1f5261228894a6324d1ed32ae4a4449691ed315d0e34b83c15a21211272792afc9085fce41cc7da08f3274844a8fab113e3bd2e4ad312f4964249491926bf9cc1532f9071978a0cbd1e574899d341ab855a3c456ae4d53e55935499c60a2628acd44be825d25e9346d7e2fc24dd27317e4c65f151355f9d2a98783366a334f30f16651c4ac453531866a4f3549afc4aa262cc32a257e4960a225012029539b4d3219a790e6669498a8f94d50705074ce497c9d1212b117c94312a6728282a3e2aab135558814d5113193e4552626a950ee998987c9cc11f2ba4a6b1582b4da2fd))
(br 117
(k 9 16 0x20a4153260a224953120a92d05d30f09e444e94061e8d132254ce115494ae95202cd09980c14fec923e9790520ae947d2f3184960b0f1d249e032f9a880c1592434e910174c3c415d24d6032f3bad4429322967f7481d32552a1c748592154b92a4e1e21e49a1492887c952ac112615d16254fead10f8085f43e0a9964864c3c97874a661e775a87712a2b9fc6092f8394a43d328769acc185222472f43d0a2e48a99a9525e87a151612f87a2da245cd122d5a1355aa4a0851dd6a45d260b2f47c908223534299ce527488a2e4a21452ad442a2e0b0f74aac215a2405322970714194a46e910a4c89338a472510a4c93548dd28d14f80846e8e1c6ae99929414948dc5dd22749ca4292a1442a2c93202a583a0e0a11145cc446d17011233d84aa9682a0c8dc8d0b2512392841a472582935246a5c950580a644bc9588a2a92ab59252466a5e82c04389013d87293c9ca6285162829c5070712a2c54b237238691b48c954be029913582a964949494755e4b05419252c439a629cc0646e95a88512f448e28b344ad16a4d40c238d156b2382ba5564052534497892a03058da1452d2f0979cc853e94b38c164a48490a0b1b80a64ad69a7c2a50e1555ac053e12a4fc948eabe4f8ab27d0a8b8889f088a1c7b4893f25135a1a1a8884de07254b5157ca2d5a20a9f1551e50a0eea9a1d3b2507b20d3eb524a828a92ad0288897a7ca7a6e97aa66a8b7487f19c589ec82a0292b4c82a025ad5216a7b5add234c1e61ab1889011de36830853187911133a150eb307fa18ce19e5e3d9014150d20286a0b4712f80a0b350ca3c95256c450e8b1010969ac9492c4417e868d90597a2ede46d2f1ba7d32bf)
(br 105
(k 9 14 0xad4943044ac1cfe0be7b14a8797be48293243d2b0113a4a94a4bc47d2f5295c87459a243c26335444cf2f4cbf44451e2148b34453ca7a2e4a445a28f7c92f43c5282fa5513568a56292f98a035d04ecc66a13130cbd2643c4887b3097c8f52c941dcaea727b19e3e22c45a4c870954592267979054bc4c68f4b47b45faab11592842ab498aa515888a91668b96a47c6c4591f1124a475255a9054452559a660251c51d230ba91acc3d90e49d26b192a642656218aa3a4e8f54c45f212a4c498a033544532b313251d1147897a8f314549aa227b45853cdb311171549ab5fabf1118c9152c64a2428ac9497a428ac45f639496a425a4e5a78fb39521a3890ad65d48d332524a9b8d14c50d11e514e24b5453ec965f117c85fc0c9aa6321090cc44c65a90be68e8f4442254f4c51e49490b9464a47054c88ea4abf1239cc150b1b808851c491097a166212af948895529843c83ca242e87949a227197848b160a2b4928f94c6ba712257e8b1125282b489b7cbe628abec3e42b4f29797f31a39019a86290abf88a649692547449cc4f24552a2629d0ba49a4449a145be6288926799791524af982b45fa9f)
(br 129
(k 9 13 0x47d05058c4493338673dc3c4151e4d51187a341ec992b4fec913209980a95d243cf652c92c3c24a9ac05d2a51d23a6034747ad43f4be34452ba4fe22343071254ce930a52664a4466e988a0a9511a1a1e1e43c4597c334958895a7f6482e85752ba56ab31d2495111115291798ba50614b2516652ba474a347e8a574a4a8382866c449908b92ab5920cd8dc044193726a3da0e62274e51e5661073124a9ac054ae95aa7c8d89d26e99338e94f87cc944c96b014787ca3c4fbf410a5acc53e4c53ae91117ca6506135079a7c45328727d662b47ca74265175693a7f4984de62a90f98f915262f99bab41257e85f74d0d6645d371667c8fd1f3252e48e43d172fd0d5a931521b55a222ad8a9117c87ea54929014c6d65a66a991252551ba78952666f1159a1c499924de229a8fd45c36d3c4948dcd5d27ecde621731129e98cde2a1315691f2526e8fbf4a1a6f117ca7d16bf)
(br 135
(k 9 12 0x1414e44d8b53455723015a2c9ba08b52ada2a5172529254a6da2c452927413463ab324a608bf13654c843264228298d0d7ead3062a1528723c47982338e621d169b0cd8aa621528acd44a9128545aac2155a54898aacce1333145afe22fb09527305528832d445a95322544aa958212f9acc47491e9d1254d50622516a95f883224326621d2671de464b44acd582b5047933353b8cd416a623c74a0a8545a95360ce45cc425442c1516a51a27287da1491334ce4d497a15171104299c9194a9d9296a2242164aa54c516e95588522c4bd254c516e91364a923263354c8e926252a64ee254a53fad414b254298241532c910a749352628b4cafd670119a3a433b344c8f6a54191a2a43c88b1fc8f4aa95862649512b11186504aecc516a50ee338fe93598318ee9a88f95a94c313ad11662cd029a895262cd7d8b3618a0c553944498cd5a2671114d51249497c04e9529494d62a4e4a590a93444a5a724450aa5b68a1a1d053a63a1748f0891e4b1944a5aba652ecbc52ba6628b55845aa45992b2d9150c28ad2c8092f98a15169318615a59d54c54c9312e4c5458b31668ba9c442834956a4a5ca022b49910630e36a90b9619329d0e244972214615685f225528b98cd57efd)
(k 8 14 0x13c5f7dcbc324b518227bee5e9b2cc26ac35a864983214bc9798224af958b0df68f06094a24721334e94d8e959c056a25445d2ab31662952a2cd9b01648fd1fa7ca3d175f9fc1863953e838c890b950d5a891a6447a9448d6a102689fd4a9b0ce204a53facc20cb39a842b454a53c2369e689ce469f24613e8559afe0a264c122c524775aa6c64acc5a8b54d8c9599fc45986295068f1232960a14b4c90a414e52149939c8d1a07f83a625d29453e628e91d1534f3fc8d6a2152541442a5452a628b24a21442c8e3a216627364a7c3f9164e92518645a25524c53e24e9510a45a6566bf808a526c278feb308b5293546822e0f41345069f08b9884a98566a394726253d671186897a6f3109ba2e634113e59c948a89925566c39aafdfb1b))))))
(br 95
(br 147
(br 81
(k 7 10 0xeb3e4789f3171258a9f2fb22e2e4917d8774c8f13e8b545c4cbf492bee2a0e23eabc8aa4a917ca4c203554c866c056a19c773a448bf5f60c511e9ef10c548a025549ad04ce5543366a64d04ee9910166ad4809fa74972434fd48beee27b)
(k 9 14 0x990fa83166cd1fa265d2af28e1e280a66221fdfa20c2bc83a3a65d2c315a3ec8698ac37eaac4d5321f24066a99928c30c68183cbe4f14056699888a488948e83672cdfa2ce31a062bd66992467da75d287016b3580a65d6202991d2245014cb0d5e494b52642cdfa2cce926602c33f857838b0cfe11ac333bf4ad558eb2cc30d032cccefd13ae90af24566ad22243d012b66a318910af9aa46ad2aa92857cc4eb9ac04d60eb3c99cd3125406229aabd66994388ba447927498a1a92c0c30dfa74932244b9569fc4c89156b4c4c95a40474d2d66af49cbc21a7492d014c9663a44b2ccfe19c78a1433ba43acee33a6506494918834049ac94ee1133581a643f901265a7170ce3a4851f280a64b6c30674a9294cacd0e2b46d15ab30af56be42bd324752542c042bd3261bf42b66a91912334af59ba5271b0245e2d31fd5a7485ca4c3e4a0bf64a91308f12c449433bc522ad21a62a4a78aa4fa3a49a926fd06748b4df65a859892b4cee1fa86a4a80cbcce910f13a56acd0eeeb0ce759a60aaa91fe6a273013a4869d2eb46cd39180aaad3f9014352575d451b26292a02d388a1d327b1321f3133e8f90d392bec88a4a3262a62a65224554f21a18e4a16c9298e2249526f904b599011d24aa0341282809f325319413e4f140526991260ad4050eb39abec86935808f9929254d5d24943ac0526b5578b128eb52ac88a7474931809f224d66445567f115929d226b3112b15222b37e8c5095b14e274acde24d49aa568912646ce94968e888bdd1d5b22231d2e6ab380892d1c92a2a6292b117cabd868f))
(br 139
(k 8 12 0xc3097a4de223af14552240450e3a8abc572ad26a23a4fcd59a23af161ba4489155c88ea9b013a59aa3080b0ccd4c8f11e28b1e31d56845bc445a0ab924acd74c3c80a4a3c49a9e28aa2c78a2aa30da829510db3f9aba57212580a8c80a6ae966c0c51a4a146f1146f989901126f11e28aa8d72d322a28cad2630d7880dd26858082ce0285455032628a966f1438ad2c698a8d0122a24d154d662f124a82827de3319aba57216c98887808854d5d28b057598f6a3668a3a64215359883fa0e1af1166166f147c048e91d9a8a93fba5871b)
(br 155
(br 67
(k 8 12 0x4048a943445e2ad1fa2ce4a3f62a222ad1fa74a243c516b38e91124b013c4e91664c94f5056b4d516fd98c3c3c532262629668b0899898a18b1d59a65fad31fa1d26d92912214ad8a8e9116748e94ccd44ca2a59c459b0305698b15a7878ab5013a63a0fd5895a9348c458ad4c987359887d15e9930d1249449a22c37c888a2c56d047ca6b25222988f9a2a6a514ef1e3358ea644ca02748677cb0d671b24a22b311f282b1501087cd60a24448d1df210ab380c95321f28a94778898c551a456828b2a69aa2a99101a9c955a2528e94591c1442a07251015151b4ccd5d2eb)
(k 9 13 0x30c24d9b0329e618e9264b9818c38d9fc48972d3077c955a7488ada48d10a4d532a911aad8d8e924aad236993fbac1f55a256c318d322968dba48787d4892f46e02992024c8f13eab526af1155c91b6695e27ec51d2cd0b380abd323e4b33356a12a7f206831924d44158a80b24d624b0341a6474a02405253a506b575a8c43cd34c9465c8fd0b70f27ea36682d45d98ba455a8c4d61e4d602a289118c8d92e3a995789922a7ca8c34cb1989314cbf62608ea65d2af1311234c93f1d749f31b61854b0c6488eb149acc63610f9ac1448be64a23ab34c498cbd1b80a64809f2494c5244c924a8ec053223b015a864ce49ca3a809932555a8c2644b16446f02a2a0e0a4960227444a4699272a38eba5d677115518fd5591b1a6526374f4f9031322cca32ac42a7e4a166a314659a7e373b1663c422d3efd988519fb5513e55cc60224688a6a9f206ab74d3d9a1d2519f47c9d2b513f2cd461dcc6995783e8adad7394065e2ba6424566264c61848d419561f480a2aab45ab44558a809015a8952464a40482a3a8ab1462c9556a310a78a06a28ae4953a26481519054744ec9556e97585987d3153f1b3ac26262c6df2494c57590f46e029913e2244d4da449669926a9f8d84066a9975ba58667))
(br 163
(br 51
(k 8 12 0x10afd3bc569464590d405314cbc43f50a4c5e28d9a6871463bc988a392be459946f13e87c98c405059c84b1dca2a1de2b328d321f280a64a33a459bc56aaf0f1579018d898bc44c66b0110110ac598bf61ec31d27e8a31e251ba49894657bf67e434fd1e2e9406364c52510b0120298bf45052192ba61ecd21a2d60220a20ab380cbd3233496a1a315314065ef12027784abc63f395190d1353090b0114647d1d435165150d4cbc55a4b51f1df3112d9ac0428a99788f14a9df0d8885750a6690d415454d5e29913ec320a80ad5d228c48e8a28cfa4452d489842455a203414153251ce4749320e5462aaa377b344461e486aa4e52182a164aeb)
(k 9 15 0x334c31f28d8b916a7db367ea315a3c49fc4d2224ca928d72d3054c955a1e53213d3f24ad342854ba421a64ad10d40525428852656a5692554c6d06214b51d24353588901436363be4aa92acf616a4f4fd46eb15a4c84492a99408a312a993c887a962ce0a78a64c338878ab4fa43cfd0da619315ac045abc492905255254c9015a986f947abc6982c4f6f14594628ce90e987ac7255c88b0fd9fa8d9a3f4a334e262027cc6d86574e9166319163e4f15aa3c5a956a320249522318a2a628f46c9699236749323e4f147b0d5e24aa91059292588a1462a02404c51224f9f682435015a9013e4af0fa48c7ca0aaa96bbe4aa318a4466225f354749acc60213a3c95f1146e1a18c9f13e77dbc80922af0632ce024d48582c3e4a991864056a43c9f20c4d65f014c91b1e4af2764ae9759dc7899a8e8f1404da599f22027796c86a4a8092a4290d315014c84d545a0aa4f156a2dd62e4eb698cd4745ca3a66a2413b357e89977cc4d30f13f572444f18e9013c47890a10ab99abf6628b20a8888b2369980882a65d213242acc42c1442ba43cc464aeb878e92b47791643c6123a98bc5669913221a56bacf94589959c6c7884049578acd323e4f161a3d5e87))
(k 8 14 0xb91d248dfa2032f8db0c4d532889d28f85cbc48acc4e925a264b530e6b0197bac449f2273251354cbc5d64e4810fd4164a262ad4ccd60615a8b2cc339723f52259b4c2453274911568994d6024064aeb2024464a49501668aac9498a23155cc0e5e15b2526492bac45532af7784ca4b5311d23e4b4b2234f1327d8cd3ae4a46459c94fb23e964445ca4a80bf69f3508b078ae5167b1e28fa7845c44fd12559a3e973107ed25031f73598874a232575cbe1e202788da8b11680b347e9e22ce02c32025cc0cd308a9c6624b45553296cd602eb13245986818e928aaa89ad552b1175c7c3ad5a2223fc748ec0c4564646e6a435352631588bad32ef2024d5fa2221167b7ecd572465013a59a46d113f4e98e880a64ad3a42e66afd11581a02265df119893110197a6491a6aad3a4809154d477d56631175c3ece87)))))
(br 87
(br 131
(br 79
(k 8 14 0xa3a3e89344b9071345fa749633712575941345d34b48c6895a5c874d044b55a8b28e49b4498a2299a583eaab154b49487d8ad3c8cd15319b88b4c44a95b4591bc44994a4b452bc4528b315b1856a94b8a4c96a2b11a5bec7291947d29828e90a2a2b11b1888c951539696fb086c84e9a29218abc4588d1a59253468e47486d1647053887d4944ab443ea4a7d9a23ed2b111a2a551854c7c51531909214c51196d2c3093614a1e47da2ba63e2ba7d344fb262a2c34689f63ea6315a5bc55a832962553230e321174b2373715a83788e91461c60a46dd33720c2b43c9c4fb4b49862a2a296c54368af188810e3cd2cf14598671116ad19a19a78d152a99918a322b630b597ce2456234b7da341f43c87d3494a83688308b234a0cfb4a891a55320feb326c7da542ea0dd220c45a6ea59391d674a034b3c50747131a5c8ce2b5)
(br 67
(k 9 15 0xc12c51150696ef30c3be9666a2ad1111618ad1fac31323f4e5404cd3895a8b91a3475a9613ca9955a4c552212d18b3738a2c3893323468a99f4c325a8aa96d141c146898611a714586712a5994a659c8515666291a7118ac32642ccf2d1488a523c713f44b523a48eb2ce430580859d3c97a8a5c8b69ba462bb134351522a86d16968b21a3bd134dc86a634b8aa649194a12a52cb4ca2ccf2d1568ef22a2b68a4a94b4f30c244d28c88f3a52a23c2ec654ad141bc454cce518528a5a56228f28c990832554a4b6236348847d4b7894b8aa2c4b69621b4b32acd5a1198acec1c69620d5230a43451672772bec4dd4f51d461f4d13ed061844aa64308eb9c93951de2d1318a31467d3ec47946d120272a64ee242495ca789f4991fa78b44fb13220b47929213c51568baea614aa31f472bec475014092d49cf148832a8d4ad11223463a7289580a6566d3)
(br 97
(k 7 10 0x414f14dcfb0b53c5d62d4a3a3a7933acc414e22d4f13a9230cd46d86022342470538bc5228b097a0a913383ca44a3901919f6953881e2d148a032f16a78d1d327716a82947789f68f1193c4cd2628eba4b211f551d31d5887111a31a7e591554752625622b11f8f12729ba77051dc48e728bbb8cd232e919a74c7c5a92d78ac68e83)
(k 9 15 0x1834b40472ba474a2ca5a0274b44334c11cae9458ad0f26692a394956095a8b15a4aa66468d13228e7126522095809ca3154748a2c4aa651a3a41f51e2ed0455d4b47c94d141c14478a54555a28a98a3c4fd4b89a6254d3fa2ab428b472469631539389d223c9580897cc4a5d144be2aeb56d751624474a1a8aab44860b014c8912647f2968f0194792e696ad989d68b10291a8e5289d2ca0da2f112a101828a54ace45d4784bce256a4491a54226f9a3a3e4a21aaaa0c494c5414e256a44455d693a544be4e8f688a2a54809476892a7724a6895a2b52a52e028f4cb4c24289cb45765a4fe4305496023a483414fb34dca34cfb1e25ac4ce92c84f3c474bec60ad53624492b9493c7562107390eb53e0b0112169b9446856b45e22a6c15a8f12d4fb74964468997889982835b0521414e95a9537da6c9ca3a3a47dae5cab115a4952d808991d280ad4fb2a8b5226f12aa834048c9d2e51d2ad3e8e51f6ad3a57249456c56634b1f8f127278ac47c9e22d492a62fb24698bc5161e5674b232494a5c056a1a263698a2a62ad395f64c450d3156c55e3210e55a841c35e27dba6ee22c90a96395d2458e968c64489161234b3c8479f4d141c144b51d49672908614e60a1f56249498b44989d663a5b4c226749649b1ca74847a633f80d2cb652cb13a480a1a74b05063a47491d90d742028f25502448e941ce4ceb50d18c90d1a32d2e24ac85d689a6222c992d68af1a38a2b4c5a8ad788b62d4f1759150b9488b9728f156d1531a5a2c3c84ace4e506ba5c056ab301c5230515a1c4ad6890d45532f12d696244e52b4990b998b44b56987ea1aad0b990a32e57dcfe5e93))))
(br 147
(br 125
(k 8 13 0x8aa1a455012030dabd2c2b68a5a94955e2a405cb2126a5290f395012b4c121a7ca02a30e514b013b95543ce5405668fa594115a5186094765504f22832b2cd1e932627290159cd643250674054658bf47ea1a12a6721a575688f72828cae812945961a56e5a9329624eb7358087324c1e55a24dca295358095c869ca4d4f2394ca875990d1fb0f08192b944c923408a324a99528abab6fd28c1c8e552a666b013bcbc5552972859983419290126260cac9296a3cacd2629a97bf529257255293f1464790612ab34c4cf2b1faad14544849ad56652b942563ba3d2f988899f966194b552c066ae9)
(k 9 15 0x8f08f11f4192ba44d5234c8c161a34113318894a22495295a2345461352951ec312252b4582ab0b34864a2548f28da24d488b952525492a42b34cb4c4a859a6321929251024aacd4646c90c949286314a770eeb39acbd324852f21a4be5a8e8932964b4b24aab92314b4792a6312ab397cd58224ca5031cbe622648952cd5d2b50ad98a1a6186717223c9568ac46189acc468d24f32f0b33c94768ba61e1314350197a268f09acc523588a38984c4cf3f0b14d5233aa1e809de5ed155bf45693228c60831495a0c451ec3282978c1a58c19191531495889254b54ad1558a529e44d0188897d047928a97c44a524e4a29493519f480a5e435151063c8ee244a543c9546d11311f472a968f101a5ace4a99699010e597962396960b669cbc1d4f34b2c68e4054b251ca12652c96029921a4e5a24360224c68a964aa325a26ea5a4c95928a5d1d23868a3a3c44d267d294956890d0339f65f2d0fa52c9602c15abe489a628085ca6280a1d4618b2d51489c555a74852ab48f1535296687a792f25eb0a62ad10f2b54a4dd66e923a4bc59ba66b011f21f4ad2562a23d4a3a5661d2b343d3d32202991f252966a30999a94ae95a90d4849aa8c264ee14a9966c6c4c62a10249a465f3e61a28c80a666b2f0f9283151f28aa8e2651c98c8cada0298cd65efd093314b50674ccd56626e41c754ae9688b312f629667111b1013bcbda2991214be623e4b386a021f252bf51189a3caaa6a3c867405322021a5068f52ba586f1))
(br 119
(k 8 15 0x9bbacc551aac52e2219c47982454a322ac18ca1d0621a728878ab044794643e9f11468223374f93722b4f43a8c2966e3ad0e28a87a589ca1e26ad789f42c4cd088a36a510f155188744d83194191110e89b044c5013e498a3a89d7480875a628327e234b26e47531a3ce65a21c98a3b378aa8d5626a14a9f9b8951d6c54d672a308775a2644e3a1473721d138aab5e2d10cd8d8cd125a5a2a79879112950d12a8091b68cd49ba9689c55e2992261f272d2e8e4c50d4045899a4ac95320eb9a94aab19c8ea324b44b5060d2432ae96eb92d1c4c53e8e91d80947204939c8f9294b310649bae4b375186715d82b5)
(br 135
(k 9 14 0x456228091578c847eac44c9fb053a44944ab44ce1f7254c9291265994b2574b34829257481f64b0524ae93bbac26c66a244152575a55322555a60840a6c97a428ea4a1e52198a4c11a5acc53e73748fd4041e662f14785a9a224aeb4c4bae924a4043cc95d68e87ea6b2f98a6474a4a3c50198a3cee495350a997bf43f6628eba44949cba5d7051193a63a2b4e9759213a662f1044b4468cc5fa495d2cd33d1c8e8b19889a96331335f6474cd68898b342c6622559ad133888bec80a4a7d2cc598b1334b319af168c748088e9dc4d9f43bace0aeb2366889b166224bb35978fd3c59a3f563314c8eb088c75e2792ba1e66a75cbd5a13598cbc75a54b1609252931b24a6702669658ca60a92bac314a57ecc4265028884593f43528575252651d1124ccf1d74cdc4c9d21562b5069f0712b62a529828b2220f2cd7e8e9829154d49a995e2b3a784e51582939748d166bf42e47493256cdd6652bc63a12f0ada5cde6b113a492854d1c47d2c23d1b2f9ac048aa6af109351c47932a50fb52cbe9228e5ae6f2f172cd9abf6620ee7d0f2b3304455e2ad15d309522950578ba5d687)
(k 9 16 0x414fb09520d4a5984aa649ab45d6f1112264a3528fd1f6b30fb59c4461a4a3c533231d2445fa122a323c9978a968a0997ec8c4e5fa72be62628c68a1a9a93574932f17587daccc10b37dc44495fa3f60b230ab9c92d4d4b14bc9aba5e2eb1113a5f6788fb12ad17eb34ce1259ca5aab033d151391bf43394a7cc1448d11222b32968afb0fa68932569397c8d1758c54d5452b45699566f143d5c020d12e59fba60a0a52b6632d4146288d56b95f211d82939475575d11a19c7369a644c6aa2a260d15cafb222898d3988ab34e3ad17e888a8c990d1968d17ece44d66248c88acca5a2a7c345322e4d1518eb295d31d222252a596851a963aad78cdc2ac7719e7e4142564a25457519320fa4a95d82b57c8316ba6698611319e4696ce4cd68aac3995266932474cd68c1422495399391cda2d37e8294eb41ba497887a2ab43e45c92aeb2953ea302ac8362a94b33e42390631556eb518ab4789792fa292a1d72f3c95c3acca8756a2c25e4aab516478eb438a315b23262f9146eb2ccf20eea323da60eeeb3f44aba452a3d56d10950e24a95cab0834f95739519d2b521a7486920a9acbda2294478ce43d155a28b234aa65e347)))))
(br 119
(k 9 14 0xc146c7599b25092932878e892a1dd7110ad8b932478569472d23a56c6c8e8b3945b5a8d0f7599a674388713e43c6c3391b40d0f3ad0f1114675c1c75856c763687c5c8e9314d486a1dd6993cbc41e4e647845d0352cbc83a54fe41c569272f088c1e4a8ba5411e5e4aa7dd6495171d63fc1d9ac910f9892a518478ff2f28d4a28c957580e633c06369f10aa366ad42c6624463a34444498c551d68a1e0623c4b51e344629a363474475a3133ba94475153b896bc5158bae444d03928f12631522a2963b0368a1d462b492a552f08351c5c3465e1068eb45460f156cbc2732d504f156a8e2e7f1364a9a225a72ce44b4e562c94b526a8aa024564a102559c84c68f2d88b45467710d60886ce478b154622aad978a921e8522272ab45068e0c343a586197b042986162a8e4a22a235113fab49a91192b048e832a04919c8c514a629865a4d5e24b4629e62aa368a1dd6ab)
(br 79
(br 131
(k 7 12 0x66a0a74a0c3f9e23343fa6d9212a748cd19b2333a6d6a224b923c669d247ad43c4e28d1e228b238299a4c51d24652d15d28320a415d2344f11e25160a475d22259a8d20a6694574ad6466761c6c3c5115c83ebc4fb5284c5d268a02a55a8404fb9da94cd64a8c7883ca643cc959224ab32e48d07161bc459ad42155a5aa4ac92390520a7126482a1506eb)
(k 9 16 0x92c444458af10872547d9194a47c046898a418f2314d1828874abf48a8871fd5a07b599e5fa08b1e64aab74ae4495fa7490112a34566fd03caae4ae9a7b3430e367484450f358084d972d10b93158620cb968a1dfa52c61a4234c90a3490c952d4399b013c43c8cee9087458d1669360f32f3358669bf68e2971118649446cd50e66c044c95af1162207111565ccd4a5438993459afd0792ae06295fae99bcc426f3144498a6ead788668b923483033b4622ab43cc4619a2336622ae4b471a644557377e892d1c43cdc33a22ab74c74689213464a496023452534c808cd4bc64d1e4a8588880a544149580b4c494956496a494f224a79438b51e4eeb34c92f1e4950f13c9114a9626722255a1d5a494494eeb520a8ea4a496224968eab74bac4763681903172415354766f1b789f623af120a1cc932963ae98783eda280a8c46e76e90955189bc6c3c88f0343dd2cd5a81ce3629e9dcdcfb51a9425546cd6484c53f51ae4495724a8b3255d2cd0e92628aa8d720b381ba59b3532556041cd5e2e90738087893180cd5330f16a7c8e92153510a20dd2a58284d6630f085598fa628529673574cdc9a8a582935295d28378c6d8611ae92d46897210a86accb97495af1324414858d93521af174a0c4bcad789d22cc214f2e992c3c868e54355a929050e5d2254a0ab4828b320cb9255e2e99a897a4aad64aadd646cb128c496624956631442932b39aa1c1a23464a98be420d8a17c833e92af15181845f51a5ef156a946891d568d146d2f14697ab6621f4d120c951464ac6c4aab61a0fa4a9a2a304cd84853e8a3215670592bada717))
(k 7 12 0x49c16a64cfd463c4b532636146b593d7c788929314752780a956a16aa364d2c29487518c993bec3c44c93f4454a4e4f158a0d16c30408ee7d14f3e9a31d2024cacd0e0f14448145c4c7dc9c87097933113264eb34888fa7e831f51d1e27cc9c4596a3ec4c428b53a8fa931a2394fa8715a49e4a4aacd4ad3))))))))
(br 139
(br 91
(br 117
(br 130
(k 9 14 0x13e475ae4744fa44294fe4fa25663249109164a7c24e7e3f854b4e5e0736bb4d3e592c290a22850fe5d94a519413e532488bb29c42acc42922d74f9bcfb251124e4bb222d7538bb0a726622d746837957390999cb5c9cbc42ac6f9ca45f20a30fe712467351272f18e8f11f42ee228912278acc0f2735386f276d3598850f2736b9c53f0d1122ce562ac2acb27f27eaf9bc0ff3f53bc63a4b53906f1fe833d0aba0cddca234990f246932529fc9d6b8b09f417c6b1c51a40cf2584fb5f0fe6bc8c598713e89d449bd3ee908d5192223aa30b2b0a44be28c245465f11d3249111a4893d473714a2faae5e2729114a8e8b2790f14e93747532c911d748914ca34234c2ab3f824a875da946b9924952f0fa8d5da649e9e29d0f14e9320e31d4689c9c4faa30f61dc7d51a44dec50fa244f2244939f893274913f85195691378959222444eb5e7e5f246698e5559fc35d3a35d226f3d8398f6498a3294939b9e45294635cf63952b35d26d310a729ae0b25f1fd22ab0d74e8ab489be5e1f4c51338898a74cac3a68288b5d1a3c4456563a481d85119ed7c889e3230afcf6223c507b09073c5d28d06b2cd12468d7489bd3eb9)
(k 9 15 0x28b473dc27b155688744e1a62be48a848ce448aee5a4f489915449733111259c94899ca3964ae913111ac58a872c95d3378189e92559c444e4e5476822e53996ba49cc35ee2ccd725b0d21a2829128296aee4a8911a438ef115221e486a2471164fe1fc3fcdd0aad1ae72a7211a6110a449be6e2748d22682c57caac35c3960e7ccc49c9ae5d8714fa470d21ae95384be62f91de7bc3481a1ae944ad428e6228e722ec9d28e428184be6f311125689ba8299098cdd4128298d7cdea362c1e2a1f441e4a891261e4fe1e53ead8884f9f4a2a4a89092cc50aad1261453a13138a34388c24c6be8551b15f2c912f528a2aa72f928ad2e5ca1f46ba246bae4ad8a8ad139a9a8e1a25e2cd3f2513a1fd224f89f448914455b0d7b84853e485332504fa149186848932711327d92acc0ff2b0fe2acde913243e9669f9293935c9f86a25f2d32c211342c75159886f147452953512256c55724d51d749371de4de5e3f851aec17d46c9b0848a8cde146bb0dec92b62b073e58a2445255a539fc6295aef03c966be23a8523a65599392ec9c8de9162a8c8e98a1cc792449c9fc69a155b1313e8e96656ba61af1))
(br 107
(k 9 16 0x13b2ee321f4b92b49f0fa5ca1da6119499068dcc427e77155f8539eca514a20cf6b98281b4b392afc2fd2641869234b7191062dc1420c379073b8c892d6c5293e4ecfe0a7b74c0c294908a0ad5d21669d1d33f5fcecab9389f93e832d44fb24224fe274b6bf1065a9ee06454870739785653f2308f9ed04d6b503e9673d3f87f9f91e1ad3e2d51597b2423a59a7444a64fe2240e2e54890a5aa7c506469d39afc4c8b34e891a6491a7ca510748d322b3234f91d52a0c4facc3793f9197e7b3f853d3f2317eb311e53d3f1539c163627c3f89d13c90a0a4c9fe7e274a913a5b1ed7e4fc9f8858ac14448f6bf4fcec13f359fc44966bf4c8416de7f13d10b053fcfc4494159afd3a0e64fcf6bf0f68a966455a210a8310a7b9fc153f1b0ee468415129d20a912f8deab6989921d1311a234e55394b1911a22697a254e4bd4a22444cdc3fc8d32b50ce244a0a3e7e23dcaab0449fd32d312244844cfd4e46d2311b3fc1c1f4893f91f3f4c93f4744551b37cbd4b055dc040e689b240b32d958a91ca92a74e6bf2ae4e27f25818389e468912a51129d089a0b39454fe1e468c153e4e51549d7f2b13a488916890510a7b10f2f22a8297c8a939829bd12ab6991321c37a3e1e4449223cc54294f248c944791ae5a090d14e38ab4d11232596aac0de99295064b51529512d311a4888d25e9ca254e202895289ca4b0318b214cc1576f9)
(br 92
(k 9 16 0xf711b8ac0427e49dca8380872a0e067bc6406f318d8539ec1edca8a8e54551d98c6cfe4fd19092cfe8331283155189aba5150791b6628ab9420c1f682738ac6e062824693f2328c9309d27e466b7bafc13b315fa3612f98a1cf67b8bf0be3d9fc72a441ee7e5faa4476d65067e2ccb5a7e899ee6a5049f9edca9d1254d4a0c54d224f254548ca163a464f6a380b4c34c9f8c74fc4eb4e6a34e2b0112f23f138ec0c638a5214979465f9d3354560281d6cf60a363c1c4e95a4fc7b2cd0aa288721474a0d4b1d27e4c5374f91d27d7e484bf13a42a8ce980cd428cd380c567614a62c1d3515915b4114f4bcd74d80c544fca8cbcbf98848c54a50f65986152a16031d8dbc42fd0e2fd262250624489378a341c892cc2cd3a41cb3519bc5fa4c1e4fe41a963a45507468639039b9e4bf146599bc3a4f23a67e834f859a2aa331c59b4c9194a59bde5641c41a9424d121fe0e1069f529f44384fb453f498d1294e743106c511d3f93e37ace361a72f1134fe028d2464ad010df1d59a7421566a327624a8dd04699076b1073b8ea9448dee1676325e78d3e361bcb323663c545f9073f1ee3dcff239da7cd625e27c599bcbf399432ccf13fc6c5f93374832906872868fd5de2a314f4191f7889faa49ca75d2c72864be3e4642cd3a7f80b4c396be6991f41c0cf70511523a72a954623e59a45a61e26727a9090ce5125214a5a89ca2167ea312251839662913788ec542162af13f88d1fc850b382a44a39fb4e023a4244be4051d3facc496028e89abc65e3a63e405254757f311a71520a44ca32fe0274cfc0be454de7e17cc58a874cfca0cbc244bebf98b960612246c8c92a0a62a240f1474d6853788ea24fe202451d28f90b1d43a94489de4051d3facdeeab)
(br 82
(br 130
(k 8 17 0x9faac51976819a67b0809ee5e40e7a9290131672f90c713e7e2ccc51a6893f8809225b20248aac834788123c5da2462a44de3963e1cc629012ed127f07ba05568f1762667baae023a5ca871ca23cb61ef0139444aec3de027297621558b36989ec04e5112bb3785b2065d9017baacd3151809ca5d889315226f0b6404e518a912ecde69e0e2231c479225b2025994e448bb3deb64062a40c44aec62bdf2a2ecf74547ba7e8ae54baab112d30592ed1222522404e52ec91c18ba6fa09ee5e10a3ecdc449e444b4c3a4f1346c69ba0c928a8c067274ab258d37274b30f231525b18c54e90334d6795566221e4911ee6997689a09bd3f3b0f79280f655c95397ba063227292bdd8a788638df1b13b8d98e2364b37a641575150e66545ee112612a2598da16022072506f5186f1fda6996888fccdd31d)
(k 9 16 0x2ec8e91d4f64e72c044d6262733d728928c19a9cb3b74c0c4cc97a273f5d9354f472a3b191469f9252cca74e9cb41938569e497a269ed0456cb44f50e8983955a24a6162a1e8221c43a265abb1065058aa37c9151d2690fe4ecde2f9132f226f909eb955a6884ea9d4309d4494e592cc8992254a3e0239492c4c539064e64b3b74d043967a23e26395d3198191124f0124af918a49513475d24d44e8fee92cc2d8fea723e03411f224a89c455a62cb44494e478c52cca71ca396028f93842c063b197baac1ca92ba60622692ba5ee4c4939ee8a841c9e5a4de3ad17c88f2365051b3de760de1ee8f2d93b4193c944de5e51c5491840a3c89a081028f226827b9793f351ee23d3249423e4af73063246e6f1d80ad498889ab424a9f68892a7d5b3b7b92522213e5da572f3dd1392a2417d1b4191b4f837cb6562d443cb63ad17cb4c13e41b144ed064ed3ee98193f13f3b0ab97c9e0203548b4427d465d9eec50f927cf24bc3dc4cf748ab65a176c525ead0558e68f97846e6293cbd5b018a8166f74c88f32c0497a2624448b1c8580ab440cd3978d389869a36b30d68351b449385b1bc5391eab7bba63af1))
(br 137
(k 9 15 0x19280a3474c74698d381cc50723269b047b9ac4064e48cf17b905819053c50120d4628c9d699ec3e4c17b88e9fc92a0af926ac1818f9305461f280a25a6ab2624160e2143d954d308f9ab060249446c8c9298ac918af1132d32069c8991e4d399c15f2bb1056393f3045fa4e0640cf74c4c13984067f0730546698609a70112515f6497e739394626425a8da6f91827ca46f795863aa47b9a69920e34df2a33585aaa4203275a8bf5495a7318a4191d4046f20d6a1646f27e83828f95fa8c51b4cf64345a93f82c05767d1ee80a0a4c507788c1698305a682c0460a46f70bf939237b8bf5188524f2569a0af9958f93c4809e27f1e282c0c2b5e20fab1c9478ab57ef720a628f95fa8c9c9e23e57e1f280afd524153a40486bc55ad33d878a0a833143e60a8f0c934e4a82aa48290762a8c1ec86b15e2ad5d878c3481a723c61a85098ab5e27c9233bcf71767b9a6f186d147b923325417cc9447a464488549434e1b397cc155691)
(br 142
(k 9 15 0x40e0a7897e7f53842c143460a7890669dad46414f134d3a7b0649e22757f01939014141bd66f151905639053c44c4b6bf81882a24c17b8bf2cda73b1ee28c937c89d1549babe47c545991e85808132713fbe44c93a42c057e0995fc05a63147cc343e4b33983798e998a8bf0b2b323d0b0182885042cc4f62156701042a9cf659c35e31b0f13154615f7c85580b2442c1498a1a56bc54e26e306bf0134c839124bd1f7cc148a90d7cbc532bb1312cde28284e91960c9c4488560aecd3809434b4f120a49da2a311278889828ad96aecd37c93d0ad78cc51926a5062a2fc8f42c0411e852748e57e7244c96062b48f15b29cfe890fe42acc6290a909337888580be410b194788cc9512c17baac819e2156d145469c94e57c8819f2c934c808b3868830f73b1018aaed1b56bc41e296aecd37c9254cd158089ed7c4667a8f1e32f47e06ab43901434c91e280b4c4664a8ab44c551869a7e8dbc4435259390d496363952569be499a4e495a649c8545459a2af18dc0440525a08e58c9194c5e24f525166478b3018d91927e8ac0472c9557035f87298ac90de9290a404a0c94e62267624cf90b6b38d84669a92c9d39202853dafc1f27d9295a4b5194ad66d321a2ce02565454055af110d10b015991e21512202f156844d0459c664aab7b87b1bc8698b3902cc8f9c9cdee12e07251258f91f4348a9f27d5f98a0f2699ecbf59a8c1cc4492e363452524a34559389bcd3236bf3d82cda65f95b37c943c4962ecdec99da7c4cdf28a8598e76b24c4996c868fa4798a4b8d880c550717e2d9a6b39d82d8da8f5da6420268a1af93885991e44a16864644fce30d9c816566f792aae0a91)
(k 7 11 0x34cbf17f1907b28c3dafc156712b62b2f86bc4111adb1455b963208f55c464a1a6c10bf34e56b317e698ad789ec38a4aab86bdc688d110e51a0cbf86868bc50a1a33d156649e25fc362a1414c57ead728f71127bd04448fac9156688bed308f958f64c50d55afe4af911a1bcbf6988dcc5e22825a5412f97ed31564197f199284fe82ab14623e5ef104d2cc8f8da7ebf8a88f26247afdcb01)))))))
(br 79
(br 117
(br 105
(k 9 14 0x166712c29c961928c9989f482a242c60a24c9fa44b1868fb435e29521a255f2d10a2a4ab33892507b82897a0a7b92b5cfa1df2f28a414791562165ea2904a2a0cf725145215ee2160b0d4488a9e49286b9e67a2d345589259781c61b45495ee8568c444be0a22a7d9891d25f15688979f4892543e92a0fbb59bd1197be47d941444fa44566f70389cd661bc9510a7d6bc164a991de1f282a4488a0a8523a7d929114a437a227d868fb49442a730d24a4950a1dc42acc4350a71141a296a7d9cbe44bc3ecadf2515f7151159592f7d93986bc5a23c44ac2ccb692455399e848accfb92be446d39184919e9212464b050b5926aca5339389394889ace5e30d4aa8c9aa7a294b30f27d9284864b1509ed15060f2338e7452d63e94b2f24297b5e4b117d83cd65514c4b110692b44928ef1eed10ef429e68b118691520c95222515622769fa73594ac35e2ad)
(br 119
(k 7 11 0x41c98a831513d495561772d3dd921672587c442b46895a4c6232d48d56146d15a992f911d8d851b448aab5f22e62225e0fb6398c54295726895a5852b2d83bc428d1155888aae461e4ad2621e56259c6e1e334518669466f111a29e4fab31453cab40f3519aa0e1772d4d6221546746cbb9ca55e30d)
(k 9 17 0x819e44464a72aac496227cb245292d4a8378f29586bc4164718881bce278c6c9e8839d83894e6f20e7311868869ae9928e4a106378f1919a4418de7d0f2289e2a574c1427a61569d22232525f3187888c95921124455aab222c97b888a5488ae4599af2505da247988c343c8c229622e9828e908386b44b91668f9d21e61a95788c948c2d61b0f04be233187c0c428f25da2a12a144b514e79afa7f1b8690d344a8cbcf727a5465eb49445dcb44292ac90b6ab50da29454a91540cbb2a9e62227e8510a459ca5a96d2e4f30374bec3ee5e1e6362a31b0f3119e8fb2562767b115c8588794e6a31b302154f311868a316a41956539ae411464850a692e64a2b3511033c9731174c143eda20fb8dd252a14f052544ac44598bb4aa8e1a07946d3f5991b55c86a633f53a1455851aacb534a55d2f138cd486946568b94f44a8bb82c36222d4e527b0574895264ad20a415157d8fb3e6621164c8d14c50aa786c6c8a9a22b6820e264c56620d13895b2d43453cc5e30706b5d90d4c859184d123e8b1ca8a9e55a34422a79988793de8aad42898ab49551c442142565af1868e58892d50481cf53f82ba6be344b92b468a7a98905454f17d8d114e4abc61b1b0f74161a28c952d63cab47db44aa66897bee625cc4446cb910a72c85f621c712e60a43495186b90694761aa778ba66a8d0fb414b55383c50a0ab052d4e2a7868f12d45a923445070d20a1c56a64c94fa4848d21a92aad054490521a43c1ee62fb5064a5060aab35c7d93578a0a415354694d0e539916715aa9dd21567b22278a0a7da8c3ee6a282fb2ae4a1c4ab2360ae95c826a7efb12121df61cb1146e468d22af11f28ab255aa9)))
(br 107
(br 129
(k 8 12 0xb31054651e83a0c1fc6d1e4858895ad31d21d31947874c660e6b12515f1bcfee98281c5d2b520e8884e9c5d2838c853e766f2b49e88cdfe7711699ec484478e3357497e6492508f9aba60a0712b64a80b4c8393d88841cc5d319b5a2c4d5d210152ba66e2249faa44566a1e623375f838953256487d224ad2627113f428f701698889353891146ba60b1b27a27b318a864c56421b41ccd3b5be41bda6629ec505218a8792a4c57cab41cc8ba193522e7e22d528f928a08bf98c54314f70522a34e4a2ca6d2944a9ee7b018d84598b25455194860e10a730f9a8b1c454e627ac53dc6c1ee4a46a327924a5c95a4a58a314de287254c43ccf50a20a7b9aa2c3e91222532495154c4e222c73568b1485051073d3db4e22fb)
(k 9 13 0x10515a428c592a0e11556afc56b2505a1be419255d0d3582a328ac0454a6a23262a14a990925127078abec316b21c4c58888a94aad222c5648648894557f110e58cc1e033312322c445168d03c8de71a89594d4a5689232e4a5889fe0a324369168d1415f92314a8b5a88b64aa47490a2146f2360a4dd2329442d4452aa56a095a8a1452aa5927f808e54146496a3cc548acd48a8da8d2022fe2a21b23454a2a918aa1a7e4d4c53da2df71b041b96324b438cfc42a6b1b828ada37051528ca36bf115459432a636c98081332162c14729162b51a5487b2728aa2d8abf0ad35892a2aad45b25f2485150bf42847aa65a286f91353898a7b908a93162b2518a11a5bce2730552951ea99694f22e2b1124a8c8a9968c5106a99097b22e2b07082cfe6a11641c351a629310f664d0c9fa868d2b6b08459c6b2c58a84051e569ad531b7db1c568a50d1296de7b0e721888851cc10b3f86931889ee36344accc492a7a629a2277253dc444866e2fd21928d14aab62a0f7210e2448fa998d11ee2b110c22cce65485f92a7320c2b305325073f20ad14288298415191ab33f82a144ee0b113dc6e022c43ccf492cbc4943ccf62a908488fb25294d1969ec1f49dc864a24ae588a65f2d3))
(br 97
(k 9 15 0x10d0892ccf25288d68c14928a89a30d4196af920a7c82ceb3059a8bf225523451a22a8d62bec0e33f8688d6888362bc43ca6e43c6898a8d0713148945afc8698a51632ab7b887a367bb15e2062d8ccf210e28c9124ab1c3ca5e2342f912599e4cf0f21e50d35b1963a2bdc82a6a5491a2358b1b7dc441ccc72ec1ccbb87c04f93898a3142ed1546c0446882a1a7162bc425873498bb3c66a1266d1768946bee364645da34f9232f108d3389aa32469ce1e1133546436a35764648aa358efb88a3c1770f8090f2d456d16bf7b854d64549ccf7152c72edf640439976fb3c42fc95976b5808d17883c9cc39bdc9faedf73597880bc4fb2023160a7da247d9e25d1f6809e22a4c57cd1c63931434fe4549ec1478c3425577014685f9f5523e4f74158b231668681cd670543468c55f6166d178cd636202f71152551a7bc3c4d60228a8b7bafc3c97e2368322a8d80c1438bc44d4ce0959a9ce1e1a2791cdee112670e29a9e5760f9a29c4892558efb88a648296a4051a5498a314236370118af145882aa4335e2485f7190cd415e28d6391912ab503bc6c3160a4ad8df63c68e3c50191919315012c6fb88a35770720a839194049fc1442a6a2473f82bc44d6c6728f110646b967e08f469cca996bed8e16b0123a9a9072ce1af1020c79259fc8b4488d11a852a49ba4e0e598a88795c95134cec27a719f9a359918a905d144429a4799b9fd4b0509aa34c54293f54935234a9398a963bee362772311dada7648cb38dafc23285598a91fc8088592d651d44aac24a851129f94aa9acbedeee9)
(br 102
(k 8 15 0x54c942a64a449670d08d2e4959e90f2aca9928ab868b1aac1bcabb19ee33111313e92a41d7221aa341da22e48da0ed146859c3440cc714abba6c1c4a859a566a1f4838fe95a2c4632f11052155664a0e324ab19278d454641c14617d0b3f50c8f81c945d85fa8e66496064754d11e51c967f3b8c846e1e8f2d4455252d51e1d546bf1461b51eab5488dc548aa8c8288f8ac4423d762eda28546c0431d0f78822e6b63135b1cee061ec4294a1e52a9abc43d91656d2b4ed66b514e5c88559aacfe06b22ca3ab291a227b7b86d81c9481cd4ab1015f86d53ad55210141e3a8520e9520e80a5ab505ccc48981cd51ae905fc95ee2fd4617e7b0f62d4c90fa5c92af15999c788c9059c95928f809232fc47ace1a7317e435e2a38d83ca5af119278c3410b375a9e215f42c6d9301042c050d8dc3d76ef)
(br 92
(k 9 13 0x8c91b82c048a98a54839cd5150bf9aaa61e1cca918b1563bec2a48b20c45525389e5f70310343e6a629354550518ec595a3e8cbc43c4678d8f10cefb81898bc4395052c4e2fb45845bc439506fb105395f62a4416c6c5789ed8f070bf81892c45ee0feab152bf26a0ab3fcfc28a7e8b8aa36022871522a8d22a4d51546b1c4184464283638c71ec469cc8aa228b5faa5f61ee31e0f4525477a9452c74638bf549df1578ab4233313dc4553fa0a33015588ac0ca0a33015f880a231541ca52ce0a4d4e513f9ac141466b150f7399114c492cee071924a8897e494a544506a920e4b53f2b321829215062a2c71588b15f63ec8db1496a8a9a98b3141c26b113cacc838628f363889358dc54778c53bcde41a95e2a3079929ca4460a9a8819e4ab26a4454b050b32966af13f89513f78a073520e3c5239fc151a3ec30a730511a82c0c638c79f9039a845cfe0af162862a4a9aa0a4d482cee7ec720a8d10f3de4622e62494e511a459f681cd43dc167ebf24643d0398935414968f19a9d48d9faad52e9)
(br 82
(k 9 14 0x10a56b24569e4206779ee22d31f6808ef315018388311ec9106d31e62234d5b3d08945a36112c943d767d87ca25a6236c93c4fb478f11a2b50ef88b4cf6324f13147d9e2d356cbc818c91066292b46cfad37c8c98091534483b14ad788a90fa56b4df6a32363ecf187a06e9232464c58287bbbcc5478c943d051ef193c43be3701428ef4645a8b33790701344828f764b15460ef80b2446ddef15688dc150f0793fbc5d203ebe5a23e58aa32b5a71d119206e9222446a2748bb1d21fe23038c859a8cbb629bc838293146459c048d9467bb44e95a88dc042ee0a7ba247ba3c5992a62a8c7b83c8f77798b117c93f46cf780ab5921523a52d8c9de7d0e93f9de951dead07f51856b1cbb18e7b976a337906c578862a8c8c87b28d8ac77d87d1de40d053de4a89105548f2830f741512415a2851f2788f93c47da0c20df2789f5a20fa1a4a941be43e86941bc58a41449672f92c29cbc52aa30fb8a89ec0c77a4af7888a31ee4a9847978ab5a73b)
(k 9 15 0x77c3cf114683c64d31f280a0634cef9c90d404d33be360fad34664abf1de7bb14699de12551a0e5f3891e3bd122ec51b4da240cd34158a1c4d131440e0a3be1e1ecf92cda72508d3160a789a61de7d224712068ab157f1b2365dc1c97590f1868d37c9198298a071558c52cda6f720b0f9288d314404fa62966d38da0f471665fa0e314868d3464ef3e84067e5f24af93898abf51a4c839323bd1e464ab2323e64abf20a929054963e28cbf3dd0ab3388f710341686714649290aef448ef11b59bdd8ac90f17790646c44aed1a31d0346d7e28cad1eee95592518b1b698b334c4697e69a2c7c9e269aec3a6327790641d3b46cbb4690f31d7e49481ab4e9558c54c4496768dbe442acda64ba3878a068b46d3b2ec2fcad459766d2031517e69acc9c8f740e4a40cf18d9d22fcd33c5324b9a88b202bb0d30e2bb59838be58aa3207251033de761b4f9459153148555ab4429018a88510b0126aad368bb4495f314ef34c405059b97e69ced671b0b328e365dc1d9287)))))))
(br 95
(br 116
(k 8 15 0xb316642c3c1fd670524f01116085274fe4d51a54c0410ea99288b28e6a49ca972bec418da1e29fc066a24dcb0398880a2c3fa4e9d2a4ad8fe3964e9308d54aae461274fe6a27ea9928a349ca972bec4fcfe27f354685066b3f54c04548a99fc14f6b90f75584fd468183daadef35434ea8e8b318e930b52154e49492bdd527b11942aae1e22478a145ac9c5394628d6a8d1415a92331e4aa980b345988b9f8599531b1ca475173f828a91cb277d93501566b513f9cb2714e54c6e0224d1d1525588ca254ee51322a45aa649b017bb0c22d6a505272353a11a8b5590f46cc321eab5482cd3b1b04da1c3c22d573f8289d2cc495353691259a1c4488b59a4e06d7)
(br 81
(k 9 13 0x931397b9ec44438ce4961ef3949e561d4ad39478911629652624b414148e8d34c4c5a2bc4f6f90d3868713151981862a333920a69a33257b864cfc56a34d37c91934e024341be36f9272f777892bec7da4c92aac7b90d7da027b0f13be1a808ef88acc7891b8088d28a932ac256367b7dc540b30da29395242a9a70d4a93d4349fa37018a8ab126c70fb389de6f92be64e404969e2232e5818e580cc40d3a2bc61a829117292706f3eb4e4af989a4421ab307f236ef86cc5e21ec46cf71122a98a1a207118c9d488a3286919828829c5199288d8aa44b5a7e49d668ab25f62443bd2749a148d13f46e4e77c544cd6310a4acfe327784a93b3b24afb46e4eb324e9c88296b3349ea244d163bc4d8d854a4efb50492c667e7b80b342adca1573724b413c602404214aee57d859e9a504f198c044b5253953544488a3278d34215ca80cfeaefb3d90327e4d4ef49cd3b387521663011262b840a6a93953573dbee2ab9)
(br 86
(k 9 15 0x73939158da06f91034587f31c858dc04939de40d1b3fbc44348b3960249df211ef90f21fd56459cb3181808b3dc8e22f740c3d90d98bc418e7ba073d6293f3de4a1cc931edca3947ba0663b1516f93ec4c948c50d6f947847cec2dbec91941448729cc729adf21cc6b59c6d0e10d56cb62025b7dcbc78a027cc6c7d8c5395153e6372949888c0cf71ee8086f7c915789fd560e663d64255f61df517bc343ee2a86bc486a2a9292518f3172be4455253967e1bd1f011e2494e57ca02435257bc44f611f31646f74344c61af10f186c049288d72be6263c47bc7c3e5013c4f6c71f278d1c24e69c9515809f21a685455e26f1ee7c9272152f10b1b80869a4e85455e2938ea44499117b84948d9a7354490f46cd33dc442b91a2350f2c32727e8b24e5491ac7126d33dc55f61a67b4741a67b7d8d349a231578923126469173f07f9f8a09fca9728499fca922a8d8d8a92824fd1b354587b0f68b135396d69369cc434e4a4fe2a1ca7331c8b34d3f9abee02b911143941498939a69307b92c3426a7b87a361eda681c4421c8b24c8fa0911469274d487a4e7331c62a2c49b4cf7157d9392a4559271512624c91a227b3fc9c47892a3cf645516c711e50d0e4588b49c0df2d7)
(br 76
(k 8 14 0xd39ca0cc918e6988b64931436023250110193a072510d788939e3477ca031b8ea1c8a8498f6d32a469acc8287d9f27bc9d6671928a92ce1a4547b12593ace021ee829ec7da0649deeb362a449e8fb3c66216a21e7b54bec87bdc5488e922f738c164a2a4f73bc98bc61acd10d2a516152d307b6383dc95a7270d322e4b037c8548f71b31c21e7b9a91a54a2c2d4f60f6b38db4e02d720226a71314549ec54a1df6444b0c6c8aa1af111e15492a764e23e37013f8629531b3c47891a5489891f0f9ac051618b1b0f63f9170f07192888acd8a9120a9a8a9928b38dc05eec3)
(k 9 14 0x779cc669ae62a2c4ed223dd9a7f07d488c71f6d36b8fb3c5722448b4aac430cfe3c505404e543c1c49566a264050d4964ef7489010f15c9af0f0e52458666bdd16ab1013c5861e47f11580a2d7212b0f08b46c059aa724a629ca23676a2901668f7334494e262a448da1eb994862a5a3e5cb27101988c5395f2d3202728e531522f789aa43ee62448fb0937dcc5620d644d165f1eec354849c66c3d272b3ec728e543d0e8b1f6c35387bb0c2357261c54394b935e5e61a255624e7ba5ecd1a6d70c57883fa45eec359889c04396032714e54b1c619726b916728f13bcf30f1ae202b944d52d30918990f18ae56188092aab2cd9af73d859a74a70a7368cd35d66870cd2e54e0fa6d588cd59a4c5c8cd35c6bac52a1e221e0ab95488888d80b344c602395f6b9539ec4394e1c495274a929ce61cb230feb37b88aae453c344593ac578b0e36851016690d122f9405863349321c7890d315f280b0d3a3e531435621f715225013e416b01669ed5208b46e02c302b9c602cd01be02cd12780b0d660c338c9cc57ca7435c4ec9df2b11f235e029383fc061e06f22ce22ce3291202cd819192ef27122244b31b602cd7baac22b593244152264b34d77d8233133da44244f6cd7b8d718ecd8087d122729931335df2a9928c749cf73c44964ef922a42893bdd223e5012030f3f8f933487b5c80a1ec345aac315f2448891aef9559131ee22e02cd3daa41fc99a369143c39c058607b7b859809fc4661e78927809ee7166ace228f)))))
(br 99
(br 97
(k 8 13 0x4048c88f46e030f23a48d0f7ba343a4fe3a6320f94ca9c74cd474a0f1920274aa5060d79188db5ce553952e946c1441ce95488b529193a443e3226602a54788690d88cac19b0d4c91147aed4ef109511a9d0b922289468e941aa50e23474b9454a3623489464234f6958891949c8360c3d4e40486b04e9090a04732149a9e54e21f114e94b19101444cd4141ccf67920a395d2835387b18273262428e68326a889e562710c1398c14a9154350721b113a54e4d5114ea351efb)
(br 73
(k 8 14 0x7b87bc64c50f9899ae8d828cd294950fa3d84752ae4c578852a542259a6b94aa76483c52aa535c4ade283ae5a72f20234ce98383c5f243922c50f634e0eb9518e91a6415d27d1ae9509cbc60eb95892f41c80992cd26274ae47ca0ad75387b9394fd2735e02245e3191124a972d314192a0a78b154a6f1053d8e9838832e552132609f4809ae95529fc528e95c9ae2e4d70cd2e6027494e1a7016b9eed6494c53045c846952b911ad73dba6b607b74ae4789d2cd35c979123d9013153260a96560e966972f70d35c99b018dc3c46860a35465890e40d012030f1f2c91f23e563056b864bdc44a2b012028ac14f166843e027cb248c92a4760262bc54a8f)
(br 67
(k 8 12 0x1a62fa144aac469899304d34a8d35c89962a944061e3e59221446c55f6131a9ad6a19fc3d9f250e2a8d315e2ad08954885528809f41fd4a95224c54c8d743c43dae52bec7c88d8e9433154af156aec789726287c98283378b91827ca0c3d9f252bee3e314d311a628c569dac2e60a11a62dade2699ec819053c63f3b11f1ca316234f5cbecbea31ee808234f6f724e45553018790d46429553010a32b51a54be59208ea8ca962be4a5828a511d324ad2d91515a62be5073b2628a9f2bb788394f264cf456a4b591313e5624455a3e446c5552d7115519315888ab2552cd0c954a95f68f)
(br 61
(k 9 14 0x1e28d4647ba0ac50f14055ad320243c1bc799e8b12a6b2fb25ef1478101a7bee7a6f0378f262bee7a5f51c9c7b88f1394963ac5829011ca40ce59da4f1910147aa40de9151b15f640480a9c938fe9514d3fab4458f74785b4ab15e20f1568f14aa8da6a520a8088aa55052c4e97d84552aad20aa57888cb4c4fd524458a69c148f96340e9e11c8334eaef10f1b1a7646d1540e9e0ba5294f8897eaefb519032330108d74c1423562215468290574bc4a28e99388d465270a37297e7e3a61efb53ae453838a9dee087a9dd2f7468a724a8ca028f828235225f1013791a1bd72a30464df3f808889d27325a1c4a9929119ad8c74c9e1ea70e92328da2b1195854c94e91d24a9638cc461e1c4a9489271118ca944454192aa6028f7d8a309111d46b91194054a8f14a4d44d5d3272a82ee1a992b288a6a953889cc1c86c444aba4fe4c488c64e946a9de2cd202829d20f24abed5a41462bec415f6d3528a55d90f04ea356252c14255624855a8c8e22747304d9eab51afb4790f1d28cc04f90afc94afc44e93f93f8c891ba51b05162888792c4cd48423e23192a860cfd0f135928da8f38882c6c47a1f1146bed4ed7)
(k 8 13 0x44906990a578906ad0749012c50ab90fb3a572cd4e8d320e41da6b92547c9f682b154a34cc520f130fb698f93c58aa50f1989d21ef457dae4243537d9f2d756a2c0f93a5f678c9c41cc13e5ae66a348398319588fb3c4305ae8d1ee78b155a101458d3191e2c552a3c8d9f63c4e93ed723ec74a0b1b6b87f464f713247bc4415199791947cec2771947bece64bc809217d9f22660ad7132a5089479253c532cd5da9c78878cee0e31462bc4d37c88992b191e27d92ad31a67c9e227ac113d60c549ec95f7270fb8a89dbc4fb83b152208db5bec23727235f7150fb4ecc98cc1d9a1a6314d378c543c58a69c1c88a4a1cd2753d3b8a89fcee0efb5c85c9074e480c751f1912a5ca622e5f6d31f22ec91828917d8f92b429a44bb78b154aa3)))))
(br 83
(br 119
(k 9 16 0x3dc7ba36c910110b0d8dbc4166858dc3c2b61e7baac93860aac789930d7b87f0f13da8c39982518a32d8f13dbdc3c60ebb3ec4c958f623af124ac9193018d87b15a17602ab0f94059221de31b3f8ab1ec8d8f6738791b080b24f18d91e6f2cc3c51942a4c789ec5987f1e28547aadee1572f20e78c4c955da947b87b8789328c518569cca3438a549c6c51a1e7b78856c3cf755ae4474bb17657e36c98688dc8c7ba362ed1b37ad4939ee5d88f8db26020f6a32ec428b31932386c6c1930d8d97707788869ecbb23a216022cd2310b3186c6e1ecd126608ad305560f94c45dc34dea33045d90d5690d60aae5a11195a721f55af92226087956c364624b110f25687919a999885a90b1b588952523ca1cb160c361e25af91317cc6d1107d254ad96c1c5ad06af82566b0f1464292b398d8bb12a42ce62220cbb83895246968f34556c35e2eb)
(br 63
(br 85
(k 8 14 0x10301334414cd3de02a51316199a528a514a5c99b013debe10f3120268b34a52e4da2e50d788871e27bb0ccd2327b86182a94789eeb9429013c440912a510acd47c447590e5289d22a42a1e3249d93a1c26b2732a960218652c6452c0423b196190f0d7bb04405033c66286864cbd438e91122278885395f33112d7b9e30d7591127e4fe87013c4f75c941404f93c4176027c9e32f2027c9e3430ba3c5ee8f52ab42e4cd808286f18ea9482ae4295e2cd87872aa305758a52e4cd1724059b49226f1232529413c66b1d7b8cd2947594a831019abc606e9)
(br 97
(k 7 10 0x17701464435d62228d80c3c276f72eceb4c8992144ca0323294434c2389a3358d90f46cf724a86bae2248c7924644842cdd4a830a0aa33772badd3052565d8790d13ca648690e858d87b4645dc362223a80c6c8ebadd2f1)
(br 61
(k 9 14 0x1071ef111ca6bba47c8f9404e9a090141e3211972c0c1d2a5a0c06e63e45299b01afad4474296370111d74881a7ee9528e95cb944042391d2dcf6363a67ed70e57493d6bbaee62367bc747ba37012265cb948999abb27ed713d6b91d41d3912d6bc461a74baebf0509cb36620f7a7c75d222aad15a3a60b1d26a52c06e6254b933446da25c91b21e1a4149ca6b0d74c74226e97ba4e0caa58dc0428b11759721e54aad095529d641d1166aeebef115a3ad7609575c45ae236d722ab9336023dcf92363a54a49cf741d9b015a8cd3ac88cac75aec46cf744d4a5c99b010e9af9518d91b3a67ed7828eb4ac3361abb0955297266c0474a2a12a3ca2674bae1aad78c8c1e48772898bae222d4a53952574874bac2868cba5a23ae22cd7b8e91d2b93344a9d2528e966ad602222cd2e4216b292846a6b0188837a2252a7e91d454374b5c173119e93592a1a2834f4fdd2eb829352622871d74a949a8f2829d2b9119888a5435d2cd043c6e1a74bade30f)
(k 8 13 0x1d2e52ec10356cd5165dc3c194529e55a404ad13532ae49b8971d8d90f032c36a6ad758a30d1434f2991d68e94aad5dbc4919234d55a12c9a95a72bad46214449d7350eb224c236c448d90a3e4eb56c8d768d14618256c7426662a514ab31019ba8e363046b903455358eab516202991f2c15db243dd4640c93cbd072d927146f79584b0f1b0891c9e0240464be4f198883475d212580a3ae959a9423602829232624b78ae41232cca5a8ba60a29602d78d8889d27bc3c839ae54511869075989cc35461cb352821c5ae9c9cb5174c144ad075989ca8e6211d4e67e852648ea8e1a21b0f26e26b0dadc75d2f17590f46449486c45d70512f89846e4699305ae46c264fb2f5299b011d65690122a52cc50d4cbc42635f48d0e6b8ad52be5766f))))
(br 84
(k 8 14 0x78c9c458f6f71163dc0c7296a2b5e2eb06d5699a0ad46bed721d67da14e9618f13eccd35c56bac75b0c50e0a788b53c6be918cd12575b95f67b2fcfc4d6027b89fa2701186e52ee0a2e444e0a8a8b99ac04ad186bb78880b34d75a90135c8d87cab5165da1d923348099227f013957249dae930d7394bb46992871013963627ee57b88526576c37dcbc418f720272c1ce95a9e2828833248290578aed0e11b64c04f91622c60643bedae202b5202c922a6b8934c5158087324d92fb66a3c1168da14fb3a52641482ba4f6162931113a51a3a56a7b6688d9770108598a2a1632522b1149bedae098cd5e31b0e59485b21b1b4967e8abec4c90abb6188292142c949e88392858c0e63110852c61a7883c50b0d82c6c72a0a499033dba5d70f)
(br 70
(br 135
(k 7 11 0xcd35cc326a37aec61882a6ac35d9054059a20acd20abb4c880b34b92621ed3186b0c80b5c9a887989055c90d68bad0b1b04d517155c898a2afb6b9d6ad10a405763ee6217621d0b016b93141453d17155c882a2b01203233dd9a1a32b07b9eebf3d13581cc5d71110a0f74f5c88539448d0b05117036b83da3a85123558f6b56689ba62e527a9bc14378ce3dad4476620f75f9ea15d6e9)
(k 9 14 0x7bae4938ab8187b7b8435e2ad395d7111d7071ee22cab818854d44b60ae575ba47b8b9206d71013db34498b93dc9e364150d4450720a72ba5d61ee8da1c7499280b3486a56206e972bad463343447d75901669af115d87b101669731b0f621a858d90520b1d35ce57488516b1d3960eeb0fb4399a4150d2628689588cac8690574c74e575a8c4c5d64059a6b880b3636bbaf9bc3c515459ae0faad214b9334829f6c31f6176fb4059a21b1d395d66f8d875d7cfb1465c905434f175a4c75976c319a474e5759be0e35c414a633bac2ad0a72886bad06c3146459d67d866c04d7918e51caeb618fb4150310135e6a8b5597c5c90128d9a4350547481b95d66f74cfc334d73d8932d87b3343d9f287519132e464b3516334d730d761871b9b8b90ad32516519768735c7b9115db0df63e47ca8c5195abb0b921e22ab176c3101668ad5c98693278fb1f67b15aab1863d87b1cac37dbdc729033de2226b01226e535dd23c481aad5a8b11d3ec7db250e4c501202fb66a8cbe1731b1f68297266880b36067b9ec8095a72893cecfb4387db248d9f70166a8c405123e486c747dc9d0e2623ec04fb6688ac04f96baecdf2f05b748f11074996d461bd1141d7623a5b3dc8c91d82a367da8c7c840dcb313e62225b5f838f9237012def18eaed0e1192d88896df7032027c9118291b445f6bb6b83a50afb1118293521b15223057883384f418971b0970708933c45f6bb618c30d7404f6405f655c0c475013d956f70809931b8388ac05f6a32624b60e1bc8ab248ac460222280c5507202897daed9a8f))
(br 56
(br 135
(k 8 13 0x2ed0e45511243053db34536023ed018a823e73013a60ad70997890574c7482b0c394f25a8cd4760ab11f6459761ae8ea2cf24c48ebc466a3a3edae794982590ecd0572d51580a0ad75584c61a88becf161a149289521447ad69a0852759a72c0460bedae2d4e598830d82f71e2e98ec6424aeb74898badca3344e9822759aab2ee02121202cdb29861e4e558c944c5cb2f1267592539586c11ca5aba5f63a51d455e3270c17b9e23c422d621ce5efb5c8d11563dc442c52f98839cc622fb25e21a9923688a54f6f166821c95414f62ac5aaee5f0124a4fe36484cd3d90111eafad65dcc4335263dcfe5e10a5acc562fb6b8d713d88bec569830d0f792a371d1824143490f0d8d93188ac5d644455bdc3057701042995191e64a08342c363619b6312aeb10b3188bec4e886a631b4292f4cbc58735)
(k 9 15 0x39480ad461816c794a964889d3353dbc423b3545b244146781aac1f2d7a198220ad73add2618a311d75916f111651b2475b0c80901af872d7c8b26a5b82856a2de222e460eb51b94d77d9ec60835d1d9a9628b74aacbf3f23a464e9729ae1021eecd9ad7d6a04749a2c28c39917012b6be7b0cd4991b6196c9aaede224ed73345da1d922b4518a33d926e5049cfe025d93524e7ba1d92cd09393976d710139472cd63626ae57b85b1cd76c37d8c31f260a065da1c3050e4cdae8b1ae80874b5e7e22cb9336065f55cbc5d87da8d721f6a340c8e992f72ed9a1f6bb6b87499cbb1f6a310d78a0a395ee28c7db94bb9f9ec5a9f627f1b28c42ba60ab10e978c75d63c466a02335f73f0e966c0c28cfa74a3a5c99af7146bb8c8ab1e2eb10d0f97dc947dba5d73f1ee3ecf11ca792d5d67b0f6559f72f2466489fa14395013d9f29d05b498f6797d8475d2eb2e4598f6cd78c6c1f72f6b90e6683363697bed32bb232335923ac877885db34569925dd7c649772f7da8e4e6f0ab7b91109fa36cd5d917010bbaf92af964881b5c64b34c31ae46ebe55d0e0a21496c4c3d84d5165d9eebe2ecde55b348d976c37890512b669868e888b3488c4cc35dbc4559464453527ed730ccd4757619b250cd92c764f0108e9aee53d87b2ecde21c3d8e560b5d062028eb3557030870c142aae3a0da44566ab66bde3218221ac19ecac92a6b0125e74b9482906809ca1e4cf1b24a428f93052a7283ca266abb1ee4c63646e2241d1526af125e61c4576194f1414b50d28510a5a8852d6b32720a88c660241c8954c8d90193cbd92cd1f2334f612161cfd76444a1a76b7a7f258193f25e1ee7f358d90130439ac47283996b7d92c848db3424ce61bd772f93b5df68f))
(k 9 14 0x2ac729d30f21a3a56a0ab60c3592f70a33a4c15a81bd2b1509597cd5930110d25e12b0d23b0137c6d0a0c38691580c6d1e23675c3430e36d10958dc05321eceb29452c744a90f155690f23a0f659c366b1b0b52561a87badd2f121e4784c62a1a47b8689ecfe026f0ad4f62a3c61a1869fcf4acc56028f8d90110a398f25192b1521e0f6956b9870d60856bc47286552881294935a93f9ac042d33f809e22645d9ae85988c960c365e29ae54b4569ca2d6033574bec7b9763dd464c4690833ed827d0f79c8f7929d31d1019291d74a22cd0939ecf129b1d7ba943c5764049ea4a74bee4f5f47866becf1202294d7182c9395f7270adaac72bee4e56e3af7978475eea5042aacfb80b348099a3ed72a30fb6b8f752b048ea0a728f75291d669aee99f86694a33498cd47ba94e53d829b633db347db5d0b110a59384294a61bee623de3ac10f1528a52d59a4587349c5a90acd7dba61e2ec7b9772f14a729319ac3c5d9ee27aa59787dcc49ea961e852622054a8f27e33444dca8f81885085438fb61a3d7707099a4f2f1721bd9b3f808a6c74b37b8833945d99288a0ecd7da8c6b849cf4fa08f898bb6b987350fb1d809271266194aa2b95f6072aad1f1310f39556c30ab2c8fb1d7bb049a93549d4a6193530c61a0e7241d0527ea6956f78e83d9863dd82852069fa4e40c8ebdd82a507d8994a3dd86817283da7f036b878a14214f78ea9452b34d787ba4ab19))))))
(br 107
(br 85
(k 8 13 0xbb11543d165d9c40da852d4ce26aacc3c9fc65764fc9792a82c3d16484cd232a0aec24d353694b0f54c04629524b4a0b14a95dbe42eceb7c8698fb7593e5e0fb75cbcb118a4bda6f9378628c5a793544bec2a7392265e46c061e11a1134162a02bb089a265e49e02d30fb414e2415a62629ea1a5f46bac1c48d7d845a3482b4e030f3d92f504c318af920a4162a7d88d314fb24a494e24acb5f2bb0e244882a2c2965e66aa49899a215ca8d80c3d1f111152228ac3d1643c87a224465e67758979bc8f5d864a82c511a1c48a9e58b3f08722c9e18a8b2fbac254ce2228d3149e314de0e588a3437a22c547aedf2ad152469419f8718285a9ca42a345a9ca4494aa92722250a46c161e2a32f4fca8a35d6e9)
(k 9 14 0x809bc7ca02c943c81a0206f4ac044abe59246d0312f37bae0a0f6e91d3054061e710de5282fa1e40cde9d206a574c6414a7b7489a93a52c0c748e952857eb27b4ac056a23654d2b0124e2b5d6f9648871ed1141c88871204aa5c86f4e87b4748ea83391113d87ba0c0d4ae9829fc2561a8a8954389521c8890e850389be4a998287f4848dc1490a0a6f10e37a6441d1b378ac97cac96a7f1bcf6958083d97c27a5d24695294f67f10a60925529030f697a564bdd64552d2728aa5b3db5b052a40497c149ca4293c95326f7cb4c1fd6a40460a027f69962107011070548c8f84ac04fed343d321ca96a2af943cd3569193142560a06544c056a12af9699fd4a07f88a0ef94051908d80c3c5894a23687a35330524296a363e4ad22a7c91aa94788aa22ad2961efb07f60861809621fc80c3d321130f548fb12a44a5ef952b4d0e26a929ca86bec7d9a6f941441438c9482c05a6b30b324282c6c59cbe02b51f23148b23df6ad21e629a68c8c5828ad30421da71b18b2f7d8d30d34153256b15f24641ee228d9827f80a94debb2328d8478fe1fd3252c6e0a4650f0e954a34254a53f84d5830f4583fa6576415191775f14b0f47ad6022edf2090cd532305628f10a549011825a9c4589054ea351f1b0e62a4ce274a94393556498a22b12951f0f10e1c5350c1468c13e4e2b147aedf6c3))
(br 119
(br 85
(k 9 14 0x2ec7b8d13164ea3146b9089548e54e887ae50a6084e58af943546eb1ee11291294b9978394bb44a94899ee59a44b93d87b892a1af7449a2912958224469879939d72f282788969e29186c4c5c825e6188a254a11196c9c96ce4f148bdd5a12d5064a9cb147ca224b4f186ab46295aa50f180ae5467f0f73aca634c52bdc3252aeb97889bdc29513448e56297268b4c98a1a4352a68bacf6202969e32f11d2dc3c1e29129bdc1e6224b4f79c9114289c94af94450d3d847da32d1e4f797bad5a434b32b452c3c56966f71014550d44966d30d10a596ab5f21ee1aeb6087cb14b911d50d5a14a8ab46026287c98278ab61b271258ea72295112731f568ad1a739629392b61aeb1722232d223413c58af751a1c4b5f260a1e30451c75ee272b1860cb626bb22a6089cd9d413c5f24050d5d8c11e296be5a3272b256d439e9624963b0f182495f224af9306261f3394963af74883e64ea343c609467890a4044ee03255abdd4a8f)
(k 9 15 0x22a83ae47ca36a522a5293111568a627d14ac57ca366f14a5c8f121a77899311734f173278d9ec62a0286852a1a7cc748e9ca80ae6368708690d78ce69e15b1d3944c92b39a98ad0c24ad1d6897c2b4e51648e7d498e554c7ca23471115c8f94358a0fb1d245a2933b8888d18a8d19c9e27d22a5ccc49c9638a9e2c53dc257156896b57d639893962be48e8912a6959cc34de0ef311398a9f4a08e54e62a4e5e247478ce5f254e1ac543bac7b880ae43dc992950f1d699110a2a44b988bc6b60c943888bc43dc8cff270c10a57c895809ed0ed39d893101698953dde2b9146569262b27bbc4f6a51e2324f152886a02b532428c37c9e1a1bc8547602f166a3c868529fca321a4c50d8e994879154355a4c50d8e9e5e2434b943c52c745192b016987ca945693242c74cd64a1e360cd87a7478a1e3e5929523a475e2a30f96490d335e2930a325451b1443d2a48932245470d21a444f2ad78892a7b1115a60be59221a78c1c2461ac129462915988f992a643e64a23a9cbe58a07d196735386a8da68775acc5192266888a44a541875a54b13361e1d6a321e7f12d8989966a3de208ea22ad3fa444492aa569893a26910b1489d666a6410159b34eb5a91333486bade2a30d34b4ad315f20d659cbccd1e2a380a94debb))
(br 123
(br 97
(k 7 10 0x952649d166f10b3315324e9e4255621d28954a348fa1e3ac8ec7dd260aac878a946852ae48d9d2b378887a542960243d018dacd6a245011ca8090f42a24b931486a328092240487c3512c114a2e51a3950144ba5567f)
(br 85
(k 9 13 0x31447501529d6e9304868eb7d8a562ab4608ce304a52e452b1546112609c460c64d31d652b165e6f0c18e8c57584f5d6e923ac13b8e9334b9a7c3c516324b4f1172a94644590a33946c59c846582892e4c58e8c528cc16490d474919824d6223e5e28d22278b155b1f0429c52252893a458229ecd3add21013da948790a910e5438e52328548b0426b0113580a32e54754ae944888947130c93891d74bac74946a56292d3c490a02608b378c747c89cc36a2246f93a6424949ca1f0d6085588bac4292d2164a7289cc74869674578a443e52260896a1e7cc95138891d7890f324f180a955a14a446ce8fab45988d7592f4754ae91ca23e35d348752a8d727f182166850550e280a1632c18e90344c60842d1e4a4fcc189c6472a4aa90952a8c12232d3c4e243480b9458e9272854d0603257dc9d221d31323b2523b0124a3c5d243e033525a78a7a92a032708758e4a494c180848a545a95b36a7a2b7258ec064e3a4c10d28e8e99f91c7f89c647489192834a22505d33524f3d1f61b6772580aa422278c4d16c552812f42acce22cd2a89c6438c3449d664648ccf54b010913f88b2d4e22d45920265548710e2a6c04da10f38cd52720209342c04b1444e3195988c85954c054b252c6388b52569a10a4ac643c4b538cd566464a952ba59a8f)
(k 8 13 0x12a0c3393c58a3c55aa52e497a4a7ca22324d14450a435051725698a4a8b9256d32d17262d74434afbe52a3d21672eb0a505f9dbe417e5eeb6291d3ed7287092bee4e08cbc5017dc9d4a0792d6330f11124b638c90193bec43e5649e3616cc946464a03277da4d9a247271015a8f11d30f34e3aa508127478a95d23c622cd080c6d1d528f15c848d0f74cad9a07ca567ac975a4cfe2b51d46c3361e49d5afb19a46c8dabf258e9e224e62a44ad7d87487f316371d14acd0fe62bae1e790a32b4cd4589399b0d24f018d888b35f65244294a1fd2b3d315d6c90a7916a32663a4bdf61464acf50d25f2575b4d0eb3)))
(k 6 10 0x3c58a25416e77018ca94789f605b51a073b0a340e8e64bee32cd088aa632828a93150578862bc522415191e29688dc14c98ed7cfb438264a32c5e35f23246bed9abb11611a8cac576c3)))))))))
(br 124
(br 91
(br 117
(br 146
(k 9 18 0x48d2d23282b09215992162cbc91a5a81a42d71474fcc5918a7c8dae0fb21404448a5a069b3e9ae91979bc8098220298a147b9f5261ec4be028509f394c244c40e3b2f98891cbe023dd2f44d827d4d87bc044065e82cdd12b50fe44e7e27448513a9a6cde2a491041646852467e9b2741f6469f6b86f0b33ca2b4b09d2a69b3789b0f24d95a448fa24c9d6297e9624e6f0313b1313e62c8e5e21d2f2464b54b1f65f1113a1834b1f5371377b24141a79419fbbe267b889d3c89cfe4e226244f33f2969f98af7089214919f90e21456d2d153c8ad315eeef91891061278ef2ca143250a489ae711eeb313a1850ac50f748ab45687f1e49d649764449695e7b98488903989bd224b49d2bcf780a265eab152529114149fc4d321e5054f81f53e95bdd2713208588a7c993ecbd6651c27e8e4051191bdc27e4224e918989f8a895966913247ba7e232f44b4c23a34c0434b1440cde7118a874e877c8c41555b09ecab27c4fa3a8090124e81911a5c74c69d44831a7497a462b5010d4c53486b6b9fc4e966404b335da6870672b4d73f89f22a67519f5320e63fab4599ae71224519f43c8fe39859c44e2448771fcfb4b0ab6b8ab448a33e9bd22bf)
(k 9 16 0x1928510397ad63a12d77c454521489ad417f2f88b94fb3114a14a2acf142a9e3a0a75fc45ca554f12fc26e6e77a265553d5f9f41e5ae778ef559e20e63cd0c7d5fa9e2aad2424bc275922fd331d898bf25e44e4617e999bc844be261139ca5e6f9b8bb77d0421666f18a8274a5979bcb0a72389f433837c4d7648d216ba660ac5111448bf4c94a09fc86869b9233de66ab1363dd3ec9166d34285da241fc6f93a965a243554b493a5e90a46ab1aed31222354ebf728bb44cef1322b49b3ecbc57b5c9392d1365686f44d065eab10a224dec91663e827e668929e93a267d6bb4c4493248afe2a24f2d0bf2ab2f44896cbcfb151462147d7b97ea18851324dd0a652fc54420a0755609f455537429374ca265f1d5a8518d659c6c8e8a71f543919232bc7f2aa6f28224672bf8dbdc2645ad333991b5c55891059aaa15362246ba4459cccde1ae9b2466b9666f11d35966bf4c88eadaa1a256a26c42952c91394dad44c95f9c94f5562a13355429bcfb2f82c048989f2bda62457e4acd7828ef44d0522691a4ef11233f91b48ed6bf4c8790f2438871e557232aa8aafc5ae3610a799191d2b64ef11394adef05538ef1eeab09d244de2bea3c4ddef10f7448a927cfad311d8087d1bd23059988094ea327313132bf17e1e31d89a46ef1123e90a60bdd6b0d))
(br 107
(k 8 12 0x1412644cc957e7f08924a28268a262a7955868cac3e8ab68a4b4b82abc8a88ad0448c9448b45562429913248c944c96348b460abb1256481c52149492b469705578993444893f4c89968c1576274851a24ed6c4ce1a295a229430a6438a764b4b1122a4a592879415a223d32bb69c1c4952f649255f81fac54568292afcfe0d705101449013166613ac51c64a0f2a0a0a8968aad5e24a6888d15e890f637a448aa4a79a0aac48a0225efd68c157621a2ae033314a7d112416029913a0de9d17e99388a92949f87321656993ec942455610a6b27ebb4c8829f54ad169c4c8098a538c54062a485131374b92889cc4265770124254c89d7ce210e89d7cfb2524a1fe2644d4ad169890b1424541afc9457c3dcfe569289b8fb460a072ab68223c2da449392cad7f03)
(br 137
(br 62
(k 8 14 0x6395e7bd1457b151514663a0631c3da8e7e1acf209c9bd369120d5e1a259115214df010d14689b28cde910fe53d3f63a3e838dc14938e624a737b9255189fa8c49522f73d8931154352525937b59267f092a455224f254555a732be43525b5941494f6a38dafc989a260a6e43460c9446e62689831d2c93943426ca32bcc214657d5643251264d94686b044291d609379cb450615e7bc8c9c82f97c1447636305373780ad44fd2f4d87b7b84dcbc2d52560c9c5aa4a5f9052634508d27a5681d565e4352577c6c53bdce62b442905514aa14b48d0b2560a6d8ec9125afa469787f146bf258b5a0ca327eafa5e6327e3f97e4b8d828e0241d3f41b44d6106a517e97a8cf6d3)
(k 9 18 0x48afc26d0a23d22c9207051925f8af5a829cfe57976ab2fc99932d37e82bd56699643be36938fe639a626cab57a0c828a569aec4453a2147318e9d4db2440cbb3de821447923d55698ab5f91f82837a6c5d9a6ab64a464a89082a453613a892fc34d0544abc3253a9b20a4bda65f828b4c44b25052fcde9192848c14359760aa9c9c536f12fd322ac64a0a5fc6c2a65ebb078a0a8d5193a3c50a9b538891065d91b49cf1305929b5ac344c91a6483f97652a9c5fa645599269a16aa26e57e7f072661375581cbd6a34c97a7299d5444936b586835cdc8dc9c234c99e89b23657a26aa26c8f2aa89a0cbe2a0aaa247157a7f2f20e2ec4d9766f15eab97ccc8385f8ff559b885177511814350a5dd245286f48ce417e37a46ab4197c6e0b011321e2910f79189b78a9d0a3dc7f282bb2628ebc54a32497bc44054a47923410d67897e9906986a9e2a2362367b91522bf18e46ce6c992ab449c26ca31556a229c8792249d2fdfa0c264a6c88a5e828bb7899220c44a94215929b1465d95eab30d666615e51977414144d94628c734eb24bf9289b2ec1fcc741828d0577052fd32c509fd15767b88f98a2448fc0e827f14a48a8c3151a48aec244f222a92a2682af55889112a511d2a6bba5a469b4dd6a0fe991768ea3456a1457a3e4c442ce61a910991768d21536510917e88d26c1c4a31ee9b42a461a2d4a58ed644d915488b53155e93788a32ec28e024352224437a6d772f14626cab4889926c915dc7c28d062657647d22af828a30bb57a649892f86a440d75941a95a6d1))
(br 142
(br 77
(k 8 14 0xc11847129d012ec8d9015d9ac1858e18b2f47d768718a80bdc818a2a972510a556664fe4b014b5eeab0fa4c54e0fa85808406672f080b04fac710a0df2f44aecd64bc4965f03048d0b0130b1c18a614490abb4390110a4ec9446a9d46c90873dd322449d0a33dcca9914613f38a15eea786851c54a568bc43061a688bb2aaa7a929bc6e0215e5d8fb0713301908c123e3be5ef112f2cc0498931404c249501609f43051a4bd1f3bd373eb4546042965e30d04490b5524a609f647017bad480a06037ce6370d4043e93f80c95ee4844fd7701838d124a57aad038f814e7178c352515e8d8892d606d11760abaaaa2857b8a4a64236aa858dc065f05)
(k 9 16 0x8aafc86a030517ead262224829f61a2ac78956f75685565e7bc1603330ad788f11ee23e37018288da03154157e99047bdc167033e9e5a61c48da4e46c7ba3f4b2ae06795f8891f4a307d81afd920b32c9f42ee370182c944c95692897aad498a817e0ed323ef15194f0892fc0c69827c974b8d9635dc1c819465d8b323d571f82b443c4688bb80ad65e1a7312222ae62892064c5e2ad314f23140fa41c1da65a9e2d151878ab4c50c16988f5ac942256b017b8f10612a2998d8aaa7aa8a15ef011030c31b9287f28d32d182a9483853d7cd32fe4e0f753b24bf34e5e34c9287f3bd4ef731e463147bd3d3317f253442fcf13f8d1698ad63871525257b9ae96294829e22ccef4065e2590549846c05492ccc70853398eef91a64938fe24c9e215de59a9c7b8a71515560a23d5564c065e40480b242161af177ccc47829c319bebe479df5952d924060a207314057f258d8a734c53b2411e6f8090d4053253a072f10534d3248d4e415a30724a414f14c90568c7d76202f71465d8cf1f080cbe060f142cf497a670124e99c35eea7033cce3e3064e4bc47d4b5990177c8dee1831f1ee415132f81c94245392265e778819fca324abb8fb4556870f269939828405121858aab34c62825e6f44c6e0305998bb10746e030510580b4c56bc5320f744d54792363cb4c80c164a21a809649081865e6b0c2f780a256a08744c7d2d1e49784cd54a59e41f65aa583b4c47e2a52bc4405121f546305253cad4a5889378a5a8b1b8392b2ec44922ab8fc15a2af))
(k 9 14 0x7d6889f62a222d61b231234962224a234b54fd2c4465b3320a5acae1af714f3bc97b4c38c1441ad61a628a50a34be2ab507d38a1a9bc15a31b091b45063c4b50b592a4683394d618af741409e30c94fab53c536147a5ad491c34c528e9cb463616b92a24c524624687265a62660ad15dc1c779a634c918d392d2c2d4d321e46bb838c728cbb4441472555c0e3e494ef16a8320e729e28716aa34be3619255c7c0c2f132448e42b55d89994e2748592b24868fab551c1c649e247c83c8e4247c5abbd46324f120251ad410b5578bf65f1b0b583a7e4945aa8e3e3f42ed6a28d932597c0d36223231571f1254bda67896b1b1365d8e546c449a2bb698ad3145da36d17883ea47214bc51c6c1850d0c325419cb4b5ac1d5f3108556a025d9311ef017292113b4115a7289d21602f755868a144eb143450aad7883ec94395253153a4283298a30a24855da1c27ec54690aa36490124a80c8425b2f8088fa7e8340446b2446aee1aa312543602f75a9151013eb9441dca5db142226162880a264a68aac46cfa20315449251471568b4c568ad628ad68bc426c89929a218268cac83868909ee891463dc92a5b2f4d9f602b5579070bf3e86f1f6670d05da72d33c61ad11a20fa68b4c68bc61a850de5fa7a17e7d1e29986a0250428d2f8dbc5a31517e2ac20d498d9413eafd5a34cab2fe02e512d504229e4a38f82cc448fd05ee0f45787d729e468a8c47bdc818bb83cbda61366f25e891f5924350310d23c7b3786fa3c6c8d86f55c7d7f25488d1494505fa3468a3de4a4065b110a368c544485d85dc1e96445ee206bb97a264a112398db4145441cb5a2d31a2264791a32d1614c8f31556bc4929a225e7bcb51580ad54b27)))))
(br 97
(br 131
(k 8 16 0x45a7cd71ae4a88568bf46b976c509f4598e5d822cc72bc89aaa3f25435015482bd769511657976d17ea0c245ee086c6e7271458d709f35dee57a5442b45fa0c21c6728b13e33abd8a6f09b1064faa454c858e095a39c4a950c4492a62c857604fc150a9b3145793ea9047995365498abb8d8af35c2bd4a91aee4efb101478bb2427ba7d363dd52b5071057a0c6f5886f7b838cb41c6bf3982c6c4f8715dc8c2d673278688f1ee5155f2722682bf5a21768f0e247abc9f95e7ba7d8af1)
(k 9 14 0x11f0d762bdc4a8e527c3fc05eeb5054cfd1f49d8e57bec89a2a5791f75822d3ec527248a02a390144e46a97b87f1ee578cf4793afc156d789855abcc78f889ad42be26bf121245018a82c68f2d274af86bee4e8f0b15a8b1163597d8f11124aad5323ec5aa663e0de3288f58c3490c041c5522b2712b31f86a03056387f3146f24a8687f8089f42ad41fc9f1be1af17b8a3b1409513a5ac04e759af839a7425abe8f2707bc8cfe51c86c8e4e28e38c94a3a4632c34aa871196970154848d06a91473386745a7d8a995fc6c283278f85063ebb6b90d48cbe89f9189f11d8f93f37aab143f9418f9edee23ec718ed77d826c7f32837c6d2742bdc27deec5788e523e7ba548d8929c5ef431ca1f48911238a45ee454759ef254caa4395378d8a90d74751622d3e997bb14a2a2a628871fcf72bc679289526455a44929ca6290ea93d84e9cc7f29689a36af47c9d7f110d18f84e9220ca529fd37017b886a021598dc052b2712a8684964e7f80bdd6a35c12a58c35ae0a3a3d630d4058e2550116b0d57c9df6c11ae25a7123cd78f92508ec7e22c506f444e30d7b835d2a35d8a2549135da31f09f1be362451d9191d35c0df494886f6ba548eb146b9255246f48b463ef78286889323d8b1331de207b1c5ae27c38aa498a1c3152554d1e3623ca3c6d5f1f23615e912743c53a65868445233c4e29d2658a52d1b1fc50636af4ac9c5ac3da463e1ca8e859c6d23416c271928389169d1164fa6491a2295628992545552a9186bdd7efd))
(br 85
(br 107
(k 9 13 0x10d21b2711662a4e1bda7131a654a4e12737c34245a70597bdc455f626e4a2fc6f939257b8f74592349c689254891345cbda612a49d4134e272f045b16831f5d8a0ccca0c9c4bc54ccd5e25a99cbd76fb13924aa999886a033924aa997a4ef7479372bf132ec4aa26938939e492b9646eb08ecf58a23b014f45498b25919010de45b149398b259bbdc25f0d4dc47c4c7bc0666038cdd3eaf87197bde4ad310d97862a1a90cbd764bdd6fb42c4424f15688a7222fb428c5494495230d24a26ea718b2542c45ee10b251f715085456228d0e28893f57d2f898718ab15160df1f3ec5389568c8c1bd2393c346292791c4c97a3e22b2f47d1a48cfb628a09be4f115dab40de71929762fd05445165651115e5dc15a220a6f20ad12ec14a531ec8f9f9111ec8faf91f1bc8597a2c5667e222852b2346de6f97b4e2647d2524a496831312d389230d0a722e6e5058a86c45eefd)
(br 123
(k 9 15 0x24f010af86a544760a86b14869334a886abceb283132958b3913662880a943898a8721aeb44d161554294b1d11d42c354ead0a78e92115529cb597c760211d40696b53261ac111d628aaab4c52aa62c762686bf462a1a4360223ac58f901136c521a80bad3e3155e3953d08f26d13a28eb4ac344348f4d9a70109d8e93628d4a57b14244a528c49d228f808af2958b4137862a945698a870e2af12f80a1a8fbac8f91e4ce1a0e2872bd8b134588f43486bac728594050d42c749e891a6e2250197a16aa11d5165e8586a6c1655a10a5980a954f112822b4e59192f24c80c8c7798a3148f69c463a47cef0b38084ad54779a6b388cbc475de62c8c3bcc537a46697583f63b232d6af93349d3b8891309e3091142c76467b088c9e024042b52691b041953a5550b118ecbc40444c756a8f4d9052c4c118a4e5274aa8c4ad1d4991d88a3d5e2b48f57c15f0d97a4c14741898ad14713aa8892b63e304ad1ed5f4bc77a8c96c9e1a414a0c4d27479bc3bd2a568871bd1260847b4c14c8fa5bbc1bc8fa687b28c8fa0c9cb311182445d634cef3f63a47cd30adaabbc5f8ad3f9ee27234885691e913044491e3163a24f374b55b1112a5682147b4db04a3aa96624e779533b47c054b25)
(k 9 15 0x8752a22254d112a49539ac88ace54a2548d88b1546434d16088692a475314458b3306791931ab87128cc19bc942471d3b878d65110e233c8d0e4e448c566ed17e833b444994a2956a564a5445a28f0fb2d61a234b523e022469125e47a95a2c12025a84e63f252d4fb4a93912a30ccd253ed8a083246275925e92a72a5445a2a393abc2627f5691e23c3883fb255b2f8e87e872a9d5a7f938a324a899138fa6f03101889fa28c8f86728c8f819be4a7dc9d2249c93c4447d37629253ee4ea311649e4afd5795724b1f14f270ee18a4a9de3e2833913962c966e3ec4a9232593a8c28687458c518a3164a40df68797848e2a8b9b92353888a9e4ead75afc47d5e758eb24ab534626068a963aa31824551f51abc1a2a38abae6e34ceb15e6991522b2f4ddd72522644d235788ebf4c1273136989cc4c96c4425e911e55a51c55d6d14386087f21414b2d3f8f2ad0ad88a0286b0646eb5390d11525b0d5391568ab4404d18aa1ac1113565a2fd06898280a9423e1ac9a5880c5498922809630dac8c915e60d0627250873d8875188f28c4790d51c94de21c184793f976a5538ad3046995e8f14a4e50ea368c4411e5665b2586807969a3e4a6f043cb51ed110d4394aa788cec15a60a1da22946095aeb538528c10fe2dab5d6a73dc8c27aad4062a10e4753648c4421512a510a60b245697664889436028e9be4a19288c748099256a6c80a9444aed4e0932968291c4c91c548aa4a26ca59692d8ec45a229452a8c29602c15acbe4eef)))
(br 145
(br 79
(k 9 16 0x2c6362145aac5a6ef0c92368d43b1c7e921162671fe361ca7114ec92d57663c1c10e53c6dde2b58e49427a92b4cf71118afd2b5ee3c4b529cf715ac718a3c94e5aaee0e0fd8d843c45a6ef0893162256b1c3f516404c55d98f0798a94a288d628f1778ef34c3bcf73e92b1146d070b31f5ee83d1492cc5321de6388d7bc448690d46c6d0724a46cfb63925394c583cc55a1393c60e495ee6f21a991ee4160ed118a41e1a46cb141cf768d14459a25892597cc5faaf0fd9b8ad0612666ec510b0d10e26e0a5f8991f5a70120325638fd0faa88f1568ad31525345faaf05fa24c54c84cd1711568ad315fa3f64ac78f8324f1439621cd7f1b09b345624957e46c889ec9b43b4dde1faad1fa11a9988b141a65fbf5620fa62b4e232513211a5aa163629442d56222d4d392c05ee24a4056a7f14a6889b21d0aa716a46c8b16a9b53bdc469de4e4d17eabc7e98a0c590a34c94db1c14ec923512688e5324e27e88d62aee0f1d1a654901495322871524aa95690d0a95fab456951388ce2557f118f85fc442fe2277069c94fa1a7116890d0a0a9279101a0a36cf154ca1c1fc675685aac4bf1498a8b52561b678d8429e4b12fc4f5e29588a9dde4941a72524b1d4c8c956c046886490b55808852567a3bca90b21c4fad392c45eeeb0eb8684e60238b4c6293b475a6f7052c7337a6dee26da60de46c05d72f8283c9c5213443164b0d5684bdf6af1367db1c628995486b0e642a6d1a1ec214fac564bdc266ae0992151a871ca3462a4c68a710fac9af901a887f26c5f91a24a7d649ce86eb13d629a280842a6c7b9287bc045ae5e2643dcfa85abc95d6d38887d936af0c53d9337d9214db1c1a290b14de18a7d648549ac9b46bde0ed7)
(br 67
(br 131
(k 8 14 0x3dc4963a29e4f6b93d5551d4048e8b325203314345491d10a60b254a7d77b4c648c97b8649ef4b0f1a0a4b1b3f91610a30b5c77a648d916a5116304713c453d256b984fe1fc19331474caef42a6da6b32027899214a8ebbc29592b38d88dc048dab5160fa8d2b4c910a234ef3e9671d7ba9c4cd1a7d8a7cb4a7ccc99345a6139515433f6de93cbc9698245879325667f53aec449253955a11aad628c12b44352a7298abb068c3468cb55af10e22b30d1673d5687172bee4e16671314d10a98695a45830471a2c35768d1a2458ad8d8ad314d15dbc5fa296344c59c91b1a34b56bc5de12a3c5a2404e54c9ac4cc4ac94e22cc954cc6c92895688448e24aa02b34caeda6af)
(k 9 14 0x25e4948e9e2ad1052151b011824755ac95391b23e19269c467a34e0225ed392c7566f70a71114bd4ec9415ee222445931f085338c127cbca77586091588a0b1f20a2a4a71d672a648a91d96ab456b051b2f5d8b353c214c1279764950559cbda6d71122a4888d72ed32a5628649fc50c7b889257e9831f176474d76991a24a850fac164cbd362266ba3e78a64a1a363248d978f14ca6c8f846c7e3a2352f89a2c8da3efb56b1c2368daf9012543acbb82cbd1ba887dcbc86c6e4e23727698951e2a911b4bde2c50678f8c5555ee8d8aaa2cbb10144dcb5197a34888fb9788d504fb8dc9d5a4543eb948fa1a956093b098ab51a8b04699e3ebb26286a4b1b7eabc315525391531cd349c8a915888809aea93146bb4e4aeb2027583cc364e4543161a80c9d258ec6d3210d316268b14129e624764b1b7e8fb52c44d16455f6c7262455258ec6c22e2a396a213747e2a8ba188b6290d4944bd3745c54e554bac2ccc75063621a8aa64a775886c6df72756afc19d5e19da614e733dcd3a183069633abcb61ee69acc33abcd6064a028e9fd4f2719289a3a44566f708ea6566d331cf614ec93dc469923248d338c997b1c4963a80992494fd27a98a82929a31133875474c997b4d361a242933113044955a609253443c68e6788abc1f55a49457c5532bf21a3052505b1fd1b113d8854047891a2150d454f2ada1a9dd64c44d95f0d0a56395f0122a4c61a5248ad563a992028690d6391d34cc95984c95a8d57ccc2b60205fbad33012b62a7ed048aaaaa48fd98860d5460a9515476022aa65192952028ea161aa709b63830cdcb9a3ac75f83eb1cbf29c6164c9636ef))
(br 55
(k 9 16 0x101099304ee405ee164752460e33856a9447536d315a5ac9d66ef07d2548d9ee454e593ab522093a0d6a9975afc0fab126ea89de2ee4ead48898a2cfb2b4569264bd76c552b1c1edee3dc8da0e2b5013fc9c639ee8dbbcfd5282560f2709e404b177c6cbb23a1ccc116a7d8095af74d87f18223701afbdc8dc9c3f90d8d94f2748588982ef75a9c31cf78884da44e52ee5e21a80a3636394809ca344a58e7012ee0b2f2021ef018ea1b1ba8839512c76987d9772f2024063a2fd152d49586c6e4e29cc711b46bdc44489cbdcb511eec50bb3ee5e14b014744ac3480a1a27f597dc5637275687ba343de0286d449e896c6e027d84bdf6952d61b2760845b1d270bb3b84aa6cbb33c7c929a262a5ef72aa68a4a49e1a4bd2798c6dfa0e5449a24146b8092a1ac92a8a4ac6c8ea6294a269b38b4c4d92614b01068bec3cacd2a254b352ab65a2561a344a531468932b58e8992b53b2269b3edcb271126898a5684db4e724364e1a33912aad78bf60eaf056b141eebea7b4e4a1d6af2ec9b1ee7b05da36661c46714e7b759012fdef511eec517e44cbf3dc9c4d97e57b4e22176af08aa3505579ee9b0f74b42b50157b951a202eb3de0b5109b57b142bca721a8aa6cbb469f7271264d9824950544d32d397857b141fd365980e29594a6c41890b052a3954538bed5f2714a0fe3da74955986b578af53c3fc94c15744b525389822cca5ae98409130c96bf3909d3049a9494b274db4e0ed7)
(k 9 16 0xb514a202b54d90193acc254f724a68ac4ee34d273dd66ef0415116893dee19c6493dd6698fe192f70fe2546892a9917e5ed35982f88d34cfe995db5c2245698a8b52882a65ae11d6991af714f4be0292c1536c70c7838f735c4551aad3f67e202569764c5faa518e9b08d7b88d93b5e5e2d4c93ac3f60e2b45ac05eea50c92228dafb5cfe3dc31d1a0fe39a55929b04c65e939fc8ebdc3c9eec764a943c9624f50d4a83ec451aeb77a9c69911153257b899092aa5ef131f64cc9d222a43148b3dd5219d629924e575257bab4406be50ce246a4e77898c048aab552a7758ad0d359a65aebf0fd26c5ac9d662d51b136f71073f498a64eed377889a0a7e816b558ea6e5ef70f2978b12963616a9b295ee033d14f3110e31b75bbd4e05f7b905759a72f12a599fdae18a1f4c5529fc32469a24c5529ae34c325827d26446992a74dcbc34cc9528f74dbbd8e264ad0c74c8f756a4424ad34c87f56b5d7e28ad114e689f7271e2698d1495458dbbc3c480a1a8ec6c3950135e0a8ecbea212a68bc447636bf2d64e2548dafc44ad5de1c46ba5452a628918e3960e6b9f5a6991079387bbbc8a87d53886c6d2f689f727052cb64f07789074bcf72551a1ee9ca5e8dd44ef2367dc9d7ead07d2b46ba551a0c69b09503f4d9f6022ce1ab525e83a36fb93b045897e1e3073dc44b1d1611235967254349291256cc532435315388384dcbc9593bc4d368bf55e93))))
(br 79
(br 157
(k 9 16 0x6998b3724a53c0c698495331143bac8a89962a6220a9907d69ccca7868a526c7d414bf136c90c582a2b37928a709b64864a6da72511146c69c954b3781882890c566f251122955a62c45f6c7062abc96b4c96bae220855992aeb1e2bf1a634d256485fc44435a733b3a1c255920e6eb5fa9c928d37e899504d188cde36ef10d8d8eb6496a5d8518ce19d0eeb5f82548388bc43148d88bec444fd7891b3f60b4709916b252962a4541f58a8abc6221e2d17e9154145ac963737578c51925fc942b5e25fa2299125829f4494c588bed8f1f052c94d17e8fd24d1a4bd250d146886a3eaf4dc6c6898a92a3efd378ad3146290d4c91b0df0d68abde2345014344dc956a14aa76482a64a234ef2a63612b1f88bad7e1f50d051c94fa2d3014798b1d20268899c758a0a29b18a3e84e9bd1ea505f4497eeb92c45a6f70d392869c960a24ad33261a1bd372fc86a6e8083cd74a92164ad388888b1c24aeb31cf788b24494d17ec163e22ac93f43c9213dd9220262a65a71110637863aa44eb157e1ed9226498a0288a141bd1e9b07d1c6229f8b145521a79eda7258192f103638ad5784fe428aa3da7250852a5d64b58e4bd5e4b44550b3725a4352599cbda7117db5c7ba365d92515ed17e8bb5643463a93468c7125389a2af4181c51b3f8496967157a6c488951ae71928af68bf42bce22bda230b14de26652ca996b1c4b6960c3336288354abc2a4c592c0df612a5698a68a947d90d3e8fb2955a0e26f3bcfd3ed2a23efd688254718f9bd8aaf788b32ec3f89577abc988a9808ef68a956a18e7d2d43f90a8710196a3e17663cb6222367f2ecc728e4aa504e4853eb1ca314ebb29703988a5c0cf78891b3dd03236a5aee031d01e4ff25819ee4152563b5d9307)
(br 151
(k 9 15 0x20a888b586bdc31697072665494b4cc38a228d62bec1fb4b40e3e0a931606c934e223f6363c492b2486ad48d9ded34d883bc4d33ed5f310fd14e68a35261a2406a22658a345fa63136628d17ea4cde14f0d18e14af753ab4d110d7b8d15dbbde226c14b9894b80c1d363ddde7d1de83b456a16653878a955a7f10e8d1eec52361bd76ef0bb8387b0fa92a02850fa42ab58e9b648a331c22d0f0310f1b5f8c518f0d34463c0c22a7d46c9b9b90eef13626e2223c88a6e1a0a52ab11ad9ec2149988a6d8af769c74578bf1363db258e2bcc718e45d2c3d8614db260e1a2fd2344747bad892bf6966f111469522228b62b25ee494244b11864a256fd215a30d038a2c9b92862a4a731bc628858689925a712164a8b21a929eeb71169925434278f25151b1121b3f21a90a22af21a0c73388b4df6d71a634d0116a699f4494fa80afc415f617eef34e4a9522ad15192545469c145f9a6779ee415ae6f4c87b9aec912d6bbec059448995989b10ab33ebdc24499214fad79292510ad7136454853ebbda2d30e59892a3ec8aa66021f49523a7b07d549de69a664abf8886bb246bbec4548aa3516222e51cb2554afd5aeb)
(k 8 14 0xf724292c1c418e26896a69c6c7da061fb038f862aec5d9f6a3096962fb5d8b581a6caf83cc46990109b69c94699fb2b7b8c72ec3c6227ed2e3e15a7321c62a1a928c908f42b4e02c72665a8bf92bde3628c20a9b21cce51c6cf72bc6896a648d1324b5a5aee0e15af109b56a0262b2480ad4d381c7420a88c95a61520fa51c15a72595849552bf8d817e494d15192b2d88cadde52cf124abf40c789f6262e54957e4952b118fbac24b11698c511e42b4cfd1fb0d959330d39681e5626399c45f63f4116bf638c975c4422d25345fb058f8fb3f418b2b699f711818af13fada968b1eec911127f2545bee0ed7)))
(br 73
(br 151
(k 9 15 0x439d6f71eea71ca489fa0c537cec48a6c7298b4b83abc808a55393662b1c31dfa31ca5abe0e7589b24afd7bb5c3f5274a8fd49d5a628fd20e17e1a89c9da23158e19c868af68c7489a622163a49e2a52ab54ef10eb49dee2831b222eb7787bacdae494891f446c92b04fa9b6386ba346baa411139a36a563bbc1c58e60a6d4ec91034d824b27476029b7b852c6ceb7788d992ef1dea50f74287d23af760a6d4e11d80d444944a8fa96c348aa5b019d91d25b014d93143496c06360d186a4b1d394264b6358c60fac159c06972757ad429e06938e51cac521a728a50751f56b0d80c9d5e13a60c9ceb0ad1cd8a5481e67f0d93abdaefb1f624a49662c924a5ac75364744abac23e3a8684391e38c76069b7b8870c510ed18abac83925346228a9252d61a9b77892864c951262a944c8c91831d92a6d8e18a8690d68c6cfb0913951da5892a443e8e31d4d88924ae57dc1d5e0b192a2286bdcfb0e223c52d627d928869c4952a62148f63c953707092d6c31cd74b8384fe43070713451f0d25b117dabdaed31322b42b64b4b818992b6360ada7c6c63c0c86a2a2b5ca3ee4b274883f98f1b1fa62a2c588e51557798a595188b569f43e89398e7d518e556a46261e26289929dfb2b18a31dfa8b1a67e98a16a8f2029918a93ab69e3150122aada0c6c698496030d93bed5e0b6af15a0e2c77ea2c698c534d2757bedaebf)
(br 163
(k 9 14 0x1930311b3ed373f0fb8194624a40e02486629b69a3c1e24956b2747820e41d8325207014da3da6f72268d91b24a7ea37139f9030a0c9e0226c64a964b1b11b939364960a3f5e31347b1c1a682c76063dc81b4cfb93a0e3ee7e3ecf71f70320ac7107928f78892554b4d1ed70fd24a1a30d78c9dee04dd2e4b271fb0524e316227ebc6261f4c514592b4c1c522809e226d6af720252e4a52e1a7884ac044ac95a7278d858a267ba3630696264496967182a6c4a52146de2c523a35e4a8d91b78bf40e33f92a42a5868d1636d383abc7b8f1868f124ad30c5578939d6a369cae221e2af09b8eb4e0e26ceb324519117582d4b25b5798ef189bbc578a59fb1d7b9f614b929f70d28a6292d929257bc464e22c62a8c778c762a4f1118e555de1cca30c71ccaf2d51e51d2e4f2508f92932518a33d87324aa32be5624b552ab3115ad745bf62618ec523a93a1c34e4a3f62640438c964e911a67e98a3f4c549e9e3f4c5a08c52832792abe36bf)
(k 9 15 0x10304951d2f8dec93ee06a711e9b89b3786f82887294939bd921fc475014da3da6f70a7314de193251827d0f152b14fe1a7391e2495a71d14e226a53eb251ec704da3e061a3037ea0e1fc3f98f2529c2a262d3e067ba0e23e4e6f6484fd2792a3c4fd4e673adf611d3f43dc96066f0254f725346067f0164b7252a6067da3da6d71e23144fe4ad38d8fd0d392a22fb6b848a031b23692ad4688d156bc5ee24ab528c2d6021eef186859ad64b1b07923ca39283cd5c5a8f32586bee4e1a2fd21c18b397e9bc30696405254364eb514b15aa9968ac9af0d93bec869a23f6aa434d131672264629fad13ec9390d7e98a6f56bc60eaf24a23a9cabc918d90310e2b52218aaf59c6e6e164c9394ad1464c95a92a4488a36af7b8c510358b4c5895f111112824ca4b033f9133ed5ead6b901434ad21a1466f1af0d7da0725101a088792c6c39602868873de4b1193afc406363dc9ba5aaf838eb0ce5052543c6c7ba9c8693d44e4ac7648eb46c7e89988886ad4d18d86896a5b12d68c6e0eaf18ac77890d1ef1325a638af939257bc442451d4c87d07d2cabc9156c6d7e4343452593c445f868d1562202874ac6da6ef)))
(br 67
(br 157
(br 100
(k 8 13 0x9b09b2a61a62c7c59bbc6397620eef598c7518a530462a8c7797e6b98eada09bc8d9036b889a1aad6397e21a8890d8dbbc8189b3fc1d667d17615f83c0c69acdae244ad23ea95f927146610c14d94a11f1b549f58e0c1938c152c618d9117584a94b2769accbf0c15691346d4ac777c946b8ad5f851c9492ab58efb1ae0a596aec5d9531b0a992c0c23e4a8687f9e8e597c9e0e4f48eab452a0b0102c8a33799495afc35ee14b270fe4a87f52c6c8e92a4451d52bdddea7)
(k 9 17 0x81b5c2be36f70fd579766bc7c3f55f070c73e87ec7c57c1da2f11ee5784dc6dded30af568af83bec49e4a47c31d438a8fb86c9c9298f1b56afc5d9ca6b8a72bd060ad579f444d1f57b45e211ea91aeb328c89a36af6992511346d279294ead5f88fa8c15f278aa3ead03cc9d5f077d9742be3e15e5dc7cce40cef47cf710d9c9fa34e4b2747857c9c3ed671f206f7518868a389b4c2555e44c915197644d5af112786bee5e2ccf712a56966af15ac70b356afca78d83f946b32367da9c3f60a2544aab4c578abe0e6f18e16707206d74787e8d792b1e3e4951b23efd0d17ec1d5e0639ee8f28d8b2523efd18f1b14657c1cde3bcbb18a44d0356b1c236954c91324efd41da2af78847b5c4951ec7236af0fd49626ef698d747c81c1df622693c9421aa9638a2aa493ace4b1b5fd1c629223dd07808f741da24951f096c9d5f077d91d2549c9fac51fa7d90722a7d3ecf23f5154cab415b2f41d5ed17883064a68c0c3158e305af151a2629255486b9cb2f0c735cef60c94fb131253158e475df1b69a944543bcaf3e8c70f2af4cd555a31c4aabc7bcce1a0c34118f33628a735c8f854a068f6bb1c8a901075aaab552152ad62abdf60808a9aac96069b1034d966d71361136285b2a64a993ed1ec724eaf101316824b4af6884dbdca3a5e26d832792bbda61f63eaa4a70fa49c4ec0e4a2bdf68f1273bd222a4fa3ad2740e4a2bd4e152eb2bdf6ad28a4a83cc9c3c93a404d769c0e4a31c93b4d1b629253141e4d346e5e8fd54939a7018aa657f11))
(br 100
(k 8 15 0xc128cad0853054a5995a518c11ae4dab6826f077b4d3626ceb599f4518d635cef31d363bdd65dc946bbec5da9c598d34d8c735cbf45869b5cbf1d6ef928d77d893a54e526d4e13651984598d71ae215ded34d9f4a714e5f9aefb19e0c4555a388639a69b1ee8b2ee9e0d359bdc80b1c4db5c8ebbe6618e6b0d363a2c698d377890b4dae07d52b048963a6c2cdde5fbac44aee4a3dc93a069b2ed4e1d6445a6d77dd4c6b8929de5b63829566495366118e8b077aa536599f5a62b489aa57e1fd2724e8dbbc6b8ef52d84778fe5908b8dafc9b538a71d6bf35df67b)
(br 82
(k 7 11 0x314488d76889b80880a644ca6cc53f4c66f127579aefb18e489762ab150efaac743f4ef37a441f4eb3ed5e5d94e7956bc426c60bac30982750f72ce223dcc760b5e4a3f43ec7b4897725448912ec89a2ad74a892c451d2ec308fb2ee22d762849e5a89a4452e0e77c7459b5da2d3)
(k 9 17 0x8b3455e53976f1116bf0fa41e4a44da2d317e6bbec7597614e519fa8b26cbb468a72d8eb18a5694ebb7888b3ad7e41da61770d7dd4c478a7345fa2bcbb29de217725176d1698eb5f8bf21ad77d98c6b9fa628bb1fa22d8a254b6af7885db5df63eceb0f71b5f85995f0746c3c5055486357947136982548aab4b6af0b6bb1ae57bec8d8af7d9032bc3155257a2ca77e91322a92bad1b236fb56afc759ae4e8bf2ed52244e5518bb39483d4d5ed3ac9747589b3acbb69857c6c9b3acbb7890d15f1b40df63ac578eb51b4c8e92246c9b56976f124e81a36fbac91b237310bb6997e7dc9c999f6d70af29e364dc4c35cbf20a72abd32eb15a274af69857a44bb23649e96ad788a735df7591d62bd1b3acbb7891346da646cd7137131165d8bb4dc7435cc54cbae0a2fcd77dd1cc616641478c1d5e6b15e598af789a65fa2c6b9e221a8ebbcd769a6c6ba2629de269aec454d33c47bc15323dd46eb107579ae75beea66f176089b1cf73bca78e9d755568af2ec7ba365da9e1a2bc898debb62862abc2a7335d9d6d77d852e4a68c745dc4c86891928b30850b26592a6e3a1362449959c95d6f70d13d9d62644cbad661a31d0eb929a2754dbbc1d51d4db1c598f73ed362a69b0e2bb54b5c2ecfb3ae4a2365d8fa8f8987298a631f75338abda604c93b1d2bcd640d174b24e898e598c6c6bbec7d943458aaa03150ef34cbb254cbac494d6459f63ed2505d92a65d75311da584062a52e4a9975892ab4d77d98c939f62831313253c763624a912868b2c4a9759ed7f11))))
(k 9 15 0x12709113a5491d4c56ac94db4c69aec1a280a956a0fe62a95922cc223258ea6c16681c75368f69bdc528eb49d073dcde1273dd4a4dacd9228cb326c49d4a2443e92792b25368f69bbc146ef22aad788609cc8b648473ec1cc7f2c95a23aef339bc3ed468181ce4e9577b2536345011360598ec05eeb515af120249e0e4d84ee4b271fc1845988a3af72eddec93ed4aa71e26488f6982451d92b4caf87d1df2569b25364042447956bc412780a4a8908953916ad3f95211153c744ce765dc95de4db243264a10764c95121d58ad352b1c528c531c4dbdceb378b31d69b08d7ba9d92222eb29df623c52aec839258894925413cdb2552a6c49622868f74b4bb83acda6d71a6192a74593f55d27115569caa751853e374731c8d8aaa833f519a628c77abc4c4c50d3e9154ca4a0de64c35f727488b12a454a2a456aead18a254910ef11326ae23492aa4d33bca08c94760ac5a3915494b593a8dd62c408d88bac315d71545ab5aebf))))))))
(br 130
(br 91
(br 117
(br 151
(k 9 17 0x11a44859a044ea254a35d2248cab1bc5493a4f55548afc27e9aa16aa214d6554de9b2ce6613e9f8a8c74a5448555f9ac469213797ed70855f915274851ccdeb34c89f1ac4fb5c4fd0a23a854d53f38a6c8d89d09f375295110b498ea256a27e9b17627b3f4850a54b249584f926428714dd7d239fad49595513f4f0bba885d906aa9990885136bb9f9bcfb0107181a3a26c9a92ba2a3a9913644ad495a7e7d9182a4a5274b22d5396b8b5265768914913b3f8086f48d769b89ba44d94a2fd222949113a1c523333789129438922a30de4849274a6cfa12183d2c81cdc9fc8c5d8bb2451a23a90d2c818ef3723b23649fc51afc81921839615043eadb21958a8c0ca8a833f899bd32c5080a15364f891cf55550cc54884f5554ec04911229f10219cd71664aeaa9f4489b1e29f4689f8d41aabeb6b5cc548d04de28c296d757a4c5756d0df39958af999134454b1be829122290a6625690d2e8252c73121a59ad1a10388965615f891cfc39a2b2b484de9f3eae450cc52cd222265da465a27c314a5acea31d7b90113ef79a8b358541958b33142156729091a458a16662a44e235c42ca4815c8fb612962e47d5487d5dd04c088123a891f4558fa1eec537a449e1f5521367d5dd4454647019f84fa249b3146b9766481bcbf34eaa6d2ed3e7d2026b93eb9908c5585412aeb189f2e43e94a55a24f22e48927d3b111366289f09ba199cfa5cc8452888a24c5488890e64493e718e84d93e27d226713e793ed460725)
(br 131
(k 9 13 0x23459880c74c924426e82630e5a09018eacebe6f1254848d1131d9b967091a0ace9e264a711d4cd9c46e82202a78eacebe7f1360fa4dcb45cc86ce26d473b86293737037a6c936bd1c44cee3a59c25921b59dd1aaf080923251be764b529af9294851a13d78a731b1e3291012eed7211ae9087d276858085f1fc7b1363d9f4629bd2325b285d8d36bc941be4b3b0b34de3690826cfa59a44d7136bb92db4809ae5d87d315018dd7e821d341296ad9af251222d60226501112e9a0d7c4e58a3a42fb147498a6fa083fa14599be033b0f25a90a26c859b831a6c8694192a4c49682909fe962cda61664dd2c62984869668537dae3b3f13f3e96a475214944365a8e8d71fe4b3ba58a5db4122712269236842d250d9ececde434235724496a2245c9d2869e4389fd4e4048ad05113ecb40f2e9a088d9bd2d0fe5d90b3f80c745c87186ca6be9f)
(k 9 15 0xb922451a643ea4a9111219d3244c629731b4e8519671b48d04146916285c9ae021573f74a343a5254e874a04809d2892ad4e4c862c6d471d1214ad3e4767e505219b8a8a833f9283fa065dd7c5f846a727757d1caea7211a4c87b4eba68215e9317e7b92cfe2617eb307b92cfc0de9f598435123ea7cd6274a4a7cf74f01ec851ce0292a7da64943dd3c4dabcde092a4492a14f62e4929c4929f4e69f5fd1c34c599be9e2657e18c9b1ee7f6b8d8276574f0b529ecb3f17e5792b9b874a232ba78e99fa344ca4a5f9393a501af901202404e29c87f74a9ca8a02990811c6a3259fc749ca7e1cd3f5387107d9c8859fc056a039c454e444e30d0e2e90613d8d639ae4454489843ea14f63593539c069e44551085acac2ae9c45c8fa38d3c649690b53089f610c227d748538cfe4a9f91b5c4851d8088e8850de914fce456d454fc461a1227b47486a42ada7e4a15e5b29227e1b5f12553c9faa89f869bc14e731eece5987d4050d2b7254fafe361114fae416a23a7353932bfb383fd0e7e1fd3f010919f93f8e93f25919210fa628a786ce4379a656c8e9227f5fc94908398f6bf8d8af13f4b34c3d9721ed8a6f0734f8913d91d27eb6bf92d1c5a901538bf4749f92c8e56f7)))
(br 107
(k 9 15 0x504c33f3f51502d672a5aae7e09368bf62b1327227e2a11a5b2728aa0e7e20c8ad8d364752f03e913469868224da32da5c1c4fc9ca429fd6e0e1075cc944c87b4544ed22b38fa0ed17eb4c48e5e295fa4be2a1572f3a67e4fcfd8f8d113f9296aa524a4056a9b141345fa909014867e9983aec4fd494c881222b9538294c2c52e64a4ad374bc9bcfc505324fc1c2254e20d362bc852453f15073449324bc9f428d348acda24ec2644cacd7e45441a955e22aaf1cd3f3713a24a68a153e16abf39830c1c892955f470fe57a2a274999194a1ac919cc9b13a7b2787b22b3b22a0a35150ce7234fd3c5d813c9f42d3e468a85aaed4a26541345672f0631ad125289f244f6132529fcaf2fc24532d30fa52ad67229c4d9a2af2444f94a4dad62a0d14d94e4f2fc9ba3a16e761326b14a5b919fc4c87b4fb4d0a2644cc842648946cdd773f80c6c44e82504d14e63a0d18ea951e119a0c6d2b4f8832340729f4dea5454ff5f2368a94159afc8a84dcec9e12cfe9f9b87b26ca89a213a3cba682a54563e3a48edac52e32b5a9c389d2b503dae6c20fb5fa8c944e4fa5ca4a16c9b13a7b2edd3411324d8831ec9b74b467f03)
(br 137
(k 9 15 0x2371d0d63e8fd62c5463c8c3e98a26c7d294629727887d74cec235372363cfc51891698d15d9294d515818912ecc99f868a44629a2bb468e917268a446889bcfdd2bba0827ec5a89e25255968bf4918a0984acbc4bb9fba63b1f05c8fa489fe36245a64cc6f122ab34d7631c910a97498a3eaec31e664ae37011468d86f11262aad7623c7d698d363d6d4a544d13c52b1720de5a9569d5283894aa32cc041c437a74f61466f4d90117280d052534556910894d922224d33e829489809bcd32aec6bb202488fac99f891136c71a278b4c4b6ae9faee46282c5344628c52eda2f1057cf6562bc1bcab2355f639a8b923c468b19bd767d06f3e993559fc062b2f2be554afba54622496c04e94bd76404246028f2e5a62e4f10d64786b23d37011365dba55e236a32ced30fa48a5ebb0d65dabda24bc57a5e3a5329b1d2b923a35857a0d364bd775d639250479eda65dc74519a6137412347b5dd7c4191a4063a4e4f14748ec053a1e3390f62bd1b01474e228d1d64cec28e02648a334cf6405365dcbe7f07)
(br 142
(k 9 17 0x22b01202224b35fcdc167496885467ad1435e22a27d224399128a966710294892ccdf555466627f5514b49167515382ca956a8509b294b3a481de46a50e6b3a8a66032f13d4342244db46a32597c0c505720812658a5253f2669fc0e4b511669f93fa8ab234c69c5457cfe92d17e85dccc1867f4113f5784dcfd76d1748b32b2979c47e90a528deb90912bc9b38972978b97eb442ecaf9fba5e31f27e6297248857a242773f37b168210e4fd1b48a8c48b4c4c89f48aec8d976af688bb18e28c9b4ee7e4fcc72be9615e9fa0d762ecc705ba5abc4d95f3f30d0452d5e2bd76d1748a334cc709b579a6612ec31caf26cc24282655f434fd772108f1f67e69826e7ebb176af34e860af28d3242cfe77150de2451e1c485b889b09baa8fa6f1769f10a5da3eb648c2ce6e53c87af837a6677152ec4393fa7a76853fc6e03071125c8898087b314b921a9b14e62c8c90aa280a2453acce21c489071a8a427d23286a9c4494a48566b9026cabaacce7e0fb3f2cea301428a8b142cea3014c859ae42cd733d10e4d878a64a759c3453873246854485b528bf59c06360be912069f9c478ae42e4910b33e9c66626c4da054f192b646c894c844d6e662cc8953c36725252b2e4a08b353c65fa236a5936a7244ad98a5cc8452e324ec1ec9b4ecdf5b629734124616e764fc266775d3093f42c060e17ec510762899599c44fe0e3d842afd667d059a8cb21564dacd2316b3f3888fa36b348c4cd670d0b6559373f0ab17f5f998ab978bf17c9b9fc0d235120e5988fc1cb3a5836a443e9867e1cc479674b9583e9675f47c488913e9724dcfe07412664ce5609ba8a167e15648c40aad373faec064af7)
(br 92
(k 9 14 0x10723e83bdc8f91b47c4895f2b237077b83090f1f749f447d22137071231f78848d0af1055bc5418fa44c23a4749851109f7ba44fb3309587b26d3e72cbe0628e0e3949f14a919672b7ba9c0f69184d7ea441bd22469e29f8f83d95e9114657a7e0e294af13659a4416679a5879918a541c1f55f2337a7deed10b31018aa349f9b89fa44a095568a7ce508ad55a2909559fc065e14e92a7d3f2569289f52ad29f93d8acbe0615578a444bde29f3949793f251cb4115907f59a7ef1488a3112af1fd3ed18f92b2450127c8087d1e48d0d135a2289272404712764a514fc8c4048fb965e224794fa95ee31d3f0611be924947d23e26d8a3e9be7e4fc97abda29109fc955db0a2213937bde824cde228caf3dda29f0f72beba46459c967f0107ba369fc054e1e49c9d26fa0b960f3b15f8aa4627c2c8d66f0f67d638f13952b121aa84494a731a22c8fa7b14a6bb3c065e4442cd222353ed11331f65672ba44893e2aa9f91bb8a469f378b30b348d2246a7da2f18f8c70d3308de68863a7e6f345e29113b1e31b3f837c6c9b578629d26f1f58e9f23613e7d9087d6387b4ee7f010b61bc41a7e36102489bd36e583862caca0cfc8fa563942d9572b97a9447e8216cd314eab97acc3787f1be362cd3f404e52d8729674fd226f4dc1def4f)
(k 9 14 0x518fe638b30798c8fe5b9fc1c928ab80bdc9f906959cb1f0b32ec404e58d9fcc71e2808a311e4896c809bc83a0cfe0e314d110323d232524648cfe55c05ee3943796a68d249f97725176838f9ec7b87ba0725314d14886f2d43c95637b14186824ae22891d2a75d840d4ee97285d9473f1a259cb31be929fc6cf780cbc7b9253dd123c5032b692bdc836283cc0dd227e6f23628cb39fc1c37bde0227e8fa8d1b34cb1bdda29f1150e33f2ee5562a294899fc065e0fae9225230e59787ea253ea51a3158f92513e97c0418a49501449ac9b4fc8dee2447d13f3e9fc0de9b489ca3449f9e5772f1ca464c54888f1f48aa333f80a345d88d628389bc379f5361a26b2349b92f465366f4483e9a31941a7e0e07183c347d0bb0e29b20e0ee905dc1dd20de9f7ba242ec7ea44488fa9194a26cd326ebb44a7e3e0714fc8dee2444caec38a46226768d94b419769f83b468aaf))))))
(br 131
(br 97
(br 126
(k 8 13 0x13b3c47492b4113e0b933a6c3c471629728b878c52329508594a72b97b91909f13e83a2a72e91629528a2149d22e72b9638713a448887ca51d4e4e2c509c9c5229557d4c2be9d9be72037a7caf94d8449ae31948848a542bcf211e9137b1430952e9a0883464879f69cae456d3b9c9bd6215e4fb14e978cfc2a4bb7489f254c22b29f13a4950ad738857a4c6bc941bd3eb90af4188b3dcaf37a552213f1b23687ae5e34914e4793e14e4793f1b878d72443c91b3ed0a9f7b8b11063c48538a7d1629c9f5d88e976991769524648c933c9061e27137a455ed1)
(br 98
(k 7 9 0x2a44588b879768f037a2dee5db5c889ee0e2f14e8919e271459115d8f715b749374cd3f1597ba7f5b38a2cde9f0955d8f11bd3e479111bc37a7c7886f75c3c3acdf1d048cec26e9fd6522eb37ce4e2af)
(k 9 17 0xa70f29f13eeb093428d743c3453d42a7cf25a99c4050f5396c479ae27a852d53e8b23a4051fae91d4059a9c901091b44b69178abc2154e23d1f5792147c2eda2854f8116b17b88b8797687176a71ee8d916215769f12a80895404e2af9185da1e4ea1c8f176a70857b915334857588aae516405769f04a912bb869d280abe221ae4fbdd0f22c80962af4988f10aa709fa64855d842cfdd61a2851c6369f08f4e8eb1d238b1d4e10aa70f1388d142a7eb26f0e287845a6427da2857b8912c4f16388da6577231ee27dd64585ca14f13a58e93afa344f891334de4cccd1294cc436d71b33bc61e1c438b5c910878790f6b93e857b837a1e711d26110f88a1480b344fd1b4f88787bc5162427b9844889ba1ef788a4285202cd2024dd214f92187bc58e10aa5243115d9231ae16b0133c3c25f0f338919c421e1e6ba149e2d53ef709f9b9013c61e1ee5aa7e468b27e7889f23e0227d3f74aee861c48535c48a0240491a36f14f9ae8b2364291e494f114ae99faec24452d063624c7174838c8e024b52378b1c4e9222445f2469f4c84f27c9308093c5aa7e9323122434d7459bce224486bc50af7afa6c10d428fa2ed013293f47c34c3c80d7d069b6388325f011d263a7ebb18e21af14d886d7e365d93f75c3d4e1f4419c446906e910174a255e24c4497311126b513248c4595e63c44e2444eb22d0a834faa41bd1e23d764cd8e27c9d939afa3e362669d9238d9c55e454c72ec57d23a293f6bc6df62bd3922252aec3893935cbb5889f2eda31b7489fce49786f9fb34a909b275ae8e93f9c9524e491c759a711221226895388d153e272b18e88b294931f69f24a4bd434fce29b6ba15ef19)))
(br 79
(br 145
(k 8 13 0x7f23672aec4a98ac70ce2764da9cfe3ece91d34f458fd0e9459f65f26cae9cb3b0f6394e23c5fb4f63ae4346864d98a7e8fd878b52327e936a77b87eae490b144b60290a6d8e15f8dc05771d2021a2f7139495522aa3ea6d0b01af868c6c46aec68bde862931b136f78c863966b90bb8cb45facd1391393e9f745476322d47d9e6861a22ecb580d0d323ec992c4f128a20e72549e271095a29e2d17eabc23620cd1a59c55e0c91c64a4ca6cfb6385aa6c4056a7d8279c5a3431393889b42c649089168b15eed7)
(br 157
(k 9 16 0x14112a5ca6e4c8eb53c44335eed11117b9d68da2a7114e68933455f71913253863d2d157d88f95d92d6457a4da2fd15e518d15d880c543c8d638a7e868a31fcbb68c6c3a6822ede22eda27dc7eb211b74d0475a9cd11d6fb498c72ec68a5af714eeb1767591c254b98f95d4365e3950d3465a8cd2c8a9cb37038a6c935790d75bee228d1664788515e714d8eb1d6fb3d82c4fa3cabceb498e93c5010fed152ad4345ae2154a51849d050144488aa5d6173413c41f4e95c9ae9317311638fd2a45d14a2ea227ea8c549fa2d4d18cab23f468c6526466227157a0c7588aa32fb48862bdceb8883eb15e23dc7b9338dd242a62a2ee3a2eca9929258ccfe02c91ee173116389d21471759460e233bdc789291b6be2249915d889c5ee7f0aca2280d2ccd3c5325850107b1111d4960288d2cf138abd3628c854e42454657a03150b96395e2be03331a21fca313f344e2af80c6e321d34b15f334e46395f15222574c22ba9fc9672f70fe4dcb9638951c48d22a7d57bc58a3a48a9413c6374913348962a0c642c57266923251463f8488e2215a2d77b8832448d12268a249ca2a789c55e530af74891629b5fa6f)
(k 9 14 0x14b3ec3d936b90994db347ba96d724a908a5c86daeb1f6079a5d3d720c7ada6e3a52c7dabc9f9f6a5a2dae10b4b57ca975a4c7e9193a5013456a56cfb26ceb37a943a4bb234fba18fb0f74f5c8bb0de9b0de7b66810a8b7dbddae07dadba452ccd378a90f34b0f3435cc85d7111014d85d937018e8c76b8808f67125a267014967e33a6ca975b2446cce1f438bed165189b22c3f5174b07b4388b215371b1fabb8e83d8971b11a7ea2c8d9167ba6c345fabb6681be669b0f2bb1013791d38952628494d18e9c4e98cd2c7e88b2643ea9e934689b5a8345d31923e749a2fd418cd46466bf4df1b578fb10637871345fa7d88d3f43090afb9f94b2146f7ba2c8d919a5abdae0f7293249e9e41c5219f916578935a89127a80a4a8512a92aed92043476613353235c4f12557d2ce36d37a6c94a4221b2924343259293ed3348445a827da67111bcc61c55f49a344a5255a906a975d1c3a51631df631d3613645c3c7d936c7a788b1ee19291296964b29652992870e2748e987893294c963a6e3a232549ec3787bc64fd2590e8b1e280901339164441f602c963a6d9a31452a223f4e941838ae489314de3a519316968b16a3787756511095789fa6f4c9112d4831e28c9fa6f38a6c2a6428a84cc8494a3e90d64a50b3144e311a2bed5e2e44991a7120d21038a2dfaa58a5c85f6af119316427eb1c0e245c7e960e32923262c85f6f76b9110578af3890b2107157c969610b2915e9fc944590b217d88891138ca49f91657c9480a4288cbe1e4a52fafa6c24d4ea92228e88a9e4b5324a2a2afb9485cc44429e4c990d0dd753)))
(br 73
(k 9 13 0x46c9b1014db4e3a8f22644c9fae54653d131fb1d8d88b4743955245c4e1e43438cfc5b67e2c56a9b1ca3ed0d9faa5d6a71a6d71d63ae4234cfd928d350c4da36fda0862bac27a6c35d8a35da63a4718cd2e3a46c3c5d68d9bc30a6c4465a90a334b468d352c8b0fa1fa8347a1a74c6c5483eae5a6eb58abc26e3a2a6339161fa8b899433f63b0f5383f8fd37ae421efd315171311dafa1e9b638afb1c494d17ba9ed329621499495370f6b8a2d0c94a72a2bf453d13514e28d226264fda2ac42731b232a1d2ce23f5331d57c8c1fceb6b84951d9fbdc4393f5ca8c9f952eb5383e9321f42554a99af9fc192a535ebe8f1ae23a729af5f23a62cfd723154a6f6387ec9420d8e4d8f152d0e31448bf49fc64de1226bb14438de22522fd22d04a398e46696296991c4c54642bac5489a2fd37c748e9528a9e22a4f152e8e28c8c9c4629fb5d0e3153c4de8d0e278952a19fa1faa91fb398cac55f3b07da1c9b7b91d6991d44c52cfb5ca8c22e270f072d3d3b5c93b10a9b8ebdd4e2448989531676a50629bcd3a78c58991d39676b92768991a44cf1649a69b6388ea6c52e921c51950e7f0128a8e88096c80d8e767d99ca5889202a0a225b9d9197db94234e228a8e9c69618a6f07d5c9666896e761c4994d9f6915789b136f722cd3162464fd1370152b1c34d3616e760d138c65013a6960a5d0ce269985f6af6b8d313669b5c6b9222446b92271a59520de7d99c3eec2d71294e4e29162925254b927e494c67169abdd72f)
(br 145
(k 9 12 0x878997b8b5265a6d72362545aa6c99215a6b3066a757252b1c5c99a4747db353b44e327e84e932f72a64c9fc674da9c6b8952448e9e29911d8088ec05329b6991d08d476034b15334963390834e93646b36321c4d124468b344c8ce45a773918a68bc5faaf23a202856b834879a2a3af71252663a2644da15aed3598fb1a6995d842a6c4da367f11d42966f7074a36023a474c4c38c761e8b1322350abb538fb34420295358489bc489e424501a18914758a8d458a97d9c41769534501a1901699fa9957a1c24a873356643c5ecde405215abdc80b4c8d9191fdee2748516a92ce5a6b30d35a94a4caedae0b9242526031d3fc6c4059a2035f8ebdcaf8cd44e5ebb0b1458a9a6d4f668fd8e85b2ec8b89c3d4e1455288ea02853353a3f51d4069eb91aebb1fa464fd5153b1fb4f5c9492aa86d143fcec7ed3d9aa7099ddd1d878fda78a746c4b67a47672a2b4ebe97a6d8e7b)
(k 9 15 0x8e89b13680b356622264c4ccd5da3c1bda6444c93dc7d8c95a95337bac338b527b4d36264a55db5c1924a98b3b52901668b5a229d2949da8d720d352a3dae234d3202c94db1c5d8c72ee763949dcfcc743d722ec325ef4f11d404c97b9013267f3b668729933f2ec549fb0f8981bd473f31c7d8def73250f4da9c4d9762ec9bb389b2ef1e1d679296d35985d946651e4688fb34566d3528bb28ca71d67dacd921dc429926b8d769a6c514ebb3aec5d872a9cf23154b43c35dee86c451a122af378d72eda68b14b3ed5e1e48eb25761e4c97b89b315d62e4a49a2215eed74749292521692eb69aced629c7dacc59b4c43d4e5d9662cda7110ca222b33c88b2cda6a50ee3ed66c93d87b8389d27db9516a7296b31f6d30e5091389331da5abc3a55e6b8812963abb1761e46f34d661a6953155eeb3186bb4ca304d9fa8b878c93edee215150fb4b3eda6242c524ad375acc22e6644e1e475eea70d611a379c4e5458a2b95f621e7dd0c0ce48acd2ad31393387148b15d6afa98f70e5279d64350125ee5325ee3447591d7bd4cfea70fe1f4a7146d127aec11926e967da3c6f519d60c5648f28f5d87d1bcd11018d9d6a73facc3f5194197626468aec748fb345fa234b150472becd18ca0ece18a6f18a4a874a1a9953aec8c9fa833181bcd6914748cb944494a4e5158c899871176c6fb2b2d17ea0ea652c789d6465f652e3a464c55d9e43463a809ca6f59abe7687)))))
(br 107
(br 116
(k 9 15 0x25efd09f9786f25f3529c4e5353fa7d871b40c4754e47536475570f106a598e4593551e0626e4ed0441b4420e8e6d8d8d12ec97a2c105165dc7caca3b0f558a1a2cbb44c2325d0e33544c6d862ed1340c5d156810809858e26aa72ac9f45a0671081a0d3e55a74f73f15e9f8af25ebb7e87eabcbb8f85dcbc9ba228088568a7c3f88b111404d1bb9fe6e2db0e3608ba0bf42d5372f878bb1fc458fe68a82931164fd1b3f9371bc9b8fe7988a7e06a515e2fc3c8fe9f9d89f344a09a2fd2d44cafc688c68c941345fa21b014d9be5e10afd0d137a22444d1529fc3991627c95294ff370f25fcfc214de5fcbd8619c689fc3797e8710a1c4f23fa7c4f91b464df4781892a3a852868b29249a2220440d04d17e8ada966f4dcbe1eb30bf8d8af0de3fc0d0f4992b494428830e2bfa3c6d3e26f354fc4a442c9536088a153725476870f558af46c55822d57139a9c42d5564fa344043796b491533796b2587a6e5eeb13696859919538b54dcbc31e9e6f1862cc10a7b539665258751a79fc21d3abf27e1c4850e21447142d469e4e492a1492c6535638a7b94d1149a79a3514653539a7e3629c21e36215393d9575107b538b552d662154b4988555d0c2ac6fa591d494b59c90108daca3b43069808a2494e35110ed142a6e1e09a9cd3e9909d559514f88527537250de398a1c3c8da7c4f8f73f4284f4fc4d4e69fa7cfea714e1c48d558a184f25e73a89c53e19c3bc3c388f64f2bea7a5e6f07d588acc04c246ce538a7d36b57586327e7f16a21e9f9ed4e61a9497a7e30cfe9527e43d3f187513fa6447d8625f1b25e6737a6d7723)
(br 126
(k 9 15 0x8dd0437a4487a361c4919f9ec97a362646f122c38facc979f61bc478bac33ed2234cc2a50fb9d88786f5ae369161c545991347cfb5584fd24672268f9ec8abec59b0d2211538a7c8faac28e9f8d8449c47b89a9c8abec8d8599c63ec3b0852cbc97aac9f2064be264bcab2369f95a9c52a2afb16646e2ac388ae425e8b3ed5624c8f9f69f1728e913a09f6ab126c39f822e5e7dabc7da7c7daacc38a88b30c2ac5ca931f44d1646cf7619157d9ec5d8c70debb978c740d261fc8b2ed869952b144bd3744d4a8a88985994b538faac8fa2251d1138a7c528717b8ab296272f14a3292b4dcb6a272f44d05162e495a0689276558a0c6cf797a044bd6622681a4e7e71538a3cad3b0af9d8cd21556244499c53f3f2daae827c42a4eda719fcbdf624c48c542e49f9c6364bdeeb30798888323d22a561c6420491629534752f30c48845c7502ab1229f3889f2ac8108155d04b0a3a489729d08b27d7e4993520481a4ea2713d82ecf64a9842ec5d9ecf79788b2ecaf0c53d91ef755a0421c5b13d034784f9ec4f98681a3d8a9152843cb99785cbdd568110fa98d323e87aad729112613e61c7c2fd871bb095321e8db0c4d5ee87cbea27159c944ec5d9172f5385dc4c0debb96c3d5629c3dd035395e9314ec323e4ee36236fb20c8f9f68db4cf69f0f644c9ac3c33c7eba226d311e8ba58af2268fa2d9aab9f81e586236459e65ea725eaf071255a62bcd37d89a95588ced2f8da7c488a491eaf0d33dc7e765051997aae2a1a71f0bb10ad38f8911e4858dcec7ba362661ec32824089927e22498bb10a4cc6c4d9330f37888a6437a6c4890a9f69cbc1254b6b29187aad66d1)
(br 136
(k 9 17 0x93818c37ba9c4be1e10b2f7baac4e4858d91b122458d342cbdee46d2b81a7c8d92b1ee81a1f53498c52367ba6cd397887aed863dd0f09b8795b7bcbc1372f7b87dc649dc9606101224c697bec9bb46369f04dcbc4f94e3f937777bb0d0a3ec61c6c97c3c8d9392028cb34638d34f917770d3428ab45d6e5ef712634d3f03478fb06f9789f4bdf71b25f0f14f9d818a8b34df7474fc0c26cc50fab7b4e4a87853cdec38d869a7cc32ae3e34cc72868b08b9a88bae919406a769136345a622d8b5b97bdcf6a509fa390d26e5e30c38833d4d372f87a0643c619571f0bf61c6c3191b0f645d6ce24d95b5583450a4cd6da72f7bacc1369acbc69c6e0240d1b0c746d3f377dc543444f8af27ea34f8d8345a73d2a6132d3234c3acd0e1e25ac725e5f95e2153f1b7d829c9563945294ff5d18a53ce49289f68b3480869c067230caea7c68d14e63459a992729287d2e4d19e91f2fca19a68da7e761f7554f4a9c642cebe464d34fb468a857bc8c163234388d1a6b149892a470f558b324c3ed259a92569aac50d534864a9b978abcac86a4a273014968723135a3a9f1b11b3ee0292cbd3e2944964697a6c07110a9ba9c961e172fb1224a8854dc943891a2e5a68b97aac40d5f37895c8e1e48c95d7cfea724a116711fe561f669d1e364f41e54e7da4b4310149522494ff5134e463ec9aae44da6b010e23dd361f5a72597a7cf621e7f1f63de1e91a6c4fa5e42b4c43ea6979034f9c457a765164655d2b48d1b4fc3427e3613f3991953087a6d4b3597c0532eb)
(br 141
(k 9 14 0x1168910aa50e6eb08b2644d9a68544868a154a09539b4c69a15d64b08b448c9528890e6b309ac94de495a61cdf6eb4c890a93011664054a0e280b4dd72514ad10d15291275bed0a631368c89abad06061929c4c55f89aa1494a6b037d8759cc80ce47dc0c3ed2a92925809a285699ec528eb9294e2951e18ef74045d9a6b33ad324053f4540c2d3809664d4a1a6a69ce4cd75a6434c7f80901a7869bae4a68a153f3b0fb4054a294a714afb42880a94b3202eb4c869a25151f669a9422d12598fb405d699064a6e7614afb31a153e1bc2db014da6b0f132bf34c398a726d9a1a69f29c296029b42becf72f07bc94b53456616a7f101929015a9a30f2032f4d91943c7f5384d61e5fc945fbec4688d27966a743820d3abf2cca791a9aa32a73790d1a7014640e27f1cc3f8b53d8e74303e9ee7ed380d3c226a29aa32fb1a6a8830a6cd30f220e7e71208ac9c5357bc94a7841698acd25eed14f8b329c3b966538b31fc3c3de027f2fc314d34065e49469c061e2cd7e8718e51d3743d4f0eb4069290cbd36404d14351a4dd0f3449bac52f9a901699bca78399c4628719abde4a1cdf619a4293539bdda20fe851a2732721fd0a344e7431a22149e9ce9e07720a167ed380a7d33231f69f92f21e2a4054a26ab31a2a51a23467a92a332311a454a54d8a59784d8894fd45199184fd64bf9abed0a2245998a5d0fb176d144967350bb1f91e404fea51a23467a27e4a2fc39a7df62ec5da344f9fc1cd3f4380c8d32c3)
(k 9 15 0x13f11a45891a35760deb3295234dc3c48c1ed165d9a73f90bec4063a0d6c930c93042c85f64d4c9879a67b9f8d32829cb14d14054a1c49b27ad35995134d434f44fb1469b44a8c0646f716287a260de9b34e4210f37aed8a4e53f4850f44c2469f126af9a9c42ee6a8d2a69f8671dc6f27c3babe6a8e857bee429b80bac17669cbc699edf606f598b552a6cc30fe6986190f512a2672bc3db4d3634d77238793f81869ac43e8e29f0e2c32068784597c9f7d8c513e715f813a699aa7c5fa4da67b0699ee7634caea7e9b978774e48561a940f645d0ce21c53610e4fcbda6b32564d495ce42ce6b513d8b36189ac04ae9c43990ad14f93f03da7da7399d8d30bf4fce35127f018ec8dee2bc7da073b0e26993b81a7c80aa22a73954487349474fd018e854e0217753a8c3c38cfcf65443f93f4d83dcfda7010911b67211daeb4cc23dce6714fc8c405214a83499b353884fb2438ad457891abe1e19b352a35d485ee6f4d8bb6281bce34913f38d8427ce7515043ec85a72f759033ecc3122908f74d45d388fb23af740aac2adee335f69315613c55b35ee0e2638ab45b35f60e29f819ec1fc22c9da9a6e1e02db4431c066a1a69d1a65b9fcbc2ad02489a32b7b8d11229f81a951f25)))))
(br 123
(br 117
(k 9 13 0x25e8716a7da7c2553ec302c6930f91890c3d864ec92871a4a4252603234fa9c3d81bce258cd45ca34a96183eaa4afa52714fafc286a72fe462fd2343d56394a1a7b0f61892a027daac619251570143ace5e069e066626753576729ac043ee370d10f9a869d1cce48686334a54865f254f87daac87a9c999f69f12217e34ebf334fc340c3a1cd61e17f3348d3b1a72f4fc946193e4ccaacbc9525ea7a6d561fca9c3c55a7d4e29c48aac4aa7d7f013dc443ed3e3244fb4e4210e4face1e2cc1cc854fbee362ccbf27287a3ac3628256529f0794f91d27d0f61c6e1a0bf3f8854695227d234dc6c2353e50c54a567d26a90bed5e325672f8088eabc9595e5fcec4fcde21ea72fcf634cc58ec8c2455e1a68759cbc2fd228e90d1f4b33161e2a45a8a95fcd602c30a1d2d3538895166715a8a725e9b378cd1c4a95f89526cfb25eb32762a485a39614fd5d919f5a69f92a641a6a3c942a4d392a7e564ec50d3b57c8d0e23eaa57e9f8d86993eb316701091578ab3ecd34fa54559a6b910e1bd395463a21cab1bcc990b165ea3)
(br 145
(k 9 13 0x2e46390143d4e5f859b453ecd20292c743788e9647d2ccfe2b3492b33d8791d24c8b12ab35f8a4a5490c6423b4938c943791ad14fb0c4f93d5454361830ea71923248ae4d1a28b11cac320234da29f9d853a7c8f81fe03511e343316b24668ac3064a9ea692a0229c9f68b34f7110bf3d93e13eaf688c521f252864689f4d84d94b431f4ff016181fe02a72fc80abcc31a2808c33364a1ac689f4c58da7e760c34f9933d25650cd34fb468a0b3a8859d2637011362cc80a6da72529213f5d9293790b163a990e24f9255c9a2122c51354fb448792268c95864ccfb29c17e95489cac325672abc9fa561cce52447da66678c861a44209399999eaab90cd2aac34f8792455ed1a292b5544fb142be562445cac53f251114fb4676038aae7e11238cfea3251125c94e2aca70ab5f94e21c935994c54d5d545672f388c32fc9fc9458a9cf615659c9421d664482f966b15ca2c9b153978719fb0c40962a733c663afd)
(br 82
(k 8 13 0x44495a4a2ce365191f411ec92a367ec743459a0f695c951b18afd8e89147511172fda9a7c8e88f11f1d9288f1ec51880ccd1f479013dd4e2218a92c75faab1563954634427d46b9a2951464429530df3f47c045788516a7b59b459a1fb192446290392d44f1055a6d2b47826e7f550a71569b9fd450a54533018ecbcb49fa09962a032f3f63a081a3e831d08f28e8268a7d019288fa8c80a3c47d4640d014795c29d0108f55d6ea65a6072f09549497c0556638404fec9539ec5c94e29d921ec63a3ca33780befbadb14216b6d107b23e072569a7e2240440cf6a718a5cb1c9296a68864a3d4e9f8dcec1fd2a6292f809ca23e599fe1e315fa24a8911d78ae446cded14289298b1d18a68c3ce525e8dc0532c3)
(k 9 13 0x8e8b91353d8673787b64b365ea72fc2fcc98e8d12fd9a9f13611e917e897a1572ab17e4fa5e10a7f26abf1bc1e47d9bd0a9f8d8729232f10199a36bf13b4bd0a9f88b0c5f8c5404fd03db4e8f254f939324bf5188f12523dfa8955869903498b555c944992555bf434cab408a74950137886a644c8b147c95272f4d838a7c474e2ab3457209b53c344d54e29cbf4984dd1d3b4f9352764ecda7155c94538bf276a7498d14f84ec7b929c4b955bf59a3ec245270d0cd4fa721ee1e8ec947d98a688911cb1f11f24e3262c7468c3cf6fd61cfc4ad1b25e7ebecb54f87934c53dfa930d13edfa9f1faab5c91b15b1a72b24c4daae8f25156fd1a626c45932265a6871367eaad021329b17292bf52626422d46429328764cbe3a3ecab286811567d8714da4c87cd424ce21de324d871559197dd1c4d89b4f8d14645aa6e5f1b10f5889b24c4e94e4d9ee5e24a8ca3c8cd4c4650e4dcbd561ec851fc9b4fc4495823688b453e499e65e0ce48a4a710814465eb955bf59a3942b29f318d13f974930afcd61e43d5baca3a314930e5a2cd6361369313e879ca80cd65e9914997a6a26a346b30f1271d9285fa444765e938c8e50964f89f6887b175235909f68cd63efd1335f8bfa78af2fe6e3963e202bf53d3743c3c97e19b8555c7ea62bc40495244f6bf15e3ed3f1b2968dc3c7d97f1fbb83949f39899a590a27d9a7928a33a02ab97c4586b3))))
(br 99
(k 9 14 0x202cd10166c6c264fa4049b202cd1f51e62c4c46dd24044dba63a08f8dc059a9f0e27d846d3f3574b0c1d30f3253625e9da14a7a76a91fa27dd30f28e9dc7c0c28354bed722e50d1370109b809fb0f3ed9a394831bd1f0952e5fb0f152749fa2ea6a25672a9cdefb619ec2e622254b97e8629731112a5c8fb2658afd9d9134643c626c51267e88fa32fd3dae41bc1bd1f3589c065e12a5ca031b2021f6855cc4447cf15cbf587151253f6268da1e20292c3cf63f462a031b8e81f63ea323c3f67e8191d8da4c3ee3e7b9d85054643e032521e8f9f60955191efb9dc443c8f15c8879bd8afd101648f229c8f37892bf6771b4f8539194952a445720b24fb4c2ee266f62bf45c88fced1362bc41374f8d8265929308f8c9be27019788da1e8f3c42148f8dbec3c572fd61a9434eaa1ec9f3ea1a26d9a0a72c8fa1461a9b8e84db3453d3ec37d853c3489c045893e61bec20351465866690f3151f3ed727b8884d65f0d0958d838b351b92becc521e46e9e09fa6cfa4366b2f8984353669c6e3b014c8a51f6669c430cb230e3e55c4ace538d15f7190b114e61c46aa078a34714f94553cf68b16226ce2474e520cf6c38f87b0de1be8e446aa833949f7dae452a2624c9f09fa79ed722663ac57e87eac4c51e29b14e1772f4dc4c274a921e9b439574f887a4a2a69e930fa46a7ca23149b1338fcec8fd1429c9f26cc2162fd429114055227de34f3dae42ed623f4931fa9f033cbd264faa57246c476365dcbc1e28d8e8fb4f9773f5388d17672c7c13f39394e33f4db0dd323)
(br 95
(br 117
(k 9 14 0xb5243251254f92543c8c10f4391a6ac314355869a87254f88dcf492d0d8622c4950ea9286ab0fa9f0fa28ea9aa96b55686a73dc4434c6392842a6b25a38429f44299a54c34c59184d646a1a1c86a9d8699125a19114f839a34a924aaba38a92ac2c551389529f1515588d2a53ea70a9a88852c6868791ba42cd0e14e4acd48d2aaa96181fc632a64a62c8c2a4c5918b14d4c58db0d3212ac54954646c24a8722c42d1e1eab11a4d53225672cd552c30b14293a22c3f8e66f30d4e0c28b27485558772ac1f5caa2a1d532374cdc0b9a19f68b5587134d3e494b918645845d5df6aac055234c61a74a90d34a8a980a7c2cc809722e686ab24a80a7cce274a913a72aac4f5255566aa1a7cee1a7251529ac050f114290f3ec338cd4f8fe19b3526b433884866b4310efb09f219f55219c5987d4fa1da72511a548699a8850eea97d85559c044d50e24566c54c8d331464a6a629dca98fb559431f488bec2659232522c53dd1d375191d10b234443d89fcd6022ccb52bcce9906299c7755888a028d3150e9d0591499190188b94ee2db01111b68fae543aa414542c444590b35389234d5114693510f230e25c951394fb1154a7dd32f)
(k 9 15 0x11713226d31fa8e88729e2621c9f22c4399d9a474444cf5729d871b1726685389aa1c6754ba58633607371d215687898fd5c99b0f08b5c99a2e445b347eabd263f4b91f623b2f748fb47abd561169f1477eaac3f557131327e8fd55abc578fb53880a2d3e11938bf556cd3688dd1c519a63e851cbc7d3b94f13089bf6ae3ec8522c3c5fa74aa415e262a63e7da8e8e4ed1329e89c3d4eb91468d880a8cc9898fd87b34f626b1b43c13efd8f8e57d87124238d5e367702a5131b74cdc7d83dbf61e3a474a243c4e93f9ee36a761cfc46e6ea38808fd9bc6c74a363f5570f40d0e3ec7dcec87a4d5e12f8cbec8da1f01049c952244bf59a1114d6d219a71404ef1b0fd46ce24cc72c6d0f1f0abbbc3c4acacc461e132e98dcdd86b3021f4f5c90166c4444d0e668895788f8874fa2cfb5cbf6a629e439554f8b3266831b2231f9d84298a80c3c888b93161efd46d8644c44d23191868ea26c51355192b43e223c5117eae45195747a1e22666987198dc065f1513e4388d14efb668a929ca7bed7219ce5618c346d0f34c66a3e53e3669a1e7b8888b2bc439a68991b06722e6b0f6188ecbd5f014c8618872bd3f8e853c754766d445463ab112a10a2ae3e599f75138a446189b9c55e4de3a34e27190918981dea2918eb148d9a62355e4e4b8c6561488254f6734e4879a685588af34d0f21e69cae22b97e83f5631b43c202a999845a9c9f2744393ea98d8b13f47ed3e1eb90e59991d28b5729c214ce27d1627ce60614f9cc8b19d53378db0dd323))
(br 135
(br 83
(k 9 14 0xd12470d4448d87188c0448da2fd166918a5202b310a1a2858689b80c8e3608f1c6963793701889fac324648ca1aac4ad23789ee222947b48dfa2cca39ec4fd2da1aac50ea6a4c8dd244448e3648cab88c0449646fd668918f64552380c44274b3af842c350191c6c19c7f5c91548da21a3232ce4afd61d3c50da28684cb4421cc326cf659c36369283dc8c3c9234687f29438a1d574325ea09a21c52f2ae7e2147b528524e31b1ec689e34391a6dd23441666f2acb94088f2cce2214b940d6215661cfcb328659c8da3250a54fe8e14b5b4fe5e3c4d191ba5fb1d1e2152398fe7b26c1ee7ebb80a4a064c04939fcbcc38d83c4f6b9078a4d0a127553d96492a3dfa2aca0cbc2e4e597a943e87d2a4bba394a26ca555cfc22cbba485b2ac8b10a4caeea210e8b2989caa4fd0b63988545977513dc8dd313136434b15491a435014953e494a1c0427e86afa6b0d9194321b6b21b5f618504fa59c042a6729a9359188d2a33561c3426ca9a387f2a43e8734f9c50191987254c9230fec325691a361c4592a68195f2cae42352a819f4f73d04d9bca1aaea619d3e50ca91c58651d431f4f72511a11b534f89f27a5da36464d58610a38d0d57018890308594a3492aa4338f6476862d4a19c494a34a9a3a7c8e91a2744464a94a153612942a6c968718ed0e8eab27a43458d249c8691fe7a4e49caa6927baf853d624f9c44f51a531e26711a4fcfe1f5527ba895959478c7496a3ab10e2b291a58a3aab0f18ea1c23602889629fa1c8dd2eb)
(k 9 14 0xa9a3aacfd0fe458f24692355ba46490d8da4a4dc45ae42a7375983ba4461528711628791c9422c91a392591b45fa26c790d191aac48d0e52aedd31d1a209b8da148f808b32e423d225d87f2448526e7959b45facd0599c4b94de3622a11a8791a66022e455a2a2e468c9646877eb0c80a9220286d1e9e166405213bd1e4a618619733d1163e9870126a698d3978d333947a1947156698db431f4f7258883b80df473bb4cfa1114d8449dda6274e34759c9428e43892a73473bb4cfa50d1b10e26cef2f59c04167471de4b0d4c87721c3d888c9492c8eae2236d9782d53667116871de86ab0775aacdd2eb05ac6d25a391b2ed0e495566184751397b4422a5d9bc9b9791548d87010ee34c4993e9b1a62228da58de19c774dc04fa0b597c041dc873893669c956648cc304f9c49b2a68f2586bad3230c1de462952a08f55ce4bb27f4144897cdd67250b192843d0d164752f27d66b9113475164ac6737986c50ab6692f30d6644455a274106755987498a9130b3ac91d56686871368e8ab496b26791b45fa0bba3c74a0947ac8d18eaaca992f3b8813c4d18ea944f92f51e3ab309b308c57895225626e4b5750c9689b928ce2a636a1d1d3e26f2d13662ca44d8a9a8a232509b314a992d1d5622c4d99c2548b2ea72505125a9dc4e4f133a4c49543388a9a869b338a950c9b3ba7ca1912598431bd8a8797badd2af))
(k 9 15 0x2e8e2c32aab1c944f9561cb2f52a2aa318630c9f928b348d1597a646193e30e3630d66918872acc3236339469f8ac448a868c544a8d35a55168c8d32132b32940d34cced6652a7e3627c1a67d2653eb31566283ea7d731548e22f1068d151d3b87123b25224953147dae4a2a3ad1339111f64c8b34552333a54448a348b148aa463ecceb91f69da8e599532933b8a9451f6b931525919c49d81e52a1e53ba4cd4a2c462a0bb448f3375989b8e28e9dc3c92234cbb4499e46d14f8fb27f250a94494a4462a570549c5114494a1c62a24b1d919dc7d8952e64617227ce2fb8a99c5d9224f9121dc4a922679188e9473728a8e99e2ad155848b44598732a646716187d8a955976891124a98aa518a8c881244f1a48fb2246f08f4892a44aada31512313e48e3b3b13f1b1861c53efb3c834532bb37acd0efd083a3a6e5598643824a5319d07474dc28f454f8d18e9375daac474e53891d08ebb222e59bb0c874483c63a4753e1a363619dc618549e268c6d3e17668b0e7f3704f9cb3b3995246c995d8bb27d1d78a1d4ae9))))))))
(br 136
(br 97
(br 125
(br 135
(k 9 14 0x12d04dd0e5a8a9fa26247d2c1e6634312d4aa4a23d4b4763d7450d3d4aa2a3ac60937bba5e9b12f75aa64a0678a86f83a7c428ceb335d8b2119a3f5824645c8c735d2afd494c5a69593362a19a5fbf5159883c99a4f97e67232255fac70e647b5eee0a555662fd1d72597cac50d194a89b4654a2a43accd3d9829523254a965a1735516635d82951721ef2d80a95fa20f3d4b45db5d8a0c7a7ab3433f42fccec58a8a92ec20f1966d8c2bd52eb0712146699d3620e4499d535992d4c14e639cc59bdd2a14a4aabda22ec5ca15150857ba95ae4048913a35d0ab918a66972b31a266867215731515e2558e6b87b7ba969e2fc42892a14ce9f24a808553352a87089928a58084fabccd2152af708950d560aa669c52aa7758732aebf14e63b343193e1c4892146f234651e58f4b087598a5a1d3e274af19d7e2e53753d4b639af7717e2159a2ac2958e4fd8cf20c747d2c38b353b471ae0994e9948553833a74d72fd122cd5e29d372d3474fcbe6335)
(k 9 14 0x4c6aaa2a6a628a727c9a89d2158ab33389f8fafc538bf549350fd4d65ea717ea910a8a93536a7ce6d708f22a96a429f838a514f95a3c54e5a1832dab90d4d52b8dcbdaebb08d24aa909f33cd427e6b1f5f845485469529f83bac29c8d9d66795935808831fa75a54418952357648d5c4552258ceb46d3e23c9f22b535da1c2ec9f9a9358aa43378f896a2a9125a90a2a454a975a7c4bd2d868a931642bb83abc9689f8d92310a54a2b1ba78872429b1bc4490a4552a4b53574a7c153254d5154492aaf9b827e769b8bb27e872d13e35c9fa1c8425687158393511a83983211731513b4a84d93a4aa0c9f5cbf63ec7066c64fd4a8fd5c86f2fcaf6291b16657cbe1a12d8d84abf55d91a6aaf26abf0b3868eb9acbe0246c214de3049e156852a4ee2a485316a72f156bf6b88fa5e31646494c55160e7112a468892358a2558e29552e90c54d51a4d4f2991072cea655642345fa2ab2192859cbe1a15597baca59aa153ef7))
(br 120
(k 8 15 0x14b2702376d438cd538cb35598cd52c3c43c5f8b69c61f355990f2fcf6f70afa2c1c8a98e24659a14a5059d5656fd085aa94a10b5550dd62149f59cd4958c70f2859ec561e2943facdee4560eb909bcd4855994a4d49ba953e13f454b60ee912317eb313a1fc9d53bae4e0c7a7a9cbf17e8d8bf93acdee24e830bb5389f2bd0615e8332d146391e5393e4cd2741a160f0d22646d7e11f2122a59a1c1f49159afe1e07137a1e5da7c3e9764790f21e5dc845dc34e2af8385ca749ac3c2cce23d87b2ce1a9111a26b374281bd170738a7deec5)
(br 123
(br 95
(k 8 15 0x8b0e23eaa44891922c914aaac8da669d933a9a9c404a1b955e548ce0ff4b22d3249448535928ab8f8ab93d544751655c650a2a448aacf615e771528b27e3627c0c6851527b728c518d459ad5c465ca9a8e94644fb163b71ada242146294c67559453154328a674588ed5453d144299a95152c53d8e921e6b93d23b374fb16423a474a26a92bc235d2244f62147b44aac808a9748a928a712158a9f72c8c099a7d568512a7b318850cd244f6953f89ea149549474b940cae9b490196cd447495a284fa14959a89d72c64e2394950914ac3424e917292b017e855a1495116990ab42a7c4f9323da458ab30959e9558090f928244ee4f8fe9913e8524f2d0f62a63693d561a2a4711530108d5393e5352554ba5ca43c4749f5392b0d12a448a1c3ce325132538a929dca4fba4448aa8ec066aeb)
(k 9 15 0x8c9aea7071b7844a94952644a9ca71ae89f14ad742a2c7e94aaa9ca19ab39ac6c7e8a75289a9c4fd598952cc9a9caa760d2c24325a18713442ccc638c966aeb15e3d84aabd82554c513f45838d70af29ea71d053d4e321c57227da3451d227da215597a3f1d5ca14132cd4f9ae9514b23a854fb145789f7483ea7caf808852bd8ae59187b30427aa7689073ad72850b97e8eb66a5426d8214ed1405d7350d71f602e520ec587a34214319c53e43c74b94fe44d3743c4f8856bc7c5153e6b8e9315cb2308b1fca9448f24dc8facceb12a62c8ce211d59c7c2a4ff370d78f87f0fe771c53f2317262c3d0a29c46a25836b1f85998a2ce3e871dc4a9128c9fa629bc1bc7744abc4488591a7ca61fc21566232545d28591a7c5c9ae1538ca15662a68562c3cce2267f0fe4352222daf1f05935ea6919d614f338c859ccd23928b335e030f3d935054d5603530f63890d465372ab01a9871a5acc35e5a2463226a612a5d2475354650a274952149110a3f27c194e52163a2e58a7f5989aa3285125404c5968a78c9ed4b5b21a4489d26ca9a1a8911248ace02c11018e9fa3f527aaa8a3f4d749c9ed149b93d38c758a4648ca242166ec572a43232024a9728f87f598a909f5992b3574bae5eab))
(k 9 16 0x93a5ac704595f45868bb15b8e976af938c706528e9541abcbb96c649384fa548a9e686eb0c19392783923095454e58db5c2565a8ac1d1a23c45b5d561124e9313fa9ca9b5ca98d7464ab1ae182ab32d4e4a159468ab93d4e2a2341834b988a7759948a982759566a52c449ae3e91e1f48faca341fcd73d91eab72a1c608af3e89b1823dcd5ae4d4a5c9d1e1c5564d460873479af1546a54167534ac5492ac73d8a50718c8af55c9446c551ecd878af1caeb10d4aa2a0f6a972c6c464a94ae4a8a8a92328f72855b5c3dbac1166523e97319ac3c7284ed4c9549535395128a8ab2664caa4f62647b1cb1b598a9155549ec46d520cb5525f354ea65d7275fc0423e955788994e2652b0d0851ee3eb963852891c4d5f271cb2f15e304a514466aa5071f8c88f3044bd76d70a53046292b2357c7d562bc3950e6b8628718cd5d5f1f0e53d89559c9c8a8952ce95a9c938b9122c5a38e54ae5ea93d8d749c464e24a8e5256032f59c6d7e18e3dd5449d7e0f6588f3555392f2558e2cd2f2fdaf2b12a5f86ba5493adabf95b14256722e66a49c91a2aa712ad795b44428790f3354544684f8acf2855388710652d2b38afd8a2ce18e4590a4e9966a8715663ac49796205942a9cc7a59e48a8ca1524593a659aafd73310bf3352a0f26531453853d2ce2e598852cf2650a5afce2e531493a5566394956087933423e4e9552c64539ae4c4c114b98cd45591b151825988d98b950e1823dd9c8f14e63d646395f270a5a78aba1b5d2a11ea523657a559a3941c5cb231164accf15073489324a8e538acc4c66a7b5fc061efd))))
(br 91
(br 123
(br 117
(k 8 12 0x28b3d0ef53d5480b9426dd259874d0474a1a892e4de4744d92144d04b3246ef048ab5de1226159cbe4a2be5051d93a467f10115542c7646ef53aac4d44cd0ab38087d2655ac904fccd5a09f99cd6021bd7286859cbc97a7e4ad3152554e55190117244d54e91ca7da0846ab4aaa6b0127c80b941e67a21489aaa271d539451132acd53207d548e5489ec4d67a5161a9f99891202489cb411df1d28e91a7e4abf)
(k 9 17 0x569a2539df233c4c90b327e4a68b4cbf125345a6a5069accbf5193e4e8afa46c95394118a8ca1a80ccd254884955a3eb4d4b1d0314de917887d1bd923be4623da61de915fc4c244a510d49522b3938a72fc5155591a35720fac148c3260e496469329e6497eb38e8af23e99a5e2bce2294bf92c74648f1326a647446ab4c991c4c13d4963b3349e9a2b43995e9f91ae4d74b1723e94e6888e972b318a5ca95e20ef29e1a80c743d983136481df414cd124756691126b95f8af49c2e4ef9ec76471b0afcce8a7289a9cb4b20733378e520e85539a21a355394a0a7b132ba68d14998adbbe8240453d56bb1d91856a3448d049f16652c745ca8a4754b2f28a4663b2378a6c6289f689017288e8fa5cd748098b41345de13a489329b052c7536e9089cce8a4b49952ab42451325aa599b148392d52ae5e21ec26512065aac04196bea5c354e264652155a28c9962c745694e264a9306267d11d47c51c1c3793e47d6c3dbbc51c4d8a916490121a80860c744745b47c0e4a9108f1f4f71302067b4fa264a2673d44c9a89f23e0725568ad24a9f68a94918819f4d152ae5a61ec54c8c86a02928929ee464749321a929ed12910aac752544ae57f3b27a30626294af2fe022944894a7b0a54dace5f8c62fe071d23a315de225238988f26c912243bd034491ea5808aa98a8911277a95734137881a44488b230a9489921394b393847cee07410404df03528b3ada472f08f986be9da462fd4f47d2f23e6159842aa2aec8dde0a526cdf5f4be071d92844a1a819662253a608c11012cacd0b1d11d44a46246ef4292f475829b12325eb342ae40c22cc04ad3d9253944e90b01978408f244a74aa9e216c598ca1474a027f8ea954eab))
(br 131
(k 8 12 0x1cae92bcc72ec639761a2e993a0640e8a40d8a26c7d29dca2bd2d057a7e962967981bbc9695ee9103a58a74cdd2e541c644393614692c9d2d1af1508aa4a9b97a27038089b1371331c21c9b8ea2703778a0a5b550995686f80c54e524225e90d3cb626c4f9f43ca2690a24de077cbcfb4f1030f353979de890b3488278fe793ea7e972575b24579d24557225aa331c27e42af628c71e44358a9d18a529721729f75cb6661e4af0ca0caafa2c3532296b91469b2ec24e999e43ccb61aeb53bc499a4a6890d2b69611351d1e97c0d7650420299a19fc928ad728b9496a6af24a2b4b99c9152a72544cbdd6d3)
(br 129
(k 9 14 0x14a60c4c793a4c92563451e4853ed30a51cc89a08468fed7af8a9cc513091a0889548b322532d75f8237315fae49b04b3c9d21e51b5fb5d3f371d652ab23ae423c5d2484434e574c6489a824c94ef121a90a26d347869c0525434435e23150db3a8c34cc13ace61bcfd49512304eb86c4c78ba6be04b9da3655a2426a245cb3712301496be1333b8eacc539535064a21b4514f35496a24d45554f0d283254e9392827372bad7f2703ec64f1528d15c8f17585066f31068aacf65051b3b3ac464f19dc750e10731474ab3c54607944cc49a85d906a7346620f273528a73447d60c64629d6f1098cd6825043ed7e4ac9898599133b14eb9263130a395872d754109d39c9676eb5fbbc4957e649a615192d54d324a496aac98e97222474bc444d5a5c9a292b4d4a3449a9135561a23a9b2444d9f64ac934d820f26897e69ae49e8a7346ab1d8a81e513250bb44b4446875244bb44d0421c27d1da5aaab95394b13a72aae4a2ad1b1158dc052b39682bf1264888ec940e644d563aa72365da650e574379328ad0460c9536c907d15b132e682929a2d398889131495126f1323e935455555693545602122b31323cab41e6968909f37879a59f64ac93c474a624f666275151de80b968215a24546505554e9cc599564ea24389121cd221227318cfa9f92afdd72f)
(k 9 16 0x9b245133ac26e8a49d6675a6426e4e28aad0f31d75a9c31c3069e97aee267892f25ec9166f115e214f18ec8e3649496afc96bc478c6c5543c8fb45a7813e792a68abf92c8dd6ef1374ad5a294d78c8bf21b2f998c512f6997f311e25fc353235c78cbc4ad72bf538a30d72e5a72f688f115a44b4c3c519439465fa0c918892b45d97e51b16a737079698ce27d2b5189f2ac9d34ca35fae4568ad789a635d7e990ab4389b518d35cb463e31c8c95b1b15e435e25fa6426c8ca944c57e78ae636a70b951851aad5ed1778528c714abb17693abcd32fe628915535eb691869afe62ad13148e4e958c728dde28d7ec525e3154a2fe6214a98ab4c530ccc35cbb698f12fe1a0af34eab232955a62a6446d7e0a595c9cfe3bcbf305464acef5da9c3bd2346846aeca3112af558d728c224c16ba65a6d189bf4439d22a434d0a9f2657e287154952b0ab56848ccd7ee59790d2acd328c4e9cae912d3946f559250df3564cbc929254e899495a6728993184e9bca721a19444b4ea699aaafe4e4dc53dae34dca870d193a8c0ee873461a8a8d7729932f1155c9d6244eb132d7868eb13ed772afe361d6bf34cc904e98296c9c53e5aeba99273ac2ad8275d3e1b5510a398fe5792d25aeb4cc29cd196c9d56a515e5f9a64dc5dcbe5a00a630a2556af2eeb660cbe6609d324bf9986f96cbdd64b4275d7410739898275b249892d275d6bf282d393cd6263aca31d6bf0c914e2be8246992870e58aa5abf75c8c132688af5050f234691d3ad92214910854554eb91154ca82eb5fc6ddf01))))
(br 85
(br 123
(br 83
(k 8 13 0x2331d0a59a98229f353bdd7130856b93566a3b371d63345fbacd753e6a2e4cd21cd78cccc4b452d5519434f6214d72321fe02a5202cd47c9c458eba5a6e334458deeb35e664dc6b90d75ccc22dd713ab844d4a4d939215d6164c921a9f66ccc1650d2ccff273dd7c1ec9f4d9ae5c87f23a851366b93d4959a7ba68479013f9de7b5288f23a9b08f8e82c9ee02a560846a7cef75cec3acd7334f64f51d516a21af1d5163293927908eb042c75d653136528186021848556d55d67b77c8c7289f4d8856b8855c88510ab924e43b3445886bf50ad759832d55251012c9d259a148ea6c5564e26d2742ae493b3428b5342b5e460fe5915486a3a9b60859036c04fe4942cc6454cca308b3013d8494b3016087922c309fd5b691278c9270e593c66a60598c88b5686374c743d90ad79a88ec65df5b1199391d77c8d4b2f)
(br 125
(k 7 11 0x81a3c8093e27e8aaf085a694a4bc9f5994591ae4809194aa4a0914aa4a80a3d4a2fc9ac3c2e6a71f0fd439372f5994591b3426e850612a65a4353597d6d122b72f10a3f5192a51e1172f3dd4d4a152c50c54668b5391b5c868bf6685ae4b2f43536495521c4951d3452948f8552954597897c950187a143883da254aa91d2494e24bc97a1e7b4ab366aeb)
(br 69
(k 8 13 0x8fa1ccd23ed70c544d7247411f1d97d6d5e11e4dd3ea0a3b3311e3da3a4050d97d6dae891464788528cad23ea6047c65414b66b133d877224439134dd1f3fab44ce0244d254068e8f8e8952b45498b4f11eaf26a56901a9b5c3163a11f1d578a926ae926ac5a780c2c59ed4c54d74496bb356bd6e5ea525e4bd9a26f0f47c0fd5dadcbe3a14a1c59a5c9fcc5a790f0cda9c7c21afd34eb72f6bacc2e68a0ca38accc526e8fab63a5788f94caeab48d2c4224ad3f97e7b89c8c17f355049ad4c948a9335459aa5b5f8989aafc3a50d3dd7c4fa3ed39991f152e9918569724a8959acf472854a966b012429ac965eeb)
(k 9 16 0x4ec74d72e48c9de38abc7593a5c84fa248f112c1578609d64f91eef48d2c60834cef2c8e2b38e88f27d193bd225c8b348dae12f4750eef75a143ae1a3adde5caa49ab3410b2f598953b8e90ce9514654b1462a030f10d314e24a8e523a7594b3580cbd0e334394f6915f8950ee89112c118aa35788e8d710b1d9bb146292b3d0cd5989575c34395357599a2163b014f89526cc11d6a30711fcd33bd2621e77a4ca62b4910fe43a6cce51c74126d726ccd2456660ac443d030ee3150eef528599af0f3bc77a4640ebe7f4d90d40cef489ec16644a1caf28e9b8e9ae0854dacd9a226761353b9df0f0892563f3b7589b3145763a1edd6ef91a7c4d8ad5295e23a9b35ccd206910894d95ec11de404a32b480a1e06a5b48d712219c4894a4f438cd47491294feb315e6b99a529dc8e9ae66a7eb69186990f4dc844d8d7504ee1fc87295662aaa5c74cd4fcd45692a52e3e1227f21d66ef75cbe4a61182758c13ae5e5ac316b65ca032f182a312244d015288cc05828f8e8eb588cd294698e29126cf615e232856b972891366b88562c8ceb4f8c123c3d8529ed362451f011d62951e2049d4dba48988f1968a3066a1ed4a2948f808af1fdd289077a9546b914a35ccd26cf6950a3528a535cf6c5a088f112c111e23c52a8cee18b4f0a551d7e0677c745688f26d82b111e2149119e4675a7c23a812b4c11ca40e3a9d4d90d3bd0348871133afa1e91a6d9a1dd0328e9dbbd4a7b0af2e53e56cef15a47c0d4a2069115aa52bc448ca40d4a9b60a4613f2113f3512a30536ef75cbe4a6f))))
(br 119
(k 9 13 0x25f0343c8997644da675a061ec439032ee628f87d1c819473713160844cfe9b254913d87926245602914790112252ab4b9254c551c9c2bc9195d96bac5f89f17e439edd70fa390f0c19786095d4b039b8af0ee5795c3d946874ec43a3a589462fc873dd1c224a52449b3f8ee394d31eca313644b050f2f1228e9623acb151889a44a52b289d1d3b3d88a98291182a5169a9bac50512a7c0c60c365e6f93c945291d8a86095e87758eb87826ca560cbc758958a91d13b2f52a8e4e34c3f9472704488997c9cfe1d51569a6c22a7f6992751ae44a913254a3a088f28e3a28d3e58abdfa18252a3c6988f3ac8ec54f221e7b4e925455828781b445c91d1ed0e3242ec0456bc44050d438f31d9785b26ca51153d8551e50ab98787b2b2c115a3d93a4542c9ec1e4b2b342c742166260a6c2166225e798aae460a828e864b065e2b47b2268908fa0974729e264cbcfea58192f2557611da19fc23af189886bc64e23b3d4953124a2263b438788ea764685089a0962c12862630f17e4ac9e020ae58a3b431ca60843964f341286f1819272469b12d89a462aa4ade64e55869edd6a7)
(br 107
(k 9 13 0x9f10a7b07b4fd3ca89a272cbc6697e4b459b965f27097cb5762bc2365e8b999a625b2f758539ee4f1309122d1e2148f468539a34326a8b3da4611a22d52e52869894375cd65e29445ba40e26f48935459ec3ae6a4d52f728571224583099d36699ee4a85a9c3c8c9a634c3366e334bfafa5f334584aaecaf22ad36881126f3465ea0aec68a82af06f22cd197b4c116a0a3c729172f5d88f57844d04689172f69cc6263449514ea08af68b34808cd37847eb2952fd16254cd68d4c959434ad12272a0cac72c06b68a943286a712b44d06621024ace49aa0295a628968cbe1efd05fcc68e55c5f99a8faf8a59781c6a73345499a432f08d6684d6627197bf55e29447d04a3a5657a34b1044cc5fa48e5a226de294aca8b2399cbd762bc8b0af22a8b4a99a58cd4478cd468f61ed632b085458915651219a571ed4b5312d4488998cbe1e19a5dcb4a987b4fd3c2349f42ccc0b91c6db2d496a70f071a28214ce57a6ca89c64a334ad28a929c65a13725908294c25dab429516859acbdd6fb)
(br 95
(k 8 14 0x459662bc29e9e93a5eb98ac3c4c6663964e4c498abccd0cd53c9e1f010b945891a2b3357845a1c0aa32a2e62b933498abe1e1bca79382be665393745cc52389bf44762a262b923a98838a2e2a8708d274be2b4711557eae4cd8aa9e5e1168aae48a92f59b366e2443165f3125eb393c0ca794681a1e29f2f28c55e630308733867a7c3d9a098cbe57572630f57bec5488d2a5ca9a8378e945a4a87819451332bd53250cea3843ab4c9abcd5f60952e5471554a973579abee3e40c23b43818b93a5e28b0712e65a928abcd65e494988aa6697335a3bec1f7479a88ec0cf1a1a9e1e15a80b94589463d9bc86a0281a9e4eeb)
(k 9 14 0x33c8d3704aa8b19ab93148d3799a2c455a644c9512a871454a99e4648c4ac54c19bb45fa4cc5cc544fa2aeb115488113454c6a6871622551a775d85795d5c2edfa908a38acddf6232a09371831368bf468c064eaf0de68a024dd47818677d84d862a2ad143bf4569d2f18e87f1d21c50e8b2062cd1548e9e18afd3ec45c0e62675c81fa674a9bc80c941e5fad166817d5a455355ca2c4d4be214ee22e072510e66b4496868954b99a88510a3b8a9254aa5ccd65e2ed2509b42a62176952a97335a3bedd619a19ad197a3c225cae93c41134198898cbd8a31458cc5162c4aca5e58c9c979633112acd68bf43b822662774ad5312b1de632faba6efb5794322a74a32f10e58c8ad1c48998bf4588b240ce98e874b9458bf4fb10a3049d97c0e629b20615a797e9d2113352069b0651e512fd978a9d0c428fe8f12a7b089465fa78885274bb0ba7f80cbe4e50d193c4448898cbf4e98ea944395a788156632f7e9d2162fb1154d50e58bf4e94588c91b013ec91859cf49aa2b43a7bc4439622628b1666797bf50ab922a5292a136164fb29e4fcc4b3b199d0a14a4f646f13ec27d72255a2fd3c838c04fb14a1c47992ba53acd02c54f9acc68e0e227d37253a48ed1e862b4a194391a549eba5e2214710ff4107f21471a1a7c1659a33442ba536254cd389ec7499a8d809250f73525a13e9b92890a2442a7e6b437dbad4f0f)))))
(br 79
(br 145
(br 117
(k 7 11 0x72953011f71f0a79e88a9ca8d324396a2bf34e030f086c6d52578af132bf13242a34c910a5fb4e02d70e580a3e08d68d7c1e52b519ea4a1c4a283ec05ca8d32472a4abfa193d4044294b2569bdc1f4995f8bf3b88095a929f486a64d1438bf12af10bf1e68a14f3cd149578c354e07d9ea86a715ed1059132d12242cab497885a29f5a65fc95eeef)
(k 9 15 0x8dbec436022433b4c5457db1c19d5e638c72be2a28b0d788b934c6692aa184aa64d1ab8952e498a8a71978869a2712e43351a9533abc668cd3c55d5c9313353212a8aa8ab97db1dfb1f17e749250e94db96624946491b5f10a46d0d9a22a3352a62cf5e2256b917e53d9b0110129cb9aa94a628c70834397f0172cc5fb0f0266ce5cafcce214a52e49b1366717e53ee21e4b94c45fc76ce869cd4e19ca71373111b26d0e5897f1d8784cd2c68c6d5e21c264d125abc589375f8689ed0f1d24a4c9a258a6da6ef1458c8ef25a72a6c11a858ea2e1e12aa50c5789f6b91d25c87b4ab342431d514cd45866a2cfb96841ba5ca9b638cd10196b248c9e4e55d899becf10831ac9ba5bbd5f0724a117390f2468515f9ccf10b907b4a94f193a6a668b346293d555f62b47ebecf217262a2c569329b2aafb46abe8a1e48098a8d0c5789451a3553151a5fae4788a764925345a6a511f4a9a2cd9d8598fb011a6778aea2cb30913d90a7d8c91974d142e43d9d3413a8a742d543f5193bcf2464ef1dead649a6a50e22fcfa74b9426cc99e93d46666073779ec308e699a0b147787b3bd7e2153b10a9b1375d69c963af70c74cc698d3868bf34dcb1b80862c84a7a330d0d64d8a945636af10796a6628f0d8db1df61cc852327924a244858c88562952bf27a80945a1952516322147362b24a984da16ba1ac9b72a3480a4a10ad14043f90a3cc94f6484d14db4deed7))
(br 157
(k 9 16 0x434d197b4daefd1ca4342fda6e56bc044a8831c44690e95758d13c4998d768b4dfb1f176162fd2947ec7da647dd626c5f8fe69a1caf21aeb0ce759921d70d78d3c9bd04d10a54185da95923ad7ea78dbbc21dd624b31454cd9b9152628a94b37638c92fcd304cbad7f5711d69d1c8d8e5a0869a964b3704dd2d920e6eb5fa9dde4f446ce5418f2e9242c910a639d6bf20205629c966ed36bc0c629e23152547c92a3ed7698d335ccd5f89a90a62b5c6b972bf2b69ba02d3448314de3e8ef0fead1ed4ec90adcf55a0f6ef23f336288f06f3da245a52d30ab42148f1ee067d9293526f2d11256d0b2568b4d4a40456945338aaa14e61c4ef2a4f649546bf07b86a021ed2f47da205f428e6ad28686a3e891de909f64ad375bdc68a665053339606077d2da2af31d3313a72c0d063143bd76464296eb96bbcf225aef465067d10da2a2a990af4d8c78c8eb778c7282af629bde212d779cabb31c10e3ed7c7795262a949b978a526e9666c0c5284cab5018a92a929ca12b2d3942ee5a0fa7fa5c95deeb0cd4a8a7529ca0fe6f62bdd93071d613533bac20d123c4fd529662346728e2a4d5d64847e9a6554d3339214d547159babe3e4c42bcb9338c5254b951c542b4b925546a50fd5ca6223ca33c4fd52851abc28d5e52b4e2b1f63833c0c54bac2752d1e54a40d2d45572c71e2574eb07986d2e5a2a66611ac58aabe0e20e7910a54bac41ec64546d11e83aa65a11e3dc0c81c1cf2c715214e2a8384dc1e661ac8375abc9993d8192114e6e4b452ccc92bae5ed36b885244549224352f4295e3f572890a996a4a35c37abd8b0726a18e7b26aa3629fa3f4f264896d6c56cdc9a8449ec39ab48f81c95a6a514b4351a5490d24325698a292b1f9abadeefb)
(br 151
(br 117
(k 8 14 0x3452538d0c5980c65f59c95ef351724a8e94f5ee395354560208568c1d768d0715690743c9ea346f4a972f1038db536255454682eed6a5c842bdaf531ee6b90a79928792ec43abc388553c91af710a09e8746b5e6afb0fb438ee779250ef929ca8924a4c9f695839351ee7f2029284a99e0e9b29641e4a4c842c1cdeef598f740480d7c3dd0a22e4afb6bb241721c64b350e24a8a198e4a8781943153250e94943398c82988952a973357d91539454d039295572aa454c7b26842916c94b443992a90e68db58b92a455aa8552149d071439ae8b31cd6020fa455254c90f0377afc35c44cd41f57e132429f4458f63990aad6bc95f60fbaa8999f7359eab42b65f2868fbbe6ad10fa4487a34471224429f4a214aad14a899a87d90c95eed3)
(k 9 14 0x1de325ef1d1f63ec86b4deed71fa40cfd8e881bbc428c548bdccd1eed76490343c7eb34d75f877925819250fa5764b5b099b5a6def1d0d18d86889192d6c1450a9b7bb5da654c7ebdcd30f2b97dacc628c21fcc75c854dee7eabc215ee57b5df60be7b40cfd2b6f10fda29aefb3c9010c549606236ef808ef315ef1d1f6116c57bb5d921de8188b24a9b7bc7422c7b0344a335459253dd6dee24aad2a4857db5da6a50314d18e91b34dae43cbf5cd55fa29ccd2e6062362359a46e3a6bafc40e3a6bb26031517650c8b2ee3a0c5396971d0ad2e4c53443a6ba9b2ee3b0f4688a8639ec37a6e8ab91368cb35e22a5192ec968ce9b146638aac0cf617c871ed764dc747bb5d92054d8aa1bdc26ea733a2abc4d90a26d5e2144dabc4695242a2deed77dc1c46cd377821c73af9df1b052bbe36c922a7284697f4b9ac3e020b96387321ca7a82d78dafc3463626dded3202404389735d45901315321722f8b93987b22d0e790bb439368d538579373707943936a72e5a30f7e845cd421d4e2e516fd17622d414da345d93614e7b2ec9b8798e2ec9b77b243593729c2fa1d16bf0c7528bb22d0e10eef4db4e0634d4b20f030af9a8a2c3418eb7356bc6caa9755754a50cd39294b29d372d3479ac3df731))
(br 169
(k 9 14 0x1373122a66afc26c44a2e6ed722a52cb13a66225ac734ceb11f3315e24285638fd4b5216993d48607376bbec2ec52b4caf0955fbae56ef0d7474b319a7b868b31a6669ee7a14a8b14a438bf669ee327d8869359eafc3dbec388718693580b4dd6159192a5458a57db5d1d9bbdc4cde21068b3445c8c52e62a1bd66f118e22ab919a99b5d16bf133529363455e6bb4dfa294b32bc6b94a8b1ae7b7b889294b312544966670b31ee8a2bc1ee8ac78aae42bdfa0ceaf1a657b1e2b317dc7c2994a1c62a26c8ba18fd11623537152ccce17e6720678a9c4b62ac73d83cba48f0d17ec544d8d17eacc5c9a229e324b5d24ac3fcb60225b01929ed9a3dc47a947ec5434cb1335fa22a6778a6c788d1315fa7491ebb07953866c65fa18f3d465e2133adcf4448e23e94f197b9ee3a4052512a12a779590392d5c26a959ea4a34c4acd44ad5e56672aa14e7926a959ea4a12a770f23fa9e567b14e11a3ca9e4208e08e7b539e64a25a8d19ac9809352b3250bbb6cb5f60554acd49acb5ef4375c3ca5a06394728af224df45999032033341915136cd021632791d28d458ef3a474a35371d25208aace7b253cbae1e1338aae443499d153607922c3c9f667458cb3499bade252c519ee28d4b3dd2229653bdd0f1d0a924b193db3419d9a485ca9b35c90a5298a663be4aeb6490331c1e58e31e2ab909e13e06639337bb5c9988b8a88b2a64aeb13386919314a992899d15438aabdf707)
(k 9 16 0x1065f8fd3bd2b2d3c61f4f0d32fdee214e54961f1d1354651b4ad7e255354961ecd2067b880c6cf75f99246d0369822c918193542c6df6d707ec3cbf17e63bed7240cef2070f11a64bdc22dfa779eebf8e91b1cb0126e8c9360963dafe36f7045bdd92485a70318e69a06254bf8d9334d52d7bbedae8907bbec62bc57247cef2322327b81c3c1ed925f842a6da6f78e880c3c5f936f76691b3dc46deebf10346e02d36bacc6b9198f9de1d2649a6d78188dcdc35e36c912599b4dee1e41e4f6809d268b3450e322068d9e4f75688ca4af7479d23c492a7a79334e923292bdcf71d878518f2c7079639a608f31ccc9ac6c1b48b2147b9ac0deed77da94a58d325b2b778cd1622e57e8b19a9b2ec4d51626dcb4b08b29ab70187845b5cef1dec91ae77b4c638ce729a61e4d3458795d91d16266bf466cd474b94f70f8182a65a698b12fe6681b5c2143ca957513a3c8a926d1f4b9ac3df73115e40cf7459762bd0626cbb648a0d2cb91458cb35e21ee324ce57a6c728e5468f24047bb94f157a2c40c8e95eef3caee1e43d032e440c92a5a8b7bb5df70717e17ee569a0626696d0c7b0a9868a99ac6df612b2d0fa64c0dde3ec2a47b10aa292a635fc344d4f21ec632a57e69c941ca9ad057e0e22152b357dc6dee28a2652af105cd166afb8f84b52a72a4ac924a96bee0e4b4e51f677c942965a19ad1404b99a8e9405cb7115a4750a4b54a1a683c864a4c4549a72572d6c42842cc63a14f31729012e4486aa80a62498389e4f6a79ac0c0fb4db443dbbe5a26c648f2ef9289ea02a73452505542976fb9aa561eeb)))))
(br 145
(br 61
(k 9 14 0x21ed10793259a34c92c3d1f8e9253facc359ee44cf70d1a29ca92ac4ee20298a647ba8f253450e3244bd932710f0f04c9e47f8ebdc29493a62404c58ea650ed359bbc3c91a69a0204aa4b2f75bec428ff0107313d1a345a6f74d8265a70109964880a64d1495a6f759b5c255622e4955282a61f013bcf79284aa9480b5d3212afd12af14057622480ab44aa94cd0672b498c3dfa8090f47d4f7891f7dae516193011923dda7251e27e92a3de4a3a4d3326023dc9577a64494951d24aae63efb4db1c234c78382360278c9c35d8e3aea6f7378eb31c3260278c9c3c5215d8cd16cbb93c1c6b89ea02eba9bdcfe113515e299a4ebb1f6d70a5336027e90d78b1c1554f51943d4e3a475013259a54daef79792712566925758afcf5258ebdc7499a49c4da4ecd6491546c042be956683ea55d64f5d2f119a10e58d54a5988cd95bf61e474b921af113652b2486992730c95283cbc572c723a98a4e21458ae4b60f31d39c3c294b946487cc5fa0fe872560221458a6e1b1b07d326260c2428e7554963a0864753b39b254af70f221b45184a915a86a8a854551a2542c479a2c35e2eb77a9c49cf7669ae3f48b127489016bb4d323f4fb11d8c8d792bdc868ef3de4a991d63acd77d9ee116b97ea556249ceb042d44ef43899938b963c049388b5c91b2265ca2d0efd2363f58e21dd63acc76bbec759ae4ccfb18a77c9522f756830932eb172c71335c8eb3b892bac3e89162c4dee8b1d61728b7e92522c99808b946cc721aeb7da1d5221e8d9fc8b064a3a8b7bc4c4cd1b43d27809fa24ec70e70f22a42c6ddeb910a4352a46df64ad0d7e943227537bb3412b55938a1945256bf3d23b55495ee10c673dca90552163a7f77bad4ebf)
(br 73
(br 88
(k 7 12 0x43cd308ca4b1d25ead7b8951fb554961ea712f7b90787b5c41cde1aea7254b987b1c7d8f73ecf14c895a55fa1f435df69560abc15b553a519495ee35df6bf09b7b98e26507578b934472a4a9b698e510e53ace3614586a9dd6ef)
(k 9 16 0x1d669b5cafa9ec70cd2e58e49d4e26ceb6bc3c1929b63843a6da629dd6ef0fd226f7459f6bf1de14545afdee44d3143487a2cd17e91351477bade235ca2bddf6af0d731e9e3dc69c1d5e24efd3dd7e3dcf12a254a4e69872a65370114e69bac31ca798bf61e11b34d36236c734d4a43d013955e495d6991a675ab5de1ae63d3c49cfd538266027ba6dae18a993a493a54c10e94db5d8f0f2027b8c57886baa4c57d90f3ddfaaf127569327d8997b9012b5fabf12a2fcd31124a9a2af237611a69b12a62b1d3229c4f5e2af34cbf56bbc8b411ee759fa29c545d6d712128b537b9aeaf7d886a548aae4c511362a1aad13245936c71453391315e3dd174556a9de249c21e36ef1d6d724e7b9dea708dbbc9552877a954e2650d3c4ef4db1d920753250eef0ef529ae1ef254d972c71faaf698638998d91624e9957c04538913348dabd32166cd14e56ae487aae3958eaf45bf4398c53f51b57bed7f2f02654a872aaf777810a4f43c6c6488b494fe26ddef7598eb3ddae26c44982224c54ca958e18e1e2c73dd932f1ee789fb0f0a54c91b24e87a36515d67913d78bdd0aef538fd3bc26cad779fa830e2568ef40532d321af15783be37010852b51623645a154e0cb012b4c54cbf41ac699557ea328bb58ef1d3418dbdd7f1d0f76b88b3ec7b9aead5f88b63895c0483bbc4492a297071fa6f568f7255834120e609070b9aabdd5a8b1151154abadae5142555b557bbed5e07b9de6157952ad0e21d63addeaf22d5b451d62b55e66a545c83ed7eaf56c542f874c6cf74d87dd159a3ddae57c3de8aef75a154e8d))
(br 67
(br 88
(k 7 12 0x13d14e77c342cdfa1af0d3bcfdbaa542b44d94f1d7b8ad2143ad4f8dc35de0bb56cb5f6344ad0a75ca1444cafac8bf48972957ed5431caf41de208b3063ec718f5317e63c35fa1af190855395f5523274966f109b68b4dee15b411d6a7345df4502fe8e6bccdf63ecd37b90f77c947b8fd3bcbf569d2e5)
(br 70
(k 8 13 0x35c1e25f5683f5728b2648fbed36c70b91cae90b97da14748fa995484c98e8088377c6c7ea2c63bec779f6eb56afc808a9cbdf608956bf48fbed8ebb12a31df61165d9f6c521e8097695388bb0e28b1222c91538bec54cc77da24404714591f7d9deeb569011d6ad22a72976890aa8791580976954c9012ecad05dd161a404bb3ea5582af064a2c5da641170d1d7533bcaaada2851464b34e28b090a1aa9984e2bb4a8b93acfd3ed011d6ef8a92f35c77bdc6bbac4be0217c979c55a4753187a2c3b8fba9aed0aa7)
(br 142
(k 7 12 0x18a45a4a7130422de23bd7ead15e9d0c90ef3eb4d0a3dc8dbbd5a5d8779e2ad5785d8fd31516ad63a9434c3c55ac75d8d321e8fbdc69bbd661c4ef21af1202404ef68b4d5e34d2720222d8afd23675bbd7e9918e3bc2b442ae5164cb1de218eef6487ea02c70c590bdc42932ef69a6c1e61e32493afe0210a74c3de2233537b9fa26c26d3214b3d5550d56886bc4bf42c6c8695a3c47942baddea7)
(k 9 17 0x77b4c43dfa75afc176954c94ef13ec10a4e9523bcd74cb4c45afe0234cbf7e8d37b8b322ceb2ede231cd70afa2bddf63f0f243cef538529d6f10a956bed5e3eceb5f8af0f743cf25fa2d66530699f69b639765f8eb3ed5e3ecbf0f73bd32d35999c3bda622d4e3ec328f28b0ef4db4d6622cd318a86a8af118afb57c1c5994e5483ed2aaf2a49d33872bdc87bf4529363254eef60887c048fbed0717e29e1efd2964da3675bbd5a14ae9344954942372780c547bb14639ee5fa1efd18a3de4a74a02e51a62d8809caaf358c71cad34d9318d85f95e3ec0525395d6ef4c8b31f63ecd34d84cb4d66d71151e475d45273f61ea729e23262952fb8f8939a7013c4fd87b1c2b4c5788c57d9016992743cf77eabc569154c8d77d8e520244967537eafc34d8214ef12fd5a14b59936d323675afd32ef22d043f6367d89913277ab5d61323b9ad5e3ed4e2822bd327dc6cd359887bc46b880a658ec921e648f76bb4d3634caf29c3ecf269992b314e6bd4c78b1d7617e6b3ac5494a1dec924ad34d984192ad1e2809fa62a958e10d56bc55e46459bf57e8b0ef4db4414a22e8aad2ede2434495364597686c04f73bd925fa9c5389b2edae46d7e4c456d155e136d72fc54abdd6fb108f714efd19a5383caedae404ad2ed5efb0b93147596152ab55e28aad538af29d76f10eb578a522d662ccd75d8f71314c8853abbd36d309935859bf5162bdf62a4548a9729df0175afc8b2f))))
(k 9 15 0x12f11d19d2f7b8c158856a949b59bbc54e0259901080b951af712f8d9d67bbed36d715a5287b90789ab4cd058a147db353a544d33f55ab9062c1ea62e4ad3163a464fd15a5cb4c78b165ea545b1c2351d7b9fa3f5061df1b49c2e636c718e7b8c73dd728b568fd22d6235d66bf10d4c9272645fc752f1ca8d8093722aa2aa262b1c28a8da898a3166e2ed19314a8a6675a6e5ed77d9411171d234532431b1ca9289526d8218a8b26d5b2f7b87da3478b4c728cd7d9ee78c642ccb61cb013c4d621af1404e54dc9e0e11635bdc3b8a2bed8e7b94d1b1f6668b9588fb2cd1f29f0f21b274a99c2275323b2b6295d8c92b808a9d14e5316620c7a7d161a40493a543dd224aab42e53a4d94549d2a6715a728bf49cca4aa66ab2f7eabc49e1e7d9065d8ef3ec57c1d363dc9b46487bf4305d6ef24e778af4dc1c20f27464ef14afd4491949c95bf4ef4a8fb3bd3645a08b93352735c4c5fa7896c3995e6bbec3f532bb1ee5d8bb78a6e5e3dc5560283c9c839e27bc64aea56fd085296360f28575bbc77a0e295e29b8e945215253f4ef1ae57a5419d5e1ae75bed829b5883f98eb935c8d9f6cd1fa41df6af1deeb0954547e99c992b55e9b0fb3c88566aed1aa7))))
(br 151
(br 61
(br 95
(k 8 13 0x46c5cbc48e8ad489ae554d75c848c9ccd1324ab5d6608dbbd222b5ae5cd562a3bc38a2643d728b0ce44d1b5688aab469b1522668d36ba648d99a49d0f29f1b5ca9e62fd0a74749993a26116b9334d7878b34c45ca1b551226bb94a7a83158dc043390f26b1b9882e66b1b0fd51acd9a2630f13156b4daefb04d50afb3bc495357d93580a2d5a24afb12572c04929e21de028b548671dc968a9b26aa7dc0546eb)
(k 9 16 0x63bf41771b49d4eef0ef5d8a793a670723a669aef719a244a53adde05b1bd4a9514aef20eb9638ef3dcbb454669723bd154355a335770753bc41cd0346dde6b881bbd4e404ef638f73bcd709dc0e0e294cd7b8819ee8da1ddea71ae6688cbdd0152b1cb63bc21e3a66bdcd71163bc529af014cb1c86866c6e0221b1b31dde26ad73349ea028ca9424f191667f4d54a6b9356696deea7af828e4e81a9cd71e21fd2711ecd35e02c723620ea58187346c255361fd4b03538a7295762364c606a5639d6ef0ef52946202ef464cd35d4ef737b24494cd7b8cd5d88d1ee80941345fab31ee399929b6b84aa94928a54ab343dcfd4aa4a80b5c3f4f145ae4928c94ca6d8e49478d6cbb1fa7889ed6dee3a4f783c744d632958f7928f7ada0e8ab34496b62836d465fa80b5c50c43cd52726e064d48d8089d3946b86bb9515a18a535c81a1d12294a3b949d399e5fb3153c3c0e24aa1c9b7b8206fd05d1e4e735879eea512503c9ceaf3587ae481892a6b3187901325eecd5382553139c6c3bbdc4aa0292bac3f495515353990a4c59a304215fa22e6b318788b7ba9daefb14a3ed3617703898b92264d9d70703ec4c9b838929f498a4a9993a3c3ae4a224c54c93968a1dde1df2515b099ada1d671d15a779194948ca4b5b49d66a515b8ea0614b3b1a35b77a6c4955a4dbadee226ad1ee388fb92a6c87a82689321a28684f26aa52449aaba9992d6deeb36b8d713b52843b14ad26d32ef08f3990e4d9ae2d30323a6bbde77251258aa6283ae58ed3))
(br 73
(k 9 16 0x1ae29dcafd3bcf70a74364e474d77b98a28c45abc1ee5b57a9dcb07045a9cd7728a7818712546b99a5286b95e8998a9c29495acd4eb97e92546c59a2ccd35dee3dc9aabdd6075bdd16af0af4a97245b1c3f55e7ba9d1b0f21e838c520e95ab54a12a9acf5077584d9730718aa56390d15a5cc5457916a553bc440c19c4f43c6c27296c1cfeeb778459231d0fe45a94cd1353be7a80badee1662ce02eb3ddae2a49b1252649b8089b07b9cd32ef448ef1df2522c328aa994aa958e24e19cc122e063361e456370120e86bc423647a958eef1166b99a3bd4af753b24038972c79892b22daf0f7ea063c4929676888b17292d4daeeb83868cdcb92072509b92b0449492c0d37073adee244b923635a944c53241d314564a4548915af768a6c455451a3393f868cf5251a256d55eeeb77b4c22e1e9382161e8b7e92777853b949d14e8b818911ca8d9ccd322c72a3663916a710f95a360e2734589a9c602af4484592b8dbf4579168dc0453e36ef0875683f5168dae4cd53c0e2a22c4899a4355f1b0b64ad5e35d168dc04ef08dc9d2266c0d66bf20640da63ac1928f668648f33575acdee09b879eea510f83ae4989eecd53829e07312cd7e3dd0d21a9a8f72423dcf1a2c1c4d5eeeba98f70f74d98b4b5992d20f4546cebb3ab5010a9c95357594b22e630f26a9b84d61f3153cad5e19a4ace6fd4849a8c1959352a4854582bc8b9acc4e70f054c1d16f70ad9292d5287ecc4c13990a16296a42af54b4c3baa60e3350e2a957badaefb)
(br 169
(k 8 15 0x41c6497e3dda73b1926988a94af1578d359881a24b35f9ac41cca4699222a83bc4de41cd78797e41cf76990f40c56966f7232515e269c1e961013f5af0f11d46a3269853b24d35291d21411e3ac934d66f7ada2c60a0e878a745456c1de212593a6681c1c9299a6bc3c83bc4609668198eef6490341c4490d9293968bbda69b1a625a6099a6bc3e021d260a2b0f818a7cdca721f1578aec17286b4ca715a87abe0e24a1a6afa2c1c81cc51243cd3116a70d36baec87976af528bb34c56a1e5dabca28c966bdd66fb1d29e907688bb80a4a20f2520277bdc4db5d921074aabde24c48391d26dded105d5989b2cd1325698bb3dc4a8d392abdf60aac955249492a2d5b030a92b64a495554cc04929254d4ba4d4a944bed7eeb)
(br 157
(k 7 11 0x83c34e53bc5dd8e77a2a839d6f1083a9e063dd8e304a51034da9c436361ac9b8189975acddec909b132c77ea0621a9b7783bd4a4346bc95829b3adeed306996c69c56063bc27469d764a72a2b0344826637011de398fe69c0d66132ef0e55493a56901495330375afc5f9ae10199abcd33aece41ceb34c3155a80abd6629cf712575afe06fb)
(br 49
(k 8 13 0x1317ec6c2b47ea073135d4e8b2ec5992557bac448af609274cc72d2cbb8388b26c44aec57bae1e8d15a578cd5d8ad2e446d5aa72bcbb8a8910991e58ead15abb5284aabdd6f10851e5ee5d841d76cd0fd4d61f315391b14a8b3dc548f742bac4c61e7b90f29516a721e8da0e4c512529d6bb6bbec26636458fb24a1df254cbad6646c52bed763f468bad5ed31124c4d643d0311f7ea0281c5516207317d8951ca3953ae908d3c5163ed2aad125339ae40d5a1133580a65d6bf)
(k 9 14 0x14ed74061e34dee324d34dd6c2068b5f9a631c6b14e57a2c69a6cda40c6395e6b1a69b44857a3431d36c934d834b0f14061e2ce0e43e06bb05fc0cef4490360c6c83903988d359bec2ecb3878b326df622428c9959c944d966d1698a920654ba440d16ad202819de995fbac2bca311e40532c7080a958e579ae961a689304a51a6af2b6bf182a38d8a331c52bc48091b31ddec90c73dcef8e8ef649aed34d8448f14054a404f14cb1c295e229d9269c0d76166c93c4d3166bf07d6090151872ba46497f014c9033bc5f9de9956d04598ef6497e3dcb1bbda72507baccef69b45d641c35cee81a9434e0731206eb28a19caf34e6275acdf6330d645936839d629ca314a449d6af0af56acdf6146599c45d95e59bf4579aec51769b1de838c73be2a75bc4de3ac578d753a2cbb115459152957675bc42955e518819c5761767159becf21cafd3bc5dc1c8e9aef717647463ae62a75bc4759163ac895d8c726af74dc3c2ee0e2ec44abd03988af75bed1a3acbb0a37d8a34d887c0d762630f45a9c226024062a3dd033bc4d9df01528ef26d82c707daed033ae0e3adae19a3edd7351d67f066c57b84de3b1b24a4c93937baddeb3648a52bc3dd4a3dcef4cacc2bd66fb1726b81963a6bacdee8b1aebb11d869ae3c58e04f0f5671d166304851c49ed77b886aa4869f5de9b092bdc3dcfaef4d814551ebb2544c1c1335d2164af759bada608edb4aabf44ecd6068b1f613a4cc0cd689035d2a4cbf472c0636336061a6af7dacc4a8d34c93945844aa4234a97d916ad39bad7f6b))))))
(br 73
(br 163
(k 9 16 0x75c9c69c0cf73da0ed703db5e063a50d8db1c6b846e4f01639ee35df74f10152852b24f14c87b2954e192a51f6b334dee1f7031f6a334e0e09596d4f033dc53b1cc905b81bec7bb4dae8f0b1235fa8390722dee4050769856bdcb33ac86c1de2af127579a240ca324eaf5389b294c710789abd063dca71033dd4ac7648a52bc57acc898a595a9c59889c354eeb788f713208f8ebdcb14dc0c51cac4dc1c7ba5683bada6ef044bbd0e58877badee1e43cac48cc74989258e99a8f0851e5d6ef599193a52552c2d8e6458b14dcc49a8b14587924b532349896683ac50ab90f13f4efad94b26e321ec9b8188cbc498bf516464fd60c749ea327ea021cdf607b649cc790fb9a99e06cd098c7535819de13158cd5f626b3d788262fb9a9c44767aef3c9551d2e54d48946bad4e47448895669727b1364069626cb59ee0731136c12866291e315313048fa0889236b93148f8e89ea4a5920292a3c66cc4f6a56390123b0712a24a729df073056266a6c809fa78a2c1831d9ac6c3be5a2953511a78a567a4b535808e54d66252ca992bad5f0f0a322c4d5170f7e9de7d87bc9c93a3610aa722e1e7dae4cd35c96a26394ef9395b3ee1f313d8f72e4d70fb8d8fb699ee911ae8b21e47636638fb3f516a70b5c3c72c4c8f46e027b85b1cc8b46dfaaf4488e99b0f11b93927669aef721e809de52d1b7babd66bf)
(k 8 13 0x1927d9d653e06a70ad378528a566d3c49d835f6488e91d92a3da6f708f1fe0640ceb206f76484788f33c0ceb7d8f769b5c699e214e8f28253a4a18aa39ba9e6f818952e44a94e295726f1324354e92a3dee2be6f3244cbc60ec71137e8939cae983927699273dd07788d33acf7166a9c1df6af11b49e02454892cc505672716259b5e067d846abc7b7bafc3455e638c740caf18e41d5e835390731c2b4deb321a56a65e22373d29c538891323da554ac76488184f54a75d0636871d6b108ec954a75bdda615a2655e8920646d5eb318e7b9ed7eef))
(k 9 14 0x18e44dae35cc73463efd15f6bc0c2bcbb0e5538bb68c9d337488d29ce581c1c20f2520ed15790139414ac18191b11e388ba86c1d5e8353bbc5d9ee2831b0993c8df03132eb7784696307115839df411664a8b33ac8ea951556a655e3bc23e995697262a951563bc4638afc0dae20675accbb24e81a9e0e09956b1c3054657cf6a77b88e9033da648da06475d6b32828ea4e52e061edeea777b2440d8e3f5036b89b2026887b4764a8f7b88d88f49d1b4494a75abc1ed4a40c80c9d32b32021827da092740c60bde4a23da29b77b4c3de0e0419929b2f9aec7a790314af72061a67ba5aa511aa9262b163b5d1e2623254a8ab1e3e224f70897ea2a75847d4d2218ab3504449d68d56c7c5891a59862a329115262ab6a70757bec1324ac7dd61663dc9c8e9313d9671b08e8f72593badde1671b04353253d9c4cacdd7271d6264f650636ef809374544c87946ce556a244892a3bcd34cacc4e9ca554ce19ddeeb8186387b75c7df6bf))))))))
(br 142
(br 97
(br 126
(k 9 14 0x47d0af718f31344638b93453e2628553ba414f357bc04638af27e3e305ee3dc851ee57b343dd2727102bb8382c58e4fae410a9f7b8b963a6c428caa7918274a59fb5c478c13a5ae2052363c7c2951e4f91314ae914acd578e944c8148d8e2bd770741c642328f8f84b65e47cfc38a7f1f23ebb6b8e92e4204f652b14488a74083fc7d6624e7160881244c1528912c42e4a79fa5e6791c6425e8159a4652853a04a5102b33066b017baac335a27485ccbc8f63bc4608876b8f70a2a9a47695588f35d270d798b94f224ca514a3dd668118254e0e5990711e6bb04b39287b304b3729c6322ec5991b2ad1eaf19a438bb83a7c116811e459a7556d713222a832ac4399502157273c898cd51aa7688ab1e46bcd41af313cb9435c46a7cab26d0e494e57b831e62e55899c438f25889d1e4876b8b1639ec41c72a3731278792c67e2ad664c44dbc4274beb1638870e6792adae2cc8d14a19d66ab7ba1572102ab0ab295af1315e295ae7914a28323295662047155bdd8b0f0a79f88b6b86b8d79fa2c4793238abe3e4d5470f1aaa0274915394654d662a70b13da2a4bd6727080acd3a4c50125a714fb5e3635ca39af311aeb30f61674b49c64a3b144f8e515645cd49a99c49a16628a8933dae61e35cb5ae4e90915594e7b1019a838a031b49acdee15e772e51b1315cc3c87899578cf4723687a9c80c9c44d8a74899244389d2b15064a0a6710714599c21562489ee32554469333580bde46bf)
(k 9 15 0x2cd7e3a5d72731c2ed4e1359193598a9c718684d898cd576a76881fd0aa710e075954cd38cd42ccca2c8eb2cce28553c3414b6714a3d8de3fcfcb353ae4133352954ed18dc3c4d5d21833318ee989859cbce9938c116acd3a4c716ad71ae554b54553735d1a2cc53ba48a96ab3a5659a664ebf8dc04234c5879e214e4496675c3c44966555d6bf04f9c566f1868f118b0f032c6d7e1131b4bc4496675c3d6a29cbf2cde30d17e4bde20ff272964dc6c59cbd6b014c826e4b0f13655a7252cab97c6425e33a6c46cd412fb5a9d0b19558b306144a4c1c4de0fa933fa6d6b0d0a9a1a59cbd5613d2715e3fc6c4d87713dae0c69b2649359cbd6b016082150219c53a1582ab16653a421d68d58afc4d48553832a0499a368559bc49f8a79188929453936c10fe459ed5626c4dc8ca578c4c5393e1673526aa57883fa6c185123acc14694b35559270a74087b19d123c533355fc05d2f70f749e023dc53890a153f1b136538a763c9dd224e22aa7468af62bae1e1763355f2715e639762ec56d2652abe4ee90adc9ccd1368546bde3226c26d8238c64eb08f46a3223e4e46c4faec3793ef74dc056b07))
(br 128
(br 151
(k 9 16 0xd72cc9b2247796e7d07d06122a256e778654ddd4a584f98e59adcef8d8bf81d5435dd62dcc72fe062cceb35def3518e2edde7ba946388dcdd5f0d7235556f1513f40d3240c4caee6a24e7ba647bab54a1465ba048d264712b62a23681a64818c135def352367b8c70fef75691b40cf760a944c8e257d4323d5b15b5a9c46d0349d3226c7b9ae4da2c899275b91b4f9f43be367b8c72fcef26e077513624e9b27cfb55429233066a136bb26abf0994db1cd7236b749e2a29c49d2d638a711eab7b9fc24f534d58e1321ecc13eb1e069b10a31d3231cab56bbd4b4f0ef26cb74c86ba6ca9a0613e46b710e4f89f26cf627c9b91bbc5193e4692313e55b5d3627dde1234d96448d364f9f4308bf2289e895bd550a49c919536ba6c31e4617639a64ad214deef5295335c8d50d270e65194d4f55542ade2a11a44aec9d0b74d94aa31ee26c555d66f5ba14308a553853956f737b041ee8bac859d64c2035bdd0a45d7d23bcab457d36758eb4f94b2aa3de96332bea5d4d0e1ef5f1d6bf3d8bf2dc6ba7cac9760ca2ad570253d552eef28791a666b331762067b2ec60a6d4e2ec428e23e9370307121536eb4f85d9568f13e55a14997787b2943db0427c99529d6b32adee14e246eb4d9ec214991c5d6116717ba7cab6b84c956eb1d6d72069f8ef2a6246859fbac3893244aecd60afcfdd681a141f5d6819c481b049e13f38a348551a6d6eb529635c5dade463be6617f3f54c5997e5d95675bbc21ceba98eb9f9df69938538b49fc9b4f8bf2950e5b90c7789b13a875baae0725)
(k 9 13 0x14a81b5c5194e5591952bdc3bc35cef99c0c3e8b31f48f55666f742adc5198e6b82155a87335df4319a4fcbf0bf3367eef758d71324eafc7597e66bbe4e2769fb5c5f99aef19a2dd7f2781c94136a5639275f84db1cf714a4c8d342b5d3e49c668a52150eef14a5fbdc5396634c992153ed79d85994ed7056a1cfec719a1cc66a15ae545ee9f0a77b99a15a59a150eef077a7d0a3acd74cafe462644f840a8cad378d75393749d33151ae35cca3e87b89f35cf626d827da78bf4fcf71234397e7bbbc1acbf9fb5e668510e51875a746ba157f251360854567e6b6bad56f1b29675a36939ee57e062cdde40ceb34cf728c4f56640cf7539473b4987b9273dd9a29d0e7f11b34d0e46ca731d9a10eb3276a77bbbe462ed154843f8857589d819768716a0c23fa2477a764a27f0316b1b2368942b348ca8c35d6af74f851a643f8a0a6e9951c5443947251364f88727ea3928d7224909ee7d4ca14758759adae2be5dcfd1b4844fd761be07131534ee7ea34dad56f07))
(k 9 14 0x930a0a429fb15325aa4ab715a92a7c9892734e4a62931132b3057c9e9b989f452e4a4e682c55bb9421d193168213a1134dad4e339089a6c9f3ea144faee6216e33466a6cbb2ad07878873345aa3cafa46990b516b5f39976b78dcc61aef20e4bd6e48445cc55a1314cadd8a09f2aca72d4e24c96f31868ef2fca70714f8439c54f0725e5fadc21dde5f89f8387126c9d8c1979f54e1672f25e8fd2c48afc47e9697875a457e7d5bc9428c98966bf5b8a713153c4c4d93e53a8e0f19098c1d3e5f82652548a8c2ce4a75afd6ec572c0c4e507146599561f54ec18c843a64526365060e9f20ea32ac1334183add8a2dc5196ec520e5b8d349d5a3161f2107d07d4991912fa4a333543a9caa5ab061af70b5978265de53cbe06215552942cd0e18e53c8cab4bd3675853d0e2a2fc52a9c4bd36c798c3c8d8efa1814e7b26cab529d6ef978bf25ea725ec710ab798c0d5a02ece32f5396626438a9d6e14e5f0c7439367b2cd5a5514e51843c6c21d4e4dcbd320498f72f53a6c59a1d5a0f659936a713659a656e65132518590f6715bad61af1)))
(k 9 15 0x5f982fb04fcc5360874dbbc4ce7b3b1ee2cddf2744e33070eb5f860c9c92b358e09f90ab4c16bc540e2bb4f97e19a5f9ec9f638c117e4fc6c5f91b4fb1dae46d2f1824c9528744c5996a5395a584914c53207d2650eb32265150ea72ad83271254393e0f6715384aa9d8e11b98a9c8d90e49c97ccc5d6631b3db1d32cd77c348993126429e2aad8780f6a727d2acd063a955a29e89a4ea74a81fd665bbbd8b2d83853bbc638a2c4c9ab354f2f1de44d4e13f44e5e9b63ab45a8b331c5aa9e4e07f25aef49cb53da9c77a7d9b0709925e93ad53631cbb34e26b786bc424a7f2cdae2949b6397e17f154950e18e6bccc6bad4fb1af1518e2a5ae77c953e11a52a1c6ba7c5fc5431cef528ef2fdd646c3390a5f90e3dc3daf2514a4d4bf899d61d69b14a86c9dae12789b1cbf18e7b9d6d74990f46d2718f131ee63b5c5d97eeb4387bb5c8abad3f2f4c8870fa43bac7590eef3dc9388791b939ee7f5289aa2e26a7022e6a92cc4fb75afc9794a2368793a26c756813e5e9b0f62ee5f2709b4d65f1303da954ef7087598f71dc875588dcc414a9a9ec52aae5f2753bbc2b23e9ed2a4394f4ce5e98843c9d4a1372f89b1c1fc1ed2a43c3c3acee638b52792643cbd362d45aa549959826d0f2f21e3dcfe7b53b5d822cca71766391b14d46bdc9d539ec4a96a46d333dd0a9f0ef2ccbb13649b1cfa35d6a44c18e4ed4f77a54f6cd07b77a954e2943e96acd0fe63b5d3f2d09f6690fa992f18ea523619d6653c3ea629b63b35df2583877a5f1b25f2704daee5f1326a1332f8a92f9292510e3fa655a11bacc9435a6404f35a632f89ad5362152522a995f85aa6d253ebac698a72644d8ff3f27c5393f2f132bf8d935494549364f96b1575b5d6f01))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 :=
  fun r h108 hp hmid e1 e2 h3 h15 =>
    OMA.W315FirstRed.closed_to 113 (by decide) [94] [106] (by decide) OMA.W315FirstRed.r_bits113 OMA.W315FirstRed.b_bits113
      OMA.W315FirstRed.closed113 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e2)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e1) h3 h15
